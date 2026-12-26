/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelAST
public import StrataLaurel.Implementation.Program
import Strata.Util.Tactics

/-!
# Generic Bottom-Up AST Traversal

Provides `mapStmtExprM`, a generic bottom-up monadic traversal of `StmtExprMd`.
Children are recursively traversed first, then the user-supplied function `f` is
applied to the result. Passes that only need custom logic for a few constructors
can pattern-match in `f` and fall through for the rest.

Also provides `mapProcedureBodiesM` and `mapLaurelProgramM` to eliminate the
`Body`/`Procedure`/`LaurelProgram` boilerplate shared by nearly every pass.
-/

namespace Strata.Laurel

/-- Shared termination tactic for the `mapStmtExpr*` traversals. The argument is
    the variable representing the expression being recursed on. -/
local syntax "map_stmt_expr_decreasing" ident : tactic
macro_rules
  | `(tactic| map_stmt_expr_decreasing $x:ident) =>
    `(tactic| (
      all_goals simp_wf
      all_goals (try have := AstNode.sizeOf_val_lt $x)
      all_goals (try have := Condition.sizeOf_condition_lt ‹_›)
      all_goals (try have := CatchClause.sizeOf_body_lt ‹_›)
      all_goals (try have := CatchClause.sizeOf_predicate_lt ‹_›)
      all_goals (try term_by_mem)
      all_goals (revert $x; intro x; cases x; simp_all; omega)))

public section

/-- Generic bottom-up traversal/rewrite of `HighType`: recurse into every
    component type first, then apply `f` to the rebuilt node. Constructors with
    no component types are passed to `f` unchanged. Analogous to `mapStmtExpr`
    but for types — a pass that only rewrites a few type constructors can
    pattern-match in `f` and fall through for the rest.

    Total (structural recursion on the type's size), so properties of the
    traversal can be proven — see `MapStmtExprProps.lean`. -/
def HighType.mapType (f : HighType → HighType) (ty : HighType) : HighType :=
  match ty with
  | .TSet e => f (.TSet ⟨HighType.mapType f e.val, e.source⟩)
  | .TMap k v =>
    f (.TMap ⟨HighType.mapType f k.val, k.source⟩ ⟨HighType.mapType f v.val, v.source⟩)
  | .Applied base args =>
    f (.Applied ⟨HighType.mapType f base.val, base.source⟩
       (args.map fun a => ⟨HighType.mapType f a.val, a.source⟩))
  | .Intersection tys =>
    f (.Intersection (tys.map fun t => ⟨HighType.mapType f t.val, t.source⟩))
  | .MultiValuedExpr tys =>
    f (.MultiValuedExpr (tys.map fun t => ⟨HighType.mapType f t.val, t.source⟩))
  | .TArray e => f (.TArray ⟨HighType.mapType f e.val, e.source⟩)
  | ty => f ty
  termination_by SizeOf.sizeOf ty
  decreasing_by
    all_goals first
      | (cases e; term_by_mem)
      | (cases k; term_by_mem)
      | (cases v; term_by_mem)
      | (cases base; term_by_mem)
      | (cases a; term_by_mem)
      | (cases t; term_by_mem)
      | term_by_mem

/--
Bottom-up monadic traversal that also tells `f` whether the node's *result is
used* (`resultUsed`): `true` when the node sits in a value position (an operand,
a condition, an assignment RHS, the value of a used block, …) and `false` when
its result is discarded (a non-final statement of a block, a `while` body, …).

`resultUsed` is an inherited (top-down) attribute, threaded into the recursive
calls per constructor:
- value-consuming positions (call/operator args, conditions, `Assign` RHS,
  field targets, `Return`/`Assert`/`Assume`/quantifier/… operands) → `true`;
- result-discarding child positions (`Assigned`'s operand and `ProveBy`'s
  proof) → `false`. They are still traversed and rewritten; only their ordinary
  result is unused;
- a `Block`'s statements → `false`, except the last, which inherits the block's
  own `resultUsed` (the block evaluates to its last statement);
- `IfThenElse` branches inherit the conditional's `resultUsed`; its condition is
  always used;
- a `While` body → `false`.

The top-level `resultUsed` defaults to `false` (a procedure body is a statement).
-/
def mapStmtExprUsedM [Monad m] (f : Bool → StmtExprMd → m StmtExprMd)
    (resultUsed : Bool) (expr : StmtExprMd) : m StmtExprMd := do
  let source := expr.source
  -- `.attach` wraps each element with a proof of membership, which the
  -- termination checker uses to show the recursive call is on a smaller value.
  let rebuilt ← match _h : expr.val with
  | .IfThenElse cond th el =>
    pure ⟨.IfThenElse (← mapStmtExprUsedM f true cond) (← mapStmtExprUsedM f resultUsed th)
      (← el.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f resultUsed e), source⟩
  | .Block stmts label invs dec =>
    let invs' ← invs.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f true e
    let dec' ← dec.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f true e
    -- Only the last statement is in value position (and only if the block is).
    let stmts' ← stmts.attach.mapIdxM fun i ⟨e, _⟩ =>
      mapStmtExprUsedM f (resultUsed && i + 1 == stmts.length) e
    pure ⟨.Block stmts' label invs' dec', source⟩
  | .While cond invs dec body postTest =>
    pure ⟨.While (← mapStmtExprUsedM f true cond)
      (← invs.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f true e)
      (← dec.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f true e)
      (← mapStmtExprUsedM f false body) postTest, source⟩
  | .Return v =>
    pure ⟨.Return (← v.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f true e), source⟩
  | .Yield => pure ⟨.Yield, source⟩
  | .Resume target v =>
    pure ⟨.Resume (← mapStmtExprUsedM f true target)
      (← v.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f true e), source⟩
  | .HasNext target =>
    pure ⟨.HasNext (← mapStmtExprUsedM f true target), source⟩
  | .Assign targets value =>
    let targets' ← targets.attach.mapM fun ⟨v, _⟩ => do
      match (dependent := true) v with
      | ⟨.Field target fieldName, vs⟩ =>
        pure ⟨Variable.Field (← mapStmtExprUsedM f true target) fieldName, vs⟩
      | ⟨.ArrayElement a i, vs⟩ =>
        pure ⟨Variable.ArrayElement (← mapStmtExprUsedM f true a) (← mapStmtExprUsedM f true i), vs⟩
      | ⟨.Local _, _⟩ | ⟨.Declare _, _⟩ | ⟨.Stack _, _⟩ => pure v
    pure ⟨.Assign targets' (← mapStmtExprUsedM f true value), source⟩
  | .Var (.Field target fieldName) =>
    pure ⟨.Var (.Field (← mapStmtExprUsedM f true target) fieldName), source⟩
  | .Var (.ArrayElement a i) =>
    pure ⟨.Var (.ArrayElement (← mapStmtExprUsedM f true a) (← mapStmtExprUsedM f true i)), source⟩
  | .NewArray t n => pure ⟨.NewArray t (← mapStmtExprUsedM f true n), source⟩
  | .ArrayLength a => pure ⟨.ArrayLength (← mapStmtExprUsedM f true a), source⟩
  | .IncrDecr mode op ⟨.Field tgt fieldName, vs⟩ =>
    pure ⟨.IncrDecr mode op ⟨.Field (← mapStmtExprUsedM f true tgt) fieldName, vs⟩, source⟩
  | .IncrDecr mode op ⟨.ArrayElement a i, vs⟩ =>
    pure ⟨.IncrDecr mode op ⟨.ArrayElement (← mapStmtExprUsedM f true a) (← mapStmtExprUsedM f true i), vs⟩, source⟩
  | .IncrDecr _ _ ⟨.Local _, _⟩ | .IncrDecr _ _ ⟨.Declare _, _⟩ | .IncrDecr _ _ ⟨.Stack _, _⟩ => pure expr
  -- `.CompoundAssign` carries an `rhs` that must be traversed even for Local/Declare targets.
  | .CompoundAssign op ⟨.Field tgt fieldName, vs⟩ rhs =>
    pure ⟨.CompoundAssign op ⟨.Field (← mapStmtExprUsedM f true tgt) fieldName, vs⟩ (← mapStmtExprUsedM f true rhs), source⟩
  | .CompoundAssign op ⟨.ArrayElement a i, vs⟩ rhs =>
    pure ⟨.CompoundAssign op ⟨.ArrayElement (← mapStmtExprUsedM f true a) (← mapStmtExprUsedM f true i), vs⟩ (← mapStmtExprUsedM f true rhs), source⟩
  | .CompoundAssign op target rhs =>
    pure ⟨.CompoundAssign op target (← mapStmtExprUsedM f true rhs), source⟩
  | .PureFieldUpdate target fieldName newValue =>
    pure ⟨.PureFieldUpdate (← mapStmtExprUsedM f true target) fieldName (← mapStmtExprUsedM f true newValue), source⟩
  | .Call receiver? callee args tyArgs =>
    pure ⟨.Call (← receiver?.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f true e) callee
      (← args.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f true e) tyArgs, source⟩
  | .ReferenceEquals lhs rhs =>
    pure ⟨.ReferenceEquals (← mapStmtExprUsedM f true lhs) (← mapStmtExprUsedM f true rhs), source⟩
  | .AsType target ty =>
    pure ⟨.AsType (← mapStmtExprUsedM f true target) ty, source⟩
  | .IsType target ty =>
    pure ⟨.IsType (← mapStmtExprUsedM f true target) ty, source⟩
  | .Quantifier mode param trigger body =>
    pure ⟨.Quantifier mode param (← trigger.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f true e)
      (← mapStmtExprUsedM f true body), source⟩
  | .Assigned name =>
    pure ⟨.Assigned (← mapStmtExprUsedM f false name), source⟩
  | .Old value label? =>
    pure ⟨.Old (← mapStmtExprUsedM f true value) label?, source⟩
  | .OldGuarantee value =>
    pure ⟨.OldGuarantee (← mapStmtExprUsedM f true value), source⟩
  | .OldRelies value =>
    pure ⟨.OldRelies (← mapStmtExprUsedM f true value), source⟩
  | .Fresh value =>
    pure ⟨.Fresh (← mapStmtExprUsedM f true value), source⟩
  | .Assert cond summary checkOnly =>
    pure ⟨.Assert (← mapStmtExprUsedM f true cond) summary checkOnly, source⟩
  | .Assume cond =>
    pure ⟨.Assume (← mapStmtExprUsedM f true cond), source⟩
  | .Throw value =>
    pure ⟨.Throw (← mapStmtExprUsedM f true value), source⟩
  | .Try body catches finally? =>
    -- `try`/`catch`/`finally` types as `TVoid` (statement): its bodies never
    -- flow a value out, so recurse with `used := false` (like the `While` body).
    -- The catch guard predicate is a used boolean value.
    pure ⟨.Try (← mapStmtExprUsedM f false body)
      (← catches.attach.mapM fun ⟨c, _⟩ => do
        pure { c with
          predicate := (← c.predicate.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f true e)
          body := (← mapStmtExprUsedM f false c.body) })
      (← finally?.attach.mapM fun ⟨e, _⟩ => mapStmtExprUsedM f false e), source⟩
  | .ProveBy value proof =>
    pure ⟨.ProveBy (← mapStmtExprUsedM f true value) (← mapStmtExprUsedM f false proof), source⟩
  | .ContractOf ty func =>
    pure ⟨.ContractOf ty (← mapStmtExprUsedM f true func), source⟩
  -- Leaves: no StmtExprMd children.
  -- ⚠ If a new StmtExpr constructor with StmtExprMd children is added,
  -- it must get its own arm above; otherwise all passes will silently
  -- skip recursion into those children.
  | .Goto _ _ | .LiteralInt _ | .LiteralBool _ | .LiteralString _ | .LiteralDecimal _ | .LiteralBv _ _
  | .Var (.Local _) | .Var (.Declare _) | .Var (.Stack _) | .New .. | .This | .Abstract | .All | .Hole ..
  | .Snapshot _ => pure expr
  f resultUsed rebuilt
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals (try have := AstNode.sizeOf_val_lt expr)
  all_goals (try have := Condition.sizeOf_condition_lt ‹_›)
  all_goals (try have := CatchClause.sizeOf_body_lt ‹_›)
  all_goals (try have := CatchClause.sizeOf_predicate_lt ‹_›)
  all_goals (try term_by_mem)
  all_goals (cases expr; simp_all; omega)

/--
Bottom-up monadic traversal of `StmtExprMd`. Recurses into all `StmtExprMd`
children first, then applies `f` to the rebuilt node. A `resultUsed`-agnostic
wrapper over `mapStmtExprUsedM`.
-/
def mapStmtExprM [Monad m] (f : StmtExprMd → m StmtExprMd) (expr : StmtExprMd) : m StmtExprMd :=
  mapStmtExprUsedM (fun _ e => f e) false expr

/-- Pure bottom-up traversal of `StmtExprMd`. -/
def mapStmtExpr (f : StmtExprMd → StmtExprMd) (expr : StmtExprMd) : StmtExprMd :=
  (mapStmtExprM (m := Id) f expr)

/-- Which coroutine-specific two-state form a plain `old` should become when
    retagged: the last-suspension heap (rely, `H1`) or the start-of-step /
    resume-entry heap (guarantee, `H2`). -/
inductive OldKind where | OldRelies | OldGuarantee

/-- Retag every plain `Old(e)` inside `expr` as the coroutine-specific
    `OldRelies(e)` / `OldGuarantee(e)` form, so the user can keep writing
    `old(...)` in a `relies` / `guarantees` clause (or a coroutine body
    invariant / assert) and get the right two-state meaning downstream.

    Shared by the two coroutine-lowering paths (caller-path resume contracts
    and the inline yield rewrite); both retag the *same* way, so the single
    definition lives here to keep them from drifting. -/
def retagOldAs (kind : OldKind) (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n =>
    match n.val with
    -- Retagging runs before any labeled `Old` is introduced (that lowering
    -- happens later), so a plain `old` here never carries a label.
    | .Old inner _ =>
      match kind with
      | .OldRelies => { n with val := .OldRelies inner }
      | .OldGuarantee => { n with val := .OldGuarantee inner }
    | _ => n) e

/-! ### Small boolean-combinator builders + contract param-alignment

Shared by the passes that synthesize obligation expressions (e.g. the Liskov
refinement checker and the dynamic-dispatch dispatcher), which otherwise hand-roll
the same `.Call none Operation.And/.Implies/.Not.procName` nodes and the same
param-renaming map. -/

def andMd (src : FileRange) (a b : StmtExprMd) : StmtExprMd :=
  ⟨ .Call none (mkId Operation.And.procName) [a, b] [], src ⟩

/-- `a ==> b` as a `StmtExprMd`. A literal-`true` antecedent is dropped (`true ==> b` ≡ `b`),
    so a vacuous guard (e.g. an empty `notAnyOverrider` conjunction) does not clutter the
    emitted formula. -/
def impliesMd (src : FileRange) (a b : StmtExprMd) : StmtExprMd :=
  match a.val with
  | .LiteralBool true => b
  | _ => ⟨ .Call none (mkId Operation.Implies.procName) [a, b] [], src ⟩

def notMd (src : FileRange) (a : StmtExprMd) : StmtExprMd :=
  ⟨ .Call none (mkId Operation.Not.procName) [a] [], src ⟩

/-- Conjoin a list of boolean `StmtExprMd`s: the empty list is the literal `true` (the `.And`
    identity), a non-empty list folds from its FIRST element so there is no leading `true &`
    conjunct cluttering the emitted formula (`[p]` is `p`, `[p, q]` is `p & q`). -/
def conjoinAnd (src : FileRange) (es : List StmtExprMd) : StmtExprMd :=
  match es with
  | [] => ⟨ .LiteralBool true, src ⟩
  | e :: rest => rest.foldl (andMd src) e

/-! ### Virtual-dispatch family naming

The synthetic names minted for a virtual-dispatch family, in ONE place so the mint
sites (LiftInstanceProcedures, CheckOverrideRefinement) cannot drift. All use `$` as
the separator — already a reserved-by-convention synthetic marker (`$body`, `$heap`);
a user identifier colliding with one of these is caught fail-loud at re-resolution
(see `LaurelCompilationPipeline`'s duplicate-definition net). -/

/-- Top-level name for a lifted instance method (also the dispatcher name when the
    method is virtual): `T$m`. -/
def liftedProcName (typeName methodName : Identifier) : Identifier :=
  {mkId s!"{typeName.text}${methodName.text}" with source := methodName.source}

/-- Name of the synthesized downcast helper for type `T`: `downcast$T`. Minted by
    `LowerComposite`, both the definition `function downcast$T(p: T): T requires (p is T)`
    and the `AsType` call site. -/
def downcastProcName (typeName : Identifier) : Identifier :=
  {mkId s!"downcast${typeName.text}" with source := typeName.source}

/-- The `$impl` marker appended to a method's real (non-dispatcher) implementation.
    Not necessarily a trailing suffix: monomorphization appends its own `$a{n}$…`
    instantiation tag after it (`Box$get$impl$a1$int`). -/
def implTag : String := "$impl"

/-- Name for the real implementation of a method on `typeName`, a dispatcher branch
    target: `T$m$impl`. -/
def implProcName (typeName methodName : Identifier) : Identifier :=
  {mkId s!"{typeName.text}${methodName.text}{implTag}" with source := methodName.source}

/-- The local name a dispatcher branch binds for the downcast receiver: `$self$O`. -/
def dispatchCastName (overriderName : Identifier) : Identifier :=
  mkId s!"$self${overriderName.text}"

/-- The name of a Liskov refinement checker / its child-spec companion for `child.m`.
    `suffix` is `"refines$pre"`, `"refines$post"`, or `"childspec"`. -/
@[expose] def refinementProcName (childTypeName methodName : Identifier) (suffix : String) : Identifier :=
  {mkId s!"{childTypeName.text}${methodName.text}${suffix}" with source := methodName.source}

/-- The non-`free` conditions of `cs`. A `free` (`ConditionMode.Assume`) condition is
    ASSUMED, not checked, so it is never a guarantee a caller may rely on — every place
    that turns a contract into an obligation (a dispatcher's conveyed posts, a Liskov
    pre/post checker) must drop the free ones first. -/
def nonFreeConditions (cs : List Condition) : List Condition :=
  cs.filter (fun c => c.mode.doesAssert)

/-- Shared by the dynamic-dispatch dispatcher (each branch calls a `$impl`) and the
    Liskov post-checker (calls the `$childspec` companion). The void case is left a bare
    call deliberately — block-wrapping for branch symmetry (a void heap-writer's
    `$heap`-threaded call) is the caller's concern. -/
def mkCallAssigningOutputs (src : FileRange) (callee : Identifier)
    (args : List StmtExprMd) (outputs : List Parameter) : StmtExprMd :=
  let call : StmtExprMd := ⟨ .Call none callee args [], src ⟩
  match outputs with
  | [] => call
  | outs => ⟨ .Assign (outs.map fun o => ⟨ .Local o.name, src ⟩) call, src ⟩

/-- Positional alignment map from a SOURCE procedure's parameter names to a TARGET
    procedure's, over inputs then outputs (outputs inserted last ⇒ they win a
    name collision). `zip` truncates to the shorter list, so on arity mismatch
    surplus source names are left UNMAPPED (a later unresolved reference fails loud
    rather than silently passing). Used to express one procedure's contract in
    terms of another's parameters (e.g. a parent method's contract over a child
    method's names, or an overrider's over a dispatcher's). -/
def alignParamMap (source target : Procedure) : Std.HashMap String Identifier :=
  (source.inputs.zip target.inputs ++ source.outputs.zip target.outputs).foldl
    (fun m st => m.insert st.1.name.text st.2.name) {}

/-- Rename free `.Var (.Local _)` references in an expression from a SOURCE
    procedure's parameter names to a TARGET procedure's (via `alignParamMap`).
    Argument order matters: the contract being rewritten belongs to `source` and
    is re-expressed in `target`'s names. Touches only local-variable leaves — never
    `.Var (.Field _)` receivers, type-level names, or structure. -/
def renameProcLocals (source target : Procedure) : StmtExprMd → StmtExprMd :=
  let ren := alignParamMap source target
  mapStmtExpr (fun n => match n.val with
    | .Var (.Local r) =>
      match ren.get? r.text with
      | some r' => { n with val := .Var (.Local r') }
      | none => n
    | _ => n)

def flattenCollapse (results : List StmtExprMd) (src : FileRange) : StmtExprMd :=
  match results with
  | [single] => single
  | many => ⟨.Block many none [] none, src⟩

def mapStmtExprFlattenGoR [Monad m]
    (pre : (e : StmtExprMd) → ((x : StmtExprMd) → sizeOf x < sizeOf e → Bool → m (List StmtExprMd)) →
      Bool → m (Option (List StmtExprMd)))
    (post : Bool → StmtExprMd → m (List StmtExprMd)) (used : Bool) (e : StmtExprMd) : m (List StmtExprMd) := do
  match ← pre e (fun x _ u => mapStmtExprFlattenGoR pre post u x) used with
  | some results => return results
  | none =>
  let source := e.source
  let rebuilt ← match _h : e.val with
  | .IfThenElse cond th el =>
    pure ⟨.IfThenElse (flattenCollapse (← mapStmtExprFlattenGoR pre post true cond) cond.source) (flattenCollapse (← mapStmtExprFlattenGoR pre post used th) th.source)
      (← el.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post used x) x.source)), source⟩
  | .Block stmts label invs dec =>
    let invs' ← invs.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post true x) x.source)
    let dec' ← dec.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post true x) x.source)
    let nested ← stmts.attach.mapIdxM fun i ⟨x, _⟩ => mapStmtExprFlattenGoR pre post (used && i + 1 == stmts.length) x
    pure ⟨.Block nested.flatten label invs' dec', source⟩
  | .While cond invs dec body postTest =>
    pure ⟨.While (flattenCollapse (← mapStmtExprFlattenGoR pre post true cond) cond.source)
      (← invs.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post true x) x.source))
      (← dec.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post true x) x.source))
      (flattenCollapse (← mapStmtExprFlattenGoR pre post false body) body.source) postTest, source⟩
  | .Return v =>
    pure ⟨.Return (← v.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post true x) x.source)), source⟩
  | .Yield => pure e
  | .Resume target v =>
    pure ⟨.Resume (flattenCollapse (← mapStmtExprFlattenGoR pre post true target) target.source)
      (← v.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post true x) x.source)), source⟩
  | .HasNext target =>
    pure ⟨.HasNext (flattenCollapse (← mapStmtExprFlattenGoR pre post true target) target.source), source⟩
  | .Assign targets value =>
    let targets' ← targets.attach.mapM fun ⟨v, _⟩ => do
      match (dependent := true) v with
      | ⟨.Field target fieldName, vs⟩ =>
        pure ⟨Variable.Field (flattenCollapse (← mapStmtExprFlattenGoR pre post true target) target.source) fieldName, vs⟩
      | ⟨.ArrayElement a i, vs⟩ =>
        pure ⟨Variable.ArrayElement (flattenCollapse (← mapStmtExprFlattenGoR pre post true a) a.source) (flattenCollapse (← mapStmtExprFlattenGoR pre post true i) i.source), vs⟩
      | ⟨.Local _, _⟩ | ⟨.Declare _, _⟩ | ⟨.Stack _, _⟩ => pure v
    pure ⟨.Assign targets' (flattenCollapse (← mapStmtExprFlattenGoR pre post true value) value.source), source⟩
  | .Var (.Field target fieldName) =>
    pure ⟨.Var (.Field (flattenCollapse (← mapStmtExprFlattenGoR pre post true target) target.source) fieldName), source⟩
  | .Var (.ArrayElement a i) =>
    pure ⟨.Var (.ArrayElement (flattenCollapse (← mapStmtExprFlattenGoR pre post true a) a.source) (flattenCollapse (← mapStmtExprFlattenGoR pre post true i) i.source)), source⟩
  | .NewArray t n => pure ⟨.NewArray t (flattenCollapse (← mapStmtExprFlattenGoR pre post true n) n.source), source⟩
  | .ArrayLength a => pure ⟨.ArrayLength (flattenCollapse (← mapStmtExprFlattenGoR pre post true a) a.source), source⟩
  | .IncrDecr mode op ⟨.ArrayElement a i, vs⟩ =>
    pure ⟨.IncrDecr mode op ⟨.ArrayElement (flattenCollapse (← mapStmtExprFlattenGoR pre post true a) a.source) (flattenCollapse (← mapStmtExprFlattenGoR pre post true i) i.source), vs⟩, source⟩
  | .CompoundAssign op ⟨.ArrayElement a i, vs⟩ rhs =>
    pure ⟨.CompoundAssign op ⟨.ArrayElement (flattenCollapse (← mapStmtExprFlattenGoR pre post true a) a.source) (flattenCollapse (← mapStmtExprFlattenGoR pre post true i) i.source), vs⟩ (flattenCollapse (← mapStmtExprFlattenGoR pre post true rhs) rhs.source), source⟩
  | .IncrDecr mode op ⟨.Field tgt fieldName, vs⟩ =>
    pure ⟨.IncrDecr mode op ⟨.Field (flattenCollapse (← mapStmtExprFlattenGoR pre post true tgt) tgt.source) fieldName, vs⟩, source⟩
  | .IncrDecr _ _ ⟨.Local _, _⟩ | .IncrDecr _ _ ⟨.Declare _, _⟩ | .IncrDecr _ _ ⟨.Stack _, _⟩ => pure e
  | .CompoundAssign op ⟨.Field tgt fieldName, vs⟩ rhs =>
    pure ⟨.CompoundAssign op ⟨.Field (flattenCollapse (← mapStmtExprFlattenGoR pre post true tgt) tgt.source) fieldName, vs⟩
      (flattenCollapse (← mapStmtExprFlattenGoR pre post true rhs) rhs.source), source⟩
  | .CompoundAssign op target rhs =>
    pure ⟨.CompoundAssign op target (flattenCollapse (← mapStmtExprFlattenGoR pre post true rhs) rhs.source), source⟩
  | .PureFieldUpdate target fieldName newValue =>
    pure ⟨.PureFieldUpdate (flattenCollapse (← mapStmtExprFlattenGoR pre post true target) target.source) fieldName
      (flattenCollapse (← mapStmtExprFlattenGoR pre post true newValue) newValue.source), source⟩
  | .Call receiver? callee args tyArgs =>
    pure ⟨.Call (← receiver?.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post true x) x.source)) callee
      (← args.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post true x) x.source)) tyArgs, source⟩
  | .ReferenceEquals lhs rhs =>
    pure ⟨.ReferenceEquals (flattenCollapse (← mapStmtExprFlattenGoR pre post true lhs) lhs.source) (flattenCollapse (← mapStmtExprFlattenGoR pre post true rhs) rhs.source), source⟩
  | .AsType target ty =>
    pure ⟨.AsType (flattenCollapse (← mapStmtExprFlattenGoR pre post true target) target.source) ty, source⟩
  | .IsType target ty =>
    pure ⟨.IsType (flattenCollapse (← mapStmtExprFlattenGoR pre post true target) target.source) ty, source⟩
  | .Quantifier mode param trigger body =>
    pure ⟨.Quantifier mode param (← trigger.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post true x) x.source))
      (flattenCollapse (← mapStmtExprFlattenGoR pre post true body) body.source), source⟩
  | .Assigned name => pure ⟨.Assigned (flattenCollapse (← mapStmtExprFlattenGoR pre post false name) name.source), source⟩
  | .Old value label? => pure ⟨.Old (flattenCollapse (← mapStmtExprFlattenGoR pre post true value) value.source) label?, source⟩
  | .OldGuarantee value => pure ⟨.OldGuarantee (flattenCollapse (← mapStmtExprFlattenGoR pre post true value) value.source), source⟩
  | .OldRelies value => pure ⟨.OldRelies (flattenCollapse (← mapStmtExprFlattenGoR pre post true value) value.source), source⟩
  | .Fresh value => pure ⟨.Fresh (flattenCollapse (← mapStmtExprFlattenGoR pre post true value) value.source), source⟩
  | .Assert cond summary checkOnly =>
    pure ⟨.Assert (flattenCollapse (← mapStmtExprFlattenGoR pre post true cond) cond.source)
      summary checkOnly, source⟩
  | .Assume cond => pure ⟨.Assume (flattenCollapse (← mapStmtExprFlattenGoR pre post true cond) cond.source), source⟩
  | .Throw value => pure ⟨.Throw (flattenCollapse (← mapStmtExprFlattenGoR pre post true value) value.source), source⟩
  | .Try body catches finally? =>
    pure ⟨.Try (flattenCollapse (← mapStmtExprFlattenGoR pre post false body) body.source)
      (← catches.attach.mapM fun ⟨c, _⟩ => do
        pure { c with
          predicate := (← c.predicate.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post true x) x.source))
          body := flattenCollapse (← mapStmtExprFlattenGoR pre post false c.body) c.body.source })
      (← finally?.attach.mapM fun ⟨x, _⟩ => do pure (flattenCollapse (← mapStmtExprFlattenGoR pre post false x) x.source)), source⟩
  | .ProveBy value proof =>
    pure ⟨.ProveBy (flattenCollapse (← mapStmtExprFlattenGoR pre post true value) value.source) (flattenCollapse (← mapStmtExprFlattenGoR pre post false proof) proof.source), source⟩
  | .ContractOf ty func => pure ⟨.ContractOf ty (flattenCollapse (← mapStmtExprFlattenGoR pre post true func) func.source), source⟩
  | .Goto _ _ | .LiteralInt _ | .LiteralBool _ | .LiteralString _ | .LiteralDecimal _ | .LiteralBv _ _
  | .Var (.Local _) | .Var (.Declare _) | .Var (.Stack _) | .New .. | .This | .Abstract | .All | .Hole ..
  | .Snapshot _ => pure e
  post used rebuilt
termination_by sizeOf e
decreasing_by
  all_goals (try (simp_wf; assumption))
  map_stmt_expr_decreasing e

def mapStmtExprFlattenGo [Monad m] (pre : Bool → StmtExprMd → m (Option (List StmtExprMd)))
    (post : Bool → StmtExprMd → m (List StmtExprMd)) (used : Bool) (e : StmtExprMd) : m (List StmtExprMd) :=
  mapStmtExprFlattenGoR (fun e _ u => pre u e) post used e

/--
Bottom-up monadic traversal where `post` returns a list of statements, and both
callbacks are told whether the node's *result is used* (`resultUsed`, threaded
exactly as in `mapStmtExprUsedM`).
- For `Block` nodes: each child is processed and the resulting lists are
  flattened into the block's statement list. Only the last statement is in value
  position (and only if the block itself is).
- For all other nodes: if `post` returns a single element, that element is used
  directly. If it returns multiple elements, they are wrapped in a new
  `Block none` (whose value is its last element) — so returning
  `[stmt, …, value]` in a *used* position yields a value-block, while the same
  list flattens into siblings in statement position.

`pre` works like in `mapStmtExprPrePostM`: returning `some` skips recursion.
-/
def mapStmtExprFlattenM [Monad m] (pre : Bool → StmtExprMd → m (Option (List StmtExprMd)))
    (post : Bool → StmtExprMd → m (List StmtExprMd)) (resultUsed : Bool) (expr : StmtExprMd) : m StmtExprMd := do
  return flattenCollapse (← mapStmtExprFlattenGo pre post resultUsed expr) expr.source

/-- Pure `resultUsed`-aware bottom-up traversal (see `mapStmtExprUsedM`). -/
def mapStmtExprUsed (f : Bool → StmtExprMd → StmtExprMd) (resultUsed : Bool) (expr : StmtExprMd) : StmtExprMd :=
  (mapStmtExprUsedM (m := Id) f resultUsed expr)

/-
Bottom-up monadic traversal with a pre-filter. Before recursing into a node's
children, `pre` is called. If `pre` returns `some result`, that result is used
directly (children are NOT recursed into). If `pre` returns `none`, normal
bottom-up recursion proceeds and `post` is applied after children are rebuilt.
-/
def mapStmtExprPrePostM [Monad m] (pre : StmtExprMd → m (Option StmtExprMd))
    (post : StmtExprMd → m StmtExprMd) (expr : StmtExprMd) : m StmtExprMd := do
  match ← pre expr with
  | some result => return result
  | none =>
  let source := expr.source
  let rebuilt ← match _h : expr.val with
  | .IfThenElse cond th el =>
    pure ⟨.IfThenElse (← mapStmtExprPrePostM pre post cond) (← mapStmtExprPrePostM pre post th)
      (← el.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e), source⟩
  | .Block stmts label invs dec =>
    let invs' ← invs.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e
    let dec' ← dec.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e
    pure ⟨.Block (← stmts.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e) label invs' dec',
      source⟩
  | .While cond invs dec body postTest =>
    pure ⟨.While (← mapStmtExprPrePostM pre post cond)
      (← invs.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e)
      (← dec.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e)
      (← mapStmtExprPrePostM pre post body) postTest, source⟩
  | .Return v =>
    pure ⟨.Return (← v.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e), source⟩
  | .Yield => pure expr
  | .Resume target v =>
    pure ⟨.Resume (← mapStmtExprPrePostM pre post target)
      (← v.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e), source⟩
  | .HasNext target =>
    pure ⟨.HasNext (← mapStmtExprPrePostM pre post target), source⟩
  | .Assign targets value =>
    let targets' ← targets.attach.mapM fun ⟨v, _⟩ => do
      match (dependent := true) v with
      | ⟨.Field target fieldName, vs⟩ =>
        pure ⟨Variable.Field (← mapStmtExprPrePostM pre post target) fieldName, vs⟩
      | ⟨.ArrayElement a i, vs⟩ =>
        pure ⟨Variable.ArrayElement (← mapStmtExprPrePostM pre post a) (← mapStmtExprPrePostM pre post i), vs⟩
      | ⟨.Local _, _⟩ | ⟨.Declare _, _⟩ | ⟨.Stack _, _⟩ => pure v
    pure ⟨.Assign targets' (← mapStmtExprPrePostM pre post value), source⟩
  | .Var (.Field target fieldName) =>
    pure ⟨.Var (.Field (← mapStmtExprPrePostM pre post target) fieldName), source⟩
  | .Var (.ArrayElement a i) =>
    pure ⟨.Var (.ArrayElement (← mapStmtExprPrePostM pre post a) (← mapStmtExprPrePostM pre post i)), source⟩
  | .NewArray t n => pure ⟨.NewArray t (← mapStmtExprPrePostM pre post n), source⟩
  | .ArrayLength a => pure ⟨.ArrayLength (← mapStmtExprPrePostM pre post a), source⟩
  | .CompoundAssign op ⟨.ArrayElement a i, vs⟩ rhs =>
    pure ⟨.CompoundAssign op ⟨.ArrayElement (← mapStmtExprPrePostM pre post a) (← mapStmtExprPrePostM pre post i), vs⟩ (← mapStmtExprPrePostM pre post rhs), source⟩
  | .IncrDecr mode op target => match (dependent := true) target with
    | ⟨.Field tgt fieldName, vs⟩ => pure ⟨.IncrDecr mode op ⟨.Field (← mapStmtExprPrePostM pre post tgt) fieldName, vs⟩, source⟩
    | ⟨.ArrayElement a i, vs⟩ => pure ⟨.IncrDecr mode op ⟨.ArrayElement (← mapStmtExprPrePostM pre post a) (← mapStmtExprPrePostM pre post i), vs⟩, source⟩
    | ⟨.Local _, _⟩
    | ⟨.Declare _, _⟩
    | ⟨.Stack _, _⟩ => pure expr
  -- `.CompoundAssign` carries an `rhs` that must be traversed even for Local/Declare targets.
  | .CompoundAssign op ⟨.Field tgt fieldName, vs⟩ rhs =>
    pure ⟨.CompoundAssign op ⟨.Field (← mapStmtExprPrePostM pre post tgt) fieldName, vs⟩
      (← mapStmtExprPrePostM pre post rhs), source⟩
  | .CompoundAssign op target rhs =>
    pure ⟨.CompoundAssign op target (← mapStmtExprPrePostM pre post rhs), source⟩

  | .PureFieldUpdate target fieldName newValue =>
    pure ⟨.PureFieldUpdate (← mapStmtExprPrePostM pre post target) fieldName (← mapStmtExprPrePostM pre post newValue), source⟩
  | .Call receiver? callee args tyArgs =>
    pure ⟨.Call (← receiver?.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e) callee
      (← args.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e) tyArgs, source⟩
  | .ReferenceEquals lhs rhs =>
    pure ⟨.ReferenceEquals (← mapStmtExprPrePostM pre post lhs) (← mapStmtExprPrePostM pre post rhs), source⟩
  | .AsType target ty =>
    pure ⟨.AsType (← mapStmtExprPrePostM pre post target) ty, source⟩
  | .IsType target ty =>
    pure ⟨.IsType (← mapStmtExprPrePostM pre post target) ty, source⟩
  | .Quantifier mode param trigger body =>
    pure ⟨.Quantifier mode param (← trigger.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e)
      (← mapStmtExprPrePostM pre post body), source⟩
  | .Assigned name =>
    pure ⟨.Assigned (← mapStmtExprPrePostM pre post name), source⟩
  | .Old value label? =>
    pure ⟨.Old (← mapStmtExprPrePostM pre post value) label?, source⟩
  | .OldGuarantee value =>
    pure ⟨.OldGuarantee (← mapStmtExprPrePostM pre post value), source⟩
  | .OldRelies value =>
    pure ⟨.OldRelies (← mapStmtExprPrePostM pre post value), source⟩
  | .Fresh value =>
    pure ⟨.Fresh (← mapStmtExprPrePostM pre post value), source⟩
  | .Assert cond summary checkOnly =>
    pure ⟨.Assert (← mapStmtExprPrePostM pre post cond) summary checkOnly, source⟩
  | .Assume cond =>
    pure ⟨.Assume (← mapStmtExprPrePostM pre post cond), source⟩
  | .Throw value =>
    pure ⟨.Throw (← mapStmtExprPrePostM pre post value), source⟩
  | .Try body catches finally? =>
    pure ⟨.Try (← mapStmtExprPrePostM pre post body)
      (← catches.attach.mapM fun ⟨c, _⟩ => do
        pure { c with
          predicate := (← c.predicate.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e)
          body := (← mapStmtExprPrePostM pre post c.body) })
      (← finally?.attach.mapM fun ⟨e, _⟩ => mapStmtExprPrePostM pre post e), source⟩
  | .ProveBy value proof =>
    pure ⟨.ProveBy (← mapStmtExprPrePostM pre post value) (← mapStmtExprPrePostM pre post proof), source⟩
  | .ContractOf ty func =>
    pure ⟨.ContractOf ty (← mapStmtExprPrePostM pre post func), source⟩
  -- Leaves: no StmtExprMd children.
  -- ⚠ If a new StmtExpr constructor with StmtExprMd children is added,
  -- it must get its own arm above; otherwise all passes will silently
  -- skip recursion into those children.
  | .Goto _ _ | .LiteralInt _ | .LiteralBool _ | .LiteralString _ | .LiteralDecimal _ | .LiteralBv _ _
  | .Var (.Local _) | .Var (.Declare _) | .Var (.Stack _) | .New .. | .This | .Abstract | .All | .Hole ..
  | .Snapshot _ => pure expr
  post rebuilt
termination_by sizeOf expr
decreasing_by map_stmt_expr_decreasing expr

/-! ## Read-only traversals

`foldStmtExprM` visits every `StmtExprMd` node (pre-order: a node is visited
before its children, children left-to-right) without rebuilding the tree, so the
caller can accumulate information in a monad. It is the read-only counterpart of
`mapStmtExprM`, implemented on top of `mapStmtExprPrePostM` so the child
enumeration lives in exactly one place.

Analysis passes that care about only a handful of constructors should
pattern-match those in their visitor and ignore the rest, instead of hand-rolling
a full structural recursion — which is pure boilerplate for the irrelevant
constructors and silently skips children if a new constructor is added. -/

/-- Visit every `StmtExprMd` node (pre-order), running `f` for its effect.

    Unlike a fold built on `mapStmtExprPrePostM`, this walks the tree directly
    without rebuilding it — no `StmtExprMd` nodes are reconstructed, so a
    read-only traversal allocates nothing beyond `f`'s own effects. The child
    enumeration mirrors `mapStmtExprPrePostM`; if a new `StmtExpr` constructor
    with `StmtExprMd` children is added, it needs an arm here as well. -/
def foldStmtExprM [Monad m] (f : StmtExprMd → m Unit) (expr : StmtExprMd) : m Unit := do
  f expr
  match _h : expr.val with
  | .IfThenElse cond th el =>
    foldStmtExprM f cond; foldStmtExprM f th
    el.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
  | .Block stmts _ invs dec =>
    invs.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
    dec.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
    stmts.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
  | .While cond invs dec body _ =>
    foldStmtExprM f cond
    invs.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
    dec.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
    foldStmtExprM f body
  | .Return v =>
    v.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
  | .Assign targets value =>
    targets.attach.forM fun ⟨v, _⟩ =>
      match v with
      | ⟨.Field target _, _⟩ => foldStmtExprM f target
      | ⟨.ArrayElement a i, _⟩ => do foldStmtExprM f a; foldStmtExprM f i
      | ⟨.Local _, _⟩ | ⟨.Declare _, _⟩ | ⟨.Stack _, _⟩ => pure ()
    foldStmtExprM f value
  | .Var (.Field target _) =>
    foldStmtExprM f target
  | .Var (.ArrayElement a i) => do foldStmtExprM f a; foldStmtExprM f i
  | .NewArray _ n => foldStmtExprM f n
  | .ArrayLength a => foldStmtExprM f a
  | .IncrDecr _ _ target => match (dependent := true) target with
    | ⟨.Field tgt _, _⟩ => foldStmtExprM f tgt
    | ⟨.ArrayElement a i, _⟩ => do foldStmtExprM f a; foldStmtExprM f i
    | ⟨.Local _, _⟩ | ⟨.Declare _, _⟩ | ⟨.Stack _, _⟩ => pure ()
  | .CompoundAssign _ target rhs =>
    (match target with
     | ⟨.Field tgt _, _⟩ => foldStmtExprM f tgt
     | ⟨.ArrayElement a i, _⟩ => do foldStmtExprM f a; foldStmtExprM f i
     | ⟨.Local _, _⟩ | ⟨.Declare _, _⟩ | ⟨.Stack _, _⟩ => pure ())
    foldStmtExprM f rhs
  | .PureFieldUpdate target _ newValue =>
    foldStmtExprM f target; foldStmtExprM f newValue
  | .Call receiver? _ args _ =>
    receiver?.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
    args.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
  | .ReferenceEquals lhs rhs =>
    foldStmtExprM f lhs; foldStmtExprM f rhs
  | .AsType target _ =>
    foldStmtExprM f target
  | .IsType target _ =>
    foldStmtExprM f target
  | .Quantifier _ _ trigger body =>
    trigger.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
    foldStmtExprM f body
  | .Assigned name =>
    foldStmtExprM f name
  | .Old value _ =>
    foldStmtExprM f value
  | .OldGuarantee value =>
    foldStmtExprM f value
  | .OldRelies value =>
    foldStmtExprM f value
  | .Fresh value =>
    foldStmtExprM f value
  | .Assert cond _ _ =>
    foldStmtExprM f cond
  | .Assume cond =>
    foldStmtExprM f cond
  | .Throw value =>
    foldStmtExprM f value
  | .Try body catches finally? =>
    foldStmtExprM f body
    catches.attach.forM fun ⟨c, _⟩ => do
      c.predicate.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
      foldStmtExprM f c.body
    finally?.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
  | .ProveBy value proof =>
    foldStmtExprM f value; foldStmtExprM f proof
  | .ContractOf _ func =>
    foldStmtExprM f func
  | .Resume target v =>
    foldStmtExprM f target
    v.attach.forM fun ⟨e, _⟩ => foldStmtExprM f e
  | .HasNext target =>
    foldStmtExprM f target
  -- Leaves: no StmtExprMd children.
  | .Yield
  | .Snapshot _
  | .Goto _ _ | .LiteralInt _ | .LiteralBool _ | .LiteralString _ | .LiteralDecimal _ | .LiteralBv _ _
  | .Var (.Local _) | .Var (.Declare _) | .Var (.Stack _) | .New .. | .This | .Abstract | .All | .Hole .. => pure ()
termination_by sizeOf expr
decreasing_by map_stmt_expr_decreasing expr

/-- Whether `e` contains a `Goto` back to the start of the block labelled `label`. -/
def jumpsBackTo (label : String) (e : StmtExprMd) : Bool :=
  let visit (n : StmtExprMd) : StateM Bool Unit :=
    match n.val with
    | .Goto l .blockStart => if l == label then set true else pure ()
    | _ => pure ()
  ((foldStmtExprM visit e).run false).2

/-- Prepend `stmts` to `body`, flattening an outer `Block` so the prepended
    statements become siblings of the body statements rather than a nested block.
    A block that is the target of a backward `Goto` is wrapped instead, since
    flattening would re-run `stmts` on every jump back to its start. A no-op
    when `stmts` is empty. -/
def prependStmts (stmts : List StmtExprMd) (body : StmtExprMd) : StmtExprMd :=
  if stmts.isEmpty then body else
  match body.val with
  | .Block bodyStmts label [] none =>
    if label.any (jumpsBackTo · body) then { body with val := .Block (stmts ++ [body]) none [] none }
    else { body with val := .Block (stmts ++ bodyStmts) label [] none }
  | _ => { body with val := .Block (stmts ++ [body]) none [] none }

/-- Pure accumulation over every node (pre-order, parent before children). -/
def foldStmtExpr {β : Type} (f : StmtExprMd → β → β) (init : β) (expr : StmtExprMd) : β :=
  (foldStmtExprM (m := StateM β) (fun e => modify (f e)) expr).run init |>.snd

/-- `true` iff `p` holds for at least one node in the tree. -/
def anyStmtExpr (p : StmtExprMd → Bool) (expr : StmtExprMd) : Bool :=
  foldStmtExpr (fun e acc => acc || p e) false expr

/-- Collect, in pre-order, the concatenation of `f` applied to every node. -/
def collectStmtExprList {β : Type} (f : StmtExprMd → List β) (expr : StmtExprMd) : List β :=
  foldStmtExpr (fun e acc => acc ++ f e) [] expr

/-- The variable names the node `e` itself binds: a `Declare`'s name, a quantifier's binder, a
    `catch` clause's binding. Not recursive -- the caller drives the walk (`foldStmtExpr`,
    `foldProcedureExprsM`), so one that already folds over nodes needs no second traversal.

    The arms follow the AST rather than a reachability argument: the forms that can bind are
    exactly those carrying a `Variable` (`.Assign`, `.IncrDecr`, `.CompoundAssign`, `.Var`), a
    `Parameter` (`.Quantifier`) or a `CatchClause` (`.Try`), which is what makes the wildcard
    safe -- a new constructor carrying one of those needs an arm. Hence two arms that never
    fire: `LaurelAST` forbids a `Declare` target on `.IncrDecr` and `.CompoundAssign`. A
    `Block` label is not a binding either, being a name in a different namespace. -/
def boundNamesOfNode (e : StmtExprMd) : List Identifier :=
  let ofVariable (v : Variable) : List Identifier :=
    match v with
    | .Declare param => [param.name]
    | .Local _ | .Field _ _ | .Stack _ | .ArrayElement .. => []
  match e.val with
  | .Assign targets _ => targets.flatMap (ofVariable ·.val)
  | .IncrDecr _ _ target | .CompoundAssign _ target _ => ofVariable target.val
  | .Var v => ofVariable v
  | .Quantifier _ param _ _ => [param.name]
  | .Try _ catches _ => catches.map (·.binding)
  | _ => []

/-- UniqueIds of the `.Local` variables `expr` assigns to, by plain assignment,
    `x++`/`x--` or compound assignment. A `.Field` target mutates the heap, not a
    local binding, and a `.Declare` target introduces a new local; neither can
    name a parameter. Targets without a `uniqueId` are skipped rather than
    guessed at by name. Shared by resolution's no-op-`old` analysis and
    `CopyMutatedInputs`, so both see the same set of assigned inputs. -/
def assignedLocalIds (expr : StmtExprMd) : Std.HashSet Nat :=
  foldStmtExpr (fun n acc =>
    let targets := match n.val with
      | .Assign targets _ => targets
      | .IncrDecr _ _ t => [t]
      | .CompoundAssign _ t _ => [t]
      | _ => []
    targets.foldl (fun acc t =>
      match t.val with
      | .Local name =>
        match name.uniqueId with
        | some uid => acc.insert uid
        | none => acc
      | _ => acc) acc) {} expr

/-- Every variable name bound anywhere in `expr`, regardless of scope -- the answer to "is this
    name in scope here?".

    A caller that *subtracts* bound names from another set wants a narrower list than this:
    there, every name counted is one more removed, so a binder that merely shadows an entry
    deletes it. -/
def boundNamesInStmtExpr (expr : StmtExprMd) : Std.HashSet String :=
  foldStmtExpr (fun e acc =>
    (boundNamesOfNode e).foldl (fun acc name => acc.insert name.text) acc) {} expr

def declaredIdentifiers (e : StmtExprMd) : List Identifier :=
  ((foldStmtExprM (m := StateM (List Identifier)) (fun n => do
    match n.val with
    | .Assign targets _ => modify (targets.filterMap (fun t => match t.val with
        | .Declare p => some p.name
        | _ => none) ++ ·)
    | .Var (.Declare p) => modify (p.name :: ·)
    | _ => pure ()) e).run []).2

def freshenDeclared (suffix : String) (e : StmtExprMd) : StmtExprMd :=
  let names := declaredIdentifiers e
  if names.isEmpty then e else
  let ids := names.filterMap (·.uniqueId)
  let untracked := (names.filter (·.uniqueId.isNone)).map (·.text)
  let declared (x : Identifier) : Bool :=
    (match x.uniqueId with
      | some id => ids.contains id
      | none => false) || untracked.contains x.text
  let rename (x : Identifier) : Identifier :=
    if declared x then { x with text := x.text ++ suffix, uniqueId := none } else x
  let renameVar (v : VariableMd) : VariableMd := match v.val with
    | .Declare p => ⟨.Declare { p with name := rename p.name }, v.source⟩
    | .Local x => ⟨.Local (rename x), v.source⟩
    | _ => v
  mapStmtExpr (fun n => match n.val with
    | .Var v => ⟨.Var (renameVar ⟨v, n.source⟩).val, n.source⟩
    | .Assign targets v => ⟨.Assign (targets.map renameVar) v, n.source⟩
    | _ => n) e

/-- Apply a monadic transformation to all procedure bodies. -/
@[expose]
def mapProcedureBodiesM [Monad m] (f : StmtExprMd → m StmtExprMd) (proc : Procedure) : m Procedure := do
  match proc.body with
  | .Transparent b => return { proc with body := .Transparent (← f b) }
  | .Opaque posts impl mods =>
    let posts' ← posts.mapM (·.mapM f)
    let impl' ← impl.mapM f
    -- Groups keep the documented order: postconditions, implementation, then the
    -- modifies entries — each group's targets before its guard.
    let mods' ← mods.mapM fun g => do
      let targets' ← g.targets.mapM f
      let guard' ← g.guard.mapM f
      pure { g with targets := targets', guard := guard' }
    return { proc with body := .Opaque posts' impl' mods' }
  | .Abstract posts => return { proc with body := .Abstract (← posts.mapM (·.mapM f)) }
  | .External => return proc

/-- Map procedure specification fields with separate transformations for
    proposition-valued fields (`preconditions`, a coroutine's `relies`/`guarantees`,
    `axioms`, and a `throwsOn` case's `ensures`) and unconstrained value fields
    (`decreases`, `invokeOn`, and a case's guard and frame targets). The body is
    intentionally excluded.

    A case's guard takes `mapValue` rather than `mapCondition` even though it is
    boolean: it is evaluated on entry, in the same position as a `decreases`, so a
    caller that treats conditions as postcondition-shaped (rewriting outputs, say)
    must not reach it. -/
def mapProcedureSpecificationsWithM [Monad m]
    (mapCondition mapValue : StmtExprMd → m StmtExprMd)
    (proc : Procedure) : m Procedure := do
  return { proc with
    preconditions := ← proc.preconditions.mapM (·.mapM mapCondition)
    contracts := proc.contracts.withClauses
      (relies := ← proc.relies.mapM (·.mapM mapCondition))
      (guarantees := ← proc.guarantees.mapM (·.mapM mapCondition))
    decreases := ← proc.decreases.mapM mapValue
    invokeOn := ← proc.invokeOn.mapM mapValue
    axioms := ← proc.axioms.mapM mapCondition
    throwsOn := ← proc.throwsOn.mapM (fun blk => do
      pure { blk with
        guard := ← mapValue blk.guard
        postconditions := ← blk.postconditions.mapM (·.mapM mapCondition)
        modifies := ← blk.modifies.mapM mapValue }) }

/-- Apply one monadic transformation to every expression-bearing specification
    field outside the procedure body. -/
def mapProcedureSpecificationsM [Monad m] (f : StmtExprMd → m StmtExprMd)
    (proc : Procedure) : m Procedure :=
  mapProcedureSpecificationsWithM f f proc

/-- Every expression-bearing specification field outside the procedure body, in the
    order `mapProcedureSpecificationsWithM` visits them. Collected by running that
    traversal, so what a pass reads of a specification is what one rewrites. -/
def procedureSpecificationExprs (proc : Procedure) : List StmtExprMd :=
  let collect (e : StmtExprMd) : StateM (List StmtExprMd) StmtExprMd := do
    modify (e :: ·)
    pure e
  ((mapProcedureSpecificationsM collect proc).run []).2.reverse

/-- Apply a monadic transformation to every `StmtExprMd` node in a procedure: the body
    and every specification field. -/
def mapProcedureM [Monad m] (f : StmtExprMd → m StmtExprMd) (proc : Procedure) : m Procedure := do
  let proc ← mapProcedureBodiesM f proc
  mapProcedureSpecificationsM f proc

/-- Visit every expression node in a procedure, the expressions in `mapProcedureM`'s
    order and each in pre-order. -/
def foldProcedureExprsM [Monad m] (f : StmtExprMd → m Unit) (proc : Procedure) : m Unit := do
  let _ ← mapProcedureM (fun e => do foldStmtExprM f e; pure e) proc

/-- Apply a monadic transformation to every procedure in a program — the
    top-level static procedures and static functions, and the instance procedures
    of composite types. The single place that knows where procedures live in a
    `LaurelProgram`, so passes don't each re-enumerate `staticProcedures`,
    `staticFunctions` and composite `instanceProcedures`. -/
def mapLaurelProgramProceduresM [Monad m] (f : Procedure → m Procedure) (program : LaurelProgram) : m LaurelProgram := do
  let staticProcedures ← program.staticProcedures.mapM f
  let staticFunctions ← program.staticFunctions.mapM f
  let types ← program.types.mapM fun td =>
    match td with
    | .Composite ct => return .Composite { ct with instanceProcedures := ← ct.instanceProcedures.mapM f }
    | other => pure other
  return { program with staticProcedures, staticFunctions, types }

/-- Pure variant of `mapLaurelProgramProceduresM`. -/
def mapLaurelProgramProcedures (f : Procedure → Procedure) (program : LaurelProgram) : LaurelProgram :=
  mapLaurelProgramProceduresM (m := Id) f program

/-- Apply a monadic transformation to procedure bodies in a program.
    Does **not** traverse preconditions, decreases, or invokeOn — use
    `mapProcedureM` directly if those are needed. -/
def mapLaurelProgramM [Monad m] (f : StmtExprMd → m StmtExprMd) (program : LaurelProgram) : m LaurelProgram := do
  return { program with
    staticProcedures := ← program.staticProcedures.mapM (mapProcedureBodiesM f)
    staticFunctions := ← program.staticFunctions.mapM (mapProcedureBodiesM f) }

/-- Apply a pure transformation to all `StmtExprMd` nodes in a program. -/
def mapLaurelProgram (f : StmtExprMd → StmtExprMd) (program : LaurelProgram) : LaurelProgram :=
  mapLaurelProgramM (m := Id) f program

/-- Apply `f` to every `StmtExprMd` node appearing *anywhere* in a program: every
    procedure (top-level static procedures and static functions, and composite
    instance procedures, via `mapProcedureM` — body, specification fields and
    coroutine clauses), the
    constraint and witness of constrained types, a composite's field
    initializers, constant initializers, and file-scope globals' initializers.
    `f` is applied per node in a bottom-up traversal (see `mapStmtExprM`).

    This is the expression analogue of `mapLaurelProgramHighTypesM`: the single place
    that knows where expressions live in a `LaurelProgram`, so passes that rewrite call
    sites (or any other node) don't each re-enumerate procedures, constrained
    types, and constants — and silently miss one. The list is exhaustive, which is
    what makes a `removes` declaration provable: a pass can only be shown to
    remove a node kind from the positions its walk reaches. -/
def mapLaurelProgramStmtExprM [Monad m] (f : StmtExprMd → m StmtExprMd) (program : LaurelProgram) : m LaurelProgram := do
  let mapExpr := mapStmtExprM f
  let program ← mapLaurelProgramProceduresM (mapProcedureM mapExpr) program
  let types ← program.types.mapM fun td => do
    match td with
    | .Constrained ct =>
      pure (.Constrained { ct with constraint := ← mapExpr ct.constraint, witness := ← mapExpr ct.witness })
    -- A composite's field initializers are ordinary expressions too; the
    -- instance procedures were already rewritten by `mapLaurelProgramProceduresM`.
    -- No source program reaches this arm today: a field declaration is a name
    -- and a type, with no initializer syntax. It is here so this walk really is
    -- every expression a `LaurelProgram` holds, which the `NodeKind` specifications
    -- depend on.
    | .Composite ct =>
      let fields ← ct.fields.mapM fun fld => do
        pure { fld with initializer := ← fld.initializer.mapM mapExpr }
      pure (.Composite { ct with fields })
    | other => pure other
  let constants ← program.constants.mapM fun c => do
    pure { c with initializer := ← c.initializer.mapM mapExpr }
  -- A file-scope global's initializer is an ordinary expression: without this it would
  -- be skipped by every program-wide expression rewrite.
  let staticFields ← program.staticFields.mapM fun field => do
    let initializer ← field.initializer.mapM mapExpr
    pure { field with initializer }
  let heapFields ← program.heapFields.mapM fun field => do
    let initializer ← field.initializer.mapM mapExpr
    pure { field with initializer }
  return { program with types, constants, staticFields, heapFields }

/-- Pure version of `mapLaurelProgramStmtExprM`. -/
def mapLaurelProgramStmtExpr (f : StmtExprMd → StmtExprMd) (program : LaurelProgram) : LaurelProgram :=
  mapLaurelProgramStmtExprM (m := Id) f program

/-! ## Type-annotation traversals

`mapStmtExprHighTypesM` and friends apply a `HighType → HighType` rewrite to
*every* type annotation reachable from a node / procedure / program, reusing
`mapStmtExprM` for the structural recursion. This is the single source of truth
for "rewrite all type references", so passes don't have to enumerate the
type-carrying constructors by hand (and silently miss one). The supplied `f` is
responsible for recursing into compound types (`TSet`/`TMap`/`Applied`/…). -/

/-- Rewrite the declared type carried by a `Variable` (only `Declare` carries one). -/
def mapVariableHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) (v : Variable) : m Variable := do
  match v with
  | .Declare param => pure (.Declare { param with type := ← param.type.mapM f })
  | .Stack t => pure (.Stack (← t.mapM f))
  | .Local _ | .Field _ _ | .ArrayElement .. => pure v

/--
Apply `f` to every `HighType` annotation carried *directly* by a single
`StmtExpr` node: local declarations (in `Var`, `Assign` targets, and `IncrDecr`
targets), quantifier binders, `AsType`/`IsType` type arguments, a generic
call's inferred type arguments, the type a `new` allocates, the element type of a
`new Array<T>(n)`, and typed `Hole`s. Does **not** recurse into child expressions — compose with
`mapStmtExprM` (see `mapStmtExprHighTypesM`) for a whole-tree traversal.
-/
def mapNodeHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) (expr : StmtExprMd) : m StmtExprMd := do
  let source := expr.source
  match expr.val with
  | .Var v => pure ⟨.Var (← mapVariableHighTypesM f v), source⟩
  | .Assign targets value =>
    let targets' ← targets.mapM (fun t => do pure (⟨← mapVariableHighTypesM f t.val, t.source⟩ : VariableMd))
    pure ⟨.Assign targets' value, source⟩
  | .IncrDecr mode op target =>
    pure ⟨.IncrDecr mode op ⟨← mapVariableHighTypesM f target.val, target.source⟩, source⟩
  | .CompoundAssign op target rhs =>
    pure ⟨.CompoundAssign op ⟨← mapVariableHighTypesM f target.val, target.source⟩ rhs, source⟩
  | .Quantifier mode param trigger body =>
    pure ⟨.Quantifier mode { param with type := ← f param.type } trigger body, source⟩
  -- A generic call's INFERRED type arguments are a type slot like any other, so every
  -- type-rewriting pass (alias expansion, heap boxing, constrained-type elimination) must see
  -- them. Omitting them leaves stale types in the tree, which also perturbs prelude
  -- name-reachability filtering and so the set of Core declarations emitted.
  | .Call receiver? callee args tyArgs =>
    pure ⟨.Call receiver? callee args (← tyArgs.mapM f), source⟩
  | .AsType target ty => pure ⟨.AsType target (← f ty), source⟩
  | .IsType target ty => pure ⟨.IsType target (← f ty), source⟩
  -- `f` sees the allocated type, and the `new` allocates what `f` returns, such as a monomorph
  -- `C$a1$int` without type arguments.
  | .New ref tyArgs =>
    match (← f (allocatedType ref tyArgs source)).val with
    | .Applied ⟨.UserDefined ref', _⟩ tyArgs' => pure ⟨.New ref' tyArgs', source⟩
    | .UserDefined ref' => pure ⟨.New ref' [], source⟩
    | _ => pure expr
  | .NewArray ty length => pure ⟨.NewArray (← f ty) length, source⟩
  | .Hole det (some ty) => pure ⟨.Hole det (some (← f ty)), source⟩
  | _ => pure expr

/-- Apply `f` to every `HighType` annotation appearing anywhere in a `StmtExprMd`. -/
def mapStmtExprHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) (expr : StmtExprMd) : m StmtExprMd :=
  mapStmtExprM (mapNodeHighTypesM f) expr

/-- Pure version of `mapStmtExprHighTypesM`. -/
def mapStmtExprHighTypes (f : HighTypeMd → HighTypeMd) (expr : StmtExprMd) : StmtExprMd :=
  mapStmtExprHighTypesM (m := Id) f expr

/-- Apply `f` to every `HighType` annotation in a procedure: parameter types,
    body, preconditions, decreases measure, auto-invocation trigger, axioms, the
    declared `throws` type, and a coroutine's `yields`/`resumes` bindings and
    `relies`/`guarantees` clauses. -/
def mapProcedureHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) (proc : Procedure) : m Procedure := do
  let mapExpr := mapStmtExprHighTypesM f
  let mapParam (p : Parameter) : m Parameter := do pure { p with type := ← f p.type }
  let proc ← mapProcedureBodiesM mapExpr proc
  let proc := { proc with
    inputs := ← proc.inputs.mapM mapParam
    outputs := ← proc.outputs.mapM mapParam
    throwsType := ← proc.throwsType.mapM f
    contracts := proc.contracts.withClauses
      (yields := ← proc.yields.mapM mapParam) (resumes := ← proc.resumes.mapM mapParam) }
  mapProcedureSpecificationsM mapExpr proc

def mapDatatypeHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) (dt : DatatypeDefinition) :
    m DatatypeDefinition := do
  pure { dt with
    constructors := ← dt.constructors.mapM (fun ctor => do
      pure { ctor with args := ← ctor.args.mapM (fun p => do pure { p with type := ← f p.type }) }) }

/-- Apply `f` to a field's declared type and (optional) initializer. -/
def mapFieldHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) (fld : Field) : m Field := do
  pure { fld with type := ← f fld.type,
                  initializer := ← fld.initializer.mapM (mapStmtExprHighTypesM f) }

/-- Apply `f` to every `HighType` annotation in a type definition: composite
    parents, fields (initializers included) and instance procedures, constrained
    base/constraint/witness, datatype constructor argument types, and alias targets. -/
def mapTypeDefinitionHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) (td : TypeDefinition) : m TypeDefinition := do
  match td with
  | .Composite ct =>
    pure (.Composite { ct with
      extending := ← ct.extending.mapM f
      fields := ← ct.fields.mapM (mapFieldHighTypesM f)
      instanceProcedures := ← ct.instanceProcedures.mapM (mapProcedureHighTypesM f) })
  | .Constrained ct =>
    pure (.Constrained { ct with
      base := ← f ct.base
      constraint := ← mapStmtExprHighTypesM f ct.constraint
      witness := ← mapStmtExprHighTypesM f ct.witness })
  | .Datatype dt => pure (.Datatype (← mapDatatypeHighTypesM f dt))
  | .Alias ta => pure (.Alias { ta with target := ← f ta.target })
  | .Opaque ot => pure (.Opaque ot)

/-- Apply `f` to a constant's declared type and (optional) initializer. -/
def mapConstantHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) (c : Constant) : m Constant := do
  pure { c with type := ← f c.type, initializer := ← c.initializer.mapM (mapStmtExprHighTypesM f) }

/-- Apply `f` to every `HighType` annotation anywhere in a program: static
    procedures and functions, static fields, type definitions, and constants. -/
def mapLaurelProgramHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) (program : LaurelProgram) : m LaurelProgram := do
  return { program with
    staticProcedures := ← program.staticProcedures.mapM (mapProcedureHighTypesM f)
    staticFunctions := ← program.staticFunctions.mapM (mapProcedureHighTypesM f)
    staticFields := ← program.staticFields.mapM (mapFieldHighTypesM f)
    heapFields := ← program.heapFields.mapM fun hf => do
      pure { hf with toField := ← mapFieldHighTypesM f hf.toField }
    types := ← program.types.mapM (mapTypeDefinitionHighTypesM f)
    constants := ← program.constants.mapM (mapConstantHighTypesM f) }

/-- Pure version of `mapLaurelProgramHighTypesM`. -/
def mapLaurelProgramHighTypes (f : HighTypeMd → HighTypeMd) (program : LaurelProgram) : LaurelProgram :=
  mapLaurelProgramHighTypesM (m := Id) f program

def mapOrderedDeclProceduresM [Monad m] (f : Procedure → m Procedure) : OrderedDecl → m OrderedDecl
  | .funcs funcs isRecursive => return .funcs (← funcs.mapM f) isRecursive
  | .procedure proc => return .procedure (← f proc)
  | other => pure other

/-- Lift a `LaurelProgram` walk and an `OrderedDecl` walk to every IR. A `Core` program holds no
    Laurel syntax, so it is returned unchanged. -/
def Program.mapM [Monad m] (laurel : LaurelProgram → m LaurelProgram)
    (decl : OrderedDecl → m OrderedDecl) : Program → m Program
  | .Unordered p => return .Unordered (← laurel p)
  | .Ordered (.WithLaurelTypes p) => return .Ordered (.WithLaurelTypes { p with decls := ← p.decls.mapM decl })
  | .Ordered (.Core p) => pure (.Ordered (.Core p))

def mapProgramProceduresM [Monad m] (f : Procedure → m Procedure) : Program → m Program :=
  Program.mapM (mapLaurelProgramProceduresM f) (mapOrderedDeclProceduresM f)

def mapProgramProcedures (f : Procedure → Procedure) (program : Program) : Program :=
  mapProgramProceduresM (m := Id) f program

def mapProgramM [Monad m] (f : StmtExprMd → m StmtExprMd) : Program → m Program
  | .Unordered p => return .Unordered (← mapLaurelProgramM f p)
  | program => mapProgramProceduresM (mapProcedureBodiesM f) program

def mapProgram (f : StmtExprMd → StmtExprMd) (program : Program) : Program :=
  mapProgramM (m := Id) f program

def mapConstantStmtExprM [Monad m] (f : StmtExprMd → m StmtExprMd) (c : Constant) : m Constant := do
  pure { c with initializer := ← c.initializer.mapM (mapStmtExprM f) }

def mapOrderedDeclStmtExprM [Monad m] (f : StmtExprMd → m StmtExprMd) : OrderedDecl → m OrderedDecl
  | .constant c => return .constant (← mapConstantStmtExprM f c)
  | decl => mapOrderedDeclProceduresM (mapProcedureM (mapStmtExprM f)) decl

def mapProgramStmtExprM [Monad m] (f : StmtExprMd → m StmtExprMd) : Program → m Program :=
  Program.mapM (mapLaurelProgramStmtExprM f) (mapOrderedDeclStmtExprM f)

def mapProgramStmtExpr (f : StmtExprMd → StmtExprMd) (program : Program) : Program :=
  mapProgramStmtExprM (m := Id) f program

def mapOrderedDeclHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) : OrderedDecl → m OrderedDecl
  | .funcs funcs isRecursive => return .funcs (← funcs.mapM (mapProcedureHighTypesM f)) isRecursive
  | .procedure proc => return .procedure (← mapProcedureHighTypesM f proc)
  | .datatypes dts => return .datatypes (← dts.mapM (mapDatatypeHighTypesM f))
  | .opaqueType ot => pure (.opaqueType ot)
  | .constant c => return .constant (← mapConstantHighTypesM f c)

def mapProgramHighTypesM [Monad m] (f : HighTypeMd → m HighTypeMd) : Program → m Program :=
  Program.mapM (mapLaurelProgramHighTypesM f) (mapOrderedDeclHighTypesM f)

def mapProgramHighTypes (f : HighTypeMd → HighTypeMd) (program : Program) : Program :=
  mapProgramHighTypesM (m := Id) f program

end -- public section

/-! ## Build-time traversal-coverage check

TODO: derive `mapStmtExprUsedM` (and the other traversal helpers) from the AST
type with a deriving command, at which point this check becomes obsolete and
should be deleted together with the hand-written traversal it guards.

`mapStmtExprM` is the single point through which every pass recurses into the
AST, so the one structural invariant the passes rely on is that it descends into
*every* `StmtExprMd` child of *every* constructor. The match above is exhaustive
(no wildcard), so adding a constructor already forces a decision there — but a
constructor that *carries* children could still be parked in the leaf arm
(`pure expr`) and compile, silently skipping recursion. That is the bug class
this check rules out at build time.

For each constructor we build a representative with a sentinel literal in every
`StmtExprMd` child position and run it through `mapStmtExprM` in a counting
monad. If the traversal reaches fewer sentinels than were placed — because the
constructor is treated as a leaf, or an arm forgets a child — the `#eval` below
throws and `lake build` fails.

Maintenance: a new constructor makes `covCtorKey` non-exhaustive (a compile
error), and the completeness assertion fails until a probe with a fresh key is
added to `covProbes`. Keep the placed-sentinel count in each probe in sync with
the number of `StmtExprMd` children. The check uses `mapStmtExprM` itself, so it
is a coverage test of the traversal, not an independent re-implementation of it.
-/

private def covSentinelText : String := "§MAP_STMT_EXPR_COVERAGE_SENTINEL§"
private def covSyntheticSource : FileRange :=
  { file := .file "StrataLaurel/Implementation/MapStmtExpr.lean", range := SourceRange.none }
private def covId (s : String) : Identifier := ⟨s, none, covSyntheticSource⟩
private def covS : StmtExprMd := ⟨.LiteralString covSentinelText, covSyntheticSource⟩
private def covMd (e : StmtExpr) : StmtExprMd := ⟨e, covSyntheticSource⟩
private def covVmd (v : Variable) : VariableMd := ⟨v, covSyntheticSource⟩
private def covTy : HighTypeMd := ⟨.TInt, covSyntheticSource⟩
private def covParam : Parameter := { name := covId "p", type := ⟨.TInt, covSyntheticSource⟩ }

/-- A distinct key per `StmtExpr` constructor. Exhaustive (no wildcard): a new
    constructor forces an entry here, and then the completeness assertion in the
    `#eval` below forces a matching probe in `covProbes`. -/
private def covCtorKey : StmtExpr → Nat
  | .IfThenElse ..    => 0
  | .Block ..         => 1
  | .While ..         => 2
  | .Goto ..          => 3
  | .Return ..        => 4
  | .LiteralInt ..    => 5
  | .LiteralBool ..   => 6
  | .LiteralString .. => 7
  | .LiteralDecimal .. => 8
  | .Var ..           => 9
  | .Assign ..        => 10
  | .PureFieldUpdate .. => 11
  | .Call ..         => 12
  | .New ..           => 13
  | .This             => 14
  | .ReferenceEquals .. => 15
  | .AsType ..        => 16
  | .IsType ..        => 17
  | .Quantifier ..    => 19
  | .Assigned ..      => 20
  | .Old ..           => 21
  | .Fresh ..         => 22
  | .Assert ..        => 23
  | .Assume ..        => 24
  | .ProveBy ..       => 25
  | .ContractOf ..    => 26
  | .Abstract         => 27
  | .All              => 28
  | .Hole ..          => 29
  | .LiteralBv ..     => 30
  | .IncrDecr ..      => 31
  | .CompoundAssign .. => 32
  | .Yield            => 33
  | .Resume ..        => 34
  | .HasNext ..       => 35
  | .OldGuarantee ..  => 36
  | .OldRelies ..     => 37
  | .Throw ..         => 38
  | .Try ..           => 39
  | .Snapshot ..      => 40
  | .NewArray ..      => 41
  | .ArrayLength ..   => 42

/-- The total number of `StmtExpr` constructors. Bump this when adding one. -/
private def covCtorCount : Nat := 42

/-- One representative per constructor, paired with the number of sentinels it
    places in `StmtExprMd` child positions. -/
private def covProbes : List (StmtExprMd × Nat) := [
  (covMd (.IfThenElse covS covS (some covS)), 3),
  (covMd (.Block [covS, covS] (some "blk") [covS] (some covS)), 4),
  (covMd (.While covS [covS] (some covS) covS false), 4),
  (covMd (.Return [covS, covS]), 2),
  (covMd (.Goto "blk" .blockStart), 0),
  (covMd (.LiteralInt 0), 0),
  (covMd (.LiteralBool true), 0),
  (covMd (.LiteralString "x"), 0),
  (covMd (.LiteralDecimal ⟨0, 0⟩), 0),
  (covMd (.Var (.Field covS (covId "f"))), 1),
  (covMd (.Assign [covVmd (.Field covS (covId "f"))] covS), 2),
  (covMd (.PureFieldUpdate covS (covId "f") covS), 2),
  (covMd (.New (covId "r")), 0),
  (covMd .This, 0),
  (covMd (.ReferenceEquals covS covS), 2),
  (covMd (.AsType covS covTy), 1),
  (covMd (.IsType covS covTy), 1),
  (covMd (.Call (some covS) (covId "c") [covS, covS] []), 3),
  (covMd (.Quantifier .Forall covParam (some covS) covS), 2),
  (covMd (.Assigned covS), 1),
  (covMd (.Old covS), 1),
  (covMd (.Fresh covS), 1),
  (covMd (.Assert covS none false), 1),
  (covMd (.Assume covS), 1),
  (covMd (.ProveBy covS covS), 2),
  (covMd (.ContractOf .Reads covS), 1),
  (covMd .Abstract, 0),
  (covMd .All, 0),
  (covMd (.Hole true none), 0),
  (covMd (.LiteralBv 0 0), 0),
  -- `.Field` target so the probe exercises the one `StmtExprMd` child position
  -- `IncrDecr` can carry; a `.Local` target places 0 sentinels and the check
  -- would pass vacuously.
  (covMd (.IncrDecr .Pre .Incr (covVmd (.Field covS (covId "x")))), 1),
  (covMd (.CompoundAssign .Add (covVmd (.Field covS (covId "x"))) covS), 2),
  (covMd .Yield, 0),
  (covMd (.NewArray covTy covS), 1),
  (covMd (.Var (.ArrayElement covS covS)), 2),
  (covMd (.Assign [covVmd (.ArrayElement covS covS)] covS), 3),
  (covMd (.IncrDecr .Pre .Incr (covVmd (.ArrayElement covS covS))), 2),
  (covMd (.CompoundAssign .Add (covVmd (.ArrayElement covS covS)) covS), 3),
  (covMd (.ArrayLength covS), 1),
  -- `Resume target (some value)` places two sentinels (both `StmtExprMd` children).
  (covMd (.Resume covS (some covS)), 2),
  (covMd (.HasNext covS), 1),
  (covMd (.OldGuarantee covS), 1),
  (covMd (.OldRelies covS), 1),
  (covMd (.Throw covS), 1),
  -- A guarded `catch` clause and a `finally` arm, so the probe covers every
  -- `StmtExprMd` position a `try` can carry: body, guard, handler, finally. A
  -- probe without them would leave those arms unchecked.
  (covMd (.Try covS [{ binding := covId "e", predicate := some covS, body := covS }] (some covS)), 4),
  (covMd (.Snapshot (covId "h")), 0)
]

/-- How many sentinels `mapStmtExprM` actually reaches when traversing `e`. -/
private def covReached (e : StmtExprMd) : Nat :=
  (mapStmtExprM (m := StateM Nat)
    (fun n => do
      match n.val with
      | .LiteralString s => if s == covSentinelText then modify (· + 1)
      | _ => pure ()
      pure n) e |>.run 0).2

-- Completeness: every constructor has exactly one probe. A new constructor makes
-- `covCtorKey` non-exhaustive (compile error) and then fails this check until a
-- probe with a fresh key and the right child count is added to `covProbes`.
-- Coverage: `mapStmtExprM` reaches every sentinel placed in a child position. A
-- constructor with children that is parked in the leaf arm (or an arm that drops
-- a child) reaches fewer sentinels than were placed and fails here. Both checks
-- run when this module is elaborated, so a violation fails `lake build`.
#eval (do
  let keys := covProbes.map (fun p => covCtorKey p.1.val)
  unless keys.eraseDups.length == covCtorCount do
    throw <| IO.userError
      s!"mapStmtExprM coverage: probes cover {keys.eraseDups.length} distinct \
         constructors, expected {covCtorCount}; add a probe for the new constructor."
  for (node, placed) in covProbes do
    let reached := covReached node
    unless reached == placed do
      throw <| IO.userError
        s!"mapStmtExprM coverage: constructor with covCtorKey {covCtorKey node.val} has \
           {placed} StmtExpr child slot(s) but the traversal reached {reached}; give it a \
           recursing arm in mapStmtExprM rather than leaving it in the leaf arm."
  : IO Unit)

end Strata.Laurel
