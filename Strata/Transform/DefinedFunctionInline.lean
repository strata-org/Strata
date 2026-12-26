/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.Languages.Core.Factory
public import Strata.Transform.DefInlineRewrite

/-! # Inlining of defined functions

A call of a *defined function* (a function the program declares with a body, not one of Core's
built-in functions) is replaced by the function's body with the actual arguments, inlined
first, substituted for the formals, and the result is inlined again (`inlineExpr`). A call is
inlined only when the function is monomorphic, has no precondition (inlining would drop the
obligation it gives at the call), its parameters and result are `int` or `bool`, its formals
are distinct,
its body has no binder, ground operator annotations, reads only its formals, each annotated with
its formal's type, type checks at the result type, and reads every formal at a position whose
type is forced to be the formal's type (`forcedB`), and the call's operator carries the
function's type (`fnProblem`); any other call of a defined function fails closed, and so do a
defined function that is not fully applied, unfoldings that add more than `inlineBudget`
nodes to a procedure in all (the result could grow exponentially with the depth of the calls),
and a defined function on a cycle of the call graph of the functions the procedure reaches
(`cycleProblem`).

The statements, specification clauses and axioms of a procedure are inlined expression by
expression (`inlineBlock`, `inlineChecks`, `inlineDecl`), so no call of a defined function is
left in them. One budget is threaded through all of them (`InlineM`): each expression is
charged to what the ones before it left. An axiom or a `distinct` declaration before the
procedure that it cannot observe, whose user operators are all unreachable from the procedure
(`reachable`: through the bodies of defined functions and the axioms that mention a reachable
operator), is kept as it is, its calls included (`inlineDecl`); no declaration is dropped, so
the satisfiability of the axioms is unchanged. Function and type declarations are kept, so the
factory the procedure sees is unchanged.

`inlineProcedure` assembles these steps for the procedure of a program: it computes the
operators the procedure reaches, rejects a cycle among them, inlines the procedure's body and
specification and the declarations before it, and replaces the procedure. The functions the
datatype declarations generate (`datatypeFnNames`: eliminators, constructors, testers and
destructors) are not defined functions there: their calls are kept as they are
(`withoutBodies`). An axiom or a `distinct` declaration the procedure observes is inlined like
the procedure, so a call in it that cannot be inlined (of a recursive function, or under a
quantifier) makes the procedure fail, even when the procedure itself calls no such function.

No pipeline phase of Strata runs this pass. Its consumer is an internal back end, which
verifies a procedure that calls defined functions through its inlined form and carries the
verdicts back to the procedure by a correctness proof of its own. This module is that
inliner's copy in Strata; no theorem here proves it correct.

Key definitions (in `Core.DefinedFunctionInline`): `inlineExpr`, `inlineTopM`, `inlineTop`,
`inlineBlock`, `reachable`, `inlineDecl`, `inlineProcedure`. -/

public section

namespace Core.DefinedFunctionInline

open Lambda Core Imperative

/-! ## Conditions on inlined functions -/

/-- No abstraction, quantifier or bound variable occurs in `e`. -/
@[expose] def binderFree : Expression.Expr → Bool
  | .abs .. | .quant .. | .bvar .. => false
  | .app _ f a => binderFree f && binderFree a
  | .ite _ c t e => binderFree c && binderFree t && binderFree e
  | .eq _ a b => binderFree a && binderFree b
  | _ => true

/-- The type every typing gives an application spine headed by an operator with a type
    annotation, whatever its arguments: the annotation with one argument type removed per
    argument. -/
@[expose] def spineTy? : Expression.Expr → Option LMonoTy
  | .op _ _ (some t) => some t
  | .app _ f _ => match spineTy? f with
    | some (.tcons "arrow" [_, t]) => some t
    | _ => none
  | _ => none

/-- The domain of a function type. -/
@[expose] def domOf? : Option LMonoTy → Option LMonoTy
  | some (.tcons "arrow" [a, _]) => some a
  | _ => none

/-- The variable `x` occurs in `e` at a position whose type is forced to be `τ` in every typing
    of `e`: as the argument of an application spine headed by an annotated operator whose next
    argument type is `τ`, or as the condition of an `if`, at `τ = bool`. -/
@[expose] def forcedB (x : CoreIdent) (τ : LMonoTy) : Expression.Expr → Bool
  | .app _ f a =>
    (match a with
      | .read _ y _ => y == x && domOf? (spineTy? f) == some τ
      | _ => false) || forcedB x τ f || forcedB x τ a
  | .ite _ c t e =>
    (match c with
      | .read _ y _ => y == x && τ == .bool
      | _ => false) || forcedB x τ c || forcedB x τ t || forcedB x τ e
  | .eq _ a b => forcedB x τ a || forcedB x τ b
  | _ => false

/-- A user function: not one of Core's built-in functions. -/
@[expose] def isUserFn (name : String) : Bool := (Core.Factory[name]?).isNone

/-- Why the defined function `fn` with body `b`, called through an operator annotated `ty`,
    cannot be inlined, if it cannot. -/
@[expose] def fnProblem (ty : Option LMonoTy) (fn : LFunc CoreLParams) (b : Expression.Expr) :
    Option String :=
  let n := fn.name.name
  if !fn.typeArgs.isEmpty then some s!"unsupported: function {n} is polymorphic"
  else if !fn.preconditions.isEmpty then some s!"unsupported: function {n} has preconditions"
  else if !(fn.output :: fn.inputs.map Prod.snd).all (fun t => t == .int || t == .bool) then
    some s!"unsupported: function {n} has a parameter or result outside int and bool"
  else if !decide fn.inputs.keys.Nodup then
    some s!"unsupported: function {n} has two parameters with the same name"
  else if !(binderFree b && Core.DefInline.annGround b) then
    some s!"unsupported: the body of function {n} has a binder or a polymorphic operator"
  else if !(LExpr.LExpr.getVars b).all (· ∈ fn.inputs.keys) then
    some s!"unsupported: the body of function {n} reads a variable that is not a parameter"
  else if !(LExpr.freeVars b).all (fun (x, t) =>
      t.isSome && t == Map.find? (fn.inputs.keys.zip (fn.inputs.map Prod.snd)) x) then
    some s!"unsupported: the body of function {n} reads a parameter at another type"
  else if LExpr.typeCheck [] b != some fn.output then
    some s!"unsupported: the body of function {n} does not type check at its result type"
  else if !fn.inputs.all (fun (x, τ) => forcedB x τ b) then
    some s!"unsupported: function {n} does not read every parameter at its type"
  else if ty != some (LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd)) then
    some s!"unsupported: a call of function {n} without its type"
  else none

/-- What `inlineExpr` does at the root of an expression: unfold a call of a defined function
    whose body is `b`, binding its formals to the arguments by `sub`, fail, or descend into the
    parts. -/
inductive RootStep where
  | unfold (b : Expression.Expr) (sub : List (CoreIdent × Expression.Expr))
  | fail (m : String)
  | descend

/-- `inlineExpr`'s step at the root of `e` under the factory `fac`. -/
@[expose] def rootStep (fac : Lambda.Factory CoreLParams) (e : Expression.Expr) : RootStep :=
  match fac.callOfLFunc e with
  | some (.op _ o ty, args, fn) =>
    match fn.body with
    | some b =>
      if isUserFn o.name then
        match fnProblem ty fn b with
        | some m => .fail m
        | none => .unfold b (fn.inputs.keys.zip args)
      else .descend
    | none => .descend
  | _ => .descend

/-- The number of nodes (`Lambda.LExpr.size`) by which the unfoldings may grow a procedure in
    all, its statements, specification clauses and the declarations it observes together
    (`inlineProcedure`), or an expression inlined on its own (`inlineTop`), and so the number of
    unfoldings. Each unfolding is charged what it adds, the size of its result minus the size of
    the call it replaces, and at least 1. So the result has at most `inlineBudget` nodes more
    than the input, an argument already in the input is charged only for its new copies, and
    there are at most `inlineBudget` unfoldings, each costing time linear in the size of the
    inlined body, not of its arguments. Without it a body that reads a parameter twice copies
    its argument twice, and the result grows exponentially with the depth of the calls. -/
@[expose] def inlineBudget : Nat := 100000

/-- The failure of `inlineExpr` when the unfoldings exceed their budget. -/
@[expose] def budgetError : String :=
  s!"unsupported: inlining adds more than {inlineBudget} nodes or unfoldings"

/-- An expression with its size (`Lambda.LExpr.size`) and the sizes of the arguments of its
    application spine, the first argument first (empty when they are not known). -/
structure Sized where
  expr : Expression.Expr
  size : Nat
  argSizes : List Nat

/-- The number of occurrences of the variable `x` in `e`. -/
@[expose] def fvarCount (x : CoreIdent) : Expression.Expr → Nat
  | .read _ y _ => if y == x then 1 else 0
  | .app _ f a => fvarCount x f + fvarCount x a
  | .eq _ a b => fvarCount x a + fvarCount x b
  | .ite _ c t f => fvarCount x c + fvarCount x t + fvarCount x f
  | .abs _ _ _ b => fvarCount x b
  | .quant _ _ _ _ tr b => fvarCount x tr + fvarCount x b
  | _ => 0

/-- The calls of defined functions in `e` inlined, bottom up: the parts of `e` first, and a
    call once its arguments are inlined, by inlining the function's body over its formals and
    then substituting the inlined arguments for them. No inlined argument is walked again: the
    size of the result is computed from the size of the inlined body, the number of times it
    reads each formal and the sizes of the arguments. `fuel` bounds the nesting of unfoldings
    in the bodies, not the nesting of calls in arguments. The unfoldings are charged at most
    `budget` in all (`inlineBudget`); the result comes with the budget left. -/
@[expose] def inlineExpr (fac : Lambda.Factory CoreLParams) (fuel budget : Nat)
    (e : Expression.Expr) : Except String (Sized × Nat) := do
  let (e', b) ← match e with
    | .app m f a => do
      let (f, b) ← inlineExpr fac fuel budget f
      let (a, b) ← inlineExpr fac fuel b a
      pure (⟨.app m f.expr a.expr, 1 + f.size + a.size, f.argSizes ++ [a.size]⟩, b)
    | .eq m a c => do
      let (a, b) ← inlineExpr fac fuel budget a
      let (c, b) ← inlineExpr fac fuel b c
      pure (⟨.eq m a.expr c.expr, 1 + a.size + c.size, []⟩, b)
    | .ite m c t f => do
      let (c, b) ← inlineExpr fac fuel budget c
      let (t, b) ← inlineExpr fac fuel b t
      let (f, b) ← inlineExpr fac fuel b f
      pure (⟨.ite m c.expr t.expr f.expr, 1 + c.size + t.size + f.size, []⟩, b)
    | e => pure (⟨e, Lambda.LExpr.size _ e, []⟩, budget)
  match rootStep fac e'.expr with
  | .fail m => .error m
  | .descend => pure (e', b)
  | .unfold body sub =>
    match fuel with
    | 0 => .error "unsupported: calls of defined functions nested too deep to inline"
    | k + 1 =>
      if b = 0 then .error budgetError
      else do
      let (bI, b') ← inlineExpr fac k (b - 1) body
      let sizes := if e'.argSizes.length == sub.length then e'.argSizes
        else sub.map fun (_, a) => Lambda.LExpr.size _ a
      let size := bI.size +
        ((sub.zip sizes).map fun ((x, _), s) => fvarCount x bI.expr * (s - 1)).sum
      -- What the unfolding adds beyond what inlining the body was charged, less the 1 charged
      -- before it.
      let grow := (size - e'.size) - (bI.size - Lambda.LExpr.size _ body) - 1
      if b' < grow then .error budgetError
      else pure (⟨bI.expr.substFvars sub, size, []⟩, b' - grow)
termination_by (fuel, sizeOf e)

/-- Whether `e` calls a defined function of `fac`: whether an operator of `e`, its triggers
    included, is a user function with a body in `fac`. The walk stops at the first one. -/
@[expose] def hasDefCall (fac : Lambda.Factory CoreLParams) : Expression.Expr → Bool
  | .op _ o _ => isUserFn o.name && (fac[o.name]?).any (·.body.isSome)
  | .app _ f a | .eq _ f a => hasDefCall fac f || hasDefCall fac a
  | .ite _ c t f => hasDefCall fac c || hasDefCall fac t || hasDefCall fac f
  | .abs _ _ _ b => hasDefCall fac b
  | .quant _ _ _ _ tr b => hasDefCall fac tr || hasDefCall fac b
  | _ => false

/-- The depth of nested unfoldings `inlineTop` allows: of a call in the body a call unfolds
    into, not of a call in the argument of another, which is inlined first. -/
@[expose] def inlineFuel : Nat := 256

/-- A computation that inlines within a budget it shares with the computations after it: the
    state is the part of the budget (`inlineBudget`) left. -/
abbrev InlineM := StateT Nat (Except String)

/-- `e` with its calls of defined functions inlined, charged to the budget in the state: `e`
    itself, at no charge, when it calls none, else, for a binder-free `e` with ground operator
    annotations, `inlineExpr` within `inlineFuel` and the budget left, which it then leaves with
    what `inlineExpr` did not use. It fails if a call is left (a defined function that is not
    fully applied). -/
@[expose] def inlineTopM (fac : Lambda.Factory CoreLParams) (e : Expression.Expr) :
    InlineM Expression.Expr := do
  if !hasDefCall fac e then return e
  else if binderFree e && Core.DefInline.annGround e then
    let (s, b) ← inlineExpr fac inlineFuel (← get) e
    set b
    if hasDefCall fac s.expr then
      throw "unsupported: a defined function that is not fully applied"
    else return s.expr
  else throw "unsupported: a call of a defined function under a binder"

/-- `e` with its calls of defined functions inlined on its own: `inlineTopM` with the whole
    `inlineBudget`. -/
@[expose] def inlineTop (fac : Lambda.Factory CoreLParams) (e : Expression.Expr) :
    Except String Expression.Expr :=
  (inlineTopM fac e).run' inlineBudget

/-! ## Statements

Every function here inlines the expressions of its input in syntax order, each charged to the
budget the ones before it left (`InlineM`), so the budget bounds the growth of all of them
together. -/

/-- A deterministic condition or right-hand side with its calls inlined. -/
@[expose] def inlineGuard (fac : Lambda.Factory CoreLParams) :
    ExprOrNondet Expression → InlineM (ExprOrNondet Expression)
  | .det e => return .det (← inlineTopM fac e)
  | .nondet => return .nondet

/-- A base command with its calls inlined. -/
@[expose] def inlineCmd (fac : Lambda.Factory CoreLParams) :
    Cmd Expression → InlineM (Cmd Expression)
  | .init x ty e md => return .init x ty (← inlineGuard fac e) md
  | .set x e md => return .set x (← inlineGuard fac e) md
  | .assert l e md => return .assert l (← inlineTopM fac e) md
  | .check l e md => return .check l (← inlineTopM fac e) md
  | .assume l e md => return .assume l (← inlineTopM fac e) md
  | .cover l e md => return .cover l (← inlineTopM fac e) md

mutual
/-- A statement with the calls of its conditions, right-hand sides, invariants and loop
    measures inlined. A procedure call fails. -/
@[expose] def inlineStmt (fac : Lambda.Factory CoreLParams) : Statement → InlineM Statement
  | .cmd (.cmd c) => return .cmd (.cmd (← inlineCmd fac c))
  | .cmd (.call ..) => throw "unsupported: inlining in a procedure with calls"
  | .block l ss md => return .block l (← inlineBlock fac ss) md
  | .ite g tss ess md =>
    return .ite (← inlineGuard fac g) (← inlineBlock fac tss) (← inlineBlock fac ess) md
  | .loop g m invs body md =>
    return .loop (← inlineGuard fac g) (← m.mapM (inlineTopM fac)) (← inlineInvs fac invs)
      (← inlineBlock fac body) md
  | .exit l md => return .exit l md

/-- `inlineStmt` on a statement list. -/
@[expose] def inlineBlock (fac : Lambda.Factory CoreLParams) : Statements → InlineM Statements
  | [] => return []
  | s :: ss => return (← inlineStmt fac s) :: (← inlineBlock fac ss)

/-- Labeled invariants with their calls inlined. -/
@[expose] def inlineInvs (fac : Lambda.Factory CoreLParams) :
    List (String × Expression.Expr) → InlineM (List (String × Expression.Expr))
  | [] => return []
  | (l, e) :: r => return (l, ← inlineTopM fac e) :: (← inlineInvs fac r)
end

/-- Specification clauses with their calls inlined. -/
@[expose] def inlineChecks (fac : Lambda.Factory CoreLParams) :
    ListMap CoreLabel Procedure.Check → InlineM (ListMap CoreLabel Procedure.Check)
  | [] => return []
  | (l, c) :: r =>
    return (l, { c with expr := ← inlineTopM fac c.expr }) :: (← inlineChecks fac r)

/-! ## Reachability and the call graph -/

/-- The names of the user operators of `e`, its triggers included, in syntax order, in front of
    `acc`. -/
@[expose] def userOpsOnto : Expression.Expr → List String → List String
  | .op _ o _, acc => if isUserFn o.name then o.name :: acc else acc
  | .app _ f a, acc | .eq _ f a, acc => userOpsOnto f (userOpsOnto a acc)
  | .ite _ c t f, acc => userOpsOnto c (userOpsOnto t (userOpsOnto f acc))
  | .abs _ _ _ b, acc => userOpsOnto b acc
  | .quant _ _ _ _ tr b, acc => userOpsOnto tr (userOpsOnto b acc)
  | _, acc => acc

/-- The user operators `e` names, in syntax order. -/
@[expose] def userOps (e : Expression.Expr) : List String := userOpsOnto e []

/-- The user operators of a deterministic condition or right-hand side, in front of `acc`. -/
@[expose] def guardUserOpsOnto : ExprOrNondet Expression → List String → List String
  | .det e, acc => userOpsOnto e acc
  | .nondet, acc => acc

mutual
/-- The user operators of a statement, its loop measures and invariants and the inputs of a
    procedure call included, in syntax order, in front of `acc`. -/
@[expose] def stmtUserOpsOnto : Statement → List String → List String
  | .cmd (.cmd (.init _ _ e _)), acc | .cmd (.cmd (.set _ e _)), acc => guardUserOpsOnto e acc
  | .cmd (.cmd (.event _ _ e _)), acc => userOpsOnto e acc
  | .cmd (.call _ _ args _), acc => (Calls.getInputExprs args).foldr userOpsOnto acc
  | .block _ ss _, acc => blockUserOpsOnto ss acc
  | .ite g tss ess _, acc => guardUserOpsOnto g (blockUserOpsOnto tss (blockUserOpsOnto ess acc))
  | .loop g m invs body _, acc =>
    guardUserOpsOnto g <| m.elim id userOpsOnto <|
      invs.foldr (fun inv r => userOpsOnto inv.2 r) (blockUserOpsOnto body acc)
  | .exit _ _, acc => acc

/-- `stmtUserOpsOnto` on a statement list. -/
@[expose] def blockUserOpsOnto : Statements → List String → List String
  | [], acc => acc
  | s :: ss, acc => stmtUserOpsOnto s (blockUserOpsOnto ss acc)
end

/-- The user operators of a statement list, its loop measures and invariants included, in
    syntax order. -/
@[expose] def blockUserOps (ss : Statements) : List String := blockUserOpsOnto ss []

/-- The user operators of the body and the specification of `proc`. -/
@[expose] def procUserOps (proc : Procedure) : List String :=
  (match proc.body with | .structured ss _ => blockUserOps ss | _ => []) ++
    (proc.spec.preconditions.toList ++ proc.spec.postconditions.toList).flatMap
      fun (_, c) => userOps c.expr

/-- The user operators of a declaration's axioms or `distinct` expressions. -/
@[expose] def declUserOps : Decl → List String
  | .ax a _ => userOps a.e
  | .distinct _ es _ => es.flatMap userOps
  | _ => []

/-- The user operators the body of the defined function `n` of `fac` names. -/
@[expose] def bodyOps (fac : Lambda.Factory CoreLParams) (n : String) : List String :=
  match fac[n]? with
  | some fn => (fn.body.map userOps).getD []
  | none => []

/-- `f` applied to `r` at most `fuel` times, stopping at the first application that leaves the
    length of the list unchanged (and returning the list before it). -/
@[expose] def iterLen (f : List String → List String) : Nat → List String → List String
  | 0, r => r
  | k + 1, r => let r' := f r; if r'.length == r.length then r else iterLen f k r'

/-- The operators reachable from `seed`: closed under the bodies of defined functions and under
    the user operators of every declaration of `ds` that names a reachable operator. -/
@[expose] def reachable (fac : Lambda.Factory CoreLParams) (ds : List Decl) (seed : List String) :
    List String :=
  let step (r : List String) : List String :=
    (r ++ r.flatMap (bodyOps fac) ++
      ds.flatMap fun d => if (declUserOps d).any r.contains then declUserOps d else []).eraseDups
  iterLen step (fac.toArray.size + ds.length + 2) seed.eraseDups

/-- A defined function among `ns` on a cycle of the call graph of `fac`'s defined functions, or
    marked recursive, if there is one: the functions are removed one by one once every callee is
    removed, and whatever remains is on a cycle or calls one. -/
@[expose] def cycleProblem (fac : Lambda.Factory CoreLParams) (ns : List String) : Option String :=
  let defs := ns.filter fun n => (fac[n]?).any (·.body.isSome)
  if let some n := defs.find? fun n => (fac[n]?).any (·.isRecursive) then
    some s!"unsupported: function {n} is recursive"
  else
    let rest := iterLen (fun live => live.filter fun n => (bodyOps fac n).any live.contains)
      (defs.length + 1) defs
    rest.head?.map fun n => s!"unsupported: function {n} is recursive"

/-! ## Programs -/

/-- Whether a declaration with the user operators `ops` names one, none of them in `reach`: then
    the procedure cannot observe it. -/
@[expose] def unobserved (reach ops : List String) : Bool :=
  !ops.isEmpty && !ops.any reach.contains

/-- A declaration before the procedure with its calls inlined: an axiom or a `distinct`
    declaration gets its calls inlined, unless the procedure cannot observe it (`unobserved`);
    then it is kept as it is. It is never dropped or replaced by `true`: an axiom over operators
    the procedure cannot reach can still be unsatisfiable, with them or with the other axioms, and
    dropping it could change the verdict of a `cover` or make a vacuously valid assertion fail. -/
@[expose] def inlineDecl (fac : Lambda.Factory CoreLParams) (reach : List String) :
    Decl → InlineM Decl
  | .ax a md =>
    if unobserved reach (userOps a.e) then return .ax a md
    else return .ax { a with e := ← inlineTopM fac a.e } md
  | .distinct n es md =>
    if unobserved reach (es.flatMap userOps) then return .distinct n es md
    else return .distinct n (← es.mapM (inlineTopM fac)) md
  | d => return d

/-- The names of the functions the datatype declarations of `ds` generate
    (`Lambda.MutualDatatype.generatedFuncNames`: the eliminators, constructors, testers and
    destructors of `Lambda.genBlockFactory`). -/
@[expose] def datatypeFnNames (ds : List Decl) : Std.HashSet String :=
  .ofList <| ds.flatMap fun
    | .type (.data block) _ => Lambda.MutualDatatype.generatedFuncNames block
    | _ => []

/-- `fac` with the bodies of the functions named in `ns` dropped, so that inlining over it keeps
    their calls as they are. -/
@[expose] def withoutBodies (fac : Lambda.Factory CoreLParams) (ns : Std.HashSet String) :
    Lambda.Factory CoreLParams :=
  fac.map (fun fn => if ns.contains fn.name.name then { fn with body := none } else fn)
    fun fn => by split <;> rfl

/-- A declaration at or after the procedure named `f`: the procedure replaced by `procI`. -/
@[expose] def replaceProc (f : String) (procI : Procedure) : Decl → Decl
  | .proc q md => if q.header.name.name == f then .proc procI md else .proc q md
  | d => d

/-- **The program `p` with the calls of defined functions of its procedure named `f` inlined.**
    Over the factory before the procedure (`Program.factoryBeforeProcedure`), the operators
    the procedure reaches (`reachable` from `procUserOps`, through the declarations before it)
    must lie on no cycle (`cycleProblem`); then the body (`inlineBlock`), the specification
    clauses (`inlineChecks`) and the declarations before the procedure (`inlineDecl` with those
    operators) are inlined, in this order, within one `inlineBudget` for all of them, and the
    procedure is replaced (`replaceProc`). The result is `p`
    itself when the procedure reaches no defined function, and an error when `p` has no
    procedure `f`, the procedure has no structured body, or a step fails. -/
@[expose] def inlineProcedure (p : Program) (f : String) : Except String Program := do
  let some proc := p.findProcByString? f | .error s!"unsupported: no procedure {f}"
  let before := p.declsBeforeProcedure f
  let fac := withoutBodies (p.factoryBeforeProcedure f) (datatypeFnNames before)
  let reach := reachable fac before (procUserOps proc)
  if !reach.any fun n => (fac[n]?).any (·.body.isSome) then return p
  if let some m := cycleProblem fac reach then .error m
  let .structured ss opq := proc.body | .error s!"unsupported: procedure {f} has no structured body"
  let ((ssI, pres, posts, before'), _) ← (do
      let ssI ← inlineBlock fac ss
      let pres ← inlineChecks fac proc.spec.preconditions
      let posts ← inlineChecks fac proc.spec.postconditions
      return (ssI, pres, posts, ← before.mapM (inlineDecl fac reach))).run inlineBudget
  let procI : Procedure := { proc with
    spec := { proc.spec with preconditions := pres, postconditions := posts },
    body := .structured ssI opq }
  return { p with decls := before' ++ (p.decls.drop before.length).map (replaceProc f procI) }

end Core.DefinedFunctionInline

end
