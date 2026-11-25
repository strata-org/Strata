/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.Languages.Core.Factory

/-! # Well-formed quantifier triggers

A trigger is the list of pattern groups a quantifier hands the SMT solver for
instantiation; the SMT encoder emits one `:pattern` attribute per group. A
multi-variable quantifier `forall x, y :: { p } e` is a run of nested quantifiers
of the same kind in which only the innermost one carries the trigger, and the
trigger is meant for all of them.

The SMT encoder drops every ill-formed trigger group (`filterTriggers`) and counts the
drops from each obligation's formulas, so no program fails because of an ill-formed trigger
group; a trigger must still type-check like any other expression. The quantifier keeps its
other groups, or has no trigger when none is left, and the solver then picks its own.
Dropping a group changes how a solver instantiates the quantifier, not what the formula
means.

The quantifiers are judged as written, with each pattern in beta-normal form. Each group
of a trigger, taken over the run of bound variables it is written for,

- mentions every bound variable of the run in at least one of its patterns,
- has no pattern that is a bare variable, bound or free,
- has no pattern that contains a binder, a quantifier or a lambda: SMT-LIB patterns
  are binder-free terms, and
- has no pattern whose SMT encoding contains an if-then-else or a Boolean connective
  (`&&`, `||`, `==>`, a `!` below the root, and the operators the encoder emits as one:
  truncating division and remainder, and the bit-vector checks for signed-division and
  unsigned-negation overflow).

The first rule says what matching a group has to do: assign every variable the body is
instantiated at. The second is what solvers need of a pattern, a term to match on; the
SMT-LIB standard does not state it. For the last, z3 ignores such a pattern with a warning
and cvc5 never matches it, and keeps its own triggers off while the group is there; a `!` at
the root is kept, since cvc5 matches it against a negated literal. Equality and arithmetic in
a pattern are kept.

A pattern may call a function that has a body. SMT-LIB allows it, but how a solver uses
such a pattern is solver-specific: z3 expands the definition inside the pattern, so
`{ incr(x) }` with `incr(x) { x }` becomes the bare `x` and z3 rejects the query. The
encoder emits each non-recursive function with a body as a `define-fun`, other than the
testers a datatype generates, which it emits as SMT-LIB testers, so the
bare-variable, binder, connective and mention rules also apply to each group with those definitions
expanded. Each function's body is expanded once, the first time a pattern calls such a
function, so a call costs the size of its expansion, not the size of the tree of calls behind
it. A group with a
pattern whose expansion, or the expansion of a part of it, has more than 10,000 nodes, or
that takes more than 100,000 units of work to expand, is judged as written only. -/

namespace Core

public section

open Lambda
open Std (Format format)

/-- The patterns of one trigger group, a `TriggerGroup.addTrigger` spine ending in
    an operator (`TriggerGroup.empty`), read as the SMT encoder reads it. `none` for
    any other shape. -/
private def triggerGroupTerms? : Expression.Expr → Option (List Expression.Expr)
  | .op _ _ _ => some []
  | .app _ (.app _ (.op _ opId _) t) rest =>
    match TriggerOpKind.ofString? opId.name with
    | some .AddTrigger => (triggerGroupTerms? rest).map (t :: ·)
    | _ => none
  | _ => none

/-- The groups of a `Triggers.addGroup` spine ending in an operator
    (`Triggers.empty`) or in `LExpr.noTrigger`, read as the SMT encoder reads it.
    `none` for any other shape. -/
private def triggerSpineGroups? : Expression.Expr → Option (List (List Expression.Expr))
  | .bvar _ _ => some []
  | .op _ _ _ => some []
  | .app _ (.app _ (.op _ opId _) g) rest =>
    match TriggerOpKind.ofString? opId.name with
    | some .AddGroup => do
      let terms ← triggerGroupTerms? g
      let groups ← triggerSpineGroups? rest
      pure (terms :: groups)
    | _ => none
  | _ => none

/-- Is `tr` written as a trigger list: `LExpr.noTrigger`, `Triggers.empty`,
    `TriggerGroup.empty` or a `Triggers.addGroup` application? Any other
    expression is a single pattern forming a single group; the SMT encoder decides the
    same way. The trigger operators are matched by name: `MonomorphizeFunctions` never
    copies them (`isTriggerMetaOp`). -/
def isTriggerListExpr : Expression.Expr → Bool
  | .bvar _ _ => true
  | .op _ opId _ =>
    match TriggerOpKind.ofString? opId.name with
    | some .EmptyTriggers | some .EmptyGroup => true
    | _ => false
  | .app _ (.app _ (.op _ opId _) _) _ =>
    match TriggerOpKind.ofString? opId.name with
    | some .AddGroup => true
    | _ => false
  | _ => false

/-- The pattern groups of a quantifier's trigger `tr`, as the SMT encoder emits
    them: none for `LExpr.noTrigger` and `Triggers.empty`, one per
    `Triggers.addGroup`, and a single one-pattern group for an expression that is
    not a trigger list. `none` for a trigger list of any other shape, which
    `filterTriggers` drops whole. -/
def triggerGroups? (tr : Expression.Expr) : Option (List (List Expression.Expr)) :=
  if isTriggerListExpr tr then
    -- A spine lists the last group, and the last pattern of a group, first.
    (triggerSpineGroups? tr).map fun gs => (gs.map List.reverse).reverse
  else some [[tr]]

/-- How the bound variable with de Bruijn index `i` is named in a message, given
    the names of the enclosing binders, innermost first. -/
private def boundVarName (scope : List String) (i : Nat) : String :=
  match scope[i]? with
  | some n => if n.isEmpty then s!"#{i}" else n
  | none => s!"#{i}"

/-- `t` with each loose bound variable replaced by a free variable that carries its
    binder's name, for printing in a message. -/
private def withBinderNames (scope : List String) (t : Expression.Expr) : Expression.Expr :=
  (List.range scope.length).foldl
    (fun t i => LExpr.varOpen i (⟨boundVarName scope i, ()⟩, none) t) t

/-- What the trigger rules need to know about the functions the SMT encoder emits: the
    non-recursive functions with a body other than those a datatype generates, which it emits
    as `define-fun`s, with their bodies in beta-normal form, and each such body with the calls
    in it expanded. -/
structure SMTTriggerContext where
  /-- Keyed by function name. -/
  defined : Std.HashMap String Function := {}
  /-- The body of each function of `defined` with its calls expanded (`expandDefinedSized`) and its
      number of nodes, its parameters left free; `none` when the expansion is too large. A
      function whose expanded body applies one of its parameters has no entry: substituting an
      argument for that parameter can make a new call. Nor has a function past the first
      `expansionMemoLimit` nodes stored. Computed when a pattern first calls a function of
      `defined`. -/
  expanded : Thunk (Std.HashMap String (Option (Expression.Expr × Nat))) := .pure {}
  deriving Inhabited

instance : Repr SMTTriggerContext where
  reprPrec c _ := f!"\{ defined := {repr c.defined.keys} }"

/-- The body of the function of `defined` that `e` calls with all its arguments, the name of
    the function, and the substitution of the arguments for its parameters; `none` if `e` is
    not such a call. -/
private def definedCall? (defined : Std.HashMap String Function) (e : Expression.Expr) :
    Option (String × Expression.Expr × List (Expression.Ident × Expression.Expr)) :=
  match Lambda.getLFuncCall e with
  | (.op _ o _, args) =>
    defined[o.name]?.bind fun f =>
      f.body.bind fun body =>
        if args.length == f.inputs.length then some (o.name, body, f.inputs.keys.zip args)
        else none
  | _ => none

/-- The number of nodes of `e` with each free variable of `sm` replaced by an expression of
    the given size, computed without building the result. -/
private def substSize (sm : List (Expression.Ident × Nat)) :
    Expression.Expr → Nat
  | .read _ n _ => ((sm.find? (·.1 == n)).map (·.2)).getD 1
  | .abs _ _ _ body => 1 + substSize sm body
  | .quant _ _ _ _ _ body => 1 + substSize sm body
  | .app _ e₁ e₂ => 1 + substSize sm e₁ + substSize sm e₂
  | .ite _ c t f => 1 + substSize sm c + substSize sm t + substSize sm f
  | .eq _ e₁ e₂ => 1 + substSize sm e₁ + substSize sm e₂
  | .const .. | .op .. | .bvar .. => 1

/-- The number of nodes past which the expansion of a pattern is too large to judge. A
    function that calls the one before it twice squares the expansion of a pattern. -/
private def expansionSizeLimit : Nat := 10000

/-- The work past which expanding a pattern, or a function body, costs too much to judge it:
    the nodes it visits plus the nodes the expanded calls build. -/
private def expansionWorkLimit : Nat := 100000

/-- The number of nodes past which `SMTTriggerContext.ofFunctions` stores no more expanded
    bodies; a call to a function with no stored body expands that body at the call. -/
private def expansionMemoLimit : Nat := 1000000

/-- `e` as an SMT solver reads it once it expands each `define-fun`: every call to a
    function of `defined` replaced by the function's body, repeatedly, and its number of
    nodes. `none` when the expansion, or an expansion of a part of it, has more than
    `expansionSizeLimit` nodes, when it costs more than `expansionWorkLimit`, or when calls
    nest more deeply than `defined` has functions. One pass expands the arguments of a call
    before the call. A call to a function of `expanded` substitutes its arguments into the
    function's expanded body, which is not walked again; any other call substitutes them into
    the body and expands the result. The size of each expanded call is computed before the
    call is built, so no expansion larger than the limit is built. -/
private def expandDefinedSized (defined : Std.HashMap String Function)
    (expanded : Std.HashMap String (Option (Expression.Expr × Nat))) (e : Expression.Expr) :
    Option (Expression.Expr × Nat) :=
  (go defined.size e).run' expansionWorkLimit
where
  /-- Charge `n` units of work, or fail when fewer are left. -/
  charge (n : Nat) : StateT Nat Option Unit := do
    let left ← get
    if n > left then failure
    set (left - n)
  /-- `e` with its calls expanded, and its number of nodes. `fuel` bounds how deeply
      expansions nest; the state is the work left. -/
  go (fuel : Nat) (e : Expression.Expr) : StateT Nat Option (Expression.Expr × Nat) := do
    charge 1
    let (e', n) ← match e with
      | .app m fn arg => do
        let (fn, n₁) ← go fuel fn
        let (arg, n₂) ← go fuel arg
        pure (.app m fn arg, 1 + n₁ + n₂)
      | .ite m c t f => do
        let (c, n₁) ← go fuel c
        let (t, n₂) ← go fuel t
        let (f, n₃) ← go fuel f
        pure (.ite m c t f, 1 + n₁ + n₂ + n₃)
      | .eq m e₁ e₂ => do
        let (e₁, n₁) ← go fuel e₁
        let (e₂, n₂) ← go fuel e₂
        pure (.eq m e₁ e₂, 1 + n₁ + n₂)
      | e => pure (e, LExpr.size _ e)
    if n > expansionSizeLimit then failure
    match definedCall? defined e', fuel with
    | none, _ => pure (e', n)
    | some _, 0 => failure
    | some (name, body, sm), fuel' + 1 =>
      let sizes := sm.map fun (x, a) => (x, LExpr.size _ a)
      match expanded[name]? with
      | some none => failure
      | some (some (expandedBody, _)) =>
        let cost := substSize sizes expandedBody
        if cost > expansionSizeLimit then failure
        charge cost
        pure (LExpr.substFvarsLifting expandedBody sm, cost)
      | none =>
        let cost := substSize sizes body
        if cost > expansionSizeLimit then failure
        charge cost
        go fuel' (LExpr.substFvarsLifting body sm)
  termination_by (fuel, sizeOf e)

/-- `expandDefinedSized` in beta-normal form, without the size; `e` itself when it calls no
    function of `ctx.defined`. -/
private def expandDefined (ctx : SMTTriggerContext) (e : Expression.Expr) :
    Option Expression.Expr :=
  if LExpr.Traversal.anySubterm (fun | .op _ o _ => ctx.defined.contains o.name | _ => false) e
  then (expandDefinedSized ctx.defined ctx.expanded.get e).map (LExpr.betaReduceRedexes ·.1)
  else some e

/-- Does the body of `f` apply one of `f`'s parameters? -/
private def appliesParameter (f : Function) (body : Expression.Expr) : Bool :=
  let params := f.inputs.keys
  LExpr.Traversal.anySubterm (fun e => match e with
    | .app _ (.read _ p _) _ => params.contains p
    | _ => false) body

/-- The functions of `fns` that the SMT encoder emits as `define-fun`s, with their bodies in
    beta-normal form so that a call a redex hides is expanded too, and their bodies expanded
    once, in the order of `fns`: a function's body is expanded with the expansions of the
    functions before it. The functions named in `native`, which the encoder emits as SMT-LIB
    datatype operations, are left out. -/
def SMTTriggerContext.ofFunctions (fns : List Function) (native : Std.HashSet String := {}) :
    SMTTriggerContext :=
  let defined : Std.HashMap String Function := fns.foldl (init := {}) fun m fn =>
    if fn.body.isSome && !fn.isRecursive && !native.contains fn.name.name then
      m.insert fn.name.name { fn with body := fn.body.map LExpr.betaReduceRedexes }
    else m
  let expanded := Thunk.mk fun _ =>
    (fns.foldl (init := (({} : Std.HashMap String (Option (Expression.Expr × Nat))), 0))
      fun (memo, stored) fn =>
        if stored > expansionMemoLimit then (memo, stored) else
        match defined[fn.name.name]? with
        | some f => match f.body with
          | some body => match expandDefinedSized defined memo body with
            | some (eb, n) =>
              if appliesParameter f eb then (memo, stored)
              else (memo.insert fn.name.name (some (eb, n)), stored + n)
            | none => (memo.insert fn.name.name none, stored)
          | none => (memo, stored)
        | none => (memo, stored)).1
  { defined, expanded }

/-- The names of the functions the datatypes of `tf` generate (`genBlockFactory`), which the
    SMT encoder emits as SMT-LIB datatype operations. -/
private def datatypeFuncNames (tf : @Lambda.TypeFactory CoreLParams.IDMeta) : Std.HashSet String :=
  tf.foldl (init := {}) fun s block => block.generatedFuncNames.foldl (·.insert ·) s

/-- `SMTTriggerContext.ofFunctions` of the functions of `F`, leaving out those the datatypes of
    `tf` generate. -/
def SMTTriggerContext.ofFactory (F : @Lambda.Factory CoreLParams)
    (tf : @Lambda.TypeFactory CoreLParams.IDMeta := #[]) : SMTTriggerContext :=
  .ofFunctions (F.toArray.toList.map (·.toFunc)) (datatypeFuncNames tf)

/-- `SMTTriggerContext.ofFunctions` of the functions `p` declares at the top level; functions
    declared inside procedures are not included. -/
def SMTTriggerContext.ofProgram (p : Program) : SMTTriggerContext :=
  .ofFunctions (p.decls.flatMap fun | .func fn _ => [fn] | .recFuncBlock fs _ => fs | _ => [])

/-- Does `e` contain a binder, a quantifier or a lambda? -/
private def hasBinder (e : Expression.Expr) : Bool :=
  LExpr.hasAbs e || LExpr.hasQuant e

/-- Is `o` Core's `Bool.Not`, as the SMT encoder reads it? Only a function Core declares is
    such an operator, as in the encoder (`isNameInFactory`). -/
private def isNotOp (o : Expression.Ident) : Bool :=
  CoreOp.ofString? o.name == some (.bool .Not) && isNameInFactory o.name

/-- Does the SMT encoder emit the Core operator `o` as a term with an if-then-else or a
    Boolean connective at its root (`corePredefinedOpToSMTOp`)? `Bool.And`, `Bool.Or` and
    `Bool.Implies` are SMT-LIB's `and`, `or` and `=>`; `BvN.SDivOverflow` is an `and` and
    `BvN.UNegOverflow` a `not`; truncating division and remainder (`Int.DivT`, `Int.ModT` and
    their `Safe` forms) are an `ite`. Only a function Core declares is such an operator, as in
    the encoder. `BvN.UNegOverflow` counts even at the root of a pattern, where a `!` written
    as such is kept. -/
private def encodesAsConnective (o : Expression.Ident) : Bool :=
  (match CoreOp.ofString? o.name with
   | some (.bool .And) | some (.bool .Or) | some (.bool .Implies)
   | some (.bv ⟨_, .SDivOverflow⟩) | some (.bv ⟨_, .UNegOverflow⟩)
   | some (.numeric ⟨.int, .DivT⟩) | some (.numeric ⟨.int, .SafeDivT⟩)
   | some (.numeric ⟨.int, .ModT⟩) | some (.numeric ⟨.int, .SafeModT⟩) => true
   | _ => false) && isNameInFactory o.name

/-- Does the SMT encoding of the pattern `t` contain an if-then-else or a Boolean connective,
    other than a negation at its root? z3 ignores such a pattern and cvc5 never matches it;
    cvc5 matches a negation at the root against a negated literal. Equality and arithmetic are
    not counted. -/
private def hasConnective (t : Expression.Expr) : Bool :=
  let t := match t with
    | .app _ (.op _ o _) a => if isNotOp o then a else t
    | _ => t
  LExpr.Traversal.anySubterm (fun e => match e with
    | .ite .. => true
    | .op _ o _ => isNotOp o || encodesAsConnective o
    | _ => false) t

/-- The rule a pattern breaks. The `expanded` rules judge the pattern with the
    `define-fun`s of an `SMTTriggerContext` expanded, as z3 reads it. -/
inductive PatternRule where
  /-- The pattern is a bare variable, `afterBeta` when only its beta-normal form is. -/
  | bareVar (afterBeta : Bool)
  /-- The pattern contains a binder, a quantifier or a lambda, which a pattern may not. -/
  | binder
  /-- The pattern becomes a bare variable once the `define-fun`s are expanded. -/
  | expandedBareVar
  /-- The pattern contains a binder once the `define-fun`s are expanded. -/
  | expandedBinder
  /-- The SMT encoding of the pattern contains an if-then-else or a Boolean connective, other
      than a negation at its root (`hasConnective`). -/
  | connective
  /-- The pattern has such a connective once the `define-fun`s are expanded. -/
  | expandedConnective
  deriving Repr, Inhabited

/-- An ill-formed trigger, with what a message about it needs. `scope` names the binders
    enclosing the trigger, innermost first; `group` is the group at fault. -/
inductive TriggerProblem where
  /-- The trigger `tr` is not built from the trigger operators. -/
  | malformed (scope : List String) (tr : Expression.Expr)
  /-- The pattern `pat` of `group` breaks `rule`. -/
  | pattern (scope : List String) (group : List Expression.Expr) (pat : Expression.Expr)
      (rule : PatternRule)
  /-- No pattern of `group` mentions the bound variable `var`, once the `define-fun`s are
      expanded when `expanded` holds. -/
  | unmentioned (scope : List String) (group : List Expression.Expr) (var : String)
      (expanded : Bool)
  deriving Repr, Inhabited

/-- The message describing a trigger problem. -/
def TriggerProblem.format : TriggerProblem → Format
  | .malformed scope tr =>
    -- The Core printer appends conversion errors for the trigger operators, so print with the
    -- plain `LExpr` printer.
    let plain :=
      @Std.format _ (Lambda.LExpr.instToFormatLExpr CoreLParams.mono (Lambda.Identifier Unit))
    f!"malformed trigger {plain (withBinderNames scope tr)}"
  | .pattern scope g t rule =>
    let what := match rule with
      | .bareVar afterBeta =>
        f!"is a bare variable{if afterBeta then " after beta reduction" else ""}"
      | .binder => f!"contains a binder, which a pattern may not"
      | .expandedBareVar => f!"is a bare variable {expandedHow}"
      | .expandedBinder => f!"contains a binder {expandedHow}"
      | .connective =>
        f!"has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not \
          match on"
      | .expandedConnective =>
        f!"has an if-then-else or a Boolean connective in its SMT encoding {expandedHow}"
    f!"{inGroup scope g}, the pattern {render scope t} {what}"
  | .unmentioned scope g var expanded =>
    let how := if expanded then s!" {expandedHow}" else ""
    f!"{inGroup scope g}, no pattern of the group mentions the bound variable {var}{how}"
where
  /-- The pattern `t` as printed in a message, with the binders `scope` named. -/
  render (scope : List String) (t : Expression.Expr) : Format :=
    Std.format (withBinderNames scope t)
  /-- The start of a message about the trigger group `g`. -/
  inGroup (scope : List String) (g : List Expression.Expr) : Format :=
    f!"in the trigger group \{{Format.joinSep (g.map (render scope)) ", "}}"
  /-- How a message says the pattern was judged with the `define-fun`s expanded. -/
  expandedHow : String := "once the solver expands the functions defined with a body"

/-- What is wrong with the trigger group `g` of a quantifier binding the variables `run`,
    innermost first, as a function of the names of all enclosing binders; `none` when the
    group is well-formed. `ctx` gives the functions the solver expands. -/
private def triggerGroupIssue? (ctx : SMTTriggerContext)
    (run : List String) (g : List Expression.Expr) : Option (List String → TriggerProblem) :=
  -- Each pattern with its beta-normal form.
  let pairs := g.map fun t => (t, LExpr.betaReduceRedexes t)
  let isBareVar (r : Expression.Expr) : Bool :=
    match r with
    | .bvar _ _ | .read _ _ _ => true
    | _ => false
  let unmentioned (rs : List Expression.Expr) (expanded : Bool) :
      Option (List String → TriggerProblem) :=
    ((List.range run.length).find? fun i => !rs.any (LExpr.bvarUsed i)).map fun i scope =>
      .unmentioned scope g (boundVarName scope i) expanded
  let broken (rule : PatternRule) (t : Expression.Expr) : List String → TriggerProblem :=
    fun scope => .pattern scope g t rule
  -- A function, so the expansion runs only for a group that passes the checks as written.
  let expandedProblem (_ : Unit) : Option (List String → TriggerProblem) :=
    -- A group with a pattern too large to expand is judged as written only.
    let expand (tr : Expression.Expr × Expression.Expr) :
        Option (Expression.Expr × Expression.Expr) :=
      (expandDefined ctx tr.2).map (tr.1, ·)
    (pairs.mapM expand).bind fun expanded =>
      (expanded.find? (isBareVar ·.2)).map (broken .expandedBareVar ·.1) <|>
      (expanded.find? (hasBinder ·.2)).map (broken .expandedBinder ·.1) <|>
      (expanded.find? (hasConnective ·.2)).map (broken .expandedConnective ·.1) <|>
      unmentioned (expanded.map (·.2)) true
  match pairs.find? (isBareVar ·.2) with
  | some (t, r) => some (broken (.bareVar (r != t)) t)
  | none =>
    (pairs.find? (hasBinder ·.2)).map (broken .binder ·.1) <|>
    (pairs.find? (hasConnective ·.2)).map (broken .connective ·.1) <|>
    unmentioned (pairs.map (·.2)) false <|>
    expandedProblem ()

/-- The trigger `tr` without the groups `issue` reports a problem for, and those problems in
    the order the groups are written. A trigger that is not a trigger list is a single
    one-pattern group. `m` is the metadata of `LExpr.noTrigger` when no group is left. -/
private def dropGroups (m : ExpressionMetadata)
    (issue : List Expression.Expr → Option TriggerProblem) (tr : Expression.Expr) :
    Expression.Expr × List TriggerProblem :=
  if isTriggerListExpr tr then
    let (tr', kept, ps) := spine tr
    if ps.isEmpty then (tr, []) else (if kept then tr' else LExpr.noTrigger m, ps.reverse)
  else
    match issue [tr] with
    | some p => (LExpr.noTrigger m, [p])
    | none => (tr, [])
where
  /-- A `Triggers.addGroup` spine without the dropped groups, whether a group is left, and
      the problems, last group first: a spine lists the last group first. -/
  spine : Expression.Expr → Expression.Expr × Bool × List TriggerProblem
    | .app m₁ (.app m₂ (.op m₃ opId ty) g) rest =>
      match TriggerOpKind.ofString? opId.name, triggerGroupTerms? g with
      | some .AddGroup, some terms =>
        let (rest', kept, ps) := spine rest
        -- A group lists its last pattern first.
        match issue terms.reverse with
        | some p => (rest', kept, p :: ps)
        | none => (.app m₁ (.app m₂ (.op m₃ opId ty) g) rest', true, ps)
      | _, _ => (.app m₁ (.app m₂ (.op m₃ opId ty) g) rest, true, [])
    | e => (e, false, [])

/-- `e` with every ill-formed trigger group dropped (see the module docstring), and for each
    dropped group the metadata of its quantifier and what is wrong with it. `ctx` is the
    `SMTTriggerContext` of the program `e` is part of. A group is judged over the run of
    trigger-free quantifiers of the same kind that directly encloses its quantifier, as well
    as the quantifier itself. A trigger that is not built from the trigger operators is
    dropped whole. -/
def filterTriggers (ctx : SMTTriggerContext) (e : Expression.Expr) :
    Expression.Expr × List (ExpressionMetadata × TriggerProblem) :=
  go [] [] e
where
  /-- `scope` names the enclosing binders, innermost first. `run` names the
      enclosing quantifiers whose trigger is the one `e` carries, innermost first:
      it is empty unless `e` is a quantifier whose parent is a
      trigger-free quantifier of the same kind. -/
  go (scope run : List String) :
      Expression.Expr → Expression.Expr × List (ExpressionMetadata × TriggerProblem)
    | .quant m qk name ty tr body =>
      let scope := name :: scope
      let run := name :: run
      -- The trigger as the encoder emits it, and the problems of the groups dropped from it.
      let (tr, ps₁) : Expression.Expr × List TriggerProblem := match triggerGroups? tr with
        | none => (LExpr.noTrigger m, [TriggerProblem.malformed scope tr])
        | some [] => (tr, [])
        -- A kept pattern contains no binder, so no quantifier inside `tr` is left to judge.
        | some _ => dropGroups m (fun g => (triggerGroupIssue? ctx run g).map (· scope)) tr
      -- With no group left, the encoder binds this quantifier together with a quantifier of
      -- the same kind in its body (`Strata.SMT.Factory.quant`), whose trigger serves both.
      let bodyRun := match triggerGroups? tr, body with
        | some [], .quant _ qk' _ _ _ _ => if qk' = qk then run else []
        | _, _ => []
      let (body, ps₂) := go scope bodyRun body
      (.quant m qk name ty tr body, ps₁.map (m, ·) ++ ps₂)
    | .abs m name ty body =>
      let (body, ps) := go (name :: scope) [] body
      (.abs m name ty body, ps)
    | .app m fn arg =>
      let (fn, ps₁) := go scope [] fn
      let (arg, ps₂) := go scope [] arg
      (.app m fn arg, ps₁ ++ ps₂)
    | .ite m c t f =>
      let (c, ps₁) := go scope [] c
      let (t, ps₂) := go scope [] t
      let (f, ps₃) := go scope [] f
      (.ite m c t f, ps₁ ++ ps₂ ++ ps₃)
    | .eq m e₁ e₂ =>
      let (e₁, ps₁) := go scope [] e₁
      let (e₂, ps₂) := go scope [] e₂
      (.eq m e₁ e₂, ps₁ ++ ps₂)
    | e => (e, [])

/-- The trigger groups `filterTriggers` drops from the expressions of `p`, judged against the
    functions `p` declares at the top level (`SMTTriggerContext.ofProgram`), each with the
    metadata of its quantifier. -/
def Program.droppedTriggerGroups (p : Program) : List (ExpressionMetadata × TriggerProblem) :=
  let ctx := SMTTriggerContext.ofProgram p
  p.decls.flatMap fun d =>
    (Statements.allExprs d.statements ++ d.ownExprs).flatMap fun e =>
      if LExpr.hasQuant e then (filterTriggers ctx e).2 else []

end -- public section

end Core
