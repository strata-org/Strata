/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import Strata.Languages.Core.Verifier
import Strata.Transform.FunctionInlining
import StrataDDM.Integration.Lean.HashCommands
import StrataTest.DL.Lambda.RenamingFixtures

open Core
open Strata

/-! ## FunctionInlining Tests -/

section FunctionInliningTests

/-- A user-defined function `incr(x : int) : int { x }` — has a body, hence
    inlinable. Shared by several tests below. -/
private def incrLF : Lambda.LFunc Core.CoreLParams :=
  Lambda.LFunc.mk (name := ⟨"incr", ()⟩)
    (inputs := [(⟨"x", ()⟩, Lambda.LMonoTy.int)]) (output := Lambda.LMonoTy.int)
    (body := some (.fvar default ⟨"x", ()⟩ (some Lambda.LMonoTy.int)))

/-! ### Test: inlineFuncDefs on a literal is identity -/

#guard
  let m : Core.ExpressionMetadata := default
  let lit : Lambda.LExpr Core.CoreLParams.mono := .const m (.intConst 42)
  inlineFuncDefs Core.Factory id lit == lit

/-! ### Test: inlineFuncDefsBounded at depth 0 is identity -/

#guard
  let m : Core.ExpressionMetadata := default
  let lit : Lambda.LExpr Core.CoreLParams.mono := .const m (.intConst 42)
  inlineFuncDefsBounded Core.Factory 0 lit == lit

/-! ### Test: inlineFuncDefs leaves primitives (no body) unchanged -/

#guard
  let m : Core.ExpressionMetadata := default
  let negOp := Lambda.LExpr.op m ⟨"Int.Neg", ()⟩ none
  let call := Lambda.LExpr.app m negOp (.const m (.intConst 5))
  -- Int.Neg is a primitive (no body) — should NOT be inlined.
  inlineFuncDefs Core.Factory id call == call

/-! ### Test: a function *with a body* is actually inlined -/

-- A call `incr(42)` is replaced by its body with `x := 42` — i.e. the literal
-- `42`. The result is pinned to the full concrete value (metadata included:
-- substitution yields `.const m (.intConst 42)` with `m = default`).
#guard
  let m : Core.ExpressionMetadata := default
  match Lambda.Factory.tryAddAll Core.Factory #[incrLF] with
  | .ok factory =>
    let call : Lambda.LExpr Core.CoreLParams.mono :=
      .app m (.op m ⟨"incr", ()⟩ none) (.const m (.intConst 42))
    inlineFuncDefs factory id call == .const m (.intConst 42)
  | .error _ => false

/-! ### Test: nested inlining (calls nested in arguments and in bodies) -/

-- `incr(x){x}` and `g(y){incr(y)}`. `inlineFuncDefs` must fully resolve both a
-- call nested in an argument (`incr(incr(42))`) and a call nested in a body
-- (`g(42)`, whose body itself calls `incr`) — i.e. multi-level inlining.
#guard
  let m : Core.ExpressionMetadata := default
  let gLF : Lambda.LFunc Core.CoreLParams :=
    Lambda.LFunc.mk (name := ⟨"g", ()⟩)
      (inputs := [(⟨"y", ()⟩, Lambda.LMonoTy.int)]) (output := Lambda.LMonoTy.int)
      (body := some (.app m (.op m ⟨"incr", ()⟩ none)
                       (.fvar m ⟨"y", ()⟩ (some Lambda.LMonoTy.int))))
  match Lambda.Factory.tryAddAll Core.Factory #[incrLF, gLF] with
  | .ok factory =>
    let nestedArgs : Lambda.LExpr Core.CoreLParams.mono :=
      .app m (.op m ⟨"incr", ()⟩ none)
        (.app m (.op m ⟨"incr", ()⟩ none) (.const m (.intConst 42)))
    let nestedBody : Lambda.LExpr Core.CoreLParams.mono :=
      .app m (.op m ⟨"g", ()⟩ none) (.const m (.intConst 42))
    (inlineFuncDefs factory id nestedArgs == .const m (.intConst 42)) &&
    (inlineFuncDefs factory id nestedBody == .const m (.intConst 42))
  | .error _ => false

/-! ### Test: inlining descends under binders (abs / ite / eq)

The traversal has dedicated `.abs`, `.ite`, and `.eq` arms; this exercises a
call nested under each so the transform is shown to enter those sub-terms and
inline within them. -/

#guard
  let m : Core.ExpressionMetadata := default
  match Lambda.Factory.tryAddAll Core.Factory #[incrLF] with
  | .ok factory =>
    let incr42 : Lambda.LExpr Core.CoreLParams.mono :=
      .app m (.op m ⟨"incr", ()⟩ none) (.const m (.intConst 42))
    let c42 : Lambda.LExpr Core.CoreLParams.mono := .const m (.intConst 42)
    -- `fun x => incr(42)` → `fun x => 42`
    (inlineFuncDefs factory id (.abs m "x" (some Lambda.LMonoTy.int) incr42)
        == .abs m "x" (some Lambda.LMonoTy.int) c42) &&
    -- `if true then incr(42) else incr(42)` → both branches become `42`
    (inlineFuncDefs factory id (.ite m (.const m (.boolConst true)) incr42 incr42)
        == .ite m (.const m (.boolConst true)) c42 c42) &&
    -- `incr(42) == incr(42)` → `42 == 42`
    (inlineFuncDefs factory id (.eq m incr42 incr42) == .eq m c42 c42)
  | .error _ => false

/-! ### Test: type-substitution failure leaves the call unchanged

`tryInlineCall` bails out (`instantiateBody? = none`) when a polymorphic
function is called with an unannotated `.op` and no argument carries a type to
infer from — there is no type to match against the type argument `a`.
The transform must gracefully leave such a call untouched rather than inline
with an unresolved type variable. (A typed argument, by contrast, lets the
fallback matching succeed — second check.) -/

#guard
  let m : Core.ExpressionMetadata := default
  let polyLF : Lambda.LFunc Core.CoreLParams :=
    Lambda.LFunc.mk (name := ⟨"poly", ()⟩)
      (typeArgs := ["a"])
      (inputs := [(⟨"x", ()⟩, Lambda.LMonoTy.ftvar "a")])
      (output := Lambda.LMonoTy.ftvar "a")
      (body := some (.fvar m ⟨"x", ()⟩ (some (Lambda.LMonoTy.ftvar "a"))))
  match Lambda.Factory.tryAddAll Core.Factory #[polyLF] with
  | .ok factory =>
    -- Unannotated op + untyped argument: no type constraint, `instantiateBody?`
    -- fails, and the call is left exactly as-is.
    let callUntyped : Lambda.LExpr Core.CoreLParams.mono :=
      .app m (.op m ⟨"poly", ()⟩ none) (.fvar m ⟨"y", ()⟩ none)
    (inlineFuncDefs factory id callUntyped == callUntyped) &&
    -- Control: a typed argument gives the fallback matching a type, so the
    -- same function DOES inline (to the substituted body, i.e. the argument).
    let callTyped : Lambda.LExpr Core.CoreLParams.mono :=
      .app m (.op m ⟨"poly", ()⟩ none) (.const m (.intConst 42))
    (inlineFuncDefs factory id callTyped == .const m (.intConst 42))
  | .error _ => false

/-! ### Test: instantiation does not depend on type variable names

`wrapPair<a, b>(x : a, y : b) : bool` calls `opPair<a, b>`, which has no body. Inlining
`wrapPair(u, v)` annotated `b → a → bool`, and the same call with the caller's `b` and `a`
renamed to `d` and `c`, gives the same call to `opPair` up to that renaming. -/

private def inlineRenamed (tyX tyY : Lambda.LMonoTy) : Std.Format :=
  let m : Core.ExpressionMetadata := default
  match Lambda.Factory.tryAddAll Core.Factory
      #[Lambda.RenamingFixtures.opPair, Lambda.RenamingFixtures.wrapPair m] with
  | .ok factory =>
    let call : Lambda.LExpr Core.CoreLParams.mono :=
      .app m (.app m (.op m ⟨"wrapPair", ()⟩ (some (.arrow tyX (.arrow tyY .bool))))
        (.fvar m ⟨"u", ()⟩ (some tyX))) (.fvar m ⟨"v", ()⟩ (some tyY))
    (Lambda.LExpr.instToFormatLExpr Core.CoreLParams.mono).format (inlineFuncDefs factory id call)
  | .error _ => "factory error"

/-- info: ((~opPair : (arrow b (arrow a bool))) (u : b) (v : a)) -/
#guard_msgs in
#eval inlineRenamed (.ftvar "b") (.ftvar "a")

/-- info: ((~opPair : (arrow d (arrow c bool))) (u : d) (v : c)) -/
#guard_msgs in
#eval inlineRenamed (.ftvar "d") (.ftvar "c")

/-! ### Test: inlining descends under quantifiers (`.quant`)

The traversal has a dedicated `.quant` arm that recurses into both the trigger
and the body; this places an inlinable call in each and pins the result. -/

#guard
  let m : Core.ExpressionMetadata := default
  match Lambda.Factory.tryAddAll Core.Factory #[incrLF] with
  | .ok factory =>
    let incr42 : Lambda.LExpr Core.CoreLParams.mono :=
      .app m (.op m ⟨"incr", ()⟩ none) (.const m (.intConst 42))
    let c42 : Lambda.LExpr Core.CoreLParams.mono := .const m (.intConst 42)
    -- `∀ x : int, [trigger incr(42)] incr(42)` → both trigger and body become `42`
    (inlineFuncDefs factory id
        (.quant m .all "x" (some Lambda.LMonoTy.int) incr42 incr42)
      == .quant m .all "x" (some Lambda.LMonoTy.int) c42 c42)
  | .error _ => false

/-! ### Test: `postProcess` fires on every visited subexpression

The docstring states `postProcess` runs on every visited node — both freshly
inlined bodies and nodes where nothing was inlined — not only inlined bodies.
A non-trivial `postProcess` (rewriting the literal `42` to `999`) makes that
observable: it fires on a bare non-inlinable leaf, and it participates in an
inlining traversal (changing the result vs. `id`). -/

#guard
  let m : Core.ExpressionMetadata := default
  let pp : Lambda.LExpr Core.CoreLParams.mono → Lambda.LExpr Core.CoreLParams.mono :=
    fun e => match e with
      | .const em (.intConst 42) => .const em (.intConst 999)
      | _ => e
  match Lambda.Factory.tryAddAll Core.Factory #[incrLF] with
  | .ok factory =>
    let call : Lambda.LExpr Core.CoreLParams.mono :=
      .app m (.op m ⟨"incr", ()⟩ none) (.const m (.intConst 42))
    -- (a) On a bare leaf with no call to inline, `postProcess` still fires
    --     (the `| none => postProcess e'` branch), proving it runs on
    --     non-inlined subexpressions.
    (inlineFuncDefs factory pp (.const m (.intConst 42)) == .const m (.intConst 999)) &&
    (inlineFuncDefs factory id (.const m (.intConst 42)) == .const m (.intConst 42)) &&
    -- (b) Within an actual inlining traversal, `postProcess` also participates:
    --     the result is `999` (vs `42` under `id`).
    (inlineFuncDefs factory pp call == .const m (.intConst 999)) &&
    (inlineFuncDefs factory id call == .const m (.intConst 42))
  | .error _ => false

/-! ### Test: bounded unrolling actually unrolls `maxDepth` times -/

-- `f(x){ Int.Neg(f(x)) }` is (self-)recursive; `Int.Neg` is a primitive with no
-- body, so each unroll wraps one more `Int.Neg` around the residual `f(42)`
-- call. Depth 0 leaves the call untouched; depth `k` produces `k` nested
-- `Int.Neg` — demonstrating bounded unrolling stops at the requested depth.
#guard
  let m : Core.ExpressionMetadata := default
  let fLF : Lambda.LFunc Core.CoreLParams :=
    Lambda.LFunc.mk (name := ⟨"f", ()⟩)
      (inputs := [(⟨"x", ()⟩, Lambda.LMonoTy.int)]) (output := Lambda.LMonoTy.int)
      (body := some (.app m (.op m ⟨"Int.Neg", ()⟩ none)
                       (.app m (.op m ⟨"f", ()⟩ none)
                         (.fvar m ⟨"x", ()⟩ (some Lambda.LMonoTy.int)))))
  match Lambda.Factory.tryAddAll Core.Factory #[fLF] with
  | .ok factory =>
    let call : Lambda.LExpr Core.CoreLParams.mono :=
      .app m (.op m ⟨"f", ()⟩ none) (.const m (.intConst 42))
    -- depth 0: identity (the call is left as-is)
    (inlineFuncDefsBounded factory 0 call == call) &&
    -- depth 1: exactly one `Int.Neg` wrapping the residual `f(42)`,
    -- pinned to the full concrete value (substitution is deterministic and
    -- every metadata in the fixture is `default`)
    (inlineFuncDefsBounded factory 1 call ==
      .app m (.op m ⟨"Int.Neg", ()⟩ none)
        (.app m (.op m ⟨"f", ()⟩ none) (.const m (.intConst 42)))) &&
    -- depth 2: two nested `Int.Neg`
    (inlineFuncDefsBounded factory 2 call ==
      .app m (.op m ⟨"Int.Neg", ()⟩ none)
        (.app m (.op m ⟨"Int.Neg", ()⟩ none)
          (.app m (.op m ⟨"f", ()⟩ none) (.const m (.intConst 42)))))
  | .error _ => false

/-! ## Program-level tests (`Core.FunctionInlining.run`)

Local fixtures: `myConst() : bool := true` and `wrapper() : bool := myConst()`,
so a single inline step and a two-step (nested) inline are both observable. -/

/-- Run `Core.FunctionInlining.run` with `factory` installed in the transform
    state (the state the pipeline supplies), returning the changed flag and
    the transformed program. -/
private def runInlining (pgm : Core.Program)
    (factory : Lambda.Factory Core.CoreLParams) (maxDepth : Option Nat := none) :
    Option (Bool × Core.Program) :=
  match Core.FunctionInlining.run pgm maxDepth { Core.Transform.CoreTransformState.emp with factory := factory } with
  | ⟨.ok r, _⟩ => some r
  | ⟨.error _, _⟩ => none

/-- Run inlining and return the first `.proc` declaration of the transformed
    program (shared accessor for the procedure-shaped tests below). -/
private def runInliningGetProc (pgm : Core.Program)
    (factory : Lambda.Factory Core.CoreLParams) (maxDepth : Option Nat := none) :
    Option Core.Procedure :=
  ((runInlining pgm factory maxDepth).map (·.2.decls)).getD [] |>.findSome?
    (fun d => match d with | .proc p _ => some p | _ => none)

private def bodyTrue : Lambda.LExpr Core.CoreLParams.mono := .const default (.boolConst true)

private def myConst : Lambda.LFunc Core.CoreLParams :=
  Lambda.LFunc.mk (name := ⟨"myConst", ()⟩) (inputs := []) (output := .bool) (body := some bodyTrue)

private def wrapper : Lambda.LFunc Core.CoreLParams :=
  Lambda.LFunc.mk (name := ⟨"wrapper", ()⟩) (inputs := []) (output := .bool)
    (body := some myConst.opExpr)

/-! ### Test: `inlineFuncDefsInProgram` inlines through an axiom

Exercises the `mapProgramExprs` plumbing of the program-level entry point
end-to-end: a one-axiom program whose body is a call to `myConst` has that call
inlined to `true`, confirming the traversal reaches (and rewrites) axiom
expressions. -/

private def axCallPgm : Core.Program :=
  { decls := [.ax { name := "myConstAx", e := myConst.opExpr } default] }

#guard
  let factory := Core.Factory.pushIfNew myConst
  match runInlining axCallPgm factory with
  | some (changed, pgm') =>
    changed && (match pgm'.decls with
                | [.ax a _] => a.e == bodyTrue
                | _ => false)
  | none => false

/-! ### Test: `inlineFuncDefsBoundedInProgram` (bounded unrolling)

A one-axiom program whose body is a call to `wrapper` (→ `myConst()` → `true`)
is fully unrolled at depth 2, confirming the bounded mode plumbs through
`mapProgramExprs`. -/

private def wrapperAxPgm : Core.Program :=
  { decls := [.ax { name := "wrapperAx", e := wrapper.opExpr } default] }

#guard
  let factory := (Core.Factory.pushIfNew myConst).pushIfNew wrapper
  match runInlining wrapperAxPgm factory (maxDepth := some 2) with
  | some (changed, pgm') =>
    changed && (match pgm'.decls with
                | [.ax a _] => a.e == bodyTrue
                | _ => false)
  | none => false

/-! ### Test: `mapProgramExprs` traverses the `.proc` branch (precondition `Check.expr`s) -/

private def procWithCallPgm : Core.Program :=
  let preCheck : Core.Procedure.Check := { expr := myConst.opExpr }
  let proc : Core.Procedure := { (default : Core.Procedure) with
    spec := { preconditions := [("pre", preCheck)], postconditions := [] } }
  { decls := [.proc proc default] }

#guard
  let factory := Core.Factory.pushIfNew myConst
  match runInliningGetProc procWithCallPgm factory (maxDepth := some 2) with
  | some p =>
    match p.spec.preconditions with
    | [(_, c)] => c.expr == bodyTrue
    | _ => false
  | _ => false

/-! ### Test: `mapProgramExprs` also maps postcondition `Check.expr`s -/

private def procWithPostPgm : Core.Program :=
  let postCheck : Core.Procedure.Check := { expr := myConst.opExpr }
  let proc : Core.Procedure := { (default : Core.Procedure) with
    spec := { preconditions := [], postconditions := [("post", postCheck)] } }
  { decls := [.proc proc default] }

#guard
  let factory := Core.Factory.pushIfNew myConst
  match runInliningGetProc procWithPostPgm factory (maxDepth := some 2) with
  | some p =>
    match p.spec.postconditions with
    | [(_, c)] => c.expr == bodyTrue
    | _ => false
  | _ => false

/-! ### Test: `mapProgramExprs` inlines within a non-empty `.structured` procedure body

Covers the `.structured ss => Core.Statements.mapExprs f ss` branch: a procedure
whose structured body is `set x := myConst()` has that assignment RHS inlined to
`true`. -/

private def procStructBodyPgm : Core.Program :=
  let setStmt : Core.Statement := Core.Statement.set ⟨"x", ()⟩ myConst.opExpr default
  let proc : Core.Procedure := { (default : Core.Procedure) with
    body := .structured [setStmt] false }
  { decls := [.proc proc default] }

#guard
  let factory := Core.Factory.pushIfNew myConst
  match runInliningGetProc procStructBodyPgm factory with
  | some p =>
    match p.body with
    | .structured [Core.Statement.set _ e _] _ => e == bodyTrue
    | _ => false
  | _ => false

/-! ### Test: a `.cfg` procedure body survives inlining unchanged (`mapProgramExprs` no-op)

`mapProgramExprs` leaves `.cfg` procedure bodies untouched (`| .cfg _ => p.body`).
A procedure whose `.cfg` body asserts `myConst()` — a call that WOULD inline to
`true` in a `.structured` body — must be returned verbatim, with the call
surviving un-inlined, locking in that the `.cfg` branch is a genuine no-op for
the program-level entry point. -/

private def cfgCallPgm : Core.Program :=
  let cmd : Core.Command := .cmd (.assert "a" myConst.opExpr default)
  let blk : Imperative.BasicBlock String Core.Command Core.Expression :=
    { cmds := [cmd], transfer := .finish default }
  let cfg : Core.DetCFG := { entry := "b0", blocks := [("b0", blk)] }
  let proc : Core.Procedure := { (default : Core.Procedure) with body := .cfg cfg false }
  { decls := [.proc proc default] }

#guard
  let factory := Core.Factory.pushIfNew myConst
  match runInliningGetProc cfgCallPgm factory with
  | some p =>
    match p.body with
    | .cfg c _ =>
      c.entry == "b0" &&
      (match c.blocks with
       | [(lbl, blk)] =>
         lbl == "b0" &&
         (match blk.cmds with
          | [.cmd (.assert _ e _)] => e == myConst.opExpr  -- un-inlined: .cfg branch is a no-op
          | _ => false)
       | _ => false)
    | _ => false
  | _ => false

/-! ### Inlining's position and a call's precondition obligation

The `assert`s left after `precondElim` show whether the precondition was raised. -/

private def precondPgm : StrataDDM.Program :=
#strata
program Core;

inline function bump(x : int, y : int) : int
  requires int.gt(y, 100);
{ int.add(x, y) }

procedure P(a : int, b : int)
{
  assert [a1]: int.ge(bump(a, b), 0);
};
#end

/-- The `assert`s of every structured procedure body in `p`, in order. -/
private def assertsOf (p : Core.Program) : Std.Format :=
  Std.Format.joinSep
    ((p.decls.flatMap fun
      | .proc proc _ =>
        match proc.body with
        | .structured ss _ => ss
        | .cfg _ _ | .abstract => []
      | _ => []).flatMap fun s =>
        match s with
        | .cmd (.cmd (.assert l e _)) => [Std.Format.text s!"{l}: " ++ Std.format e]
        | _ => [])
    Std.Format.line

/-- The `assert`s left in `precondPgm` after running `phases` through `precondElim`. -/
private def assertsThroughPrecondElim (phases : List Core.PipelinePhase) : Std.Format :=
  let prefixPhases := phases.take (phases.findIdx (·.phase.name == "precondElim") + 1)
  let step (prog : Core.Program) (pp : Core.PipelinePhase) :
      Core.Transform.CoreTransformM Core.Program := do
    let (_, next) ← pp.transform prog
    return next
  let start := TransM.run Inhabited.default (Strata.translateProgram precondPgm) |>.fst
  match (prefixPhases.foldlM step start).run
          { Core.Transform.CoreTransformState.emp with factory := Core.Factory } with
  | (.ok q, _) => assertsOf q
  | (.error e, _) => Std.Format.text s!"pipeline failed: {e}"

/-- The default order with function inlining after it, so a goal carries the bodies it
    substitutes. -/
private def inliningAtEnd : List Core.PipelinePhase :=
  Core.corePipelinePhases (options := .quiet) ++ [Core.functionInliningPipelinePhase]

/-- The default order with function inlining spliced directly after the type check, which
    is the earliest a caller can place it. -/
private def inliningSplicedEarly : List Core.PipelinePhase :=
  match Core.splicePhasesAfter "typeCheck" [Core.functionInliningPipelinePhase]
          (Core.corePipelinePhases (options := .quiet)) with
  | .ok phases => phases
  | .error _ => []

/-! At the phase's pipeline position, after `precondElim`, the precondition is
raised as its own obligation beside the goal. -/

/--
info: assert_a1_calls_bump_0: int.gt(b, 100)
a1: int.ge(bump(a, b), 0)
-/
#guard_msgs in
#eval assertsThroughPrecondElim inliningAtEnd

/-! Spliced in ahead of `precondElim` instead, the call is gone before the
obligation can be raised. -/

/-- info: a1: int.ge(int.add(a, b), 0) -/
#guard_msgs in
#eval assertsThroughPrecondElim inliningSplicedEarly

/-! No caller can run that ordering, though: the pipeline validator refuses it. -/

/--
info: phase #2 `functionInlining` requires `noPrecondsFromFuncs` but preceding phases only guarantee `wellFormedCalls, typeAnnotated, exitsCovered, opsResolved, closedFunctionBodies, typesWellKinded, typesWellKindedAtDeclared, triggerOpsInTriggers` — phase #7 `precondElim` later in this pipeline establishes it, so it may be ordered too late
-/
#guard_msgs in
#eval match Core.validatePipeline inliningSplicedEarly with
      | .ok _ => Std.Format.text "accepted"
      | .error e => Std.Format.text e

end FunctionInliningTests
