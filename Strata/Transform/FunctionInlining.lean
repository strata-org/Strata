/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.Languages.Core.Statement
public import Strata.Languages.Core.Expressions
public import Strata.Languages.Core.Factory
public import Strata.Languages.Core.PipelinePhase
public import Strata.Transform.FunctionInlining.CallBody
import Strata.DL.Lambda.LExprType

namespace Strata

/-! ## Function Inlining

Core-to-Core transforms that replace function calls with their bodies.

Uses the same inlining logic as `LExprEval.eval`: `Factory.callOfLFunc`
to decompose applications and `LFunc.instantiateBody?` for polymorphic type
instantiation and capture-safe substitution under binders.

Unlike the attribute-gated inlining inside `LExprEval.eval` (which inlines
only `.inline`-attributed, non-recursive functions during evaluation), these
transforms are explicit, caller-driven passes: they inline **any**
fully-applied call whose function has a body, with the caller choosing the
re-inlining budget. In particular, bounded unrolling of recursive functions
is expressed by passing a small `fuel`.
-/

public section

/-- Try to inline a single function call. Returns `some result` if the
    function has a body and is fully applied; `none` otherwise.
    Handles polymorphic functions via type substitution, matching
    the inlining path in `LExprEval.eval`. -/
private def tryInlineCall
    (factory : Lambda.Factory Core.CoreLParams)
    (e : Lambda.LExpr Core.CoreLParams.mono)
    : Option (Lambda.LExpr Core.CoreLParams.mono) :=
  match factory.callOfLFunc e with
  | some (op_expr, args, lfunc) => inlineCallBody lfunc op_expr args
  | none => none

/--
Inline function bodies in an expression. For each fully-applied call
`f(a₁, ..., aₙ)` where `f` has a known body in the factory, replace it with
`body[a₁/x₁, ..., aₙ/xₙ]` (with polymorphic type instantiation), then
re-process the result — bounded by `fuel` — so nested calls are inlined too.

`fuel` bounds how many times a freshly inlined body is *re*-inlined: an
inlined result at fuel `0` is kept without further inlining inside it, and
each re-inline strictly decreases `fuel` (each structural step strictly
decreases `sizeOf e` at the same `fuel`, so the function is total, not
`partial`). The two use cases are therefore two budgets of the same
transform:

- **Non-recursive inlining**: the default `fuel` is large enough to fully
  inline any acyclic call graph.
- **Bounded unrolling of recursive functions**: a small `fuel = k` unrolls a
  self-recursive call at most `k + 1` times, leaving the innermost residual
  call uninterpreted; see `inlineFuncDefsBounded`.

`postProcess` is a normalization hook applied to **every visited
subexpression** after its inlining attempt — both to a freshly inlined body
(before it is re-inlined) and to a node where no call was inlined. It is not
restricted to inlined bodies. It defaults to `id`. -/
def inlineFuncDefs
    (factory : Lambda.Factory Core.CoreLParams)
    (postProcess : Lambda.LExpr Core.CoreLParams.mono → Lambda.LExpr Core.CoreLParams.mono := id)
    (e : Lambda.LExpr Core.CoreLParams.mono)
    (fuel : Nat := 1000000) : Lambda.LExpr Core.CoreLParams.mono :=
  go fuel e
where
  go (fuel : Nat) (e : Lambda.LExpr Core.CoreLParams.mono) : Lambda.LExpr Core.CoreLParams.mono :=
    -- First recurse into subexpressions
    let e' := match e with
      | .app m f a => .app m (go fuel f) (go fuel a)
      | .ite m c t el => .ite m (go fuel c) (go fuel t) (go fuel el)
      | .abs m n ty b => .abs m n ty (go fuel b)
      | .quant m k n ty tr b => .quant m k n ty (go fuel tr) (go fuel b)
      | .eq m l r => .eq m (go fuel l) (go fuel r)
      | other => other
    -- Then try to inline the (possibly rebuilt) application, re-processing the
    -- result within the remaining budget.
    match tryInlineCall factory e' with
    | some inlined =>
      match fuel with
      | 0 => postProcess inlined
      | fuel + 1 => go fuel (postProcess inlined)
    | none => postProcess e'
  termination_by (fuel, sizeOf e)
  decreasing_by
    all_goals simp_wf
    all_goals omega

/-- Inline (possibly recursive) function calls with bounded unrolling: unroll
    each call chain at most `maxDepth` times; at depth `0` calls are left
    as-is (uninterpreted).

    This is `inlineFuncDefs` at a small explicit budget: `maxDepth = 0` is the
    identity, and `maxDepth = k + 1` runs the shared worker with fuel `k`
    (which inlines up to `k + 1` times along any chain). `postProcess` is the
    same normalization hook as in `inlineFuncDefs`. -/
def inlineFuncDefsBounded
    (factory : Lambda.Factory Core.CoreLParams)
    (maxDepth : Nat)
    (e : Lambda.LExpr Core.CoreLParams.mono)
    (postProcess : Lambda.LExpr Core.CoreLParams.mono → Lambda.LExpr Core.CoreLParams.mono := id)
    : Lambda.LExpr Core.CoreLParams.mono :=
  match maxDepth with
  | 0 => e
  | depth + 1 => inlineFuncDefs.go factory postProcess depth e

/-- `inlineFuncDefs.go` with the identity hook, returning also whether it inlined a call.
    The flag is computed with the result, so no second traversal compares the result with
    the input. `inlineFuncDefs` keeps its own traversal, since the proofs about inlining
    unfold it. -/
def inlineFuncDefsC (factory : Lambda.Factory Core.CoreLParams) (fuel : Nat)
    (e : Lambda.LExpr Core.CoreLParams.mono) : Lambda.LExpr Core.CoreLParams.mono × Bool :=
  let r : Lambda.LExpr Core.CoreLParams.mono × Bool := match e with
    | .app m f a =>
      let rf := inlineFuncDefsC factory fuel f
      let ra := inlineFuncDefsC factory fuel a
      (.app m rf.1 ra.1, rf.2 || ra.2)
    | .ite m c t el =>
      let rc := inlineFuncDefsC factory fuel c
      let rt := inlineFuncDefsC factory fuel t
      let re := inlineFuncDefsC factory fuel el
      (.ite m rc.1 rt.1 re.1, rc.2 || rt.2 || re.2)
    | .abs m n ty b =>
      let rb := inlineFuncDefsC factory fuel b
      (.abs m n ty rb.1, rb.2)
    | .quant m k n ty tr b =>
      let rtr := inlineFuncDefsC factory fuel tr
      let rb := inlineFuncDefsC factory fuel b
      (.quant m k n ty rtr.1 rb.1, rtr.2 || rb.2)
    | .eq m l r =>
      let rl := inlineFuncDefsC factory fuel l
      let rr := inlineFuncDefsC factory fuel r
      (.eq m rl.1 rr.1, rl.2 || rr.2)
    | other => (other, false)
  match tryInlineCall factory r.1 with
  | some inlined =>
    match fuel with
    | 0 => (inlined, true)
    | fuel + 1 => ((inlineFuncDefsC factory fuel inlined).1, true)
  | none => r
  termination_by (fuel, sizeOf e)
  decreasing_by
    all_goals simp_wf
    all_goals omega

end -- public section

end Strata

public section

namespace Core
namespace FunctionInlining

open Strata (inlineFuncDefs inlineFuncDefsBounded)

/-- Apply a Core expression transform to every expression in a program:
    axiom and lemma bodies and procedures (pre/postcondition checks and structured
    bodies via `Procedure.mapExprs`; CFG bodies unchanged). All other
    declaration kinds pass through untouched — deliberately so for inlining:
    `.func`/`.recFuncBlock` are the inlining *source* (rewriting their bodies
    would fold definitions into each other), and `.distinct` declares
    pairwise-distinct names rather than evaluable expressions. -/
@[expose] def mapProgramExprs
    (f : Lambda.LExpr Core.CoreLParams.mono → Lambda.LExpr Core.CoreLParams.mono)
    (pgm : Core.Program) : Core.Program :=
  { pgm with decls := pgm.decls.map fun d =>
    match d with
    | .ax ax md => .ax { ax with e := f ax.e } md
    | .lemma l md => .lemma { l with e := f l.e } md
    | .proc p md => .proc (p.mapExprs f) md
    | other => other }

/-- `mapProgramExprs` with a transform that also says whether it changed its input: the
    flag is whether some expression changed. -/
@[expose] def mapProgramExprsC
    (f : Lambda.LExpr Core.CoreLParams.mono → Lambda.LExpr Core.CoreLParams.mono × Bool)
    (pgm : Core.Program) : Core.Program × Bool :=
  let r := pgm.decls.foldr (fun d (acc : List Decl × Bool) =>
    match d with
    | .ax ax md => let fe := f ax.e; (.ax { ax with e := fe.1 } md :: acc.1, acc.2 || fe.2)
    | .lemma l md => let fe := f l.e; (.lemma { l with e := fe.1 } md :: acc.1, acc.2 || fe.2)
    | .proc p md =>
      -- `Procedure.mapExprs` has no variant that returns a flag, so a procedure's change is
      -- found by comparing it; the axioms and lemmas use the flag.
      let p' := p.mapExprs (fun e => (f e).1)
      (.proc p' md :: acc.1, acc.2 || decide (p' ≠ p))
    | other => (other :: acc.1, acc.2)) ([], false)
  ({ pgm with decls := r.1 }, r.2)

/-- Push `lf`, or keep the factory if it already holds a function of that name. -/
@[expose] def pushOrKeep (F : @Lambda.Factory Core.CoreLParams) (lf : Lambda.LFunc Core.CoreLParams) :
    @Lambda.Factory Core.CoreLParams :=
  match F.tryPush lf with
  | .ok F' => F'
  | .error _ => F

/-- One step of `withProgramFuncs`. A function declaration is added unless it is recursive
    (inlining one only unfolds it until the budget runs out; a parsed program cannot reach
    that case, since `rec function` arrives as its own declaration kind), or the factory
    already holds a function of its name. -/
@[expose] def withFuncStep (F : @Lambda.Factory Core.CoreLParams) (decl : Decl) :
    @Lambda.Factory Core.CoreLParams :=
  match decl with
  | .func f _ =>
    let lf := f.toLFunc
    if lf.isRecursive then F else pushOrKeep F lf
  | _ => F

/-- Add the program's own non-recursive `.func` definitions to `base`, which by
    default holds only built-ins, so their calls become inlinable (`withFuncStep`). -/
@[expose] def withProgramFuncs (base : @Lambda.Factory Core.CoreLParams) (prog : Program) :
    @Lambda.Factory Core.CoreLParams :=
  prog.decls.foldl withFuncStep base

/-- Program-level function inlining, with the factory taken from the
    transform state: `maxDepth = none` inlines non-recursive definitions to a
    fixpoint (`inlineFuncDefs`), `maxDepth = some d` unrolls up to depth `d`
    (`inlineFuncDefsBounded`; depth 0 is the identity). Returns whether the
    program changed alongside the transformed program. -/
def run (prog : Program) (maxDepth : Option Nat := none) :
    Transform.CoreTransformM (Bool × Program) := do
  let factory ← Transform.getFactory
  let inline : Lambda.LExpr Core.CoreLParams.mono → Lambda.LExpr Core.CoreLParams.mono × Bool :=
    match maxDepth with
    | none => fun e => Strata.inlineFuncDefsC factory 1000000 e
    | some 0 => fun e => (e, false)
    | some (d + 1) => fun e => Strata.inlineFuncDefsC factory d e
  let r := mapProgramExprsC inline prog
  return (r.2, r.1)

end FunctionInlining

/-- Inline known function definitions throughout every expression of the program.
    `noBetaRedexes` is not preserved: substituting a body for a call introduces
    redexes that beta reduction removes. Requiring `noPrecondsFromFuncs` orders the
    phase after `precondElim`, since inlining a call removes the site where the
    function's precondition would be raised as an obligation. -/
def functionInliningPipelinePhase (maxDepth : Option Nat := none) : PipelinePhase :=
  modelPreservingPipelinePhase "functionInlining" (maintainsIdentPrefixes := true)
    (requires := factSet![.noPrecondsFromFuncs, .typeAnnotated])
    -- `closedFunctionBodies`, `groundFunctionBodies`, `typesWellKindedAtDeclared`,
    -- `opsCoreOrMonotyped`, `triggerOpsInTriggers`, which `stringsToSmt` requires after it, are
    -- declared, not proved, like every fact of this phase. Believed true: it replaces a call of
    -- a monomorphic function (`noPolymorphicFunctions`) by the function's body with the
    -- arguments substituted for its parameters, so a body it writes is closed, ground and well
    -- kinded where the inlined one was, at the types the call already had, and carries the
    -- operators it did at their annotations; it adds no trigger and moves none.
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .staticSingleAssignment, .noPrecondsFromFuncs,
                         .noNondetGuards, .hasObligationForm, .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas, .noPolymorphicFunctions, .typeAnnotated,
                         .noInits, .treeForm, .exitsCovered, .armsHaveObligations,
                         .noCFGCycles, .onlySmtStrings, .closedFunctionBodies,
                         .groundFunctionBodies, .typesWellKindedAtDeclared, .opsCoreOrMonotyped,
                         .triggerOpsInTriggers])
    fun prog => do
      -- The program's functions are in the factory for this pass alone: the encoder
      -- environment registers every `.func` itself and rejects a redefinition.
      let base ← Transform.getFactory
      Transform.setFactory (FunctionInlining.withProgramFuncs base prog)
      try
        let res ← FunctionInlining.run prog maxDepth
        Transform.setFactory base
        return res
      catch e =>
        Transform.setFactory base
        throw e

end Core

end -- public section
