/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
public import Strata.Transform.Simplify

/-! # Fold axioms

A Core-to-Core phase that folds each axiom without quantifiers with `LExpr.eval`,
using the folding factory `simplify` uses. An axiom `g(0) == Box..w(box())`, where
`box()` is an inline function returning the constructor application `MkBox(5)`,
becomes `g(0) == 5`.

`simplify` rewrites procedures and lemmas, not axioms, and in a pipeline that inlines
functions after `simplify` an axiom's constructor applications only appear later.
This phase can run wherever they have appeared; `equalitySimplification` then reads
the folded axioms as facts.
-/

public section

namespace Core.FoldAxioms

open Lambda Imperative

/-- `e` folded with `F`, or `e` itself when the fold leaves a beta redex, so that the
    phase preserves `noBetaRedexes`. -/
def foldAxiom (F : Lambda.Factory CoreLParams) (fuel : Nat) (e : Expression.Expr) :
    Expression.Expr :=
  let e' := Simplify.fold F fuel e
  if e'.noBetaRedex then e' else e

/-- Fold every axiom of `p` that has no bound variable. -/
def runFoldAxioms (p : Program) : Transform.CoreTransformM (Bool × Program) := do
  let ctx := Simplify.Ctx.ofFactory (← Simplify.programFactory p) (Simplify.lambdaCarriers p)
  let decls := p.decls.map fun d =>
    match d with
    | .ax a md =>
      if a.e.hasBVar then d else .ax { a with e := foldAxiom ctx.foldFactory ctx.evalFuel a.e } md
    | other => other
  let p' := { p with decls := decls }
  return (decide (p' ≠ p), p')

end Core.FoldAxioms

/-- Axiom folding pipeline phase.

    Model-preserving: folding replaces an axiom by one equal to it in every model, since
    `LExpr.eval` only takes steps of the Lambda semantics. It needs no function to carry
    a precondition, since folding can expand a function body, which is only right where
    its precondition holds. It changes only axioms, so it preserves every fact about
    procedure bodies, and `noBetaRedexes` because a fold that leaves a redex is
    discarded. A folded axiom's annotations are the axiom's and those of the function bodies it
    expands, at the instances the axiom's annotations give, so the types it writes stay well
    kinded (`typesWellKinded`).

    Its contract is declared, not proved. Every fact but `noBetaRedexes` and `typeAnnotated`
    follows from the phase keeping procedures (`ProgramFact.holds_of_procs_eq`), but those two
    read the folded axioms, and showing that `LExpr.eval` keeps annotations and that the
    discarding check is exact needs the evaluator's properties, which the deductive
    verification proofs establish only for the programs their own restrictions admit. -/
def Core.foldAxiomsPhase : Core.PipelinePhase :=
  Core.modelPreservingPipelinePhase "foldAxioms" (maintainsIdentPrefixes := true)
      Core.FoldAxioms.runFoldAxioms
    (requires := factSet![.noPrecondsFromFuncs, .typeAnnotated])
    -- `closedFunctionBodies`, `groundFunctionBodies`, `typesWellKindedAtDeclared`,
    -- `opsCoreOrMonotyped` and `triggerOpsInTriggers`, which `stringsToSmt` requires after it,
    -- are declared, not proved, like every fact of this phase. Believed true: a folded axiom
    -- takes its annotations from the axiom and the function bodies it expands, at the instances
    -- the axiom's annotations give, and a fold discards nothing but steps of the evaluator, which
    -- keeps a trigger where it is; procedures and function bodies are unchanged.
    -- `noAssertOnlyCheckAssume` is declared, not proved: the phase rewrites expressions only.
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .staticSingleAssignment, .noBetaRedexes,
                         .noPrecondsFromFuncs, .noNondetGuards, .hasObligationForm,
                         .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas, .noPolymorphicFunctions,
                         .typeAnnotated, .noInits, .treeForm, .exitsCovered,
                         .armsHaveObligations, .noCFGCycles, .onlySmtStrings,
                         .closedFunctionBodies, .groundFunctionBodies, .typesWellKinded,
                         .typesWellKindedAtDeclared, .opsCoreOrMonotyped, .triggerOpsInTriggers,
                         .noAssertOnlyCheckAssume])

end
