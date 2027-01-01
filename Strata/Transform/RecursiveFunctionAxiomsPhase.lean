/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.RecursiveFunctionAxiomsFactCorrect

/-! # The `recursiveAxioms` pipeline phase

This file only assembles the phase: the transform is `RecursiveAxioms.run`, and its contract is
proved in `RecursiveFunctionAxiomsFactCorrect`, which imports the transform. -/

public section

/-- Recursive-function axioms pipeline phase.

    Model-preserving: each axiom is an equation the function's definition satisfies, so
    it holds in every model of the program and removes none. `Lambda.mkRecursiveAxioms_holds`
    proves that each axiom holds in every model consistent with the factory, under premises
    that are not all discharged for Core: its premise `hInterp`, that the model stays
    consistent with the factory however it reads the names outside it, is proved only for
    Core's built-ins (`FactoryInterpModel.consistent_of_agrees`), not for the factory of a
    program with its own functions. It changes only function
    declarations, adding axioms, so it preserves every fact about procedure bodies,
    contracts and polymorphism. It does not claim `noBetaRedexes`, which `betaReduce`
    establishes after it.

    It requires `noPrecondsFromFuncs`, so it runs after `precondElim`: an axiom is derived
    from a recursive function's body, and only `precondElim` guards that body by the
    function's preconditions (`PrecondElim.guardRecBody`). Derived from the unguarded body,
    the axiom of a function whose precondition is `false` and whose body is `f(l) + 1` would
    be `f(Nil()) = f(Nil()) + 1`.

    Its contract is proved, but for `typeAnnotated` (`Core.recursiveAxioms_keeps`). -/
def Core.recursiveAxiomsPhase (options : Core.VerifyOptions := Core.VerifyOptions.default) :
    Core.PipelinePhase where
  transform := Core.RecursiveAxioms.run options
  -- It generates no `$__` name.
  maintainsIdentPrefixes := true
  phase.name := "recursiveAxioms"
  requires := factSet![.noPrecondsFromFuncs, .typeAnnotated]
  -- `noAssertOnlyCheckAssume` is proved, as every fact that reads only procedures: the phase
  -- changes functions only (`Core.recursiveAxioms_keeps`).
  preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                       .noLoopMeasures, .staticSingleAssignment,
                       .noPrecondsFromFuncs, .noNondetGuards, .hasObligationForm,
                       .noProcedureContracts, .noPolymorphicProcedures, .noPolymorphicLemmas,
                       .noPolymorphicFunctions, .typeAnnotated, .noInits, .treeForm,
                       .exitsCovered, .armsHaveObligations, .closedFunctionBodies,
                       .groundFunctionBodies, .typesWellKindedAtDeclared, .opsCoreOrMonotyped,
                       .triggerOpsInTriggers, .noAssertOnlyCheckAssume]
  -- `typeAnnotated`: each generated axiom is a function's body applied to a constructor and
  -- folded by the partial evaluator, so its proof needs the evaluator to keep annotations,
  -- which nothing proves yet. Believed true: the axioms are built from annotated bodies and
  -- from constructors annotated at the `@[cases]` parameter's datatype instance, and the
  -- encoder, which rejects an unannotated operator, accepts them on every program the tests run.
  -- `closedFunctionBodies`, `groundFunctionBodies`, `typesWellKindedAtDeclared`,
  -- `opsCoreOrMonotyped`, `triggerOpsInTriggers`, which `stringsToSmt` requires after it, are
  -- declared, not proved. Believed true: it adds axioms only, each a function's body applied to
  -- a constructor annotated at the `@[cases]` parameter's datatype instance and folded, with the
  -- constructor's fields quantified at their types at that instance; it builds no trigger.
  unproved := factSet![.typeAnnotated, .closedFunctionBodies, .groundFunctionBodies,
                       .typesWellKindedAtDeclared, .opsCoreOrMonotyped,
                       .triggerOpsInTriggers]
  preserves_ok := by
    intro f hf hu _ _ _ hp _ _ _ hrun
    refine Core.recursiveAxioms_keeps ?_ hrun hp
    revert hf hu
    cases f <;> decide

end -- public section
