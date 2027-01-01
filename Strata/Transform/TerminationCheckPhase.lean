/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.TerminationCheckFactCorrect
import Strata.Transform.CoreTransformProps
import Strata.Transform.AddedDeclPrefixes
import Strata.Languages.Core.AbstractCalls

/-! # The `termCheck` pipeline phase

This file only assembles the phase: the transform is in `TerminationCheck`, and the proofs of
its contract are in `TerminationCheckFactCorrect`, which imports the transform. -/

namespace Core

public section

/-- The prefixes termination checking records for its run from `p` to `out`
    (`Program.addedDeclPrefixes`). The declarations it adds include its lemmas
    `{f}_terminates_{i}`, named after the functions `f` of `p`. -/
def TermCheck.lemmaPrefixes (p out : Program) : List String :=
  Program.addedDeclPrefixes p out

/-- TermCheck pipeline phase: generates termination-checking lemmas for
    recursive functions. Model-preserving because it only adds new lemmas,
    adtRank functions and their axioms. It keeps every procedure as it is, whatever its
    body.

    Its contract is proved, but for `typeAnnotated` and the facts `stringsToSmt` requires
    (`termCheck_keeps`). -/
def termCheckPipelinePhase : PipelinePhase where
  -- Its lemmas name the type parameters of a callee that a call does not determine with
  -- `termTyVarPrefix`, apart from the program's names when the program may use it
  -- (`Program.takenWithPrefix`); the prefix is recorded when the run added a lemma. They bind
  -- the type variables of abstracted calls with `abstractTyPrefix`, apart from the type
  -- variables in scope in each lemma (`Lemma.forallAbstractingCalls`), so the pass only records
  -- it. It also records `TermCheck.lemmaPrefixes`.
  transform p := Transform.recordIdentPrefixes [abstractTyPrefix] p <|
    Transform.withClaimedPrefixes "termCheck" [TermCheck.termTyVarPrefix] p
      (fun free => TermCheck.termCheck p (p.takenWithPrefix (!free) TermCheck.termTyVarPrefix))
      (recorded := fun changed out => if changed then
        TermCheck.termTyVarPrefix :: TermCheck.lemmaPrefixes p out else [])
  maintainsIdentPrefixes := true
  phase.name := "termCheck"
  requires := factSet![.typeAnnotated]
  -- `noBetaRedexes` is not claimed because a call's measure is instantiated by
  -- substituting the call's arguments, and a function-typed parameter applied to
  -- an abstraction argument leaves a redex behind. `noPolymorphicFunctions` is not
  -- claimed because a rank function is generic in its datatype's type parameters;
  -- `monomorphizeFunctions`, which runs after `termCheck`, specializes it.
  -- `noAssertOnlyCheckAssume` is proved, as every fact that reads only procedures: the phase keeps
  -- every procedure (`termCheck_keeps`).
  preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                       .noLoopMeasures, .staticSingleAssignment,
                       .noPrecondsFromFuncs, .noNondetGuards, .noProcedureContracts,
                       .typeAnnotated, .noInits, .exitsCovered, .noCFGCycles,
                       .closedFunctionBodies, .typesWellKinded, .typesWellKindedAtDeclared,
                       .triggerOpsInTriggers, .noAssertOnlyCheckAssume]
  -- `typeAnnotated`: every generated rank function, axiom and lemma has to be shown fully
  -- annotated, through the measures, the specialized rank axioms and the abstraction of
  -- the block's calls in each lemma. Believed true: the generators annotate every operator
  -- they build, `TermCheckContractTests` checks it on the programs it runs, and a rank whose
  -- instance is unknown is annotated at the callee's declared type.
  -- `closedFunctionBodies`, `typesWellKinded`, `triggerOpsInTriggers`, which `stringsToSmt`
  -- requires after it: they read functions and types, which `termCheck_keeps` does not cover.
  -- Believed true: the rank functions it adds have no body and no axiom, their types are a
  -- datatype applied to its parameters and `int`, and no generated expression builds a trigger.
  unproved := factSet![.typeAnnotated, .closedFunctionBodies, .typesWellKinded, .typesWellKindedAtDeclared,
                       .triggerOpsInTriggers]
  phase.origin := some (generatedByMark TermCheck.generatedMark)
  preserves_ok := by
    intro f hf hu _ _ _ hp _ _ _ hrun
    obtain ⟨_, hrun₀, rfl⟩ := Transform.recordIdentPrefixes_run hrun
    obtain ⟨_, _, _, _, hrun₁, -, rfl⟩ := Transform.withClaimedPrefixes_run hrun₀
    refine ProgramFact.holds_of_decls_eq ?_ (termCheck_keeps ?_ hrun₁ hp)
    · rfl
    revert hf hu
    cases f <;> decide

end -- public section

end Core
