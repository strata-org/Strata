/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CallElim
public import Strata.Languages.Core.PipelinePhase

/-! # The `callElim` pipeline phase

This file only assembles the phase: the transform is `CallElim.callElim'`, in `CallElim`. -/

namespace Core

public section

/-- Call-elimination pipeline phase: the transform replaces procedure calls
    with assert/havoc/assume sequences, in structured bodies and in CFG blocks. If the
    obligation's path includes labels from call elimination, the callee body was replaced by
    its contract, which is an over-approximation. A call to an opaque procedure (`Body.isOpaque`)
    is not: its contract is its call semantics, so its postcondition assumptions carry
    `callElimPostPrefix`, which is not a marker. A marker of a havoc (`callElimHavocPrefix`) has
    the condition `true`, so where `--vcgen wp` keeps it under its reach condition
    (`markerGuards`), a counterexample that falsifies that condition does not pass the call; a
    postcondition assumption is a marker on every path that keeps it. The `init`s that replace a
    call in a CFG block on a cycle are rejected by `CFG.typeCheck` (`checkNoLoopInits`) if the
    body is checked again. It names its temporaries under `CallElim.chosenPrefix p` and its opaque
    types under `CallElim.chosenTyPrefix p`, prefixes that no internal name of the program starts
    with (`Program.freshPrefix`), so no temporary or opaque type is a name of the program.
    The labels of the assertions and assumptions it generates avoid the program's labels under
    its prefix (`CallElim.takenLabels`). Since the prefixes are fresh by construction, it claims
    none (`Transform.withClaimedPrefixes` with no prefix), whose check could only report a
    conflict no name has. It records
    `CallElim.callElimPrefix`, which its temporaries' prefix and its labels start with, only when
    it eliminated a call, and the opaque types' prefix only when it declared an opaque type. A
    program with a label that has the prefix of a marker, or of a
    precondition assumption (`callElimPrePrefix`), is rejected in any case. -/
def callElimPipelinePhase : PipelinePhase where
  maintainsIdentPrefixes := true
  transform p :=
    -- `CallElim.chosenPrefix p`, `CallElim.chosenTyPrefix p` and `CallElim.takenLabels p`, from
    -- one walk of the program.
    let names := p.internalNames
    let tp := Strata.Name.freshPrefix names CallElim.callElimPrefix
    let ty := Strata.Name.freshPrefix names CallElim.callElimTyPrefix
    Transform.withClaimedPrefixes "callElim" [] p
      (fun _ => do
        rejectMarkerLabels "call elimination" CallElim.callElimAssumePrefix p
        rejectMarkerLabels "call elimination" CallElim.callElimHavocPrefix p
        rejectMarkerLabels "call elimination" CallElim.callElimPrePrefix p
          (what := "precondition assumptions")
        CallElim.callElim' p tp ty (namesWithPrefix names CallElim.callElimPrefix).toList)
      (recorded := fun changed out =>
        (if changed then [CallElim.callElimPrefix] else []) ++
        (if Transform.declaresWithPrefix out ty then [ty] else []))
  phase.name := "callElim"
  phase.validationPrefixes := [CallElim.callElimAssumePrefix]
  -- A call to a callee without postconditions becomes a bare `havoc` of its outputs.
  phase.leavesUnmarkedAbstractions := true
  -- A callee precondition checked at a call site is not an assertion of the input: it is
  -- reported on a line of its own, under its label and the call site's metadata.
  phase.origin := some (generatedByMark CallElim.generatedMark)
  phase.getValidation obligation :=
    markerValidation obligation [CallElim.callElimAssumePrefix, CallElim.callElimHavocPrefix]
      (guarded := [CallElim.callElimHavocPrefix])
  phase.getAssertDescription label :=
    if label.startsWith CallElim.callElimAssertPrefix then
      let stripped := label.drop CallElim.callElimAssertPrefix.length |>.toString
      let parts := stripped.splitOn "_"
      let originalLabel := if parts.length > 1 then
        "_".intercalate (parts.dropLast)
      else stripped
      if originalLabel == "requires" || originalLabel.startsWith "requires_" then
        some "precondition"
      else
        some s!"precondition '{originalLabel}'"
    else none
  -- Two facts are unclaimed. `staticSingleAssignment`, because the replacement
  -- havocs the call's outputs. `noBetaRedexes`, because instantiating the
  -- callee's contract can leave an application of an abstraction behind when a
  -- function-typed formal is given one.
  -- `wellFormedCalls`, because the replacement pairs each argument with the
  -- callee's parameter at its position.
  -- `typeAnnotated` is required and preserved: the replacement uses the annotated variables and
  -- argument expressions of the call.
  requires := factSet![.wellFormedCalls, .typeAnnotated]
  establishes := factSet![.noCalls]
  -- `wellFormedCalls` holds of the output, which has no calls.
  -- `noAssertOnlyCheckAssume` is declared, like every fact of this phase: it checks a callee's
  -- preconditions with `check` and assumes its postconditions. Proved outside the contract
  -- (`callElim_keeps_noAsserts`, `Strata/Transform/PhaseTransportNoAsserts.lean`).
  preserves := factSet![.wellFormedCalls, .noCFGBodies, .noLoops, .noLoopInvariants,
                      .noLoopMeasures, .noPrecondsFromFuncs, .noNondetGuards, .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered, .noCFGCycles,
                         .closedFunctionBodies,
                         .typesWellKinded, .typesWellKindedAtDeclared,
                         .triggerOpsInTriggers, .noAssertOnlyCheckAssume]

end -- public section

end Core
