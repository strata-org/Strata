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
    body is checked again. It claims the prefixes of its names (`Transform.withClaimedPrefixes`):
    only when the program may use them do its temporaries avoid the program's variable names
    and its opaque types the program's type names. The labels of the assertions and assumptions
    it generates avoid the program's internal names under `callElimPrefix`
    (`CallElim.takenLabels`) in any case. It records `callElimPrefix` only when it
    eliminated a call, and `callElimTyPrefix` only when it declared an opaque type, so that
    running it again on its output does not find its own prefixes recorded and warn. A program
    with a label that has the prefix of a marker, or of a precondition assumption
    (`callElimPrePrefix`), is rejected in any case. -/
def callElimPipelinePhase : PipelinePhase where
  maintainsIdentPrefixes := true
  transform p :=
    Transform.withClaimedPrefixes "callElim" [CallElim.callElimTyPrefix, CallElim.callElimPrefix]
      p
      (fun free => do
        rejectMarkerLabels "call elimination" CallElim.callElimAssumePrefix p
        rejectMarkerLabels "call elimination" CallElim.callElimHavocPrefix p
        rejectMarkerLabels "call elimination" CallElim.callElimPrePrefix p
          (what := "precondition assumptions")
        CallElim.callElim' p (avoid := !free))
      (recorded := fun changed out =>
        (if changed then [CallElim.callElimPrefix] else []) ++
        (if Transform.declaresWithPrefix out CallElim.callElimTyPrefix then
          [CallElim.callElimTyPrefix] else []))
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
  preserves := factSet![.wellFormedCalls, .noCFGBodies, .noLoops, .noLoopInvariants,
                      .noLoopMeasures, .noPrecondsFromFuncs, .noNondetGuards, .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered, .noCFGCycles,
                         .closedFunctionBodies,
                         .typesWellKinded, .typesWellKindedAtDeclared,
                         .triggerOpsInTriggers]

end -- public section

end Core
