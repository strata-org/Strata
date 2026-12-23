/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier
import StrataTest.Languages.Core.Tests.LiftWorkBudgetTestUtils
local instance : _root_.Core.LiftWorkBudget := _root_.Core.testLiftWorkBudget


/-! # A pipeline built from the named phases lifts as the default order does

The named phases of `Strata/Languages/Core.lean` carry the back-links `corePipelinePhases` gives
the same phases. `wpOrder` and `symbolicOrder` spell the default orders of `--vcgen wp` and
`--vcgen symbolic` with them, and `bad`'s failure is `❌ fail` under `--cel-mode gating` through
each, as through the default order. The default order of `--vcgen symexec`, spelled as
`--phases` takes it (resolved from the named phases, as the command line resolves it), gives
each phase the link the default order gives it, and `bad` is `❌ fail` through it too. -/

namespace Strata.NamedPhaseLinksTest

private def pgm :=
#strata
program Core;
procedure P(x : int) {
  check [bad]: int.gt(x, 0);
};
#end

/-- The phases the default order runs before VC generation, as named phases. -/
private def front (o : _root_.Core.VerifyOptions) : List _root_.Core.PipelinePhase :=
  [Core.passTypeCheck o, _root_.Core.unchangedLabelCexLink _root_.Core.desugarAssertsPipelinePhase,
   _root_.Core.unchangedLabelCexLink (_root_.Core.ProgramFact.assertPhase .noCFGBodies),
   Core.passCallElim, Core.passTermCheck, Core.passPrecondElim o, Core.passSeqTotalize,
   Core.passInsertLoopInvariantAsserts, Core.passLoopElim, Core.passGenOpaqueTypeParams,
   Core.passMonomorphizeFunctions, Core.passSimplify, Core.passNondetElim]

/-- The default order of `--vcgen wp`, as named phases. -/
private def wpOrder (o : _root_.Core.VerifyOptions) : List _root_.Core.PipelinePhase :=
  front o ++ [Core.passDeclObligations o, Core.passWP, Core.passSSA, Core.passWPLoop,
    Core.passBetaReduce, Core.passContextualRewrite, Core.passLambdaLift,
    Core.passSeparateVarNames]

/-- The default order of `--vcgen symbolic`, as named phases. -/
private def symbolicOrder (o : _root_.Core.VerifyOptions) : List _root_.Core.PipelinePhase :=
  front o ++ [Core.passSymbolicEval o, Core.passBetaReduce, Core.passCommonSubexprElim,
    Core.passLambdaLift, Core.passSeparateVarNames]

/-- The verdict of `bad` under `--cel-mode gating` through the named-phase order of each VC
    generator. -/
private def report : IO Unit := do
  for v in [_root_.Core.VCGenMode.symbolic, .wp] do
    let o := { _root_.Core.VerifyOptions.quiet with vcgen := v, celMode := .gating }
    let phases := if v == .wp then wpOrder o else symbolicOrder o
    match _root_.Core.ValidatedPipeline.ofList phases with
    | .error e => IO.println s!"{repr v}: invalid order: {e}"
    | .ok vp =>
      let rs ← Core.verify pgm (options := o) (pipeline := some vp)
      for r in rs do IO.println s!"{repr v}: {r.obligation.label} {r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic: bad ❌ fail
Core.VCGenMode.wp: bad ❌ fail
-/
#guard_msgs in
#eval report

/-- The spellings of the phases of `ps` that have no counterexample link. -/
private def unlinked (ps : List _root_.Core.PipelinePhase) : List String :=
  ps.filterMap fun p => match p.buildBackLink default default with
    | .unavailable _ => some p.spelling
    | _ => none

/-- For each VC generator, the phases of its default order with no link, and the same for that
    order resolved from the named phases (`Core.resolvePhases`, at the options of a run without
    `--vcgen`, as `--phases` is resolved); then `bad`'s verdict under `--cel-mode gating`
    through the resolved order of `--vcgen symexec`. -/
private def resolvedReport : IO Unit := do
  let base := { _root_.Core.VerifyOptions.quiet with celMode := .gating }
  for v in [_root_.Core.VCGenMode.symbolic, .wp, .symexec .never, .symexec .always] do
    let dflt := _root_.Core.corePipelinePhases { base with vcgen := v }
    match Core.resolvePhases (Core.nameablePhases base) (dflt.map (·.spelling))
        (options := base) with
    | .error e => IO.println s!"{repr v}: {e}"
    | .ok rs =>
      IO.println s!"{repr v}: default {unlinked dflt}, resolved {unlinked rs}"
      if v matches .symexec _ then
        match Core.validatePipelineRepairing rs with
        | .error e => IO.println s!"  invalid order: {e}"
        | .ok (vp, _) =>
          let rs ← Core.verify pgm (options := base) (pipeline := some vp)
          for r in rs do IO.println s!"  {r.obligation.label} {r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic: default [], resolved []
Core.VCGenMode.wp: default [], resolved []
Core.VCGenMode.symexec (Core.MergeMode.never): default [], resolved []
  bad ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always): default [], resolved []
  bad ❌ fail
-/
#guard_msgs in
#eval resolvedReport

end Strata.NamedPhaseLinksTest
