/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # A pipeline built from the named phases lifts as the default order does

The named phases of `Strata/Languages/Core.lean` carry the back-links `corePipelinePhases` gives
the same phases. `wpOrder` and `symbolicOrder` spell the default orders of `--vcgen wp` and
`--vcgen symbolic` with them, and `bad`'s failure is `❌ fail` under `--cel-mode gating` through
each, as through the default order. -/

namespace Strata.NamedPhaseLinksTest

private def pgm :=
#strata
program Core;
procedure P(x : int) {
  assert [bad]: int.gt(x, 0);
};
#end

/-- The phases the default order runs before VC generation, as named phases. -/
private def front (o : _root_.Core.VerifyOptions) : List _root_.Core.PipelinePhase :=
  [Core.passTypeCheck o,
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
    let o := { _root_.Core.VerifyOptions.quiet with vcgen := v, celMode := some .gating }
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

end Strata.NamedPhaseLinksTest
