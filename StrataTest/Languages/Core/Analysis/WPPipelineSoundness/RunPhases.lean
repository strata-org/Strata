/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.Languages.Core.PipelinePhase

/-! # Running a list of phases, with the final state

The tests of the wp pipeline's soundness statements run a prefix of the pipeline and read the
program and the state it ends in. `runPhases` runs each phase's transform from the state it is
given, setting the trust flag after each phase as the pipeline does
(`PipelinePhase.nextIdentPrefixesTrusted`), and stops at the first error. -/

public meta section

namespace StrataTest.WPPipelineSoundness

open Core Core.Transform

/-- Run `phases` on `p` from the state `s`, and return the result with the state it ends in. -/
def runPhases (phases : List PipelinePhase) (p : Program) (s : CoreTransformState) :
    Except Err Program × CoreTransformState :=
  phases.foldl (init := (.ok p, s)) fun acc φ =>
    match acc with
    | (.ok p, s) =>
      match runWith p φ.transform s with
      | (.ok (_, p'), s') =>
        (.ok p', { s' with identPrefixesTrusted := φ.nextIdentPrefixesTrusted s p' })
      | (.error e, s') => (.error e, s')
    | acc => acc

end StrataTest.WPPipelineSoundness

end
