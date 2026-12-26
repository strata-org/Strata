/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.AssertNoCFGBodies

/-! The soundness theorem of `assertNoCFGBodies` rests on the standard axioms only. -/

/--
info: 'Core.Specification.Analysis.WPPipeline.assertNoCFGBodies_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Core.Specification.Analysis.WPPipeline.assertNoCFGBodies_holds

/-- info: 'Core.Specification.Analysis.WPPipeline.assertPhase_runs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.assertPhase_runs
