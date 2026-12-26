/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.RoutedSpecsCompose

/-! ## Axioms of the composition of phase obligations along a run -/

/-- info: 'Core.Specification.Analysis.WPPipeline.PhasesRunRouted.eq_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.PhasesRunRouted.eq_id

/-- info: 'Core.Specification.Analysis.WPPipeline.PhasesRunRouted.total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.PhasesRunRouted.total

/-- info: 'Core.Specification.Analysis.WPPipeline.RoutesSpecs.id_back' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.RoutesSpecs.id_back

/-- info: 'Core.Specification.Analysis.WPPipeline.routedSpecsCompose_holds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.routedSpecsCompose_holds

/-- info: 'Core.Specification.Analysis.WPPipeline.EntrySpecHolds.of_keep_imp' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.EntrySpecHolds.of_keep_imp
