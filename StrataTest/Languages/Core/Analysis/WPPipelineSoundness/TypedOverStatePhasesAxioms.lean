/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypedOverStatePhases

/-! ## Axioms of the phases that keep programs well typed over the state -/

/-- info: 'Core.Specification.Analysis.WPPipeline.Inv.typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.Inv.typedOverState

/-- info: 'Core.Specification.Analysis.WPPipeline.Inv.genWF' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.Inv.genWF

/-- info: 'Core.Specification.Analysis.WPPipeline.TypedOverState.of_preservesWellTyped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.TypedOverState.of_preservesWellTyped

/-- info: 'Core.Specification.Analysis.WPPipeline.insertLoopInvariantAsserts_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.insertLoopInvariantAsserts_typedOverState

/-- info: 'Core.Specification.Analysis.WPPipeline.loopElim_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.loopElim_typedOverState

/-- info: 'Core.Specification.Analysis.WPPipeline.genOpaqueTypeParams_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.genOpaqueTypeParams_typedOverState

/-- info: 'Core.Specification.Analysis.WPPipeline.monomorphizeFunctions_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.monomorphizeFunctions_typedOverState
