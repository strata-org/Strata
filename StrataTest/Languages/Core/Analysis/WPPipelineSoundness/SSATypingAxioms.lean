/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.SSATypingProgram

/-! ## Axioms of the SSA phase's typing over the state -/

/-- info: 'Core.Specification.Analysis.WPPipeline.wpFactory_constr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.wpFactory_constr

/-- info: 'Core.Specification.Analysis.WPPipeline.isGroundConstr_of_wpFactory'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.isGroundConstr_of_wpFactory

/-- info: 'Core.Specification.Analysis.WPPipeline.ssaList_wellTyped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.ssaList_wellTyped

/-- info: 'Core.Specification.Analysis.WPPipeline.ssaProc_wellTyped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.ssaProc_wellTyped

/-- info: 'Core.Specification.Analysis.WPPipeline.ssa_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.ssa_typedOverState
