/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.GroundAnnotsFacts

/-! The theorems about the facts of ground annotations rest on the standard axioms only. -/

/--
info: 'Core.Specification.Analysis.WPPipeline.ProgSigTypeArgs.of_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Core.Specification.Analysis.WPPipeline.ProgSigTypeArgs.of_sub

/--
info: 'Core.Specification.Analysis.WPPipeline.ProgFuncsTyVarFree.of_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Core.Specification.Analysis.WPPipeline.ProgFuncsTyVarFree.of_sub

/--
info: 'Core.Specification.Analysis.WPPipeline.ProgFuncAnnotsGround.of_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Core.Specification.Analysis.WPPipeline.ProgFuncAnnotsGround.of_sub

/--
info: 'Core.Specification.Analysis.WPPipeline.ProgAnnotsGround.of_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Core.Specification.Analysis.WPPipeline.ProgAnnotsGround.of_sub

/--
info: 'Core.Specification.Analysis.WPPipeline.OpsOver.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Specification.Analysis.WPPipeline.OpsOver.mono

/--
info: 'Core.Specification.Analysis.WPPipeline.ProgOpsOver.of_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Specification.Analysis.WPPipeline.ProgOpsOver.of_sub

/--
info: 'Core.Specification.Analysis.WPPipeline.ProgOpsOver.own' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Specification.Analysis.WPPipeline.ProgOpsOver.own

/--
info: 'Core.Specification.Analysis.WPPipeline.ProgOpsOver.of_sub_own' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Core.Specification.Analysis.WPPipeline.ProgOpsOver.of_sub_own
