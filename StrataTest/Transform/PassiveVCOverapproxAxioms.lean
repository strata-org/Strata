/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Transform.PassiveVCOverapproxCorrect

/-!
## Axioms of the passive VC over-approximation theorems

The over-approximation theorems of the passive VC phase (`--vcgen usp` and `--vcgen uwp`), for
structured bodies, for CFG bodies and for the pipeline phase in both directions, depend on the
standard axioms only.
-/

/--
info: 'Core.PassiveVC.obligationProc_structured_overapproximatesTraces' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.PassiveVC.obligationProc_structured_overapproximatesTraces

/--
info: 'Core.PassiveVC.obligationProc_cfg_overapproximatesTraces' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.PassiveVC.obligationProc_cfg_overapproximatesTraces

/--
info: 'Core.PassiveVC.passiveVCPipelinePhase_overapproximatesTraces' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.PassiveVC.passiveVCPipelinePhase_overapproximatesTraces

/--
info: 'Core.PassiveVC.passiveVCPipelinePhase_checks_every_procedure' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.PassiveVC.passiveVCPipelinePhase_checks_every_procedure
