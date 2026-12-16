/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Transform.CallElimTraces.Sim
import Strata.Transform.CallElimTraces.Frame

/-! # Tests for the call-elimination trace layer

The key theorems of the trace layer rest on the standard axioms only. -/

/-- info: 'Core.CallElimTraces.sim_star' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.CallElimTraces.sim_star

/-- info: 'Core.CallElimTraces.sim_starI' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.CallElimTraces.sim_starI

/-- info: 'Core.CallElimTraces.bigStepE_keeps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.CallElimTraces.bigStepE_keeps

/-- info: 'Core.CallElimTraces.transfers_trRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.CallElimTraces.transfers_trRel
