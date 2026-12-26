/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.PathExplorer.RefSemWellTyped
import Strata.Languages.Core.PathExplorer.RefSimStructured

/-!
## Axioms of the path explorer's link to the reference semantics

The link of a run of the path explorer (`--vcgen symexec`) over a structured procedure to the
procedure's reference runs (`structured_proc_failure_matched`) depends on the standard axioms only,
as do the generic step simulation's theorem it goes through (`RefSim.failure_matched`) and the
soundness of the structured instance (`structuredRefSim_sound`).
-/

/--
info: 'Core.SymExec.structured_proc_failure_matched' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.structured_proc_failure_matched

/--
info: 'Core.SymExec.RefSim.failure_matched' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.RefSim.failure_matched

/--
info: 'Core.SymExec.structuredRefSim_sound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.structuredRefSim_sound
