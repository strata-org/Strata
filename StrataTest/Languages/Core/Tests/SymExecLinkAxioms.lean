/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.PathExplorer.RefSemWellTyped
import Strata.Languages.Core.PathExplorer.RefSemWellTypedCFG
import Strata.Languages.Core.PathExplorer.RefSimMergeCover
import Strata.Languages.Core.PathExplorer.RefSimMergeCoverCFG
import Strata.Languages.Core.PathExplorer.RefSimStructured

/-!
## Axioms of the path explorer's link to the reference semantics

The links of a run of the path explorer (`--vcgen symexec`) over a procedure to the procedure's
reference runs, for the merge policy `never` (`structured_proc_failure_matched` for a structured
body, `cfg_proc_failure_matched` for a CFG body) and under any merge policy
(`structured_proc_failure_matched_anyPolicy`, `cfg_proc_failure_matched_anyPolicy`), depend on
the standard axioms only, as do the generic step simulation's theorems they go through
(`RefSim.failure_matched`, for runs that never merge, and `RefSim.symCovered_failure_matched`)
and the soundness of the structured instance (`structuredRefSim_sound`).
-/

/--
info: 'Core.SymExec.structured_proc_failure_matched' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.structured_proc_failure_matched

/--
info: 'Core.SymExec.structured_proc_failure_matched_anyPolicy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.structured_proc_failure_matched_anyPolicy

/--
info: 'Core.SymExec.cfg_proc_failure_matched' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.cfg_proc_failure_matched

/--
info: 'Core.SymExec.cfg_proc_failure_matched_anyPolicy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.cfg_proc_failure_matched_anyPolicy

/--
info: 'Core.SymExec.RefSim.failure_matched' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.RefSim.failure_matched

/--
info: 'Core.SymExec.RefSim.symCovered_failure_matched' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.RefSim.symCovered_failure_matched

/--
info: 'Core.SymExec.structuredRefSim_sound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.structuredRefSim_sound
