/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.PathExplorerOverapproxCorrect
import Strata.Languages.Core.PathExplorerOverapproxCFGCorrect

/-!
## Axioms of the path explorer's over-approximation theorems

The over-approximation theorems of the symexec phase (`--vcgen symexec`, the path explorer,
under every merge policy), for a procedure's run, for the pipeline phase and for the phase run on
the type checker's output, depend on the standard axioms only. So do the theorems for CFG bodies
and for every procedure.
-/

/--
info: 'Core.SymExec.symExecProc_structured_overapproximatesTraces' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecProc_structured_overapproximatesTraces

/--
info: 'Core.SymExec.symExecPhase_structuredProc_overapproximatesTraces' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecPhase_structuredProc_overapproximatesTraces

/--
info: 'Core.SymExec.symExecPhase_checks_every_structured_procedure' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecPhase_checks_every_structured_procedure

/--
info: 'Core.SymExec.symExecPhase_checks_every_structured_procedure_of_noFuncs' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecPhase_checks_every_structured_procedure_of_noFuncs

/--
info: 'Core.SymExec.symExecPhase_checks_every_structured_procedure_of_typed' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecPhase_checks_every_structured_procedure_of_typed

/--
info: 'Core.SymExec.symExecPhase_checks_every_structured_procedure_of_typeCheck' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecPhase_checks_every_structured_procedure_of_typeCheck

/--
info: 'Core.SymExec.symExecProc_cfg_overapproximatesTraces' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecProc_cfg_overapproximatesTraces

/--
info: 'Core.SymExec.symExecPhase_cfgProc_overapproximatesTraces' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecPhase_cfgProc_overapproximatesTraces

/--
info: 'Core.SymExec.symExecPhase_checks_every_procedure' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecPhase_checks_every_procedure

/--
info: 'Core.SymExec.symExecPhase_checks_every_procedure_of_typed' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecPhase_checks_every_procedure_of_typed

/--
info: 'Core.SymExec.symExecPhase_checks_every_procedure_of_noFuncs' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecPhase_checks_every_procedure_of_noFuncs

/--
info: 'Core.SymExec.symExecPhase_checks_every_procedure_of_typeCheck' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.symExecPhase_checks_every_procedure_of_typeCheck
