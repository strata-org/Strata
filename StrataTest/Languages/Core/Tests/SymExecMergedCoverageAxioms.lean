/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.PathExplorerMergedCoverage
import Strata.Languages.Core.PathExplorerSymTable

/-!
## Axioms of the path explorer's coverage theorems under every merge policy

The coverage theorems of the path explorer (`--vcgen symexec`) under every merge policy, with
obligations and with one table of the run's symbols, the never-merge coverage theorems, and the
facts they use about what the two branches of a merge share, depend on the standard axioms only.
-/

/--
info: 'Core.SymExec.exploreWith_covers_anyPolicy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.exploreWith_covers_anyPolicy

/--
info: 'Core.SymExec.exploreWith_covers' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.exploreWith_covers

/--
info: 'Core.SymExec.exploreWith_covers_complete' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.exploreWith_covers_complete

/--
info: 'Core.SymExec.exploreWith_covers_obls_anyPolicy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.exploreWith_covers_obls_anyPolicy

/--
info: 'Core.SymExec.exploreWith_covers_obls_anyPolicy_complete' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.exploreWith_covers_obls_anyPolicy_complete

/--
info: 'Core.SymExec.exploreWith_covers_symTable' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.exploreWith_covers_symTable

/--
info: 'Core.SymExec.structured_covers_symTable' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.structured_covers_symTable

/--
info: 'Core.SymExec.cfg_covers_symTable' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.cfg_covers_symTable

/--
info: 'Core.SymExec.mergeBranches_forkBase' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.mergeBranches_forkBase

/--
info: 'Core.SymExec.mergeBranches_types' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.mergeBranches_types

/--
info: 'Core.SymExec.structuredShape_stepForkShared' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.structuredShape_stepForkShared

/--
info: 'Core.SymExec.cfgShape_stepForkShared' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.cfgShape_stepForkShared

/--
info: 'Core.SymExec.SiblingLaw.joinAgree' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.SiblingLaw.joinAgree

/--
info: 'Core.SymExec.cfgShape_siblingKeeps' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.cfgShape_siblingKeeps

/--
info: 'Core.SymExec.structuredShape_siblingKeeps_stmts' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.structuredShape_siblingKeeps_stmts

/--
info: 'Core.SymExec.structuredShape_siblingLaw' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.structuredShape_siblingLaw

/--
info: 'Core.SymExec.cfgShape_siblingLaw' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.SymExec.cfgShape_siblingLaw
