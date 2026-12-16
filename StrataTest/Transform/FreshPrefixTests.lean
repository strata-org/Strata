/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CoreTransformProps
public import Strata.Util.NameProofs
public import Strata.Util.StringProps
public import Strata.Languages.Core.NameSetsProps
public import Strata.Languages.Core.Logic.LangDefProps
public import Strata.Transform.InsertLoopInvariantAssertsCoreCorrect
public import Strata.Transform.LoopElimCoreCorrect
public import Strata.Transform.CallElimProps
public import Strata.Transform.CallElimCorrect
public import Strata.Languages.Core.ProcedureProps
public meta import Strata.Transform.CoreTransform

/-! # Fresh prefixes

`Strata.Name.freshPrefix names B` is the shortest extension of `B` by underscores that no name of
`names` starts with: `B` itself when no name starts with `B`. -/

namespace Core.Transform.FreshPrefixTests

open Strata.Name (freshPrefix)

-- No name starts with the base: the base itself.
#guard freshPrefix ["x", "$__other_0"] "$__ndelim" == "$__ndelim"
-- A name starts with the base: the shortest extension by underscores no name starts with.
#guard freshPrefix ["$__ndelim_ite$_0"] "$__ndelim" == "$__ndelim__"
#guard freshPrefix ["$__ndelimx"] "$__ndelim" == "$__ndelim_"
#guard freshPrefix ["$__ndelim_x", "$__ndelim__y", "$__ndelim___"] "$__ndelim" ==
  "$__ndelim____"

/--
info: 'Strata.Name.freshPrefix_free'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Name.freshPrefix_free

/--
info: 'Core.Program.freshPrefix_free'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.freshPrefix_free

/--
info: 'Strata.Name.freshPrefix_prefix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Name.freshPrefix_prefix

/--
info: 'Core.Program.freshPrefix_prefix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.freshPrefix_prefix

/--
info: 'String.startsWith_false_of_prefix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms String.startsWith_false_of_prefix

/--
info: 'Core.Program.startsWith_freshPrefix_false'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.startsWith_freshPrefix_false

/--
info: 'Core.Program.mem_internalNames_of_formal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.mem_internalNames_of_formal

/--
info: 'Core.Program.mem_internalNames_of_body'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.mem_internalNames_of_body

/--
info: 'Core.Logic.blockInitEnvWF_extend_of_fresh'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Logic.blockInitEnvWF_extend_of_fresh

/--
info: 'Core.Logic.BlockInitEnvWF.of_extend'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Logic.BlockInitEnvWF.of_extend

/--
info: 'Core.Logic.CFGInitEnvWF.of_extend'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Logic.CFGInitEnvWF.of_extend

/--
info: 'Core.Procedure.entryScope_of_instantiateTypes'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Procedure.entryScope_of_instantiateTypes

/--
info: 'Core.CallElim.callElim'_eq_phaseNames'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.CallElim.callElim'_eq_phaseNames

/--
info: 'Core.Logic.prefixes_apart_of_prefix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.Logic.prefixes_apart_of_prefix

/--
info: 'Core.InsertLoopInvAsserts.measurePrefix_isInternal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.InsertLoopInvAsserts.measurePrefix_isInternal

/--
info: 'Core.InsertLoopInvAsserts.procWellTyped_of_blockRel_prefix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.InsertLoopInvAsserts.procWellTyped_of_blockRel_prefix

/--
info: 'Core.InsertLoopInvAsserts.insertLoopInvariantAssertsPipelinePhase_preservesWellTyped'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.InsertLoopInvAsserts.insertLoopInvariantAssertsPipelinePhase_preservesWellTyped

/--
info: 'Core.LoopElim.loopElimPrefix_isInternal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.LoopElim.loopElimPrefix_isInternal

/--
info: 'Core.LoopElim.loopElimPipelinePhase_preservesWellTyped'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.LoopElim.loopElimPipelinePhase_preservesWellTyped

/--
info: 'Core.CallElim.calleeFormalsNotReserved_chosenPrefix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.CallElim.calleeFormalsNotReserved_chosenPrefix

end Core.Transform.FreshPrefixTests
