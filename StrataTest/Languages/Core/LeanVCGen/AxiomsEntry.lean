/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic.LeanVCGen.EntryFacts
import Strata.Languages.Core.Monadic.LeanVCGen.CheckLemmas

/-! # Axioms of the entry facts, evaluation equations and check readings

Pins the axioms of the main lemmas of `LeanVCGen.EvalLemmas`, `LeanVCGen.EntryFacts` and
`LeanVCGen.CheckLemmas`. Every lemma uses at most `propext`, `Classical.choice` and `Quot.sound`.
-/

open Core.Monadic.LeanVCGen

/--
info: 'Core.Monadic.LeanVCGen.entryVals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms entryVals

/--
info: 'Core.Monadic.LeanVCGen.entry_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms entry_inputs

/--
info: 'Core.Monadic.LeanVCGen.entry_outputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms entry_outputs

/--
info: 'Core.Monadic.LeanVCGen.entry_olds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms entry_olds

/--
info: 'Core.Monadic.LeanVCGen.entry_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms entry_int

/--
info: 'Core.Monadic.LeanVCGen.entry_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms entry_bool

/--
info: 'Core.Monadic.LeanVCGen.entry_preconditions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms entry_preconditions

/--
info: 'Core.Monadic.LeanVCGen.entry_ops' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms entry_ops

/--
info: 'Core.Monadic.LeanVCGen.coreOpsResolve_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coreOpsResolve_core

/--
info: 'Core.Monadic.LeanVCGen.coreOpsResolve_factoryBeforeProcedure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coreOpsResolve_factoryBeforeProcedure

/--
info: 'Core.Monadic.LeanVCGen.factoryBeforeProcedure_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms factoryBeforeProcedure_getElem?

/--
info: 'Core.Monadic.LeanVCGen.chkKeep_kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chkKeep_kept

/--
info: 'Core.Monadic.LeanVCGen.chkKeep_unkept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chkKeep_unkept

/--
info: 'Core.Monadic.LeanVCGen.chkKeep_assume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chkKeep_assume

/--
info: 'Core.Monadic.LeanVCGen.chkKeep_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chkKeep_cover

/--
info: 'Core.Monadic.LeanVCGen.chkKeep_event_assert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chkKeep_event_assert

/--
info: 'Core.Monadic.LeanVCGen.chkOf_event_assume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chkOf_event_assume

/--
info: 'Core.Monadic.LeanVCGen.ref_ofTy_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ref_ofTy_int

/--
info: 'Core.Monadic.LeanVCGen.ref_ofTy_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ref_ofTy_bool

/--
info: 'Core.Monadic.LeanVCGen.ref_storedTy_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ref_storedTy_bool

/--
info: 'Core.Monadic.LeanVCGen.asInt_ofInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms asInt_ofInt

/--
info: 'Core.Monadic.LeanVCGen.asInt_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms asInt_eq_some

/--
info: 'Core.Monadic.LeanVCGen.ref_asBool_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ref_asBool_eq_some

/--
info: 'Core.Monadic.LeanVCGen.eval_intAdd_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_intAdd_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_intSub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_intSub_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_intMul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_intMul_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_intDiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_intDiv_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_intMod_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_intMod_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_intLt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_intLt_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_intLe_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_intLe_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_intGt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_intGt_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_intGe_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_intGe_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_boolAnd_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_boolAnd_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_boolOr_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_boolOr_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_boolImplies_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_boolImplies_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_boolNot_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_boolNot_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_intLit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_intLit_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_boolLit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_boolLit_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_fvar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_fvar_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_ite_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_ite_eq

/--
info: 'Core.Monadic.LeanVCGen.eval_eq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_eq_eq
