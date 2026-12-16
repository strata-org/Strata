/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic.LeanVCGen.Claims
import Strata.Languages.Core.Monadic.LeanVCGen.CheckLemmas
import Strata.Languages.Core.Monadic.LeanVCGen.StepLoops
import Strata.Languages.Core.Monadic.LeanVCGen.CallContracts
import Strata.Languages.Core.Monadic.LeanVCGen.StepCalls
import Strata.Languages.Core.Monadic.LeanVCGen.StepWP
import Strata.Languages.Core.Monadic.LeanVCGen.ObligationsProps
import StrataTest.Languages.Core.LeanVCGen.AxiomsEntry

/-! # Axiom audit of the claims and link theorems of the lean verification modes

This file imports the pins of the entry facts, evaluation equations and check readings
(`AxiomsEntry`). The pins of the claims follow, then those of the check readings with the
factory hypothesis first and of the value equations the closers rewrite with, those of the
lemmas `lean_wp_step` closes the cut obligations of structured loops with, and those of the commit
closer and the contract lemmas of recursive calls, on the compositional semantics and on the
machine, those of the lemmas `lean_wp_step_calls` reads the machine run of an entry procedure
with loops with, up to the next cut, those of the closer of calls of opaque callees, and those of
the evaluation of the instance of a polymorphic callee, and that of the bisection of the rejected
CFG bodies. The generic VC generator's theorems are
pinned in `StrataTest.DL.Semantics.Monadic.VCGenAxioms`. -/

/--
info: 'Core.Specification.Analysis.verdictCorrect_valid_evalInterp_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Core.Specification.Analysis.verdictCorrect_valid_evalInterp_iff

/--
info: 'Core.Monadic.LeanVCGen.compCert_iff_stepCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.compCert_iff_stepCert

/--
info: 'Core.Monadic.LeanVCGen.leanVerdictClaim_of_stepCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.leanVerdictClaim_of_stepCert

/--
info: 'Core.Monadic.LeanVCGen.leanVerdictClaim_of_compCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.leanVerdictClaim_of_compCert

/--
info: 'Core.Monadic.LeanVCGen.leanVerdictClaim_iff_denote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.leanVerdictClaim_iff_denote

/--
info: 'Core.Monadic.LeanVCGen.leanReport_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.leanReport_sound

/--
info: 'Core.Monadic.LeanVCGen.entryVerdict_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.entryVerdict_valid_iff

/--
info: 'Core.Monadic.LeanVCGen.deductiveVerificationOnCore_iff_leanVerdictClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.deductiveVerificationOnCore_iff_leanVerdictClaim

/--
info: 'Core.Monadic.LeanVCGen.chkKeep_event_assert_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.chkKeep_event_assert_of

/--
info: 'Core.Monadic.LeanVCGen.chkKeep_assert_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.chkKeep_assert_of

/--
info: 'Core.Monadic.LeanVCGen.chkOf_event_assume_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.chkOf_event_assume_of

/--
info: 'Core.Monadic.LeanVCGen.eval_eq_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.eval_eq_eq_of

/--
info: 'Core.Monadic.LeanVCGen.denoteEval_eq_some_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.denoteEval_eq_some_ref

/--
info: 'Core.Monadic.LeanVCGen.ofInt_tc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.ofInt_tc_eq

/--
info: 'Core.Monadic.LeanVCGen.ofBool_tc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.ofBool_tc_eq

/--
info: 'Core.Monadic.LeanVCGen.ofInt_sort_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.ofInt_sort_eq

/--
info: 'Core.Monadic.LeanVCGen.ofBool_sort_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.ofBool_sort_eq

/--
info: 'Imperative.Monadic.MConfig.step_padN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.MConfig.step_padN

/--
info: 'Imperative.Monadic.MConfig.step_plugCtx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.MConfig.step_plugCtx

/--
info: 'Imperative.Monadic.wpUntil_unpad1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.wpUntil_unpad1

/--
info: 'Imperative.Monadic.wpUntil_unpad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.wpUntil_unpad

/--
info: 'Core.Monadic.LeanVCGen.loopCut_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.loopCut_cover

/--
info: 'Core.Monadic.LeanVCGen.wpUntil_loop_unpadD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.wpUntil_loop_unpadD

/--
info: 'Core.Monadic.LeanVCGen.isSome_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.isSome_update

/--
info: 'Core.Monadic.LeanVCGen.isSome_project' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.isSome_project

/-! The closer of commits and the contract lemmas of recursive calls. -/

/--
info: 'Imperative.Monadic.allAcc_nil' does not depend on any axioms
-/
#guard_msgs in
#print axioms Imperative.Monadic.allAcc_nil

/--
info: 'Imperative.Monadic.allAcc_cons' does not depend on any axioms
-/
#guard_msgs in
#print axioms Imperative.Monadic.allAcc_cons

/--
info: 'Imperative.Monadic.allAcc_append' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.allAcc_append

/--
info: 'Imperative.Monadic.wp_commit_of_allAcc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Imperative.Monadic.wp_commit_of_allAcc

/--
info: 'Core.Monadic.LeanVCGen.wp_of_meetsContracts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.wp_of_meetsContracts

/--
info: 'Core.Monadic.LeanVCGen.wp_of_meetsContracts_proc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.wp_of_meetsContracts_proc

/--
info: 'Core.Monadic.LeanVCGen.meetsContracts_callMeaning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.meetsContracts_callMeaning

/--
info: 'Core.Monadic.LeanVCGen.wp_callStep_of_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.wp_callStep_of_body

/--
info: 'Core.Monadic.LeanVCGen.compCert_of_contracts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.compCert_of_contracts

/--
info: 'Core.Monadic.LeanVCGen.wp_mrun_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.wp_mrun_call

/--
info: 'Core.Monadic.LeanVCGen.stepCert_of_contracts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.stepCert_of_contracts

/--
info: 'Imperative.Monadic.iter_padRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.iter_padRel

/--
info: 'Imperative.Monadic.wp_iterUntil_padRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.wp_iterUntil_padRel

/--
info: 'Imperative.Monadic.wp_stepUntil_unpad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.wp_stepUntil_unpad

/--
info: 'Core.Monadic.LeanVCGen.loopCut_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.loopCut_frames

/--
info: 'Core.Monadic.LeanVCGen.machineCut_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.machineCut_frames

/--
info: 'Core.Monadic.LeanVCGen.wp_stepUntil_loop_unpadD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.wp_stepUntil_loop_unpadD

/--
info: 'Core.Monadic.LeanVCGen.kruns_iterUntil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.kruns_iterUntil

/--
info: 'Core.Monadic.LeanVCGen.wp_until_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.wp_until_call

/--
info: 'Imperative.Monadic.wp_opaqueCall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.wp_opaqueCall

/-- info: 'Imperative.Monadic.havocsTo_of_havocWith' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Imperative.Monadic.havocsTo_of_havocWith

/-- info: 'Imperative.Monadic.noFail_stuck' does not depend on any axioms -/
#guard_msgs in
#print axioms Imperative.Monadic.noFail_stuck

/--
info: 'Core.Monadic.LeanVCGen.typeInstantiatedCallee_eq_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.typeInstantiatedCallee_eq_L

/--
info: 'Core.Monadic.LeanVCGen.instantiateTypes_eq_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.instantiateTypes_eq_L

/--
info: 'Core.Monadic.LeanVCGen.subst_ofScopes_eq_substL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.subst_ofScopes_eq_substL

/--
info: 'Core.Monadic.LeanVCGen.mapTys_eq_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.mapTys_eq_L

/--
info: 'Core.Monadic.LeanVCGen.bisectAccepted_eq_filter' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.LeanVCGen.bisectAccepted_eq_filter
