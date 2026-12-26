/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Semantics.Monadic
import Strata.DL.Semantics.Monadic.VCGen.Tactic
import Strata.DL.Semantics.Monadic.VCGen.Stutter
import Strata.DL.Semantics.Monadic.VCGen.PartialCut

/-! # Axiom audit of the generic VC generator

The rules of `if`, `dite` and list membership that `wp_vcgen` applies besides the framework's
spec lemmas (pinned in `SpecAxioms.lean`), the transfer of `wpUntil` along a simulation that
VC-closing tactics use, and the partial-correctness cut rule with its transfers along a
simulation. -/

/-- info: 'Strata.Semantics.Monadic.wp_spec_ite' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_ite

/-- info: 'Strata.Semantics.Monadic.wp_spec_dite' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_dite

/-- info: 'Strata.Semantics.Monadic.ite_prop_intro' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.ite_prop_intro

/-- info: 'Strata.Semantics.Monadic.ite_pos_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.ite_pos_eq

/-- info: 'Strata.Semantics.Monadic.ite_neg_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.ite_neg_eq

/-- info: 'Strata.Semantics.Monadic.forall_mem_nil_intro' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.forall_mem_nil_intro

/-- info: 'Strata.Semantics.Monadic.forall_mem_cons_intro' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.forall_mem_cons_intro

/--
info: 'Strata.Semantics.Monadic.wpUntil_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wpUntil_of_rel

/--
info: 'Strata.Semantics.Monadic.iter_eq_iterUntil_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.iter_eq_iterUntil_bind

/--
info: 'Strata.Semantics.Monadic.iterUntil_fuel_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.iterUntil_fuel_cut

/--
info: 'Strata.Semantics.Monadic.wp_iter_of_untilCuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_iter_of_untilCuts

/--
info: 'Strata.Semantics.Monadic.wp_spec_iter_untilCuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_iter_untilCuts

/--
info: 'Strata.Semantics.Monadic.wp_spec_iterUntil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_iterUntil

/--
info: 'Strata.Semantics.Monadic.wp_spec_stepUntil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_stepUntil

/--
info: 'Strata.Semantics.Monadic.iterUntil_of_not_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.iterUntil_of_not_cut

/--
info: 'Strata.Semantics.Monadic.iter_eq_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.iter_eq_of_rel

/--
info: 'Strata.Semantics.Monadic.wp_iterUntil_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_iterUntil_of_rel

/--
info: 'Strata.Semantics.Monadic.wp_stepUntil_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_stepUntil_of_rel
