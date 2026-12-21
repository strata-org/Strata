/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Semantics.Monadic

/-! # Axiom audit of the framework's spec lemmas

The spec lemmas of the primitives and of iteration, the cut-point rule and the admissibility of
partial-correctness specs depend on no axiom beyond Lean's standard ones.
-/

/-- info: 'Strata.Semantics.Monadic.wp_spec_pure' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_pure

/-- info: 'Strata.Semantics.Monadic.wp_spec_bind' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_bind

/-- info: 'Strata.Semantics.Monadic.wp_spec_map' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_map

/-- info: 'Strata.Semantics.Monadic.wp_spec_seqRight' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_seqRight

/-- info: 'Strata.Semantics.Monadic.wp_spec_throw' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_throw

/-- info: 'Strata.Semantics.Monadic.wp_spec_stuck' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_stuck

/-- info: 'Strata.Semantics.Monadic.wp_spec_raise' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_raise

/-- info: 'Strata.Semantics.Monadic.wp_spec_diverge' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_diverge

/-- info: 'Strata.Semantics.Monadic.wp_spec_check' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_check

/-- info: 'Strata.Semantics.Monadic.wp_spec_assume' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_assume

/-- info: 'Strata.Semantics.Monadic.wp_spec_ofOption' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_ofOption

/-- info: 'Strata.Semantics.Monadic.wp_spec_get' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_get

/-- info: 'Strata.Semantics.Monadic.wp_spec_getThe' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_getThe

/-- info: 'Strata.Semantics.Monadic.wp_spec_set' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_set

/-- info: 'Strata.Semantics.Monadic.wp_spec_modify' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_modify

/-- info: 'Strata.Semantics.Monadic.wp_spec_modifyGet' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_modifyGet

/-- info: 'Strata.Semantics.Monadic.wp_spec_set_havoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_set_havoc

/-- info: 'Strata.Semantics.Monadic.wp_spec_modify_havoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_modify_havoc

/-- info: 'Strata.Semantics.Monadic.wp_spec_havoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_havoc

/-- info: 'Strata.Semantics.Monadic.wp_spec_iter_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_iter_inv

/-- info: 'Strata.Semantics.Monadic.wp_spec_iter_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_iter_var

/-- info: 'Strata.Semantics.Monadic.wpUntil_of_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wpUntil_of_wp

/-- info: 'Strata.Semantics.Monadic.wp_spec_iter_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_iter_cuts

/-- info: 'Strata.Semantics.Monadic.wp_spec_iter_unfold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_spec_iter_unfold

/-- info: 'Strata.Semantics.Monadic.admissible_wp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.admissible_wp_spec

/-- info: 'Strata.Semantics.Monadic.wp_iter_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_iter_of_cuts

/-- info: 'Strata.Semantics.Monadic.IterKind.keyed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.IterKind.keyed

