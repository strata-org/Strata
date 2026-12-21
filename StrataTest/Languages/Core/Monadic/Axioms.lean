/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Semantics.Monadic
import Strata.DL.Imperative.Monadic
import Strata.Languages.Core.Monadic

/-! # Axiom audit of the theorems of the monadic semantics -/

/-- info: 'Strata.Semantics.Monadic.wp_pure' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_pure

/-- info: 'Strata.Semantics.Monadic.wp_bind' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_bind

/-- info: 'Strata.Semantics.Monadic.wp_throw' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_throw

/-- info: 'Strata.Semantics.Monadic.wp_get' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_get

/-- info: 'Strata.Semantics.Monadic.wp_set' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_set

/-- info: 'Strata.Semantics.Monadic.wp_diverge' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_diverge

/-- info: 'Strata.Semantics.Monadic.wp_check' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_check

/-- info: 'Strata.Semantics.Monadic.wp_assume' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_assume

/-- info: 'Strata.Semantics.Monadic.wp_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_mono

/-- info: 'Strata.Semantics.Monadic.Triple.bind' does not depend on any axioms -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.Triple.bind

/-- info: 'Strata.Semantics.Monadic.iter_unfold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.iter_unfold

/-- info: 'Strata.Semantics.Monadic.iterFuel_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.iterFuel_mono

/-- info: 'Strata.Semantics.Monadic.iter_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.iter_eq_some_iff

/-- info: 'Strata.Semantics.Monadic.iter_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.iter_eq_none_iff

/-- info: 'Strata.Semantics.Monadic.wp_iter_iff_wpPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_iter_iff_wpPartial

/-- info: 'Strata.Semantics.Monadic.wp_iter_iff_wpTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_iter_iff_wpTotal

/-- info: 'Strata.Semantics.Monadic.TriplePartial.of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.TriplePartial.of_invariant

/-- info: 'Strata.Semantics.Monadic.TripleTotal.of_variant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.TripleTotal.of_variant

/-- info: 'Strata.Semantics.Monadic.Triple.iter_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.Triple.iter_partial

/-- info: 'Strata.Semantics.Monadic.Triple.iter_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.Triple.iter_total

/-- info: 'Strata.Semantics.Monadic.StepSemantics.denote_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.StepSemantics.denote_eq_some_iff

/-- info: 'Strata.Semantics.Monadic.StepSemantics.denote_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.StepSemantics.denote_eq_none_iff

/-- info: 'Imperative.Monadic.denote_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.denote_eq_some_iff

/-- info: 'Imperative.Monadic.denote_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.denote_eq_none_iff

/-- info: 'Imperative.Monadic.assertionsValid_iff_noRejectedAssert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.assertionsValid_iff_noRejectedAssert

/-- info: 'Imperative.Monadic.denote_sound_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.denote_sound_body

/-- info: 'Imperative.Monadic.denote_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.denote_sound

/-- info: 'Imperative.Monadic.denote_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.denote_complete

/-- info: 'Core.Monadic.denoteStmt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.denoteStmt_sound

/-- info: 'Core.Monadic.denoteStmt_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.denoteStmt_complete

/-- info: 'Core.Monadic.denoteStmt_terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.denoteStmt_terminal_iff

/-- info: 'Core.Monadic.procedureAssertsValidOnTraces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.procedureAssertsValidOnTraces_iff

/-- info: 'Core.Monadic.procedureAssertsValidOnTraces_denote_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.procedureAssertsValidOnTraces_denote_iff

/-- info: 'Core.Monadic.deductiveClaim_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.deductiveClaim_iff

/-- info: 'Core.Monadic.Exec.eval_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.Exec.eval_agrees

/-- info: 'Core.Monadic.Exec.run_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.Exec.run_transfer

/-- info: 'Core.Monadic.Exec.run_transfer_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.Exec.run_transfer_reject

/-- info: 'Core.Monadic.Exec.run_relational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.Exec.run_relational

/-- info: 'Core.Monadic.denoteCFG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.denoteCFG_sound

/-- info: 'Core.Monadic.denoteCFG_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.denoteCFG_complete

/-- info: 'Core.Monadic.denoteCFG_terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.denoteCFG_terminal_iff

/-- info: 'Core.Monadic.verdictCorrect_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.verdictCorrect_valid_iff
