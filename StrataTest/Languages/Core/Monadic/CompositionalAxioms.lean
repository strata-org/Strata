/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic

/-! # Axiom audit of the compositional monadic semantics -/

/-- info: 'Imperative.Monadic.cdenote_eq_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.cdenote_eq_denote

/-- info: 'Imperative.Monadic.cdenote_of_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.cdenote_of_denote

/-- info: 'Imperative.Monadic.denote_of_cdenote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.denote_of_cdenote

/-- info: 'Imperative.Monadic.CM_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.CM_step

/-- info: 'Imperative.Monadic.callOK_callMeaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.callOK_callMeaning

/-- info: 'Imperative.Monadic.kruns_mrun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.kruns_mrun

/-- info: 'Imperative.Monadic.landsK_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.landsK_stmt

/-- info: 'Imperative.Monadic.landsK_stmts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.landsK_stmts

/-- info: 'Imperative.Monadic.landsK_cfgConf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.landsK_cfgConf

/-- info: 'Imperative.Monadic.callOKK_callMeaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.callOKK_callMeaning

/-- info: 'Imperative.Monadic.mrun_nonFinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.mrun_nonFinal

/-- info: 'Imperative.Monadic.lands_conf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.lands_conf

/-- info: 'Imperative.Monadic.lands_cfgConf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Imperative.Monadic.lands_cfgConf

/-- info: 'Core.Monadic.cdenoteStmt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteStmt_eq

/-- info: 'Core.Monadic.cdenoteStmt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteStmt_sound

/-- info: 'Core.Monadic.cdenoteStmt_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteStmt_complete

/-- info: 'Core.Monadic.cdenoteStmt_terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteStmt_terminal_iff

/-- info: 'Core.Monadic.cdenoteCFG_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteCFG_eq

/-- info: 'Core.Monadic.cdenoteCFG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteCFG_sound

/-- info: 'Core.Monadic.cdenoteCFG_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteCFG_complete

/-- info: 'Core.Monadic.cdenoteCFG_terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteCFG_terminal_iff

/-- info: 'Core.Monadic.cdenoteCFGConf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteCFGConf_sound

/-- info: 'Core.Monadic.cdenoteCFGConf_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteCFGConf_complete

/-- info: 'Core.Monadic.cdenoteCFGConf_terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cdenoteCFGConf_terminal_iff

/-- info: 'Core.Monadic.cverifyProcedure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.cverifyProcedure_eq

/-- info: 'Core.Monadic.compAssertsValid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.compAssertsValid_iff

/-- info: 'Core.Monadic.procedureAssertsValidOnTraces_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.procedureAssertsValidOnTraces_comp_iff

/-- info: 'Core.Monadic.procedureAssertsValidOnTraces_denote_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.procedureAssertsValidOnTraces_denote_comp_iff

/-- info: 'Core.Monadic.deductiveClaim_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.deductiveClaim_comp_iff

/-- info: 'Core.Monadic.compVerdictValid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.compVerdictValid_iff

/-- info: 'Core.Monadic.verdictCorrect_valid_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.verdictCorrect_valid_comp_iff

/-- info: 'Core.Monadic.compRequestSemantics_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Monadic.compRequestSemantics_denote
