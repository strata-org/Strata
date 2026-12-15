/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Imperative.CFGCyclesProps
import Strata.Languages.Core.Typing.Soundness.CFG
import Strata.Transform.PassiveVC.SplitEdgesProps

/-! # Axiom audit of the cycle analysis's proofs

`cycleLabelsWith_correct` (the nodes `cycleLabelsWith` lists are those the search from the
labels reaches that lie on a cycle), `cycleLabelsComplete` and `cycleLabelsCorrect_holds` (the
type checker's hypothesis `CycleLabelsCorrect`), `Kosaraju.acyclic_of_cycleLabelsWith` (a graph
is acyclic from a root when the analysis marks nothing), `AnalysesCorrectFor.of_idoms` (the
analyses are correct given only `ComputeIdomsCorrect`) and `acyclic_of_cycleLabelsWith_keys`
(the passive VC generator's form of acyclicity) use only Lean's standard axioms. -/

/-- info: 'Imperative.CFG.cycleLabelsWith_correct' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Imperative.CFG.cycleLabelsWith_correct

/-- info: 'Imperative.CFG.cycleLabelsCorrect_holds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Imperative.CFG.cycleLabelsCorrect_holds

/-- info: 'Imperative.CFG.Kosaraju.acyclic_of_cycleLabelsWith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Imperative.CFG.Kosaraju.acyclic_of_cycleLabelsWith

/-- info: 'Imperative.CFG.cycleLabelsComplete' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Imperative.CFG.cycleLabelsComplete

/-- info: 'Core.CFG.AnalysesCorrectFor.of_idoms' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.CFG.AnalysesCorrectFor.of_idoms

/-- info: 'Core.PassiveVC.acyclic_of_cycleLabelsWith_keys' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.PassiveVC.acyclic_of_cycleLabelsWith_keys
