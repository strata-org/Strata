/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalize

/-! ## Axioms of the soundness of `seqTotalize` -/

/-- info: 'Core.Specification.Analysis.WPPipeline.seqTotalize_inv_checkedOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.seqTotalize_inv_checkedOn

/-- info: 'Core.Specification.Analysis.WPPipeline.totReady_of_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.totReady_of_inv

/-- info: 'Core.SeqTotalize.tot_routesSpecs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.tot_routesSpecs

/-- info: 'Core.SeqTotalize.tot_procSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.tot_procSpec

/-- info: 'Core.SeqTotalize.tot_declsSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.tot_declsSpec

/-- info: 'Core.SeqTotalize.tot_overapproximatesTraces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.tot_overapproximatesTraces

/-- info: 'Core.SeqTotalize.denote_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.denote_tot

/-- info: 'Core.SeqTotalize.eval_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.eval_tot

/-- info: 'Core.SeqTotalize.seqAgree_of_interp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.seqAgree_of_interp

/-- info: 'Core.SeqTotalize.evalSoundWF_totalizeFactory' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.evalSoundWF_totalizeFactory

/-- info: 'Core.SeqTotalize.programFuncsWF_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.programFuncsWF_tot

/-- info: 'Core.SeqTotalize.monoBodiesTyped_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.monoBodiesTyped_tot

/-- info: 'Core.SeqTotalize.polyBodiesTyped_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.polyBodiesTyped_tot


/-- info: 'Core.SeqTotalize.WRel.defUse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.WRel.defUse

/-- info: 'Core.SeqTotalize.twinsDeclared_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.twinsDeclared_of

/-- info: 'Core.SeqTotalize.mem_totChecks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.mem_totChecks

/-- info: 'Core.Specification.Analysis.WPPipeline.stateFnsLocal_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.stateFnsLocal_tot

/-- info: 'Core.SeqTotalize.startFactoryBounded_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.startFactoryBounded_tot
