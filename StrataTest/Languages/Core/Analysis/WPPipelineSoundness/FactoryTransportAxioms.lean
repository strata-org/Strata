/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransport

/-! ## Axioms of the factory-transport lemmas -/

/-- info: 'Core.eval_reframe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.eval_reframe

/-- info: 'Core.sameEval_reframe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.sameEval_reframe

/-- info: 'Core.swap_overapproximatesTraces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.swap_overapproximatesTraces

/-- info: 'Imperative.BigStep.brun_sameEval' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Imperative.BigStep.brun_sameEval

/-- info: 'Imperative.BigStep.breach_sameEval' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Imperative.BigStep.breach_sameEval

/-- info: 'Lambda.FactoryG.agreeing_restricts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lambda.FactoryG.agreeing_restricts

/-- info: 'Lambda.FactoryG.callOfLFunc_congr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lambda.FactoryG.callOfLFunc_congr

/-- info: 'Core.Specification.Analysis.WPPipeline.runtimeFactoryOf_extends' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.runtimeFactoryOf_extends

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsGF.bind' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.LoopElim.KeepsGF.bind

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.runtimeFactoryOf_eq_of_eraseBody' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.LoopElim.runtimeFactoryOf_eq_of_eraseBody

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.axiomsBefore_eq_of_eraseBody' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.LoopElim.axiomsBefore_eq_of_eraseBody

/-- info: 'Core.eval_strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.eval_strip

/-- info: 'Core.sameEval_strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.sameEval_strip

open Core.Specification.Analysis.WPPipeline.LoopElim

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.bind_post' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.bind_post

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.pure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.pure

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.throw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.throw

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.get' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.get

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.modify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.modify

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.bind' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.bind

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.forIn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.forIn

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.foldlM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.foldlM

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.loop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.loop

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.incrementStat' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.incrementStat

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.setFactory' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.setFactory

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.getFactory' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.getFactory

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.takeFactory' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.takeFactory

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.liftDiag' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.liftDiag

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.tryCatch' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.tryCatch

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.withClaimedPrefixes' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.withClaimedPrefixes

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.recordIdentPrefixes' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.recordIdentPrefixes

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrustAt.of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrustAt.of

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.ofAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.ofAt

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrustAt.bind' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrustAt.bind

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.keepsTrustAt_get_bind' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keepsTrustAt_get_bind

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.keepsTrustAt_read_bind' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keepsTrustAt_read_bind

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.keepsTrustAt_set' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keepsTrustAt_set

/-- info: 'Core.Specification.Analysis.WPPipeline.LoopElim.KeepsTrust.runs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KeepsTrust.runs
