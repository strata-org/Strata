/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness
import Strata.Languages.Core.FactoryProps
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.PipelinePhaseProps
import Strata.Languages.Core.Logic.ContractToHoareTripleProps
import Strata.Transform.InsertLoopInvariantAssertsProps

/-! # The theorems of the wp soundness statements rest on no `sorry`

Pins the axioms of the theorems the statements file proves (the standard-model contract, the
phase lists the verifier builds, the built-in evaluators) and of the lemmas it uses from the
modules it imports, so that a `sorry` or a new axiom in any of them fails this test. -/

namespace Core.Specification.Analysis.WPPipeline

/-- info: 'Core.Logic.Hoare.Procedure.contractTripleOverWhen_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Logic.Hoare.Procedure.contractTripleOverWhen_mono

/-- info: 'Core.Logic.Hoare.Procedure.contractTripleOver_coreFactory' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Logic.Hoare.Procedure.contractTripleOver_coreFactory

/-- info: 'Core.Logic.Hoare.Procedure.contractPre_iff_unscoped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Logic.Hoare.Procedure.contractPre_iff_unscoped

/-- info: 'Core.backLinksOf_eq_nextIdentPrefixesTrusted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.backLinksOf_eq_nextIdentPrefixesTrusted

/-- info: 'Core.addFactory_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.addFactory_default

/-- info: 'Core.Specification.Analysis.WPPipeline.contractTripleOverStd_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contractTripleOverStd_of

/-- info: 'Core.Specification.Analysis.WPPipeline.contractTripleOverStd_coreFactory' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contractTripleOverStd_coreFactory

/-- info: 'Core.Specification.Analysis.WPPipeline.coreTypeCheckPhases_alike' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coreTypeCheckPhases_alike

/-- info: 'Core.Specification.Analysis.WPPipeline.coreLinkedPhases_alike' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coreLinkedPhases_alike

/-- info: 'Core.Specification.Analysis.WPPipeline.PhasesRunRecording.of_rel₂' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PhasesRunRecording.of_rel₂

/-- info: 'Core.Specification.Analysis.WPPipeline.PhasesRunRecording.routed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PhasesRunRecording.routed

/-- info: 'Core.Specification.Analysis.WPPipeline.builtinEvaluatorsNatural_holds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms builtinEvaluatorsNatural_holds

/-- info: 'Core.Specification.Analysis.WPPipeline.builtinEvaluatorsRenames_holds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms builtinEvaluatorsRenames_holds

/-- info: 'Core.Specification.Analysis.WPPipeline.callerFunctionsTrusted_default' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms callerFunctionsTrusted_default

/-- info: 'Core.Specification.Analysis.WPPipeline.not_startFactoryBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_startFactoryBounded


/-- info: 'Core.Specification.Analysis.WPPipeline.Base.toBaseNoOrder' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.Base.toBaseNoOrder

/-- info: 'Core.Specification.Analysis.WPPipeline.ProgramModelsExpand.toProc' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.ProgramModelsExpand.toProc

end Core.Specification.Analysis.WPPipeline
