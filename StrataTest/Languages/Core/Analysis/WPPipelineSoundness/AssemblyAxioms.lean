/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.Assembly
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.PipelinePhaseUnitsProps

/-! ## Axioms of the top-level soundness theorem of the default `--vcgen wp` pipeline -/

/-- info: 'Core.Specification.Analysis.WPPipeline.wpPipelineSoundness_of_obligations' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.wpPipelineSoundness_of_obligations

/-- info: 'Core.Specification.Analysis.WPPipeline.PhasesRunRecording.append_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.PhasesRunRecording.append_inv

/-- info: 'Core.Specification.Analysis.WPPipeline.PhasesRunRecording.of_rel₂' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.PhasesRunRecording.of_rel₂

/-- info: 'Core.Specification.Analysis.WPPipeline.Inv.setTrust' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.Inv.setTrust

/-- info: 'Core.Specification.Analysis.WPPipeline.Inv.next' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.Inv.next

/-- info: 'Core.Command.calledProcedureNames_eraseAnnots' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Command.calledProcedureNames_eraseAnnots

/-- info: 'Core.Statements.calledProcedureNames_eraseAnnots' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Statements.calledProcedureNames_eraseAnnots

/-- info: 'Core.Procedure.calledProcedureNames_eraseAnnots' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Procedure.calledProcedureNames_eraseAnnots

/-- info: 'Core.Specification.Analysis.WPPipeline.calleesDeclaredBefore_eraseAnnots' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.calleesDeclaredBefore_eraseAnnots

/-- info: 'Core.Specification.Analysis.WPPipeline.typeCheckPhase_calleesDeclaredBefore' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.typeCheckPhase_calleesDeclaredBefore

/-- info: 'Core.Specification.Analysis.WPPipeline.typeCheckPhase_calleesDeclaredBefore_input'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.typeCheckPhase_calleesDeclaredBefore_input

/-- info: 'Core.typeCheckPhase_noCFGBodies' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.typeCheckPhase_noCFGBodies
