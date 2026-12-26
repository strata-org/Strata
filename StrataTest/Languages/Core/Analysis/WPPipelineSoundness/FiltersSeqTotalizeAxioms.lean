/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.FiltersSeqTotalize
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeNames
import Strata.Languages.Core.NameSetsProps

/-! ## Axioms of the obligations of the procedure filters and of `seqTotalize` -/

/-- info: 'Core.Specification.Analysis.WPPipeline.filterProceduresFirst_holds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterProceduresFirst_holds

/-- info: 'Core.Specification.Analysis.WPPipeline.seqTotalizeDefsIgnoreFresh_default' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.seqTotalizeDefsIgnoreFresh_default

/-- info: 'Core.Specification.Analysis.WPPipeline.seqTotalize_progOpsOver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.seqTotalize_progOpsOver

/-- info: 'Core.Specification.Analysis.WPPipeline.seqTotalizeOpsOverKeptOn_holds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.seqTotalizeOpsOverKeptOn_holds

/-- info: 'Core.Specification.Analysis.WPPipeline.seqTotalize_coverage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.seqTotalize_coverage

/-- info: 'Core.Specification.Analysis.WPPipeline.identPrefixesCovered_filter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.identPrefixesCovered_filter

/-- info: 'Core.Specification.Analysis.WPPipeline.seqTotalize_modelsExpand' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.seqTotalize_modelsExpand

/-- info: 'Core.Specification.Analysis.WPPipeline.seqTotalize_obligation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.seqTotalize_obligation

/-- info: 'Core.Specification.Analysis.WPPipeline.internalNames_totDecls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.internalNames_totDecls

/-- info: 'Core.Program.prefixesRecorded_of_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Program.prefixesRecorded_of_sub
