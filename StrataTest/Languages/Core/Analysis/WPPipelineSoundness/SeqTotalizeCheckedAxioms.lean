/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeChecked

/-! ## Axioms of the proof that totalization keeps the facts of type checking -/

/-- info: 'Core.Specification.Analysis.WPPipeline.seqTotalize_checkedKept' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.seqTotalize_checkedKept

/-- info: 'Core.SeqTotalize.opsConsistent_runtime_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.opsConsistent_runtime_tot

/-- info: 'Core.SeqTotalize.BlockTot.allExprs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.BlockTot.allExprs

/-- info: 'Core.SeqTotalize.programConstsNoData_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.programConstsNoData_tot

/-- info: 'Core.SeqTotalize.stateKeepsCtors_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.stateKeepsCtors_tot
