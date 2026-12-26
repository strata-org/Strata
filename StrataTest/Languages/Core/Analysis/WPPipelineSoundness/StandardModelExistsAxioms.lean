/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.StandardModelExists

/-! ## Axioms of the standard model of `Core.Factory` -/

/-- info: 'Core.Specification.Analysis.WPPipeline.regexOp_consistent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.regexOp_consistent

/-- info: 'Core.Specification.Analysis.WPPipeline.regexOp_axioms' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.regexOp_axioms

/-- info: 'Core.Specification.Analysis.WPPipeline.regexOp_constr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.regexOp_constr

/-- info: 'Core.Specification.Analysis.WPPipeline.regexModel_standardMaps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.regexModel_standardMaps

/-- info: 'Core.Specification.Analysis.WPPipeline.regexModel_standardContains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.regexModel_standardContains

/-- info: 'Core.Specification.Analysis.WPPipeline.regexModel_standardRegex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.regexModel_standardRegex

/-- info: 'Core.Specification.Analysis.WPPipeline.standardModel_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.standardModel_exists
