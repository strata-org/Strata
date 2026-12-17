/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.ObligationsTyped

/-! ## Axioms of the typing of the last segment's verification conditions -/

/-- info: 'Core.Specification.Analysis.WPPipeline.extractedObligationsWellTyped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.extractedObligationsWellTyped
