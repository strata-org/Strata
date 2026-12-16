/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.BlockExprsAll

/-! ## Axioms of the expressions of a statement list -/

/-- info: 'Core.Specification.Analysis.WPPipeline.blockExprs_eq_allExprs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.blockExprs_eq_allExprs
