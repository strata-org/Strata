/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.FilterProceduresChecked

/-! ## Axioms of the type-checking facts the first procedure filter keeps -/

/-- info: 'Core.Specification.Analysis.WPPipeline.CheckedToStructured.filter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.CheckedToStructured.filter

/-- info: 'Core.Specification.Analysis.WPPipeline.filterProceduresFirst_post_of_cache' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterProceduresFirst_post_of_cache

/-- info: 'Core.Specification.Analysis.WPPipeline.filterProceduresFirst_cache' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterProceduresFirst_cache

/-- info: 'Core.Specification.Analysis.WPPipeline.filterProceduresFirst_typed_post' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterProceduresFirst_typed_post

/-- info: 'Core.Specification.Analysis.WPPipeline.TypedOverState.filter_closed' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.TypedOverState.filter_closed
