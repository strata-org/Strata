/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.StateFnsLocalFacts

/-! ## Axioms of the facts of the state's functions kept by phases that keep the state's factory -/

/-- info: 'Core.Specification.Analysis.WPPipeline.StateFnsLocal.of_factory_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.StateFnsLocal.of_factory_eq

/-- info: 'Core.Specification.Analysis.WPPipeline.StateFnPrecondsNoData.of_factory_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.StateFnPrecondsNoData.of_factory_eq

/-- info: 'Core.Specification.Analysis.WPPipeline.startFactoryFacts_of_factory_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.startFactoryFacts_of_factory_eq
