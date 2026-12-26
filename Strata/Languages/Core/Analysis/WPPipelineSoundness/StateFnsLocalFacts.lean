/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness

/-! # Facts of the state's functions kept by phases that keep the state's factory

The fields of the invariant that read only the state's factory, `StateFnsLocal`,
`StateFnPrecondsNoData` and the start-factory facts (`StartFactoryKept`, `StartFactoryBounded`),
hold of every state with the same factory.

## Key theorems

- `StateFnsLocal.of_factory_eq`, `StateFnPrecondsNoData.of_factory_eq`,
  `startFactoryFacts_of_factory_eq`.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

/-- **A state with the factory of a state whose functions are local to it has its functions local
    to it** (`StateFnsLocal`). -/
theorem StateFnsLocal.of_factory_eq {s s' : Transform.CoreTransformState}
    (h : StateFnsLocal s) (hF : s'.factory = s.factory) : StateFnsLocal s' :=
  ⟨hF ▸ h.defsIgnoreFresh, hF ▸ h.axiomOpsIn, hF ▸ h.evalOpsOutsideKept⟩

/-- **The start-factory facts depend only on the state's factory**: a state with the same
    factory keeps the start factory (`StartFactoryKept`) and is bounded by it
    (`StartFactoryBounded`) as the first state is. -/
theorem startFactoryFacts_of_factory_eq {moreFns : Lambda.Factory CoreLParams} {t sp : Bool}
    {s s' : Transform.CoreTransformState} (hF : s'.factory = s.factory)
    (h : StartFactoryKept moreFns t sp s ∧ StartFactoryBounded moreFns t sp s) :
    StartFactoryKept moreFns t sp s' ∧ StartFactoryBounded moreFns t sp s' := by
  unfold StartFactoryKept StartFactoryBounded
  rw [hF]
  exact h

/-- **A state with the factory of a state whose preconditions hold no datatype value has
    preconditions holding no datatype value** (`StateFnPrecondsNoData`). -/
theorem StateFnPrecondsNoData.of_factory_eq {s s' : Transform.CoreTransformState}
    (h : StateFnPrecondsNoData s) (hF : s'.factory = s.factory) : StateFnPrecondsNoData s' := by
  unfold StateFnPrecondsNoData
  rw [hF]
  exact h

end Core.Specification.Analysis.WPPipeline

end -- public section
