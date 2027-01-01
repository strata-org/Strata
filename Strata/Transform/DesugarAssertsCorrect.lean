/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.DesugarAsserts
import all Strata.Transform.DesugarAsserts
import Strata.DL.Imperative.BigStep.DesugarAssertsProps

/-! # The desugaring of `assert`s leaves no `assert`

`Program.desugarAsserts` rewrites each `assert` of every procedure body into a `check` and an
`assume`, so its output has no `assert` (`Program.noAsserts_desugarAsserts`, in
`Strata/Transform/DesugarAsserts.lean`, where the phase's contract uses it), and neither has the
output of `desugarAssertsPipelinePhase` (`desugarAssertsPhase_noAsserts`), which returns its
input only when that has none.

The rewrite keeps the meaning of each statement list: a list and its desugaring have the same
big-step runs and corresponding small-step runs (`brun_desugarAsserts_iff`,
`star_of_desugarAsserts` in `Strata.DL.Imperative.BigStep.DesugarAssertsProps`).

TODO: state the result for programs as `SemanticallyEquivalent` of
`Strata/Transform/Specification.lean`, and prove the phase's obligation in the WP pipeline
soundness theorem, `DesugarAssertsTypedSound` (the typed invariant and the procedures'
specifications carried across the rewrite), which is open.

Key theorem: `desugarAssertsPhase_noAsserts`. -/

namespace Core

public section

/-- **The output of the desugaring phase has no `assert`** (`Program.noAsserts`): the phase
    returns its input when that has none, and the desugared program otherwise. -/
theorem desugarAssertsPhase_noAsserts {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : desugarAssertsPipelinePhase.Runs s p s' p') : p'.noAsserts := by
  obtain ⟨_, h⟩ := h
  simp only [desugarAssertsPipelinePhase, desugarAssertsTransform] at h
  split at h
  · cases h; assumption
  · cases h; exact Program.noAsserts_desugarAsserts p

end -- public section

end Core
