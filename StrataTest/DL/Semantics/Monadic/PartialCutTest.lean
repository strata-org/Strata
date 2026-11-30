/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Semantics.Monadic.VCGen.PartialCut

/-! # Tests for the partial-correctness cut rule `wp_iter_of_untilCuts`

- `countdown`: every state is a cut with the invariant `True`; one step reaches a cut or returns
  `0`;
- `stall`: as `countdown`, but the step from `5` diverges, so the run from a state at least `5`
  never returns: the obligation of that step holds because divergence is allowed, although no
  run of `wpUntil` from it ends. -/

namespace Strata.Semantics.Monadic.PartialCutTest

/-- Count down to `0`, then return `0`. -/
def countdown (n : Nat) : M Unit PEmpty Unit (Nat ⊕ Nat) :=
  pure (if n = 0 then .inr 0 else .inl (n - 1))

/-- `countdown`, diverging at `5`. -/
def stall (n : Nat) : M Unit PEmpty Unit (Nat ⊕ Nat) :=
  if n = 5 then M.diverge else countdown n

example (n : Nat) (s : Unit) :
    wp (iter countdown n) (fun b _ => b = 0) (EPost.partial fun _ => True) s := by
  refine wp_iter_of_untilCuts _ (fun _ => true) (fun _ _ => True) _ _ trivial
    (fun a s _ _ => ?_) n s ?_
  · by_cases ha : a = 0
    · subst ha; rfl
    · simp only [stepUntil, countdown, ha, ↓reduceIte]
      show wp (iterUntil countdown _ (a - 1)) _ _ s
      simp [wp, iterUntil_unfold, untilPost]
  · simp [wp, iterUntil_unfold, untilPost]

example (n : Nat) (s : Unit) :
    wp (iter stall n) (fun b _ => b = 0) (EPost.partial fun _ => True) s := by
  refine wp_spec_iter_untilCuts _ (fun _ => true) (fun _ _ => True) [id]
    (fun a _ => ⟨id, by simp, a, rfl⟩) trivial (fun sh hsh a s _ => ?_)
    (wp_spec_iterUntil _ _ _ trivial)
  obtain rfl : sh = id := by simpa using hsh
  refine wp_spec_stepUntil _ _ _ ?_
  by_cases h5 : a = 5
  · subst h5; exact trivial
  · by_cases ha : a = 0
    · subst ha; rfl
    · simp only [id, stall, countdown, h5, ha, ↓reduceIte, wp_pure]
      exact wp_spec_iterUntil _ _ _ trivial

end Strata.Semantics.Monadic.PartialCutTest
