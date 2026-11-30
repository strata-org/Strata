/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Semantics.Monadic.IterCut

/-! # Tests for the cut rule `wp_iter_of_cuts` -/

namespace Strata.Semantics.Monadic.IterCutTest

/-- Count down to `0`, then return `0`. -/
def countdown (n : Nat) : M Unit PEmpty Unit (Nat ⊕ Nat) :=
  pure (if n = 0 then .inr 0 else .inl (n - 1))

/-- Continue forever. -/
def spin (_ : Unit) : M Unit PEmpty Unit (Unit ⊕ Unit) := pure (.inl ())

-- Every state is a cut state with the invariant `True`; one step reaches a cut or returns `0`.
example (n : Nat) (s : Unit) :
    wp (iter countdown n) (fun b _ => b = 0) (EPost.partial fun _ => True) s := by
  have hstep : ∀ a s, wpUntil countdown (fun _ => True) (fun _ _ => True) (fun b _ => b = 0)
      (EPost.partial fun _ => True) a s := by
    intro a s
    rw [wpUntil_eq]
    by_cases ha : a = 0 <;> simp [countdown, ha, wp_pure]
  exact wp_iter_of_cuts _ _ _ _ _ trivial (fun a s _ _ => hstep a s) n s (hstep n s)

-- A run that never returns meets every postcondition when divergence is allowed.
example (s : Unit) : wp (iter spin ()) (fun _ _ => False) (EPost.partial fun _ => True) s := by
  have hstep : wpUntil spin (fun _ => True) (fun _ _ => True) (fun _ _ => False)
      (EPost.partial fun _ => True) () s := by
    rw [wpUntil_eq]
    simp [spin, wp_pure]
  exact wp_iter_of_cuts _ _ _ _ _ trivial (fun _ _ _ _ => hstep) () s hstep

end Strata.Semantics.Monadic.IterCutTest
