/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Semantics.Monadic

/-! # Tests for `iter`, `iterFuel` and the iteration triples -/

namespace Strata.Semantics.Monadic.IterTest

/-- Count down to `0`, then return `0`. -/
def countdown (n : Nat) : M Unit PEmpty Unit (Nat ⊕ Nat) :=
  pure (if n = 0 then .inr 0 else .inl (n - 1))

/-- Continue forever. -/
def spin (_ : Unit) : M Unit PEmpty Unit (Unit ⊕ Unit) := pure (.inl ())

#guard match iterFuel countdown 10 5 () with
  | some (.ok 0, _) => true
  | _ => false

#guard match iterFuel countdown 3 5 () with
  | none => true
  | _ => false

example (n : Nat) :
    Triple (iter countdown n) (fun _ => True) (fun b _ => b = 0) EPost.total := by
  refine Triple.iter_total countdown (fun _ _ => True) _ _ ?_ n
  refine TripleTotal.of_variant countdown _ (fun a _ => a) _ _ fun a k => ⟨fun s ⟨_, hk⟩ => ?_⟩
  subst hk
  by_cases ha : a = 0
  · simp [countdown, ha, wp_pure]
  · simp only [countdown, ha, wp_pure, ite_false]
    exact ⟨trivial, by omega⟩

example : Triple (iter spin ()) (fun _ => True) (fun _ _ => False) (EPost.partial (fun _ => True)) :=
  Triple.iter_partial spin (fun _ _ => True) _ _ trivial
    (TriplePartial.of_invariant spin _ _ _ fun _ => ⟨fun _ _ => trivial⟩) ()

example (s : Unit) : ¬ wp (iter spin ()) (fun _ _ => True) EPost.total s := fun h =>
  wpTotal.induct spin _ _ (fun _ _ => False) (fun _ _ h => h) () s
    ((wp_iter_iff_wpTotal spin _ _ id () s).1 h)

end Strata.Semantics.Monadic.IterTest
