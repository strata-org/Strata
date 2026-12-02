/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
import Init.Data.Vector.Perm
import all Init.Data.Array.QSort.Basic

/-! # Properties of `Array.qsort`

Sorting with `Array.qsort` permutes the array (`Array.mem_qsort`: it keeps the elements). -/

public section

/-- The partition loop of quicksort permutes the array. -/
private theorem qpartition_loop_perm {α} {n} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n)
    (pivot : α) :
    ∀ (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      Vector.Perm (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2 as := by
  intro as i k ilo ik w
  induction as, i, k, ilo, ik, w using Array.qpartition.loop.induct (lt := lt) (lo := lo)
    (hi := hi) (hhi := hhi) (pivot := pivot) with
  | case1 as i k ilo ik w h hlt ih =>
    rw [Array.qpartition.loop]
    simp only [h, ↓reduceDIte, hlt, ↓reduceIte]
    exact ih.trans (Vector.swap_perm (by omega) (by omega))
  | case2 as i k ilo ik w h hlt ih =>
    rw [Array.qpartition.loop]
    simp only [h, ↓reduceDIte, hlt]
    exact ih
  | case3 as i k ilo ik w h =>
    rw [Array.qpartition.loop]
    simp only [h, ↓reduceDIte]
    exact Vector.swap_perm (by omega) (by omega)

/-- A conditional swap permutes the array. -/
private theorem ite_swap_perm {α} {n} (c : Prop) [Decidable c] (v : Vector α n) (i j : Nat)
    (hi : i < n) (hj : j < n) : Vector.Perm (if c then v.swap i j hi hj else v) v := by
  split
  · exact Vector.swap_perm hi hj
  · exact .rfl

/-- The partition of quicksort permutes the array. -/
private theorem qpartition_perm {α} {n} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Vector.Perm (Array.qpartition as lt lo hi w hlo hhi).2 as := by
  unfold Array.qpartition
  exact (qpartition_loop_perm lt lo hi hhi _ _ lo lo _ _ _).trans
    ((ite_swap_perm _ _ _ _ _ _).trans ((ite_swap_perm _ _ _ _ _ _).trans (ite_swap_perm _ _ _ _ _
        _)))

/-- Quicksort permutes the array. -/
private theorem qsort_sort_perm {α} (lt : α → α → Bool) {n} :
    ∀ (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      Vector.Perm (Array.qsort.sort lt as lo hi w hlo hhi) as := by
  intro as lo hi w hlo hhi
  induction as, lo, hi, w, hlo, hhi using Array.qsort.sort.induct (lt := lt) with
  | case1 as lo hi w hlo hhi h₁ mid hmid as' hq h₂ =>
    have hp := qpartition_perm as lt lo hi w hlo hhi
    rw [hq] at hp
    rw [Array.qsort.sort]
    simp only [h₁, ↓reduceDIte, hq, h₂]
    exact hp
  | case2 as lo hi w hlo hhi h₁ mid hmid as' hq h₂ _ ih2 ih1 =>
    have hp := qpartition_perm as lt lo hi w hlo hhi
    rw [hq] at hp
    rw [Array.qsort.sort]
    simp only [h₁, ↓reduceDIte, hq, h₂]
    exact ih1.trans (ih2.trans hp)
  | case3 as lo hi w hlo hhi h₁ =>
    rw [Array.qsort.sort]
    simp only [h₁, ↓reduceDIte]
    exact .rfl

/-- Sorting an array keeps its elements. -/
theorem Array.mem_qsort {α} (xs : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ (xs.qsort lt).toList ↔ x ∈ xs.toList := by
  unfold Array.qsort
  split
  · exact .rfl
  · rename_i h
    have hperm := qsort_sort_perm lt xs.toVector (min 0 (xs.size - 1))
      (max (min 0 (xs.size - 1)) (min (xs.size - 1) (xs.size - 1))) (by omega) (by omega) (by omega)
    rw [Vector.perm_iff_toList_perm] at hperm
    simpa using hperm.mem_iff

end -- public section
