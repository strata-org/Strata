/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.LExprDenote

/-! # The `Map` and `Sequence` operations read by their intended model

The sort `Map k v` denotes the functions from `k` to `v`, and `Sequence a` the lists of `a`
(`SortDenote`). A model reads the `Map` and `Sequence` operations by the intended model of their
factory axioms, at every sort, when it satisfies `MapSeqStandard`: `select` applies the function,
`update` changes it at one key, `mapConst` is the constant function, and the `Sequence`
operations are the list length, empty list, concatenation, appending an element, membership,
indexing, replacing an element, and the first or last elements. In the deductive-verification
fragment these sorts reach the solver as uninterpreted sorts with the factory axioms, never as
SMT-LIB arrays or sequences, so this is the meaning those axioms describe.

The condition fixes an operation only where the axioms do and the evaluators fire.
`Sequence.select` is constrained in range only, as are `Sequence.update`, `Sequence.take` and
`Sequence.drop`; out of range no value is fixed. Each unchecked variant (`Sequence.select!` and
so on) is constrained as its checked counterpart.

Key definition: `MapSeqStandard`. -/

public section

namespace Lambda

/-- The sort of a function of `args` returning `ret`. -/
abbrev LSort.fn (args : List LSort) (ret : LSort) : LSort := LSort.mkArrow ret args

/-- **The `Map` and `Sequence` operations mean what their intended model does** (functions and
    lists), at every sort, and the partial `Sequence` operations in range. -/
structure MapSeqStandard (tc : TyConstrInterp) (op : OpInterp tc) : Prop where
  mapConst : ∀ (k v : LSort) (d : SortDenote tc v) (x : SortDenote tc k),
    (op "mapConst" (LSort.fn [v] (.map k v)) : SortDenote tc v → SortDenote tc k → SortDenote tc v)
      d x = d
  select : ∀ (k v : LSort) (m : SortDenote tc k → SortDenote tc v) (x : SortDenote tc k),
    (op "select" (LSort.fn [.map k v, k] v) :
      (SortDenote tc k → SortDenote tc v) → SortDenote tc k → SortDenote tc v) m x = m x
  update_same : ∀ (k v : LSort) (m : SortDenote tc k → SortDenote tc v) (x : SortDenote tc k)
      (y : SortDenote tc v),
    (op "update" (LSort.fn [.map k v, k, v] (.map k v)) :
      (SortDenote tc k → SortDenote tc v) → SortDenote tc k → SortDenote tc v →
        SortDenote tc k → SortDenote tc v) m x y x = y
  update_other : ∀ (k v : LSort) (m : SortDenote tc k → SortDenote tc v) (x : SortDenote tc k)
      (y : SortDenote tc v) (z : SortDenote tc k), z ≠ x →
    (op "update" (LSort.fn [.map k v, k, v] (.map k v)) :
      (SortDenote tc k → SortDenote tc v) → SortDenote tc k → SortDenote tc v →
        SortDenote tc k → SortDenote tc v) m x y z = m z
  length : ∀ (a : LSort) (s : List (SortDenote tc a)),
    (op "Sequence.length" (LSort.fn [.seq a] .int) : List (SortDenote tc a) → Int) s = (s.length : Int)
  empty : ∀ a : LSort, (op "Sequence.empty" (.seq a) : List (SortDenote tc a)) = []
  append : ∀ (a : LSort) (s t : List (SortDenote tc a)),
    (op "Sequence.append" (LSort.fn [.seq a, .seq a] (.seq a)) :
      List (SortDenote tc a) → List (SortDenote tc a) → List (SortDenote tc a)) s t = s ++ t
  build : ∀ (a : LSort) (s : List (SortDenote tc a)) (x : SortDenote tc a),
    (op "Sequence.build" (LSort.fn [.seq a, a] (.seq a)) :
      List (SortDenote tc a) → SortDenote tc a → List (SortDenote tc a)) s x = s ++ [x]
  contains : ∀ (a : LSort) (s : List (SortDenote tc a)) (x : SortDenote tc a),
    (op "Sequence.contains" (LSort.fn [.seq a, a] .bool) :
      List (SortDenote tc a) → SortDenote tc a → Bool) s x = true ↔ x ∈ s
  select_in : ∀ (n : String), n = "Sequence.select" ∨ n = "Sequence.select!" →
    ∀ (a : LSort) (s : List (SortDenote tc a)) (i : Int) (h : 0 ≤ i ∧ i.toNat < s.length),
    (op n (LSort.fn [.seq a, .int] a) : List (SortDenote tc a) → Int → SortDenote tc a) s i =
      s[i.toNat]'h.2
  update_in : ∀ (n : String), n = "Sequence.update" ∨ n = "Sequence.update!" →
    ∀ (a : LSort) (s : List (SortDenote tc a)) (i : Int) (x : SortDenote tc a),
    0 ≤ i → i.toNat < s.length →
    (op n (LSort.fn [.seq a, .int, a] (.seq a)) :
      List (SortDenote tc a) → Int → SortDenote tc a → List (SortDenote tc a)) s i x =
      s.set i.toNat x
  take_in : ∀ (n : String), n = "Sequence.take" ∨ n = "Sequence.take!" →
    ∀ (a : LSort) (s : List (SortDenote tc a)) (i : Int), 0 ≤ i → i.toNat ≤ s.length →
    (op n (LSort.fn [.seq a, .int] (.seq a)) :
      List (SortDenote tc a) → Int → List (SortDenote tc a)) s i = s.take i.toNat
  drop_in : ∀ (n : String), n = "Sequence.drop" ∨ n = "Sequence.drop!" →
    ∀ (a : LSort) (s : List (SortDenote tc a)) (i : Int), 0 ≤ i → i.toNat ≤ s.length →
    (op n (LSort.fn [.seq a, .int] (.seq a)) :
      List (SortDenote tc a) → Int → List (SortDenote tc a)) s i = s.drop i.toNat

/-- The names `MapSeqStandard` reads. -/
@[expose] def mapSeqOpNames : List String :=
  ["mapConst", "select", "update", "Sequence.length", "Sequence.empty", "Sequence.append",
   "Sequence.build", "Sequence.contains", "Sequence.select", "Sequence.select!",
   "Sequence.update", "Sequence.update!", "Sequence.take", "Sequence.take!", "Sequence.drop",
   "Sequence.drop!"]

/-- Whether `n` names one of the operations `MapSeqStandard` reads. -/
@[expose] def IsMapSeqOp (n : String) : Prop := n ∈ mapSeqOpNames

instance (n : String) : Decidable (IsMapSeqOp n) := inferInstanceAs (Decidable (n ∈ _))

/-- **`MapSeqStandard` reads only the `Map` and `Sequence` operators**: an interpretation that
    agrees on them satisfies it too. -/
theorem MapSeqStandard.congr_op {tc : TyConstrInterp} {op op' : OpInterp tc}
    (h : MapSeqStandard tc op) (hop : ∀ n ∈ mapSeqOpNames, op' n = op n) :
    MapSeqStandard tc op' := by
  have e : ∀ n, n ∈ mapSeqOpNames → ∀ S, op' n S = op n S := fun n hn S => by rw [hop n hn]
  have eSel : ∀ n, n = "Sequence.select" ∨ n = "Sequence.select!" → n ∈ mapSeqOpNames := by
    rintro n (rfl | rfl) <;> simp [mapSeqOpNames]
  have eUpd : ∀ n, n = "Sequence.update" ∨ n = "Sequence.update!" → n ∈ mapSeqOpNames := by
    rintro n (rfl | rfl) <;> simp [mapSeqOpNames]
  have eTake : ∀ n, n = "Sequence.take" ∨ n = "Sequence.take!" → n ∈ mapSeqOpNames := by
    rintro n (rfl | rfl) <;> simp [mapSeqOpNames]
  have eDrop : ∀ n, n = "Sequence.drop" ∨ n = "Sequence.drop!" → n ∈ mapSeqOpNames := by
    rintro n (rfl | rfl) <;> simp [mapSeqOpNames]
  constructor
  · intro k v d x; rw [e _ (by simp [mapSeqOpNames])]; exact h.mapConst k v d x
  · intro k v m x; rw [e _ (by simp [mapSeqOpNames])]; exact h.select k v m x
  · intro k v m x y; rw [e _ (by simp [mapSeqOpNames])]; exact h.update_same k v m x y
  · intro k v m x y z hz; rw [e _ (by simp [mapSeqOpNames])]; exact h.update_other k v m x y z hz
  · intro a s; rw [e _ (by simp [mapSeqOpNames])]; exact h.length a s
  · intro a; rw [e _ (by simp [mapSeqOpNames])]; exact h.empty a
  · intro a s t; rw [e _ (by simp [mapSeqOpNames])]; exact h.append a s t
  · intro a s x; rw [e _ (by simp [mapSeqOpNames])]; exact h.build a s x
  · intro a s x; rw [e _ (by simp [mapSeqOpNames])]; exact h.contains a s x
  · intro n hn a s i hi; rw [e _ (eSel n hn)]; exact h.select_in n hn a s i hi
  · intro n hn a s i x h0 hi; rw [e _ (eUpd n hn)]; exact h.update_in n hn a s i x h0 hi
  · intro n hn a s i h0 hi; rw [e _ (eTake n hn)]; exact h.take_in n hn a s i h0 hi
  · intro n hn a s i h0 hi; rw [e _ (eDrop n hn)]; exact h.drop_in n hn a s i h0 hi

end Lambda

end
