/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
import Init.Data.Vector.Perm
import all Init.Data.Array.QSort.Basic
import all Init.Data.Array.BinSearch

/-! # Properties of `Array.qsort` and `Array.binSearch`

Sorting with `Array.qsort` permutes the array (`Array.mem_qsort`: it keeps the elements) and,
for an irreflexive transitive order, leaves it sorted, so `Array.binSearch` on it finds every
member (`Array.binSearch_qsort_isSome_of_mem`). `Array.binSearch` returns only elements of the
array equivalent to the key (`Array.binSearch_eq_some`). -/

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

namespace Array.QSortSpec

/-- `Seg lo hi a b`: `b` equals `a` outside `[lo, hi]`, and on `[lo, hi]` every value of `b`
occurs in `a` and every value of `a` occurs in `b`. -/
private def Seg {α : Type _} {n : Nat} (lo hi : Nat) (a b : Vector α n) : Prop :=
  (∀ i (h : i < n), (i < lo ∨ hi < i) → b[i] = a[i]) ∧
  (∀ i (h : i < n), lo ≤ i → i ≤ hi → ∃ j, ∃ h : j < n, lo ≤ j ∧ j ≤ hi ∧ b[i] = a[j]) ∧
  (∀ j (h : j < n), lo ≤ j → j ≤ hi → ∃ i, ∃ h : i < n, lo ≤ i ∧ i ≤ hi ∧ b[i] = a[j])

/-- `Seg` is reflexive. -/
private theorem seg_refl {α : Type _} {n : Nat} {lo hi : Nat} {a : Vector α n} : Seg lo hi a a :=
  ⟨fun _ _ _ => rfl, fun i h h1 h2 => ⟨i, h, h1, h2, rfl⟩, fun i h h1 h2 => ⟨i, h, h1, h2, rfl⟩⟩

/-- `Seg` is transitive. -/
private theorem seg_trans {α : Type _} {n : Nat} {lo hi : Nat} {a b c : Vector α n}
    (h1 : Seg lo hi a b) (h2 : Seg lo hi b c) : Seg lo hi a c := by
  refine ⟨fun i h hi => (h2.1 i h hi).trans (h1.1 i h hi), fun i h l u => ?_, fun j h l u => ?_⟩
  · obtain ⟨j, hj, l', u', e⟩ := h2.2.1 i h l u
    obtain ⟨k, hk, l'', u'', e'⟩ := h1.2.1 j hj l' u'
    exact ⟨k, hk, l'', u'', e.trans e'⟩
  · obtain ⟨i, hi, l', u', e⟩ := h1.2.2 j h l u
    obtain ⟨k, hk, l'', u'', e'⟩ := h2.2.2 i hi l' u'
    exact ⟨k, hk, l'', u'', e'.trans e⟩

/-- `Seg` on a subsegment implies `Seg` on any enclosing segment. -/
private theorem seg_mono {α : Type _} {n : Nat} {lo hi lo' hi' : Nat} {a b : Vector α n}
    (s : Seg lo hi a b) (hl : lo' ≤ lo) (hh : hi ≤ hi') : Seg lo' hi' a b := by
  refine ⟨fun i h hi => s.1 i h (by omega), fun i h l u => ?_, fun j h l u => ?_⟩
  · by_cases c : lo ≤ i ∧ i ≤ hi
    · obtain ⟨j, hj, l', u', e⟩ := s.2.1 i h c.1 c.2
      exact ⟨j, hj, by omega, by omega, e⟩
    · exact ⟨i, h, l, u, s.1 i h (by omega)⟩
  · by_cases c : lo ≤ j ∧ j ≤ hi
    · obtain ⟨i, hi, l', u', e⟩ := s.2.2 j h c.1 c.2
      exact ⟨i, hi, by omega, by omega, e⟩
    · exact ⟨j, h, l, u, s.1 j h (by omega)⟩

/-- Swapping two positions of `[lo, hi]` satisfies `Seg lo hi`. -/
private theorem seg_swap {α : Type _} {n : Nat} {lo hi i j : Nat} {a : Vector α n}
    (hi' : i < n) (hj : j < n) (l1 : lo ≤ i) (u1 : i ≤ hi) (l2 : lo ≤ j) (u2 : j ≤ hi) :
    Seg lo hi a (a.swap i j) := by
  refine ⟨fun x h hx => ?_, fun x h l u => ?_, fun x h l u => ?_⟩
  · rw [Vector.getElem_swap_of_ne] <;> omega
  · by_cases e1 : x = i
    · exact ⟨j, hj, l2, u2, by simp [e1]⟩
    · by_cases e2 : x = j
      · exact ⟨i, hi', l1, u1, by simp [e2]⟩
      · exact ⟨x, h, l, u, by rw [Vector.getElem_swap_of_ne] <;> omega⟩
  · by_cases e1 : x = i
    · exact ⟨j, hj, l2, u2, by simp [e1]⟩
    · by_cases e2 : x = j
      · exact ⟨i, hi', l1, u1, by simp [e2]⟩
      · exact ⟨x, h, l, u, by rw [Vector.getElem_swap_of_ne] <;> omega⟩

/-- `Seg lo hi` is preserved by a further swap of two positions of `[lo, hi]`. -/
private theorem seg_swap' {α : Type _} {n : Nat} {lo hi i j : Nat} {a b : Vector α n}
    (s : Seg lo hi a b) (hi' : i < n) (hj : j < n) (l1 : lo ≤ i) (u1 : i ≤ hi) (l2 : lo ≤ j)
    (u2 : j ≤ hi) : Seg lo hi a (b.swap i j) :=
  seg_trans s (seg_swap hi' hj l1 u1 l2 u2)

/-- Postcondition of a partition of `[lo, hi]` of `a` into pivot index `m` and vector `v`. -/
private def PSpec {α : Type _} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (a : Vector α n)
    (m : Nat) (v : Vector α n) : Prop :=
  Seg lo hi a v ∧ m < hi ∧ ∃ hm : m < n,
    (∀ x (h : x < n), lo ≤ x → x < m → lt v[x] v[m] = true) ∧
    (∀ x (h : x < n), m < x → x ≤ hi → lt v[x] v[m] = false)

/-- The partition loop meets `PSpec` under its loop invariant. -/
private theorem loop_spec {α : Type _} {n : Nat} (lt : α → α → Bool) (lo hi : Nat)
    (hhi : hi < n) (pivot : α) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k)
    (w : k ≤ hi) (hp : as[hi] = pivot)
    (hlt : ∀ x (h : x < n), lo ≤ x → x < i → lt as[x] pivot = true)
    (hge : ∀ x (h : x < n), i ≤ x → x < k → lt as[x] pivot = false)
    (hex : i < k ∨ ∃ x, ∃ h : x < n, k ≤ x ∧ x < hi ∧ lt as[x] pivot = false) :
    PSpec lt lo hi as (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).1.1
      (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2 := by
  induction as, i, k, ilo, ik, w using Array.qpartition.loop.induct lt lo hi hhi pivot with
  | case1 as i k ilo ik w h c ih =>
    unfold Array.qpartition.loop
    simp only [h, ↓reduceDIte, c, ↓reduceIte]
    have s := seg_swap (lo := lo) (hi := hi) (i := i) (j := k) (a := as) (by omega) (by omega)
      ilo (by omega) (by omega) (by omega)
    have r := ih (by rw [Vector.getElem_swap_of_ne] <;> omega) ?_ ?_ ?_
    · exact ⟨seg_trans s r.1, r.2⟩
    · intro x hx l u
      by_cases e : x = i
      · subst e; simpa using c
      · rw [Vector.getElem_swap_of_ne] <;> first | omega | exact hlt x hx l (by omega)
    · intro x hx l u
      by_cases e : x = k
      · subst e; simp only [Vector.getElem_swap_right]
        exact hge i (by omega) (Nat.le_refl _) (by omega)
      · rw [Vector.getElem_swap_of_ne] <;> first | omega | exact hge x hx (by omega) (by omega)
    · rcases hex with hex | ⟨x, hx, l, u, e⟩
      · omega
      · by_cases ex : x = k
        · subst ex; simp_all
        · right; exact ⟨x, hx, by omega, u, by
            rw [Vector.getElem_swap_of_ne] <;> first | omega | exact e⟩
  | case2 as i k ilo ik w h c ih =>
    unfold Array.qpartition.loop
    simp only [h, ↓reduceDIte, c, ↓reduceIte, Bool.false_eq_true]
    refine ih hp hlt (fun x hx l u => ?_) (.inl (by omega))
    by_cases e : x = k
    · subst e; simpa using c
    · exact hge x hx l (by omega)
  | case3 as i k ilo ik w h =>
    unfold Array.qpartition.loop
    simp only [h, ↓reduceDIte]
    have hk : k = hi := by omega
    subst hk
    have hi' : i < k := by rcases hex with hex | ⟨x, _, l, u, _⟩ <;> omega
    refine ⟨seg_swap (lo := lo) (hi := k) (by omega) hhi ilo (by omega) (by omega) (Nat.le_refl _),
      hi', by omega,
      fun x hx l u => ?_, fun x hx l u => ?_⟩
    · simp only [Vector.getElem_swap_left]
      rw [Vector.getElem_swap_of_ne] <;> first | omega | (rw [hp]; exact hlt x hx l u)
    · simp only [Vector.getElem_swap_left, hp]
      by_cases e : x = k
      · subst e; simp only [Vector.getElem_swap_right]; exact hge i (by omega) (Nat.le_refl _) hi'
      · rw [Vector.getElem_swap_of_ne] <;> first | omega | exact hge x hx (by omega) (by omega)

/-- The partition of `[lo, hi]` with `lo < hi` meets `PSpec`. -/
private theorem qpartition_spec {α : Type _} {n : Nat} {lt : α → α → Bool}
    (irr : ∀ a, lt a a = false) (tr : ∀ a b c, lt a b → lt b c → lt a c)
    (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) (h : lo < hi) :
    PSpec lt lo hi as (Array.qpartition as lt lo hi w hlo hhi).1.1
      (Array.qpartition as lt lo hi w hlo hhi).2 := by
  have key : ∀ b : Vector α n, Seg lo hi as b → lt b[(lo + hi) / 2] b[hi] = false →
      PSpec lt lo hi as (Array.qpartition.loop lt lo hi hhi b[hi] b lo lo).1.1
        (Array.qpartition.loop lt lo hi hhi b[hi] b lo lo).2 := fun b s e => by
    have r := loop_spec lt lo hi hhi b[hi] b lo lo (by omega) (by omega) (by omega) rfl
      (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega)
      (.inr ⟨_, by omega, by omega, by omega, e⟩)
    exact ⟨seg_trans s r.1, r.2⟩
  have asy : ∀ a b, lt a b = true → lt b a = false := fun a b h => by
    cases e : lt b a
    · rfl
    · have hirr := irr a; rw [tr a b a h e] at hirr; contradiction
  have sw : ∀ (b : Vector α n) i j (hi : i < n) (hj : j < n), lt b[i] b[j] = true →
      lt (b.swap i j)[i] (b.swap i j)[j] = false := fun b i j _ _ h => by
    rw [Vector.getElem_swap_left, Vector.getElem_swap_right]; exact asy _ _ h
  unfold Array.qpartition
  dsimp only
  split <;> split <;> split <;> apply key
  all_goals first
    | ((repeat' apply seg_swap') <;> first | omega | exact seg_refl)
    | (rename_i h3; first
        | exact Bool.eq_false_iff.mpr h3
        | exact sw _ _ _ _ _ h3)

/-- `v` is sorted for `lt` on `[lo, hi]`: no later element is `lt` an earlier one. -/
private def Sorted {α : Type _} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (v : Vector α n) :
    Prop :=
  ∀ i j (hi' : i < n) (hj : j < n), lo ≤ i → i < j → j ≤ hi → lt v[j] v[i] = false

/-- `qsort.sort` permutes `[lo, hi]` only (`Seg`) and leaves it sorted. -/
private theorem sort_spec {α : Type _} {n : Nat} {lt : α → α → Bool}
    (irr : ∀ a, lt a a = false) (tr : ∀ a b c, lt a b → lt b c → lt a c)
    (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Seg lo hi as (Array.qsort.sort lt as lo hi w hlo hhi) ∧
      Sorted lt lo hi (Array.qsort.sort lt as lo hi w hlo hhi) := by
  induction as, lo, hi, w, hlo, hhi using Array.qsort.sort.induct lt with
  | case1 as lo hi w hlo hhi h mid hmid as1 e hge =>
    have P := qpartition_spec irr tr as lo hi w hlo hhi h
    rw [e] at P; dsimp only at P
    exact absurd P.2.1 (by omega)
  | case2 as lo hi w hlo hhi h mid hmid as1 e hlt ih1 _ ih3 =>
    have P := qpartition_spec irr tr as lo hi w hlo hhi h
    rw [e] at P; dsimp only at P
    obtain ⟨P1, -, hm, PA, PB⟩ := P
    rw [Array.qsort.sort]
    simp only [h, ↓reduceDIte, e, hlt]
    refine ⟨seg_trans P1 (seg_trans (seg_mono ih1.1 (Nat.le_refl _) hmid.2)
      (seg_mono ih3.1 (by omega) (Nat.le_refl _))), fun i j hi' hj l ij u => ?_⟩
    by_cases cj : j ≤ mid
    · rw [ih3.1.1 i hi' (.inl (by omega)), ih3.1.1 j hj (.inl (by omega))]
      exact ih1.2 i j hi' hj l ij cj
    by_cases ci : mid + 1 ≤ i
    · exact ih3.2 i j hi' hj ci ij u
    rw [ih3.1.1 i hi' (.inl (by omega))]
    obtain ⟨i', hi'', l1, u1, e1⟩ := ih1.1.2.1 i hi' l (by omega)
    obtain ⟨j', hj', l2, u2, e2⟩ := ih3.1.2.1 j hj (by omega) u
    rw [e1, e2, ih1.1.1 j' hj' (.inr (by omega))]
    have hB := PB j' hj' (by omega) u2
    by_cases ei : i' = mid
    · subst ei; exact hB
    · cases c : lt as1[j'] as1[i']
      · rfl
      · rw [tr _ _ _ c (PA i' hi'' l1 (by omega))] at hB; contradiction
  | case3 as lo hi w hlo hhi h =>
    rw [Array.qsort.sort]
    simp only [h, ↓reduceDIte]
    exact ⟨seg_refl, fun _ _ _ _ _ _ _ => by omega⟩

/-- On an array sorted for an irreflexive `lt`, `binSearchAux` started on a range `[lo, hi]`
that contains an index `p` with `as[p] = k` returns `some`. -/
private theorem binSearchAux_isSome {α : Type} {lt : α → α → Bool}
    (irr : ∀ a, lt a a = false) (as : Array α) (k : α)
    (hs : ∀ i j (hi : i < as.size) (hj : j < as.size), i < j → lt as[j] as[i] = false)
    (p : Nat) (hp : p < as.size) (e : as[p] = k) (lo : Fin (as.size + 1)) (hi : Fin as.size)
    (h : lo.1 ≤ hi.1) (hlp : lo.1 ≤ p) (hph : p ≤ hi.1) :
    (Array.binSearchAux lt id as k lo hi h).isSome = true := by
  have below : ∀ m (hm : m < as.size), lt as[m] k = true → m < p := fun m hm c => by
    rcases Nat.lt_or_ge m p with h | h
    · exact h
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [← e, hs p m hp hm h] at c; contradiction
    · rw [e, irr] at c; contradiction
  have above : ∀ m (hm : m < as.size), lt k as[m] = true → p < m := fun m hm c => by
    rcases Nat.lt_or_ge p m with h | h
    · exact h
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [← e, hs m p hm hp h] at c; contradiction
    · rw [e, irr] at c; contradiction
  induction lo, hi, h using Array.binSearchAux.induct lt as k with
  | case1 lo hi h m a c h2 _ ih =>
    simp only [m, a] at c h2
    rw [Array.binSearchAux]; simp only [c, ↓reduceIte, h2, ↓reduceDIte]
    exact ih (below _ _ c) hph
  | case2 lo hi h m a c h2 _ => have := below _ _ c; omega
  | case3 lo hi h m a c c2 h3 _ => have := above _ _ c2; omega
  | case4 lo hi h m a c c2 h3 _ ih =>
    simp only [m, a] at c c2 h3
    rw [Array.binSearchAux]; simp only [c, c2, h3, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
    have := above _ _ c2
    exact ih hlp (by simp; omega)
  | case5 lo hi h m a c c2 _ =>
    simp only [m, a] at c c2
    rw [Array.binSearchAux]; simp [c, c2]

/-- On an array sorted for an irreflexive `lt`, `binSearch` for any of its elements returns
`some`. -/
private theorem binSearch_isSome {α : Type} {lt : α → α → Bool} (irr : ∀ a, lt a a = false)
    (as : Array α)
    (hs : ∀ i j (hi : i < as.size) (hj : j < as.size), i < j → lt as[j] as[i] = false)
    (p : Nat) (hp : p < as.size) : (as.binSearch as[p] lt).isSome = true := by
  unfold Array.binSearch
  simp only [show 0 < as.size by omega, ↓reduceDIte, show as.size - 1 < as.size by omega,
    ↓reduceIte, Nat.zero_le]
  exact binSearchAux_isSome irr as _ hs p hp rfl _ _ _ (Nat.zero_le _) (by simp; omega)

/-- `binSearchAux` returns only an element of the array that is neither `lt` the key nor greater
than it. -/
private theorem binSearchAux_some {α : Type} {lt : α → α → Bool} (as : Array α) (k : α)
    (lo : Fin (as.size + 1)) (hi : Fin as.size) (h : lo.1 ≤ hi.1) {a : α}
    (hr : Array.binSearchAux lt id as k lo hi h = some a) :
    (∃ i, ∃ hi : i < as.size, as[i] = a) ∧ lt a k = false ∧ lt k a = false := by
  induction lo, hi, h using Array.binSearchAux.induct lt as k with
  | case1 lo hi h m a' c h2 _ ih =>
    simp only [m, a'] at c h2
    rw [Array.binSearchAux] at hr
    simp only [c, ↓reduceIte, h2, ↓reduceDIte] at hr
    exact ih hr
  | case2 lo hi h m a' c h2 =>
    simp only [m, a'] at c h2
    rw [Array.binSearchAux] at hr
    simp [c, h2] at hr
  | case3 lo hi h m a' c c2 h3 =>
    simp only [m, a'] at c c2 h3
    rw [Array.binSearchAux] at hr
    simp only [c, c2, ↓reduceIte, Bool.false_eq_true] at hr
    split at hr
    · cases hr
    · contradiction
  | case4 lo hi h m a' c c2 h3 _ ih =>
    simp only [m, a'] at c c2 h3
    rw [Array.binSearchAux] at hr
    simp only [c, c2, h3, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true] at hr
    exact ih hr
  | case5 lo hi h m a' c c2 =>
    simp only [m, a'] at c c2
    rw [Array.binSearchAux] at hr
    simp only [c, c2, Bool.false_eq_true, ↓reduceIte, id, Option.some.injEq] at hr
    subst hr
    exact ⟨⟨_, _, rfl⟩, Bool.eq_false_iff.2 c, Bool.eq_false_iff.2 c2⟩

end Array.QSortSpec

open Array.QSortSpec in
/-- **Binary search in a quicksorted list finds its members**: for an irreflexive, transitive
`lt`, binary search for a member `k` of `l` in `l` sorted by `qsort` with `lt` returns `some`. -/
theorem Array.binSearch_qsort_isSome_of_mem {α : Type} {lt : α → α → Bool}
    (irr : ∀ a, lt a a = false) (tr : ∀ a b c, lt a b → lt b c → lt a c)
    {l : List α} {k : α} (h : k ∈ l) : ((l.toArray.qsort lt).binSearch k lt).isSome = true := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem h
  have hn : l.toArray.size ≠ 0 := by simp only [List.size_toArray]; omega
  obtain ⟨r, hq, s, so⟩ : ∃ r : Vector α l.toArray.size, l.toArray.qsort lt = r.toArray ∧
      Seg (min 0 (l.toArray.size - 1))
        (max (min 0 (l.toArray.size - 1)) (min (l.toArray.size - 1) (l.toArray.size - 1)))
        l.toArray.toVector r ∧
      Sorted lt (min 0 (l.toArray.size - 1))
        (max (min 0 (l.toArray.size - 1)) (min (l.toArray.size - 1) (l.toArray.size - 1))) r :=
    ⟨_, by unfold Array.qsort; simp only [hn, ↓reduceDIte],
      sort_spec irr tr _ _ _ (by omega) (by simp; omega) (by simp; omega)⟩
  rw [hq]
  obtain ⟨i, hi, -, -, ei⟩ := s.2.2 p (by simpa using hp) (by omega) (by simp; omega)
  have := binSearch_isSome irr r.toArray (fun i j hi hj ij => by
    simpa using
      so i j (by simpa using hi) (by simpa using hj) (by omega) ij (by simp at hj ⊢; omega))
    i (by simpa using hi)
  simpa [ei] using this

open Array.QSortSpec in
/-- **Binary search returns only elements equivalent to the key**: `binSearch` returns an element
of the array that is neither `lt` the key nor greater than it. -/
theorem Array.binSearch_eq_some {α : Type} {lt : α → α → Bool} {as : Array α} {k a : α}
    (h : as.binSearch k lt = some a) :
    (∃ i, ∃ hi : i < as.size, as[i] = a) ∧ lt a k = false ∧ lt k a = false := by
  unfold Array.binSearch at h
  split at h
  · simp only [Nat.zero_le, ↓reduceDIte] at h
    exact binSearchAux_some _ _ _ _ _ h
  · cases h

end -- public section
