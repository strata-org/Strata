/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Util.ListUtils
import all Strata.Util.ListUtils
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Properties of list utilities

Miscellaneous list lemmas: `Forall`/`Rel₂`, `Disj`, `Subset`,
`removeAll`/`replaceAll`, `uniq`, and `zip`/`map` results.

## Key theorems

* `List.Forall_mem_iff`, `List.Forall_append`, `List.Forall_flatMap`, `List.all_mono`,
  `List.forall_of_all_decide`
* `List.Disjoint_app`, `List.Disjoint_Nodup_iff`
* `List.eq_of_mem_of_nodup_fst` — members with the same first component are equal when first
  components are distinct
* `List.disjointB_eq_true_iff` — the Boolean `disjointB` decides `Disj`
* `List.impAll_iff` — hypotheses taken one at a time are the hypothesis that each holds
* `List.nodup_uniq`, `List.length_dedup_of_subset_le`
* `List.length_eq_of_nodup_of_mem_iff`, `List.inj_implies_nodup`, `List.sum_size_le`
* `List.two_le_length_of_mem_of_ne` — a list with two distinct members has at least two elements
* `List.exists_split_of_cons_sublist` — a list that starts a sublist of `l` splits `l` at its
  first element
* `List.nodupB_eq_true_iff` — the linear `nodupB` check decides `Nodup`
* `List.mem_groupValuesByKey`, `List.of_mem_groupValuesByKey` — membership in `groupValuesByKey`
* `List.foldl_push_map`, `List.foldl_fst_toList_of_push` — folds that push onto an array
* `List.foldr_filter_of_drop`, `List.forIn_filter_of_drop`, `List.flatMap_filter_of_drop` — a fold,
  a `forIn` loop or a `flatMap` on which the dropped elements act as the identity is unchanged by
  the filter
* `List.filter_getElem?_take`, `List.filter_take_exists`, `List.filter_getElem?_take_drop` —
  the prefixes and suffixes of a filtered list are filtered prefixes and suffixes
* `List.eq_take_append_of_suffix` — a list is a prefix followed by its suffix;
  `List.eq_of_length_le_one` — the members of a list of at most one element are equal
* `List.eq_of_append_cons_eq_of_not_mem` — the parts of two lists before a first `c` are equal
* `List.eq_of_mem_of_filterMap_eq_some` — members a duplicate-free `filterMap` maps to one value
  are equal
* `List.mem_flatten_modify_append` — when the extended list is in bounds, a member of a flattening
  with one list extended is exactly a member of the original flattening or the added element; and
  its bound-free forward direction `List.mem_flatten_modify_append_of`
* `List.dropWhile_append_stop` — `dropWhile p` on `X ++ D`, when the first element of `D` does not
  meet `p`, is `dropWhile p` on `X` followed by `D`
-/

public section
open List

/-- `List.all` is monotone under pointwise implication between Boolean predicates. -/
theorem List.all_mono {α : Type} {source target : α → Bool} {xs : List α}
    (hmono : ∀ x, source x = true → target x = true)
    (h : xs.all source = true) : xs.all target = true := by
  rw [List.all_eq_true] at h ⊢
  intro x hx
  exact hmono x (h x hx)

/-- Every element of a list satisfies a decidable predicate when the list's `all` check of
it passes. -/
theorem List.forall_of_all_decide {α : Type} {l : List α} {p : α → Prop} [DecidablePred p]
    (h : l.all (fun x => decide (p x)) = true) : ∀ x ∈ l, p x :=
  fun x hx => of_decide_eq_true ((List.all_eq_true.1 h) x hx)

@[simp, grind =]
theorem List.Forall_nil {α} (p : α → Prop) : Forall p [] ↔ True := by
  simp [Forall]


@[simp, grind =]
theorem List.Forall_cons (p : α → Prop) (x : α) : ∀ l : List α, Forall p (x :: l) ↔ p x ∧ Forall p l
  | [] => (and_iff_left_of_imp fun _ ↦ trivial).symm
  | _ :: _ => Iff.rfl


theorem List.Forall_mem_iff : ∀ {l : List α}, Forall p l ↔ ∀ x ∈ l, p x
  | [] => (iff_true_intro <| forall_mem_nil _).symm
  | x :: l => by rw [List.forall_mem_cons, List.Forall_cons, List.Forall_mem_iff]


theorem List.Forall_append : Forall P (a ++ b) ↔ Forall P a ∧ Forall P b := by
  apply Iff.intro
  . induction a <;> simp [Forall]
    case cons h t ih =>
    intros Hp Hfa
    specialize ih Hfa
    exact ⟨⟨Hp, ih.1⟩, ih.2⟩
  . induction a <;> simp [Forall]
    case cons h t ih =>
    intros Hp Hfa1 Hfa2
    specialize ih ⟨Hfa1, Hfa2⟩
    exact ⟨Hp, ih⟩


/-- The empty list is disjoint from anything. -/
theorem List.Disjoint_nil_left (l : List α) : List.Disj [] l := by
  intro a ha _; simp at ha


/-- A singleton is disjoint from `l` iff its element is not in `l`. -/
theorem List.Disjoint_singleton_left {a : α} {l : List α} :
    List.Disj [a] l ↔ a ∉ l := by
  constructor
  · intro h hmem; exact h (by simp) hmem
  · intro h b hb hbl
    rw [List.mem_singleton] at hb; exact h (hb ▸ hbl)


/-- Disjointness on a `cons` splits into head-membership and tail-disjointness. -/
theorem List.Disjoint_cons_left {a : α} {l₁ l₂ : List α} :
    List.Disj (a :: l₁) l₂ ↔ a ∉ l₂ ∧ List.Disj l₁ l₂ := by
  constructor
  · intro h
    refine ⟨fun hmem => h (List.mem_cons_self ..) hmem, ?_⟩
    intro b hb hbl; exact h (List.mem_cons_of_mem _ hb) hbl
  · intro h b hb hbl
    rw [List.mem_cons] at hb
    cases hb with
    | inl he => exact h.1 (he ▸ hbl)
    | inr hm => exact h.2 hm hbl

/-- Two members of a list without duplicate first components are equal when their first
    components are. -/
theorem List.eq_of_mem_of_nodup_fst {α β : Type _} :
    ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → ∀ {a b : α × β}, a ∈ l → b ∈ l → a.1 = b.1 →
      a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | c :: l, hnd, a, b, ha, hb, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd ⟨b, h2, h.symm⟩ hnd.1
    · subst h2; exact absurd ⟨a, h1, h⟩ hnd.1
    · exact List.eq_of_mem_of_nodup_fst hnd.2 h1 h2 h

/-- `List.disjointB` decides `List.Disj`. -/
theorem List.disjointB_eq_true_iff [BEq α] [LawfulBEq α] {l₁ l₂ : List α} :
    l₁.disjointB l₂ = true ↔ List.Disj l₁ l₂ := by
  simp only [List.disjointB, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.contains_eq_mem, decide_eq_false_iff_not, List.Disj]

/-- The hypotheses of a list, taken one at a time, are the hypothesis that each of them
    holds. -/
theorem List.impAll_iff {hs : List Prop} {G : Prop} : hs.impAll G ↔ ((∀ h ∈ hs, h) → G) := by
  induction hs with
  | nil => simp [List.impAll]
  | cons h r ih => simp only [List.impAll, ih, List.forall_mem_cons, and_imp]

/-- Folding the appending of `h`'s results onto an array gives the array followed by `l.flatMap
    h`. -/
theorem List.foldl_append_toArray {α β : Type} (h : α → List β) :
    ∀ (l : List α) (acc : Array β),
      (l.foldl (fun acc x => acc ++ (h x).toArray) acc).toList = acc.toList ++ l.flatMap h
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, foldl_append_toArray h l]
    simp [List.flatMap_cons]

/-- Folding the pushing of `h`'s results onto an array appends `l.map h` to it. -/
theorem List.foldl_push_map {α β : Type} (h : α → β) :
    ∀ (l : List α) (acc : Array β), l.foldl (fun acc x => acc.push (h x)) acc = acc ++ (l.map
        h).toArray
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, foldl_push_map h l]
    simp

/-- A fold whose step appends `(h x).toList` to the array of its accumulator returns that array
    followed by `l.filterMap h`. -/
theorem List.foldl_toList_eq_filterMap {α β : Type} {g : Array β → α → Array β}
    (h : α → Option β) (hg : ∀ acc x, (g acc x).toList = acc.toList ++ (h x).toList) :
    ∀ (l : List α) (acc : Array β), (l.foldl g acc).toList = acc.toList ++ l.filterMap h
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, foldl_toList_eq_filterMap h hg l, hg]
    cases hx : h x <;> simp [hx]

/-- A fold whose step appends each element to the array of its accumulator returns that array
    followed by the elements. -/
theorem List.foldl_fst_toList_of_push {α β : Type} {f : Array α × β → α → Array α × β} :
    ∀ (l : List α), (∀ a x, x ∈ l → (f a x).1.toList = a.1.toList ++ [x]) →
      ∀ (a : Array α × β), (l.foldl f a).1.toList = a.1.toList ++ l
  | [], _, _ => by simp
  | x :: l, hf, a => by
    rw [List.foldl_cons,
      foldl_fst_toList_of_push l (fun a' x' hx => hf a' x' (List.mem_cons_of_mem _ hx)),
      hf a x List.mem_cons_self]
    simp

/-- A property of the accumulator that every step of a fold keeps holds at its end. -/
theorem List.foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) :
    ∀ (l : List α) (b : β), P b → (∀ b a, a ∈ l → P b → P (f b a)) → P (l.foldl f b)
  | [], _, hb, _ => hb
  | a :: l, b, hb, hf =>
    foldl_inv P f l (f b a) (hf b a List.mem_cons_self hb)
      fun b' a' ha' => hf b' a' (List.mem_cons_of_mem _ ha')

/-- For `i` in bounds, an element is in the flattening of `l` with its `i`-th list extended by
    `e` exactly when it is in the flattening of `l` or is `e`. -/
theorem List.mem_flatten_modify_append {α : Type} {l : List (List α)} {i : Nat} {e x : α}
    (hi : i < l.length) :
    x ∈ (l.modify i (· ++ [e])).flatten ↔ x ∈ l.flatten ∨ x = e := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp [List.modify, List.modifyHead, or_comm, or_left_comm]
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.modify_succ_cons, List.flatten_cons, List.mem_append, ih hi, or_assoc]

/-- An element of the flattening of `l` with its `i`-th list extended by `e` is in the
    flattening of `l` or is `e`. -/
theorem List.mem_flatten_modify_append_of {α : Type} {l : List (List α)} {i : Nat} {e x : α}
    (h : x ∈ (l.modify i (· ++ [e])).flatten) : x ∈ l.flatten ∨ x = e := by
  by_cases hi : i < l.length
  · exact (List.mem_flatten_modify_append hi).1 h
  · rw [List.modify_eq_self (by omega)] at h; exact .inl h

/-- `dropWhile p` on `X ++ D`, where the first element of `D`, if any, does not meet `p`, is
    `dropWhile p` on `X` followed by `D`. -/
theorem List.dropWhile_append_stop {α : Type} {p : α → Bool} {X D : List α}
    (hD : D.head?.all (! p ·) = true) : (X ++ D).dropWhile p = X.dropWhile p ++ D := by
  rw [List.dropWhile_append]
  split
  · rename_i h
    rw [List.isEmpty_iff.1 h, List.nil_append]
    cases D with
    | nil => rfl
    | cons d D => rw [List.dropWhile_cons_of_neg (by simpa using hD)]
  · rfl

end -- public section

theorem List.removeAll_Sublist [BEq α] {xs ys : List α}:
  (xs.removeAll ys).Sublist xs := by
  induction xs
  case nil => simp_all
  case cons h t ih => simp [List.removeAll]


theorem List.removeAll_Disjoint  [BEq α] [LawfulBEq α] {xs ys : List α}:
  (xs.removeAll ys).Disj ys := by
  induction xs <;> simp [removeAll, Disj] at *


theorem List.Disj.mono (h₁ : a.Sublist b) (h₂ : c.Sublist d) :
  Disj b d → Disj a c := λ Hdis _ Hin1 Hin2 ↦
  Hdis (Sublist.mem Hin1 h₁) (Sublist.mem Hin2 h₂)


theorem List.Disj.mono_left (h : a.Sublist b) :
  Disj b c → Disj a c := λ Hdis ↦ mono h (Sublist.refl c) Hdis


theorem List.Disj.mono_right (h : c.Sublist d) :
  Disj a d → Disj a c := λ Hdis ↦ mono (Sublist.refl a) h Hdis


theorem List.Disj.removeAll [BEq α] [LawfulBEq α ] {xs ys zs: List α} :
  Disj xs ys → Disj (zs ++ xs) (ys.removeAll zs) := by
  intros Hdisj a Hin1 Hin2
  simp_all only [mem_append]
  apply @Hdisj a
  . cases Hin1 with
    | inl Hin =>
      simp [List.removeAll] at Hin2
      have HH := List.elem_eq_true_of_mem Hin
      simp_all
    | inr Hin => assumption
  . have Hsub := List.removeAll_Sublist (xs:=ys) (ys:=zs)
    exact Sublist.mem Hin2 Hsub


theorem List.Disjoint_cons_head : (h :: t).Disj l → ¬h ∈ l := by
  intros Hdis Hin
  simp only [Disj, mem_cons, imp_false, forall_eq_or_imp] at Hdis
  exact Hdis.1 Hin


theorem List.Disjoint_cons_tail : (h :: t).Disj l → t.Disj l := by
  intros Hdis Hin
  simp only [Disj, mem_cons, imp_false, forall_eq_or_imp] at Hdis
  exact Hdis.2 Hin


theorem List.Disjoint_app :
  List.Disj l1 l ∧ l2.Disj l ↔ (l1 ++ l2).Disj l := by
  apply Iff.intro
  . induction l1
    case nil => simp [Disj]
    case cons h t ih =>
    intros Hnin x Hin1 Hin2
    specialize ih ⟨List.Disjoint_cons_tail Hnin.1, Hnin.2⟩
    simp only [cons_append, mem_cons, mem_append] at Hin1
    cases Hin1 with
    | inl Hin =>
      simp_all only
      exact Disjoint_cons_head Hnin.1 Hin2
    | inr Hin =>
      cases Hin with
    | inl Hin =>
      apply ih ?_ Hin2
      exact mem_append_left l2 Hin
    | inr Hin =>
      exact Hnin.2 Hin Hin2
  . induction l1
    case nil => simp [Disj]
    case cons h t ih =>
    intros Hnin
    refine ⟨?_, ?_⟩
    . intros x Hin1 Hin2
      apply Hnin _ Hin2
      exact mem_append_left l2 Hin1
    . specialize ih (Disjoint_cons_tail Hnin)
      exact ih.2


theorem List.Disjoint_Nodup_iff :
List.Nodup a ∧ b.Nodup ∧ a.Disj b ↔ (a ++ b).Nodup := by
  apply Iff.intro
  . intros H
    refine nodup_append.mpr ?_
    refine ⟨H.1, H.2.1, ?_⟩
    intros a Ha b Hb Heq
    simp_all only
    exact H.2.2 Ha Hb
  . intros Hnd
    have H := nodup_append.mp Hnd
    refine ⟨H.1, H.2.1, ?_⟩
    intros a Ha Hb
    exact H.2.2 _ Ha _ Hb rfl


@[simp]
theorem List.Subset.empty : [].Subset s := by
  intros a Hin
  cases Hin


/-- From Mathlib4
    https://github.com/leanprover-community/mathlib4/blob/ccca47289b3f94a9572a38975e0876c139690a21/Mathlib/Data/List/Lattice.lean#L39-L40
    -/
theorem List.Disj.symm : Disj a b → Disj b a := fun H _ Hin1 Hin2 => H Hin2 Hin1


theorem List.Disj.symm_app (d : Disj l (l₁ ++ l₂))
  : Disj l (l₂ ++ l₁) := fun _ Hin1 Hin2 => d Hin1
        (mem_append.mpr $ Or.symm (mem_append.mp Hin2))


theorem List.Disjoint_Subset_right : Disj vs ks → ks'.Subset ks → vs.Disj ks' := by
  intros Hdis Hsub
  simp only [Disj, imp_false, List.Subset] at *
  intros a Hin1 Hin2
  specialize Hdis Hin1
  simp_all


theorem List.Disjoint_Subset_left : Disj vs ks → List.Subset vs' vs → vs'.Disj ks := by
  intros Hdis Hsub
  apply List.Disj.symm
  apply Disjoint_Subset_right (Disj.symm Hdis) Hsub


theorem List.Disjoint_Subsets : Disj vs ks → List.Subset vs' vs → List.Subset ks' ks → vs'.Disj ks' := by
  intros Hdis Hsub1 Hsub2
  exact List.Disjoint_Subset_left (Disjoint_Subset_right Hdis Hsub2) Hsub1


theorem List.DisjAppLeft' :
  Disj vs (ks ++ ks') → Disj vs ks' := by
  intros Hdist h
  simp only [Disj, mem_append, imp_false, not_or] at *
  intros Hin1 Hin2
  specialize Hdist Hin1
  simp_all


theorem List.DisjAppRight' :
  List.Disj vs (ks ++ ks') → List.Disj vs ks := by
  intros Hdist
  have Hdist' := List.Disj.symm_app Hdist
  exact List.DisjAppLeft' Hdist'


theorem List.Subset.subset_app_of_or_2 {l: List α}: l ⊆ l1 ∨ l ⊆ l2 → l ⊆ l1 ++ l2  := by
  simp only [Subset, List.Subset, mem_append]
  intro H a Ha
  cases H <;> simp_all


theorem List.Subset.subset_app_of_or_3 {l: List α}: l ⊆ l1 ∨ l ⊆ l2 ∨ l ⊆ l3 → l ⊆ l1 ++ l2 ++ l3  := by
  simp only [Subset, List.Subset, append_assoc, mem_append]
  intro H a Ha
  cases H <;> try (rename_i H; cases H)
  any_goals simp_all


theorem List.Subset.subset_app_of_or_4 {l: List α}: l ⊆ l1 ∨ l ⊆ l2 ∨ l ⊆ l3 ∨ l ⊆ l4 → l ⊆ l1 ++ l2 ++ l3 ++ l4 := by
  simp only [Subset, List.Subset, append_assoc, mem_append]
  intro H a Ha
  cases H <;> try (rename_i H; cases H <;> try (rename_i H; cases H))
  any_goals simp_all


theorem List.Subset.assoc {l: List α}: l ⊆ l1 ++ l2 ++ l3 ↔ l ⊆ l1 ++ (l2 ++ l3) := by
  simp [Subset, List.Subset]


theorem List.replaceAll_app {α : Type} [DecidableEq α] {h h' : α} {as bs : List α}:
  List.replaceAll as h h' ++ List.replaceAll bs h h' = List.replaceAll (as ++ bs) h h' := by
  induction as generalizing bs
  case nil => simp [List.replaceAll]
  case cons hh t ih =>
    simp only [replaceAll, cons_append]
    rw [← ih]
    split <;> simp_all


/-- Taken from https://github.com/leanprover/lean4/blob/master/src/Init/Data/List/Lemmas.lean -/
theorem cons_removeAll [BEq α] {x : α} {xs ys : List α} :
    (x :: xs).removeAll ys =
      if ys.contains x = false then
        x :: xs.removeAll ys
      else
        xs.removeAll ys := by
  simp [List.removeAll, List.filter_cons]


theorem List.app_removeAll {α : Type} [BEq α] {xs₁ xs₂ ys : List α}:
  (xs₁ ++ xs₂).removeAll ys =
  (xs₁.removeAll ys) ++ (xs₂.removeAll ys) := by
  induction xs₁ <;> simp_all
  . simp [cons_removeAll]
    split <;> simp_all


theorem removeAll_nil [BEq α] {xs : List α} : xs.removeAll [] = xs := by
  simp [List.removeAll]


theorem List.removeAll_app {α : Type} [BEq α] {xs₁ xs₂ ys : List α}:
  ys.removeAll (xs₁ ++ xs₂) =
  (ys.removeAll xs₁).removeAll xs₂ := by
  induction ys
  case nil => simp [removeAll]
  case cons h t ih =>
    simp [cons_removeAll]
    split <;> simp_all
    . next HH =>
      simp only [cons_removeAll, left_eq_ite_iff, Bool.not_eq_false, cons_ne_self, imp_false, Bool.not_eq_true]
      exact HH.2
    . next HH =>
      split <;> simp_all only [forall_const]
      simp only [cons_removeAll, right_eq_ite_iff, ne_cons_self, imp_false, Bool.not_eq_false]
      exact HH


theorem List.removeAll_comm {α : Type} [BEq α] {xs₁ xs₂ ys : List α}:
  (ys.removeAll xs₂).removeAll xs₁ =
  (ys.removeAll xs₁).removeAll xs₂
  := by
  induction ys
  case nil => simp [removeAll]
  case cons h t ih =>
    simp [cons_removeAll]
    split
    . next HH =>
      simp only [cons_removeAll]
      split <;> simp_all only
      simp only [cons_removeAll, left_eq_ite_iff, Bool.not_eq_false, cons_ne_self, imp_false, Bool.not_eq_true]
      exact HH
    . next HH =>
      split <;> simp_all only [Bool.not_eq_false]
      simp only [cons_removeAll, right_eq_ite_iff, ne_cons_self, imp_false, Bool.not_eq_false]
      exact HH


/-- From Mathlib4 https://github.com/leanprover-community/mathlib4/blob/e70dc4ede17dd5fcda9926c84268e0f270147cba/Mathlib/Data/List/Zip.lean#L32-L37 -/
@[simp]
theorem zip_swap : ∀ (l₁ : List α) (l₂ : List β), (List.zip l₁ l₂).map Prod.swap = List.zip l₂ l₁
  | [], _ => List.zip_nil_right.symm
  | l₁, [] => by rw [List.zip_nil_right]; rfl
  | a :: l₁, b :: l₂ => by
    simp only [List.zip_cons_cons, List.map_cons, zip_swap l₁ l₂, Prod.swap_prod_mk]


theorem replaceAll_mem {α : Type u} [BEq α] [LawfulBEq α] {h h' k : α} {t: List α}:
  k ∈ (t.replaceAll h h') → k ∈ t ∨ k = h' := by
  intros Hr
  induction t generalizing k h h' <;> simp [List.replaceAll] at *
  case cons h t ih =>
    split at Hr <;> simp_all only [beq_iff_eq, List.mem_cons, beq_eq_false_iff_ne, ne_eq]
    . cases Hr with
    | inl heq => simp_all
    | inr hin =>
      specialize ih hin
      cases ih <;> simp_all
    . cases Hr with
    | inl heq => simp_all
    | inr hin =>
      specialize ih hin
      cases ih <;> simp_all


/-- A pair in the zip of a list with itself has equal components. -/
public theorem zip_self_eq :
(k1, k2) ∈ List.zip ks ks → k1 = k2 := by
  intros Hin
  induction ks <;> simp_all
  case cons h t ih =>
  cases Hin <;> simp_all


theorem zip_self_eq' :
k ∈ ks → (k, k) ∈ List.zip ks ks := by
  intros Hin
  induction ks <;> simp_all
  case cons h t ih =>
  cases Hin <;> simp_all


theorem in_replaceAll_removeAll {α : Type u} [BEq α] [LawfulBEq α] {h h' k2 : α} {vs t: List α}:
  k2 ∈ (vs.replaceAll h h').removeAll t → k2 = h' ∨ k2 ∈ vs.removeAll t := by
  intros H
  induction vs generalizing k2 <;> simp [List.removeAll, List.replaceAll] at *
  case cons h t ih =>
    split at H
    . next x heq =>
      have H := H.1
      cases H <;> simp_all
      case tail Hmem =>
        have Hor := replaceAll_mem Hmem
        cases Hor <;> simp_all
    . have H := H.1
      cases H <;> simp_all
      next Hin =>
      have Hor := replaceAll_mem Hin
      cases Hor <;> simp_all


theorem removeAll_cons {α : Type u} [BEq α] [LawfulBEq α] {k h : α} {vs t : List α} :
  k ≠ h →
  k ∈ List.removeAll vs t →
  k ∈ List.removeAll vs (h :: t) := by
  intros Hne Hin
  induction vs <;> simp [List.removeAll] at *
  case cons h' t' ih =>
    simp_all


theorem removeAll_sublist {α : Type u} [BEq α] [LawfulBEq α] (as bs : List α):
  (List.removeAll as bs).Sublist as := by
  induction as <;> simp [List.removeAll]


theorem replaceAll_not_mem {α : Type u} [BEq α] [LawfulBEq α] {h h' : α} {vs : List α}:
  h ≠ h' →
  ¬ h ∈ (vs.replaceAll h h') := by
  intros Hne Hin
  induction vs
  case nil => simp [List.replaceAll] at *
  case cons h t ih =>
    simp [List.replaceAll] at Hin
    split at Hin
    next heq =>
      have heq := beq_iff_eq.1 heq
      simp only [heq, ne_eq, imp_false, BEq.rfl, List.mem_cons] at *
      cases Hin <;> simp_all
    next hne =>
      have hne := ne_of_beq_false hne
      simp_all


theorem List.mem_zip_1 {l₁ : List α} {l₂ : List β}  :
l₁.length = l₂.length →
a ∈ l₁ → ∃ b, (a, b) ∈ l₁.zip l₂ := by
  intros Hlen Hin
  induction l₁ generalizing l₂ <;> simp_all
  case cons h t ih =>
    cases l₂ <;> simp_all
    case cons h' t' =>
    cases Hin with
    | inl Hin => simp_all
    | inr Hin =>
    specialize @ih t' rfl Hin
    cases ih with
    | intro b Hin =>
    refine ⟨b, Or.inr Hin⟩


theorem List.mem_zip_2 {l₁ : List α} {l₂ : List β}  :
l₁.length = l₂.length →
b ∈ l₂ → ∃ a, (a, b) ∈ l₁.zip l₂ := by
  intros Hlen Hin
  induction l₂ generalizing l₁ <;> simp_all
  case cons h t ih =>
    cases l₁ <;> simp_all
    case cons h' t' =>
    cases Hin with
    | inl Hin => simp_all
    | inr Hin =>
    specialize @ih t' Hlen Hin
    cases ih with
    | intro b Hin =>
    refine ⟨b, Or.inr Hin⟩


/-- Decompose `List.mapM` on a cons list into head and tail results. -/
theorem List.mapM_cons_some {f : α → Option β} {a : α} {as : List α} {bs : List β}
    (h : (a :: as).mapM f = some bs) :
    ∃ b bs', f a = some b ∧ as.mapM f = some bs' ∧ bs = b :: bs' := by
  simp only [List.mapM_cons, bind, Option.bind] at h
  cases hfa : f a with
  | none => simp [hfa] at h
  | some b =>
    simp only [hfa, Option.pure_def] at h
    cases hrest : as.mapM f with
    | none => simp [hrest] at h
    | some bs' =>
      simp [hrest] at h
      exact ⟨b, bs', rfl, rfl, h.symm⟩


theorem List.PredDisjoint_comm :
  PredDisjoint P Q → PredDisjoint Q P := fun H x Hq Hp => H x Hp Hq


theorem List.PredDisjoint_Disjoint :
  Forall P as →
  Forall Q bs →
  PredDisjoint P Q →
  Disj as bs := by
  intros H1 H2 Hdis x Hin1 Hin2
  apply Hdis x
  . exact (List.Forall_mem_iff.mp H1) x Hin1
  . exact (List.Forall_mem_iff.mp H2) x Hin2


theorem List.Forall_PredImplies :
  Forall P as → PredImplies P Q → Forall Q as := by
  intros Hp Hpq
  apply List.Forall_mem_iff.mpr
  intros x Hin
  exact Hpq _ (List.Forall_mem_iff.mp Hp x Hin)


theorem List.PredDisjoint_PredImplies_left :
  PredDisjoint R Q → PredImplies P R → PredDisjoint P Q := by
  intros Hdis Himp a Hp Hq
  exact Hdis a (Himp a Hp) Hq


theorem List.PredDisjoint_PredImplies_right :
  PredDisjoint P R → PredImplies Q R → PredDisjoint P Q := by
  intros Hdis Himp a Hp Hq
  exact Hdis a Hp (Himp a Hq)


theorem List.Forall_filter :
  Forall (P ·) (List.filter P l) := by
  apply Forall_mem_iff.mpr
  intros x Hin
  simp only [mem_filter] at Hin
  exact Hin.2


theorem List.Forall_flatMap :
  Forall (fun x => Forall P (f x)) ls ↔ Forall P (List.flatMap f ls) := by
  apply Iff.intro
  . induction ls <;> simp [Forall]
    case cons h t ih =>
    intros Hfa1 Hfa2
    apply List.Forall_append.mpr
    exact ⟨Hfa1, ih Hfa2⟩
  . induction ls <;> simp [Forall]
    case cons h t ih =>
    intros Hfa
    have Hfa := List.Forall_append.mp Hfa
    exact ⟨Hfa.1, ih Hfa.2⟩

/-! ### Nodup / membership length lemmas -/

/-- Two duplicate-free lists with the same membership have equal length. -/
public theorem List.length_eq_of_nodup_of_mem_iff [BEq κ] [LawfulBEq κ]
    {l₁ l₂ : List κ}
    (d₁ : l₁.Nodup) (d₂ : l₂.Nodup) (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) :
    l₁.length = l₂.length := by
  have hperm : List.Perm l₁ l₂ := by
    rw [List.perm_iff_count]
    intro a
    rw [d₁.count, d₂.count]
    simp only [hmem a]
  exact hperm.length_eq

public theorem List.inj_implies_nodup {α} (l : List α)
  (p : ∀(i j : Nat) (p : i < l.length) (q : j < l.length), l[i] = l[j] → i = j)  :
     l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons h l ind =>
    rw [List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨k, hk, hval⟩ := hmem
      have := p 0 (k + 1) (by simp) (by simp [hk]) (by simp [hval])
      omega
    · exact ind (fun i j hi hj heq => by
        have := p (i + 1) (j + 1) (by simp [hi]) (by simp[hj]) (by simpa using heq)
        omega)

/-- An element's measure is bounded by the sum of the mapped measures. -/
public theorem List.sum_size_le (f : α → Nat) {l : List α} {x : α} (x_in : x ∈ l) :
    f x ≤ List.sum (l.map f) := by
  induction l; simp_all; grind

public section
namespace List

/-- A list with two distinct members has at least two elements. -/
theorem two_le_length_of_mem_of_ne {α} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : 2 ≤ l.length := by
  match l, ha, hb with
  | [], ha, _ => simp at ha
  | [c], ha, hb =>
    simp only [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ => simp

/-- Monotonicity of list `⊆` under `++`. -/
theorem append_subset_append {α} {a a' b b' : List α}
    (ha : a ⊆ a') (hb : b ⊆ b') : a ++ b ⊆ a' ++ b' := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append.mpr (Or.inl (ha h))
  · exact List.mem_append.mpr (Or.inr (hb h))


/-- Values in the `snd` projection of a `zip` are members of the second list. -/
theorem mem_map_snd_zip {α β} (l₁ : List α) (l₂ : List β) (v : β)
    (h : v ∈ (l₁.zip l₂).map Prod.snd) : v ∈ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp at h
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons_of_mem _ (ih l₂ h)


/--
A deduplicated list satisfies `Nodup`.
-/
theorem nodup_uniq {α : Type} [DecidableEq α] (l : List α) :
  l.uniq.Nodup := by
  induction l with
  | nil => simp [uniq]
  | cons a as ih =>
    simp only [uniq]
    split
    · exact ih
    · rename_i h; constructor
      · exact fun a' a_1 => Ne.symm (ne_of_mem_of_not_mem a_1 h)
      · exact ih


/--
The upper bound of the length of a deduplicated list is the length of the
original list.
-/
theorem length_dedup_le {α : Type} [DecidableEq α] (l : List α) :
  l.uniq.length ≤ l.length := by
  induction l with
  | nil => simp [uniq]
  | cons a as ih =>
    simp only [uniq, length_cons]
    split
    · exact Nat.le_succ_of_le ih
    · simp only [length_cons, Nat.add_le_add_iff_right]; exact ih


/--
The lower bound of the length of a deduplicated list with an element consed onto
it (i.e., `(a :: l)`) is the length of the deduplicated list `l`.
-/
theorem length_dedup_cons_le {α : Type} [DecidableEq α] (a : α) (l : List α) :
  l.uniq.length ≤ (a :: l).uniq.length := by
  induction l with
  | nil => simp [uniq]
  | cons a as ih =>
    simp only [uniq]
    split
    · exact ih
    · rename_i a' h
      simp_all
      by_cases a' = a
      · simp_all
      · by_cases a' ∈ as.uniq <;> simp_all


theorem mem_dedup_of_mem {α : Type} [DecidableEq α]
  (l : List α) (a : α) : a ∈ l.uniq → a ∈ l := by
  induction l with
  | nil => simp [uniq]
  | cons b bs ih =>
    simp only [uniq, mem_cons]
    split
    · intro h
      exact Or.symm (Or.intro_left (a = b) (ih h))
    · intro h
      cases h with
      | head => exact Or.symm (Or.inr rfl)
      | tail _ h' => exact Or.symm (Or.intro_left (a = b) (ih h'))


theorem mem_of_mem_dedup {α : Type} [DecidableEq α]
  (l : List α) (a : α) : a ∈ l → a ∈ l.uniq := by
  induction l with
  | nil => simp [uniq]
  | cons b bs ih =>
    simp only [mem_cons, uniq]
    intro h; cases h
    · subst a
      by_cases b ∈ bs.uniq <;> simp_all
    · by_cases b ∈ bs.uniq <;> simp_all


/--
An element `a` is in a list `l` iff it is in the deduplicated version
of `l`.
-/
theorem mem_of_dedup {α : Type} [DecidableEq α]
  (l : List α) (a : α) : a ∈ l ↔ a ∈ l.uniq := by
  apply Iff.intro
  exact fun h => mem_of_mem_dedup l a h
  exact fun h => mem_dedup_of_mem l a h


theorem uniqTR.go_eq {α : Type} [DecidableEq α]
    (l acc : List α) :
    uniqTR.go l acc = acc.reverse ++ l.uniq := by
  induction l generalizing acc with
  | nil => simp [uniqTR.go, uniq]
  | cons a as ih =>
    simp only [uniqTR.go, uniq]
    by_cases h : a ∈ as
    · have h' : a ∈ as.uniq := mem_of_mem_dedup as a h
      simp [h, h', ih]
    · have h' : a ∉ as.uniq := by
        intro hc; exact h (mem_dedup_of_mem as a hc)
      simp [h, h', ih]


/--
`List.uniq` is equivalent to `uniqTR` at compile time.
-/
@[csimp] theorem dedup_eq_dedupTR : @List.uniq = @uniqTR := by
  funext α _ l
  simp [uniqTR, uniqTR.go_eq]


theorem length_dedup_cons_of_mem {α : Type} [DecidableEq α] (a : α) (l : List α)
  (h : a ∈ l) : (a :: l).uniq.length = l.uniq.length := by
  simp [uniq]
  have : a ∈ l.uniq := mem_of_mem_dedup l a h
  simp [this]


theorem length_dedup_cons_of_not_mem {α : Type} [DecidableEq α] (a : α) (l : List α)
  (h : a ∉ l) : (a :: l).uniq.length = 1 + l.uniq.length := by
  induction l
  · simp_all [uniq]
  · rename_i head tail ih
    simp_all [uniq]
    obtain ⟨h1, h2⟩ := h
    split
    · have := @mem_dedup_of_mem _ _ tail a
      simp_all
      omega
    · have := @mem_dedup_of_mem _ _ tail a
      simp_all
      omega


theorem mem_append_left_of_mem_dedup {α : Type} [DecidableEq α] (a : α) (l₁ l₂ : List α)
  (h1 : ¬a ∈ l₂.uniq) (h2 : a ∈ (l₁ ++ l₂).uniq) :
  a ∈ l₁ := by
  have := @mem_dedup_of_mem _ _ (l₁ ++ l₂) a (by assumption)
  have := @mem_dedup_of_mem _ _ l₂ a
  simp_all only [mem_append, false_implies]; cases this
  · assumption
  · have := @mem_of_mem_dedup _ _ l₂ a (by assumption)
    contradiction


theorem mem_append_right_of_mem_dedup {α : Type} [DecidableEq α] (a : α) (l₁ l₂ : List α)
  (h1 : ¬a ∈ l₁.uniq) (h2 : a ∈ (l₁ ++ l₂).uniq) :
  a ∈ l₂ := by
  have := @mem_dedup_of_mem _ _ (l₁ ++ l₂) a (by assumption)
  have := @mem_dedup_of_mem _ _ l₁ a
  simp_all only [mem_append, false_implies]; cases this
  · have := @mem_of_mem_dedup _ _ l₁ a (by assumption)
    contradiction
  · assumption


theorem length_dedup_append_le_sum {α : Type} [DecidableEq α] (l₁ l₂ : List α) :
  (l₁ ++ l₂).uniq.length ≤ l₁.uniq.length + l₂.uniq.length := by
  induction l₁ generalizing l₂
  · simp_all
  · rename_i head tail ih
    simp [uniq]
    by_cases h1 : head ∈ tail.uniq
    · have : head ∈ (tail ++ l₂).uniq := by
        have := @mem_dedup_of_mem _ _ tail head h1
        have := @mem_of_mem_dedup _ _ (tail ++ l₂) head
        simp_all
      simp_all
    · simp_all
      by_cases h2 : head ∈ l₂.uniq
      · have : head ∈ (tail ++ l₂).uniq := by
          have := @mem_dedup_of_mem _ _ l₂ head  h2
          have := @mem_of_mem_dedup _ _ (tail ++ l₂) head
          simp_all
        simp_all
        have := ih l₂
        omega
      · have : head ∉ (tail ++ l₂).uniq := by
          have := @mem_dedup_of_mem _ _ (tail ++ l₂) head
          intro h
          simp_all
          have := @mem_of_mem_dedup _ _ tail head
          have := @mem_of_mem_dedup _ _ l₂ head
          simp_all
        simp_all
        have := ih l₂
        omega


theorem removeAll_of_cons {α : Type} [DecidableEq α] (x : α) (xs ys : List α)
  (h : x ∉ ys) :
  ((x :: xs).removeAll ys) = x :: (xs.removeAll ys) := by
  induction xs
  case nil => simp_all [removeAll]
  case cons a as ih =>
    simp_all [removeAll]


theorem length_dedup_of_removeAll {α : Type} [DecidableEq α] (a : α) (l : List α)
  (h : a ∈ l) :
  l.uniq.length = 1 + (l.removeAll [a]).uniq.length := by
  induction l
  case nil => simp_all
  case cons x xs ih =>
    simp only [uniq]
    simp only [mem_cons] at h
    by_cases h : a = x
    case pos =>
      subst a
      split
      · rename_i h_x_xs
        have : x ∈ xs := by exact (mem_of_dedup xs x).mpr h_x_xs
        have ih' := ih this
        simp_all [removeAll]
      · simp only [length_cons, removeAll, elem_eq_contains, contains_eq_mem, mem_cons, not_mem_nil, or_false,
    decide_true, Bool.not_true, Bool.false_eq_true, not_false_eq_true, filter_cons_of_neg]
        have : x ∉ xs := by
          have := @mem_of_dedup _ _ xs x
          simp_all
        have : (filter (fun x_1 => !decide (x_1 = x)) xs) = xs := by
          simp_all only [false_implies, or_false, filter_eq_self, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not]
          intro a ha
          exact ne_of_mem_of_not_mem ha this
        rw [this]
        omega
    case neg =>
      rename_i h_a_x_xs
      simp_all only [false_or, forall_const]
      split
      · rename_i hx
        have := @removeAll_of_cons _ _ x xs [a]
        have h' : ¬x = a := by exact fun a_1 => h (id (Eq.symm a_1))
        simp only [mem_cons, h', not_mem_nil, or_self, not_false_eq_true, forall_const] at this
        rw [this]
        have := @length_dedup_cons_of_mem _ _ x (xs.removeAll [a])
        have : x ∈ xs.removeAll [a] := by
          simp only [removeAll, elem_eq_contains, contains_eq_mem, mem_cons, not_mem_nil, or_false, mem_filter, h',
    decide_false, Bool.not_false, and_true]
          exact (mem_of_dedup xs x).mpr hx
        simp_all
      · rename_i h_x_not_in_xs
        simp_all only [length_cons]
        have := @removeAll_of_cons _ _ x xs [a]
        have h' : ¬x = a := by exact fun a_1 => h (id (Eq.symm a_1))
        simp only [mem_cons, h', not_mem_nil, or_self, not_false_eq_true, forall_const] at this
        rw [this]
        have := @length_dedup_cons_of_not_mem _ _ x (xs.removeAll [a])
        have : ¬ x ∈ xs.removeAll [a] := by
          simp [removeAll]
          have : x ∉ xs := by
            have := @mem_of_dedup _ _ xs x
            simp_all
          simp_all
        simp_all
        omega


theorem length_dedup_append_le_left {α : Type} [DecidableEq α] (l₁ l₂ : List α) :
  l₁.uniq.length ≤ (l₁ ++ l₂).uniq.length := by
  induction l₁ generalizing l₂
  case nil => simp [uniq]
  case cons a as ih =>
    simp only [uniq, cons_append]
    split
    · rename_i h
      have : a ∈ as := by exact (mem_of_dedup as a).mpr h
      have : a ∈ (as ++ l₂).uniq := by
        have : a ∈ as ++ l₂ := by simp_all
        exact (mem_of_dedup (as ++ l₂) a).mp this
      simp_all
    · by_cases ha : a ∈ (as ++ l₂).uniq
      case pos =>
        rename_i h_a_as
        simp_all only [length_cons, ↓reduceIte]
        have h_l2 : ∃ l, l = l₂.removeAll [a] := by simp_all
        obtain ⟨l, hl⟩ := h_l2
        simp_all only [ge_iff_le]
        have h_a_as_l2 : a ∈ as ++ l₂ := by exact (mem_of_dedup (as ++ l₂) a).mpr ha
        have h := @length_dedup_of_removeAll _ _ a (as ++ l₂) h_a_as_l2
        rw [h]
        have : ((as ++ l₂).removeAll [a]) = as ++ l := by
          simp [removeAll]
          have h_not_in_a_as : a ∉ as := by
            have := @mem_of_dedup _ _ as a
            simp_all
          have h_a_as : filter (fun x => !decide (x = a)) as = as := by
            simp_all only [mem_append, false_or, filter_eq_self, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not]
            intro a1 ha1
            exact ne_of_mem_of_not_mem ha1 h_not_in_a_as
          have h_a_l2 : filter (fun x => !decide (x = a)) l₂ = l := by
            rw [hl]
            simp [removeAll]
          simp_all
        rw [this]
        exact Nat.sub_le_iff_le_add'.mp (ih l)
      case neg =>
        simp_all


theorem length_dedup_append_all_in_right {α : Type} [DecidableEq α] (l₁ l₂ : List α)
  (h : l₁.all (fun e => e ∈ l₂)) :
  (l₁ ++ l₂).uniq.length = l₂.uniq.length := by
  induction l₁
  · simp_all
  · rename_i head tail ih
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have ih' := ih h2
    have h1' : head ∈ tail ++ l₂ := List.mem_append_right _ h1
    rw [List.cons_append, length_dedup_cons_of_mem head _ h1', ih']


theorem length_dedup_append_subset_right {α : Type} [DecidableEq α] (l₁ l₂ : List α)
  (h : l₁ ⊆ l₂) :
  (l₁ ++ l₂).uniq.length = l₂.uniq.length := by
  exact @length_dedup_append_all_in_right _ _ l₁ l₂ (by grind)


theorem length_dedup_append_all_in_left {α : Type} [DecidableEq α] (l₁ l₂ : List α)
  (h : l₂.all (fun e => e ∈ l₁)) :
  (l₁ ++ l₂).uniq.length = l₁.uniq.length := by
  induction l₂ generalizing l₁
  case nil => simp_all
  case cons x xs ih =>
    have h1 : (l₁ ++ x :: xs) = (l₁ ++ [x]) ++ xs := by exact append_cons l₁ x xs
    rw [h1]
    have ih' := ih (l₁ ++ [x])
    simp_all
    obtain ⟨hx, h_x_l1⟩ := h
    have h_1 := @length_dedup_of_removeAll _ _ x (l₁ ++ [x]) (by simp_all)
    have h_2 := @length_dedup_of_removeAll _ _ x (l₁) (by simp_all)
    have h_3 : ((l₁ ++ [x]).removeAll [x]) = l₁.removeAll [x] := by
      simp [removeAll]
    simp_all


theorem length_dedup_all_in_eq {α : Type} [DecidableEq α] (l₁ l₂ : List α)
  (h1 : l₁.all (fun e => e ∈ l₂))
  (h2 : l₂.all (fun e => e ∈ l₁)) :
  l₁.uniq.length = l₂.uniq.length := by
  have h_1 := @length_dedup_append_all_in_right _ _ l₁ l₂ h1
  have h_2 := @length_dedup_append_all_in_left _ _ l₁ l₂ h2
  simp_all


theorem length_dedup_subset_eq {α : Type} [DecidableEq α] (l₁ l₂ : List α)
  (h1 : l₁ ⊆ l₂) (h2 : l₂ ⊆ l₁) :
  l₁.uniq.length = l₂.uniq.length := by
  have := @length_dedup_all_in_eq _ _ l₁ l₂
  grind


theorem length_dedup_append_le_right {α : Type} [DecidableEq α] (l₁ l₂ : List α) :
  l₂.uniq.length ≤ (l₁ ++ l₂).uniq.length := by
  have h_left := @length_dedup_append_le_left _ _ l₂ l₁
  have := @length_dedup_all_in_eq _ _ (l₁ ++ l₂) (l₂ ++ l₁)
  simp_all


theorem length_dedup_of_all_in_not_mem_lt {α : Type} [DecidableEq α] (l₁ l₂ : List α) (a : α)
  (h1 : l₁.all (fun e => e ∈ l₂)) (h2 : a ∉ l₁) (h3 : a ∈ l₂) :
  l₁.uniq.length < l₂.uniq.length := by
  induction l₁ generalizing l₂ with
  | nil =>
    simp_all only [all_nil, not_mem_nil, not_false_eq_true, uniq, length_nil]
    have : a ∈ l₂.uniq := by
      have := @mem_of_dedup _ _ l₂ a
      simp_all
    exact length_pos_of_mem this
  | cons head tail ih =>
    simp only [all_cons, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at h1 ih
    simp only [uniq]
    obtain ⟨h1_head_l2, h1⟩ := h1
    split
    · rename_i h_head_tail
      exact @ih l₂ h1 (by simp_all) h3
    · rename_i h_head_not_in_tail
      have h_head_tail := @length_dedup_cons_of_not_mem _ _ head tail
      by_cases h_head_in_tail : head ∈ tail
      case pos =>
        simp_all [@mem_of_dedup _ _ tail head]
      case neg =>
        have h_removeAll := @length_dedup_of_removeAll _ _ head l₂ h1_head_l2
        simp_all
        obtain ⟨h_a_head, h_a_tail⟩ := h2
        have h1' : ∀ (x : α), x ∈ tail → x ∈ l₂.removeAll [head] := by
          intro x hx
          have h_x_not_head : ¬ x = head := by exact ne_of_mem_of_not_mem hx h_head_in_tail
          have h_x_in_l2 := @h1 x hx
          simp_all [removeAll]
        have h_a_l2 : a ∈ l₂.removeAll [head] := by
          simp_all [removeAll]
        have ih' := @ih (l₂.removeAll [head]) h1' h_a_l2
        omega
  done


theorem length_dedup_of_subset_not_mem_lt {α : Type} [DecidableEq α] (l₁ l₂ : List α) (a : α)
  (h1 : l₁ ⊆ l₂) (h2 : a ∉ l₁) (h3 : a ∈ l₂) :
  l₁.uniq.length < l₂.uniq.length := by
  have := @length_dedup_of_all_in_not_mem_lt _ _ l₁ l₂ a
  grind


theorem length_dedup_of_subset_le {α : Type} [DecidableEq α] (l₁ l₂ : List α)
  (h : l₁ ⊆ l₂) : l₁.uniq.length ≤ l₂.uniq.length := by
  induction l₁ with
  | nil => simp_all [uniq]
  | cons head tail ih =>
    have h_tail_l2 : tail ⊆ l₂ := by simp_all
    have ih' := @ih h_tail_l2
    by_cases h_head : head ∈ tail
    case pos =>
      have := @length_dedup_cons_of_mem _ _ head tail h_head
      exact le_of_eq_of_le this (ih h_tail_l2)
    case neg =>
      simp_all
      have := @length_dedup_of_subset_not_mem_lt _ _ tail l₂ head h_tail_l2 h_head h
      have h_head_dedup : head ∉ tail.uniq := by
        have := @mem_of_dedup _ _ tail head
        simp_all
      simp_all [uniq]
      omega


theorem subset_nodup_length {α} {s1 s2: List α} (hn: s1.Nodup) (hsub: s1 ⊆ s2) : s1.length ≤ s2.length := by
  induction s1 generalizing s2 with
  | nil => simp
  | cons x t IH =>
    simp only[List.length]
    have xin: x ∈ s2 := by apply hsub; grind
    rw[List.mem_iff_append] at xin
    rcases xin with ⟨l1, ⟨l2, hs2⟩⟩; subst_vars
    have hsub1: t ⊆ (l1 ++ l2) := by grind
    grind


theorem occurrences_len_eq_dedup {α} [DecidableEq α]:
  ∀ (l : List α), l.uniq.length = l.occurrences.length := by
  intros l
  unfold occurrences
  grind


theorem occurrences_find {α} [DecidableEq α] (l : List α) (x : α)
  (hx : x ∈ l)
  : l.occurrences.find? (fun ⟨k, _⟩ => k == x) = .some (x, l.count x) := by
  simp only [occurrences, find?_map, Option.map_eq_some_iff, Prod.mk.injEq]
  have : x ∈ l.uniq := by induction l <;> grind [uniq]
  generalize l.uniq = ld at *
  induction ld <;> simp [List.find?, Function.comp_apply] <;>
    (first | grind | split <;> grind)


/-- If `P x → Q x` for all `x ∈ L`, then `(L.filter P).length ≤ (L.filter Q).length`. -/
theorem filter_length_le_of_imp {L : List α} {P Q : α → Bool}
    (h_imp : ∀ x ∈ L, P x = true → Q x = true) :
    (L.filter P).length ≤ (L.filter Q).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h_imp y (.tail x hy))
    simp only [List.filter]
    cases hPx : P x <;> cases hQx : Q x
    · exact ih'
    · simp; omega
    · have := h_imp x (.head xs) hPx; simp_all
    · simp; omega


/-- If `P x → Q x` for all `x ∈ L`, and there is a witness `a ∈ L` with `Q a` but `¬P a`,
    then `(L.filter P).length < (L.filter Q).length`. -/
theorem filter_length_lt_of_imp_witness {L : List α} {P Q : α → Bool}
    {a : α}
    (h_imp : ∀ x ∈ L, P x = true → Q x = true)
    (h_in : a ∈ L) (hQa : Q a = true) (hPa : ¬(P a = true)) :
    (L.filter P).length < (L.filter Q).length := by
  induction L with
  | nil => nomatch h_in
  | cons y ys ih =>
    have h_imp_ys : ∀ z ∈ ys, P z = true → Q z = true :=
      fun z hz => h_imp z (.tail y hz)
    simp only [List.filter]
    cases h_in with
    | head =>
      have hPa_false : P a = false := by
        cases h : P a
        · rfl
        · exact absurd h hPa
      simp only [hPa_false, hQa, List.length_cons]
      have := filter_length_le_of_imp h_imp_ys
      omega
    | tail _ h_in_ys =>
      cases hPy : P y <;> cases hQy : Q y
      · exact ih h_imp_ys h_in_ys
      · simp; have := ih h_imp_ys h_in_ys; omega
      · have := h_imp y (.head ys) hPy; simp_all
      · simp; have := ih h_imp_ys h_in_ys; omega


/-- If every element of `xs` is in `ys`, then `xs.removeAll ys = []`. -/
theorem removeAll_eq_nil_of_forall_mem [BEq α] [LawfulBEq α]
    {xs ys : List α} (h : ∀ x, x ∈ xs → x ∈ ys) :
    xs.removeAll ys = [] := by
  simp only [List.removeAll]
  rw [List.filter_eq_nil_iff]
  grind


theorem removeAll_not_mem [BEq α] [LawfulBEq α] {x : α} {xs : List α}
    (h : x ∉ xs) : xs.removeAll [x] = xs := by
  simp only [List.removeAll]
  rw [List.filter_eq_self]
  intro a ha
  simp only [List.elem_cons, List.elem_nil]
  split <;> simp_all


/-- `foldl` over a zipped subtype list equals `foldl` over the zipped projected list. -/
theorem foldl_subtype_zip_val
    {α β γ : Type _} (P : α → Prop)
    (f : γ → α → β → γ)
    (init : γ)
    (l₁ : List { x : α // P x }) (l₂ : List β) :
    List.foldl (fun acc (p : { x // P x } × β) => f acc p.1.val p.snd) init (l₁.zip l₂) =
    List.foldl (fun acc (p : α × β) => f acc p.1 p.2) init ((l₁.map Subtype.val).zip l₂) := by
  induction l₁ generalizing l₂ init with
  | nil => simp
  | cons a rest ih =>
    cases l₂ with
    | nil => simp
    | cons b rest₂ =>
      simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons]
      exact ih (f init a.val b) rest₂


/-- `foldl` over zipped lists is congruent when the function produces equal
results on corresponding elements. -/
theorem foldl_zip_congr
    {α β γ : Type _}
    (f : γ → α → β → γ)
    (l₁ l₁' : List α) (l₂ l₂' : List β)
    (h_len₁ : l₁.length = l₁'.length)
    (h_len₂ : l₂.length = l₂'.length)
    (h_f : ∀ (i : Nat) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) (acc : γ),
        f acc (l₁[i]) (l₂[i]) = f acc (l₁'[i]'(h_len₁ ▸ hi₁)) (l₂'[i]'(h_len₂ ▸ hi₂)))
    (init : γ) :
    List.foldl (fun acc (p : α × β) => f acc p.1 p.2) init (l₁.zip l₂) =
    List.foldl (fun acc (p : α × β) => f acc p.1 p.2) init (l₁'.zip l₂') := by
  induction l₁ generalizing l₁' l₂ l₂' init with
  | nil =>
    have : l₁' = [] := by
      cases l₁' with
      | nil => rfl
      | cons _ _ => simp [List.length] at h_len₁
    subst this; simp
  | cons a₁ rest₁ ih_list =>
    cases l₁' with
    | nil => simp [List.length] at h_len₁
    | cons a₁' rest₁' =>
      cases l₂ with
      | nil =>
        cases l₂' with
        | nil => rfl
        | cons _ _ => simp [List.length] at h_len₂
      | cons a₂ rest₂ =>
        cases l₂' with
        | nil => simp [List.length] at h_len₂
        | cons a₂' rest₂' =>
          simp only [List.zip_cons_cons, List.foldl_cons, List.length_cons] at *
          have h_len₁_rest : rest₁.length = rest₁'.length := Nat.succ.inj h_len₁
          have h_len₂_rest : rest₂.length = rest₂'.length := Nat.succ.inj h_len₂
          have h_head : f init a₁ a₂ = f init a₁' a₂' := by
            have := h_f 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) init
            simp only [getElem_cons_zero] at this
            exact this
          rw [h_head]
          refine ih_list rest₁' rest₂ rest₂' h_len₁_rest h_len₂_rest ?_ (f init a₁' a₂')
          intro i hi₁ hi₂ acc
          have := h_f (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂) acc
          simp only [getElem_cons_succ] at this
          exact this


/-- A list whose image under `f` is duplicate-free is duplicate-free. -/
public theorem nodup_of_nodup_map {α β} (f : α → β) {l : List α}
    (h : (l.map f).Nodup) : l.Nodup := by
  rw [List.Nodup, List.pairwise_map] at h
  exact h.imp (fun hne heq => hne (congrArg f heq))

theorem nodup_map_injOn {α β : Type} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : f a = f b) : a = b := by
  induction l with
  | nil => exact nomatch ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    cases ha with
    | head => cases hb with
      | head => rfl
      | tail _ hb => exact absurd (hab ▸ List.mem_map.mpr ⟨_, hb, rfl⟩) hnd.1
    | tail _ ha => cases hb with
      | head => exact absurd (hab.symm ▸ List.mem_map.mpr ⟨_, ha, rfl⟩) hnd.1
      | tail _ hb => exact ih hnd.2 ha hb


/-- Filtering a list by `p` and its complement preserves total length. -/
theorem filter_compl_length (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (not ∘ p)).length = l.length := by
  induction l with
  | nil => simp
  | cons h t ih => simp [List.filter]; split <;> simp_all <;> omega


/-- `List.partition` preserves total length. -/
theorem partition_length (l : List α) (p : α → Bool) :
    (l.partition p).1.length + (l.partition p).2.length = l.length := by
  simp [partition_eq_filter_filter, filter_compl_length]


/-- `lookup` finds every key of a list of pairs. -/
theorem lookup_isSome_of_mem_map_fst {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)}
    {a : α} (h : a ∈ l.map Prod.fst) : (l.lookup a).isSome = true := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact List.lookup_isSome_iff.mpr ⟨p, hp, beq_self_eq_true _⟩

/-- If a list of pairs has unique keys (Nodup), then membership implies
the key can be looked up to find the corresponding value. -/
theorem lookup_of_mem_nodup
    {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β))
    (h_nodup : (l.map Prod.fst).Nodup)
    (k : α) (v : β)
    (h_mem : (k, v) ∈ l) :
    l.lookup k = some v := by
  induction l with
  | nil => cases h_mem
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    rw [List.mem_cons] at h_mem
    rcases h_mem with h_eq | h_tl
    · simp only [lookup]; injection h_eq with h1 h2; subst h1; subst h2; simp
    · simp only [map_cons, nodup_cons, mem_map, Prod.exists, exists_and_right, exists_eq_right,
    not_exists] at h_nodup
      obtain ⟨h_not_in, h_nodup_tl⟩ := h_nodup
      have h_neq : ¬(k == k') = true := by
        intro h_eq
        rw [beq_iff_eq] at h_eq
        subst h_eq
        exact h_not_in v h_tl
      simp only [lookup, h_neq]
      exact ih h_nodup_tl h_tl

/-- `lookup` in a list whose values are each rewritten by `f`, which may read the key, finds the
    rewrite of what it finds in the original list. -/
theorem lookup_map_snd_map {α β γ : Type} [BEq α] [LawfulBEq α] (f : α → β → γ) (k : α) :
    ∀ l : List (α × β), (l.map fun p => (p.1, f p.1 p.2)).lookup k = (l.lookup k).map (f k)
  | [] => rfl
  | (k', b) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : k = k'
    · subst h
      simp
    · simp [beq_false_of_ne h, lookup_map_snd_map f k l]

/-- In a list whose entries are each rewritten by `G`, keeping their keys, a key `lookup` finds
    is paired with the rewrite of the entry it finds in the original list. -/
theorem lookup_map_snd_eq_some {α β γ : Type} [BEq α] [LawfulBEq α] (G : α × β → γ) (k : α) :
    ∀ (l : List (α × β)) (c : γ), (l.map fun x => (x.1, G x)).lookup k = some c →
      ∃ b, l.lookup k = some b ∧ c = G (k, b)
  | [], c, h => by simp at h
  | (k', b) :: l, c, h => by
    rw [List.map_cons, List.lookup_cons] at h
    rw [List.lookup_cons]
    cases hk : k == k' with
    | true =>
      rw [hk] at h
      obtain rfl := eq_of_beq hk
      exact ⟨b, rfl, (Option.some.inj h).symm⟩
    | false =>
      rw [hk] at h
      exact lookup_map_snd_eq_some G k l c h

/-- A pair is in an association list with rewritten values exactly when the list pairs its key
    with a value that rewrites to it. -/
theorem mem_map_snd_iff {α β γ : Type} {g : β → γ} {l : List (α × β)} {a : α} {c : γ} :
    (a, c) ∈ l.map (fun p => (p.1, g p.2)) ↔ ∃ b, (a, b) ∈ l ∧ c = g b := by
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a', b⟩, hm, rfl, rfl⟩
    exact ⟨b, hm, rfl⟩
  · rintro ⟨b, hm, rfl⟩
    exact ⟨(a, b), hm, rfl, rfl⟩

/-- A key `lookup` finds is paired with the value it returns by an entry of the list. -/
theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α}
    {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- A key of an association list has a first value in it. -/
theorem exists_lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {x : α} {v : β}, (x, v) ∈ l → ∃ w, l.lookup x = some w ∧ (x, w) ∈ l
  | [], _, _, h => absurd h List.not_mem_nil
  | (k, b) :: l, x, v, h => by
    by_cases hk : x = k
    · subst hk
      exact ⟨b, by simp [List.lookup], List.mem_cons_self⟩
    · have hkx : (x == k) = Bool.false := beq_false_of_ne hk
      rcases List.mem_cons.1 h with h | h
      · exact absurd (Prod.mk.inj h).1 hk
      · obtain ⟨w, hw, hm⟩ := exists_lookup_of_mem h
        exact ⟨w, by simp [List.lookup, hkx, hw], List.mem_cons_of_mem _ hm⟩

/-- The `nodupB` worker started from the set `seen` accepts `l` exactly when `l`
has no duplicates and no element of `l` is in `seen`. -/
private theorem nodupB_go_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] (l : List α) (seen : Std.HashSet α) :
    nodupB.go l seen = true ↔ l.Nodup ∧ ∀ x ∈ l, seen.contains x = false := by
  induction l generalizing seen with
  | nil => simp [nodupB.go]
  | cons a as ih =>
    -- An element of `as` is absent from `seen.insert a` iff it differs from `a`
    -- and is absent from `seen`.
    have hins : ∀ y, (seen.insert a).contains y = false ↔ a ≠ y ∧ seen.contains y = false := by
      intro y
      rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    unfold nodupB.go
    split
    · rename_i ha
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ hall
      have hna := hall a List.mem_cons_self
      simp_all
    · rename_i ha
      rw [ih (seen.insert a)]
      constructor
      · rintro ⟨hnd, hnot⟩
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => ((hins a).mp (hnot a hmem)).1 rfl, hnd⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa using ha
        · exact ((hins x).mp (hnot x hx)).2
      · rintro ⟨hnd, hall⟩
        obtain ⟨ha_notin, hnd'⟩ := List.nodup_cons.mp hnd
        refine ⟨hnd', fun y hy => (hins y).mpr ⟨?_, hall y (List.mem_cons_of_mem _ hy)⟩⟩
        rintro rfl
        exact ha_notin hy

/-- `nodupB` decides `List.Nodup`: it accepts a list exactly when the list has no
duplicate elements. -/
theorem nodupB_eq_true_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (l : List α) : l.nodupB = true ↔ l.Nodup := by
  unfold nodupB
  rw [nodupB_go_iff]
  simp

/-- If `nodupB` accepts a list, the list has no duplicate elements. -/
theorem nodup_of_nodupB {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {l : List α} (h : l.nodupB = true) : l.Nodup :=
  (nodupB_eq_true_iff l).mp h

/-- Folding more pairs into a `groupValuesByKey` accumulator keeps every value already
recorded under each key. -/
private theorem groupValuesByKey_fold_mono {K V : Type} [BEq K] [Hashable K] [LawfulBEq K]
    {keep : V → Bool} (l : List (K × V)) (acc : Std.HashMap K (List V)) (y : K) (M : V)
    (hM : M ∈ acc.getD y []) :
    M ∈ (l.foldl (fun acc p =>
      if keep p.2 then acc.insert p.1 (p.2 :: acc.getD p.1 []) else acc)
      acc).getD y [] := by
  induction l generalizing acc with
  | nil => exact hM
  | cons p rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · rw [Std.HashMap.getD_insert]
      split
      · rename_i hpy
        have hpy' : p.1 = y := by simpa using hpy
        subst hpy'
        exact List.mem_cons_of_mem _ hM
      · exact hM
    · exact hM

/-- A pair of `l` whose value passes `keep` has its value recorded under its key
in `groupValuesByKey keep l`. -/
theorem mem_groupValuesByKey {K V : Type} [BEq K] [Hashable K] [LawfulBEq K]
    {keep : V → Bool} {l : List (K × V)} {x : K} {L : V}
    (hm : (x, L) ∈ l) (hk : keep L = true) :
    L ∈ (groupValuesByKey keep l).getD x [] := by
  unfold groupValuesByKey
  generalize ({} : Std.HashMap K (List V)) = acc
  induction l generalizing acc with
  | nil => simp at hm
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with hp | hp
    · subst hp
      apply groupValuesByKey_fold_mono
      simp only [hk, ite_true, Std.HashMap.getD_insert, beq_self_eq_true]
      exact List.mem_cons_self
    · exact ih hp _

/-- Folding pairs into a `groupValuesByKey` accumulator records a value under a key only
if that pair was folded in or the value was already there. -/
private theorem groupValuesByKey_fold_sub {K V : Type} [BEq K] [Hashable K] [LawfulBEq K]
    {keep : V → Bool} (l : List (K × V)) (acc : Std.HashMap K (List V)) (y : K) (M : V)
    (hM : M ∈ (l.foldl (fun acc p =>
      if keep p.2 then acc.insert p.1 (p.2 :: acc.getD p.1 []) else acc)
      acc).getD y []) :
    M ∈ acc.getD y [] ∨ (y, M) ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl hM
  | cons p rest ih =>
    simp only [List.foldl_cons] at hM
    rcases ih _ hM with h | h
    · split at h
      · rw [Std.HashMap.getD_insert] at h
        split at h
        · rename_i hpy
          have hpy' : p.1 = y := by simpa using hpy
          rcases List.mem_cons.mp h with h | h
          · subst h; subst hpy'; exact Or.inr List.mem_cons_self
          · subst hpy'; exact Or.inl h
        · exact Or.inl h
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Every value recorded under key `x` in `groupValuesByKey keep l` comes from a pair
`(x, value)` of `l`. -/
theorem of_mem_groupValuesByKey {K V : Type} [BEq K] [Hashable K] [LawfulBEq K]
    {keep : V → Bool} {l : List (K × V)} {x : K} {L : V}
    (h : L ∈ (groupValuesByKey keep l).getD x []) : (x, L) ∈ l := by
  unfold groupValuesByKey at h
  rcases groupValuesByKey_fold_sub l {} x L h with h | h
  · simp at h
  · exact h

/-- The ordered pairs of a mapped list are the mapped pairs. -/
theorem orderedPairs_map {α β : Type _} (f : α → β) :
    ∀ l : List α, (l.map f).orderedPairs = l.orderedPairs.map fun q => (f q.1, f q.2)
  | [] => rfl
  | a :: rest => by
    simp only [List.map_cons, orderedPairs, List.map_append, List.map_map, orderedPairs_map f rest]
    rfl

/-- Both elements of an ordered pair of a list belong to the list. -/
theorem mem_orderedPairs {α : Type _} :
    ∀ {l : List α} {a b : α}, (a, b) ∈ l.orderedPairs → a ∈ l ∧ b ∈ l
  | [], _, _, h => by simp [orderedPairs] at h
  | x :: rest, a, b, h => by
    simp only [orderedPairs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨c, hc, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hc⟩
    · obtain ⟨ha, hb⟩ := mem_orderedPairs h
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

/-- An indexed element among the first `i` of a list has an index below `i` and is the list's
    element at that index. -/
theorem mem_take_zipIdx {α : Type} {l : List α} {i : Nat} {x : α × Nat}
    (h : x ∈ (l.zipIdx).take i) : x.2 < i ∧ l[x.2]? = some x.1 := by
  refine ⟨?_, List.mem_zipIdx_iff_getElem?.mp (List.mem_of_mem_take h)⟩
  obtain ⟨j, hj, hx⟩ := List.mem_take_iff_getElem.mp h
  rw [List.getElem_zipIdx] at hx
  rw [← hx]
  simp only [Nat.zero_add]
  exact Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)

/-- The element at an index below `i` is among the first `i` elements. -/
theorem mem_take_of_getElem? {α : Type} {l : List α} {i j : Nat} {d : α} (hj : j < i)
    (h : l[j]? = some d) : d ∈ l.take i := by
  apply List.mem_of_getElem? (i := j)
  rw [List.getElem?_take, ite_eq_left hj, h]

/-- **Elements of distinct names come from one element**: when the names of `L.flatMap g` are
    distinct, two elements of the same name are generated by the same element of `L`. -/
theorem nodup_map_flatMap_inj {α β γ : Type _} {g : α → List β} {n : β → γ} :
    ∀ {L : List α}, ((L.flatMap g).map n).Nodup → ∀ {x x' : α} {a b : β}, x ∈ L → x' ∈ L →
      a ∈ g x → b ∈ g x' → n a = n b → x = x'
  | [], _, _, _, _, _, hx, _, _, _, _ => by cases hx
  | y :: L, hnd, x, x', a, b, hx, hx', ha, hb, hab => by
    simp only [List.flatMap_cons, List.map_append, List.nodup_append] at hnd
    rcases List.mem_cons.1 hx with h1 | h1 <;> rcases List.mem_cons.1 hx' with h2 | h2
    · rw [h1, h2]
    · subst h1
      exact absurd hab (hnd.2.2 _ (List.mem_map_of_mem ha) _
        (List.mem_map.2 ⟨b, List.mem_flatMap.2 ⟨x', h2, hb⟩, rfl⟩))
    · subst h2
      exact absurd hab.symm (hnd.2.2 _ (List.mem_map_of_mem hb) _
        (List.mem_map.2 ⟨a, List.mem_flatMap.2 ⟨x, h1, ha⟩, rfl⟩))
    · exact nodup_map_flatMap_inj hnd.2.1 h1 h2 ha hb hab

/-- Related lists relate the pairs of their zip. -/
theorem Rel₂.of_mem_zip {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Rel₂ R as bs → ∀ {x : α × β}, x ∈ as.zip bs → R x.1 x.2
  | [], [], .nil, _, h => by cases h
  | _ :: _, _ :: _, .cons hab t, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact hab
    · exact Rel₂.of_mem_zip t h

/-- The image of the `i`-th element starts the flat map right after the images of the first `i`
    elements. -/
theorem flatMap_index {α β : Type} (L : List α) (U : α → List β) {i : Nat} {a : α} {b : β}
    (ha : L[i]? = some a) (hb : (U a).head? = some b) :
    (L.flatMap U)[((L.take i).flatMap U).length]? = some b ∧
      (L.flatMap U).take ((L.take i).flatMap U).length = (L.take i).flatMap U := by
  have hsplit : L = L.take i ++ a :: L.drop (i + 1) := by
    have h1 := List.take_append_drop i L
    have h2 : L.drop i = a :: L.drop (i + 1) := by
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp ha
      rw [List.drop_eq_getElem_cons hlt, heq]
    rw [← h2]; exact h1.symm
  have hL : L.flatMap U = (L.take i).flatMap U ++ (U a ++ (L.drop (i + 1)).flatMap U) := by
    conv => lhs; rw [hsplit]
    simp [List.flatMap_append]
  rw [hL]
  refine ⟨?_, by simp⟩
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  obtain ⟨c, cs, hc⟩ : ∃ c cs, U a = c :: cs := by
    cases h : U a with
    | nil => rw [h] at hb; cases hb
    | cons c cs => exact ⟨c, cs, rfl⟩
  rw [hc] at hb ⊢
  simp only [List.head?_cons, Option.some.injEq] at hb
  simp [hb]

/-- Lists related position by position with the same keys find related values. -/
theorem lookup_rel₂ {A B : Type} {S : String → A → B → Prop} {L : List (String × A)}
    {L' : List (String × B)} (h : List.Rel₂ (fun x y => y.1 = x.1 ∧
        S x.1 x.2 y.2) L L') {l : String}
    {a : A} (hl : L.lookup l = some a) : ∃ b, L'.lookup l = some b ∧ S l a b := by
  induction h with
  | nil => cases hl
  | @cons x y L L' hxy _ ih =>
    obtain ⟨hk, hs⟩ := hxy
    obtain ⟨k, v⟩ := x
    obtain ⟨k', w⟩ := y
    dsimp only at hk hs
    simp only [List.lookup_cons, hk] at hl ⊢
    by_cases hlk : l = k
    · subst hlk
      simp only [beq_self_eq_true] at hl ⊢
      cases hl
      exact ⟨w, rfl, hs⟩
    · have : (l == k) = Bool.false := by simpa using hlk
      simp only [this] at hl ⊢
      exact ih hl

/-- Lists related position by position with the same keys have the same keys. -/
theorem rel₂_keys {A B : Type} {R : String × A → String × B → Prop} {L : List (String × A)}
    {L' : List (String × B)} (h : List.Rel₂ R L L') (hR : ∀ x y, R x y → y.1 = x.1) :
    L'.map Prod.fst = L.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [hR _ _ hxy, ih]

/-- A key every entry of which has the value `v` is looked up to `v`. -/
theorem lookup_of_all {B : Type} {L : List (String × B)} {k : String} {v : B}
    (hall : ∀ y ∈ L, y.1 = k → y.2 = v) (hex : ∃ y ∈ L, y.1 = k) : L.lookup k = some v := by
  induction L with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons y L ih =>
    obtain ⟨k', w⟩ := y
    simp only [List.lookup_cons]
    by_cases hk : k = k'
    · subst hk
      simp only [beq_self_eq_true]
      exact congrArg some (hall (k, w) List.mem_cons_self rfl)
    · have : (k == k') = Bool.false := by simpa using hk
      simp only [this]
      refine ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) ?_
      obtain ⟨y, hy, hyk⟩ := hex
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hyk.symm hk
      · exact ⟨y, hy, hyk⟩

/-- In a list ordered by a reflexive relation, every element is below the last. -/
theorem pairwise_le_getLast {α : Type _} {R : α → α → Prop} (hR : ∀ a, R a a) :
    ∀ {l : List α} {z : α}, l.Pairwise R → l.getLast? = some z → ∀ a ∈ l, R a z
  | [], _, _, h, _, _ => by cases h
  | [b], z, _, h, a, ha => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    rw [List.mem_singleton.1 ha, ← h]; exact hR _
  | b :: b' :: l, z, hp, h, a, ha => by
    rw [List.getLast?_cons_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (List.pairwise_cons.1 hp).1 z (List.mem_of_getLast? h)
    · exact pairwise_le_getLast hR (List.pairwise_cons.1 hp).2 h a ha

/-- In a list ordered by a reflexive relation, the head is below every element. -/
theorem pairwise_head_le {α : Type _} {R : α → α → Prop} (hR : ∀ a, R a a) {l : List α} {z : α}
    (hp : l.Pairwise R) (h : l.head? = some z) : ∀ a ∈ l, R z a := by
  rcases l with _ | ⟨b, l⟩
  · cases h
  · simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hR _
    · exact (List.pairwise_cons.1 hp).1 a ha

/-- Two lists, each a part without `c`, then `c`, then anything, have equal parts. -/
theorem eq_of_append_cons_eq_of_not_mem {α : Type _} {c : α} :
    ∀ {l₁ l₂ r₁ r₂ : List α}, c ∉ l₁ → c ∉ l₂ → l₁ ++ c :: r₁ = l₂ ++ c :: r₂ → l₁ = l₂
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h₂, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact absurd List.mem_cons_self h₂
  | _ :: _, [], _, _, h₁, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact absurd List.mem_cons_self h₁
  | _ :: _, _ :: _, _, _, h₁, h₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_append_cons_eq_of_not_mem (fun hm => h₁ (List.mem_cons_of_mem _ hm))
      (fun hm => h₂ (List.mem_cons_of_mem _ hm)) h]

/-- Two items of a list with a duplicate-free `filterMap` that `f` maps to one value are
    equal. -/
theorem eq_of_mem_of_filterMap_eq_some {α β : Type _} {f : α → Option β} :
    ∀ {l : List α} {a a' : α} {x : β}, (l.filterMap f).Nodup → a ∈ l → a' ∈ l →
      f a = some x → f a' = some x → a = a'
  | [], _, _, _, _, ha, _, _, _ => nomatch ha
  | b :: l, a, a', x, hnd, ha, ha', hx, hx' => by
    cases hb : f b with
    | none =>
      rw [List.filterMap_cons_none hb] at hnd
      have hne : ∀ {c}, c = b → f c = some x → False := fun hc hcx => by
        rw [hc, hb] at hcx; cases hcx
      rcases List.mem_cons.1 ha with ha | ha
      · exact (hne ha hx).elim
      rcases List.mem_cons.1 ha' with ha' | ha'
      · exact (hne ha' hx').elim
      exact eq_of_mem_of_filterMap_eq_some hnd ha ha' hx hx'
    | some y =>
      rw [List.filterMap_cons_some hb] at hnd
      obtain ⟨hy, hnd⟩ := List.nodup_cons.1 hnd
      have hxy : ∀ {c}, c = b → f c = some x → x = y := fun hc hcx => by
        rw [hc, hb] at hcx; exact (Option.some.inj hcx).symm
      have hnot : ∀ {c}, c ∈ l → f c = some x → x = y → False := fun hc hcx h => by
        apply hy; rw [← h]; exact List.mem_filterMap.2 ⟨_, hc, hcx⟩
      rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 ha' with ha' | ha'
      · rw [ha, ha']
      · exact (hnot ha' hx' (hxy ha hx)).elim
      · exact (hnot ha hx (hxy ha' hx')).elim
      · exact eq_of_mem_of_filterMap_eq_some hnd ha ha' hx hx'

end List

theorem List.Rel₂.head {R : α → β → Prop} (h : Rel₂ R (a :: as) (b :: bs)) : R a b := by
  cases h; assumption


theorem List.Rel₂.tail {R : α → β → Prop} (h : Rel₂ R (a :: as) (b :: bs)) : Rel₂ R as bs := by
  cases h; assumption


theorem List.Rel₂.length_eq {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Rel₂ R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]


theorem List.Rel₂.get? {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Rel₂ R as bs) (i : Nat) (ha : as[i]? = some a) (hb : bs[i]? = some b)
    : R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons h_head _ ih =>
    cases i with
    | zero => simp only [length_cons, Nat.zero_lt_succ, getElem?_pos, getElem_cons_zero, Option.some.injEq] at ha hb; cases ha; cases hb; exact h_head
    | succ n => simp only [getElem?_cons_succ] at ha hb; exact ih n ha hb


/-- If `Rel₂ R l1 l2` and `l1[i]? = some a`, then there exists `b` with
`l2[i]? = some b` and `R a b`. -/
theorem List.Rel₂.getElem?_some {R : α → β → Prop}
    {l1 : List α} {l2 : List β}
    (h : List.Rel₂ R l1 l2) {i : Nat} {a : α}
    (ha : l1[i]? = some a)
    : ∃ b, l2[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hr _ ih =>
    cases i with
    | zero => simp only [length_cons, Nat.zero_lt_succ, getElem?_pos, getElem_cons_zero, Option.some.injEq] at ha; subst ha; exact ⟨_, rfl, hr⟩
    | succ n => simp only [List.getElem?_cons_succ] at ha ⊢; exact ih ha

/-- Two lists of equal length whose entries are related at every position are related
position by position. -/
theorem List.Rel₂.of_getElem? {R : α → β → Prop} {as : List α} {bs : List β}
    (hlen : as.length = bs.length)
    (h : ∀ (k : Nat) (a : α) (b : β), as[k]? = some a → bs[k]? = some b → R a b) :
    List.Rel₂ R as bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact .nil
    | cons => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons a as ih =>
    cases bs with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons b bs =>
      have hlen' : as.length = bs.length := by
        simp only [List.length_cons] at hlen
        omega
      have htail : ∀ (k : Nat) (a' : α) (b' : β),
          as[k]? = some a' → bs[k]? = some b' → R a' b' :=
        fun k a' b' ha hb => h (k + 1) a' b' ha hb
      exact .cons (h 0 a b rfl rfl) (ih hlen' htail)

/-- Lists related position by position, concatenated, are related position by position. -/
theorem List.Rel₂.append {R : α → β → Prop} {l₁ l₂ : List α} {l₁' l₂' : List β} :
    Rel₂ R l₁ l₁' → Rel₂ R l₂ l₂' → Rel₂ R (l₁ ++ l₂) (l₁' ++ l₂')
  | .nil, h => h
  | .cons hab h1, h2 => .cons hab (h1.append h2)

/-- A list related to an appended list splits as it does. -/
theorem List.Rel₂.append_inv {R : α → β → Prop} {a b : List α} {c' : List β}
    (h : Rel₂ R (a ++ b) c') : ∃ a' b', c' = a' ++ b' ∧ Rel₂ R a a' ∧ Rel₂ R b b' := by
  induction a generalizing c' with
  | nil => exact ⟨[], c', rfl, .nil, h⟩
  | cons x a ih =>
    cases h with
    | cons hx hr =>
      obtain ⟨a', b', rfl, ha, hb⟩ := ih hr
      exact ⟨_ :: a', b', rfl, .cons hx ha, hb⟩

/-- A list related to a flattened list of lists splits as it does, into lists related to the
    lists. -/
theorem List.Rel₂.flatten_inv {R : α → β → Prop} :
    ∀ {as : List (List α)} {c' : List β}, Rel₂ R as.flatten c' →
      ∃ cs, Rel₂ (Rel₂ R) as cs ∧ c' = cs.flatten
  | [], _, h => by cases h; exact ⟨[], .nil, rfl⟩
  | a :: as, c', h => by
    rw [List.flatten_cons] at h
    obtain ⟨a', b', rfl, h₁, h₂⟩ := List.Rel₂.append_inv h
    obtain ⟨cs, hr, rfl⟩ := List.Rel₂.flatten_inv h₂
    exact ⟨a' :: cs, .cons h₁ hr, rfl⟩

/-- Prefixes of related lists are related. -/
theorem List.Rel₂.take {R : α → β → Prop} {a : List α} {b : List β} (h : Rel₂ R a b) (n : Nat) :
    Rel₂ R (a.take n) (b.take n) := by
  induction h generalizing n with
  | nil => simpa using List.Rel₂.nil
  | cons h _ ih =>
    cases n with
    | zero => simpa using List.Rel₂.nil
    | succ n => simpa using List.Rel₂.cons h (ih n)

/-- A prefix of the first of two related lists is related to the prefix of the second of the
    same length. -/
theorem List.Rel₂.prefix {R : α → β → Prop} {a pre : List α} {b : List β} (h : Rel₂ R a b)
    (hp : pre <+: a) : ∃ pre', pre' <+: b ∧ Rel₂ R pre pre' := by
  obtain ⟨t, rfl⟩ := hp
  exact ⟨b.take pre.length, List.take_prefix _ _,
    by simpa using List.Rel₂.take h pre.length⟩

/-- A prefix of the second of two related lists is related to the prefix of the first of the
    same length. -/
theorem List.Rel₂.prefix_right {R : α → β → Prop} {a : List α} {b pre' : List β}
    (h : Rel₂ R a b) (hp : pre' <+: b) : ∃ pre, pre <+: a ∧ Rel₂ R pre pre' := by
  obtain ⟨t, rfl⟩ := hp
  exact ⟨a.take pre'.length, List.take_prefix _ _, by simpa using List.Rel₂.take h pre'.length⟩

/-- A prefix of `a ++ b` is a prefix of `a`, or `a` followed by a prefix of `b`. -/
theorem List.prefix_append_cases {pre a b : List α} (h : pre <+: a ++ b) :
    pre <+: a ∨ ∃ t, pre = a ++ t ∧ t <+: b := by
  obtain ⟨u, hu⟩ := h
  rcases List.append_eq_append_iff.mp hu with ⟨a', rfl, -⟩ | ⟨c', rfl, hb⟩
  · exact .inl ⟨a', rfl⟩
  · exact .inr ⟨c', rfl, u, hb.symm⟩

/-- A relation between lists, read from the other side. -/
theorem List.Rel₂.flip {R : α → β → Prop} {a : List α} {b : List β} (h : Rel₂ R a b) :
    Rel₂ (fun x y => R y x) b a := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

/-- Two relations that each hold between corresponding elements of two lists hold together. -/
theorem List.Rel₂.and {R S : α → β → Prop} {l : List α} {l' : List β}
    (hR : Rel₂ R l l') (hS : Rel₂ S l l') : Rel₂ (fun a b => R a b ∧ S a b) l l' := by
  induction hR with
  | nil => exact .nil
  | cons hab _ ih =>
    cases hS with
    | cons hab' hS' => exact .cons ⟨hab, hab'⟩ (ih hS')

/-- A list related position by position to a nonempty list is nonempty. -/
theorem List.Rel₂.ne_nil {R : α → β → Prop} {l : List α} {l' : List β} (h : Rel₂ R l l')
    (hl : l ≠ []) : l' ≠ [] := by
  cases h with
  | nil => exact absurd rfl hl
  | cons => exact List.cons_ne_nil _ _

/-- A list related position by position to `l ++ [a]` is some `m ++ [b]`, with `m` related
to `l` and `b` to `a`. -/
theorem List.Rel₂.append_singleton {R : α → β → Prop} : ∀ {l : List α} {a : α} {l' : List β},
    Rel₂ R (l ++ [a]) l' → ∃ m b, l' = m ++ [b] ∧ Rel₂ R l m ∧ R a b
  | [], _, _, .cons hab .nil => ⟨[], _, rfl, .nil, hab⟩
  | _ :: _, _, _, .cons hab h => by
    obtain ⟨m, b, rfl, hm, hb⟩ := List.Rel₂.append_singleton h
    exact ⟨_ :: m, b, rfl, .cons hab hm, hb⟩

/-- Lists related position by position by `R` are related by any relation that `R` implies. -/
theorem List.Rel₂.imp {R S : α → β → Prop} (H : ∀ a b, R a b → S a b) {l : List α}
    {l' : List β} : Rel₂ R l l' → Rel₂ S l l'
  | .nil => .nil
  | .cons hab h => .cons (H _ _ hab) (h.imp H)

/-- `List.Rel₂` is monotone in its relation on the members of its first list. -/
theorem List.Rel₂.imp_mem {α β} {R S : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, (∀ a ∈ l, ∀ b, R a b → S a b) → List.Rel₂ R l l' →
      List.Rel₂ S l l'
  | _, _, _, .nil => .nil
  | _, _, h, .cons hab hrest =>
    .cons (h _ (List.mem_cons_self ..) _ hab)
      (List.Rel₂.imp_mem (fun a ha => h a (List.mem_cons_of_mem _ ha)) hrest)

/-- `List.Rel₂` of a mapped first list relates the original list by the composed relation. -/
theorem List.Rel₂.of_map {α β γ} {R : β → γ → Prop} {f : α → β} :
    ∀ {l : List α} {l' : List γ}, List.Rel₂ R (l.map f) l' → List.Rel₂ (fun a b => R (f a) b) l l'
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hr => .cons h (List.Rel₂.of_map hr)

/-- Unzipping `(as.zip bs).zip cs` gives back `as.zip bs` when `cs` is at least as long as
    `as`. -/
theorem List.zip_zip_unzip_fst {α β γ : Type _} :
    ∀ (as : List α) (bs : List β) (cs : List γ), as.length ≤ cs.length →
      ((as.zip bs).zip cs).unzip.1 = as.zip bs
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => by simp
  | _ :: _, _ :: _, [], h => by simp at h
  | a :: as, b :: bs, c :: cs, h => by
    simp only [List.zip_cons_cons, List.unzip_cons, List.cons.injEq, true_and]
    exact zip_zip_unzip_fst as bs cs (by simpa using h)

/-- Pairing each `c` of `(os.zip tys).zip lhs` with the `tys` member it is zipped with gives
    `lhs.zip tys`, when `os` and `lhs` have the same length. -/
theorem List.zip_zip_swap {α β γ : Type _} :
    ∀ (os : List α) (tys : List β) (lhs : List γ), os.length = lhs.length →
      ((os.zip tys).zip lhs).map (fun x => (x.2, x.1.2)) = lhs.zip tys
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h
  | _ :: _, [], _ :: _, _ => by simp
  | o :: os, t :: tys, l :: lhs, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact zip_zip_swap os tys lhs (by simpa using h)

/-- The first components of `(as.zip bs).zip cs` form a sublist of `as`. -/
theorem List.map_fst_fst_sublist {α β γ : Type _} :
    ∀ (as : List α) (bs : List β) (cs : List γ),
      (((as.zip bs).zip cs).map (·.1.1)).Sublist as
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | a :: as, b :: bs, c :: cs => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact (map_fst_fst_sublist as bs cs).cons_cons a

/-- The first components of `(as.zip bs).zip cs` are `as` when `bs` and `cs` are at least as
    long as `as`. -/
theorem List.map_fst_fst_eq {α β γ : Type _} :
    ∀ (as : List α) (bs : List β) (cs : List γ), as.length ≤ bs.length →
      as.length ≤ cs.length → (((as.zip bs).zip cs).map (·.1.1)) = as
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, c :: cs, h₁, h₂ => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact map_fst_fst_eq as bs cs (by simpa using h₁) (by simpa using h₂)

/-- `List.mapM` in a state monad returns a list as long as its input. -/
theorem List.mapM_stateM_length {σ α β : Type} (f : α → StateM σ β) :
    ∀ (xs : List α) (s : σ), (xs.mapM f s).1.length = xs.length
  | [], _ => rfl
  | x :: xs, s => by
    simp only [List.mapM_cons, bind, StateT.bind, pure, StateT.pure, List.length_cons]
    exact congrArg (· + 1) (mapM_stateM_length f xs _)


/-- A pointwise relation that relates each element to at most one element relates a list to at
    most one list. -/
theorem List.Rel₂.unique {α β : Type _} {R : α → β → Prop} {l : List α} {l1 l2 : List β}
    (hR : ∀ a b c, R a b → R a c → b = c) (h1 : List.Rel₂ R l l1) (h2 : List.Rel₂ R l l2) :
    l1 = l2 := by
  induction h1 generalizing l2 with
  | nil => cases h2; rfl
  | cons hhd _ ih =>
    cases h2 with
    | cons hhd' htl' => rw [hR _ _ _ hhd hhd', ih htl']

/-- A pointwise relation that implies equality relates only equal lists. -/
theorem List.Rel₂.eq {α : Type _} {R : α → α → Prop} {l1 l2 : List α}
    (hR : ∀ a b, R a b → a = b) (h : List.Rel₂ R l1 l2) : l1 = l2 := by
  induction h with
  | nil => rfl
  | cons hhd _ ih => rw [hR _ _ hhd, ih]

/-- A reflexive relation relates every list to itself pointwise. -/
theorem List.Rel₂.refl {α : Type _} {R : α → α → Prop} (hR : ∀ a, R a a) :
    ∀ l : List α, List.Rel₂ R l l
  | [] => .nil
  | a :: l => .cons (hR a) (List.Rel₂.refl hR l)

/-- A list is related pointwise to its image under `f` when each member is related to its
    image. -/
theorem List.Rel₂.self_map {α β : Type _} {R : α → β → Prop} (f : α → β) :
    ∀ l : List α, (∀ a ∈ l, R a (f a)) → List.Rel₂ R l (l.map f)
  | [], _ => .nil
  | a :: l, h => .cons (h a List.mem_cons_self)
      (List.Rel₂.self_map f l fun b hb => h b (List.mem_cons_of_mem a hb))

/-- A list each of whose members is related to something is related to some list. -/
theorem List.exists_rel₂_of_forall_mem {α β : Type _} {R : α → β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, R a b) → ∃ l', List.Rel₂ R l l'
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_rel₂_of_forall_mem l fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: l', .cons hb hl'⟩

/-- Members related positionally to a list satisfy a property of the pairs. -/
theorem List.Rel₂.forall_mem {α β : Type _} {R : α → β → Prop} {Q : α → Prop}
    (H : ∀ a b, R a b → Q a) : ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → ∀ a ∈ l, Q a
  | _, _, .nil => fun _ h => nomatch h
  | _, _, .cons h hs => fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ H _ _ h)
      (forall_mem H hs a)

/-- A member of the second of two positionally related lists is related to a member of the
    first. -/
theorem List.Rel₂.mem_right {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → ∀ {b : β}, b ∈ l' → ∃ a ∈ l, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons h hs, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨a, ha, hab⟩ := mem_right hs hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

/-- A `filterMap` whose function keeps every member of the list is, position by position, the
    function applied to the member at that position. -/
theorem List.filterMap_getElem?_of_isSome {α β : Type _} (g : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (g a).isSome) → ∀ (i : Nat), (l.filterMap g)[i]? = l[i]?.bind g
  | [], _, _ => rfl
  | a :: l, h, i => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
    rw [List.filterMap_cons, hb]
    cases i with
    | zero => simp [hb]
    | succ i =>
      simpa using filterMap_getElem?_of_isSome g l (fun a ha => h a (List.mem_cons_of_mem _ ha)) i

/-- A `filterMap` keeping every member keeps the length. -/
theorem List.length_filterMap_of_isSome {α β : Type _} (g : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (g a).isSome) → (l.filterMap g).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
    rw [List.filterMap_cons, hb]
    simp [length_filterMap_of_isSome g l fun a ha => h a (List.mem_cons_of_mem _ ha)]

/-- The position `idxOf?` finds in a list of distinct members is the position of the member. -/
theorem List.idxOf?_of_nodup {α : Type _} [DecidableEq α] {l : List α} (hnd : l.Nodup) {k k' : Nat}
    {z : α} (hz : l[k]? = some z) (h : l.idxOf? z = some k') : k' = k := by
  obtain ⟨hk', hzk', -⟩ := List.idxOf?_eq_some_iff.1 h
  obtain ⟨hk, hzk⟩ := List.getElem?_eq_some_iff.1 hz
  have h1 := hnd.idxOf_getElem k' hk'
  have h2 := hnd.idxOf_getElem k hk
  rw [hzk'] at h1
  rw [hzk] at h2
  exact h1.symm.trans h2

/-- Members of the two parts of a list without duplicates differ. -/
theorem List.false_of_nodup_append_mem {α : Type _} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) {x : α}
    (h₁ : x ∈ l₁) (h₂ : x ∈ l₂) : False := by
  rw [List.nodup_append] at h
  exact h.2.2 x h₁ x h₂ rfl

/-- Pointwise related lists are related at each index. -/
theorem List.Rel₂.getElem {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → ∀ (i : Nat) (h : i < l.length)
      (h' : i < l'.length), R l[i] l'[i]
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ hr, i + 1, h, h' => hr.getElem i (by simpa using h) (by simpa using h')

/-- Dropping a prefix keeps lists pointwise related. -/
theorem List.Rel₂.drop {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → ∀ n, List.Rel₂ R (l.drop n) (l'.drop n)
  | _, _, .nil, _ => by simpa using List.Rel₂.nil
  | _, _, h@(.cons _ _), 0 => h
  | _, _, .cons _ hr, n + 1 => hr.drop n

/-- Replacing related members keeps lists pointwise related. -/
theorem List.Rel₂.set {α β : Type _} {R : α → β → Prop} {x : α} {y : β} (hxy : R x y) :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → ∀ n, List.Rel₂ R (l.set n x) (l'.set n y)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ hr, 0 => .cons hxy hr
  | _, _, .cons hab hr, n + 1 => .cons hab (hr.set hxy n)

/-- `l'` is `l` with each member related by `R`, and extra members satisfying `X` inserted
    anywhere. -/
inductive List.RelExtra {α β : Type _} (R : α → β → Prop) (X : β → Prop) :
    List α → List β → Prop where
  | nil : List.RelExtra R X [] []
  | cons {a b l l'} : R a b → List.RelExtra R X l l' → List.RelExtra R X (a :: l) (b :: l')
  | extra {b l l'} : X b → List.RelExtra R X l l' → List.RelExtra R X l (b :: l')

/-- Pointwise related lists are related with no extras. -/
theorem List.Rel₂.relExtra {α β : Type _} {R : α → β → Prop} {X : β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → List.RelExtra R X l l'
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons h t.relExtra

/-- Extras in front keep lists related. -/
theorem List.RelExtra.extras {α β : Type _} {R : α → β → Prop} {X : β → Prop}
    {l : List α} {l' : List β} (h : List.RelExtra R X l l') :
    ∀ (e : List β), (∀ b ∈ e, X b) → List.RelExtra R X l (e ++ l')
  | [], _ => h
  | b :: e, he => .extra (he b List.mem_cons_self)
      (h.extras e fun b' hb' => he b' (List.mem_cons_of_mem _ hb'))

/-- Related lists concatenate. -/
theorem List.RelExtra.append {α β : Type _} {R : α → β → Prop} {X : β → Prop}
    {l₂ : List α} {l₂' : List β} (h₂ : List.RelExtra R X l₂ l₂') :
    ∀ {l₁ : List α} {l₁' : List β}, List.RelExtra R X l₁ l₁' →
      List.RelExtra R X (l₁ ++ l₂) (l₁' ++ l₂')
  | _, _, .nil => h₂
  | _, _, .cons h t => .cons h (h₂.append t)
  | _, _, .extra h t => .extra h (h₂.append t)

/-- **The first match of a key is related**, when the relation keeps keys and no extra member
    has that key. -/
theorem List.RelExtra.find?_key {α β κ : Type _} [BEq κ] {R : α → β → Prop} {X : β → Prop}
    {ka : α → κ} {kb : β → κ} (hk : ∀ a b, R a b → kb b = ka a) {k : κ}
    (hx : ∀ b, X b → (kb b == k) = false) :
    ∀ {l l'}, List.RelExtra R X l l' →
      Option.Rel R (l.find? (ka · == k)) (l'.find? (kb · == k))
  | _, _, .nil => .none
  | _, _, .cons (a := a) (b := b) hab t => by
    simp only [List.find?_cons, hk a b hab]
    cases (ka a == k)
    · exact t.find?_key hk hx
    · exact .some hab
  | _, _, .extra (b := b) hb t => by
    simp only [List.find?_cons, hx b hb]
    exact t.find?_key hk hx

/-- **The first match of a key no related member has is an extra member.** -/
theorem List.RelExtra.find?_extra {α β κ : Type _} [BEq κ] {R : α → β → Prop} {X : β → Prop}
    {ka : α → κ} {kb : β → κ} (hk : ∀ a b, R a b → kb b = ka a) {k : κ} :
    ∀ {l l'}, List.RelExtra R X l l' → (∀ a ∈ l, (ka a == k) = false) →
      ∀ b, l'.find? (kb · == k) = some b → X b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons (a := a) (b := b) hab t, hl, b', h => by
    simp only [List.find?_cons, hk a b hab, hl a List.mem_cons_self] at h
    exact t.find?_extra hk (fun a' ha' => hl a' (List.mem_cons_of_mem _ ha')) b' h
  | _, _, .extra (b := b) hb t, hl, b', h => by
    simp only [List.find?_cons] at h
    split at h
    · cases h; exact hb
    · exact t.find?_extra hk hl b' h

/-- **The first element of a key that meets `P`, found among related elements with extras,
    is found unchanged in the left list**, when related elements meeting `P` are equal and no
    extra meets `P`. -/
theorem List.RelExtra.find?_same {α κ : Type _} [BEq κ] [LawfulBEq κ] {R : α → α → Prop}
    {X : α → Prop} {ka : α → κ} (hk : ∀ a b, R a b → ka b = ka a) {k : κ} {P : α → Prop}
    (hR : ∀ a b, R a b → P b → b = a) (hX : ∀ b, X b → ¬ P b) :
    ∀ {l l'}, List.RelExtra R X l l' → ∀ g, l'.find? (ka · == k) = some g → P g →
      l.find? (ka · == k) = some g
  | _, _, .nil, _, h, _ => by simp at h
  | _, _, .cons (a := a) (b := b) hab t, g, h, hg => by
    simp only [List.find?_cons, hk a b hab] at h ⊢
    split at h
    · rename_i hc
      cases h
      obtain rfl := hR a _ hab hg
      simp
    · exact t.find?_same hk hR hX g h hg
  | _, _, .extra (b := b) hb t, g, h, hg => by
    simp only [List.find?_cons] at h
    split at h
    · cases h; exact absurd hg (hX _ hb)
    · exact t.find?_same hk hR hX g h hg

/-- `RelExtra` under a weaker relation. -/
theorem List.RelExtra.imp {α β : Type _} {R R' : α → β → Prop} {X : β → Prop}
    (hR : ∀ a b, R a b → R' a b) :
    ∀ {l l'}, List.RelExtra R X l l' → List.RelExtra R' X l l'
  | _, _, .nil => .nil
  | _, _, .cons hab t => .cons (hR _ _ hab) (t.imp hR)
  | _, _, .extra hb t => .extra hb (t.imp hR)

/-- An element of the right of `RelExtra` is an extra or related to one on the left. -/
theorem List.RelExtra.mem_right {α β : Type _} {R : α → β → Prop} {X : β → Prop} :
    ∀ {l l'}, List.RelExtra R X l l' → ∀ {b}, b ∈ l' → X b ∨ ∃ a ∈ l, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab t, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr ⟨_, List.mem_cons_self, hab⟩
    · rcases t.mem_right h with hx | ⟨a, ha, hr⟩
      · exact .inl hx
      · exact .inr ⟨a, .tail _ ha, hr⟩
  | _, _, .extra hb t, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl hb
    · exact t.mem_right h

/-- `RelExtra` with a weaker predicate on the extras. -/
theorem List.RelExtra.impX {α β : Type _} {R : α → β → Prop} {X X' : β → Prop}
    (hX : ∀ b, X b → X' b) :
    ∀ {l l'}, List.RelExtra R X l l' → List.RelExtra R X' l l'
  | _, _, .nil => .nil
  | _, _, .cons hab t => .cons hab (t.impX hX)
  | _, _, .extra hb t => .extra (hX _ hb) (t.impX hX)

/-- **The first element of a key among related elements with extras** is an extra, or related
    to the first of that key on the left. -/
theorem List.RelExtra.find?_cases {α β κ : Type _} [BEq κ] {R : α → β → Prop} {X : β → Prop}
    {ka : α → κ} {kb : β → κ} (hk : ∀ a b, R a b → kb b = ka a) {k : κ} :
    ∀ {l l'}, List.RelExtra R X l l' → ∀ g, l'.find? (kb · == k) = some g →
      X g ∨ ∃ a, l.find? (ka · == k) = some a ∧ R a g
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons (a := a) (b := b) hab t, g, h => by
    simp only [List.find?_cons, hk a b hab] at h ⊢
    split at h
    · cases h
      exact .inr ⟨a, by simp [*], hab⟩
    · rcases t.find?_cases hk g h with hx | ⟨a', ha', hr⟩
      · exact .inl hx
      · exact .inr ⟨a', by simp [ha'], hr⟩
  | _, _, .extra (b := b) hb t, g, h => by
    simp only [List.find?_cons] at h
    split at h
    · cases h; exact .inl hb
    · exact t.find?_cases hk g h

/-- `flatMap` preserves the sublist relation. -/
theorem List.Sublist.flatMap_of_sublist {α β : Type _} (f : α → List β) {l1 l2 : List α}
    (h : List.Sublist l1 l2) : List.Sublist (l1.flatMap f) (l2.flatMap f) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons _ _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons _ _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact ih.append_left _


/-! ### Zip / map lemmas -/

theorem zip_map_fst_eq {α β: Type} (l1: List α) (l2: List β) :
  List.length l1 = List.length l2 →
  (l1.zip l2).map Prod.fst = l1 := by
  induction l1 generalizing l2 <;> cases l2 <;> simp_all


theorem zip_map_snd_eq {α β: Type} (l1: List α) (l2: List β) :
  List.length l1 = List.length l2 →
  (l1.zip l2).map Prod.snd = l2 := by
  induction l1 generalizing l2 <;> cases l2 <;> simp_all


/-- If `find?` returns a pair from a zipped list, its second component belongs to the
    second input list. -/
theorem zip_find_mem_snd [BEq α] (l1 : List α) (l2 : List β)
    (x : α) (p : α × β)
    (h : (List.zip l1 l2).find? (fun p => p.1 == x) = some p) :
    p.2 ∈ l2 := by
  have h_mem := List.mem_of_find?_eq_some h
  exact (List.of_mem_zip h_mem).2


/-- `(a ++ b) ++ (c ++ d)` is a permutation of `(a ++ c) ++ (b ++ d)`. -/
theorem perm_append_swap_middle {α : Type _} (a b c d : List α) :
    List.Perm ((a ++ b) ++ (c ++ d)) ((a ++ c) ++ (b ++ d)) := by
  have h1 : List.Perm ((a ++ b) ++ (c ++ d)) (a ++ (b ++ (c ++ d))) := by
    simp [List.append_assoc]
  have h2 : List.Perm (a ++ (b ++ (c ++ d))) (a ++ (c ++ (b ++ d))) := by
    refine List.Perm.append_left a ?_
    have e1 : List.Perm (b ++ (c ++ d)) ((b ++ c) ++ d) := by simp [List.append_assoc]
    have e2 : List.Perm ((b ++ c) ++ d) ((c ++ b) ++ d) := List.Perm.append_right d List.perm_append_comm
    have e3 : List.Perm ((c ++ b) ++ d) (c ++ (b ++ d)) := by simp [List.append_assoc]
    exact (e1.trans e2).trans e3
  have h3 : List.Perm (a ++ (c ++ (b ++ d))) ((a ++ c) ++ (b ++ d)) := by simp [List.append_assoc]
  exact (h1.trans h2).trans h3

/-- After inserting `key d ↦ val d` into `m` for each `d ∈ l`, a lookup finds a value some `d`
    contributed or one `m` held. -/
theorem foldl_insert_lookup {γ β : Type} (l : List γ) (key : γ → String) (val : γ → β)
    (m : Std.HashMap String β) :
    ∀ (k : String) (v : β),
      (l.foldl (fun acc d => acc.insert (key d) (val d)) m)[k]? = some v →
      (∃ d ∈ l, key d = k ∧ val d = v) ∨ m[k]? = some v := by
  induction l generalizing m with
  | nil => intro k v h; exact Or.inr (by simpa only [List.foldl_nil] using h)
  | cons d rest ih =>
    intro k v h
    simp only [List.foldl_cons] at h
    rcases ih (m.insert (key d) (val d)) k v h with ⟨e, he, hek, hev⟩ | hins
    · exact Or.inl ⟨e, List.mem_cons_of_mem d he, hek, hev⟩
    · rw [Std.HashMap.getElem?_insert] at hins
      split at hins
      · rename_i heq
        rw [beq_iff_eq] at heq
        simp only [Option.some.injEq] at hins
        exact Or.inl ⟨d, List.mem_cons_self, heq, hins⟩
      · exact Or.inr hins

/-- If `l.map F = l`, then `F` fixes every element of `l`. -/
theorem List.forall_eq_self_of_map_eq_self {α : Type} {F : α → α} {l : List α}
    (h : l.map F = l) : ∀ t ∈ l, F t = t := by
  induction l with
  | nil => intro t ht; simp only [List.not_mem_nil] at ht
  | cons hd tl ih =>
    rw [List.map_cons] at h
    obtain ⟨hhd, htl⟩ := List.cons.injEq .. ▸ h
    intro t ht
    rcases List.mem_cons.mp ht with heq | htail
    · exact heq ▸ hhd
    · exact ih htl t htail

/-- Looking a key up in `zip keys (vals.map f)` applies `f` to the lookup in `zip keys vals`. -/
theorem List.find?_zip_map_right {α β : Type} [BEq α] [LawfulBEq α] (f : β → β)
    (keys : List α) (vals : List β) (x : α) :
    (List.zip keys (vals.map f)).find? (fun p => p.1 == x)
      = ((List.zip keys vals).find? (fun p => p.1 == x)).map (fun p => (p.1, f p.2)) := by
  induction keys generalizing vals with
  | nil => simp
  | cons v vs ih =>
    cases vals with
    | nil => simp
    | cons w ws =>
      rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons]
      by_cases hv : v = x
      · subst hv
        rw [List.find?_cons_of_pos (by simp), List.find?_cons_of_pos (by simp)]
        simp
      · rw [List.find?_cons_of_neg (by simp [hv]), List.find?_cons_of_neg (by simp [hv])]
        exact ih ws

/-- Every element of the left list of a pointwise relation is related to an element of the
    right list. -/
theorem List.Rel₂.exists_of_mem_left {α β : Type _} {R : α → β → Prop} {l1 : List α}
    {l2 : List β} (h : Rel₂ R l1 l2) {a : α} (ha : a ∈ l1) : ∃ b ∈ l2, R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih hmem
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- Pointwise related lists have equal images under two maps that agree on related elements. -/
theorem List.Rel₂.map_eq {α β γ : Type _} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    {f : α → γ} {g : β → γ} (hfg : ∀ a b, R a b → f a = g b) (h : Rel₂ R l1 l2) :
    l1.map f = l2.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, List.map_cons, hfg _ _ hab, ih]

/-- Every element of the right list of a pointwise relation is related to an element of the
    left list. -/
theorem List.Rel₂.exists_of_mem_right {α β : Type _} {R : α → β → Prop} {l1 : List α}
    {l2 : List β} (h : Rel₂ R l1 l2) {b : β} (hb : b ∈ l2) : ∃ a ∈ l1, R a b := by
  induction h with
  | nil => cases hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hmem
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- Mapping the right list keeps a pointwise relation when the map carries related pairs to
    pairs related by the new relation. -/
theorem List.Rel₂.map_right {α β γ : Type _} {R : α → β → Prop} {S : α → γ → Prop}
    {l1 : List α} {l2 : List β} (g : β → γ) (hg : ∀ a b, R a b → S a (g b))
    (h : Rel₂ R l1 l2) : Rel₂ S l1 (l2.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hg _ _ hab) ih

/-- A relation between the mapped left list and the right list is a relation between the left
    list and the right list through the map. -/
theorem List.Rel₂.of_map_left {α β γ : Type _} {R : β → γ → Prop} (f : α → β) :
    ∀ (l1 : List α) (l2 : List γ), Rel₂ R (l1.map f) l2 → Rel₂ (fun a c => R (f a) c) l1 l2
  | [], l2, h => by
    cases l2 with
    | nil => exact .nil
    | cons c l2 => cases h
  | a :: l1, l2, h => by
    cases l2 with
    | nil => cases h
    | cons c l2 =>
      cases h with
      | cons hac hrest => exact .cons hac (List.Rel₂.of_map_left f l1 l2 hrest)

/-- Two pointwise relations compose: the left list is related to the right one by the composite
    relation. -/
theorem List.Rel₂.comp {α β γ : Type _} {R : α → β → Prop} {S : β → γ → Prop}
    {l1 : List α} {l2 : List β} {l3 : List γ} (h12 : Rel₂ R l1 l2) (h23 : Rel₂ S l2 l3) :
    Rel₂ (fun a c => ∃ b, R a b ∧ S b c) l1 l3 := by
  induction h12 generalizing l3 with
  | nil => cases h23; exact .nil
  | cons hab _ ih =>
    cases h23 with
    | cons hbc hrest => exact .cons ⟨_, hab, hbc⟩ (ih hrest)

/-- Pointwise related lists have equal flat images under two maps that agree on related
    elements. -/
theorem List.Rel₂.flatMap_eq {α β γ : Type _} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    {f : α → List γ} {g : β → List γ} (hfg : ∀ a b, R a b → f a = g b) (h : Rel₂ R l1 l2) :
    l1.flatMap f = l2.flatMap g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.flatMap_cons, List.flatMap_cons, hfg _ _ hab, ih]

/-- Related lists whose related elements have related images have related concatenations. -/
theorem List.Rel₂.flatMap {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ} (hfg : ∀ a b, R a b → List.Rel₂ S (f a) (g b)) :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → List.Rel₂ S (l.flatMap f) (l'.flatMap g)
  | _, _, .nil => .nil
  | _, _, .cons hab hrest => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.Rel₂.append (hfg _ _ hab) (List.Rel₂.flatMap hfg hrest)

/-- Reversing both lists preserves a pointwise relation. -/
theorem List.Rel₂.reverse {α β : Type _} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Rel₂ R a b) : List.Rel₂ R a.reverse b.reverse := by
  induction h with
  | nil => exact .nil
  | cons hhd _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact List.Rel₂.append ih (.cons hhd .nil)

/-- Searching key-aligned, pointwise-related association lists for a key fails on both or
    finds related values. -/
theorem List.findSome?_pair_rel {α β : Type _} [BEq α] {R : β → β → Prop} (k : α)
    {l1 l2 : List (α × β)}
    (h : List.Rel₂ (fun p q => p.1 = q.1 ∧ R p.2 q.2) l1 l2) :
    (List.findSome? (fun p => if p.1 == k then some p.2 else none) l1 = none ∧
       List.findSome? (fun p => if p.1 == k then some p.2 else none) l2 = none) ∨
    ∃ d r, List.findSome? (fun p => if p.1 == k then some p.2 else none) l1 = some d ∧
      List.findSome? (fun p => if p.1 == k then some p.2 else none) l2 = some r ∧ R d r := by
  induction h with
  | nil => exact Or.inl ⟨by simp, by simp⟩
  | @cons p q ps qs hhd _ ih =>
    rw [List.findSome?_cons, List.findSome?_cons]
    by_cases hpk : (p.1 == k) = true
    · have hqk : (q.1 == k) = true := by rw [← hhd.1]; exact hpk
      simp only [hpk, hqk, ite_true]
      exact Or.inr ⟨p.2, q.2, rfl, rfl, hhd.2⟩
    · have hqk : (q.1 == k) = false := by
        rw [← hhd.1]; simpa using hpk
      simp only [hpk, hqk, Bool.false_eq_true, ite_false]
      exact ih

/-- If `f` and `g` fail together or give `R`-related results on each element, so do their
    `findSome?` searches. -/
theorem List.findSome?_congr {α β γ : Type} (R : β → γ → Prop) (f : α → Option β) (g : α → Option γ)
    (l : List α)
    (hstep : ∀ a ∈ l, (f a = none ∧ g a = none) ∨
      (∃ b c, f a = some b ∧ g a = some c ∧ R b c)) :
    (l.findSome? f = none ∧ l.findSome? g = none) ∨
    (∃ b c, l.findSome? f = some b ∧ l.findSome? g = some c ∧ R b c) := by
  induction l with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons a rest ih =>
    rcases hstep a (by simp) with ⟨hf, hg⟩ | ⟨b, c, hf, hg, hR⟩
    · simp only [List.findSome?_cons, hf, hg]
      exact ih (fun e he => hstep e (by simp [he]))
    · simp only [List.findSome?_cons, hf, hg]
      exact Or.inr ⟨b, c, rfl, rfl, hR⟩

/-- Filtering a list by a predicate that is false wherever `f` returns `none` does not
    change the first `some` result of `f` over the list. -/
theorem List.findSome?_filter {α β : Type} (f : α → Option β) (q : α → Bool)
    (hq : ∀ x, q x = false → f x = none) :
    ∀ l : List α, (l.filter q).findSome? f = l.findSome? f
  := fun l => by induction l <;> grind

/-- If every result of `f` satisfies `P`, so does the result of `l.findSome? f`. -/
theorem List.findSome?_prop {α β : Type} (f : α → Option β) (P : β → Prop) (l : List α)
    (hstep : ∀ a ∈ l, ∀ b, f a = some b → P b) :
    ∀ b, l.findSome? f = some b → P b := by
  induction l with
  | nil => intro b hb; exact absurd hb (by simp)
  | cons a rest ih =>
    intro b hb
    simp only [List.findSome?_cons] at hb
    cases hfa : f a with
    | none => rw [hfa] at hb; exact ih (fun e he => hstep e (by simp [he])) b hb
    | some v =>
      rw [hfa, Option.some.injEq] at hb
      exact hb ▸ hstep a (by simp) v hfa

/-- Mapping `F` over the right list of a zip maps the right component of each pair. -/
theorem List.mem_zip_map_snd {α β γ : Type _} {l₁ : List α} {l₂ : List β} (F : β → γ) {a : α}
    {b : β} (h : (a, b) ∈ List.zip l₁ l₂) : (a, F b) ∈ List.zip l₁ (l₂.map F) := by
  rw [List.zip_map_right]
  exact List.mem_map_of_mem h

/-- Each element of a list is paired with its image in the zip of the list with its images. -/
theorem List.mem_zip_map_self {α β : Type _} (l : List α) (g : α → β) {a : α} (h : a ∈ l) :
    (a, g a) ∈ List.zip l (l.map g) := by
  induction l with
  | nil => simp only [List.not_mem_nil] at h
  | cons b rest ih =>
    rw [List.map_cons, List.zip_cons_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih htl)

/-- An entry of a list that is the image of another list under `g` is the image of the entry at
    the same position. -/
theorem List.getElem_of_eq_map {α β : Type _} {l : List β} {l0 : List α} {g : α → β}
    (h : l = l0.map g) {i : Nat} (hj : i < l.length) :
    ∃ hj0 : i < l0.length, l[i] = g l0[i] := by
  subst h
  exact ⟨by simpa only [List.length_map] using hj, List.getElem_map _⟩

/-- With distinct keys, searching a zip returns the pair stored under a member key. -/
theorem find?_zip_of_mem {α β : Type} [BEq α] [LawfulBEq α]
    (as : List α) (bs : List β) (a : α) (b : β)
    (hmem : (a, b) ∈ List.zip as bs) (hnd : as.Nodup) :
    (List.zip as bs).find? (fun q => q.1 == a) = some (a, b) := by
  induction as generalizing bs with
  | nil => simp at hmem
  | cons a' as ih =>
    cases bs with
    | nil => simp at hmem
    | cons b' bs =>
      rw [List.zip_cons_cons] at hmem
      rw [List.zip_cons_cons, List.find?_cons]
      rcases List.mem_cons.mp hmem with heq | hrest
      · injection heq with h1 h2
        subst h1; subst h2
        simp
      · have haas : a ∈ as := (List.of_mem_zip hrest).1
        have hne : ((a', b').1 == a) = false := by
          have hne : a' ≠ a := fun hh => (List.nodup_cons.mp hnd).1 (hh ▸ haas)
          simpa using hne
        rw [hne]
        exact ih bs hrest (List.nodup_cons.mp hnd).2

/-- The key projection of a zip is a sublist of its left input. -/
theorem List.map_fst_zip_sublist {α β} (l : List α) (r : List β) :
    List.Sublist (List.map Prod.fst (l.zip r)) l := by
  induction l generalizing r with
  | nil => simp
  | cons a as ih =>
    cases r with
    | nil => simp
    | cons _ bs =>
      simp only [List.zip_cons_cons, List.map_cons]
      exact List.cons_sublist_cons.mpr (ih bs)

/-- For `a ∈ l`, `f a` is a sublist of `l.flatMap f`. -/
theorem List.sublist_flatMap_of_mem {α β : Type} (f : α → List β) (l : List α)
    (a : α) (ha : a ∈ l) : List.Sublist (f a) (l.flatMap f) := by
  induction l with
  | nil => exact absurd ha (by simp)
  | cons b rest ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact List.sublist_append_left _ _
    · exact List.sublist_append_of_sublist_right (ih ha')

/-- `map g` after `mapIdx f` is an ordinary map when `g (f i a)` does not depend on `i`. -/
theorem List.map_mapIdx_ignore_index {α β γ : Type} (l : List α) (g : β → γ) :
    ∀ (f : Nat → α → β), (∀ i j a, g (f i a) = g (f j a)) →
      (l.mapIdx f).map g = l.map (fun a => g (f 0 a)) := by
  induction l with
  | nil => intro _ _; simp
  | cons a rest ih =>
    intro f hf
    rw [List.mapIdx_cons, List.map_cons, List.map_cons,
      ih (fun i => f (i + 1)) (by intro i j b; exact hf (i + 1) (j + 1) b)]
    refine congrArg (g (f 0 a) :: ·) (List.map_congr_left ?_)
    intro b _
    exact hf 1 0 b

/-- A fold that adds element weights splits off its initial accumulator. -/
theorem List.foldl_add_start {α : Type} (g : α → Nat) (l : List α) : ∀ n : Nat,
    List.foldl (fun acc a => acc + g a) n l =
      n + List.foldl (fun acc a => acc + g a) 0 l := by
  induction l with
  | nil => intro n; simp
  | cons a rest ih =>
    intro n
    rw [List.foldl_cons, List.foldl_cons, ih (n + g a), ih (0 + g a)]
    omega

/-- Removing members of `l` from a duplicate-free list discards at most `l.length` elements. -/
theorem List.length_filter_ge_of_nodup {α : Type} (xs l : List α) (hxs : xs.Nodup)
    (p : α → Bool) (hp : ∀ a, p a = true ↔ a ∉ l) :
    xs.length ≤ (xs.filter p).length + l.length := by
  have hbadsub : (xs.filter (fun a => !p a)) ⊆ l := by
    intro a ha
    rw [List.mem_filter] at ha
    have hpa : ¬ (p a = true) := by simpa using ha.2
    exact Classical.byContradiction (fun hno => hpa ((hp a).mpr hno))
  have hbadnodup : (xs.filter (fun a => !p a)).Nodup :=
    List.Nodup.sublist List.filter_sublist hxs
  have hbadlen := List.subset_nodup_length hbadnodup hbadsub
  have hsplit := List.length_eq_countP_add_countP p (l := xs)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsplit
  have hneg : (xs.filter (fun a => decide ¬p a = true)) = xs.filter (fun a => !p a) :=
    List.filter_congr (fun a _ => by cases p a <;> rfl)
  rw [hneg] at hsplit
  omega

/-- A map injective on a list without duplicates gives a list without duplicates. -/
theorem List.nodup_map_of_injOn {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_map_of_injOn hl fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact ha (hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he ▸ hb)

/-- An injective map preserves duplicate-freedom. -/
theorem List.nodup_map_of_injective {α β : Type} (fn : α → β) (l : List α)
    (hinj : Function.Injective fn) (h : l.Nodup) : (l.map fn).Nodup :=
  List.Pairwise.map fn (fun _ _ hne heq => hne (hinj heq)) h

/-- Every right-hand member of pointwise-related lists has a related left-hand member. -/
theorem forall2_exists_left {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Rel₂ R as bs) : ∀ b ∈ bs, ∃ a ∈ as, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | @cons a b as bs hab _ ih =>
    intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨a', ha', hR⟩ := ih b' hb'
      exact ⟨a', List.mem_cons_of_mem a ha', hR⟩

/-- Looking a key up in zips of one key list with position-wise `R`-related value lists misses
    in both or finds `R`-related values. -/
theorem zip_find?_of_forall₂ {α β γ : Type} [BEq α]
    {R : β → γ → Prop} (vars : List α) (valsA : List β) (valsB : List γ) (x : α)
    (hrel : List.Rel₂ R valsA valsB) :
    ((List.zip vars valsA).find? (fun p => p.1 == x) = none ∧
     (List.zip vars valsB).find? (fun p => p.1 == x) = none) ∨
    ∃ y a b, (List.zip vars valsA).find? (fun p => p.1 == x) = some (y, a) ∧
             (List.zip vars valsB).find? (fun p => p.1 == x) = some (y, b) ∧ R a b := by
  induction vars generalizing valsA valsB with
  | nil => left; simp
  | cons v vs ih =>
    cases hrel with
    | nil => left; simp
    | cons hhd htl =>
      rename_i a b valsA' valsB'
      by_cases hv : (v == x) = true
      · rw [List.zip_cons_cons, List.zip_cons_cons, List.find?_cons, List.find?_cons]
        simp only [hv]
        exact Or.inr ⟨v, a, b, rfl, rfl, hhd⟩
      · rw [List.zip_cons_cons, List.zip_cons_cons, List.find?_cons, List.find?_cons]
        simp only [hv]
        exact ih valsA' valsB' htl

/-- Moving one element into a reversed accumulator exposes it at the front of the suffix. -/
theorem acc_cons_shift {a : α} {out acc tail : List α}
    (h : out = (a :: acc).reverse ++ tail) : out = acc.reverse ++ (a :: tail) := by
  rw [h, List.reverse_cons, List.append_assoc]
  rfl

/-- Zipping position-wise `R`-related lists with one list `tys` and filtering by a test on the
    `tys` component keeps them related, with equal `tys` components. -/
theorem List.forall₂_filter_zip {α β γ : Type} (R : α → β → Prop) (p : γ → Bool)
    (a₁ : List α) (a₂ : List β) (hR : List.Rel₂ R a₁ a₂) : ∀ tys : List γ,
      List.Rel₂ (fun q r => R q.1 r.1 ∧ q.2 = r.2)
        ((a₁.zip tys).filter (fun q => p q.2)) ((a₂.zip tys).filter (fun q => p q.2)) := by
  induction hR with
  | nil => intro tys; rw [List.zip_nil_left, List.filter_nil]; exact List.Rel₂.nil
  | cons hxy htail ih =>
    intro tys
    cases tys with
    | nil =>
      rw [List.zip_nil_right, List.zip_nil_right, List.filter_nil]
      exact List.Rel₂.nil
    | cons ty rest =>
      rw [List.zip_cons_cons, List.zip_cons_cons]
      cases hpty : p ty
      · rw [List.filter_cons_of_neg (by simp [hpty]), List.filter_cons_of_neg (by simp [hpty])]
        exact ih rest
      · rw [List.filter_cons_of_pos (by simp [hpty]), List.filter_cons_of_pos (by simp [hpty])]
        exact List.Rel₂.cons ⟨hxy, rfl⟩ (ih rest)

/-- If on `R`-related entries `f` and `g` both decline or give `S`-related results, then
    `filterMap` takes `R`-related lists to `S`-related lists. -/
theorem List.forall₂_filterMap {α β α' β' : Type} (R : α → β → Prop) (S : α' → β' → Prop)
    (f : α → Option α') (g : β → Option β')
    (hstep : ∀ a b, R a b → ((f a = none ∧ g b = none) ∨
      (∃ x y, f a = some x ∧ g b = some y ∧ S x y)))
    (l₁ : List α) (l₂ : List β) (hR : List.Rel₂ R l₁ l₂) :
    List.Rel₂ S (l₁.filterMap f) (l₂.filterMap g) := by
  induction hR with
  | nil => exact List.Rel₂.nil
  | cons hab htail ih =>
    rename_i a b _ _
    rcases hstep a b hab with ⟨hf, hg⟩ | ⟨x, y, hf, hg, hS⟩
    · rw [List.filterMap_cons_none hf, List.filterMap_cons_none hg]; exact ih
    · rw [List.filterMap_cons_some hf, List.filterMap_cons_some hg]
      exact List.Rel₂.cons hS ih


/-- A position in a concatenation lies in its left part or in its right part. -/
theorem List.append_eq_append_cons {α : Type _} {a b pre post : List α} {e : α}
    (h : a ++ b = pre ++ e :: post) :
    (∃ post₁, a = pre ++ e :: post₁ ∧ post = post₁ ++ b) ∨
      (∃ pre₂, pre = a ++ pre₂ ∧ b = pre₂ ++ e :: post) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact .inr ⟨a', h1, h2⟩
  · cases c' with
    | nil => exact .inr ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact .inl ⟨c'', h1, rfl⟩

/-- The hash set built from a list holds every element of the list. -/
theorem Std.HashSet.mem_ofList_of_mem {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α]
    {l : List α} : ∀ n ∈ l, n ∈ (Std.HashSet.ofList l : Std.HashSet α) :=
  fun _ hn => Std.HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr hn)

/-- If the set `S` holds every element of `X`, and every element of `Y` is in `X` or in `l`,
    then `S` with the elements of `l` added holds every element of `Y`. -/
theorem Std.HashSet.mem_insertMany_of_cover {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {X Y l : List α} {S : Std.HashSet α}
    (hcov : ∀ n ∈ X, n ∈ S) (hsub : ∀ n ∈ Y, n ∈ X ∨ n ∈ l) :
    ∀ n ∈ Y, n ∈ S.insertMany l := by
  intro n hn
  refine Std.HashSet.mem_insertMany_list.mpr ?_
  rcases hsub n hn with hold | hnew
  · exact Or.inl (hcov n hold)
  · exact Or.inr (List.contains_iff_mem.mpr hnew)


/-- A property of every element of the list a `foldl` carries in its second component holds at
    the end, when it holds at the start and each step keeps it. -/
theorem List.foldl_snd_forall {α β γ : Type} {P : γ → Prop} (g : α × List γ → β → α × List γ)
    (hg : ∀ x n, (∀ r ∈ x.2, P r) → ∀ r ∈ (g x n).2, P r) :
    ∀ (names : List β) (init : α × List γ), (∀ r ∈ init.2, P r) →
      ∀ r ∈ (names.foldl g init).2, P r
  | [], _, h => h
  | n :: ns, init, h => List.foldl_snd_forall g hg ns _ (hg init n h)

/-- A left fold whose every step keeps what the accumulator has (membership `Mem`) and gives it
    a property `Q` of the folded element, which keeps under further growth: the result has what
    the start has and has `Q` of every element. -/
theorem List.foldl_grows {α β γ : Type} (Mem : γ → α → Prop) (Q : β → α → Prop)
    (hQ : ∀ b x y, Q b x → (∀ c, Mem c x → Mem c y) → Q b y) (g : α → β → α) :
    ∀ (l : List β), (∀ b ∈ l, ∀ a, (∀ c, Mem c a → Mem c (g a b)) ∧ Q b (g a b)) →
      ∀ acc, (∀ c, Mem c acc → Mem c (l.foldl g acc)) ∧ ∀ b ∈ l, Q b (l.foldl g acc)
  | [], _, acc => ⟨fun _ hc => hc, fun b hb => absurd hb List.not_mem_nil⟩
  | b :: rest, h, acc => by
    simp only [List.foldl_cons]
    obtain ⟨hgrow, hQb⟩ := h b List.mem_cons_self acc
    obtain ⟨ih1, ih2⟩ := List.foldl_grows Mem Q hQ g rest
      (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) (g acc b)
    refine ⟨fun c hc => ih1 c (hgrow c hc), fun b' hb' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hQ _ _ _ hQb ih1
    · exact ih2 b' hb'

/-- A right fold on which every dropped element acts as the identity is unchanged by the
    filter. -/
theorem List.foldr_filter_of_drop {α β : Type _} {K : α → Bool} {f : α → β → β}
    (hf : ∀ a, K a = Bool.false → ∀ y, f a y = y) (init : β) (l : List α) :
    (l.filter K).foldr f init = l.foldr f init := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : K a = Bool.true
    · simp only [List.filter_cons, ha, ite_true, List.foldr_cons, ih]
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false, List.foldr_cons, ih,
        hf a (by simpa using ha)]

/-- An element of a filtered list, with the filtered prefix up to it. -/
theorem List.filter_getElem?_take {α : Type _} {K : α → Bool} :
    ∀ {ds : List α} {i : Nat} {d : α}, (ds.filter K)[i]? = some d →
      ∃ j, ds[j]? = some d ∧ (ds.filter K).take (i + 1) = (ds.take (j + 1)).filter K
  | [], _, _, h => by simp at h
  | e :: ds, i, d, h => by
    by_cases he : K e = Bool.true
    · rw [List.filter_cons_of_pos he] at h ⊢
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨0, rfl, by simp [he]⟩
      | succ i =>
        obtain ⟨j, hj, ht⟩ := filter_getElem?_take (by simpa using h)
        exact ⟨j + 1, by simpa using hj, by simp [List.take_succ_cons, ht, he]⟩
    · rw [List.filter_cons_of_neg he] at h ⊢
      obtain ⟨j, hj, ht⟩ := filter_getElem?_take h
      exact ⟨j + 1, by simpa using hj, by simp [List.take_succ_cons, ht, he]⟩

/-- Every prefix of a filtered list is a filtered prefix. -/
theorem List.filter_take_exists {α : Type _} {K : α → Bool} :
    ∀ (ds : List α) (k : Nat), ∃ j, (ds.filter K).take k = (ds.take j).filter K
  | [], _ => ⟨0, by simp⟩
  | e :: ds, k => by
    by_cases he : K e = Bool.true
    · rw [List.filter_cons_of_pos he]
      cases k with
      | zero => exact ⟨0, by simp⟩
      | succ k =>
        exact (filter_take_exists (K := K) ds k).elim fun j hj => ⟨j + 1, by simp [hj, he]⟩
    · rw [List.filter_cons_of_neg he]
      exact (filter_take_exists (K := K) ds k).elim fun j hj => ⟨j + 1, by simp [hj, he]⟩

/-- Every element of a filtered list, at position `i`, is an element of the list at some
    position `j`, and the prefix and suffix of the filtered list at `i` are the prefix and suffix
    of the list at `j`, filtered. -/
theorem List.filter_getElem?_take_drop {α : Type _} {K : α → Bool} :
    ∀ {ds : List α} {i : Nat} {d : α}, (ds.filter K)[i]? = some d →
      ∃ j, ds[j]? = some d ∧ (ds.filter K).take i = (ds.take j).filter K ∧
        (ds.filter K).drop i = (ds.drop j).filter K
  | [], _, _, h => by simp at h
  | e :: ds, i, d, h => by
    by_cases he : K e = Bool.true
    · rw [List.filter_cons_of_pos he] at h ⊢
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨0, rfl, by simp, by simp [List.filter_cons_of_pos he]⟩
      | succ i =>
        obtain ⟨j, hj, ht, hd⟩ := filter_getElem?_take_drop (by simpa using h)
        exact ⟨j + 1, by simpa using hj, by simp [ht, he], by simp [hd]⟩
    · rw [List.filter_cons_of_neg he] at h ⊢
      obtain ⟨j, hj, ht, hd⟩ := filter_getElem?_take_drop h
      exact ⟨j + 1, by simpa using hj, by simp [ht, he], by simp [hd]⟩

/-- A `forIn` loop on which every dropped element continues with its state unchanged runs alike
    over the filtered list. -/
theorem List.forIn_filter_of_drop {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    {K : α → Bool} {f : α → β → m (ForInStep β)}
    (hf : ∀ a, K a = Bool.false → ∀ b, f a b = pure (.yield b)) :
    ∀ (l : List α) (b : β), forIn (l.filter K) b f = forIn l b f
  | [], _ => rfl
  | a :: l, b => by
    by_cases ha : K a = Bool.true
    · simp only [List.filter_cons_of_pos ha, List.forIn_cons, forIn_filter_of_drop hf l]
    · rw [List.filter_cons_of_neg ha, List.forIn_cons, hf a (by simpa using ha), pure_bind]
      exact forIn_filter_of_drop hf l b

/-- A `flatMap` that maps every dropped element to `[]` is unchanged by the filter. -/
theorem List.flatMap_filter_of_drop {α β : Type _} {K : α → Bool} {g : α → List β}
    (hg : ∀ a, K a = Bool.false → g a = []) : ∀ l : List α, (l.filter K).flatMap g = l.flatMap g
  | [] => rfl
  | a :: l => by
    by_cases ha : K a = Bool.true
    · simp [List.filter_cons_of_pos ha, flatMap_filter_of_drop hg l]
    · simp [List.filter_cons_of_neg ha, flatMap_filter_of_drop hg l, hg a (by simpa using ha)]
/-- A list is its first part followed by any of its suffixes. -/
theorem List.eq_take_append_of_suffix {α : Type} {a b : List α} (h : a <:+ b) :
    b = b.take (b.length - a.length) ++ a := by
  conv => lhs; rw [← List.take_append_drop (b.length - a.length) b]
  rw [← List.suffix_iff_eq_drop.mp h]

/-- Two members of a list of at most one element are equal. -/
theorem List.eq_of_length_le_one {α : Type} {l : List α} (h : l.length ≤ 1) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  match l, h with
  | [], _ => cases ha
  | [x], _ =>
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]

/-- A list that starts a sublist of `l` splits `l` at its first element. -/
theorem List.exists_split_of_cons_sublist {α : Type} {x : α} {r l : List α}
    (h : (x :: r).Sublist l) : ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ r.Sublist l₂ := by
  obtain ⟨r₁, r₂, he, hx, hr⟩ := List.cons_sublist_iff.1 h
  obtain ⟨s₁, s₂, hs⟩ := List.append_of_mem hx
  refine ⟨s₁, s₂ ++ r₂, by rw [he, hs]; simp, hr.trans (List.sublist_append_right _ _)⟩

end
