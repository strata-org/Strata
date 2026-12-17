/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ShadowingBinders
import all Strata.Languages.Core.ShadowingBinders
import all Strata.Util.Name
import Strata.Util.NameProofs
import Strata.Util.StringProps
import Strata.Util.ListUtilsProps

/-! # Properties of renaming the variables named like a function

`ShadowingBinders.freshRenaming taken fuel xs` picks the new names pairwise distinct and, when
`fuel` bounds the number of names `taken` holds, none of them taken
(`freshRenaming_targets`). So renaming by it (`ShadowingBinders.renameIdent`) is injective on the
taken names (`renameIdent_inj`).

Key theorems: `ShadowingBinders.freshRenaming_targets`, `ShadowingBinders.renameIdent_inj`. -/

public section

namespace Core.ShadowingBinders

open Classical in
/-- A name with an `old ` prefix, without it; `none` for any other name. -/
private noncomputable def unOld (m : String) : Option String :=
  if h : ∃ n, (CoreIdent.mkOld n).name = m then some h.choose else none

/-- Dropping the `old ` prefix of the `old` form of `n` gives `n`. -/
private theorem unOld_mkOld (n : String) : unOld (CoreIdent.mkOld n).name = some n := by
  have h : ∃ k, (CoreIdent.mkOld k).name = (CoreIdent.mkOld n).name := ⟨n, rfl⟩
  unfold unOld
  split
  · rename_i h'
    exact congrArg some ((String.append_right_inj _).1 h'.choose_spec)
  · exact absurd h ‹_›

/-- The `old` form of a name differs from it. -/
private theorem mkOld_name_ne (n : String) : (CoreIdent.mkOld n).name ≠ n := fun h =>
  CoreIdent.ne_mkOld ⟨n, ()⟩ (by rw [Lambda.Identifier.mk.injEq]; exact ⟨h.symm, rfl⟩)

/-- The names `freshRenaming` refuses for a new name, once it has picked `picked`: a taken name
    or one whose `old` form is taken, a pick, the `old` form of a pick, and a name whose `old`
    form is a pick. -/
private def freshTaken (taken : String → Bool) (picked : List String) (n : String) : Bool :=
  taken n || taken (CoreIdent.mkOld n).name || picked.contains n ||
    picked.any fun p => n == (CoreIdent.mkOld p).name || (CoreIdent.mkOld n).name == p

/-- One step of `freshRenaming`, on the binder `x`. -/
private def freshStep (taken : String → Bool) (fuel : Nat)
    (acc : List (String × String) × List String) (x : String) :
    List (String × String) × List String :=
  if acc.1.any (·.1 == x) then acc else
  let y := Strata.Name.firstUntaken (freshTaken taken acc.2) (Strata.Name.disambiguate x)
    (2 * fuel + 3 * acc.2.length + 1) 1
  (((CoreIdent.mkOld x).name, (CoreIdent.mkOld y).name) :: (x, y) :: acc.1, y :: acc.2)

/-- `freshRenaming` folds `freshStep` over the sorted binders. -/
private theorem freshRenaming_eq (taken : String → Bool) (fuel : Nat) (xs : List String) :
    freshRenaming taken fuel xs = ((xs.mergeSort fun a b =>
      (CoreIdent.splitOlds a).1 ≤ (CoreIdent.splitOlds b).1).foldl (freshStep taken fuel)
        ([], [])).1.reverse := rfl

/-- What a state of the search of `freshRenaming` keeps: the new names are distinct, not taken,
    and each a pick or the `old` form of one. -/
private def FreshAcc (taken : String → Bool) (acc : List (String × String) × List String) :
    Prop :=
  (acc.1.map Prod.snd).Nodup ∧ ∀ t ∈ acc.1.map Prod.snd, taken t = false ∧
    (t ∈ acc.2 ∨ ∃ p ∈ acc.2, t = (CoreIdent.mkOld p).name)

/-- **A step of `freshRenaming` keeps its search state**, when `fuel` bounds the number of taken
    names: the search then reaches a name it does not refuse. -/
private theorem freshStep_acc {taken : String → Bool} {fuel : Nat} {T : List String}
    (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel)
    {acc : List (String × String) × List String} (x : String) (h : FreshAcc taken acc) :
    FreshAcc taken (freshStep taken fuel acc x) := by
  obtain ⟨ren, picked⟩ := acc
  unfold freshStep
  split
  · exact h
  have hl : ∀ n, freshTaken taken picked n = true → n ∈ T ++ T.filterMap unOld ++ picked ++
      picked.map (CoreIdent.mkOld · |>.name) ++ picked.filterMap unOld := by
    intro n hn
    simp only [freshTaken, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
      beq_iff_eq] at hn
    simp only [List.mem_append, List.mem_filterMap, List.mem_map]
    rcases hn with ((hn | hn) | hn) | ⟨p, hp, hn | hn⟩
    · exact .inl (.inl (.inl (.inl (hT n hn))))
    · exact .inl (.inl (.inl (.inr ⟨_, hT _ hn, unOld_mkOld n⟩)))
    · exact .inl (.inl (.inr hn))
    · exact .inl (.inr ⟨p, hp, hn.symm⟩)
    · exact .inr ⟨p, hp, hn ▸ unOld_mkOld n⟩
  have hu := Strata.Name.firstUntaken_not_taken _ _ (Strata.Name.disambiguate_injective x) _ hl
    (2 * fuel + 3 * picked.length + 1) (by
      simp only [List.length_append, List.length_map]
      have h1 := List.length_filterMap_le unOld T
      have h2 := List.length_filterMap_le unOld picked
      omega) 1
  generalize Strata.Name.firstUntaken _ _ _ _ = y at hu ⊢
  simp only [freshTaken, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true,
    beq_eq_false_iff_ne] at hu
  obtain ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ := hu
  replace hy3 : y ∉ picked := by simpa using hy3
  obtain ⟨hnd, hall⟩ := h
  have hyt : y ∉ ren.map Prod.snd := fun hm => by
    rcases (hall y hm).2 with hm | ⟨p, hp, rfl⟩
    · exact hy3 hm
    · exact (hy4 p hp).1 rfl
  have hoy : (CoreIdent.mkOld y).name ∉ ren.map Prod.snd := fun hm => by
    rcases (hall _ hm).2 with hm | ⟨p, hp, hpe⟩
    · exact (hy4 _ hm).2 rfl
    · have hyp : y = p := by
        simp only [CoreIdent.mkOld, String.append_right_inj] at hpe
        exact hpe
      exact hy3 (hyp ▸ hp)
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨mkOld_name_ne y, hoy⟩, hyt, hnd⟩
  · simp only [List.map_cons, List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · exact ⟨hy2, .inr ⟨y, List.mem_cons_self, rfl⟩⟩
    · exact ⟨hy1, .inl List.mem_cons_self⟩
    · obtain ⟨ht1, ht2⟩ := hall t ht
      refine ⟨ht1, ht2.imp (List.mem_cons_of_mem _) fun ⟨p, hp, he⟩ =>
        ⟨p, List.mem_cons_of_mem _ hp, he⟩⟩

/-- **The new names `freshRenaming` picks are distinct and not taken**, when the list `T` holds
    every taken name and `fuel` is at least its length. -/
theorem freshRenaming_targets {taken : String → Bool} {fuel : Nat} {T : List String}
    (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel) (xs : List String) :
    ((freshRenaming taken fuel xs).map Prod.snd).Nodup ∧
      ∀ t ∈ (freshRenaming taken fuel xs).map Prod.snd, taken t = false := by
  rw [freshRenaming_eq]
  suffices h : ∀ (ys : List String) acc, FreshAcc taken acc →
      FreshAcc taken (ys.foldl (freshStep taken fuel) acc) by
    obtain ⟨hnd, hall⟩ := h _ ([], []) ⟨List.nodup_nil, by simp⟩
    rw [List.map_reverse]
    exact ⟨List.pairwise_reverse.2 (hnd.imp Ne.symm),
      fun t ht => (hall t (List.mem_reverse.1 ht)).1⟩
  intro ys
  induction ys with
  | nil => exact fun _ h => h
  | cons x ys ih => exact fun acc h => ih _ (freshStep_acc hT hfuel x h)

/-- **Renaming by pairs whose new names are distinct and not taken is injective on the taken
    names.** -/
theorem renameIdent_inj {taken : String → Bool} {ren : List (String × String)}
    (hnd : (ren.map Prod.snd).Nodup) (hu : ∀ t ∈ ren.map Prod.snd, taken t = false)
    {a b : CoreIdent} (ha : taken a.name = true) (hb : taken b.name = true)
    (h : renameIdent ren a = renameIdent ren b) : a = b := by
  obtain ⟨a, ⟨⟩⟩ := a
  obtain ⟨b, ⟨⟩⟩ := b
  simp only [renameIdent] at h
  have hmem : ∀ {n p}, ren.find? (·.1 == n) = some p → p.2 ∈ ren.map Prod.snd :=
    fun hp => List.mem_map_of_mem (List.mem_of_find?_eq_some hp)
  cases h1 : ren.find? (·.1 == a) with
  | none =>
    cases h2 : ren.find? (·.1 == b) with
    | none => simpa [h1, h2] using h
    | some p2 =>
      simp only [h1, h2, Lambda.Identifier.mk.injEq, and_true] at h
      exact absurd (h ▸ hu _ (hmem h2)) (by simp [ha])
  | some p1 =>
    cases h2 : ren.find? (·.1 == b) with
    | none =>
      simp only [h1, h2, Lambda.Identifier.mk.injEq, and_true] at h
      exact absurd (h ▸ hu _ (hmem h1)) (by simp [hb])
    | some p2 =>
      simp only [h1, h2, Lambda.Identifier.mk.injEq, and_true] at h
      have he := List.nodup_map_injOn hnd (List.mem_of_find?_eq_some h1)
        (List.mem_of_find?_eq_some h2) h
      have hb1 := List.find?_some h1
      have hb2 := List.find?_some h2
      rw [he] at hb1
      simp only [beq_iff_eq] at hb1 hb2
      rw [← hb1, hb2]

end Core.ShadowingBinders

end -- public section
