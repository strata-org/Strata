/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Std.Data.HashMap.Basic
public import Strata.Util.ListUtils
import Std.Data.HashMap.Lemmas

/-! # Properties of `Std.HashMap`

Lookups after building a map from a list and after insertions:
* `Std.HashMap.getD_ofList_cases`: a map built from a list gives a key the fallback or the value
  of an entry of the list for that key (string keys);
* `Std.HashMap.getD_of_get?`: a map gives a key it holds its value, whatever the fallback;
* `Std.HashMap.getD_eq_of_contains`: a key a map holds gives the same value for every fallback;
* `Std.HashMap.isSome_get?_insertIfNew`, `Std.HashMap.isSome_get?_insert`: the keys a map holds
  after an insertion (string keys).
* `Std.HashMap.getElem?_foldl_insert_of_not_mem`, `Std.HashMap.getElem?_foldl_insert_of_mem`,
  `Std.HashMap.contains_foldl_insert`: what a map holds after inserting a list's entries.
* `Std.HashMap.getElem?_fold_insert`: a map rebuilt by inserting its rewritten entries.
* `Std.HashMap.rel₂_filterMap_get?`, `Std.HashMap.get?_of_lookup_filterMap`: the keyed list of a
  map's lookups. -/

public section

/-- A value a map built from a list gives a key is the fallback or the value of an entry of the
    list for that key. -/
theorem Std.HashMap.getD_ofList_cases {β : Type} (L : List (String × β)) (k : String) (d : β) :
    (Std.HashMap.ofList L).getD k d = d ∨ (k, (Std.HashMap.ofList L).getD k d) ∈ L := by
  have key : ∀ (l : List (String × β)) (m : Std.HashMap String β), (∀ x ∈ l, x ∈ L) →
      (m.getD k d = d ∨ (k, m.getD k d) ∈ L) →
      ((m.insertMany l).getD k d = d ∨ (k, (m.insertMany l).getD k d) ∈ L) := by
    intro l
    induction l with
    | nil => intro m _ h; simpa using h
    | cons x l ih =>
      intro m hl hm
      obtain ⟨k', v⟩ := x
      rw [Std.HashMap.insertMany_cons]
      refine ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_
      rw [Std.HashMap.getD_insert]
      split
      · rename_i heq
        simp only [beq_iff_eq] at heq
        subst heq
        exact .inr (hl _ List.mem_cons_self)
      · exact hm
  rw [Std.HashMap.ofList_eq_insertMany_empty]
  exact key L ∅ (fun _ h => h) (.inl (by simp))

/-- A map gives a key it holds its value, whatever the fallback. -/
theorem Std.HashMap.getD_of_get? {α β : Type} [BEq α] [Hashable α] [EquivBEq α]
    [LawfulHashable α] {m : Std.HashMap α β} {k : α} {v d : β}
    (h : m.get? k = some v) : m.getD k d = v := by
  rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, h]
  rfl

/-- A map holds a key after an insertion when the key is the one inserted or it held it. -/
theorem Std.HashMap.isSome_get?_insertIfNew {β : Type} {m : Std.HashMap String β} {k t : String}
    {v : β} :
    ((m.insertIfNew k v).get? t).isSome = ((k == t) || (m.get? t).isSome) := by
  simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.isSome_getElem?_eq_contains]

/-- A key a map holds, it still holds after an insertion. -/
theorem Std.HashMap.isSome_get?_insert {β : Type} {m : Std.HashMap String β} {k t : String} {v : β}
    (h : (m.get? t).isSome = Bool.true) : ((m.insert k v).get? t).isSome = Bool.true := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.isSome_getElem?_eq_contains,
    Std.HashMap.contains_insert] at h ⊢
  simp [h]

/-- A key a map holds has one value, whatever the fallback. -/
theorem Std.HashMap.getD_eq_of_contains {α β : Type} [BEq α] [Hashable α] [EquivBEq α]
    [LawfulHashable α] {m : Std.HashMap α β} {k : α} {d d' : β}
    (h : m.contains k = Bool.true) : m.getD k d = m.getD k d' := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?] at h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [Std.HashMap.getD_of_get? hv, Std.HashMap.getD_of_get? hv]

/-! ### Maps built by inserting the entries of a list or a map -/

section FoldInsert

variable {α β γ : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]

/-- Inserting the entries of a list into a map, each value rewritten by `F` (which may read the
    key), leaves a key that no entry has unchanged. -/
theorem Std.HashMap.getElem?_foldl_insert_of_not_mem (F : α → β → γ) (m : Std.HashMap α γ)
    {L : List (α × β)} {k : α} (hk : k ∉ L.map Prod.fst) :
    (L.foldl (fun acc p => acc.insert p.1 (F p.1 p.2)) m)[k]? = m[k]? := by
  have he := Std.HashMap.insertMany_list_equiv_foldl (m := m)
    (l := L.map fun p => (p.1, F p.1 p.2))
  rw [List.foldl_map] at he
  rw [← he.getElem?_eq]
  exact Std.HashMap.getElem?_insertMany_list_of_contains_eq_false
    (by simpa [List.map_map, Function.comp_def] using hk)

/-- Inserting the entries of a list with distinct keys into a map, each value rewritten by `F`
    (which may read the key), maps each key of the list to the rewrite of its value. -/
theorem Std.HashMap.getElem?_foldl_insert_of_mem (F : α → β → γ) (m : Std.HashMap α γ)
    {L : List (α × β)} {k : α} {v : β} (hd : L.Pairwise (fun a b => (a.1 == b.1) = false))
    (hm : (k, v) ∈ L) :
    (L.foldl (fun acc p => acc.insert p.1 (F p.1 p.2)) m)[k]? = some (F k v) := by
  have he := Std.HashMap.insertMany_list_equiv_foldl (m := m)
    (l := L.map fun p => (p.1, F p.1 p.2))
  rw [List.foldl_map] at he
  rw [← he.getElem?_eq]
  exact Std.HashMap.getElem?_insertMany_list_of_mem BEq.rfl (List.pairwise_map.mpr hd)
    (List.mem_map.mpr ⟨_, hm, rfl⟩)

/-- Inserting the entries of a list into a map, each value rewritten by `F`, gives a key the map
    had or a key of the list. -/
theorem Std.HashMap.contains_foldl_insert (F : α → β → γ) (m : Std.HashMap α γ)
    (L : List (α × β)) (k : α) :
    (L.foldl (fun acc p => acc.insert p.1 (F p.1 p.2)) m).contains k =
      (m.contains k || (L.map Prod.fst).contains k) := by
  have he := Std.HashMap.insertMany_list_equiv_foldl (m := m)
    (l := L.map fun p => (p.1, F p.1 p.2))
  rw [List.foldl_map] at he
  rw [← he.contains_eq, Std.HashMap.contains_insertMany_list]
  simp [List.map_map, Function.comp_def]

/-- Rebuilding a map by inserting each entry with its value rewritten by `F` (which may read the
    key) gives each key the rewrite of its value. -/
theorem Std.HashMap.getElem?_fold_insert (m : Std.HashMap α β) (F : α → β → γ) (k : α) :
    (m.fold (fun acc l b => acc.insert l (F l b)) (∅ : Std.HashMap α γ))[k]? =
      m[k]?.map (F k) := by
  rw [Std.HashMap.fold_eq_foldl_toList]
  cases hm : m[k]? with
  | some v =>
    exact Std.HashMap.getElem?_foldl_insert_of_mem F ∅ m.distinct_keys_toList
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hm)
  | none =>
    refine (Std.HashMap.getElem?_foldl_insert_of_not_mem F ∅ ?_).trans (by simp)
    intro hmem
    obtain ⟨⟨k', g'⟩, hp, hpk⟩ := List.mem_map.mp hmem
    simp only at hpk
    subst hpk
    have := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
    rw [hm] at this
    cases this

omit [LawfulBEq α] [LawfulHashable α] in
/-- Looking up every item's key in a map that holds, under each key, an entry related by `R` to
    the item yields a list pointwise related to the items, with the same keys. -/
theorem Std.HashMap.rel₂_filterMap_get? (m : Std.HashMap α γ) (R : β → γ → Prop) :
    ∀ xs : List (α × β), (∀ x ∈ xs, ∃ g, m[x.1]? = some g ∧ R x.2 g) →
      List.Rel₂ (fun x y => x.1 = y.1 ∧ R x.2 y.2) xs
        (xs.filterMap fun x => Option.map (fun b => (x.1, b)) (m.get? x.1)) := by
  intro xs
  induction xs with
  | nil => intro _; exact List.Rel₂.nil
  | cons a as ih =>
    intro h
    obtain ⟨g, hg, hR⟩ := h a List.mem_cons_self
    rw [List.filterMap_cons]
    simp only [Std.HashMap.get?_eq_getElem?, hg, Option.map_some]
    exact List.Rel₂.cons ⟨rfl, hR⟩ (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

omit [LawfulHashable α] in
/-- A key's entry in the keyed list of a map's lookups is the map's entry at the key. -/
theorem Std.HashMap.get?_of_lookup_filterMap (m : Std.HashMap α γ) (k : α) (b : γ) :
    ∀ (L : List (α × β)),
      (L.filterMap fun x => Option.map (fun g => (x.1, g)) (m.get? x.1)).lookup k = some b →
      m.get? k = some b
  | [], h => by simp at h
  | x :: L, h => by
    rw [List.filterMap_cons] at h
    cases hx : m.get? x.1 with
    | none =>
      rw [hx] at h
      exact Std.HashMap.get?_of_lookup_filterMap m k b L h
    | some g =>
      rw [hx] at h
      simp only [Option.map_some, List.lookup_cons] at h
      split at h
      · rename_i heq
        have hk : k = x.1 := by simpa using heq
        subst hk
        simp only [Option.some.injEq] at h
        rw [hx, h]
      · exact Std.HashMap.get?_of_lookup_filterMap m k b L h

end FoldInsert

end -- public section
