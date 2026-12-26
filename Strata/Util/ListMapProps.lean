/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Util.ListMap
public import Strata.Util.ListUtils
import all Strata.Util.ListMap

/-!
# Properties of `ListMap` and `Map`

Lemmas about the two list-based map types, covering lookup, insertion,
removal/erasure and key/value membership.

## Key theorems

* `find?_mem_keys`, `find?_mem_values`, `find?_of_not_mem_values`
* `find?_iff_mem_keySet`, `keySet_nodup`
* `find?_insert_self`, `find?_insert_ne`, `find?_erase_self`, `find?_erase_ne`
* `Map.find?_filterMap_some`, `Map.find?_filterMap_none`, `Map.find?_filterMap_self` — lookups
  in a map built by `filterMap`
* `Map.find?_filter_key` — restricting a map to the keys satisfying a predicate keeps their
  lookups and drops the others
-/

public section

/-! ## `ListMap.toList` -/

/-- The empty map lists as the empty list. -/
@[simp] theorem ListMap.toList_empty : ListMap.toList ([] : ListMap α β) = [] := rfl

/-- Listing a map peels one entry at a time, so a literal map reduces to a
literal list. -/
@[simp] theorem ListMap.toList_cons (a : α × β) (m : ListMap α β) :
    ListMap.toList (a :: m) = a :: ListMap.toList m := rfl
open Std (ToFormat Format format)

theorem ListMap.keys_eq_map_fst (m : ListMap α β) : m.keys = m.map Prod.fst := by
  induction m with
  | nil => rfl
  | cons p t ih => cases p; simp [ListMap.keys, ih]

/-- The key of an entry of a map is a key of the map. -/
theorem ListMap.mem_keys_of_mem_toList {m : ListMap α β} {x : α} {t : β}
    (h : (x, t) ∈ m.toList) : x ∈ m.keys := by
  rw [ListMap.keys_eq_map_fst]
  exact List.mem_map.2 ⟨(x, t), h, rfl⟩

/-- Mapping over the values of a map keeps its keys. -/
theorem ListMap.keys_map_values {γ : Type _} (m : ListMap α β) (g : α × β → γ) :
    @ListMap.keys α γ (List.map (fun x => (x.fst, g x)) m) = m.keys := by
  have h := ListMap.keys_eq_map_fst (α := α) (β := γ) (List.map (fun x => (x.fst, g x)) m)
  rw [h, ListMap.keys_eq_map_fst m]
  exact List.map_map.trans rfl


theorem ListMap.values_eq_map_snd (m : ListMap α β) : m.values = m.map Prod.snd := by
  induction m with
  | nil => rfl
  | cons p t ih => cases p; simp [ListMap.values, ih]

/-- The key and the value at a position of a map are the two parts of its entry there. -/
theorem ListMap.keys_values_getElem?_of_toList {m : ListMap α β} {i : Nat} {x : α} {t : β}
    (h : m.toList[i]? = some (x, t)) : m.keys[i]? = some x ∧ m.values[i]? = some t := by
  rw [ListMap.keys_eq_map_fst, ListMap.values_eq_map_snd]
  show (List.map Prod.fst m.toList)[i]? = some x ∧ (List.map Prod.snd m.toList)[i]? = some t
  simp only [List.getElem?_map, h, Option.map_some, and_self]

/-- Mapping `g` over the values of a map maps it over its list of values. -/
theorem ListMap.values_map_snd {γ : Type _} (m : ListMap α β) (g : β → γ) :
    ListMap.values (List.map (fun p => (p.1, g p.2)) m) = m.values.map g := by
  induction m with
  | nil => rfl
  | cons p t ih => simp only [List.map_cons, ListMap.values, ih]


/-- Looking a key up after mapping the values maps the value found. -/
theorem ListMap.find?_map_snd {α β γ : Type _} [DecidableEq α] (m : ListMap α β) (g : β → γ)
    (x : α) : ListMap.find? (m.map fun q => (q.1, g q.2)) x = (ListMap.find? m x).map g := by
  induction m with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, ListMap.find?]
    split <;> simp_all

/-- Every value in a map has a key. -/
theorem ListMap.mem_values {α β : Type _} (m : ListMap α β) (c : β)
    (hc : c ∈ ListMap.values m) : ∃ a : α, (a, c) ∈ ListMap.toList m := by
  induction m with
  | nil => simp [ListMap.values] at hc
  | cons hd tl ih =>
    rw [show ListMap.values (hd :: tl) = hd.2 :: ListMap.values tl from rfl] at hc
    rcases List.mem_cons.mp hc with h | h
    · refine ⟨hd.1, ?_⟩; subst h; simp [ListMap.toList]
    · obtain ⟨a, ha⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem hd ha⟩

/-- `values` distributes over append. -/
theorem ListMap.values_append {α β : Type _} (m1 m2 : ListMap α β) :
    ListMap.values (m1 ++ m2) = ListMap.values m1 ++ ListMap.values m2 := by
  simp only [ListMap.values_eq_map_snd]
  exact List.map_append

/-- `values` of an append is the union of the two `values` lists. -/
theorem ListMap.mem_values_append {α β : Type _} (m1 m2 : ListMap α β) (b : β) :
    b ∈ ListMap.values (m1 ++ m2) ↔
      b ∈ ListMap.values m1 ∨ b ∈ ListMap.values m2 := by
  rw [ListMap.values_append, List.mem_append]

/-- Mapping a function that keeps each value adds no values. -/
theorem ListMap.mem_values_map_of_snd_eq {α β : Type _} (g : α × β → α × β)
    (hg : ∀ x, (g x).2 = x.2) (l : ListMap α β) (b : β)
    (hb : b ∈ ListMap.values (l.map g)) : b ∈ ListMap.values l := by
  simp only [ListMap.values_eq_map_snd (l.map g : ListMap α β), ListMap.values_eq_map_snd,
    List.map_map (l := l), List.mem_map (l := l), Function.comp_apply] at hb ⊢
  obtain ⟨x, hx, hxe⟩ := hb
  exact ⟨x, hx, by rw [← hg x]; exact hxe⟩

/-- Filtering only removes values. -/
theorem ListMap.mem_values_filter {α β : Type _} (q : α × β → Bool) (l : ListMap α β) (b : β)
    (hb : b ∈ ListMap.values (l.filter q)) : b ∈ ListMap.values l := by
  simp only [ListMap.values_eq_map_snd (l.filter q : ListMap α β), ListMap.values_eq_map_snd,
    List.mem_map, List.mem_map (l := l)] at hb ⊢
  obtain ⟨x, hx, hxe⟩ := hb
  exact ⟨x, (List.mem_filter.mp hx).1, hxe⟩

/-- Every value of `A.zip B` is in `B`. -/
theorem ListMap.mem_values_zip {α β : Type _} (A : List α) : ∀ (B : List β) (x : β),
    x ∈ ListMap.values (List.zip A B) → x ∈ B := by
  induction A with
  | nil => intro B x h; exact absurd h (by simp [ListMap.values])
  | cons a rest ih =>
    intro B x h
    match B with
    | [] => exact absurd h (by simp [ListMap.values])
    | b :: brest =>
      simp only [List.zip_cons_cons, ListMap.values, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (ih brest x h)

/-- Maps with equal keys and position-wise `R`-related values agree pointwise. -/
theorem ListMap.forall₂_pair_of_keys_values {α β : Type _} {R : β → β → Prop}
    (m mR : ListMap α β) (hkeys : ListMap.keys m = ListMap.keys mR)
    (hvals : List.Rel₂ R (ListMap.values m) (ListMap.values mR)) :
    List.Rel₂ (fun (q qR : α × β) => q.1 = qR.1 ∧ R q.2 qR.2) m mR := by
  induction m generalizing mR with
  | nil =>
    cases mR with
    | nil => exact List.Rel₂.nil
    | cons hdR tlR => exact absurd hkeys (by simp [ListMap.keys])
  | cons hd tl ih =>
    cases mR with
    | nil => exact absurd hkeys (by simp [ListMap.keys])
    | cons hdR tlR =>
      have hk : hd.1 = hdR.1 ∧ ListMap.keys tl = ListMap.keys tlR := by
        simpa only [show ListMap.keys (hd :: tl) = hd.1 :: ListMap.keys tl from rfl,
          show ListMap.keys (hdR :: tlR) = hdR.1 :: ListMap.keys tlR from rfl,
          List.cons.injEq] using hkeys
      rw [show ListMap.values (hd :: tl) = hd.2 :: ListMap.values tl from rfl,
        show ListMap.values (hdR :: tlR) = hdR.2 :: ListMap.values tlR from rfl] at hvals
      cases hvals with
      | cons hhd htl => exact List.Rel₂.cons ⟨hk.1, hhd⟩ (ih tlR hk.2 htl)

/-- Maps that agree pointwise (same key, `R`-related value at each position) have equal keys. -/
theorem ListMap.keys_eq_of_forall₂_pair {α β : Type _} {R : β → β → Prop}
    (m mR : ListMap α β)
    (h : List.Rel₂ (fun (q qR : α × β) => q.1 = qR.1 ∧ R q.2 qR.2) m mR) :
    ListMap.keys m = ListMap.keys mR := by
  induction h with
  | nil => rfl
  | @cons hd hdR tl tlR hhd _ ih =>
    show hd.1 :: ListMap.keys tl = hdR.1 :: ListMap.keys tlR
    rw [hhd.1, ih]

/-- Maps that agree pointwise (same key, `R`-related value at each position) have position-wise
    `R`-related values. -/
theorem ListMap.forall₂_values_of_forall₂_pair {α β : Type _} {R : β → β → Prop}
    (m mR : ListMap α β)
    (h : List.Rel₂ (fun (q qR : α × β) => q.1 = qR.1 ∧ R q.2 qR.2) m mR) :
    List.Rel₂ R (ListMap.values m) (ListMap.values mR) := by
  induction h with
  | nil => exact List.Rel₂.nil
  | @cons hd hdR tl tlR hhd _ ih =>
    show List.Rel₂ R (hd.2 :: ListMap.values tl) (hdR.2 :: ListMap.values tlR)
    exact List.Rel₂.cons hhd.2 ih

/-- Filtering by a key predicate preserves pointwise agreement (same key, `R`-related value at
    each position). -/
theorem ListMap.forall₂_pair_filter {α β : Type _} (R : β → β → Prop) (p : α → Bool)
    (m mR : ListMap α β)
    (h : List.Rel₂ (fun (q qR : α × β) => q.1 = qR.1 ∧ R q.2 qR.2) m mR) :
    List.Rel₂ (fun (q qR : α × β) => q.1 = qR.1 ∧ R q.2 qR.2)
      (m.filter (fun q => p q.1)) (mR.filter (fun q => p q.1)) := by
  induction h with
  | nil => exact List.Rel₂.nil
  | @cons a b l1 l2 hhd _ ih =>
    by_cases hp : p a.1 = true
    · have hpb : p b.1 = true := by rw [← hhd.1]; exact hp
      simp only [List.filter_cons, hp, hpb, ite_true]
      exact List.Rel₂.cons hhd ih
    · have hpa : p a.1 = false := by simpa using hp
      have hpb : p b.1 = false := by rw [← hhd.1]; exact hpa
      simp only [List.filter_cons, hpa, hpb]
      exact ih

/-- Renaming keys by one function preserves pointwise agreement (same key, `R`-related value
    at each position). -/
theorem ListMap.forall₂_pair_mapKeys {α α' β : Type _} (R : β → β → Prop) (g : α → α')
    (m mR : ListMap α β)
    (h : List.Rel₂ (fun (q qR : α × β) => q.1 = qR.1 ∧ R q.2 qR.2) m mR) :
    List.Rel₂ (fun (q qR : α' × β) => q.1 = qR.1 ∧ R q.2 qR.2)
      (m.map (fun q => (g q.1, q.2))) (mR.map (fun q => (g q.1, q.2))) := by
  induction h with
  | nil => exact List.Rel₂.nil
  | cons hhd _ ih =>
    refine List.Rel₂.cons ⟨?_, hhd.2⟩ ih
    simpa using congrArg g hhd.1

---------------------------------------------------------------------

/-- A key a map finds is paired in it with the value found. -/
theorem ListMap.mem_toList_of_find? {α β : Type _} [DecidableEq α] :
    ∀ {m : ListMap α β} {a : α} {b : β}, m.find? a = some b → (a, b) ∈ m.toList
  | [], _, _, h => by simp [ListMap.find?] at h
  | (k, v) :: m, a, b, h => by
    show (a, b) ∈ (k, v) :: (m : List (α × β))
    simp only [ListMap.find?] at h
    split at h
    · rename_i hk
      cases h
      subst hk
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_toList_of_find? h)

/-- The pair of a map at the position of a key. -/
theorem ListMap.toList_getElem?_of_keys {α β : Type _} {m : ListMap α β} {i : Nat} {x : α}
    (h : m.keys[i]? = some x) : ∃ t, m.toList[i]? = some (x, t) := by
  have h' : (m.toList.map Prod.fst)[i]? = some x := by rw [← h, ListMap.keys_eq_map_fst]; rfl
  rw [List.getElem?_map] at h'
  obtain ⟨⟨x', t⟩, hp, hx⟩ := Option.map_eq_some_iff.1 h'
  cases hx
  exact ⟨t, hp⟩

/-- The pair of a map at the position of a value. -/
theorem ListMap.toList_getElem?_of_values {α β : Type _} {m : ListMap α β} {i : Nat} {t : β}
    (h : m.values[i]? = some t) : ∃ x, m.toList[i]? = some (x, t) := by
  have h' : (m.toList.map Prod.snd)[i]? = some t := by
    rw [← h, ListMap.values_eq_map_snd]; rfl
  rw [List.getElem?_map] at h'
  obtain ⟨⟨x, t'⟩, hp, ht⟩ := Option.map_eq_some_iff.1 h'
  cases ht
  exact ⟨x, hp⟩

/-- In a `ListMap` with distinct keys, the value at a position is the one found for its key. -/
theorem ListMap.find?_of_toList_getElem? {α β : Type _} [DecidableEq α] {m : ListMap α β}
    (hnd : (ListMap.keys m).Nodup) {i : Nat} {a : α} {b : β}
    (h : m.toList[i]? = some (a, b)) : m.find? a = some b := by
  induction m generalizing i with
  | nil => simp [ListMap.toList] at h
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    simp only [ListMap.keys, List.nodup_cons] at hnd
    simp only [ListMap.find?]
    cases i with
    | zero =>
      simp only [ListMap.toList, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | succ i =>
      have h' : (ListMap.toList tl)[i]? = some (a, b) := by
        simpa [ListMap.toList] using h
      have hak : k ≠ a := by
        rintro rfl
        exact hnd.1 (ListMap.mem_keys_of_mem_toList (List.mem_of_getElem? h'))
      simp only [hak, ↓reduceIte]
      exact ih hnd.2 h'

theorem ListMap.find?_mem_keys [DecidableEq α] (m : ListMap α β)
  (h : ListMap.find? m k = some v) :
  k ∈ ListMap.keys m := by
  induction m with
  | nil => simp_all [ListMap.find?]
  | cons head tail ih =>
    simp only [find?] at h
    split at h
    · -- Case: head.fst = k
      simp [ListMap.keys]; simp_all
    · -- Case: head.fst ≠ k
      simp only [keys, List.mem_cons]; right; exact ih h


theorem ListMap.find?_mem_values [DecidableEq α] (m : ListMap α β)
  (h : ListMap.find? m k = some v) :
  v ∈ ListMap.values m := by
  induction m with
  | nil => simp [ListMap.find?] at h
  | cons head tail ih =>
    simp only [find?] at h
    split at h
    · -- Case: head.fst = k
      simp [ListMap.values]; simp_all
    · -- Case: head.fst ≠ k
      simp only [values, List.mem_cons]; right; exact ih h


theorem ListMap.find?_of_not_mem_values [DecidableEq α] (S : ListMap α β)
  (h1 : ListMap.find? S i = none) : i ∉ ListMap.keys S := by
  induction S with
  | nil => simp [ListMap.keys]
  | cons head tail ih =>
    obtain ⟨k, v⟩ := head
    simp only [ListMap.find?] at h1
    split at h1
    · exact absurd h1 (by simp)
    · rename_i hne
      simp only [ListMap.keys, List.mem_cons, not_or]
      exact ⟨fun a => hne a.symm, ih h1⟩
  done


@[simp]
theorem ListMap.keys.length :
  (ListMap.keys ls).length = ls.length := by
  induction ls <;> simp [keys]
  case cons h t ih => assumption

/-- Extracting values preserves a list map's length. -/
theorem ListMap.values_length (m : ListMap α β) :
    (ListMap.values m).length = m.length := by
  induction m with
  | nil => rfl
  | cons hd tl ih => simp only [ListMap.values, List.length_cons, ih]

/-- Pairing a map's keys with as many values gives a map with those keys and those values. -/
theorem listMap_keys_zip_values {α β : Type _} (m : ListMap α β) (vs : List β)
    (h : m.values.length = vs.length) :
    ListMap.keys (m.keys.zip vs) = m.keys ∧ ListMap.values (m.keys.zip vs) = vs := by
  have hk : m.keys.length = m.length := ListMap.keys.length
  have hv : m.values.length = m.length := ListMap.values_length m
  have hle : m.keys.length ≤ vs.length := by omega
  have hge : vs.length ≤ m.keys.length := by omega
  exact ⟨by rw [ListMap.keys_eq_map_fst (m.keys.zip vs : ListMap α β), List.map_fst_zip hle],
    by rw [ListMap.values_eq_map_snd (m.keys.zip vs : ListMap α β), List.map_snd_zip hge]⟩

/-- A key's value in `m.keys.zip vs` is related to its value in `m` when the values of `m` are
    related pointwise to `vs`. -/
theorem ListMap.find?_zip_of_rel₂ {α β γ : Type} [DecidableEq α] {R : β → γ → Prop} :
    ∀ (m : ListMap α β) (vs : List γ), List.Rel₂ R m.values vs →
      ∀ x v', ListMap.find? (m.keys.zip vs) x = some v' → ∃ v, m.find? x = some v ∧ R v v'
  | [], _, _, _, _, hfind => by simp [ListMap.keys, ListMap.find?] at hfind
  | (k, v) :: m, vs, hrel, x, v', hfind => by
    simp only [ListMap.values] at hrel
    cases hrel with
    | cons hhd htl =>
      simp only [ListMap.keys, List.zip_cons_cons, ListMap.find?] at hfind ⊢
      split at hfind
      · rename_i hk
        simp only [Option.some.injEq] at hfind
        subst hfind
        exact ⟨v, by simp [hk], hhd⟩
      · rename_i hk
        simp only [hk, ite_false]
        exact find?_zip_of_rel₂ m _ htl x v' hfind

/-- `ListMap.find?` is `List.lookup`. -/
theorem ListMap.find?_eq_lookup {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α] :
    ∀ (m : ListMap α β) (a : α), m.find? a = m.toList.lookup a
  | [], _ => rfl
  | (k, v) :: m, a => by
    simp only [ListMap.find?, ListMap.toList, List.lookup_cons]
    by_cases h : k = a
    · subst h; simp
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), beq_false_of_ne (Ne.symm h)]
      exact ListMap.find?_eq_lookup m a

/-- A binding found by `ListMap.findWithIdx?` is in the map. -/
theorem ListMap.mem_of_findWithIdx? [DecidableEq α] {m : ListMap α β} {a : α} {j : Nat} {b : β}
    (h : m.findWithIdx? a = some (j, b)) : (a, b) ∈ m.toList := by
  unfold ListMap.findWithIdx? at h
  generalize 0 = i at h
  induction m generalizing i with
  | nil => cases h
  | cons p m ih =>
    obtain ⟨a', c⟩ := p
    simp only [ListMap.findWithIdx?.go] at h
    split at h
    · cases h; subst_vars; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ h)

end

public section
open Std (ToFormat Format format)

theorem Map.keys_eq_map_fst (m : Map α β) : m.keys = m.map Prod.fst := by
  induction m with
  | nil => rfl
  | cons p m ih => cases p; simp [Map.keys, ih]


private theorem Map.keySet.go_not_mem_of_find_none [DecidableEq α] (m : List (α × β)) (k : α)
    (h : Map.find? m k = none) : k ∉ (Map.keySet.go m).map Prod.fst := by
  induction m with
  | nil => simp [Map.keySet.go]
  | cons p rest ih =>
    simp only [Map.find?] at h
    split at h
    · simp at h
    · rename_i h_ne
      simp only [Map.keySet.go]
      split
      · simp only [List.map_cons, List.mem_cons]
        intro h_mem
        cases h_mem with
        | inl h_eq => exact absurd h_eq.symm h_ne
        | inr h_rest => exact absurd h_rest (ih h)
      · exact ih h


private theorem Map.keySet.go_nodup [DecidableEq α] (m : List (α × β)) :
    List.Nodup (Map.keySet.go m |>.map Prod.fst) := by
  induction m with
  | nil => exact List.nodup_nil
  | cons p rest ih =>
    simp only [Map.keySet.go]
    split
    · rename_i h_none
      simp only [List.map_cons]
      exact List.nodup_cons.mpr ⟨go_not_mem_of_find_none rest p.fst h_none, ih⟩
    · exact ih


theorem Map.keySet_nodup [DecidableEq α] (m : Map α β) :
    List.Nodup (m.keySet.map Prod.fst) :=
  Map.keySet.go_nodup m.reverse


theorem Map.find?_append [DecidableEq α] (l₁ l₂ : List (α × β)) (x : α) :
    Map.find? (l₁ ++ l₂) x = match Map.find? l₁ x with
      | some v => some v
      | none => Map.find? l₂ x := by
  induction l₁ with
  | nil => simp [Map.find?]
  | cons p rest ih =>
    simp only [List.cons_append, Map.find?]
    split
    · rfl
    · exact ih


/-- Looking up in a concatenated map searches the first then the second. -/
theorem Map.find?_map_append [DecidableEq α] (l₁ l₂ : Map α β) (x : α) :
    Map.find? (l₁ ++ l₂) x = match Map.find? l₁ x with
      | some v => some v
      | none => Map.find? l₂ x := Map.find?_append l₁ l₂ x


private theorem Map.find?_none_of_reverse_none [DecidableEq α] (m : List (α × β)) (x : α)
    (h : Map.find? m x = none) : Map.find? m.reverse x = none := by
  induction m with
  | nil => simp [Map.find?]
  | cons p rest ih =>
    simp only [List.reverse_cons, Map.find?_append]
    simp only [Map.find?] at h
    split at h
    · exact absurd h (by simp)
    · rename_i h_ne
      rw [ih h]
      simp only [Map.find?]
      split
      · rename_i h_eq; exact absurd h_eq h_ne
      · rfl


theorem Map.find?_none_iff_reverse_none [DecidableEq α] (m : List (α × β)) (x : α) :
    Map.find? m x = none ↔ Map.find? m.reverse x = none := by
  constructor
  · exact Map.find?_none_of_reverse_none m x
  · intro h
    have h_rr : m = m.reverse.reverse := (List.reverse_reverse m).symm
    rw [h_rr]
    exact Map.find?_none_of_reverse_none m.reverse x h


private theorem Map.keySet.go_find_rev_iff [DecidableEq α] (m : List (α × β)) (x : α) (v : β) :
    Map.find? m.reverse x = some v ↔ (x, v) ∈ Map.keySet.go m := by
  induction m with
  | nil => simp [Map.keySet.go, Map.find?]
  | cons p rest ih =>
    simp only [List.reverse_cons, Map.keySet.go]
    split
    · rename_i h_none
      rw [Map.find?_append]
      cases h_find_rev : Map.find? rest.reverse x with
      | some w =>
        simp only
        constructor
        · intro h_eq
          injection h_eq with h_wv
          exact List.mem_cons.mpr (Or.inr (ih.mp (h_wv ▸ h_find_rev)))
        · intro h_mem
          cases List.mem_cons.mp h_mem with
          | inl h_eq =>
            have h_xeq : x = p.fst := congrArg Prod.fst h_eq
            rw [h_xeq] at h_find_rev
            have h_none_rev := Map.find?_none_of_reverse_none rest p.fst h_none
            rw [h_none_rev] at h_find_rev
            exact absurd h_find_rev (by simp)
          | inr h_rest =>
            have h_rv := ih.mpr h_rest
            rw [h_rv] at h_find_rev
            injection h_find_rev with h_wv
            subst h_wv; rfl
      | none =>
        simp only [Map.find?]
        split
        · rename_i h_eq
          constructor
          · intro h_val; injection h_val with h_vs
            exact List.mem_cons.mpr (Or.inl (by rw [h_eq, h_vs]))
          · intro h_mem
            cases List.mem_cons.mp h_mem with
            | inl h_peq => exact congrArg some (congrArg Prod.snd h_peq).symm
            | inr h_rest =>
              have h_rv := ih.mpr h_rest
              rw [h_rv] at h_find_rev
              exact absurd h_find_rev (by simp)
        · rename_i h_ne
          constructor
          · intro h_abs; exact absurd h_abs (by simp)
          · intro h_mem
            cases List.mem_cons.mp h_mem with
            | inl h_peq => exact absurd (congrArg Prod.fst h_peq).symm h_ne
            | inr h_rest =>
              have h_rv := ih.mpr h_rest
              rw [h_rv] at h_find_rev
              exact absurd h_find_rev (by simp)
    · rename_i h_some
      rw [Map.find?_append]
      cases h_find_rev : Map.find? rest.reverse x with
      | some w =>
        simp only []
        constructor
        · intro h_eq; injection h_eq with h_wv; exact ih.mp (h_wv ▸ h_find_rev)
        · intro h_mem
          have h_rv := ih.mpr h_mem
          rw [h_rv] at h_find_rev
          injection h_find_rev with h_wv
          subst h_wv; rfl
      | none =>
        simp only [Map.find?]
        constructor
        · intro h_find_p
          split at h_find_p
          · rename_i h_eq
            have h_rest_none := (Map.find?_none_iff_reverse_none rest x).mpr h_find_rev
            rw [← h_eq] at h_rest_none
            exact absurd h_rest_none h_some
          · exact absurd h_find_p (by simp)
        · intro h_mem
          exact absurd (ih.mpr h_mem) (by rw [h_find_rev]; simp)


theorem Map.find?_iff_mem_keySet [DecidableEq α] (m : Map α β) (x : α) (v : β) :
    Map.find? m x = some v ↔ (x, v) ∈ m.keySet := by
  unfold Map.keySet
  have h_rr : m.reverse.reverse = m := List.reverse_reverse m
  conv => lhs; rw [show m = m.reverse.reverse from h_rr.symm]
  exact Map.keySet.go_find_rev_iff m.reverse x v


/-- `Map.find?` returning `some v` implies `(x, v)` is a member of the map (as a list). -/
theorem Map.find?_mem [DecidableEq α] (m : Map α β) (x : α) (v : β)
    (h : Map.find? m x = some v) : List.Mem (x, v) m := by
  induction m with
  | nil => simp [Map.find?] at h
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [Map.find?] at h
    split at h
    · injection h with h; subst h; rename_i heq; subst heq; exact List.Mem.head _
    · exact List.Mem.tail _ (ih h)


theorem Map.findNone_eq_notmem_mapfst {m: Map α β} [DecidableEq α]: ¬ a ∈ List.map Prod.fst m ↔ Map.find? m a = none := by
  induction m with
  | nil => simp [Map.find?]
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    simp only [Map.find?, List.map_cons, List.mem_cons, not_or]
    split
    · rename_i h
      subst h
      simp
    · rename_i h
      rw [← ih]
      exact ⟨fun H => H.2, fun H => ⟨fun e => h e.symm, H⟩⟩


theorem Map.find?_keySet [DecidableEq α] (m : Map α β) (k : α) :
    Map.find? m.keySet k = Map.find? m k := by
  cases h : Map.find? m k with
  | none =>
    cases h_ks : Map.find? m.keySet k with
    | none => rfl
    | some w =>
      have h_mem := Map.find?_mem m.keySet k w h_ks
      have h_find := (Map.find?_iff_mem_keySet m k w).mpr h_mem
      rw [h_find] at h
      exact absurd h (by simp)
  | some v =>
    have h_mem := (Map.find?_iff_mem_keySet m k v).mp h
    cases h_ks : Map.find? m.keySet k with
    | none =>
      have h_not_mem := Map.findNone_eq_notmem_mapfst.mpr h_ks
      exact absurd (List.mem_map_of_mem (f := Prod.fst) h_mem) h_not_mem
    | some w =>
      have h_mem_w := Map.find?_mem m.keySet k w h_ks
      have h_find_w := (Map.find?_iff_mem_keySet m k w).mpr h_mem_w
      rw [h] at h_find_w; injection h_find_w with h_vw; subst h_vw; rfl


---------------------------------------------------------------------

theorem Map_find?_some_mem_values {α β} [DecidableEq α] (m : Map α β) (k : α) (v : β)
    (h : Map.find? m k = some v) : v ∈ m.map Prod.snd := by
  induction m with
  | nil => simp [Map.find?] at h
  | cons p m ih =>
    obtain ⟨a, b⟩ := p
    simp only [Map.find?] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp
    · exact List.mem_cons_of_mem _ (ih h)


theorem Map_find?_ne_none_of_mem_keys {α β} [DecidableEq α] (m : Map α β) (y : α)
    (h : y ∈ m.keys) : Map.find? m y ≠ none := by
  induction m with
  | nil => simp [Map.keys] at h
  | cons p m ih =>
    obtain ⟨a, b⟩ := p
    simp only [Map.keys, List.mem_cons] at h
    simp only [Map.find?]
    split
    · simp
    · rename_i hne
      rcases h with rfl | h
      · exact absurd rfl hne
      · exact ih h


theorem Map.find?_mem_keys [DecidableEq α] (m : Map α β)
  (h : Map.find? m k = some v) :
  k ∈ Map.keys m := by
  induction m with
  | nil => simp_all [Map.find?]
  | cons head tail ih =>
    simp only [find?] at h
    split at h
    · -- Case: head.fst = k
      simp [Map.keys]; simp_all
    · -- Case: head.fst ≠ k
      simp only [keys, List.mem_cons]; right; exact ih h


theorem Map.find?_mem_values [DecidableEq α] (m : Map α β)
  (h : Map.find? m k = some v) :
  v ∈ Map.values m := by
  induction m with
  | nil => simp [Map.find?] at h
  | cons head tail ih =>
    simp only [find?] at h
    split at h
    · -- Case: head.fst = k
      simp [Map.values]; simp_all
    · -- Case: head.fst ≠ k
      simp only [values, List.mem_cons]; right; exact ih h


theorem Map.find?_of_not_mem_values [DecidableEq α] (S : Map α β)
  (h1 : Map.find? S i = none) : i ∉ Map.keys S := by
  induction S with
  | nil => simp [Map.keys]
  | cons head tail ih =>
    obtain ⟨k, v⟩ := head
    simp only [Map.find?] at h1
    split at h1
    · exact absurd h1 (by simp)
    · rename_i hne
      simp only [Map.keys, List.mem_cons, not_or]
      exact ⟨fun a => hne a.symm, ih h1⟩
  done


/-- Looking a key up in the map pairing each element of `L` with its image under `f` gives the
    image of the key, and some image when the key is in `L`. -/
theorem Map.find?_map_pair {α β : Type} [DecidableEq α] (f : α → β) :
    ∀ (L : List α) (k : α), (k ∈ L → Map.find? (L.map fun x => (x, f x)) k = some (f k)) ∧
      ∀ v, Map.find? (L.map fun x => (x, f x)) k = some v → v = f k
  | [], _ => ⟨nofun, nofun⟩
  | a :: L, k => by
    by_cases h : a = k
    · subst h; simp [Map.find?]
    · simp only [List.map_cons, Map.find?, h, ite_false, List.mem_cons]
      exact ⟨fun hk => (find?_map_pair f L k).1 (hk.resolve_left (Ne.symm h)),
        (find?_map_pair f L k).2⟩

theorem Map.find?_fmap [DecidableEq α] (m : Map α β) (f : β → γ) (k : α) :
    Map.find? (m.fmap f) k = (Map.find? m k).map f := by
  induction m with
  | nil => simp [Map.find?, Map.fmap]
  | cons head tail ih =>
    simp only [Map.fmap, List.map, Map.find?]
    split
    · simp_all
    · exact ih


@[simp]
theorem Map.keys.length :
  (Map.keys ls).length = ls.length := by
  induction ls <;> simp [keys]
  case cons h t ih => assumption


theorem Map.mem_keys_of_mem_keys_remove [DecidableEq α] (m : Map α β) (k1 k2 : α)
  (h : k2 ∈ (Map.remove m k1).keys) : k2 ∈ m.keys := by
  induction m
  case nil => simp_all [Map.keys, Map.remove]
  case cons head tail tail_ih =>
    by_cases h_id_head : head.fst = k1
    case pos =>
      simp_all [Map.remove, Map.keys]
    case neg =>
      simp_all [Map.remove, Map.keys]
      cases h <;> try simp_all


/-! Equations for `Map.remove`, `Map.erase` and `Map.insert` on a cons cell,
one per outcome of the key comparison. Rewriting with these avoids `split`ting
the `if` in the definitions, whose `else` branch is a `List` rather than a
`Map` and so does not type-check at the transparency `split`/`simp` use. -/

/-- Removing a key from a cons cell whose head key equals it drops the head,
leaving the tail. -/
theorem Map.remove_cons_of_eq [DecidableEq α] {a a' : α} {b : β} {m : List (α × β)}
    (h : a = a') : Map.remove ((a, b) :: m) a' = m := by
  grind [Map.remove]

/-- Removing a key from a cons cell whose head key differs keeps the head and
recurses into the tail. -/
theorem Map.remove_cons_of_ne [DecidableEq α] {a a' : α} {b : β} {m : List (α × β)}
    (h : a ≠ a') : Map.remove ((a, b) :: m) a' = (a, b) :: Map.remove m a' := by
  grind [Map.remove]

/-- Erasing a key from a cons cell whose head key equals it drops the head and
continues erasing in the tail. -/
theorem Map.erase_cons_of_eq [DecidableEq α] {a a' : α} {b : β} {m : List (α × β)}
    (h : a = a') : Map.erase ((a, b) :: m) a' = Map.erase m a' := by
  grind [Map.erase]

/-- Erasing a key from a cons cell whose head key differs keeps the head and
recurses into the tail. -/
theorem Map.erase_cons_of_ne [DecidableEq α] {a a' : α} {b : β} {m : List (α × β)}
    (h : a ≠ a') : Map.erase ((a, b) :: m) a' = (a, b) :: Map.erase m a' := by
  grind [Map.erase]

/-- Inserting at a key that equals the head key overwrites the head's value in
place. -/
theorem Map.insert_cons_of_eq [DecidableEq α] {a a' : α} {b b' : β} {m : List (α × β)}
    (h : a = a') : Map.insert ((a, b) :: m) a' b' = (a', b') :: m := by
  grind [Map.insert]

/-- Inserting at a key that differs from the head key keeps the head and
recurses into the tail. -/
theorem Map.insert_cons_of_ne [DecidableEq α] {a a' : α} {b b' : β} {m : List (α × β)}
    (h : a ≠ a') : Map.insert ((a, b) :: m) a' b' = (a, b) :: Map.insert m a' b' := by
  grind [Map.insert]


theorem Map.mem_keys_remove_of_ne [DecidableEq α] (m : Map α β) (k a : α)
    (h_mem : a ∈ Map.keys m) (h_ne : a ≠ k) :
    a ∈ Map.keys (Map.remove m k) := by
  induction m with
  | nil => simp [Map.keys] at h_mem
  | cons hd tl ih =>
    obtain ⟨fst, snd⟩ := hd
    simp only [keys, List.mem_cons] at h_mem
    by_cases h : fst = k
    · rw [Map.remove_cons_of_eq h]
      rcases h_mem with rfl | h_mem
      · exact absurd h h_ne
      · exact h_mem
    · rw [Map.remove_cons_of_ne h]
      simp only [keys, List.mem_cons]
      rcases h_mem with rfl | h_mem
      · exact .inl rfl
      · exact .inr (ih h_mem)

theorem Map.mem_values_of_mem_keys_remove [DecidableEq α] (m : Map α β) (k : α) (v : β)
  (h : v ∈ (Map.remove m k).values) : v ∈ m.values := by
  induction m
  case nil => simp_all [Map.values, Map.remove]
  case cons head tail tail_ih =>
    by_cases h_id_head : head.fst = k
    case pos =>
      simp_all [Map.remove, Map.values]
    case neg =>
      simp_all [Map.remove, Map.values]
      cases h <;> try simp_all


theorem Map.insert_keys [DecidableEq α] (m : Map α β) :
  (Map.insert m key val).keys ⊆ key :: Map.keys m := by
  induction m
  case nil => simp_all [Map.insert, Map.keys]
  case cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    by_cases h : a = key
    · rw [Map.insert_cons_of_eq h]
      simp_all [Map.keys]
    · rw [Map.insert_cons_of_ne h]
      simp_all [Map.keys]
      grind
  done


theorem Map.insert_values [DecidableEq α] (m : Map α β) :
  (Map.insert m key val).values ⊆ val :: Map.values m := by
  induction m
  case nil => simp_all [Map.insert, Map.values]
  case cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    by_cases h : a = key
    · rw [Map.insert_cons_of_eq h]
      simp_all [Map.values]
    · rw [Map.insert_cons_of_ne h]
      simp_all [Map.values]
      grind
  done


/-- If `Map.find?` returns `some e`, there is an index `i` where the key
lives and no earlier entry has the same key. -/
theorem Map.find?_index [DecidableEq α] {m : Map α β} {a : α} {b : β}
    (h : Map.find? m a = some b)
    : ∃ (i : Nat), (m.map Prod.fst)[i]? = some a
        ∧ (m.map Prod.snd)[i]? = some b
        ∧ ∀ j < i, (m.map Prod.fst)[j]? ≠ some a := by
  induction m with
  | nil => simp [Map.find?] at h
  | cons p rest ih =>
    simp only [Map.find?] at h
    split at h
    · rename_i heq
      cases h
      exact ⟨0, by simp [heq], by simp, fun j hj => by omega⟩
    · rename_i hne
      obtain ⟨i, hk, hv, hfirst⟩ := ih h
      refine ⟨i + 1, by simpa using hk, by simpa using hv, fun j hj => ?_⟩
      cases j with
      | zero => simp only [List.map_cons, List.length_cons, List.length_map, Nat.zero_lt_succ, getElem?_pos,
    List.getElem_cons_zero, ne_eq, Option.some.injEq]; exact hne
      | succ n => simpa using hfirst n (by omega)


/-- If `find?` succeeds on `m` at key `a`, and `cs` has the same length as `m`,
then `find?` on `m.map fst |>.zip cs` also succeeds, and the values come from
the same index. -/
theorem Map.find?_zip [DecidableEq α] {m : Map α β} {a : α} {b : β}
    {cs : List γ}
    (h : Map.find? m a = some b) (hlen : cs.length = m.length)
    : ∃ (c : γ) (i : Nat), Map.find? ((m.map Prod.fst).zip cs) a = some c
           ∧ (m.map Prod.snd)[i]? = some b
           ∧ cs[i]? = some c := by
  induction m generalizing cs with
  | nil => simp [Map.find?] at h
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      simp only [Map.find?] at h
      have hlen' : cs'.length = rest.length := by simpa using hlen
      split at h <;> rename_i heq
      · cases h
        refine ⟨c, 0, ?_, by simp, by simp⟩
        simp [Map.find?, heq]
      · obtain ⟨c', i, hfind, hsnd, hcs⟩ := ih h hlen'
        refine ⟨c', i + 1, ?_, by simpa using hsnd, by simpa using hcs⟩
        simp [Map.find?, heq, hfind]

/-- Every key of a zip of equal-length lists is found in it. -/
theorem Map.find?_zip_isSome [DecidableEq α] :
    ∀ (ks : List α) (vs : List β), ks.length = vs.length → ∀ x ∈ ks,
      (Map.find? (ks.zip vs) x).isSome := by
  intro ks
  induction ks with
  | nil => intro _ _ x hx; cases hx
  | cons k ks ih =>
    intro vs hl x hx
    cases vs with
    | nil => cases hl
    | cons v vs =>
      simp only [List.zip_cons_cons, Map.find?]
      split
      · rfl
      · rename_i hne
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd rfl hne
        · exact ih vs hl x hx

/-- What a zip of lists maps a key to is among its values. -/
theorem Map.find?_zip_mem [DecidableEq α] :
    ∀ (ks : List α) (vs : List β) x r, Map.find? (ks.zip vs) x = some r → r ∈ vs := by
  intro ks
  induction ks with
  | nil => intro _ _ _ h; cases h
  | cons k ks ih =>
    intro vs x r h
    cases vs with
    | nil => cases h
    | cons v vs =>
      simp only [List.zip_cons_cons, Map.find?] at h
      split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih vs x r h)

/-- A key not among the keys of a zip is not found. -/
theorem Map.find?_zip_of_not_mem {α β : Type _} [DecidableEq α] :
    ∀ (ks : List α) (vs : List β) {a : α}, a ∉ ks → Map.find? (ks.zip vs) a = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | k :: ks, v :: vs, a, ha => by
    show Map.find? ((k, v) :: ks.zip vs) a = none
    simp only [List.mem_cons, not_or] at ha
    simp only [Map.find?, Ne.symm ha.1, ↓reduceIte]
    exact find?_zip_of_not_mem ks vs ha.2

/-- In a zip of distinct keys with at least as many values, the value of the key at position `i`
    is the value at position `i`. -/
theorem Map.find?_zip_getElem? {α β : Type _} [DecidableEq α] :
    ∀ (ks : List α) (vs : List β), ks.Nodup → ks.length ≤ vs.length →
      ∀ {i : Nat} {a : α}, ks[i]? = some a → ∃ v, vs[i]? = some v ∧ Map.find? (ks.zip vs) a = some v
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | k :: ks, v :: vs, hnd, hl, i, a, h => by
    rw [List.nodup_cons] at hnd
    show ∃ w, (v :: vs)[i]? = some w ∧ Map.find? ((k, v) :: ks.zip vs) a = some w
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨v, rfl, by simp [Map.find?]⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h ⊢
      have hka : k ≠ a := fun e => hnd.1 (e ▸ List.mem_of_getElem? h)
      simp only [Map.find?, hka, ↓reduceIte]
      exact find?_zip_getElem? ks vs hnd.2 (by simpa using hl) h

/-- In a zip of distinct keys with at least as many values, a key is found at its position. -/
theorem Map.find?_zip_of_mem {α β : Type _} [DecidableEq α] {ks : List α} {vs : List β}
    (hnd : ks.Nodup) (hl : ks.length ≤ vs.length) {a : α} (ha : a ∈ ks) :
    ∃ (i : Nat) (v : β), ks[i]? = some a ∧ vs[i]? = some v ∧ Map.find? (ks.zip vs) a = some v := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨v, hv, hf⟩ := Map.find?_zip_getElem? ks vs hnd hl hi
  exact ⟨i, v, hi, hv, hf⟩

/-- A key of a binding in a list is found in it. -/
theorem Map.find?_isSome_of_mem [DecidableEq α] {x : α} {r : β} :
    ∀ (l : List (α × β)), (x, r) ∈ l → (Map.find? l x).isSome := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons p l ih =>
    intro h
    obtain ⟨a, b⟩ := p
    simp only [Map.find?]
    split
    · rfl
    · rcases List.mem_cons.mp h with h | h
      · cases h; contradiction
      · exact ih h

/-- `Map.erase` on a key not in the map is identity. -/
theorem Map.erase_of_find?_none [DecidableEq α]
    (m : Map α β) (x : α) (h : Map.find? m x = none) :
    Map.erase m x = m := by
  induction m with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [Map.find?] at h; split at h
    · simp at h
    · rename_i h_ne
      rw [Map.erase_cons_of_ne h_ne]
      exact congrArg ((a, b) :: ·) (ih h)


/-- `Map.erase` on a singleton appended at the end removes exactly that entry. -/
theorem Map.erase_append_singleton [DecidableEq α]
    (m : Map α β) (x : α) (v : β) (h : Map.find? m x = none) :
    Map.erase (List.append m [(x, v)]) x = m := by
  induction m with
  | nil => exact Map.erase_cons_of_eq rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [Map.find?] at h; split at h
    · simp at h
    · rename_i h_ne
      show Map.erase ((a, b) :: (List.append ps [(x, v)])) x = (a, b) :: ps
      rw [Map.erase_cons_of_ne h_ne]
      exact congrArg ((a, b) :: ·) (ih h)


/-- `Map.find?` on a map appended with a singleton map: either the new entry
    is found, or the result is the same as looking up in the original map. -/
theorem Map.find?_append_singleton [DecidableEq α]
    (m m' : Map α β) (x : α) (v : β) (y : α)
    (hm' : m' = [(x, v)]) :
    Map.find? (m ++ m') y = some v ∧ y = x ∨
    Map.find? (m ++ m') y = Map.find? m y := by
  unfold Map;
  unfold instHAppendMap
  subst hm'
  induction m with
  | nil =>
    simp only [Map.find?, List.append]
    by_cases h : x = y
    · grind
    · right; simp [h]
  | cons p m' ih =>
    obtain ⟨a, b⟩ := p
    simp only [Map.find?, List.append]
    by_cases h : a = y
    · right; simp [h]
    · simp only [h, ↓reduceIte]; exact ih


/-- When `x` is not in the map, `Map.insert` appends `(x, v)` at the end. -/
theorem Map.insert_fresh_eq_append [DecidableEq α]
    (m : Map α β) (x : α) (v : β) (h : Map.find? m x = none) :
    Map.insert m x v = List.append m [(x, v)] := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    simp only [Map.find?] at h
    split at h
    · exact absurd h (by simp)
    · rename_i h_ne
      show (if a = x then (x, v) :: tl else (a, b) :: Map.insert tl x v) =
           (a, b) :: List.append tl [(x, v)]
      rw [ite_eq_right h_ne]
      congr 1
      exact ih h


/-- After erasing key `x`, looking up `x` returns `none`. -/
theorem Map.find?_erase_self [DecidableEq α]
    (m : Map α β) (x : α) :
    Map.find? (Map.erase m x) x = none := by
  induction m with
  | nil => simp [Map.erase, Map.find?]
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = x
    · rw [Map.erase_cons_of_eq h]; exact ih
    · rw [Map.erase_cons_of_ne h]; simp only [Map.find?]; split
      · rename_i h_eq; exact absurd h_eq h
      · exact ih


/-- Erasing key `x` does not affect lookups for a different key `y ≠ x`. -/
theorem Map.find?_erase_ne [DecidableEq α]
    (m : Map α β) (x y : α) (h_ne : y ≠ x) :
    Map.find? (Map.erase m x) y = Map.find? m y := by
  induction m with
  | nil => simp [Map.erase, Map.find?]
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    by_cases h_eq : a = x
    · rw [Map.erase_cons_of_eq h_eq]; simp only [Map.find?]; split
      · rename_i h_py; exact absurd (h_eq ▸ h_py.symm) h_ne
      · exact ih
    · rw [Map.erase_cons_of_ne h_eq]; simp only [Map.find?]; split
      · rfl
      · exact ih


/-- Values of a `zipWith Prod.mk` are the second list, truncated to the first list's length. -/
theorem Map.values_zipWith_eq_take (as : List α) (bs : List β) :
    Map.values (List.zipWith Prod.mk as bs) = bs.take as.length := by
  induction as generalizing bs with
  | nil => simp [Map.values]
  | cons a as' ih =>
    match bs with
    | [] => simp [Map.values, List.zipWith]
    | b :: bs' => simp only [List.zipWith, values, List.length_cons, List.take_succ_cons, List.cons.injEq, true_and]; exact ih bs'


/-- Removing key `k` does not affect lookups for a different key `a ≠ k`. -/
theorem Map.find?_remove_ne [DecidableEq α]
    (m : Map α β) (k a : α) (h_ne : a ≠ k) :
    Map.find? (Map.remove m k) a = Map.find? m a := by
  induction m with
  | nil => rfl
  | cons xv rest ih =>
    obtain ⟨x, v⟩ := xv
    simp only [Map.remove]
    by_cases h_xk : x = k
    · simp only [h_xk, ↓reduceIte]
      simp only [Map.find?, show k ≠ a from Ne.symm h_ne, ↓reduceIte]
    · simp only [h_xk, ↓reduceIte, Map.find?]
      grind


/-- Keys of `List.zip l1 l2` (viewed as a `Map`) are a subset of `l1`. -/
theorem Map.keys_zip_subset {α β : Type}
    (l1 : List α) (l2 : List β) {x : α} (h : x ∈ Map.keys (l1.zip l2)) : x ∈ l1 := by
  induction l1 generalizing l2 with
  | nil => simp [List.zip, Map.keys] at h
  | cons a rest ih =>
    cases l2 with
    | nil => simp [List.zip, Map.keys] at h
    | cons b rest2 =>
      simp only [List.zip, List.zipWith_cons_cons, keys, List.mem_cons] at h
      cases h with
      | inl h => subst h; exact List.mem_cons_self
      | inr h => exact List.mem_cons_of_mem a (ih rest2 h)


/-- `Map.find?` on a zip agrees with `List.find?` using BEq on the first component. -/
theorem Map.find_eq_list_find' [DecidableEq α] (vars : List α) (vals : List β) (x : α) :
    Map.find? (List.zip vars vals) x =
    (match (List.zip vars vals).find? (fun p => p.1 == x) with
     | some (_, v) => some v
     | none => none) := by
  induction vars generalizing vals with
  | nil => simp [List.zip, Map.find?]
  | cons v vs ih =>
    cases vals with
    | nil => simp [List.zip, Map.find?]
    | cons vl vls =>
      simp only [List.zip, List.zipWith, List.find?, Map.find?, BEq.beq]
      by_cases h_eq : v = x
      · simp [h_eq]
      · simp only [h_eq, ↓reduceIte, decide_false]; exact ih vls


theorem Map.keys_erase_subset [DecidableEq α] (m : Map α β) (x : α) :
    ∀ k, k ∈ Map.keys (Map.erase m x) → k ∈ Map.keys m := by
  intro k hk; induction m with
  | nil => simp [Map.erase, Map.keys] at hk
  | cons pair rest ih =>
    obtain ⟨a, b⟩ := pair
    by_cases h : a = x
    · rw [Map.erase_cons_of_eq h] at hk
      simp only [keys, List.mem_cons]; right; exact ih hk
    · rw [Map.erase_cons_of_ne h] at hk
      simp [Map.keys] at hk ⊢
      grind


/-- Helper: `Map.find?` on `l.map (fun v => (v, f v))` returns `some (f v)` for `v ∈ l`. -/
theorem Map.find?_of_map_self {α : Type} [DecidableEq α] {β : Type}
    (l : List α) (f : α → β) (v : α) (hv : v ∈ l) :
    Map.find? (l.map (fun x => (x, f x))) v = some (f v) := by
  induction l with
  | nil => simp at hv
  | cons w ws ih =>
    simp only [List.map, Map.find?]
    grind


theorem Map.values_erase_subset [DecidableEq α] (m : Map α β) (x : α) :
    ∀ v, v ∈ Map.values (Map.erase m x) → v ∈ Map.values m := by
  induction m with
  | nil => simp [Map.erase, Map.values]
  | cons pair rest ih =>
    obtain ⟨k, val⟩ := pair
    by_cases h : k = x
    · rw [Map.erase_cons_of_eq h]
      intro v hv; simp only [values, List.mem_cons]; right; exact ih v hv
    · rw [Map.erase_cons_of_ne h]
      intro v hv; simp [Map.values] at hv ⊢
      grind


theorem Map.keys_erase_mem_of_ne [DecidableEq α] (m : Map α β) {a x : α}
    (h_key : a ∈ Map.keys m) (h_ne : a ≠ x) :
    a ∈ Map.keys (Map.erase m x) := by
  induction m with
  | nil => simp [Map.keys] at h_key
  | cons pair rest ih =>
    obtain ⟨k, v⟩ := pair; simp only [keys, List.mem_cons] at h_key
    by_cases h_eq : k = x
    · rw [Map.erase_cons_of_eq h_eq]
      rcases h_key with rfl | h
      · exact absurd h_eq h_ne
      · exact ih h
    · rw [Map.erase_cons_of_ne h_eq]
      rcases h_key with rfl | h
      · simp [Map.keys]
      · simp only [keys, List.mem_cons]; right; exact ih h


-- Helper: Map.keys distributes over append
theorem Map.keys_append {α β : Type} (m1 m2 : Map α β) :
    Map.keys (m1 ++ m2) = Map.keys m1 ++ Map.keys m2 := by
  show Map.keys (List.append m1 m2) = Map.keys m1 ++ Map.keys m2
  induction m1 with
  | nil => rfl
  | cons hd tl ih => obtain ⟨a, _⟩ := hd; exact congrArg (a :: ·) ih


/-- Erasing key `a` removes `a` from a single Map's keys. -/
theorem Map.keys_erase_self_not_mem [DecidableEq α]
    (m : Map α β) (a : α)
    (h : a ∈ Map.keys (Map.erase m a)) : False := by
  induction m with
  | nil => simp [Map.erase, Map.keys] at h
  | cons pair rest ih =>
    obtain ⟨k, v⟩ := pair
    simp only [Map.erase] at h
    by_cases h_eq : k = a
    · simp only [h_eq, ↓reduceIte] at h; exact ih h
    · simp [h_eq, Map.keys] at h
      grind


/-- `Map.find?` returns `none` when the key is not in `Map.keys`. -/
theorem Map.find?_none_of_not_mem_keys' [DecidableEq α] (m : Map α β) (i : α)
    (h : i ∉ Map.keys m) : Map.find? m i = none := by
  induction m with
  | nil => simp [Map.find?]
  | cons p rest ih =>
    simp only [keys, List.mem_cons, not_or] at h; simp only [find?]
    split; exact absurd ‹_› (Ne.symm h.1); exact ih h.2


/-- `Map.find?` returns `some v` after `Map.insert m x v`. -/
theorem Map.find?_insert_self [DecidableEq α]
    (m : Map α β) (x : α) (v : β) : Map.find? (Map.insert m x v) x = some v := by
  induction m with
  | nil => simp [Map.insert, Map.find?]
  | cons hd rest ih =>
    obtain ⟨a, b⟩ := hd
    by_cases h : a = x
    · rw [Map.insert_cons_of_eq h]; simp [Map.find?]
    · rw [Map.insert_cons_of_ne h]; simp_all [Map.find?]


/-- An entry of a map with a key inserted is either the inserted entry or an entry of
the original map. -/
theorem Map.mem_insert [DecidableEq α] {m : Map α β} {k : α} {w : β} {p : α × β}
    (h : p ∈ (m.insert k w).toList) : p = (k, w) ∨ p ∈ m.toList := by
  induction m with
  | nil => simp only [Map.insert, Map.toList, List.mem_singleton] at h; exact Or.inl h
  | cons q rest ih =>
    obtain ⟨a, b⟩ := q
    by_cases hak : a = k
    · rw [Map.insert_cons_of_eq hak] at h
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hrest)
    · rw [Map.insert_cons_of_ne hak] at h
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · exact (ih hrest).imp id (List.mem_cons_of_mem _)

/-- Inserting into a map whose keys are distinct keeps them distinct. -/
theorem Map.nodup_keys_insert [DecidableEq α] {m : Map α β} {k : α} {w : β}
    (h : (m.toList.map Prod.fst).Nodup) : ((m.insert k w).toList.map Prod.fst).Nodup := by
  induction m with
  | nil => simp [Map.insert, Map.toList]
  | cons q rest ih =>
    obtain ⟨a, b⟩ := q
    simp only [Map.toList, List.map_cons, List.nodup_cons] at h
    by_cases hak : a = k
    · rw [Map.insert_cons_of_eq hak]
      subst hak
      simpa only [Map.toList, List.map_cons, List.nodup_cons] using h
    · rw [Map.insert_cons_of_ne hak]
      show ((a :: ((Map.insert rest k w).toList.map Prod.fst)).Nodup)
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, ih h.2⟩
      obtain ⟨p, hp, hpa⟩ := List.mem_map.mp hm
      rcases Map.mem_insert (m := rest) hp with rfl | hp
      · exact hak hpa.symm
      · exact h.1 (List.mem_map.mpr ⟨p, hp, hpa⟩)

/-- `Map.find?` is unchanged for a different key after `Map.insert`. -/
theorem Map.find?_insert_ne [DecidableEq α]
    (m : Map α β) (x y : α) (v : β) (h : x ≠ y) :
    Map.find? (Map.insert m y v) x = Map.find? m x := by
  induction m with
  | nil => simp [Map.insert, Map.find?, Ne.symm h]
  | cons hd rest ih =>
    obtain ⟨a, b⟩ := hd
    by_cases h_eq : a = y
    · rw [Map.insert_cons_of_eq h_eq]
      -- Map.insert replaced (a, b) with (y, v); a = y, so the if in find? checks y = x
      simp only [Map.find?]
      -- In the new list: first element is (y, v), check y = x
      have h_ne : ¬(y = x) := Ne.symm h
      simp [h_ne]
      -- In the old list: first element is (a, b), check a = x
      have h_ne2 : ¬(a = x) := by rw [h_eq]; exact h_ne
      simp [h_ne2]
    · rw [Map.insert_cons_of_ne h_eq]
      simp only [Map.find?]; split <;> simp_all

/-- Lookup after inserting `k ↦ v` gives `v` at `k` and the old lookup elsewhere. -/
theorem Map.find?_insert [DecidableEq α] (m : Map α β) (k k' : α) (v : β) :
    Map.find? (m.insert k v) k' = if k' = k then some v else Map.find? m k' := by
  split
  · rename_i hkk
    rw [hkk]
    exact Map.find?_insert_self m k v
  · rename_i hkk
    exact Map.find?_insert_ne m k' k v hkk

/-- `ListMap.keys` of a key-filtered list is the filtered key list. -/
theorem listMap_keys_filter {α β : Type} (q : α → Bool) :
    ∀ l : List (α × β),
      ListMap.keys (l.filter fun (a, _) => q a) = (ListMap.keys l).filter q :=
  (by induction · <;> grind [ListMap.keys])

/-! ## Lookups in maps built by `filterMap` -/

/-- A key found in a `filterMap`-built map comes from an element of the list that `f` maps
    to that entry. -/
theorem Map.find?_filterMap_some {α β : Type} [DecidableEq α] (f : α → Option (α × β)) :
    ∀ (l : List α) (x : α) (v : β), Map.find? (l.filterMap f) x = some v →
      ∃ z ∈ l, f z = some (x, v) := fun _ _ _ h => List.mem_filterMap.1 (Map.find?_mem _ _ _ h)

/-- When `f` keeps each element as its own key, an element of the list that is not found in
    the `filterMap`-built map is dropped by `f`. -/
theorem Map.find?_filterMap_none {α β : Type} [DecidableEq α] (f : α → Option (α × β))
    (hkey : ∀ z p, f z = some p → p.1 = z) :
    ∀ (l : List α) (x : α), x ∈ l → Map.find? (l.filterMap f) x = none → f x = none :=
  fun l => by induction l <;> grind [Map.find?]

/-- In a list built by `filterMap` with each element as its own key, the entry of an element of
    the list is its image. -/
theorem Map.find?_filterMap_self {α β : Type} [DecidableEq α] (g : α → Option β) (l : List α)
    (x : α) (hx : x ∈ l) :
    Map.find? (l.filterMap fun z => (g z).map fun w => (z, w)) x = g x := by
  cases h : Map.find? (l.filterMap fun z => (g z).map fun w => (z, w)) x
  · exact (Option.map_eq_none_iff.1 (Map.find?_filterMap_none _ (by simp) l x hx h)).symm
  · obtain ⟨z, -, hz⟩ := Map.find?_filterMap_some _ l x _ h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hz
    grind

/-- Restricting a map to the keys that satisfy `q` keeps their lookups and drops the others. -/
theorem Map.find?_filter_key {α β : Type} [DecidableEq α] (sm : Map α β) (q : α → Bool) (k : α) :
    Map.find? (sm.filter fun p => q p.1 : Map α β) k = if q k then Map.find? sm k else none := by
  induction sm <;> grind [Map.find?]

end
