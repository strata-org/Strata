/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Std.Data.HashMap.Basic
import Std.Data.HashMap.Lemmas

/-! # Properties of `Std.HashMap`

Lookups after building a map from a list and after insertions:
* `Std.HashMap.getD_ofList_cases`: a map built from a list gives a key the fallback or the value
  of an entry of the list for that key (string keys);
* `Std.HashMap.getD_of_get?`: a map gives a key it holds its value, whatever the fallback;
* `Std.HashMap.getD_eq_of_contains`: a key a map holds gives the same value for every fallback;
* `Std.HashMap.isSome_get?_insertIfNew`, `Std.HashMap.isSome_get?_insert`: the keys a map holds
  after an insertion (string keys). -/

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

end -- public section
