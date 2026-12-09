/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapState

/-! # Properties of the interpreter's heap functions

`Obj.All p o` and `HState.All p s` say that every value an object, or every object of a heap,
holds (its fields and its elements) satisfies `p`. The heap functions of `HeapState.lean` read only
such values (`HState.All.readField`, `HState.All.readElem`), and keep `HState.All p` when the
values they write satisfy `p` (`HState.All.store`, `HState.All.alloc`, `HState.All.writeField`,
`HState.All.writeElem`); `HState.All.empty` holds of the empty heap.

The heap functions also keep a heap well formed (`HState.WF`): `HState.WF.empty`,
`HState.WF.store`, `HState.WF.alloc`, `HState.WF.writeField` and `HState.WF.writeElem`. On a
well-formed heap, `alloc` takes an address that holds no object (`HState.WF.alloc_fresh`), and
the new object is at that address (`HState.lookup_alloc_self`). -/

namespace Cortex

public section

/-- Every field value and every element of `o` satisfies `p`. -/
@[expose] def Obj.All (p : Expr → Prop) (o : Obj) : Prop :=
  (∀ f e, o.fields f = some e → p e) ∧ (∀ es, o.elems = some es → ∀ e ∈ es, p e)

/-- Every object of the heap of `s` satisfies `Obj.All p`. -/
@[expose] def HState.All (p : Expr → Prop) (s : HState) : Prop :=
  ∀ a o, s.lookup a = some o → o.All p

variable {p : Expr → Prop}

/-- The empty heap holds no value. -/
theorem HState.All.empty : HState.All p {} := fun _ _ h => nomatch h

/-- A field value read from a heap satisfies what all its values do. -/
theorem HState.All.readField {s : HState} (h : s.All p) {a : Nat} {f : FieldRef} {w : Expr}
    (hr : s.readField? a f = some w) : p w := by
  simp only [HState.readField?, Option.bind_eq_some_iff, Obj.readField?] at hr
  obtain ⟨o, ho, hw⟩ := hr
  exact (h a o ho).1 f w hw

/-- An element read from a heap satisfies what all its values do. -/
theorem HState.All.readElem {s : HState} (h : s.All p) {a : Nat} {i : Int} {w : Expr}
    (hr : s.readElem? a i = some w) : p w := by
  simp only [HState.readElem?, Option.bind_eq_some_iff, Obj.readElem?] at hr
  obtain ⟨o, ho, hw⟩ := hr
  split at hw
  · rename_i es hes
    split at hw
    · exact (h a o ho).2 es hes w (Array.mem_of_getElem? hw)
    · cases hw
  · cases hw

/-- Replacing an object by one that satisfies `Obj.All p` keeps `HState.All p`. -/
theorem HState.All.store {s : HState} (h : s.All p) {a : Nat} {o : Obj} (ho : o.All p) :
    (s.store a o).All p := by
  intro b o' hb
  simp only [HState.store, HState.lookup, Heap.update] at hb
  split at hb
  · cases hb; exact ho
  · exact h b o' hb

/-- Allocating an object that satisfies `Obj.All p` keeps `HState.All p`. -/
theorem HState.All.alloc {s : HState} (h : s.All p) {o : Obj} (ho : o.All p) {s' : HState}
    {a : Nat} (hal : s.alloc o = (s', a)) : s'.All p := by
  simp only [HState.alloc, Prod.mk.injEq] at hal
  obtain ⟨rfl, -⟩ := hal
  intro b o' hb
  simp only [HState.lookup, Heap.update] at hb
  split at hb
  · cases hb; exact ho
  · exact h b o' hb

/-- Writing a field value that satisfies `p` keeps `HState.All p`. -/
theorem HState.All.writeField {s : HState} (h : s.All p) {a : Nat} {f : FieldRef} {w : Expr}
    (hw : p w) {s' : HState} (hr : s.writeField? a f w = some s') : s'.All p := by
  simp only [HState.writeField?, Option.map_eq_some_iff] at hr
  obtain ⟨o, ho, rfl⟩ := hr
  refine h.store ⟨fun f' e he => ?_, (h a o ho).2⟩
  simp only [Obj.setField] at he
  split at he
  · cases he; exact hw
  · exact (h a o ho).1 f' e he

/-- Writing an element that satisfies `p` keeps `HState.All p`. -/
theorem HState.All.writeElem {s : HState} (h : s.All p) {a : Nat} {i : Int} {w : Expr}
    (hw : p w) {s' : HState} (hr : s.writeElem? a i w = some s') : s'.All p := by
  simp only [HState.writeElem?, Option.bind_eq_some_iff, Obj.writeElem?, Option.map_eq_some_iff]
    at hr
  obtain ⟨o, ho, o', ⟨es, hes, hw'⟩, rfl⟩ := hr
  split at hw'
  · cases hw'
    refine h.store ⟨(h a o ho).1, fun es' hes' e he => ?_⟩
    simp only [Option.some.injEq] at hes'
    subst hes'
    rcases Array.mem_or_eq_of_mem_setIfInBounds he with he | rfl
    · exact (h a o ho).2 es hes e he
    · exact hw
  · cases hw'

/-! ### Well-formed heaps -/

/-- The empty heap is well formed. -/
theorem HState.WF.empty : HState.WF {} := fun _ => by simp

/-- Replacing the object at an allocated address keeps a heap well formed. -/
theorem HState.WF.store {s : HState} (h : s.WF) {a : Nat} (ha : a < s.next) {o : Obj} :
    (s.store a o).WF := by
  intro b
  simp only [HState.store, Heap.update]
  split
  · subst_vars; simpa using ha
  · exact h b

/-- On a well-formed heap, `alloc` takes an address that holds no object. -/
theorem HState.WF.alloc_fresh {s : HState} (h : s.WF) {o : Obj} :
    s.lookup (s.alloc o).2 = none := by
  simp only [HState.lookup, HState.alloc]
  exact Option.not_isSome_iff_eq_none.mp fun hs => Nat.lt_irrefl _ ((h s.next).mp hs)

/-- The object `alloc` allocates is at the address it returns. -/
theorem HState.lookup_alloc_self (s : HState) (o : Obj) :
    (s.alloc o).1.lookup (s.alloc o).2 = some o := by
  simp [HState.lookup, HState.alloc, Heap.update]

/-- Allocating keeps a heap well formed. -/
theorem HState.WF.alloc {s : HState} (h : s.WF) {o : Obj} {s' : HState} {a : Nat}
    (hal : s.alloc o = (s', a)) : s'.WF := by
  simp only [HState.alloc, Prod.mk.injEq] at hal
  obtain ⟨rfl, -⟩ := hal
  intro b
  simp only [Heap.update]
  split
  · subst_vars; simp
  · rename_i hb
    rw [h b]
    omega

/-- The address of an object of a well-formed heap is below its allocation counter. -/
private theorem HState.WF.lt_of_lookup {s : HState} (h : s.WF) {a : Nat} {o : Obj}
    (ho : s.lookup a = some o) : a < s.next :=
  (h a).mp (by simp [HState.lookup] at ho; simp [ho])

/-- Writing a field keeps a heap well formed. -/
theorem HState.WF.writeField {s : HState} (h : s.WF) {a : Nat} {f : FieldRef} {w : Expr}
    {s' : HState} (hr : s.writeField? a f w = some s') : s'.WF := by
  simp only [HState.writeField?, Option.map_eq_some_iff] at hr
  obtain ⟨o, ho, rfl⟩ := hr
  exact h.store (h.lt_of_lookup ho)

/-- Writing an element keeps a heap well formed. -/
theorem HState.WF.writeElem {s : HState} (h : s.WF) {a : Nat} {i : Int} {w : Expr}
    {s' : HState} (hr : s.writeElem? a i w = some s') : s'.WF := by
  simp only [HState.writeElem?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
  obtain ⟨o, ho, _, -, rfl⟩ := hr
  exact h.store (h.lt_of_lookup ho)

end

end Cortex
