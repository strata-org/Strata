/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

/-! # Heterogeneous equality

Facts about `HEq` between values of types that are equal but not definitionally so: options,
lists, pairs and functions built from related parts are related, and their parts are related. -/

public section

namespace Strata.Util

/-- Options of equal types related by `HEq` are both `none` or both `some` of related values. -/
theorem heq_option {A B : Type} (h : A = B) {o : Option A} {o' : Option B}
    (he : HEq o o') : (o = none ∧ o' = none) ∨ ∃ a b, o = some a ∧ o' = some b ∧ HEq a b := by
  subst h
  cases eq_of_heq he
  cases o with
  | none => exact .inl ⟨rfl, rfl⟩
  | some a => exact .inr ⟨a, a, rfl, rfl, .rfl⟩

/-- `none` of equal types. -/
theorem heq_none {A B : Type} (h : A = B) : HEq (none : Option A) (none : Option B) := by
  subst h; exact .rfl

/-- `some` of related values of equal types. -/
theorem heq_some {A B : Type} (h : A = B) {a : A} {b : B} (he : HEq a b) :
    HEq (some a) (some b) := by
  subst h; cases eq_of_heq he; exact .rfl

/-- The values of related options of equal types are related. -/
theorem get_heq {A B : Type} (h : A = B) {o : Option A} {o' : Option B} (he : HEq o o')
    (p : o.isSome) (p' : o'.isSome) : HEq (o.get p) (o'.get p') := by
  subst h; cases eq_of_heq he; exact .rfl

/-- The empty lists of equal types. -/
theorem heq_nil {A B : Type} (h : A = B) : HEq ([] : List A) ([] : List B) := by
  subst h; exact .rfl

/-- Applications of related functions to related arguments are related. -/
theorem heq_app {A A' B B' : Type} (hA : A = A') (hB : B = B') {f : A → B}
    {f' : A' → B'} (hf : HEq f f') {x : A} {x' : A'} (hx : HEq x x') : HEq (f x) (f' x') := by
  subst hA hB; cases eq_of_heq hf; cases eq_of_heq hx; exact .rfl

/-- The list built from related heads and tails is related. -/
theorem heq_cons {A B : Type} (h : A = B) {a : A} {b : B} (he : HEq a b) {l : List A}
    {l' : List B} (hl : HEq l l') : HEq (a :: l) (b :: l') := by
  subst h; cases eq_of_heq he; cases eq_of_heq hl; exact .rfl

/-- Pairs of related components are related. -/
theorem heq_pair {A A' B B' : Type} (hA : A = A') (hB : B = B') {a : A} {a' : A'}
    {b : B} {b' : B'} (ha : HEq a a') (hb : HEq b b') : HEq (a, b) (a', b') := by
  subst hA hB; cases eq_of_heq ha; cases eq_of_heq hb; exact .rfl

/-- `List A` and `List B` are equal types when `A` and `B` are. -/
theorem list_eq {A B : Type} (h : A = B) : List A = List B := by subst h; rfl

/-- Functions taking related arguments to related results are related. -/
theorem hfunext {A A' B B' : Type} (hA : A = A') (hB : B = B') {f : A → B}
    {f' : A' → B'} (h : ∀ x x', HEq x x' → HEq (f x) (f' x')) : HEq f f' := by
  subst hA hB; exact heq_of_eq (funext fun x => eq_of_heq (h x x .rfl))

open Classical in
/-- The first entries of related lists with related keys are related. -/
theorem find?_heq {α α' β β' : Type} (hα : α = α') (hβ : β = β')
    {kvs : List (α × β)} {kvs' : List (α' × β')} (hkvs : HEq kvs kvs') {x : α} {x' : α'}
    (hx : HEq x x') :
    HEq (kvs.find? (fun p => decide (p.1 = x))) (kvs'.find? (fun p => decide (p.1 = x'))) := by
  subst hα hβ; cases eq_of_heq hkvs; cases eq_of_heq hx; exact .rfl

/-- The second components of related pairs are related. -/
theorem heq_snd {α α' β β' : Type} (hα : α = α') (hβ : β = β') {p : α × β}
    {p' : α' × β'} (h : HEq p p') : HEq p.2 p'.2 := by
  subst hα hβ; cases eq_of_heq h; exact .rfl

/-- Related values of equal types are equal exactly when related values are. -/
theorem heq_eq_iff {A B : Type} (h : A = B) {a a' : A} {b b' : B} (h1 : HEq a b)
    (h2 : HEq a' b') : a = a' ↔ b = b' := by
  subst h; cases eq_of_heq h1; cases eq_of_heq h2; exact .rfl

/-- A value related to a cast is related to the uncast value. -/
theorem heq_cast_right {A B C : Type} {a : A} (h : B = C) {b : B} (he : HEq a (cast h b)) :
    HEq a b :=
  he.trans (cast_heq h b)

end Strata.Util

end -- public section
