/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

/-!
## Heterogeneous Lists (HList)

Type-indexed lists used to represent bound-variable valuations in the
denotational semantics.
-/

public section

/-- A heterogeneous list indexed by a list of elements of type `α`. -/
inductive HList {α : Type} (f : α → Type) : List α → Type where
  | nil  : HList f []
  | cons : f a → HList f as → HList f (a :: as)

/-- Look up the `i`-th element of an `HList`, given a proof that the list
maps index `i` to `a`. -/
@[expose] def HList.get {α : Type} {f : α → Type} {as : List α} {a : α} :
    HList f as → (i : Nat) → as[i]? = some a → f a
  | .cons x _, 0, h => by simp only [List.length_cons, Nat.zero_lt_succ, getElem?_pos, List.getElem_cons_zero, Option.some.injEq] at h; subst h; exact x
  | .cons _ xs, n + 1, h => by simp only [List.getElem?_cons_succ] at h; exact xs.get n h

/-- Cast an `HList` along a proof that the index lists are equal. -/
@[expose] def HList.cast {α : Type} {f : α → Type} {xs ys : List α}
    (h : xs = ys) (hlist : HList f xs) : HList f ys :=
  h ▸ hlist

/-- Append two HLists. -/
@[expose] def HList.append {α : Type} {f : α → Type} {xs ys : List α}
    : HList f xs → HList f ys → HList f (xs ++ ys)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (HList.append xs ys)

/-- Every component of a heterogeneous list satisfies the predicate `P`, which
may depend on the component's index entry. -/
@[expose] def HList.All {α : Type} {f : α → Type} (P : (a : α) → f a → Prop) :
    {as : List α} → HList f as → Prop
  | _, .nil => True
  | _, .cons x xs => P _ x ∧ HList.All P xs

/-- Heterogeneous lists of two families related position by position (`HEq`). -/
@[expose] def HList.ArgsHEq {α β : Type} {F : α → Type} {G : β → Type} :
    {ss : List α} → {ss' : List β} → HList F ss → HList G ss' → Prop
  | [], [], .nil, .nil => True
  | _ :: _, _ :: _, .cons x xs, .cons y ys => HEq x y ∧ HList.ArgsHEq xs ys
  | _, _, _, _ => False
