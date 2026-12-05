/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-! ## List Properties Utilities
  This file contains miscellaneous utilities for manipulating lists and
  properties on lists.
-/

/-- Two predicates `P` and `Q` are disjoint, that is, they cannot both hold on a
    same instance of type `α` -/
def PredDisjoint (P Q : α → Prop) : Prop := ∀ a, P a → Q a → False


/-- Predicate `P` implies predicate `Q` -/
def PredImplies (P Q : α → Prop) : Prop := ∀ a, P a → Q a


-- These definitions are public because they appear in public structure field types
-- in downstream modules (e.g., WF.lean).
public section

/--
  A list with global properties (`π`) and element-wise properties (`πs`). The
  `split` method detaches the element-wise property of the first element from the
  global property.

  Usually, the global property makes use of the `Forall` predicate.
 -/
class ListP {α : Type} (π : α → Prop) (πs : List α → Prop) where
  split : ∀ {a : α} , πs (a :: as) → π a ×' πs as


/-- A `mapM` function that keeps track of the fact that the function is applied
to an argument that's an element of the original list. Useful for proving
termination. -/
def mapM₁ {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
  (xs : List α) (f : {x : α // x ∈ xs} → m β) : m (List β) :=
  xs.attach.mapM f


/--
  Enable attaching the instance itself to properties about the instance.
  See `WFProcedure` and `WFProgram`.
-/
class Wrapper (α : Type) where
  self : α


open List

/-
Taken from mathlib4
https://github.com/leanprover-community/mathlib4/blob/d7a4adb961ed411dbec6ff6857cfc771859ec83f/Mathlib/Data/List/Defs.lean#L131-L137
https://github.com/leanprover-community/mathlib4/blob/d7a4adb961ed411dbec6ff6857cfc771859ec83f/Mathlib/Data/List/Basic.lean#L1203-L1206
-/
@[expose]
def Forall {α} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: [] => p x
  | x :: l => p x ∧ Forall p l


/--
`O(|l|)`. `replace l a b` replaces **all** element in the list equal to `a` with `b`.

* `replace [1, 4, 2, 3, 3, 7] 3 6 = [1, 4, 2, 6, 6, 7]`
* `replace [1, 4, 2, 3, 3, 7] 5 6 = [1, 4, 2, 3, 3, 7]`
Adapted from List.replace
-/
def List.replaceAll [BEq α] : List α → α → α → List α
  | [],    _, _ => []
  | a::as, b, c => match b == a with
    | true  => c :: replaceAll as b c
    | false => a :: replaceAll as b c



/-- `Disj l₁ l₂` means that `l₁` and `l₂` have no elements in common.
Taken from https://github.com/leanprover-community/batteries/blob/3613427d66262c4e25e19b40a6a49242e94ba072/Batteries/Data/List/Basic.lean#L512-L514
-/
@[expose] def List.Disj (l₁ l₂ : List α) : Prop :=
  ∀ ⦃a⦄, a ∈ l₁ → a ∈ l₂ → False

/-- The Boolean test of `List.Disj`: no element of `l₁` is in `l₂`. -/
@[expose] def List.disjointB [BEq α] (l₁ l₂ : List α) : Bool :=
  l₁.all fun a => !l₂.contains a

/-- `h₁ → … → hₙ → G`: the hypotheses of a list, one at a time. -/
@[expose] def List.impAll (hs : List Prop) (G : Prop) : Prop :=
  match hs with
  | [] => G
  | h :: r => h → impAll r G


end -- public section

/-! ### List duplicate detection

Generic utility for finding duplicate elements in a list using `BEq` and
`Hashable` instances for O(n) detection.
-/

/-- Find elements that appear more than once in a list. Uses a HashMap
    for O(1) lookup per element. -/
public def List.findDuplicates [BEq α] [Hashable α] (xs : List α) : List α :=
  let map := xs.foldl (fun (m : Std.HashMap α (α × Nat)) x =>
    match m[x]? with
    | some (orig, n) => m.insert x (orig, n + 1)
    | none => m.insert x (x, 1)
  ) {}
  let revDups := map.fold (fun acc _ (orig, count) =>
    if count > 1 then orig :: acc else acc
  ) ([] : List α)
  revDups.reverse

public section
/-! ### Deduplication and other `List` utilities -/

namespace List

/--
Remove duplicates in a list.
-/
def uniq {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as =>
    let as := as.uniq
    if a ∈ as then as else a :: as


/--
Tail-recursive worker for `uniq`. Walks the input left-to-right,
skipping elements that still appear later, and collects kept elements
in reverse order.
-/
def uniqTR.go {α : Type} [DecidableEq α] :
    List α → List α → List α
  | [], acc => acc.reverse
  | a :: as, acc =>
    if a ∈ as then uniqTR.go as acc else uniqTR.go as (a :: acc)


/--
Tail-recursive implementation of `uniq`.
-/
def uniqTR {α : Type} [DecidableEq α] (l : List α) : List α :=
  uniqTR.go l []



/-- Tail-recursive worker for `nodupB`: `true` iff the remaining elements are
pairwise distinct and none of them is in `seen`. -/
def nodupB.go {α : Type} [BEq α] [Hashable α] : List α → Std.HashSet α → Bool
  | [], _ => true
  | a :: as, seen => if seen.contains a then false else nodupB.go as (seen.insert a)

/-- `true` iff `l` has no duplicate elements. Tracks the elements seen so far
in a hash set, so the check is linear in the length of `l`. -/
def nodupB {α : Type} [BEq α] [Hashable α] (l : List α) : Bool :=
  nodupB.go l {}

/-- One step of a back-to-front fold that keeps each element's last occurrence: `a` goes
to the front of the kept list unless it was met already (that is, later in the input). -/
def keepLastStep {α : Type} [BEq α] [Hashable α] (acc : Std.HashSet α × List α) (a : α) :
    Std.HashSet α × List α :=
  if acc.1.contains a then acc else (acc.1.insert a, a :: acc.2)

/-- `l.uniq` in linear time: each element's last occurrence, in order. `uniq` tests
membership in the rest of the list for every element, quadratic in the length of `l`. -/
def uniqKeepLast {α : Type} [BEq α] [Hashable α] (l : List α) : List α :=
  (l.reverse.foldl keepLastStep ({}, [])).2

/-- The values paired with each key in `l`, keeping only the values for which
`keep` holds. A key's values are listed in the reverse of their order in `l`. -/
def groupValuesByKey {K V : Type} [BEq K] [Hashable K] (keep : V → Bool) (l : List (K × V)) :
    Std.HashMap K (List V) :=
  l.foldl (init := {}) fun acc p =>
    if keep p.2 then acc.insert p.1 (p.2 :: acc.getD p.1 []) else acc

/-- Deduplicates l and counts the number of occurrences for each element. -/
def occurrences {α : Type} [DecidableEq α] (l : List α) : List (α × Nat) :=
  l.uniq.map (λ x => (x, l.count x))


/--
`foldlIdxVal f init l` folds `f` over `l` with an index.
-/
def foldlIdxVal (f : β → Nat → α → β) (init : β) (l : List α) : β :=
  ((List.range l.length).zip l).foldl (fun acc (i, a) => f acc i a) init

/-- The ordered pairs of a list, each element with each later one. -/
@[expose] def orderedPairs : List α → List (α × α)
  | [] => []
  | a :: rest => rest.map (a, ·) ++ orderedPairs rest

end List

/-! ### List.Rel₂ -/

/-- Pointwise relation between two lists. -/
inductive List.Rel₂ (R : α → β → Prop) : List α → List β → Prop where
  | nil : Rel₂ R [] []
  | cons : R a b → Rel₂ R as bs → Rel₂ R (a :: as) (b :: bs)


end
