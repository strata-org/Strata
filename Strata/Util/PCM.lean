/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

/-! # Partial commutative monoids

A partial commutative monoid (PCM) is a set with a partial, commutative and associative
composition and a unit. Separation logic reads its separating conjunction over a PCM of
resources: `P ∗ Q` holds of a resource that splits into two composable parts, one satisfying
`P` and the other `Q`.

Composition is total here, and `PCM.Disjoint` says when it is meaningful.

`Strata.Util.Heap A α` is the PCM of heaps from addresses of `A` to values of `α`, `none` at an
unallocated address: two heaps are disjoint when no address is allocated in both, and their
composition keeps the allocated cells of each. `Heap.write` sets one cell of a heap,
`Heap.Extends` says that a heap agrees with another at every cell the latter allocates, and
`Heap.overwrite` replaces those cells.

`PCM.Star` is the separating conjunction of two predicates and `PCM.Wand` the separating
implication (magic wand). Their laws, and those of heaps, are in `Strata.Util.PCMProps`.
-/

public section

namespace Strata.Util

universe u v

/-- A partial commutative monoid: `Disjoint a b` says that `a` and `b` compose, and
    `join a b` is their composition, meaningful when they do. -/
class PCM (α : Type u) where
  /-- `a` and `b` compose. -/
  Disjoint : α → α → Prop
  /-- The composition of `a` and `b`, meaningful when they are disjoint. -/
  join : α → α → α
  /-- The unit of composition. -/
  unit : α
  /-- Disjointness is symmetric. -/
  disjoint_symm : ∀ {a b}, Disjoint a b → Disjoint b a
  /-- Composition is commutative on disjoint elements. -/
  join_comm : ∀ {a b}, Disjoint a b → join a b = join b a
  /-- Disjointness of `a` and `b`, and of their composition and `c`, gives disjointness of `b`
      and `c`, and of `a` and the composition of `b` and `c`. -/
  disjoint_assoc : ∀ {a b c}, Disjoint a b → Disjoint (join a b) c →
    Disjoint b c ∧ Disjoint a (join b c)
  /-- Composition is associative on disjoint elements. -/
  join_assoc : ∀ {a b c}, Disjoint a b → Disjoint (join a b) c →
    join (join a b) c = join a (join b c)
  /-- The unit is disjoint from everything. -/
  unit_disjoint : ∀ a, Disjoint unit a
  /-- The unit is a left identity of composition. -/
  unit_join : ∀ a, join unit a = a

/-- Heaps from addresses of `A` to values of `α`, `none` at an unallocated address. -/
abbrev Heap (A : Type v) (α : Type u) := A → Option α

/-- The heap `H` with the cell `a` set to `c`. -/
@[expose] def Heap.write {A : Type v} [DecidableEq A] {α : Type u} (H : Heap A α) (a : A)
    (c : Option α) : Heap A α :=
  fun k => if k = a then c else H k

/-- `Hf` agrees with `H` at every cell `H` allocates. -/
@[expose] def Heap.Extends {A : Type v} {α : Type u} (Hf H : Heap A α) : Prop :=
  ∀ k x, H k = some x → Hf k = some x

/-- `Hf` with the cells `H` allocates replaced by those of `H'`. -/
@[expose] def Heap.overwrite {A : Type v} {α : Type u} (Hf H H' : Heap A α) : Heap A α :=
  fun k => if H k = none then Hf k else H' k

/-- The heap PCM: no address is allocated in both of two disjoint heaps, composition keeps
    the allocated cells of each, and the unit allocates nothing. -/
instance {A : Type v} {α : Type u} : PCM (Heap A α) where
  Disjoint h₁ h₂ := ∀ k, h₁ k = none ∨ h₂ k = none
  join h₁ h₂ := fun k => (h₁ k).or (h₂ k)
  unit := fun _ => none
  disjoint_symm h k := (h k).symm
  join_comm hd := funext fun k => by
    rcases hd k with h | h <;> simp [h]
  disjoint_assoc hab habc := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rcases hab k with ha | hb
      · rcases habc k with h | h
        · simp only [ha, Option.none_or] at h; exact .inl h
        · exact .inr h
      · exact .inl hb
    · rcases hab k with ha | hb
      · exact .inl ha
      · rcases habc k with h | h
        · simp only [hb, Option.or_none] at h; exact .inl h
        · exact .inr (by simp [hb, h])
  join_assoc _ _ := funext fun _ => Option.or_assoc ..
  unit_disjoint _ _ := .inl rfl
  unit_join _ := funext fun _ => Option.none_or

namespace PCM

variable {α : Type u} [PCM α]

/-- The separating conjunction of `P` and `Q`: the element splits into two disjoint parts, one
    satisfying `P` and the other `Q`. -/
@[expose] def Star (P Q : α → Prop) : α → Prop :=
  fun a => ∃ a₁ a₂, Disjoint a₁ a₂ ∧ join a₁ a₂ = a ∧ P a₁ ∧ Q a₂

/-- The separating implication (magic wand) of `P` and `Q`: composing the element with any
    disjoint one satisfying `P` gives one satisfying `Q`. -/
@[expose] def Wand (P Q : α → Prop) : α → Prop :=
  fun a => ∀ b, Disjoint a b → P b → Q (join a b)

end PCM

end Strata.Util

end -- public section
