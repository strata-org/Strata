/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Std

/-! Allocation laws for the one-table Core heap, proved once so that no supply
condition reaches the solver. The verifier reads and extends the allocated set
directly and quantifies over arbitrary membership tables; `Heap.new` havocs a
reference and *assumes* it free, non-null and of the requested tag. The admissible
tables are the `Valid` ones — each tag keeps infinitely many non-null references
free. These lemmas justify the rule against that model: every admissible table
satisfies the assumption even outside any finite list of prior choices
(`fresh_outside`), allocating one reference preserves admissibility (`valid_mark`),
and quantifying over all tables over-approximates the admissible entry states, so a
proof over arbitrary tables is a proof about every admissible run. The premise is that
the checks' assumptions constrain particular heaps: an assumption over every heap would
range over the inadmissible tables too, and could be false of one, which is why no
client axiom binds a heap (`Core.Heap.concreteClientErrors`). Covers are not
over-approximated: a cover can be reached through an inadmissible table. The validity
predicate uses Core's integer-indexed exclusions. -/

namespace Core.Heap.Proofs.ConcreteAllocation
public section

/-- Mirror of the verifier's reference carrier. The integer `serial` makes each tag's
pool infinite (`valid_empty`, `fresh_outside`); the `token` keeps the carrier strictly
larger than `Tag × Int` (`valid_free_serial`). A Dafny-style opaque reference sort
would instead *assume* the supply these components let us prove. -/
structure Ref (Tag Token : Type) where
  tag : Tag
  serial : Int
  token : Token

variable {Tag Token : Type}

abbrev Members (Tag Token : Type) := Ref Tag Token → Bool

/-- A fresh non-null reference of each tag exists outside any finite set of exclusions. -/
def Valid (null : Ref Tag Token) (members : Members Tag Token) : Prop :=
  ∀ (tag : Tag) (n : Int) (avoid : Int → Ref Tag Token),
    ∃ r, r ≠ null ∧ r.tag = tag ∧ members r = false ∧
      ∀ i : Int, 0 ≤ i ∧ i < n → avoid i ≠ r

/-- The values of a map on `[0,n)` form a finite list, and every finite list
can be supplied as one such map. This includes the empty interval when `n ≤ 0`. -/
private theorem valid_iff_finite {null : Ref Tag Token} {members : Members Tag Token} :
    Valid null members ↔ ∀ (tag : Tag) (avoid : List (Ref Tag Token)),
      ∃ r, r ≠ null ∧ r.tag = tag ∧ members r = false ∧ r ∉ avoid := by
  constructor
  · intro h tag avoid
    let entry (i : Int) := if hi : i.toNat < avoid.length then avoid[i.toNat] else null
    obtain ⟨r, hn, ht, free, apart⟩ := h tag avoid.length entry
    refine ⟨r, hn, ht, free, ?_⟩
    intro mem
    obtain ⟨i, hi, hit⟩ := List.mem_iff_getElem.mp mem
    have diff := apart i ⟨by omega, by omega⟩
    exact diff (by simpa [entry, hi] using hit)
  · intro h tag n avoid
    let entries := (List.range n.toNat).map fun (i : Nat) => avoid i
    obtain ⟨r, hn, ht, free, apart⟩ := h tag entries
    refine ⟨r, hn, ht, free, ?_⟩
    intro i hi hit
    apply apart
    apply List.mem_map.mpr
    refine ⟨i.toNat, List.mem_range.mpr (by omega), ?_⟩
    simpa [show (i.toNat : Int) = i by omega] using hit

/-- Raw membership: the verifier's reads test exactly this bit. -/
def Allocated (null : Ref Tag Token) (members : Members Tag Token) (r : Ref Tag Token) : Prop :=
  r ≠ null ∧ members r = true

/-- Raw marking: the verifier's `mark` is this point store, with no validity test. -/
noncomputable def mark (members : Members Tag Token) (chosen : Ref Tag Token) :
    Members Tag Token := by
  classical exact fun r => if r = chosen then true else members r

/-- Any finite list has a strict upper bound under an integer projection. -/
private theorem bounded {α : Type} (project : α → Int) (refs : List α) :
    ∃ bound : Int, ∀ r ∈ refs, project r < bound := by
  induction refs with
  | nil => exact ⟨0, by simp⟩
  | cons head tail ih =>
    obtain ⟨bound, hb⟩ := ih
    refine ⟨max (project head + 1) bound, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact Int.lt_of_lt_of_le (by omega) (Int.le_max_left _ _)
    · exact Int.lt_of_lt_of_le (hb r h) (Int.le_max_right _ _)

/-- An empty allocated set has free references even if the opaque token type is a singleton.
One serial above `null` and the finite list suffices at the requested tag. -/
theorem valid_empty (null : Ref Tag Token) : Valid null (fun _ => false) := by
  apply valid_iff_finite.mpr
  intro tag avoid
  obtain ⟨bound, hb⟩ := bounded Ref.serial (null :: avoid)
  let r : Ref Tag Token := ⟨tag, bound, null.token⟩
  have outside : r ∉ null :: avoid := fun h => Int.lt_irrefl bound (hb r h)
  have ⟨nonNull, other⟩ := List.ne_and_not_mem_of_not_mem_cons outside
  exact ⟨r, nonNull, rfl, rfl, other⟩

/-- With infinitely many tokens, two inventories may reserve disjoint sets of
free references, each at a single serial. Every other serial is fully occupied. -/
theorem valid_free_serial (null : Ref Tag Int) (s : Int) :
    Valid null (fun r => decide (r.serial ≠ s)) := by
  apply valid_iff_finite.mpr
  intro tag avoid
  obtain ⟨bound, hb⟩ := bounded Ref.token (null :: avoid)
  let r : Ref Tag Int := ⟨tag, s, bound⟩
  have outside : r ∉ null :: avoid := fun h => Int.lt_irrefl bound (hb r h)
  have ⟨nonNull, other⟩ := List.ne_and_not_mem_of_not_mem_cons outside
  exact ⟨r, nonNull, rfl, by simp [r], other⟩

/-- `Heap.new` can choose a reference at every admissible entry heap, even after
excluding an arbitrary finite list of previous choices. This discharges the havoc's
assumption once and for all; no query ever states it. -/
theorem fresh_outside {null : Ref Tag Token} {members : Members Tag Token}
    (h : Valid null members) (tag : Tag) (avoid : List (Ref Tag Token)) :
    ∃ r, r ≠ null ∧ r.tag = tag ∧ ¬ Allocated null members r ∧ r ∉ avoid := by
  obtain ⟨r, hn, ht, free, other⟩ := valid_iff_finite.mp h tag avoid
  exact ⟨r, hn, ht, by simp [Allocated, free], other⟩

/-- Add the selected reference to the finite exclusions before asking the old
inventory for a witness: the point store leaves that witness free. Admissibility is
an invariant of allocation, never a query hypothesis. -/
theorem valid_mark {null : Ref Tag Token} {members : Members Tag Token}
    (h : Valid null members) (chosen : Ref Tag Token) :
    Valid null (mark members chosen) := by
  apply valid_iff_finite.mpr
  intro tag avoid
  obtain ⟨r, hn, ht, free, other⟩ := valid_iff_finite.mp h tag (chosen :: avoid)
  obtain ⟨different, outside⟩ := List.ne_and_not_mem_of_not_mem_cons other
  exact ⟨r, hn, ht, by simpa [mark, different] using free, outside⟩

/-- Marking any non-null choice changes raw membership only at that reference,
whatever the incoming allocated set. -/
private theorem mark_exactly (null : Ref Tag Token) (members : Members Tag Token)
    (chosen r : Ref Tag Token) (nonNull : chosen ≠ null) :
    Allocated null (mark members chosen) r ↔ Allocated null members r ∨ r = chosen := by
  classical
  by_cases same : r = chosen
  · subst r
    simp [Allocated, mark, nonNull]
  · simp [Allocated, mark, same]

/-- After any finite sequence of non-null choices, the final inventory contains exactly
the old members and the chosen references. `fresh_outside` applies to this final allocated
set with all the choices as exclusions. -/
private theorem marks_exactly (null : Ref Tag Token) (members : Members Tag Token)
    (chosen : List (Ref Tag Token)) (nonNull : null ∉ chosen) (r : Ref Tag Token) :
    Allocated null (chosen.foldl mark members) r ↔ Allocated null members r ∨ r ∈ chosen := by
  induction chosen generalizing members with
  | nil => simp
  | cons current rest ih =>
    obtain ⟨different, next⟩ := List.ne_and_not_mem_of_not_mem_cons nonNull
    rw [List.foldl_cons, ih _ next, mark_exactly null members current r different.symm,
      List.mem_cons]
    exact or_assoc

/-- Restrict an arbitrary raw input to the references observed in one finite execution.
    The completed allocated set has room at every tag, even if the raw one is full: the
    replayer can always realize a raw counterexample's observations on an admissible
    inventory. -/
noncomputable def observedMembers (members : Members Tag Token) (seen : List (Ref Tag Token)) :
    Members Tag Token := by
  classical exact fun r => if r ∈ seen then members r else false

/-- Restricting an arbitrary membership table to a finite set of observed references
yields an admissible table: every tag keeps free references past any finite exclusion. -/
theorem valid_observedMembers (null : Ref Tag Token) (members : Members Tag Token)
    (seen : List (Ref Tag Token)) : Valid null (observedMembers members seen) := by
  classical
  apply valid_iff_finite.mpr
  intro tag avoid
  obtain ⟨r, hn, ht, _, outside⟩ := valid_iff_finite.mp (valid_empty null) tag (avoid ++ seen)
  have unseen : r ∉ seen := fun h => outside (List.mem_append.mpr (.inr h))
  exact ⟨r, hn, ht, by simp [observedMembers, unseen],
    fun h => outside (List.mem_append.mpr (.inl h))⟩

/-- Allocation from the completed admissible input gives the same point observations as
    setting each chosen bit of the raw input. Field rows are untouched by allocation. -/
theorem observed_marks_exactly (null : Ref Tag Token) (members : Members Tag Token)
    (seen chosen : List (Ref Tag Token)) (nonNull : null ∉ chosen) (r : Ref Tag Token)
    (observed : r ∈ seen) :
    Allocated null (chosen.foldl mark (observedMembers members seen)) r ↔
      (r ≠ null ∧ members r = true) ∨ r ∈ chosen := by
  classical
  rw [marks_exactly null _ chosen nonNull]
  simp [Allocated, observedMembers, observed]

/-- On an admissible inventory, an unallocated footprint differs from every footprint
    confined to a finite list of references. For `Locs.object(Ref.null)` take
    `objects = [null]`. Raw tables need not satisfy this, and Core assumes no
    admissibility of the heaps a procedure starts from, so the verifier cannot prove
    such a difference (the module doc of `Strata.Languages.Core.HeapWellFormed`). -/
theorem unallocated_outside_objects {Field : Type} {null : Ref Tag Token}
    {members : Members Tag Token} (h : Valid null members)
    (objects : List (Ref Tag Token)) (field : Field) (footprint : Ref Tag Token → Field → Prop)
    (covers : ∀ r k, footprint r k → r ∈ objects) :
    ∃ r, ¬ Allocated null members r ∧ ¬ footprint r field := by
  obtain ⟨r, _, _, free, outside⟩ := fresh_outside h null.tag objects
  exact ⟨r, free, fun hf => outside (covers r field hf)⟩

end
end Core.Heap.Proofs.ConcreteAllocation
