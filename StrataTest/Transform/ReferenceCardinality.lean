/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Util.RealProps
import StrataTest.HeapProofs.FreshAllocation
import StrataTest.Transform.FixtureLoader

/-! Model checks for `CounterFixtures/ReferenceCardinality.core.st`. The
client requires one reference at a fixed tag for each Core real. The public
verification runs for both layouts follow the two model checks. -/
namespace StrataTest.ReferenceCardinality
open Strata.Util Core.Heap.Proofs.FreshAllocation

/- The source allocator uses a separate reference for each fresh allocation.
Tickets can therefore coexist with arbitrarily many allocations. Its one tag
interprets `T`, and the initial inventory `0` is empty. -/
private inductive SourceRef where
  | null
  | ticket (x : Real)
  | allocated (i : Nat)

private def source : Source SourceRef Unit Nat where
  null := .null
  tag := fun _ => ()
  live := fun n r => match r with | .allocated i => i < n | _ => False
  fresh := fun n _ => .allocated n
  add := fun n _ => n + 1
  fresh_unallocated := by simp
  fresh_not_null := by simp
  fresh_tag := by simp
  null_unallocated := by simp
  add_exactly := by
    intro n _ r
    cases r <;> simp <;> omega

private def sourceValue : SourceRef → Real
  | .ticket x => x
  | _ => 0

example (x : Real) : sourceValue (.ticket x) = x ∧ source.tag (.ticket x) = () := ⟨rfl, rfl⟩

/- Every sequence of Core reals misses a real. Choose successively smaller
closed intervals, the nth choice avoiding the nth value. Completeness puts the
supremum of the lower endpoints in every interval. -/
private structure Interval where
  lo : Real
  hi : Real
  lt : lo < hi

/-- Every closed interval of positive length contains a smaller one of positive length that
    excludes any given real. -/
private theorem subinterval (b : Interval) (x : Real) :
    ∃ c : Interval, b.lo ≤ c.lo ∧ c.hi ≤ b.hi ∧ (x < c.lo ∨ c.hi < x) := by
  let m := (b.lo + b.hi) / 2
  have hm : b.lo < m ∧ m < b.hi := by dsimp [m]; grind [b.lt]
  rcases Real.lt_trichotomy x m with hl | he | hr
  · exact ⟨⟨m, b.hi, hm.2⟩, Std.le_of_lt hm.1, Std.le_refl _, Or.inl hl⟩
  · exact ⟨⟨b.lo, (b.lo + m) / 2, by grind⟩, Std.le_refl _, by grind, Or.inr (by grind)⟩
  · exact ⟨⟨b.lo, m, hm.1⟩, Std.le_refl _, Std.le_of_lt hm.2, Or.inr hr⟩

private noncomputable def intervals (seq : Nat → Real) : Nat → Interval
  | 0 => ⟨0, 1, by grind⟩
  | n + 1 => Classical.choose (subinterval (intervals seq n) (seq n))

/-- Every sequence indexed by natural numbers omits at least one real number. -/
private theorem missed (seq : Nat → Real) : ∃ x, ∀ n, seq n ≠ x := by
  let b := intervals seq
  have step (n : Nat) : (b n).lo ≤ (b (n + 1)).lo ∧ (b (n + 1)).hi ≤ (b n).hi ∧
      (seq n < (b (n + 1)).lo ∨ (b (n + 1)).hi < seq n) :=
    Classical.choose_spec (subinterval (b n) (seq n))
  have nested (n m : Nat) (hnm : n ≤ m) : (b n).lo ≤ (b m).lo ∧ (b m).hi ≤ (b n).hi := by
    induction hnm with
    | refl => exact ⟨Std.le_refl _, Std.le_refl _⟩
    | step _ ih => exact ⟨Std.le_trans ih.1 (step _).1, Std.le_trans (step _).2.1 ih.2⟩
  let endpoints := fun x => ∃ n, (b n).lo = x
  have upper (n : Nat) : Real.IsUpperBound endpoints (b n).hi := by
    rintro _ ⟨m, rfl⟩
    rcases Nat.le_total n m with h | h
    · exact Std.le_trans (Std.le_of_lt (b m).lt) (nested n m h).2
    · exact Std.le_trans (nested m n h).1 (Std.le_of_lt (b n).lt)
  obtain ⟨x, hx⟩ := Real.exists_isLUB endpoints ⟨_, 0, rfl⟩ ⟨_, upper 0⟩
  refine ⟨x, fun n eq => ?_⟩
  have lo := hx.1 _ ⟨n + 1, rfl⟩
  have hi := hx.2 _ (upper (n + 1))
  rcases (step n).2.2 with lt | lt <;> grind

private inductive IntegerRef (Tag : Type) where
  | null
  | obj (id : Int) (tag : Tag)

/- At one tag the integer-indexed reference type has at most Ref.null and one object per
integer ID. Include Ref.null regardless of the value of its unchecked tag selector. -/
private def enumerate (tag : Tag) : Nat → IntegerRef Tag
  | 0 => .null
  | n + 1 => .obj (if n % 2 = 0 then .ofNat (n / 2) else .negSucc (n / 2)) tag

/-- For a fixed tag the enumeration reaches every object with an integer ID. -/
private theorem covers {tag : Tag} (i : Int) : ∃ n, enumerate tag n = .obj i tag := by
  cases i with
  | ofNat j => exact ⟨2 * j + 1, by simp [enumerate]⟩
  | negSucc j => exact ⟨(2 * j + 1) + 1, by simp [enumerate, Nat.add_div]⟩

example {Tag : Type} (tag nullTag : Tag) (ticket : Real → IntegerRef Tag)
    (value : IntegerRef Tag → Real)
    (ticketTag : ∀ x, (match ticket x with | .null => nullTag | .obj _ t => t) = tag)
    (decode : ∀ x, value (ticket x) = x) : False := by
  obtain ⟨x, absent⟩ := missed (fun n => value (enumerate tag n))
  have t := ticketTag x
  cases r : ticket x with
  | null => exact absent 0 (by simpa [enumerate, r] using decode x)
  | obj i k =>
    simp only [r] at t
    cases t
    obtain ⟨n, eq⟩ := covers (tag := k) i
    exact absent n (by simpa [eq, r] using decode x)

/- The current native membership array can use exactly the same ticket carrier
and the same `Ref.tag` and `Ref.null` interpretations as the source. -/
example (n : Nat) :
    (∀ x, sourceValue (.ticket x) = x ∧ source.tag (.ticket x) = ()) ∧
    (∀ r, RefInventory.allocated source.null (RefInventory.bits source n) r ↔ source.live n r) :=
  ⟨fun _ => ⟨rfl, rfl⟩, RefInventory.allocated_bits source n⟩

#eval StrataTest.CounterFixtures.checkSourceCounterexample "ReferenceCardinality" "reachable"

end StrataTest.ReferenceCardinality
