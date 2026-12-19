/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.HeapProofs.FreshAllocation
import StrataTest.Transform.FixtureLoader
import Strata.Transform.HeapLowering.PerField

/-! The lowering can store any liveness predicate in a Core function. A client's
own table type or `Map` read operation can observe a smaller family of predicates.
With native SMT maps, the SMT encoder represents maps and functions by the same sort. -/
namespace StrataTest.NativeArrayProofBoundary

open Core.Heap.Proofs.FreshAllocation

-- Core function types already contain every function, in every interpretation.
example (tc : Lambda.TyConstrInterp) (i v : Lambda.LSort)
    (f : Lambda.SortDenote tc i → Lambda.SortDenote tc v) :
    ∃ a : Lambda.SortDenote tc (.tcons "arrow" [i, v]), ∀ k, a k = f k :=
  ⟨f, fun _ => rfl⟩

private inductive Ref where
  | null
  | row (i : Int)
  | fresh (n : Nat)
  deriving DecidableEq

/-- The initial heap contains the nonnegative rows. Allocation can always
return a fresh reference disjoint from all integer-indexed rows. -/
private def source : Source Ref Unit Nat where
  null := .null
  tag := fun _ => ()
  live := fun n r => match r with | .null => False | .row i => 0 ≤ i | .fresh j => j < n
  fresh := fun n _ => .fresh n
  add := fun n _ => n + 1
  fresh_unallocated := by simp
  fresh_not_null := by simp
  fresh_tag := by simp
  null_unallocated := by simp
  add_exactly := by
    intro n _ r
    cases r <;> simp <;> omega

/-- The client in `ObservableAllocationArray` declares its own table type and
lookup. They can have one table that reads false everywhere, even on a live row. -/
example : ∃ get : Unit → Ref → Bool, source.live 0 (.row 0) ∧
    ∀ a, get a (.row 0) = false :=
  ⟨fun _ _ => false, Int.le_refl _, fun _ => rfl⟩

/-- Extensional arrays closed under arbitrary single-key stores need not
realize every function. Here each array's reads on the two integer tails must
eventually share one value. Reads on `null` and `fresh` references are free. -/
private def ArrayFamily := {f : Ref → Bool // ∃ (n : Nat) (b : Bool),
  ∀ i : Int, (i < -(n : Int) ∨ (n : Int) < i) → f (.row i) = b}

private def set (a : ArrayFamily) (r : Ref) (v : Bool) : ArrayFamily := by
  refine ⟨fun q => if q = r then v else a.val q, ?_⟩
  obtain ⟨n, b, tail⟩ := a.property
  cases r with
  | null | fresh =>
    exact ⟨n, b, fun i hi => by simpa using tail i hi⟩
  | row j =>
    refine ⟨n + j.natAbs, b, fun i hi => ?_⟩
    have bounds : -(j.natAbs : Int) ≤ j ∧ j ≤ (j.natAbs : Int) := by cases j <;> simp <;> omega
    have ne : i ≠ j := by omega
    simpa [ne] using tail i (by omega)

example (b : Bool) : ∃ a : ArrayFamily, ∀ r, a.val r = b :=
  ⟨⟨fun _ => b, 0, b, fun _ _ => rfl⟩, fun _ => rfl⟩

example (a a' : ArrayFamily) (h : ∀ r, a.val r = a'.val r) : a = a' :=
  Subtype.ext (funext h)

example (a : ArrayFamily) (r q : Ref) (b : Bool) :
    (set a r b).val q = (if q = r then b else a.val q) := rfl

/-- Every table that is constant outside a finite range disagrees somewhere with the set of
    nonnegative rows. -/
private theorem missesLive (a : ArrayFamily) : ∃ i : Int, a.val (.row i) ≠ decide (0 ≤ i) := by
  obtain ⟨n, b, tail⟩ := a.property
  cases b with
  | false =>
    refine ⟨n + 1, ?_⟩
    rw [tail _ (.inr (by omega))]
    simp [show 0 ≤ (n : Int) + 1 by omega]
  | true =>
    refine ⟨-(n : Int) - 1, ?_⟩
    rw [tail _ (.inl (by omega))]
    simp
    omega

/-- No member of this family records the initially live rows. -/
example : (∀ i : Int, source.live 0 (.row i) ↔ 0 ≤ i) ∧
    ¬ ∃ a : ArrayFamily, ∀ i : Int, a.val (.row i) = decide (0 ≤ i) := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  rintro ⟨a, same⟩
  obtain ⟨i, diff⟩ := missesLive a
  exact diff (same i)

/-- `Map` denotes a full function carrier. Its `select` and `update` operators
are interpreted separately. Projecting onto this family obeys the constant-map
and read-over-write laws yet omits the initial liveness predicate. -/
private noncomputable def observed (m : Ref → Bool) : ArrayFamily := by
  classical
  exact if h : ∃ (n : Nat) (b : Bool),
      ∀ i : Int, (i < -(n : Int) ∨ (n : Int) < i) → m (.row i) = b
    then ⟨m, h⟩ else ⟨fun _ => false, 0, false, fun _ _ => rfl⟩

/-- Projecting a table already constant outside a finite range preserves every entry. -/
private theorem observed_val (a : ArrayFamily) : observed a.val = a := by
  classical
  cases a with
  | mk f h =>
    change observed f = ⟨f, h⟩
    unfold observed
    exact dite_eq_left h

example (b : Bool) : (observed (fun _ => b)).val = fun _ => b := by
  let c : ArrayFamily := ⟨fun _ => b, 0, b, fun _ _ => rfl⟩
  exact congrArg Subtype.val (observed_val c)

example (m : Ref → Bool) (r q : Ref) (b : Bool) :
    (observed (set (observed m) r b).val).val q =
      (if q = r then b else (observed m).val q) := by
  rw [observed_val]
  rfl

/-- In `ObservableAllocationWitness`, `base` can be row zero, and `miss` can
return a disagreeing row for every map. This proves the allocation and map
components of the countermodel; a full Core entry is outside this file's scope. -/
example : ∃ (base : Ref) (miss : (Ref → Bool) → Ref), source.live 0 base ∧
    ¬ ∃ a : Ref → Bool, (observed a).val base = true ∧
      (miss a = .null ∨ ((observed a).val (miss a) = true ↔ source.live 0 (miss a))) := by
  refine ⟨.row 0, fun a => .row (Classical.choose (missesLive (observed a))), Int.le_refl _, ?_⟩
  rintro ⟨a, _, impossible | agrees⟩
  · cases impossible
  · let i := Classical.choose (missesLive (observed a))
    have diff : (observed a).val (.row i) ≠ decide (0 ≤ i) :=
      Classical.choose_spec (missesLive (observed a))
    change ((observed a).val (.row i) = true ↔ 0 ≤ i) at agrees
    by_cases live : 0 ≤ i
    · exact diff (by simpa [live] using (agrees.mpr live))
    · cases read : (observed a).val (.row i)
      · exact diff (by simp [read, live])
      · exact live (agrees.mp read)

/-- When the client can quantify over the storage type and reads have the same
meaning, clearing its null entry realizes the exact liveness profile. -/
example {A : Type} (get : A → Ref → Bool) (set : A → Ref → Bool → A)
    (readSet : ∀ a r b q, get (set a r b) q = if q = r then b else get a q)
    (members : A) (nullRef : Ref) (row : Int → Ref) :
    ∃ a, ∀ i, get a (row i) = true ↔ RefInventory.allocated nullRef (get members) (row i) := by
  refine ⟨set members nullRef false, fun i => ?_⟩
  by_cases h : row i = nullRef <;> simp [readSet, RefInventory.allocated, h]

/-- For the second fixture the inventory itself witnesses the assertion. -/
example {A : Type} (get : A → Ref → Bool) (members : A) (nullRef base : Ref) (miss : A → Ref)
    (live : RefInventory.allocated nullRef (get members) base) :
    ∃ a, get a base = true ∧ (miss a = nullRef ∨
      (get a (miss a) = true ↔ RefInventory.allocated nullRef (get members) (miss a))) := by
  refine ⟨members, live.2, ?_⟩
  by_cases h : miss members = nullRef
  · exact Or.inl h
  · exact Or.inr ⟨fun read => ⟨h, read⟩, And.right⟩

open Core Core.Heap Core.Heap.Hosting

/-- With all functions available and ordinary lookup, the concrete membership
predicate itself meets the client's assertion, even when `miss` observes the
chosen map. The array laws tested above alone do not establish this premise. -/
example {R : Type} (allocated : R → Bool) (nullRef base : R)
    (live : allocated base = true) (miss : (R → Bool) → R) :
    ∃ a : R → Bool, a base = true ∧
      (miss a = nullRef ∨ a (miss a) = allocated (miss a)) :=
  ⟨allocated, live, Or.inr rfl⟩

-- Distinguish a public map, a client-defined lookup, and the same lookup without
-- a live-entry assumption. The latter supplies a strict, reachable SAT control.
#eval show IO Unit from do
  let witness ← StrataTest.CounterFixtures.concreteFixture "ObservableAllocationWitness"
  let misses ← StrataTest.CounterFixtures.concreteFixture "ObservableAllocationArray"
  let control ← StrataTest.CounterFixtures.textClient "lookupControl" "type NativeArray;
    function NativeArray.get(a : NativeArray, r : Ref) : bool { false }
    procedure probe(h : Heap, r : Ref) {
      check [someTrue]: exists a : NativeArray :: NativeArray.get(a,r);
    };"
  for solver in ["cvc5", "z3"] do
    for layout in StrataTest.CounterFixtures.layouts do
      let options := { VerifyOptions.quiet with
        solver, solverTimeout := 10, useArrayTheory := true }
      let site := s!"{solver}/{StrataTest.CounterFixtures.layoutName layout}"
      let rs ← StrataTest.CounterFixtures.verifyLayout witness layout options
      let (vc, raw) ← StrataTest.CounterFixtures.rawValidity rs "liveSet" site
      unless raw.result == .unsat && vc.isSuccess do
        throw (IO.userError s!"{site}: expected the public map to witness liveness")
      let rs ← StrataTest.CounterFixtures.verifyLayout control layout options
      let (vc, raw) ← StrataTest.CounterFixtures.rawValidity rs "someTrue" site
      unless (raw.result matches .sat _) && !vc.isSuccess &&
          (layout.isSome || vc.isFailure) do
        throw (IO.userError s!"{site}: expected SAT for the constant-false lookup control")
      let rs ← StrataTest.CounterFixtures.verifyLayout misses layout options
      let (vc, raw) ← StrataTest.CounterFixtures.rawValidity rs "liveSet" site
      let acceptable := match raw.result with
        | .unknown _ => vc.formatOutcome == "❓ unknown"
        | .sat _ => !vc.isSuccess && (layout.isSome || vc.isFailure)
        | _ => false
      unless acceptable do
        throw (IO.userError
          s!"{site}: constant-false lookup on a live reference: {vc.formatOutcome}")

end StrataTest.NativeArrayProofBoundary
