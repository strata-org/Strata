/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Transform.FixtureLoader

/-! The source footprint constructors need not represent every Boolean table. -/

namespace StrataTest.QuantifiedFootprint

private inductive Ref (Tag : Type) where
  | null
  | obj (id : Int) (tag : Tag)
  deriving DecidableEq

private abbrev LocationSet := Ref Bool → Nat → Prop

/-- The source carrier can consist of the location sets denoted by finite
constructor expressions, with ordinary extensional equality. `column` covers
`at`, `objs` and `unallocatedAt`. An inventory of finitely many object IDs has
an upper bound, which is the only fact about it needed below. -/
private inductive SourceSet : LocationSet → Prop where
  | empty : SourceSet (fun _ _ => False)
  | object (p : Ref Bool) : SourceSet (fun r _ => r = p)
  | column (selected : Ref Bool → Prop) (j : Nat) : SourceSet (fun r k => selected r ∧ k = j)
  | unallocated (maxLive : Int) (live : Ref Bool → Prop)
      (bounded : ∀ tag id, maxLive < id → ¬live (.obj id tag)) :
      SourceSet (fun r _ => ¬live r)
  | union {A B : LocationSet} : SourceSet A → SourceSet B → SourceSet (fun r k => A r k ∨ B r k)

/-- For every footprint built from the source constructors, sufficiently large object and
    field IDs have the same membership at either tag. -/
private theorem sameMembershipFarAway {A : LocationSet} (generated : SourceSet A) :
    ∃ n : Nat, ∀ i : Int, ∀ k : Nat, (n : Int) < i → n < k →
      (A (.obj i true) k ↔ A (.obj i false) k) := by
  induction generated with
  | empty => exact ⟨0, fun _ _ _ _ => Iff.rfl⟩
  | object p =>
    cases p with
    | null => exact ⟨0, by simp⟩
    | obj id tag =>
      refine ⟨id.toNat, ?_⟩
      intro i k hi _
      have h : i ≠ id := by omega
      simp [h]
  | column selected j =>
    refine ⟨j, ?_⟩
    intro i k _ hk
    simp [Nat.ne_of_gt hk]
  | unallocated maxLive live bounded =>
    refine ⟨maxLive.toNat, ?_⟩
    intro i k hi _
    have bound : maxLive < i := by omega
    exact ⟨fun _ => bounded false i bound, fun _ => bounded true i bound⟩
  | union _ _ ihA ihB =>
    obtain ⟨m, hm⟩ := ihA
    obtain ⟨n, hn⟩ := ihB
    refine ⟨max m n, ?_⟩
    intro i k hi hk
    exact or_congr (hm i k (by omega) (by omega)) (hn i k (by omega) (by omega))

-- A source entry can take the empty inventory and all blue and all red rows as
-- its selectors. Every source inventory can be finite and still admit fresh IDs
-- of either tag. No footprint in this carrier meets the assertion.
example : ¬ ∃ A : LocationSet, SourceSet A ∧ ∀ i : Int, ∀ k : Nat,
    A (.obj i true) k ∧ ¬A (.obj i false) k := by
  rintro ⟨A, hA, separates⟩
  obtain ⟨n, h⟩ := sameMembershipFarAway hA
  have s := separates ((n : Int) + 1) (n + 1)
  exact s.2 ((h _ _ (by omega) (by omega)).mp s.1)

-- A builder law for every native inventory forces a separating footprint even
-- when the source has no such finite inventory.
example {Locs : Type} (mem : Locs → Ref Bool → Nat → Prop)
    (unallocated : (Ref Bool → Bool) → Locs)
    (mem_unallocated : ∀ bits r k, mem (unallocated bits) r k ↔ bits r = false) :
    ∃ A : Locs, ∀ i : Int, ∀ k : Nat, mem A (.obj i true) k ∧ ¬mem A (.obj i false) k := by
  let red : Ref Bool → Bool := fun r => match r with | .obj _ false => true | _ => false
  refine ⟨unallocated red, ?_⟩
  intro i k
  simp [mem_unallocated, red]

open StrataTest.CounterFixtures (fixture concreteFixture verifyLayout layouts layoutName
  rawValidity)


-- A supplied or constructed footprint may be saved or returned by a helper.
-- Ref.null belongs to the unallocated set at each allocation and loop iteration.
#eval show IO Unit from do
  let program ← concreteFixture "FootprintSnapshots"
  let cfg ← concreteFixture "QuantifiedFootprintCFG"
  for layout in layouts do
    for solver in ["z3", "cvc5"] do
      let options := { Core.VerifyOptions.quiet with
        solver, solverTimeout := 2, vcgen := .symbolic }
      let structured ← verifyLayout program layout options
      let graph ← verifyLayout cfg layout { options with vcgen := .symexec .never }
      for label in ["nullAtField", "escapedNull", "wasDead", "nowLive", "intermediateNull",
          "structuredHead", "structuredExit", "cfgHead", "cfgIntermediate"] do
        let site := s!"{layoutName layout}/{solver}/{label}"
        let (_, answer) ← rawValidity (structured ++ graph) label site
        -- The monolithic table can leave the new reference's membership unknown.
        -- The per-field backend proves every snapshot.
        let mayBeUnknown := layout.isNone &&
          (label == "nowLive" || (solver == "z3" && label == "wasDead"))
        unless answer.result == .unsat || (mayBeUnknown && (answer.result matches .unknown _)) do
          throw (IO.userError s!"{site}: unexpected raw verdict {repr answer.result}")

-- Verification entry: the concrete elaboration refuses the footprint observation.
#eval show IO Unit from do
  let p ← fixture "QuantifiedFootprint"
  let .error err := Core.Heap.Concrete.elaborate p
    | throw (IO.userError "The concrete source admitted noSuchSet")
  unless err.message.contains "heapWellFormed (footprint observations)" do
    throw (IO.userError err.message)

end StrataTest.QuantifiedFootprint
