/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Transform.FixtureLoader

/-! The source footprint constructors need not represent every Boolean table; a `Locs` is
any set of locations, and a quantifier over `Locs` ranges over all of them. Drives three
fixtures: QuantifiedFootprint (refused: its claim needs a binder over field ids),
QuantifiedFootprintCFG and FootprintSnapshots (labels pinned decisively, two monolithic
unknowns tolerated), plus Lean-side models and verdicts for quantifiers over `Locs`, `Locs`
in fields and containers, and polymorphic functions used at `Locs`, on both layouts. -/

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
  rawValidity textVerdicts)


-- A supplied or constructed footprint may be saved or returned by a helper.
-- Ref.null belongs to the unallocated set at each allocation and loop iteration.
#eval show IO Unit from do
  let program ← concreteFixture "FootprintSnapshots"
  let cfg ← concreteFixture "QuantifiedFootprintCFG"
  for layout in layouts do
    for solver in ["z3", "cvc5"] do
      let options := { Core.VerifyOptions.quiet with
        solver, solverTimeout := 10, vcgen := .symbolic }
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

-- Verification entry: "no footprint is every field of `o` but `balance`" needs a binder
-- over field ids and an id constant, and fields are API-only.
#eval show IO Unit from do
  let p ← fixture "QuantifiedFootprint"
  let .error err := Core.Heap.Concrete.elaborate p
    | throw (IO.userError "The concrete source admitted noSuchSet")
  for wanted in ["heapWellFormed (fields are API-only)", "quantifier over FieldId",
      "function balance: a parameter or the result stores a field id"] do
    unless err.message.contains wanted do
      throw (IO.userError err.message)

/-- Admit `client` and, on both layouts, prove every label in `valid` and none in
    `invalid`. -/
private def verdicts (name client : String) (valid invalid : List String) : IO Unit := do
  textVerdicts name client valid invalid
    { Core.VerifyOptions.quiet with useArrayTheory := true, solverTimeout := 10 }

-- A true law over every footprint holds; a false one is not certified.
#eval verdicts "lawOverLocs"
  "procedure law(h : Heap) {
     check [unionNone]: forall M : Locs :: Locs.subset(M, Locs.union(M, Locs.none()));
     check [noneAll]: forall M : Locs :: Locs.subset(M, Locs.none());
   };"
  ["unionNone"] ["noneAll"]

-- A lemma over footprints is proved, and assumed by no check.
#eval verdicts "lemmaOverLocs"
  "lemma [subsetUnion] (M : Locs, N : Locs): Locs.subset(M, Locs.union(M, N));
   procedure user(h : Heap) { check [reachable]: false; };"
  ["subsetUnion"] ["reachable"]

-- A footprint stored in a field round-trips.
#eval verdicts "locsField"
  "const Node.repr : Field Locs;
   const Node.val : Field int;
   procedure p(inout h : Heap, o : Ref) {
     h := Heap.write(h, o, Node.repr, Locs.at(o, Field.id(Node.val)));
     check [r]: Locs.mem(Heap.read(h, o, Node.repr), o, Field.id(Node.val));
     check [notR]: Locs.mem(Heap.read(h, o, Node.repr), o, Field.id(Node.repr));
   };"
  ["r"] ["notR"]

-- So does one stored in a map.
#eval verdicts "locsMap"
  "procedure p(h : Heap, o : Ref) {
     var m : Map int Locs;
     m := m[0 := Locs.none()];
     check [r]: Locs.subset(m[0], Locs.none());
     check [notR]: Locs.subset(Locs.object(o), m[0]);
   };"
  ["r"] ["notR"]

-- A generic helper used at `Locs`.
#eval verdicts "genericAtLocs"
  "function choose<a>(c : bool, x : a, y : a) : a { if c then x else y }
   procedure p(h : Heap, c : bool, A : Locs, B : Locs) {
     check [r]: Locs.subset(choose(c, A, A), A);
     check [notR]: Locs.subset(choose(c, A, B), A);
   };"
  ["r"] ["notR"]

-- A polymorphic recursive function, at `int` and at `Locs`.
#eval do
  for (name, elem) in [("polymorphicRecursion", "1"), ("polymorphicRecursionAtLocs", "Locs.none()")] do
    verdicts name ("datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
      rec function plen<a> (@[cases] xs : MyList a) : int
      { if MyList..isNil(xs) then 0 else int.add(1, plen(MyList..tl(xs))) };
      procedure p(h : Heap) {
        check [len]: plen(Cons(" ++ elem ++ ", Nil())) == 1;
        check [notLen]: plen(Cons(" ++ elem ++ ", Nil())) == 2;
      };")
      ["len"] ["notLen"]

end StrataTest.QuantifiedFootprint
