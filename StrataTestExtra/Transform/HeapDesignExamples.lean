/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Transform.FixtureLoader

open StrataTest.CounterFixtures

-- These fixtures are rejected before verification: the reader refuses clients naming the
-- internal Alloc type, and `heapWellFormed` refuses the rest; each pinned message names
-- the failing declaration and rule.
#eval show IO Unit from do
  for (name, reason) in [
      ("AllocatorEquality", "Undeclared type or category Alloc."),
      ("EveryReferenceBorn", "Undeclared type or category Alloc."),
      ("DelayedFieldDistinct", "the name $__heap.$fieldId.x starts with `$__`"),
      ("EveryHeapHasRoom", "axiom every: an axiom may not bind a heap"),
      ("EveryHeapHasRoomDirect", "axiom every: an axiom may not bind a heap"),
      ("FiniteSupportField", "axiom Gfin: an axiom may not bind a heap"),
      ("OverwriteHeapEquality", "procedure writeBack: heap equality"),
      ("PolymorphicSequenceObservation",
        "function blankKey: a parameter or the result stores a field id"),
      ("PrincipalFrame", "procedure pf: quantifier over FieldId"),
      ("RecursiveResidualMap", "function allBut: a parameter or the result stores a field id")] do
    let .error err ← (concreteFixture ("Design/" ++ name)).toBaseIO
      | throw (IO.userError s!"{name}: unexpectedly admitted")
    unless err.toString.contains reason do
      throw (IO.userError s!"{name}: expected {reason}, got {err}")

-- A counterexample or an inconclusive solver answer is acceptable for these false claims.
#eval show IO Unit from do
  for (name, labels) in [
      ("BoundedKeys", ["boundedKeys"]),
      ("ComplementaryInventories", ["sepFalse"]),
      ("EqualDepthAllocation", ["sameAtSameDepth"]),
      ("FieldMapRepresentable", ["representable"]),
      ("FreshFieldDefault", ["wrongFreshDefault"]),
      ("OrderCells", ["leftZero", "rightNonzero"]),
      ("PolymorphicMasks", ["A"]),
      ("PolymorphicWrites", ["A"]),
      ("RecursiveAllocationCarrier", ["afterCarrierConstraint"]),
      ("RecursiveMapMarker", ["genericMap"]),
      ("ReserveObservations", ["hasRoom", "reserve"]),
      ("RoomAtTag", ["roomForTag"]),
      ("ScalarFailures", ["intWrongPure"]),
      ("TagSizes", ["reachable"]),
      ("UnconditionalFootprintEquation", ["observer_terminates_1"]),
      ("UnnamedFieldFrame", ["onlyBalance"])] do
    for label in labels do
      checkSourceCounterexample ("Design/" ++ name) label

private def options : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with
    solver := "z3", vcgen := .wp, useArrayTheory := true, solverTimeout := 10 }

-- CardinalityAssumptions is admitted: the reader accepts it, and on both layouts the solver
-- checks each goal. The goals hold vacuously, so their verdicts are not pinned.
#eval show IO Unit from do
  let _ ← concreteFixture "Design/CardinalityAssumptions"
  let program ← fixture "Design/CardinalityAssumptions"
  for layout in layouts do
    let rs ← verifyLayout program layout options
    for label in ["pathoGoal", "pathoGoal2"] do
      let _ ← checkedLabel rs s!"CardinalityAssumptions/{layoutName layout}" label

-- Design choices the concrete heap satisfies: the listed asserts verify, and
-- FramedCallCompletion's false call precondition R keeps failing on both layouts.
#eval show IO Unit from do
  let boxed ← fixture "Design/BoxedStore"
  let rs ← (Strata.Core.verifyProgram boxed options).toIO IO.userError
  for label in ["boxInv", "writeBack"] do
    unless (← checkedLabel rs "BoxedStore" label).isSuccess do
      throw (IO.userError s!"BoxedStore: expected {label} to verify with native arrays")
  let wrapper ← fixture "Design/FramedCallCompletion"
  for layout in layouts do
    for (name, labels) in [("FrameAfterOverwrite", ["absorb", "u_eq"]),
                           ("FreshFieldDefault", ["preserved"])] do
      let rs ← verifyLayout (← fixture ("Design/" ++ name)) layout options
      for label in labels do
        unless (← checkedLabel rs name label).isSuccess do
          throw (IO.userError s!"{name}/{layoutName layout}: expected {label} to verify")
    let rs ← verifyLayout wrapper layout options
    let #[pre] := rs.filter (·.obligation.label.startsWith "$__callElimAssert_R_")
      | throw (IO.userError "FramedCallCompletion: missing or ambiguous call precondition R")
    let vc ← checkedLabel rs "FramedCallCompletion" pre.obligation.label
    let (_, answer) ← rawValidity rs pre.obligation.label "FramedCallCompletion"
    unless !vc.isSuccess && (answer.result.isSat || (answer.result matches .unknown _)) do
      throw (IO.userError s!"FramedCallCompletion/{layoutName layout}: false precondition R: {vc.formatOutcome}")

-- For model-dependent claims, a confirmed monolithic failure must survive the split.
#eval show IO Unit from do
  for (name, label) in [
      ("FieldMapSelfWrite", "selfWrite"),
      ("TwoFieldCoverage", "anotherLocation")] do
    let p ← fixture ("Design/" ++ name)
    let source ← checkedLabel (← verifyLayout p none options) name label
    let split ← checkedLabel (← verifyLayout p (some Strata.Core.passPerFieldModel) options) name label
    if source.isFailure && split.isSuccess then
      throw (IO.userError s!"{name}: the per-field split proved a failing source obligation {label}")

/-! ## What a quantifier over `Heap` ranges over

In the monolithic encoding a heap is a wrapping of the same `Map Ref bool` sort clients
write, so an axiom over every heap is an axiom over every table. The pair below is the
essence: `[every]` grants each heap an unallocated reference, as `EveryHeapHasRoom` does,
and `[allTrue]` names a total table, whose wrapping refutes `[every]` — an inconsistent
axiom set, under which `assert [reachable]: false` holds vacuously once a solver finds
the instantiation (z3 does under `smt.mbqi=true`). No axiom binds a heap, so the
elaboration refuses `[every]`, here and in its `int`-indexed and `Map int Ref` spellings.
The last program is the same pair with the disguise removed: the quantifier ranges over
the tables themselves, no heap involved. At this suite's settings every solver returns
its uncertainty, and this battery pins that its false claim is not certified. -/
#eval show IO Unit from do
  let full := "const full : Map Ref bool;\naxiom [allTrue] (r : Ref): full[r] == true;\n\
    procedure |check|() { check [reachable]: false; };"
  for (name, room) in [
      ("roomMeetsTable",
        "function room(h : Heap) : bool { exists r : Ref :: r != Ref.null && !Heap.allocated(h,r) }"),
      ("roomAtIndex", "function f(i : int) : Ref;\n\
        function room(h : Heap) : bool { exists i : int :: f(i) != Ref.null && !Heap.allocated(h, f(i)) }"),
      ("roomInMap", "const m : Map int Ref;\n\
        function room(h : Heap) : bool { exists i : int :: m[i] != Ref.null && !Heap.allocated(h, m[i]) }")] do
    let p ← textClient name (room ++ "\naxiom [every] (h : Heap): room(h) == true;\n" ++ full)
    match Core.Heap.Concrete.elaborate p with
    | .ok _ => throw (IO.userError s!"{name}: admitted an axiom over every heap")
    | .error msg =>
      unless msg.message.contains "axiom every: an axiom may not bind a heap" do
        throw (IO.userError s!"{name}: {msg.message}")
  let plain ← textClient "everyTableSomewhereFalse" "axiom [every] (m : Map int bool): exists i : int :: m[i] == false;
const full : Map int bool;
axiom [allTrue] (i : int): full[i] == true;
procedure |check|() { check [reachable]: false; };"
  for solver in ["cvc5", "z3"] do
    let opts := { Core.VerifyOptions.quiet with solver, solverTimeout := 10 }
    let rs ← (Strata.Core.verifyProgram plain opts).toIO IO.userError
    let r ← checkedLabel rs s!"everyTableSomewhereFalse/{solver}" "reachable"
    if r.isSuccess then
      throw (IO.userError s!"everyTableSomewhereFalse/{solver}: certified assert false at default settings")
