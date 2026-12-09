/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataTest.Transform.FixtureLoader
import StrataTest.Transform.TestSupport

/-! Exercise the source allocation laws and the shared membership, tag and mark
operations in both layouts. Also test the canonical admission check on entry/exit
contracts and on executable rollback. -/

section
open Core Core.Heap
open StrataTest.TestSupport (phaseOn)

private def linearExample : StrataDDM.Program :=
#strata
program Core;
const T : Tag;
procedure step(inout h : Heap, out r : Ref)
spec { ensures [exact]: Heap.allocatesExactly(old h,h,r); }
{ call Heap.new(inout h,T,out r); };
#end

private def rollbackExample : StrataDDM.Program :=
#strata
program Core;
const T : Tag;
procedure step(inout h : Heap) {
  var a : Ref; var b : Ref;
  call Heap.new(inout h,T,out a);
  h := old h;
  call Heap.new(inout h,T,out b);
  assert [sameChoice]: a == b;
};
#end

private def noAllocationExample : StrataDDM.Program :=
#strata
program Core;
procedure step(inout h : Heap,r : Ref)
spec {
  requires [liveInput]: r == Ref.null || Heap.allocated(h,r);
  ensures [noChange]: !Heap.allocatesExactly(old h,h,r);
}
{};
#end

private def exactMembershipCheck := #strata
program Core;
type Ref; type $__heapAlloc;
function |$__heap.Alloc.allocated|(a : $__heapAlloc, r : Ref) : bool;
function |$__heap.Alloc.allocatesExactly|(before : $__heapAlloc, after : $__heapAlloc,
  r : Ref) : bool;
procedure check(before : $__heapAlloc, after : $__heapAlloc, r : Ref) {
  assert [exactMembership]: |$__heap.Alloc.allocatesExactly|(before, after, r) ==
    (!|$__heap.Alloc.allocated|(before,r) && (forall o : Ref ::
      |$__heap.Alloc.allocated|(after,o) == (|$__heap.Alloc.allocated|(before,o) || o == r)));
};
#end

-- Arbitrary input tables include states whose private members at Ref.null differ.
#eval do
  let (p, errors) := translateEmbedded exactMembershipCheck
  unless errors.isEmpty do throw (IO.userError s!"exact membership: {errors}")
  let p : Program :=
    { decls := Allocation.allocationCore ++ p.decls.filter (fun (d : Decl) => d.getProc?.isSome) }
  let mut proved := false
  for solver in ["cvc5", "z3"] do
    let options := { VerifyOptions.quiet with solver, useArrayTheory := true, solverTimeout := 3 }
    let results ← (Strata.Core.verifyProgram p options).toIO IO.userError
    let (_, answer) ← StrataTest.CounterFixtures.rawValidity results "exactMembership" solver
    match answer.result with
    | .unsat => proved := true
    | .unknown _ => pure ()
    | r =>
      throw (IO.userError s!"{solver}: exact allocation disagrees with live membership: {repr r}")
  unless proved do
    throw (IO.userError "neither solver proved exact allocation against live membership")

private def requireOk {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

/-- Admission through `Heap.Concrete.elaborate`: accepted, or refused with `reason`. -/
private def checkAdmission (input : Program) (expected : Bool) (reason : String) : IO Unit := do
  match Concrete.elaborate input with
  | .ok _ => unless expected do throw (IO.userError s!"accepted, expected {reason}")
  | .error msg => unless !expected && msg.message.contains reason do
      throw (IO.userError msg.message)

/-- The operand rule guards the per-field projection, not admission: `elaborate`
    admits the client and the split declines it, reporting `reason`. -/
private def splitRefuses (input : Program) (reason : String) : IO Unit := do
  let elaborated ← requireOk ((Concrete.elaborate input).mapError toString)
  match phaseOn Strata.Core.passPerFieldModel elaborated with
  | .ok _ => throw (IO.userError s!"split accepted, expected {reason}")
  | .error msg => unless msg.contains reason do throw (IO.userError msg)

private def clientFromText := StrataTest.CounterFixtures.textClient "heapWF"

-- UnsoundLowering: `ok` may be false after allocation. If the singleton local type becomes
-- the target Ref, no fresh non-null reference exists and `assert ok` passes vacuously.
#eval do
  for name in ["Ref_impl", "Box", "Region", "Local"] do
    let client ← clientFromText (("procedure probe(inout h : Heap, t : Tag, ok : bool) { " ++
      "type LOCAL; var x : LOCAL; assume [singleton]: forall y : LOCAL :: y == x; " ++
      "var r : Ref; call Heap.new(inout h,t,out r); assert [bad]: ok; };").replace "LOCAL" name)
    checkAdmission client true ""
    -- Array-theory maps: finding the SAT witness needs a ground membership table;
    -- under the axiomatized default the Map axioms stall z3's model construction.
    let options := { VerifyOptions.quiet with
      solver := "z3", solverTimeout := 5, checkLevel := .full, useArrayTheory := true,
      solverOptions := #[("smt.mbqi", "true"), ("auto_config", "true")] }
    for layout in StrataTest.CounterFixtures.layouts do
      let site := s!"{StrataTest.CounterFixtures.layoutName layout}/{name}"
      let results ← StrataTest.CounterFixtures.verifyLayout client layout options
      let (_, answer) ← StrataTest.CounterFixtures.rawValidity results "bad" site
      unless answer.result.isSat do
        throw (IO.userError s!"{site}: expected SAT when ok is false, got {repr answer.result}")

-- The two client fields must stay distinct from the allocation table and the remaining fields.
#eval show IO Unit from do
  let p ← clientFromText "const $alloc : Field int; const $rest : Field int;
    procedure check(inout h : Heap, o : Ref) spec { requires [live]: Heap.allocated(h,o); } {
      h := Heap.write(h,o,$alloc,3); h := Heap.write(h,o,$rest,7);
      assert [first]: Heap.read(h,o,$alloc) == 3;
      assert [second]: Heap.read(h,o,$rest) == 7;
      assert [stillLive]: Heap.allocated(h,o);
    };"
  for layout in StrataTest.CounterFixtures.layouts do
    let results ← StrataTest.CounterFixtures.verifyLayout p layout .quiet
    for label in ["first", "second", "stillLive"] do
      unless results.any (fun r => r.obligation.label == label && r.isSuccess) do
        throw (IO.userError
          s!"{StrataTest.CounterFixtures.layoutName layout}: expected {label} to verify")

-- A client's function keeps its body even when its name resembles a datatype tester.
#eval do
  for (fn, ty, arg) in [
      ("Heap_impl..isMkHeap", "Heap", "h"),
      ("Locs_impl..is$__heap.mkFootprint", "Locs", "Locs.none()")] do
    let p ← clientFromText ("function |" ++ fn ++ "|(x : " ++ ty ++ ") : bool { false }
      procedure check(h : Heap) { assert [bad]: |" ++ fn ++ "|(" ++ arg ++ "); };")
    let elaborated ← requireOk ((Concrete.elaborate p).mapError toString)
    let (_, split) ← requireOk (phaseOn Strata.Core.passPerFieldModel elaborated)
    for (site, out) in [("elaborate", elaborated), ("perFieldModel", split)] do
      let some row := (out.factoryBeforeProcedure "check")[fn]?
        | throw (IO.userError s!"{site} lost {fn}")
      unless row.body matches some (.const _ (.boolConst false)) do
        throw (IO.userError s!"{site} changed the meaning of {fn}")

-- UnsoundLowering: the case expression on C returns false. Renaming its eliminator
-- to the unrelated function returning true makes the assertion pass on a Core AST input.
#eval show IO Unit from do
  let raw ← clientFromText "datatype |Heap..Client| { C() };
    function |Heap_impl..Client$Elim|(x : |Heap..Client|, b : bool) : bool { true }
    procedure elimCheck(h : Heap) { assert [bad]: false; };"
  let ctor : Expr := .op heapLoc ⟨"C", ()⟩ none
  let branch : Expr := .const heapLoc (.boolConst false)
  let elim := "Heap..Client$Elim"
  let raw : Program := { decls := raw.decls.map fun (d : Decl) => match d with
    | .proc q md => if q.header.name.name == "elimCheck" then
        .proc (q.mapExprs (fun _ => mkCall elim [ctor, branch])) md else d
    | _ => d }
  let checkEntry (p : Program) : IO Unit := do
    let some d := p.decls.find? (fun (d : Decl) => d.name.name == "elimCheck")
      | throw (IO.userError "missing elimCheck")
    let some assertE := (Core.Statements.allExprs d.statements).find? (fun (e : Expr) =>
      (Lambda.LExpr.getOps e).any (fun n => n.name.contains "$Elim"))
      | throw (IO.userError "missing eliminator call")
    unless (Lambda.LExpr.getOps assertE).any (·.name == elim) do
      throw (IO.userError "assertion calls another function")
    let some row := (p.factoryBeforeProcedure "elimCheck")[elim]?
      | throw (IO.userError "missing eliminator")
    unless (row.concreteEval.bind (fun eval => eval heapLoc none [ctor, branch])) == some branch do
      throw (IO.userError
        "the selected runtime function must compute false at C and the false branch")
  let elaborated ← requireOk ((Concrete.elaborate raw).mapError toString)
  let (_, split) ← requireOk (phaseOn Strata.Core.passPerFieldModel elaborated)
  for out in [elaborated, split] do
    checkEntry out

-- The empty subset and the allocation projection both discard a call whose source
-- precondition fails.
#eval do
  let bad := "function bad(x : Ref) : Ref requires false; { x }\n"
  let unsafeMask := "Locs.subset(Locs.none(),Locs.object(bad(x)))"
  for client in [
      "procedure masked(inout h : Heap, x : Ref) { assert [subset]: " ++ unsafeMask ++ "; };",
      "procedure masked(inout h : Heap, x : Ref) spec { ensures [mask]: " ++
        unsafeMask ++ "; } {};",
      "function masked(x : Ref) : bool { (forall n : int :: have y : Ref = x in
        Locs.subset(Locs.none(),Locs.object(bad(y)))) } procedure user(h : Heap) {};",
      "datatype MaybeRef { NoRef(), ARef(value : Ref) }; \
        procedure selected(h : Heap, x : MaybeRef) {
        assert [accessor]: Locs.subset(Locs.none(),Locs.object(MaybeRef..value(x))); };",
      "rec function loop(n : int, x : Ref) : Ref decreases n {
        if Locs.subset(Locs.none(),Locs.object(loop(n,x))) then x else x }; \
          procedure user(h : Heap) {};",
      "const F : Field Ref; procedure projected(inout h : Heap, x : Ref) { \
        assert [write]: Heap.allocated(Heap.write(h,x,F,bad(x)),x); };"
      ] do
    try splitRefuses (← clientFromText (bad ++ client)) "checks in heap operands"
    catch ex => throw (IO.userError s!"{client}\n{ex}")
  let isolated ← clientFromText (bad ++ "procedure isolated(inout h : Heap, x : Ref) {
    var y : Ref := bad(x); assert [subset]: Locs.subset(Locs.none(),Locs.object(y)); };")
  checkAdmission isolated true ""
  for layout in StrataTest.CounterFixtures.layouts do
    let results ← StrataTest.CounterFixtures.verifyLayout isolated layout
      { VerifyOptions.quiet with checkLevel := .full }
    unless results.any (fun vc => vc.obligation.label.contains "calls_bad" && vc.isFailure) do
      throw (IO.userError s!"{StrataTest.CounterFixtures.layoutName layout}: \
        initializing y lost bad's failing precondition: {results.format}")

#eval do
  for (source, expected) in [(linearExample, Bool.true), (rollbackExample, Bool.false)] do
    let (p, errors) := translateEmbedded source
    unless errors.isEmpty do throw (IO.userError s!"client source: {errors}")
    checkAdmission { decls := p.decls } expected "entry heap"
  let positive ← clientFromText "const F : Field int;
    procedure reader(inout h : Heap, r : Ref) spec { \
      ensures [atEntry]: Heap.read(h,r,F) == Heap.read(old h,r,F); } {
      assert [nested]: Heap.read(Heap.write(h,r,F,7),r,F) == 7;
    };"
  checkAdmission positive true ""
  for (client, reason) in [
      ("lemma [containerIdentity] (a : Sequence Heap, b : Sequence Heap) : a == b; \
        procedure user(inout h : Heap) {};", "quantified type of a stores a heap"),
      ("procedure onlyLocal() { var saved : Heap; };", "Heap local"),
      ("type Hidden := Heap; procedure aliasOnly(h : Hidden) {};", "stores a heap"),
      ("procedure two(a : Heap, b : Heap) {};", "one current heap input"),
      ("procedure snapshot(inout h : Heap) { var saved : Heap := h; };", "Heap local"),
      ("procedure clone(inout h : Heap) cfg start { start: { var saved : Heap := h; \
        return; } };", "Heap local"),
      ("procedure copy(out h : Heap) {};", "out parameter"),
      ("procedure havocHeap(inout h : Heap) { havoc h; };", "whole-heap havoc"),
      ("procedure guard(inout h : Heap, r : Ref) { if (Heap.allocated(old h,r)) {} else {} };",
        "entry heap"),
      ("procedure guard(inout h : Heap, r : Ref) cfg start { start: { \
        branch (Heap.allocated(old h,r)) goto a else goto b; } a: { return; } b: { return; } };",
        "entry heap"),
      ("procedure inv(inout h : Heap, r : Ref, c : bool) cfg start { start: { goto head; } \
        @[loopInvariant = (Heap.allocated(old h,r))] head: { \
        branch (c) goto head else goto done; } done: { return; } };", "entry heap") ] do
    checkAdmission (← clientFromText client) false reason
  -- Core's ordinary type checker also rejects modifying an input that is not inout.
  let readOnly ← clientFromText "const F : Field int;
    procedure mutate(h : Heap, r : Ref) { h := Heap.write(h,r,F,3); };"
  checkAdmission readOnly false "is modified but is not an output parameter"
  -- A footprint binder is the same observation in an assumption, a contract, or block metadata.
  let claim := "forall M : Locs :: exists k : FieldId :: Locs.mem(M,o,k) != (k != balance)"
  for client in [
      "procedure missing(h : Heap, o : Ref, balance : FieldId) spec { requires [missing]: " ++
        claim ++ "; } { assert [reachable]: false; };",
      "procedure check(h : Heap, o : Ref, balance : FieldId, repeat : bool) \
        cfg entry { entry: { goto head; } " ++
        "@[loopInvariant = (" ++ claim ++
          ")] head: { branch (repeat) goto head else goto done; } done: { return; } };",
      -- A binder over the record can enumerate its footprint field just as directly.
      "datatype Envelope () { Wrap(mask : Locs) }; procedure probe(h : Heap) { " ++
        "assert [empty]: exists w : Envelope :: Envelope..mask!(w) == Locs.none(); };",
      -- Function equality compares their results at every possible footprint.
      "const o : Ref; const balance : FieldId; " ++
        "function missing(m : Locs) : bool { \
          exists k : FieldId :: Locs.mem(m,o,k) != (k != balance) } " ++
        "function yes(m : Locs) : bool { true } " ++
        "procedure probe(h : Heap) { assume missing == yes; assert [reachable]: false; };",
      -- Instantiating the type variable would put the hidden binder over Locs.
      "function allEqual<t>(v : t) : bool { forall u : t :: u == v } " ++
        "procedure probe(h : Heap) { assert [oneSet]: allEqual(Locs.none()); };"
    ] do
    checkAdmission (← clientFromText client) false "heapWellFormed (footprint observations)"
  -- The factory checks a polymorphic function axiom at every type, even with no calls.
  let poly ← clientFromText "function enumerate<t>(x : t) : bool; procedure check(h : Heap) {};"
  let unused : Program := { poly with decls := poly.decls.map fun (d : Core.Decl) => match d with
    | Core.Decl.func f md => if f.name.name == "enumerate" then
        let t := f.inputs.values.head!
        let x : Core.Expression.Expr := Lambda.LExpr.fvar heapLoc f.inputs.keys.head! (some t)
        let only : Core.Expression.Expr := Lambda.LExpr.quant heapLoc .all "y" (some t)
          (Lambda.LExpr.noTrigger heapLoc)
          (.eq heapLoc (.bvar heapLoc 0) x)
        Core.Decl.func { f with axioms := [only] } md
      else d
    | _ => d }
  checkAdmission unused false "ranges implicitly over footprint or polymorphic values"

-- `x` covers an arbitrary old or new reference. The separate failing control
-- checks that the constraints imposed at the allocation site admit a witness.
#eval do
  let program ← StrataTest.CounterFixtures.fixture "AllocationLaws"
  let (input, errors) := translateEmbedded noAllocationExample
  unless errors.isEmpty do throw (IO.userError s!"source: {errors}")
  let noAllocation : Program := { decls := input.decls }
  for layout in StrataTest.CounterFixtures.layouts do
    let site := StrataTest.CounterFixtures.layoutName layout
    let results ← StrataTest.CounterFixtures.verifyLayout program layout .quiet
    for label in ["newIsLive", "newWasDead", "nonNull", "requestedTag", "membership",
        "growth", "exact"] do
      unless results.any (fun vc => vc.obligation.label == label && vc.isSuccess) do
        throw (IO.userError s!"{site}: allocation law {label} did not pass")
    let (possible, raw) ← StrataTest.CounterFixtures.rawValidity results "possible" site
    unless !possible.isSuccess && (raw.result.isSat || (raw.result matches .unknown _)) do
      throw (IO.userError s!"{site}: the allocation-site constraints lost their witness")
    let noChange ← StrataTest.CounterFixtures.verifyLayout noAllocation layout .quiet
    unless noChange.any (fun vc => vc.obligation.label == "noChange" && vc.isSuccess) do
      throw (IO.userError s!"{site}: an unchanged heap cannot allocate")

#eval do
  let program ← StrataTest.CounterFixtures.fixture "AllocationChoice"
  -- `noRoom` compares the unallocated footprint with a finite footprint; the front
  -- end refuses it. The remaining procedures (a saved-footprint variable restored
  -- by an assume) stay admissible.
  checkAdmission program false "heapWellFormed (reserve comparisons)"
  let withoutNoRoom : Program :=
    { program with decls := program.decls.filter (·.name.name != "noRoom") }
  checkAdmission withoutNoRoom true ""
  -- Array-theory maps, as above: the SAT witness needs a ground membership table.
  let options := { VerifyOptions.quiet with
    solver := "z3", solverTimeout := 3, useArrayTheory := true,
    solverOptions := #[("smt.mbqi", "true"), ("auto_config", "true")] }
  for layout in StrataTest.CounterFixtures.layouts do
    let site := StrataTest.CounterFixtures.layoutName layout
    let targetOptions := { options with proceduresToVerify := some ["allocateAgain"] }
    let results ← StrataTest.CounterFixtures.verifyLayout withoutNoRoom layout targetOptions
    let (_, answer) ← StrataTest.CounterFixtures.rawValidity results "mustReplay" site
    match answer.result with
    | .sat _ => pure ()
    -- The monolithic query quantifies over the allocation table; z3 may not
    -- construct the witness, but it must never prove the second choice equal.
    | .unknown _ =>
      if layout.isSome then throw (IO.userError s!"{site}: expected a different second choice")
    | r => throw (IO.userError s!"{site}: expected a different second choice, got {repr r}")

end

section
open Core Core.Heap

private def ancillaryIdentityUses :=
#strata
program Core;
const amount : Field int;
function observePair(a : Heap, b : Heap) : bool { true }
function mark(p : bool) : bool { p }
rec function count(a : Heap, b : Heap, n : int) : int
  decreases (if a == b then n else n)
{ if int.le(n,0) then 0 else count(a,b,int.sub(n,1)) };
axiom [pairTrigger] (a : Heap, b : Heap) { mark(a == b) } : observePair(a,b) == true;
lemma [lemmaTrigger] (a : Heap, b : Heap) { mark(a == b) } : true;
lemma [attached] (a : Heap, b : Heap) : a == b;
function first<a>(w : Sequence a) : a;
function other<a>() : a;
function singleton<a>(w : Sequence a) : bool { forall x : a, y : a :: x == y }
procedure genericEquality(inout h : Heap)
spec { ensures [rawEquality]: first(Sequence.empty<Heap>()) == other(); } {};
procedure genericQuantifier(inout h : Heap)
spec { ensures [cardinality]: singleton(Sequence.empty<Heap>()); } {};
#end

-- Frontends constructing Core ASTs can attach axioms even to a nullary field declaration.
#eval show IO Unit from do
  let (source, errors) := translateEmbedded ancillaryIdentityUses
  unless errors.isEmpty do throw (IO.userError s!"ancillary heap uses: {errors}")
  let some attached := source.decls.findSome? (fun (d : Decl) => match d with
      | .lemma l _ => if l.name == "attached" then some l.e else none | _ => none)
    | throw (IO.userError "missing field-constant axiom")
  let client : List Decl := source.decls.filterMap fun (d : Decl) => match d with
    | .lemma l _ => if l.name == "attached" then none else some d
    | .func f md =>
      let f := if f.name.name == "amount" then { f with axioms := [attached] } else f
      some (.func f md)
    | _ => some d
  let p : Program := { decls := client }
  let .error msg := Concrete.elaborate p
    | throw (IO.userError "elaboration admitted the ancillary heap identity uses")
  let errorsToFind : List String := ["function count: heap equality",
    "axiom pairTrigger: heap equality",
    "axiom lemmaTrigger: heap equality", "function amount: quantifier over Heap",
    "procedure genericEquality: first uses Heap",
    "procedure genericQuantifier: singleton uses Heap"]
  for problem in errorsToFind do
    unless (msg.message.splitOn problem).length > 1 do
      throw (IO.userError s!"missing {problem} in {msg.message}")

end
