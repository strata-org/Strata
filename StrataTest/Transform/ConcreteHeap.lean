/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Cli.CoreCommands
meta import Strata.Languages.Core.ConcreteHeap
meta import Strata.Languages.Core.DDMTransform.ASTtoCST
meta import StrataTest.Transform.FixtureLoader
meta import StrataDDM.Integration.Lean.HashCommands -- shake: keep

/-! Tests of the opt-in source heap through the Core CLI reader, translator and verifier. -/

meta section
open Core Core.Heap Core.Heap.Concrete Lambda

private def readSource (source : String) (enabled : Bool) : IO Program :=
  IO.FS.withTempFile fun handle file => do
    handle.putStr ("program Core;\n" ++ source)
    handle.flush
    let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
    let (parsed, _) ← Strata.Cli.readStrataProgram fm file.toString
    IO.ofExcept (Strata.strataProgramToCore parsed (heapApi := enabled))

-- The free set has no finite description: the reserve-probe fixture is refused up
-- front instead of deciding its labels against a supply condition in the query.
#eval show IO Unit from do
  match ← (StrataTest.CounterFixtures.concreteFixture "AllocationReserve").toBaseIO with
  | .ok _ => throw (IO.userError "AllocationReserve: expected a reserve-comparisons refusal.")
  | .error e =>
    let msg := toString e
    unless (msg.splitOn "heapWellFormed (reserve comparisons)").length ≥ 2 do
      throw (IO.userError s!"AllocationReserve: expected a reserve-comparisons refusal, got: {msg}")
    -- The rule labels each finding `: {label}: compares`, so match that shape rather
    -- than the bare label, which could occur in unrelated text.
    for name in ["full", "useLastFree", "stillRoom"] do
      unless (msg.splitOn s!": {name}: compares").length ≥ 2 do
        throw (IO.userError s!"AllocationReserve: the refusal does not name {name}: {msg}")
    if (msg.splitOn ": ordinary:").length ≥ 2 then
      throw (IO.userError s!"AllocationReserve: the refusal wrongly names ordinary: {msg}")

-- An allocation never blocks its continuation: with no supply condition anywhere in
-- the query, the failing assertion after `Heap.new` keeps a satisfiable control.
#eval show IO Unit from do
  let source ← readSource "
    procedure ordinary(inout h : Heap, t : Tag, out r : Ref) {
      call Heap.new(inout h, t, out r);
      assert [ordinaryReachable]: false;
    };" true
  for solver in ["z3", "cvc5"] do
    let options := { VerifyOptions.quiet with
      heapApi := true, solver, solverTimeout := 4, useArrayTheory := true }
    let rs ← (Strata.Core.verifyProgram source options).toIO IO.userError
    let (vc, raw) ← StrataTest.CounterFixtures.rawValidity rs "ordinaryReachable" solver
    unless !vc.isSuccess && (raw.result matches .sat _) do
      throw (IO.userError
        s!"{solver}: ordinary allocation should still reach the failing assertion.")

-- The raw allocated set refutes this point observation outright: an all-true members
-- table is a model.
#eval show IO Unit from do
  let p ← readSource "
    procedure check(h : Heap, o : Ref) { assert [wrong]: !Heap.allocated(h,o); };" true
  let options := { VerifyOptions.quiet with
    heapApi := true, solver := "z3", solverTimeout := 4, useArrayTheory := true,
    verbose := .models }
  let rs ← (Strata.Core.verifyProgram p options).toIO IO.userError
  let (r, raw) ← StrataTest.CounterFixtures.rawValidity rs "wrong" "point counterexample"
  let .sat _ := raw.result | throw (IO.userError "Expected a satisfiable point model.")
  unless !r.isSuccess do
    throw (IO.userError s!"Expected a refuted point observation: {Std.format r}")

-- Two successive marks grow the entry allocation by more than the first chosen point.
#eval show IO Unit from do
  let source ← readSource "
    procedure pair(inout h : Heap, t : Tag, out a : Ref, out b : Ref)
    spec {
      ensures [bothGrew]: Heap.grows(old h,h);
      ensures [onlyFirst]: Heap.allocatesExactly(old h,h,a);
    } {
      call Heap.new(inout h,t,out a);
      call Heap.new(inout h,t,out b);
    };" true
  for solver in ["z3", "cvc5"] do
    let options := { VerifyOptions.quiet with
      heapApi := true, solver, solverTimeout := 4, useArrayTheory := true }
    let rs ← (Strata.Core.verifyProgram source options).toIO IO.userError
    unless rs.any (fun r => r.obligation.label == "bothGrew" && r.isSuccess) do
      throw (IO.userError s!"{solver}: two successive marks must grow the entry table.")
    let (vc, raw) ← StrataTest.CounterFixtures.rawValidity rs "onlyFirst" solver
    unless !vc.isSuccess && (raw.result matches .sat _) do
      throw (IO.userError
        s!"{solver}: two successive marks admitted exact growth by only the first.")

private def requireConcreteSource (p : Program) (entry : String)
    (fields : List FieldInfo) : IO Unit := do
  unless p.decls.any (fun | .type (.data ds) _ => ds.any (·.name == "Heap") | _ => false) do
    throw (IO.userError "The source program must declare a concrete Heap datatype.")
  if p.decls.any (· matches .ax ..) || (p.decls.flatMap Decl.functions).any (!·.axioms.isEmpty) then
    throw (IO.userError "Heap elaboration inserted axioms into the source program.")
  -- Inspect exactly what the frontend hands to the pipeline, including generated bodies.
  let factory := p.factoryBeforeProcedure entry
  for n in [Op.onlyModifies.name, Op.allocated.name, "Locs.mem"] ++
      fields.flatMap (fun f => [readName f, writeName f]) do
    let some f := factory[n]? | throw (IO.userError s!"{entry}: missing operation {n}")
    let some b := f.body | throw (IO.userError s!"{entry}: missing body for {n}")
    unless b.typeCheck [] == some f.output do
      throw (IO.userError s!"{entry}: factory body for {n} lacks its denotational type")
  if factory[Op.read.name]?.isSome || factory[Op.write.name]?.isSome then
    throw (IO.userError "The abstract read/write operations reached the entry factory.")

private def schema := "
datatype Color () { Red(), Blue() };
const Account.credit : Field int;
const Account.debit : Field int;
const Account.color : Field Color;

procedure update(inout h : Heap, o : Ref, q : Ref)
spec {
  requires [differentObjects]: o != q;
  ensures [frame]: Heap.onlyModifies(old h, h, Locs.at(o, Field.id(Account.credit)));
}
{
  var other : int := Heap.read(h, q, Account.credit);
  var debit : int := Heap.read(h, o, Account.debit);
  var color : Color := Heap.read(h, o, Account.color);
  h := Heap.write(h, o, Account.credit, 4);
  h := Heap.write(h, o, Account.credit, 7);
  assert [repeatWrite]: Heap.onlyModifies(h, Heap.write(h, o, Account.credit, 7), Locs.none());
  assert [outsideFootprint]: !Heap.onlyModifies(h, Heap.write(h, o, Account.credit, 9),
                                                Locs.at(o, Field.id(Account.debit)));
  assert [lastWrite]: Heap.read(h, o, Account.credit) == 7;
  assert [otherObject]: Heap.read(h, q, Account.credit) == other;
  assert [otherIntegerField]: Heap.read(h, o, Account.debit) == debit;
  assert [otherPayloadType]: Heap.read(h, o, Account.color) == color;
};

procedure recolor(inout h : Heap, o : Ref, c : Color) {
  h := Heap.write(h, o, Account.color, c);
  assert [colorWrite]: Heap.read(h, o, Account.color) == c;
};

procedure stale(inout h : Heap, o : Ref) {
  h := Heap.write(h, o, Account.credit, 7);
  assert [staleRead]: Heap.read(h, o, Account.credit) == 4;
};"

#eval show IO Unit from do
  let empty ← readSource "procedure empty(h : Heap) {};" true
  requireConcreteSource empty "empty" []
  let punctuation ← readSource "const debit : Field int; const |debit!| : Field bool;
    procedure punctuation(h : Heap) {};" true
  requireConcreteSource punctuation "punctuation" (HeapInfo.ofDecls punctuation.decls).fields
  let source ← readSource schema true
  let info := HeapInfo.ofDecls source.decls
  unless info.fields.length == 3 do throw (IO.userError "Expected three distinct field tokens.")
  requireConcreteSource source "update" info.fields
  let some client ← IO.ofExcept (clientView source)
    | throw (IO.userError "missing typed source view")
  let clientOps := client.decls.flatMap fun d => d.ownExprs ++ Statements.allExprs d.statements
  unless clientOps.any (fun e => e.getOps.any (·.name == Op.write.name)) &&
      !clientOps.any (fun e => e.getOps.any fun n =>
        info.fields.any (fun f => n.name == writeName f)) do
    throw (IO.userError "The typed source view lost a field operation.")
  -- The Map-table heap follows the `Map` encoding: under the axiomatized default the
  -- negative frame goal `outsideFootprint` needs quantifier instantiation the pinned
  -- solver configuration (no MBQI) does not attempt, so this battery pins the
  -- array-theory encoding, as the other heap batteries do.
  let options := { VerifyOptions.quiet with
    heapApi := true, solver := "z3", solverTimeout := 5, useArrayTheory := true
    proceduresToVerify := some ["update", "recolor", "stale"] }
  let results ← (Strata.Core.verifyProgram source options).toIO IO.userError
  for label in ["repeatWrite", "outsideFootprint", "lastWrite", "otherObject", "otherIntegerField",
                "otherPayloadType", "colorWrite", "frame"] do
    let some r := results.find? (·.obligation.label == label)
      | throw (IO.userError s!"missing {label}")
    unless r.isSuccess do throw (IO.userError s!"{label}: {r.formatOutcome}")
  let some r := results.find? (·.obligation.label == "staleRead")
    | throw (IO.userError "missing staleRead")
  unless r.isFailure do throw (IO.userError s!"staleRead: {r.formatOutcome}")

-- The public checker expands field aliases before storage is assembled. Direct callers
-- may also supply a raw concrete heap that hoisted the aliases ahead of storage.
#eval show IO Unit from do
  let client := "
    type Id (T : Type) := T;
    type Amount := Id int;
    const balance : Field Amount;
    procedure deposit(inout h : Heap, r : Ref) {
      h := Heap.write(h,r,balance,7);
      assert [balanceAfter]: Heap.read(h,r,balance) == 7;
    };"
  let source ← readSource client true
  let surface ← readSource client false
  let checked ← IO.ofExcept ((Strata.Core.typeCheck {VerifyOptions.quiet with heapApi := true} surface).mapError (·.message))
  let raw ← IO.ofExcept ((elaborate surface).mapError (·.message))
  let prepared ← IO.ofExcept ((elaborateForPipeline raw).mapError (·.message))
  for p in [source, checked, prepared] do
    let state := { Transform.CoreTransformState.emp with factory := Core.Factory }
    match (Strata.Core.passPerFieldModel.transform p).run.run state with
    | (.ok (true, _), _) => pure ()
    | (.error msg, _) => throw (IO.userError msg.message)
    | _ => throw (IO.userError "The aliased field did not split.")
  for layout in StrataTest.CounterFixtures.layouts do
    let rs ← StrataTest.CounterFixtures.verifyLayout source layout
      { VerifyOptions.quiet with solver := "z3" }
    unless rs.any (fun r => r.obligation.label == "balanceAfter" && r.isSuccess) do
      throw (IO.userError
        s!"{StrataTest.CounterFixtures.layoutName layout}: lost the aliased field value")
  let [field] := (HeapInfo.ofDecls source.decls).fields | throw (IO.userError "expected one field")
  let altered := source.decls.map fun d => match d with
    | .func f md => if f.name.name == readName field then
        .func { f with body := some (.const heapLoc (.intConst 0)) } md else d
    | _ => d
  if (clientView { decls := altered }).isOk then
    throw (IO.userError "The optional split accepted a changed definition for an aliased field.")
  -- Pipeline preparation refuses a raw heap with hoisted aliases whose client it cannot
  -- recover, and does not go on with the program as written.
  let alteredRaw := raw.decls.map fun d => match d with
    | .func f md => if f.name.name == readName field then
        .func { f with body := some (.const heapLoc (.intConst 0)) } md else d
    | _ => d
  if alteredRaw == raw.decls then throw (IO.userError "The raw heap was not altered.")
  if (elaborateForPipeline { decls := alteredRaw }).isOk then
    throw (IO.userError "Pipeline preparation accepted a raw aliased heap it could not recover.")

/-! Entry facts must hold of the program the pipeline runs. Without `.prepared` evidence the
verifier prepares a heap program again, and refuses entry facts when that changes it. -/

private def entryFactsClient : IO Program := StrataTest.CounterFixtures.textClient "entryFacts" "
  const f : Field int;
  procedure probe(inout h : Heap, r : Ref) {
    h := Heap.write(h, r, f, 1);
    assert [A]: Heap.read(h, r, f) == 1;
  };"

/-- Verify `p` under `--heap-api` with the entry fact `noCFGBodies`, and print each result or
    the refusal. -/
private def verifyWithEntryFacts (p : Program)
    (preparation : HeapPreparation p FactoryG.default := .needed) : IO Unit := do
  if h : p.allStructured then
    match ← (Strata.Core.verifyProgram p { VerifyOptions.quiet with heapApi := true }
        (entryFacts := factSet![.noCFGBodies])
        (entryFactsHold := fun f hf => by cases f <;> first | exact h | exact absurd hf (by decide))
        (heapPreparation := preparation)).toBaseIO with
    | .ok rs => for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"
    | .error e => IO.println e
  else throw (IO.userError "expected structured bodies")

-- Raw `elaborate` output is not type checked, so preparing it again changes it: the verifier
-- refuses the run before any solver call.
/-- info: Pass `Heap.Concrete.elaborateForPipeline` output with `.prepared` evidence when supplying pipeline entry facts about a heap program. -/
#guard_msgs in
#eval show IO Unit from do
  let client ← entryFactsClient
  verifyWithEntryFacts (← IO.ofExcept ((elaborate client).mapError (·.message)))

-- The same facts about `elaborateForPipeline` output, with the evidence, are accepted.
/-- info: A: ✅ pass -/
#guard_msgs in
#eval show IO Unit from do
  let client ← entryFactsClient
  match h : elaborateForPipeline client with
  | .ok prepared => verifyWithEntryFacts prepared (.prepared ⟨client, h⟩)
  | .error e => throw (IO.userError e.message)

-- A verifier inspecting every procedure need only handle the allocator when it is called.
#eval show IO Unit from do
  let empty ← readSource "procedure empty(h : Heap) {};" true
  if (empty.findProcByString? "Heap.new").isSome then
    throw (IO.userError "A client without allocation acquired a nondeterministic procedure.")
  let expected := supportDeclsAfterHeap.find? fun d => d.getProc?.any isHeapNew
  let some expected := expected | throw (IO.userError "Missing the concrete allocator definition.")
  for body in ["{ if (flag) { call Heap.new(inout h,t,out r); } };",
               "cfg entry { entry: { goto alloc; } alloc: { call Heap.new(inout h,t,out r); \
                return; } };"] do
    let program ← readSource
      ("procedure allocate(inout h : Heap, t : Tag, flag : bool, out r : Ref) " ++ body) true
    let some allocator := program.decls.find? (·.getProc?.any isHeapNew)
      | throw (IO.userError "A call to Heap.new lost its allocator.")
    unless matchesApiDecl expected allocator do
      throw (IO.userError "Heap.new has the wrong body or contract.")
    unless (← IO.ofExcept (clientView program)).isSome do
      throw (IO.userError "Missing the source client.")
    let omitted := program.decls.filter (!·.getProc?.any isHeapNew)
    let signatureOnly := program.decls.map fun d => match d with
      | .proc q md => if isHeapNew q then .proc {q with body := .abstract} md else d
      | _ => d
    for modified in [omitted, signatureOnly] do
      if (clientView {decls := modified}).isOk then
        throw (IO.userError "The optional split accepted a call with no concrete allocator body.")

-- Without `--heap-api`, API names are ordinary Core: a program that declares them
-- keeps its own meanings (the grammar fixes each operation's syntax, so a
-- self-declaration carries the API signature). With the flag, every API name is
-- reserved whether the program uses the API or not: the same program is refused.
#eval show IO Unit from do
  let source ← readSource "type Ref; type Tag; const t0 : Tag;
    function |Ref.tag|(r : Ref) : Tag { t0 }
    procedure ordinary(r : Ref) { assert [own]: Ref.tag(r) == t0; };" false
  if isConcreteProgram source then throw (IO.userError "The ordinary user-defined heap changed.")
  let results ← (Strata.Core.verifyProgram source
    { VerifyOptions.quiet with heapApi := false, solver := "z3" }).toIO IO.userError
  unless results.any (fun r => r.obligation.label == "own" && r.isSuccess) do
    throw (IO.userError "Ordinary Core lost the client-defined Ref.tag body.")
  match elaborate source with
  | .error msg => unless msg.message.contains "collides with the hosted heap API" do
      throw (IO.userError msg.message)
  | .ok _ => throw (IO.userError "a reserved API name was accepted under the flag")
  let forged := "datatype Heap () { |$__heap.MkHeap|(fake: int) };
    function |Heap.read|(h : Heap) : int { 42 }
    procedure fake(h : Heap) { assert |Heap.read|(h) == 42; };"
  let result ← (readSource forged true).toBaseIO
  match result with
  | .error msg =>
    unless (toString msg).contains "already contains the generated heap definitions" do
      throw msg
  | .ok _ =>
    throw (IO.userError "A file supplied its own definition under the private Heap constructor.")
  -- The refusal is by the private constructor, not by authenticity: a genuinely
  -- elaborated program printed back to text is refused at the file boundary too.
  let elaborated ← IO.ofExcept ((elaborate (← readSource "const Obj.count : Field int;
    procedure keep(inout h : Heap, o : Ref) { \
      h := Heap.write(h, o, Obj.count, 1); };" true)).mapError (·.message))
  let printed := (Strata.Core.formatProgram elaborated).pretty
  let header := "program Core;\n\n"
  let body := if printed.startsWith header then (printed.drop header.length).toString else printed
  match ← (readSource body true).toBaseIO with
  | .error msg =>
    unless (toString msg).contains "already contains the generated heap definitions" do
      throw msg
  | .ok _ => throw (IO.userError "An elaborated file crossed the --heap-api file boundary.")

-- Computing the whole schema must preserve the lexical scope of client assumptions.
#eval show IO Unit from do
  let source ← readSource "
    procedure early(h : Heap) { assert [beforeFact]: false; };
    datatype Color () { Red(), Blue() };
    const Account.color : Field Color;
    axiom [laterFact]: false;
    procedure late(h : Heap) { assert [afterFact]: false; };" true
  let fields := (HeapInfo.ofDecls source.decls).fields
  requireConcreteSource {source with decls := source.decls.filter (!· matches .ax ..)}
    "early" fields
  let seesFact (entry : String) :=
    (source.declsBeforeProcedure entry).any (·.name.name == "laterFact")
  if seesFact "early" || !seesFact "late" then
    throw (IO.userError "The later axiom moved across an entry.")
  let options := { VerifyOptions.quiet with
    heapApi := true, solver := "z3", proceduresToVerify := some ["early", "late"] }
  let rs ← (Strata.Core.verifyProgram source options).toIO IO.userError
  unless rs.any (fun r => r.obligation.label == "beforeFact" && r.isFailure) &&
      rs.any (fun r => r.obligation.label == "afterFact" && r.isSuccess) do
    throw (IO.userError s!"Incorrect lexical scope for the later assumption: {rs.format}")

-- A call to a procedure declared later is rejected, also when the call that crosses the payload
-- datatype is the second of a chain of calls.
#eval show IO Unit from do
  let late := "datatype Choice () { Red(), Blue() };
    const slot : Field Choice;
    procedure later() { assert [distinctColors]: Red() != Blue(); };"
  for early in [
      "procedure early(inout h : Heap) { call later(); };",
      "procedure early(inout h : Heap) { call middle(); };
        procedure middle() cfg entry { entry: { call later(); return; } };"] do
    let surface ← StrataTest.CounterFixtures.textClient "forward-payload" (early ++ late)
    match Core.typeCheck .quiet { decls := publicApiDecls ++ surface.decls } with
    | .error msg =>
      unless (toString msg).contains "Procedure 'early' calls procedure" do
        throw (IO.userError (toString msg))
    | .ok _ => throw (IO.userError "The type checker admitted a call to a later procedure.")

-- The allocator's caller observes the same seven laws before and after the optional split.
-- `HeapAllocationProof` runs the same seven labels on the default solver with a
-- no-allocation control; this copy pins the z3 configuration on the named procedures.
#eval show IO Unit from do
  let p ← StrataTest.CounterFixtures.concreteFixture "AllocationLaws"
  let options := { VerifyOptions.quiet with
    solver := "z3", solverTimeout := 5
    proceduresToVerify := some ["allocate", "allocateControl"] }
  for layout in StrataTest.CounterFixtures.layouts do
    let name := StrataTest.CounterFixtures.layoutName layout
    let rs ← StrataTest.CounterFixtures.verifyLayout p layout options
    for label in ["newIsLive", "newWasDead", "nonNull", "requestedTag", "membership",
        "growth", "exact"] do
      unless rs.any (fun r => r.obligation.label == label && r.isSuccess) do
        throw (IO.userError s!"{name}: allocation postcondition {label} failed")
    let (_, raw) ← StrataTest.CounterFixtures.rawValidity rs "possible" name
    match raw.result with
    | .sat _ | .unknown _ => pure ()
    | _ => throw (IO.userError s!"{name}: allocation control {repr raw.result}")

-- Each solver keeps a reachable SAT control in a procedure that calls the allocator:
-- raw SAT is required on every reachable failing assert, while the reported verdict
-- may stay unknown where call elimination abstracts a callee. A definite failure
-- verdict is never acceptable on the genuinely unreachable assert.
#eval show IO Unit from do
  let p ← readSource "
    procedure alloc(inout h : Heap, t : Tag, skip : bool, out r : Ref) {
      if (skip) { assert [skipped]: false; } else {
        call Heap.new(inout h,t,out r); assert [reachable]: false; } };
    procedure stop() { assume false; };
    procedure stopped(inout h : Heap, t : Tag, out r : Ref) {
      call Heap.new(inout h,t,out r); call stop(); assert [unreachable]: false; };
    procedure setTrue(out b : bool) spec { ensures [weakPost]: true; } { b := true; };
    procedure mixed(inout h : Heap, t : Tag, out r : Ref) {
      var b : bool; call setTrue(out b); assert [weakResult]: b; \
        call Heap.new(inout h,t,out r); };" true
  for solver in ["z3", "cvc5"] do
    let run (entry : String) := (Strata.Core.verifyProgram p { VerifyOptions.quiet with
      heapApi := true, solver, solverTimeout := 4, useArrayTheory := true
      proceduresToVerify := some [entry] }).toIO IO.userError
    let alloc ← run "alloc"
    let stopped ← run "stopped"
    let mixed ← run "mixed"
    let (skipped, feasible) ← StrataTest.CounterFixtures.rawValidity alloc "skipped" solver
    unless feasible.result.isSat && !skipped.isSuccess do
      throw (IO.userError s!"{solver}: missed the reachable branch of the allocator caller")
    let (weak, spurious) ← StrataTest.CounterFixtures.rawValidity mixed "weakResult" solver
    unless spurious.result.isSat && weak.hasValidityUnknown do
      throw (IO.userError s!"{solver}: the weak user contract certified a spurious failure")
    for (rs, label, mustStayUnknown) in
        [(alloc, "reachable", false), (stopped, "unreachable", true)] do
      let (vc, raw) ← StrataTest.CounterFixtures.rawValidity rs label solver
      match raw.result with
      | .sat _ =>
        unless (if mustStayUnknown then vc.hasValidityUnknown else !vc.isSuccess) do
          throw (IO.userError s!"{solver}/{label}: {vc.formatOutcome}")
      | .unknown _ => unless vc.hasValidityUnknown do
          throw (IO.userError s!"{solver}/{label}: {vc.formatOutcome}")
      | _ => throw (IO.userError s!"{solver}/{label}: {repr raw.result}")

-- A frontend can edit an already elaborated Core program before choosing the optional split.
#eval show IO Unit from do
  let source ← readSource "procedure original(h : Heap) {};" true
  let extra ← StrataTest.CounterFixtures.textClient "direct-heap-equality"
    "procedure freshObserve(h : Heap) { assert [whole]: h == h; };"
  let some proc := extra.decls.find? (·.name.name == "freshObserve")
    | throw (IO.userError "Missing the new client procedure.")
  match clientView {source with decls := source.decls ++ [proc]} with
  | .error msg => unless msg.contains "heap equality" do throw (IO.userError msg)
  | .ok _ => throw (IO.userError "The optional split accepted a direct whole-heap equality.")

-- Install the production datatype and helper bodies. Private constructor access lets
-- these tests check the raw allocated-set semantics on arbitrary membership tables, with no
-- validity split: reads and marks are point operations on the stored table.
private def bitmapChecks : StrataDDM.Program := #strata
program Core;
type $__heapRefToken;
type $__heapAlloc;
function |$__heap.ref|(tag : Tag, serial : int, token : $__heapRefToken) : Ref;
function |$__heap.MkAlloc|(members : Map Ref bool) : $__heapAlloc;
function |$__heapAlloc..members!|(a : $__heapAlloc) : Map Ref bool;
function |$__heap.Alloc.allocated|(a : $__heapAlloc, r : Ref) : bool;
function |$__heap.Alloc.mark|(a : $__heapAlloc, r : Ref) : $__heapAlloc;
procedure bitmap(members : Map Ref bool, r : Ref, q : Ref) {
  var a : $__heapAlloc := |$__heap.MkAlloc|(members);
  assert [representsMembers]: |$__heap.Alloc.allocated|(a,q) == (q != Ref.null && members[q]);
  var marked : $__heapAlloc := |$__heap.Alloc.mark|(a,r);
  assert [pointStore]: |$__heapAlloc..members!|(marked)[q] == (members[q] || q == r);
};
procedure fullBitmap(q : Ref) {
  var members : Map Ref bool := mapConst<Ref>(true);
  assert [saturatedLive]: q != Ref.null ==> |$__heap.Alloc.allocated|(|$__heap.MkAlloc|(members),q);
};
procedure references(members : Map Ref bool, tag : Tag, tok : $__heapRefToken, i : int, j : int) {
  assert [nullDead]: !|$__heap.Alloc.allocated|(|$__heap.MkAlloc|(members),Ref.null);
  assert [differentSerial]: i != j ==> |$__heap.ref|(tag,i,tok) != |$__heap.ref|(tag,j,tok);
};
#end

#eval show IO Unit from do
  let (test, errs) := translateEmbedded bitmapChecks
  unless errs.isEmpty do throw (IO.userError s!"bitmap test: {errs}")
  let checks := test.decls.filter (· matches .proc ..)
  let p : Program := { decls := supportDeclsBeforeHeap (HeapInfo.ofDecls []) ++ checks }
  let options := { VerifyOptions.quiet with
    solver := "z3", solverTimeout := 5, useArrayTheory := true
    solverOptions := #[("smt.mbqi", "true"), ("auto_config", "true")] }
  let results ← (Strata.Core.verifyProgram p options).toIO IO.userError
  for label in ["representsMembers", "pointStore", "saturatedLive", "nullDead",
      "differentSerial"] do
    unless results.any (fun r => r.obligation.label == label && r.isSuccess) do
      throw (IO.userError s!"The one-table allocator failed {label}: {results.format}")

end
