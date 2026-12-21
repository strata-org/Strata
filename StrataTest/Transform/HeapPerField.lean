/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Cli.VerifyOptions
meta import Strata.Languages.Core
meta import Strata.Languages.Core.HeapWellFormed
meta import Strata.Transform.HeapLowering.PerField
meta import Strata.Transform.HeapLowering.ConcretePerField
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Transform.TestSupport
meta import StrataTest.Transform.FixtureLoader

/-! # The per-field layout: allocation, frames and name hygiene

An allocating contract can name the one field it initializes with
`Heap.onlyModifies` over the unallocated set; callers keep every other field as a
plain input. `Heap.new` chooses a fresh identity and leaves every field map
untouched. Clients may reuse the storage names of the split's private
vocabulary, and a caller-supplied factory row that collides with a generated
accessor is refused. -/

meta section

open Strata Core.Heap
open StrataTest.CounterFixtures (textClient fixture verifyLayout rawValidity layouts layoutName)
open StrataTest.TestSupport (phaseOn)

/-- The operation names applied in an expression. -/
private def opsIn (e : Core.Expression.Expr) : List String :=
  (Lambda.LExpr.Traversal.visitDFS .preorder (fun (n : Core.Expression.Expr) =>
    match n with | .op _ f _ => [f.name] | _ => []) e)

/-! An allocating contract may update a named field at a previously unallocated
reference. The same field on a live object and every other field remain unchanged.
A second client allocates in both arms and again after the join. -/

private def freshClients : String := "
const T : Tag;
const Data.value : Field int;
const Data.other : Field int;
procedure initialize(out r : Ref, inout h : Heap)
spec {
  free ensures [delta]: Heap.allocatesExactly(old h, h, r);
  free ensures [setValue]: Heap.read(h, r, Data.value) == 7;
  free ensures [effect]: \
    Heap.onlyModifies(old h, h, Locs.unallocatedAt(old h, Field.id(Data.value)));
}
{ };
procedure preserve(inout h : Heap, p : Ref)
spec { requires [live]: Heap.allocated(h,p); }
{
  var n : int := Heap.read(h, p, Data.value);
  var b : int := Heap.read(h, p, Data.other);
  var r : Ref;
  call initialize(out r, inout h);
  assert [liveValue]: Heap.read(h, p, Data.value) == n;
  assert [liveOther]: Heap.read(h, p, Data.other) == b;
  assert [freshValue]: Heap.read(h, r, Data.value) == 7;
};
procedure branches(inout h : Heap, left : bool)
{
  var r : Ref;
  var q : Ref;
  if (left) { call Heap.new(inout h, T, out r); } else { call Heap.new(inout h, T, out r); }
  call Heap.new(inout h, T, out q);
  assert [separate]: r != q;
};
procedure declaredEffect(inout h : Heap) spec {
  ensures [broad]: Heap.onlyModifies(old h, h, Locs.unallocated(old h));
  ensures [wrongField]: \
    Heap.onlyModifies(old h, h, Locs.unallocatedAt(old h, Field.id(Data.other)));
} {
  var r : Ref;
  call Heap.new(inout h, T, out r);
  h := Heap.write(h, r, Data.value, int.add(Heap.read(h, r, Data.value), 1));
};
"

private def freshProgram : IO Core.Program := textClient "freshClients" freshClients

-- The structured conditional's allocations introduce distinct initialized locals.
#eval show IO Unit from do
  let p ← freshProgram
  let elaborated ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
  let (_, q) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel elaborated)
  let some b := q.decls.findSome? (fun d => d.getProc?.filter (·.header.name.name == "branches"))
    | throw (IO.userError "missing branches")
  let .structured ss _ := b.body | throw (IO.userError "expected a structured body")
  let names := (Imperative.Block.initVars ss).map (·.name)
  unless names.length == 5 && names.eraseDups == names do
    throw (IO.userError s!"unexpected branch locals {names}")

private def perFieldResults (p : Core.Program) (labels : List String)
    (options : Core.VerifyOptions := .quiet) : IO Unit := do
  let o := { options with heapApi := true }
  let phases := Strata.Core.passPerFieldModel :: Strata.Core.corePipelinePhases o
  let .ok checked := Strata.Core.validatePipeline phases
    | throw (IO.userError "invalid per-field pipeline")
  match ← (Strata.Core.verifyProgram p o (pipeline := checked)).toBaseIO with
  | .error e => throw (IO.userError e)
  | .ok rs =>
    for r in rs do
      if labels.contains r.obligation.label then
        IO.println s!"{r.obligation.label}: {r.formatOutcome}"

-- `wrongField` asserts a wrong value, so `unknown` is the acceptable verdict here:
-- its path runs through `Heap.new`, where failures are demoted by design, and the
-- demotion must not flip a false assertion into a pass.
/--
info: liveValue: ✅ pass (outside the proved fragment)
liveOther: ✅ pass (outside the proved fragment)
freshValue: ✅ pass (outside the proved fragment)
separate: ✅ pass (outside the proved fragment)
broad: ✅ pass (outside the proved fragment)
wrongField: ❓ unknown
-/
#guard_msgs in
#eval do
  perFieldResults (← freshProgram)
    ["liveValue", "liveOther", "freshValue", "separate", "broad", "wrongField"]

-- The source allocator's two checked postconditions keep a result under the split: the
-- split allocator restates them at the allocation component under the source check ids
-- (`ConcretePerField.splitSource`), so a run that allocates reports them proved rather
-- than "not checked", which the CLI would exit on as an internal error.
/--
info: Heap.new_freshFor: ✅ pass (outside the proved fragment)
Heap.new_mark: ✅ pass (outside the proved fragment)
-/
#guard_msgs in
#eval do perFieldResults (← freshProgram) ["Heap.new_freshFor", "Heap.new_mark"]

-- A contract-only (bodiless) callee is called by its contract on both layouts: the
-- caller proves a field preserved from the callee's `onlyModifies` frame alone.
private def abstractCallee : String := "
  const Obj.count : Field int;
  const Obj.flag : Field bool;
  procedure Lib.touch(o : Ref, inout h : Heap)
  spec {
    ensures [grows]: Heap.grows(old h, h);
    ensures [frame]: Heap.onlyModifies(old h, h, Locs.at(o, Field.id(Obj.flag)));
  };
  procedure caller(o : Ref, p : Ref, inout h : Heap)
  spec {
    requires [oLive]: Heap.allocated(h, o);
    requires [pLive]: Heap.allocated(h, p);
    requires [apart]: o != p;
  }
  {
    var before : int := Heap.read(h, p, Obj.count);
    call Lib.touch(o, inout h);
    assert [kept]: Heap.read(h, p, Obj.count) == before;
  };"

#eval show IO Unit from do
  let p ← textClient "abstractCallee" abstractCallee
  for layout in layouts do
    let rs ← verifyLayout p layout Core.VerifyOptions.quiet
    let goals := rs.filter (·.obligation.label == "kept")
    unless !goals.isEmpty && goals.all (·.isSuccess) do
      throw (IO.userError s!"{layoutName layout}: contract-only callee frame: {rs.format}")

-- No check of an allocating per-field run is left without a result.
#eval show IO Unit from do
  let o := { Core.VerifyOptions.quiet with heapApi := true }
  let phases := Strata.Core.passPerFieldModel :: Strata.Core.corePipelinePhases o
  let .ok checked := Strata.Core.validatePipeline phases
    | throw (IO.userError "invalid per-field pipeline")
  match ← (Strata.Core.verifyProgram (← freshProgram) o (pipeline := checked)).toBaseIO with
  | .error e => throw (IO.userError e)
  | .ok rs =>
    if let some r := rs.toList.find? (·.isMissingResult) then
      throw (IO.userError s!"no result for {r.obligation.label}")

-- Following each branch separately proves that a second allocation cannot reuse
-- the first reference, including when the first allocation is in the other arm.
#eval show IO Unit from do
  let p ← freshProgram
  for solver in ["z3", "cvc5"] do
    let opts := { Core.VerifyOptions.quiet with
      solver, solverTimeout := 4, useArrayTheory := true
      vcgen := .symexec .never, obligationsToVerify := some ["separate"] }
    let rs ← verifyLayout p (some Strata.Core.passPerFieldModel) opts
    let goals := rs.filter (·.obligation.label == "separate")
    unless !goals.isEmpty && goals.all (·.isSuccess) do
      throw (IO.userError s!"{solver}: distinct allocations on separate branches: {rs.format}")

/-! `Account.client` frames every originally live object across two allocations,
initialization of two declared fields, and a call. With the raw allocated set both
configured solvers close the frame: cvc5 without native arrays, z3 with them. -/

/-- info: clientEff: ✅ pass (outside the proved fragment) -/
#guard_msgs in
#eval do perFieldResults (← fixture "Account") ["clientEff"]

/-- info: clientEff: ✅ pass (outside the proved fragment) -/
#guard_msgs in
#eval do
  perFieldResults (← fixture "Account") ["clientEff"]
    { Core.VerifyOptions.quiet with solver := "z3", solverTimeout := 5, useArrayTheory := true }

/-! A heap client can use the region constructor, accessor, residual sort and predicate names
    that were previously used to represent per-field storage. -/
private def clientStorageNames : String := "
const amount : Field int;
datatype Region { MkRegion(vals : bool) };
type Rest;
function Rest.declared(x : Rest) : bool { false }
procedure client(inout h : Heap, p : Ref, x : Rest) {
  h := Heap.write(h,p,amount,7);
  assert [fieldValue]: Heap.read(h,p,amount) == 7;
  assert [clientValue]: Region..vals!(MkRegion(true));
  assert [clientPredicate]: !Rest.declared(x);
};
procedure control(x : Rest) {
  assert [clientFails]: Rest.declared(x);
};
"

#eval show IO Unit from do
  let client ← textClient "clientStorageNames" clientStorageNames
  let results ← verifyLayout client (some Strata.Core.passPerFieldModel) Core.VerifyOptions.quiet
  for label in ["fieldValue", "clientValue", "clientPredicate"] do
    unless results.any (fun vc => vc.obligation.label == label && vc.isSuccess) do
      throw (IO.userError s!"the per-field layout changed {label}")
  let (vc, raw) ← rawValidity results "clientFails" "per-field client names"
  unless raw.result.isSat && !vc.isSuccess do
    throw (IO.userError
      s!"expected a countermodel to the client's predicate, got {repr raw.result}")

-- A partial client function in a footprint operand keeps its original guard: the
-- per-field layout must not hoist the call out of its branch, and the footprint
-- reflexivity rewrite must not erase it.
private def guardedFootprint : String := "
function chooseRef(enabled : bool) : Ref requires enabled; { Ref.null }
function accepts(mask : Locs) : bool { true }
procedure guarded(h : Heap, enabled : bool) {
  assert [guardedCall]: if enabled then accepts(Locs.object(chooseRef(enabled))) else true;
};
"

#eval show IO Unit from do
  let p ← textClient "guardedFootprint" guardedFootprint
  let elaborated ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
  let (_, q) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel elaborated)
  let some proc := (HeapInfo.ofDecls q.decls).proc? "guarded"
    | throw (IO.userError "missing guarded")
  let [.cmd (.assert _ (.ite _ _ branch _) _)] := Core.stmtsCmds proc.body.statements
    | throw (IO.userError "the per-field layout hoisted the guarded footprint")
  let (.op _ fn _, [mask]) := Lambda.getLFuncCall branch
    | throw (IO.userError "missing guarded call")
  unless fn.name == "accepts" && (opsIn mask).contains "chooseRef" do
    throw (IO.userError "the per-field layout dropped the client's guarded call")
  let c := PerField.Ctx.ofHeaps (HeapInfo.ofDecls elaborated.decls) []
  let comparison ← IO.ofExcept (c.rw (.eq heapLoc mask mask))
  unless (opsIn comparison).contains "chooseRef" do
    throw (IO.userError "footprint reflexivity erased the partial client call")

-- A caller-supplied factory can still conflict with the new private accessor.
#eval show IO Unit from do
  let p ← fixture "AllocationLaws"
  let elaborated ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
  let name := "$__heapRegion..vals!"
  let row : Lambda.LFunc Core.CoreLParams := {
    name := ⟨name, ()⟩, typeArgs := [], inputs := [], output := .bool }
  let state := { Core.Transform.CoreTransformState.emp with factory := .ofArray #[row] }
  let .error msg := Core.Transform.run elaborated Concrete.perFieldModelPhase.transform state
    | throw (IO.userError s!"the per-field split shadowed the external accessor {name}")
  unless msg.message.contains s!"output would shadow factory function {name}" do
    throw (IO.userError msg.message)

end
