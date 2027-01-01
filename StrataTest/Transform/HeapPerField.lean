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
  check [liveValue]: Heap.read(h, p, Data.value) == n;
  check [liveOther]: Heap.read(h, p, Data.other) == b;
  check [freshValue]: Heap.read(h, r, Data.value) == 7;
};
procedure branches(inout h : Heap, left : bool)
{
  var r : Ref;
  var q : Ref;
  if (left) { call Heap.new(inout h, T, out r); } else { call Heap.new(inout h, T, out r); }
  call Heap.new(inout h, T, out q);
  check [separate]: r != q;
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
    check [kept]: Heap.read(h, p, Obj.count) == before;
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
    of the split's private storage vocabulary. -/
private def clientStorageNames : String := "
const amount : Field int;
datatype Region { MkRegion(vals : bool) };
type Rest;
function Rest.declared(x : Rest) : bool { false }
procedure client(inout h : Heap, p : Ref, x : Rest) {
  h := Heap.write(h,p,amount,7);
  check [fieldValue]: Heap.read(h,p,amount) == 7;
  check [clientValue]: Region..vals!(MkRegion(true));
  check [clientPredicate]: !Rest.declared(x);
};
procedure control(x : Rest) {
  check [clientFails]: Rest.declared(x);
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
  check [guardedCall]: if enabled then accepts(Locs.object(chooseRef(enabled))) else true;
};
"

#eval show IO Unit from do
  let p ← textClient "guardedFootprint" guardedFootprint
  let elaborated ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
  let (_, q) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel elaborated)
  let some proc := (HeapInfo.ofDecls q.decls).proc? "guarded"
    | throw (IO.userError "missing guarded")
  let [.cmd (.check _ (.ite _ _ branch _) _)] := Core.stmtsCmds proc.body.statements
    | throw (IO.userError "the per-field layout hoisted the guarded footprint")
  let (.op _ fn _, [mask]) := Lambda.getLFuncCall branch
    | throw (IO.userError "missing guarded call")
  unless fn.name == "accepts" && (opsIn mask).contains "chooseRef" do
    throw (IO.userError "the per-field layout dropped the client's guarded call")
  let c := PerField.Ctx.ofHeaps (HeapInfo.ofDecls elaborated.decls) []
  let comparison ← IO.ofExcept (c.rw (.eq heapLoc mask mask))
  unless (opsIn comparison).contains "chooseRef" do
    throw (IO.userError "footprint reflexivity erased the partial client call")

-- In typed Core the same spelling `pick(h)` can denote different instances.
-- A frame between writes of `tag<bool>(...)` and `tag<int>(...)` can fail
-- even when both writes use the same field and address.
#eval show IO Unit from do
  let client ← textClient "instantiatedHeapCalls" "
    const f : Field int;
    function otherwise<a>() : a;
    function pick<a>(h : Heap) : a { otherwise() }
    function tag<a>(x : a) : int;
    function score<a>(h : Heap, x : a) : int { tag(x) }
    function addr(h : Heap) : Ref { Ref.null }
    procedure probe(h : Heap) {
      check [frame]: Heap.onlyModifies(
        Heap.write(h, addr(h), f, score(h, (have x:bool = pick(h) in x))),
        Heap.write(h, addr(h), f, score(h, (have x:int = pick(h) in x))),
        Locs.none());
    };
  "
  let mono ← IO.ofExcept ((Concrete.elaborate client).mapError (·.message))
  let typed ← IO.ofExcept ((Concrete.typeCheckProgram mono Lambda.FactoryG.default).mapError (·.message))
  -- Reducing the identity bindings leaves their types on the two `pick` heads.
  let (_, reduced) ← IO.ofExcept (phaseOn Strata.Core.passBetaReduce typed)
  let (true, split) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel reduced)
    | throw (IO.userError "expected the per-field phase to run")
  let some proc := split.findProcByString? "probe" | throw (IO.userError "missing probe")
  let [.cmd (.check _ (.eq _ left right) _)] := Core.stmtsCmds proc.body.statements
    | throw (IO.userError "the frame between distinct type instances was dropped")
  let pickTypes (e : Core.Expression.Expr) : List Lambda.LMonoTy :=
    Lambda.LExpr.Traversal.visitDFS .preorder (fun n => match n with
      | .op _ id (some ty) => if id.name == "pick" then ty.destructArrow.getLast?.toList else []
      | _ => []) e
  unless ([pickTypes left, pickTypes right] : List (List Lambda.LMonoTy)).isPerm [[.bool], [.int]] do
    throw (IO.userError "the two heap calls lost their original instantiations")

-- A recursive equation at every result type can restrict the private residual map.
-- A ground recursive declaration permits a split on the same heap client.
#eval show IO Unit from do
  let useHeap := "const f : Field int;
procedure probe(h : Heap, r : Ref) { check [A]: Heap.read(h,r,f) == 0; };"
  let cases := [
    ("rec function force<a>(n : int) : a -> bool decreases n { fun x : a => if int.gt(n, 0) then (force(int.sub(n, 1)))(x) else true };", false),
    ("rec function force(n : int) : bool decreases n { if int.gt(n, 0) then force(int.sub(n, 1)) else true };", true)]
  for (fn, split) in cases do
    let p ← textClient "recursiveResult" (fn ++ "\n" ++ useHeap)
    let concrete ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
    let checked ← IO.ofExcept ((Core.typeCheck .quiet concrete).mapError (·.message))
    let (_, reduced) ← IO.ofExcept (phaseOn Strata.Core.passBetaReduce checked)
    let (changed, result) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel reduced)
    unless changed == split && (split || result == reduced) do
      throw (IO.userError "unexpected layout for a recursive definition")

-- An already-typed program can annotate an operator at a type alias. The evaluator
-- interprets `anyValue` at `Alias` and at `int` separately, so the lemma below can fail,
-- but the split's output check would expand `Alias` and merge the two instances.
-- The split keeps the concrete layout for that program, and splits it without the alias.
#eval show IO Unit from do
  let client ← textClient "aliasInstance" "
    type Alias := int;
    const f : Field int;
    function anyValue<a>() : a;
    function observe<a>(x : a) : bool;
    lemma [Index]: true;
    procedure probe(h : Heap, r : Ref) { check [A]: Heap.read(h, r, f) == 0; };"
  let mono ← IO.ofExcept ((Concrete.elaborate client).mapError (·.message))
  let checked ← IO.ofExcept
    ((Concrete.typeCheckProgram mono Lambda.FactoryG.default).mapError (·.message))
  let call (ty : Lambda.LMonoTy) : Core.Expression.Expr :=
    .app default (.op default ⟨"observe", ()⟩ (some (ty.arrow .bool)))
      (.op default ⟨"anyValue", ()⟩ (some ty))
  let withLemma (e : Core.Expression.Expr) : Core.Program := { checked with
    decls := checked.decls.map fun
      | .lemma l md => .lemma { l with e } md
      | d => d }
  let aliased := withLemma (.eq default (call (.tcons "Alias" [])) (call .int))
  let plain := withLemma (.eq default (call .int) (call .int))
  unless Concrete.hasAliasOperatorInstance aliased && !Concrete.hasAliasOperatorInstance plain do
    throw (IO.userError "the alias instance was not detected")
  let (false, kept) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel aliased)
    | throw (IO.userError "the split merged two operator instances")
  unless kept == aliased do throw (IO.userError "the declined split changed the program")
  let (true, _) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel plain)
    | throw (IO.userError "expected the program without the alias instance to split")

-- The lowering keeps the instantiated type of a call with heap arguments. Core's checker
-- refuses an annotation that does not take the call's arguments, so the phase reports a
-- type error; the lowering itself refuses it rather than drop the call's instance.
#eval show IO Unit from do
  let client ← textClient "callAnnotation" "
    const f : Field int;
    function addr(h : Heap) : Ref { Ref.null }
    procedure probe(h : Heap) { check [A]: Heap.read(h, addr(h), f) == 0; };"
  let mono ← IO.ofExcept ((Concrete.elaborate client).mapError (·.message))
  let checked ← IO.ofExcept
    ((Concrete.typeCheckProgram mono Lambda.FactoryG.default).mapError (·.message))
  let rec retype (e : Core.Expression.Expr) : Core.Expression.Expr := match e with
    | .op m id (some _) => if id.name == "addr" then .op m id (some (.tcons "Ref" [])) else e
    | .app m f a => .app m (retype f) (retype a)
    | .eq m a b => .eq m (retype a) (retype b)
    | e => e
  let malformed (p : Core.Program) : Core.Program := { p with decls := p.decls.map fun
    | .proc q md => .proc (q.mapExprs retype) md
    | d => d }
  let .error msg := phaseOn Strata.Core.passPerFieldModel (malformed checked)
    | throw (IO.userError "the phase accepted a malformed call annotation")
  unless msg.contains "Impossible to unify" do throw (IO.userError msg)
  let some view ← IO.ofExcept (Concrete.clientView checked)
    | throw (IO.userError "expected a client view")
  let view := malformed view
  let info := HeapInfo.ofDecls (.proc heapNewProc .empty :: view.decls)
  match view.decls.mapM (PerField.lowerDecl info (PerField.layouts info)) with
  | .error msg =>
    unless msg.contains "annotated on a call to addr does not take its 1 arguments" do
      throw (IO.userError msg)
  | .ok _ => throw (IO.userError "the lowering dropped a malformed call annotation")

-- Recovery can be called on a typed concrete AST independently of the surface frontend.
-- A client axiom at a private API name must not acquire the API's admission exemption.
#eval show IO Unit from do
  let client ← textClient "recoveredNames" "
    const f : Field int;
    function force<a>(anchor : a) : bool {
      forall u : Map Ref a, v : Map Ref a ::
        exists m : Map Ref bool :: forall r : Ref ::
          mapConst<Ref>(true)[r] ==> (m[r] == (u[r] == v[r]))
    }
    procedure probe(h : Heap, r : Ref) { check [A]: Heap.read(h, r, f) == 0; };"
  let mono ← IO.ofExcept ((Concrete.elaborate client).mapError (·.message))
  let check (p : Core.Program) := (Concrete.typeCheckProgram p Lambda.FactoryG.default).mapError (·.message)
  let checked ← IO.ofExcept (check mono)
  let (true,split) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel checked)
    | throw (IO.userError "expected the ordinary field and procedure to split")
  unless (split.findProcByString? "probe").isSome do throw (IO.userError "missing split probe")
  for name in [freshOpName, allocateOpName] do
    let forged : Core.Program := { mono with decls := mono.decls.map fun
      | .func f md => if f.name.name == "force" then
          .func { f with name := ⟨name, ()⟩, body := none, axioms := f.body.toList } md
        else .func f md
      | d => d }
    let candidate ← IO.ofExcept (check forged)
    let .error msg := phaseOn Strata.Core.passPerFieldModel candidate
      | throw (IO.userError s!"the split accepted a client axiom on {name}")
    unless msg.contains s!"{name} collides with the hosted heap API" do throw (IO.userError msg)

-- An axiom on a polymorphic client function binds no heap: a polymorphic operation is not
-- instantiated at `Heap`, so admission accepts it. The axiom holds at every type, including
-- the sort of the split's residual table, `Map Ref (Map FieldId $__heapRest)`, which no
-- source heap stores, so the split keeps the concrete layout (`hasPolymorphicAxiom`). The
-- surface grammar cannot attach an axiom, so the test adds one.
#eval show IO Unit from do
  let client ← textClient "polymorphicAxiom" "
    const f : Field int;
    function enumerate<t>(x : t) : bool;
    procedure probe(h : Heap, r : Ref) { check [A]: Heap.read(h, r, f) == 0; };"
  let mono ← IO.ofExcept ((Concrete.elaborate client).mapError (·.message))
  let withAxiom : Core.Program := { mono with decls := mono.decls.map fun
    | .func fn md => if fn.name.name == "enumerate" then
        let t := fn.inputs.values.head!
        let x : Core.Expression.Expr := .read heapLoc fn.inputs.keys.head! (some t)
        let only : Core.Expression.Expr := .quant heapLoc .all "y" (some t)
          (Lambda.LExpr.noTrigger heapLoc) (.eq heapLoc (.bvar heapLoc 0) x)
        .func { fn with axioms := [only] } md
      else .func fn md
    | d => d }
  let check (p : Core.Program) :=
    (Concrete.typeCheckProgram p Lambda.FactoryG.default).mapError (·.message)
  let (true, _) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel (← IO.ofExcept (check mono)))
    | throw (IO.userError "expected the client without the axiom to split")
  let checked ← IO.ofExcept (check withAxiom)
  let (false, kept) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel checked)
    | throw (IO.userError "the split changed the layout under an axiom on a polymorphic function")
  unless kept.decls.any (fun
      | .func fn _ => fn.name.name == "enumerate" && fn.axioms.length == 1
      | _ => false) do
    throw (IO.userError "the concrete layout lost the axiom on enumerate")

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

-- The verifier also assumes the axioms of the caller's factory rows. A polymorphic row
-- with an axiom is outside the program's declarations, so `hasPolymorphicAxiom` does not
-- see it; `checkLayoutFactory` refuses it. The same row without the axiom splits.
#eval show IO Unit from do
  let p ← fixture "AllocationLaws"
  let elaborated ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
  let name := "enumerateRow"
  let x : Core.Expression.Expr := .read heapLoc ⟨"x", ()⟩ (some (.ftvar "t"))
  let only : Core.Expression.Expr := .quant heapLoc .all "y" (some (.ftvar "t"))
    (Lambda.LExpr.noTrigger heapLoc) (.eq heapLoc (.bvar heapLoc 0) x)
  let row : Lambda.LFunc Core.CoreLParams := {
    name := ⟨name, ()⟩, typeArgs := ["t"], inputs := [(⟨"x", ()⟩, .ftvar "t")], output := .bool }
  let run (r : Lambda.LFunc Core.CoreLParams) :=
    Core.Transform.run elaborated Concrete.perFieldModelPhase.transform
      { Core.Transform.CoreTransformState.emp with factory := .ofArray #[r] }
  let .ok (true, _) := run row
    | throw (IO.userError "expected the split under a polymorphic factory row without axioms")
  let .error msg := run { row with axioms := [only] }
    | throw (IO.userError "the per-field split accepted a polymorphic factory row with an axiom")
  unless msg.message.contains
      s!"the polymorphic axioms or recursion of factory function {name}" do
    throw (IO.userError msg.message)

end
