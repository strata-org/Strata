/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Cli.VerifyOptions
meta import StrataTest.Transform.TestSupport
meta import StrataTest.Transform.FixtureLoader
meta import Strata.Languages.Core
meta import Strata.Languages.Core.HeapWellFormed
import StrataDDM.Integration.Lean.HashCommands

/-! # The admission battery

Must-refuse checks for the concrete heap's client admission (`concreteClientErrors`,
run by `Heap.Concrete.elaborate`), each on a small client read against the public
signatures, plus model checks for the concrete allocation core. Rules 10 and 12 have
further refusal checks in `HeapAllocationProof`, `QuantifiedFootprint` and
`ConcreteHeap` (rule 12's wrapper case is below); rule 11 is enforced and checked at the
per-field split
(`HeapAllocationProof`). End-to-end verdicts live in `CounterPipelineBattery`,
`HeapPerField` and `HeapLayoutFacts`. -/

meta section

open Strata Core.Heap
open StrataTest.CounterFixtures (textClient verifyLayout layouts layoutName)

private def opts : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with heapApi := true, useArrayTheory := true }

/-- Expect `Heap.Concrete.elaborate` to refuse `client`, reporting each `wanted` fragment. -/
private def refuses (name client : String) (wanted : List String) : IO Unit := do
  let p ← textClient name client
  match Concrete.elaborate p with
  | .ok _ => throw (IO.userError s!"{name}: expected a refusal")
  | .error msg =>
    for w in wanted do
      unless msg.message.contains w do
        throw (IO.userError s!"{name}: missing ⟨{w}⟩ in:\n{msg.message}")

/-- Expect `Heap.Concrete.elaborate` to admit `client`. -/
private def admits (name client : String) : IO Unit := do
  let p ← textClient name client
  if let .error msg := Concrete.elaborate p then
    throw (IO.userError s!"{name}: refused: {msg.message}")

private def fields : String :=
  "const Account.balance : Field int;\nconst Account.count : Field int;\nconst Tag.Account : Tag;\n"

/-! ## Heap only through the API -/

-- A heap argument must be a heap variable (or `old` of one), not a composite.
#eval refuses "compositeHeapArg" (fields ++
  "procedure Bad.composite(h0 : Heap, b : bool, o : Ref) {
     assert [pick]: Heap.read(if b then h0 else h0, o, Account.balance) == 1;
   };")
  ["heapWellFormed (heap only through the API)", "expected a heap, found"]

#eval refuses "heapEquality" (fields ++
  "procedure Bad.heapEquality(inout h : Heap)
   spec { ensures [sameHeap]: h == old h; }
   { assume [nothing]: true; };")
  ["heapWellFormed (heap only through the API)", "heap equality"]

#eval refuses "heapQuantifier" (fields ++
  "procedure Bad.heapQuantifier() { assert [allHeaps]: \
    forall g : Heap :: Heap.allocated(g, Ref.null); };")
  ["quantifier over Heap"]

#eval refuses "writeTrigger" (fields ++
  "procedure Bad.writeTrigger(o : Ref, h : Heap) {
     assert [inTrigger]: forall x : Ref :: { Heap.write(h, o, Account.balance, 1) } x == x;
   };")
  ["a Heap.write term where no heap is expected",
   "heapWellFormed (guarded Ref quantifiers)"]

#eval refuses "writeValue" (fields ++
  "procedure Bad.writeValue(o : Ref, h : Heap) {
     assert [inWrite]:
       Heap.read(Heap.write(h, o, Account.balance, if h == h then 1 else 0), \
         o, Account.balance) == 1;
   };")
  ["heap equality"]

-- A heap stored in a datatype, a synonym, a function's signature or a procedure's parameter.
#eval refuses "storedHeaps" (fields ++
  "datatype Bad.Cell { MkCell(content : Heap) };
   type Bad.Heaps := Map int Heap;
   function Bad.heapList(m : Map int Heap) : int;
   procedure Bad.heapParam(m : Map int Heap) { assume [nothing]: true; };")
  ["datatype Bad.Cell: the argument content of MkCell stores a heap or a field",
   "type Bad.Heaps stores a heap or a field",
   "function Bad.heapList: a parameter or the result stores a heap or a field",
   "procedure Bad.heapParam: the variable m stores a heap or a field"]

-- A heap passed at a parameter not declared Heap, at the input and output positions.
#eval refuses "polyCalls" (fields ++
  "procedure Poly.inP<T>(x : T) { };
   procedure Poly.outP<T>(out x : T) { havoc x; };
   procedure Poly.callsIn(h : Heap) { call Poly.inP(h); };
   procedure Poly.callsOut(inout h : Heap) { call Poly.outP(out h); };")
  ["the heap h is passed at parameter x of Poly.inP, which is not declared Heap",
   "the heap h is passed out at a call to Poly.outP; a heap parameter must be inout"]

-- Declaring the heap itself `out` is rule 1: the heap moves only through the API.
#eval refuses "outHeap" (fields ++
  "procedure Bad.outHeap(out h : Heap) { havoc h; };")
  ["heapWellFormed (heap only through the API)",
   "the heap h is an out parameter; make it inout"]

/-! ## Fields are constants -/

#eval refuses "fieldEquality" (fields ++
  "procedure Bad.fieldEquality(h : Heap)
   spec { ensures [sameField]: Account.balance == Account.count; }
   { assume [nothing]: true; };")
  ["field Account.balance used outside an API field argument",
   "field Account.count used outside an API field argument"]

#eval refuses "fieldQuantifier" (fields ++
  "procedure Bad.fieldQuantifier(h : Heap)
   spec { ensures [allFields]: forall f : Field int :: Heap.read(h, Ref.null, f) == 0; }
   { assume [nothing]: true; };")
  ["quantifier over a field type"]

#eval refuses "polyField" (fields ++
  "function Bad.polyField<T>() : Field T;
   procedure Bad.readsPolyField(h : Heap)
   spec { ensures [polyRead]: Heap.read(h, Ref.null, Bad.polyField()) == 0; }
   { assume [nothing]: true; };")
  ["function Bad.polyField: a parameter or the result stores a heap or a field",
   "expected a field constant, found `Bad.polyField`"]

/-! ## One current heap -/

#eval refuses "heapLocal" (fields ++
  "procedure Bad.heapLocal(h : Heap) { var x : Heap := h; assert [sure]: true; };")
  ["heapWellFormed (one current heap)",
   "a client procedure may not declare a Heap local"]

#eval refuses "twoHeaps" (fields ++
  "procedure Bad.twoHeaps(inout a : Heap, inout b : Heap) { assume [nothing]: true; };")
  ["heapWellFormed (one current heap)",
   "a procedure has at most one current heap input"]

/-! ## Abstract bodies and heap functions -/

-- A contract-only procedure is admitted: a call takes its contract, exactly as Core
-- calls every procedure, so refusing the bodiless spelling would only force the same
-- trust through an empty body with free clauses. Its spec is still admission-checked.
#eval admits "bodiless" (fields ++
  "procedure Lib.touch(inout h : Heap)
   spec { ensures [trusted]: Heap.onlyModifies(old h, h, Locs.none()); };")

-- Rule 6: one procedure cannot declare a name both as a heap and at another type,
-- in any blocks of its body.
#eval refuses "heapName" (fields ++
  "procedure Bad.renamed(inout h0 : Heap, b : bool) {
     if (b) { var n : Heap := h0; assume [fst]: true; }
     else { var n : int := 0; assert [snd]: n == 0; }
   };")
  ["heapWellFormed (heap names)",
   "n is declared both as a heap and at another type"]

-- Rule 8 is a backstop behind the admission type check: the private witnesses are
-- not in the public signatures, so `elaborate` already refuses them as unknown
-- (`CounterPipelineBattery` pins that). Exercise the rule itself on a direct AST.
#eval show IO Unit from do
  let witness : _root_.Core.Heap.Expr := .op heapLoc ⟨freshOpName, ()⟩ none
  let d : _root_.Core.Decl := .ax { name := "Bad.witness", e := witness } .empty
  let errors := concreteClientErrors { decls := [d] }
  unless errors.any (fun (_, m) => m.contains "heapWellFormed (private allocation)"
      && m.contains "is private to Heap.new") do
    throw (IO.userError s!"rule 8 missed the private witness: {errors.map Prod.snd}")

#eval refuses "heapFunctions" (fields ++
  "function WBF.F(h : Heap) : int;
   axiom [WBF.FDef] (h : Heap) { WBF.F(h) }: WBF.F(h) == 0;
   rec function RecF.depth(h : Heap, o : Ref, @[cases] fuel : int) : int
   { if int.le(fuel, 0) then 0 else RecF.depth(h, o, int.sub(fuel, 1)) };")
  ["function WBF.F: over a heap, with no body",
   "a recursive function over a heap"]

-- An opaque observer with only a guarded defining axiom is refused the same way.
#eval refuses "guardedObserver" (fields ++
  "function Bad.opaque(h : Heap, o : Ref) : int;
   axiom [Bad.guardedDef] (h : Heap, o : Ref) { Bad.opaque(h, o) }:
     Heap.allocated(h, o) ==> Bad.opaque(h, o) == Heap.read(h, o, Account.balance);")
  ["an axiom over Heap must define a user function F",
   "function Bad.opaque: over a heap, with no body"]

/-! ## Field ids

Without id axioms the concrete field-ID constructors already provide distinct
identities. A client that states SOME ids must state them all, must not share
them, and no other axiom may mention field ids. -/

#eval admits "noIds" (fields ++
  "procedure Q(o : Ref, inout h : Heap) {
     var v : int := Heap.read(h, o, Account.count);
     h := Heap.write(h, o, Account.balance, 1);
     assert [otherKept]: Heap.read(h, o, Account.count) == v;
   };")

#eval refuses "partialIds" (fields ++
  "const Account.balance_id : FieldId;
   axiom [Account.balance_idDef]: Field.id(Account.balance) == Account.balance_id;
   procedure P(h : Heap) { assert [sure]: true; };")
  ["heapWellFormed (distinct field ids)",
   "field Account.count needs exactly one axiom"]

#eval refuses "forgedId" (fields ++
  "const Account.balance_id : FieldId;
   axiom [Account.balance_idDef]: Field.id(Account.balance) == Account.balance_id;
   axiom [Account.count_idDef]: Field.id(Account.count) == Account.balance_id;
   procedure P(h : Heap) { assert [sure]: true; };")
  ["fields share the id Account.balance_id"]

#eval refuses "closedIds" (fields ++
  "const Account.balance_id : FieldId;
   const Account.count_id : FieldId;
   axiom [Account.balance_idDef]: Field.id(Account.balance) == Account.balance_id;
   axiom [Account.count_idDef]: Field.id(Account.count) == Account.count_id;
   distinct [Account.ids]: [Account.balance_id, Account.count_id];
   axiom [Bad.closedIds]: forall k : FieldId :: k == Account.balance_id || k == Account.count_id;
   procedure P(h : Heap) { assert [sure]: true; };")
  ["axiom Bad.closedIds: only a field's id axiom may mention field ids"]

-- The API's own `Field.id` counts: an axiom equating two fields' ids is refused. Admitted,
-- it would contradict the generated distinct constructor identities, and every assertion
-- after it would pass vacuously.
#eval refuses "equatedIds" (fields ++
  "axiom [same]: Field.id(Account.balance) == Field.id(Account.count);
   procedure P(h : Heap) { assert [f]: false; };")
  ["axiom same: only a field's id axiom may mention field ids"]

-- The same fact through a user function's body is refused too.
#eval refuses "equatedIdsViaFunction" (fields ++
  "function sameIds() : bool { Field.id(Account.balance) == Field.id(Account.count) }
   axiom [same]: sameIds();
   procedure P(h : Heap) { assert [f]: false; };")
  ["axiom same: only a field's id axiom may mention field ids"]

-- An id axiom is recognized in either orientation.
#eval admits "flippedIds" (fields ++
  "const Account.balance_id : FieldId;
   const Account.count_id : FieldId;
   axiom [Account.balance_idDef]: Account.balance_id == Field.id(Account.balance);
   axiom [Account.count_idDef]: Field.id(Account.count) == Account.count_id;
   distinct [Account.ids]: [Account.balance_id, Account.count_id];
   procedure P(h : Heap) { assert [sure]: true; };")

-- With two declared ids, one distinct declaration must list them all.
#eval refuses "noDistinct" (fields ++
  "const Account.balance_id : FieldId;
   const Account.count_id : FieldId;
   axiom [Account.balance_idDef]: Field.id(Account.balance) == Account.balance_id;
   axiom [Account.count_idDef]: Field.id(Account.count) == Account.count_id;
   procedure P(h : Heap) { assert [sure]: true; };")
  ["no distinct declaration lists every field id"]

-- An id declared as a defined function is not an uninterpreted constant.
#eval refuses "definedId" (fields ++
  "const Account.balance_id : FieldId;
   function Account.count_id() : FieldId { Account.balance_id }
   axiom [Account.balance_idDef]: Field.id(Account.balance) == Account.balance_id;
   axiom [Account.count_idDef]: Field.id(Account.count) == Account.count_id;
   procedure P(h : Heap) { assert [sure]: true; };")
  ["the id Account.count_id of field Account.count must be a constant"]

/-! ## Direct-AST backstops

The ordinary type checker intercepts these shapes before `elaborate` could reach
the admission rules, so exercise the rules on ASTs, as the private-allocation
test above does. (The remaining defensive branches — lambda over `Heap`, a
constant storing a heap, a call instantiating a type parameter at `Heap` — have
no surface spelling at all and stay untested.) -/

-- Rule 9: a procedure that writes an input heap must take it inout. The surface
-- route is intercepted by the type checker ("is modified but is not an output
-- parameter", pinned in `HeapAllocationProof`).
#eval show IO Unit from do
  let hId : Core.CoreIdent := ⟨"h", ()⟩
  let d : _root_.Core.Decl := .proc {
    header := { name := ⟨"Bad.inputWrite", ()⟩, typeArgs := [],
                inputs := [(hId, Core.Heap.heapTy)], outputs := [] },
    spec := { preconditions := [], postconditions := [] },
    body := .structured [.cmd (.cmd (.set hId .nondet .empty))] false } .empty
  let errors := concreteClientErrors { decls := [d] }
  unless errors.any (fun (_, m) =>
      m.contains "a procedure must take the current heap inout to modify it") do
    throw (IO.userError s!"rule 9 missed an input-heap write: {errors.map Prod.snd}")

-- Rule 5 backstop: a bodiless client function duplicating a row name generated by a
-- declared datatype. (The surface duplicate is refused by the ordinary type checker.)
#eval show IO Unit from do
  let ctor : Lambda.LConstr Unit :=
    { name := ⟨"MkD", ()⟩, args := [(⟨"x", ()⟩, Lambda.LMonoTy.tcons "int" [])],
      testerName := "D..isMkD" }
  let dt : _root_.Core.Decl := .type (.data
    [{ name := "D", typeArgs := [], constrs := [ctor], constrs_ne := by simp }]) .empty
  let some row := (datatypeRowNames [dt]).toList.head?
    | throw (IO.userError "the datatype generated no row names")
  let f : _root_.Core.Decl := .func { (default : Core.Function) with name := ⟨row, ()⟩ } .empty
  let errors := concreteClientErrors { decls := [dt, f] }
  unless errors.any
      (fun (_, m) => m.contains "a declared datatype generates the same function name") do
    throw (IO.userError s!"rule 5 missed a generated-row duplicate ({row}): {errors.map Prod.snd}")

-- Rule 5: a heap variable may not contain `#` (the per-field storage separator).
-- The field-name branch is checked from the surface above; the heap-variable
-- branch needs an AST, since `#` does not lex inside a surface identifier.
#eval show IO Unit from do
  let d : _root_.Core.Decl := .proc {
    header := { name := ⟨"Bad.hash", ()⟩, typeArgs := [],
                inputs := [(⟨"a#b", ()⟩, Core.Heap.heapTy)], outputs := [] },
    spec := { preconditions := [], postconditions := [] },
    body := .structured [] false } .empty
  let errors := concreteClientErrors { decls := [d] }
  unless errors.any (fun (_, m) =>
      m.contains "the heap a#b must not have `#` in its name") do
    throw (IO.userError s!"rule 5 missed a `#` heap variable: {errors.map Prod.snd}")

/-! ## Guarded `Ref` quantifiers -/

#eval refuses "unguardedLemma" (fields ++
  "procedure first(h : Heap) { assert [sure]: true; };
   lemma [Ids.idAlias] (h0 : Heap, h1 : Heap):
     (forall p : Ref :: Heap.read(h0, p, Account.balance) == Heap.read(h1, p, Account.balance))
       ==> Heap.onlyModifies(h0, h1, Locs.none());")
  ["heapWellFormed (guarded Ref quantifiers)",
   "lemma Ids.idAlias: the quantifier `forall p : Ref` is not guarded"]

-- The guarded forms are accepted: Heap.allocated, a Map Ref bool select, and
-- equality with a binder-free term.
#eval admits "guardedForms" (fields ++
  "procedure first(h : Heap, m : Map Ref bool, p : Ref) {
     assert [alloc]: forall r : Ref :: Heap.allocated(h, r) ==> r != Ref.null || true;
     assert [select]: forall a : Ref, b : Ref :: m[a] && m[b] ==> a == b || true;
     assert [eq]: forall r : Ref :: r == p ==> true;
   };")

-- An unguarded existential is refused like an unguarded universal.
#eval refuses "unguardedExists" (fields ++
  "procedure first(h : Heap) {
     assert [found]: exists r : Ref :: Heap.read(h, r, Account.balance) == 7;
   };")
  ["heapWellFormed (guarded Ref quantifiers)",
   "the quantifier `exists r : Ref` is not guarded"]

-- The connective forms stay admitted: a true disjunct, a biconditional of two
-- guard atoms, a negated guarded conjunction, and a guarded existential.
#eval admits "guardedConnectives" (fields ++
  "procedure first(h : Heap, m : Map Ref bool, p : Ref) {
     assert [orTrue]: forall r : Ref :: r == p || (Heap.allocated(h, r) ==> r != Ref.null);
     assert [equiv]: forall r : Ref :: Heap.allocated(h, r) <==> m[r];
     assert [negated]: forall r : Ref :: \
       !(Heap.allocated(h, r) && Heap.read(h, r, Account.balance) == 0) || true;
     assert [someLive]: exists r : Ref :: \
       Heap.allocated(h, r) && Heap.read(h, r, Account.balance) == 0;
   };")

-- A leading axiom — before any procedure or lemma — is checked like any other
-- declaration: position grants no exemption.
#eval refuses "prefixAxiom" (fields ++
  "function Bad.p(r : Ref) : bool;
   axiom [Bad.everywhere]: forall r : Ref :: Bad.p(r);
   procedure P(h : Heap) { assert [sure]: true; };")
  ["heapWellFormed (guarded Ref quantifiers)",
   "axiom Bad.everywhere: the quantifier `forall r : Ref` is not guarded"]

-- A defining axiom may bind references at the definition itself...
#eval admits "refDefiningAxiom" (fields ++
  "function Def.f(r : Ref) : int;
   axiom [Def.fDef]: forall r : Ref :: Def.f(r) == 0;
   procedure P(h : Heap) { assert [sure]: true; };")

-- ...but its right-hand side is still scanned for nested quantifiers.
#eval refuses "definitionSmuggles" (fields ++
  "function Bad.p(r : Ref) : bool;
   function Def.g(x : int) : bool;
   axiom [Def.gDef]: forall x : int :: Def.g(x) == (forall r : Ref :: Bad.p(r));
   procedure P(h : Heap) { assert [sure]: true; };")
  ["heapWellFormed (guarded Ref quantifiers)",
   "axiom Def.gDef: the quantifier `forall r : Ref` is not guarded"]

/-! ## Reserve comparisons through wrappers -/

-- A user function whose body is a finite footprint cannot smuggle the comparison
-- past rule 12, including through one level of indirection.
#eval refuses "wrappedReserve" (fields ++
  "function Bad.one(o : Ref) : Locs { Locs.object(o) }
   function Bad.two(o : Ref) : Locs { Locs.union(Bad.one(o), Locs.none()) }
   procedure P(h : Heap, o : Ref)
   spec { requires [swallow]: Locs.unallocated(h) == Bad.one(o); }
   { assume [nothing]: true; };
   procedure Q(h : Heap, o : Ref)
   spec { requires [bound]: Locs.subset(Locs.unallocated(h), Bad.two(o)); }
   { assume [nothing]: true; };")
  ["heapWellFormed (reserve comparisons)",
   "compares an unallocated mask with a finite footprint",
   "bounds an unallocated mask by a finite footprint"]

/-! ## Reserved names -/

/-- Rename the declaration `old` of a parsed client to `new` (names the parser refuses). -/
private def renamed (source old new : String) : IO Core.Program := do
  let p ← textClient s!"renamed-{new}" source
  return { p with decls := p.decls.map fun d => match d with
    | .func f md => if f.name.name == old then .func { f with name := ⟨new, ()⟩ } md else d
    | d => d }

#eval show IO Unit from do
  let source := fields ++
    "function Plain.f(x : int) : int { x }\nprocedure P(h : Heap) { assert [sure]: true; };"
  for (new, wanted) in [
      ("$__f", "the name $__f starts with `$__`, which is reserved for generated names"),
      ("Cell#val", "a field's name must not contain `#`")] do
    let old := if new == "Cell#val" then "Account.count" else "Plain.f"
    let p ← renamed source old new
    match Concrete.elaborate p with
    | .ok _ => throw (IO.userError s!"{new}: expected a refusal")
    | .error msg =>
      unless msg.message.contains wanted do
        throw (IO.userError s!"{new}: missing ⟨{wanted}⟩ in:\n{msg.message}")

/-! ## An assignment changes two fields at once

A heap assignment changes everything it writes at once. When a new value reads a
field the same assignment changes, a layout that assigns per-field components one
by one must compute the new values first: the count written from the old balance
stays the old balance. -/

#eval show IO Unit from do
  let p ← textClient "seq" (fields ++
    "procedure Seq.countReadsOldBalance(o : Ref, inout h : Heap) {
       assume [sqBalance5]: Heap.read(h, o, Account.balance) == 5;
       h := Heap.write(Heap.write(h, o, Account.balance, 1), o, Account.count,
         Heap.read(h, o, Account.balance));
       assert [sqCountIsOld]: Heap.read(h, o, Account.count) == 5;
       assert [sqCountIsNew]: Heap.read(h, o, Account.count) == 1;
     };")
  for layout in layouts do
    let site := layoutName layout
    let results ← verifyLayout p layout opts
    unless results.any (fun r => r.obligation.label == "sqCountIsOld" && r.isSuccess) do
      throw (IO.userError s!"{site}: sqCountIsOld should pass")
    let some r := results.find? (·.obligation.label == "sqCountIsNew")
      | throw (IO.userError s!"{site}: missing sqCountIsNew")
    if r.isSuccess then
      throw (IO.userError s!"{site}: sqCountIsNew certified a false assertion")

/-! ## The concrete allocation core satisfies the abstract interface

This allocation model has two disjoint pools of references. Both empty states
have the same unallocated footprint, and their first choices differ. Check the
allocation laws from `apiLawsDDM` below against the model as lemmas —
the seven this field-less model can state (`Heap.allocate_frame` speaks about
field values, which the model does not carry). -/

private def concreteCoreDDM : StrataDDM.Program :=
#strata
program Core;

type Tag;
datatype Ref () { |Ref.null|(), Obj(id : int, tag : Tag, pool : bool) };
datatype Heap () { MkHeap(next : int, tags : Map int Tag, pool : bool) };
datatype FieldId () { Key() };
datatype Locs () { AllDead(), DeadIn(a : Heap) };

function |Heap.size|(a : Heap) : int { if int.lt(Heap..next!(a), 0) then 0 else Heap..next!(a) }
function |Heap.allocated|(a : Heap, r : Ref) : bool
{ Ref..isObj(r) && int.le(0, Ref..id!(r)) && int.lt(Ref..id!(r), Heap..next!(a))
    && Heap..pool!(a) == Ref..pool!(r) && Heap..tags!(a)[Ref..id!(r)] == Ref..tag!(r) }
function |Ref.tag|(r : Ref) : Tag { Ref..tag!(r) }
function |$__heap.fresh|(a : Heap, t : Tag) : Ref { Obj(Heap.size(a), t, Heap..pool!(a)) }
function |$__heap.allocate|(a : Heap, t : Tag) : Heap
{ MkHeap(int.add(Heap.size(a), 1), Heap..tags!(a)[Heap.size(a) := t], Heap..pool!(a)) }
function |Locs.unallocated|(a : Heap) : Locs
{ if int.le(Heap..next!(a),0) then AllDead() else DeadIn(a) }
function |Locs.unallocatedAt|(a : Heap, k : FieldId) : Locs { Locs.unallocated(a) }
function |Locs.mem|(L : Locs, r : Ref, k : FieldId) : bool
{ Locs..isAllDead(L) || !Heap.allocated(Locs..a!(L),r) }

lemma [sameFootprintDifferentChoice] (tags : Map int Tag, t : Tag):
  Locs.unallocated(MkHeap(0,tags,false)) == Locs.unallocated(MkHeap(0,tags,true))
  && |$__heap.fresh|(MkHeap(0,tags,false),t) != |$__heap.fresh|(MkHeap(0,tags,true),t);
#end

#guard (translateEmbedded concreteCoreDDM).2.isEmpty

/-- The documented laws of the heap vocabulary. They are specification, not
    shipped declarations: the elaboration installs definitions for every public API
    name, and the statable laws are proved below against this file's field-less model.
    `Locs.subset`, `Heap.grows` and `Heap.allocatesExactly` are definitional (their
    pointwise meanings live in `ConcreteHeapSupport`), so they stay bodiless here;
    the per-field pass relies on `Locs.extensional` when it compares membership
    tables for equality. -/
private def apiLawsDDM : StrataDDM.Program :=
#strata
program Core;

type Heap;
type Tag;
type Ref;
type FieldId;
type Locs;

const |Ref.null| : Ref;
function |Ref.tag|(o : Ref) : Tag;
function |Heap.allocated|(h : Heap, o : Ref) : bool;
function |$__heap.fresh|(h : Heap, t : Tag) : Ref;
function |$__heap.allocate|(h : Heap, t : Tag) : Heap;
function |Locs.mem|(L : Locs, o : Ref, k : FieldId) : bool;
function |Locs.none|() : Locs;
function |Locs.at|(p : Ref, k : FieldId) : Locs;
function |Locs.objs|(s : Map Ref bool, k : FieldId) : Locs;
function |Locs.object|(p : Ref) : Locs;
function |Locs.unallocated|(h : Heap) : Locs;
function |Locs.unallocatedAt|(h : Heap, k : FieldId) : Locs;
function |Locs.union|(A : Locs, B : Locs) : Locs;
function |Locs.subset|(A : Locs, B : Locs) : bool;
function |Heap.onlyModifies|(h0 : Heap, h1 : Heap, L : Locs) : bool;

axiom [Locs.mem_none] (o : Ref, k : FieldId) { Locs.mem(Locs.none(), o, k) }:
  !Locs.mem(Locs.none(), o, k);
axiom [Locs.mem_at] (p : Ref, j : FieldId, o : Ref, k : FieldId) { Locs.mem(Locs.at(p, j), o, k) }:
  Locs.mem(Locs.at(p, j), o, k) == (o == p && k == j);
axiom [Locs.mem_objs] (s : Map Ref bool, j : FieldId, o : Ref, k : FieldId)
  { Locs.mem(Locs.objs(s, j), o, k) }:
  Locs.mem(Locs.objs(s, j), o, k) == (s[o] && k == j);
// Every field of p, declared or not.
axiom [Locs.mem_object] (p : Ref, o : Ref, k : FieldId) { Locs.mem(Locs.object(p), o, k) }:
  Locs.mem(Locs.object(p), o, k) == (o == p);
axiom [Locs.mem_unallocated] (h : Heap, o : Ref, k : FieldId)
  { Locs.mem(Locs.unallocated(h), o, k) }:
  Locs.mem(Locs.unallocated(h), o, k) == !Heap.allocated(h, o);
axiom [Locs.mem_unallocatedAt] (h : Heap, j : FieldId, o : Ref, k : FieldId)
  { Locs.mem(Locs.unallocatedAt(h, j), o, k) }:
  Locs.mem(Locs.unallocatedAt(h, j), o, k) == (!Heap.allocated(h, o) && k == j);
axiom [Locs.mem_union] (A : Locs, B : Locs, o : Ref, k : FieldId)
  { Locs.mem(Locs.union(A, B), o, k) }:
  Locs.mem(Locs.union(A, B), o, k) == (Locs.mem(A, o, k) || Locs.mem(B, o, k));
axiom [Locs.extensional] (A : Locs, B : Locs):
  (forall o : Ref, k : FieldId :: Locs.mem(A, o, k) == Locs.mem(B, o, k)) ==> A == B;
axiom [Heap.onlyModifies_refl] (h : Heap, L : Locs) { Heap.onlyModifies(h, h, L) }:
  Heap.onlyModifies(h, h, L);
axiom [Heap.onlyModifies_trans] (h0 : Heap, h1 : Heap, h2 : Heap, L : Locs, M : Locs)
  { Heap.onlyModifies(h1, h2, M), Heap.onlyModifies(h0, h2, L) }
  { Heap.onlyModifies(h0, h1, L), Heap.onlyModifies(h1, h2, M) }:
  (Heap.onlyModifies(h0, h1, L) && Heap.onlyModifies(h1, h2, M) && Locs.subset(M, L))
    ==> Heap.onlyModifies(h0, h2, L);
axiom [Heap.onlyModifies_sym] (h0 : Heap, h1 : Heap, L : Locs)
  { Heap.onlyModifies(h0, h1, L) }:
  Heap.onlyModifies(h0, h1, L) ==> Heap.onlyModifies(h1, h0, L);
axiom [Heap.fresh_unallocated] (h : Heap, t : Tag) { |$__heap.fresh|(h, t) }:
  !Heap.allocated(h, |$__heap.fresh|(h, t));
axiom [Heap.allocate_exactly] (h : Heap, t : Tag, o : Ref)
  { Heap.allocated(|$__heap.allocate|(h, t), o) }:
  Heap.allocated(|$__heap.allocate|(h, t), o) ==
    (Heap.allocated(h, o) || o == |$__heap.fresh|(h, t));
axiom [Heap.fresh_not_null] (h : Heap, t : Tag) { |$__heap.fresh|(h, t) }:
  |$__heap.fresh|(h, t) != Ref.null;
axiom [Heap.fresh_tag] (h : Heap, t : Tag) { |$__heap.fresh|(h, t) }:
  Ref.tag(|$__heap.fresh|(h, t)) == t;
axiom [Heap.null_unallocated] (h : Heap) { Heap.allocated(h, Ref.null) }:
  !Heap.allocated(h, Ref.null);
axiom [Heap.allocate_frame] (h : Heap, t : Tag) { |$__heap.allocate|(h, t) }:
  Heap.onlyModifies(h, |$__heap.allocate|(h, t), Locs.none());
#end

#guard (translateEmbedded apiLawsDDM).2.isEmpty


/--
info: sameFootprintDifferentChoice: ✅ pass
Locs.mem_unallocated: ✅ pass
Locs.mem_unallocatedAt: ✅ pass
Heap.fresh_unallocated: ✅ pass
Heap.allocate_exactly: ✅ pass
Heap.fresh_not_null: ✅ pass
Heap.fresh_tag: ✅ pass
Heap.null_unallocated: ✅ pass
-/
#guard_msgs in
#eval do
  -- Every documented law is classified: `statable` is proved against this model
  -- below; `unstatable` names functions the field-less model does not define. A
  -- new law fails here until it is added to one of the two lists.
  let statable := ["Locs.mem_unallocated", "Locs.mem_unallocatedAt", "Heap.fresh_unallocated",
    "Heap.allocate_exactly", "Heap.fresh_not_null", "Heap.fresh_tag", "Heap.null_unallocated"]
  let unstatable := ["Locs.mem_none", "Locs.mem_at", "Locs.mem_objs", "Locs.mem_object",
    "Locs.mem_union", "Locs.extensional", "Heap.onlyModifies_refl", "Heap.onlyModifies_trans",
    "Heap.onlyModifies_sym", "Heap.allocate_frame"]
  let lawDecls := (translateEmbedded apiLawsDDM).1.decls
  let axNames := lawDecls.filterMap fun (d : Core.Decl) => match d with
    | .ax a _ => some a.name | _ => none
  unless axNames.all (fun n => statable.contains n || unstatable.contains n)
      && (statable ++ unstatable).all axNames.contains do
    throw (IO.userError s!"the documented laws changed: reclassify them here ({axNames})")
  let laws := lawDecls.filterMap fun (d : Core.Decl) => match d with
    | .ax a md =>
      if statable.contains a.name then
        some (Core.Decl.lemma { name := a.name, e := a.e } md)
      else none
    | _ => none
  StrataTest.TestSupport.printResults
    { decls := (translateEmbedded concreteCoreDDM).1.decls ++ laws }
    { opts with heapApi := false }

/-! ## The generated heap satisfies the laws

The checks above pin the documented laws against a hand-written field-less model. The
two checks here hold them against the definitions the elaboration actually generates,
so the shipped model cannot quietly drift from them. First, the client-statable laws —
read after write, the cross-field and cross-object frames, allocation stability under a
write, and the write frame — stated as client lemmas and proved through the real
pipeline on both layouts. -/

#eval show IO Unit from do
  -- Rule 7 demands a guard on each Ref binder; the laws at live references are the
  -- ones a client can use.
  let p ← textClient "generatedHeapLaws" (fields ++
    "lemma [readAfterWrite] (h : Heap, o : Ref, v : int):
       Heap.allocated(h, o) ==>
       Heap.read(Heap.write(h, o, Account.balance, v), o, Account.balance) == v;
     lemma [readOtherField] (h : Heap, o : Ref, v : int):
       Heap.allocated(h, o) ==>
       Heap.read(Heap.write(h, o, Account.balance, v), o, Account.count)
         == Heap.read(h, o, Account.count);
     lemma [readOtherObject] (h : Heap, o : Ref, p : Ref, v : int):
       (Heap.allocated(h, o) && Heap.allocated(h, p) && p != o) ==>
       Heap.read(Heap.write(h, o, Account.balance, v), p, Account.balance)
         == Heap.read(h, p, Account.balance);
     lemma [writeKeepsAlloc] (h : Heap, o : Ref, p : Ref, v : int):
       (Heap.allocated(h, o) && Heap.allocated(h, p)) ==>
       Heap.allocated(Heap.write(h, o, Account.balance, v), p) == Heap.allocated(h, p);
     lemma [writeFrame] (h : Heap, o : Ref, v : int):
       Heap.allocated(h, o) ==>
       Heap.onlyModifies(h, Heap.write(h, o, Account.balance, v), Locs.object(o));")
  for layout in StrataTest.CounterFixtures.layouts do
    let rs ← StrataTest.CounterFixtures.verifyLayout p layout opts
    for l in ["readAfterWrite", "readOtherField", "readOtherObject",
        "writeKeepsAlloc", "writeFrame"] do
      unless rs.any (fun r => r.obligation.label == l && r.isSuccess) do
        throw (IO.userError
          s!"{StrataTest.CounterFixtures.layoutName layout}: generated-heap law {l}: {rs.format}")

/-! Second, the documented vocabulary laws themselves, grafted as lemmas onto an
elaborated client's output and proved from the installed definitions (flag off: the
elaborated program is ordinary Core, so the private allocation names may appear). -/

#eval show IO Unit from do
  let p ← textClient "lawsOnGenerated" fields
  let elaborated ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
  -- The five allocation laws name the functional witnesses `$__heap.fresh` and
  -- `$__heap.allocate`, which the concrete model does not define: its allocator is
  -- relational (`$__heap.Alloc.freshFor` / `mark`). The `AllocationLaws` battery holds
  -- those laws against the generated heap end to end, through `Heap.new`'s contract.
  let functionalAllocLaws := ["Heap.fresh_unallocated", "Heap.allocate_exactly",
    "Heap.fresh_not_null", "Heap.fresh_tag", "Heap.allocate_frame"]
  let laws := (translateEmbedded apiLawsDDM).1.decls.filterMap fun (d : Core.Decl) =>
    match d with
    | .ax a md =>
      if functionalAllocLaws.contains a.name then none
      else some (Core.Decl.lemma { name := a.name, e := a.e } md)
    | _ => none
  let rs ← (Strata.Core.verifyProgram { decls := elaborated.decls ++ laws }
    { opts with heapApi := false }).toIO IO.userError
  let failed := rs.toList.filter fun r => laws.any
    (fun d => d.names.any (·.name == r.obligation.label)) && !r.isSuccess
  unless failed.isEmpty do
    throw (IO.userError s!"generated definitions lost documented laws: \
      {failed.map (·.obligation.label)}")

/-! ## Extensionality in a concrete location-set model

In `concreteLocsDDM`, a location set pairs a membership map with a ghost value.
`Alloc.unallocated_value` fixes that value for every unallocated footprint.
When two inventories agree on liveness, their unallocated footprints therefore
agree on both components. Z3 proves their equality. -/

private def concreteLocsDDM : StrataDDM.Program :=
#strata
program Core;

type Tag;
datatype Ref () { |Ref.null|(), Obj(id : int, tag : Tag) };
datatype Alloc () { MkAlloc(next : int, tags : Map int Tag) };
type FieldId;
type LocsId;
function Locs.ghost0() : LocsId;
datatype Locs () { MkLocs(chi : Map Ref (Map FieldId bool), ghost : LocsId) };

function Alloc.allocated(a : Alloc, r : Ref) : bool
{ Ref..isObj(r) && int.le(0, Ref..id!(r)) && int.lt(Ref..id!(r), Alloc..next!(a))
    && Alloc..tags!(a)[Ref..id!(r)] == Ref..tag!(r) }
function |Locs.mem|(L : Locs, o : Ref, k : FieldId) : bool;
axiom [Locs.mem_chi] (L : Locs, o : Ref, k : FieldId)
  { Locs.mem(L, o, k) } { Locs..chi!(L)[o][k] }:
  Locs.mem(L, o, k) == Locs..chi!(L)[o][k];
function Alloc.unallocated(a : Alloc) : Locs;
function Alloc.unallocatedAt(a : Alloc, k : FieldId) : Locs;
axiom [Alloc.mem_unallocated] (a : Alloc, o : Ref, k : FieldId)
  { Locs.mem(Alloc.unallocated(a), o, k) }:
  Locs.mem(Alloc.unallocated(a), o, k) == !Alloc.allocated(a, o);
axiom [Alloc.mem_unallocatedAt] (a : Alloc, j : FieldId, o : Ref, k : FieldId)
  { Locs.mem(Alloc.unallocatedAt(a, j), o, k) }:
  Locs.mem(Alloc.unallocatedAt(a, j), o, k) == (!Alloc.allocated(a, o) && k == j);
axiom [Alloc.unallocated_value] (a : Alloc) { Alloc.unallocated(a) }:
  Alloc.unallocated(a) == MkLocs(Locs..chi!(Alloc.unallocated(a)), Locs.ghost0());

lemma [Alloc.unallocated_extensional] (a : Alloc, b : Alloc):
  (forall r : Ref :: Alloc.allocated(a, r) <==> Alloc.allocated(b, r)) ==>
  Alloc.unallocated(a) == Alloc.unallocated(b);
#end

#guard (translateEmbedded concreteLocsDDM).2.isEmpty

/--
info: Alloc.unallocated_extensional: ✅ pass
-/
#guard_msgs in
#eval StrataTest.TestSupport.printResults
  { decls := (translateEmbedded concreteLocsDDM).1.decls }
  { opts with solver := "z3", heapApi := false }

/-! ## Rewriting the value already in a cell preserves field contents and allocation
membership. A heap identity claim is refused instead of proved. -/

#eval show IO Unit from do
  let p ← textClient "entryExit" "const amount : Field int;
    procedure writeBack(inout h : Heap, p : Ref)
    spec {
      ensures [noFieldChanges]: Heap.onlyModifies(old h,h,Locs.none());
      ensures [noDeallocations]: Heap.grows(old h,h);
      ensures [noAllocations]: Heap.grows(h,old h);
    }
    { h := Heap.write(h,p,amount,Heap.read(h,p,amount)); };"
  for layout in layouts do
    let results ← verifyLayout p layout opts
    for label in ["noFieldChanges", "noDeallocations", "noAllocations"] do
      unless results.any (fun r => r.obligation.label == label && r.isSuccess) do
        throw (IO.userError s!"{layoutName layout}: failed to prove {label}")

#eval refuses "identityHelper" "function Bad.requireIdentity(a : Heap, b : Heap) : bool
    requires a == b;
  { true }
  procedure Bad.throughHelper(inout h : Heap)
  spec { ensures [viaHelper]: Bad.requireIdentity(h,old h); }
  {};"
  ["function Bad.requireIdentity: heap equality"]

end
