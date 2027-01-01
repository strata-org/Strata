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

Must-refuse and must-admit checks for the concrete heap's client admission
(`concreteClientErrors`, run by `Heap.Concrete.elaborate`), each on a small client read
against the public signatures, with verdicts on both layouts for admitted forms, plus
model checks for the concrete allocation core. The rule numbers are those of the module
doc of `Strata.Languages.Core.HeapWellFormed`. Rule 4 is enforced and checked at the
per-field split (`HeapAllocationProof`). End-to-end verdicts live in
`CounterPipelineBattery`, `HeapPerField` and `HeapLayoutFacts`. -/

meta section

open Strata Core.Heap
open StrataTest.CounterFixtures (textClient verifyLayout layouts layoutName textVerdicts checkedLabel)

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

/-- Expect `Heap.Concrete.elaborate` to admit `client` and, on both layouts, every label in
    `valid` to pass and no label in `invalid` to pass. -/
private def verdicts (name client : String) (valid invalid : List String) : IO Unit := do
  textVerdicts name client valid invalid opts

private def fields : String :=
  "const Account.balance : Field int;\nconst Account.count : Field int;\nconst Tag.Account : Tag;\n"

/-! ## Heap only through the API -/

-- A heap argument must be a heap variable (or `old` of one), not a composite.
#eval refuses "compositeHeapArg" (fields ++
  "procedure Bad.composite(h0 : Heap, b : bool, o : Ref) {
     check [pick]: Heap.read(if b then h0 else h0, o, Account.balance) == 1;
   };")
  ["heapWellFormed (heap only through the API)", "expected a heap, found"]

#eval refuses "heapEquality" (fields ++
  "procedure Bad.heapEquality(inout h : Heap)
   spec { ensures [sameHeap]: h == old h; }
   { assume [nothing]: true; };")
  ["heapWellFormed (heap only through the API)", "heap equality"]

#eval refuses "heapQuantifier" (fields ++
  "procedure Bad.heapQuantifier() { check [allHeaps]: \
    forall g : Heap :: Heap.allocated(g, Ref.null); };")
  ["quantifier over Heap"]

#eval refuses "writeTrigger" (fields ++
  "procedure Bad.writeTrigger(o : Ref, h : Heap) {
     check [inTrigger]: forall x : Ref :: { Heap.write(h, o, Account.balance, 1) } x == x;
   };")
  ["a Heap.write term where no heap is expected"]

#eval refuses "writeValue" (fields ++
  "procedure Bad.writeValue(o : Ref, h : Heap) {
     check [inWrite]:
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
  ["datatype Bad.Cell: the argument content of MkCell stores a heap",
   "type Bad.Heaps stores a heap",
   "function Bad.heapList: a parameter or the result stores a heap",
   "procedure Bad.heapParam: the variable m stores a heap"]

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

-- A non-generic function returning `Heap` stores a heap in its result.
#eval refuses "heapResult" (fields ++
  "function Bad.next(h : Heap) : Heap;
   procedure P(h : Heap) { check [sure]: true; };")
  ["heapWellFormed (heap only through the API)",
   "function Bad.next: a parameter or the result stores a heap"]

-- The private allocation witnesses are no API operations: a caller factory declaring
-- them polymorphically gets past the factory type check, and rule 1 refuses their uses
-- as it refuses any other function applied to a heap.
#eval show IO Unit from do
  let poly (name : String) : _root_.Core.Function :=
    { freshFunc with
      name := ⟨name, ()⟩
      typeArgs := ["A", "B", "C"]
      inputs := [(⟨"h", ()⟩, .ftvar "A"), (⟨"t", ()⟩, .ftvar "B")]
      output := .ftvar "C" }
  let factory : Lambda.Factory _root_.Core.CoreLParams :=
    [freshOpName, allocateOpName].foldl
      (fun f n => f.pushIfNew (Lambda.LFuncDefined.toLFunc (poly n))) Lambda.FactoryG.default
  for (name, body) in [
      ("predict", "var p : Ref; var r : Ref; p := |$__heap.fresh|(h, Tag.Account); \
         call Heap.new(inout h, Tag.Account, out r); check [predicted]: r == p;"),
      ("allocate", "h := |$__heap.allocate|(h, Tag.Account);")] do
    let p ← textClient name (fields ++
      "function |$__heap.fresh|(h : Heap, t : Tag) : Ref;\n\
       function |$__heap.allocate|(h : Heap, t : Tag) : Heap;\n" ++
      s!"procedure Bad.{name}(inout h : Heap) \{ {body} };")
    let p : _root_.Core.Program := { decls := p.decls.filter (!isPrivateAllocOp ·.name.name) }
    match Concrete.elaborate p factory with
    | .ok _ => throw (IO.userError s!"{name}: a private witness was admitted")
    | .error msg =>
      for w in ["heapWellFormed (heap only through the API)",
                "uses Heap outside a declared heap parameter"] do
        unless msg.message.contains w do
          throw (IO.userError s!"{name}: missing ⟨{w}⟩ in:\n{msg.message}")

/-! ### No axiom binds a heap

A binder over `Heap` ranges over every heap of the encoding, including heaps no run
reaches, so no axiom binds one; a lemma, proved and never assumed, may. The
`roomMeetsTable` axioms are refused in `HeapDesignExamples`. -/

-- An axiom shaped as a definition binds a heap all the same.
#eval refuses "definitionAxiom" (fields ++
  "function WBF.F(h : Heap) : int;
   axiom [WBF.FDef] (h : Heap) { WBF.F(h) }: WBF.F(h) == 0;")
  ["heapWellFormed (heap only through the API)",
   "axiom WBF.FDef: an axiom may not bind a heap"]

-- A guarded defining axiom of an opaque observer too.
#eval refuses "guardedObserver" (fields ++
  "function Bad.opaque(h : Heap, o : Ref) : int;
   axiom [Bad.guardedDef] (h : Heap, o : Ref) { Bad.opaque(h, o) }:
     Heap.allocated(h, o) ==> Bad.opaque(h, o) == Heap.read(h, o, Account.balance);")
  ["axiom Bad.guardedDef: an axiom may not bind a heap"]

-- A lemma over every heap is admitted: it is proved, then assumed by no check.
#eval verdicts "heapLemma" (fields ++
  "function room(h : Heap) : bool { exists r : Ref :: r != Ref.null && !Heap.allocated(h, r) }
   lemma [every] (h : Heap): room(h) == room(h);
   procedure |check|() { check [reachable]: false; };")
  ["every"] ["reachable"]

/-! ## Fields are API-only -/

#eval refuses "fieldEquality" (fields ++
  "procedure Bad.fieldEquality(h : Heap)
   spec { ensures [sameField]: Account.balance == Account.count; }
   { assume [nothing]: true; };")
  ["heapWellFormed (fields are API-only)",
   "field Account.balance used outside an API field argument",
   "field Account.count used outside an API field argument"]

#eval refuses "fieldQuantifier" (fields ++
  "procedure Bad.fieldQuantifier(h : Heap)
   spec { ensures [allFields]: forall f : Field int :: Heap.read(h, Ref.null, f) == 0; }
   { assume [nothing]: true; };")
  ["quantifier over a field type"]

-- A bound field at an API field argument is refused at the argument as well as at its
-- binder: here the binder carries no type (an AST; the surface requires one).
#eval show IO Unit from do
  let f : Expr := .bvar heapLoc 0
  let read := mkCall "Heap.read" [.read heapLoc "h" none, mkCall "Ref.null" [], f]
  let body : Expr := .eq heapLoc read (.intConst heapLoc 0)
  let ax : Expr := .quant heapLoc .all "f" none (Lambda.LExpr.noTrigger heapLoc) body
  let d : _root_.Core.Decl := .proc {
    header := { name := ⟨"Bad.boundField", ()⟩, typeArgs := [],
                inputs := [(⟨"h", ()⟩, heapTy)], outputs := [] },
    spec := { preconditions := [], postconditions := [] },
    body := .structured [.cmd (.cmd (.check "allFields" ax .empty))] false } .empty
  let errors := concreteClientErrors { decls := [d] }
  unless errors.any (fun (_, m) => m.contains "expected a field constant, found") do
    throw (IO.userError s!"a bound field at Heap.read was admitted: {errors.map Prod.snd}")

#eval refuses "polyField" (fields ++
  "function Bad.polyField<T>() : Field T;
   procedure Bad.readsPolyField(h : Heap)
   spec { ensures [polyRead]: Heap.read(h, Ref.null, Bad.polyField()) == 0; }
   { assume [nothing]: true; };")
  ["function Bad.polyField: a parameter or the result stores a field",
   "expected a field constant, found `Bad.polyField`"]

/-! ### Field ids

Core generates the field ids: distinct fields have distinct ids, and further ids exist
for fields the program does not declare. A field id appears only as `Field.id(C.f)` in a
`Locs` argument; there are no id constants, variables, parameters, quantifiers,
comparisons or axioms. -/

#eval verdicts "locsAt" (fields ++
  "procedure Q(o : Ref, inout h : Heap)
   spec {
     ensures [framed]: Heap.onlyModifies(old h, h, Locs.at(o, Field.id(Account.balance)));
     ensures [member]: Locs.mem(Locs.at(o, Field.id(Account.balance)), o, \
       Field.id(Account.balance));
     ensures [otherMember]: Locs.mem(Locs.at(o, Field.id(Account.balance)), o, \
       Field.id(Account.count));
   }
   { h := Heap.write(h, o, Account.balance, 1); };")
  ["framed", "member"] ["otherMember"]

-- Distinct fields have distinct ids without any client axiom.
#eval verdicts "noIds" (fields ++
  "procedure Q(o : Ref, inout h : Heap) {
     var v : int := Heap.read(h, o, Account.count);
     h := Heap.write(h, o, Account.balance, 1);
     check [otherKept]: Heap.read(h, o, Account.count) == v;
     check [overwritten]: Heap.read(h, o, Account.balance) == v;
   };")
  ["otherKept"] ["overwritten"]

#eval refuses "idConstant" (fields ++
  "const Account.balance_id : FieldId;
   procedure P(h : Heap) { check [sure]: true; };")
  ["heapWellFormed (fields are API-only)",
   "function Account.balance_id: a parameter or the result stores a field id"]

#eval refuses "idAxiom" (fields ++
  "const Account.balance_id : FieldId;
   axiom [Account.balance_idDef]: Field.id(Account.balance) == Account.balance_id;
   procedure P(h : Heap) { check [sure]: true; };")
  ["axiom Account.balance_idDef: an axiom may not mention a field id",
   "a field id outside a Locs argument"]

-- An axiom equating two fields' ids would contradict the generated distinct ids, and
-- every assertion after it would pass vacuously.
#eval refuses "equatedIds" (fields ++
  "axiom [same]: Field.id(Account.balance) == Field.id(Account.count);
   procedure P(h : Heap) { check [f]: false; };")
  ["axiom same: an axiom may not mention a field id",
   "a field id outside a Locs argument: `|Field.id|(Account.balance)`"]

-- The same fact through a user function's body.
#eval refuses "equatedIdsViaFunction" (fields ++
  "function sameIds() : bool { Field.id(Account.balance) == Field.id(Account.count) }
   axiom [same]: sameIds();
   procedure P(h : Heap) { check [f]: false; };")
  ["function sameIds: a field id outside a Locs argument"]

-- A footprint function's body may name a field id; an axiom may not reach one through it.
#eval refuses "idAxiomViaFootprint" (fields ++
  "function fpB(r : Ref) : Locs { Locs.at(r, Field.id(Account.balance)) }
   function fpC(r : Ref) : Locs { Locs.at(r, Field.id(Account.count)) }
   function fpBC(r : Ref) : Locs { Locs.union(fpB(r), fpC(r)) }
   axiom [same]: forall r : Ref :: fpBC(r) == fpC(r);
   procedure P(h : Heap) { check [f]: false; };")
  ["axiom same: an axiom may not mention a field id"]

#eval verdicts "footprintFunctionsInChecks" (fields ++
  "function fpB(r : Ref) : Locs { Locs.at(r, Field.id(Account.balance)) }
   function fpC(r : Ref) : Locs { Locs.at(r, Field.id(Account.count)) }
   procedure P(h : Heap, o : Ref) {
     check [onObject]: Locs.subset(fpB(o), Locs.object(o));
     check [inOther]: Locs.subset(fpB(o), fpC(o));
   };")
  ["onObject"] ["inOther"]

#eval refuses "idComparison" (fields ++
  "procedure P(h : Heap) { check [apart]: Field.id(Account.balance) != Field.id(Account.count); };")
  ["procedure P: a field id outside a Locs argument: `|Field.id|(Account.balance)`"]

-- Distinctness of ids needs no statement, and admits none.
#eval refuses "idDistinct" (fields ++
  "const a : FieldId;
   const b : FieldId;
   distinct [ids]: [a, b];
   procedure P(h : Heap) { check [sure]: true; };")
  ["distinct ids: a uses FieldId outside a Locs argument",
   "distinct ids: b uses FieldId outside a Locs argument"]

#eval refuses "idParameter" (fields ++
  "procedure P(h : Heap, k : FieldId) { check [sure]: true; };")
  ["procedure P: the variable k stores a field id"]

#eval refuses "idQuantifier" (fields ++
  "procedure P(h : Heap, o : Ref) {
     check [anyId]: exists k : FieldId :: Locs.mem(Locs.object(o), o, k);
   };")
  ["quantifier over FieldId"]

-- A footprint axiom names a field id even inside a `Locs` argument; a lemma may.
#eval refuses "footprintAxiom" (fields ++
  "function fp(o : Ref) : Locs;
   axiom [fpDef] (o : Ref): fp(o) == Locs.at(o, Field.id(Account.balance));
   procedure P(h : Heap) { check [sure]: true; };")
  ["axiom fpDef: an axiom may not mention a field id"]

#eval admits "footprintLemma" (fields ++
  "function fp(o : Ref) : Locs { Locs.at(o, Field.id(Account.balance)) }
   lemma [fpAt] (o : Ref): Locs.mem(fp(o), o, Field.id(Account.balance));
   procedure P(h : Heap) { check [sure]: true; };")

-- A polymorphic operation instantiated at a field type or at `FieldId`.
#eval refuses "instantiatedAtFields" (fields ++
  "procedure P(h : Heap) {
     check [ids]: mapConst<FieldId>(0) == mapConst<FieldId>(0);
     check [fields]: mapConst<Field int>(0) == mapConst<Field int>(0);
   };")
  ["mapConst uses FieldId outside a Locs argument",
   "mapConst uses a field type outside an API field argument"]

/-! ## Several heaps

A procedure may take several heaps and declare heap locals; any heap variable may be
assigned a heap, and `havoc h` assigns an arbitrary one. -/

#eval verdicts "twoHeaps" (fields ++
  "procedure two(inout a : Heap, inout b : Heap, o : Ref)
   spec { requires [live]: Heap.allocated(a, o); }
   {
     a := Heap.write(a, o, Account.balance, 1);
     check [aSet]: Heap.read(a, o, Account.balance) == 1;
     check [bKept]: Heap.read(b, o, Account.balance) == Heap.read(old b, o, Account.balance);
     check [bSet]: Heap.read(b, o, Account.balance) == 1;
   };")
  ["aSet", "bKept"] ["bSet"]

#eval verdicts "heapLocal" (fields ++
  "procedure assign(inout h : Heap, o : Ref) {
     var g : Heap := Heap.write(h, o, Account.balance, 3);
     h := g;
     check [three]: Heap.read(h, o, Account.balance) == 3;
     h := old h;
     check [back]: Heap.read(h, o, Account.balance) == Heap.read(old h, o, Account.balance);
     check [stillThree]: Heap.read(h, o, Account.balance) == 3;
   };")
  ["three", "back"] ["stillThree"]

-- A heap local keeps the loop-entry heap for the invariant and the checks after the loop.
#eval verdicts "loopSnapshot" (fields ++
  "procedure loopSnap(inout h : Heap, o : Ref, p : Ref, n : int)
   spec { requires [apart]: o != p; }
   {
     var saved : Heap := h;
     var i : int := 0;
     while (int.lt(i, n))
       invariant [frame]: Heap.read(h, p, Account.balance) == Heap.read(saved, p, Account.balance)
     { h := Heap.write(h, o, Account.balance, i); i := int.add(i, 1); }
     check [pSame]: Heap.read(h, p, Account.balance) == Heap.read(saved, p, Account.balance);
     check [oSame]: Heap.read(h, o, Account.balance) == Heap.read(saved, o, Account.balance);
   };")
  ["pSame"] ["oSame"]

-- So does `old h`, in the invariant itself.
#eval verdicts "oldInInvariant" (fields ++
  "procedure loopOld(inout h : Heap, o : Ref, p : Ref, n : int)
   spec { requires [apart]: o != p; }
   {
     var i : int := 0;
     while (int.lt(i, n))
       invariant [frame]: Heap.read(h, p, Account.balance) == Heap.read(old h, p, Account.balance)
     { h := Heap.write(h, o, Account.balance, i); i := int.add(i, 1); }
     check [pSame]: Heap.read(h, p, Account.balance) == Heap.read(old h, p, Account.balance);
     check [oSame]: Heap.read(h, o, Account.balance) == Heap.read(old h, o, Account.balance);
   };")
  ["pSame"] ["oSame"]

-- After `havoc h` the heap is any heap of the encoding.
#eval verdicts "havocHeap" (fields ++
  "procedure scramble(inout h : Heap, o : Ref)
   spec { requires [live]: Heap.allocated(h, o); }
   {
     havoc h;
     check [stillLive]: Heap.allocated(h, o);
     assume [grown]: Heap.grows(old h, h);
     check [liveAfter]: Heap.allocated(h, o);
   };")
  ["liveAfter"] ["stillLive"]

-- The same name may be a heap in one block and an integer in another.
#eval verdicts "heapName" (fields ++
  "procedure renamed(inout h0 : Heap, b : bool, o : Ref) {
     if (b) {
       var n : Heap := h0;
       check [nSame]: Heap.read(n, o, Account.balance) == Heap.read(h0, o, Account.balance);
     }
     else { var n : int := 0; check [snd]: n == 0; check [sndFalse]: n == 1; }
   };")
  ["nSame", "snd"] ["sndFalse"]

/-! ## Abstract bodies and heap functions -/

-- A contract-only procedure is admitted: a call takes its contract, exactly as Core
-- calls every procedure, so refusing the bodiless spelling would only force the same
-- trust through an empty body with free clauses. Its spec is still admission-checked.
#eval admits "bodiless" (fields ++
  "procedure Lib.touch(inout h : Heap)
   spec { ensures [trusted]: Heap.onlyModifies(old h, h, Locs.none()); };")

-- A bodiless heap function is uninterpreted: contracts may state it and calls carry it.
#eval verdicts "bodilessValid" (fields ++
  "function valid(h : Heap, a : Ref) : bool;
   procedure touch(inout h : Heap, a : Ref)
   spec { requires [pre]: valid(h, a); ensures [post]: valid(h, a); };
   procedure client(inout h : Heap, a : Ref)
   spec { requires [v]: valid(h, a); }
   {
     call touch(inout h, a);
     check [still]: valid(h, a);
     check [other]: valid(h, Ref.null);
   };")
  ["still"] ["other"]

-- A bodiless heap function seen by a call to a later member of a procedure block: the form
-- that `migrateDeclOrder` gives a function declared between a caller and its callee.
#eval verdicts "forwardObserver" (fields ++
  "function obs(h : Heap) : bool;
   rec procedure early(inout h : Heap, r : Ref) { call later(inout h, r); }
   procedure later(inout h : Heap, r : Ref) {
     check [same]: obs(Heap.write(h, r, Account.balance, 0))
       == obs(Heap.write(Heap.write(h, r, Account.balance, 0), r, Account.balance, 0));
     check [differ]: obs(h) == obs(Heap.write(h, r, Account.balance, 1));
   };")
  ["same"] ["differ"]

-- A recursive heap function with fuel.
#eval verdicts "recursiveHeapFunction" ("datatype Nat { Z(), S(pred : Nat) };\n" ++ fields ++
  "rec function count(h : Heap, o : Ref, @[cases] k : Nat) : int
   { if Nat..isZ(k) then 0
     else int.add(Heap.read(h, o, Account.balance), count(h, o, Nat..pred!(k))) };
   procedure p(inout h : Heap, o : Ref) {
     check [two]: count(h, o, S(S(Z())))
       == int.add(Heap.read(h, o, Account.balance), Heap.read(h, o, Account.balance));
     check [wrong]: count(h, o, S(Z())) == 7;
   };")
  ["two"] ["wrong"]

/-! ## Direct-AST backstops

The ordinary type checker intercepts some shapes before `elaborate` could reach the
admission rules, so these checks exercise the rules on ASTs. (The remaining defensive
branches — lambda over `Heap`, a constant storing a heap, a call instantiating a type
parameter at `Heap` — have no surface spelling and stay untested.) -/

-- Rule 3: a heap variable may not contain `#` (the per-field storage separator). A
-- quoted surface identifier such as `|a#b|` reaches the same check; the AST pins the
-- message without the reader.
#eval show IO Unit from do
  let d : _root_.Core.Decl := .proc {
    header := { name := ⟨"Bad.hash", ()⟩, typeArgs := [],
                inputs := [(⟨"a#b", ()⟩, Core.Heap.heapTy)], outputs := [] },
    spec := { preconditions := [], postconditions := [] },
    body := .structured [] false } .empty
  let errors := concreteClientErrors { decls := [d] }
  unless errors.any (fun (_, m) =>
      m.contains "the heap a#b must not have `#` in its name") do
    throw (IO.userError s!"rule 3 missed a `#` heap variable: {errors.map Prod.snd}")

/-! ## `Ref` quantifiers are the client's to write -/

-- A lemma may quantify over all references, guarded or not.
#eval admits "unguardedLemma" (fields ++
  "procedure first(h : Heap) { check [sure]: true; };
   lemma [Ids.idAlias] (h0 : Heap, h1 : Heap):
     (forall p : Ref :: Heap.read(h0, p, Account.balance) == Heap.read(h1, p, Account.balance))
       ==> Heap.onlyModifies(h0, h1, Locs.none());")

-- So may assertions, under every guard shape or none.
#eval admits "guardedForms" (fields ++
  "procedure first(h : Heap, m : Map Ref bool, p : Ref) {
     check [alloc]: forall r : Ref :: Heap.allocated(h, r) ==> r != Ref.null || true;
     check [select]: forall a : Ref, b : Ref :: m[a] && m[b] ==> a == b || true;
     check [eq]: forall r : Ref :: r == p ==> true;
   };")

-- An unguarded existential, like an unguarded universal.
#eval admits "unguardedExists" (fields ++
  "procedure first(h : Heap) {
     check [found]: exists r : Ref :: Heap.read(h, r, Account.balance) == 7;
   };")

-- The connective forms: a true disjunct, a biconditional of two
-- guard atoms, a negated guarded conjunction, and a guarded existential.
#eval admits "guardedConnectives" (fields ++
  "procedure first(h : Heap, m : Map Ref bool, p : Ref) {
     check [orTrue]: forall r : Ref :: r == p || (Heap.allocated(h, r) ==> r != Ref.null);
     check [equiv]: forall r : Ref :: Heap.allocated(h, r) <==> m[r];
     check [negated]: forall r : Ref :: \
       !(Heap.allocated(h, r) && Heap.read(h, r, Account.balance) == 0) || true;
     check [someLive]: exists r : Ref :: \
       Heap.allocated(h, r) && Heap.read(h, r, Account.balance) == 0;
   };")

-- An axiom over all references, leading or not.
#eval admits "prefixAxiom" (fields ++
  "function Bad.p(r : Ref) : bool;
   axiom [Bad.everywhere]: forall r : Ref :: Bad.p(r);
   procedure P(h : Heap) { check [sure]: true; };")

-- A defining axiom binding references at the definition itself...
#eval admits "refDefiningAxiom" (fields ++
  "function Def.f(r : Ref) : int;
   axiom [Def.fDef]: forall r : Ref :: Def.f(r) == 0;
   procedure P(h : Heap) { check [sure]: true; };")

-- ...and one whose right-hand side nests a quantifier over every reference.
#eval admits "definitionSmuggles" (fields ++
  "function Bad.p(r : Ref) : bool;
   function Def.g(x : int) : bool;
   axiom [Def.gDef]: forall x : int :: Def.g(x) == (forall r : Ref :: Bad.p(r));
   procedure P(h : Heap) { check [sure]: true; };")

/-! ## The heaps a procedure starts from

The entry heap is any heap of the encoding, including one whose table marks every
reference allocated. Comparing the unallocated set with a finite footprint, directly or
through a wrapper, is admitted; an assumption of such a comparison, false in every run, is
satisfiable by such a heap, so the checks after it are not certified. A true fact about
free references is not provable either, and z3 answers the first with a counterexample
on the monolithic layout. A cover that every non-null reference is allocated, over the
entry heap, after `havoc h` or over an uninitialized heap local, is satisfiable by such a
heap: z3 under `smt.mbqi=true` reports it covered on the monolithic layout, though no run
allocates every reference, and likewise for the same cover guarded by a select that is true
at every reference. After a call to a procedure without a contract the heap is as
unconstrained, and there the settings below decide neither the cover nor the free-reference
assert. This is a known limitation: Core assumes no law that excludes
such heaps (the module doc of `Strata.Languages.Core.HeapWellFormed`). No solver may report
the cover unreachable or false, since the encoding has the full table. -/

#eval verdicts "wrappedReserve" (fields ++
  "function Bad.one(o : Ref) : Locs { Locs.object(o) }
   function Bad.two(o : Ref) : Locs { Locs.union(Bad.one(o), Locs.none()) }
   procedure P(h : Heap, o : Ref)
   spec { requires [swallow]: Locs.unallocated(h) == Bad.one(o); }
   { check [pReachable]: false; };
   procedure Q(h : Heap, o : Ref)
   spec { requires [bound]: Locs.subset(Locs.unallocated(h), Bad.two(o)); }
   { check [qReachable]: false; };")
  [] ["pReachable", "qReachable"]

#eval show IO Unit from do
  let p ← textClient "junkEntryHeap"
    "procedure p(inout h : Heap) {
       check [freeRef]: exists r : Ref :: r != Ref.null && !Heap.allocated(h, r);
     };
     procedure q(inout h : Heap) {
       check [roomLeft]: !Locs.subset(Locs.unallocated(h), Locs.object(Ref.null));
     };
     procedure entry(inout h : Heap) {
       cover [fullEntry]: forall r : Ref :: r != Ref.null ==> Heap.allocated(h, r);
     };
     procedure afterHavoc(inout h : Heap) {
       havoc h;
       cover [fullHavoc]: forall r : Ref :: r != Ref.null ==> Heap.allocated(h, r);
     };
     procedure local() {
       var h : Heap;
       cover [fullLocal]: forall r : Ref :: r != Ref.null ==> Heap.allocated(h, r);
     };
     procedure havocIt(inout h : Heap) { };
     procedure afterCall(inout h : Heap) {
       call havocIt(inout h);
       cover [fullCall]: forall r : Ref :: r != Ref.null ==> Heap.allocated(h, r);
     };
     procedure freeAfterCall(inout h : Heap) {
       call havocIt(inout h);
       check [freeRefCall]: exists r : Ref :: r != Ref.null && !Heap.allocated(h, r);
     };
     procedure guarded(inout h : Heap) {
       cover [fullGuarded]: forall r : Ref ::
         mapConst<Ref>(true)[r] ==> (r == Ref.null || Heap.allocated(h, r));
     };"
  let z3 := { opts with solver := "z3", solverOptions := #[("smt.mbqi", "true")] }
  for (solver, o) in [("cvc5", opts), ("z3", z3)] do
    for layout in layouts do
      let site := s!"{layoutName layout}/{solver}"
      let results ← verifyLayout p layout { o with solverTimeout := 10 }
      for label in ["freeRef", "roomLeft", "freeRefCall"] do
        let r ← checkedLabel results site label
        if r.isSuccess then throw (IO.userError s!"{site}/{label}: {r.formatOutcome}")
        if solver == "z3" && layout.isNone && label == "freeRef" && !r.isFailure then
          throw (IO.userError s!"{site}/{label}: expected a counterexample: {r.formatOutcome}")
      for label in ["fullEntry", "fullHavoc", "fullLocal", "fullCall", "fullGuarded"] do
        let r ← checkedLabel results site label
        if solver == "z3" && layout.isNone && label != "fullCall" && !r.passes then
          throw (IO.userError s!"{site}/{label}: expected the full table to cover it: \
            {r.formatOutcome}")
        if !r.passes && !r.isUnknown then
          throw (IO.userError s!"{site}/{label}: expected covered or unknown: {r.formatOutcome}")

/-! ## Reserved names -/

/-- Rename the declaration `old` of a parsed client to `new` (names the parser refuses). -/
private def renamed (source old new : String) : IO Core.Program := do
  let p ← textClient s!"renamed-{new}" source
  return { p with decls := p.decls.map fun d => match d with
    | .func f md => if f.name.name == old then .func { f with name := ⟨new, ()⟩ } md else d
    | d => d }

#eval show IO Unit from do
  let source := fields ++
    "function Plain.f(x : int) : int { x }\nprocedure P(h : Heap) { check [sure]: true; };"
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

-- A heap `table` with a field `|0|` has the component `$__heap#table#0`, which no
-- generated temporary shares: the split's footprint temporaries are `$__heap#$__table#<n>`.
#eval verdicts "tableAndZero"
  "const |0| : Field int;
   procedure Q(l : Locs, inout table : Heap)
   spec { ensures [fr]: Heap.onlyModifies(old table, table, l); };
   procedure P(o : Ref, inout table : Heap) {
     table := Heap.write(table, o, |0|, 5);
     check [five]: Heap.read(table, o, |0|) == 5;
     call Q(Locs.none(), inout table);
     check [kept]: Heap.read(table, o, |0|) == 5;
     check [six]: Heap.read(table, o, |0|) == 6;
   };
   procedure R(o : Ref, inout table : Heap) {
     table := Heap.write(table, o, |0|, 5);
     call Q(Locs.object(o), inout table);
     check [mayChange]: Heap.read(table, o, |0|) == 5;
   };"
  ["five", "kept"] ["six", "mayChange"]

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
       check [sqCountIsOld]: Heap.read(h, o, Account.count) == 5;
       check [sqCountIsNew]: Heap.read(h, o, Account.count) == 1;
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
  -- The laws are stated at live references, the ones a client's reads and writes meet.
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
