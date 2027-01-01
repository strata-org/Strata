/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # A quantifier over a class ranges over the allocated objects of the class

`forall(o: C) => P` lowers to `forall o: Composite :: allocated ==> (o is C ==> P)`, and
`exists(o: C) => P` to `exists o: Composite :: allocated && (o is C && P)`. `ConstrainedTypeElim`
guards the body with the type test of `C`, which holds of the objects of `C` and of its
subclasses. `HeapParameterization` guards it with the allocation of `o` in the current heap:
`0 <= r < Heap..nextReference!($heap)` for the reference `r = Composite..ref!(o)`, and
`$tagOf(r) == Composite..typeTag!(o)`, the tag `o` carries is the one `new` recorded for `r`. -/

/-! ## Allocation decides the verdict

An entry procedure starts from the empty heap, so a quantifier over a class there is vacuous until
an object is allocated. A precondition covers the objects allocated at the call: an input, not an
object allocated later. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite C { var f: int }

procedure emptyHeap()
  entry
  opaque
  modifies *
{
  check forall(o: C) => o#f == 3
};

procedure oneObject()
  entry
  opaque
  modifies *
{
  var c: C := new C;
  c#f := 3;
  check forall(o: C) => o#f == 3
};

procedure allocatedAtCall(c: C)
  requires forall(o: C) => o#f > 0
  opaque
{
  check c#f > 0
};
// current cortex-verify: extra L9 error: assertion does not hold
// current cortex-verify: extra L19 error: assertion does not hold
#end

#eval testLaurelVerification <|
#strata
program Laurel;
composite C { var f: int }
composite E extends C { var g: int }

procedure existsInEmptyHeap()
  entry
  opaque
  modifies *
{
  check exists(o: C) => true
//^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure preStateOnly()
  requires forall(o: C) => o#f > 0
  opaque
  modifies *
{
  var c: C := new C;
  check c#f > 0
//^^^^^^^^^^^^^ error: assertion could not be proved
};

procedure subclassCounts()
  entry
  opaque
  modifies *
{
  var e: E := new E;
  e#f := 4;
  check forall(o: C) => o#f == 3
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L10 error: assertion does not hold
// current cortex-verify: extra L10 error: assertion could not be proved
#end

/-! ## The type test is of the object

`new D` records `$tagOf(r) == D_TypeTag()` for its reference `r`, so the value
`MkComposite(r, C_TypeTag())` is not allocated and an object of `D` is not in the range of a
quantifier over `C`. The solver does not refute `existsOverOtherClass`: it reports that the
assertion could not be proved, which claims nothing. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite C { var f: int }
composite E extends C { var g: int }
composite D { var h: int }

procedure otherClass()
  entry
  opaque
  modifies *
{
  var d: D := new D;
  d#h := 4;
  check forall(o: C) => o#f == 3
};

procedure existsOverOtherClass()
  entry
  opaque
  modifies *
{
  var d: D := new D;
  check exists(o: C) => true
//^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion could not be proved
};

procedure existsWithWitness()
  entry
  opaque
  modifies *
{
  var c: C := new C;
  c#f := 3;
  check exists(o: C) => o#f == 3
};

procedure existsOverSubclass()
  entry
  opaque
  modifies *
{
  var d: D := new D;
  var e: E := new E;
  e#f := 5;
  check exists(o: C) => o#f == 5
};
// current cortex-verify: extra L13 error: assertion does not hold
#end

/-! ## `new` hands out a nonnegative reference in any procedure

A procedure that is not an `entry` one starts from an arbitrary heap. Before each allocation,
`HeapParameterization` assumes `0 <= Heap..nextReference!($heap)`, which holds in every heap a run
reaches, so the object `new` returns is allocated there too. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite C { var f: int }

procedure newInAnyHeap()
  opaque
  modifies *
{
  var c: C := new C;
  check exists(o: C) => o == c
};
#end

/-! ## Objects of sibling classes are distinct

The tag `new` records for a reference makes the object at that reference of one class. So objects
of two sibling classes, inputs or one allocated and one returned, do not share the cells of an
inherited field. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
composite Other extends Base { var w: int }

procedure siblings(x: Node, y: Other)
  opaque
  modifies *
{
  x#v := 1;
  y#v := 2;
  check x#v == 1
};

procedure mkOther() returns (o: Other) opaque modifies *;

procedure siblingReturned(x: Node)
  opaque
  modifies *
{
  var n: Node := new Node;
  var y: Other := mkOther();
  n#v := 1;
  y#v := 2;
  check n#v == 1
};
#end

/-! ## Known gap: a reference read from a field

Nothing says that the value of a field of class type is allocated. It is not in every run: a field
that was never written holds no object (the Laurel interpreter keeps it unset). So, for an input
`x` whose `next` the caller never wrote, these assertions do not hold, and the verdicts below claim
nothing false. A field that the procedure wrote holds the value written. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Node { var next: Node var f: int }

procedure readNext(x: Node)
  opaque
{
  check exists(o: Node) => o == x#next
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure readNextField(x: Node)
  requires forall(o: Node) => o#f > 0
  opaque
{
  var c: Node := x#next;
  check c#f > 0
//^^^^^^^^^^^^^ error: assertion could not be proved
};

procedure writtenNext(x: Node, y: Node)
  opaque
  modifies x
{
  x#next := y;
  check exists(o: Node) => o == x#next
};
// current cortex-verify: missing L16 error: assertion could not be proved
#end

/-! ## A quantifier over an array type is refused

The translation to Core has no type test of arrays to guard it with. -/

#eval testLaurelVerification <|
#strata
program Laurel;
procedure overArrays()
  opaque
{
  check forall(a: Array<int>) => true
//                ^^^^^^^^^^ not-yet-implemented: the quantifier over 'a' ranges over the allocated arrays, which the translation to Core cannot express: it has no type test of arrays
};
// current cortex-verify: fails Cortex lowering failed: QuantifierRanges: a quantifier over '(Array int)' is not supported: its range, the values of that type, cannot be stated exactly
#end

/-! ## The record of `new` reaches a quantifier in a function

`$tagOf` is a function, so the record `new` makes in a procedure and the guard of a quantifier in a
function body apply the same one. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite C { var f: int }
procedure anyC() returns (r: bool) { return exists(o: C) => true };

procedure afterNew()
  entry
  opaque
  modifies *
{
  var c: C := new C;
  check anyC()
};

procedure emptyHeap()
  entry
  opaque
  modifies *
{
  check anyC()
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L19 error: assertion does not hold
// current cortex-verify: extra L11 error: assertion could not be proved
// current cortex-verify: extra L19 error: assertion could not be proved
#end

/-! ## A quantifier over a class reads the heap

Resolution counts such a quantifier as a read of the heap, as `HeapParameterization` does: there
its binder still names the class. So a `throwsOn` guard over objects is refused like any guard that
reads the heap, and `old` of such a quantifier is not a no-op. -/

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Exception {}
procedure throwsIfAny()
  throws (e: Exception)
  opaque
  throwsOn exists(o: Exception) => true {
//         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^ not-yet-implemented: a `throwsOn` guard that reads the heap is not yet supported
  }
;
// current cortex-verify: fails Laurel resolution failed: [a `throwsOn` guard that reads the heap is not yet supported: a guard is evaluated in the pre-state by definition, but the lowering reads it in the post-state, so a guard naming a field (`x#f`) or calling a heap-reading procedure would silently mean "held on exit". Restrict the guard to parameters.]
#end

-- The same guard on a procedure with a body that throws, and a frame on the guard.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Exception {}
composite Counter { var value: int }
procedure alwaysThrows(c: Counter)
  throws (e: Exception)
  opaque
  modifies c
  throwsOn exists(o: Exception) => true { modifies c }
//         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^ not-yet-implemented: a `throwsOn` guard that reads the heap is not yet supported
{
  var ex: Exception := new Exception;
  throw ex
};
// current cortex-verify: fails Laurel resolution failed: [a `throwsOn` guard that reads the heap is not yet supported: a guard is evaluated in the pre-state by definition, but the lowering reads it in the post-state, so a guard naming a field (`x#f`) or calling a heap-reading procedure would silently mean "held on exit". Restrict the guard to parameters.]
#end

-- No "`old(...)` has no effect" warning: the object `c` that `mk` returns was not allocated on
-- entry, so the postcondition holds.
#eval testLaurelVerification <|
#strata
program Laurel;
composite C { var f: int }
procedure mk() returns (c: C)
  opaque
  ensures !old(exists(o: C) => o == c)
{
  c := new C
};
#end

/-! ## Generic composites

`new Box<int>` records the tag of the instantiation, `Box$a1$int`, like any other tag, so a
quantifier over an instantiation ranges over the objects allocated at it, and the free conditions
"allocated" of a composite input or output at an instantiation assume its recorded tag. A witness
tag of an uncalled generic procedure is neither recorded nor assumed (two parameters at two witnesses
may be one object, `GenericInstantiationAliasing`), and a quantifier over an instantiation at a
witness is refused. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var n: int }
composite C { var f: int }
composite D { var h: int }

procedure otherClassOnly()
  entry
  opaque
  modifies *
{
  var d: D := new D;
  check exists(o: Box<int>) => true
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion could not be proved
};

procedure otherInstantiationOnly()
  entry
  opaque
  modifies *
{
  var b: Box<int> := new Box<int>;
  check exists(o: Box<bool>) => true
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion could not be proved
};

procedure instantiationIsNoC()
  entry
  opaque
  modifies *
{
  var b: Box<int> := new Box<int>;
  check forall(o: C) => o#f == 0
};

procedure noInstantiationAllocated()
  entry
  opaque
  modifies *
{
  var d: D := new D;
  check forall(o: Box<int>) => o#n == 0
};

procedure allocatedInstantiation()
  entry
  opaque
  modifies *
{
  var b: Box<int> := new Box<int>;
  b#n := 1;
  check exists(o: Box<int>) => o == b;
  check forall(o: Box<int>) => o#n == 0
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure inputAtInstantiation(x: Box<int>)
  opaque
{
  check exists(o: Box<int>) => o == x
};

procedure inputInRange(x: Box<int>)
  requires forall(o: Box<int>) => o#n > 0
  opaque
{
  check x#n > 0
};

procedure mk() returns (r: Box<int>)
  opaque
  modifies *
{
  r := new Box<int>
};

procedure outputAtInstantiation()
  entry
  opaque
  modifies *
{
  var r: Box<int> := mk();
  check exists(o: Box<int>) => o == r
};

procedure outputInRange()
  entry
  opaque
  modifies *
{
  var r: Box<int> := mk();
  assume forall(o: Box<int>) => o#n == 7;
  check r#n == 7
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- An object of a composite extending two instantiations is in the range of both.
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var n: int }
composite D extends Box<int>, Box<bool> { }

procedure bothInstantiations()
  entry
  opaque
  modifies *
{
  var d: D := new D;
  check exists(o: Box<bool>) => o == d;
  check exists(o: Box<int>) => o == d
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- In an uncalled generic procedure, checked at a witness `A`, `new Box<A>` records no tag: `A`
-- may be `int`, so the object is in the range of a quantifier over `Box<int>`.
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var n: int }

procedure witnessMayBeInt<A>(m: TotalMap int A)
  requires forall(o: Box<int>) => o#n == 0
  opaque
  modifies *
{
  var x: Box<A> := new Box<A>;
  x#n := 1;
  check forall(o: Box<int>) => o#n == 0
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion could not be proved
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- A quantifier over `Box<A>` there is refused: its objects may be those of any instantiation.
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var n: int }
composite D { var h: int }

procedure witnessOtherClassOnly<A>(m: TotalMap int A)
  opaque
  modifies *
{
  var d: D := new D;
  check exists(o: Box<A>) => true
//                ^^^^^^ not-yet-implemented: the quantifier over 'o' ranges over the objects of a generic type at the type parameters of an uncalled generic procedure, which may be those of any instantiation
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- Known gap: a quantifier over the type parameter itself is not refused. Its binder, the witness,
-- ranges over every allocated reference, so `exists(a: A) => true` verifies after only `new D`,
-- though no `A` exists when `A` is a class with no object allocated. Mainline does the same: it
-- guards no quantifier over objects.
#eval testLaurelVerification <|
#strata
program Laurel;
composite D { var h: int }

procedure witnessTypeParameter<A>(m: TotalMap int A)
  opaque
  modifies *
{
  var d: D := new D;
  check exists(a: A) => true
};
// current cortex-verify: fails Cortex lowering failed: GroundAnnots: the expression exists a : A :: true has an operator or binder without a type annotation or annotated with a type that has a type variable
#end

/-! ## The Laurel route and the route through Cortex

Each program is verified on both routes: `Laurel.verifyToMessagesCapturing` and the Core program
of `Cortex.translate`. Each line gives the verdict of one route: `verified` when every goal passes,
`fails` otherwise, and, for the route through Cortex, `refused by the verifier` when Core rejects
the program before any goal.

Known gap: the routes disagree on the first, third and last programs. The route through Cortex
starts an `entry` procedure from an arbitrary heap, not from the empty one: nothing bounds
`next($heap)` above at its start. So objects of `C` may be allocated there before the first
statement, with any value of `f`. -/

/-- The verdict of each route on `block`. -/
private def routeVerdicts (block : StrataDDM.SourcedProgram) : IO Unit := do
  let program ← translateLaurel block.program
  let laurel ← Laurel.verifyToMessagesCapturing program defaultLaurelTestOptions
  let laurelErrs := laurel.filter (·.kind != .warning)
  IO.println s!"laurel: {if laurelErrs.isEmpty then "verified" else "fails"}"
  let core ← match Cortex.translate {} program with
    | (some c, _) => pure c
    | (none, ms) => throw (IO.userError s!"{ms.map (·.message)}")
  let options : Core.VerifyOptions :=
    { Core.VerifyOptions.default with vcgen := .symexec .default, verbose := .quiet }
  let results ← IO.FS.withTempDir fun dir => do (Core.verify core dir options).toBaseIO
  match results with
  | .ok results =>
    IO.println s!"cortex: {if (results.filter (!·.isSuccess)).isEmpty then "verified" else "fails"}"
  | .error _ => IO.println "cortex: refused by the verifier"

/--
info: laurel: verified
cortex: fails
-/
#guard_msgs in
#eval routeVerdicts <|
#strata
program Laurel;
composite C { var f: int }
procedure emptyHeap()
  entry
  opaque
  modifies *
{
  check forall(o: C) => o#f == 3
};
#end

/--
info: laurel: fails
cortex: fails
-/
#guard_msgs in
#eval routeVerdicts <|
#strata
program Laurel;
composite C { var f: int }
procedure existsInEmptyHeap()
  entry
  opaque
  modifies *
{
  check exists(o: C) => true
};
#end

/--
info: laurel: verified
cortex: fails
-/
#guard_msgs in
#eval routeVerdicts <|
#strata
program Laurel;
composite C { var f: int }
procedure oneObject()
  entry
  opaque
  modifies *
{
  var c: C := new C;
  c#f := 3;
  check forall(o: C) => o#f == 3
};
#end

/--
info: laurel: fails
cortex: fails
-/
#guard_msgs in
#eval routeVerdicts <|
#strata
program Laurel;
composite C { var f: int }
procedure preStateOnly()
  requires forall(o: C) => o#f > 0
  opaque
  modifies *
{
  var c: C := new C;
  check c#f > 0
};
#end

/--
info: laurel: verified
cortex: fails
-/
#guard_msgs in
#eval routeVerdicts <|
#strata
program Laurel;
composite C { var f: int }
composite D { var h: int }
procedure otherClass()
  entry
  opaque
  modifies *
{
  var d: D := new D;
  d#h := 4;
  check forall(o: C) => o#f == 3
};
#end
