/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel
meta import StrataCortex.Tests.Util.TestCortex

/-!
# Cortex to Core over the heap API

The route `Cortex.heapApiLoweringPasses` makes the heap explicit over the heap API
(`HeapExplicit`), and `ToCore` emits none of the declarations of the names Core's heap API
installs, so that the Core program is a client of Core's heap API, which `heapApi` elaborates to
its definitions; the axiomatic heap is the Core prelude `Cortex.heapApiAxiomaticPrelude`.
-/

open StrataTest.Util
open StrataDDM (SourcedProgram)
open Strata

/-- The Core program of a Laurel program on the route over the heap API, printed, and its
type check. -/
meta def printHeapApiCore (block : SourcedProgram) : IO Unit := do
  let laurelProgram ← translateLaurel block.program
  match Cortex.toCortex {} laurelProgram with
  | (none, _) => IO.println "no Cortex program"
  | (some m, _) =>
    match Cortex.toCoreProgramHeapApi m with
    | .error e => IO.println s!"lowering failed: {e}"
    | .ok core =>
      IO.println (toString (Cortex.formatHeapApi core))
      match Cortex.typeCheckHeapApi core with
      | .ok _ => IO.println "type check: ok"
      | .error e => IO.println s!"type check: {e}"

/-- The type check of the Core program of a Laurel program on the route over the heap API. -/
meta def checkHeapApiCore (block : SourcedProgram) : IO Unit := do
  let laurelProgram ← translateLaurel block.program
  match Cortex.toCortex {} laurelProgram with
  | (none, _) => IO.println "no Cortex program"
  | (some m, _) =>
    match Cortex.toCoreProgramHeapApi m with
    | .error e => IO.println s!"lowering failed: {e}"
    | .ok core =>
      match Cortex.typeCheckHeapApi core with
      | .ok _ => IO.println "type check: ok"
      | .error e => IO.println s!"type check: {e}"

/-- The outcome of each obligation of the Core program of a Laurel program on the route over the
heap API, verified by symbolic execution (`--vcgen symexec`) with the route's options
(`Cortex.heapApiVerifyOptions`). -/
meta def verifyHeapApiCore (block : SourcedProgram) : IO Unit := do
  let laurelProgram ← translateLaurel block.program
  match Cortex.toCortex {} laurelProgram with
  | (none, _) => IO.println "no Cortex program"
  | (some m, _) =>
    match Cortex.toCoreProgramHeapApi m with
    | .error e => IO.println s!"lowering failed: {e}"
    | .ok core =>
      let opts := Cortex.heapApiVerifyOptions
        { Core.VerifyOptions.quiet with vcgen := .symexec .default }
      let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
      for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

/-- The outcome of each obligation of the Core program of a Laurel program on the route over the
heap API selected in `Cortex.toCoreProgram` (`route := .heapApi`), verified as by
`verifyHeapApiCore`. -/
meta def verifyRouteHeapApiCore (block : SourcedProgram) : IO Unit := do
  let laurelProgram ← translateLaurel block.program
  match Cortex.toCortex {} laurelProgram with
  | (none, _) => IO.println "no Cortex program"
  | (some m, _) =>
    match Cortex.toCoreProgram m (route := .heapApi) with
    | .error e => IO.println s!"lowering failed: {e}"
    | .ok core =>
      let opts := Cortex.heapApiVerifyOptions
        { Core.VerifyOptions.quiet with vcgen := .symexec .default }
      let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
      for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

/--
info: program Core;

datatype LaurelResolutionErrorPlaceholder {
  MkLaurelResolutionErrorPlaceholder()
};
datatype Float64IsNotSupportedYet {
  MkFloat64IsNotSupportedYet()
};
datatype LaurelUnit {
  MkLaurelUnit()
};
datatype $MapEntry (V : Type) {
  $MapAbsent(),
  $MapPresent(value : V)
};
datatype NullableRef (T : Type) {
  Null(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function $Ref.composite$null () : Ref;
function $Ref.composite (r : Ref) : Ref {
  if r == |Ref.null| then $Ref.composite$null else r
}
function $Ref.value (r : Ref) : Ref requires !(r == |Ref.null|);
   {
  $Ref.composite(r)
}
function Node$Tag () : Tag;
function Node.value () : Field int;
function $Heap.closed (h : Heap) : bool {
  true
}
axiom [$Ref.composite$null_axiom_0]: !($Ref.composite$null == |Ref.null|);
procedure callAndHeap (inout $heap : Heap)
spec {
  free ensures [|Heap.grows|]: |Heap.grows|(old $heap, $heap);
  free ensures [Heap.closed]: $Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var $c0 : Ref;
    var $c1 : int;
    goto $start;
  }
  $start: {
    call Heap.new(inout $heap, Node$Tag, out $c0);
    $heap := |Heap.write|($heap, $c0, Node.value, 3);
    $c1 := |Heap.read|($heap, $c0, Node.value);
    check [assert_2]: $c1 == 3;
    goto $return;
  }
  $return: {
    return;
  }
};

type check: ok
-/
#guard_msgs in
#eval printHeapApiCore <|
#strata
program Laurel;
composite Node { var value: int }
procedure callAndHeap()
  opaque
  modifies *
{
    var a: Node := new Node;
    a#value := 3;
    check a#value == 3
};
#end

-- Two classes: the tags are distinct, and dispatch tests `Ref.tag`.
/--
info: program Core;

datatype LaurelResolutionErrorPlaceholder {
  MkLaurelResolutionErrorPlaceholder()
};
datatype Float64IsNotSupportedYet {
  MkFloat64IsNotSupportedYet()
};
datatype LaurelUnit {
  MkLaurelUnit()
};
datatype $MapEntry (V : Type) {
  $MapAbsent(),
  $MapPresent(value : V)
};
datatype NullableRef (T : Type) {
  Null(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function $Ref.composite$null () : Ref;
function $Ref.composite (r : Ref) : Ref {
  if r == |Ref.null| then $Ref.composite$null else r
}
function $Ref.value (r : Ref) : Ref requires !(r == |Ref.null|);
   {
  $Ref.composite(r)
}
function A$Tag () : Tag;
function B$Tag () : Tag;
function A.v () : Field int;
function $Heap.closed (h : Heap) : bool {
  true
}
axiom [$Ref.composite$null_axiom_0]: !($Ref.composite$null == |Ref.null|);
axiom [Ref.tag_axiom_0]: !(A$Tag == B$Tag);
procedure A$get (self : Ref, $heap : Heap, out r : int)
spec {
  free requires [requires_0]: |Heap.allocated|($heap, self);
  free ensures [|Heap.grows|]: |Heap.grows|($heap, $heap);
  free ensures [Heap.closed]: $Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_A_0]: !(self == |Ref.null|) && (|Ref.tag|(self) == A$Tag || |Ref.tag|(self) == B$Tag) && |Heap.allocated|($heap, self);
    goto $heap$entry;
  }
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    r := 1;
    goto $return;
  }
  $return: {
    return;
  }
};
procedure B$get (self : Ref, $heap : Heap, out r : int)
spec {
  free requires [requires_0]: |Heap.allocated|($heap, self);
  free ensures [|Heap.grows|]: |Heap.grows|($heap, $heap);
  free ensures [Heap.closed]: $Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_B_0]: !(self == |Ref.null|) && |Ref.tag|(self) == B$Tag && |Heap.allocated|($heap, self);
    goto $heap$entry;
  }
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    r := 2;
    goto $return;
  }
  $return: {
    return;
  }
};
procedure dispatch (a : Ref, out r : int, inout $heap : Heap)
spec {
  free requires [requires_0]: |Heap.allocated|($heap, a);
  free ensures [|Heap.grows|]: |Heap.grows|(old $heap, $heap);
  free ensures [Heap.closed]: $Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_A_0]: !(a == |Ref.null|) && (|Ref.tag|(a) == A$Tag || |Ref.tag|(a) == B$Tag) && |Heap.allocated|($heap, a);
    goto $heap$entry;
  }
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $dispatchEntry;
  }
  $dispatchEntry: {
    var $dispatchTest : bool;
    goto $entry;
  }
  $entry: {
    var b : Ref;
    goto $start;
  }
  $dispatch_default$vd1: {
    call A$get(a, $heap, out r);
    goto $dispatch_join$vd0;
  }
  $dispatch$vd2: {
    call B$get(a, $heap, out r);
    goto $dispatch_join$vd0;
  }
  $dispatch_test$vd3: {
    $dispatchTest := !(a == |Ref.null|) && |Ref.tag|(a) == B$Tag;
    branch ($dispatchTest) goto $dispatch$vd2 else goto $dispatch_default$vd1;
  }
  $start: {
    call Heap.new(inout $heap, B$Tag, out b);
    $heap := |Heap.write|($heap, b, A.v, 5);
    goto $dispatch_test$vd3;
  }
  $dispatch_join$vd0: {
    goto $return;
  }
  $return: {
    return;
  }
};

type check: ok
-/
#guard_msgs in
#eval printHeapApiCore <|
#strata
program Laurel;
composite A {
  var v: int
  procedure get(self: A) returns (r: int) opaque { r := 1 };
}
composite B extends A {
  procedure get(self: B) returns (r: int) opaque { r := 2 };
}
procedure dispatch(a: A) returns (r: int)
  opaque
  modifies *
{
    var b: B := new B;
    b#v := 5;
    r := a#get()
};
#end

-- A class named like the heap API's `Tag` is renamed `Tag_1` by the translation from Laurel
-- (`renameApiTypes`).
/--
info: program Core;

datatype LaurelResolutionErrorPlaceholder {
  MkLaurelResolutionErrorPlaceholder()
};
datatype Float64IsNotSupportedYet {
  MkFloat64IsNotSupportedYet()
};
datatype LaurelUnit {
  MkLaurelUnit()
};
datatype $MapEntry (V : Type) {
  $MapAbsent(),
  $MapPresent(value : V)
};
datatype NullableRef (T : Type) {
  Null(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function $Ref.composite$null () : Ref;
function $Ref.composite (r : Ref) : Ref {
  if r == |Ref.null| then $Ref.composite$null else r
}
function $Ref.value (r : Ref) : Ref requires !(r == |Ref.null|);
   {
  $Ref.composite(r)
}
function Tag_1$Tag () : Tag;
function TaggedBox$Tag () : Tag;
function $Heap.closed (h : Heap) : bool {
  true
}
axiom [$Ref.composite$null_axiom_0]: !($Ref.composite$null == |Ref.null|);
axiom [Ref.tag_axiom_0]: !(Tag_1$Tag == TaggedBox$Tag);
procedure isTagged (a : Ref, $heap : Heap, out r : bool)
spec {
  free requires [requires_0]: |Heap.allocated|($heap, a);
  free ensures [|Heap.grows|]: |Heap.grows|($heap, $heap);
  free ensures [Heap.closed]: $Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_Tag_1_0]: !(a == |Ref.null|) && (|Ref.tag|(a) == Tag_1$Tag || |Ref.tag|(a) == TaggedBox$Tag) && |Heap.allocated|($heap, a);
    goto $heap$entry;
  }
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    r := !(a == |Ref.null|) && |Ref.tag|(a) == TaggedBox$Tag;
    goto $return;
  }
  $return: {
    return;
  }
};

type check: ok
-/
#guard_msgs in
#eval printHeapApiCore <|
#strata
program Laurel;
composite Tag {}
composite TaggedBox extends Tag {}
procedure isTagged(a: Tag) returns (r: bool)
  opaque
{
    r := a is TaggedBox
};
#end

-- A write of a field of a constrained type checks the constraint on the value written: the
-- lowered write asserts the constraint of the field's declared type `nat` on the value, then
-- passes the value to `Heap.write`.
/--
info: program Core;

datatype LaurelResolutionErrorPlaceholder {
  MkLaurelResolutionErrorPlaceholder()
};
datatype Float64IsNotSupportedYet {
  MkFloat64IsNotSupportedYet()
};
datatype LaurelUnit {
  MkLaurelUnit()
};
datatype $MapEntry (V : Type) {
  $MapAbsent(),
  $MapPresent(value : V)
};
datatype NullableRef (T : Type) {
  Null(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function $Ref.composite$null () : Ref;
function $Ref.composite (r : Ref) : Ref {
  if r == |Ref.null| then $Ref.composite$null else r
}
function $Ref.value (r : Ref) : Ref requires !(r == |Ref.null|);
   {
  $Ref.composite(r)
}
function Cell$Tag () : Tag;
function Cell.v () : Field int;
function $Heap.closed (h : Heap) : bool {
  true
}
axiom [$Ref.composite$null_axiom_0]: !($Ref.composite$null == |Ref.null|);
procedure setNeg (c : Ref, inout $heap : Heap)
spec {
  free requires [requires_0]: |Heap.allocated|($heap, c);
  free ensures [|Heap.grows|]: |Heap.grows|(old $heap, $heap);
  free ensures [Heap.closed]: $Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_Cell_0]: !(c == |Ref.null|) && |Ref.tag|(c) == Cell$Tag && |Heap.allocated|($heap, c);
    goto $heap$entry;
  }
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    check [constraint_nat_1]: int.ge(int.sub(0, 1), 0);
    $heap := |Heap.write|($heap, c, Cell.v, int.sub(0, 1));
    goto $return;
  }
  $return: {
    return;
  }
};

type check: ok
-/
#guard_msgs in
#eval printHeapApiCore <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
composite Cell { var v: nat }
procedure setNeg(c: Cell)
  opaque
  modifies *
{
    c#v := 0 - 1
};
#end

-- A read of a field is a cast to the field's declared type: it assumes the constraint of a
-- constrained type (`nat`) and of a class type (`Node`), and for a field of a class type also
-- that the value read is allocated.
/--
info: program Core;

datatype LaurelResolutionErrorPlaceholder {
  MkLaurelResolutionErrorPlaceholder()
};
datatype Float64IsNotSupportedYet {
  MkFloat64IsNotSupportedYet()
};
datatype LaurelUnit {
  MkLaurelUnit()
};
datatype $MapEntry (V : Type) {
  $MapAbsent(),
  $MapPresent(value : V)
};
datatype NullableRef (T : Type) {
  Null(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function $Ref.composite$null () : Ref;
function $Ref.composite (r : Ref) : Ref {
  if r == |Ref.null| then $Ref.composite$null else r
}
function $Ref.value (r : Ref) : Ref requires !(r == |Ref.null|);
   {
  $Ref.composite(r)
}
function Node$Tag () : Tag;
function Cell$Tag () : Tag;
function Cell.v () : Field int;
function Cell.n () : Field Ref;
function $Heap.closed (h : Heap) : bool {
  forall o : Ref :: |Heap.allocated|(h, o) ==> |Heap.allocated|(h, |Heap.read|(h, o, Cell.n))
}
axiom [$Ref.composite$null_axiom_0]: !($Ref.composite$null == |Ref.null|);
axiom [Ref.tag_axiom_0]: !(Node$Tag == Cell$Tag);
procedure readBoth (c : Ref, $heap : Heap, out y : int)
spec {
  free requires [requires_0]: |Heap.allocated|($heap, c);
  free ensures [|Heap.grows|]: |Heap.grows|($heap, $heap);
  free ensures [Heap.closed]: $Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_Cell_0]: !(c == |Ref.null|) && |Ref.tag|(c) == Cell$Tag && |Heap.allocated|($heap, c);
    goto $heap$entry;
  }
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var $c0 : int;
    var m : Ref;
    goto $start;
  }
  $start: {
    $c0 := |Heap.read|($heap, c, Cell.v);
    assume [constraint_nat_1]: int.ge($c0, 0);
    y := $c0;
    m := |Heap.read|($heap, c, Cell.n);
    assume [constraint_Node_2]: !(m == |Ref.null|) && |Ref.tag|(m) == Node$Tag && |Heap.allocated|($heap, m);
    goto $return;
  }
  $return: {
    check [constraint_nat_3]: int.ge(y, 0);
    return;
  }
};

type check: ok
-/
#guard_msgs in
#eval printHeapApiCore <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
composite Node {}
composite Cell { var v: nat var n: Node }
procedure readBoth(c: Cell) returns (y: nat)
  opaque
{
    y := c#v;
    var m: Node := c#n
};
#end

-- `Heap.new` writes no global: a call passes it no global, so an allocation keeps `g` and a
-- global named `h`, like `Heap.new`'s parameter, does not clash with it. `fresh` is not an
-- entry procedure, so its reference input `c` is not assumed allocated at entry.
/--
info: program Core;

datatype LaurelResolutionErrorPlaceholder {
  MkLaurelResolutionErrorPlaceholder()
};
datatype Float64IsNotSupportedYet {
  MkFloat64IsNotSupportedYet()
};
datatype LaurelUnit {
  MkLaurelUnit()
};
datatype $MapEntry (V : Type) {
  $MapAbsent(),
  $MapPresent(value : V)
};
datatype NullableRef (T : Type) {
  Null(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function $Ref.composite$null () : Ref;
function $Ref.composite (r : Ref) : Ref {
  if r == |Ref.null| then $Ref.composite$null else r
}
function $Ref.value (r : Ref) : Ref requires !(r == |Ref.null|);
   {
  $Ref.composite(r)
}
function Node$Tag () : Tag;
function Node.k () : Field int;
function $Heap.closed (h : Heap) : bool {
  true
}
axiom [$Ref.composite$null_axiom_0]: !($Ref.composite$null == |Ref.null|);
procedure fresh (c : Ref, inout g : int, inout $heap : Heap)
spec {
  free requires [requires_0]: |Heap.allocated|($heap, c);
  free ensures [|Heap.grows|]: |Heap.grows|(old $heap, $heap);
  free ensures [Heap.closed]: $Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_Node_0]: !(c == |Ref.null|) && |Ref.tag|(c) == Node$Tag && |Heap.allocated|($heap, c);
    goto $heap$entry;
  }
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var $c0 : Ref;
    goto $start;
  }
  $start: {
    g := 1;
    call Heap.new(inout $heap, Node$Tag, out $c0);
    check [assert_1]: g == 1;
    check [assert_2]: !($c0 == c);
    goto $return;
  }
  $return: {
    return;
  }
};

type check: ok
-/
#guard_msgs in
#eval printHeapApiCore <|
#strata
program Laurel;
var g: int := 0
var h: int := 0
composite Node { var k: int }
procedure fresh(c: Node)
  opaque
  modifies *
{
    g := 1;
    var a: Node := new Node;
    check g == 1;
    check !(a == c)
};
#end

-- The Core program of `fresh` verifies: the allocation keeps `g`, the new object is not `c`, and
-- the check that the local `a`, declared without a value, is set before it is read passes.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
assert_1: ✅ pass
assert_2: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApiCore <|
#strata
program Laurel;
var g: int := 0
var h: int := 0
composite Node { var k: int }
procedure fresh(c: Node)
  opaque
  modifies *
{
    g := 1;
    var a: Node := new Node;
    check g == 1;
    check !(a == c)
};
#end

-- `Cortex.toCoreProgram` with `route := .heapApi` emits a client of Core's heap API, as
-- `toCoreProgramHeapApi`: a program that allocates verifies with `heapApiVerifyOptions`.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
assert_1: ✅ pass
assert_2: ✅ pass
-/
#guard_msgs in
#eval verifyRouteHeapApiCore <|
#strata
program Laurel;
var g: int := 0
var h: int := 0
composite Node { var k: int }
procedure fresh(c: Node)
  opaque
  modifies *
{
    g := 1;
    var a: Node := new Node;
    check g == 1;
    check !(a == c)
};
#end

-- A goal with a counterexample fails on the route with its options: one that does not mention
-- the heap, one over a field of type `int` written before, and one over a field of a reference
-- type, which the axiom of `Heap.closed` at the field is about. The check that the local which
-- holds `c#n`, declared without a value, is set before it is read passes.
/--
info: assert_0: ❌ fail
assert_2: ❌ fail
assert_4: ❌ fail
-/
#guard_msgs in
#eval verifyHeapApiCore <|
#strata
program Laurel;
composite Node { var k: int var n: Node }
procedure lie(c: Node)
  opaque
  modifies *
{
    var x: int := 1;
    check x == 2;
    c#k := 1;
    check c#k == 2;
    check c#n == c
};
#end

-- A datatype named like the heap API's `Locs` is renamed by the translation from Laurel, its
-- selectors with it (`renameApiTypes`).
/--
info: type check: ok
-/
#guard_msgs in
#eval checkHeapApiCore <|
#strata
program Laurel;
datatype Locs { MkL(n: int) }
procedure useLocs()
  opaque
{
    var x: Locs := MkL(3);
    check Locs..n(x) == 3
};
#end

-- A generic datatype named like the heap API's `Field` is renamed by the translation from
-- Laurel (`renameApiTypes`).
/--
info: type check: ok
-/
#guard_msgs in
#eval checkHeapApiCore <|
#strata
program Laurel;
datatype Field<T> { MkField(v: T) }
procedure useField()
  opaque
{
    var x: Field<int> := MkField(3);
    check Field..v(x) == 3
};
#end

-- The renamings of the programs above with a class `Tag`, a datatype `Locs` and a generic
-- datatype `Field`, and the checks of `apiRenamingOk`: the renamed program declares and uses no
-- name of the heap API (`ExposeRef.refuseApiNames`), and the new names are pairwise distinct and
-- no name of the program.
/--
info: ([(Tag, Tag_1)], true)
-/
#guard_msgs in
#eval Cortex.TestCortex.printLaurelRenamings <|
#strata
program Laurel;
composite Tag {}
composite TaggedBox extends Tag {}
procedure isTagged(a: Tag) returns (r: bool)
  opaque
{
    r := a is TaggedBox
};
#end

/--
info: ([(Locs, Locs_1)], true)
-/
#guard_msgs in
#eval Cortex.TestCortex.printLaurelRenamings <|
#strata
program Laurel;
datatype Locs { MkL(n: int) }
procedure useLocs()
  opaque
{
    var x: Locs := MkL(3);
    check Locs..n(x) == 3
};
#end

/--
info: ([(Field, Field_1)], true)
-/
#guard_msgs in
#eval Cortex.TestCortex.printLaurelRenamings <|
#strata
program Laurel;
datatype Field<T> { MkField(v: T) }
procedure useField()
  opaque
{
    var x: Field<int> := MkField(3);
    check Field..v(x) == 3
};
#end

-- A call of a throwing callee assigns its targets only on a normal return: in the handler `y`
-- and `w` keep their values, so both assertions hold.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
assert_11: ✅ pass
assert_22: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApiCore <|
#strata
program Laurel;
composite E { var code: int }
procedure P(x: int) returns (x: int)
  throws (e: E)
  opaque
{
    x := 1;
    var ex: E := new E;
    throw ex
};
procedure main()
  opaque
  modifies *
{
    var y: int := 0;
    try { y := P(y) } catch err { check y == 0 };
    var w: int := 0;
    var z: int := 5;
    try { z := P(w) } catch err { check w == 0 && z == 5 }
};
#end

-- An array on the route: its allocation is a call of `Heap.new` with the tag of its array type
-- and the assumption of its length (`Array$length`), and the elements of an element type are
-- one field of maps from indices (`Array$elems$…`).
/--
info: program Core;

datatype LaurelResolutionErrorPlaceholder {
  MkLaurelResolutionErrorPlaceholder()
};
datatype Float64IsNotSupportedYet {
  MkFloat64IsNotSupportedYet()
};
datatype LaurelUnit {
  MkLaurelUnit()
};
datatype $MapEntry (V : Type) {
  $MapAbsent(),
  $MapPresent(value : V)
};
datatype NullableRef (T : Type) {
  Null(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function $Ref.composite$null () : Ref;
function $Ref.composite (r : Ref) : Ref {
  if r == |Ref.null| then $Ref.composite$null else r
}
function $Ref.value (r : Ref) : Ref requires !(r == |Ref.null|);
   {
  $Ref.composite(r)
}
function |Array$Tag$c\\i\\n\\t.)| () : Tag;
function Array$length (o : Ref) : int;
function |Array$elems$c\\i\\n\\t.)| () : Field (Map int int);
function $Heap.closed (h : Heap) : bool {
  true
}
axiom [$Ref.composite$null_axiom_0]: !($Ref.composite$null == |Ref.null|);
procedure arr (inout $heap : Heap)
spec {
  free ensures [|Heap.grows|]: |Heap.grows|(old $heap, $heap);
  free ensures [Heap.closed]: $Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    var $heap$len : int;
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var $c0 : Ref;
    var $c1 : int;
    var $c3 : int;
    goto $start;
  }
  $start: {
    $heap$len := 3;
    check [|negative-array-length|]: int.le(0, $heap$len);
    call Heap.new(inout $heap, |Array$Tag$c\\i\\n\\t.)|, out $c0);
    assume [length]: Array$length($c0) == $heap$len;
    assume [Heap.closed]: $Heap.closed($heap);
    assume [|Heap.elem_c\\i\\n\\t.)|]: true;
    check [|index-out-of-range|]: int.le(0, 1) && int.lt(1, Array$length($c0));
    $heap := |Heap.write|($heap, $c0, |Array$elems$c\\i\\n\\t.)|, (|Heap.read|($heap, $c0, |Array$elems$c\\i\\n\\t.)|))[1 := 7]);
    assume [|Heap.elem_c\\i\\n\\t.)|]: true;
    check [|index-out-of-range|]: int.le(0, 1) && int.lt(1, Array$length($c0));
    $c1 := (|Heap.read|($heap, $c0, |Array$elems$c\\i\\n\\t.)|))[1];
    check [assert_2]: $c1 == 7;
    $c3 := Array$length($c0);
    check [assert_4]: $c3 == 3;
    goto $return;
  }
  $return: {
    return;
  }
};

type check: ok
-/
#guard_msgs in
#eval printHeapApiCore <|
#strata
program Laurel;
procedure arr()
  opaque
  modifies *
{
    var a: Array<int> := new Array<int>(3);
    a[1] := 7;
    check a[1] == 7;
    check a#length() == 3
};
#end

-- The Core program of `arrv` verifies the index checks, the element written and the length.
-- The element not written is unknown, as a new array's elements are arbitrary.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
negative-array-length: ✅ pass
index-out-of-range: ✅ pass
index-out-of-range: ✅ pass
assert_2: ✅ pass
assert_4: ✅ pass
index-out-of-range: ✅ pass
assert_6: ❓ unknown
-/
#guard_msgs in
#eval verifyHeapApiCore <|
#strata
program Laurel;
procedure arrv()
  opaque
  modifies *
{
    var a: Array<int> := new Array<int>(3);
    a[1] := 7;
    check a[1] == 7;
    check a#length() == 3;
    check a[0] == 0
};
#end

-- Arrays of two classes erase to one element type, `Ref`: the program declares one field constant
-- `Array$elems$…` for it, so it type checks and its assertion holds.
/--
info: type check: ok
-/
#guard_msgs in
#eval checkHeapApiCore <|
#strata
program Laurel;
composite A { var x: int }
composite B { var y: int }
procedure p()
  opaque
  modifies *
{
  var a: Array<A> := new Array<A>(1);
  var b: Array<B> := new Array<B>(1);
  check a#length() == 1
};
#end

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
negative-array-length: ✅ pass
negative-array-length: ✅ pass
assert_3: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApiCore <|
#strata
program Laurel;
composite A { var x: int }
composite B { var y: int }
procedure p()
  opaque
  modifies *
{
  var a: Array<A> := new Array<A>(1);
  var b: Array<B> := new Array<B>(1);
  check a#length() == 1
};
#end

-- The exception that `fetchRecord` throws is a value of `$Composite`: the postcondition
-- `composite_$exc` states only that it is not `Ref.null`, not that it has the tag of
-- `NotFoundException`, as the relation gives it no tag of the program. So the catch clause may not
-- catch it, and the check that no exception escapes fails.
/--
info: uncaught_exception: ❌ fail
-/
#guard_msgs in
#eval verifyHeapApiCore <|
#strata
program Laurel;
composite NotFoundException {}
procedure fetchRecord(id: int) returns (result: int) throws (e: NotFoundException);
procedure loadUser(id: int)
  returns (result: int)
  opaque
{
  try {
    result := fetchRecord(id)
  } catch caught when caught is NotFoundException {
    result := 0
  }
};
#end

-- The axiomatic prelude declares Core's heap API without bodies, `Heap.new` with the six
-- postconditions of `HeapExplicit.heapNewEnsures`, and the two axioms.
#guard (Cortex.heapApiAxiomaticPrelude.filterMap fun d => match d with
  | .proc p _ => some p.spec.postconditions.length
  | _ => none) == [6]
#guard (Cortex.heapApiAxiomaticPrelude.filterMap fun d => match d with
  | .ax a _ => some a.name
  | _ => none) == ["Heap.nullNotAllocated", "Heap.growsKeepsAllocated"]

-- A quantifier over a class type ranges over the allocated objects of the class:
-- its body is guarded with `Heap.allocated`. Core's heap API admits it, as it admits any
-- quantifier over `Ref`.
/--
info: type check: ok
-/
#guard_msgs in
#eval checkHeapApiCore <|
#strata
program Laurel;
composite Node { var value: int }
procedure q(x: Node)
  opaque
  modifies *
{
  var b: bool := forall(y: Node) => true;
  check b
};
#end

-- A quantifier over a class inside a constraint is guarded like any other: by allocation and
-- the class's tag in the heap at the check. So no unguarded quantifier over `Ref` reaches
-- Core's heap API through a constraint: with an `Other` allocated, the constraint of
-- `OnlyNode` does not make `false` provable.
/--
info: type check: ok
-/
#guard_msgs in
#eval checkHeapApiCore <|
#strata
program Laurel;
composite Node { var value: int }
composite Other { var value: int }
constrained OnlyNode = x: Node where forall(y: Node) => y == x witness new Node
procedure q(a: OnlyNode, b: Other)
  opaque
  modifies *
{
  check false
};
#end

/--
info: assert_0: ❓ unknown
-/
#guard_msgs in
#eval verifyHeapApiCore <|
#strata
program Laurel;
composite Node { var value: int }
composite Other { var value: int }
constrained OnlyNode = x: Node where forall(y: Node) => y == x witness new Node
procedure q(a: OnlyNode, b: Other)
  opaque
  modifies *
{
  check false
};
#end
