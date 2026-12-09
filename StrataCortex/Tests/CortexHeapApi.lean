/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

/-!
# Cortex to Core over the heap API

The route `Cortex.heapApiLoweringPasses` makes the heap explicit over the heap API
(`HeapExplicit`) and keeps the API abstract: the Core program declares `Ref`, `Tag`, `Null`,
`Ref.tag`, `Heap` and its operations, and `Heap.new`, unencoded.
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
      IO.println (toString (Std.format core))
      match Core.typeCheck .quiet core with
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
      match Core.typeCheck .quiet core with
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

/--
info: program Core;

type Ref;
type Tag;
type Heap;
type Field (T : Type);
type FieldId;
type Locs;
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
  Null$user(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function Null () : Ref;
function $Ref.composite (r : Ref) : Ref;
function $Ref.value (r : Ref) : Ref requires !(r == Null);
   {
  $Ref.composite(r)
}
function Node$Tag () : Tag;
function |Ref.tag| (o : Ref) : Tag;
function |Field.id|<T> (f : Field T) : FieldId;
function |Heap.read|<T> (h : Heap, o : Ref, f : Field T) : T;
function |Heap.write|<T> (h : Heap, o : Ref, f : Field T, v : T) : Heap;
function |Heap.allocated| (h : Heap, o : Ref) : bool;
function Heap.closed (h : Heap) : bool;
function |Heap.grows| (h0 : Heap, h1 : Heap) : bool;
function |Heap.onlyModifies| (h0 : Heap, h1 : Heap, L : Locs) : bool;
function |Locs.mem| (L : Locs, o : Ref, k : FieldId) : bool;
function |Locs.none| () : Locs;
function |Locs.at| (p : Ref, k : FieldId) : Locs;
function |Locs.object| (p : Ref) : Locs;
function Node.value () : Field int;
axiom [$Ref.composite_axiom_0]: forall r : Ref :: !(r == Null) ==> $Ref.composite(r) == r;
axiom [$Ref.composite_axiom_1]: forall r : Ref :: !($Ref.composite(r) == Null);
axiom [Heap.allocated_axiom_0]: forall h : Heap ::  { |Heap.allocated|(h, Null) }
  !(|Heap.allocated|(h, Null));
axiom [Heap.grows_axiom_0]: forall h0 : Heap :: forall h1 : Heap :: forall o : Ref :: |Heap.grows|(h0, h1) ==> |Heap.allocated|(h0, o) ==> |Heap.allocated|(h1, o);
procedure callAndHeap (inout $heap : Heap)
spec {
  free ensures [|Heap.grows|]: |Heap.grows|(old $heap, $heap);
  free ensures [Heap.closed]: Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    var $heap$new : Heap;
    var $heap$obj : Ref;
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
    $heap$new := $heap;
    call Heap.new(inout $heap$new, Node$Tag, out $c0);
    $heap := $heap$new;
    $heap$obj := $c0;
    $heap := |Heap.write|($heap, $heap$obj, Node.value, 3);
    $heap$obj := $c0;
    $c1 := |Heap.read|($heap, $heap$obj, Node.value);
    assert [assert_2]: $c1 == 3;
    goto $return;
  }
  $return: {
    return;
  }
};
procedure Heap.new (inout h : Heap, t : Tag, out r : Ref)
spec {
  free ensures [Heap.new_fresh]: !(|Heap.allocated|(old h, r));
  free ensures [Heap.new_allocated]: |Heap.allocated|(h, r);
  free ensures [Heap.new_tag]: |Ref.tag|(r) == t;
  free ensures [Heap.new_exactly]: forall o : Ref :: |Heap.allocated|(h, o) ==> |Heap.allocated|(old h, o) || o == r;
  free ensures [Heap.new_grows]: |Heap.grows|(old h, h);
  free ensures [Heap.new_noField]: |Heap.onlyModifies|(old h, h, |Locs.none|);
  } ;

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
    assert a#value == 3
};
#end

-- Two classes: the tags are distinct, and dispatch tests `Ref.tag`.
/--
info: program Core;

type Ref;
type Tag;
type Heap;
type Field (T : Type);
type FieldId;
type Locs;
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
  Null$user(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function Null () : Ref;
function $Ref.composite (r : Ref) : Ref;
function $Ref.value (r : Ref) : Ref requires !(r == Null);
   {
  $Ref.composite(r)
}
function A$Tag () : Tag;
function B$Tag () : Tag;
function |Ref.tag| (o : Ref) : Tag;
function |Field.id|<T> (f : Field T) : FieldId;
function |Heap.read|<T> (h : Heap, o : Ref, f : Field T) : T;
function |Heap.write|<T> (h : Heap, o : Ref, f : Field T, v : T) : Heap;
function |Heap.allocated| (h : Heap, o : Ref) : bool;
function Heap.closed (h : Heap) : bool;
function |Heap.grows| (h0 : Heap, h1 : Heap) : bool;
function |Heap.onlyModifies| (h0 : Heap, h1 : Heap, L : Locs) : bool;
function |Locs.mem| (L : Locs, o : Ref, k : FieldId) : bool;
function |Locs.none| () : Locs;
function |Locs.at| (p : Ref, k : FieldId) : Locs;
function |Locs.object| (p : Ref) : Locs;
function A.v () : Field int;
axiom [$Ref.composite_axiom_0]: forall r : Ref :: !(r == Null) ==> $Ref.composite(r) == r;
axiom [$Ref.composite_axiom_1]: forall r : Ref :: !($Ref.composite(r) == Null);
axiom [Ref.tag_axiom_0]: !(A$Tag == B$Tag);
axiom [Heap.allocated_axiom_0]: forall h : Heap ::  { |Heap.allocated|(h, Null) }
  !(|Heap.allocated|(h, Null));
axiom [Heap.grows_axiom_0]: forall h0 : Heap :: forall h1 : Heap :: forall o : Ref :: |Heap.grows|(h0, h1) ==> |Heap.allocated|(h0, o) ==> |Heap.allocated|(h1, o);
procedure dispatch (a : Ref, out r : int, inout $heap : Heap)
spec {
  free requires [requires_0]: a == Null || |Heap.allocated|($heap, a);
  free ensures [|Heap.grows|]: |Heap.grows|(old $heap, $heap);
  free ensures [Heap.closed]: Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_A_0]: !(a == Null) && (|Ref.tag|(a) == A$Tag || |Ref.tag|(a) == B$Tag) && |Heap.allocated|($heap, a);
    goto $heap$entry;
  }
  $heap$entry: {
    var $heap$new : Heap;
    var $heap$obj : Ref;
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
    $dispatchTest := !(a == Null) && |Ref.tag|(a) == B$Tag;
    branch ($dispatchTest) goto $dispatch$vd2 else goto $dispatch_default$vd1;
  }
  $start: {
    $heap$new := $heap;
    call Heap.new(inout $heap$new, B$Tag, out b);
    $heap := $heap$new;
    $heap$obj := b;
    $heap := |Heap.write|($heap, $heap$obj, A.v, 5);
    goto $dispatch_test$vd3;
  }
  $dispatch_join$vd0: {
    goto $return;
  }
  $return: {
    return;
  }
};
procedure A$get (self : Ref, $heap : Heap, out r : int)
spec {
  free requires [requires_0]: self == Null || |Heap.allocated|($heap, self);
  free ensures [|Heap.grows|]: |Heap.grows|($heap, $heap);
  free ensures [Heap.closed]: Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_A_0]: !(self == Null) && (|Ref.tag|(self) == A$Tag || |Ref.tag|(self) == B$Tag) && |Heap.allocated|($heap, self);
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
  free requires [requires_0]: self == Null || |Heap.allocated|($heap, self);
  free ensures [|Heap.grows|]: |Heap.grows|($heap, $heap);
  free ensures [Heap.closed]: Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_B_0]: !(self == Null) && |Ref.tag|(self) == B$Tag && |Heap.allocated|($heap, self);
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
procedure Heap.new (inout h : Heap, t : Tag, out r : Ref)
spec {
  free ensures [Heap.new_fresh]: !(|Heap.allocated|(old h, r));
  free ensures [Heap.new_allocated]: |Heap.allocated|(h, r);
  free ensures [Heap.new_tag]: |Ref.tag|(r) == t;
  free ensures [Heap.new_exactly]: forall o : Ref :: |Heap.allocated|(h, o) ==> |Heap.allocated|(old h, o) || o == r;
  free ensures [Heap.new_grows]: |Heap.grows|(old h, h);
  free ensures [Heap.new_noField]: |Heap.onlyModifies|(old h, h, |Locs.none|);
  } ;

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

-- A class named like the heap API's `Tag` is renamed (`Tag$user`), and a type test is false of
-- `Null`: it tests `!(o == Null)` and the tag.
/--
info: program Core;

type Ref;
type Tag;
type Heap;
type Field (T : Type);
type FieldId;
type Locs;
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
  Null$user(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function Null () : Ref;
function $Ref.composite (r : Ref) : Ref;
function $Ref.value (r : Ref) : Ref requires !(r == Null);
   {
  $Ref.composite(r)
}
function Tag$user$Tag () : Tag;
function TaggedBox$Tag () : Tag;
function |Ref.tag| (o : Ref) : Tag;
function |Field.id|<T> (f : Field T) : FieldId;
function |Heap.read|<T> (h : Heap, o : Ref, f : Field T) : T;
function |Heap.write|<T> (h : Heap, o : Ref, f : Field T, v : T) : Heap;
function |Heap.allocated| (h : Heap, o : Ref) : bool;
function Heap.closed (h : Heap) : bool;
function |Heap.grows| (h0 : Heap, h1 : Heap) : bool;
function |Heap.onlyModifies| (h0 : Heap, h1 : Heap, L : Locs) : bool;
function |Locs.mem| (L : Locs, o : Ref, k : FieldId) : bool;
function |Locs.none| () : Locs;
function |Locs.at| (p : Ref, k : FieldId) : Locs;
function |Locs.object| (p : Ref) : Locs;
axiom [$Ref.composite_axiom_0]: forall r : Ref :: !(r == Null) ==> $Ref.composite(r) == r;
axiom [$Ref.composite_axiom_1]: forall r : Ref :: !($Ref.composite(r) == Null);
axiom [Ref.tag_axiom_0]: !(Tag$user$Tag == TaggedBox$Tag);
axiom [Heap.allocated_axiom_0]: forall h : Heap ::  { |Heap.allocated|(h, Null) }
  !(|Heap.allocated|(h, Null));
axiom [Heap.grows_axiom_0]: forall h0 : Heap :: forall h1 : Heap :: forall o : Ref :: |Heap.grows|(h0, h1) ==> |Heap.allocated|(h0, o) ==> |Heap.allocated|(h1, o);
procedure isTagged (a : Ref, $heap : Heap, out r : bool)
spec {
  free requires [requires_0]: a == Null || |Heap.allocated|($heap, a);
  free ensures [|Heap.grows|]: |Heap.grows|($heap, $heap);
  free ensures [Heap.closed]: Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_Tag$user_0]: !(a == Null) && (|Ref.tag|(a) == Tag$user$Tag || |Ref.tag|(a) == TaggedBox$Tag) && |Heap.allocated|($heap, a);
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
    r := !(a == Null) && |Ref.tag|(a) == TaggedBox$Tag;
    goto $return;
  }
  $return: {
    return;
  }
};
procedure Heap.new (inout h : Heap, t : Tag, out r : Ref)
spec {
  free ensures [Heap.new_fresh]: !(|Heap.allocated|(old h, r));
  free ensures [Heap.new_allocated]: |Heap.allocated|(h, r);
  free ensures [Heap.new_tag]: |Ref.tag|(r) == t;
  free ensures [Heap.new_exactly]: forall o : Ref :: |Heap.allocated|(h, o) ==> |Heap.allocated|(old h, o) || o == r;
  free ensures [Heap.new_grows]: |Heap.grows|(old h, h);
  free ensures [Heap.new_noField]: |Heap.onlyModifies|(old h, h, |Locs.none|);
  } ;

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

type Ref;
type Tag;
type Heap;
type Field (T : Type);
type FieldId;
type Locs;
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
  Null$user(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function Null () : Ref;
function $Ref.composite (r : Ref) : Ref;
function $Ref.value (r : Ref) : Ref requires !(r == Null);
   {
  $Ref.composite(r)
}
function Cell$Tag () : Tag;
function |Ref.tag| (o : Ref) : Tag;
function |Field.id|<T> (f : Field T) : FieldId;
function |Heap.read|<T> (h : Heap, o : Ref, f : Field T) : T;
function |Heap.write|<T> (h : Heap, o : Ref, f : Field T, v : T) : Heap;
function |Heap.allocated| (h : Heap, o : Ref) : bool;
function Heap.closed (h : Heap) : bool;
function |Heap.grows| (h0 : Heap, h1 : Heap) : bool;
function |Heap.onlyModifies| (h0 : Heap, h1 : Heap, L : Locs) : bool;
function |Locs.mem| (L : Locs, o : Ref, k : FieldId) : bool;
function |Locs.none| () : Locs;
function |Locs.at| (p : Ref, k : FieldId) : Locs;
function |Locs.object| (p : Ref) : Locs;
function Cell.v () : Field int;
axiom [$Ref.composite_axiom_0]: forall r : Ref :: !(r == Null) ==> $Ref.composite(r) == r;
axiom [$Ref.composite_axiom_1]: forall r : Ref :: !($Ref.composite(r) == Null);
axiom [Heap.allocated_axiom_0]: forall h : Heap ::  { |Heap.allocated|(h, Null) }
  !(|Heap.allocated|(h, Null));
axiom [Heap.grows_axiom_0]: forall h0 : Heap :: forall h1 : Heap :: forall o : Ref :: |Heap.grows|(h0, h1) ==> |Heap.allocated|(h0, o) ==> |Heap.allocated|(h1, o);
procedure setNeg (c : Ref, inout $heap : Heap)
spec {
  free requires [requires_0]: c == Null || |Heap.allocated|($heap, c);
  free ensures [|Heap.grows|]: |Heap.grows|(old $heap, $heap);
  free ensures [Heap.closed]: Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_Cell_0]: !(c == Null) && |Ref.tag|(c) == Cell$Tag && |Heap.allocated|($heap, c);
    goto $heap$entry;
  }
  $heap$entry: {
    var $heap$obj : Ref;
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    $heap$obj := c;
    assert [constraint_nat_1]: int.ge(int.sub(0, 1), 0);
    $heap := |Heap.write|($heap, $heap$obj, Cell.v, int.sub(0, 1));
    goto $return;
  }
  $return: {
    return;
  }
};
procedure Heap.new (inout h : Heap, t : Tag, out r : Ref)
spec {
  free ensures [Heap.new_fresh]: !(|Heap.allocated|(old h, r));
  free ensures [Heap.new_allocated]: |Heap.allocated|(h, r);
  free ensures [Heap.new_tag]: |Ref.tag|(r) == t;
  free ensures [Heap.new_exactly]: forall o : Ref :: |Heap.allocated|(h, o) ==> |Heap.allocated|(old h, o) || o == r;
  free ensures [Heap.new_grows]: |Heap.grows|(old h, h);
  free ensures [Heap.new_noField]: |Heap.onlyModifies|(old h, h, |Locs.none|);
  } ;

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
-- that the value read is `Null` or allocated.
/--
info: program Core;

type Ref;
type Tag;
type Heap;
type Field (T : Type);
type FieldId;
type Locs;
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
  Null$user(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function Null () : Ref;
function $Ref.composite (r : Ref) : Ref;
function $Ref.value (r : Ref) : Ref requires !(r == Null);
   {
  $Ref.composite(r)
}
function Node$Tag () : Tag;
function Cell$Tag () : Tag;
function |Ref.tag| (o : Ref) : Tag;
function |Field.id|<T> (f : Field T) : FieldId;
function |Heap.read|<T> (h : Heap, o : Ref, f : Field T) : T;
function |Heap.write|<T> (h : Heap, o : Ref, f : Field T, v : T) : Heap;
function |Heap.allocated| (h : Heap, o : Ref) : bool;
function Heap.closed (h : Heap) : bool;
function |Heap.grows| (h0 : Heap, h1 : Heap) : bool;
function |Heap.onlyModifies| (h0 : Heap, h1 : Heap, L : Locs) : bool;
function |Locs.mem| (L : Locs, o : Ref, k : FieldId) : bool;
function |Locs.none| () : Locs;
function |Locs.at| (p : Ref, k : FieldId) : Locs;
function |Locs.object| (p : Ref) : Locs;
function Cell.v () : Field int;
function Cell.n () : Field Ref;
axiom [$Ref.composite_axiom_0]: forall r : Ref :: !(r == Null) ==> $Ref.composite(r) == r;
axiom [$Ref.composite_axiom_1]: forall r : Ref :: !($Ref.composite(r) == Null);
axiom [Ref.tag_axiom_0]: !(Node$Tag == Cell$Tag);
axiom [Heap.allocated_axiom_0]: forall h : Heap ::  { |Heap.allocated|(h, Null) }
  !(|Heap.allocated|(h, Null));
axiom [Heap.grows_axiom_0]: forall h0 : Heap :: forall h1 : Heap :: forall o : Ref :: |Heap.grows|(h0, h1) ==> |Heap.allocated|(h0, o) ==> |Heap.allocated|(h1, o);
axiom [Cell.n_axiom_0]: forall h : Heap :: forall o : Ref :: Heap.closed(h) ==> |Heap.read|(h, o, Cell.n) == Null || |Heap.allocated|(h, |Heap.read|(h, o, Cell.n));
procedure readBoth (c : Ref, $heap : Heap, out y : int)
spec {
  free requires [requires_0]: c == Null || |Heap.allocated|($heap, c);
  free ensures [|Heap.grows|]: |Heap.grows|($heap, $heap);
  free ensures [Heap.closed]: Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_Cell_0]: !(c == Null) && |Ref.tag|(c) == Cell$Tag && |Heap.allocated|($heap, c);
    goto $heap$entry;
  }
  $heap$entry: {
    var $heap$obj : Ref;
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
    $heap$obj := c;
    $c0 := |Heap.read|($heap, $heap$obj, Cell.v);
    assume [constraint_nat_1]: int.ge($c0, 0);
    y := $c0;
    $heap$obj := c;
    assume [allocated]: |Heap.read|($heap, $heap$obj, Cell.n) == Null || |Heap.allocated|($heap, |Heap.read|($heap, $heap$obj, Cell.n));
    m := |Heap.read|($heap, $heap$obj, Cell.n);
    assume [constraint_Node_2]: !(m == Null) && |Ref.tag|(m) == Node$Tag && |Heap.allocated|($heap, m);
    goto $return;
  }
  $return: {
    assert [constraint_nat_3]: int.ge(y, 0);
    return;
  }
};
procedure Heap.new (inout h : Heap, t : Tag, out r : Ref)
spec {
  free ensures [Heap.new_fresh]: !(|Heap.allocated|(old h, r));
  free ensures [Heap.new_allocated]: |Heap.allocated|(h, r);
  free ensures [Heap.new_tag]: |Ref.tag|(r) == t;
  free ensures [Heap.new_exactly]: forall o : Ref :: |Heap.allocated|(h, o) ==> |Heap.allocated|(old h, o) || o == r;
  free ensures [Heap.new_grows]: |Heap.grows|(old h, h);
  free ensures [Heap.new_noField]: |Heap.onlyModifies|(old h, h, |Locs.none|);
  } ;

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
-- entry procedure, so its reference input `c` is not assumed `Null` or allocated at entry.
/--
info: program Core;

type Ref;
type Tag;
type Heap;
type Field (T : Type);
type FieldId;
type Locs;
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
  Null$user(),
  NonNull(value : T)
};
datatype $Box {
  $NoBox()
};
function Null () : Ref;
function $Ref.composite (r : Ref) : Ref;
function $Ref.value (r : Ref) : Ref requires !(r == Null);
   {
  $Ref.composite(r)
}
function Node$Tag () : Tag;
function |Ref.tag| (o : Ref) : Tag;
function |Field.id|<T> (f : Field T) : FieldId;
function |Heap.read|<T> (h : Heap, o : Ref, f : Field T) : T;
function |Heap.write|<T> (h : Heap, o : Ref, f : Field T, v : T) : Heap;
function |Heap.allocated| (h : Heap, o : Ref) : bool;
function Heap.closed (h : Heap) : bool;
function |Heap.grows| (h0 : Heap, h1 : Heap) : bool;
function |Heap.onlyModifies| (h0 : Heap, h1 : Heap, L : Locs) : bool;
function |Locs.mem| (L : Locs, o : Ref, k : FieldId) : bool;
function |Locs.none| () : Locs;
function |Locs.at| (p : Ref, k : FieldId) : Locs;
function |Locs.object| (p : Ref) : Locs;
function Node.k () : Field int;
axiom [$Ref.composite_axiom_0]: forall r : Ref :: !(r == Null) ==> $Ref.composite(r) == r;
axiom [$Ref.composite_axiom_1]: forall r : Ref :: !($Ref.composite(r) == Null);
axiom [Heap.allocated_axiom_0]: forall h : Heap ::  { |Heap.allocated|(h, Null) }
  !(|Heap.allocated|(h, Null));
axiom [Heap.grows_axiom_0]: forall h0 : Heap :: forall h1 : Heap :: forall o : Ref :: |Heap.grows|(h0, h1) ==> |Heap.allocated|(h0, o) ==> |Heap.allocated|(h1, o);
procedure fresh (c : Ref, inout g : int, inout $heap : Heap)
spec {
  free requires [requires_0]: c == Null || |Heap.allocated|($heap, c);
  free ensures [|Heap.grows|]: |Heap.grows|(old $heap, $heap);
  free ensures [Heap.closed]: Heap.closed($heap);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_Node_0]: !(c == Null) && |Ref.tag|(c) == Node$Tag && |Heap.allocated|($heap, c);
    goto $heap$entry;
  }
  $heap$entry: {
    var $heap$new : Heap;
    var $heap$obj : Ref;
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
    $heap$new := $heap;
    call Heap.new(inout $heap$new, Node$Tag, out $c0);
    $heap := $heap$new;
    $heap$obj := $c0;
    assert [assert_1]: g == 1;
    assert [assert_2]: !($c0 == c);
    goto $return;
  }
  $return: {
    return;
  }
};
procedure Heap.new (inout h : Heap, t : Tag, out r : Ref)
spec {
  free ensures [Heap.new_fresh]: !(|Heap.allocated|(old h, r));
  free ensures [Heap.new_allocated]: |Heap.allocated|(h, r);
  free ensures [Heap.new_tag]: |Ref.tag|(r) == t;
  free ensures [Heap.new_exactly]: forall o : Ref :: |Heap.allocated|(h, o) ==> |Heap.allocated|(old h, o) || o == r;
  free ensures [Heap.new_grows]: |Heap.grows|(old h, h);
  free ensures [Heap.new_noField]: |Heap.onlyModifies|(old h, h, |Locs.none|);
  } ;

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
    assert g == 1;
    assert !(a == c)
};
#end

-- The Core program of `fresh` verifies: the allocation keeps `g`, the new object is not `c`, and
-- the check that the local `a`, declared without a value, is set before it is read passes.
/--
info: assert_1: ✅ pass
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
    assert g == 1;
    assert !(a == c)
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
    assert x == 2;
    c#k := 1;
    assert c#k == 2;
    assert c#n == c
};
#end

-- A datatype named like the heap API's `Locs` is renamed to `Locs$user`, and so are its
-- destructors, so that their uses name the renamed datatype's destructors.
/-- info: type check: ok -/
#guard_msgs in
#eval checkHeapApiCore <|
#strata
program Laurel;
datatype Locs { MkL(n: int) }
procedure useLocs()
  opaque
{
    var x: Locs := MkL(3);
    assert Locs..n(x) == 3
};
#end

-- A generic datatype named like the heap API's `Field` is renamed to `Field$user`, at its uses
-- with type arguments too.
/-- info: type check: ok -/
#guard_msgs in
#eval checkHeapApiCore <|
#strata
program Laurel;
datatype Field<T> { MkField(v: T) }
procedure useField()
  opaque
{
    var x: Field<int> := MkField(3);
    assert Field..v(x) == 3
};
#end

-- A call of a throwing callee assigns its targets only on a normal return: in the handler `y`
-- and `w` keep their values, so both assertions hold.
/--
info: assert_11: ✅ pass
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
    try { y := P(y) } catch err { assert y == 0 };
    var w: int := 0;
    var z: int := 5;
    try { z := P(w) } catch err { assert w == 0 && z == 5 }
};
#end
