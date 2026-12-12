/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

/-!
# The atomic `new` with initializers

The command `new x C(f := e, …)` allocates the object and sets the fields it lists in one step;
every other field holds an arbitrary value of its type, as a field that Laurel does not write.
The Laurel front end folds the writes that follow a `new` into its initializers
(`Cortex.FromLaurel.AtomicNew.atomicNews`), on every route.
-/

open StrataTest.Util
open StrataDDM (SourcedProgram)
open Strata

/-- The outcome of each obligation of the Core program of a Laurel program, on the route over the
heap API (`heapApi`) or on the default route. -/
meta def verifyAtomic (heapApi : Bool) (block : SourcedProgram) : IO Unit := do
  let laurelProgram ← translateLaurel block.program
  match Cortex.toCortex {} laurelProgram with
  | (none, _) => IO.println "no Cortex program"
  | (some m, _) =>
    match (if heapApi then Cortex.toCoreProgramHeapApi m else Cortex.toCoreProgram m) with
    | .error e => IO.println s!"lowering failed: {e}"
    | .ok core =>
      let opts := if heapApi then Cortex.heapApiVerifyOptions
          { Core.VerifyOptions.quiet with vcgen := .symexec .default }
        else { Core.VerifyOptions.quiet with vcgen := .symexec .default }
      let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
      for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

-- A `ref` cell of a class type, `NodeRef.contents : Node`, its writes folded into the `new`s. Its
-- assertion, a read after writes, is proved from the definitions of Core's heap API, which also
-- checks its allocator's two postconditions (`Heap.new_freshFor`, `Heap.new_mark`).
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
assert_4: ✅ pass
-/
#guard_msgs in
#eval verifyAtomic true <| #strata program Laurel;
composite Node { var v: int }
composite NodeRef { var contents: Node }
procedure refs()
  opaque
  modifies *
{
  var n: Node := new Node;
  n#v := 3;
  var c: NodeRef := new NodeRef;
  c#contents := n;
  var m: Node := c#contents;
  m#v := 4;
  assert m#v == 4
};
#end

-- A write that follows other commands: the `new` moves down to it, past the allocation of the
-- inner object. The assertion, a read after writes, is proved, as above.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
assert_4: ✅ pass
-/
#guard_msgs in
#eval verifyAtomic true <| #strata program Laurel;
composite Inner { var count: int }
composite Outer { var inner: Inner }
procedure late()
  opaque
  modifies *
{
  var o: Outer := new Outer;
  var i: Inner := new Inner;
  o#inner := i;
  i#count := 3;
  assert o#inner#count == 3
};
#end

-- A field that no write gives a value holds an arbitrary value of its type: a field of a class
-- type an object of the class, which a read assumes. The read has no obligation.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
-/
#guard_msgs in
#eval verifyAtomic true <| #strata program Laurel;
composite Node { var v: int var next: Node }
procedure dangling()
  opaque
  modifies *
{
  var x: Node := new Node;
  var t: int := x#next#v
};
#end

-- An unwritten field holds an arbitrary value: nothing is known of it.
/--
info: assert_2: ❌ fail
-/
#guard_msgs in
#eval verifyAtomic false <| #strata program Laurel;
composite Box { var v: int }
procedure unwritten()
  opaque
  modifies *
{
  var b: Box := new Box;
  assert b#v == 0
};
#end

-- A copy whose target an initializer reads is not folded: `n#next := head` reads `head` before
-- `head := n` writes it, so the `new` does not move past the copy, and `n#next` is the old head.
/--
info: assert_2: ✅ pass
-/
#guard_msgs in
#eval verifyAtomic false <| #strata program Laurel;
composite Node { var v: int var next: Node }
procedure prepend(head0: Node)
  opaque
  modifies *
{
  var head: Node := head0;
  var n: Node := new Node;
  n#next := head;
  head := n;
  assert n#next == head0
};
#end

-- A list-prepend loop: the copy `h := n` is not folded into the `new`, whose initializer reads
-- `h`, nor coalesced with it by the cleanup, so the program lowers over the heap API.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
$__cfgLoopElimAssert_entry_$loop_head$0_0: ✅ pass
$__cfgLoopElimAssert_maintain_$loop_head$0_$loop_body$1_0: ✅ pass
-/
#guard_msgs in
#eval verifyAtomic true <| #strata program Laurel;
composite Node { var v: int var next: Node }
procedure build(head: Node) returns (r: Node)
  opaque
  modifies *
{
  var h: Node := head;
  var i: int := 0;
  while(i < 3) invariant i >= 0 {
    var n: Node := new Node;
    n#next := h;
    h := n;
    i := i + 1
  };
  r := h
};
#end

-- A field written in both branches after its `new`, then read: the read has no obligation.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
-/
#guard_msgs in
#eval verifyAtomic true <| #strata program Laurel;
composite Node { var v: int var next: Node }
procedure br(m: Node, c: bool)
  opaque
  modifies *
{
  var n: Node := new Node;
  if c then { n#next := m } else { n#next := m };
  var k: Node := n#next
};
#end

-- A copy of a field that no write gives a value has no obligation.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
-/
#guard_msgs in
#eval verifyAtomic true <| #strata program Laurel;
composite Node { var v: int var next: Node }
procedure copyNull()
  opaque
  modifies *
{
  var x: Node := new Node;
  var y: Node := new Node;
  y#next := x#next
};
#end

-- The writes of a `new` in both branches of a conditional are not folded across the branches:
-- each branch keeps its write.
/--
info: assert_12: ✅ pass
-/
#guard_msgs in
#eval verifyAtomic false <| #strata program Laurel;
composite Box { var v: int }
procedure branches(c: bool)
  opaque
  modifies *
{
  var b: Box := new Box;
  if c then { b#v := 1 } else { b#v := 2 };
  assert b#v == 1 || b#v == 2
};
#end

-- A map field read before it is written starts with an arbitrary value. The assertion reads the
-- field after its write and is proved.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
assert_3: ✅ pass
-/
#guard_msgs in
#eval verifyAtomic true <| #strata program Laurel;
composite H { var m: TotalMap int bool }
procedure mapField()
  opaque
  modifies *
{
  var h: H := new H;
  h#m := update(h#m, 1, true);
  assert select(h#m, 1) == true
};
#end

-- The safe unwrap `NullableRef..value` keeps its precondition that the reference is not null: its
-- call on `Null` fails the precondition, and the run goes on with an arbitrary object.
/--
info: set_y_calls_$Ref.value_0: ❌ fail
assert_1: ❌ fail
-/
#guard_msgs in
#eval verifyAtomic true <| #strata program Laurel;
composite Node { var v: int }
procedure safeValue(x: Node)
  opaque
  modifies *
{
  var n: NullableRef<Node> := Null();
  var y: Node := NullableRef..value(n);
  assert !(y is Node)
};
#end

-- The unsafe unwrap `NullableRef..value!` of `Null` is an unknown object, never `Null`: nothing
-- is known of its type or identity.
/--
info: assert_1: ❌ fail
assert_2: ❌ fail
-/
#guard_msgs in
#eval verifyAtomic true <| #strata program Laurel;
composite Node { var v: int }
procedure unsafeValue(x: Node)
  opaque
  modifies *
{
  var n: NullableRef<Node> := Null();
  var y: Node := NullableRef..value!(n);
  assert !(y is Node);
  assert y != x
};
#end

-- A class named `Array$Node` is refused: the prefix `Array$` is reserved for array types.
/--
info: lowering failed: LowerCompositesRef: the prefix `Array$` is reserved for array types: the program declares the type 'Array$Node'
-/
#guard_msgs in
#eval verifyAtomic false <| #strata program Laurel;
composite Array$Node { var v: int }
procedure arrayName()
  opaque
  modifies *
{
  var a: Array$Node := new Array$Node;
  a#v := 1
};
#end

-- An assumption between two writes ends the fold: the `new` does not move past it, so the check
-- of the first write, which fails, stays before `assume false` and is reported.
/--
info:

Obligation constraint_pos_0: failed!

Result obtained during evaluation.
constraint_pos_0: ❌ fail
-/
#guard_msgs in
#eval verifyAtomic false <| #strata program Laurel;
constrained pos = x: int where x > 0 witness 1
composite Cell { var v: pos var w: int }
procedure assumeBetween()
  opaque
  modifies *
{
  var c: Cell := new Cell;
  c#v := 0;
  assume false;
  c#w := 1
};
#end

-- The same over the heap API: the check of the first write stays before `assume false` and is
-- not proved; the solver reports it unknown rather than failed.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
constraint_pos_0: ❓ unknown
-/
#guard_msgs in
#eval verifyAtomic true <| #strata program Laurel;
constrained pos = x: int where x > 0 witness 1
composite Cell { var v: pos var w: int }
procedure assumeBetween()
  opaque
  modifies *
{
  var c: Cell := new Cell;
  c#v := 0;
  assume false;
  c#w := 1
};
#end

-- An assumption on the value of the first write, between two writes: the check of the first
-- write, `y > 0`, comes before `assume y > 0` and is not proved.
/--
info: constraint_pos_0: ❌ fail
-/
#guard_msgs in
#eval verifyAtomic false <| #strata program Laurel;
constrained pos = x: int where x > 0 witness 1
composite Cell { var v: pos var w: int }
procedure assumeAfter(y: int)
  opaque
  modifies *
{
  var c: Cell := new Cell;
  c#v := y;
  assume y > 0;
  c#w := 1
};
#end

-- An assignment to a variable of a constrained type between two writes ends the fold: its check,
-- which Strata assumes afterwards, stays after the check of the first write, which fails.
/--
info: constraint_pos_0: ❌ fail
constraint_pos_1: ❌ fail
-/
#guard_msgs in
#eval verifyAtomic false <| #strata program Laurel;
constrained pos = x: int where x > 0 witness 1
composite Cell { var v: pos var w: int }
procedure setBetween(y: int)
  opaque
  modifies *
{
  var c: Cell := new Cell;
  c#v := y;
  var x: pos := y;
  c#w := 1
};
#end
