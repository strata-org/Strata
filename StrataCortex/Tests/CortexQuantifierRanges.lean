/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel
meta import StrataCortex.Tests.Util.TestCortex

/-!
# Quantifiers range over the values of their binder's type

A quantifier whose binder has a class or a constrained type `T` ranges over the values of `T`,
as a variable of type `T` holds them: for a class `C`, the objects of a subclass of `C` that are
allocated, and for a constrained type, the values that satisfy its constraint. Each route to Core
guards the quantifier's body with the constraint of `T` (`LowerCTE.guardQuants`), so the programs
below have the same verdicts on the three routes. A quantifier inside a constraint is guarded in
the same way, both in the check of a value of the constrained type and in the range of a
quantifier over that type (`LowerCTE.guardConstraints`). A constrained type whose constraint
quantifies over the type itself has no range, and a quantifier over it is refused.

A constraint may read the heap, by a read of a field or by a quantifier over objects. The range of
a quantifier over such a type is the values that satisfy the constraint in the heap at the
quantifier (`Sem.quantRange`), so after a write a variable declared with the type need not be in
the range. `HeapExplicit` guards such a quantifier by its range in `$heap`
(`HeapExplicit.quantGuard`), which `LowerOld` reads at the quantifier's stamp. The Laurel route
reads the constraint in the current heap too, and the programs below get the same verdicts there,
up to a failure that the routes of Cortex do not decide.

A value read from a field of a class type is allocated, as a field of an allocated object holds
an allocated object; each route assumes it where the value is read.
-/

open StrataTest.Util
open StrataDDM (SourcedProgram)
open Strata

/-- The outcome of each obligation of the Core program of a Laurel program on each route to
Core, verified by symbolic execution (`--vcgen symexec`) with cvc5. -/
meta def verifyRoutes (block : SourcedProgram) : IO Unit := do
  let laurelProgram ← translateLaurel block.program
  match Cortex.toCortex {} laurelProgram with
  | (none, _) => IO.println "no Cortex program"
  | (some m, _) =>
    for (name, route) in [("monolithic", Cortex.HeapRoute.monolithic), ("perField", .perField),
        ("heapApi", .heapApi)] do
      match Cortex.toCoreProgram m (route := route) with
      | .error e => IO.println s!"{name}: lowering failed: {e}"
      | .ok core =>
        let opts := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
        let opts := if name == "heapApi" then Cortex.heapApiVerifyOptions opts else opts
        let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
        let rs := rs.toList.filter fun r => !r.obligation.label.startsWith "Heap.new"
        IO.println s!"{name}: {rs.map fun r => s!"{r.obligation.label}: {r.formatOutcome}"}"

-- The class: an object of another class is not a `Node`, so the assumption holds of the state
-- where `b` is an `Other`, and `false` does not follow.
/--
info: monolithic: [assert_1: ❌ fail]
perField: [assert_1: ❌ fail]
heapApi: [assert_1: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
composite Other extends Base { var w: int }
procedure q(o: Other) opaque modifies * {
  var b: Base := o;
  assume forall(y: Node) => !(y == b);
  assert false
};
#end

-- The class, under `exists`: `b` is an `Other`, so no `Node` is `b`.
/--
info: monolithic: [assert_0: ❌ fail]
perField: [assert_0: ❌ fail]
heapApi: [assert_0: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
composite Other extends Base { var w: int }
procedure q(o: Other) opaque modifies * {
  var b: Base := o;
  assert exists(y: Node) => y == b
};
#end

-- A quantifier over a class ranges over the objects of its subclasses.
/--
info: monolithic: [assert_0: ✅ pass]
perField: [assert_0: ✅ pass]
heapApi: [assert_0: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
procedure q(x: Node) opaque modifies * {
  var bx: Base := x;
  assert exists(y: Base) => y == bx
};
#end

-- Allocation: the assumption is about the objects allocated when it is made, which the new
-- object is not, so `n#value == 1` does not follow.
/--
info: monolithic: [assert_3: ❓ unknown]
perField: [assert_3: ❓ unknown]
heapApi: [assert_3: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
procedure q(x: Node) opaque modifies * {
  assume forall(y: Node) => y#value == 1;
  var n: Node := new Node;
  assert n#value == 1
};
#end

-- Allocation and class: the state where `x` is the only allocated `Node` satisfies the
-- assumption, so the assertion does not follow. cvc5 does not find that state at its default
-- settings on any route.
/--
info: monolithic: [assert_1: ❓ unknown]
perField: [assert_1: ❓ unknown]
heapApi: [assert_1: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
procedure q(x: Node) opaque modifies * {
  assume forall(y: Node) => y == x;
  assert exists(y: Node) => !(y == x)
};
#end

-- A constrained type built on a class ranges over the allocated objects of the class: the
-- assumption says nothing when no `Node` is allocated, so `false` does not follow.
/--
info: monolithic: [assert_1: ❓ unknown]
perField: [assert_1: ❓ unknown]
heapApi: [assert_1: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
constrained anyNode = n: Node where true witness new Node
procedure q() opaque { assume forall(n: anyNode) => false; assert false };
#end

-- An array type: a quantifier over arrays is refused, as its range would not state the
-- allocation of the arrays.
/--
info: monolithic: lowering failed: QuantifierRanges: a quantifier over '(Array int)' is not supported: its range, the values of that type, cannot be stated exactly
perField: lowering failed: QuantifierRanges: a quantifier over '(Array int)' is not supported: its range, the values of that type, cannot be stated exactly
heapApi: lowering failed: QuantifierRanges: a quantifier over '(Array int)' is not supported: its range, the values of that type, cannot be stated exactly
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
procedure p() opaque modifies * { assert exists(a: Array<int>) => true };
#end

-- A constrained type: the assumption holds of the positive integers, so `false` does not
-- follow.
/--
info: monolithic: [assert_1: ❌ fail]
perField: [assert_1: ❌ fail]
heapApi: [assert_1: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
procedure q() opaque {
  assume forall(i: pos) => i > 0;
  assert false
};
#end

-- A constrained type: every positive integer is positive.
/--
info: monolithic: [assert_0: ✅ pass]
perField: [assert_0: ✅ pass]
heapApi: [assert_0: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
procedure q() opaque {
  assert forall(i: pos) => i > 0
};
#end

-- A constrained type, under `exists`: no positive integer is below 1.
/--
info: monolithic: [assert_0: ❌ fail]
perField: [assert_0: ❌ fail]
heapApi: [assert_0: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
procedure q() opaque {
  assert exists(i: pos) => i < 1
};
#end

-- A value read from a field of a class type is allocated, so an object allocated after the
-- read is not that value.
/--
info: monolithic: [assert_2: ✅ pass]
perField: [assert_2: ✅ pass]
heapApi: [assert_2: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var next: Node }
procedure q(x: Node) opaque modifies * {
  var c: Node := x#next;
  var n: Node := new Node;
  assert !(n == c)
};
#end

-- A quantifier over objects in a procedure that reads no field: the procedure reads the heap
-- for the allocation of the bound objects.
/--
info: monolithic: [assert_0: ✅ pass]
perField: [assert_0: ✅ pass]
heapApi: [assert_0: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
procedure q() opaque {
  assert forall(y: Node) => true
};
#end

-- The assumption says nothing when no `Node` is allocated, so `k > 0` does not follow.
/--
info: monolithic: [assert_1: ❓ unknown]
perField: [assert_1: ❓ unknown]
heapApi: [assert_1: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
procedure q(k: int) opaque {
  assume forall(y: Node) => k > 0;
  assert k > 0
};
#end

-- A new object is allocated: the quantifier ranges over it, whatever heap the procedure starts
-- from.
/--
info: monolithic: [assert_1: ✅ pass]
perField: [assert_1: ✅ pass]
heapApi: [assert_1: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
procedure q() opaque modifies * {
  var n: Node := new Node;
  assert exists(y: Node) => y == n
};
#end

-- A new object is allocated, so an assumption about every allocated `Node` holds of it.
/--
info: monolithic: [assert_3: ✅ pass]
perField: [assert_3: ✅ pass]
heapApi: [assert_3: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
procedure q() opaque modifies * {
  var n: Node := new Node;
  assume forall(y: Node) => y#value == 7;
  assert n#value == 7
};
#end

-- A new object is allocated after a loop that allocates.
/--
info: monolithic: [assert_6: ✅ pass]
perField: [assert_6: ✅ pass]
heapApi: [assert_6: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
procedure q(k: int) opaque modifies * {
  var i: int := 0;
  while (i < k) { var t: Node := new Node; i := i + 1 };
  var n: Node := new Node;
  assert exists(y: Node) => y == n
};
#end

-- Allocating assumes nothing that makes the rest of the procedure vacuous.
/--
info: monolithic: [assert_1: ❌ fail]
perField: [assert_1: ❌ fail]
heapApi: [assert_1: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
procedure q() opaque modifies * {
  var n: Node := new Node;
  assert false
};
#end

-- Known gap: no route assumes that the heap a procedure starts from is closed (every field of
-- an allocated object holds an allocated object). Here `x#next` was allocated before `new`, as
-- the entry heap is closed, so `n` is not `x#next` and the assertion holds; without the closed
-- entry heap it is not proved. Reading `x#next` before `new` instead proves it (above).
/--
info: monolithic: [assert_3: ❌ fail]
perField: [assert_3: ❌ fail]
heapApi: [assert_3: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var next: Node }
procedure q(x: Node) opaque {
  var n: Node := new Node;
  assert !(n == x#next)
};
#end

-- Allocation and class: the assumption holds of a state where `x` is the only allocated `Node`
-- and `o` an allocated `Other`, so `false` does not follow. On the routes that make the heap
-- concrete, a reference is allocated when `0 <= ref < next`: the state exists because no
-- negative reference counts as allocated.
/--
info: monolithic: [assert_1: ❓ unknown]
perField: [assert_1: ❓ unknown]
heapApi: [assert_1: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
composite Other { var w: int }
procedure q(x: Node, o: Other) opaque modifies * {
  assume forall(y: Node) => y == x;
  assert false
};
#end

-- Allocation, under `exists`: `x` may be the only allocated `Node`.
/--
info: monolithic: [assert_0: ❓ unknown]
perField: [assert_0: ❓ unknown]
heapApi: [assert_0: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
procedure q(x: Node) opaque modifies * {
  assert exists(y: Node) => !(y == x)
};
#end

-- Allocation and subclasses: the assumption holds of a state where `x` is the only allocated
-- `Base`, so `false` does not follow. On the routes that make the heap concrete an allocated
-- object has the tag its reference was allocated with, so `(ref(x), Other$TypeTag)` is not
-- allocated and such a state exists.
/--
info: monolithic: [assert_1: ❓ unknown]
perField: [assert_1: ❓ unknown]
heapApi: [assert_1: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
composite Other extends Base { var w: int }
procedure q(x: Node) opaque modifies * {
  assume forall(y: Base) => y == x;
  assert false
};
#end

-- A quantifier inside a constraint, in a parameter's check: `t = 0` satisfies it, so `false` fails.
/--
info: monolithic: [assert_0: ❌ fail]
perField: [assert_0: ❌ fail]
heapApi: [assert_0: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
constrained T = x: int where forall(y: pos) => x + y > 0 witness 0
procedure q(t: T) opaque { assert false };
#end

-- A quantifier inside a constraint, in the range of a quantifier over `T`: `0` is a `T`.
/--
info: monolithic: [assert_1: ❌ fail]
perField: [assert_1: ❌ fail]
heapApi: [assert_1: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
constrained T = x: int where forall(y: pos) => x + y > 0 witness 0
procedure q() opaque { assume exists(t: T) => true; assert false };
#end

-- A quantifier inside a constraint, under `exists`: a `c2` is the `pos` the assertion asks for.
/--
info: monolithic: [assert_0: ✅ pass]
perField: [assert_0: ✅ pass]
heapApi: [assert_0: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
constrained c2 = x: int where exists(y: pos) => y == x witness 1
procedure r(x: c2) opaque { assert exists(y: pos) => y == x };
#end

-- Quantifiers inside constraints, two deep: no `T2` is negative, so the assumption is false.
/--
info: monolithic: [assert_1: ✅ pass]
perField: [assert_1: ✅ pass]
heapApi: [assert_1: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
constrained T1 = x: int where forall(y: pos) => x + y > 0 witness 0
constrained T2 = x: int where exists(t: T1) => t == x witness 0
procedure q() opaque { assume exists(z: T2) => z < 0; assert false };
#end

-- A constraint that quantifies over its own type: the type has no range, so that is refused.
/--
info: monolithic: lowering failed: QuantifierRanges: a quantifier over 'T' is not supported: its range, the values of that type, cannot be stated exactly
perField: lowering failed: QuantifierRanges: a quantifier over 'T' is not supported: its range, the values of that type, cannot be stated exactly
heapApi: lowering failed: QuantifierRanges: a quantifier over 'T' is not supported: its range, the values of that type, cannot be stated exactly
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
constrained T = x: int where forall(y: T) => x + y > 0 witness 0
procedure q(t: T) opaque { assert false };
#end

-- A constraint with a quantifier over a class reads the heap: `T` is every integer when a `Node`
-- is allocated and none otherwise, and the procedure may start from a heap without a `Node`, so
-- the assertion does not follow.
/--
info: monolithic: [assert_0: ❓ unknown]
perField: [assert_0: ❓ unknown]
heapApi: [assert_0: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
constrained T = x: int where exists(n: Node) => true witness 0
procedure q() opaque modifies * { assert exists(t: T) => true };
#end

-- The same constraint in a parameter's check: `t` is a `T`, so a `Node` is allocated at entry.
/--
info: monolithic: [assert_0: ✅ pass]
perField: [assert_0: ✅ pass]
heapApi: [assert_0: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var value: int }
constrained T = x: int where exists(n: Node) => true witness 0
procedure q(t: T) opaque modifies * { assert exists(n: Node) => true };
#end

-- A constraint that reads a field: after the write, `c` is not a `CB` in the current heap, so no
-- `CB` need be `c`.
/--
info: monolithic: [assert_0: ❓ unknown]
perField: [assert_0: ❓ unknown]
heapApi: [assert_0: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
procedure p(c: CB) opaque modifies * { c#v := 0 - 1; assert exists(y: CB) => y == c };
#end

-- Without the write, `c` is a `CB`.
/--
info: monolithic: [assert_0: ✅ pass]
perField: [assert_0: ✅ pass]
heapApi: [assert_0: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
procedure p(c: CB) opaque modifies * { assert exists(y: CB) => y == c };
#end

-- Every `CB` meets the constraint of `CB` in the heap of the quantifier.
/--
info: monolithic: [assert_0: ✅ pass]
perField: [assert_0: ✅ pass]
heapApi: [assert_0: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
procedure p(c: CB) opaque modifies * { assert forall(y: CB) => y#v >= 0 };
#end

-- The assumption holds of a heap without a `CB`, so `false` does not follow.
/--
info: monolithic: [assert_1: ❓ unknown]
perField: [assert_1: ❓ unknown]
heapApi: [assert_1: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
procedure p() opaque { assume forall(y: CB) => false; assert false };
#end

-- A write through an alias: `d` may be `c`, so `c#v >= 0` does not follow.
/--
info: monolithic: [assert_1: ❓ unknown]
perField: [assert_1: ❓ unknown]
heapApi: [assert_1: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
procedure p(c: CB, d: Box) opaque modifies * { d#v := 0 - 1; assert c#v >= 0 };
#end

-- Under `old`, the range reads the heap at entry, where `c` is a `CB`.
/--
info: monolithic: [ensures_0: ✅ pass]
perField: [ensures_0: ✅ pass]
heapApi: [ensures_0: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
procedure p(c: CB) opaque ensures old(exists(y: CB) => y == c) modifies * { c#v := 0 - 1 };
#end

-- The same postcondition without `old` reads the heap after the write, where `c` is no `CB`.
/--
info: monolithic: [ensures_0: ❓ unknown]
perField: [ensures_0: ❓ unknown]
heapApi: [ensures_0: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
procedure p(c: CB) opaque ensures exists(y: CB) => y == c modifies * { c#v := 0 - 1 };
#end

-- A field of type `CB`: a read of it does not assume `CB`, whose constraint reads the heap. Here
-- `c` is `h#b`, so after the write `h#b` is no `CB` and `false` does not follow; the assignment to
-- `d` checks `CB`.
/--
info: monolithic: [constraint_CB_3: ❓ unknown, assert_2: ❓ unknown]
perField: [constraint_CB_3: ❓ unknown, assert_2: ❌ fail]
heapApi: [constraint_CB_3: ❌ fail, assert_2: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
composite Holder { var b: CB }
procedure p(h: Holder) opaque modifies * {
  var c: Box := h#b; c#v := 0 - 1; var d: CB := h#b; assert false };
#end

-- The same for an element of an array of `CB`; the routes that make the heap concrete do not lower
-- arrays.
/--
info: monolithic: lowering failed: ConcretizeHeapApi: Cortex array types are not lowered to Core
perField: lowering failed: ConcretizeHeapApi: Cortex array types are not lowered to Core
heapApi: [index-out-of-range: ❌ fail, constraint_CB_1: ❌ fail, assert_1: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
procedure p(a: Array<CB>) opaque modifies * { var d: CB := a[0]; assert false };
#end

-- A constraint that quantifies over a constrained type built on a class reads the allocation:
-- after `new Box` the value of `h#o` need not be the only `Box`, so a read of it does not assume
-- `Only` and `false` does not follow.
/--
info: monolithic: [assert_3: ❌ fail]
perField: [assert_3: ❌ fail]
heapApi: [assert_3: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained NB = b: Box where true witness <??>
constrained Only = b: Box where forall(y: NB) => y == b witness <??>
composite Holder { var o: Only }
procedure p(h: Holder) opaque modifies * {
  var x: Box := h#o; var n: Box := new Box; var y: Box := h#o; assert false };
#end

-- A field of a constrained type built on a class whose constraint reads no heap: a read of it
-- assumes the constraint.
/--
info: monolithic: [assert_1: ✅ pass]
perField: [assert_1: ✅ pass]
heapApi: [assert_1: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained NB = b: Box where true witness <??>
composite Holder { var b: NB }
procedure p(h: Holder) opaque modifies * { var x: Box := h#b; assert true };
#end

-- A field of a constrained type whose constraint reads no heap: a read of it assumes the
-- constraint.
/--
info: monolithic: [assert_1: ✅ pass]
perField: [assert_1: ✅ pass]
heapApi: [assert_1: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
composite Holder { var n: pos }
procedure p(h: Holder) opaque modifies * { var k: int := h#n; assert k > 0 };
#end

-- A parameter of type `CB` in a procedure that reads no field: on the per-field route the check of
-- `c` reads the map of `Box.v`, which the procedure receives.
/--
info: monolithic: [assert_0: ✅ pass]
perField: [assert_0: ✅ pass]
heapApi: [assert_0: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
procedure q(c: CB) opaque { assert true };
#end

-- The Laurel route on the same programs: the write takes `c` out of the range (`p1`, `o2`), the
-- range holds `c` without it (`p2`) and at entry (`o1`), and every `CB` meets the constraint
-- (`p3`); the assumption and the alias do not decide their assertions (`p4`, `p5`). The witness
-- `<??>` of `CB` is not checked to be a `CB`.
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box { var v: int }
constrained CB = b: Box where b#v >= 0 witness <??>
//                                             ^^^^ error: assertion does not hold
procedure p1(c: CB) opaque modifies * { c#v := 0 - 1; assert exists(y: CB) => y == c };
//                                                    ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
procedure p2(c: CB) opaque modifies * { assert exists(y: CB) => y == c };
procedure p3(c: CB) opaque modifies * { assert forall(y: CB) => y#v >= 0 };
procedure p4() opaque { assume forall(y: CB) => false; assert false };
//                                                     ^^^^^^^^^^^^ error: assertion could not be proved
procedure p5(c: CB, d: Box) opaque modifies * { d#v := 0 - 1; assert c#v >= 0 };
//                                                            ^^^^^^^^^^^^^^^ error: assertion does not hold
procedure o1(c: CB) opaque ensures old(exists(y: CB) => y == c) modifies * { c#v := 0 - 1 };
procedure o2(c: CB) opaque ensures exists(y: CB) => y == c modifies * { c#v := 0 - 1 };
//                                 ^^^^^^^^^^^^^^^^^^^^^^^ error: postcondition does not hold
// current cortex-verify: missing L3 error: assertion does not hold
#end

-- The Laurel route on the constraint with a quantifier over `Node`: no `Node` need be allocated
-- (`q1`), and the check of `t` assumes one is (`q2`). Its witness `0` is no `T` in a heap
-- without a `Node`.
#eval testLaurelVerification <|
#strata
program Laurel;
composite Node { var value: int }
constrained T = x: int where exists(n: Node) => true witness 0
//                                                           ^ error: assertion does not hold
procedure q1() opaque modifies * { assert exists(t: T) => true };
//                                 ^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
procedure q2(t: T) opaque modifies * { assert exists(n: Node) => true };
// current cortex-verify: missing L3 error: assertion does not hold
// current cortex-verify: missing L5 error: assertion does not hold
// current cortex-verify: extra L5 error: assertion could not be proved
#end

-- A local of a constrained type whose constraint reads the heap, declared without a value, holds
-- an arbitrary value: the declaration assumes only the constraint that a read of the type assumes,
-- here none, as no check of `E3` in the current heap precedes it. After `new Box` no value is an
-- `E3`, and `false` does not follow.
/--
info: monolithic: [assert_1: ✅ pass, assert_2: ❌ fail]
perField: [assert_1: ✅ pass, assert_2: ❌ fail]
heapApi: [assert_1: ✅ pass, assert_2: ❓ unknown]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained E3 = x: int where forall(y: Box) => false witness 0
procedure main() entry opaque modifies * {
  var b: Box := new Box; var d: E3; assert d >= 0 || d < 0; assert false };
#end

-- The same local without the allocation: its value is arbitrary.
/--
info: monolithic: [assert_0: ✅ pass, assert_1: ❌ fail]
perField: [assert_0: ✅ pass, assert_1: ❌ fail]
heapApi: [assert_0: ✅ pass, assert_1: ❌ fail]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained E3 = x: int where forall(y: Box) => false witness 0
procedure main() entry opaque modifies * { var d: E3; assert d >= 0 || d < 0; assert d == 0 };
#end

-- A field of a type built on `pos` whose own constraint reads the heap: a read of it assumes `pos`,
-- which every field of the type meets in every heap (`Sem.HeapConstrained`), as each write of the
-- field checks the whole constraint and `pos` reads no heap.
/--
info: monolithic: [assert_1: ✅ pass]
perField: [assert_1: ✅ pass]
heapApi: [assert_1: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Box { var v: int }
constrained pos = x: int where x > 0 witness 1
constrained E2 = x: pos where exists(y: Box) => y#v == x witness 1
composite Holder { var e: E2 }
procedure p(h: Holder) opaque { assert h#e > 0 };
#end

-- A global named like the binder of a constraint is not read by the constraint: `noop`, which
-- neither reads nor writes `x`, does not get `x` as a parameter (`LowerGlobals.constraintReads`),
-- so the only checks of `pos` are those of the initialization of `x` and of its write.
/--
info: monolithic: [assert_0: ✅ pass, constraint_pos_0: ✅ pass, constraint_pos_1: ✅ pass, assert_2: ✅ pass]
perField: [assert_0: ✅ pass, constraint_pos_0: ✅ pass, constraint_pos_1: ✅ pass, assert_2: ✅ pass]
heapApi: [assert_0: ✅ pass, constraint_pos_0: ✅ pass, constraint_pos_1: ✅ pass, assert_2: ✅ pass]
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
var x: pos := 5
procedure noop() opaque { assert true };
procedure main() entry opaque modifies * { x := 7; noop(); assert x == 7 };
#end
