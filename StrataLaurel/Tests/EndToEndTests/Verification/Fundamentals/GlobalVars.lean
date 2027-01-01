/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
These verification-only roots quantify over arbitrary hidden global inputs;
concrete initialized-entry behavior is covered in Execution/GlobalVariables.lean.
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## A write through a call is observed by a later read of the same global.
    `setG` writes `g` and exposes `g == v`; after `setG(42)`, `g == 42` holds. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure setG(v: int)
  opaque
  ensures g == v
{
  g := v
};
procedure useG() opaque {
  setG(42);
  check g == 42
};
#end

/-! ## A read-only global is threaded as a plain input and its value flows in.
    `readG` is transparent (ends in `return`) and reads `g`; after `g := 7`
    the read observes 7. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure readG() returns (r: int) {
  return g
};
procedure |check|() opaque {
  g := 7;
  var x: int := readG();
  check x == 7
};
// current cortex-verify: extra L9 error: assertion could not be proved
#end

/-! ## Conditional writers preserve incoming state on the no-write path.
    An explicit input records that state because `old(global)` is unsupported. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure maybe(c: bool, incoming: int)
  requires g == incoming
  opaque
  ensures c ==> g == 99
  ensures !c ==> g == incoming
{
  if c then {
    g := 99
  } else {
    check true
  }
};
procedure keepsValue() opaque {
  g := 5;
  maybe(false, 5);
  check g == 5
};
#end

/-! ## `old(global)` in a postcondition names the pre-call value. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var count: int := 0
procedure bump()
  opaque
  ensures count == old(count) + 1
{
  count := count + 1
};
procedure caller() opaque {
  count := 5;
  bump();
  check count == 6
};
#end

/-! ## Conditional preservation without the explicit input `maybe` needs. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure maybeOld(c: bool)
  opaque
  ensures c ==> g == 99
  ensures !c ==> g == old(g)
{
  if c then {
    g := 99
  } else {
    check true
  }
};
procedure keepsValueOld() opaque {
  g := 5;
  maybeOld(false);
  check g == 5
};
#end

/-! ## Two independent globals are framed separately: writing `a` does not
    disturb `b`. `bumpA` touches only `a`, so `b` is not even a parameter of it,
    and the caller's `b` is unchanged across the call. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var a: int := 0
var b: int := 0
procedure bumpA()
  opaque
{
  a := a + 1
};
procedure framing() opaque {
  a := 0;
  b := 3;
  bumpA();
  check b == 3
};
#end

/-! ## Negative: the threaded global carries a real (non-havoc, non-vacuous)
    value, so a wrong assertion about it is correctly flagged. `setG(42)` makes
    `g == 42`, so `assert g == 43` must fail to prove. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure setG(v: int)
  opaque
  ensures g == v
{
  g := v
};
procedure wrongClaim() opaque {
  setG(42);
  check g == 43
//^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L11 error: assertion does not hold
// current cortex-verify: extra L11 error: assertion could not be proved
#end

/-! ## Assigning a writer's return value to the SAME global it writes. `setAndGet`
    writes `g` internally and returns a value; `g := setAndGet(5)` must overwrite
    `g` with the return value. The pass must not emit a duplicate target
    (`g, g := …`); the threaded write-back is routed to a discard so the explicit
    assignment lands the return value in `g`. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure setAndGet(v: int) returns (r: int)
  opaque
  ensures g == v
  ensures r == v
{
  g := v;
  return v
};
procedure useIt() opaque {
  g := setAndGet(5);
  check g == 5
};
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure inc()
  opaque
{
  g := g + 1
};
procedure withParameter(g: int) returns (r: int)
  opaque
  ensures r == g
{
  inc();
  return g
};
procedure withLocal() returns (r: int)
  opaque
  ensures r == 7
{
  var g: int := 7;
  inc();
  return g
};
procedure checkShadows() opaque {
  g := 0;
  var a: int := withParameter(5);
  var b: int := withLocal();
  check a == 5 && b == 7
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support the parameter 'g', which has the name of a global variable]
#end

/-! ## A global written inside a while-loop body is threaded through the loop.
    The invariant relates the current global value to the loop counter without
    requiring unsupported `old(global)` state. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure setG(v: int)
  opaque
  ensures g == v
{
  g := v
};
procedure setToN(n: int)
  requires n >= 0
  opaque
  ensures g == n
{
  g := 0;
  var i: int := 0;
  while (i < n)
    invariant 0 <= i && i <= n
    invariant g == i {
    i := i + 1;
    setG(i)
  }
};
#end

/-! ## A global read in a `requires` precondition is threaded as an input and the
    caller must establish it. `needsPositive` requires `g > 0`; the caller sets
    `g := 5` first, so the precondition holds at the call site. This exercises
    precondition threading (the reader takes `g` as an input parameter and the
    call site passes the current global in). -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure needsPositive()
  requires g > 0
  opaque
{
  check g > 0
};
procedure caller() opaque {
  g := 5;
  needsPositive()
};
#end

/-! ## Value preservation for an assignment in expression position whose RHS is a
    global-writer. `(x := weird()) + 1` must still evaluate to `x + 1`: `weird`
    returns 7 and writes `g := 100`, so `x == 7` and the expression is `8`. The
    pass threads `g` as a leading write-back target of the lifted call and then
    reads the original target back, so the value flows correctly (without the
    value-preservation suffix this fails re-resolution as a tuple type). -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure weird() returns (r: int)
  opaque
  ensures g == 100
  ensures r == 7
{
  g := 100;
  return 7
};
procedure useAssign() returns (r: int)
  opaque
  ensures r == 8
{
  var x: int := 0;
  return (x := weird()) + 1
};
#end

/-! Global references in non-body procedure fields are threaded too. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite CastCell {
  var value: int
}
var castGlobal: int := 0
procedure castWriter() returns (c: CastCell)
  opaque
  ensures castGlobal == 1
{
  castGlobal := 1;
  return new CastCell
};
procedure castCaller() opaque {
  castGlobal := 0;
  castWriter() as CastCell;
  check castGlobal == 1
};
#end


/-! Effectful explicit arguments are evaluated before a callee samples globals. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure writeAndReturn(v: int) returns (r: int)
  opaque
  ensures g == v
  ensures r == v
{
  g := v;
  return v
};
procedure readAfter(x: int) returns (r: int) {
  return g + x
};

procedure argumentOrder() opaque {
  g := 0;
  var observed: int := readAfter(writeAndReturn(5));
  check observed == 10
};
// current cortex-verify: extra L18 error: assertion could not be proved
#end

/-! All explicit arguments retain left-to-right values when a later one mutates
    a hidden global. The first `g` must remain 2 while the callee's hidden `g`
    observes 5. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure writeAndReturn(v: int) returns (r: int)
  opaque
  ensures g == v
  ensures r == v
{
  g := v;
  return v
};
procedure observe(before: int, written: int) returns (r: int) {
  return before * 100 + g * 10 + written
};
procedure explicitArgumentOrder() opaque {
  g := 2;
  var observed: int := observe(g, writeAndReturn(5));
  check observed == 255
};
// current cortex-verify: extra L17 error: assertion could not be proved
#end

/-! A stale hidden-global capture would incorrectly prove this assertion. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure writeAndReturn(v: int) returns (r: int)
  opaque
  ensures g == v
  ensures r == v
{
  g := v;
  return v
};
procedure readAfter(x: int) returns (r: int) {
  return g + x
};
procedure wrongArgumentOrder() opaque {
  g := 0;
  var observed: int := readAfter(writeAndReturn(5));
  check observed == 5
//^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L17 error: assertion does not hold
// current cortex-verify: extra L17 error: assertion could not be proved
#end

/-! Constrained globals preserve range contracts through global lowering. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
var count: nat := 0
//         ^^^ error: postcondition does not hold
procedure readCount() returns (r: int) {
  return count
};
procedure constrainedGlobal() opaque {
  check readCount() >= 0;
  count := 3;
  check count == 3;
  count := -1
//^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L3 error: postcondition does not hold
// current cortex-verify: missing L12 error: assertion does not hold
// current cortex-verify: extra L9 error: assertion could not be proved
// current cortex-verify: extra L8 error: assertion could not be proved
#end



/-! Constrained global contracts cover instance methods and their callers. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
var count: nat := 0
//         ^^^ error: postcondition does not hold
composite ConstrainedCounter {
  procedure read(self: ConstrainedCounter) returns (r: int) {
    check count >= 0;
    return count
  };
  procedure writeInvalid(self: ConstrainedCounter) opaque {
    count := -1
//  ^^^^^^^^^^^ error: assertion does not hold
  };
}
procedure checkInstanceConstraint(c: ConstrainedCounter) opaque {
  var observed: int := c#read();
  check observed >= 0
};
// current cortex-verify: missing L3 error: postcondition does not hold
// current cortex-verify: missing L11 error: assertion does not hold
// current cortex-verify: extra L17 error: assertion could not be proved
// current cortex-verify: extra L10 error: assertion does not hold
#end
#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
var g: nat := 0
procedure readG() returns (r: nat) { r := g };
procedure wrapperInput(g: int) returns (r: nat) { r := readG() };
procedure callerInput() opaque { var r: nat := wrapperInput(0 - 1) };
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support the parameter 'g', which has the name of a global variable]
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
var g: nat := 0
//     ^^^ error: postcondition does not hold
procedure readG() returns (r: nat) { r := g };
procedure wrapperInput(g: int) returns (r: nat) { r := readG() };
procedure breakG() opaque {
  g := 0 - 1
//^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support the parameter 'g', which has the name of a global variable]
#end

/-! ## Lifted instance methods thread file-scope global reads and writes. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
composite GlobalCell {
  procedure set(self: GlobalCell, v: int)
    opaque
    ensures g == v
  {
    g := v
  };
  procedure get(self: GlobalCell) returns (r: int) {
    return g
  };
}
procedure checkInstance(c: GlobalCell) opaque {
  c#set(9);
  var observed: int := c#get();
  check observed == 9
};
// current cortex-verify: extra L17 error: assertion could not be proved
#end

/-! ## Non-mutating arguments remain supported for global-dependent inout calls. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure readMutate(x: int, y: int) returns (x: int, r: int)
  opaque
  ensures x == old(x) + g + y
  ensures r == x
{
  x := x + g + y;
  r := x
};
procedure checkInout() opaque {
  g := 3;
  var x: int := 1;
  var r: int;
  assign x, r := readMutate(x, 0);
  check x == 4 && r == 4
};
#end

/-! ## Global and heap state threading compose positionally -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
composite StateCell {
  var value: int
}
procedure mutateGlobalAndHeap(c: StateCell) returns (r: int)
  opaque
  ensures g == 7
  ensures c#value == 8
  ensures r == 9
  modifies c
{
  g := 7;
  c#value := 8;
  r := 9
};
procedure checkGlobalAndHeap(c: StateCell)
  opaque
  modifies c
{
  g := 0;
  c#value := 0;
  var r: int := mutateGlobalAndHeap(c);
  check g == 7;
  check c#value == 8;
  check r == 9
};
#end

/-! ## Effectful heap arguments run before hidden heap state is sampled. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite OrderedCell {
  var value: int
}
var orderedGlobal: int := 0
procedure writeHeap(c: OrderedCell) returns (r: int)
  opaque
  ensures c#value == 5
  ensures r == 2
  modifies c
{
  c#value := 5;
  r := 2
};
procedure readGlobalAndHeap(c: OrderedCell, x: int) returns (r: int) {
  return orderedGlobal + c#value + x
};
procedure checkHeapArgumentOrder(c: OrderedCell)
  opaque
  modifies c
{
  orderedGlobal := 1;
  c#value := 0;
  var observed: int := readGlobalAndHeap(c, writeHeap(c));
  check observed == 8
};
// current cortex-verify: extra L25 error: assertion could not be proved
#end

/-! ## A field write through a composite-valued global composes a hidden global
    input with heap state. The global reference itself is read-only while its
    field is updated through the heap. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite GlobalCell {
  var value: int
}
var globalCell: GlobalCell := <??>
procedure setGlobalField()
  opaque
  ensures globalCell#value == 11
  modifies globalCell
{
  globalCell#value := 11
};
procedure checkGlobalField()
  opaque
  modifies globalCell
{
  globalCell#value := 0;
  setGlobalField();
  check globalCell#value == 11
};
#end

/-! ## Explicit inout, hidden global input, heap writeback, and an ordinary
    result retain their positional correspondence through both hidden-state
    parameterization passes. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var mixedGlobal: int := 0
composite MixedState {
  var value: int
}
procedure mutateAll(state: MixedState, x: int) returns (x: int, r: int)
  opaque
  ensures x == old(x) + mixedGlobal
  ensures state#value == x + 2
  ensures r == state#value + 1
  modifies state
{
  x := x + mixedGlobal;
  state#value := x + 2;
  r := state#value + 1
};
procedure checkMixedOutputs(state: MixedState)
  opaque
  modifies state
{
  mixedGlobal := 3;
  state#value := 0;
  var x: int := 1;
  var r: int;
  assign x, r := mutateAll(state, x);
  check x == 4;
  check mixedGlobal == 3;
  check state#value == 6;
  check r == 7
};
#end

/-! ## A global write performed before an exceptional exit is returned beside
    the lowered `Result` and is visible in the caller's catch handler. This
    exercises exception lowering before global parameterization. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite GlobalError {}
var exceptionalGlobal: int := 0
procedure writeThenThrow()
  throws (thrown: GlobalError)
  opaque
  throwsOn true {
    ensures exceptionalGlobal == 5
  }
{
  exceptionalGlobal := 5;
  var err: GlobalError := new GlobalError;
  throw err
};
procedure catchGlobalWrite() opaque {
  exceptionalGlobal := 0;
  try {
    writeThenThrow()
  } catch err when err is GlobalError {
    check exceptionalGlobal == 5
  };
  check exceptionalGlobal == 5
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support the contract of procedure 'writeThenThrow']
#end

/-! ## `old(global)` in a `throwsOn` case postcondition. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite BumpError {}
var thrownCount: int := 0
procedure bumpThenThrow()
  throws (thrown: BumpError)
  opaque
  throwsOn true {
    ensures thrownCount == old(thrownCount) + 1
  }
{
  thrownCount := thrownCount + 1;
  var err: BumpError := new BumpError;
  throw err
};
procedure catchBumpedGlobal() opaque {
  thrownCount := 7;
  try {
    bumpThenThrow()
  } catch err when err is BumpError {
    check thrownCount == 8
  };
  check thrownCount == 8
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support the contract of procedure 'bumpThenThrow']
#end

/-! ## `old(g)` in a `throwsOn` guard; exhaustiveness fails if `old` is dropped. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite GuardError {}
var g: int := 0
procedure throwsWhenStartedAtZero()
  throws (e: GuardError)
  requires g == 0
  opaque
  throwsOn old(g) == 0 {
    ensures g == 1
  }
{
  g := 1;
  var err: GuardError := new GuardError;
  throw err
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support the contract of procedure 'throwsWhenStartedAtZero']
#end

/-! ## `old(g)` in a `modifies when` guard; the assert is unprovable if `old`
    is dropped (the wildcard erases the unguarded frame). -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Cell {
  var value: int
}
var g: int := 0
procedure touchGuarded(c: Cell)
  opaque
  modifies *
  modifies c when old(g) == 0
{
  g := 1;
  c#value := 5
};
procedure observeGuardedFrame() opaque {
  var c: Cell := new Cell;
  var d: Cell := new Cell;
  g := 0;
  d#value := 7;
  touchGuarded(c);
  check d#value == 7
};
// current cortex-verify: extra L20 error: assertion could not be proved
#end

/-! ## The pre-state guard binds: writing outside its targets fails the frame. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Cell {
  var value: int
}
var g: int := 0
procedure breaksGuardedFrame(c: Cell, d: Cell)
//        ^^^^^^^^^^^^^^^^^^ error: modifies clause does not hold
  requires g == 0
  opaque
  modifies *
  modifies c when old(g) == 0
{
  g := 1;
  d#value := 5
};
// current cortex-verify: missing L6 error: modifies clause does not hold
#end

/-! ## `old` over a composite global's field (heap-`old` path). -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Counter {
  var value: int
}
var counter: Counter := <??>
procedure bumpField()
  opaque
  ensures counter#value == old(counter#value) + 1
  modifies counter
{
  counter#value := counter#value + 1
};
procedure callerField()
  opaque
  modifies counter
{
  counter#value := 5;
  bumpField();
  check counter#value == 6
};
#end

/-! ## `old(g)` where `g` is written only through a callee. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure inc()
  opaque
  ensures g == old(g) + 1
{
  g := g + 1
};
procedure incViaCall()
  opaque
  ensures g == old(g) + 1
{
  inc()
};
procedure callerVia() opaque {
  g := 10;
  incViaCall();
  check g == 11
};
#end

/-! ## Known gap: unwritten global makes `old(g)` a silent no-op (`g == g`),
    with no warning when the procedure writes the heap for other reasons. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Cell {
  var value: int
}
var g: int := 0
procedure readsOnly(c: Cell)
  opaque
  ensures g == old(g)
  modifies c
{
  c#value := 1
};
#end

/-! ## `new` in a global's initializer is rejected

Allocation is a statement, not an expression: `new C` expands into a block that
reads `Heap..nextReference!($heap)` and then assigns `$heap := increment($heap)`. A
file-scope initializer has no statement position to sequence that in and no `$heap`
to sequence it against -- the initializer only reaches one when the globals pass
emits it into an entry procedure's prologue, which happens after `new` is lowered.

Diagnosed rather than left alone because the failure is otherwise silent: the type
flattening at the end of `LowerComposite` rewrites the field's declared type
to `Composite` while the initializer still says `new C`, and nothing objects until
something re-resolves the program.

An initializer is REQUIRED — omitting it reports "file-scope global 'diagCell' must declare an
initializer" — so the way to get a composite-valued global is `var cell: DiagCell := <??>`, an
arbitrary reference, which is what a verification root quantifies over anyway (see the
composite-valued global cases above). -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite DiagCell {
  var value: int
}
var diagCell: DiagCell := new DiagCell
//                        ^^^^^^^^^^^^ error: the initializer of file-scope global 'diagCell' must be effect-free (no assignments or declarations, no allocation with 'new', no field reads, and no calls to heap-reading or heap-writing procedures)
procedure readsIt()
  opaque
{
  check diagCell#value == diagCell#value
};
// current cortex-verify: fails Laurel resolution failed: [the initializer of file-scope global 'diagCell' must be effect-free (no assignments or declarations, no allocation with 'new', no field reads, and no calls to heap-reading or heap-writing procedures)]
#end

/-! ## An entry procedure may use the heap

An `entry` procedure receives its globals as body locals rather than parameters. That
is a problem only for the heap, which is the one global arriving with generated contract
clauses attached: `ModifiesClauses` and `HeapParameterization` produce two-state clauses
naming `$heap` (a frame over `readField(old($heap), …) == readField($heap, …)`, and a
monotonic-pointer `free ensures`), and `ContractPass` extracts every condition into a
helper procedure parameterized by the signature, which a body local can never reach.

`HeapParameterization` therefore skips those clauses for an entry procedure, and
Resolution requires a heap-touching one to declare `modifies *` -- the wildcard is what
stops `ModifiesClauses` building a frame. Without that, the clauses referred to nothing:
`Resolution failed: '$heap' is not defined`, reported as an internal error.

`e` below is the shape that exercises it: an entry procedure that allocates (which is
itself a heap write, see `HeapAnalysis`) and then reads back what it wrote. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite EntryHeapCell { var v: int }
procedure e()
  entry
  opaque
  modifies *
{
  var c: EntryHeapCell := new EntryHeapCell;
  c#v := 1;
  check c#v == 1
};
#end

/-! ## An `is` type test inside a global's INITIALIZER.

Guards `LowerComposite` lowering `is` program-wide, not procedure bodies alone. Four things make it
able to fail, each easy to lose in a simplification:

- the reader is `entry`, so the global carries its initializer's value and the assert pins what the
  lowered `is` finds in the ancestors map;
- the operand is a CALL, which cannot be dropped without losing its obligations. A variable operand
  can be: `mkChild() is Parent` is decided by its declared type, so a pass discharging statically
  decided tests would fold the whole test away, leaving nothing for this pass to lower. Reachable
  here as a quantifier binder, since an initializer cannot read a global;
- the twin rules out lowering `is` to something trivially true;
- both are verification roots; a resolution-only root never runs the pass. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Parent {
}
composite Child extends Parent {
}
procedure mkChild() returns (r: Child)
  opaque
  ensures r is Child;
var childIsParent: bool := mkChild() is Parent
procedure e()
  entry
  opaque
{
  check childIsParent
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a postcondition that reads the heap, calls a procedure or tests a type, Cortex does not support an initializer of the global 'childIsParent' that reads the heap, calls a procedure or tests a type]
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Parent {
}
composite Child extends Parent {
}
procedure mkParent() returns (r: Parent)
  opaque
  ensures r is Parent;
var parentIsChild: bool := mkParent() is Child
procedure e2()
  entry
  opaque
{
  check parentIsChild
//^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a postcondition that reads the heap, calls a procedure or tests a type, Cortex does not support an initializer of the global 'parentIsChild' that reads the heap, calls a procedure or tests a type]
#end

/-! ## An `opaque` or generic `datatype` global is reasoned about in Core, not just accepted.

Resolution admits them, but correctness depends on their Core encoding, which resolution does
not check — so these tests check it directly. Each must-fail variant shows the global is not
encoded as an unconstrained value. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var s: Set<int> := setEmpty()
procedure insertThenContains()
  opaque
  ensures setContains(s, 1)
{
  s := setInsert(s, 1)
};
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var s: Set<int> := setEmpty()
procedure containsWithoutInsert()
  opaque
  ensures setContains(s, 1)
//        ^^^^^^^^^^^^^^^^^ error: postcondition does not hold
{
  check 1 == 1
};
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
datatype Pair<A, B> {
  MkPair(fst: A, snd: B)
}
var p: Pair<int, bool> := MkPair(1, true)
procedure readFst() returns (r: int)
  opaque
  ensures r == Pair..fst(p)
{
  r := Pair..fst(p)
};
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
datatype Pair<A, B> {
  MkPair(fst: A, snd: B)
}
var p: Pair<int, bool> := MkPair(1, true)
procedure wrongFst() returns (r: int)
  opaque
  ensures r == Pair..fst(p) + 1
//        ^^^^^^^^^^^^^^^^^^^^^ error: postcondition does not hold
{
  r := Pair..fst(p)
};
#end

/-! ## A generic COMPOSITE global is monomorphized and reasoned about.

The lowering passes traverse a global's initializer alongside its type, so a generic-typed global
is monomorphized like any other field. The must-fail twin shows the field read is really
constrained by the global, not havocked. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure mkBox() returns (r: Box<int>) external;
var g: Box<int> := mkBox()
procedure readsV() returns (r: int)
  opaque
  ensures r == g#v
{
  r := g#v
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support an initializer of the global 'g' that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite types]
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure mkBox() returns (r: Box<int>) external;
var g: Box<int> := mkBox()
procedure readsVWrong() returns (r: int)
  opaque
  ensures r == g#v + 1
//        ^^^^^^^^^^^^ error: postcondition does not hold
{
  r := g#v
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support an initializer of the global 'g' that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite types]
#end

/-! The initializer may CALL a polymorphic procedure whose signature mentions a generic composite.
Such a procedure is dropped in favour of one clone per instantiation, so the call is renamed to
`wrap$a1$int` — and that clone exists only because this call site was seeded. A seeding walk that
skipped the initializer would leave the rename pointing at nothing. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure wrap<T>(x: T) returns (r: Box<T>) external;
var g: Box<int> := wrap(1)
procedure readsWrapped() returns (r: int)
  opaque
  ensures r == g#v
{
  r := g#v
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support an initializer of the global 'g' that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite types]
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure wrap<T>(x: T) returns (r: Box<T>) external;
var g: Box<int> := wrap(1)
procedure readsWrappedWrong() returns (r: int)
  opaque
  ensures r == g#v + 1
//        ^^^^^^^^^^^^ error: postcondition does not hold
{
  r := g#v
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support an initializer of the global 'g' that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite types]
#end

/-! A generic instantiation named inside an INITIALIZER is lowered too, not just the global's own
type. One global per type slot an effect-free initializer can reach: quantifier binder, `is`, `as`,
and typed hole. The four other slots `mapNodeHighTypesM` carries are all declarations or
assignments, which the effect-free rule rejects outright.

Both roots must be VERIFICATION roots: an un-lowered instantiation surfaces only as a `strata-bug`
from the post-pass re-resolution, which the full pipeline alone reaches.

The reader is `entry`, where a global carries its initializer's value, so the assert pins the
QUANTIFIER slot's answer and not merely that the program lowers: `forall(x: Opt<Box<int>>) => true`
holds over the monomorph. The binder is a datatype that holds the instantiation, not the instantiation
itself: a quantifier over objects ranges over the allocated ones, so it reads the heap, which an
initializer may not. The twin below is what makes it non-vacuous. The other three slots carry no
assertable value — `mkBox` is `external`, so its result's tag is open, and `<??>` is unconstrained —
so for them reaching Core is the check.

The `as` slot is a DOWNCAST (`Base` → `Box<int>`) on purpose, and must stay one. A reflexive cast is
statically decided, and `DischargeStaticTypeTests` erases a decided cast program-wide — including in
an initializer — by replacing it with its operand, so `mkBox() as Box<int>` would leave nothing for
`HeapParameterization` to lower and this slot would silently stop testing anything. A downcast is not
statically decided, so it survives. `mkBase`'s `ensures r is Box<int>` is what discharges the
`requires` on the synthesized `downcast$…` helper; without it the slot would report a failed
obligation instead of exercising the lowering. The `is` slot needs no such care: its operand is a
CALL, which erasure refuses to drop, since dropping one would lose the callee's obligations. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Base { }
composite Box<T> extends Base { var v: T }
datatype Opt<T> { None(), Some(value: T) }
procedure mkBox() returns (r: Box<int>) external;
procedure mkBase() returns (r: Base)
  opaque
  ensures r is Box<int>;
var quant: bool := forall(x: Opt<Box<int>>) => true
var isNode: bool := mkBox() is Box<int>
var asNode: Box<int> := mkBase() as Box<int>
var hole: Box<int> := <??>
procedure e()
  entry
  opaque
{
  check quant
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a postcondition that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support an initializer of the global 'asNode' that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite types, Cortex does not support an initializer of the global 'isNode' that reads the heap, calls a procedure or tests a type, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Base { }
composite Box<T> extends Base { var v: T }
datatype Opt<T> { None(), Some(value: T) }
procedure mkBox() returns (r: Box<int>) external;
procedure mkBase() returns (r: Base)
  opaque
  ensures r is Box<int>;
var quant: bool := forall(x: Opt<Box<int>>) => true
var isNode: bool := mkBox() is Box<int>
var asNode: Box<int> := mkBase() as Box<int>
var hole: Box<int> := <??>
procedure e2()
  entry
  opaque
{
  check !quant
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a postcondition that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support an initializer of the global 'asNode' that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite types, Cortex does not support an initializer of the global 'isNode' that reads the heap, calls a procedure or tests a type, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! The same through a generic ALIAS: `TypeAliasElim` unfolds it before monomorphization. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
type B<T> = Box<T>
procedure mkB() returns (r: B<int>) external;
var g: B<int> := mkB()
procedure readsV() returns (r: int)
  opaque
  ensures r == g#v
{
  r := g#v
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support an initializer of the global 'g' that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite types]
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
type B<T> = Box<T>
procedure mkB() returns (r: B<int>) external;
var g: B<int> := mkB()
procedure readsVWrong() returns (r: int)
  opaque
  ensures r == g#v + 1
//        ^^^^^^^^^^^^ error: postcondition does not hold
{
  r := g#v
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support an initializer of the global 'g' that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite types]
#end

/-! A generic COMPOSITE reaches Core as a type ARGUMENT under a collection head. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
var s: Set<Box<int>> := setEmpty()
procedure insertThenContainsBox(b: Box<int>)
  opaque
  ensures setContains(s, b)
{
  s := setInsert(s, b)
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
var s: Set<Box<int>> := setEmpty()
procedure containsBoxWithoutInsert(b: Box<int>)
  opaque
  ensures setContains(s, b)
//        ^^^^^^^^^^^^^^^^^ error: postcondition does not hold
{
  check 1 == 1
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## Declared global effects on a BODILESS procedure

`reads`/`writes` on an opaque spec declare the global effects of a procedure with no body.
Effects are otherwise inferred from statements, and a bodiless procedure has none, so the
declaration is the only evidence — the role `modifies` plays for the heap. Whether the
declaration is ACCEPTED is a resolution question and lives in
`Resolution/GlobalVarTests.lean`; whether it carries the right facts to the caller is this
one, and only verification can answer it.

`writes g` makes the procedure a global writer, so `g` is threaded as an inout and the
caller's knowledge of `g` is replaced by what the postcondition states. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure setsGTo7()
  opaque
  ensures g == 7
  writes g;
procedure callerSees()
  opaque
{
  setsGTo7();
  check g == 7
};
#end

/-! `reads g` threads `g` as a plain input, and a postcondition may relate the result
    to it. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure echoesG() returns (r: int)
  opaque
  ensures r == g
  reads g;
procedure callerReads()
  opaque
{
  var v: int := echoesG();
  check v == g
};
#end

/-! Without a postcondition the caller's prior knowledge of `g` is correctly
    invalidated: the declared write alone says the value may change. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure clobbersG()
  opaque
  writes g;
procedure callerCannotAssume()
  opaque
{
  var before: int := g;
  clobbersG();
  check g == before
//^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-! ## A global writer may be called inside `assert` and `assume` conditions.
    The call's result and its write to `g` are both observed afterwards. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure setG(v: int) returns (r: int)
  opaque
  ensures g == v && r == v
{
  g := v;
  r := v
};
procedure assertCallsOpaque() opaque {
  g := 0;
  check setG(5) == 5;
  check g == 5
};
procedure assertCallsOpaqueWrongResult() opaque {
  g := 0;
  check setG(5) == 6
//^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
procedure assertCallsOpaqueStaleGlobal() opaque {
  g := 0;
  check setG(5) == 5;
  check g == 0
//^^^^^^^^^^^^ error: assertion does not hold
};
procedure assumeCallsOpaque() opaque {
  g := 0;
  assume setG(5) == 5;
  check g == 5
};
procedure assumeCallsOpaqueStaleGlobal() opaque {
  g := 0;
  assume setG(5) == 5;
  check g == 0
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L17 error: assertion does not hold
// current cortex-verify: missing L23 error: assertion does not hold
// current cortex-verify: missing L34 error: assertion does not hold
// current cortex-verify: extra L17 error: assertion could not be proved
// current cortex-verify: extra L23 error: assertion could not be proved
// current cortex-verify: extra L34 error: assertion could not be proved
#end

/-! The same holds for a transparent global writer. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure incG() returns (r: int) {
  g := g + 1;
  return g
};
procedure assertCallsTransparent() opaque {
  g := 3;
  check incG() == 4;
  check g == 4
};
procedure assertCallsTransparentWrongResult() opaque {
  g := 3;
  check incG() == 3
//^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
procedure assertCallsTransparentStaleGlobal() opaque {
  g := 3;
  check incG() == 4;
  check g == 3
//^^^^^^^^^^^^ error: assertion does not hold
};
procedure assumeCallsTransparent() opaque {
  g := 3;
  assume incG() == 4;
  check g == 4
};
procedure assumeCallsTransparentStaleGlobal() opaque {
  g := 3;
  assume incG() == 4;
  check g == 3
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L14 error: assertion does not hold
// current cortex-verify: missing L20 error: assertion does not hold
// current cortex-verify: missing L31 error: assertion does not hold
// current cortex-verify: extra L9 error: assertion could not be proved
// current cortex-verify: extra L10 error: assertion could not be proved
// current cortex-verify: extra L14 error: assertion could not be proved
// current cortex-verify: extra L19 error: assertion could not be proved
// current cortex-verify: extra L20 error: assertion could not be proved
// current cortex-verify: extra L26 error: assertion could not be proved
// current cortex-verify: extra L31 error: assertion could not be proved
#end

/-! A heap writer is a global writer too and follows the same rule. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite C { var f: int }
procedure bump(c: C) returns (r: int)
  opaque
  ensures r == 1 && c#f == 1
  modifies c
{
  c#f := 1;
  r := 1
};
procedure assertCallsHeapWriter(c: C) opaque modifies c {
  c#f := 0;
  check bump(c) == 1;
  check c#f == 1
};
procedure assertCallsHeapWriterWrongResult(c: C) opaque modifies c {
  check bump(c) == 2
//^^^^^^^^^^^^^^^^^^ error: assertion could not be proved
};
procedure assertCallsHeapWriterStaleField(c: C) opaque modifies c {
  c#f := 0;
  check bump(c) == 1;
  check c#f == 0
//^^^^^^^^^^^^^^ error: assertion could not be proved
};
procedure assumeCallsHeapWriter(c: C) opaque modifies c {
  c#f := 0;
  assume bump(c) == 1;
  check c#f == 1
};
procedure assumeCallsHeapWriterStaleField(c: C) opaque modifies c {
  c#f := 0;
  assume bump(c) == 1;
  check c#f == 0
//^^^^^^^^^^^^^^ error: assertion could not be proved
};
#end

/-! The write inside an `assert` or `assume` condition is kept when the condition sits in
    a transparent body, so a caller sees it through the body's function copy. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
var g: int := 0
procedure bumpG() returns (r: bool) { g := g + 1; r := true };
procedure assertsBump() returns (r: int) { check bumpG(); r := 0 };
procedure assumesBump() returns (r: int) { assume bumpG(); r := 0 };
procedure callerSeesAssertWrite() opaque {
  g := 0;
  var x: int := assertsBump();
  check g == 1
};
procedure callerSeesAssertWriteStale() opaque {
  g := 0;
  var x: int := assertsBump();
  check g == 0
//^^^^^^^^^^^^ error: assertion does not hold
};
procedure callerSeesAssumeWrite() opaque {
  g := 0;
  var x: int := assumesBump();
  check g == 1
};
procedure callerSeesAssumeWriteStale() opaque {
  g := 0;
  var x: int := assumesBump();
  check g == 0
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L14 error: assertion does not hold
// current cortex-verify: missing L25 error: assertion does not hold
// current cortex-verify: extra L4 error: assertion could not be proved
// current cortex-verify: extra L9 error: assertion could not be proved
// current cortex-verify: extra L14 error: assertion could not be proved
// current cortex-verify: extra L20 error: assertion could not be proved
// current cortex-verify: extra L25 error: assertion could not be proved
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Cell { var v: int }
procedure setV(c: Cell) returns (r: bool) { c#v := 7; r := true };
procedure assertsSet(c: Cell) returns (r: int) { check setV(c); r := 0 };
procedure callerSeesHeapWrite(c: Cell) opaque modifies c {
  c#v := 0;
  var x: int := assertsSet(c);
  check c#v == 7
};
procedure callerSeesHeapWriteStale(c: Cell) opaque modifies c {
  c#v := 0;
  var x: int := assertsSet(c);
  check c#v == 0
//^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L13 error: assertion does not hold
// current cortex-verify: extra L4 error: assertion could not be proved
// current cortex-verify: extra L8 error: assertion could not be proved
// current cortex-verify: extra L13 error: assertion could not be proved
#end
