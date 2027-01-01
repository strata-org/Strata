/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Implementation
import StrataCortex.Implementation.Pipeline
import StrataCortex.Implementation.Interpret
import StrataCortex.Tests.Util.TestCortex
import StrataCortex.Implementation.Cli
import StrataLaurel.Tests.Util.TestLaurel

/-! # `old` in the input languages

Laurel's `old(e)` becomes the location `stateAt e entry` in the conditions of postconditions,
`assert`s, `assume`s and loop invariants, and is refused elsewhere.
Laurel and wire programs that use `old` run on the interpreter. The wire format's translation is
tested in `CortexWire`. -/

open Strata Cortex.Wire
open Cortex.TestCortex (at_ blk pp)

namespace Cortex.OldTest

/-! ## Laurel -/

open Strata.Laurel

def parse (source : String) : IO LaurelProgram :=
  Strata.parseLaurelText "<cortex-old-test>" source

/-- The conditions of the postconditions and of the `assert`s of each procedure of the Cortex
translation of `source`, or the errors. -/
def laurelConds (source : String) : IO Unit := do
  match Cortex.toCortex {} (← parse source) with
  | (none, ms) =>
    for m in ms.filter (·.kind != .warning) do IO.println s!"error: {m.message}"
  | (some p, _) =>
    for q in p.procedures do
      for e in q.ensures do IO.println s!"{q.name} ensures {pp e.cond}"
      for b in q.body.toList do
        for (_, blk) in b.cfg.blocks do
          for c in blk.cmds do
            if let .cmd (.check _ e _) := c then IO.println s!"{q.name} asserts {pp e}"

/--
info: p ensures (y == Int.Mul((x)@entry)(2))
p asserts (x == (x)@entry)
-/
#guard_msgs in
#eval laurelConds "
procedure p(x: int) returns (y: int)
  opaque
  ensures y == old(x) * 2
{
    check x == old(x);
    y := x * 2
};
"

/-- info: p asserts ((Int.Add(x)(a))@entry == ((x)@entry)@entry) -/
#guard_msgs in
#eval laurelConds "
procedure p(x: int, a: int)
  opaque
{
    check old(x + a) == old(old(x))
};
"

/-- info: error: Cortex does not support old outside the conditions of postconditions, asserts, assumes and loop invariants -/
#guard_msgs in
#eval laurelConds "
procedure p(x: int) returns (y: int)
  opaque
{
    y := old(x)
};
"

/-- The messages of translating `source` to Core. -/
def laurelCore (source : String) : IO Unit := do
  for m in (Cortex.translate {} (← parse source)).2.filter (·.kind != .warning) do
    IO.println s!"error: {m.message}"

/-! Names starting with `@` are reserved: the semantics binds the values at a snapshot label under
such names. An escaped identifier can spell one, and the route to Core refuses it. -/
/--
info: error: Cortex lowering failed: ReservedNames: the program names '@x': names starting with '@' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval laurelCore "
procedure p(«@x»: int)
  opaque
{
    check «@x» == «@x»
};
"

/-! Names starting with `old ` are reserved for the entry values the checks read: the route to
Core refuses a local so named, here one that the cleanup keeps. -/
/--
info: error: Cortex lowering failed: ReservedNames: the program declares the variable 'old x': names starting with 'old ' are reserved for the entry values that the checks read
-/
#guard_msgs in
#eval laurelCore "
procedure p(x: int)
  opaque
{
    var «old x»: int := x + 1;
    check «old x» > x
};
"

/-! A name with the prefix `old` but not `old `, and `old(x)` in a postcondition, are accepted. -/
#guard_msgs in
#eval laurelCore "
procedure p(x: int) returns (y: int)
  opaque
  ensures y == old(x) + 1
{
    var «older»: int := x;
    y := «older» + 1
};
"

-- Laurel's resolution refuses `old` in a precondition.
/-- info: error: `old(...)` is not allowed in a precondition: it is already evaluated in the pre-state -/
#guard_msgs in
#eval laurelConds "
procedure p(x: int)
  requires old(x) > 0
  opaque
{
    check true
};
"


/-- The failed goals of verifying `core`, each with its property summary and prefixed by `name`, or
`all goals pass`. -/
def verifyCore (name : String) (core : Core.Program) : IO Unit := do
  let options : Core.VerifyOptions :=
    { Core.VerifyOptions.default with vcgen := .symexec .default, verbose := .quiet }
  let results ← IO.FS.withTempDir fun dir => do
    match ← (Core.verify core dir options).toBaseIO with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{e}")
  let failed := results.filter (!·.isSuccess)
  if failed.isEmpty then IO.println s!"{name}: all goals pass"
  for r in failed do
    IO.println s!"{name}: {(Imperative.MetaData.getPropertySummary r.obligation.metadata).getD
      r.obligation.label} {r.formatOutcome}"

/-- The failed goals of verifying the Core program of `source` on the route `Cortex.translate`
and on the route of the CLI (`laurelToCortexForCore`, then `toCoreProgram`), each with its
property summary, or `all goals pass`. -/
def verifyRoutesOf (program : LaurelProgram) : IO Unit := do
  let viaCli : Except String Core.Program := do
    let (m, _) ← Cortex.laurelToCortexForCore program
    Cortex.toCoreProgram m
  let routes : List (String × Except String Core.Program) :=
    [("translate", match Cortex.translate {} program with
      | (some c, _) => .ok c
      | (none, ms) => .error (ms.map (·.message) |> String.intercalate "; ")),
     ("cli", viaCli)]
  for (name, core?) in routes do
    match core? with
    | .error e => IO.println s!"{name}: error: {e}"
    | .ok core => verifyCore name core

/-- `verifyRoutesOf` on the Laurel program `source`. -/
def verifyRoutes (source : String) : IO Unit := do verifyRoutesOf (← parse source)

/-- A procedure `pos` with the precondition `n > 0`, and a procedure `set` with the precondition
`pre` whose postcondition calls `pos` on the global `g` under `old`, and which sets `g` to `b`;
`main` sets `g` to `a` and calls `set`. -/
def oldCall (pre : String) (a b : Nat) : String := s!"
var g: int := 0
procedure pos(n: int) returns (r: int)
  requires n > 0
\{
  return n
};
procedure set()
  requires {pre}
  opaque
  ensures old(pos(g)) == old(g)
\{
  g := {b}
};
procedure main() opaque
\{
  g := {a};
  set()
};
"

/-! The precondition of a call under `old` in a postcondition is checked in the state `old`
reads: `old(g) > 0`. Here `g` is positive at entry and 0 at the return, so the check holds. -/
/--
info: translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval verifyRoutes (oldCall "g > 0" 1 0)

/-! Here `g` is at most 0 at entry and 1 at the return, so the check fails. -/
/--
info: translate: precondition of a call in a contract ❌ fail
cli: precondition of a call in a contract ❌ fail
-/
#guard_msgs in
#eval verifyRoutes (oldCall "g <= 0" 0 1)

/-! Only the calls under the `old` have their preconditions checked at entry: `pos(g)` outside
it is checked at the return, where `g` is 0. -/
/--
info: translate: precondition of a call in a contract ❌ fail
cli: precondition of a call in a contract ❌ fail
-/
#guard_msgs in
#eval verifyRoutes ((oldCall "g > 0" 1 0).replace "ensures old(pos(g)) == old(g)"
  "ensures old(pos(g)) + pos(g) == old(g) + g")

/-! On the route to Core, `EntryReads` removes the time binders of postconditions that read
variables at `entry`: `old(x)` of an in-out parameter `x` becomes the read of `old x`, of an input
`x` that is no output the read of `x`, and of a global `g` the read of `old g`. -/
/--
info: translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval verifyRoutes "
var g: int := 0
procedure bump(x: int) returns (x: int)
  opaque
  ensures x == old(x) + 1
{
  x := x + 1
};
procedure plus(x: int) returns (r: int)
  opaque
  ensures r == old(x) + 1
{
  r := x + 1
};
procedure incr()
  opaque
  ensures g == old(g) + 1
{
  g := g + 1
};
procedure main()
  opaque
{
  var y: int := bump(3);
  check y == 4;
  y := plus(y);
  check y == 5;
  var before: int := g;
  incr();
  check g == before + 1
};
"

/--
info: translate: postcondition ❌ fail
cli: postcondition ❌ fail
-/
#guard_msgs in
#eval verifyRoutes "
procedure bump(x: int) returns (x: int)
  opaque
  ensures x == old(x)
{
  x := x + 1
};
"

/-- The warnings of the two routes to Core on `source`, and whether each gives a Core program. -/
def routeWarnings (source : String) : IO Unit := do
  let program ← parse source
  let (core?, ms) := Cortex.translate {} program
  for m in ms.filter (·.kind == .warning) do IO.println s!"translate: warning: {m.message}"
  IO.println s!"translate: {if core?.isSome then "core ok" else "no core"}"
  match Cortex.laurelToCortexForCore program with
  | .error e => IO.println s!"cli: error: {e}"
  | .ok (m, ws) =>
    for w in ws do IO.println s!"cli: warning: {w}"
    match Cortex.toCoreProgram m with
    | .ok _ => IO.println "cli: core ok"
    | .error e => IO.println s!"cli: error: {e}"

/-- `bump` has a free postcondition that reads a field at `entry`, which keeps its time binder,
and `plus` one that reads an input at `entry`, which `EntryReads` rewrites. -/
def freeOld : String := "
composite Counter { var count: int }
procedure bump(c: Counter)
  opaque
  free ensures c#count == old(c#count) + 1
  modifies *
{
  c#count := c#count + 1
};
procedure plus(x: int) returns (r: int)
  opaque
  free ensures r == old(x) + 1
{
  r := x + 1
};
procedure main()
  opaque
  modifies *
{
  var c: Counter := new Counter;
  bump(c);
  var y: int := plus(3);
  check y == 4
};
"

/-! On both routes to Core from Laurel, a free postcondition that keeps a time binder once
rewritten (`EntryReads.flatPost`) is dropped, with a warning (`EntryReads.dropFreeTimed`): it is
only assumed, at a call that takes the contract. The free postcondition of `plus` stays, and the
assertion in `main` holds by it. -/
/--
info: translate: warning: `old(...)` has no effect: the enclosing procedure does not modify the heap
translate: warning: procedure bump: the free postcondition ensures_0 reads an earlier state that the route to Core does not lower, and is dropped; a call no longer assumes it
translate: core ok
cli: warning: procedure bump: the free postcondition ensures_0 reads an earlier state that the route to Core does not lower, and is dropped; a call no longer assumes it
cli: core ok
translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval do routeWarnings freeOld; verifyRoutes freeOld

/-- A procedure `sum` whose loop invariant reads the entry value of its in-out parameter `s`, and
an entry procedure that calls it. -/
def sumOld : String := "
procedure sum(s: int, n: int) returns (s: int)
  requires n >= 0
  opaque
{
  var i: int := 0;
  while(i < n)
    invariant i <= n && s == old(s) + i
  {
    s := s + 1;
    i := i + 1
  }
};
procedure main() entry opaque
{
  var s: int := 1;
  s := sum(s, 2)
};
"

/-! `old` of an in-out parameter in a loop invariant: the invariant reads the entry value of `s`,
the variable `old s` of Core's procedure, which binds the entry value of an in-out parameter. -/
/--
info: translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval verifyRoutes sumOld

/-! With `old(s) + i + 1` the invariant fails at the loop's entry. -/
/--
info: translate: $__cfgLoopElimAssert_entry_$loop_head$0_0 ❌ fail
cli: $__cfgLoopElimAssert_entry_$loop_head$0_0 ❌ fail
-/
#guard_msgs in
#eval verifyRoutes (sumOld.replace "old(s) + i" "old(s) + i + 1")

/-! A precondition that quantifies over a class and reads a field of the bound object, in a
procedure that allocates: `LowerDynamic` lowers the `$fromDynamic` of the read under the binder,
so Core types the precondition. The quantifier ranges over the objects of `C` allocated at entry:
`HeapExplicit` guards its body with `Heap.allocated` and the tag of `C`, so the
precondition covers no object `new` allocates later, and the assertion does not hold. Both routes
give `❓ unknown`, not `❌ fail`: the solver answers unknown on the negated goal under the
quantified precondition rather than giving a model, a solver limit. -/
/--
info: translate: assert_2 ❓ unknown
cli: assert_2 ❓ unknown
-/
#guard_msgs in
#eval verifyRoutes "
composite C { var f: int }
procedure preStateOnly()
  requires forall(o: C) => o#f > 0
  opaque
  modifies *
{
  var c: C := new C;
  check c#f > 0
};
"

/-- `fresh` returns a new `Node` and promises that no `Node` allocated at entry is it: the
quantifier under `old` ranges over the objects of the entry heap. `EntryReads` keeps the time
binder (`LocExpr.flatAt`) rather than reading the quantifier over the current heap, where it is
false; `HeapExplicit` guards the quantifier with `Heap.allocated($heap, o)` and the tag of `Node`,
and `LowerOld` reads that guard at entry, `old $heap`. Both routes prove the postcondition. -/
def freshNode : String := "
composite Node { var v: int }
procedure fresh() returns (n: Node)
  opaque
  ensures old(forall(o: Node) => !(o == n))
  modifies *
{
  n := new Node
};
"

/--
info: translate: core ok
cli: core ok
translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval do routeWarnings freshNode; verifyRoutes freshNode
/-! ## On the interpreter -/

open StrataTest.Util

/-- Runs the entry procedure `name` of the Laurel program `block` on the interpreter. -/
def runEntry (name : String) (block : StrataDDM.SourcedProgram) : IO Unit := do
  match Cortex.Cli.selectLaurelEntry (← translateLaurel block.program) name with
  | .error msg => IO.println s!"rejected: {msg}"
  | .ok (program, target) =>
    match Cortex.interpretEntries program with
    | .error msg => IO.println s!"error: {msg}"
    | .ok outcome =>
      IO.println s!"{target}: diagnostics {outcome.diagnostics.map (·.message)}, \
        errors {outcome.errors}"

/-- `runEntry`, then the failed goals of verifying the Core program of `block` on both routes to
Core (`verifyRoutesOf`). -/
def runEntryRoutes (name : String) (block : StrataDDM.SourcedProgram) : IO Unit := do
  runEntry name block
  verifyRoutesOf (← translateLaurel block.program)

/--
info: good: diagnostics #[], errors #[]
translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval runEntryRoutes "good" <|
#strata
program Laurel;
procedure bump(x: int) returns (x: int)
  opaque
  ensures x == old(x) + 1
{
  x := x + 1
};
procedure good()
  opaque
{
  var y: int := 3;
  y := bump(y);
  check y == 4
};
#end

/--
info: bad: diagnostics #[postcondition does not hold], errors #[]
translate: postcondition ❌ fail
cli: postcondition ❌ fail
-/
#guard_msgs in
#eval runEntryRoutes "bad" <|
#strata
program Laurel;
procedure bump(x: int) returns (x: int)
  opaque
  ensures x == old(x) + 2
{
  x := x + 1
};
procedure bad()
  opaque
{
  var y: int := 3;
  y := bump(y)
};
#end

/--
info: second: diagnostics #[postcondition does not hold], errors #[]
translate: postcondition ❌ fail
translate: postcondition ❌ fail
cli: postcondition ❌ fail
cli: postcondition ❌ fail
-/
#guard_msgs in
#eval runEntryRoutes "second" <|
#strata
program Laurel;
procedure bump(x: int) returns (x: int)
  opaque
  ensures x > 0
  ensures x == old(x) + 2
{
  x := x + 1
};
procedure second()
  opaque
{
  var y: int := 3;
  y := bump(y)
};
#end

/--
info: nested: diagnostics #[], errors #[]
translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval runEntryRoutes "nested" <|
#strata
program Laurel;
procedure bump(x: int) returns (x: int)
  opaque
  ensures x == old(x) + 1
{
  x := x + 1
};
procedure twice(x: int) returns (x: int)
  opaque
  ensures x == old(x) + 2
{
  x := bump(x);
  x := bump(x)
};
procedure nested()
  opaque
{
  var y: int := 3;
  y := twice(y);
  check y == 5
};
#end

/--
info: nestedScaled: diagnostics #[], errors #[]
translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval runEntryRoutes "nestedScaled" <|
#strata
program Laurel;
procedure inner(x: int) returns (x: int)
  opaque
  ensures x == old(x) * 2
{
  x := x * 2
};
procedure outer(x: int) returns (x: int)
  opaque
  ensures x == old(x) * 2 + 1
{
  x := inner(x);
  x := x + 1
};
procedure nestedScaled()
  opaque
{
  var y: int := 5;
  y := outer(y);
  check y == 11
};
#end

/--
info: viaGlobalGood: diagnostics #[], errors #[]
translate: assert_1 ❓ unknown
cli: assert_1 ❓ unknown
-/
#guard_msgs in
#eval runEntryRoutes "viaGlobalGood" <|
#strata
program Laurel;
var counter: int := 0
procedure incr() opaque
  ensures counter == old(counter) + 1
{
  counter := counter + 1
};
procedure viaGlobalGood()
  opaque
{
  incr();
  incr();
  check counter == 2
};
#end

/--
info: viaGlobalBad: diagnostics #[postcondition does not hold], errors #[]
translate: postcondition ❌ fail
cli: postcondition ❌ fail
-/
#guard_msgs in
#eval runEntryRoutes "viaGlobalBad" <|
#strata
program Laurel;
var counter: int := 0
procedure incr() opaque
  ensures counter == old(counter)
{
  counter := counter + 1
};
procedure viaGlobalBad()
  opaque
{
  incr()
};
#end

-- An input before and after an assignment to it.
/--
info: inputs: diagnostics #[assertion does not hold], errors #[]
translate: assert_2 ❌ fail
cli: assert_2 ❌ fail
-/
#guard_msgs in
#eval runEntryRoutes "inputs" <|
#strata
program Laurel;
procedure bump(x: int) returns (x: int)
  opaque
{
  check x == old(x);
  x := x + 1;
  check x == old(x) + 1;
  check x == old(x)
};
procedure inputs()
  opaque
{
  var y: int := 3;
  y := bump(y)
};
#end

-- A doubled input and `old` of a sum.
/--
info: laurel: diagnostics #[], errors #[]
translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval runEntryRoutes "laurel" <|
#strata
program Laurel;
procedure double(x: int, a: int) returns (x: int)
  opaque
  ensures x == old(x) * 2
  ensures old(x + a) == x - old(x) + a
{
  x := x * 2
};
procedure laurel()
  opaque
{
  var y: int := 3;
  y := double(y, 1)
};
#end

/-! ### Fields -/

/--
info: fields: diagnostics #[postcondition does not hold], errors #[]
translate: error: Cortex does not support the frame of procedure 'incr'
cli: postcondition ❓ unknown
-/
#guard_msgs in
#eval runEntryRoutes "fields" <|
#strata
program Laurel;
composite Counter { var count: int }
procedure incr(c: Counter)
  opaque
  ensures c#count == old(c#count) + 1
  ensures c#count == old(c#count)
  modifies c
{
  c#count := c#count + 1
};
procedure fields()
  opaque
  modifies *
{
  var c: Counter := new Counter;
  c#count := 1;
  incr(c)
};
#end

-- `assume old(c#count) > 0`, then an assertion that uses it.
/--
info: assumed: diagnostics #[assertion does not hold], errors #[]
translate: error: Cortex does not support the frame of procedure 'check'
cli: assert_5 ❓ unknown
-/
#guard_msgs in
#eval runEntryRoutes "assumed" <|
#strata
program Laurel;
composite Counter { var count: int }
procedure |check|(c: Counter)
  opaque
  modifies c
{
  assume old(c#count) > 0;
  check c#count > 0;
  c#count := 0;
  check old(c#count) > 0;
  check c#count > 0
};
procedure assumed()
  opaque
  modifies *
{
  var c: Counter := new Counter;
  c#count := 1;
  |check|(c)
};
#end

/-! ### Arrays -/

/--
info: arrays: diagnostics #[assertion does not hold], errors #[]
translate: error: Cortex lowering failed: ConcretizeHeapApi: Cortex array types are not lowered to Core
cli: error: ConcretizeHeapApi: Cortex array types are not lowered to Core
-/
#guard_msgs in
#eval runEntryRoutes "arrays" <|
#strata
program Laurel;
composite Holder { var f: Array<int> }
procedure keep(a: Array<int>, h: Holder, n: int)
  opaque
  modifies *
{
  a[0] := a[0];
  check forall(k: int) => 0 <= k && k < n ==> a[k] == old(a[k]);
  check forall(k: int) => 0 <= k && k < n ==> h#f[k] == old(h#f[k]);
  a[1] := a[1] + 1;
  check forall(k: int) => 0 <= k && k < n ==> a[k] == old(a[k])
};
procedure arrays()
  opaque
  modifies *
{
  var a: Array<int> := new Array<int>(2);
  a[0] := 5;
  a[1] := 0;
  var h: Holder := new Holder;
  h#f := a;
  keep(a, h, 2)
};
#end

-- `a[i]` after a write to `a[i]` and to `a[j]`; `old(a[k])` reads the current `k`.
/--
info: elements: diagnostics #[assertion does not hold], errors #[]
translate: error: Cortex lowering failed: ConcretizeHeapApi: Cortex array types are not lowered to Core
cli: error: ConcretizeHeapApi: Cortex array types are not lowered to Core
-/
#guard_msgs in
#eval runEntryRoutes "elements" <|
#strata
program Laurel;
procedure write(a: Array<int>, i: int, j: int)
  opaque
  modifies *
{
  a[j] := 7;
  check a[i] == old(a[i]);
  a[i] := 7;
  check a[i] == old(a[i]);
  var k: int := 0;
  k := 1;
  check old(a[k]) == 0
};
procedure elements()
  opaque
  modifies *
{
  var a: Array<int> := new Array<int>(2);
  a[0] := 5;
  a[1] := 0;
  write(a, 0, 1)
};
#end

/-! ### Loop invariants -/

/--
info: loops: diagnostics #[loop invariant does not hold], errors #[]
translate: $__cfgLoopElimAssert_entry_$loop_head$4_0 ❓ unknown
cli: $__cfgLoopElimAssert_entry_$loop_head$4_0 ❓ unknown
-/
#guard_msgs in
#eval runEntryRoutes "loops" <|
#strata
program Laurel;
procedure sum(s: int, n: int) returns (s: int)
  requires n >= 0
  opaque
{
  var i: int := 0;
  while(i < n) invariant i <= n && s == old(s) + i {
    s := s + 1;
    i := i + 1
  };
  while(i > 0) invariant s == old(s) {
    i := i - 1
  }
};
procedure loops()
  opaque
{
  var s: int := 1;
  s := sum(s, 2)
};
#end

/-! ### Functions -/

/--
info: functions: diagnostics #[postcondition does not hold], errors #[(functions?entry, an assertion could not be evaluated)]
translate: error: Cortex does not support the frame of procedure 'bump'
cli: postcondition ❓ unknown
cli: postcondition ❓ unknown
-/
#guard_msgs in
#eval runEntryRoutes "functions" <|
#strata
program Laurel;
composite Counter { var count: int }
procedure f(x: int): int { x + 1 };
procedure g(x: int, y: int): int { x + y };
procedure len(c: Counter): int { c#count };
procedure len2(c: Counter): int { len(c) + 1 };
procedure bump(x: int, c: Counter, d: Counter) returns (x: int)
  opaque
  ensures old(f(x)) == f(old(x))
  ensures forall(y: int) => old(g(x, y)) == g(old(x), y)
  ensures old(len(c)) == len(c)
  ensures old(len(d)) == len(d)
  ensures old(len2(c)) == old(c#count) + 1
  modifies c
{
  x := x + 1;
  c#count := c#count + 1
};
procedure functions()
  opaque
  modifies *
{
  var c: Counter := new Counter;
  c#count := 1;
  var d: Counter := new Counter;
  d#count := 1;
  var y: int := 3;
  y := bump(y, c, d)
};
#end

-- A bounded quantifier splits its block into a loop (`stampBody`); the handler of the `try`
-- covers the blocks split off, so the exception `f` throws after it is caught.
/--
info: caught: diagnostics #[], errors #[]
translate: assert_14 ❓ unknown
cli: assert_14 ❓ unknown
-/
#guard_msgs in
#eval runEntryRoutes "caught" <|
#strata
program Laurel;
composite Exn { var code: int }
procedure f() throws (e: Exn)
  opaque
  modifies *
{
  var ex: Exn := new Exn;
  ex#code := 3;
  throw ex
};
procedure caught()
  opaque
  modifies *
{
  var hit: int := 0;
  try {
    check forall(k: int) => 0 <= k && k < 3 ==> k >= 0;
    f()
  } catch e {
    hit := 1
  };
  check hit == 1
};
#end

/-- Runs the entry procedure `name` of the Laurel program `source` on the interpreter. -/
def runSource (name source : String) : IO Unit := do
  match Cortex.Cli.selectLaurelEntry (← parse source) name with
  | .error msg => IO.println s!"rejected: {msg}"
  | .ok (program, target) =>
    match Cortex.interpretEntries program with
    | .error msg => IO.println s!"error: {msg}"
    | .ok outcome =>
      IO.println s!"{target}: diagnostics {outcome.diagnostics.map (·.message)}, \
        errors {outcome.errors}"

/-- A program whose entry `caught` runs the check `check` in a `try` block, over the array `a` of
length 1 and `i` = 5, and then calls `f`, which throws; the handler sets `hit`. -/
def caughtAfter (check : String) : String := s!"
composite Exn \{ var code: int }
procedure f() throws (e: Exn)
  opaque
  modifies *
\{
  var ex: Exn := new Exn;
  ex#code := 3;
  throw ex
};
procedure caught()
  opaque
  modifies *
\{
  var a: Array<int> := new Array<int>(1);
  var i: int := 5;
  var hit: int := 0;
  try \{
    check {check};
    f()
  } catch e \{
    hit := 1
  };
  check hit == 1
};
"

-- A check whose later operand reads the heap splits its block into a branch (`stampBody`), for
-- each form `guarded?` splits; the handler of the `try` covers the blocks split off, so the
-- exception `f` throws after the check is caught. The guard keeps the read `a[i]` of an index
-- out of bounds from running.
/--
info: caught: diagnostics #[], errors #[]
caught: diagnostics #[], errors #[]
caught: diagnostics #[], errors #[]
caught: diagnostics #[], errors #[]
caught: diagnostics #[], errors #[]
-/
#guard_msgs in
#eval do
  for check in ["i < 1 ==> a[i] == 0", "(if i < 1 then a[i] == 0 else true)",
      "i == 5 && a[0] == 0", "i >= 1 || a[i] == 0", "!(i < 1 && a[i] == 0)"] do
    runSource "caught" (caughtAfter check)

/-! ### The wire format -/

open Cortex.TestCortex (interpret)

/-- An entry procedure `main` that runs `cmds` and calls `p`, whose body is `body` and whose
postconditions are `posts`, with the global `g` and the composite `C` of field `f`. -/
def withCallee (cmds body : List Cmd) (posts : List Wire.Postcondition := [])
    (mainPosts : List Wire.Postcondition := []) : Wire.Program :=
  { composites := [{ name := "C", extending := [], fields := [{ name := "f", ty := .int }] }],
    constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 0 }],
    procedures := [
      { name := "p", inputs := [{ name := "c", ty := .named "C" }], outputs := [], throws := none,
        requires := [], entry := false, source := at_ 1, ensures := posts,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" body (.finish (at_ 2))] } },
      { name := "main", inputs := [], outputs := [{ name := "r", ty := .int }], throws := none,
        requires := [], entry := true, source := at_ 3, ensures := mainPosts,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" (cmds ++ [.call [] "p" [.var "c"] (at_ 4)]) (.finish (at_ 5))] } }] }

def post (n : Nat) (e : Wire.Expr) : Wire.Postcondition :=
  { label := s!"post{n}", cond := e, summary := none, source := at_ (10 + n) }

def plus1 (e : Wire.Expr) : Wire.Expr := .op "Int.Add" [e, .int 1]

/-! On the route to Core, `EntryReads` turns `old g` of a global in a postcondition back into the
read of the variable `old g`, which the store of a postcondition binds to the entry value. -/

/-- A procedure `ext` that increments the global `g`, with the postconditions `posts`, and an entry
procedure `main` that asserts `true`. -/
def extProgram (posts : List Wire.Postcondition) : Wire.Program :=
  { composites := [], constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 0 }],
    procedures := [
      { name := "ext", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 1, ensures := posts,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "g" (some (plus1 (.var "g"))) (at_ 2)] (.finish (at_ 3))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 4,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.assert "a" (.bool true) none (at_ 5)] (.finish (at_ 6))] } }] }

/-- `core ok` when `checkWire` accepts `p`, the error otherwise. -/
def checkWireMsg (p : Wire.Program) : IO Unit :=
  match Cortex.checkWire p with
  | .error e => IO.println s!"error: {e}"
  | .ok _ => IO.println "core ok"

/-- info: core ok -/
#guard_msgs in
#eval checkWireMsg (extProgram [post 1 (.eq (.var "g") (plus1 (.var "old g")))])

/-- A program whose entry `main` catches the exception `q` throws in a handler with the binder
`b`. -/
meta def catchInto (b : String) : Wire.Program :=
  { composites := [{ name := "Exn", extending := [], fields := [] }],
    constrained := [], globals := [],
    procedures := [
      { name := "q", inputs := [], outputs := [], throws := some "Exn", requires := [],
        entry := false, source := at_ 1,
        body := some {
          entry := "q0"
          handlers := []
          blocks := [blk "q0" [.init "x" (.named "Exn") none (at_ 2), .new "x" "Exn" (at_ 2),
            .throw (.var "x") none (at_ 3)] (.finish (at_ 4))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 5,
        body := some {
          entry := "b0"
          handlers := [
            { covered := ["b0"], catchType := some "Exn", binder := b, target := "caught",
              source := at_ 6 }]
          blocks := [
            blk "b0" [.init b (.named "Exn") none (at_ 7), .call [] "q" [] (at_ 8)] (.finish (at_ 9)),
            blk "caught" [.assert "t" (.bool true) none (at_ 10)]
              (.finish (at_ 11))] } }] }

/-! The route to Core refuses a handler binder named with the prefix `old `, and accepts the same
program with the binder `e`. -/
/--
info: error: Cortex lowering failed: ReservedNames: the program declares the variable 'old e': names starting with 'old ' are reserved for the entry values that the checks read
-/
#guard_msgs in
#eval checkWireMsg (catchInto "old e")

/-- info: core ok -/
#guard_msgs in
#eval checkWireMsg (catchInto "e")

/-! Names starting with `$Stamp` are reserved: the type checker's elaboration of time binders
declares the datatype `$Stamp`. The route to Core refuses a program that declares a type with
that prefix, here `$StampLabel`. -/
/--
info: error: Cortex lowering failed: ReservedNames: the program names '$StampLabel': names starting with '$Stamp' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval checkWireMsg { extProgram [] with
  composites := [{ name := "$StampLabel", extending := [], fields := [] }] }

/-- info: core ok -/
#guard_msgs in
#eval checkWireMsg (extProgram [post 1 (.eq (.var "g") (plus1 (.old (.var "g"))))])

/-- The failed goals of verifying the Core program of the wire program `p`, or the error. -/
def verifyWire (p : Wire.Program) : IO Unit :=
  match Cortex.wireToCortex p >>= Cortex.toCoreProgram with
  | .error e => IO.println s!"error: {e}"
  | .ok core => verifyCore "wire" core

/-- A program with the global `g`, the procedure `ext` that increments `g`, a procedure `frame`
that does not touch `g`, and a procedure `wrap` that calls `ext`, with the postconditions
`framePosts` and `wrapPosts`. Neither body reads `g`, and a call passes `g` to both. -/
def framesProgram (framePosts wrapPosts : List Wire.Postcondition) : Wire.Program :=
  { composites := [], constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 0 }],
    procedures := [
      { name := "ext", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 1, ensures := [post 1 (.eq (.var "g") (plus1 (.old (.var "g"))))],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "g" (some (plus1 (.var "g"))) (at_ 2)] (.finish (at_ 3))] } },
      { name := "frame", inputs := [], outputs := [], throws := none, requires := [],
        entry := false, source := at_ 4, ensures := framePosts,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.assert "a" (.bool true) none (at_ 5)] (.finish (at_ 6))] } },
      { name := "wrap", inputs := [], outputs := [], throws := none, requires := [],
        entry := false, source := at_ 7, ensures := wrapPosts,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.call [] "ext" [] (at_ 8)] (.finish (at_ 9))] } }] }

/-! `EntryReads` admits the `old` name of a global that a call passes, also when the body does not
read it, in both spellings: the frame `g == old g` holds, and so does `g == old g + 1` after a
call of `ext`. -/
/-- info: wire: all goals pass -/
#guard_msgs in
#eval verifyWire (framesProgram [post 2 (.eq (.var "g") (.var "old g"))]
  [post 3 (.eq (.var "g") (plus1 (.var "old g")))])

/-- info: wire: all goals pass -/
#guard_msgs in
#eval verifyWire (framesProgram [post 2 (.eq (.var "g") (.old (.var "g")))]
  [post 3 (.eq (.var "g") (plus1 (.old (.var "g"))))])

-- The wrong frame and the wrong wrap fail, in both spellings.
/--
info: wire: post2 ❌ fail
wire: post3 ❓ unknown
-/
#guard_msgs in
#eval verifyWire (framesProgram [post 2 (.eq (.var "g") (plus1 (.var "old g")))]
  [post 3 (.eq (.var "g") (.var "old g"))])

/--
info: wire: post2 ❌ fail
wire: post3 ❓ unknown
-/
#guard_msgs in
#eval verifyWire (framesProgram [post 2 (.eq (.var "g") (plus1 (.old (.var "g"))))]
  [post 3 (.eq (.var "g") (.old (.var "g")))])

/-- A procedure `ext` that increments the global `g` 3 times in a loop with the invariant `iv` at
its header, and an entry procedure `main` that calls it. -/
def loopG (iv : Wire.Expr) : Wire.Program :=
  { composites := [], constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 0 }],
    procedures := [
      { name := "ext", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 1, ensures := [],
        body := some {
          entry := "b0", handlers := [],
          invariants := [{ header := "h", invariants := [⟨"inv", iv, none, at_ 20⟩] }],
          blocks := [
            blk "b0" [.init "i" .int (some (.int 0)) (at_ 2)] (.goto "h" (at_ 2)),
            blk "h" [] (.condGoto (.op "Int.Lt" [.var "i", .int 3]) "body" "done" (at_ 3)),
            blk "body" [.set "g" (some (plus1 (.var "g"))) (at_ 4),
              .set "i" (some (plus1 (.var "i"))) (at_ 5)] (.goto "h" (at_ 5)),
            blk "done" [] (.finish (at_ 6))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 7,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.call [] "ext" [] (at_ 8)] (.finish (at_ 9))] } }] }

/-! `EntryReads` also turns `old g` of a global that the procedure writes, in a loop invariant, back
into the read of the variable `old g`, which Core binds in the body to the entry value of `g`, in
both spellings. -/
/--
info: core ok
core ok
wire: all goals pass
wire: all goals pass
-/
#guard_msgs in
#eval do
  checkWireMsg (loopG (.op "Int.Le" [.var "old g", .var "g"]))
  checkWireMsg (loopG (.op "Int.Le" [.old (.var "g"), .var "g"]))
  verifyWire (loopG (.op "Int.Le" [.var "old g", .var "g"]))
  verifyWire (loopG (.op "Int.Le" [.old (.var "g"), .var "g"]))

-- A wrong invariant fails where it is first checked, at the entry of the loop, in both spellings.
/--
info: wire: $__cfgLoopElimAssert_entry_h_0 ❌ fail
wire: $__cfgLoopElimAssert_maintain_h_body_0 ❓ unknown
wire: $__cfgLoopElimAssert_entry_h_0 ❌ fail
wire: $__cfgLoopElimAssert_maintain_h_body_0 ❓ unknown
-/
#guard_msgs in
#eval do
  verifyWire (loopG (.eq (.var "g") (plus1 (.var "old g"))))
  verifyWire (loopG (.eq (.var "g") (plus1 (.old (.var "g")))))

/-- `loopG iv` with the commands `pre` added before the loop of `ext` and the commands `body` in
place of its write of `g`, and the procedure `inc` that increments `g`. -/
def loopWith (pre body : List Cmd) (iv : Wire.Expr) : Wire.Program :=
  let onBlock (bl : Wire.Block) : Wire.Block :=
    if bl.label == "b0" then { bl with cmds := bl.cmds ++ pre }
    else if bl.label == "body" then
      { bl with cmds := body ++ [.set "i" (some (plus1 (.var "i"))) (at_ 5)] }
    else bl
  let inc : Wire.Procedure :=
    { name := "inc", inputs := [], outputs := [], throws := none, requires := [], entry := false,
      source := at_ 10, ensures := [],
      body := some { entry := "b0", handlers := [], blocks := [
        blk "b0" [.set "g" (some (plus1 (.var "g"))) (at_ 11)] (.finish (at_ 12))] } }
  { loopG iv with procedures := inc :: (loopG iv).procedures.map fun p =>
      if p.name == "ext" then { p with body := p.body.map fun b =>
        { b with blocks := b.blocks.map onBlock } } else p }

/-- `loopG iv` with its loop in the entry procedure, which `LowerGlobals` gives the globals as
locals of its body. -/
def loopEntry (iv : Wire.Expr) : Wire.Program :=
  { loopG iv with procedures := (loopG iv).procedures.filterMap fun p =>
      if p.name == "main" then none else some { p with entry := true } }

/-! A loop invariant that reads at `entry` a global that `LowerGlobals` does not pass in and out
lowers too: `LowerOld` names the read by its stamp, `old g`, which the route binds to the entry
value of `g`. This covers a global the procedure only reads (`init t := g`, or an `assert` over
`g`; both spellings), a global the body never reads but the invariant (`old g == old g`), and a
global of an entry procedure, which writes it. A global written through a call of `inc` is in-out
(`procedure ext (inout g : int)` in Core). The invariant over the global that is only read
verifies, as does the one in the entry procedure; `g == old g + 1` fails where it is first
checked. -/
/--
info: core ok
core ok
core ok
core ok
core ok
core ok
wire: all goals pass
wire: all goals pass
wire: $__cfgLoopElimAssert_entry_h_0 ❌ fail
-/
#guard_msgs in
#eval do
  checkWireMsg (loopWith [.init "t" .int (some (.var "g")) (at_ 2)] []
    (.eq (.var "g") (.old (.var "g"))))
  checkWireMsg (loopWith [] [.assert "a" (.op "Int.Le" [.var "g", .var "g"]) none (at_ 4)]
    (.op "Int.Le" [.var "old g", .var "g"]))
  checkWireMsg (loopWith [] [.assert "a" (.op "Int.Le" [.var "g", .var "g"]) none (at_ 4)]
    (.op "Int.Le" [.old (.var "g"), .var "g"]))
  checkWireMsg (loopWith [] [] (.eq (.old (.var "g")) (.old (.var "g"))))
  checkWireMsg (loopEntry (.op "Int.Le" [.old (.var "g"), .var "g"]))
  checkWireMsg (loopWith [] [.call [] "inc" [] (at_ 4)] (.op "Int.Le" [.old (.var "g"), .var "g"]))
  verifyWire (loopWith [.init "t" .int (some (.var "g")) (at_ 2)] []
    (.eq (.var "g") (.old (.var "g"))))
  verifyWire (loopEntry (.op "Int.Le" [.old (.var "g"), .var "g"]))
  verifyWire (loopWith [.init "t" .int (some (.var "g")) (at_ 2)] []
    (.eq (.var "g") (plus1 (.old (.var "g")))))

/-- `p` with the block `dead`, which no path from the entry of `ext` reaches, holding the
commands `cmds`. -/
def withDead (cmds : List Cmd) (p : Wire.Program) : Wire.Program :=
  { p with procedures := p.procedures.map fun q =>
      if q.name == "ext" then { q with body := q.body.map fun b =>
        { b with blocks := b.blocks ++ [blk "dead" cmds (.finish (at_ 31))] } } else q }

/-! A write of `g` in a block that no path reaches, directly or through a call of `inc`, does not
make `g` in-out: `PruneUnreachable` drops the block before `LowerGlobals` runs, so `g` is not
passed in and out, and the loop invariant reads its entry value through the stamp name `old g`,
in both spellings. The invariant `old g <= g` holds, and `g == old g + 1` fails at the entry of
the loop. With a reachable write, the dead block changes nothing. -/
/--
info: core ok
core ok
core ok
wire: all goals pass
wire: $__cfgLoopElimAssert_entry_h_0 ❌ fail
core ok
wire: all goals pass
-/
#guard_msgs in
#eval do
  let dead := [Cmd.set "g" (some (plus1 (.var "g"))) (at_ 30)]
  checkWireMsg (withDead dead (loopWith [] [] (.op "Int.Le" [.old (.var "g"), .var "g"])))
  checkWireMsg (withDead dead (loopWith [] [] (.op "Int.Le" [.var "old g", .var "g"])))
  checkWireMsg (withDead [.call [] "inc" [] (at_ 30)]
    (loopWith [] [] (.op "Int.Le" [.old (.var "g"), .var "g"])))
  verifyWire (withDead dead (loopWith [] [] (.op "Int.Le" [.old (.var "g"), .var "g"])))
  verifyWire (withDead dead (loopWith [] [] (.eq (.var "g") (plus1 (.old (.var "g"))))))
  checkWireMsg (withDead dead (loopG (.op "Int.Le" [.old (.var "g"), .var "g"])))
  verifyWire (withDead dead (loopG (.op "Int.Le" [.old (.var "g"), .var "g"])))

/-- A procedure `ext` with the postcondition `post1: g == old g + k` and a write of `g` in a block
that no path reaches, which writes `g := g` first when `live`, and an entry procedure `main` that
calls it. -/
def deadPost (k : Int) (live : Bool) : Wire.Program :=
  let p := extProgram [post 1 (.eq (.var "g") (.op "Int.Add" [.old (.var "g"), .int k]))]
  let cmds : List Cmd := if live then [.set "g" (some (.var "g")) (at_ 2)] else []
  let onExt (q : Wire.Procedure) : Wire.Procedure :=
    { q with body := q.body.map fun b => { b with blocks := b.blocks.map ({ · with cmds }) } }
  withDead [.set "g" (some (plus1 (.var "g"))) (at_ 30)]
    { p with procedures := p.procedures.map fun q => if q.name == "ext" then onExt q else q }

/-! In a postcondition, the `old` name of a global that only a block no path reaches writes is
read as the global: `LowerGlobals` turns `old g` into `g` for a global that the procedure reads and
does not write, as it does without time binders. The frame `g == old g` holds with and without a
reachable write, and `g == old g + 1` fails. -/
/--
info: core ok
wire: all goals pass
wire: all goals pass
wire: post1 ❌ fail
-/
#guard_msgs in
#eval do
  checkWireMsg (deadPost 0 false)
  verifyWire (deadPost 0 false)
  verifyWire (deadPost 0 true)
  verifyWire (deadPost 1 false)

/-- `sum` with the loop invariant `iv` over the in-out parameter `s` read at entry, and a second
loop that keeps `s`. -/
def sumLoops (iv : String) : String := s!"
procedure sum(s: int, n: int) returns (s: int)
  requires n >= 0
  opaque
\{
  var i: int := 0;
  while(i < n) invariant i <= n && {iv} \{
    s := s + 1;
    i := i + 1
  };
  while(i > 0) invariant s == old(s) + n \{
    i := i - 1
  }
};
"

/-! `EntryReads` turns `old s` of the in-out parameter `s` in a loop invariant into the read of the
variable `old s`, which Core binds in the body to the entry value of `s`: both routes verify `sum`,
and a wrong invariant fails where it is first checked. -/
/--
info: translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval verifyRoutes (sumLoops "s == old(s) + i")

/--
info: translate: $__cfgLoopElimAssert_entry_$loop_head$0_0 ❌ fail
translate: $__cfgLoopElimAssert_entry_$loop_head$4_0 ❓ unknown
cli: $__cfgLoopElimAssert_entry_$loop_head$0_0 ❌ fail
cli: $__cfgLoopElimAssert_entry_$loop_head$4_0 ❓ unknown
-/
#guard_msgs in
#eval verifyRoutes (sumLoops "s == old(s) + i + 1")

/-- A procedure `inc` whose loop invariant reads at entry its input `x`, which is no output and
which the body assigns. -/
def inputLoop : String := "
procedure inc(x: int) returns (r: int)
  requires x >= 0
  opaque
{
  while(x > 0) invariant x <= old(x) {
    x := x - 1
  };
  r := x
};
"

/-! A loop invariant that reads at `entry` an input that is no output, and that the body assigns:
`CopyAssignedInputs` moves the writes to a copy, and `LowerOld.inputsPass` reads `old x` as `x`,
so both routes verify it. -/
/--
info: translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval verifyRoutes inputLoop

-- A binder over a field stays, and the route lowers it.
/-- info: core ok -/
#guard_msgs in
#eval checkWireMsg (withCallee [.init "c" (.named "C") none (at_ 6), .new "c" "C" (at_ 6)] []
  [post 1 (.eq (.field (.var "c") "C" "f") (.old (.field (.var "c") "C" "f")))])

-- `old g` and `old(g)` mean the same; a field under `old`; `old(c).f` reads the current heap.
/--
info: 13: postcondition does not hold
15: postcondition does not hold
-/
#guard_msgs in
#eval interpret (withCallee
  [.init "c" (.named "C") none (at_ 6), .new "c" "C" (at_ 6),
   .writeField (.var "c") "C" "f" (.int 1) (at_ 7), .set "g" (some (.int 1)) (at_ 7)]
  [.init "t" .int none (at_ 20), .readField "t" (.var "c") "C" "f" (at_ 20),
   .writeField (.var "c") "C" "f" (plus1 (.var "t")) (at_ 21),
     .set "g" (some (plus1 (.var "g"))) (at_ 22)]
  [post 1 (.eq (.var "g") (plus1 (.var "old g"))),
    post 2 (.eq (.var "g") (plus1 (.old (.var "g")))),
   post 3 (.eq (.var "g") (.old (.var "g"))),
   post 4 (.eq (.field (.var "c") "C" "f") (plus1 (.old (.field (.var "c") "C" "f")))),
   post 5 (.eq (.field (.var "c") "C" "f") (.old (.field (.var "c") "C" "f"))),
   post 6 (.eq (.field (.old (.var "c")) "C" "f") (.field (.var "c") "C" "f"))])

-- An entry procedure with `old` of its output in its postcondition: the wire format refuses it,
-- since an output has no entry value.
/--
info: error: invalid Cortex program: 'main': a postcondition reads the entry value of 'r', but only an input or a global has one
-/
#guard_msgs in
#eval interpret (withCallee [.init "c" (.named "C") none (at_ 6), .new "c" "C" (at_ 6),
    .set "r" (some (.int 2)) (at_ 7)] []
  (mainPosts := [post 1 (.eq (.var "r") (.old (.var "r"))),
    post 2 (.eq (.int 1) (.old (.var "r")))]))

-- `old` of a local in an assertion is refused too.
/--
info: error: invalid Cortex program: 'p': an assert reads the entry value of 't', but only an input or a global has one
-/
#guard_msgs in
#eval interpret (withCallee [.init "c" (.named "C") none (at_ 6), .new "c" "C" (at_ 6)]
  [.init "t" .int (some (.int 1)) (at_ 20),
   .assert "a" (.eq (.old (.var "t")) (.var "t")) none (at_ 21)])

/-! ### Cortex ASTs the input languages do not build -/

/-- Runs the Cortex program of `p` with `h` applied to the commands of every body. -/
def runEdited (p : Wire.Program) (h : IRCmd → List IRCmd) : IO Unit :=
  match Cortex.wireToCortexForRun p with
  | .error e => IO.println s!"error: {e}"
  | .ok m =>
    let m := m.mapProcedures fun q => { q with body := q.body.map (mapBody h id) }
    match Cortex.interpretProgram m 1000 with
    | .error e => IO.println s!"error: {e}"
    | .ok o => IO.println s!"diagnostics {o.diagnostics.map (·.message)}, errors {o.errors}"

def assertOldC : List Cmd := [.assert "a" (.eq (.old (.var "c")) (.var "c")) none (at_ 20)]

def mainWithC : List Cmd := [.init "c" (.named "C") none (at_ 6), .new "c" "C" (at_ 6)]

-- `(c@entry)@L`: the binder `entry` binds the read of `c`, so the label `L` reads nothing and
-- needs no snapshot; the read is `c@entry`.
/-- info: diagnostics #[], errors #[] -/
#guard_msgs in
#eval runEdited (withCallee mainWithC assertOldC) fun
  | .cmd (.check l (.eq m (.read m' (.stateAt e k) ty) r) md) =>
    [.cmd (.check l (.eq m (.read m' (.stateAt (.read m' (.stateAt e k) ty) (.custom "L"))
      ty) r) md)]
  | c => [c]

-- `old c` as the target of an assignment, which the type checker refuses.
/-- info: diagnostics #[], errors #[(main, type error: procedure p: an assignment target has a time binder)] -/
#guard_msgs in
#eval runEdited (withCallee mainWithC assertOldC) fun
  | .cmd (.check _ (.eq _ (.read _ l _) r) md) => [.cmd (.set l (.det r) md)]
  | c => [c]

/-- `m` with the state-reading function `f` of an integer input `x`, whose body reads `x`. -/
def withStateFunction (m : Cortex.UnorderedProgram) : Cortex.UnorderedProgram :=
  { m with stateFunctions := [{
    name := "f", inputs := [(⟨"x", ()⟩, .int)], output := .int, globals := [],
    body := .read Core.coreLoc (.var ⟨"x", ()⟩) (some .int) }] }

/-- A program whose entry procedure `main` asserts `true`. -/
def assertTrue : Wire.Program :=
  { composites := [], constrained := [], globals := [],
    procedures := [Cortex.TestCortex.entry "main" 1 [.assert "a" (.bool true) none (at_ 2)]] }

-- The interpreter refuses a program with a state-reading function; the route to Core lowers it
-- (`HeapExplicit.lowerStateFuncs`).
/--
info: error: lowering: the program has a state-reading function, which only the route to Core lowers
core ok
-/
#guard_msgs in
#eval do
  match Cortex.wireToCortexForRun assertTrue with
  | .error e => IO.println s!"error: {e}"
  | .ok m => match Cortex.interpretProgram (withStateFunction m) 1000 with
    | .error e => IO.println s!"error: {e}"
    | .ok _ => IO.println "interpreted"
  match Cortex.wireToCortex assertTrue with
  | .error e => IO.println s!"error: {e}"
  | .ok m => match Cortex.toCoreProgram (withStateFunction m) with
    | .error e => IO.println s!"error: {e}"
    | .ok _ => IO.println "core ok"

/-! ### The records of a run

A body that reads its entry state records it with `snapshot $entry`; `prepare` releases at each
return of such a body the records that it and its callees took (`releaseAtReturns`), so a run
holds the records of the calls in progress only, however many calls it makes. -/

/-- A procedure `ext` that asserts `old g == g` of the global `g`; a procedure `rec` of an input
`n` that asserts `old g == g` and calls itself with `n - 1` while `n > 0`; and an entry procedure
`main` that runs `cmds`, then `mainCmds`. -/
def callsOld (cmds : List Cmd) (mainCmds : List Cmd := []) : Wire.Program :=
  let oldG : Cmd := .assert "a" (.eq (.old (.var "g")) (.var "g")) none (at_ 2)
  { composites := [], constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 0 }],
    procedures := [
      { name := "ext", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 1, ensures := [],
        body := some { entry := "b0", handlers := [], blocks := [blk "b0" [oldG] (.finish (at_ 3))] } },
      { name := "rec", inputs := [{ name := "n", ty := .int }], outputs := [], throws := none,
        requires := [], entry := false, source := at_ 4, ensures := [],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [oldG] (.condGoto (.op "Int.Lt" [.int 0, .var "n"]) "b1" "b2" (at_ 5)),
          blk "b1" [.call [] "rec" [.op "Int.Sub" [.var "n", .int 1]] (at_ 6)] (.finish (at_ 7)),
          blk "b2" [] (.finish (at_ 8))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 9, ensures := [],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" (cmds ++ mainCmds) (.finish (at_ 10))] } }] }

/-- Runs `main` of `w` as `runPrepared` does, and prints how the run ended, the number of
records the run holds at its end (`HostState.snaps`), and the largest index of an entry record
that the store of a check holds: the number of records the run held when that body started. -/
def records (w : Wire.Program) : IO Unit := do
  let .ok m := Cortex.wireToCortexForRun w | IO.println "wire error"
  let .ok pre := Interp.prepare m | IO.println "prepare error"
  let some p := pre.prog.findProcedure? "main" | IO.println "no main"
  let .ok lf := pre.factory | IO.println "factory error"
  let (r, st) := (((Interp.startProc pre.prog lf 1000000 p).run pre.hostCfg).run).run {}
  let index : Interp.Event → Option Int
    | .assert a | .check a => (a.store (Interp.snapIndexVar Interp.entryLabel)).bind Interp.intOf?
    | _ => none
  let top := st.trace.foldl (fun k ev => max k ((index ev).getD 0)) 0
  let fails := (Interp.failures st.trace.toList).length
  IO.println s!"{if r matches .ok _ then "ok" else "stopped"}, {fails} failed, records at the end \
    {st.snaps.size}, largest entry index {top}"

def calls (n : Nat) (name : String) (args : List Wire.Expr := []) : List Cmd :=
  (List.range n).map fun _ => .call [] name args (at_ 11)

-- 1000 calls of `ext` in a row: each call releases its record at its return.
/-- info: ok, 0 failed, records at the end 0, largest entry index 0 -/
#guard_msgs in
#eval records (callsOld (calls 1000 "ext"))

-- A recursion 40 calls deep holds the 41 records of the calls in progress; a second one reuses
-- the indices the first released.
/-- info: ok, 0 failed, records at the end 0, largest entry index 40 -/
#guard_msgs in
#eval records (callsOld (calls 2 "rec" [.int 40]))

-- An entry procedure that reads its entry state keeps its record (index 0) under its calls,
-- which still read theirs.
/-- info: ok, 0 failed, records at the end 0, largest entry index 1 -/
#guard_msgs in
#eval records (callsOld (calls 100 "ext" ++ [.set "g" (some (plus1 (.var "g"))) (at_ 12)])
  [.assert "m" (.eq (plus1 (.old (.var "g"))) (.var "g")) none (at_ 13)])

-- The same check with a wrong expectation fails: the entry record of `main` is the one read.
/-- info: ok, 1 failed, records at the end 0, largest entry index 1 -/
#guard_msgs in
#eval records (callsOld (calls 100 "ext" ++ [.set "g" (some (plus1 (.var "g"))) (at_ 12)])
  [.assert "m" (.eq (.old (.var "g")) (.var "g")) none (at_ 13)])

/-- A procedure `thr` that asserts `old g == g` of the global `g`, then throws an `Exn`; and an entry
procedure `main` that calls `thr` `n` times in a loop, each in a block that a handler of `Exn` covers. -/
def catchesOld (n : Nat) : Wire.Program :=
  { composites := [{ name := "Throwable", extending := [], fields := [] },
                   { name := "Exn", extending := ["Throwable"], fields := [] }],
    constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 0 }],
    procedures := [
      { name := "thr", inputs := [], outputs := [], throws := some "Exn", requires := [], entry := false,
        source := at_ 1, ensures := [],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.assert "a" (.eq (.old (.var "g")) (.var "g")) none (at_ 2),
                    .init "x" (.named "Exn") none (at_ 3), .new "x" "Exn" (at_ 3), .throw (.var "x") none (at_ 4)]
            (.finish (at_ 5))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 6, ensures := [],
        body := some {
          entry := "b0",
          handlers := [{ covered := ["body"], catchType := some "Exn", binder := "e", target := "h",
                         source := at_ 7 }],
          blocks := [
            blk "b0" [.init "i" .int (some (.int 0)) (at_ 8), .init "e" (.named "Exn") none (at_ 8)]
              (.goto "head" (at_ 8)),
            blk "head" [] (.condGoto (.op "Int.Lt" [.var "i", .int n]) "body" "exit" (at_ 9)),
            blk "body" [.call [] "thr" [] (at_ 10)] (.goto "head" (at_ 10)),
            blk "h" [.set "i" (some (plus1 (.var "i"))) (at_ 11)] (.goto "head" (at_ 11)),
            blk "exit" [] (.finish (at_ 12))] } }] }

/-- info: ok, 0 failed, records at the end 0, largest entry index 0 -/
#guard_msgs in
#eval records (catchesOld 10)

/-- info: ok, 0 failed, records at the end 0, largest entry index 0 -/
#guard_msgs in
#eval records (catchesOld 200)

/-- info: ok, 0 failed, records at the end 0, largest entry index 0 -/
#guard_msgs in
#eval records (catchesOld 1000)

/-! ## Quantifiers over objects

A quantifier over a class ranges over the allocated objects of the class: the semantics guards
its body with `Heap.allocated($heap, o) && Composite.tag(o) == C$Tag` (`Sem.guardObj`), and
`HeapExplicit` emits the same guard (`HeapExplicit.quantGuard`). -/

/-- The binder type and body of each quantifier asserted at the top of a body of the program
after the passes of `passes` up to and including the pass named `last`. -/
def quantsAfter (last : String) (source : String) : IO Unit := do
  match Cortex.toCortex {} (← parse source) with
  | (none, ms) => for m in ms do IO.println s!"error: {m.message}"
  | (some p, _) =>
    let ps := (Cortex.passes.takeWhile (·.name != last)) ++
      (Cortex.passes.filter (·.name == last)).take 1
    match Cortex.runPasses ps (.unordered p) with
    | .error e => IO.println s!"error: {e}"
    | .ok q =>
      for pr in q.ctx.procedures do
        for b in pr.body.toList do
          for (_, blk) in b.cfg.blocks do
            for c in blk.cmds do
              if let .cmd (.check _ (.quant _ _ _ ty _ e) _) := c then
                IO.println s!"{last}: {pr.name}: binder {Std.format ty}: {pp e}"

/-- A procedure that asserts a quantifier over the class `Account`. -/
def quantSource : String := "
composite Account { var balance: int }
procedure p()
  opaque
{
  check forall(x: Account) => x#balance == x#balance
};
"

/-- info: TypeCheck: p: binder some Account: (%0.balance == %0.balance) -/
#guard_msgs in
#eval quantsAfter "TypeCheck" quantSource

/--
info: HeapExplicit: p: binder some $Composite: Bool.Implies(Bool.And(Heap.allocated($heap)(%0))((Composite.tag(%0) == Account$Tag)))((Heap.read($heap)(%0)(Account.balance) == Heap.read($heap)(%0)(Account.balance)))
-/
#guard_msgs in
#eval quantsAfter "HeapExplicit" quantSource

-- An entry procedure whose precondition is that every `Account` has a positive balance,
-- which allocates two accounts, sets their balances to `1` and to `b`, and asserts that every
-- `Account` has a positive balance: the quantifier holds of every allocated object exactly when
-- `b >= 1`; it need not hold of an object that is not allocated, whose balance is arbitrary.
-- The interpreter stops at the quantifier, whose body reads the heap under the binder
-- (`stampUnsupportedCheck`); the solver answers `unknown` on the failing goal.
/--
info: main: diagnostics #[the run stops here: unsupported: a heap read that depends on a bound variable], errors #[]
translate: all goals pass
cli: all goals pass
-/
#guard_msgs in
#eval runEntryRoutes "main" <|
#strata
program Laurel;
composite Account { var balance: int }
procedure main()
  requires forall(x: Account) => x#balance >= 1
  opaque
  modifies *
{
    var a: Account := new Account;
    a#balance := 1;
    var c: Account := new Account;
    c#balance := 2;
    check forall(x: Account) => x#balance >= 1
};
#end

/--
info: main: diagnostics #[the run stops here: unsupported: a heap read that depends on a bound variable], errors #[]
translate: assert_2 ❓ unknown
cli: assert_2 ❓ unknown
-/
#guard_msgs in
#eval runEntryRoutes "main" <|
#strata
program Laurel;
composite Account { var balance: int }
procedure main()
  requires forall(x: Account) => x#balance >= 1
  opaque
  modifies *
{
    var a: Account := new Account;
    a#balance := 1;
    var c: Account := new Account;
    c#balance := 0;
    check forall(x: Account) => x#balance >= 1
};
#end

/-- The verdict of each obligation of `core` verified with `opts`, prefixed by `name`. -/
def verifyCoreWith (name : String) (core : Core.Program) (opts : Core.VerifyOptions) :
    IO Unit := do
  try
    let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
    for r in rs do IO.println s!"{name}: {r.obligation.label}: {r.formatOutcome}"
  catch e => IO.println s!"{name}: exception: {e}"

/-- The interpreter's run of the entry procedure `name` of `block`, then the verdicts on every
route to Core: `translate`, the CLI's, the monolithic and per-field heaps, the heap API and its
axiomatic meaning. -/
def allRoutes (name : String) (block : StrataDDM.SourcedProgram) : IO Unit := do
  let lp ← translateLaurel block.program
  runEntry name block
  let base := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
  match Cortex.translate {} lp with
  | (some c, _) => verifyCoreWith "translate" c base
  | (none, ms) => IO.println s!"translate error {ms.map (·.message)}"
  match Cortex.laurelToCortexForCore lp with
  | .error e => IO.println s!"cli error {e}"
  | .ok (m, _) =>
    match Cortex.toCoreProgram m with
    | .error e => IO.println s!"cli error {e}"
    | .ok c => verifyCoreWith "cli" c base
  match Cortex.toCortex {} lp with
  | (none, ds) => IO.println s!"toCortex error {ds.map (·.message)}"
  | (some m, _) =>
    for (n, r) in [("monolithic", Cortex.HeapRoute.monolithic), ("perField", .perField)] do
      match Cortex.toCoreProgram m (route := r) with
      | .error e => IO.println s!"{n} error {e}"
      | .ok c => verifyCoreWith n c base
    match Cortex.toCoreProgram m (route := .heapApi) with
    | .error e => IO.println s!"heapApi error {e}"
    | .ok c => verifyCoreWith "heapApi" c (Cortex.heapApiVerifyOptions base)
    match Cortex.toCoreProgramHeapApiAxiomatic m with
    | .error e => IO.println s!"axiomatic error {e}"
    | .ok c => verifyCoreWith "axiomatic" c (Cortex.heapApiAxiomaticVerifyOptions base)

-- In a heap with no object of class `C`, `exists(o: C) => true` does not hold: no route passes
-- it. The interpreter checks an assertion with Core's evaluator, which leaves a quantifier over
-- objects unevaluated, so it reports that the assertion could not be evaluated. On the routes
-- that make the heap concrete, the quantifier's range reads `$tagOfRef`, a function without a
-- body, and the solver's candidate counterexample, the empty heap, is not confirmed.
/--
info: main: diagnostics #[], errors #[(main?entry, an assertion could not be evaluated)]
translate: assert_0: ❓ unknown
cli: assert_0: ❓ unknown
monolithic: assert_0: ❓ unknown
perField: assert_0: ❓ unknown
heapApi: assert_0: ❓ unknown
axiomatic: assert_0: ❌ fail
-/
#guard_msgs in
#eval allRoutes "main" <|
#strata
program Laurel;
composite C { var f: int }
procedure main()
  opaque
{
    check exists(o: C) => true
};
#end

-- After `new C`, the new object is an allocated object of class `C`.
/--
info: main: diagnostics #[], errors #[(main?entry, an assertion could not be evaluated)]
translate: assert_1: ✅ pass
cli: assert_1: ✅ pass
monolithic: assert_1: ✅ pass
perField: assert_1: ✅ pass
heapApi: Heap.new_freshFor: ✅ pass
heapApi: Heap.new_mark: ✅ pass
heapApi: assert_1: ✅ pass
axiomatic: assert_1: ✅ pass
-/
#guard_msgs in
#eval allRoutes "main" <|
#strata
program Laurel;
composite C { var f: int }
procedure main()
  opaque
{
    var c: C := new C;
    check exists(o: C) => true
};
#end

end Cortex.OldTest
