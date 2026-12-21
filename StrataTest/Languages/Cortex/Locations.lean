/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataLaurel.Tests.Util.TestLaurel

/-!
# Cortex expressions that read and write locations, end to end

Each test is a Laurel program in syntax, translated to Cortex, made explicit over the heap API
(`Cortex.toCoreProgramHeapApi`) and verified by symbolic execution, as in `CortexHeapApi`; the
tests of a quantifier over a class type use the default route (`Cortex.toCoreProgram`), as the
route over the heap API refuses such a quantifier. A field of an object is a location that the
program reads and writes. `Heap.read` and `Heap.write` have no allocation precondition, so a read
or a write has no obligation, of a field of an object the procedure allocated or of a parameter
alike; a `new` has the two postconditions of the heap API's allocator (`Heap.new_freshFor`,
`Heap.new_mark`). A precondition, a postcondition and a quantified expression read a field too.
`LocationsIR` builds the cases that Laurel does not express yet. The value that a field read
gives satisfies the constraint of the field's type, which the read's meaning assumes: `a#v` of a
field of the constrained type `pos` is positive, and that of a field of type `int` is not known
to be.
-/

meta section

namespace Cortex.LocationsTest

open StrataTest.Util
open StrataDDM (SourcedProgram)
open Strata

/-- The outcome of each obligation of the Core program of a Laurel program on the route over the
heap API (`heapApi`) or on the default route, verified by symbolic execution with the route's
options. -/
def verifyRoute (heapApi : Bool) (block : SourcedProgram) : IO Unit := do
  let laurelProgram ← translateLaurel block.program
  match Cortex.toCortex {} laurelProgram with
  | (none, ds) => for d in ds do IO.println d.message
  | (some m, _) =>
    match (if heapApi then Cortex.toCoreProgramHeapApi m else Cortex.toCoreProgram m) with
    | .error e => IO.println s!"lowering failed: {e}"
    | .ok core =>
      let opts := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
      let opts := if heapApi then Cortex.heapApiVerifyOptions opts else opts
      let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
      for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

/-- `verifyRoute` on the route over the heap API. -/
def verifyHeapApi : SourcedProgram → IO Unit := verifyRoute true

/-- `verifyRoute` on the default route. -/
def verifyDefaultRoute : SourcedProgram → IO Unit := verifyRoute false

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure readFresh()
  opaque
{
    var a: Account := new Account;
    var b: int := a#balance
};
#end

#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure readParam(a: Account)
  opaque
{
    var b: int := a#balance
};
#end

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure writeFresh()
  opaque
  modifies *
{
    var a: Account := new Account;
    a#balance := 5
};
#end

#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure writeParam(a: Account)
  opaque
  modifies *
{
    a#balance := 5
};
#end

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
assert_2: ❓ unknown
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure assertRead()
  opaque
{
    var a: Account := new Account;
    assert a#balance >= 0
};
#end

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure writeThenRead()
  opaque
  modifies *
{
    var a: Account := new Account;
    a#balance := 3;
    var b: int := a#balance
};
#end

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
assert_2: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
composite Box { var v: pos }
procedure readPos()
  opaque
{
    var a: Box := new Box;
    var x: int := a#v;
    assert x > 0
};
#end

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
assert_2: ❓ unknown
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Box { var v: int }
procedure readInt()
  opaque
{
    var a: Box := new Box;
    var x: int := a#v;
    assert x > 0
};
#end

/--
info: assert_1: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure withdrawable(a: Account)
  requires a#balance >= 0
  opaque
{
    assert a#balance >= 0
};
#end

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
$__callElimAssert_requires_0_9: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure withdrawable(a: Account)
  requires a#balance >= 0
  opaque
{
};
procedure establishes()
  opaque
  modifies *
{
    var a: Account := new Account;
    a#balance := 5;
    withdrawable(a)
};
#end

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
$__callElimAssert_requires_0_9: ❓ unknown
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure withdrawable(a: Account)
  requires a#balance >= 0
  opaque
{
};
procedure overdrawn()
  opaque
  modifies *
{
    var a: Account := new Account;
    a#balance := 0 - 5;
    withdrawable(a)
};
#end

/--
info: ensures_0: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure keep(a: Account)
  requires a#balance >= 0
  opaque
  ensures a#balance >= 0
{
};
#end

/--
info: ensures_0: ❌ fail
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure weak(a: Account)
  opaque
  ensures a#balance >= 0
{
};
#end

/--
info: ensures_0: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure deposit(a: Account)
  opaque
  ensures a#balance == 5
  modifies *
{
    a#balance := 5
};
#end

/--
info: assert_0: ✅ pass
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure bounded(a: Account)
  requires a#balance >= 0
  opaque
{
    assert forall(i: int) => i < 0 || a#balance + i >= 0
};
#end

/--
info: assert_0: ❌ fail
-/
#guard_msgs in
#eval verifyHeapApi <|
#strata
program Laurel;
composite Account { var balance: int }
procedure unbounded(a: Account)
  opaque
{
    assert forall(i: int) => i < 0 || a#balance + i >= 0
};
#end

/--
info: assert_2: ✅ pass
-/
#guard_msgs in
#eval verifyDefaultRoute <|
#strata
program Laurel;
composite Account { var balance: int }
procedure allNonNegative(a: Account)
  opaque
{
    assume forall(x: Account) => x#balance >= 0;
    assert a#balance >= 0
};
#end

/--
info: assert_1: ❌ fail
-/
#guard_msgs in
#eval verifyDefaultRoute <|
#strata
program Laurel;
composite Account { var balance: int }
procedure notAll(a: Account)
  opaque
{
    assert a#balance >= 0
};
#end

end Cortex.LocationsTest

end
