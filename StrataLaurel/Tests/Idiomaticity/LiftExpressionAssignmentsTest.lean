/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Tests that the expression lifter (`liftExpressionAssignments`) correctly:
- handles statement constructs (heap-updating assignments) in non-last
  positions of block expressions, and
- hoists imperative procedure calls out of assert/assume conditions, while
  leaving assignments untouched (so they are rejected downstream),
by comparing the lifted Laurel against expected output.

The lifter takes a list of "root" names (procedures known to be impure /
multi-output) that drive which calls get hoisted; both `[]` and a populated
list are exercised below.

This test does NOT use the shared `runPassForIdiomaticity` driver: the driver
runs a pass object's `run`, but the behaviour under test is the
`liftExpressionAssignments` FUNCTION, whose `roots` argument the corresponding
`liftImperativeExpressionsPass` object does not expose — most cases below pass a
non-empty `roots`, which the pass could not reproduce. Two cases also feed a
deliberately UNRESOLVED program to exercise a precondition-violation error path,
the opposite of the driver's resolve-first flow.
-/

import StrataLaurel.Tests.Util.TestLaurel
import StrataLaurel.Implementation.LaurelToCoreSchemaPass
import StrataLaurel.Implementation.Resolution

open Strata
open StrataTest.Util

namespace Strata.Laurel

private def parseLaurelAndLift (roots : List String) (program : StrataDDM.Program) : IO LaurelProgram := do
  let laurelProgram ← translateLaurel program
  let result := resolve (withBuiltins laurelProgram)
  match liftExpressionAssignments result.program result.model roots with
  | .ok p => pure p
  | .error e => throw (IO.userError s!"Lift error: {e}")

/-- As `parseLaurelAndLift`, after `EliminateWhileLoops`, which runs before the lift in the
    pipeline: a loop reaches it as a labelled block whose condition is an `if`. -/
private def parseLaurelLowerAndLift (roots : List String) (program : StrataDDM.Program) :
    IO LaurelProgram := do
  let laurelProgram ← translateLaurel program
  let resolved := resolve (withBuiltins laurelProgram)
  let lowered := (eliminateWhileLoops (.Unordered resolved.program)).laurelProgram!
  let result := resolve lowered
  match liftExpressionAssignments result.program result.model roots with
  | .ok p => pure p
  | .error e => throw (IO.userError s!"Lift error: {e}")

/-- `printLifted`, for a program with a `while`, after `EliminateWhileLoops`. -/
private def printLoweredLifted (roots : List String) (program : StrataDDM.Program) : IO Unit := do
  let lifted ← parseLaurelLowerAndLift roots program
  let builtinNames := Laurel.coreDefinitionsForLaurel.staticProcedures.map (·.name.text)
  for proc in lifted.staticProcedures do
    unless builtinNames.contains proc.name.text do
      IO.println (toString (Std.Format.pretty (Std.ToFormat.format proc)))

private def printLifted (roots : List String) (program : StrataDDM.Program) : IO Unit := do
  let lifted ← parseLaurelAndLift roots program
  let builtinNames := Laurel.coreDefinitionsForLaurel.staticProcedures.map (·.name.text)
  for proc in lifted.staticProcedures do
    unless builtinNames.contains proc.name.text do
      IO.println (toString (Std.Format.pretty (Std.ToFormat.format proc)))

/-- Lift a program that has deliberately **not** been resolved, so its
    declarations carry no `uniqueId`, and print the resulting error instead of
    throwing. The model still comes from `resolve` — only the program passed to
    the lifter is the unresolved one.

    This is the only way to reach the `Var (.Declare ..) has no uniqueId` throw:
    the lifter's precondition is that Resolution has run, so no surface program
    can trigger it. The throw exists to make a violated precondition loud rather
    than silently returning the expression unchanged, so the error path needs a
    test even though well-formed input can never take it. -/
private def printLiftErrorUnresolved (roots : List String) (program : StrataDDM.Program) : IO Unit := do
  let laurelProgram ← translateLaurel program
  let model := (resolve laurelProgram).model
  match liftExpressionAssignments laurelProgram model roots with
  | .ok _ => IO.println "unexpectedly succeeded"
  | .error e => IO.println e

/-- As `printLiftErrorUnresolved`, but through `liftImperativeExpressionsPass`,
    to pin how the pass surfaces the error: an unchanged program plus a single
    `StrataBug` diagnostic. -/
private def printLiftPassDiagnosticsUnresolved (program : StrataDDM.Program) : IO Unit := do
  let laurelProgram ← translateLaurel program
  let model := (resolve laurelProgram).model
  let uc : LaurelProgram :=
    { staticProcedures := laurelProgram.staticProcedures, staticFields := [], types := [] }
  let (result, diags, _) := liftImperativeExpressionsPass.run {} (.Unordered uc) model
  let result := result.laurelProgram!
  IO.println s!"procedures unchanged: {result.staticProcedures.length == uc.staticProcedures.length}"
  for d in diags do
    IO.println s!"{repr d.kind}: {d.message}"

/-! ## Heap-updating assignments in non-last positions of a block expression -/

/--
info: procedure assertInBlockExpr()
  opaque
{
  var x: int := 0;
  assert x == 0;
  x := 1;
  var y: int := {
    x
  };
  assert y == 1
};
-/
#guard_msgs in
#eval printLifted [] <|
#strata
program Laurel;
procedure assertInBlockExpr()
opaque {
  var x: int := 0;
  var y: int := { assert x == 0; x := 1; x };
  assert y == 1
};
#end

/-! ## Imperative calls in assert are lifted -/

/--
info: procedure impure(): int
{
  var x: int := 0;
  x := x + 1;
  x
};
procedure test()
{
  var $cndtn_0: int := impure();
  assert $cndtn_0 == 1
};
-/
#guard_msgs in
#eval printLifted ["impure", "multi_out"] <|
#strata
program Laurel;
procedure impure(): int {
  var x: int := 0;
  x := x + 1;
  x
};
procedure test() {
  assert impure() == 1
};
#end

/-! ## A polymorphic callee's result local carries the call's instantiation -/

/--
info: procedure idp<T>(x: T)
  returns (r: T)
  opaque
{
  r := x
};
procedure test(k: int)
{
  var $cndtn_0: bool := idp(true);
  assert $cndtn_0 || true;
  var $cndtn_1: int := idp(k);
  assert $cndtn_1 == k || true
};
-/
#guard_msgs in
#eval printLifted ["idp"] <|
#strata
program Laurel;
procedure idp<T>(x: T) returns (r: T) opaque { r := x };
procedure test(k: int) {
  assert idp(true) || true;
  assert idp(k) == k || true
};
#end

/-! ## A nullary callee's instantiation comes from the expected type -/

/--
info: procedure mk<T>()
  returns (r: T)
  opaque;
procedure test()
{
  var $cndtn_0: int := mk();
  assert $cndtn_0 == 1 || true
};
-/
#guard_msgs in
#eval printLifted ["mk"] <|
#strata
program Laurel;
procedure mk<T>() returns (r: T) opaque;
procedure test() {
  assert mk() == 1 || true
};
#end

/-! ## Assignments in assert are NOT lifted (rejected downstream) -/

/--
info: procedure test()
{
  var x: int := 0;
  x := 2;
  assert x == 2
};
-/
#guard_msgs in
#eval printLifted ["impure", "multi_out"] <|
#strata
program Laurel;
procedure test() {
  var x: int := 0;
  assert (x := 2) == 2
};
#end

/-! ## Imperative calls in assume are lifted -/

/--
info: procedure impure(): int
{
  var x: int := 0;
  x := x + 1;
  x
};
procedure test()
{
  var $cndtn_0: int := impure();
  assume $cndtn_0 == 1
};
-/
#guard_msgs in
#eval printLifted ["impure", "multi_out"] <|
#strata
program Laurel;
procedure impure(): int {
  var x: int := 0;
  x := x + 1;
  x
};
procedure test() {
  assume impure() == 1
};
#end

/-! ## Multi-output calls in expression position produce a single (broken) target.
    This is intentional — multi-output calls should not appear in expression position.
    Resolution should emit a diagnostic for this case. -/

/--
info: procedure multi_out(x: int)
  returns (r: int, extra: int)
{
  r := x + 1;
  extra := x + 2
};
procedure test()
{
  var $cndtn_0: BUG_MultiValuedExpr := multi_out(5);
  assert $cndtn_0 == 6
};
-/
#guard_msgs in
#eval printLifted ["impure", "multi_out"] <|
#strata
program Laurel;
procedure multi_out(x: int) returns (r: int, extra: int) {
  r := x + 1;
  extra := x + 2
};
procedure test() {
  assert multi_out(5) == 6
};
#end

/-! ## Statement calls preserve earlier values across later assignments -/

/--
info: procedure writeHeap(c: int, value: int, heap: int)
  returns (heap: int, written: int)
  opaque;
procedure consume(c: int, before: int, written: int, heap: int)
  opaque;
procedure reproduce()
  opaque
{
  var heap: int := 2;
  var $heap_0: int := heap;
  assign heap, var written: int := writeHeap(0, 5, heap);
  consume(0, $heap_0, {
    written
  }, heap);
  consume(0, heap, 0, heap)
};
-/
#guard_msgs in
#eval printLifted ["writeHeap", "consume"] <|
#strata
program Laurel;
procedure writeHeap(c: int, value: int, heap: int)
  returns (heap: int, written: int)
  opaque;
procedure consume(c: int, before: int, written: int, heap: int)
  opaque;
procedure reproduce()
  opaque
{
  var heap: int := 2;
  consume(0, heap, {
    assign heap, var written: int := writeHeap(0, 5, heap);
    written
  }, heap);
  consume(0, heap, 0, heap)
};
#end

/-! ## Snapshots taken in a condition do not escape the statement

An assigning condition builds a before-snapshot the same way a call argument
does. That snapshot is only valid for occurrences *earlier in the same
statement*, so neither the statement after the `if`/`while` nor the guarded body
may read it — they must see the live variable. -/

/--
info: procedure consume(c: int, v: int)
  opaque;
procedure ifCondLeaksToNextStmt()
  opaque
{
  var x: int := 1;
  var $x_0: int := x;
  x := 5;
  if $x_0 + {
    x
  } > 0
    then {
      {
        
      }
    };
  consume(0, x)
};
-/
#guard_msgs in
#eval printLifted ["consume"] <|
#strata
program Laurel;
procedure consume(c: int, v: int)
  opaque;
procedure ifCondLeaksToNextStmt()
  opaque
{
  var x: int := 1;
  if x + { x := 5; x } > 0 then { };
  consume(0, x)
};
#end

/--
info: procedure consume(c: int, v: int)
  opaque;
procedure whileCondLeaksToNextStmt()
  opaque
{
  var x: int := 1;
  {
    var $x_0: int := x;
    x := 5;
    if $x_0 + {
      x
    } > 0
      then {
        {
          {
            
          };
          goto $while_0
        }
      }
  }$while_0;
  consume(0, x)
};
-/
#guard_msgs in
#eval printLoweredLifted ["consume"] <|
#strata
program Laurel;
procedure consume(c: int, v: int)
  opaque;
procedure whileCondLeaksToNextStmt()
  opaque
{
  var x: int := 1;
  while (x + { x := 5; x } > 0) { };
  consume(0, x)
};
#end

/--
info: procedure consume(c: int, v: int)
  opaque;
procedure ifCondLeaksIntoBranch()
  opaque
{
  var x: int := 1;
  var $x_0: int := x;
  x := 5;
  if $x_0 + {
    x
  } > 0
    then {
      {
        consume(0, x)
      }
    };
  consume(1, x)
};
-/
#guard_msgs in
#eval printLifted ["consume"] <|
#strata
program Laurel;
procedure consume(c: int, v: int)
  opaque;
procedure ifCondLeaksIntoBranch()
  opaque
{
  var x: int := 1;
  if x + { x := 5; x } > 0 then { consume(0, x) };
  consume(1, x)
};
#end

/--
info: procedure consume(c: int, v: int)
  opaque;
procedure whileCondLeaksIntoBody()
  opaque
{
  var x: int := 1;
  {
    var $x_0: int := x;
    x := 5;
    if $x_0 + {
      x
    } > 0
      then {
        {
          {
            consume(0, x)
          };
          goto $while_0
        }
      }
  }$while_0;
  consume(1, x)
};
-/
#guard_msgs in
#eval printLoweredLifted ["consume"] <|
#strata
program Laurel;
procedure consume(c: int, v: int)
  opaque;
procedure whileCondLeaksIntoBody()
  opaque
{
  var x: int := 1;
  while (x + { x := 5; x } > 0) { consume(0, x) };
  consume(1, x)
};
#end

/-! ## Regions evaluated after the condition also read live variables

A loop invariant is evaluated at the loop head, and an `if`-expression's branches
run after its condition, so neither may inherit a snapshot the condition took.
(The `while` goldens here and above also show a condition's assignment being
lifted out of the loop: it runs before the loop and again at the end of every
iteration, before the next test of the condition.) -/

/--
info: procedure consume(c: int, v: int)
  opaque;
procedure invariantReadsLiveVar()
  opaque
{
  var x: int := 1;
  {
    var $x_0: int := x;
    x := 5;
    if $x_0 + {
      x
    } > 0
      then {
        {
          {
            
          };
          goto $while_0
        }
      }
  }$while_0
    invariant x >= 0;
  consume(0, x)
};
-/
#guard_msgs in
#eval printLoweredLifted ["consume"] <|
#strata
program Laurel;
procedure consume(c: int, v: int)
  opaque;
procedure invariantReadsLiveVar()
  opaque
{
  var x: int := 1;
  while (x + { x := 5; x } > 0) invariant x >= 0 { };
  consume(0, x)
};
#end

/--
info: procedure consume(c: int, v: int)
  opaque;
procedure exprIfBranchesReadLiveVar()
  opaque
{
  var x: int := 1;
  var $x_0: int := x;
  x := 5;
  var z: int := if $x_0 + {
    x
  } > 0
    then x
    else x + 1;
  consume(0, z)
};
-/
#guard_msgs in
#eval printLifted ["consume"] <|
#strata
program Laurel;
procedure consume(c: int, v: int)
  opaque;
procedure exprIfBranchesReadLiveVar()
  opaque
{
  var x: int := 1;
  var z: int := (if x + { x := 5; x } > 0 then x else x + 1);
  consume(0, z)
};
#end

/-! ## An occurrence evaluated before the condition still gets the snapshot

The counterpart to the tests above: visiting the branches before the condition
must not stop the condition's substitution from reaching earlier arguments. -/

/--
info: procedure consume(c: int, v: int, w: int)
  opaque;
procedure earlierArgSeesSnapshot()
  opaque
{
  var x: int := 1;
  var $x_0: int := x;
  x := 5;
  consume(0, $x_0, if {
    x
  } > 0
    then 7
    else 8);
  consume(1, x, 0)
};
-/
#guard_msgs in
#eval printLifted ["consume"] <|
#strata
program Laurel;
procedure consume(c: int, v: int, w: int)
  opaque;
procedure earlierArgSeesSnapshot()
  opaque
{
  var x: int := 1;
  consume(0, x, (if { x := 5; x } > 0 then 7 else 8));
  consume(1, x, 0)
};
#end

/-! ## Var declarations in blocks are lifted when their variable is read

    When a block contains a var declaration followed by asserts/assumes that
    reference the declared variable, the var declaration is lifted to statement
    level alongside the asserts/assumes. This keeps it in scope for the lifted
    statements. This is needed for quantifier proof procedures where the proof
    block introduces a havoced variable. -/

/--
info: procedure test()
{
  var x: int;
  assume x * x >= 0;
  assert {
    x * x >= 0
  }
};
-/
#guard_msgs in
#eval printLifted [] <|
#strata
program Laurel;
procedure test() {
  assert { var x: int; assume x * x >= 0; x * x >= 0 }
};
#end

/-! ## Var declarations must not be spuriously lifted across procedures

    `liftedVarRefs` must not leak between procedures. If procedure A reads `x`,
    a `var x` inside a block expression in procedure B must NOT be lifted —
    it is a distinct variable that was never read by a lifted statement in B. -/

/--
info: procedure readsX()
{
  var x: int := 5;
  assert x == 5
};
procedure hasXInBlock()
{
  var y: int := {
    var x: int;
    x
  };
  assert y == 0
};
-/
#guard_msgs in
#eval printLifted [] <|
#strata
program Laurel;
procedure readsX() {
  var x: int := 5;
  assert x == 5
};
procedure hasXInBlock() {
  var y: int := { var x: int; x };
  assert y == 0
};
#end

/-! ## A `Var (.Declare ..)` with no `uniqueId` is a loud error

    Hoisting a declaration requires identifying it, and the lifter identifies
    declarations by `uniqueId`. A `Declare` without one means Resolution did not
    run (or a pass produced a node it never saw), which the lifter reports rather
    than silently leaving the declaration where it is — a silent pass-through
    would strand the declaration below its uses and surface much later as a
    confusing "not defined" resolution failure.

    Reached here by handing the lifter an unresolved program, since a resolved
    one always has ids. -/

/--
info: Var (.Declare x) has no uniqueId
-/
#guard_msgs in
#eval printLiftErrorUnresolved [] <|
#strata
program Laurel;
procedure test() {
  assert { var x: int; assume x * x >= 0; x * x >= 0 }
};
#end

/-! ### The pass reports it as a `StrataBug`, leaving the program untouched -/

/--
info: procedures unchanged: true
{ category := "error", impact := Strata.Pipeline.MessageImpact.internalError }: Internal error in LiftImperativeExpressions: Var (.Declare x) has no uniqueId
-/
#guard_msgs in
#eval printLiftPassDiagnosticsUnresolved <|
#strata
program Laurel;
procedure test() {
  assert { var x: int; assume x * x >= 0; x * x >= 0 }
};
#end

/-! ## Nothing is hoisted out of a quantifier

    A quantifier body is a spec position under a binder: hoisting out of it would
    both strand references to the bound variable outside its scope and collapse a
    per-instantiation evaluation into a single one before the quantifier. So the
    body is left untransformed — the declaration below stays inside the `forall`,
    where `x` is in scope, and `InlineLocalVariables` folds it away afterwards. -/

/--
info: procedure binderLocalNoProof()
  opaque
{
  assert forall(x: int) => {
    var t: int := x * x;
    t >= 0
  }
};
-/
#guard_msgs in
#eval printLifted [] <|
#strata
program Laurel;
procedure binderLocalNoProof() opaque {
  assert forall(x: int) => { var t: int := x * x; t >= 0 }
};
#end

/-! ## A construct lifted whole is snapshotted for the operands on its left

An operand to the left of a lifted `if` must read the value from before it. Each case
notes the value the source computes. -/

/-! `b = true`: the left `x` is 1 and the `if` makes it 2 and yields 2, so
`y = 3`. Reading `x` live after the lifted `if` would give 4. -/

/--
info: procedure demo(b: bool)
  returns (y: int)
  opaque
{
  var x: int := 1;
  var $x_0: int := x;
  var $cndtn_0: int;
  if b
    then {
      x := x + 1;
      $cndtn_0 := {
        x
      }
    }
    else {
      x := x + 2;
      $cndtn_0 := {
        x
      }
    };
  y := $x_0 + $cndtn_0;
  return y
};
-/
#guard_msgs in
#eval printLifted [] <|
#strata
program Laurel;
procedure demo(b: bool) returns (y: int)
  opaque
{
  var x: int := 1;
  y := x + (if b then { x := x + 1 } else { x := x + 2 });
  return y
};
#end

/-! ### Both left operands share one snapshot, across a lifted `if`

The `if` does not assign `x`, but the assignment after it does, so the two left
operands read the same snapshot, taken above the `if`. `c = true` gives
`1 + 1 + 1 + 5 = 8`. -/

/--
info: procedure sharedSnapshot(c: bool)
  returns (y: int)
  opaque
{
  var x: int := 1;
  var z: int := 0;
  var $x_0: int := x;
  var $cndtn_0: int;
  if c
    then {
      z := 1;
      $cndtn_0 := {
        z
      }
    }
    else {
      z := 2;
      $cndtn_0 := {
        z
      }
    };
  x := 5;
  y := $x_0 + $x_0 + $cndtn_0 + x;
  return y
};
-/
#guard_msgs in
#eval printLifted [] <|
#strata
program Laurel;
procedure sharedSnapshot(c: bool) returns (y: int)
  opaque
{
  var x: int := 1;
  var z: int := 0;
  y := x + x + (if c then { z := 1 } else { z := 2 }) + (x := 5);
  return y
};
#end

/-! ### An assigning condition

Only the condition assigns `x`, so the snapshot comes from what the condition
lifts. `b = true` gives `1 + 10 = 11`. -/

/--
info: procedure condAssigns(b: bool)
  returns (y: int)
  opaque
{
  var x: int := 1;
  var z: int := 0;
  var $x_0: int := x;
  x := x + 1;
  var $cndtn_0: int;
  if {
    b
  }
    then {
      z := 10;
      $cndtn_0 := {
        z
      }
    }
    else {
      z := 20;
      $cndtn_0 := {
        z
      }
    };
  y := $x_0 + $cndtn_0;
  return y
};
-/
#guard_msgs in
#eval printLifted [] <|
#strata
program Laurel;
procedure condAssigns(b: bool) returns (y: int)
  opaque
{
  var x: int := 1;
  var z: int := 0;
  y := x + (if { x := x + 1; b } then { z := 10 } else { z := 20 });
  return y
};
#end

/-! ### A lifted condition reads the variable itself

The first `if` runs before everything to its right, so its condition reads `x`:
neither the snapshot taken for the later `x` nor one of its own. `c = true` gives
`1 + -5 + -5 + 7 = -2`. -/

/--
info: procedure condReadsLive(c: bool)
  returns (y: int)
  opaque
{
  var x: int := 1;
  var z: int := 0;
  var $cndtn_1: int;
  if x > 0
    then {
      z := 1;
      $cndtn_1 := {
        z
      }
    }
    else {
      z := 2;
      $cndtn_1 := {
        z
      }
    };
  var $cndtn_0: int;
  if c
    then {
      x := -5;
      $cndtn_0 := {
        x
      }
    }
    else {
      $cndtn_0 := {
        0
      }
    };
  var $x_0: int := x;
  x := 7;
  y := $cndtn_1 + $cndtn_0 + $x_0 + x;
  return y
};
-/
#guard_msgs in
#eval printLifted [] <|
#strata
program Laurel;
procedure condReadsLive(c: bool) returns (y: int)
  opaque
{
  var x: int := 1;
  var z: int := 0;
  y := (if x > 0 then { z := 1 } else { z := 2 }) + (if c then { x := -5 } else { 0 }) + x + (x := 7);
  return y
};
#end

/-! ### A declaration is hoisted above a lifted assignment to it

Nothing lifted reads `t`, but the lifted `t := 5` must still land below the
declaration. `y = 5 + 1 = 6`. -/

/--
info: procedure declHoistedForWrite()
  returns (y: int)
  opaque
{
  var t: int;
  t := 5;
  y := {
    t + 1
  };
  return y
};
-/
#guard_msgs in
#eval printLifted [] <|
#strata
program Laurel;
procedure declHoistedForWrite() returns (y: int)
  opaque
{
  y := { var t: int; (t := 5) + 1 };
  return y
};
#end

/-! ### The other constructs lifted whole

An imperative call, an `assert` condition and an assignment's value. -/

/-! The argument assigns `x` before the call, so the left operand reads 1 and the
result is `1 + 2 = 3`. -/

/--
info: procedure impure(v: int)
  returns (r: int)
  opaque
{
  return v
};
procedure callArgAssigns()
  returns (y: int)
  opaque
{
  var x: int := 1;
  var $x_0: int := x;
  x := x + 1;
  var $cndtn_0: int := impure({
    x
  });
  y := $x_0 + $cndtn_0;
  return y
};
-/
#guard_msgs in
#eval printLifted ["impure"] <|
#strata
program Laurel;
procedure impure(v: int) returns (r: int)
  opaque
{
  return v
};
procedure callArgAssigns() returns (y: int)
  opaque
{
  var x: int := 1;
  y := x + impure({ x := x + 1; x });
  return y
};
#end

/-! An `assert` or `assume` condition may assign, and each is hoisted above the
statement that contained it, so `y = 1 + 1 + 3 = 5`. -/

/--
info: procedure assertCondAssigns()
  returns (y: int)
  opaque
{
  var x: int := 1;
  var w: int := 1;
  var $w_0: int := w;
  var $x_0: int := x;
  x := 5;
  assert x > 0;
  w := 6;
  assume w > 0;
  y := $w_0 + $x_0 + {
    3
  };
  return y
};
-/
#guard_msgs in
#eval printLifted [] <|
#strata
program Laurel;
procedure assertCondAssigns() returns (y: int)
  opaque
{
  var x: int := 1;
  var w: int := 1;
  y := w + x + { assert (x := 5) > 0; assume (w := 6) > 0; 3 };
  return y
};
#end

/-! ### A block computes no value for the elements it discards

Only the last element's value is the block's. So `x := 1` and `x := 4` get no
snapshot although `x` is assigned again later, the `x` compared with the call is
not read, and neither the `if` nor the call gets a temporary. `c = true` gives `5`. -/

/--
info: procedure impure(v: int)
  returns (r: int)
  opaque
{
  return v
};
procedure discardedValues(c: bool)
  returns (y: int)
  opaque
{
  var x: int := 0;
  x := 1;
  if c
    then {
      x := 2;
      {
        x
      }
    }
    else {
      x := 3;
      {
        x
      }
    };
  x := 4;
  impure(x);
  x := 5;
  y := {
    x
  };
  return y
};
-/
#guard_msgs in
#eval printLifted ["impure"] <|
#strata
program Laurel;
procedure impure(v: int) returns (r: int)
  opaque
{
  return v
};
procedure discardedValues(c: bool) returns (y: int)
  opaque
{
  var x: int := 0;
  y := { x := 1; (if c then { x := 2 } else { x := 3 }); { x := 4 }; x == impure(x); x := 5; x };
  return y
};
#end

/-! A loop in a lifted branch is lifted whole, so its body stays inside it and runs
on every iteration. `c = true` gives `0 + 3 = 3`. -/

/--
info: procedure loopInBranch(c: bool)
  returns (y: int)
  opaque
{
  var x: int := 0;
  var i: int := 0;
  var $x_0: int := x;
  var $cndtn_0: int;
  if c
    then {
      {
        if i < 3
          then {
            {
              {
                x := x + 1;
                i := i + 1
              };
              goto $while_0
            }
          }
      }$while_0;
      $cndtn_0 := {
        x
      }
    }
    else {
      $cndtn_0 := {
        0
      }
    };
  y := $x_0 + $cndtn_0;
  return y
};
-/
#guard_msgs in
#eval printLoweredLifted [] <|
#strata
program Laurel;
procedure loopInBranch(c: bool) returns (y: int)
  opaque
{
  var x: int := 0;
  var i: int := 0;
  y := x + (if c then { while (i < 3) { x := x + 1; i := i + 1 }; x } else { 0 });
  return y
};
#end

end Laurel
