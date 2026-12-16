/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## What a loop condition lifts runs before every test of the condition

The operands of `/`, `%`, `/t` and `%t`, and of a call of a procedure with a precondition, are
lifted out of a loop condition into statements, with the check of the precondition. They run
before the loop and again at the end of every iteration, so the condition reads the operands'
current values and the precondition is checked at every test. A jump in the condition is lifted
too, and leaves the loop.

In each procedure that ends in `assert false`, the loop stops after a few iterations, so the
assertion is reached and fails. In `divisorReachesZero` the divisor reaches `0` in the fourth
test of the condition; the failed maintenance of the invariant follows from that division. In
`guardedDivisorReachesZero` the division is the second operand of `&&`, whose first operand
`x != 0` guards it: the divisor is checked under that guard at every test and no check fails
before `assert false`. In `blockInCondition` the condition is a block whose item before the
last one has no effect. `exitInLabelledCondition` is `exitInCondition` with the condition a
labelled block whose `exit` targets another label: the block keeps its value. -/

#eval testLaurelVerification <|
#strata
program Laurel;
procedure divLoop() opaque {
  var x: int := 1;
  while (10 / x > 2) invariant x >= 1 { x := x + 1 };
  check false
//^^^^^^^^^^^ error: assertion could not be proved
};
procedure modLoop() opaque {
  var x: int := 1;
  while (x % 10 < 9) invariant x >= 1 { x := x + 1 };
  check false
//^^^^^^^^^^^ error: assertion could not be proved
};
procedure divTLoop() opaque {
  var x: int := 1;
  while (10 /t x > 2) invariant x >= 1 { x := x + 1 };
  check false
//^^^^^^^^^^^ error: assertion could not be proved
};
procedure modTLoop() opaque {
  var x: int := 1;
  while (x %t 10 < 9) invariant x >= 1 { x := x + 1 };
  check false
//^^^^^^^^^^^ error: assertion could not be proved
};
procedure selectLoop(s: Sequence<int>)
  requires 0 < seqLength(s) && seqSelect(s, 0) > 0
  opaque
{
  var t: Sequence<int> := s;
  while (seqSelect(t, 0) > 0) invariant 0 < seqLength(t) { t := seqUpdate(t, 0, 0) };
  check false
//^^^^^^^^^^^ error: assertion could not be proved
};
procedure divisorReachesZero() opaque {
  var x: int := 3;
  while (10 / x > 2) invariant x >= 0 { x := x - 1 }
//       ^^^^^^ error: divisor is non-zero could not be proved
//                             ^^^^^^ error: loop invariant 0 maintained could not be proved
};
procedure guardedDivisorReachesZero() opaque {
  var x: int := 3;
  while (x != 0 && 10 / x > 2) invariant x >= 0 { x := x - 1 };
  check false
//^^^^^^^^^^^ error: assertion could not be proved
};
procedure blockInCondition() opaque {
  var x: int := 1;
  while ({ x + 1; 10 / x > 2 }) invariant x >= 1 { x := x + 1 };
  check false
//^^^^^^^^^^^ error: assertion could not be proved
};
procedure exitInCondition() opaque {
  var x: int := 0;
  {
    while ({ if (x > 5) then { exit L }; true }) invariant 0 <= x { x := x + 1 }
  } L;
  check x > 5
};
procedure exitInLabelledCondition() opaque {
  var x: int := 0;
  {
    while ({ { if (x > 5) then { exit L }; true } B }) invariant 0 <= x { x := x + 1 }
  } L;
  check x > 5
};
procedure exitInConditionReached() opaque {
  var x: int := 0;
  {
    while ({ if (x > 5) then { exit L }; true }) invariant 0 <= x { x := x + 1 }
  } L;
  check false
//^^^^^^^^^^^ error: assertion could not be proved
};
// current cortex-verify: missing L5 error: assertion could not be proved
// current cortex-verify: missing L11 error: assertion could not be proved
// current cortex-verify: missing L17 error: assertion could not be proved
// current cortex-verify: missing L23 error: assertion could not be proved
// current cortex-verify: missing L37 error: divisor is non-zero could not be proved
// current cortex-verify: missing L37 error: loop invariant 0 maintained could not be proved
// current cortex-verify: missing L44 error: assertion could not be proved
// current cortex-verify: missing L50 error: assertion could not be proved
// current cortex-verify: missing L72 error: assertion could not be proved
// current cortex-verify: extra L5 error: assertion does not hold
// current cortex-verify: extra L11 error: assertion does not hold
// current cortex-verify: extra L17 error: assertion does not hold
// current cortex-verify: extra L23 error: assertion does not hold
// current cortex-verify: extra L37 error: divisor is non-zero does not hold
// current cortex-verify: extra L37 error: loop invariant could not be proved
// current cortex-verify: extra L44 error: assertion does not hold
// current cortex-verify: extra L50 error: assertion does not hold
// current cortex-verify: extra L72 error: assertion does not hold
#end
