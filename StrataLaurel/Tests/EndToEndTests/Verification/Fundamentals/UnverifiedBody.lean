/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # Unverified procedures

A procedure marked `unverified` keeps its body as its definition for callers, but the body is trusted
rather than checked: nothing inside it is reported. Callers still meet the procedure's preconditions.
Each case pins both directions, so none can pass because the body went missing: what the caller
proves from the body, and a wrong value it refutes. -/

/-! ## A transparent body

The assertion, the division and the range of the `int32` result would each be reported in a verified
procedure (see `verifiedBody`). -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
constrained int32 = x: int where -2147483648 <= x && x <= 2147483647 witness 0

procedure unverifiedBody(x: int, y: int): int32
  unverified
{
  check false;
  var z: int := x / y;
  return x + y
};

procedure callsUnverifiedBody() opaque {
  check unverifiedBody(2, 1) == 3;
  check unverifiedBody(2, 1) == 4
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L14 error: assertion does not hold
// current cortex-verify: extra L7 error: assertion does not hold
// current cortex-verify: extra L8 error: divisor is non-zero does not hold
// current cortex-verify: extra L4 error: assertion does not hold
// current cortex-verify: extra L13 error: assertion could not be proved
// current cortex-verify: extra L14 error: assertion could not be proved
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
constrained int32 = x: int where -2147483648 <= x && x <= 2147483647 witness 0

procedure verifiedBody(x: int, y: int): int32
{
  check false;
//^^^^^^^^^^^ error: assertion does not hold
  var z: int := x / y;
//              ^^^^^ error: divisor is non-zero does not hold
  return x + y
//^^^^^^^^^^^^ error: assertion does not hold
};

procedure callsVerifiedBody() opaque {
  check verifiedBody(2, 1) == 3
};
// current cortex-verify: missing L10 error: assertion does not hold
// current cortex-verify: extra L4 error: assertion does not hold
// current cortex-verify: extra L15 error: assertion could not be proved
#end

/-! ## A transparent body without proof steps

Such a body has no procedure of its own, only the function a caller reads; its obligations are
suppressed there. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
constrained int32 = x: int where -2147483648 <= x && x <= 2147483647 witness 0

procedure unverifiedPure(x: int, y: int): int32
  unverified
{
  return x / y + x
};

procedure callsUnverifiedPure() opaque {
  check unverifiedPure(6, 3) == 8;
  check unverifiedPure(6, 3) == 9
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L12 error: assertion does not hold
// current cortex-verify: extra L7 error: divisor is non-zero does not hold
// current cortex-verify: extra L4 error: assertion does not hold
// current cortex-verify: extra L11 error: assertion could not be proved
// current cortex-verify: extra L12 error: assertion could not be proved
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
constrained int32 = x: int where -2147483648 <= x && x <= 2147483647 witness 0

procedure verifiedPure(x: int, y: int): int32
{
  return x / y + x
//^^^^^^^^^^^^^^^^ error: assertion does not hold
//       ^^^^^ error: divisor is non-zero does not hold
};

procedure callsVerifiedPure() opaque {
  check verifiedPure(6, 3) == 8
};
// current cortex-verify: missing L6 error: assertion does not hold
// current cortex-verify: extra L4 error: assertion does not hold
// current cortex-verify: extra L12 error: assertion could not be proved
#end

/-! ## A heap-writing transparent body

The caller sees what the body writes, and cannot prove a field unchanged. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
composite Cell { var v: int }

procedure unverifiedWritesHeap(c: Cell)
  unverified
{
  check false;
  c#v := 9
};

procedure callsUnverifiedWritesHeap(c: Cell) opaque modifies c
{
  var before: int := c#v;
  unverifiedWritesHeap(c);
  check c#v == 9;
  check c#v == before
//^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L16 error: assertion does not hold
// current cortex-verify: extra L7 error: assertion does not hold
// current cortex-verify: extra L15 error: assertion could not be proved
// current cortex-verify: extra L16 error: assertion could not be proved
#end

/-! ## A precondition stays a caller's obligation -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
procedure unverifiedWithPrecondition(x: int): int
  requires x > 0
  unverified
{
  check false;
  return x + 1
};

procedure callsUnverifiedWithPrecondition() opaque {
  check unverifiedWithPrecondition(1) == 2;
  var y: int := unverifiedWithPrecondition(0)
//              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: precondition does not hold
};
// current cortex-verify: missing L12 error: precondition does not hold
// current cortex-verify: extra L6 error: assertion does not hold
// current cortex-verify: extra L11 error: assertion could not be proved
// current cortex-verify: extra L12 error: precondition could not be proved
#end

/-! ## An opaque body

The contract is trusted and the body is not checked against it. The caller assumes the
postcondition, and nothing more. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
constrained int32 = x: int where -2147483648 <= x && x <= 2147483647 witness 0

procedure unverifiedOpaque(x: int, y: int) returns (r: int32)
  unverified
  opaque
  ensures r == x + y
{
  check false;
  r := x / 0
};

procedure callsUnverifiedOpaque() opaque {
  var r: int := unverifiedOpaque(1, 2);
  check r == 3;
  check r == 4
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L16 error: assertion does not hold
// current cortex-verify: extra L9 error: assertion does not hold
// current cortex-verify: extra L10 error: divisor is non-zero does not hold
// current cortex-verify: extra L4 error: assertion does not hold
// current cortex-verify: extra L7 error: postcondition does not hold
// current cortex-verify: extra L16 error: assertion could not be proved
#end

/-! ## A recursive definition without `decreases`

A verified recursive function must give a `decreases` clause or a `@[cases]` parameter
(`RecursionRequiresDecreases`). An unverified one is trusted to terminate, so none is required. The
Core back end gives an integer-recursive function a definition only under `recursiveFnsAsDefineFunRec`,
so the caller reads the value there. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
procedure unverifiedFact(n: int): int
  unverified
{
  return if n <= 0 then 1 else n * unverifiedFact(n - 1)
};
#end

#guard_msgs (drop info) in
#eval testLaurelVerification (options := { verifyOptions :=
    { Core.VerifyOptions.default with useArrayTheory := true, recursiveFnsAsDefineFunRec := true } }) <|
#strata
program Laurel;
procedure unverifiedFact(n: int): int
  unverified
{
  return if n <= 0 then 1 else n * unverifiedFact(n - 1)
};

procedure callsUnverifiedFact() opaque {
  check unverifiedFact(3) == 6;
  check unverifiedFact(3) == 7
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion could not be proved
};
// current cortex-verify: extra L9 error: assertion could not be proved
#end
