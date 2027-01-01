/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! A transparent body may jump forward to a later sibling block, as a front end that
translates a control-flow graph emits it: the jump continues with that block and what
follows it. A jump back to a block's start is a loop, which a transparent body still
cannot hold. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
procedure sign(x: int) returns (r: int)
{
  { if (x >= 0) then { goto nonneg }; r := -1; goto done } test;
  { r := 1 } nonneg;
  { } done
};

procedure callerVerifies() opaque {
  var a: int := sign(5);
  check a == 1;
  var b: int := sign(-2);
  check b == -1
};

procedure callerFails() opaque {
  var a: int := sign(5);
  check a == 2
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L18 error: assertion does not hold
// current cortex-verify: extra L11 error: assertion could not be proved
// current cortex-verify: extra L13 error: assertion could not be proved
// current cortex-verify: extra L18 error: assertion could not be proved
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
procedure skipsTheMiddle(x: int) returns (r: int)
{
  r := 0;
  { if (x > 0) then { exit last }; r := 1 } first;
  { r := r + 10 } middle;
  { r := r + 100 } last
};

procedure callerVerifies() opaque {
  var a: int := skipsTheMiddle(-1);
  check a == 111
};

procedure callerFails() opaque {
  var a: int := skipsTheMiddle(-1);
  check a == 11
//^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L17 error: assertion does not hold
// current cortex-verify: extra L12 error: assertion could not be proved
// current cortex-verify: extra L17 error: assertion could not be proved
#end

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
procedure loopsBack(n: int) returns (r: int)
{
  var i: int := 0;
  {
//^^^^^^ error: loops are not YET supported in transparent bodies or contracts
    if (i >= n) then { exit head };
    i := i + 1;
    goto head
  } head;
  r := i
};
// current cortex-verify: missing L5 error: loops are not YET supported in transparent bodies or contracts
#end

/-! A label may be reused: the `exit L` inside the first block leaves that block, not the later
sibling `L`, so the first jump to `L` below does not become a jump past the `r := r + 1`. -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure f(x: int) returns (r: int) {
  r := 0;
  {
    { if (x > 0) then { exit L }; r := 5 } L;
    r := r + 1
  } w;
  { r := r + 100 } L
};

procedure callerChecked() opaque {
  var a: int := f(1);
  check a == 101
};

procedure callerRefuted() opaque {
  var a: int := f(1);
  check a == 0
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L19 error: assertion does not hold
// current cortex-verify: extra L14 error: assertion could not be proved
// current cortex-verify: extra L19 error: assertion could not be proved
#end
