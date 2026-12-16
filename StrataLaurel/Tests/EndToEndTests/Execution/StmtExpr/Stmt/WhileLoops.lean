/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure countDown()
  entry
  opaque
{
    var i: int := 3;
    while(i > 0)
      invariant i >= 0
    {
        i := i - 1
    };
    check i == 0
};

procedure countUp()
  entry
  opaque
{
    var n: int := 5;
    var i: int := 0;
    while(i < n)
      invariant i >= 0
      invariant i <= n
    {
        i := i + 1
    };
    check i == n
};
#end

/-! ## Loop-invariant failures point at the specific invariant

These negative tests pin each failing loop invariant's diagnostic to that
invariant's own source range (per-invariant source ranges threaded through
loop elimination), rather than the whole loop. -/

-- No Core interpreter: it does not check loop invariants, so the annotated invariant failure never fires.
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure badInitialInvariant()
  opaque
{
    var i: int := -1;
    while(i < 10)
      invariant i >= 0
//              ^^^^^^ error: loop invariant 0 on entry does not hold
    {
        i := i + 1
    }
};

procedure runAll()
  entry
  opaque
{
    badInitialInvariant()
};
// current cortex-interpret: missing L7 error: loop invariant 0 on entry does not hold
// current cortex-interpret: extra L7 error: loop invariant does not hold
#end

-- No Core interpreter: it does not check loop invariants, so the annotated invariant failure never fires.
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure secondInvariantFails()
  opaque
{
    var i: int := 0;
    var j: int := -1;
    while(i < 10)
      invariant i >= 0
      invariant j >= 0
//              ^^^^^^ error: loop invariant 1 on entry does not hold
    {
        i := i + 1;
        j := j + 1
    }
};

procedure runAll()
  entry
  opaque
{
    secondInvariantFails()
};
// current cortex-interpret: missing L9 error: loop invariant 1 on entry does not hold
// current cortex-interpret: extra L9 error: loop invariant does not hold
#end

/-! ## An invariant is checked before the condition, which may assign

The loop head precedes the condition: an invariant is checked on entry and after each run of
the body, and only then is the condition evaluated. So an assignment in the condition is not
yet visible to the invariant, in the verifier and in the Laurel interpreter alike. -/

-- No Core interpreter: it does not check loop invariants, so the annotated invariant failure never fires.
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure invariantIsCheckedBeforeTheConditionAssigns()
  entry
  opaque
{
    var x: int := 1;
    while({ x := 5; x } < 0)
      invariant x == 5
//              ^^^^^^ error: loop invariant 0 on entry does not hold
    {
    };
    check x == 5
};
// current cortex-interpret: missing L8 error: loop invariant 0 on entry does not hold
// current cortex-interpret: extra L8 error: loop invariant does not hold
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure invariantHoldsBeforeTheConditionAssigns()
  entry
  opaque
{
    var x: int := 1;
    while({ x := 5; x } < 0)
      invariant x == 1
    {
    }
};
#end

/-! A divergent loop stops on the Laurel interpreter's step budget rather than
running on. -/

/-- error: out of fuel
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure spin()
  entry
  opaque
{
  var i: int := 0;
  while (true) {
    i := i + 1
  }
};
// current cortex-interpret: extra L7 error: the run stops here: resource-limit: out of fuel
#end

/-- error: out of fuel
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure spinAroundInnerLoop()
  entry
  opaque
{
  var i: int := 0;
  while (true) {
    var j: int := 0;
    while (j < 100) {
      j := j + 1
    };
    i := i + 1
  }
};
// current cortex-interpret: extra L10 error: the run stops here: resource-limit: out of fuel
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure longBracedLoop()
  entry
  opaque
{
  var i: int := 0;
  while (i < 600000) {
    i := i + 1
  };
  check i == 600000
};
// current cortex-interpret: extra L7 error: the run stops here: resource-limit: out of fuel
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure longLabelledLoop()
  entry
  opaque
{
  var i: int := 0;
  while (i < 600000) {
    i := i + 1;
    if (i == 0) then { exit next }
  } next;
  check i == 600000
};
// current cortex-interpret: extra L7 error: the run stops here: resource-limit: out of fuel
#end

/-- error: out of fuel
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure labelledLoopsShareBudget()
  entry
  opaque
{
  var i: int := 0;
  while (i < 600000) {
    i := i + 1;
    if (i == 0) then { exit first }
  } first;
  var j: int := 0;
  while (j < 600000) {
    j := j + 1;
    if (j == 0) then { exit second }
  } second
};
// current cortex-interpret: extra L7 error: the run stops here: resource-limit: out of fuel
#end
