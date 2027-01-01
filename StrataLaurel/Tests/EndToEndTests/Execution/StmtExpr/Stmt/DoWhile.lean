/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## Post-test `do-while`

`do BODY while(COND) invariant I` is a post-test loop: BODY runs once before
COND is first tested. It parses to a post-test `While` (`postTest := true`),
desugared by the `EliminateDoWhile` pass to a pre-test `while(true)` whose body
ends with `if (!COND) exit`. The invariant `I` is checked at the loop head —
*before* each BODY runs, matching `while`. Gotcha: because the guard is re-tested
only after BODY, an invariant must hold of the *pre-body* state. For
`do { x := x+1 } while(x<3)` the loop exits at x==3, but the head invariant sees
the pre-increment value, so the bound is `x <= 2` (not `x <= 3`). -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure basic()
  entry
  opaque
{
  var x: int := 0;
  do {
    x := x + 1
  } while(x < 3)
    invariant 0 <= x && x <= 2;
  check x == 3
};

procedure runsAtLeastOnce()
  entry
  opaque
{
  var x: int := 5;
  do {
    x := x + 1
  } while(x < 3)
    invariant x == 5;
  check x == 6
};

procedure nested()
  opaque
{
  var x: int := 0;
  do {
    var y: int := 0;
    do {
      y := y + 1
    } while(y < 3)
      invariant 0 <= y
      invariant y <= 2;
    x := x + 1
  } while(x < 3)
    invariant 0 <= x
    invariant x <= 2;
  check x == 3
};

procedure breakOut()
  entry
  opaque
{
  var x: int := 0;
  {
    do {
      x := x + 1;
      if (x >= 2) then { exit early }
    } while(x < 5)
      invariant 0 <= x && x <= 2
  } early;
  check 2 <= x && x <= 3
};

procedure noInvariant()
  entry
  opaque
{
  var x: int := 0;
  do {
    x := x + 1
  } while(x < 3);
  check x >= 3
};
#end

/-! ## A false postcondition is still rejected

Confirms the `while(true)` desugar isn't vacuous: the body's effect reaches the
assertion, so an unprovable assert is reported (not discharged vacuously). -/

-- No interpreters: the annotated failure is "could not be proved", which a concrete run cannot produce.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure falsePostRejected()
  opaque
{
  var x: int := 0;
  do {
    x := x + 1
  } while(x < 3)
    invariant 0 <= x && x <= 2;
  check x == 99
//^^^^^^^^^^^^^ error: assertion could not be proved
};
// current cortex-verify: missing L10 error: assertion could not be proved
// current cortex-verify: extra L10 error: assertion does not hold
#end

/-! ## `do-while` invariant / assertion failures

`do BODY while(COND) invariant I` desugars (via `EliminateDoWhile`) to a
pre-test `while(true)` whose invariant is checked at the loop head — *before*
the first BODY runs — so an invariant that is false on entry is rejected
exactly as for `while`. Each failing invariant's diagnostic is pinned to that
invariant's own source range. -/

/-! ### The initial invariant fails on entry -/

-- No Core interpreter: it does not check loop invariants, so the annotated invariant failure never fires.
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure doWhileBadInitialInvariant()
  opaque
{
    var i: int := -1;
    do {
      i := i + 1
    } while(i < 10)
      invariant i >= 0
//              ^^^^^^ error: loop invariant 0 on entry does not hold
};

procedure runAll()
  entry
  opaque
{
    doWhileBadInitialInvariant()
};
// current cortex-interpret: missing L9 error: loop invariant 0 on entry does not hold
// current cortex-interpret: extra L9 error: loop invariant does not hold
#end

/-! ### A later invariant fails while earlier ones hold -/

-- No Core interpreter: it does not check loop invariants, so the annotated invariant failure never fires.
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure doWhileSecondInvFails()
  opaque
{
    var i: int := 0;
    var j: int := -1;
    do {
      i := i + 1;
      j := j + 1
    } while(i < 10)
      invariant i >= 0
      invariant j >= 0
//              ^^^^^^ error: loop invariant 1 on entry does not hold
};

procedure runAll()
  entry
  opaque
{
    doWhileSecondInvFails()
};
// current cortex-interpret: missing L12 error: loop invariant 1 on entry does not hold
// current cortex-interpret: extra L12 error: loop invariant does not hold
#end
