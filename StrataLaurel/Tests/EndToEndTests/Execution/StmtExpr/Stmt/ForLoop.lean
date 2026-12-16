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
procedure sumToThree()
  entry
  opaque
{
  var sum: int := 0;
  for (var i: int := 0; i < 3; i := i + 1)
    invariant sum >= 0
    invariant sum <= 3
    invariant i >= 0
    invariant i <= 3
    invariant sum == i
  {
    sum := sum + 1
  };
  check sum == 3
};
#end

/-! ## `for`-loop invariant failures point at the specific invariant

Each failing invariant's diagnostic is pinned to that invariant's own source
range (per-invariant source ranges threaded through loop elimination), rather
than the whole loop. -/

/-! ### The initial invariant fails on entry -/

-- The Core interpreter does not check loop invariants; the verifier and the Laurel
-- interpreter both report the failing one.
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure forBadInitialInvariant()
  entry
  opaque
{
    var sum: int := -1;
    for(var i: int := 0; i < 10; i := i + 1)
      invariant sum >= 0
//              ^^^^^^^^ error: loop invariant 0 on entry does not hold
    {
        sum := sum + 1
    }
};
// current cortex-interpret: missing L8 error: loop invariant 0 on entry does not hold
// current cortex-interpret: extra L8 error: loop invariant does not hold
#end

/-! ### A later invariant fails while earlier ones hold -/

-- The Core interpreter is skipped for the same reason as above.
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure forSecondInvFails()
  entry
  opaque
{
    var j: int := -1;
    for(var i: int := 0; i < 10; i := i + 1)
      invariant i >= 0
      invariant j >= 0
//              ^^^^^^ error: loop invariant 1 on entry does not hold
    {
        j := j + 1
    }
};
// current cortex-interpret: missing L9 error: loop invariant 1 on entry does not hold
// current cortex-interpret: extra L9 error: loop invariant does not hold
#end
