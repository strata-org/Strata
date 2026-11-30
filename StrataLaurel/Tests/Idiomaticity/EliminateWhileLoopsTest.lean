/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Tests that the `EliminateWhileLoops` pass lowers a `while` to a labelled block that a
backward `goto` restarts, and that `AssertBlockInvariants` keeps the invariants of a
block that a backward `goto` restarts and asserts on entry those of a block that none
restarts (see EliminateWhileLoops.lean).

Uses `runPassForIdiomaticity`, the shared idiomaticity driver.
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/--
info: procedure countDown(n: int)
  opaque
{
  var i: int := n;
  {
    if i > 0
      then {
        {
          i := i - 1
        };
        goto $while_0
      }
  }$while_0
    invariant i >= 0;
  assert i <= 0
};
-/
#guard_msgs in
#eval runPassForIdiomaticity Strata.Laurel.eliminateWhileLoopsPass <|
#strata
program Laurel;
procedure countDown(n: int)
  opaque
{
  var i: int := n;
  while (i > 0)
    invariant i >= 0
  {
    i := i - 1
  };
  assert i <= 0
};
#end

/--
info: procedure nested(n: int)
  opaque
{
  var i: int := 0;
  {
    {
      if i < n
        then {
          {
            var j: int := 0;
            {
              if j < i
                then {
                  {
                    if j == 3
                      then {
                        exit done
                      };
                    j := j + 1
                  };
                  goto $while_0
                }
            }$while_0;
            i := i + 1
          };
          goto $while_1
        }
    }$while_1
  }done
};
-/
#guard_msgs in
#eval runPassForIdiomaticity Strata.Laurel.eliminateWhileLoopsPass <|
#strata
program Laurel;
procedure nested(n: int)
  opaque
{
  var i: int := 0;
  {
    while (i < n) {
      var j: int := 0;
      while (j < i) {
        if (j == 3) then { exit done };
        j := j + 1
      };
      i := i + 1
    }
  } done
};
#end

/--
info: procedure countUp()
  opaque
{
  var i: int := 0;
  {
    i := i + 1;
    if i < 3
      then {
        goto again
      }
  }again
    invariant 0 <= i && i <= 3;
  assert i == 3
};
-/
#guard_msgs in
#eval runPassForIdiomaticity Strata.Laurel.assertBlockInvariantsPass <|
#strata
program Laurel;
procedure countUp()
  opaque
{
  var i: int := 0;
  {
    i := i + 1;
    if (i < 3) then { goto again }
  } again
    invariant 0 <= i && i <= 3;
  assert i == 3
};
#end

/--
info: procedure noBackwardJump()
  opaque
{
  var i: int := 0;
  {
    assert i == 0 summary "loop invariant 0 on entry";
    {
      i := i + 1
    }once
  }
};
-/
#guard_msgs in
#eval runPassForIdiomaticity Strata.Laurel.assertBlockInvariantsPass <|
#strata
program Laurel;
procedure noBackwardJump()
  opaque
{
  var i: int := 0;
  {
    i := i + 1
  } once
    invariant i == 0
};
#end
