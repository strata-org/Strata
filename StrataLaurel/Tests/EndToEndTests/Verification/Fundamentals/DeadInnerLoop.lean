/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # A loop whose body always exits, inside another loop

The inner loop's jump back is dead, but the outer loop's cycle still reaches the inner
header. A block is a loop header only when a block it dominates jumps back to it, so the
inner block's invariant is asserted on entry and Core is not given a `loopInvariant` on a
block that is not a loop header. -/

#eval testLaurelVerification <|
#strata
program Laurel;
procedure innerBreaks(n: int) opaque {
  var i: int := 0;
  while (i < n)
    invariant i >= 0
  {
    { while (true) invariant i >= 0 { exit brk } } brk;
    i := i + 1
  }
};
#end
