/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
A do-while's condition is evaluated after its body. The lowering of a do-while gives several
statements the do-while's source range (the exit block, the `while (true)`, its body, the
condition's `if` and its `exit`), so a point check of the condition names its statement by its
constructor as well as by its metadata (`PointCheckId.kind`). Under `--cel-mode gating` the
check of the condition's `$intSafeDiv` is confirmed only where the condition is evaluated:
- with `g := 1` in the body the divisor is never zero there, and the counterexample the solver
  finds (the inner loop has no invariant) is not confirmed: the check is not proved;
- with `g := 0` in the body the division by zero is real, but the counterexample symbolic
  execution gives for this check is not confirmed either, so it is not proved.
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-- The default test options under `--cel-mode gating`. -/
private def gatingOptions : Laurel.LaurelVerifyOptions :=
  { defaultLaurelTestOptions with
    verifyOptions := { defaultLaurelTestOptions.verifyOptions with celMode := .gating } }

#eval testLaurelVerification (options := gatingOptions) <|
#strata
program Laurel;
procedure test()
  opaque
{
  var g: int := 0;
  do {
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
    var j: int := 0;
    while ($intLt(j, 1)) {
      j := $intAdd(j, 1);
      g := 1
    }
  } while ($intGt($intSafeDiv(10, g), 10))
};
#end

#eval testLaurelVerification (options := gatingOptions) <|
#strata
program Laurel;
procedure test()
  opaque
{
  var g: int := 0;
  do {
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
    var j: int := 0;
    while ($intLt(j, 1)) {
      j := $intAdd(j, 1);
      g := 0
    }
  } while ($intGt($intSafeDiv(10, g), 10))
};
// current cortex-verify: missing L6 error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
// current cortex-verify: extra L6 error: assertion does not hold [source counterexample: genuine; quality=whole-verification-unit]
#end
