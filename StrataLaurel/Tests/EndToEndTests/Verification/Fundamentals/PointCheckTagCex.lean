/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
The lowering of an if-expression gives both arms' assignments of its value (`$cndtn_0 :=`) the
if-expression's source, so the statements share their metadata. A point check names one
statement, and a run that lifts counterexamples gives every statement a tag of its own
(`Core.Program.tagStatements`), so under `--cel-mode gating` the check of the then-arm's
`$intSafeDiv` is confirmed only where that arm is evaluated, under both VC generators:
- with `i == 3` the then-arm is never taken (the loop ends with `i == 2`), and the else-arm
  divides by nothing: the check is not proved;
- with `i == 2` the then-arm divides by zero, but the counterexample symbolic execution gives
  for this check is not confirmed, so it is not proved.
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-- The default test options under `--cel-mode gating`, with the VC generator `v`. -/
private def gatingOptions (v : Core.VCGenMode) : Laurel.LaurelVerifyOptions :=
  { defaultLaurelTestOptions with
    verifyOptions := { defaultLaurelTestOptions.verifyOptions with
      celMode := .gating, vcgen := v } }

#eval testLaurelVerification (options := gatingOptions .symbolic) <|
#strata
program Laurel;
procedure pc1()
  opaque
{
  var i: int := 0;
  while ($intLt(i, 2)) { i := $intAdd(i, 1) };
  var t: int := 0;
  var y: int := if i == 3 then { t := 1; $intSafeDiv(10, $intMul($intSub(i, 3), $intSub(i, 2))) }
//              ^^^^^^^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
                else { t := 2; 0 }
};
#end

#eval testLaurelVerification (options := gatingOptions .wp) <|
#strata
program Laurel;
procedure pc1()
  opaque
{
  var i: int := 0;
  while ($intLt(i, 2)) { i := $intAdd(i, 1) };
  var t: int := 0;
  var y: int := if i == 3 then { t := 1; $intSafeDiv(10, $intMul($intSub(i, 3), $intSub(i, 2))) }
//              ^^^^^^^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
                else { t := 2; 0 }
};
#end

#eval testLaurelVerification (options := gatingOptions .symbolic) <|
#strata
program Laurel;
procedure pc1()
  opaque
{
  var i: int := 0;
  while ($intLt(i, 2)) { i := $intAdd(i, 1) };
  var t: int := 0;
  var y: int := if i == 2 then { t := 1; $intSafeDiv(10, $intMul($intSub(i, 3), $intSub(i, 2))) }
//              ^^^^^^^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
                else { t := 2; 0 }
};
// current cortex-verify: missing L8 error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
// current cortex-verify: extra L8 error: assertion does not hold [source counterexample: genuine; quality=whole-verification-unit]
#end

#eval testLaurelVerification (options := gatingOptions .wp) <|
#strata
program Laurel;
procedure pc1()
  opaque
{
  var i: int := 0;
  while ($intLt(i, 2)) { i := $intAdd(i, 1) };
  var t: int := 0;
  var y: int := if i == 2 then { t := 1; $intSafeDiv(10, $intMul($intSub(i, 3), $intSub(i, 2))) }
//              ^^^^^^^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
                else { t := 2; 0 }
};
// current cortex-verify: missing L8 error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
// current cortex-verify: extra L8 error: assertion does not hold [source counterexample: genuine; quality=whole-verification-unit]
#end
