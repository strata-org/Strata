/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Some Laurel code has no exact counterpart in the Core program it translates to: a deterministic
hole `<?>`, a function of the procedure's inputs, becomes a call of a procedure without a body
that each call answers anew; the effect of a loop condition runs once, before the loop; and a
jump inside an expression is dropped. A counterexample of the Core program need not then be one
of the Laurel program, so under `--cel-mode gating` no failure of such a program is reported
confirmed (`LaurelProgram.translationApproximates`, `demoteTranslationApprox`). In each program
below the assertion holds in Laurel and fails in the Core program, which the replay confirms:
- `d2`: both iterations draw the same hole value, so `a == b` at the end;
- `effectfulCondition`: the condition's increment runs at every test, so the body runs once;
- `exitInExpression`: the `exit` leaves the block before `x := 1`.
Each is reported unknown, under both VC generators.
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-- The default test options under `--cel-mode gating`, with the VC generator `v`. -/
private def gatingOptions (v : Core.VCGenMode) : Laurel.LaurelVerifyOptions :=
  { defaultLaurelTestOptions with
    verifyOptions := { defaultLaurelTestOptions.verifyOptions with
      celMode := some .gating, vcgen := v } }

/-- A deterministic hole drawn at each of two iterations. -/
private def d2 :=
#strata
program Laurel;
procedure d2() opaque {
  var s: string := ""; var a: int := 0; var b: int := 0;
  while (s != "aa") { a := b; b := <?>; s := s ^ "a" };
  assert a == b
//^^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
};
#end

/-- A loop condition with an effect. -/
private def effectfulCondition :=
#strata
program Laurel;
procedure lc() opaque {
  var i: int := 0; var n: int := 0;
  while ({ i := $intAdd(i, 1); $intLt(i, 3) }) { n := $intAdd(n, 1); i := $intAdd(i, 1) };
  assert n == 1
//^^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
};
#end

/-- An `exit` inside an expression block. -/
private def exitInExpression :=
#strata
program Laurel;
procedure ex() opaque {
  var x: int := 0; var y: int := 0;
  {
    var j: int := 0;
    while ($intLt(j, 1)) { j := $intAdd(j, 1) };
    y := { if (x == 0) then { exit L }; 5 };
    x := 1
  } L;
  assert x == 0
//^^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
};
#end

#eval do
  for v in [Core.VCGenMode.wp, .symbolic] do
    testLaurelVerification (options := gatingOptions v) d2
    testLaurelVerification (options := gatingOptions v) effectfulCondition
    testLaurelVerification (options := gatingOptions v) exitInExpression
