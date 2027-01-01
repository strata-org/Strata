/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
A deterministic hole `<?>`, a function of the procedure's inputs, is not kept as it is by the
translation to Core: it becomes a call of a procedure without a body that each call answers anew.
A counterexample of the Core program need not then be one of the Laurel program, so under
`--cel-mode gating` no failure of a program with one is reported confirmed
(`LaurelProgram.translationApproximates`, `demoteTranslationApprox`). Nor is a labelled block
in an expression that a jump to its own label leaves before its value: the block then has no
value, and the translation gives it an arbitrary one, so a program with one is demoted too
(`valueBlockLeftByExit`, and `compoundValueBlockLeftByExit` with the block as the operand of a
compound assignment). Nor is a field store in a loop condition, where the translation may evaluate
the stored value before the receiver (`storeThroughEffectfulReceiver`, `storeThroughReadReceiver`).
Any other effect of a loop condition, and any other jump inside
an expression, is lifted into statements that run where the Laurel program runs them, so a
program with one is not demoted. In each of the programs `d2`, `effectfulCondition` and
`exitInExpression` the assertion holds in Laurel:
- `d2`: both iterations draw the same hole value, so `a == b` at the end; the assertion fails in
  the Core program, which the replay confirms, and is reported unknown;
- `effectfulCondition`: the condition's increment runs at every test, so the body runs once; the
  loop has no invariant, so the assertion is not proved, and is reported unknown;
- `exitInExpression`: the `exit` leaves the block before `x := 1`; the translation lifts the
  `exit` with the `if` that guards it, and the assertion is proved.
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-- The default test options under `--cel-mode gating`, with the VC generator `v`. -/
private def gatingOptions (v : Core.VCGenMode) : Laurel.LaurelVerifyOptions :=
  { defaultLaurelTestOptions with
    verifyOptions := { defaultLaurelTestOptions.verifyOptions with
      celMode := .gating, vcgen := v } }

/-- A deterministic hole drawn at each of two iterations. -/
private def d2 :=
#strata
program Laurel;
procedure d2() opaque {
  var s: string := ""; var a: int := 0; var b: int := 0;
  while (s != "aa") { a := b; b := <?>; s := s ^ "a" };
  check a == b
//^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
};
// current cortex-verify: missing L5 error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
// current cortex-verify: extra L5 error: assertion does not hold [source counterexample: genuine; quality=whole-verification-unit]
#end

/-- A loop condition with an effect. -/
private def effectfulCondition :=
#strata
program Laurel;
procedure lc() opaque {
  var i: int := 0; var n: int := 0;
  while ({ i := $intAdd(i, 1); $intLt(i, 3) }) { n := $intAdd(n, 1); i := $intAdd(i, 1) };
  check n == 1
//^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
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
  check x == 0
};
#end

/-- A loop condition with an effect whose invariant fails on entry: the condition's increment
    runs before the invariant is first checked, in Laurel as in Core. -/
private def effectfulConditionFails :=
#strata
program Laurel;
procedure lf() opaque {
  var i: int := 0;
  while ({ i := $intAdd(i, 1); $intLt(i, 3) }) invariant i == 0 { }
//                                                       ^^^^^^ error: loop invariant 0 maintained does not hold [source counterexample: genuine; quality=whole-verification-unit]
};
// current cortex-verify: missing L4 error: loop invariant 0 maintained does not hold [source counterexample: genuine; quality=whole-verification-unit]
// current cortex-verify: extra L4 error: loop invariant does not hold [source counterexample: genuine; quality=whole-verification-unit]
#end

/-- An `exit` inside an expression block, after which an assertion fails. -/
private def exitInExpressionFails :=
#strata
program Laurel;
procedure exf() opaque {
  var x: int := 0; var y: int := 0;
  {
    y := { if (x == 0) then { exit L }; 5 };
    x := 1
  } L;
  check x == 1
//^^^^^^^^^^^^ error: assertion does not hold [source counterexample: genuine; quality=whole-verification-unit]
};
#end

/-- A labelled block in an expression, left by an `exit` to its own label before its value. -/
private def valueBlockLeftByExit :=
#strata
program Laurel;
procedure vb() opaque {
  var x: int := 0; var y: int := 7;
  y := { if (x == 0) then { exit B }; 5 } B;
  check y == 7
//^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a goto to the unknown label 'B']
#end

/-- A labelled block left by an `exit` to its own label before its value, as the operand of a
    compound assignment. -/
private def compoundValueBlockLeftByExit :=
#strata
program Laurel;
procedure cvb() opaque {
  var x: int := 0; var y: int := 7;
  y += { if (x == 0) then { exit B }; 5 } B;
  check y == 7
//^^^^^^^^^^^^ error: assertion could not be proved [source counterexample: unknown; quality=whole-verification-unit]
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a goto to the unknown label 'B']
#end

/-- A field store in a loop condition through a receiver that assigns `x` and declares `k`. The
    invariant holds in Laurel: the receiver runs first, so the store writes `7 + 1`. -/
private def storeThroughEffectfulReceiver :=
#strata
program Laurel;
var k: int := 5
composite P { var f: int }
procedure g2(p: P) opaque modifies p {
//        ^^ error: modifies clause could not be proved [source counterexample: unknown]
  var x: int := 0;
  while (((if true then { var k: int := 1; x := 7; p } else p)#f := x + k) < 0)
    invariant p#f == 7 + k { }
//            ^^^^^^^^^^^^ error: loop invariant 0 on entry could not be proved [source counterexample: unknown; quality=whole-verification-unit]
//            ^^^^^^^^^^^^ error: loop invariant 0 maintained could not be proved [source counterexample: unknown]
};
// current cortex-verify: fails Laurel to Cortex translation failed: [local variables in transparent bodies should have been eliminated by the InlineLocalVariablesPass, destructive assignments are not supported in transparent bodies or contracts]
#end

/-- A field store in a loop condition through the receiver `q#nxt`, which the stored value
    changes. The invariant holds in Laurel: the receiver is read first, so the store writes `a#f`. -/
private def storeThroughReadReceiver :=
#strata
program Laurel;
composite N { var nxt: N var f: int }
procedure gb() opaque modifies * {
  var a: N := new N; var r: N := new N; var q: N := new N;
  q#nxt := a; a#f := 0; r#f := 0;
  while (((q#nxt)#f := { q#nxt := r; 1 }) < 0) invariant a#f == 1 && r#f == 0 { }
//                                                       ^^^^^^^^^^^^^^^^^^^^ error: loop invariant 0 on entry could not be proved [source counterexample: unknown; quality=whole-verification-unit]
};
// current cortex-verify: fails Cortex lowering failed: ReservedNames: the program names '$heap': names starting with '$heap' are reserved for the names that the lowering to Core generates
#end

#eval do
  for v in [Core.VCGenMode.wp, .symbolic] do
    testLaurelVerification (options := gatingOptions v) d2
    testLaurelVerification (options := gatingOptions v) effectfulCondition
    testLaurelVerification (options := gatingOptions v) exitInExpression
    testLaurelVerification (options := gatingOptions v) effectfulConditionFails
    testLaurelVerification (options := gatingOptions v) exitInExpressionFails
    testLaurelVerification (options := gatingOptions v) valueBlockLeftByExit
    testLaurelVerification (options := gatingOptions v) compoundValueBlockLeftByExit
    testLaurelVerification (options := gatingOptions v) storeThroughEffectfulReceiver
    testLaurelVerification (options := gatingOptions v) storeThroughReadReceiver
