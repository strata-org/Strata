/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

-- No Core interpreter: real `<` and `+` do not reduce, so asserts fail with "condition did not reduce to bool".
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure testDecimalLiterals()
  opaque
{
    var a: real := 1.5;
    var b: real := 2.5;
    check a == 1.5;
    check b == 2.5;
    check a != b
};

procedure testDecimalArithmetic()
  opaque
{
    var a: real := 1.5;
    var b: real := 2.5;
    var sum: real := a + b;
    check sum == 4.0;
    var diff: real := b - a;
    check diff == 1.0;
    var prod: real := a * b;
    check prod == 3.75;
    var quot: real := b / a;
    check quot == 5.0 / 3.0
};

procedure testDecimalNeg()
  opaque
{
    var a: real := 1.5;
    var neg: real := -a;
    check neg == 0.0 - 1.5
};

procedure testDecimalComparisons()
  opaque
{
    var a: real := 1.5;
    var b: real := 2.5;
    check a < b;
    check a <= b;
    check b > a;
    check b >= a;
    check a <= a;
    check a >= a
};

procedure testDecimalAssertFails()
  opaque
{
    var a: real := 1.5;
    var b: real := 2.5;
    check a == b
//  ^^^^^^^^^^^^ error: assertion does not hold
};

procedure runAll() entry
  opaque
{
  testDecimalLiterals();
  testDecimalArithmetic();
  testDecimalNeg();
  testDecimalComparisons();
  testDecimalAssertFails()
};
// current cortex-interpret: fails 'runAll': an expression did not evaluate (diagnostics: [the interpreter fails here: an expression did not evaluate])
#end
