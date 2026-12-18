/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## Integer arithmetic (`+ - * / %`) and unary negation (`-x`) -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure testArithmetic()
  entry
  opaque
{
    var a: int := 10;
    var b: int := 3;
    check (a + b) == 13;
    var x: int := a - b;
    check x == 7;
    var y: int := x * 2;
    check y == 14;
    var z: int := y / 2;
    check z == 7;
    var r: int := 17 % 5;
    check r == 2
};

procedure testUnary()
  entry
  opaque
{
    var x: int := 5;
    var y: int := -x;
    check y == 0 - 5
};

procedure testEuclideanDivMod()
  entry
  opaque
{
    check (0 - 7) / 3 == 0 - 3;
    check (0 - 7) % 3 == 2
};

procedure testArithmeticNegative()
  entry
  opaque
{
    var x: int := 10;
    var y: int := 4;
    check (x + y) == 99
//  ^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure testUnaryNegative()
  entry
  opaque
{
    var x: int := 10;
    var n: int := -x;
    check n == 10
//  ^^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-! ## Inequality (`!=`) on `bool` and `string` -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure testInequality()
  entry
  opaque
{
  check (true != false) == true;
  check ("hello" != "world") == true
};

procedure testInequalityNegative()
  entry
  opaque
{
  check (true != true) == true
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-! ## Logical operators -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure testLogical()
  entry
  opaque
{
    var t: bool := true;
    var f: bool := false;
    var a: bool := t && f;
    check a == false;
    var b: bool := t || f;
    check b == true;
    var c: bool := !f;
    check c == true;
    check (t == t) == true
};
#end

/-! `==>` (implies) -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure testImplies()
  entry
  opaque
{
    var t: bool := true;
    var f: bool := false;
    check t ==> t;
    check f ==> t
};
#end

/-! `/t` and `%t` (truncating division / remainder) -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure testTruncatingDiv()
  entry
  opaque
{
    check 7 /t 3 == 2;
    check 7 %t 3 == 1;
    check (0 - 7) /t 3 == 0 - 2;
    check (0 - 7) %t 3 == 0 - 1
};
#end
