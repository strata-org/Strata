/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure stringConcatWithAssignment()
  entry
  opaque
{
  var x: string := "Hello";
  var y: string := x ^ (x := " World");
  check y == "Hello World";
  check x == " World"
};

procedure stringConcatOK()
  entry
  opaque
{
  var a: string := "Hello";
  var b: string := " World";
  var c: string := a ^ b;
  check c == "Hello World"
};

procedure stringConcatKO()
  entry
  opaque
{
  var a: string := "Hello";
  var b: string := " World";
  var c: string := a ^ b;
  check c == "Goodbye"
//^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end
