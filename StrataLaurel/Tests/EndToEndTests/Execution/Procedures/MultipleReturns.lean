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
procedure multipleReturns() returns (x: int, y: int, z: int)
  opaque
  ensures x == 1 && y == 2 && z == 3
{
  x := 1;
  y := 2;
  z := 3
};

procedure caller()
  entry
  opaque
{
  var y: int;
  assign var x: int, y, var z: int := multipleReturns();
  check x == 1;
  check y == 2;
  check z == 3;

  var a: int;
  assign a, var b: int, var c: int := multipleReturns();
  check a == 1;
  check b == 2;
  check c == 3;

  var m: int := 3;
  var n: int;
  n := 4
};
#end
