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
var answer: int := 42
var derived: int := 2 * 3 + 1
var flag: bool := true
procedure readInitial()
  entry
  opaque
{
  check answer == 42;
  check derived == 7;
  check flag
};
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
var counter: int := 10
procedure writeThenRead()
  entry
  opaque
{
  counter := counter + 5;
  check counter == 15;
  counter += 1;
  check counter == 16
};
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
var a: int := 1
var b: int := 2
procedure framing()
  entry
  opaque
{
  check a == 1;
  check b == 2;
  a := a + b;
  check a == 3;
  check b == 2
};
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
var g: int := 0
procedure setG(v: int)
  opaque
  ensures g == v
{
  g := v
};
procedure readG() returns (r: int) {
  return g
};
procedure driver()
  entry
  opaque
{
  var initial: int := readG();
  check initial == 0;
  setG(7);
  check g == 7;
  var final: int := readG();
  check final == 7
};
// current cortex-verify: extra L17 error: assertion could not be proved
// current cortex-verify: extra L21 error: assertion could not be proved
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
var g: int := 3
procedure shadows()
  entry
  opaque
{
  check g == 3;
  var g: int := 100;
  check g == 100
};
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
var shared: int := 1
procedure firstEntry()
  entry
  opaque
{
  check shared == 1;
  shared := 99
};
procedure secondEntry()
  entry
  opaque
{
  check shared == 1
};
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
var g: int := 5
procedure wrongClaim()
  entry
  opaque
{
  g := g + 1;
  check g == 7
//^^^^^^^^^^^^ error: assertion does not hold
};
#end
