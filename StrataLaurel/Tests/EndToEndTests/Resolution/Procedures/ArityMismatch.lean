/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## Function called with too many arguments

`showLocations := true` makes `testLaurelExecution` echo each diagnostic's file-relative
`line:col` range (computed from the snippet's base line — no manual offsets),
while the inline `// ^^^` annotation still asserts the error. The golden below
thus *shows* the localization without catching a spurious "unexpected
diagnostic". (Other tests omit the flag and stay silent on success.) -/

/--
info: 32:16-23  error: call to 'f' expects 1 argument(s) but 2 were provided
-/
#guard_msgs in
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } (showLocations := true) <|
#strata
program Laurel;
procedure f(x: int): int { return x };

procedure caller()
  opaque
{
  var y: int := f(1, 2)
//              ^^^^^^^ error: call to 'f' expects 1 argument(s) but 2 were provided
};
// current cortex-verify: fails Laurel resolution failed: [call to 'f' expects 1 argument(s) but 2 were provided]
#end

/-! ## Multi-return procedure assigned to single target -/

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure twoReturns() returns (a: int, b: int)
  opaque
  ensures a == 1 && b == 2;

procedure mismatch()
  opaque
{
  var x: int;
  assign x := twoReturns()
//            ^^^^^^^^^^^^ error: expected 'int', got '(int, int)'
};
// current cortex-verify: fails Laurel resolution failed: [expected 'int', got '(int, int)']
#end

/-! ## Multi-return procedure assigned to the same variable twice -/

#guard_msgs in
#eval testLaurelResolution <|
#strata
program Laurel;
procedure threeReturns() returns (x: int, y: int, z: int)
  opaque
  ensures x == 1 && y == 2 && z == 3;

procedure repeatedAssignTarget()
  opaque
{
  var x: int;
  assign x, x, x := threeReturns()
//          ^ error: 'x' is assigned more than once by this assignment
//             ^ error: 'x' is assigned more than once by this assignment
};
// current cortex-resolve: missing L10 error: 'x' is assigned more than once by this assignment
// current cortex-resolve: missing L10 error: 'x' is assigned more than once by this assignment
#end
