/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#eval testLaurelVerification <|
#strata
program Laurel;
procedure hasRequires(x: int) returns (r: int)
  requires x > 2
// Call elimination reports precondition errors at the call site,
// not at the requires clause definition.
//
  opaque
{
  check x > 0;
  check x > 3;
//^^^^^^^^^^^ error: assertion does not hold
  x + 1
};

procedure caller()
  opaque
{
  var x: int := hasRequires(1);
//              ^^^^^^^^^^^^^^ error: precondition does not hold
  var y: int := hasRequires(3)
};

procedure aFunctionWithPrecondition(x: int): int
  requires x == 10
{
  return x
};

procedure aFunctionWithPreconditionCaller()
  opaque
{
  var x: int := aFunctionWithPrecondition(0)
//              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: precondition does not hold
// Error ranges are too wide because Core does not use expression locations
};

procedure multipleRequires(x: int, y: int) returns (r: int)
  requires x > 0
  requires y > 0
  opaque
{
  x + y
};

procedure multipleRequiresCaller()
  opaque
{
  var a: int := multipleRequires(1, 2);
  var b: int := multipleRequires(-1, 2)
//              ^^^^^^^^^^^^^^^^^^^^^^^ error: precondition does not hold
};

procedure funcMultipleRequires(x: int, y: int): int
  requires x > 0
  requires y > 0
{
  return x + y
};

procedure funcMultipleRequiresCaller()
  opaque
{
  var a: int := funcMultipleRequires(1, 2);
  var b: int := funcMultipleRequires(1, -1)
//              ^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: precondition does not hold
};
// current cortex-verify: missing L49 error: precondition does not hold
// current cortex-verify: missing L64 error: precondition does not hold
// current cortex-verify: extra L49 error: precondition could not be proved
// current cortex-verify: extra L64 error: precondition could not be proved
#end
