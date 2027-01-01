/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## Procedures with postconditions -/

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;

procedure opaqueFunction(x: int) returns (r: int)
  requires x > 0
  opaque
  ensures r > 0
{
  return x
};

procedure callerOfOpaqueFunction()
  opaque
{
  var x: int := opaqueFunction(3);
  check x > 0;
// The caller only sees the postcondition (r > 0), not the body, so this fails.
  check x == 3
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L17 error: assertion does not hold
// current cortex-verify: extra L17 error: assertion could not be proved
#end
