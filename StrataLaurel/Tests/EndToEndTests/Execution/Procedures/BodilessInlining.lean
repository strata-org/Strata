/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # Bodiless Procedure Inlining Test

Verifies that inlining a bodiless Laurel procedure does not introduce
`assume false`. Previously, bodiless procedures had `assume false` as their
body, so inlining would make everything after the call trivially provable.
Now the body assumes the postconditions instead, so `assert false` after
the inlined call is correctly rejected. -/

-- No interpreters: `bodilessProcedure` has no body, so the Laurel interpreter refuses the call,
-- and no procedure is marked `entry`.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } (options := { verifyOptions := .quiet, translateOptions := { inlineFunctionsWhenPossible := true } }) <|
#strata
program Laurel;
procedure bodilessProcedure() returns (r: int)
  opaque
  ensures r > 0
;

procedure caller()
  opaque
{
  var x: int := bodilessProcedure();
  check x > 0;
  check false
//^^^^^^^^^^^ error: assertion does not hold
};
#end

-- A call to a bodiless `modifies *` procedure runs in the Core interpreter: the heap, an inout
-- parameter of the call, gets a fresh value.
#eval testLaurelExecution { skipVerification := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure env() opaque modifies *;
procedure main() entry opaque modifies * { var k: int := 1; env(); check k == 1 };
// current cortex-interpret: fails 'main': a call to 'env', which has no body to run (diagnostics: [the interpreter fails here: a call to 'env', which has no body to run])
#end

-- A read of the heap after such a call reads the value the run chose for the havocked heap, the
-- default of its type, where `c#x` is not 5.
#eval testLaurelExecution { skipVerification := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Cell { var x: int }
procedure env() opaque modifies *;
procedure main() entry opaque modifies * {
  var c: Cell := new Cell; c#x := 5; env(); check c#x == 5
//                                          ^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-interpret: fails 'main': a call to 'env', which has no body to run (diagnostics: [the interpreter fails here: a call to 'env', which has no body to run])
#end
