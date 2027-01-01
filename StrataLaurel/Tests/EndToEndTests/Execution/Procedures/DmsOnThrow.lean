/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## Regression: collected assertion failures surface in non-assertion errors

When an assertion fails and is collected (assertion policy `.collect`), and the run then
stops for another reason than an assertion (here, a loop that runs it out of fuel), the
error is not an assertion failure. The thrown message must include the collected assertion
failure(s) so the root cause is visible — not just the secondary error.

This exercises the `dms`-on-throw branch in `runLaurelInterpretCore`. -/

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

#eval do
  let block : StrataDDM.SourcedProgram :=
    #strata
    program Laurel;
    procedure root() entry opaque {
      var z: int := 0;
      check z == 5;
    //^^^^^^^^^^^^ error: assertion does not hold
      while (true) invariant true { z := z + 1 }
    };
    #end
  try
    testLaurelExecution { skipVerification := true, skipLaurelInterpreter := true } block
  catch e =>
    let msg := toString e
    unless hasSubstr msg "raised a non-assertion error" do
      throw <| IO.userError s!"expected 'raised a non-assertion error' in:\n{msg}"
    unless hasSubstr msg "collected assertion failures before the error:" do
      throw <| IO.userError s!"expected 'collected assertion failures' in:\n{msg}"
    unless hasSubstr msg "assertion does not hold" do
      throw <| IO.userError s!"expected 'assertion does not hold' in:\n{msg}"
