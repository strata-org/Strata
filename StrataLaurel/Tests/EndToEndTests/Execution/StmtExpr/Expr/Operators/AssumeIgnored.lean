/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## The assume policy `.ignore` exercised under concrete execution

The Core interpreter treats `assume false` as a no-op (assume policy `.ignore`), so
execution proceeds past it and the subsequent `assert true` succeeds. If
the policy regressed, the interpret path would stop at the assume and the build would
fail. The Laurel interpreter does not ignore assumes, so it skips this block; the
block after it pins what the Laurel interpreter does instead.

Both blocks run through `Core.Program.interpretEntriesEval`, the same entry point the
`laurelInterpret` CLI command uses, so these also pin the CLI's behaviour. -/

#guard_msgs (drop info) in
#eval testLaurelExecution { skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure ignoresAssume() entry opaque {
  assume false;
  check true
};
#end

/-! The Laurel interpreter ends the run at a false `assume` and reports it, so the
`assert false` after it is never evaluated and the run is not counted as a success. -/

/-- error: the run stopped on an infeasible path (a false `assume` or an undeclared `throw`), so the rest was not run
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure stopsAtAssume() entry opaque {
  assume false;
  check false
};
// current cortex-interpret: extra L4 error: assertion does not hold
#end

/-! ### An ignored assume must not swallow later assertion failures

The block above uses a hand-written `assume`. This one covers the case the
`laurelInterpret` CLI actually hits: an assume the *translator* inserts. Under
`.Execute` mode a callee's `requires` is assumed at the top of its own body, so
calling `mustNotBeCalled` puts an `assume false` on the interpreter's path even
though the Laurel source contains no `assume` at all.

Both failures below must be reported. That pins two things at once: the inserted
assume is skipped rather than halting the run, and skipping it does not make the
rest of the caller vacuous — the `assert` after the call is still evaluated and
still fails. Were the assume policy `.ignore` to regress, the interpreter would stop inside
`mustNotBeCalled` and the second annotation would never fire. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure mustNotBeCalled()
  requires false
  opaque
{
};

procedure assumeDoesNotMaskAsserts()
  entry
  opaque
{
  mustNotBeCalled();
//^^^^^^^^^^^^^^^^^ error: precondition does not hold
  check 1 == 2
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L14 error: assertion does not hold
#end
