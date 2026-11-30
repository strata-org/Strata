/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.LeanVCGen.Helpers
import Strata.Languages.Core.Monadic.LeanVCGen.Env
import Strata.Languages.Core.Monadic.LeanVCGen.Driver
import Strata.Languages.Core
import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands

/-! # A goal with several entry procedures

A goal is `valid` only when the certificate of every entry procedure that reaches it is accepted.
In `twoEntries`, `C`'s assertion `cpos` follows from its free precondition `x > 0`, which a call
does not check but assumes: `C`'s own certificate is accepted, and so is `A`'s, which calls `C(1)`,
and so is `B`'s, whose call `C(0)` assumes `0 > 0` and so runs no further. So `cpos` is `valid` in
both modes, and also when only `C` and `A` are verified.
-/

namespace Core.Monadic.LeanVCGen.EntriesTest

open Lean Strata Strata.LeanVCGen Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

/-- `C(x) returns (y)` with the free precondition `x > 0` and the assertion `cpos: x > 0`, called
by `A` with `1` and by `B` with `0`. -/
def twoEntriesPgm : StrataDDM.Program :=
#strata
program Core;
procedure C(x : int, out y : int)
spec {
  free requires [xpos]: (int.gt(x, 0));
}
{
  assert [cpos]: (int.gt(x, 0));
  y := x;
};
procedure A(out r : int)
{
  call C(1, out r);
};
procedure B(out r : int)
{
  call C(0, out r);
};
#end

/-- `twoEntriesPgm`, type-checked. -/
def twoEntries : Core.Program := tc twoEntriesPgm

/-- info: cpos: valid -/
#guard_msgs in
#eval verdicts twoEntries

/-- info: cpos: valid -/
#guard_msgs in
#eval verdicts twoEntries (mode := .step)

/-- info: cpos: valid -/
#guard_msgs in
#eval verdicts twoEntries { proceduresToVerify := some ["C", "A"] }

end Core.Monadic.LeanVCGen.EntriesTest
