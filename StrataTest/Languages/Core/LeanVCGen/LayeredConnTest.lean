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

/-! # The layered VC generator on the Boolean connectives of Core

The `lean-comp` driver with the certificate tactic `(lean_lwp_comp; all_goals lean_lwp_close)`,
as in `LayeredTest`, on each Boolean connective of Core (`&&`, `||`, `!`, `==>`, `==` on Booleans
and `if`) over a value merged by an `if`: an integer in `mInt` and a Boolean in `mBool`, each in
an assertion and in a postcondition, all valid.
-/

namespace Core.Monadic.LeanVCGen.LayeredConnTest

open Lean Strata Strata.LeanVCGen Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

/-- The certificate tactic of the layered generator. -/
def layered : LeanOptions := { tactic := some "(lean_lwp_comp; all_goals lean_lwp_close)" }

/-- Each Boolean connective of Core (`&&`, `||`, `!`, `==>`, `==` on Booleans and `if`) over
    a value merged by an `if`, an integer (`mInt`) and a Boolean (`mBool`), in an assertion and in
    a postcondition. -/
def connPgm : StrataDDM.Program :=
#strata
program Core;
procedure mInt(x : int, out y : int)
spec {
  ensures [eAnd]: (y != 2) && int.ge(y, 0);
  ensures [eOr]: (y == 0) || (y == 1);
  ensures [eNot]: !(y == 2);
  ensures [eImp]: int.gt(x, 0) ==> (y == 1);
  ensures [eBeq]: (y == 1) == int.gt(x, 0);
  ensures [eIte]: (if int.gt(x, 0) then y == 1 else y == 0);
}
{
  y := 0;
  if (int.gt(x, 0)) { y := 1; }
  assert [aAnd]: (y != 2) && int.ge(y, 0);
  assert [aOr]: (y == 0) || (y == 1);
  assert [aNot]: !(y == 2);
  assert [aImp]: int.gt(x, 0) ==> (y == 1);
  assert [aBeq]: (y == 1) == int.gt(x, 0);
  assert [aIte]: (if int.gt(x, 0) then y == 1 else y == 0);
};
procedure mBool(x : int, out b : bool)
spec {
  ensures [fAnd]: !(b && int.le(x, 0));
  ensures [fOr]: b || int.le(x, 0);
  ensures [fNot]: !(!b) || int.le(x, 0);
  ensures [fImp]: int.gt(x, 0) ==> b;
  ensures [fBeq]: b == int.gt(x, 0);
  ensures [fIte]: (if b then int.gt(x, 0) else int.le(x, 0));
}
{
  b := false;
  if (int.gt(x, 0)) { b := true; }
  assert [bAnd]: !(b && int.le(x, 0));
  assert [bOr]: b || int.le(x, 0);
  assert [bNot]: !(!b) || int.le(x, 0);
  assert [bImp]: int.gt(x, 0) ==> b;
  assert [bBeq]: b == int.gt(x, 0);
  assert [bIte]: (if b then int.gt(x, 0) else int.le(x, 0));
};
#end

/-- `connPgm`, type-checked. -/
def conn : Core.Program := tc connPgm

/-- info: aAnd: valid
aOr: valid
aNot: valid
aImp: valid
aBeq: valid
aIte: valid
eAnd: valid
eOr: valid
eNot: valid
eImp: valid
eBeq: valid
eIte: valid
bAnd: valid
bOr: valid
bNot: valid
bImp: valid
bBeq: valid
bIte: valid
fAnd: valid
fOr: valid
fNot: valid
fImp: valid
fBeq: valid
fIte: valid -/
#guard_msgs in
#eval verdicts conn layered

end Core.Monadic.LeanVCGen.LayeredConnTest
