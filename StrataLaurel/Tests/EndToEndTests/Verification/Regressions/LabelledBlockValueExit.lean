/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#eval testLaurelVerification <|
#strata
program Laurel;

procedure innerExitValue(a: int) returns (r: int)
{
  r := { var s: int := 0; { if a > 0 then { s := 1; exit m }; s := 2 } m; s + 10 };
  return r
};

procedure testInnerExitValue()
  opaque
{
  check innerExitValue(1) == 11;
  check innerExitValue(-1) == 12;
  check innerExitValue(1) == 12
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L14 error: assertion does not hold
// current cortex-verify: extra L12 error: assertion could not be proved
// current cortex-verify: extra L13 error: assertion could not be proved
// current cortex-verify: extra L14 error: assertion could not be proved
#end

#eval testLaurelVerification <|
#strata
program Laurel;

procedure innerExitInContract(a: int) returns (r: int)
  requires { var ok: bool := false; { if a > 0 then { ok := true; exit m }; ok := false } m; ok }
  opaque
  ensures r == a
{
  return a
};

procedure testInnerExitInContract()
  opaque
{
  check innerExitInContract(1) == 1;
  check innerExitInContract(-1) == -1
//      ^^^^^^^^^^^^^^^^^^^^^^^ error: precondition does not hold
};
// current cortex-verify: missing L15 error: precondition does not hold
// current cortex-verify: extra L15 error: precondition could not be proved
#end

#eval testLaurelVerification <|
#strata
program Laurel;

procedure ownLabelValue(c: bool) returns (r: int)
{
  r := { if c then { exit v }; 5 } v;
//     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: an `exit` or `return` inside an assigned block value is not YET supported in transparent bodies or contracts
  return r
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a goto to the unknown label 'v']
#end

#eval testLaurelVerification <|
#strata
program Laurel;

procedure outerLabelValue(c: bool) returns (r: int)
{
  r := 1;
  {
    r := { if c then { exit done }; 5 };
//       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: an `exit` or `return` inside an assigned block value is not YET supported in transparent bodies or contracts
    r := r + 100
  } done;
  return r
};
// current cortex-verify: missing L7 error: an `exit` or `return` inside an assigned block value is not YET supported in transparent bodies or contracts
#end
