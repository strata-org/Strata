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
procedure opaqueBody(x: int) returns (r: int)
  opaque
  ensures r > 0
{
  if x > 0 then { r := x }
  else { r := 1 }
};

procedure callerOfOpaqueProcedure()
  opaque
{
  var x: int := opaqueBody(3);
  check x > 0;
  check x == 3
//^^^^^^^^^^^^ error: assertion does not hold
};

procedure invalidPostcondition(x: int)
  returns (r: int) // TODO, removing this returns triggers a latent bug
  opaque
  ensures false
//        ^^^^^ error: postcondition does not hold
{
};

procedure bar(x: int) returns (r: int)
  requires x > 0
  opaque
  ensures r > 0
{
  r := x + 1
};

procedure caller() returns (out: int)
  opaque
{
  out := bar(bar(5))
};
// current cortex-verify: missing L15 error: assertion does not hold
// current cortex-verify: extra L15 error: assertion could not be proved
#end

/- A postcondition may call another procedure. `safe` is an opaque procedure
   (`requires x > 0`), and the postcondition `safe(x) == safe(x)` references it.
   The contract pass lowers the postcondition into a `$post` helper whose body
   calls `safe`, guarded by the procedure's own preconditions (assumed at the
   top of the helper body). TransparencyPass builds the pure `$asFunction` twin,
   so the call-site assertion `foo$post0$asFunction(x, r)` reduces to
   `safe$asFunction(x) == safe$asFunction(x)`, which holds by reflexivity. This
   verifies clean. The exact lowering is pinned in
   `Idiomaticity/ContractPassConditionModeTest`. -/
#eval testLaurelVerification <|
#strata
program Laurel;
procedure safe(x: int) returns (s: int)
  requires x > 0
  opaque;
procedure foo(x: int) returns (r: int)
  requires x > 0
  opaque
  ensures safe(x) == safe(x)
{
  r := x
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of procedure 'safe' in a contract has no pure form: its body is not a single returned expression]
#end
