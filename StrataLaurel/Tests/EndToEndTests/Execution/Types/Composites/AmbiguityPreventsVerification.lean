/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel
open StrataTest.Util
open Strata

/-! CONTROL: a FALSE assertion with NO ambiguity verifies and FAILS -- the assert
    is actually checked when the program is not discarded. -/
#eval testLaurelExecution {} <|
#strata
program Laurel;
composite Base {
  procedure m(self: Base) returns (r: int)
    opaque ensures r == 4 { return 4 };
}
composite Only extends Base { }
procedure go(o: Only)
  opaque
{
  var x: int := o#m();
  check x == 999
//^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure runAll() entry
  opaque
  modifies *
{
  var o: Only := new Only;
  go(o)
};
// current cortex-verify: missing L11 error: assertion does not hold
// current cortex-verify: extra L11 error: assertion could not be proved
#end

/-! SOUNDNESS: SAME false assertion, but the call is now AMBIGUOUS. If the ambiguity
    error prevents verification (program discarded), the assertion is NEVER checked,
    so only the ambiguity error fires. A false \"assert x == 999\" that produced no
    assertion failure here would otherwise be a silent unsound pass. -/
-- No interpreters: the annotated diagnostic is a resolution error, on which both interpreter paths abort.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite L {
  procedure m(self: L) returns (r: int)
    opaque ensures r == 1 { return 1 };
}
composite R {
  procedure m(self: R) returns (r: int)
    opaque ensures r == 2 { return 2 };
}
composite D extends L, R { }
procedure go(d: D)
  opaque
{
  var x: int := d#m();
//              ^^^^^ error: call to 'm' is ambiguous: 'D' inherits it from the unrelated types L, R
  check x == 999
};
// current cortex-verify: fails Laurel resolution failed: [call to 'm' is ambiguous: 'D' inherits it from the unrelated types L, R; declare 'm' on 'D' to say which one is meant]
#end
