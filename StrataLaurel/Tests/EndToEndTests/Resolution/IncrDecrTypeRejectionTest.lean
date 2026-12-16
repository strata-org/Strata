/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
/-
Increment/decrement (`++`/`--`) is only lowered for `int` and int-based
constrained types (e.g. `nat`). Applying it to `bv`, `real`, or `float64`
is rejected during resolution with a clear Laurel diagnostic (and a source
range), rather than leaking a raw Core unification error from a later pass.

This file also pins the positive case: `++`/`--` on an int-based constrained
type verifies end-to-end.
-/

meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## Rejected: `++`/`--` on unsupported element types -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure incrBv(y: bv 32) opaque {
  var x: bv 32 := y;
  x++
//^^^ error: only supported on 'int' and int-based constrained types
};
procedure decrReal() opaque {
  var r: real := 1.0;
  r--
//^^^ error: only supported on 'int' and int-based constrained types
};
procedure incrFloat(g: float64) opaque {
  var f: float64 := g;
  f++
//^^^ error: only supported on 'int' and int-based constrained types
};
// A composite-typed target is also rejected at resolution (not just the numeric
// non-int types above): `++` is only defined on int. This is caught early here
// rather than as a downstream error after the `x := x + 1` lowering — matching how
// compound assignment (`+=`) rejects the same target.
procedure incrComposite() opaque {
  var c: IncrCounter := new IncrCounter;
  c++
//^^^ error: only supported on 'int' and int-based constrained types
};
composite IncrCounter {
  var n: int
}
// current cortex-resolve: missing L4 error: only supported on 'int' and int-based constrained types
// current cortex-resolve: missing L9 error: only supported on 'int' and int-based constrained types
// current cortex-resolve: missing L14 error: only supported on 'int' and int-based constrained types
// current cortex-resolve: missing L23 error: only supported on 'int' and int-based constrained types
// current cortex-resolve: extra L12 strata-bug: float64 not supported in native mode (no distinct Core float64 sort)
// current cortex-resolve: extra L12 strata-bug: float64 not supported in native mode (no distinct Core float64 sort)
// current cortex-resolve: extra L13 strata-bug: float64 not supported in native mode (no distinct Core float64 sort)
// current cortex-resolve: extra L13 strata-bug: float64 not supported in native mode (no distinct Core float64 sort)
// current cortex-resolve: extra L13 strata-bug: float64 not supported in native mode (no distinct Core float64 sort)
#end

/-! ## Accepted: `++`/`--` on an int-based constrained type (e.g. `nat`) -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
constrained nat = v: int where v >= 0 witness 0
procedure incrNat() entry opaque {
  var n: nat := 0;
  n++;
  check n == 1
};
#end
