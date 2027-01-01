/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

-- The last block of `PolyProcedure.lean` under `--vcgen uwp`. Each obligation's query defines
-- only the definitions it reads: the false assertion does not read `m`, so its query has neither
-- `m`'s definition nor the quantified axiom of `mapConst` that `m`'s right-hand side drains, and
-- the solver does not prove it.
#eval testLaurelVerification
    (options := { verifyOptions :=
      { Core.VerifyOptions.quiet with solver := "z3", vcgen := .uwp } }) <|
#strata
program Laurel;
datatype Tree<T> { Leaf(), Node(l: Tree<T>, v: T) }
procedure f<T>(x: T) returns (r: T) opaque ensures r == x { r := x };
procedure w<U, V>(u: U, v: V) opaque {
  var m := mapSet(mapEmpty(), 3, f(u));
  var t := Node(Leaf(), u);
  var s := Node(Leaf(), v);
  check mapGet(m, 3) == u && Tree..v!(t) == u && Tree..v!(s) == v;
  check Tree..v!(t) != u
//^^^^^^^^^^^^^^^^^^^^^^ error: assertion could not be proved
};

procedure calleeTypeVariableInASlot()
  entry
  opaque
{
  w(1, true)
};
// current cortex-verify: fails Cortex lowering failed: GroundAnnots: the expression mapConst<int>($MapAbsent) has an operator or binder without a type annotation or annotated with a type that has a type variable
#end

-- The same under `--incremental`: the true assertion is checked first on the solver, which then
-- holds `m`'s definition and the axiom of `mapConst`. The false one is asked on a solver started
-- again, holding only what its own query sends, and is refuted as above.
#eval testLaurelVerification
    (options := { verifyOptions :=
      { Core.VerifyOptions.quiet with solver := "z3", vcgen := .wp, incremental := true } }) <|
#strata
program Laurel;
datatype Tree<T> { Leaf(), Node(l: Tree<T>, v: T) }
procedure f<T>(x: T) returns (r: T) opaque ensures r == x { r := x };
procedure w<U, V>(u: U, v: V) opaque {
  var m := mapSet(mapEmpty(), 3, f(u));
  var t := Node(Leaf(), u);
  var s := Node(Leaf(), v);
  check mapGet(m, 3) == u && Tree..v!(t) == u && Tree..v!(s) == v;
  check Tree..v!(t) != u
//^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure calleeTypeVariableInASlot()
  entry
  opaque
{
  w(1, true)
};
// current cortex-verify: fails Cortex lowering failed: GroundAnnots: the expression mapConst<int>($MapAbsent) has an operator or binder without a type annotation or annotated with a type that has a type variable
#end
