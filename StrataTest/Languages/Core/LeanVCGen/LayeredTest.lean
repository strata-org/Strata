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

/-! # The layered VC generator on `lean-comp` certificates

Each test runs the `lean-comp` driver with the certificate tactic
`(lean_lwp_comp; all_goals lean_lwp_close)` in place of the mode's tactic and prints one line per
goal, as in `CompTest`:

- `steps`, three sequential `if`s on an input, each adding to a counter on one branch, and
  assertions on the counter after them, all valid;
- `early`, an `if` in a block whose branch exits the block, followed in the block by an
  assertion that holds on the paths that do not exit, valid;
- `wrong`, two sequential `if`s and two assertions on the counter, one valid and one false,
  reported unknown while the other stays valid;
- `six`, six sequential `if`s on an input, each adding to a counter on one branch, and an
  assertion bounding the counter by the input, valid;
- `eqAdd`, `==` assertions and a postcondition on a sum, and `TestProc`, which calls `Double`
  twice, with `==` assertions after each call, all valid;
- `bools2`, a Boolean flag set by one `if` and tested by the next, and `exits`, an exit from one
  branch of an `if` in a block with assertions inside and after the block, all valid;
- `nest`, four sequential `if`s each with a nested `if`, and bounds on the counter, valid;
- `two`, six sequential `if`s each adding to one of two counters, and an assertion bounding the
  first counter by the input, valid;
- `same`, `oneSided`, `eqIf`, `nested`, `nestedMerge` and `neqGuard`, `==` and `!=` assertions and
  postconditions on values merged by an `if`, also nested under `||`, `==>`, `!` and `if`
  conditions, all valid;
- `fourFlags`, four Boolean flags assigned after their declarations, each tested by an `if`
  adding to a counter, and three assertions on the counter and the flags, all valid;
- `bothLabels` and `twoExits`, exits from an inner block to the inner and to the outer label,
  with assertions after each block, all valid;
- `nestUpd`, a nested `if`, then an `if` adding one to the value it merges, and a bound on that
  value, valid;
- `down`, a recursive procedure, and `countUp`, a loop with an invariant, on which the generator
  fails at once: every goal is unknown with reason `tactic`.

The accepted certificates depend on the standard axioms only.
-/

namespace Core.Monadic.LeanVCGen.LayeredTest

open Lean Strata Strata.LeanVCGen Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

/-- The certificate tactic of the layered generator. -/
def layered : LeanOptions := { tactic := some "(lean_lwp_comp; all_goals lean_lwp_close)" }

/-- Three sequential `if`s on `x`, each adding one to `y` on one branch. -/
def stepsPgm : StrataDDM.Program :=
#strata
program Core;
procedure steps(x : int, out y : int)
spec {
  requires [nonneg]: (int.ge(x, 0));
  ensures [bound]: (int.le(y, 3));
}
{
  y := 0;
  if (int.gt(x, 1)) { y := int.add(y, 1); }
  if (int.gt(x, 2)) { y := int.add(y, 1); }
  if (int.gt(x, 3)) { y := int.add(y, 1); }
  assert [low]: int.ge(y, 0);
  assert [high]: int.le(y, x);
};
#end

/-- `stepsPgm`, type-checked. -/
def steps : Core.Program := tc stepsPgm

/-- info: low: valid
high: valid
bound: valid -/
#guard_msgs in
#eval verdicts steps layered

/-- An exit from one branch of an `if`, then an assertion on the paths that continue. -/
def earlyPgm : StrataDDM.Program :=
#strata
program Core;
procedure early(x : int, out y : int)
spec {
  ensures [nonneg]: (int.ge(y, 0));
}
{
  y := 0;
  exit_block: {
    if (int.lt(x, 0)) { exit exit_block; }
    y := x;
    assert [pos]: int.ge(y, 0);
  }
};
#end

/-- `earlyPgm`, type-checked. -/
def early : Core.Program := tc earlyPgm

/-- info: pos: valid
nonneg: valid -/
#guard_msgs in
#eval verdicts early layered

/-- Two sequential `if`s, then a valid assertion and the false assertion `y ≥ 1` (it fails at
    `x = 0`). -/
def wrongPgm : StrataDDM.Program :=
#strata
program Core;
procedure wrong(x : int, out y : int)
spec {
  requires [nonneg]: (int.ge(x, 0));
}
{
  y := 0;
  if (int.gt(x, 1)) { y := int.add(y, 1); }
  if (int.gt(x, 2)) { y := int.add(y, 1); }
  assert [low]: int.ge(y, 0);
  assert [one]: int.ge(y, 1);
};
#end

/-- `wrongPgm`, type-checked. -/
def wrong : Core.Program := tc wrongPgm

/-- info: low: valid
one: unknown (tactic) -/
#guard_msgs in
#eval verdicts wrong layered

/-- info: low: valid
high: valid
bound: valid
high for steps: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#eval verdicts steps layered (axiomsOf := "high")

/-- Six sequential `if`s on `x`, each adding one to `y` on one branch, then `y ≤ x`. -/
def sixPgm : StrataDDM.Program :=
#strata
program Core;
procedure six(x : int, out y : int)
spec {
  requires [nonneg]: (int.ge(x, 0));
}
{
  y := 0;
  if (int.gt(x, 1)) { y := int.add(y, 1); }
  if (int.gt(x, 2)) { y := int.add(y, 1); }
  if (int.gt(x, 3)) { y := int.add(y, 1); }
  if (int.gt(x, 4)) { y := int.add(y, 1); }
  if (int.gt(x, 5)) { y := int.add(y, 1); }
  if (int.gt(x, 6)) { y := int.add(y, 1); }
  assert [high]: int.le(y, x);
};
#end

/-- `sixPgm`, type-checked. -/
def six : Core.Program := tc sixPgm

/-- info: high: valid -/
#guard_msgs in
#eval verdicts six layered

/-- `==` assertions and postconditions on a sum, and a procedure calling one twice. -/
def eqPgm : StrataDDM.Program :=
#strata
program Core;
procedure eqAdd(n : int, out r : int)
spec { ensures [post]: (r == int.add(n, n)); }
{
  r := int.add(n, n);
  assert [a]: r == int.add(n, n);
  assert [b]: int.sub(r, r) == 0;
};
procedure Double(n : int, out result : int)
spec { ensures [double_correct]: (result == int.mul(n, 2)); }
{ result := int.add(n, n); };
procedure TestProc(x : int, out output : int)
spec { ensures [testProc_result]: (output == int.mul(x, 4)); }
{
  call Double(x, out output);
  assert [twice]: output == int.mul(x, 2);
  call Double(output, out output);
  assert [quad]: output == int.mul(x, 4);
};
#end

/-- `eqPgm`, type-checked. -/
def eqProg : Core.Program := tc eqPgm

/-- info: a: valid
b: valid
post: valid
double_correct: valid
twice: valid
quad: valid
testProc_result: valid -/
#guard_msgs in
#eval verdicts eqProg layered

/-- A Boolean flag set by one `if` and tested by the next, and an exit from one branch of an `if`
    in a block, with assertions inside and after the block. -/
def flagsPgm : StrataDDM.Program :=
#strata
program Core;
procedure bools2(x : int, out y : int)
spec { requires [nonneg]: (int.ge(x, 0)); }
{
  y := 0;
  var b : bool := false;
  if (int.gt(x, 1)) { b := true; }
  if (b) { y := int.add(y, 1); }
  assert [ylex]: int.le(y, x);
};
procedure exits(x : int, out y : int)
spec { ensures [post]: (int.ge(y, 0)); }
{
  y := 0;
  blk: {
    if (int.gt(x, 5)) { y := 1; exit blk; } else { y := 2; }
    assert [inner]: y == 2;
    if (int.gt(x, 2)) { y := int.add(y, 1); }
  }
  assert [after]: int.ge(y, 1);
};
#end

/-- `flagsPgm`, type-checked. -/
def flags : Core.Program := tc flagsPgm

/-- info: ylex: valid
inner: valid
after: valid
post: valid -/
#guard_msgs in
#eval verdicts flags layered

/-- Four sequential `if`s, each with a nested `if` adding 2 or 1 to `y`, then bounds on `y`. -/
def nestPgm : StrataDDM.Program :=
#strata
program Core;
procedure nest(x : int, out y : int)
spec { requires [nonneg]: (int.ge(x, 0)); }
{
  y := 0;
  if (int.gt(x, 1)) { if (int.gt(x, 5)) { y := int.add(y, 2); } else { y := int.add(y, 1); } }
  if (int.gt(x, 2)) { if (int.gt(x, 6)) { y := int.add(y, 2); } else { y := int.add(y, 1); } }
  if (int.gt(x, 3)) { if (int.gt(x, 7)) { y := int.add(y, 2); } else { y := int.add(y, 1); } }
  if (int.gt(x, 4)) { if (int.gt(x, 8)) { y := int.add(y, 2); } else { y := int.add(y, 1); } }
  assert [le8]: int.le(y, 8);
  assert [ge0]: int.ge(y, 0);
};
#end

/-- `nestPgm`, type-checked. -/
def nest : Core.Program := tc nestPgm

/-- info: le8: valid
ge0: valid -/
#guard_msgs in
#eval verdicts nest layered

/-- Six sequential `if`s, each adding one to `y` on its then branch and to `z` on its else
    branch, then `y ≤ x`. -/
def twoPgm : StrataDDM.Program :=
#strata
program Core;
procedure two(x : int, out y : int)
spec { requires [nonneg]: (int.ge(x, 0)); }
{
  y := 0;
  var z : int := 0;
  if (int.gt(x, 1)) { y := int.add(y, 1); } else { z := int.add(z, 1); }
  if (int.gt(x, 2)) { y := int.add(y, 1); } else { z := int.add(z, 1); }
  if (int.gt(x, 3)) { y := int.add(y, 1); } else { z := int.add(z, 1); }
  if (int.gt(x, 4)) { y := int.add(y, 1); } else { z := int.add(z, 1); }
  if (int.gt(x, 5)) { y := int.add(y, 1); } else { z := int.add(z, 1); }
  if (int.gt(x, 6)) { y := int.add(y, 1); } else { z := int.add(z, 1); }
  assert [high]: int.le(y, x);
};
#end

/-- `twoPgm`, type-checked. -/
def two : Core.Program := tc twoPgm

/-- info: high: valid -/
#guard_msgs in
#eval verdicts two layered

/-- `==` assertions and a postcondition on values merged by an `if`: equal branches, a one-sided
    `if` (also under a negation and with both sides equal), and different branches with a Boolean
    flag; and `==` and `!=` on merged values nested under `||`, `==>`, `!` and `if` conditions,
    on integers and on a Boolean. -/
def eqMergePgm : StrataDDM.Program :=
#strata
program Core;
procedure same(x : int, out y : int)
{
  if (int.gt(x, 0)) { y := int.add(x, 1); } else { y := int.add(x, 1); }
  assert [sameEq]: y == int.add(x, 1);
};
procedure oneSided(x : int, out y : int)
spec { ensures [neqPost]: (y != 2); }
{
  y := 0;
  if (int.gt(x, 0)) { y := 1; }
  assert [addZero]: int.add(y, 0) == y;
  assert [zeroOrOne]: (y == 0) || (y == 1);
  assert [notEq]: !(y == 2);
  assert [neq]: y != 2;
  assert [selfEq]: y == y;
};
procedure eqIf(x : int, out y : int)
spec { ensures [eqPost]: (y == int.add(x, 1)) || (y == int.add(x, 2)); }
{
  var b : bool := false;
  if (int.gt(x, 0)) { y := int.add(x, 1); b := true; } else { y := int.add(x, 2); }
  assert [eqBranch]: (y == int.add(x, 1)) || (y == int.add(x, 2));
  assert [eqFlag]: b == int.gt(x, 0);
};
procedure nested(x : int, out y : int, out w : int)
{
  y := 0;
  if (int.gt(x, 0)) { y := 1; }
  assert [disjNeq]: (y != 2) || (x == 0);
  assert [disjEq]: ((y == 0) || (y == 1)) || (x == 7);
  assert [implNeq]: int.gt(x, 0) ==> (y != 0);
  assert [dblNeg]: (!(!(y == 1))) || (y == 0);
  w := 0;
  if (y != 2) { w := 1; }
  assert [condNeq]: w == 1;
  if (!(y == 0)) { assert [condNot]: int.gt(y, 0); }
};
procedure nestedMerge(x : int, out y : int, out b : bool)
{
  b := false;
  if (int.gt(x, 3)) { y := 7; b := true; } else { y := 9; }
  assert [mergeNeq]: (y != 8) || int.gt(x, 3);
  assert [boolNeq]: (b != true) ==> !(int.gt(x, 3));
};
procedure neqGuard(x : int, out y : int, out w : int, out v : int)
{
  y := 0;
  if (int.gt(x, 0)) { y := 1; }
  if (y != 0) { w := 1; } else { w := 2; }
  assert [flatNeq]: int.gt(x, 0) ==> (w == 1);
  v := 0;
  if (int.gt(x, 5)) { if (y != 0) { v := 1; } else { v := 2; } }
  assert [nestNeq]: int.gt(x, 5) ==> (v == 1);
};
#end

/-- `eqMergePgm`, type-checked. -/
def eqMerge : Core.Program := tc eqMergePgm

/-- info: sameEq: valid
addZero: valid
zeroOrOne: valid
notEq: valid
neq: valid
selfEq: valid
neqPost: valid
eqBranch: valid
eqFlag: valid
eqPost: valid
disjNeq: valid
disjEq: valid
implNeq: valid
dblNeg: valid
condNeq: valid
condNot: valid
mergeNeq: valid
boolNeq: valid
flatNeq: valid
nestNeq: valid -/
#guard_msgs in
#eval verdicts eqMerge layered

/-- Four Boolean flags assigned after their declarations, each tested by an `if` adding one to `y`,
    and three assertions on `y` and the flags: each certificate closes the leaves of the other two
    assertions before the passive form. -/
def fourFlagsPgm : StrataDDM.Program :=
#strata
program Core;
procedure fourFlags(x : int, out y : int)
spec { requires [nn]: int.ge(x, 0); }
{
  var b0 : bool;
  b0 := int.gt(x, 1);
  var b1 : bool;
  b1 := int.gt(x, 2);
  var b2 : bool;
  b2 := int.gt(x, 3);
  var b3 : bool;
  b3 := int.gt(x, 4);
  y := 0;
  if (b0) { y := int.add(y, 1); }
  if (b1) { y := int.add(y, 1); }
  if (b2) { y := int.add(y, 1); }
  if (b3) { y := int.add(y, 1); }
  assert [fle]: int.le(y, x);
  assert [fne]: (y != int.add(x, 1)) || (b0 != b1);
  assert [fwrong]: (y != 2) || b0;
};
#end

/-- `fourFlagsPgm`, type-checked. -/
def fourFlags : Core.Program := tc fourFlagsPgm

/-- info: fle: valid
fne: valid
fwrong: valid -/
#guard_msgs in
#eval verdicts fourFlags layered

/-- Exits from an inner block to the inner and to the outer label: from the two branches of one
    `if`, and from two sequential `if`s, with assertions after each block. -/
def nestedExitPgm : StrataDDM.Program :=
#strata
program Core;
procedure bothLabels(x : int, out y : int)
spec { ensures [post1]: (int.ge(y, 1)); }
{
  y := 0;
  outer: {
    inner: {
      if (int.gt(x, 5)) { y := 1; exit outer; } else { y := 2; exit inner; }
    }
    assert [mid1]: int.ge(y, 2);
    y := int.add(y, 1);
  }
  assert [after1]: int.ge(y, 1);
};
procedure twoExits(x : int, out y : int)
spec { ensures [post2]: (int.ge(y, 1)); }
{
  y := 0;
  outer: {
    inner: {
      if (int.gt(x, 5)) { y := 1; exit outer; }
      if (int.gt(x, 2)) { y := 2; exit inner; }
      y := 3;
    }
    assert [mid2]: int.ge(y, 2);
    if (int.gt(x, 0)) { y := int.add(y, 1); }
  }
  assert [after2]: int.ge(y, 1);
};
#end

/-- `nestedExitPgm`, type-checked. -/
def nestedExit : Core.Program := tc nestedExitPgm

/-- info: mid1: valid
after1: valid
post1: valid
mid2: valid
after2: valid
post2: valid -/
#guard_msgs in
#eval verdicts nestedExit layered

/-- A nested `if`, then an `if` adding one to the value it merges. -/
def nestUpdPgm : StrataDDM.Program :=
#strata
program Core;
procedure nestUpd(x : int, out y : int)
spec {
  requires [nn]: (int.ge(x, 0));
}
{
  y := 0;
  if (int.gt(x, 1)) { if (int.gt(x, 5)) { y := 3; } else { y := 1; } } else { y := 2; }
  if (int.gt(x, 2)) { y := int.add(y, 1); }
  assert [ok]: int.le(y, 4);
};
#end

/-- `nestUpdPgm`, type-checked. -/
def nestUpd : Core.Program := tc nestUpdPgm

/-- info: ok: valid -/
#guard_msgs in
#eval verdicts nestUpd layered

/-- A recursive procedure: the layered generator fails on it at once, so each goal is `unknown`
    with reason `tactic`, not `timeout`. -/
def downPgm : StrataDDM.Program :=
#strata
program Core;
procedure down(n : int, out r : int)
spec {
  requires [nn]: (int.ge(n, 0));
  ensures [zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call down(int.sub(n, 1), out r);
    assert [rz]: r == 0;
  }
};
#end

/-- `downPgm`, type-checked. -/
def down : Core.Program := tc downPgm

/-- info: $__callElimAssert_nn_2: unknown (tactic)
rz: unknown (tactic)
zero: unknown (tactic) -/
#guard_msgs in
#eval verdicts down layered

/-- A loop with the invariant `i ≤ n`: the layered generator fails on it at once, so each goal is
    `unknown` with reason `tactic`, not `timeout`. -/
def countUpPgm : StrataDDM.Program :=
#strata
program Core;
procedure countUp(n : int, out i : int)
spec {
  requires [nn]: (int.ge(n, 0));
  ensures [done]: (i == n);
}
{
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
  {
    i := int.add(i, 1);
  }
};
#end

/-- `countUpPgm`, type-checked. -/
def countUp : Core.Program := tc countUpPgm

/-- info: done: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_0_0: unknown (tactic)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: unknown (tactic) -/
#guard_msgs in
#eval verdicts countUp layered

end Core.Monadic.LeanVCGen.LayeredTest
