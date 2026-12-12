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

/-! # The `lean-comp` mode on procedures with calls

Each test parses and type-checks a Core program, runs `verifyWithEnv`'s driver over the current
environment, and prints one line per assertion: its label, `valid` or `unknown`, and for an
unknown assertion the reason of its first rejected certificate. Calls are inlined: the generic VC
generator unfolds the procedures' meaning `callMeaning` and runs the callee's body, unless a callee
is recursive; then every call is read through the callee's contract. The programs are:

- `doubleTwice`: `Examples/DoubleTwice.core.st` with two caller assertions after the calls;
  every assertion and postcondition is valid, for both entry procedures;
- `pingPong`: two mutually recursive procedures, whose calls are read through their contracts;
  every assertion, precondition and postcondition is valid;
- `loopCallee`: a caller `Main` that calls `CountUp`, whose body is a loop; every assertion and
  postcondition is valid, for both entry procedures;
- `pre`: a caller `Bad` that calls `Pos` with an argument violating `Pos`'s precondition. The
  precondition check at the call (`xpos`, reported under `callElim`'s label
  `$__callElimAssert_xpos_2`, as at every call site) is unknown. `Pos`'s postcondition `ypos` holds
  for the entry `Pos`, and in the run of `Bad` the call assumes the precondition after checking it,
  so that run stops there; `ypos` is valid, and so are `Pos`'s assertion `ycopy` and `Bad`'s
  postcondition `zany`. When only `Bad` is verified, only `Bad`'s goals are reported: `Pos`'s goals,
  whose certificates would cover only the run of `Bad`, are left out, as the SMT pipelines leave
  them out under `--procedures`;
- `loopTypes`: `pingPong` with `L1`, whose loop calls `Ping` and has an invariant that does not
  mention the call's output `r`; the stored type of `r` is carried across the loop head, and
  every goal is valid in both modes;
- `twoLoops`: `pingPong` with `L4`, a loop calling `Ping` and a loop calling `Pong` and `Ping`,
  whose invariants say `r == 0`, then the assertions `r == 0` (valid) and `r == 1` (false,
  unknown), in both modes;
- `cfgTypes`: `pingPong` with `L1C`, a CFG loop calling `Ping` whose cut invariant does not
  mention the call's output `k`; every goal is valid in both modes;
- `contractedLoop`: `Main` calls `Lp`, whose loop has no invariant, through `Lp`'s contract;
  every goal but the false `zbad` is valid in both modes.
- `twoSites`: `Two` calls `Pos` twice, on `1` and, in a branch, on `u - u`; the precondition
  check at the first call is valid and the one at the second is unknown, in both modes. The two
  checks have the label `xpos` and differ only in their metadata, which the closers compare in
  the kernel (`reduceMetaDataEq`).

Every valid verdict comes with kernel-checked certificates; `verdicts` lists the axioms of those of
one assertion.
-/

namespace Core.Monadic.LeanVCGen.CallTest

open Lean Strata Strata.LeanVCGen Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

/-- The options of the tests, verifying the procedures `procs` (all when `none`). -/
def testOpts (procs : Option (List String) := none) : LeanOptions :=
  { proceduresToVerify := procs }

/-- `Examples/DoubleTwice.core.st` with the caller assertions `twice` and `quad`. -/
def doubleTwicePgm : StrataDDM.Program :=
#strata
program Core;

procedure Double(n : int, out result : int)
spec {
  ensures [double_correct]: (result == int.mul(n, 2));
}
{
  result := int.add(n, n);
};

procedure TestProc(x : int, out output : int)
spec {
  ensures [testProc_result]: (output == int.mul(x, 4));
}
{
  call Double(x, out output);
  assert [twice]: output == int.mul(x, 2);
  call Double(output, out output);
  assert [quad]: output == int.mul(x, 4);
};
#end

/-- `doubleTwicePgm`, type-checked. -/
def doubleTwice : Core.Program := tc doubleTwicePgm

/-- `Ping(n)` and `Pong(n)`, `n ≥ 0`, call each other on `n - 1` until `n = 0` and return
`r = 0`; `Ping` asserts the result of its call. -/
def pingPongPgm : StrataDDM.Program :=
#strata
program Core;

rec procedure Ping(n : int, out r : int)
spec {
  requires [ping_nn]: (int.ge(n, 0));
  ensures [ping_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Pong(int.sub(n, 1), out r);
    assert [ping_rz]: r == 0;
  }
}

procedure Pong(n : int, out r : int)
spec {
  requires [pong_nn]: (int.ge(n, 0));
  ensures [pong_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Ping(int.sub(n, 1), out r);
  }
};
#end

/-- `pingPongPgm`, type-checked. -/
def pingPong : Core.Program := tc pingPongPgm

/-- `CountUp(n) returns (i)`, `n ≥ 0`, counts `i` up to `n` in a loop; `Main` calls it on `5`. -/
def loopCalleePgm : StrataDDM.Program :=
#strata
program Core;

procedure CountUp(n : int, out i : int)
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

procedure Main(out r : int)
spec {
  ensures [r5]: (r == 5);
}
{
  call CountUp(5, out r);
  assert [got]: r == 5;
};
#end

/-- `loopCalleePgm`, type-checked. -/
def loopCallee : Core.Program := tc loopCalleePgm

/-- `pingPongPgm` with `L1(n) returns (r)`, which calls `Ping` in a loop whose invariant does not
mention the output `r` of the call. -/
def loopTypesPgm : StrataDDM.Program :=
#strata
program Core;

rec procedure Ping(n : int, out r : int)
spec {
  requires [ping_nn]: (int.ge(n, 0));
  ensures [ping_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Pong(int.sub(n, 1), out r);
    assert [ping_rz]: r == 0;
  }
}

procedure Pong(n : int, out r : int)
spec {
  requires [pong_nn]: (int.ge(n, 0));
  ensures [pong_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Ping(int.sub(n, 1), out r);
  }
};
procedure L1(n : int, out r : int) {
  var i : int := 0;
  r := 0;
  while (int.lt(i, n)) invariant int.ge(i, 0) {
    call Ping(i, out r);
    assert [ok_r0]: (r == 0);
    i := int.add(i, 1);
  }
};
#end

/-- `loopTypesPgm`, type-checked. -/
def loopTypes : Core.Program := tc loopTypesPgm

/-- `pingPongPgm` with `L4(n) returns (r)`, which calls `Ping` in a loop, then `Pong` and `Ping`
in a second loop, whose invariants say `r == 0`, and then asserts `r == 0` and the false
`r == 1`. -/
def twoLoopsPgm : StrataDDM.Program :=
#strata
program Core;

rec procedure Ping(n : int, out r : int)
spec {
  requires [ping_nn]: (int.ge(n, 0));
  ensures [ping_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Pong(int.sub(n, 1), out r);
    assert [ping_rz]: r == 0;
  }
}

procedure Pong(n : int, out r : int)
spec {
  requires [pong_nn]: (int.ge(n, 0));
  ensures [pong_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Ping(int.sub(n, 1), out r);
  }
};
procedure L4(n : int, out r : int) {
  var i : int := 0;
  r := 0;
  while (int.lt(i, n)) invariant (int.ge(i, 0) && (r == 0)) {
    call Ping(i, out r);
    i := int.add(i, 1);
  }
  var j : int := 0;
  while (int.lt(j, n)) invariant (int.ge(j, 0) && (r == 0)) {
    call Pong(j, out r);
    call Ping(j, out r);
    j := int.add(j, 1);
  }
  assert [after_ok]: (r == 0);
  assert [after_bad]: (r == 1);
};
#end

/-- `twoLoopsPgm`, type-checked. -/
def twoLoops : Core.Program := tc twoLoopsPgm

/-- `pingPongPgm` with `L1C(n) returns (r, k)`, a CFG loop that calls `Ping` with the output `k`,
which the invariant at the loop's cut point does not mention. -/
def cfgTypesPgm : StrataDDM.Program :=
#strata
program Core;

rec procedure Ping(n : int, out r : int)
spec {
  requires [ping_nn]: (int.ge(n, 0));
  ensures [ping_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Pong(int.sub(n, 1), out r);
    assert [ping_rz]: r == 0;
  }
}

procedure Pong(n : int, out r : int)
spec {
  requires [pong_nn]: (int.ge(n, 0));
  ensures [pong_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Ping(int.sub(n, 1), out r);
  }
};
procedure L1C(n : int, out r : int, out k : int)
spec {
  requires [pcl_nn]: (int.ge(n, 0));
}
cfg entry {
  entry: {
    r := 0;
    goto loop;
  }
  loop: {
    assert [pcl_inv]: int.ge(r, 0);
    branch (int.lt(r, n)) goto body else goto done;
  }
  body: {
    call Ping(r, out k);
    assert [pcl_zero]: k == 0;
    r := int.add(r, 1);
    goto loop;
  }
  done: {
    return;
  }
};
#end

/-- `cfgTypesPgm`, type-checked. -/
def cfgTypes : Core.Program := tc cfgTypesPgm

/-- `Lp(n) returns (z)`, whose loop has no invariant, read through its contract by `Main`, which
asserts `z ≥ 0` and the false `z ≥ 5` after the call. -/
def contractedLoopPgm : StrataDDM.Program :=
#strata
program Core;

procedure Lp(n : int, out z : int)
spec {
  requires [lnn]: int.ge(n, 0);
  ensures [lpos]: int.ge(z, 0);
}
{
  z := 0;
  while (int.lt(z, n)) { z := int.add(z, 1); }
};

procedure Main(out z : int)
spec {
  ensures [mpos]: int.ge(z, 0);
}
{
  call Lp(3, out z);
  assert [zpos]: int.ge(z, 0);
  assert [zbad]: int.ge(z, 5);
};
#end

/-- `contractedLoopPgm`, type-checked. -/
def contractedLoop : Core.Program := tc contractedLoopPgm

/-- `Pos(x) returns (y) requires x > 0 ensures y > 0`, and `Bad(u)`, which calls `Pos(u - u)`. -/
def prePgm : StrataDDM.Program :=
#strata
program Core;

procedure Pos(x : int, out y : int)
spec {
  requires [xpos]: (int.gt(x, 0));
  ensures [ypos]: (int.gt(y, 0));
}
{
  y := x;
  assert [ycopy]: y == x;
};

procedure Bad(u : int, out z : int)
spec {
  ensures [zany]: (z == z);
}
{
  call Pos(int.sub(u, u), out z);
};
#end

/-- `prePgm`, type-checked. -/
def pre : Core.Program := tc prePgm

/--
info: double_correct: valid
twice: valid
quad: valid
testProc_result: valid
double_correct for Double: [propext, Classical.choice, Quot.sound]
double_correct for TestProc: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#eval verdicts doubleTwice testOpts (axiomsOf := "double_correct")

/--
info: $__callElimAssert_pong_nn_2: valid
ping_rz: valid
ping_zero: valid
-/
#guard_msgs in
#eval verdicts pingPong (testOpts (some ["Ping"]))

/--
info: done: valid
$__callElimAssert_nn_2: valid
got: valid
r5: valid
insertLoopInvAssert_entry_invariant_loop_4_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_4_0: valid
-/
#guard_msgs in
#eval verdicts loopCallee testOpts

/--
info: ycopy: valid
ypos: valid
$__callElimAssert_xpos_2: unknown (tactic)
zany: valid
-/
#guard_msgs in
#eval verdicts pre testOpts

/--
info: ycopy: valid
ypos: valid
-/
#guard_msgs in
#eval verdicts pre (testOpts (some ["Pos"]))

/--
info: $__callElimAssert_xpos_2: unknown (tactic)
zany: valid
-/
#guard_msgs in
#eval verdicts pre (testOpts (some ["Bad"]))

/--
info: $__callElimAssert_ping_nn_10: valid
ok_r0: valid
insertLoopInvAssert_entry_invariant_loop_12_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_12_0: valid
-/
#guard_msgs in
#eval verdicts loopTypes (testOpts (some ["L1"]))

/--
info: $__callElimAssert_ping_nn_10: valid
ok_r0: valid
insertLoopInvAssert_entry_invariant_loop_12_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_12_0: valid
-/
#guard_msgs in
#eval verdicts loopTypes (testOpts (some ["L1"])) (mode := .step)

/--
info: $__callElimAssert_ping_nn_10: valid
$__callElimAssert_pong_nn_14: valid
$__callElimAssert_ping_nn_18: valid
after_ok: valid
after_bad: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_20_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_20_0: valid
insertLoopInvAssert_entry_invariant_loop_21_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_21_0: valid
-/
#guard_msgs in
#eval verdicts twoLoops (testOpts (some ["L4"]))

/--
info: $__callElimAssert_ping_nn_10: valid
$__callElimAssert_pong_nn_14: valid
$__callElimAssert_ping_nn_18: valid
after_ok: valid
after_bad: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_20_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_20_0: valid
insertLoopInvAssert_entry_invariant_loop_21_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_21_0: valid
-/
#guard_msgs in
#eval verdicts twoLoops (testOpts (some ["L4"])) (mode := .step)

/--
info: pcl_inv: valid
ping_nn: valid
pcl_zero: valid
-/
#guard_msgs in
#eval verdicts cfgTypes (testOpts (some ["L1C"]))

/--
info: pcl_inv: valid
ping_nn: valid
pcl_zero: valid
-/
#guard_msgs in
#eval verdicts cfgTypes (testOpts (some ["L1C"])) (mode := .step)

/--
info: $__callElimAssert_lnn_2: valid
zpos: valid
zbad: unknown (tactic)
mpos: valid
-/
#guard_msgs in
#eval verdicts contractedLoop (testOpts (some ["Main"]))

/--
info: $__callElimAssert_lnn_2: valid
zpos: valid
zbad: unknown (tactic)
mpos: valid
-/
#guard_msgs in
#eval verdicts contractedLoop (testOpts (some ["Main"])) (mode := .step)

/-- `Pos(x) returns (y)` requires `x > 0`; `Two(u)` calls it on `1`, then, when `u > 0`, on
`u - u`. -/
def twoSitesPgm : StrataDDM.Program :=
#strata
program Core;

procedure Pos(x : int, out y : int)
spec {
  requires [xpos]: (int.gt(x, 0));
}
{
  y := x;
};

procedure Two(u : int, out z : int)
{
  call Pos(1, out z);
  if (int.gt(u, 0)) {
    call Pos(int.sub(u, u), out z);
  }
};
#end

/-- `twoSitesPgm`, type-checked. -/
def twoSites : Core.Program := tc twoSitesPgm

/--
info: $__callElimAssert_xpos_2: valid
$__callElimAssert_xpos_6: unknown (tactic)
-/
#guard_msgs in
#eval verdicts twoSites testOpts

/--
info: $__callElimAssert_xpos_2: valid
$__callElimAssert_xpos_6: unknown (tactic)
-/
#guard_msgs in
#eval verdicts twoSites testOpts (mode := .step)

end Core.Monadic.LeanVCGen.CallTest
