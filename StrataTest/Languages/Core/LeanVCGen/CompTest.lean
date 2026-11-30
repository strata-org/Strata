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

/-! # The `lean-comp` mode on structured, call-free procedures

Each test parses and type-checks a Core program, runs `verifyWithEnv`'s driver over the current
environment, and prints one line per assertion: its label, `valid` or `unknown`, and for an
unknown assertion the reason of its first rejected certificate. The programs are:

- `incr`, `countUp` (a loop with the invariant `i ≤ n`) and `twin` (a loop with the inductive
  invariant `x = y ∧ x ≤ 10`), whose assertions and postconditions are all valid;
- `bad`, with a true and two false assertions and a false postcondition;
- `assumed`, whose assertion repeats the condition of a preceding `assume`, valid in both modes;
- `unusedVar`, a loop after a variable declared without a value and never used, valid in both
  modes;
- `incr` again with a tactic that closes the leaf goals by `sorry`, with a quotation that
  does not evaluate back to the program, and under a heartbeat limit that every certificate
  hits, where each goal is reported as not passed (unknown), so that the run counts it as a
  failure, and under a wall-clock limit of one millisecond, where each goal is unknown.

Every valid verdict comes with kernel-checked certificates; `certs` lists their axioms.
-/

namespace Core.Monadic.LeanVCGen.CompTest

open Lean Strata Strata.LeanVCGen Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

/-- `incr(x) returns (y) requires x ≥ 0 ensures y > 0 { y := x + 1; assert [a] y > 0 }`. -/
def incrPgm : StrataDDM.Program :=
#strata
program Core;
procedure incr(x : int, out y : int)
spec {
  requires [nonneg]: (int.ge(x, 0));
  ensures [pos]: (int.gt(y, 0));
}
{
  y := int.add(x, 1);
  assert [a]: int.gt(y, 0);
};
#end

/-- `incrPgm`, type-checked. -/
def incr : Core.Program := tc incrPgm

/-- `countUp(n) returns (i) requires n ≥ 0 ensures i == n`, a loop with the invariant
`i ≤ n`. -/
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

/-- `twin() returns (x, y) ensures y ≤ 10`, a loop with the inductive invariant
`x == y && x ≤ 10`. -/
def twinPgm : StrataDDM.Program :=
#strata
program Core;
procedure twin(out x : int, out y : int)
spec {
  ensures [le10]: (int.le(y, 10));
}
{
  x := 0;
  y := 0;
  while (int.lt(x, 10))
    invariant (x == y) && int.le(x, 10)
  {
    x := int.add(x, 1);
    y := int.add(y, 1);
  }
  assert [eq]: x == y;
};
#end

/-- `twinPgm`, type-checked. -/
def twin : Core.Program := tc twinPgm

/-- `bad(x) returns (y) requires x ≥ 0 ensures y > 5`, with the true assertion `y > 0`, the
false assertion `y > 1` and the false postcondition. -/
def badPgm : StrataDDM.Program :=
#strata
program Core;
procedure bad(x : int, out y : int)
spec {
  requires [nonneg]: (int.ge(x, 0));
  ensures [big]: (int.gt(y, 5));
}
{
  y := int.add(x, 1);
  assert [ok]: int.gt(y, 0);
  assert [nope]: int.gt(y, 1);
  assert [neg]: int.lt(x, 0);
};
#end

/-- `badPgm`, type-checked. -/
def bad : Core.Program := tc badPgm

/-- `A1(x) returns (y)`, which assumes `x > 0` and then asserts it. -/
def assumedPgm : StrataDDM.Program :=
#strata
program Core;
procedure A1(x : int, out y : int) {
  assume (int.gt(x, 0));
  assert [xpos]: (int.gt(x, 0));
  y := x;
};
#end

/-- `assumedPgm`, type-checked. -/
def assumed : Core.Program := tc assumedPgm

/-- `T6(n) returns (i)`, which declares `k` without a value, never uses it, and counts `i` up to
`n` in a loop with the invariant `i ≥ 0`. -/
def unusedVarPgm : StrataDDM.Program :=
#strata
program Core;
procedure T6(n : int, out i : int)
spec {
  ensures [done]: int.ge(i, 0);
}
{
  var k : int;
  i := 0;
  while (int.lt(i, n)) invariant int.ge(i, 0) { i := int.add(i, 1); }
  assert [after]: int.ge(i, 0);
};
#end

/-- `unusedVarPgm`, type-checked. -/
def unusedVar : Core.Program := tc unusedVarPgm

/--
info: a: valid
pos: valid
-/
#guard_msgs in
#eval verdicts incr

/--
info: done: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts countUp

/--
info: eq: valid
le10: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts twin

/-! The loop programs in the step mode. -/

/--
info: done: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts countUp (mode := .step)

/--
info: eq: valid
le10: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts twin (mode := .step)

/--
info: ok: valid
nope: unknown (tactic)
neg: unknown (tactic)
big: unknown (tactic)
-/
#guard_msgs in
#eval verdicts bad

/--
info: a: unknown (sorry)
pos: unknown (sorry)
-/
#guard_msgs in
#eval verdicts incr { tactic := some "(lean_wp_comp; all_goals sorry)" }

/--
info: a: unknown (quote)
pos: unknown (quote)
-/
#guard_msgs in
#eval verdicts incr (quote := some fun _ => toExpr ({ decls := [] } : Core.Program))

/--
info: a for incr: [propext, Classical.choice, Quot.sound]
pos for incr: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#eval certs incr

/-- info: xpos: valid -/
#guard_msgs in
#eval verdicts assumed

/-- info: xpos: valid -/
#guard_msgs in
#eval verdicts assumed (mode := .step)

/--
info: after: valid
done: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts unusedVar

/--
info: after: valid
done: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts unusedVar (mode := .step)

/-- A program under a heartbeat limit of one thousand: every certificate hits the limit, and each
goal is reported as not passed (unknown, not a timeout), so the run counts it as a failure. -/
def timeoutLines (p : Core.Program) : MetaM Unit := do
  let (rs, recs) ← verifyWithEnvRecords (← getEnv) p (noWallClock { maxHeartbeats := 1 }) .comp
  for r in rs do
    IO.println s!"{r.obligation.label}: success {r.isSuccess} timeout {r.isTimeout}"
  IO.println s!"reasons: {recs.toList.map (·.reason)}"

/--
info: a: success false timeout false
pos: success false timeout false
reasons: [timeout, timeout]
-/
#guard_msgs in
#eval timeoutLines incr

/-- One line per goal of `p` under the options `opts`, by default a heartbeat limit of one
thousand and no wall-clock limit: its label, its verdict (`valid`, `timeout` or `unknown`), and
the reason of its first rejected certificate. -/
def limitLines (p : Core.Program) (opts : LeanOptions := noWallClock { maxHeartbeats := 1 }) :
    MetaM Unit := do
  let (rs, recs) ← verifyWithEnvRecords (← getEnv) p opts .comp
  for r in rs do
    let v := if r.isSuccess then "valid" else if r.isTimeout then "timeout" else "unknown"
    let why := (recs.find? fun c => c.site.reported == r.obligation.label && !c.result.isOk).map
      (·.reason) |>.getD "none"
    IO.println s!"{r.obligation.label}: {v} ({why})"

-- `bad`, whose assertions `nope` and `neg` are false, under the same limit: no goal passes and none is a
-- timeout, so the run's exit code reports a failure.
/--
info: ok: unknown (timeout)
nope: unknown (timeout)
neg: unknown (timeout)
big: unknown (timeout)
-/
#guard_msgs in
#eval limitLines bad

-- `incr` under a wall-clock limit of one millisecond, which every certificate takes longer than:
-- each goal is unknown with reason `timeout`, whether the limit stopped the certificate or the
-- certificate finished first.
/--
info: a: unknown (timeout)
pos: unknown (timeout)
-/
#guard_msgs in
#eval limitLines incr { timeoutMs := 1 }

end Core.Monadic.LeanVCGen.CompTest
