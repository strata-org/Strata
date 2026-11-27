/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # Point checks at a loop head under `--cel-mode gating`

precondElim checks the preconditions of a loop guard's partial calls before the loop and again
at the end of its body; both name the loop's head. The check before the loop belongs at the
head's first arrival, the one at the end of the body at its re-entries (`PointCheckId.reentry`),
so each is confirmed only by the evaluation of the guard it stands for:
* `entryHolds`: the second loop is entered with `g == 1`, so its entry check holds (the first
  loop has no invariant, so the solver finds a model): `❓ unknown`; its end check fails with
  `g == 0`: `❌ fail`;
* `endHolds`: the loop is entered with `g == 0`, so its entry check fails: `❌ fail`; its end
  check, which `invariant int.le(g, 0)` would prove, is not confirmed by the first evaluation:
  `❓ unknown`;
* `invariantEntry`: the entry check of an invariant's precondition, which holds at entry, is not
  confirmed by a re-entry: `❓ unknown`; its end check fails with `g == 0`: `❌ fail`;
* `measureEntry`: likewise the entry check of a measure's precondition: `❓ unknown`; its end
  check fails with `g == 0`: `❌ fail`. The measure's lower-bound and decrease checks read
  `int.safeDiv(10, g)` at `g == 0`, whose value the probed second check gives
  (`Core.Counterexample.ProbeEncode`): `❌ fail`;
* `nestedEntry`: an inner loop entered on each iteration of an outer one, with `g == 1` on the
  first and `g == 0` on the second: its entry check fails at its first arrival in the second
  outer iteration: `❌ fail`; its end check holds: `✅ pass`;
* `nestedReentry`: the same inner loop entered with `g == k`, which is not zero, so its entry
  check never fails: `❓ unknown`; its end check fails with `g == 0`: `❌ fail`. -/

namespace Strata.CounterexampleLoopPointCheckTest

/-- A loop entered with `g == 1` whose body makes `g` zero. -/
private def entryHolds :=
#strata
program Core;
procedure test()
{
  var g : int := 0;
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); g := 1; }
  while (int.gt(int.safeDiv(10, g), 0)) { g := int.sub(g, 1); }
};
#end

/-- A loop entered with `g == 0`. -/
private def endHolds :=
#strata
program Core;
procedure test(g0 : int)
{
  var g : int := g0;
  assume (g == 0);
  while (int.gt(int.safeDiv(10, g), 0)) { g := int.sub(g, 1); }
};
#end

/-- A loop whose invariant divides by a variable that is `1` at entry. -/
private def invariantEntry :=
#strata
program Core;
procedure test()
{
  var g : int := 0;
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); g := 1; }
  while (int.lt(i, 3))
    invariant int.gt(int.safeDiv(10, g), 0)
  { i := int.add(i, 1); g := int.sub(g, 1); }
};
#end

/-- A loop whose measure divides by a variable that is `1` at entry. -/
private def measureEntry :=
#strata
program Core;
procedure test()
{
  var g : int := 0;
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); g := 1; }
  while (int.lt(i, 3))
    decreases int.sub(int.safeDiv(10, g), i)
  { i := int.add(i, 1); g := int.sub(g, 1); }
};
#end

/-- An inner loop entered with `g == 1` in the first outer iteration and `g == 0` in the
    second. -/
private def nestedEntry :=
#strata
program Core;
procedure test()
{
  var g : int := 0;
  var k : int := 0;
  while (int.lt(k, 2)) {
    k := int.add(k, 1);
    g := int.sub(2, k);
    while (int.gt(int.safeDiv(10, g), 0)) { g := 20; }
  }
};
#end

/-- An inner loop entered with `g == k` in each outer iteration, whose body makes `g` zero. -/
private def nestedReentry :=
#strata
program Core;
procedure test()
{
  var g : int := 0;
  var k : int := 0;
  while (int.lt(k, 2)) {
    k := int.add(k, 1);
    g := k;
    while (int.gt(int.safeDiv(10, g), 0)) { g := int.sub(g, 1); }
  }
};
#end

/-- The verdicts of `pgm` under `--cel-mode gating`, each VC generator. -/
private def run (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := some .gating, solverTimeout := 60 })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: Core.VCGenMode.symbolic: [loop_guard_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed), loop_guard_end_calls_Int.SafeDiv_0 ❌ fail]
Core.VCGenMode.wp: [loop_guard_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed), loop_guard_end_calls_Int.SafeDiv_0 ❌ fail]
-/
#guard_msgs in
#eval run entryHolds

/--
info: Core.VCGenMode.symbolic: [loop_guard_calls_Int.SafeDiv_0 ❌ fail, loop_guard_end_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [loop_guard_calls_Int.SafeDiv_0 ❌ fail, loop_guard_end_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval run endHolds

/--
info: Core.VCGenMode.symbolic: [loop_invariant_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed), insertLoopInvAssert_entry_invariant_loop_0_0 ❓ unknown (counterexample not confirmed), loop_invariant_end_calls_Int.SafeDiv_0 ❌ fail, insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 ❌ fail]
Core.VCGenMode.wp: [loop_invariant_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed), insertLoopInvAssert_entry_invariant_loop_0_0 ❓ unknown (counterexample not confirmed), loop_invariant_end_calls_Int.SafeDiv_0 ❌ fail, insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 ❌ fail]
-/
#guard_msgs in
#eval run invariantEntry

/--
info: Core.VCGenMode.symbolic: [loop_measure_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed), insertLoopInvAssert_measure_lb_loop_0 ❌ fail, loop_measure_end_calls_Int.SafeDiv_0 ❌ fail, insertLoopInvAssert_measure_decrease_loop_0 ❌ fail]
Core.VCGenMode.wp: [loop_measure_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed), insertLoopInvAssert_measure_lb_loop_0 ❌ fail, loop_measure_end_calls_Int.SafeDiv_0 ❌ fail, insertLoopInvAssert_measure_decrease_loop_0 ❌ fail]
-/
#guard_msgs in
#eval run measureEntry

/--
info: Core.VCGenMode.symbolic: [loop_guard_calls_Int.SafeDiv_0 ❌ fail, loop_guard_end_calls_Int.SafeDiv_0 ✅ pass]
Core.VCGenMode.wp: [loop_guard_calls_Int.SafeDiv_0 ❌ fail, loop_guard_end_calls_Int.SafeDiv_0 ✅ pass]
-/
#guard_msgs in
#eval run nestedEntry

/--
info: Core.VCGenMode.symbolic: [loop_guard_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed), loop_guard_end_calls_Int.SafeDiv_0 ❌ fail]
Core.VCGenMode.wp: [loop_guard_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed), loop_guard_end_calls_Int.SafeDiv_0 ❌ fail]
-/
#guard_msgs in
#eval run nestedReentry

end Strata.CounterexampleLoopPointCheckTest
