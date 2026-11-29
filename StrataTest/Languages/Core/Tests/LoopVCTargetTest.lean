/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier
import StrataTest.Languages.Core.Tests.CounterexampleTestUtils

/-! # Loop-VC targets

The loop verification conditions `insertLoopInvariantAsserts` materializes are lifted to
the source program as loop-VC targets (`Target.loopVC`):

* `loopVCRun` decides each kind of VC on small synthetic units: the entry invariant (at
  the first head only), the maintained invariant (at a re-entry only), the measure's
  lower bound (at an iteration start), the measure's decrease (at a re-entry, against the
  value at the iteration's start), a VC that holds, a slice starting inside the body;
* `insertLoopInvUpstreamTarget`, along the `--vcgen symbolic` pipeline, rewrites each inserted
  assertion's target to the loop VC it checks;
* end to end (`--vcgen wp`), every failing loop VC is reported with a claim at the top of
  the source procedure, whether the solver or evaluation decides it (evaluation decides the
  entry invariant of `entry`, false at `i = 0`); a VC that holds is not. -/

namespace LoopVCTargetTest

open Core Lambda Imperative Core.CexTestUtils

/-- `a < b`. -/
private def lt (a b : Expression.Expr) : Expression.Expr := .app default (.app default intLtOp a) b
/-- `a ≤ b`. -/
private def le (a b : Expression.Expr) : Expression.Expr := .app default (.app default intLeOp a) b
/-- `a - b`. -/
private def sub (a b : Expression.Expr) : Expression.Expr :=
  .app default (.app default intSubOp a) b

/-- The store mapping `i` and `n` to the given values. -/
private def env (i n : Int) : IEnv Expression :=
  .ofStore (fun x => if x == ident "i" then some (int i)
      else if x == ident "n" then some (int n) else none) Core.Factory

/-- `while (i < n) decreases m invariant inv { i := i + 1 }`. -/
private def loopS (m : Option Expression.Expr) (inv : Expression.Expr) : Statement :=
  .loop (.det (lt (v "i") (v "n"))) m [("inv", inv)] [setS "i" (plus1 "i")] md

/-- Whether the loop VC `kind` of `loopS m inv` fails when the loop runs from `env i n`. -/
private def run (kind : LoopVCKind) (m : Option Expression.Expr) (inv : Expression.Expr)
    (i n : Int) : Bool :=
  loopVCRun noPi ⟨md, kind⟩ replayFuelGuess ⟨.stmts [loopS m inv] (env i n), []⟩

-- Entry invariant: `0 < i` fails at the first head (i = 0) …
#guard run (.entryInvariant 0) none (lt (int 0) (v "i")) 0 3
-- … and not when it holds there, even though it fails later (`i ≤ 1` fails at i = 2).
#guard !run (.entryInvariant 0) none (le (v "i") (int 1)) 0 3
-- Maintained invariant: `i ≤ 1` fails at the head after the second iteration …
#guard run (.maintainInvariant 0) none (le (v "i") (int 1)) 0 3
-- … but `0 < i`, false only at the first head, is never violated at a re-entry.
#guard !run (.maintainInvariant 0) none (lt (int 0) (v "i")) 0 3
-- A missing invariant index never fires.
#guard !run (.entryInvariant 1) none (lt (int 0) (v "i")) 0 3
-- Measure lower bound: `n - i - 5` is negative when an iteration starts with n = 3 …
#guard run .measureLowerBound (some (sub (sub (v "n") (v "i")) (int 5))) (le (int 0) (v "i")) 0 3
-- … but not when the loop does not iterate (n = 0).
#guard !run .measureLowerBound (some (sub (sub (v "n") (v "i")) (int 5))) (le (int 0) (v "i")) 0 0
-- Measure decrease: `n` does not decrease across an iteration …
#guard run .measureDecrease (some (v "n")) (le (int 0) (v "i")) 0 3
-- … while `n - i` does.
#guard !run .measureDecrease (some (sub (v "n") (v "i"))) (le (int 0) (v "i")) 0 3

/-- A slice starting inside the body of an iteration in progress: the next head is a
    re-entry, and the decrease compares with the measure in the body block's parent
    store (the store at the iteration's start, `n = 3`). -/
private def midIteration (m : Expression.Expr) : CexA Expression Command :=
  let lp := loopS (some m) (le (int 0) (v "i"))
  { cfg := .seq
      (.block .none ⟨(env 0 3).store, none⟩ (.stmts [setS "i" (plus1 "i")] (env 0 3))) [lp]
    oracle := [] }
#guard loopVCRun noPi ⟨md, .measureDecrease⟩ replayFuelGuess (midIteration (v "n"))
#guard !loopVCRun noPi ⟨md, .measureDecrease⟩ replayFuelGuess (midIteration (sub (v "n") (v "i")))
-- From the middle of an iteration, the next head is not an entry.
#guard !loopVCRun noPi ⟨md, .entryInvariant 0⟩ replayFuelGuess
  { (midIteration (v "n")) with
    cfg := .seq
      (.block .none ⟨(env 0 3).store, none⟩ (.stmts [setS "i" (plus1 "i")] (env 0 3)))
      [loopS none (lt (int 5) (v "i"))] }

end LoopVCTargetTest

/-! ## Along the pipeline and end to end -/

namespace Strata.LoopVCTargetTest

/-- Four loops: `decr` fails the measure decrease, `entry` the entry invariant,
    `maintain` the maintained invariant, `lowerBound` the measure lower bound. -/
def loopVCPgm :=
#strata
program Core;

procedure decr(n : int)
spec {
  requires (int.ge(n, 0));
}
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    decreases n
    invariant int.le(0, i)
  {
    i := int.add(i, 1);
  }
};
procedure entry(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    invariant int.gt(i, 0)
  {
    i := int.add(i, 1);
  }
};
procedure maintain(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, 1)
  {
    i := int.add(i, 1);
  }
};
procedure lowerBound(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    decreases int.sub(int.sub(n, i), 5)
  {
    i := int.add(i, 1);
  }
};
#end

/-- The test program translated to Core (the empty program if translation fails). -/
private def corePgm : Core.Program :=
  match strataProgramToCore loopVCPgm with
  | .ok p => p
  | .error _ => default

-- The target each inserted assertion names at the top of the `--vcgen symbolic` pipeline.
/--
info: insertLoopInvAssert_entry_invariant_loop_0_0 -> loopVC Core.LoopVCKind.entryInvariant 0
insertLoopInvAssert_measure_lb_loop_0 -> loopVC Core.LoopVCKind.measureLowerBound
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 -> loopVC
Core.LoopVCKind.maintainInvariant 0 insertLoopInvAssert_measure_decrease_loop_0 -> loopVC
Core.LoopVCKind.measureDecrease decr_requires_0 -> assert decr_requires_0
-/
#guard_msgs in
#eval Core.CexTestUtils.upstreamTargets corePgm
  ["insertLoopInvAssert_entry_invariant_loop_0_0",
    "insertLoopInvAssert_measure_lb_loop_0",
    "insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0",
    "insertLoopInvAssert_measure_decrease_loop_0", "decr_requires_0"]

/-- Each obligation with whether its lifted outcome is a lone claim at the top of the
    source procedure (`Fail`). -/
private def claims (opts : Core.VerifyOptions) : IO Unit := do
  let rs ← Core.verify loopVCPgm
    (options := Core.CexTestUtils.recordingReconstruction opts)
  for r in rs do
    match r.reconstruction with
    | .reconstructed o =>
      let claimed := if o.slices.isEmpty && o.claim.isSome then "claim" else "no claim"
      IO.println s!"{r.obligation.label}: {claimed}"
    | .pending _ => IO.println s!"{r.obligation.label}: pending"

/--
info:

Obligation insertLoopInvAssert_entry_invariant_loop_1_0: failed!

Result obtained during evaluation.
insertLoopInvAssert_entry_invariant_loop_0_0: no claim
insertLoopInvAssert_measure_lb_loop_0: no claim
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: no claim
insertLoopInvAssert_measure_decrease_loop_0: claim
insertLoopInvAssert_entry_invariant_loop_1_0: claim
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0: no claim
insertLoopInvAssert_entry_invariant_loop_2_0: no claim
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_2_0: claim
insertLoopInvAssert_measure_lb_loop_3: claim
insertLoopInvAssert_measure_decrease_loop_3: no claim
-/
#guard_msgs in
#eval claims { Core.VerifyOptions.quiet with vcgen := .wp }

/-- A source assertion labelled like the entry-invariant check `insertLoopInvariantAsserts`
    inserts, directly before the loop where that check goes. -/
def entryShapedLabelPgm :=
#strata
program Core;

procedure P(n : int)
{
  var i : int;
  i := 0;
  assert [insertLoopInvAssert_entry_invariant_7_x]: i == 0;
  while (int.lt(i, n))
    invariant int.le(i, 1)
  {
    i := int.add(i, 1);
  }
};
#end

-- The source assertion names itself at the top of the pipeline, not the loop's entry invariant:
-- its id is an obligation of `insertLoopInvariantAsserts`' input.
/-- info: insertLoopInvAssert_entry_invariant_7_x -> assert insertLoopInvAssert_entry_invariant_7_x -/
#guard_msgs in
#eval Core.CexTestUtils.upstreamTargets
  (match strataProgramToCore entryShapedLabelPgm with
    | .ok p => p
    | .error _ => default)
  ["insertLoopInvAssert_entry_invariant_7_x"]

/-- A source assertion labelled like an inserted entry-invariant check, directly before a loop
    whose invariant `0 < i` fails at entry when `n ≤ 0`. -/
def entryShapedBeforeFailingPgm :=
#strata
program Core;

procedure P(n : int)
{
  var i : int;
  i := n;
  assert [insertLoopInvAssert_entry_invariant_7_x]: i == n;
  while (int.lt(i, n))
    invariant int.gt(i, 0)
  {
    i := int.add(i, 1);
  }
};
#end

-- The inserted entry check names the loop's first invariant: the source assertion before it
-- is an obligation of the phase's input, so it is not counted among the inserted checks.
/-- info: insertLoopInvAssert_entry_invariant_loop_0_0 -> loopVC Core.LoopVCKind.entryInvariant 0 -/
#guard_msgs in
#eval Core.CexTestUtils.upstreamTargets
  (match strataProgramToCore entryShapedBeforeFailingPgm with
    | .ok p => p
    | .error _ => default)
  ["insertLoopInvAssert_entry_invariant_loop_0_0"]

/-- The verdict of each obligation of `entryShapedBeforeFailingPgm` under gating. -/
private def gatedVerdicts : IO Unit := do
  let rs ← Core.verify entryShapedBeforeFailingPgm
    (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })
  for r in rs do
    IO.println s!"{r.obligation.label}: {r.isFailure}"

-- Under gating, the solver's counterexample to the entry invariant is reported Fail.
/--
info: insertLoopInvAssert_entry_invariant_7_x: false
insertLoopInvAssert_entry_invariant_loop_0_0: true
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: false
-/
#guard_msgs in
#eval gatedVerdicts

end Strata.LoopVCTargetTest
