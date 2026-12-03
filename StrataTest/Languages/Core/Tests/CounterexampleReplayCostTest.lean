/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Cost of replaying a counterexample through a loop

Confirming a counterexample replays the program on it, so for a loop the extra
work should grow linearly in the iterations. The test verifies the same loop at
9, 50, 100 and 300 iterations under `celMode := .off` and `.gating` and bounds
the lift, the difference in `IO.getNumHeartbeats` (deterministic: the verifier
runs on this thread), by `liftBound`, which is affine in the iteration count.

The bound is affine, not constant, so that it holds at every iteration count a
linear lift reaches and fails at every count a superlinear one reaches: a lift
quadratic in the iterations costs 5M heartbeats at 50 iterations, 21M at 100 and
187M at 300, against the 0.25M, 0.44M and 1.2M a linear lift costs, so the
bound's slope separates the two from 50 iterations on.
-/

meta section
open StrataDDM (Program)

namespace Strata.CounterexampleReplayCostTest
open _root_.Core (CELMode VerifyOptions)

/-- A loop whose assertion `bad` fails on the last of nine iterations. -/
def lastIterationFails9 : Program :=
#strata
program Core;
procedure loop(n : int)
spec { requires [nK]: n == 9; }
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    invariant int.le(0, i)
    invariant int.le(i, n)
  {
    assert [bad]: i != 8;
    i := int.add(i, 1);
  }
};
#end

/-- A loop whose assertion `bad` fails on the last of 50 iterations. -/
def lastIterationFails50 : Program :=
#strata
program Core;
procedure loop(n : int)
spec { requires [nK]: n == 50; }
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    invariant int.le(0, i)
    invariant int.le(i, n)
  {
    assert [bad]: i != 49;
    i := int.add(i, 1);
  }
};
#end

/-- A loop whose assertion `bad` fails on the last of 100 iterations. -/
def lastIterationFails100 : Program :=
#strata
program Core;
procedure loop(n : int)
spec { requires [nK]: n == 100; }
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    invariant int.le(0, i)
    invariant int.le(i, n)
  {
    assert [bad]: i != 99;
    i := int.add(i, 1);
  }
};
#end

/-- A loop whose assertion `bad` fails on the last of 300 iterations. -/
def lastIterationFails300 : Program :=
#strata
program Core;
procedure loop(n : int)
spec { requires [nK]: n == 300; }
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    invariant int.le(0, i)
    invariant int.le(i, n)
  {
    assert [bad]: i != 299;
    i := int.add(i, 1);
  }
};
#end

/-- Verify `p` (`wp`, z3) under `cel`; return the results and their heartbeat cost. -/
def costOf (p : Program) (cel : CELMode) : IO (_root_.Core.VCResults × Nat) := do
  let h0 ← IO.getNumHeartbeats
  let rs ← Core.verify p
    (options := { VerifyOptions.quiet with vcgen := .wp, solver := "z3", celMode := cel })
  let h1 ← IO.getNumHeartbeats
  return (rs, h1 - h0)

/-- Bound on the lift of a loop of `n` iterations in heartbeats; see the module doc. -/
def liftBound (n : Nat) : Nat := 200000 + 8000 * n

/-- `bad`'s gating outcome, and whether the lift (gating minus off) of the loop `p` of `n`
    iterations is within `liftBound n`. -/
def check (n : Nat) (p : Program) : IO Unit := do
  let (_, hOff) ← costOf p .off
  let (rs, hGating) ← costOf p .gating
  let within := decide (hGating - hOff ≤ liftBound n)
  for r in rs.toList do
    if r.obligation.label == "bad" then
      IO.println s!"bad at {n}: {r.formatOutcome}, lift within bound: {within}"

/-- info: bad at 9: ❌ fail, lift within bound: true -/
#guard_msgs in
#eval check 9 lastIterationFails9

/-- info: bad at 50: ❌ fail, lift within bound: true -/
#guard_msgs in
#eval check 50 lastIterationFails50

/-- info: bad at 100: ❌ fail, lift within bound: true -/
#guard_msgs in
#eval check 100 lastIterationFails100

/-- info: bad at 300: ❌ fail, lift within bound: true -/
#guard_msgs in
#eval check 300 lastIterationFails300

end Strata.CounterexampleReplayCostTest

end
