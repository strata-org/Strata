/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Which route confirmed the counterexample: the claim's fuel says

A confirmed source counterexample can be reached two ways, and the user-facing verdict is
`❌ fail` either way, so the verdict alone cannot tell them apart:

* a **top replay** — `replayCandidate` from the top of the phase's input unit, which records
  the fuel it was given, `replayFuelGuess`;
* a **chain merge** — `chainWalk` walking a slice forward until it reaches the start of the
  slice the claim sits on, so that the merged slice inherits that claim
  (`Core.chainWalk`, the `.hit` case whose stop is the claim's own slice).  That branch is the
  only one that *adds* the two fuels, recording `fuel + f`, and both are `replayFuelGuess`
  here, so the claim comes back at `replayFuelGuess + replayFuelGuess`.

**Why `replayFuelGuess + replayFuelGuess` identifies the merge unambiguously.**  Nothing else
in the lift produces it:

* `replayCandidate` returns the fuel it was passed, and every caller passes
  `replayFuelGuess`, so a top replay's claim carries exactly `replayFuelGuess`;
* every `ExactCert` built so far has `backFuel` the identity, so a phase that translates a
  claim rather than replaying it carries the fuel through unchanged;
* the phases of the VC-generation tail after its first claim nothing (`vcTailBuild` without
  replay), and its first replays with `replayCandidate`.

The test therefore asserts on the fuel and not only on the verdict: a change that reroutes a
confirmation through the top replay would still report `❌ fail` and would show up here as
`replayFuelGuess` where this test expects the merge.  It pins both routes, so it
distinguishes them rather than checking a single number, and it names the constants rather
than writing `10000` and `20000`, so it keeps testing the branch if either constant moves.

The merge fires on an eliminated **call** whose real run does not return the downstream
output: `callElim`'s slicing replay cuts at the call, and the walk closes the gap between the
slice before the call and the slice the claim sits on (`callBeforeLoop`, where `helper`
returns `n + 1 = 4` and the downstream run gives `y` another value the loop never reads). A
call whose real run returns the downstream output is run by the slicing replay itself, with
no cut, and is confirmed by the top replay (`callInLoop`), as is a loop-only program.
-/

meta section
open StrataDDM (Program)

namespace Strata.CounterexampleMergeFuelTest
open _root_.Core (CELMode VerifyOptions replayFuelGuess)

/-- An eliminated call before a loop whose assertion fails on a havocked value. -/
def callBeforeLoop : Program :=
#strata
program Core;
procedure helper(a : int, out r : int)
spec { requires [hp]: int.le(0, a); ensures [hq]: int.le(0, r); }
{
  r := int.add(a, 1);
};
procedure p(n : int)
spec { requires [nK]: n == 3; }
{
  var i : int;
  var x : int;
  var y : int;
  i := 0;
  x := 0;
  call helper(n, out y);
  while (int.lt(i, n))
    invariant int.le(0, i)
    invariant int.le(i, n)
  {
    havoc x;
    if (int.le(2, i)) { assert [bad]: x != 7; }
    i := int.add(i, 1);
  }
};
#end

/-- An eliminated call *inside* the loop, with the assertion on its output. -/
def callInLoop : Program :=
#strata
program Core;
procedure bump(a : int, out r : int)
spec { ensures [hq]: int.le(a, r); }
{
  r := int.add(a, 1);
};
procedure s(n : int)
spec { requires [nK]: n == 3; }
{
  var i : int;
  var x : int;
  i := 0;
  x := 0;
  while (int.lt(i, n))
    invariant int.le(0, i)
    invariant int.le(i, n)
  {
    call bump(i, out x);
    if (int.le(2, i)) { assert [bad]: x != 3; }
    i := int.add(i, 1);
  }
};
#end

/-- Two sequential loops and no call: the top replay confirms, with no merge. -/
def twoLoops : Program :=
#strata
program Core;
procedure r(n : int)
spec { requires [nK]: n == 3; }
{
  var i : int;
  var j : int;
  i := 0;
  j := 0;
  while (int.lt(i, n)) invariant int.le(0, i) invariant int.le(i, n) {
    i := int.add(i, 1);
  }
  while (int.lt(j, n)) invariant int.le(0, j) invariant int.le(j, n) {
    assert [bad]: j != 2;
    j := int.add(j, 1);
  }
};
#end

/-- The claim's fuel named by the route that produces it, so the expectation does not spell
    out the constants' values. -/
def fuelRoute (f : Nat) : String :=
  if f == replayFuelGuess then "replayFuelGuess (top replay)"
  else if f == replayFuelGuess + replayFuelGuess then
    "replayFuelGuess+replayFuelGuess (chain merge)"
  else s!"unexpected ({f})"

/-- The `bad` obligation's verdict and the route its claim came by. -/
def report (tag : String) (p : Program) : IO Unit := do
  let rs ← Core.verify p
    (options := { VerifyOptions.quiet with vcgen := .wp, solver := "z3", celMode := some .gating })
  for r in rs.toList do
    if r.obligation.label == "bad" then
      let route := match r.reconstruction with
        | .reconstructed o =>
          match o.claim with
          | some (_, f) => fuelRoute f
          | none => "no claim"
        | _ => "not reconstructed"
      IO.println s!"{tag}: {r.formatOutcome} via {route}"

/-- info: callBeforeLoop: ❌ fail via replayFuelGuess+replayFuelGuess (chain merge) -/
#guard_msgs in
#eval report "callBeforeLoop" callBeforeLoop

/-- info: callInLoop: ❌ fail via replayFuelGuess (top replay) -/
#guard_msgs in
#eval report "callInLoop" callInLoop

/-- info: twoLoops: ❌ fail via replayFuelGuess (top replay) -/
#guard_msgs in
#eval report "twoLoops" twoLoops

end Strata.CounterexampleMergeFuelTest

end
