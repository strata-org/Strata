/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples confirmed under `--vcgen symbolic`

Under `celMode := .gating` a counterexample is confirmed (`❌ fail`) only when
replaying it fails the assertion it was found for; otherwise the result is
`❓ unknown`. Each case here is a real failure. `--vcgen symbolic` confirms the
first as `--vcgen wp` does; the cases under "Choices beside the path to the failure" it leaves
`❓ unknown`, and `--vcgen wp` confirms them.
-/

meta section

namespace Strata.CounterexampleSymbolicModeTest

/-! ## Failure behind a nondeterministic choice

`chosen`'s local `c` is uninitialised, so `chosenBad` (`!c`) fails when `c` is
chosen `true`; the replay must make that choice to confirm the failure.
-/

/-- A failure reached only when the unconstrained local `c` is true. -/
private def nondetChoice :=
#strata
program Core;
procedure chosen()
{
  var c : bool;
  assert [chosenBad]: !c;
};
#end

/--
info:
Obligation: chosenBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify nondetChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: the same verdict under `--vcgen wp`.
/--
info:
Obligation: chosenBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify nondetChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## Choices beside the path to the failure

Each failure is reached through a nondeterministic choice, with another choice in a
branch the run does not take or in a loop body.
-/

/-- `b` is false, so the `then` branch and its `havoc x` are not run; `afterBranch` fails
    when the later `c` is chosen `true`. -/
private def untakenBranchChoice :=
#strata
program Core;
procedure untakenBranch(b : bool)
spec { requires [notB]: !b; }
{
  var x : int := 0;
  if (b) { havoc x; }
  var c : bool;
  assert [afterBranch]: !c;
};
#end

-- Symbolic mode does not lift this counterexample; `--vcgen wp` does.
/--
info:
Obligation: afterBranch
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify untakenBranchChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: `--vcgen wp` confirms the failure.
/--
info:
Obligation: afterBranch
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify untakenBranchChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-- `b` is false, so the run takes the `else` branch, whose choice `y` makes `inElse` fail
    when `true`; the `then` branch's choice `x` is not made. -/
private def elseBranchChoice :=
#strata
program Core;
procedure elseBranch(b : bool)
spec { requires [notB]: !b; }
{
  if (b) { var x : int; } else { var y : bool; assert [inElse]: !y; }
};
#end

-- Symbolic mode does not lift this counterexample; `--vcgen wp` does.
/--
info:
Obligation: inElse
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify elseBranchChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: `--vcgen wp` confirms the failure.
/--
info:
Obligation: inElse
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify elseBranchChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-- A loop body with an untaken `havoc x` before its choice `c`; `inLoop` fails when `c` is
    chosen `true`. -/
private def loopBodyChoice :=
#strata
program Core;
procedure loopBody(b : bool)
spec { requires [notB]: !b; }
{
  var i : int := 0;
  while (int.lt(i, 1))
    invariant int.le(0, i)
  {
    var x : int := 0;
    if (b) { havoc x; }
    var c : bool;
    assert [inLoop]: !c;
    i := int.add(i, 1);
  }
};
#end

-- Symbolic mode does not lift this counterexample; `--vcgen wp` does.
/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: inLoop
Property: assert
Result: ❓ unknown

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify loopBodyChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: `--vcgen wp` confirms the failure.
/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: inLoop
Property: assert
Result: ❌ fail

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify loopBodyChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-- Two `havoc`s of output parameters; `a2` fails when `y` is chosen `2`. The obligation
    names only `y`'s choice, so the replay chooses the default value of `x`'s type for it. -/
private def unboundChoice :=
#strata
program Core;
procedure R(out x : int, out y : int)
{
  havoc x;
  havoc y;
  assert [a2]: y != 2;
};
#end

/--
info:
Obligation: a2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/--
info:
Obligation: a2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## Procedures sharing a parameter name

Symbolic evaluation numbers the fresh names of a variable across the whole program: a lemma's
universal binder `x` takes `x@1`, then `P0`'s output `x` and its choice take `x@2` and
`x@3`, `P1`'s `x@4` and `x@5`. The replay of each procedure reads its own names. -/

/-- Each procedure's `havoc x` must be chosen equal to its input `i`, which is `5`, to fail
    its assertion. -/
private def sharedOutputName :=
#strata
program Core;
lemma [sq]: forall x : int :: int.ge(int.mul(x, x), 0);
procedure P0(i : int, out x : int)
spec { requires [r0]: i == 5; }
{
  havoc x;
  assert [a0]: x != i;
};
procedure P1(i : int, out x : int)
spec { requires [r1]: i == 5; }
{
  havoc x;
  assert [a1]: x != i;
};
procedure P2(i : int, out x : int)
spec { requires [r2]: i == 5; }
{
  havoc x;
  assert [a2]: x != i;
};
#end

/--
info:
Obligation: sq
Property: assert
Result: ✅ pass

Obligation: a0
Property: assert
Result: ❌ fail

Obligation: a1
Property: assert
Result: ❌ fail

Obligation: a2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify sharedOutputName
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/-! ## `old` of an in-out parameter

`P`'s assertion reads `old g`, the entry value of the in-out parameter `g`; the replay's entry
store binds `old g` to `g`'s entry value (`Core.symEvalWithOlds`), so both vcgens confirm the
failure. -/

/-- A failure reading `old g` of the in-out parameter `g`. -/
private def oldInout :=
#strata
program Core;
procedure P(inout g : int, out x : int)
{
  x := 0;
  g := int.add(g, 1);
  assert [a2]: g == int.add(old g, 0);
};
#end

/--
info:
Obligation: a2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify oldInout
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/--
info:
Obligation: a2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify oldInout
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## Gating under symbolic execution

Symbolic execution (`--vcgen symexec`, `VCGenMode.symexec`) has no proved counterexample back-link,
so `celMode := .gating` with it is refused with `Core.celModeGatingNoBackLinkMessage`; `.off` and
`.advisory` run. Symbolic execution and every phase after it lift nothing (`noLiftCexLink`), so `a2`
fails under each, and its SARIF counterexample status, when the run lifts (`.advisory`, deferred or
with SARIF output), is `unknown`: the lift's outcome is empty. -/

/-- error: ❌ --cel-mode gating cannot be used with --vcgen symexec, usp or uwp: gating reports a failure only for a counterexample lifted back to the source program, and symbolic execution and passive VC generation have no proved counterexample back-link, so every result would be reported unknown. Use --cel-mode advisory or off with these VC generators, or --cel-mode gating with --vcgen symbolic or wp. -/
#guard_msgs in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never, celMode := some .gating })

/-- Each result of `unboundChoice` under `--vcgen symexec` and `options`: its verdict and SARIF
    counterexample status, `unlifted` for a result the run does not lift (no reconstruction,
    and no deferred lift) and `none` for a lift that gives no counterexample. -/
private def symexecReport (options : Core.VerifyOptions) : IO Unit := do
  let rs ← Core.verify unboundChoice (options := { options with vcgen := .symexec .never })
  for r in rs do
    let lifted := !(r.reconstruction matches .pending _) || r.deferredLift.isSome
    IO.println s!"{r.obligation.label}: {r.formatOutcome}, SARIF \
      {if lifted then (r.sourceCounterexampleProperties.map Prod.fst).getD "none" else "unlifted"}"

/--
info: a2: ❌ fail, SARIF unlifted
a2: ❌ fail, SARIF unknown
a2: ❌ fail, SARIF unknown
-/
#guard_msgs in
#eval do
  symexecReport { Core.VerifyOptions.quiet with celMode := some .off }
  symexecReport { Core.VerifyOptions.quiet with celMode := some .advisory }
  symexecReport { Core.VerifyOptions.quiet with celMode := some .advisory, outputSarif := true }

/-! Passive VC generation (`--vcgen usp`, `--vcgen uwp`) has no proved back-link either: gating
with it is refused with the same message, and `.advisory` runs. -/

/-- error: ❌ --cel-mode gating cannot be used with --vcgen symexec, usp or uwp: gating reports a failure only for a counterexample lifted back to the source program, and symbolic execution and passive VC generation have no proved counterexample back-link, so every result would be reported unknown. Use --cel-mode advisory or off with these VC generators, or --cel-mode gating with --vcgen symbolic or wp. -/
#guard_msgs in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .usp, celMode := some .gating })

/-- error: ❌ --cel-mode gating cannot be used with --vcgen symexec, usp or uwp: gating reports a failure only for a counterexample lifted back to the source program, and symbolic execution and passive VC generation have no proved counterexample back-link, so every result would be reported unknown. Use --cel-mode advisory or off with these VC generators, or --cel-mode gating with --vcgen symbolic or wp. -/
#guard_msgs in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .uwp, celMode := some .gating })

#guard_msgs (drop info) in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .usp, celMode := some .advisory })

end Strata.CounterexampleSymbolicModeTest

end
