/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples lifted through the WP and SSA phases

Under `--vcgen wp` and `celMode := .gating` a counterexample is confirmed (`❌ fail`) only when
replaying it in the source program fails the assertion it was found for.  It is lifted through
the dead-definition phase (its input has the removed `init`s back), the SSA phase (the guarded
program's entry store through the entry renaming, its oracle through the SSA phase's record of
values) and the WP phase (the loop-free oracle along the path the guards' values select).  Each
procedure below fails one assertion, through a construct the phases translate specially:

* `inThen`, `inElse`: a laid-out `ite` (an obligation follows it) failing inside the `then` or
  the `else` arm, a havoc in each arm;
* `elseOrder`: the guarded program runs the `then` arm's havoc before the `else` arm's, so the
  loop-free run in the `else` arm draws the value of the `else` arm's havoc only through the
  WP phase's skeleton;
* `writeThrough`: a one-arm assignment the guarded program writes through, read after the `ite`;
* `restore`: the `else` arm reads the entry value of a variable the `then` arm assigns (a save
  and restore in the guarded program); the `then` arm's write is unread, so dead-definition
  elimination erases it, and its right-hand side reads a parameter the model need not bind;
* `carry`: an arm that always exits its block writes the variable read after the block (a
  carried merge at the block's end);
* `literalGuard`: a guard that is the literal `true` after simplification, so the SSA phase
  folds it to a literal;
* `realBranch`: an `ite` after which no obligation follows (a real branch), failing in each arm;
* `exitInElse`: an `exit` in the `else` arm of a laid-out `ite` in a block, which rewrites the
  guard, before a havoc the failing assertion reads;
* `inoutParam`: an in-out parameter read through `old`, beside a parameter no obligation reads.
-/

meta section

namespace Strata.WPLiftTest

/-- One procedure per construct; each fails the assertion its label names `…Fails`. -/
private def wpLiftPgm :=
#strata
program Core;
procedure inThen(c : bool)
{
  var x : int := 0;
  var y : int := 0;
  if (c) { havoc x; assert [thenFails]: int.gt(x, 0); } else { havoc y; }
  assert [afterThen]: int.ge(int.mul(x, x), 0);
};
procedure inElse(c : bool)
{
  var x : int := 0;
  var y : int := 0;
  if (c) { havoc x; } else { havoc y; assert [elseFails]: int.gt(y, 0); }
  assert [afterElse]: int.ge(int.mul(y, y), 0);
};
procedure elseOrder(c : bool)
{
  var x : int := 0;
  var y : int := 0;
  if (c) { havoc x; } else { havoc y; assert [elseOrderFails]: !(y == 7); }
  assert [afterElseOrder]: int.ge(int.mul(y, y), 0);
};
procedure writeThrough(c : bool)
{
  var x : int := 1;
  var y : int;
  if (c) { x := y; } else { }
  assert [writeThroughFails]: int.gt(x, 0);
};
procedure restore(c : bool, a : int)
{
  var x : int;
  var y : int := 1;
  if (c) { x := int.add(x, a); } else { y := int.add(x, 1); }
  assert [restoreFails]: int.gt(y, 0);
};
procedure carry(c : bool)
{
  var x : int;
  L: {
    if (c) { x := 1; exit L; } else { }
    x := 2;
  }
  assert [carryFails]: x == 2;
};
procedure literalGuard()
{
  var b : bool := true;
  var z : int := 0;
  if (b) { havoc z; } else { }
  assert [literalGuardFails]: int.gt(z, 0);
};
procedure realBranch(c : bool)
{
  var x : int;
  var y : int;
  if (c) { assert [realThenFails]: int.gt(x, 0); } else { assert [realElseFails]: int.gt(y, 0); }
};
procedure exitInElse(c : bool)
{
  var z : int := 0;
  L: {
    if (c) { } else { exit L; }
    havoc z;
    assert [exitInElseFails]: int.gt(z, 0);
  }
  assert [afterL]: int.ge(int.mul(z, z), 0);
};
procedure inoutParam(inout g : int, unread : int)
{
  g := int.add(g, 1);
  assert [inoutFails]: int.gt(old g, 0);
};
#end

/--
info:
Obligation: thenFails
Property: assert
Result: ❌ fail

Obligation: afterThen
Property: assert
Result: ✅ pass

Obligation: elseFails
Property: assert
Result: ❌ fail

Obligation: afterElse
Property: assert
Result: ✅ pass

Obligation: elseOrderFails
Property: assert
Result: ❌ fail

Obligation: afterElseOrder
Property: assert
Result: ✅ pass

Obligation: writeThroughFails
Property: assert
Result: ❌ fail

Obligation: restoreFails
Property: assert
Result: ❌ fail

Obligation: carryFails
Property: assert
Result: ❌ fail

Obligation: literalGuardFails
Property: assert
Result: ❌ fail

Obligation: realThenFails
Property: assert
Result: ❌ fail

Obligation: realElseFails
Property: assert
Result: ❌ fail

Obligation: exitInElseFails
Property: assert
Result: ❌ fail

Obligation: afterL
Property: assert
Result: ✅ pass

Obligation: inoutFails
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify wpLiftPgm
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-- For each failing obligation of `wpLiftPgm` under `--vcgen wp`, whether the seeds of the WP and
    SSA phases apply: the lift's per-phase record (`VCResult.liftPhaseLogLines`) has a line for
    each of the two phases, and neither records that the phase's recomputed unit differs from
    its output unit (`seed: recomputed unit differs`); otherwise those lines. -/
private def seeds : IO Unit := do
  let options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating }
  let rs ← Core.verify wpLiftPgm (options := options)
  let names := ((_root_.Core.corePipelinePhases options).map (·.phase.name)).reverse
  for r in rs.toList do
    if r.formatOutcome.startsWith "❌" then
      let lines := (r.liftPhaseLogLines names).filter fun l =>
        l.startsWith "wp:" || l.startsWith "ssa:"
      let noted := lines.any fun l => (l.splitOn "seed:").length > 1
      IO.println s!"{r.obligation.label}: \
        {if lines.length == 2 && !noted then "seeds apply" else toString lines}"

/--
info: thenFails: seeds apply
elseFails: seeds apply
elseOrderFails: seeds apply
writeThroughFails: seeds apply
restoreFails: seeds apply
carryFails: seeds apply
literalGuardFails: seeds apply
realThenFails: seeds apply
realElseFails: seeds apply
exitInElseFails: seeds apply
inoutFails: seeds apply
-/
#guard_msgs in
#eval seeds

end Strata.WPLiftTest

end
