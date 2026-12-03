/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples confirmed only by the same assertion

Under `celMode := .gating` a counterexample is confirmed (`❌ fail`) only when
replaying it fails the assertion it was found for; otherwise the result is
`❓ unknown`. Here several checks have one label, and some one expression, so one
check's failure must neither confirm nor hide the result of another.
-/

meta section

namespace Strata.CounterexampleAssertionIdentityTest

/-! ## Repeated assertion in one procedure

Two checks have one label and expression: a repeated `assert`, or the
precondition check of two calls to `g`. The first fails at `x = 0`. The second
is guarded by `if (i != 10)` after a loop that leaves `i = 10`, so it cannot
fail; the weak invariant `0 <= i` only makes its obligation spuriously
satisfiable, and the first check's failure must not confirm it. The second call's check
passes outright: the first call assumes `gpre` after checking it.
-/

/-- `assert [L]: x != 0` twice; the second is unreachable with `x = 0`. -/
private def sequentialSpurious :=
#strata
program Core;
procedure p(x : int)
{
  assert [L]: x != 0;
  var i : int := 0;
  while (int.lt(i, 10))
    invariant int.le(0, i)
  {
    i := int.add(i, 1);
  }
  if (i != 10) { assert [L]: x != 0; }
};
#end

/-- Two calls `g(x)`; the second is unreachable with `x = 0`. -/
private def callSpurious :=
#strata
program Core;
procedure g(y : int)
spec { requires [gpre]: int.gt(y, 0); }
{ };
procedure f(x : int)
{
  call g(x);
  var i : int := 0;
  while (int.lt(i, 10))
    invariant int.le(0, i)
  {
    i := int.add(i, 1);
  }
  if (i != 10) { call g(x); }
};
#end

/--
info:
Obligation: L
Property: assert
Result: ❌ fail

Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: L
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify sequentialSpurious
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/--
info:
Obligation: $__callElimAssert_gpre_1
Property: assert
Result: ❌ fail

Obligation: insertLoopInvAssert_entry_invariant_loop_4_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_4_0
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_gpre_3
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify callSpurious
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/--
info:
Obligation: $__callElimAssert_gpre_1
Property: assert
Result: ❌ fail

Obligation: insertLoopInvAssert_entry_invariant_loop_4_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_4_0
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_gpre_3
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify callSpurious
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## Assertion reused across procedures

`p1` and `p2` both have `assert [L]: false`. `p1`'s fails; `p2`'s is unreachable
as above, so `p1`'s failure must not confirm it.
-/

/-- `assert [L]: false` in `p1` (always fails) and in `p2` (unreachable). -/
private def spuriousCross :=
#strata
program Core;
procedure p1()
{
  assert [L]: false;
};
procedure p2()
{
  var i : int := 0;
  while (int.lt(i, 10))
    invariant int.le(0, i)
  {
    i := int.add(i, 1);
  }
  if (i != 10) { assert [L]: false; }
};
#end

/--
info:

Obligation L: failed!

Result obtained during evaluation.
---
info:
Obligation: L
Property: assert
Result: ❌ fail

Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: L
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify spuriousCross
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: the same verdicts under `--vcgen wp`.
/--
info:

Obligation L: failed!

Result obtained during evaluation.
---
info:
Obligation: L
Property: assert
Result: ❌ fail

Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: L
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify spuriousCross
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## Real failure under a reused label

`p1` and `p2` both have `assert [L]: x != 7`. `p1`'s cannot fail (its
precondition rules out `x = 7`); `p2`'s fails at `x = 7` and must be confirmed
in `--vcgen symbolic` as in `wp`.
-/

/-- `assert [L]: x != 7` in `p1` (ruled out by `requires`) and in `p2`. -/
private def reusedLabel :=
#strata
program Core;
procedure p1(x : int)
spec { requires [pre]: x != 7; }
{
  assert [L]: x != 7;
};
procedure p2(x : int)
{
  assert [L]: x != 7;
};
#end

/--
info:
Obligation: L
Property: assert
Result: ✅ pass

Obligation: L
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify reusedLabel
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: the same verdicts under `--vcgen wp`.
/--
info:
Obligation: L
Property: assert
Result: ✅ pass

Obligation: L
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify reusedLabel
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## A source label of the shape `precondElim` gives its checks

`precondElim` labels each check it inserts `<prefix>_calls_<function>_<index>`. A source
assertion with such a label is still the source assertion: its counterexample is not
confirmed by a run that fails the same expression at another point. Here the assertion at
the end of the loop body cannot fail (`i` is at least `1` there), while `i != 0` is false
when the loop is first reached; without an invariant its obligation is spuriously
satisfiable.
-/

/-- An assertion that holds, labelled like a check `precondElim` inserts. -/
private def precondShapedLabel :=
#strata
program Core;
procedure P()
{
  var i : int := 0;
  while (int.lt(i, 3))
  {
    i := int.add(i, 1);
    assert [foo_calls_bar_0]: i != 0;
  }
};
#end

/--
info:
Obligation: foo_calls_bar_0
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify precondShapedLabel
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/--
info:
Obligation: foo_calls_bar_0
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify precondShapedLabel
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## A source label of the shape `insertLoopInvariantAsserts` gives its checks

`insertLoopInvariantAsserts` labels the assertion of a loop's maintained invariant
`insertLoopInvAssert_arbitrary_iter_maintain_invariant_<n>_<suffix>`. A source assertion with
such a label in the loop's body is still the source assertion, not the maintained-invariant
check: its counterexample is confirmed only by a run that fails it. Here the assertion cannot
fail (`i` is at least `1` there), while the invariant `i <= 1` is not maintained (from `i = 1`,
reached with `n = 2`), which is confirmed; the invariant does not bound `i` from below, so the
assertion's obligation is spuriously satisfiable.
-/

/-- An assertion that holds, labelled like a maintained-invariant check
    `insertLoopInvariantAsserts` inserts. -/
private def loopInvShapedLabel :=
#strata
program Core;
procedure P(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, 1)
  {
    i := int.add(i, 1);
    assert [insertLoopInvAssert_arbitrary_iter_maintain_invariant_7_x]: i != 0;
  }
};
#end

/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_7_x
Property: assert
Result: ❓ unknown

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify loopInvShapedLabel
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_7_x
Property: assert
Result: ❓ unknown

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify loopInvShapedLabel
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## A source label of the shape call elimination gives its checks

Call elimination labels the assertion it generates for a callee's precondition
`$__callElimAssert_<label>_<n>`. A source assertion with such a label is still the source
assertion, not the call's precondition check: it is not confirmed by the call's precondition
failure. Here the call's precondition check fails (`x` is unconstrained), while the source
assertion holds (the loop leaves `i = 1`); without an invariant its obligation is spuriously
satisfiable, and with `invariant int.le(i, 1)` it is proved.
-/

/-- A holding assertion labelled like the precondition check call elimination generates for the
    call that follows it. -/
private def callElimShapedLabel :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { requires [pre]: int.gt(a, 0); }
{ r := a; };
procedure P(x : int) {
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  assert [$__callElimAssert_pre_2]: i == 1;
  var r : int := 0;
  call F(x, out r);
};
#end

/-- `callElimShapedLabel` with the loop invariant that proves the source assertion. -/
private def callElimShapedLabelInv :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { requires [pre]: int.gt(a, 0); }
{ r := a; };
procedure P(x : int) {
  var i : int := 0;
  while (int.lt(i, 1)) invariant int.le(i, 1) { i := int.add(i, 1); }
  assert [$__callElimAssert_pre_2]: i == 1;
  var r : int := 0;
  call F(x, out r);
};
#end

/--
info:
Obligation: $__callElimAssert_pre_2
Property: assert
Result: ❓ unknown

Obligation: $__callElimAssert_pre_2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify callElimShapedLabel
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/--
info:
Obligation: $__callElimAssert_pre_2
Property: assert
Result: ❓ unknown

Obligation: $__callElimAssert_pre_2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify callElimShapedLabel
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_4_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_4_0
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_pre_2
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_pre_2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify callElimShapedLabelInv
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_4_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_4_0
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_pre_2
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_pre_2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify callElimShapedLabelInv
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## A maintained-invariant-shaped source label beside the inserted checks

A source assertion in a loop's body labelled like a maintained-invariant check is not counted
among the checks `insertLoopInvariantAsserts` inserted, so each inserted check names its own
invariant's maintenance. Here `x` stays `0`: the maintenance of `int.ge(x, 0)` fails only from
an unreachable state (`i < 0`), while the maintenance of `int.lt(x, 0) || int.lt(i, 1)` fails on
the first iteration (`i = 0`, `x = 0`), the verdicts of the program with the source assertion
relabelled `u`.
-/

/-- Two invariants, and a source assertion labelled like a maintained-invariant check. -/
private def loopInvShapedLabelBeside :=
#strata
program Core;
procedure P() {
  var x : int := 0;
  var i : int := 0;
  while (int.lt(i, 2))
    invariant int.ge(x, 0)
    invariant int.lt(x, 0) || int.lt(i, 1)
  {
    assert [insertLoopInvAssert_arbitrary_iter_maintain_invariant_u]: int.lt(i, 2);
    if (int.lt(i, 0)) { x := int.neg(1); }
    i := int.add(i, 1);
  }
};
#end

/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_u
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ❓ unknown

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_1
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify loopInvShapedLabelBeside
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_u
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ❓ unknown

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_1
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify loopInvShapedLabelBeside
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## A procedure check that shares a false lemma's label

The lemma `L` is false; `P`'s assertion `L` holds in every run (`i` is 3 after the loop), and the
loop without an invariant makes its obligation spuriously satisfiable. The mapping of a lemma's
counterexample (`symbolicEvalLemmaCheck?`, `wpLemmaCheck?`) must leave `P`'s `L` alone, so the
false lemma does not confirm it.
-/

/-- A false lemma `L` and an assertion `L` that holds. -/
private def lemmaLabel :=
#strata
program Core;
lemma [L]: int.gt(1, 2);
procedure P() { var i : int := 0; while (int.lt(i, 3)) { i := int.add(i, 1); } assert [L]: i == 3; };
#end

/--
info:

Obligation L: failed!

Result obtained during evaluation.
---
info:
Obligation: L
Property: assert
Result: ❌ fail

Obligation: L
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify lemmaLabel
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- The same under `--vcgen wp`.
/--
info:

Obligation L: failed!

Result obtained during evaluation.
---
info:
Obligation: L
Property: assert
Result: ❌ fail

Obligation: L
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify lemmaLabel
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

end Strata.CounterexampleAssertionIdentityTest

end
