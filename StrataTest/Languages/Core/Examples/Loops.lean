/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.Transform.StructuredToUnstructured
import Lean.Parser.Types
import Strata.Languages.Core.DDMTransform.Grammar
import Strata.Languages.Core.DDMTransform.Translate
import Strata.Languages.Core.Options
import StrataDDM.AST
import Strata.DL.Imperative.BasicBlock
import Strata.Languages.Core.Statement
import Strata.Languages.Core.Expressions
import StrataDDM.Integration.Lean.HashCommands
import Strata.Languages.Core.StatementSemantics
import Strata.MetaVerifier

open StrataDDM (Program)
namespace Strata

def singleCFG (p : Program) (n : Nat) : Imperative.CFG String
    (Imperative.DetBlock String Core.Command Core.Expression) :=
  let corePgm : Core.Program := TransM.run Inhabited.default (translateProgram p) |>.fst
  let proc := match corePgm.decls[n]? with
              | .some (.proc p _) => p | _ => Inhabited.default
  match proc.body with
  | .structured ss _ => Imperative.stmtsToCFG ss
  | .cfg cfg _ => cfg
  | .abstract => Imperative.stmtsToCFG []

---------------------------------------------------------------------

def measureFailExamplePgm :=
#strata
program Core;

procedure countUp(n : int, out i : int)
spec {
  requires (int.ge(n, 0));
  ensures (i == n);
}
{
  i := 0;
  while (int.lt(i, n))
    decreases n // WRONG
    invariant int.le(0, i)
    invariant int.le(i, n)
  {
    i := int.add(i, 1);
  }
};
#end

/--
info: Entry: $__s2u_before_loop$_7

$__s2u_before_loop$_7:
  i := 0;
  condGoto true $__s2u_loop_entry$_1 $__s2u_loop_entry$_1
$__s2u_loop_entry$_1:
  assert [$__s2u_inv$_5]: int.le(0, i);
  assert [$__s2u_inv$_6]: int.le(i, n);
  var $__s2u_loop_measure$_2 : int;
  assume [assume_$__s2u_loop_measure$_2]: $__s2u_loop_measure$_2 == n;
  assert [measure_lb_$__s2u_loop_measure$_2]: !(int.lt($__s2u_loop_measure$_2, 0));
  condGoto int.lt(i, n) $__s2u_l$_4 $__s2u_end$_0
$__s2u_l$_4:
  i := int.add(i, 1);
  condGoto true $__s2u_measure_decrease$_3 $__s2u_measure_decrease$_3
$__s2u_measure_decrease$_3:
  assert [measure_decrease_$__s2u_loop_measure$_2]: int.lt(n, $__s2u_loop_measure$_2);
  condGoto true $__s2u_loop_entry$_1 $__s2u_loop_entry$_1
$__s2u_end$_0:
  finish
-/
#guard_msgs in
#eval (Std.format (singleCFG measureFailExamplePgm 0))

/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_lb_loop_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_decrease_loop_0
Property: assert
Result: ❓ unknown

Obligation: countUp_ensures_1
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify measureFailExamplePgm (options := .quiet)

---------------------------------------------------------------------

def gaussPgm :=
#strata
program Core;

procedure sum(n : int, out s : int)
spec {
  requires (int.ge(n, 0));
  ensures (s == int.safeDiv(int.mul(n, int.add(n, 1)), 2));
}
{
  var i : int;
  i := 0;
  s := 0;
  while (int.lt(i, n))
    decreases int.sub(n, i)
    invariant int.le(0, i)
    invariant int.le(i, n)
    invariant s == int.safeDiv(int.mul(i, int.add(i, 1)), 2)
  {
    i := int.add(i, 1);
    s := int.add(s, i);
  }
};
#end

/--
info: Entry: $__s2u_before_loop$_8

$__s2u_before_loop$_8:
  var i : int;
  i := 0;
  s := 0;
  condGoto true $__s2u_loop_entry$_1 $__s2u_loop_entry$_1
$__s2u_loop_entry$_1:
  assert [$__s2u_inv$_5]: int.le(0, i);
  assert [$__s2u_inv$_6]: int.le(i, n);
  assert [$__s2u_inv$_7]: s == int.safeDiv(int.mul(i, int.add(i, 1)), 2);
  var $__s2u_loop_measure$_2 : int;
  assume [assume_$__s2u_loop_measure$_2]: $__s2u_loop_measure$_2 == int.sub(n, i);
  assert [measure_lb_$__s2u_loop_measure$_2]: !(int.lt($__s2u_loop_measure$_2, 0));
  condGoto int.lt(i, n) $__s2u_l$_4 $__s2u_end$_0
$__s2u_l$_4:
  i := int.add(i, 1);
  s := int.add(s, i);
  condGoto true $__s2u_measure_decrease$_3 $__s2u_measure_decrease$_3
$__s2u_measure_decrease$_3:
  assert [measure_decrease_$__s2u_loop_measure$_2]: int.lt(int.sub(n, i), $__s2u_loop_measure$_2);
  condGoto true $__s2u_loop_entry$_1 $__s2u_loop_entry$_1
$__s2u_end$_0:
  finish
-/
#guard_msgs in
#eval (Std.format (singleCFG gaussPgm 0))

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: sum_post_sum_ensures_1_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass

Obligation: loop_invariant_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_2
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_lb_loop_0
Property: assert
Result: ✅ pass

Obligation: loop_invariant_end_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_2
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_decrease_loop_0
Property: assert
Result: ✅ pass

Obligation: sum_ensures_1
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify gaussPgm

theorem gaussPgm_correct : smtVCsCorrect gaussPgm := by
  gen_smt_vcs
  all_goals (try grind)

---------------------------------------------------------------------

def nestedPgm :=
#strata
program Core;

const top : int;
axiom [top100]: top == 100;

procedure nested(n : int, out s : int)
spec {
  requires [n_pos]: int.gt(n, 0);
  requires [n_lt_top]: int.lt(n, top);
} {
  var x: int;
  var y: int;
  x := 0;
  while (int.lt(x, n))
    decreases int.sub(n, x)
    invariant int.ge(x, 0)
    invariant int.le(x, n)
    invariant int.lt(n, top)
  {
    y := 0;
    while (int.lt(y, x))
      decreases int.sub(x, y)
      invariant int.ge(y, 0)
      invariant int.le(y, x)
    {
      y := int.add(y, 1);
    }
    x := int.add(x, 1);
  }
};
#end

/--
info: Entry: $__s2u_before_loop$_15

$__s2u_before_loop$_15:
  var x : int;
  var y : int;
  x := 0;
  condGoto true $__s2u_loop_entry$_1 $__s2u_loop_entry$_1
$__s2u_loop_entry$_1:
  assert [$__s2u_inv$_12]: int.ge(x, 0);
  assert [$__s2u_inv$_13]: int.le(x, n);
  assert [$__s2u_inv$_14]: int.lt(n, top);

-- Errors encountered during conversion:
Unsupported construct in handleZeroaryOps: unknown operation, rendering as generic call: top
Context: Global scope:
  freeVars: [n]
  var $__s2u_loop_measure$_2 : int;
  assume [assume_$__s2u_loop_measure$_2]: $__s2u_loop_measure$_2 == int.sub(n, x);
  assert [measure_lb_$__s2u_loop_measure$_2]: !(int.lt($__s2u_loop_measure$_2, 0));
  condGoto int.lt(x, n) $__s2u_before_loop$_11 $__s2u_end$_0
$__s2u_before_loop$_11:
  y := 0;
  condGoto true $__s2u_loop_entry$_5 $__s2u_loop_entry$_5
$__s2u_loop_entry$_5:
  assert [$__s2u_inv$_9]: int.ge(y, 0);
  assert [$__s2u_inv$_10]: int.le(y, x);
  var $__s2u_loop_measure$_6 : int;
  assume [assume_$__s2u_loop_measure$_6]: $__s2u_loop_measure$_6 == int.sub(x, y);
  assert [measure_lb_$__s2u_loop_measure$_6]: !(int.lt($__s2u_loop_measure$_6, 0));
  condGoto int.lt(y, x) $__s2u_l$_8 $__s2u_l$_4
$__s2u_l$_8:
  y := int.add(y, 1);
  condGoto true $__s2u_measure_decrease$_7 $__s2u_measure_decrease$_7
$__s2u_measure_decrease$_7:
  assert [measure_decrease_$__s2u_loop_measure$_6]: int.lt(int.sub(x, y), $__s2u_loop_measure$_6);
  condGoto true $__s2u_loop_entry$_5 $__s2u_loop_entry$_5
$__s2u_l$_4:
  x := int.add(x, 1);
  condGoto true $__s2u_measure_decrease$_3 $__s2u_measure_decrease$_3
$__s2u_measure_decrease$_3:
  assert [measure_decrease_$__s2u_loop_measure$_2]: int.lt(int.sub(n, x), $__s2u_loop_measure$_2);
  condGoto true $__s2u_loop_entry$_1 $__s2u_loop_entry$_1
$__s2u_end$_0:
  finish
-/
#guard_msgs in
#eval (Std.format (singleCFG nestedPgm 2))

/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_2
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_lb_loop_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_1_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_1_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_lb_loop_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_decrease_loop_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_2
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_decrease_loop_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify nestedPgm (options := .quiet)

theorem nestedPgm_correct : smtVCsCorrect nestedPgm := by
  gen_smt_vcs
  all_goals (try grind)

---------------------------------------------------------------------

-- A loop where the `decreases` clause uses integer division `i / d`.
-- Division maps to `Int.SafeDiv`, so a precondition check (d != 0) must be
-- discharged for the measure expression.  The procedure precondition `d > 0`
-- covers it.  The measure itself is non-negative (from `i >= 0`) and
-- decreases by 1 each iteration (integer division by d drops when i drops by d).
def precondElimInMeasurePgm :=
#strata
program Core;

procedure countdownByD(n : int, d : int, out i : int)
spec {
  requires (int.ge(n, 0));
  requires (int.gt(d, 0));
  ensures (int.ge(i, 0));
  ensures (int.lt(i, d));
}
{
  i := n;
  while (int.ge(i, d))
    decreases int.safeDiv(i, d)
    invariant int.ge(i, 0)
  {
    i := int.sub(i, d);
  }
};
#end

/--
info:
Obligation: loop_measure_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_lb_loop_0
Property: assert
Result: ✅ pass

Obligation: loop_measure_end_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_decrease_loop_0
Property: assert
Result: ✅ pass

Obligation: countdownByD_ensures_2
Property: assert
Result: ✅ pass

Obligation: countdownByD_ensures_3
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify precondElimInMeasurePgm (options := .quiet)

/--
This theorem requires a little bit of manual work to handle facts about
division, though most goals are solved by `grind`.
-/
theorem precondElimInMeasurePgm_correct : smtVCsCorrect precondElimInMeasurePgm := by
  gen_smt_vcs
  all_goals (try grind)
  -- insertLoopInvAssert_measure_lb_loop_0: the loop measure i / d is non-negative
  case insertLoopInvAssert_measure_lb_loop_0 =>
    intro _ _ _ d i _ dpos _ _ _ inonneg _
    have p := Int.ediv_nonneg (a := i) (b := d)
    grind
  -- insertLoopInvAssert_measure_decrease_loop_0: the loop measure i / d strictly decreases
  case insertLoopInvAssert_measure_decrease_loop_0 =>
    intro _ _ _ d i _ dpos _ _ _ _
    have p := Int.add_mul_ediv_left (a := i) (b := d) (c := -1)
    grind

-- Now, we show the precondition (d > 0) is necessary for the measure-related
-- checks.
def precondElimInMeasureBadPgm :=
#strata
program Core;
procedure countdownByDBad(n : int, d : int, out i : int)
spec {
  requires (int.ge(n, 0));
  // requires (d > 0); NEED THIS
  ensures (int.ge(i, 0));
  ensures (int.lt(i, d));
}
{
  i := n;
  while (int.ge(i, d))
    decreases int.safeDiv(i, d)
    invariant int.ge(i, 0)
  {
    i := int.sub(i, d);
  }
};
#end


/--
info:
Obligation: loop_measure_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail

Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_lb_loop_0
Property: assert
Result: ❓ unknown

Obligation: loop_measure_end_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❓ unknown

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_decrease_loop_0
Property: assert
Result: ❓ unknown

Obligation: countdownByDBad_ensures_1
Property: assert
Result: ✅ pass

Obligation: countdownByDBad_ensures_2
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify precondElimInMeasureBadPgm (options := .quiet)

---------------------------------------------------------------------

-- This example shows why `loop_measure_end` is necessary even when
-- `loop_measure` passes.  The precondition `d > 0` guarantees `k > 0`
-- at loop entry, so `loop_measure_calls_Int.SafeDiv_0` passes.  But
-- the body decrements `k`, which can reach 0 on the second iteration,
-- causing `loop_measure_end_calls_Int.SafeDiv_0` (and `insertLoopInvAssert_measure_lb_loop_0`,
-- `insertLoopInvAssert_measure_decrease_loop_0`) to fail.
def precondElimMeasureBodyMutatesPgm :=
#strata
program Core;

procedure countdownMutateD(n : int, d : int, out i : int)
spec {
  requires (int.ge(n, 0));
  requires (int.gt(d, 0));
  ensures (int.ge(i, 0));
}
{
  var k : int;
  i := n;
  k := d;
  while (int.ge(i, 1))
    decreases int.safeDiv(i, k)
    invariant int.ge(i, 0)
  {
    k := int.sub(k, 1);   // mutates the divisor; may reach 0 after first iteration
    i := int.sub(i, 1);
  }
};
#end

/--
info:
Obligation: loop_measure_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_lb_loop_0
Property: assert
Result: ❓ unknown

Obligation: loop_measure_end_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❓ unknown

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_decrease_loop_0
Property: assert
Result: ❓ unknown

Obligation: countdownMutateD_ensures_2
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify precondElimMeasureBodyMutatesPgm (options := .quiet)

---------------------------------------------------------------------

-- This example shows why `loop_invariant_end` is necessary even when
-- `loop_invariant` passes.  At loop entry `i == 0 < n`, so the division in
-- the invariant is defined.  After the last iteration `i == n`, so the
-- invariant divides by zero, which `loop_invariant_end_calls_Int.SafeDiv_0`
-- reports.
def precondElimInvariantAfterBodyPgm :=
#strata
program Core;

procedure invDivAfterBody(n : int)
spec {
  requires (int.gt(n, 0));
}
{
  var i : int := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
    invariant int.safeDiv(1, int.sub(n, i)) == int.safeDiv(1, int.sub(n, i))
  {
    i := int.add(i, 1);
  }
};
#end

/--
info:
Obligation: loop_invariant_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass

Obligation: loop_invariant_calls_Int.SafeDiv_1
Property: division by zero check
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: loop_invariant_end_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❓ unknown

Obligation: loop_invariant_end_calls_Int.SafeDiv_1
Property: division by zero check
Result: ❓ unknown

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_1
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify precondElimInvariantAfterBodyPgm (options := .quiet)

/--
info:
Obligation: loop_invariant_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass

Obligation: loop_invariant_calls_Int.SafeDiv_1
Property: division by zero check
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_entry_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: loop_invariant_end_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❓ unknown

Obligation: loop_invariant_end_calls_Int.SafeDiv_1
Property: division by zero check
Result: ❓ unknown

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_1
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify precondElimInvariantAfterBodyPgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .always })

end Strata
