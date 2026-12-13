/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.Monadic.LeanVCGen.Obligations
meta import Strata.Transform.InsertLoopInvariantAsserts
meta import Strata.Transform.CoreTypeCheck
import StrataDDM.Integration.Lean.HashCommands
import Strata.DL.Imperative.Stmt
import Strata.Languages.Core.Statement

meta section

/-! # The insertion of loop checks numbers its loops apart from the program's labels

The procedure `P` below holds what an earlier run of `insertLoopInvariantAsserts` leaves: a
measure snapshot `$__loop_measure_loop_0` and an assertion labeled
`insertLoopInvAssert_measure_lb_loop_0`. The run numbers its loops avoiding the numbers of the
program's measure snapshots (`InsertLoopInvAsserts.takenLoopNums`) and of its labels of checks
(`InsertLoopInvAsserts.labelLoopNums`), so the measured loop is `loop_1` and no assertion label
occurs twice. The loop numbers the Lean verification modes report (`smtNames`) are the same. In
`twice`, which also holds the variable `$__loop_measure_loop_1` and the label
`insertLoopInvAssert_measure_lb_loop_1`, the loop is `loop_2`. In `invOnly`, a loop with an
invariant and no measure, which leaves no snapshot, avoids the number of the program's label
`insertLoopInvAssert_entry_invariant_loop_0_0`. -/

open Core Strata

private def pgm :=
#strata
program Core;

procedure P(inout r : int) {
  var $__loop_measure_loop_0 : int := 7;
  assert [insertLoopInvAssert_measure_lb_loop_0]: true;
  while (int.gt(r, 0)) decreases r {
    r := int.sub(r, 1);
  }
};
#end

private def twice :=
#strata
program Core;

procedure P(inout r : int) {
  var $__loop_measure_loop_0 : int := 7;
  var $__loop_measure_loop_1 : int := 7;
  assert [insertLoopInvAssert_measure_lb_loop_0]: true;
  assert [insertLoopInvAssert_measure_lb_loop_1]: true;
  while (int.gt(r, 0)) decreases r {
    r := int.sub(r, 1);
  }
};
#end

private def invOnly :=
#strata
program Core;

procedure P(inout r : int) {
  assert [insertLoopInvAssert_entry_invariant_loop_0_0]: true;
  while (int.gt(r, 0)) invariant int.ge(r, 0) {
    r := int.sub(r, 1);
  }
};
#end

/-- The program `pgm` translates to. -/
private def translate (pgm : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram pgm)).fst

/-- The assertion labels of the structured body of the procedure `P` of `q`. -/
private def assertLabelsOfP (q : Core.Program) : List String :=
  let rec go : List Statement → List String
    | [] => []
    | .cmd (.cmd (.assert l _ _)) :: r => l :: go r
    | .block _ ss _ :: r => go ss ++ go r
    | .loop _ _ _ ss _ :: r => go ss ++ go r
    | .ite _ t e _ :: r => go t ++ go e ++ go r
    | _ :: r => go r
  match q.findProcByString? "P" with
  | some proc => match proc.body with
    | .structured ss _ => go ss
    | _ => []
  | none => []

/-- The assertion labels of the procedure `P` after type checking and the insertion of loop
    checks. -/
private def labels (pgm : StrataDDM.Program) : IO (List String) := do
  let s₀ := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match ← (Core.runTransforms (translate pgm)
      [Core.typeCheckPipelinePhase .quiet, Core.insertLoopInvariantAssertsPipelinePhase]
      s₀).toBaseIO with
  | .error e => return [s!"error: {e.message}"]
  | .ok (q, _) => return assertLabelsOfP q

/-- The loop numbers the Lean verification modes report for the loops of `pgm` (`smtNames`). -/
private def loopNums (pgm : StrataDDM.Program) : List (Option String) :=
  match Core.Monadic.LeanVCGen.smtNames (translate pgm) with
  | .ok n => n.loopNums
  | .error _ => []

/--
info: [insertLoopInvAssert_measure_lb_loop_0, insertLoopInvAssert_measure_lb_loop_1,
  insertLoopInvAssert_measure_decrease_loop_1]
[(some loop_1)]
[insertLoopInvAssert_measure_lb_loop_0, insertLoopInvAssert_measure_lb_loop_1,
  insertLoopInvAssert_measure_lb_loop_2, insertLoopInvAssert_measure_decrease_loop_2]
[(some loop_2)]
[insertLoopInvAssert_entry_invariant_loop_0_0, insertLoopInvAssert_entry_invariant_loop_1_0,
  insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0]
[(some loop_1)]
-/
#guard_msgs (whitespace := lax) in
#eval do
  for p in ([pgm, twice, invOnly] : List StrataDDM.Program) do
    IO.println (← labels p)
    IO.println (loopNums p)

/-! In `cfgInvLabel` the label `insertLoopInvAssert_entry_invariant_loop_0_0` is in the CFG body of
`Q`, and the loop with an invariant is in the structured body of `P`. The insertion of loop checks
numbers the loop `loop_1`, avoiding the number of the label in `Q`, and the loop number the Lean
verification modes report (`smtNames`) is the same. -/

private def cfgInvLabel :=
#strata
program Core;

procedure Q(out y : int) cfg entry {
  entry: {
    assert [insertLoopInvAssert_entry_invariant_loop_0_0]: true;
    y := 1;
    return;
  }
};

procedure P(inout r : int) {
  while (int.gt(r, 0)) invariant int.ge(r, 0) {
    r := int.sub(r, 1);
  }
};
#end

/--
info: [insertLoopInvAssert_entry_invariant_loop_1_0,
  insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0]
[(some loop_1)]
-/
#guard_msgs (whitespace := lax) in
#eval do
  IO.println (← labels cfgInvLabel)
  IO.println (loopNums cfgInvLabel)
