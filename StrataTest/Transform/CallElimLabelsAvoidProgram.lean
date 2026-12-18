/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Transform.CallElimPhase
meta import Strata.Transform.CoreTypeCheck
import StrataDDM.Integration.Lean.HashCommands
import Strata.DL.Imperative.Stmt
import Strata.Languages.Core.Statement

meta section

/-! # The assertions call elimination generates avoid the program's labels

The procedure `Q` below already has assertions labeled `$__callElimAssert_pre_0` to
`$__callElimAssert_pre_3`, the labels call elimination draws for the precondition `pre` of `g`.
The labels of the assertions and assumptions it generates avoid the labels of the program
under its prefix (`CallElim.takenLabels`), so the precondition check at the call gets a label
of its own and no assertion label occurs twice. In `free`, the same call without
those assertions, the check gets `$__callElimAssert_pre_2`, one of the labels `Q` has. -/

open Core Strata

private def pgm :=
#strata
program Core;

procedure g(x : int, out y : int)
spec {
  requires [pre]: int.gt(x, 0);
}
{
  y := x;
};

procedure Q(out r : int) {
  var $__callElimTmp_arg_0 : int := 5;
  check [$__callElimAssert_pre_0]: true;
  check [$__callElimAssert_pre_1]: true;
  check [$__callElimAssert_pre_2]: true;
  check [$__callElimAssert_pre_3]: true;
  call g(7, out r);
};
#end

/-- `pgm` without the assertions of `Q`. -/
private def free :=
#strata
program Core;

procedure g(x : int, out y : int)
spec {
  requires [pre]: int.gt(x, 0);
}
{
  y := x;
};

procedure Q(out r : int) {
  var $__callElimTmp_arg_0 : int := 5;
  call g(7, out r);
};
#end

/-- The assertion labels of the procedure `Q` of `pgm` after type checking and call elimination. -/
private def labels (pgm : StrataDDM.Program) : IO (List String) := do
  let p := (TransM.run Inhabited.default (translateProgram pgm)).fst
  let s₀ := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match ← (Core.runTransforms p [Core.typeCheckPipelinePhase, Core.callElimPipelinePhase]
      s₀).toBaseIO with
  | .error e => return [s!"error: {e.message}"]
  | .ok (q, _) =>
    let rec go : List Statement → List String
      | [] => []
      | .cmd (.cmd (.check l _ _)) :: r
      | .cmd (.cmd (.assert l _ _)) :: r => l :: go r
      | .block _ ss _ :: r => go ss ++ go r
      | .loop _ _ _ ss _ :: r => go ss ++ go r
      | .ite _ t e _ :: r => go t ++ go e ++ go r
      | _ :: r => go r
    return match q.findProcByString? "Q" with
      | some proc => match proc.body with
        | .structured ss _ => go ss
        | _ => []
      | none => []

/--
info: [Strata.Core] Type checking succeeded.

[$__callElimAssert_pre_0, $__callElimAssert_pre_1, $__callElimAssert_pre_2, $__callElimAssert_pre_3, $__callElimAssert_pre_4]
[Strata.Core] Type checking succeeded.

[$__callElimAssert_pre_2]
-/
#guard_msgs (whitespace := lax) in
#eval do IO.println (← labels pgm); IO.println (← labels free)

end
