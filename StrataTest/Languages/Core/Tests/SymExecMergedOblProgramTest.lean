/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import Strata.Languages.Core.SarifOutput
import Strata.MetaVerifier
import Strata.Transform.CoreTypeCheck
import StrataTest.Languages.Core.Tests.SymExecTestSupport

/-! # The obligation program of a merged path tree

When the path explorer merges the branches of a fork (`Node.cont`), the obligation program
writes the merged continuation as one more alternative of the fork,
`if * { <branches> } else { <continuation> }`: the continuation's obligations hold on every path
through the fork, and no branch's assumptions precede them.

`exitPgm` fails `chk` exactly when `h`, `f` and `c` all hold: that path leaves `M` by `exit`,
skipping `assume false`. Each test pins the obligation program under `--vcgen symexec` (the path
explorer) per path (`.never`) and merged (`.always`), and the verdict, the counterexample status
and the SARIF chain length of `chk` under `gating`. The tests pin the obligation program's shape:
in the merged program the `else` alternative holds `chk` with the merged path condition, so a run
of the obligation program reaches `chk` on the failing path. The verdicts and the counterexample
status do not depend on this shape: obligation extraction gives each branch's assumptions to
that branch only, and the source replay decides the counterexample status, so `chk` is genuine
with chain 1 in both modes.

`divPgm` divides by `y` in one branch only (`int.safeDiv`, whose precondition is `y != 0`), then
fails `chk` exactly when `y == 0`. Merged, the continuation defines `z` as the `if` of the
branches' values, the division under the guard `y != 0`; the per-path program has no `z`. The
tests pin the obligation programs and, for every obligation, the verdict and the
counterexample status under `gating`: both modes confirm `chk`'s counterexample.
-/

namespace Strata.SymExecMergedOblProgramTest

/-- An `exit` out of `M` that skips `assume false`, then `chk`, which fails exactly when `h`, `f`
    and `c` all hold. -/
private def exitPgm :=
#strata
program Core;
procedure P(h : bool, f : bool, c : bool, out r : int) {
  r := 0;
  if (h) {
    M: {
      if (f) { if (c) { exit M; } }
      assume false;
    }
  }
  check [chk]: !(h && f && c);
};
#end

/-- A division by `y` on one side of a fork, then `chk`, which fails exactly when `y == 0`. -/
private def divPgm :=
#strata
program Core;
procedure P(x : int, y : int, out r : int) {
  var z : int := 0;
  if (y != 0) { z := int.safeDiv(x, y); }
  check [chk]: y != 0;
};
#end

/-- The obligation program the path explorer produces for `pgm` under `pol`. -/
private def oblProgram (pgm : StrataDDM.Program) (pol : _root_.Core.SymExec.MergePolicy) :
    IO Unit := do
  match ← (Core.runTransforms (Core.getProgram pgm).fst
      [Core.typeCheckPipelinePhase .quiet,
       Core.symExecPipelinePhase .quiet (policy := some pol)]).toBaseIO with
  | .error e => IO.println s!"error: {e.message}"
  | .ok (p', _) => IO.println (Std.format p')

/-- The verdict of each obligation of `pgm` that `pick` selects, by label, with its SARIF
    counterexample status and chain length, under `gating`. -/
private def reportOf (pgm : StrataDDM.Program) (pick : String → Bool) (m : _root_.Core.MergeMode) :
    IO Unit := do
  let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
    vcgen := .symexec m, celMode := .gating, outputSarif := true, solverTimeout := 60 })
  for r in rs do
    if pick r.obligation.label then
      let s := (_root_.Core.Sarif.vcResultToSarifResult .deductive {} r).properties
      IO.println s!"{r.obligation.label}: {r.formatOutcome}; \
        {s.counterexampleStatus.getD "none"}; chain {(s.counterexampleChain.map (·.size)).getD 0}"

/-- The verdict of `chk` in `exitPgm`, its SARIF counterexample status and chain length, under
    `gating`. -/
private def report (m : _root_.Core.MergeMode) : IO Unit :=
  reportOf exitPgm (· == "chk") m

/--
info: program Core;

procedure P ()
{
  var $__sym0_h_0 : bool;
  var $__sym0_f_1 : bool;
  var $__sym0_c_2 : bool;
  if * {
    if * {
      assume [|<label_ite_cond_true: $__sym0_h_0>|]: $__sym0_h_0;
      if * {
        if * {
          assume [|<label_ite_cond_true: $__sym0_f_1>|]: $__sym0_f_1;
          if * {
            assume [|<label_ite_cond_true: $__sym0_c_2>|]: $__sym0_c_2;
          } else {
            assume [|<label_ite_cond_false: !($__sym0_c_2)>|]: if $__sym0_c_2 then false else true;
          }
        } else {
          assume [|<label_ite_cond_false: !($__sym0_f_1)>|]: if $__sym0_f_1 then false else true;
        }
      } else {
        assume [|<label_ite_cond_false: !($__sym0_c_2)>|]: if $__sym0_f_1 then if $__sym0_c_2 then false else true else true;
      }
    } else {
      assume [|<label_ite_cond_false: !($__sym0_h_0)>|]: if $__sym0_h_0 then false else true;
    }
  } else {
    assume [|<label_ite_cond_true: $__sym0_f_1>|]: if $__sym0_h_0 then $__sym0_f_1 else true;
    assume [|<label_ite_cond_true: $__sym0_c_2>|]: if $__sym0_h_0 then $__sym0_c_2 else true;
    check [chk]: !($__sym0_h_0 && $__sym0_f_1 && $__sym0_c_2);
  }
};
-/
#guard_msgs in
#eval oblProgram exitPgm .always

/--
info: program Core;

procedure P ()
{
  var $__sym0_h_0 : bool;
  var $__sym0_f_1 : bool;
  var $__sym0_c_2 : bool;
  if * {
    assume [|<label_ite_cond_true: $__sym0_h_0>|]: $__sym0_h_0;
    if * {
      assume [|<label_ite_cond_true: $__sym0_f_1>|]: $__sym0_f_1;
      if * {
        assume [|<label_ite_cond_true: $__sym0_c_2>|]: $__sym0_c_2;
        check [chk]: !($__sym0_h_0 && $__sym0_f_1 && $__sym0_c_2);
      } else {
        assume [|<label_ite_cond_false: !($__sym0_c_2)>|]: if $__sym0_c_2 then false else true;
      }
    } else {
      assume [|<label_ite_cond_false: !($__sym0_f_1)>|]: if $__sym0_f_1 then false else true;
    }
  } else {
    assume [|<label_ite_cond_false: !($__sym0_h_0)>|]: if $__sym0_h_0 then false else true;
    check [chk]: !($__sym0_h_0 && $__sym0_f_1 && $__sym0_c_2);
  }
};
-/
#guard_msgs in
#eval oblProgram exitPgm .never

/--
info: chk: ❌ fail; genuine; chain 1
-/
#guard_msgs in
#eval report .always

/--
info: chk: ❌ fail (fail on 1 path, pass on 1 path); genuine; chain 1
-/
#guard_msgs in
#eval report .never

/--
info: program Core;

procedure P ()
{
  var $__sym0_y_1 : int;
  var $__sym0_x_0 : int;
  if * {
    if * {
      assume [|<label_ite_cond_true: !($__sym0_y_1 == 0)>|]: !($__sym0_y_1 == 0);
    } else {
      assume [|<label_ite_cond_false: !(!($__sym0_y_1 == 0))>|]: if !($__sym0_y_1 == 0) then false else true;
    }
  } else {
    var $__sym0_z_3 : int := if !($__sym0_y_1 == 0) then int.safeDiv($__sym0_x_0, $__sym0_y_1) else 0;
    check [chk]: !($__sym0_y_1 == 0);
  }
};
-/
#guard_msgs in
#eval oblProgram divPgm .always

/--
info: program Core;

procedure P ()
{
  var $__sym0_y_1 : int;
  if * {
    assume [|<label_ite_cond_true: !($__sym0_y_1 == 0)>|]: !($__sym0_y_1 == 0);
    check [chk]: !($__sym0_y_1 == 0);
  } else {
    assume [|<label_ite_cond_false: !(!($__sym0_y_1 == 0))>|]: if !($__sym0_y_1 == 0) then false else true;
    check [chk]: !($__sym0_y_1 == 0);
  }
};
-/
#guard_msgs in
#eval oblProgram divPgm .never

/--
info: set_z_calls_Int.SafeDiv_0: ✅ pass; none; chain 0
chk: ❌ fail; genuine; chain 1
-/
#guard_msgs in
#eval reportOf divPgm (fun _ => true) .always

/--
info: set_z_calls_Int.SafeDiv_0: ✅ pass; none; chain 0
chk: ❌ fail (fail on 1 path, pass on 1 path); genuine; chain 1
-/
#guard_msgs in
#eval reportOf divPgm (fun _ => true) .never

end Strata.SymExecMergedOblProgramTest
