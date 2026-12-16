/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.LeanVCGen.LayeredTest
import StrataTest.Languages.Core.Tests.EvalVerifyAgreementTest

/-! # The layered VC generator and symbolic execution agree on the layered tests

The layered generator proves an obligation only by a kernel-checked certificate, so symbolic
execution (`--vcgen symexec`) refuting an obligation that the layered generator proves is a bug of
symbolic execution. This file runs symbolic execution with cvc5, per path (`never`) and merged
(`always`), on the programs of `LayeredTest`, on which the layered generator's verdicts are pinned
there, and on two of them with a false assertion added (`nestUpdBad`, `earlyBad`), on which the
layered generator's verdicts are pinned here, and prints the verdict of each assertion label in
each merge mode:

- every label that `LayeredTest` reports valid is `proved` in both modes;
- the false assertion of `wrong` (`one`, unknown for the layered generator) and the added false
  assertions (`bad`) are `refuted` in both modes, and the layered generator leaves them unknown
  and proves the other assertions of `nestUpdBad` and `earlyBad`;
- `down` (a recursive procedure, every goal unknown for the layered generator) and `countUp` (a
  loop) are not run.
-/

namespace Core.Monadic.LeanVCGen.LayeredSymExecTest

open Lean Strata Core.Monadic.LeanVCGen.TestHelpers Core.Monadic.LeanVCGen.LayeredTest
open Core.EvalVerifyAgreementTest (Verdict)

/-- The name of a verdict of `Core.verify`. -/
def verdictName : Verdict → String
  | .proved => "proved"
  | .refuted => "refuted"
  | .unknown => "unknown"
  | .error _ => "error"

/-- The verdict of symbolic execution on each assertion label of `p`, per path and merged, one
    line per label: `label: <per path> <merged>`, labels sorted. -/
def symexecLines (p : Core.Program) : IO Unit := do
  let .ok perPath ← Core.EvalVerifyAgreementTest.verdicts p (.symexec .never)
    | IO.println "per-path run failed"
  let .ok merged ← Core.EvalVerifyAgreementTest.verdicts p (.symexec .always)
    | IO.println "merged run failed"
  let labels := (perPath.toList.map (·.1) ++ merged.toList.map (·.1)).eraseDups.toArray
    |>.qsort (· < ·)
  for l in labels do
    let name (m : Std.HashMap String Verdict) := (m.get? l).map verdictName |>.getD "none"
    IO.println s!"{l}: {name perPath} {name merged}"

/-- `nestUpdPgm` with a false assertion: `y` is 4 when `x > 5`. -/
def nestUpdBadPgm : StrataDDM.Program :=
#strata
program Core;
procedure nestUpd(x : int, out y : int)
spec {
  requires [nn]: (int.ge(x, 0));
}
{
  y := 0;
  if (int.gt(x, 1)) { if (int.gt(x, 5)) { y := 3; } else { y := 1; } } else { y := 2; }
  if (int.gt(x, 2)) { y := int.add(y, 1); }
  assert [ok]: int.le(y, 4);
  assert [bad]: int.le(y, 3);
};
#end

/-- `nestUpdBadPgm`, type-checked. -/
def nestUpdBad : Core.Program := tc nestUpdBadPgm

/-- `earlyPgm` with a false assertion after the block: `y` is 0 when `x < 0`. -/
def earlyBadPgm : StrataDDM.Program :=
#strata
program Core;
procedure early(x : int, out y : int)
spec {
  ensures [nonneg]: (int.ge(y, 0));
}
{
  y := 0;
  exit_block: {
    if (int.lt(x, 0)) { exit exit_block; }
    y := x;
    assert [pos]: int.ge(y, 0);
  }
  assert [bad]: int.gt(y, 0);
};
#end

/-- `earlyBadPgm`, type-checked. -/
def earlyBad : Core.Program := tc earlyBadPgm

/-- info: bound: proved proved
high: proved proved
low: proved proved -/
#guard_msgs in
#eval symexecLines steps
/-- info: nonneg: proved proved
pos: proved proved -/
#guard_msgs in
#eval symexecLines early
/-- info: low: proved proved
one: refuted refuted -/
#guard_msgs in
#eval symexecLines wrong
/-- info: high: proved proved -/
#guard_msgs in
#eval symexecLines six
/-- info: a: proved proved
b: proved proved
double_correct: proved proved
post: proved proved
quad: proved proved
testProc_result: proved proved
twice: proved proved -/
#guard_msgs in
#eval symexecLines eqProg
/-- info: after: proved proved
inner: proved proved
post: proved proved
ylex: proved proved -/
#guard_msgs in
#eval symexecLines flags
/-- info: ge0: proved proved
le8: proved proved -/
#guard_msgs in
#eval symexecLines nest
/-- info: high: proved proved -/
#guard_msgs in
#eval symexecLines two
/-- info: addZero: proved proved
boolNeq: proved proved
condNeq: proved proved
condNot: proved proved
dblNeg: proved proved
disjEq: proved proved
disjNeq: proved proved
eqBranch: proved proved
eqFlag: proved proved
eqPost: proved proved
flatNeq: proved proved
implNeq: proved proved
mergeNeq: proved proved
neq: proved proved
neqPost: proved proved
nestNeq: proved proved
notEq: proved proved
sameEq: proved proved
selfEq: proved proved
zeroOrOne: proved proved -/
#guard_msgs in
#eval symexecLines eqMerge
/-- info: fle: proved proved
fne: proved proved
fwrong: proved proved -/
#guard_msgs in
#eval symexecLines fourFlags
/-- info: after1: proved proved
after2: proved proved
mid1: proved proved
mid2: proved proved
post1: proved proved
post2: proved proved -/
#guard_msgs in
#eval symexecLines nestedExit
/-- info: ok: proved proved -/
#guard_msgs in
#eval symexecLines nestUpd
/-- info: bad: refuted refuted
ok: proved proved -/
#guard_msgs in
#eval symexecLines nestUpdBad
/-- info: bad: refuted refuted
nonneg: proved proved
pos: proved proved -/
#guard_msgs in
#eval symexecLines earlyBad

/-- info: ok: valid
bad: unknown (tactic) -/
#guard_msgs in
#eval verdicts nestUpdBad layered

/-- info: pos: valid
bad: unknown (tactic)
nonneg: valid -/
#guard_msgs in
#eval verdicts earlyBad layered

end Core.Monadic.LeanVCGen.LayeredSymExecTest
