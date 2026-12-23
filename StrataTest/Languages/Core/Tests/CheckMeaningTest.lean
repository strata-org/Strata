/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier
import Strata.Languages.Core.ProgramEvalM

/-! # A `check` is checked and never assumed after it; an `assert` is checked, then assumed

`check [a]: x > 0; check [b]: x > 0` reports both `a` and `b` failing: `b` does not assume `a`.
Every VC generator gives that verdict. Written with `assert`, `b` assumes `a` and passes, while
`a` fails. `assert [a]: x > 1; assert [b]: x > 0` gives the same verdicts; with `check [a]`
first, `b` fails; `assert [a]` followed by `check [b]` of the same condition passes `b`. A call
checks the callee's precondition, then assumes it, so a later check of the caller that needs it
passes. Every VC generator gives these verdicts, and they are those of the program with each
`assert` desugared into a `check` and an `assume` (`Program.desugarAsserts`). The Lean modes
(`lean-comp`, `lean-step`) prove neither line of `checks` and prove the second line of
`asserts`, in the golden of `LeanVCGenCheckMeaning.core.st` that
`StrataTestExtra/Languages/Core/LeanVCGenGoldens.lean` runs. -/

namespace Strata.CheckMeaningTest

open _root_.Core

/-- Two check-only assertions of the same condition, neither implied by anything before it. -/
private def checks :=
#strata
program Core;
procedure P(x : int)
{
  check [a]: int.gt(x, 0);
  check [b]: int.gt(x, 0);
};
#end

/-- `checks` written with `assert`. -/
private def asserts :=
#strata
program Core;
procedure P(x : int)
{
  assert [a]: int.gt(x, 0);
  assert [b]: int.gt(x, 0);
};
#end

/-- `assert [a]: x > 1; assert [b]: x > 0`: `b` follows from `a`, which is assumed. -/
private def twoAsserts :=
#strata
program Core;
procedure P(x : int)
{
  assert [a]: int.gt(x, 1);
  assert [b]: int.gt(x, 0);
};
#end

/-- `twoAsserts` with `check [a]`: `a` is not assumed. -/
private def checkThenAssert :=
#strata
program Core;
procedure P(x : int)
{
  check [a]: int.gt(x, 1);
  assert [b]: int.gt(x, 0);
};
#end

/-- A failing `assert` followed by a `check` of its condition: the `check` assumes it. -/
private def assertThenCheck :=
#strata
program Core;
procedure P(x : int)
{
  assert [a]: int.gt(x, 0);
  check [b]: int.gt(x, 0);
};
#end

/-- A check of the caller that needs the callee's precondition, assumed after the call. -/
private def callPre :=
#strata
program Core;
procedure Q(x : int)
spec { requires [pos]: int.gt(x, 0); }
{ };
procedure P(y : int)
{
  call Q(y);
  check [after]: int.gt(y, 0);
};
#end

/-- The modes the verdicts are pinned under. -/
private def modes : List Core.VCGenMode :=
  [.wp, .symbolic, .symexec .never, .symexec .always, .usp, .uwp]

/-- The verdict of each assertion of `pgm` under each VC generator. -/
private def run (pgm : StrataDDM.Program) : IO Unit := do
  for v in modes do
    let opts := { VerifyOptions.quiet with vcgen := v }
    for r in ← Core.verify pgm (options := opts) do
      IO.println s!"{repr v} {r.obligation.label}: {r.formatOutcome}"

/-- Whether `pgm` and its desugaring (`Program.desugarAsserts`) get the same verdicts under
    each VC generator. -/
private def sameAsDesugared (pgm : StrataDDM.Program) : IO Bool := do
  let p := (Strata.Core.getProgram pgm).1
  let verdicts (q : Core.Program) (v : Core.VCGenMode) : IO (List String) := do
    let rs ← IO.ofExcept (← (Core.verifyProgram q { VerifyOptions.quiet with vcgen := v }).toBaseIO)
    return rs.toList.map fun r => s!"{r.obligation.label}: {r.formatOutcome}"
  modes.allM fun v => return (← verdicts p v) == (← verdicts p.desugarAsserts v)

/--
info: Core.VCGenMode.wp a: ❌ fail
Core.VCGenMode.wp b: ❌ fail
Core.VCGenMode.symbolic a: ❌ fail
Core.VCGenMode.symbolic b: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) b: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) b: ❌ fail
Core.VCGenMode.usp a: ❌ fail
Core.VCGenMode.usp b: ❌ fail
Core.VCGenMode.uwp a: ❌ fail
Core.VCGenMode.uwp b: ❌ fail
-/
#guard_msgs in
#eval run checks

/--
info: Core.VCGenMode.wp a: ❌ fail
Core.VCGenMode.wp b: ✅ pass
Core.VCGenMode.symbolic a: ❌ fail
Core.VCGenMode.symbolic b: ✅ pass
Core.VCGenMode.symexec (Core.MergeMode.never) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) b: ✅ pass
Core.VCGenMode.symexec (Core.MergeMode.always) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) b: ✅ pass
Core.VCGenMode.usp a: ❌ fail
Core.VCGenMode.usp b: ✅ pass
Core.VCGenMode.uwp a: ❌ fail
Core.VCGenMode.uwp b: ✅ pass
-/
#guard_msgs in
#eval run asserts

/--
info: Core.VCGenMode.wp a: ❌ fail
Core.VCGenMode.wp b: ✅ pass
Core.VCGenMode.symbolic a: ❌ fail
Core.VCGenMode.symbolic b: ✅ pass
Core.VCGenMode.symexec (Core.MergeMode.never) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) b: ✅ pass
Core.VCGenMode.symexec (Core.MergeMode.always) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) b: ✅ pass
Core.VCGenMode.usp a: ❌ fail
Core.VCGenMode.usp b: ✅ pass
Core.VCGenMode.uwp a: ❌ fail
Core.VCGenMode.uwp b: ✅ pass
-/
#guard_msgs in
#eval run twoAsserts

/--
info: Core.VCGenMode.wp a: ❌ fail
Core.VCGenMode.wp b: ❌ fail
Core.VCGenMode.symbolic a: ❌ fail
Core.VCGenMode.symbolic b: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) b: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) b: ❌ fail
Core.VCGenMode.usp a: ❌ fail
Core.VCGenMode.usp b: ❌ fail
Core.VCGenMode.uwp a: ❌ fail
Core.VCGenMode.uwp b: ❌ fail
-/
#guard_msgs in
#eval run checkThenAssert

/--
info: Core.VCGenMode.wp a: ❌ fail
Core.VCGenMode.wp b: ✅ pass
Core.VCGenMode.symbolic a: ❌ fail
Core.VCGenMode.symbolic b: ✅ pass
Core.VCGenMode.symexec (Core.MergeMode.never) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) b: ✅ pass
Core.VCGenMode.symexec (Core.MergeMode.always) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) b: ✅ pass
Core.VCGenMode.usp a: ❌ fail
Core.VCGenMode.usp b: ✅ pass
Core.VCGenMode.uwp a: ❌ fail
Core.VCGenMode.uwp b: ✅ pass
-/
#guard_msgs in
#eval run assertThenCheck

/--
info: Core.VCGenMode.wp $__callElimAssert_pos_1: ❌ fail
Core.VCGenMode.wp after: ✅ pass
Core.VCGenMode.symbolic $__callElimAssert_pos_1: ❌ fail
Core.VCGenMode.symbolic after: ✅ pass
Core.VCGenMode.symexec (Core.MergeMode.never) $__callElimAssert_pos_1: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) after: ✅ pass
Core.VCGenMode.symexec (Core.MergeMode.always) $__callElimAssert_pos_1: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) after: ✅ pass
Core.VCGenMode.usp $__callElimAssert_pos_1: ❌ fail
Core.VCGenMode.usp after: ✅ pass
Core.VCGenMode.uwp $__callElimAssert_pos_1: ❌ fail
Core.VCGenMode.uwp after: ✅ pass
-/
#guard_msgs in
#eval run callPre

#guard_msgs in
#eval do
  for pgm in ([checks, asserts, twoAsserts, checkThenAssert, assertThenCheck, callPre] :
      List StrataDDM.Program) do
    unless ← sameAsDesugared pgm do IO.println "differs from its desugaring"

/-- `x := 1; assert x == 2; check x == 3`: the `assert` fails, and the `check` assumes it. -/
private def assertThenOtherCheck :=
#strata
program Core;
procedure P()
{
  var x : int := 1;
  assert [a]: x == 2;
  check [b]: x == 3;
};
#end

/-- The labels of the assertions that fail in `pgm`'s procedure `P`: under each VC generator,
    then on the Core interpreter, which runs `P`. -/
private def failures (pgm : StrataDDM.Program) : IO Unit := do
  for v in modes do
    let opts := { VerifyOptions.quiet with vcgen := v }
    -- The evaluator decides both obligations and says so on stdout, which is left out here.
    let (_, rs) ← IO.FS.withIsolatedStreams (Core.verify pgm (options := opts))
    let failed := rs.toList.filter (·.isFailure)
    IO.println s!"{repr v}: {failed.map (·.obligation.label)}"
  let prog := (Strata.Core.getProgram pgm).1
  match Program.Procedure.find? prog ⟨"P", ()⟩ with
  | none => IO.println "no P"
  | some proc =>
    match Core.Program.interpretEntries .execute prog [proc] 1000 with
    | .error e => IO.println (toString e.message)
    | .ok o => IO.println s!"interpreter: {o.diagnostics.size + o.unmapped.size} failure(s), \
        {o.errors.size} error(s)"
    match Core.Program.interpretEntriesEval .execute .enforce prog [proc] 1000 with
    | .error e => IO.println (toString e.message)
    | .ok o => IO.println s!"interpreter, assumptions enforced: \
        {o.diagnostics.size + o.unmapped.size} failure(s), {o.errors.size} error(s)"

/-! Verification and the Core interpreter agree: only `a` fails. The verifier proves `b` under
the assumption of `a`, and the interpreter ends the run at the failed `a`, with assumptions
skipped or enforced; that end is the failure of `a`, not an error. -/

/--
info: Core.VCGenMode.wp: [a]
Core.VCGenMode.symbolic: [a]
Core.VCGenMode.symexec (Core.MergeMode.never): [a]
Core.VCGenMode.symexec (Core.MergeMode.always): [a]
Core.VCGenMode.usp: [a]
Core.VCGenMode.uwp: [a]
interpreter: 1 failure(s), 0 error(s)
interpreter, assumptions enforced: 1 failure(s), 0 error(s)
-/
#guard_msgs in
#eval failures assertThenOtherCheck

/-- `callPre` with a value that fails the callee's precondition. -/
private def callFailingPre :=
#strata
program Core;
procedure Q(x : int)
spec { requires [pos]: int.gt(x, 0); }
{ };
procedure P()
{
  var y : int := 0;
  call Q(y);
  check [after]: int.gt(y, 0);
};
#end

/-! A call checks the callee's precondition, then assumes it: when the precondition fails, the
verifier proves `after` under it, and the interpreter ends the run at the failed precondition. -/

/--
info: Core.VCGenMode.wp: [$__callElimAssert_pos_1]
Core.VCGenMode.symbolic: [$__callElimAssert_pos_1]
Core.VCGenMode.symexec (Core.MergeMode.never): [$__callElimAssert_pos_1]
Core.VCGenMode.symexec (Core.MergeMode.always): [$__callElimAssert_pos_1]
Core.VCGenMode.usp: [$__callElimAssert_pos_1]
Core.VCGenMode.uwp: [$__callElimAssert_pos_1]
interpreter: 1 failure(s), 0 error(s)
interpreter, assumptions enforced: 1 failure(s), 0 error(s)
-/
#guard_msgs in
#eval failures callFailingPre

/-- A call of a procedure without a contract whose body's `assert` fails, then a failing check
    of the caller. -/
private def calleeAssert :=
#strata
program Core;
procedure Q(x : int)
{
  assert [a]: x == 2;
};
procedure P()
{
  var y : int := 1;
  call Q(y);
  check [z]: y == 9;
};
#end

/-! The verifier checks `P` against `Q`'s contract, which is empty, so it reports both `a` and
`z`. The interpreter runs `Q`'s body, where the failed `a` ends the one execution, so it reports
`a` only. -/

/--
info: Core.VCGenMode.wp: [a, z]
Core.VCGenMode.symbolic: [a, z]
Core.VCGenMode.symexec (Core.MergeMode.never): [a, z]
Core.VCGenMode.symexec (Core.MergeMode.always): [a, z]
Core.VCGenMode.usp: [a, z]
Core.VCGenMode.uwp: [a, z]
interpreter: 1 failure(s), 0 error(s)
interpreter, assumptions enforced: 1 failure(s), 0 error(s)
-/
#guard_msgs in
#eval failures calleeAssert

/-- A failed `check` of `a`, then a false `assume` of another condition that reuses its label. -/
private def checkThenOtherAssume :=
#strata
program Core;
procedure P()
{
  var x : int := 1;
  check [a]: x == 2;
  assume [a]: x == 4;
};
#end

/-! With assumptions enforced, the false `assume` stops the run. It does not assume the condition
of the failed `check`, so the stop is an error, besides the failure of `a`. -/

/-- info: "1 failure(s), 1 error(s)" -/
#guard_msgs in
#eval
  let prog := (Strata.Core.getProgram checkThenOtherAssume).1
  match Program.Procedure.find? prog ⟨"P", ()⟩ with
  | none => "no P"
  | some proc =>
    match Core.Program.interpretEntriesEval .execute .enforce prog [proc] 1000 with
    | .error e => toString e.message
    | .ok o => s!"{o.diagnostics.size + o.unmapped.size} failure(s), {o.errors.size} error(s)"

end Strata.CheckMeaningTest
