/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.Languages.Core.SarifOutput
import Strata.Cli.CoreCommands
import Strata.MetaVerifier
import Strata.SimpleAPI

/-! # What `--cel-mode gating` reports for facts, stopped runs and covers

* `distinct` facts compare values without their metadata (`entryHolds'`). In `badDistinct` the
  fact is false (`s3()` is `6`), so no run of the program exists: the lemma `lc` and the cover
  `k` are `❓ unknown` (the lemma's declared obligation assumes the fact, so the declared-lemma
  check does not show it false). In `goodDistinct` the fact holds, and `lc` is `❌ fail`.
* Under `--stop-on-first-error` a run stops at the first result that does not pass as the VC
  check adjusted it (`VCResult.stopsRun`). In `lenCover` the solver answers the cover `c`
  `unknown` with a model the VC check confirms, so `c` passes and the run goes on to fail `a`,
  as without the flag. In `stopAfterDemoted` the VC check demotes the cover `k`, which the
  solver answered `sat`, and the run stops at `k`.
* A cover passes only when a path is shown to reach it with its condition true
  (`VCOutcome.coverPasses`): a proven validity alone, which holds as well when no path reaches
  the cover, does not pass it, in every `--cel-mode`. Its line, diagnostic and SARIF level then
  read it as unknown (`VCResult.reportedOutcome`). In `loopCover` no run reaches `c`; at
  `--check-level full` and with `@[fullCheck]`, under `gating` its reaching counterexample is
  not confirmed, and under `off` the solver's satisfiability check is not `sat`. -/

namespace Strata.CounterexampleGateReportTest

private def badDistinct :=
#strata
program Core;
rec function sumTo (n : int) : int decreases n
{ if int.le(n, 0) then 0 else int.add(sumTo(int.sub(n, 1)), n) };
function s3 () : int { sumTo(3) }
function six () : int { 6 }
distinct [bad]: [s3(), six()];
lemma [lc]: int.gt(1, 2);
procedure P() {
  cover [k]: true;
};
#end

private def goodDistinct :=
#strata
program Core;
rec function sumTo (n : int) : int decreases n
{ if int.le(n, 0) then 0 else int.add(sumTo(int.sub(n, 1)), n) };
function s3 () : int { sumTo(3) }
function seven () : int { 7 }
distinct [good]: [s3(), seven()];
lemma [lc]: int.gt(1, 2);
#end

private def lenCover :=
#strata
program Core;
datatype IntList { Nil(), Cons(hd: int, tl: IntList) };
rec function len (@[cases] xs : IntList) : int
{ if IntList..isNil(xs) then 0 else int.add(1, len(IntList..tl(xs))) };
procedure P(x : int, xs : IntList) {
  @[fullCheck] cover [c]: int.gt(len(Cons(x, xs)), 6);
  assert [a]: int.gt(x, 0);
};
#end

private def loopCover :=
#strata
program Core;
procedure P() {
  var i : int := 0;
  while (int.lt(i, 10)) invariant int.ge(i, 0) { i := int.add(i, 1); }
  if (int.gt(i, 10)) { cover [c]: int.gt(i, 10); }
};
#end

private def loopCoverFullCheck :=
#strata
program Core;
procedure P() {
  var i : int := 0;
  while (int.lt(i, 10)) invariant int.ge(i, 0) { i := int.add(i, 1); }
  if (int.gt(i, 10)) { @[fullCheck] cover [c]: int.gt(i, 10); }
};
#end

/-- Each result's line, whether it passes, its SARIF level, and the run's exit code. -/
private def report (pgm : StrataDDM.SourcedProgram) (m : Core.CELMode)
    (opts : Core.VerifyOptions → Core.VerifyOptions := id) : IO Unit := do
  let rs ← Core.verify pgm (options := opts { Core.VerifyOptions.quiet with
    celMode := m, solver := "z3", solverTimeout := 60 })
  for r in rs do
    let level := (Core.Sarif.vcResultToSarifResult .deductive [] r).level
    IO.println s!"{r.obligation.label}: {r.formatOutcome}; passes {r.passes}; SARIF {repr level}"
  IO.println s!"exit {Strata.Cli.verifyExitCode rs}"

/--
info: sumTo_terminates_0: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
sumTo_terminates_1: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
lc: ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false); passes false; SARIF Strata.Sarif.Level.error
k: ❓ unknown (counterexample not confirmed); passes false; SARIF Strata.Sarif.Level.error
exit (some 2)
-/
#guard_msgs in
#eval report badDistinct .gating

/--
info: sumTo_terminates_0: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
sumTo_terminates_1: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
lc: ❌ fail; passes false; SARIF Strata.Sarif.Level.error
exit (some 2)
-/
#guard_msgs in
#eval report goodDistinct .gating

/--
info: len_terminates_0: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
len_body_calls_IntList..tl_0: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
c: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
a: ❌ fail; passes false; SARIF Strata.Sarif.Level.error
exit (some 2)
-/
#guard_msgs in
#eval report lenCover .gating ({ · with stopOnFirstError := true })

/--
info: insertLoopInvAssert_invariant_loop_0_0: ✅ always true and is reachable from declaration entry (always true and is reachable from declaration entry on 1 path, always true if reached on 1 path); passes true; SARIF Strata.Sarif.Level.none
c: ❓ unknown (counterexample not confirmed); passes false; SARIF Strata.Sarif.Level.error
exit (some 2)
-/
#guard_msgs in
#eval report loopCover .gating ({ · with checkLevel := .full })

/--
info: insertLoopInvAssert_invariant_loop_0_0: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
c: ❓ unknown (counterexample not confirmed); passes false; SARIF Strata.Sarif.Level.error
exit (some 2)
-/
#guard_msgs in
#eval report loopCoverFullCheck .gating

/--
info: insertLoopInvAssert_invariant_loop_0_0: ✅ always true and is reachable from declaration entry (always true and is reachable from declaration entry on 1 path, always true if reached on 1 path); passes true; SARIF Strata.Sarif.Level.none
c: ❓ unknown; passes false; SARIF Strata.Sarif.Level.error
exit (some 2)
-/
#guard_msgs in
#eval report loopCover .off ({ · with checkLevel := .full })

/-! `lenCover` under `--stop-on-first-error` on the other back-end paths, each deciding the stop
with `VCResult.stopsRun` of the result after the VC check. The incremental schedule passes `c`,
which the VC check confirms, and stops at `a`, before `len`'s termination goals, which it takes
later in session order; the lift then confirms neither `c` nor `a`, since a recursive
definition's termination is not proved in the run, and the run exits 2. Four parallel workers stop
as the sequential loop does. -/

/--
info: len_terminates_0: ❓ not checked: the run stopped after a; passes false; SARIF Strata.Sarif.Level.warning
len_body_calls_IntList..tl_0: ❓ not checked: the run stopped after a; passes false; SARIF Strata.Sarif.Level.warning
c: ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run); passes false; SARIF Strata.Sarif.Level.error
a: ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run); passes false; SARIF Strata.Sarif.Level.error
exit (some 2)
-/
#guard_msgs in
#eval report lenCover .gating ({ · with stopOnFirstError := true, incremental := true })

/--
info: len_terminates_0: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
len_body_calls_IntList..tl_0: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
c: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
a: ❌ fail; passes false; SARIF Strata.Sarif.Level.error
exit (some 2)
-/
#guard_msgs in
#eval report lenCover .gating ({ · with stopOnFirstError := true, parallelWorkers := 4 })

/-- Checks the evaluator decides without a solver: a cover it shows reached, then an assertion it
    shows false. -/
private def evaluatorOnly :=
#strata
program Core;
procedure P() {
  var x : int := 1;
  cover [c]: x == 1;
  assert [a]: x == 2;
};
#end

/--
info:

Obligation a: failed!

Result obtained during evaluation.
c: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
a: ❌ fail; passes false; SARIF Strata.Sarif.Level.error
exit (some 2)
-/
#guard_msgs in
#eval report evaluatorOnly .gating ({ · with stopOnFirstError := true })

/-- `loopCover` at `--check-level full` in bug-finding mode: the cover is not shown reached, so
    it does not pass and reads unknown, with SARIF level `note`, the level of an unknown result
    in bug-finding mode. -/
private def reportBugFinding (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
    celMode := .off, solver := "z3", solverTimeout := 60, checkLevel := .full,
    checkMode := .bugFinding })
  for r in rs do
    let level := (Core.Sarif.vcResultToSarifResult .bugFinding [] r).level
    IO.println s!"{r.obligation.label}: {r.formatOutcome}; passes {r.passes}; SARIF {repr level}"

/--
info: insertLoopInvAssert_invariant_loop_0_0: ✅ always true and is reachable from declaration entry (always true and is reachable from declaration entry on 1 path, always true if reached on 1 path); passes true; SARIF Strata.Sarif.Level.none
c: ❓ unknown; passes false; SARIF Strata.Sarif.Level.note
-/
#guard_msgs in
#eval reportBugFinding loopCover

/-- The VC check demotes the cover `k` (the `distinct` fact is false), so `k` does not pass and
    the run stops at it: `a` and `b`, which the stopped run did not ask, name `k`. -/
private def stopAfterDemoted :=
#strata
program Core;
rec function sumTo (n : int) : int decreases n
{ if int.le(n, 0) then 0 else int.add(sumTo(int.sub(n, 1)), n) };
function s3 () : int { sumTo(3) }
function six () : int { 6 }
distinct [bad]: [s3(), six()];
procedure P(x : int) {
  cover [k]: true;
  assert [a]: int.gt(x, 0);
  assert [b]: int.ge(x, x);
};
#end

/--
info: sumTo_terminates_0: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
sumTo_terminates_1: ✅ pass; passes true; SARIF Strata.Sarif.Level.none
k: ❓ unknown (counterexample not confirmed); passes false; SARIF Strata.Sarif.Level.error
a: ❓ not checked: the run stopped after k; passes false; SARIF Strata.Sarif.Level.warning
b: ❓ not checked: the run stopped after k; passes false; SARIF Strata.Sarif.Level.warning
exit (some 2)
-/
#guard_msgs in
#eval report stopAfterDemoted .gating ({ · with stopOnFirstError := true })

-- `stopAfterDemoted` on the incremental schedule: the goals it did not reach read the goal it
-- stopped at, which is never one of them.
/--
info: sumTo_terminates_0: ❓ not checked: the run stopped after k; passes false; SARIF Strata.Sarif.Level.warning
sumTo_terminates_1: ❓ not checked: the run stopped after k; passes false; SARIF Strata.Sarif.Level.warning
k: ❓ unknown (counterexample not confirmed); passes false; SARIF Strata.Sarif.Level.error
a: ❓ not checked: the run stopped after k; passes false; SARIF Strata.Sarif.Level.warning
b: ❓ not checked: the run stopped after k; passes false; SARIF Strata.Sarif.Level.warning
exit (some 2)
-/
#guard_msgs in
#eval report stopAfterDemoted .gating ({ · with stopOnFirstError := true, incremental := true })

-- The goal a result list names as stopping the run (`VCResult.stopsRun`), on each path: `k`,
-- the first goal reported as not passing.
/-- info: [some "k", some "k"] -/
#guard_msgs in
#eval do
  let mut labels : List (Option String) := []
  for inc in [false, true] do
    let rs ← Core.verify stopAfterDemoted (options := { Core.VerifyOptions.quiet with
      celMode := .gating, solver := "z3", solverTimeout := 60, stopOnFirstError := true,
      incremental := inc })
    labels := labels ++
      [(rs.toList.find? Core.VCResult.stopsRun).map fun (r : Core.VCResult) => r.obligation.label]
  IO.println (repr labels)

/-- `pc1`'s two arms in Core, each written with one `@[provenance]`: only the then-arm divides,
    and it is never taken. Under `advisory`, in a run that writes SARIF, the lift reads the
    source counterexample of the division's check as `gating` does. -/
private def sharedProvenance :=
#strata
program Core;
procedure pc1() {
  var i : int := 0;
  var y : int := 0;
  while (int.lt(i, 2)) { i := int.add(i, 1); }
  if (i == 3) {
    @[provenance = "f.st:10-20"] y := int.safeDiv(10, int.mul(int.sub(i, 3), int.sub(i, 2)));
  } else {
    @[provenance = "f.st:10-20"] y := 0;
  }
};
#end

/-- Each result's source-counterexample suffix under `m`, both VC generators, writing SARIF
    under `advisory`, which lifts only in such a run (`VerifyOptions.liftsCounterexamples`). -/
private def suffixes (pgm : StrataDDM.SourcedProgram) (m : Core.CELMode) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := m, solver := "z3", solverTimeout := 60,
      outputSarif := m == .advisory })
    IO.println s!"{repr v} {repr m}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome} [{r.sourceCounterexampleSuffix}]"}"

/--
info: Core.VCGenMode.symbolic Core.CELMode.advisory: [set_y_calls_Int.SafeDiv_0 ❓ unknown [ [source counterexample: unknown; quality=whole-verification-unit]]]
Core.VCGenMode.wp Core.CELMode.advisory: [set_y_calls_Int.SafeDiv_0 ❓ unknown [ [source counterexample: unknown; quality=whole-verification-unit]]]
-/
#guard_msgs in
#eval suffixes sharedProvenance .advisory

/--
info: Core.VCGenMode.symbolic Core.CELMode.gating: [set_y_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed) [ [source counterexample: unknown; quality=whole-verification-unit]]]
Core.VCGenMode.wp Core.CELMode.gating: [set_y_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed) [ [source counterexample: unknown; quality=whole-verification-unit]]]
-/
#guard_msgs in
#eval suffixes sharedProvenance .gating

/-- The printed form of each result of `loopCover` at `--check-level full` under `off`
    (`ToFormat VCResult`), and its diagnostic (`toMessage`): the cover reads unknown in both. -/
private def printed (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
    celMode := .off, solver := "z3", solverTimeout := 60, checkLevel := .full })
  for r in rs do
    if r.obligation.property == .cover then
      IO.println s!"{Std.format r}"
      IO.println s!"{((Strata.toMessage r).map (·.message)).getD "no diagnostic"}"

/--
info: Obligation: c
Property: cover
Result: ❓ unknown
cover property could not be shown reachable
-/
#guard_msgs in
#eval printed loopCover

/-! ## Verdicts on every back-end path

Each program runs per obligation, with `--incremental`, and with four parallel workers (the
program the evaluator decides runs on the evaluator path in all three). For each path: the exit
code, the goal the not-checked results name as the one the run stopped after, and the lines of
the goals of interest (for a parallel run, whose not-checked goals depend on timing, without
the second). Every path decides the stop with `VCResult.stopsRun` of the checked
result. The goals checked before the stop can differ: parallel workers finish the goals they
took, and the incremental schedule takes goals in session order. In `lenCover` it reaches `a`
before `len`'s termination goals, stops there, and the lift then confirms neither `c` nor `a`,
since a recursive definition's termination is not proved in the run; the exit code is 2 on every
path. -/

/-- For `pgm` under `opts`, on each path: the exit code, the goal the run stopped after, and the
    lines of the goals `labels`. -/
private def paths (pgm : StrataDDM.SourcedProgram) (labels : List String)
    (opts : Core.VerifyOptions → Core.VerifyOptions) : IO Unit := do
  let ps : List (String × (Core.VerifyOptions → Core.VerifyOptions)) :=
    [("sequential", id), ("incremental", ({ · with incremental := true })),
     ("parallel", ({ · with parallelWorkers := 4 }))]
  for (name, path) in ps do
    let rs ← Core.verify pgm (options := path (opts { Core.VerifyOptions.quiet with
      solver := "z3", solverTimeout := 60 }))
    let after := (rs.toList.filterMap fun (r : Core.VCResult) =>
      r.notChecked.bind fun why => (why.dropPrefix? "the run stopped after ").map (·.toString)
      ).eraseDups
    let lines := labels.map fun l => match rs.toList.find? (·.obligation.label == l) with
      | some r => s!"{l} {r.formatOutcome}"
      | none => s!"{l} missing"
    -- Which goals parallel workers finish after the stop depends on timing, so a parallel run's
    -- not-checked goals are not printed.
    let stop := if name == "parallel" then "" else s!", stopped after {after}"
    IO.println s!"{name}: exit {repr (Strata.Cli.verifyExitCode rs)}{stop}, {lines}"

/--
info: sequential: exit some 2, stopped after [], [c ✅ pass, a ❌ fail]
incremental: exit some 2, stopped after [a], [c ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run), a ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
parallel: exit some 2, [c ✅ pass, a ❌ fail]
-/
#guard_msgs in
#eval paths lenCover ["c", "a"] ({ · with celMode := .gating, stopOnFirstError := true })

/--
info: sequential: exit some 2, stopped after [k], [k ❓ unknown (counterexample not confirmed)]
incremental: exit some 2, stopped after [k], [k ❓ unknown (counterexample not confirmed)]
parallel: exit some 2, [k ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval paths stopAfterDemoted ["k"]
  ({ · with celMode := .gating, stopOnFirstError := true })

/--
info:

Obligation a: failed!

Result obtained during evaluation.
sequential: exit some 2, stopped after [], [c ✅ pass, a ❌ fail]
incremental: exit some 2, stopped after [], [c ✅ pass, a ❌ fail]


Obligation a: failed!

Result obtained during evaluation.
parallel: exit some 2, [c ✅ pass, a ❌ fail]
-/
#guard_msgs in
#eval paths evaluatorOnly ["c", "a"] ({ · with celMode := .gating, stopOnFirstError := true })

/--
info: sequential: exit some 2, stopped after [], [c ❓ unknown]
incremental: exit some 2, stopped after [], [c ❓ unknown]
parallel: exit some 2, [c ❓ unknown]
-/
#guard_msgs in
#eval paths loopCover ["c"] ({ · with celMode := .off, checkLevel := .full })

/--
info: sequential: exit some 2, stopped after [], [c ❓ unknown (counterexample not confirmed)]
incremental: exit some 2, stopped after [], [c ❓ unknown (counterexample not confirmed)]
parallel: exit some 2, [c ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval paths loopCover ["c"] ({ · with celMode := .gating, checkLevel := .full })

/--
info: sequential: exit some 2, stopped after [], [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false), k ❓ unknown (counterexample not confirmed)]
incremental: exit some 2, stopped after [], [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false), k ❓ unknown (counterexample not confirmed)]
parallel: exit some 2, [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false), k ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval paths badDistinct ["lc", "k"] ({ · with celMode := .gating })

private def forgedMarks :=
#strata
program Core;
procedure P(x : int) {
  @[contractGuardOff] assume [h]: int.gt(x, 0);
  @[provenance = "$__contractGuardOff:0-0"] x := int.add(x, 1);
  @[contractGuardOff] assert [a]: int.gt(x, 1);
};
#end

/-- The metadata keys of each statement of `pgm` once its statements are tagged
    (`Core.Program.tagStatements`): the marks only the contract guard writes are removed, so a
    program cannot write them, and every statement but an `assert` or a `cover` gets a tag. -/
private def taggedKeys (pgm : StrataDDM.Program) : List (List String) :=
  (Strata.Core.getProgram pgm).1.tagStatements.decls.flatMap fun d =>
    d.statements.map fun s => s.getMetaData.toList.map fun e => match e.fld, e.value with
      | .label l, .msg m => if l == "$__stmtTag" then s!"tag {m}" else l
      | .label l, .provenance (.loc (.file f) _) => s!"{l} {f}"
      | .label l, _ => l
      | .var _, _ => "var"

/-- info: [["provenance ", "tag 0"], ["tag 1"], ["provenance ", "propertySummary"]] -/
#guard_msgs in
#eval taggedKeys forgedMarks

end Strata.CounterexampleGateReportTest
