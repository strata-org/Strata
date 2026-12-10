/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # Flags of a solver given by path

A cvc5 given by path gets the flags of the bare name `cvc5`: `--produce-models`, so that its
`sat` results carry the model the counterexample lift reads, and its time limit. A z3 given by
path gets no flag. Under `--incremental` (`incrementalLaunch`) a cvc5 given by path gets the
flags of the bare name `cvc5`, its per-check time limit included; a z3 given by path gets no
flag. Under `--incremental --cel-mode gating` a failing assertion checked by a cvc5 given by path
is `❌ fail`, with a model. -/

namespace Strata.SolverPathFlagsTest
open _root_.Core

/-- The flags `getSolverFlags` gives the solver `s` under default options. -/
def flagsOf (s : String) : Array String :=
  SMT.getSolverFlags { VerifyOptions.default with solver := s }

#guard flagsOf "cvc5" ==
  #["--produce-models", s!"--tlimit-per={VerifyOptions.default.solverTimeout * 1000}"]
#guard flagsOf "/tmp/cvc5-Linux-x86_64-static/bin/cvc5" == flagsOf "cvc5"
#guard flagsOf "./cvc5" == flagsOf "cvc5"
#guard flagsOf "/usr/bin/z3" == #[]
#guard flagsOf "/usr/bin/cvc5-wrapper" == #[]
#guard (flagsOf "cvc5").contains "--produce-models"
#guard (flagsOf "cvc5").any (·.startsWith "--tlimit-per=")
#guard (flagsOf "z3").any (·.startsWith "-T:")

/-! ## The per-check time limit

cvc5's limit is `--tlimit-per`, the limit `cvc5TimeLimitMs` gives the reading of its answers: an
`unknown` that cvc5 says came from that limit is a timeout (`Imperative.SMT.ranToLimit`). -/

#guard (flagsOf "cvc5").contains s!"--tlimit-per={VerifyOptions.default.solverTimeout * 1000}"
#guard SMT.cvc5TimeLimitMs VerifyOptions.default == VerifyOptions.default.solverTimeout * 1000
#guard SMT.cvc5TimeLimitMs { VerifyOptions.default with solverTimeout := 0 } == 0
#guard SMT.cvc5TimeLimitMs { VerifyOptions.default with solver := "z3" } == 0
#guard SMT.cvc5TimeLimitMs { VerifyOptions.default with solver := "/opt/bin/cvc5" } ==
  VerifyOptions.default.solverTimeout * 1000

-- A `tlimit-per` the user sets cannot raise the limit: a larger one is replaced by the limit,
-- which then reads `unknown` as a timeout; a smaller one is kept, and its `unknown` stands.
-- `--incremental` reads the same options alike (`incrementalLaunch`).
private def withTlimitPer (v : String) : VerifyOptions :=
  { VerifyOptions.default with solverTimeout := 1, solverOptions := #[("tlimit-per", v)] }
#guard SMT.fileSolverOptions (withTlimitPer "3000") == #[("tlimit-per", "1000")]
#guard SMT.cvc5TimeLimitMs (withTlimitPer "3000") == 1000
#guard SMT.fileSolverOptions (withTlimitPer "500") == #[("tlimit-per", "500")]
#guard SMT.cvc5TimeLimitMs (withTlimitPer "500") == 0
#guard (SMT.incrementalLaunch (withTlimitPer "3000")).timeLimitMs == 1000
#guard (SMT.incrementalLaunch (withTlimitPer "500")).timeLimitMs == 0
-- The incompleteness retry reruns the query without its `tlimit-per`, so the retry's own limit
-- is in effect.
#guard Imperative.SMT.withoutTlimitPer
    "(set-logic ALL)\n(set-option :tlimit-per 1000)\n(check-sat)" == "(set-logic ALL)\n(check-sat)"
#guard Imperative.SMT.withoutTlimitPer "(set-option :timeout 5)\n(check-sat)" ==
  "(set-option :timeout 5)\n(check-sat)"
-- The retry drops the query's `tlimit-per` only when its flags set a limit of their own
-- (`cvc5RetryTimeout`, or `solverTimeout` 0); otherwise a smaller user `tlimit-per` bounds it.
#guard Imperative.SMT.retryQueryText (SMT.cvc5RetryFlags
    { withTlimitPer "500" with cvc5RetryFullSaturateQuant := true, cvc5RetryTimeout := 3 })
    "(set-option :tlimit-per 500)\n(check-sat)" == "(check-sat)"
#guard Imperative.SMT.retryQueryText (SMT.cvc5RetryFlags
    { withTlimitPer "500" with cvc5RetryFullSaturateQuant := true })
    "(set-option :tlimit-per 500)\n(check-sat)" == "(set-option :tlimit-per 500)\n(check-sat)"
-- Another solver's options are passed as given.
#guard SMT.fileSolverOptions { withTlimitPer "3000" with solver := "z3" } ==
  #[("tlimit-per", "3000")]

/-! ## The wall-clock limit of a cvc5 run

A cvc5 run (by name or by path) that asks both checks has a wall-clock limit of twice
`solverTimeout`, plus a slack of `solverTimeout` and at least 10 s for the reading of the query,
which the per-check limit does not count (`cvc5BackstopMs`, `fileRunWallClockMs`): a backstop
against a cvc5 that overruns its per-check limits. A run that asks one check, and any other
solver, gets none. An explicit `solverWallClockLimit` is the limit. -/

#guard SMT.cvc5BackstopMs 1000 == 12000
#guard SMT.cvc5BackstopMs 10000 == 30000
#guard SMT.cvc5BackstopMs 30000 == 90000
-- The backstop grows with the query file: 6 s per started megabyte, so an 18 MB file under a 1 s
-- limit, which cvc5 1.3.4 answers in about 27 s, gets 12 s + 108 s = 120 s. An explicit
-- `solverWallClockLimit` does not grow; no limit stays none.
#guard Imperative.SMT.wallClockForSize 12000 (SMT.cvc5ReadMsPerMB VerifyOptions.default) 18000000 ==
  120000
#guard Imperative.SMT.wallClockForSize 12000 2000 1 == 14000
#guard Imperative.SMT.wallClockForSize 0 2000 18000000 == 0
#guard SMT.cvc5ReadMsPerMB { VerifyOptions.default with solverWallClockLimit := 2500 } == 0

#guard SMT.fileRunWallClockMs VerifyOptions.default true ==
  SMT.cvc5BackstopMs (VerifyOptions.default.solverTimeout * 1000)
#guard SMT.fileRunWallClockMs { VerifyOptions.default with solverTimeout := 1 } true == 12000
#guard SMT.fileRunWallClockMs VerifyOptions.default false == 0
-- A smaller `tlimit-per` the user sets leaves the cap at twice `solverTimeout`.
#guard SMT.fileRunWallClockMs (withTlimitPer "500") true == 12000
#guard SMT.fileRunWallClockMs { VerifyOptions.default with solverTimeout := 0 } true == 0
#guard SMT.fileRunWallClockMs { VerifyOptions.default with solverWallClockLimit := 2500 } false ==
  2500
#guard SMT.fileRunWallClockMs { VerifyOptions.default with solver := "z3" } true == 0
#guard SMT.fileRunWallClockMs { VerifyOptions.default with solver := "/opt/bin/cvc5" } true ==
  SMT.fileRunWallClockMs VerifyOptions.default true
-- The incompleteness retry asks one check and gets the backstop of its own limit; with no
-- retry there is none.
#guard SMT.retryWallClockMs VerifyOptions.default == 0
#guard SMT.retryWallClockMs
    { VerifyOptions.default with cvc5RetryFullSaturateQuant := true, cvc5RetryTimeout := 30 } ==
  90000
#guard SMT.retryWallClockMs
    { VerifyOptions.default with cvc5RetryFullSaturateQuant := true, solverTimeout := 2 } == 14000
#guard SMT.retryWallClockMs
    { VerifyOptions.default with
        cvc5RetryFullSaturateQuant := true, solverWallClockLimit := 2500 } ==
  2500

private abbrev Parsed := Except Imperative.SMT.SolverError
  (Imperative.SMT.Result String × Imperative.SMT.Result String)

-- An `unknown` on the last check asked, for `timeout`, is a timeout; one for another reason, or
-- with no reason, is not.
#guard Imperative.SMT.ranToLimit 1000 (some "timeout") true
  (.ok (.unknown none, .unknown none) : Parsed)
#guard !Imperative.SMT.ranToLimit 1000 (some "incomplete") true
  (.ok (.unknown none, .unknown none) : Parsed)
#guard !Imperative.SMT.ranToLimit 1000 none true (.ok (.unknown none, .unknown none) : Parsed)
-- With only the satisfiability check asked, its `unknown` is the one read.
#guard Imperative.SMT.ranToLimit 1000 (some "timeout") false
  (.ok (.unknown none, .unknown none) : Parsed)
#guard !Imperative.SMT.ranToLimit 1000 (some "timeout") false
  (.ok (.sat [], .unknown none) : Parsed)
-- A validity verdict stands, whatever the satisfiability check said.
#guard !Imperative.SMT.ranToLimit 1000 (some "timeout") true (.ok (.unknown none, .unsat) : Parsed)
#guard !Imperative.SMT.ranToLimit 1000 (some "timeout") true
  (.ok (.unknown none, .sat []) : Parsed)
-- Without a limit of ours, as under a smaller user `tlimit-per`, nothing is a timeout.
#guard !Imperative.SMT.ranToLimit 0 (some "timeout") true
  (.ok (.unsat, .unknown none) : Parsed)

-- The reason is the last reply of the run, the one about the last check: a quick validity
-- `unknown` for incompleteness after a satisfiability check that timed out is not a timeout.
#guard Imperative.SMT.lastReasonUnknown
    "unknown\n(:reason-unknown timeout)\nunknown\n((x 1))\n(:reason-unknown incomplete)\n" ==
  some "incomplete"
#guard Imperative.SMT.lastReasonUnknown "unknown\n((x 1))\n(:reason-unknown timeout)\n" ==
  some "timeout"
-- After an answer other than `unknown`, cvc5 replies with an error: no reason.
#guard Imperative.SMT.lastReasonUnknown
    ("unknown\n(:reason-unknown timeout)\nunsat\n" ++
      "(error \"Can't get-info :reason-unknown when the last result wasn't unknown!\")\n") ==
  none
-- A query that asks no reason has none.
#guard Imperative.SMT.lastReasonUnknown "unknown\n((x 1))\n" == none
-- The replies to `(get-info :reason-unknown)` between and after the checks are skipped, so each
-- check's answer stays at its own position: here cvc5's error after a `sat`, then a reason after
-- an `unknown`.
private def answersOf (out : String) :
    Option (Option Strata.SMT.Decision × Option Strata.SMT.Decision) :=
  (Imperative.SMT.readSatAnswer out true).bind fun (s, rem) =>
    (Imperative.SMT.readValidityAnswer rem true).map fun v => (s.map (·.1), v.map (·.1))
#guard answersOf
    ("sat\n((x 1))\n" ++
      "(error \"Can't get-info :reason-unknown when the last result wasn't unknown!\")\n" ++
      "unknown\n((x 2))\n(:reason-unknown incomplete)\n") ==
  some (some .sat, some .unknown)
#guard answersOf "unknown\n(:reason-unknown timeout)\nunsat\n(error \"no model\")\n" ==
  some (some .unknown, some .unsat)
-- A two-check run stopped at its wall-clock limit after the first answer has no second one: the
-- output reads as no answers, and the stop's error line makes the run a timeout.
#guard answersOf "sat\n((x 1))\n(error \"Can't get-info :reason-unknown\")\n" == none
#guard match Imperative.SMT.failureOfMessage (Imperative.SMT.wallClockTimeoutLine 21000) with
  | .timeout _ => true
  | _ => false

-- The live solver reads an `unknown` as a timeout by its time: one that came at 95% of the limit.
#guard Strata.SMT.reachedLimit 1000 950 && !Strata.SMT.reachedLimit 1000 949 &&
  !Strata.SMT.reachedLimit 0 5000

/-- Positive cubes with `x³ + y³ = z³`, which cvc5's nonlinear arithmetic searches for without
    end, so its check runs to the per-check limit (`--tlimit-per`) and answers `unknown` there. -/
def cubesPgm : StrataDDM.Program :=
#strata
program Core;
procedure P() {
  var x : int; var y : int; var z : int;
  havoc x; havoc y; havoc z;
  assume (int.gt(x, 0) && int.gt(y, 0) && int.gt(z, 0));
  assert [no_cubes]: !(int.add(int.mul(int.mul(x, x), x), int.mul(int.mul(y, y), y)) ==
    int.mul(int.mul(z, z), z));
};
#end

/-- The label and outcome of each result of `cubesPgm` under a 1 s limit, one obligation at a
    time. -/
def cubesAtLimit : IO Unit := do
  let opts := { VerifyOptions.quiet with solverTimeout := 1 }
  for r in ← Strata.Core.verify cubesPgm (options := opts) do
    let timedOut := r.outcome matches .error (.solverTimeout _)
    IO.println s!"{r.obligation.label}: timeout {timedOut}"

/--
info:

Obligation no_cubes: Solver Timeout! the solver reached its time limit of 1000 ms on a check
no_cubes: timeout true
-/
#guard_msgs in
#eval cubesAtLimit

/-- The launch `incrementalLaunch` gives the solver `s` under default options. -/
def launchOf (s : String) : SMT.IncrementalLaunch :=
  SMT.incrementalLaunch { VerifyOptions.default with solver := s }

#guard (launchOf "cvc5").flags == #["--quiet", "--lang", "smt", "--incremental", "--produce-models",
  s!"--tlimit-per={VerifyOptions.default.solverTimeout * 1000}"]
#guard (launchOf "cvc5").timeLimitMs == VerifyOptions.default.solverTimeout * 1000
#guard (launchOf "/opt/bin/cvc5").flags == (launchOf "cvc5").flags
#guard (launchOf "/opt/bin/cvc5").timeLimitMs == (launchOf "cvc5").timeLimitMs
#guard (launchOf "/opt/bin/z3").flags == #[]

/-- An integer havocked before the failing assertion `must_be_42`. -/
def havocPgm : StrataDDM.Program :=
#strata
program Core;
procedure P() { var x : int; havoc x; assert [must_be_42]: (x == 42); };
#end

/-- Under `--incremental --cel-mode gating`, with the cvc5 found on the search path given by its
    path, each result's label, outcome and the size of its validity model. -/
def incrementalByPath : IO Unit := do
  let out ← IO.Process.output { cmd := "which", args := #["cvc5"] }
  let solver := out.stdout.trimAscii.toString
  let opts := { VerifyOptions.quiet with solver, incremental := true, celMode := .gating }
  for r in ← Strata.Core.verify havocPgm (options := opts) do
    let n := match r.outcome with
      | .ok { validityProperty := .sat m, .. } => some m.keys.length
      | _ => none
    IO.println s!"{r.obligation.label}: {r.formatOutcome} {n}"

/-- info: must_be_42: ❌ fail (some 1) -/
#guard_msgs in
#eval incrementalByPath

end Strata.SolverPathFlagsTest

end
