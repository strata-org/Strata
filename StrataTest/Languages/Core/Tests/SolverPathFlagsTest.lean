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
`unknown` from a run that lasted that long is a timeout (`Imperative.SMT.ranToLimit`). -/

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
-- Another solver's options are passed as given.
#guard SMT.fileSolverOptions { withTlimitPer "3000" with solver := "z3" } ==
  #[("tlimit-per", "3000")]

private abbrev Parsed := Except Imperative.SMT.SolverError
  (Imperative.SMT.Result String × Imperative.SMT.Result String)

-- An `unknown` on the last check asked, from a run that lasted the limit, is a timeout; one
-- before the limit is not.
#guard Imperative.SMT.ranToLimit 1000 990 true (.ok (.unknown none, .unknown none) : Parsed)
#guard !Imperative.SMT.ranToLimit 1000 900 true (.ok (.unknown none, .unknown none) : Parsed)
-- With only the satisfiability check asked, its `unknown` is the one read.
#guard Imperative.SMT.ranToLimit 1000 1200 false (.ok (.unknown none, .unknown none) : Parsed)
#guard !Imperative.SMT.ranToLimit 1000 1200 false (.ok (.sat [], .unknown none) : Parsed)
-- A validity verdict stands, whatever the satisfiability check said and however long the run.
#guard !Imperative.SMT.ranToLimit 1000 1200 true (.ok (.unknown none, .unsat) : Parsed)
#guard !Imperative.SMT.ranToLimit 1000 1200 true (.ok (.unknown none, .sat []) : Parsed)
-- Without a limit nothing is a timeout.
#guard !Imperative.SMT.ranToLimit 0 5000 true (.ok (.unsat, .unknown none) : Parsed)
-- The live solver reads its answers by the same rule.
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
  let opts := { VerifyOptions.quiet with solver, incremental := true, celMode := some .gating }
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
