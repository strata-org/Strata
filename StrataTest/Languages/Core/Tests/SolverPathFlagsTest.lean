/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # Flags of a solver given by path

A cvc5 given by path gets `--produce-models` and no other flag, so that its `sat` results carry
the model the counterexample lift reads; the bare name `cvc5` keeps its time limit. A z3 given by
path gets no flag, as on mainline. Under `--incremental` (`incrementalLaunch`) a cvc5 given by
path gets the flags that run it on a live session and `--produce-models`, and no time limit; a
z3 given by path gets no flag. Under `--incremental --cel-mode gating` a failing assertion
checked by a cvc5 given by path is `❌ fail`, with a model. -/

namespace Strata.SolverPathFlagsTest
open _root_.Core

/-- The flags `getSolverFlags` gives the solver `s` under default options. -/
def flagsOf (s : String) : Array String :=
  SMT.getSolverFlags { VerifyOptions.default with solver := s }

#guard flagsOf "/tmp/cvc5-Linux-x86_64-static/bin/cvc5" == #["--produce-models"]
#guard flagsOf "./cvc5" == #["--produce-models"]
#guard flagsOf "/usr/bin/z3" == #[]
#guard flagsOf "/usr/bin/cvc5-wrapper" == #[]
#guard (flagsOf "cvc5").contains "--produce-models"
#guard (flagsOf "cvc5").any (·.startsWith "--tlimit=")
#guard (flagsOf "z3").any (·.startsWith "-T:")

/-- The launch `incrementalLaunch` gives the solver `s` under default options. -/
def launchOf (s : String) : SMT.IncrementalLaunch :=
  SMT.incrementalLaunch { VerifyOptions.default with solver := s }

#guard (launchOf "/opt/bin/cvc5").flags ==
  #["--quiet", "--lang", "smt", "--incremental", "--produce-models"]
#guard (launchOf "/opt/bin/cvc5").timeLimitMs == 0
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
