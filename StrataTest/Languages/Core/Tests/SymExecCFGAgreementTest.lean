/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataTest.Languages.Core.Tests.RandomCFGs
public meta import StrataTest.Languages.Core.Tests.VCGenAgreementTest

/-! # `--vcgen symexec` on random acyclic CFG bodies

`Core.verify` analyzes CFG bodies only with `--vcgen symexec`, so symbolic evaluation
cannot be compared with it there. This file checks symbolic execution on the random CFG
bodies of `RandomCFGs.lean` against two other things instead:

* itself without merging: `symexec:merged` and `symexec:per-path` must not prove and refute
  the same assertion, neither may throw, and merged must prove nothing that per-path does not
  prove, since merging states the same facts in larger formulas (`VCGenAgreementTest`; a
  solver that does better on a merged formula would be reported too);
* concrete runs: an assertion that a run of `EvalM` on random inputs finds false must have an
  obligation from each mode, and neither mode may prove it (`EvalVerifyAgreementTest`).

A program with a problem is shrunk (`shrinksCFG`) and printed with its seed. -/

meta section

namespace Core.SymExecCFGAgreementTest

open Core.RandomCFGs (generateCFG shrinksCFG)
open Core.VCGenAgreementTest (Generator)
open Core.EvalVerifyAgreementTest (Problem reportProblem)

/-- Counts over the programs checked. -/
public structure Stats where
  programs : Nat := 0
  /-- Assertions with an obligation from at least one of the two modes. -/
  assertions : Nat := 0
  /-- Assertions with the same decided verdict (proved or refuted) from both modes. -/
  same : Nat := 0
  /-- Concrete runs, and those that found an assertion false. -/
  runs : Nat := 0
  failing : Nat := 0
  problems : Nat := 0

/-- Check `program`, of seed `seed`: compare the two merge modes, then run each procedure on
    `runs` random inputs against the verdicts of both; return the counts and the first
    problem, if any. -/
public def check (seed runs : Nat) (program : Program) : IO (Stats × Option Problem) := do
  let perPath : Generator := .symexec .never
  let merged : Generator := .symexec .always
  let (v, r) ← VCGenAgreementTest.compare merged program (base := perPath)
    (weaker := true)
  let stats : Stats := { programs := 1, assertions := v.assertions, same := v.same }
  match r with
  | .error p => return (stats, some p)
  | .ok (pv, mv) =>
  let (e, p) ← EvalVerifyAgreementTest.checkRuns [(perPath.name, pv), (merged.name, mv)] seed
    program runs
  return ({ stats with runs := e.runs, failing := e.failing }, p)

/-- Check the programs of seeds `first`, …, `first + count - 1`, each procedure on `runs`
    random inputs. Print a line and the shrunk program for each problem, then the number of
    programs with a problem, or, with `verbose`, all the counts. -/
public def checkSeeds (first count : Nat) (runs : Nat := 10) (verbose : Bool := false) :
    IO Stats := do
  let mut t : Stats := {}
  for seed in [first:first + count] do
    let prog := generateCFG seed
    let (s, problem) ← check seed runs prog
    t := { t with programs := t.programs + 1, assertions := t.assertions + s.assertions,
                  same := t.same + s.same, runs := t.runs + s.runs,
                  failing := t.failing + s.failing }
    if let some p := problem then
      t := { t with problems := t.problems + 1 }
      reportProblem (fun q => return (← check seed runs q).2) seed prog p (steps := shrinksCFG)
  if verbose then
    IO.println s!"programs {t.programs}, assertions {t.assertions} (same verdict {t.same}), \
      runs {t.runs} ({t.failing} find an assertion false)"
  IO.println s!"{t.programs} {if t.programs == 1 then "program" else "programs"}, \
    {t.problems} with a problem"
  return t

/-! ## The test

Seeds 0 to 49: 50 programs, 191 assertions, all with the same verdict from both modes; 890
concrete runs, of which 434 find an assertion false. The test also fails when the check is
vacuous: when fewer than half of the assertions get the same verdict, or no run finds an
assertion false. -/

/-- info: 50 programs, 0 with a problem -/
#guard_msgs in
#eval do
  let s ← checkSeeds 0 50
  unless 2 * s.same ≥ s.assertions && s.failing > 0 do
    throw (IO.userError s!"vacuous: {s.same} of {s.assertions} same, {s.failing} failing runs")

/-! `VCGenAgreementTest.reaches` runs CFG bodies, so the comparison of the two modes reports an
assertion of a CFG body that a run reaches and a mode gives no obligation. On seed 15, a run
reaches `a0`. -/
#guard VCGenAgreementTest.reaches (generateCFG 15) "a0"

/-! Seed 56 is a regression check: its program has a local declared in two blocks that merge,
the shape that `twoDecls` in `SymExecCFGTest.lean` pins in its smallest form. -/

/-- info: 1 program, 0 with a problem -/
#guard_msgs in
#eval do let _ ← checkSeeds 56 1

end Core.SymExecCFGAgreementTest

end
