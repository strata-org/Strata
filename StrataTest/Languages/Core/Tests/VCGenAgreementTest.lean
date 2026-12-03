/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataTest.Languages.Core.Tests.EvalVerifyAgreementTest

/-! # The two VC generators agree on random programs

Two of `Core.verify`'s VC generators are symbolic evaluation (`--vcgen symbolic`) and
`--vcgen wp` (the phases `wpVCGenPhases` lists in `Verifier.lean`). Each verdict either one
gives must hold, so no assertion may be proved by one and refuted by the other. This file
checks that on the random programs of `RandomPrograms.lean`. An assertion for which a
generator produces no obligation is one it finds unreachable, and so proves; a refutation by
the other conflicts with it. A generator that throws, a program that does not type-check,
and an obligation with an error are problems too.

A program with a problem is shrunk and printed with its seed, as in
`EvalVerifyAgreementTest.lean`. The test checks 30 seeds, then seed 41 alone; `checkSeeds`
runs any range. -/

meta section

namespace Core.VCGenAgreementTest

open Core.RandomPrograms (generate)
open Core.EvalVerifyAgreementTest (Verdict verdicts Problem reportProblem)

/-- Counts over the programs checked. -/
public structure Stats where
  programs : Nat := 0
  /-- Assertions that have an obligation from at least one generator. -/
  assertions : Nat := 0
  /-- Assertions with an obligation from both generators and the same decided verdict. -/
  same : Nat := 0
  /-- Assertions with an obligation from one generator only. -/
  oneSided : Nat := 0
  problems : Nat := 0

/-- The sums of the counts of `s` and `t`. -/
def Stats.add (s t : Stats) : Stats where
  programs := s.programs + t.programs
  assertions := s.assertions + t.assertions
  same := s.same + t.same
  oneSided := s.oneSided + t.oneSided
  problems := s.problems + t.problems

/-- `v` as a word, or its error. -/
def describe : Verdict → String
  | .proved => "proved"
  | .refuted => "refuted"
  | .unknown => "unknown"
  | .error msg => s!"error ({msg})"

/-- Verify `program` with both VC generators and compare their verdicts; return the counts
    and the first problem, if any. -/
def check (program : Program) : IO (Stats × Option Problem) := do
  let stats : Stats := { programs := 1 }
  if let .error e := Core.typeCheck .quiet program then
    return (stats, some ⟨"does not type-check", e.message⟩)
  match ← verdicts program .symbolic with
  | .error e => return (stats, some ⟨"symbolic evaluation throws", e⟩)
  | .ok sym =>
  match ← verdicts program .wp with
  | .error e => return (stats, some ⟨"--vcgen wp throws", e⟩)
  | .ok wp =>
  let labels := (sym.toList.map (·.1) ++ wp.toList.map (·.1)).eraseDups
  let mut stats : Stats := { stats with assertions := labels.length }
  for l in labels do
    -- No obligation means the generator found the assertion unreachable: proved.
    let (s, w) := (sym[l]?.getD .proved, wp[l]?.getD .proved)
    if sym[l]?.isNone || wp[l]?.isNone then stats := { stats with oneSided := stats.oneSided + 1 }
    else if s == w && s != .unknown then stats := { stats with same := stats.same + 1 }
    let site := s!"assertion {l}: symbolic {describe s}, wp {describe w}"
    if s matches .error _ || w matches .error _ then
      return (stats, some ⟨"an obligation has an error", site⟩)
    if (s, w) matches (.proved, .refuted) | (.refuted, .proved) then
      return (stats, some ⟨"proved by one generator, refuted by the other", site⟩)
  return (stats, none)

/-- Check the programs of seeds `first`, …, `first + count - 1`. Print a line and the shrunk
    program for each problem, then the number of programs with a problem, or, with
    `verbose`, all the counts. -/
public def checkSeeds (first count : Nat) (verbose : Bool := false) : IO Stats := do
  let mut total : Stats := {}
  for seed in [first:first + count] do
    let prog := generate seed
    let (s, problem) ← check prog
    total := total.add s
    if let some p := problem then
      total := { total with problems := total.problems + 1 }
      reportProblem (fun q => return (← check q).2) seed prog p
  if verbose then
    IO.println s!"programs {total.programs}, assertions {total.assertions} (same verdict \
      {total.same}, an obligation from one generator only {total.oneSided})"
  let programs := if total.programs == 1 then "1 program" else s!"{total.programs} programs"
  IO.println s!"{programs}, {total.problems} with a problem"
  return total

/-! ## The test

Seeds 0 to 29: 30 programs, 238 assertions, of which 235 get the same verdict from both
generators and 3 an obligation from one only. The test also fails when the check is
vacuous: when it checks no assertion, or when fewer than half of the assertions have the same
verdict from both. -/

/-- info: 30 programs, 0 with a problem -/
#guard_msgs in
#eval do
  let s ← checkSeeds 0 30
  unless 0 < s.assertions && 2 * s.same ≥ s.assertions do
    throw (IO.userError s!"vacuous: {s.same} of {s.assertions} assertions with one verdict")

/-! Seed 41 is a regression check: its program once made `--vcgen wp` throw ("WP: no type
known for variable"), a throw that `WP.lean` still has. -/

/-- info: 1 program, 0 with a problem -/
#guard_msgs in
#eval do let _ ← checkSeeds 41 1

end Core.VCGenAgreementTest

end
