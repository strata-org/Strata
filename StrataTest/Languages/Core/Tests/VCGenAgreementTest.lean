/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataTest.Languages.Core.Tests.EvalVerifyAgreementTest
public meta import Strata.Transform.StructuredToUnstructured
public meta import Strata.Languages.Core.ProgramFact

/-! # The VC generators agree on random programs

`Core.verify` has three VC generators: symbolic evaluation (`--vcgen symbolic`); `--vcgen
wp` (the phases `wpVCGenPhases` lists in `Verifier.lean`); and `--vcgen symexec` (symbolic
execution by the path explorer, `Strata/Languages/Core/PathExplorer.lean`), which merges
paths (`symexec:merged`, its default) or not (`symexec:per-path`) and also analyzes acyclic
CFG bodies. Each verdict any of them gives must hold, so no assertion may be proved by one
and refuted by another. This file checks that on the random programs of
`RandomPrograms.lean`, comparing each other generator with symbolic evaluation
(`Generator`); `--vcgen symexec` runs both on the structured bodies and on programs with
unique local names lowered to CFGs
(`StructuredToUnstructured.structuredToUnstructuredDecl`).

An assertion for which a generator produces no obligation is one it finds unreachable, and
so proves; a refutation by the other conflicts with it. A generator that throws, a program
that does not type-check (before or after lowering), and an obligation with an error are
problems too; and, when a comparison asks for it (`weaker`), a proof by the generator under
test that the base does not match.

A program with a problem is shrunk and printed with its seed, as in
`EvalVerifyAgreementTest.lean`. The tests check 30 seeds with `--vcgen wp`, then seed 41
alone, and five seeds per `--vcgen symexec` configuration; `checkSeeds`
runs any range. -/

meta section

namespace Core.VCGenAgreementTest

open Core.RandomPrograms (generate)
open Core.EvalVerifyAgreementTest (Verdict verdicts Problem reportProblem runConcrete inputs)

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

/-- A VC generator to compare with another, as `Core.verify`'s options select it. -/
public structure Generator where
  /-- The generator's name in messages, as the command line selects it. -/
  name : String
  /-- The generator, with its merge mode for `--vcgen symexec` (`.symexec mode`). -/
  vcgen : Core.VCGenMode
  /-- Whether to lower every structured body to a CFG
      (`StructuredToUnstructured.structuredToUnstructuredDecl`) for this generator only;
      symbolic evaluation analyzes only structured bodies. -/
  lower : Bool := false

/-- Symbolic evaluation (`--vcgen symbolic`), with which `check` compares the others unless
    told otherwise. -/
public def Generator.symbolic : Generator := { name := "symbolic evaluation", vcgen := .symbolic }

/-- `--vcgen wp`. -/
public def Generator.wp : Generator := { name := "--vcgen wp", vcgen := .wp }

/-- `--vcgen symexec` in merge mode `mode`, named as the command line names the mode
    (`per-path`, `merged`, `merge-above:n`), on the bodies lowered to CFGs if `lower` is set. -/
public def Generator.symexec (mode : Core.MergeMode) (lower : Bool := false) : Generator where
  name := s!"--vcgen symexec:{match mode with
    | .never => "per-path" | .always => "merged" | .pathsAbove n => s!"merge-above:{n}"}\
    {if lower then " on CFGs" else ""}"
  vcgen := .symexec mode
  lower := lower

/-- Whether every structured body of `program` declares each local at most once, as the
    lowering to CFGs requires: the pipeline's own check of the fact `uniqueInits`. -/
def uniqueInits (program : Program) : Bool :=
  (ProgramFact.uniqueInits.check?.getD fun _ => true) program

/-- `program` with every nonempty structured body lowered to a CFG by the verifier's own
    per-declaration step, `StructuredToUnstructured.structuredToUnstructuredDecl`, with its
    shape checks; its message says why a body is refused. -/
def lowerBodies (program : Program) : Except Strata.Message Program := do
  let decls ← program.decls.mapM StructuredToUnstructured.structuredToUnstructuredDecl
  return { program with decls := decls.map (·.1) }

mutual
/-- `s` with the condition of the assertion labeled `l` replaced by `false`. -/
def falsifyStmt (l : String) : Statement → Statement
  | .cmd (.cmd (.assert l' e md)) =>
    .cmd (.cmd (.assert l' (if l' == l then .boolConst RandomPrograms.loc false else e) md))
  | .block label b md => .block label (falsify l b) md
  | .ite c t f md => .ite c (falsify l t) (falsify l f) md
  | .loop g m i b md => .loop g m i (falsify l b) md
  | s => s

/-- `ss` with the condition of the assertion labeled `l` replaced by `false`. -/
def falsify (l : String) : List Statement → List Statement
  | [] => []
  | s :: ss => falsifyStmt l s :: falsify l ss
end

/-- `g` with the condition of the assertion labeled `l` replaced by `false`. -/
def falsifyCFG (l : String) (g : DetCFG) : DetCFG :=
  { g with blocks := g.blocks.map fun (k, b) => (k, { b with cmds := b.cmds.map fun
    | .cmd (.assert l' e md) =>
      .cmd (.assert l' (if l' == l then .boolConst RandomPrograms.loc false else e) md)
    | c => c }) }

/-- Whether a concrete run of a procedure of `program`, structured or CFG, on one of `runs`
    random inputs per procedure, reaches the assertion labeled `l`: with its condition made
    `false`, the run finds it false. -/
public def reaches (program : Program) (l : String) (runs : Nat := 5) : Bool := Id.run do
  for d in program.decls do
    let .proc proc _ := d | continue
    let falsified : Option Procedure.Body := match proc.body with
      | .structured body opq => some (.structured (falsify l body) opq)
      | .cfg g opq => some (.cfg (falsifyCFG l g) opq)
      | _ => none
    let some body := falsified | continue
    let proc := { proc with body }
    for j in [0:runs] do
      let .ok ins := inputs (hash (l, proc.header.name.name, j)).toNat proc.header.inputs
        | continue
      if (runConcrete proc ins).1.contains l then return true
  return false

/-- Whether `gen`'s verdict is a proof and `base`'s is not. -/
def provesMore (base gen : Verdict) : Bool := gen == .proved && base != .proved

#guard provesMore .unknown .proved && provesMore .refuted .proved
#guard !provesMore .proved .proved && !provesMore .unknown .unknown && !provesMore .proved .unknown

/-- The kind of problem, if any, with the verdicts `b` of `base` and `o` of `gen` on one
    assertion, each `none` when that generator gives it no obligation and so proves it: an
    obligation with an error, a proof against a refutation, or, with `weaker`, a proof by `gen`
    that `base` does not match (`provesMore`). -/
def verdictProblem (weaker : Bool) (base gen : String) (b o : Option Verdict) :
    Option String :=
  let (b, o) := (b.getD .proved, o.getD .proved)
  if b matches .error _ || o matches .error _ then some "an obligation has an error"
  else if (b, o) matches (.proved, .refuted) | (.refuted, .proved) then
    some "proved by one generator, refuted by the other"
  else if weaker && provesMore b o then some s!"proved by {gen}, not by {base}"
  else none

-- With `weaker`, `gen` giving no obligation where `base` says unknown is a problem; `base`
-- giving none where `gen` says unknown is not.
#guard verdictProblem true "per-path" "merged" (some .unknown) none ==
  some "proved by merged, not by per-path"
#guard verdictProblem true "per-path" "merged" none (some .unknown) == none
#guard verdictProblem false "per-path" "merged" (some .unknown) none == none
#guard verdictProblem false "b" "g" none (some .refuted) ==
  some "proved by one generator, refuted by the other"
#guard verdictProblem false "b" "g" (some (.error "x")) (some .proved) ==
  some "an obligation has an error"

/-- The solver limit, in seconds, of the second try of `base` on a program where `gen` proves
    what `base` leaves unknown (`compare`, with `weaker`): six times the default of 10. -/
def recheckTimeout : Nat := 60

/-- Verify `program` with `base` (by default, symbolic evaluation) and with `gen`, and
    compare their verdicts; return the counts, and either the first problem or both verdict
    maps (`base`'s first). `base` gets the program as it is; `gen` gets it lowered to CFGs if
    it lowers. With `weaker`, `gen` must also prove nothing that `base` does not prove
    (`provesMore`), as when `gen` states the same facts in a larger form; where `base` leaves
    such an assertion unknown, `base` tries the program once more with a longer solver limit
    (`recheckTimeout`), so that only a solver that does better on the larger form even then
    is reported too. -/
public def compare (gen : Generator) (program : Program) (base : Generator := .symbolic)
    (weaker : Bool := false) :
    IO (Stats × Except Problem (Std.HashMap String Verdict × Std.HashMap String Verdict)) := do
  let stats : Stats := { programs := 1 }
  if let .error e := Core.typeCheck .quiet program then
    return (stats, .error ⟨"does not type-check", e.message⟩)
  -- The generator gives unique local names when asked (`uniqueLocals`), and shrinking keeps
  -- them unique, so this checks the generator.
  if gen.lower && !uniqueInits program then
    return (stats, .error ⟨"the generator declares a local twice", ""⟩)
  match (if gen.lower then lowerBodies program else .ok program) with
  | .error e => return (stats, .error ⟨"does not lower to CFGs", e.message⟩)
  | .ok second =>
  if gen.lower then
    if let .error e := Core.typeCheck .quiet second then
      return (stats, .error ⟨"lowered to CFGs, does not type-check", e.message⟩)
  match ← verdicts program base.vcgen with
  | .error e => return (stats, .error ⟨s!"{base.name} throws", e⟩)
  | .ok baseVs =>
  match ← verdicts second gen.vcgen with
  | .error e => return (stats, .error ⟨s!"{gen.name} throws", e⟩)
  | .ok other =>
  let labels := (baseVs.toList.map (·.1) ++ other.toList.map (·.1)).eraseDups
  let mut stats : Stats := { stats with assertions := labels.length }
  for l in labels do
    -- No obligation means the generator found the assertion unreachable: proved.
    let (b, o) := (baseVs[l]?.getD .proved, other[l]?.getD .proved)
    if baseVs[l]?.isNone || other[l]?.isNone then
      stats := { stats with oneSided := stats.oneSided + 1 }
      -- A generator gives no obligation only for an assertion no run reaches.
      if reaches program l then
        let missing := if baseVs[l]?.isNone then base.name else gen.name
        return (stats, .error ⟨"a reached assertion has no obligation",
          s!"assertion {l}: no obligation from {missing}"⟩)
    else if b == o && b != .unknown then stats := { stats with same := stats.same + 1 }
    let site := s!"assertion {l}: {base.name} {describe b}, {gen.name} {describe o}"
    if let some kind := verdictProblem weaker base.name gen.name baseVs[l]? other[l]? then
      -- `base` leaving unknown what `gen` proves may be a solver limit hit on a loaded
      -- machine: report it only if `base` still does not prove it with `recheckTimeout`.
      if b == .unknown && o == .proved then
        if let .ok vs := ← verdicts program base.vcgen (solverTimeout := recheckTimeout) then
          if vs[l]? == some .proved then continue
      return (stats, .error ⟨kind, site⟩)
  return (stats, .ok (baseVs, other))

/-- `compare`, with only the counts and the first problem, if any. -/
public def check (gen : Generator) (program : Program) (base : Generator := .symbolic)
    (weaker : Bool := false) : IO (Stats × Option Problem) := do
  let (s, r) ← compare gen program base weaker
  return (s, match r with | .error p => some p | .ok _ => none)

/-- Check `gen` against symbolic evaluation on the programs of seeds `first`, …,
    `first + count - 1` (with unique local names if `gen` lowers them). Print a line and the
    shrunk program for each problem, then the number of programs with a problem, or, with
    `verbose`, all the counts. -/
public def checkSeeds (gen : Generator) (first count : Nat) (verbose : Bool := false) :
    IO Stats := do
  let mut total : Stats := {}
  for seed in [first:first + count] do
    let prog := generate seed (uniqueLocals := gen.lower)
    let (s, problem) ← check gen prog
    total := total.add s
    if let some p := problem then
      total := { total with problems := total.problems + 1 }
      reportProblem (fun q => return (← check gen q).2) seed prog p
  if verbose then
    IO.println s!"programs {total.programs}, assertions {total.assertions} (same verdict \
      {total.same}, an obligation from one generator only {total.oneSided})"
  let programs := if total.programs == 1 then "1 program" else s!"{total.programs} programs"
  IO.println s!"{gen.name}: {programs}, {total.problems} with a problem"
  return total

/-! ## The tests

Each test also fails when the check is vacuous: when it checks no assertion, or when fewer
than half of the assertions have the same verdict from both generators.

`--vcgen wp`, seeds 0 to 29, with its counts pinned, so that a change in how many assertions
either generator drops shows. -/

/-- Check `gen` on seeds `0`, …, `count - 1`, and fail if the check is vacuous; with
    `verbose`, print the counts too. -/
public def test (gen : Generator) (count : Nat) (verbose : Bool := false) : IO Unit := do
  let s ← checkSeeds gen 0 count verbose
  unless 0 < s.assertions && 2 * s.same ≥ s.assertions do
    throw (IO.userError s!"vacuous: {s.same} of {s.assertions} assertions with one verdict")

/--
info: programs 30, assertions 251 (same verdict 251, an obligation from one generator only 0)
--vcgen wp: 30 programs, 0 with a problem
-/
#guard_msgs in
#eval test .wp 30 (verbose := true)

/-! Seed 41 is a regression check: its program once made `--vcgen wp` throw ("WP: no type
known for variable"), a throw that `WP.lean` still has. -/

/-- info: --vcgen wp: 1 program, 0 with a problem -/
#guard_msgs in
#eval do let _ ← checkSeeds .wp 41 1

/-! `--vcgen symexec`, merged (its default) and per-path, on structured bodies and on
programs with unique local names (which the lowering needs) lowered to acyclic CFGs, five
seeds each; `StrataTestExtra/Languages/Core/VCGenAgreementSweep.lean` checks more seeds, in
a test that `lake build` skips and `lake test` runs (as every release build does). Symbolic
execution also states a check that no path reaches, as a block of its own, and symbolic
evaluation states none, so some assertions get an obligation from one generator only; the
tests pin those counts, so that a change in how many assertions either generator drops
shows.

The seeds of the tests on CFGs stop below 41 on purpose: the programs of seeds 41, 116, 179,
… lower to CFGs that `Core.typeCheck` refuses (dead code after an `exit` to an outer block
gets a block of its own, which no path reaches and which writes a local it does not
declare), so a wider range fails on the lowering, not on `--vcgen symexec`. -/

/--
info: programs 5, assertions 36 (same verdict 36, an obligation from one generator only 0)
--vcgen symexec:merged: 5 programs, 0 with a problem
programs 5, assertions 36 (same verdict 36, an obligation from one generator only 0)
--vcgen symexec:per-path: 5 programs, 0 with a problem
programs 5, assertions 36 (same verdict 35, an obligation from one generator only 1)
--vcgen symexec:merged on CFGs: 5 programs, 0 with a problem
programs 5, assertions 36 (same verdict 35, an obligation from one generator only 1)
--vcgen symexec:per-path on CFGs: 5 programs, 0 with a problem
-/
#guard_msgs in
#eval do
  test (.symexec .always) 5 (verbose := true)
  test (.symexec .never) 5 (verbose := true)
  test (.symexec .always (lower := true)) 5 (verbose := true)
  test (.symexec .never (lower := true)) 5 (verbose := true)

end Core.VCGenAgreementTest

end
