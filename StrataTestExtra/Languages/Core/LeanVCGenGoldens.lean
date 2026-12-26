/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-! # The Lean verification modes of the compiled `strataLaurel`

For every golden `testdata/LeanVCGen/expected/<base>.vcgen-<mode>.expected` (next to this file),
runs the compiled `.lake/build/bin/strataLaurel verify --vcgen <mode> <base>.st` from
`testdata/LeanVCGen`, with the `LEAN_PATH` that `lake test` sets, and fails unless its output is the
golden, its standard error is empty, and its exit code is the one the golden's summary line gives
(`0` after `All … goals passed.`, the failed-goal code `2` otherwise, as the SMT pipelines exit on a
failed goal); with no wall-clock limit (the default of `--lean-timeout`), the output depends on the
heartbeat limits only. This checks the path the unit tests do not: the environment import and the
certificates inside the compiled binary. Also checks that a run whose setup is incomplete, with
`LEAN_PATH` unset or with no Lean toolchain, exits with the user-error code and a hint naming
`strataLaurel`. -/

/-- The bases and modes of the goldens of the Lean verification modes in `dir`. -/
def leanGoldens (dir : System.FilePath) : IO (List (String × String)) := do
  let names := (← dir.readDir).toList.map (·.fileName)
  return (names.filterMap fun n =>
    match n.splitOn ".vcgen-lean-" with
    | [base, rest] =>
      if rest.endsWith ".expected" then some (base, s!"lean-{rest.dropSuffix ".expected"}")
      else none
    | _ => none).mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))

/-- The directory of the programs of the goldens, relative to the package root. -/
def goldenDir : System.FilePath :=
  "StrataTestExtra" / "Languages" / "Core" / "testdata" / "LeanVCGen"

/-- Runs every golden, and throws when one output differs from its golden. -/
def checkLeanGoldens : IO Unit := do
  let root ← IO.currentDir
  let bin := root / ".lake" / "build" / "bin" / "strataLaurel"
  let goldens ← leanGoldens (root / goldenDir / "expected")
  if goldens.isEmpty then throw <| IO.userError "no .vcgen-lean-* goldens found"
  let mut failures := #[]
  for (base, mode) in goldens do
    let out ← IO.Process.output
      { cmd := bin.toString,
        args := #["verify", "--vcgen", mode, s!"{base}.st"],
        cwd := some (root / goldenDir) }
    let expected ←
      IO.FS.readFile (root / goldenDir / "expected" / s!"{base}.vcgen-{mode}.expected")
    let code : UInt32 := if (expected.splitOn "\nAll ").length > 1 then 0 else 2
    if out.stdout != expected || out.stderr != "" || out.exitCode != code then
      failures := failures.push
        s!"{base} --vcgen {mode} (exit {out.exitCode}, expected {code}):\n--- expected\n\
          {expected}--- got\n{out.stdout}--- stderr\n{out.stderr}"
  unless failures.isEmpty do
    throw <| IO.userError ("\n".intercalate failures.toList)
  IO.println s!"{goldens.length} Lean-mode goldens match."

#eval checkLeanGoldens

/-- Runs `strataLaurel verify --vcgen lean-comp` on the first golden's program with each
incomplete setup, and throws unless every run exits with the user-error code `1`, names why the
setup is incomplete and ends with the hint `lake env strataLaurel verify …`. -/
def checkSetupErrors : IO Unit := do
  let root ← IO.currentDir
  let bin := root / ".lake" / "build" / "bin" / "strataLaurel"
  let some (base, _) := (← leanGoldens (root / goldenDir / "expected")).head?
    | throw <| IO.userError "no .vcgen-lean-* goldens found"
  let setups := [("LEAN_PATH unset", #[("LEAN_PATH", none)], "LEAN_PATH is not set"),
    ("no toolchain", #[("LEAN_SYSROOT", none), ("PATH", some "/nonexistent")],
      "could not execute external process 'lean'")]
  for (name, env, reason) in setups do
    let out ← IO.Process.output
      { cmd := bin.toString, args := #["verify", "--vcgen", "lean-comp", s!"{base}.st"],
        cwd := some (root / goldenDir), env }
    let hint := "`lake env strataLaurel verify …`"
    unless out.exitCode == 1 && (out.stderr.splitOn reason).length > 1 &&
        (out.stderr.splitOn hint).length > 1 do
      throw <| IO.userError s!"{name}: exit {out.exitCode}, expected 1, '{reason}' and {hint}:\n\
        {out.stdout}{out.stderr}"
  IO.println s!"{setups.length} incomplete setups exit with the user-error code."

#eval checkSetupErrors
