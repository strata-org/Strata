/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-! ## `Scripts/checkLeanImport.sh` fails on a violation

Runs the check on generated trees. The tree holds 6000 files under a
200-character directory name, about 1.3 MB of paths: more than the default
command line of GNU or BSD `xargs` and more than BSD's default 5000 arguments,
so a check that runs `grep` in batches must still report the one violation
among them. A violation under `.lake/`, where Lake keeps fetched dependencies,
is ignored.
-/

/-- The exit code of `Scripts/checkLeanImport.sh` run on `dir`. The script path
is relative, so the test runs from the package root, as `lake test` does. -/
def checkLeanImportExit (dir : System.FilePath) : IO UInt32 := do
  let out ← IO.Process.output {
    cmd := "sh"
    args := #["Scripts/checkLeanImport.sh", dir.toString]
  }
  return out.exitCode

#eval show IO Unit from IO.FS.withTempDir fun root => do
  let sub := root / String.ofList (List.replicate 200 'a')
  IO.FS.createDirAll sub
  for i in [0:6000] do
    IO.FS.writeFile (sub / s!"F{i}.lean") "import Strata\n"
  let lakeDir := root / ".lake" / "packages" / "dep"
  IO.FS.createDirAll lakeDir
  IO.FS.writeFile (lakeDir / "Dep.lean") "import Lean\n"
  let expect (what : String) (want : UInt32) : IO Unit := do
    let got ← checkLeanImportExit root
    unless got == want do
      throw (IO.userError s!"checkLeanImport.sh on {what}: exit code {got}, expected {want}")
  expect "a clean tree" 0
  IO.FS.writeFile (sub / "F3000.lean") "import Lean\n"
  expect "a tree with one violation" 1
