/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Lean.Environment

/-! # The fingerprint of the Strata declarations a Lean verification mode relies on

A Lean verification mode builds its certificate statements in the running binary and checks them
against an environment imported from `.olean` files (`Strata.LeanVCGen.loadEnv`). The two agree
only if the `.olean` files were built from the Strata sources of the binary. `envFingerprint`
hashes the declarations of the modules `fingerprintRoots` and the modules they import, without
the modules of the Lean toolchain, whose `.olean` files `checkOleanGithash` ties to the binary's
Lean build. The binary carries the fingerprint of the environment it was built against
(`Strata.LeanVCGen.builtFingerprint`), and `fingerprintMismatch?` compares it with the
fingerprint of the imported environment.

Key definitions: `fingerprintRoots`, `envFingerprint`, `fingerprintMismatch?`.
-/

public section

namespace Strata.LeanVCGen

open Lean

/-- The modules whose declarations, with those of the modules they import, make up the
certificates: the environment root of the Lean verification modes, which imports the
certificate statements `CompCert` and `StepCert`, the Core programs they are about, the
annotations of CFG bodies, and the tactics and lemmas that prove the certificates. -/
def fingerprintRoots : Array Name :=
  #[`Strata.Languages.Core.Monadic.LeanVCGen.Env]

/-- Whether `m` is a module of the Lean toolchain. -/
def isToolchainModule (m : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake].contains m.getRoot

/-- The hash of the declarations of the modules `fingerprintRoots` and of the modules they
import in `env`, directly or not, without the modules of the Lean toolchain: of each module's
name and, for each of its declarations, of its name, its type and its value, the modules taken
in the order of their names. The hashes of names and expressions are the structural hashes that
Lean stores with them, so the fingerprint takes one step per declaration. -/
def envFingerprint (env : Environment) : UInt64 := Id.run do
  let names := env.header.moduleNames
  let mut idx : Std.HashMap Name Nat := {}
  for (m, i) in names.zipIdx do
    idx := idx.insert m i
  let mut seen : Std.HashSet Name := {}
  let mut todo := fingerprintRoots.toList
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail
    if seen.contains m || isToolchainModule m then continue
    seen := seen.insert m
    if let some i := idx[m]? then
      todo := (env.header.moduleData[i]!.imports.toList.map (·.module)) ++ todo
  let mods := seen.toArray.qsort (·.toString < ·.toString)
  let mut h : UInt64 := 7
  for m in mods do
    h := mixHash h (hash m)
    if let some i := idx[m]? then
      for c in env.header.moduleData[i]!.constants do
        let v := (c.value? (allowOpaque := true)).map (·.hash) |>.getD 0
        h := mixHash h (mixHash (hash c.name) (mixHash c.type.hash v))
  return h

/-- The error refusing an environment whose fingerprint `loaded` is not the fingerprint `built`
of the environment the binary was built against, and `none` when they are equal. -/
def fingerprintMismatch? (built loaded : UInt64) : Option String :=
  if built == loaded then none
  else some s!"the Strata .olean files were not built from the Strata sources of this binary \
    (fingerprint {loaded} of the .olean files, {built} of the binary); rebuild the binary with \
    `lake build <executable>` in the Lake workspace whose .olean files LEAN_PATH names, which \
    builds the .olean files and the binary from the same sources"

end Strata.LeanVCGen

end
