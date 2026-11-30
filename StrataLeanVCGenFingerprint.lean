/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.Fingerprint
meta import Strata.Languages.Core.Monadic.LeanVCGen.Fingerprint

/-! # The fingerprint of the environment a binary is built against

`builtFingerprint` is the fingerprint (`envFingerprint`) of the environment of the modules
`fingerprintRoots`, computed when this module is compiled, from the `.olean` files of the build
the binary is linked from. `Strata.LeanVCGen.loadEnv` refuses an imported environment with
another fingerprint.

The module imports no Strata declaration. Its library `StrataLeanVCGenFingerprint` (in
`lakefile.toml`) builds the `.olean` files of the modules `fingerprintRoots` imports before it,
through `Strata.Languages.Core.Monadic.LeanVCGen.EnvClosure`, and rebuilds it whenever one of
their files changes, private declarations included. The module lies outside the root `Strata`, so
that no other library can build it.

Key definitions: `builtFingerprint`.
-/

public section

namespace Strata.LeanVCGen

open Lean

/-- The fingerprint (`envFingerprint`) of the environment of the modules `fingerprintRoots`,
imported from their `.olean` files when the term is elaborated. -/
syntax (name := builtFingerprintElab) "built_fingerprint%" : term

/-- Elaborates `built_fingerprint%`. -/
@[term_elab builtFingerprintElab]
meta def elabBuiltFingerprint : Elab.Term.TermElab := fun _ _ => do
  let env ← importModules (fingerprintRoots.map ({ module := · })) {}
  return toExpr (envFingerprint env)

/-- The fingerprint (`envFingerprint`) of the environment this binary was built against. -/
def builtFingerprint : UInt64 := built_fingerprint%

end Strata.LeanVCGen

end
