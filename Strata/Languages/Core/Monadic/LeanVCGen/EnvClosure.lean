/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic.LeanVCGen.Env

/-! # Every module the environment root of the Lean verification modes imports

A file outside the module system, so that Lake builds every module that
`Strata.Languages.Core.Monadic.LeanVCGen.Env` imports, directly or not, through private imports
too, before it, and rebuilds it when any file of those modules changes, private declarations
included. The library `StrataLeanVCGenFingerprint` of the module `StrataLeanVCGenFingerprint`
needs it (in `lakefile.toml`), so that the fingerprint compiled into a binary is never stale. It
declares nothing.
-/
