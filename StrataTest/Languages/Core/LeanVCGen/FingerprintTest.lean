/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic.LeanVCGen.Env
import Strata.Languages.Core.Monadic.LeanVCGen.Runtime

/-! # The interpreter probe and the fingerprint check of the Lean verification modes

`interpreterIssue?` accepts a process that can run the interpreter, as `lean` can.
`fingerprintMismatch?` refuses a loaded environment whose fingerprint differs from the one the
binary was built against, and accepts an equal one. The environment of this file, which imports
the `.olean` files of the build, has the fingerprint `builtFingerprint`.
-/

namespace Strata.LeanVCGen.FingerprintTest

open Lean Strata.LeanVCGen

/-- info: none -/
#guard_msgs in
#eval interpreterIssue?

/--
info: the Strata .olean files were not built from the Strata sources of this binary (fingerprint 2 of the .olean files, 1 of the binary); rebuild the binary with `lake build <executable>` in the Lake workspace whose .olean files LEAN_PATH names, which builds the .olean files and the binary from the same sources
-/
#guard_msgs in
#eval IO.println ((fingerprintMismatch? 1 2).getD "accepted")

#guard fingerprintMismatch? builtFingerprint builtFingerprint == none

#guard fingerprintMismatch? builtFingerprint (builtFingerprint + 1) |>.isSome

/-- info: true -/
#guard_msgs in
#eval do return envFingerprint (← getEnv) == builtFingerprint

end Strata.LeanVCGen.FingerprintTest
