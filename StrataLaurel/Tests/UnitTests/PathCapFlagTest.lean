/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Implementation.CliOptions

/-! # `--path-cap` on the Laurel command line

A Laurel run executes the default order of the Core pipeline, so its options are checked as
`strata verify` checks a run of the default order (`checkVCGenFlags`): under the default
`--vcgen wp`, which runs no symbolic evaluation, a path cap has no effect, and the command warns
and runs; under `--vcgen symbolic` the cap is read and there is no warning. -/

namespace Strata.Laurel.PathCapFlagTest

open Strata.Cli

/-- What parsing these flags as a Laurel verification command prints on standard error, and the
    path cap of the options it returns. -/
private def parsed (flags : List (String × String)) : IO Unit := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  let (err, opts) ← IO.FS.withIsolatedStreams (isolateStderr := true)
    (parseLaurelVerifyOptions pflags)
  IO.println s!"stderr: [{err.trimAscii}]"
  IO.println s!"pathCap: {opts.verifyOptions.pathCap}"

/--
info: stderr: [warning: --path-cap has no effect under --vcgen wp; add --vcgen symbolic to bound symbolic evaluation's paths]
pathCap: (some 5)
-/
#guard_msgs in
#eval parsed [("path-cap", "5")]

/--
info: stderr: []
pathCap: (some 5)
-/
#guard_msgs in
#eval parsed [("vcgen", "symbolic"), ("path-cap", "5")]

end Strata.Laurel.PathCapFlagTest
