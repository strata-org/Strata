/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Implementation.CliOptions

/-! # Laurel refuses the Lean verification modes

`laurelVCGenIssues` refuses `--vcgen lean-comp` and `--vcgen lean-step` with a user error at
option checking, and accepts the SMT modes. -/

open Strata

/-- info: [--vcgen lean-comp is not supported for Laurel programs: the Lean verification modes verify Core programs only (`verify` on a .core.st file). Use --vcgen symbolic or --vcgen wp.] -/
#guard_msgs in
#eval IO.println (laurelVCGenIssues { Core.VerifyOptions.quiet with vcgen := .leanComp })

/-- info: [--vcgen lean-step is not supported for Laurel programs: the Lean verification modes verify Core programs only (`verify` on a .core.st file). Use --vcgen symbolic or --vcgen wp.] -/
#guard_msgs in
#eval IO.println (laurelVCGenIssues { Core.VerifyOptions.quiet with vcgen := .leanStep })

#guard laurelVCGenIssues { Core.VerifyOptions.quiet with vcgen := .wp } == []
#guard laurelVCGenIssues { Core.VerifyOptions.quiet with vcgen := .symbolic } == []
