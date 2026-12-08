/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Languages.Core.Tests.VCGenAgreementTest

/-! # `--vcgen symexec` against symbolic evaluation, on more seeds

`StrataTest/Languages/Core/Tests/VCGenAgreementTest.lean` checks five seeds per
configuration in every build; this file checks more. `lake build` skips it and `lake test`
runs it, as every release build does, uncached. Merged, seeds 0 to 29: 251 assertions, all
with the same verdict. Per-path, seeds 0 to 9: 92, all the same. On CFGs, merged: 251
assertions, 235 with the same verdict, 16 with an obligation from one generator only;
per-path: 92, 90, 2. The seeds on CFGs stop below 41, for the reason
`VCGenAgreementTest.lean` gives. -/

namespace Core.VCGenAgreementSweep

open Core.VCGenAgreementTest (test)

/--
info: --vcgen symexec:merged: 30 programs, 0 with a problem
--vcgen symexec:per-path: 10 programs, 0 with a problem
--vcgen symexec:merged on CFGs: 30 programs, 0 with a problem
--vcgen symexec:per-path on CFGs: 10 programs, 0 with a problem
-/
#guard_msgs in
#eval do
  test (.symexec .always) 30
  test (.symexec .never) 10
  test (.symexec .always (lower := true)) 30
  test (.symexec .never (lower := true)) 10

end Core.VCGenAgreementSweep
