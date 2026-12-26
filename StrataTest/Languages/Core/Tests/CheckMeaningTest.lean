/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # A `check` is checked and never assumed after it

`check [a]: x > 0; check [b]: x > 0` reports both `a` and `b` failing: `b` does not assume `a`.
Every VC generator gives that verdict. The same program written with `assert` gives the same
verdicts, since `assert` and `check` have the same meaning. The Lean modes (`lean-comp`,
`lean-step`) prove neither line, and say so, in the golden of `LeanVCGenCheckMeaning.core.st`
that `StrataTestExtra/Languages/Core/LeanVCGenGoldens.lean` runs. -/

namespace Strata.CheckMeaningTest

open _root_.Core

/-- Two check-only assertions of the same condition, neither implied by anything before it. -/
private def checks :=
#strata
program Core;
procedure P(x : int)
{
  check [a]: int.gt(x, 0);
  check [b]: int.gt(x, 0);
};
#end

/-- `checks` written with `assert`. -/
private def asserts :=
#strata
program Core;
procedure P(x : int)
{
  assert [a]: int.gt(x, 0);
  assert [b]: int.gt(x, 0);
};
#end

/-- The verdict of each assertion of `pgm` under each VC generator. -/
private def run (pgm : StrataDDM.Program) : IO Unit := do
  for v in [Core.VCGenMode.wp, .symbolic, .symexec .never, .symexec .always, .usp, .uwp] do
    let opts := { VerifyOptions.quiet with vcgen := v }
    for r in ← Core.verify pgm (options := opts) do
      IO.println s!"{repr v} {r.obligation.label}: {r.formatOutcome}"

/--
info: Core.VCGenMode.wp a: ❌ fail
Core.VCGenMode.wp b: ❌ fail
Core.VCGenMode.symbolic a: ❌ fail
Core.VCGenMode.symbolic b: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) b: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) b: ❌ fail
Core.VCGenMode.usp a: ❌ fail
Core.VCGenMode.usp b: ❌ fail
Core.VCGenMode.uwp a: ❌ fail
Core.VCGenMode.uwp b: ❌ fail
-/
#guard_msgs in
#eval run checks

/--
info: Core.VCGenMode.wp a: ❌ fail
Core.VCGenMode.wp b: ❌ fail
Core.VCGenMode.symbolic a: ❌ fail
Core.VCGenMode.symbolic b: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.never) b: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) a: ❌ fail
Core.VCGenMode.symexec (Core.MergeMode.always) b: ❌ fail
Core.VCGenMode.usp a: ❌ fail
Core.VCGenMode.usp b: ❌ fail
Core.VCGenMode.uwp a: ❌ fail
Core.VCGenMode.uwp b: ❌ fail
-/
#guard_msgs in
#eval run asserts

end Strata.CheckMeaningTest
