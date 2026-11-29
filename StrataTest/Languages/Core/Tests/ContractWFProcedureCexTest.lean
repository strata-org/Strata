/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples under `--contract-wf procedure`

With `contractWF := .procedure`, precondition elimination checks a contract's
well-formedness in a generated procedure `P$$wf` placed before `P`. Under `--cel-mode
gating`, both vcgens, the failing well-formedness check of `P$$wf` is `❓ unknown`: precondition
elimination's input has no `P$$wf`, so no back-link carries its checks. With the default
`contractWF := .lemmas`, `--vcgen wp` confirms the same check (`❌ fail`). The failing assertion
of `P` is `❌ fail`. -/

meta section

namespace Strata.ContractWFProcedureCexTest

/-- A precondition dividing by `y` before the clause that makes `y` positive, so that its
    well-formedness check fails, and a failing assertion in the body. -/
private def wfPgm :=
#strata
program Core;
procedure P(y : int, x : int)
spec {
  requires [pos]: int.gt(int.safeDiv(10, y), 0);
  requires [ypos]: int.gt(y, 0);
}
{
  assert [two]: int.gt(x, 2);
};
#end

/-- The verdicts of `pgm` under `--cel-mode gating` with `contractWF := .procedure`, for each
    vcgen. -/
private def gated (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := some .gating, contractWF := .procedure }
    let rs ← Core.verify pgm (options := options)
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: Core.VCGenMode.symbolic: [P_pre_pos_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed), two ❌ fail]
Core.VCGenMode.wp: [P_pre_pos_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed), two ❌ fail]
-/
#guard_msgs in
#eval gated wfPgm

end Strata.ContractWFProcedureCexTest

end
