/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)
---------------------------------------------------------------------
namespace Strata

def freeReqEnsPgm : Program :=
#strata
program Core;
procedure Proc(inout g : int)
spec {
  free requires [g_eq_15]: g == 15;
  // `g_lt_10` is not checked by this procedure.
  free ensures [g_lt_10]: int.lt(g, 10);
}
{
  assert [g_gt_10_internal]: int.gt(g, 10);
  g := int.add(g, 1);
};

procedure ProcCaller (inout g : int, out x : int) {
  call Proc(inout g);
  // Fails; `g_eq_15` requires of Proc ignored here.
  assert [g_eq_15_internal]: (g == 15);
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: g_gt_10_internal
Property: assert
Result: ✅ pass

Obligation: g_eq_15_internal
Property: assert
Result: ❓ unknown
Model:
(g@3, 0)
-/
#guard_msgs in
#eval Core.verify freeReqEnsPgm

-- Under `--cel-mode gating`, the replay of `g_eq_15_internal`'s counterexample runs `Proc` with
-- `g_eq_15` false at entry, as the call's encoding allows, and confirms the failure.
/--
info: Core.VCGenMode.symbolic: [g_gt_10_internal ✅ pass, g_eq_15_internal ❌ fail]
Core.VCGenMode.wp: [g_gt_10_internal ✅ pass, g_eq_15_internal ❌ fail]
-/
#guard_msgs in
#eval show IO Unit from do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify freeReqEnsPgm
      (options := { Core.VerifyOptions.quiet with vcgen := v, celMode := some .gating })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

end Strata
end
---------------------------------------------------------------------
