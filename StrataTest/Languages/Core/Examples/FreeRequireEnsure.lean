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
  // Not proved: the call assumes `g_eq_15` at entry, but `g` is modified, and only the free
  // postcondition `g_lt_10` constrains it after the call.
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
(g@3, 0) (g@1, 15)
-/
#guard_msgs in
#eval Core.verify freeReqEnsPgm

-- Call elimination assumes `Proc`'s free precondition `g_eq_15` at the call, so the model keeps
-- `g == 15` at entry. Under `--cel-mode gating`, the replay of `g_eq_15_internal`'s
-- counterexample does not confirm the failure: the body returns `g == 16`, which breaks the free
-- postcondition `g_lt_10` that the call assumes, so no run reaches the assertion with the
-- model's `g`.
/--
info: Core.VCGenMode.symbolic: [g_gt_10_internal ✅ pass, g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
Core.VCGenMode.wp: [g_gt_10_internal ✅ pass, g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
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
