/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands
import Strata.MetaVerifier

open StrataDDM (Program)
---------------------------------------------------------------------
namespace Strata

def procIfPgm : Program :=
#strata
program Core;

procedure F(n : int, out r : int)
spec {
  ensures [n_gt_100_postcond]: int.lt(100, n) ==> r == int.sub(n, 10);
  ensures [n_le_100_postcond]: int.le(n, 100) ==> r == 91;
}
{
   if (int.lt(100, n))
   {
       r := int.sub(n, 10);
   }
   else
   {
       call F(int.add(n, 11), out r);
       call F(r, out r);
   }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: n_gt_100_postcond
Property: assert
Result: ✅ pass

Obligation: n_le_100_postcond
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify procIfPgm

theorem procIfPgm_correct : smtVCsCorrect procIfPgm := by
  gen_smt_vcs
  all_goals (try grind)

/-
<PCs>
if (cond) {
  <PCs ++ [cond]>
  tb
  assume (PCt)
  <PCs ++ ([cond, PCt])>
} else {
  <PCs ++ [!cond]>
  eb
  assume (PCf)
  <PCs ++ ([!cond, PCf]>
}
<PCs ++ [cond => cond, cond => PCt, !cond => !cond, !cond => PCf]>
-/

end Strata
