/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.CallElim
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)

---------------------------------------------------------------------
namespace Strata


def duplicateAssumes : Program :=
#strata
program Core;


procedure Double(n : int, out result : int)
spec {
  ensures [double_correct]: (result == int.mul(n, 2));
}
{
  assume [test]: int.ge(n, 2);
  assume [test]: int.ge(n, 0);
  result := int.add(n, n);
  assert [after_double_internal]: int.ge(result, 4);
};
#end


/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: after_double_internal
Property: assert
Result: ✅ pass

Obligation: double_correct
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify duplicateAssumes (options := .default)

---------------------------------------------------------------------

end Strata

end
