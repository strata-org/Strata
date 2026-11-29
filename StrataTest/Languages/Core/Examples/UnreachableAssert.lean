/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

meta section
---------------------------------------------------------------------
namespace Strata

def unreachableAssertPgm :=
#strata
program Core;
procedure R()
{
  var x : int, y : int;
  var z : bool;
  assume [z_false]: (z == false);
  if (z == false) {
    y := x;
    assert [x_eq_y_internal]: (x == y);
  } else {
    assert [unreachable]: (false);
  }
  assert [x_eq_y]: (x == y);
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: x_eq_y_internal
Property: assert
Result: ✅ pass

Obligation: unreachable
Property: assert
Result: ✅ pass

Obligation: x_eq_y
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify unreachableAssertPgm

end Strata
end
---------------------------------------------------------------------
