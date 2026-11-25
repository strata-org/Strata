/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands
import Strata.MetaVerifier

---------------------------------------------------------------------
namespace Strata

def quantPgm :=
#strata
program Core;
procedure Test(x : int, out r : int)
spec {
  ensures [good]: (forall y : int :: exists z : int :: int.add(r, int.add(z, y)) == int.add(y, int.add(z, r)));
  ensures [bad]: (forall q : int :: int.lt(q, x));
}
{
  assert [good_assert]: (forall l : int :: !(l == int.add(l, 1)));
  r := int.add(x, 1);
};
#end

def triggerPgm :=
#strata
program Core;

function f(x : int): int;
function g(x : int, y : int): int;

axiom [f_pos]: forall x : int :: { f(x) } int.gt(f(x), 0);
axiom [g_neg]: forall x : int, y : int :: { g(x, y) } int.gt(x, 0) ==> int.lt(g(x, y), 0);
axiom [f_and_g]: forall x : int, y : int :: { g(x, y) } { f(x) } int.lt(g(x, y), f(x));
axiom [f_and_g2]: forall x : int, y : int :: { g(x, y), f(x) } int.lt(g(x, y), f(x));

procedure TestTriggers(x : int, out r : int)
spec {
  ensures [f_and_g]: int.lt(r, 0);
}
{
  assert [trigger_assert]: int.gt(f(x), 0);
  assert [multi_trigger_assert]: forall y : int :: int.lt(g(x, y), f(x));
  r := g(f(x), x);
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: good_assert
Property: assert
Result: ✅ pass

Obligation: good
Property: assert
Result: ✅ pass

Obligation: bad
Property: assert
Result: ❌ fail
Model:
(x@0, 0)
-/
#guard_msgs in
#eval Core.verify quantPgm (options := .default)

/--
info: [Strata.Core] Type checking succeeded.

[warning] dropped a trigger group: in the trigger group {f(x)}, no pattern of the group mentions the bound variable y
---
info:
Obligation: trigger_assert
Property: assert
Result: ✅ pass

Obligation: multi_trigger_assert
Property: assert
Result: ✅ pass

Obligation: f_and_g
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify triggerPgm

theorem triggerPgm_correct : smtVCsCorrect triggerPgm := by
  gen_smt_vcs
  all_goals (try grind)

end Strata
