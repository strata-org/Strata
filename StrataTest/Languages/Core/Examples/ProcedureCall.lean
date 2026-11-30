/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.CallGraph
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)
---------------------------------------------------------------------
namespace Strata

def globalCounterPgm : Program :=
#strata
program Core;

inline function Add(x : int, y : int) : int { int.add(x, y) }

procedure Inc(inout counter : int, a : int, out ret : int)
spec {
  requires [counter_ge_zero]: int.ge(counter, 0);
  requires [a_positive]:      int.gt(a, 0);
  ensures  [new_g_value]:     (counter == int.add(old counter, a));
  ensures  [old_g_property]:  (int.sub(ret, a) == old counter);
}
{
  counter := Add(counter, a);
  ret := counter;
};

procedure P(inout counter : int, out b : int)
spec {
  requires [counter_ge_zero]: int.ge(counter, 0);
  ensures [return_value_lemma]: (b == int.add(old counter, 16));
}
{
  call Inc(inout counter, 8, out b);
  call Inc(inout counter, 8, out b);
};

procedure Q1() {
  assert true;
};

procedure Q2() {
  call Q1();
};
#end

/--
info: CallGraph(callees: [("Inc", []),
("P", [("Inc", 2)]),
("Q1", []),
("Q2", [("Q1", 1)])],
         callers: [("Inc", [("P", 2)]),
("P", []),
("Q1", [("Q2", 1)]),
("Q2", [])])
-/
#guard_msgs in
#eval let (program, _) := Core.getProgram globalCounterPgm
      Core.Program.toProcedureCG program

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: new_g_value
Property: assert
Result: ✅ pass

Obligation: old_g_property
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_counter_ge_zero_5
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_a_positive_6
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_counter_ge_zero_14
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_a_positive_15
Property: assert
Result: ✅ pass

Obligation: return_value_lemma
Property: assert
Result: ✅ pass

Obligation: assert_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify globalCounterPgm

---------------------------------------------------------------------

/-- Regression: an `inoutArg` before an `inArg` must not misalign arguments —
    the literal `7` for `q` must survive typechecking. -/
def argAlignmentPgm : Program :=
#strata
program Core;

procedure Bar(inout p : int, q : int, out r : int) { };

procedure Caller(out b : int) {
  var p : int := 0;
  call Bar(inout p, 7, out b);
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: procedure Bar (inout p : int, q : int, out r : int)
{
  ⏎
};

procedure Caller (out b : int)
{
  var p : int := 0;
  call Bar(inout p, 7, out b);
};
-/
#guard_msgs in
#eval do let prog ← Strata.typeCheck Inhabited.default argAlignmentPgm
         return prog.stripMetaData.formatWithMetaData

---------------------------------------------------------------------

/-
-- DDM AST
#eval globalCounterEnv.commands

-- Translation from DDM AST to Strata Core AST
#eval TransM.run (translateProgram (globalCounterEnv.commands))
-/

end Strata
end
---------------------------------------------------------------------
