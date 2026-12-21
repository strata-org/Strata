/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import Strata.Languages.Core.FactoryInterpSmtlib
import StrataDDM.Integration.Lean.HashCommands

/-! The bit-vector division, remainder and shift operators and the truncating integer
division and remainder, in the models of `Core.Factory` that satisfy `Core.DivShiftAsSMTLIB`
and in the solver, at the arguments Core's evaluators decline: a zero divisor and a shift by
the width or more. The model gives each the value the solver proves. Truncating division by
zero is `Int.Div` at the absolute value of the dividend and zero in both: unspecified, and a
function of `|a|`. -/

/-! ### In the model -/

/-- In a model satisfying `DivShiftAsSMTLIB`, `Bv8.UDiv` by zero is all ones. -/
example {tc : Lambda.TyConstrInterp} {op : Lambda.OpInterp tc} (h : Core.DivShiftAsSMTLIB op)
    (x : BitVec 8) :
    (op "Bv8.UDiv" (Core.bvBinSort 8) : BitVec 8 → BitVec 8 → BitVec 8) x 0#8 = 255#8 := by
  have hu := h.udiv 8 (by decide)
  simp only [Core.bvName, String.reduceAppend] at hu
  rw [hu]
  simp [BitVec.smtUDiv]
  rfl

/-- In a model satisfying `DivShiftAsSMTLIB`, `Bv8.Shl` by the width is zero. -/
example {tc : Lambda.TyConstrInterp} {op : Lambda.OpInterp tc} (h : Core.DivShiftAsSMTLIB op)
    (x : BitVec 8) :
    (op "Bv8.Shl" (Core.bvBinSort 8) : BitVec 8 → BitVec 8 → BitVec 8) x 8#8 = 0#8 := by
  have hs := h.shl 8 (by decide)
  simp only [Core.bvName, String.reduceAppend] at hs
  rw [hs]
  simp
  rfl

/-- In a model satisfying `DivShiftAsSMTLIB`, truncating division by zero is `Int.Div` at the
    absolute value of the dividend and zero, so it agrees at `a` and `-a`, and truncating
    remainder by zero is the dividend. -/
example {tc : Lambda.TyConstrInterp} {op : Lambda.OpInterp tc} (h : Core.DivShiftAsSMTLIB op)
    (a : Int) :
    Core.intBinOp op "Int.DivT" a 0 = Core.intBinOp op "Int.DivT" (-a) 0 ∧
      Core.intBinOp op "Int.ModT" a 0 = a := by
  refine ⟨?_, ?_⟩
  · rw [h.divT "Int.DivT" (by decide), h.divT "Int.DivT" (by decide)]
    simp
  · rw [h.modT "Int.ModT" (by decide)]
    simp

/-! ### In the solver -/

meta section
open StrataDDM (Program)

namespace Strata

/-- The same values in the solver. `divT_zero_open` fails: SMT-LIB leaves `div` by zero
    unspecified, so `int.divT(a, 0)` has no fixed value. It is asserted at `a == 7` only, so
    the counterexample the solver prints is the unique value of `a`. -/
def divShiftEdgePgm : Program :=
#strata
program Core;

procedure P(x : bv W8, a : int)
{
  assert [udiv_zero]: bv8.uDiv(x, bv{8}(0)) == bv{8}(255);
  assert [shl_width]: bv8.shl(x, bv{8}(8)) == bv{8}(0);
  assert [divT_zero_even]: int.divT(a, 0) == int.divT(int.neg(a), 0);
  assert [modT_zero]: int.modT(a, 0) == a;
  assume [a_seven]: a == 7;
  assert [divT_zero_open]: int.divT(a, 0) == 0;
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: udiv_zero
Property: assert
Result: ✅ pass

Obligation: shl_width
Property: assert
Result: ✅ pass

Obligation: divT_zero_even
Property: assert
Result: ✅ pass

Obligation: modT_zero
Property: assert
Result: ✅ pass

Obligation: divT_zero_open
Property: assert
Result: ❌ fail
Model:
(a@1, 7)
-/
#guard_msgs in
#eval Core.verify divShiftEdgePgm

end Strata

end
