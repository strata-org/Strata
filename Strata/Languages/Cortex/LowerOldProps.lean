/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerOld
import all Strata.Languages.Cortex.LowerOld
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Location

/-! # The renaming of time binders keeps the erasure

`LocExpr.lower_renameStamps`: an expression whose time binders are renamable
(`LocExpr.stampsRenamable`) has, with its binders replaced by the names of the stamps
(`LocExpr.renameStamps`), the erasure it has. -/

namespace Cortex.LowerOld

open Lambda Sem

public section

mutual
/-- **The renaming keeps the erasure**, at every ambient stamp. -/
theorem LocExpr.lower_renameStamps (Γ : UnorderedProgram) : ∀ (e : LocExpr) (s : StateLabel),
    LocExpr.stampsRenamable Γ e s = true →
      LocExpr.lower Γ (LocExpr.renameStamps e s) = LocExpr.lower Γ e s
  | .const .., _, _ | .bvar .., _, _ => rfl
  | .op m o ty, s, h => by
    simp only [LocExpr.stampsRenamable, Bool.or_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none] at h
    rcases h with rfl | h
    · rfl
    · simp only [LocExpr.renameStamps, LocExpr.lower, h]
  | .read m l ty, s, h => Location.lower_renameStamps Γ m ty l s h
  | .abs m n ty e, s, h => by
    simp only [LocExpr.renameStamps, LocExpr.lower, LocExpr.lower_renameStamps Γ e s h]
  | .quant m k n ty tr e, s, h => by
    simp only [LocExpr.stampsRenamable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨hs, htr⟩, he⟩ := h
    simp only [LocExpr.renameStamps, LocExpr.lower, LocExpr.lower_renameStamps Γ tr s htr,
      LocExpr.lower_renameStamps Γ e s he]
    rcases hs with rfl | ⟨hs, hq⟩
    · rfl
    · simp only [decide_eq_true_eq] at hq
      simp only [guardObj, hs, guardRange, hq]
  | .app m f e, s, h => by
    simp only [LocExpr.stampsRenamable, Bool.and_eq_true] at h
    simp only [LocExpr.renameStamps, LocExpr.lower, LocExpr.lower_renameStamps Γ f s h.1,
      LocExpr.lower_renameStamps Γ e s h.2]
  | .ite m c t e, s, h => by
    simp only [LocExpr.stampsRenamable, Bool.and_eq_true] at h
    simp only [LocExpr.renameStamps, LocExpr.lower, LocExpr.lower_renameStamps Γ c s h.1.1,
      LocExpr.lower_renameStamps Γ t s h.1.2, LocExpr.lower_renameStamps Γ e s h.2]
  | .eq m a b, s, h => by
    simp only [LocExpr.stampsRenamable, Bool.and_eq_true] at h
    simp only [LocExpr.renameStamps, LocExpr.lower, LocExpr.lower_renameStamps Γ a s h.1,
      LocExpr.lower_renameStamps Γ b s h.2]
/-- `LocExpr.lower_renameStamps` for the read of a location. -/
theorem Location.lower_renameStamps (Γ : UnorderedProgram) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) : ∀ (l : Location) (s : StateLabel),
      Location.stampsRenamable Γ l s = true →
        LocExpr.lower Γ (Location.renameStamps m ty l s) = Location.lower Γ m ty l s
  | .var _, _, _ => rfl
  | .field r f, s, h => by
    simp only [Location.stampsRenamable, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Location.renameStamps, LocExpr.lower, Location.lower,
      LocExpr.lower_renameStamps Γ r _ h]
  | .elem a i, s, h => by
    simp only [Location.stampsRenamable, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ha⟩, hi⟩ := h
    simp only [Location.renameStamps, LocExpr.lower, Location.lower,
      LocExpr.lower_renameStamps Γ a _ ha, LocExpr.lower_renameStamps Γ i _ hi]
  | .stateAt e t, _, h => LocExpr.lower_renameStamps Γ e t h
end

end -- public section

end Cortex.LowerOld
