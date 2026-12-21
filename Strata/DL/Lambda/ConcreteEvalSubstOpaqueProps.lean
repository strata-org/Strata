/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
public import Strata.DL.Lambda.Factory
public import Strata.DL.Lambda.TypeFactory
public import Strata.DL.Lambda.Denote.LExprAnnotated
public import Strata.DL.Lambda.Denote.LExprDenoteConsts
import all Strata.DL.Lambda.ConcreteEvalSubstOpaque
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LSort
import Strata.DL.Lambda.LSortProps
import all Strata.DL.Lambda.LTy
import Strata.DL.Lambda.LTyUnifyProps

/-! ## Properties of evaluators and interpretations under opaque-type substitution

`LExpr.DenotesAs` is reflexive and transitive and is kept by `ite`; a function without a concrete
evaluator meets `LFuncG.ConcreteEvalNatural`, `LFuncG.ConcreteEvalRenames` and
`LFuncG.ConcreteEvalRenamesOps` (`LFuncG.ConcreteEvalRenamesOps.of_none`), and the last depends only
on the evaluator (`LFuncG.ConcreteEvalRenamesOps.of_concreteEval_eq`). The properties of
the syntactic substitution itself are with their definitions (`LSortProps`, `LExprProps`,
`FactoryProps`, `TypeFactoryProps`, `LTyUnifyProps`).
-/

namespace Lambda

public section

/-! ### Expressions that denote alike, and functions without an evaluator -/

/-- Every expression denotes as itself. -/
theorem LExpr.DenotesAs.refl {T : LExprParams} (e : LExprM T) : e.DenotesAs e :=
  fun _ h => ⟨h, fun _ _ _ _ => rfl⟩

/-- A function without a concrete evaluator is natural. -/
theorem LFuncG.ConcreteEvalNatural.of_none {T : LExprParams} {f : LFunc T}
    (h : f.concreteEval = none) : f.ConcreteEvalNatural := by
  intro _ h'; rw [h] at h'; cases h'

/-- A function without a concrete evaluator commutes with renaming free variables. -/
theorem LFuncG.ConcreteEvalRenames.of_none {T : LExprParams} {f : LFunc T}
    (h : f.concreteEval = none) : f.ConcreteEvalRenames := by
  intro _ h'; rw [h] at h'; cases h'

/-- Commuting with renaming operators is a property of the concrete evaluator alone. -/
theorem LFuncG.ConcreteEvalRenamesOps.of_concreteEval_eq {T : LExprParams} [Inhabited T.IDMeta]
    {keep : String → Prop} {f f' : LFunc T} (he : f'.concreteEval = f.concreteEval)
    (h : f.ConcreteEvalRenamesOps keep) : f'.ConcreteEvalRenamesOps keep :=
  fun c hc => h c (he ▸ hc)

/-- A function without a concrete evaluator commutes with renaming operators. -/
theorem LFuncG.ConcreteEvalRenamesOps.of_none {T : LExprParams} [Inhabited T.IDMeta]
    {keep : String → Prop} {f : LFunc T} (h : f.concreteEval = none) :
    f.ConcreteEvalRenamesOps keep := by
  intro _ h'; rw [h] at h'; cases h'

/-- `LExpr.DenotesAs` composes. -/
theorem LExpr.DenotesAs.trans {T : LExprParams} {e₁ e₂ e₃ : LExprM T}
    (h₁ : e₁.DenotesAs e₂) (h₂ : e₂.DenotesAs e₃) : e₁.DenotesAs e₃ := fun τ h₃ => by
  obtain ⟨h₂', hd₂⟩ := h₂ τ h₃
  obtain ⟨h₁', hd₁⟩ := h₁ τ h₂'
  exact ⟨h₁', fun tc op fv vt => (hd₁ tc op fv vt).trans (hd₂ tc op fv vt)⟩

/-- An `ite` whose else-branch denotes as another denotes as the `ite` with the other. -/
theorem LExpr.DenotesAs.ite_else {T : LExprParams} {m : T.Metadata} {c t e e' : LExprM T}
    (h : e.DenotesAs e') : (LExpr.ite m c t e).DenotesAs (.ite m c t e') := fun τ h₂ => by
  obtain ⟨hc, ht, he'⟩ := HasTypeA.ite_inv h₂
  obtain ⟨he, hd⟩ := h τ he'
  refine ⟨.ite hc ht he, fun tc op fv vt => ?_⟩
  rw [denote_ite (bvarVal := .nil) hc ht he, denote_ite (bvarVal := .nil) hc ht he', hd]

/-- The then-branch of an `ite` whose condition compares an expression with itself denotes as
    the `ite`. -/
theorem LExpr.DenotesAs.ite_eq_self {T : LExprParams} {m m' : T.Metadata}
    {x t e : LExprM T} : t.DenotesAs (.ite m (.eq m' x x) t e) := fun τ h₂ => by
  obtain ⟨hc, ht, he⟩ := HasTypeA.ite_inv h₂
  refine ⟨ht, fun tc op fv vt => ?_⟩
  obtain ⟨ty', -, hx, -⟩ := HasTypeA.eq_inv hc
  rw [denote_ite (bvarVal := .nil) hc ht he,
    denote_eq_true (bvarVal := .nil) hx hx hc rfl]
  rfl

/-- A literal denotes as another when it is well typed at the other's type wherever the other is,
    with the same value at its sort. -/
theorem LExpr.DenotesAs.const_of_constVal {T : LExprParams} {m : T.Metadata} {c₁ c₂ : LConst}
    (hw : c₂.wt = true → c₁.wt = true ∧ c₁.ty = c₂.ty)
    (hv : ∀ tc (op : OpInterp tc), c₂.wt = true →
      constVal tc op c₂.sort c₁ = constVal tc op c₂.sort c₂) :
    (LExpr.const (T := T.mono) m c₁).DenotesAs (.const m c₂) := by
  intro τ h₂
  have hw₂ := HasTypeA.const_wt h₂
  have hτ := HasTypeA.const_inv h₂
  subst hτ
  obtain ⟨hw₁, hty⟩ := hw hw₂
  have h₁ : LExpr.HasTypeA [] (.const m c₁ : LExprM T) c₂.ty := hty ▸ .const hw₁
  refine ⟨h₁, fun tc op fv vt => ?_⟩
  rw [denote_const, denote_const]
  have e₁ := constVal_denoteConst (tcInterp := tc) (opInterp := op) vt hw₁
  have e₂ := constVal_denoteConst (tcInterp := tc) (opInterp := op) vt hw₂
  have hs : c₂.ty.substTyVars vt = c₂.sort := by
    rw [LConst.ty_of_wt hw₂, LSort.toMonoTy_substTyVars]
  have hvv := hv tc op hw₂
  generalize HasTypeA.const_inv h₁ = hh
  generalize HasTypeA.const_inv h₂ = hh2
  revert e₁ hh
  generalize denoteConst tc op vt c₁ = x₁
  clear h₁ hw
  revert x₁ hty
  generalize c₁.ty = t
  intro hty x₁ e₁ hh
  subst hty
  rw [← hs] at hvv
  cases hh; cases hh2
  exact Option.some.inj (e₁.symm.trans (hvv.trans e₂))

end -- public section

end Lambda
