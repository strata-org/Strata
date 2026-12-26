/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import Strata.Util.HListProps
public import Strata.DL.Lambda.LExprEvalFuelProps

/-! # Meaning-preserving rewrites

A rewrite of Lambda expressions preserves meaning in a model when the rewritten expression has
every type the original has, with the same denotation. This file states that relation,
`LExpr.DenotesAsAt`, and proves it is a congruence.

Key definitions: `LExpr.DenotesAsAt`. Key theorems: `LExpr.DenotesAsAt.refl`, `.trans`, `.app`,
`.abs`, `.ite`, `.eq`, `.quant`.
-/

namespace Lambda

public section

variable {T : LExprParams} (tc : TyConstrInterp) (op : OpInterp tc)

/-- `e'` denotes what `e` denotes in context `Δ` under the type-constructor
interpretation `tc` and operator interpretation `op`: at every type `e` has, `e'` has it
too, with the same denotation for every free-variable, type-variable and bound-variable
valuation. -/
@[expose] def LExpr.DenotesAsAt (Δ : List LMonoTy) (e e' : LExprM T) : Prop :=
  ∀ τ (h : LExpr.HasTypeA Δ e τ), ∃ h' : LExpr.HasTypeA Δ e' τ,
    ∀ (fv : FreeVarVal T tc) (vt : TyVarVal) (bv : BVarVal tc vt Δ),
      LExpr.denote tc op fv vt bv e' τ h' = LExpr.denote tc op fv vt bv e τ h

namespace LExpr.DenotesAsAt

variable {tc op}

/-- Every expression denotes what it denotes: `DenotesAsAt` is reflexive. -/
theorem refl (Δ : List LMonoTy) (e : LExprM T) : LExpr.DenotesAsAt tc op Δ e e :=
  fun _ h => ⟨h, fun _ _ _ => rfl⟩

/-- `DenotesAsAt` is transitive. -/
theorem trans {Δ : List LMonoTy} {e₁ e₂ e₃ : LExprM T}
    (h₁₂ : LExpr.DenotesAsAt tc op Δ e₁ e₂) (h₂₃ : LExpr.DenotesAsAt tc op Δ e₂ e₃) :
    LExpr.DenotesAsAt tc op Δ e₁ e₃ := fun τ h => by
  obtain ⟨h₂, e₁₂⟩ := h₁₂ τ h
  obtain ⟨h₃, e₂₃⟩ := h₂₃ τ h₂
  exact ⟨h₃, fun fv vt bv => (e₂₃ fv vt bv).trans (e₁₂ fv vt bv)⟩

/-- Rewriting the function and the argument of an application preserves its meaning. -/
theorem app {Δ : List LMonoTy} {m : T.mono.base.Metadata} {f f' a a' : LExprM T}
    (hf : LExpr.DenotesAsAt tc op Δ f f') (ha : LExpr.DenotesAsAt tc op Δ a a') :
    LExpr.DenotesAsAt tc op Δ (.app m f a) (.app m f' a') := fun τ h => by
  obtain ⟨aty, hf₀, ha₀⟩ := HasTypeA.app_inv h
  obtain ⟨hf', ef⟩ := hf _ hf₀
  obtain ⟨ha', ea⟩ := ha _ ha₀
  refine ⟨.app hf' ha', fun fv vt bv => ?_⟩
  rw [denote_app bv hf' ha', denote_app bv hf₀ ha₀ h, ef, ea]

/-- Rewriting the body of an abstraction, in the context extended with its binder,
    preserves its meaning. -/
theorem abs {Δ : List LMonoTy} {m : T.mono.base.Metadata} {n : String} {ty : Option LMonoTy}
    {b b' : LExprM T}
    (hb : ∀ aty, ty = some aty → LExpr.DenotesAsAt tc op (aty :: Δ) b b') :
    LExpr.DenotesAsAt tc op Δ (.abs m n ty b) (.abs m n ty b') := fun τ h => by
  cases ty with
  | none => cases h
  | some aty =>
    obtain ⟨rty, hτ, hb₀⟩ := HasTypeA.abs_inv h
    subst hτ
    obtain ⟨hb', eb⟩ := hb aty rfl _ hb₀
    refine ⟨.abs hb', fun fv vt bv => ?_⟩
    rw [denote_abs bv hb' _, denote_abs bv hb₀ h]
    funext x
    exact eb fv vt (.cons x bv)

/-- Rewriting the three parts of a conditional preserves its meaning. -/
theorem ite {Δ : List LMonoTy} {m : T.mono.base.Metadata} {c c' t t' e e' : LExprM T}
    (hc : LExpr.DenotesAsAt tc op Δ c c') (ht : LExpr.DenotesAsAt tc op Δ t t')
    (he : LExpr.DenotesAsAt tc op Δ e e') :
    LExpr.DenotesAsAt tc op Δ (.ite m c t e) (.ite m c' t' e') := fun τ h => by
  obtain ⟨hc₀, ht₀, he₀⟩ := HasTypeA.ite_inv h
  obtain ⟨hc', ec⟩ := hc _ hc₀
  obtain ⟨ht', et⟩ := ht _ ht₀
  obtain ⟨he', ee⟩ := he _ he₀
  refine ⟨.ite hc' ht' he', fun fv vt bv => ?_⟩
  rw [denote_ite bv hc' ht' he', denote_ite bv hc₀ ht₀ he₀ h, ec, et, ee]

/-- Rewriting both sides of an equality preserves its meaning. -/
theorem eq {Δ : List LMonoTy} {m : T.mono.base.Metadata} {a a' b b' : LExprM T}
    (ha : LExpr.DenotesAsAt tc op Δ a a') (hb : LExpr.DenotesAsAt tc op Δ b b') :
    LExpr.DenotesAsAt tc op Δ (.eq m a b) (.eq m a' b') := fun τ h => by
  obtain ⟨ty, hτ, ha₀, hb₀⟩ := HasTypeA.eq_inv h
  subst hτ
  obtain ⟨ha', ea⟩ := ha _ ha₀
  obtain ⟨hb', eb⟩ := hb _ hb₀
  refine ⟨.eq ha' hb', fun fv vt bv => ?_⟩
  by_cases heq : LExpr.denote tc op fv vt bv a ty ha₀ = LExpr.denote tc op fv vt bv b ty hb₀
  · rw [denote_eq_true bv ha' hb' _ (by rw [ea, eb]; exact heq),
        denote_eq_true bv ha₀ hb₀ h heq]
  · rw [denote_eq_false bv ha' hb' _ (by rw [ea, eb]; exact heq),
        denote_eq_false bv ha₀ hb₀ h heq]

/-- Rewriting the trigger and the body of a quantifier, in the context extended with its
    binder, preserves its meaning. -/
theorem quant {Δ : List LMonoTy} {m : T.mono.base.Metadata} {k : QuantifierKind} {n : String}
    {ty : Option LMonoTy} {tr tr' b b' : LExprM T}
    (htr : ∀ qty, ty = some qty → LExpr.DenotesAsAt tc op (qty :: Δ) tr tr')
    (hb : ∀ qty, ty = some qty → LExpr.DenotesAsAt tc op (qty :: Δ) b b') :
    LExpr.DenotesAsAt tc op Δ (.quant m k n ty tr b) (.quant m k n ty tr' b') := fun τ h => by
  cases ty with
  | none => cases h
  | some qty =>
    obtain ⟨τtr, hτ, htr₀, hb₀⟩ := HasTypeA.quant_inv h
    subst hτ
    obtain ⟨htr', -⟩ := htr qty rfl _ htr₀
    obtain ⟨hb', eb⟩ := hb qty rfl _ hb₀
    exact ⟨.quant htr' hb', fun fv vt bv =>
      denote_quant_congr hb' hb₀ _ h fun x => eb fv vt (.cons x bv)⟩

end LExpr.DenotesAsAt

end -- public section

end Lambda
