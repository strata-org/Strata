/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.LExprDenoteRewrite
import Strata.DL.Lambda.LExprWF
import Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import Strata.DL.Lambda.Denote.Assumptions
import Strata.Util.StringProps

/-! # Opening a binder, rewriting its body and closing it keeps meaning

A rewrite under a binder can open the binder onto a fresh free variable, rewrite the opened
body, and bind the variable again. When the rewrite of the opened body keeps meaning in the
empty bound-variable context and adds no free variable, so does the whole step.

## Key results

- `LExpr.RewritesClosed` — a meaning-preserving rewrite, in the empty bound-variable context,
  that introduces no free variable
- `closeOpen_rewritesClosed` — opening a quantifier onto a fresh variable, rewriting its body
  and binding the variable again is such a rewrite
- `closeOpen_rewritesClosed_abs` — the same for an abstraction
-/

namespace Lambda

public section

variable {T : LExprParams} [DecidableEq T.IDMeta] {tc : TyConstrInterp} {op : OpInterp tc}

/-- `e'` rewrites `e` in the empty bound-variable context: it has every type `e` has, with
    the same denotation under every valuation, and each of its free variables, with its
    annotation, is one of `e`. -/
@[expose] def LExpr.RewritesClosed (tc : TyConstrInterp) (op : OpInterp tc)
    (e e' : LExprM T) : Prop :=
  LExpr.DenotesAsAt tc op [] e e' ∧ ∀ y, y ∈ LExpr.freeVars e' → y ∈ LExpr.freeVars e

/-- If every free variable of `e` is annotated, and its annotation matches `tyMap` wherever
    `tyMap` maps it, then `e` is annotated by `tyMap`. -/
private theorem fvars_annotated_by_of_freeVars {tyMap : Map T.Identifier LMonoTy} :
    ∀ {e : LExprM T}, (∀ y ty, (y, ty) ∈ LExpr.freeVars e →
      ∃ t, ty = some t ∧ ∀ t', Map.find? tyMap y = some t' → t = t') →
      fvars_annotated_by tyMap e
  | .read _ y ty, h => by
    obtain ⟨t, rfl, ht⟩ := h y ty (by simp)
    exact ht
  | .const .., _ | .bvar .., _ | .op .., _ => trivial
  | .app _ a b, h =>
      ⟨fvars_annotated_by_of_freeVars fun y ty hy => h y ty (by simp [hy]),
      fvars_annotated_by_of_freeVars fun y ty hy => h y ty (by simp [hy])⟩
  | .abs _ _ _ b, h => fvars_annotated_by_of_freeVars (e := b) fun y ty hy => h y ty
      (by simpa [LExpr.freeVars])
  | .ite _ c t f, h =>
      ⟨fvars_annotated_by_of_freeVars fun y ty hy => h y ty (by simp [hy]),
      fvars_annotated_by_of_freeVars fun y ty hy => h y ty (by simp [hy]),
      fvars_annotated_by_of_freeVars fun y ty hy => h y ty (by simp [hy])⟩
  | .eq _ a b, h =>
      ⟨fvars_annotated_by_of_freeVars fun y ty hy => h y ty (by simp [hy]),
      fvars_annotated_by_of_freeVars fun y ty hy => h y ty (by simp [hy])⟩
  | .quant _ _ _ _ tr b, h =>
      ⟨fvars_annotated_by_of_freeVars fun y ty hy => h y ty (by simp [hy]),
      fvars_annotated_by_of_freeVars fun y ty hy => h y ty (by simp [hy])⟩

omit [DecidableEq T.IDMeta] in
/-- Lifting bound variables keeps the free variables. -/
private theorem freeVars_liftBVars (n : Nat) :
    ∀ (e : LExprM T) (c : Nat), LExpr.freeVars (LExpr.liftBVars n e c) = LExpr.freeVars e := by
  intro e
  induction e with
  | const | op => intro c; simp [LExpr.liftBVars]
  | read => intro c; simp [LExpr.liftBVars, LocShape.mapChildren_identifier]
  | bvar m i => intro c; simp only [LExpr.liftBVars]; split <;> simp
  | abs _ _ _ b ih => intro c; simp only [LExpr.liftBVars, LExpr.freeVars]; rw [ih (c + 1)]
  | quant _ _ _ _ tr b ihtr ihb =>
    intro c; simp only [LExpr.liftBVars, LExpr.freeVars]; rw [ihtr (c + 1), ihb (c + 1)]
  | app _ a b iha ihb => intro c; simp only [LExpr.liftBVars, LExpr.freeVars]; rw [iha c, ihb c]
  | ite _ p t f ihp iht ihf =>
    intro c; simp only [LExpr.liftBVars, LExpr.freeVars]; rw [ihp c, iht c, ihf c]
  | eq _ a b iha ihb => intro c; simp only [LExpr.liftBVars, LExpr.freeVars]; rw [iha c, ihb c]

omit [DecidableEq T.IDMeta] in
/-- Opening a bound variable onto `x` adds only `x` to the free variables. -/
private theorem freeVars_varOpen {x : IdentT LMonoTy T.IDMeta} {e : LExprM T}
    {y : IdentT LMonoTy T.IDMeta} (h : y ∈ LExpr.freeVars (LExpr.varOpen 0 x e)) :
    y ∈ LExpr.freeVars e ∨ y = x := by
  rcases freeVars_substK_mem 0 _ e y h with h | ⟨_, h⟩
  · exact .inl h
  · simp only [LExpr.freeVars_read_identifier, List.mem_singleton] at h; exact .inr h

/-- A free variable of `substFvarsLifting e sm` is one of `e`, or one of a replacement. -/
private theorem freeVars_substFvarsLifting {sm : Map T.Identifier (LExprM T)}
    {y : IdentT LMonoTy T.IDMeta} {e : LExprM T}
    (h : y ∈ LExpr.freeVars (LExpr.substFvarsLifting e sm)) :
    (y ∈ LExpr.freeVars e ∧ sm.find? y.1 = none) ∨ ∃ k v,
        sm.find? k = some v ∧ y ∈ LExpr.freeVars v := by
  unfold LExpr.substFvarsLifting at h
  split at h
  · rename_i hemp
    refine .inl ⟨h, ?_⟩
    cases sm with
    | nil => rfl
    | cons => simp [Map.isEmpty] at hemp
  · suffices ∀ (e : LExprM T) d, y ∈ LExpr.freeVars (LExpr.substFvarsLifting.go sm e d) →
        (y ∈ LExpr.freeVars e ∧ sm.find? y.1 = none) ∨
          ∃ k v, sm.find? k = some v ∧ y ∈ LExpr.freeVars v from this e 0 h
    intro e
    induction e with
    | const | op | bvar => intro d h; simp at h
    | read m name ty =>
      intro d h
      simp only [LExpr.substFvarsLifting_go_read_identifier] at h
      split at h
      · rename_i v hv
        rw [LExpr.freeVars_replaceMetadata1, freeVars_liftBVars] at h
        exact .inr ⟨name, v, hv, h⟩
      · rename_i hv
        simp only [LExpr.freeVars_read_identifier, List.mem_singleton] at h ⊢
        subst h
        exact .inl ⟨rfl, hv⟩
    | abs _ _ _ b ih =>
      intro d h
      simp only [LExpr.substFvarsLifting_go_abs, LExpr.freeVars_abs_gen] at h ⊢
      exact ih _ h
    | quant _ _ _ _ tr b ihtr ihb =>
      intro d h
      simp only [LExpr.substFvarsLifting.go, LExpr.freeVars, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (ihtr _ h).imp_left fun ⟨h₁, h₂⟩ => ⟨.inl h₁, h₂⟩
      · exact (ihb _ h).imp_left fun ⟨h₁, h₂⟩ => ⟨.inr h₁, h₂⟩
    | app _ a b iha ihb =>
      intro d h
      simp only [LExpr.substFvarsLifting.go, LExpr.freeVars, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (iha _ h).imp_left fun ⟨h₁, h₂⟩ => ⟨.inl h₁, h₂⟩
      · exact (ihb _ h).imp_left fun ⟨h₁, h₂⟩ => ⟨.inr h₁, h₂⟩
    | ite _ p t f ihp iht ihf =>
      intro d h
      simp only [LExpr.substFvarsLifting.go, LExpr.freeVars, List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · exact (ihp _ h).imp_left fun ⟨h₁, h₂⟩ => ⟨.inl (.inl h₁), h₂⟩
      · exact (iht _ h).imp_left fun ⟨h₁, h₂⟩ => ⟨.inl (.inr h₁), h₂⟩
      · exact (ihf _ h).imp_left fun ⟨h₁, h₂⟩ => ⟨.inr h₁, h₂⟩
    | eq _ a b iha ihb =>
      intro d h
      simp only [LExpr.substFvarsLifting.go, LExpr.freeVars, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (iha _ h).imp_left fun ⟨h₁, h₂⟩ => ⟨.inl h₁, h₂⟩
      · exact (ihb _ h).imp_left fun ⟨h₁, h₂⟩ => ⟨.inr h₁, h₂⟩

/-- **Binding a fresh variable again in a typed rewrite of an opened body**: when `r`, typed
    at `τ`, has as free variables those of `body`, which are annotated and exclude `x`, and `x`
    itself at `aty`, then `r` is typed at `τ` under `[aty]` with its free variables annotated
    over `x ↦ aty`, and binding `x` again gives a body typed at `τ` under `[aty]`. -/
private theorem closeOpen_typed_body {m' : T.mono.base.Metadata} {body r : LExprM T}
    {x : T.Identifier} {aty τ : LMonoTy}
    (hfresh : ∀ t, (x, t) ∉ LExpr.freeVars body)
    (hann : ∀ y t, (y, t) ∈ LExpr.freeVars body → t.isSome)
    (hvars : ∀ y, y ∈ LExpr.freeVars r → y ∈ LExpr.freeVars body ∨ y = (x, some aty))
    (hr' : LExpr.HasTypeA [] r τ) :
    LExpr.HasTypeA [aty] r τ ∧ fvars_annotated_by [(x, aty)] r ∧
      LExpr.HasTypeA [aty] (LExpr.substFvarsLifting r [(x, .bvar m' 0)]) τ := by
  have hrΔ : LExpr.HasTypeA [aty] r τ := HasTypeA_weaken hr' (HasTypeA_nil_lcAt hr')
  have h_annot : fvars_annotated_by [(x, aty)] r := by
    apply fvars_annotated_by_of_freeVars
    intro y t hy
    rcases hvars (y, t) hy with hy | hy
    · have hne : y ≠ x := fun hyx => hfresh t (hyx ▸ hy)
      obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp (hann y t hy)
      refine ⟨t', ht', fun t'' hfind => ?_⟩
      simp only [Map.find?, Option.ite_none_right_eq_some, Option.some.injEq] at hfind
      exact absurd hfind.1.symm hne
    · simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact ⟨aty, rfl, fun t'' hfind => by simpa [Map.find?] using hfind⟩
  have h_wt : List.Rel₂ (LExpr.HasTypeA [aty]) ([(x, (.bvar m' 0 : LExprM T))].map Prod.snd)
      [aty] := .cons (.bvar rfl) .nil
  exact ⟨hrΔ, h_annot, substFvarsLifting_typeCheck h_wt h_annot hrΔ⟩

/-- Binding `x` again in `r`, whose free variables are those of `body` and `x` itself, leaves
    only free variables of `body`. -/
private theorem closeOpen_freeVars {m' : T.mono.base.Metadata} {body r : LExprM T}
    {x : T.Identifier} {ty : Option LMonoTy}
    (hvars : ∀ y, y ∈ LExpr.freeVars r → y ∈ LExpr.freeVars body ∨ y = (x, ty)) :
    ∀ y ∈ LExpr.freeVars (LExpr.substFvarsLifting r [(x, .bvar m' 0)]),
      y ∈ LExpr.freeVars body := by
  intro y hy
  rcases freeVars_substFvarsLifting hy with ⟨hy, hnone⟩ | ⟨k, v, hfind, hy⟩
  · rcases hvars y hy with hy | rfl
    · exact hy
    · simp [Map.find?] at hnone
  · simp only [Map.find?] at hfind
    split at hfind
    · cases hfind; simp at hy
    · simp at hfind

/-- **Opening a quantifier onto a fresh variable, rewriting its body and binding the
    variable again preserves meaning**, for either kind of quantifier. The variable `x` must
    not occur free in the body, and every free variable of the body must carry a type
    annotation. -/
theorem closeOpen_rewritesClosed {m m' : T.mono.base.Metadata} {k : QuantifierKind} {n : String}
    {ty : Option LMonoTy}
    {tr body r : LExprM T} {x : T.Identifier}
    (hfresh : ∀ t, (x, t) ∉ LExpr.freeVars body)
    (hann : ∀ y t, (y, t) ∈ LExpr.freeVars body → t.isSome)
    (hr : LExpr.RewritesClosed tc op (LExpr.varOpen 0 (x, ty) body) r) :
    LExpr.RewritesClosed tc op (.quant m k n ty tr body)
      (.quant m k n ty tr (LExpr.substFvarsLifting r [(x, .bvar m' 0)])) := by
  have hvars : ∀ y, y ∈ LExpr.freeVars r → y ∈ LExpr.freeVars body ∨ y = (x, ty) :=
    fun y hy => freeVars_varOpen (hr.2 y hy)
  refine ⟨?_, ?_⟩
  · intro τ h
    cases ty with
    | none => cases h
    | some aty =>
      obtain ⟨_, hτ, htr, hb⟩ := HasTypeA.quant_inv h
      subst hτ
      have hopen := varOpen_HasTypeA (x := x) hb
      obtain ⟨hr', eqr⟩ := hr.1 _ hopen
      have hlc := HasTypeA_nil_lcAt hr'
      obtain ⟨hrΔ, h_annot, hclose⟩ := closeOpen_typed_body (m' := m') hfresh hann hvars hr'
      have h_wt : List.Rel₂ (LExpr.HasTypeA [aty]) ([(x, (.bvar m' 0 : LExprM T))].map Prod.snd)
          [aty] := .cons (.bvar rfl) .nil
      refine ⟨.quant htr hclose, fun fv vt bv => ?_⟩
      cases bv
      refine denote_quant_congr hclose hb _ h fun v => ?_
      let fv' := fv.withArgs [(x, LMonoTy.substTyVars vt aty)] (.cons v .nil)
      have h1 := substFvarsLifting_denote tc op fv vt (.cons v .nil) hrΔ hclose
        (sortBindings := [(x, LMonoTy.substTyVars vt aty)]) (.cons v .nil) rfl rfl
        (tys := [aty]) rfl rfl h_wt (by simp [denoteArgs, denote_bvar]; rfl) h_annot
      rw [h1, denote_irrel_of_lcAt tc op fv' vt hlc hrΔ hr' _ .nil, eqr fv' vt .nil,
        varOpen_denote tc op fv' vt hb hopen]
      have hx : fv' x (LMonoTy.substTyVars vt aty) = v := by
        simp [fv', IdentInterp.withArgs]
      rw [hx]
      refine denote_ext tc vt (fun _ _ _ => rfl) (fun y t hy => ?_) (fun _ _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) _ _
      have hne : y ≠ x := fun hyx => hfresh (some t) (hyx ▸ hy)
      simp [fv', IdentInterp.withArgs, hne]
  · intro y hy
    simp only [LExpr.freeVars, List.mem_append] at hy ⊢
    exact hy.imp id (closeOpen_freeVars hvars y)


/-- **Opening an abstraction onto a fresh variable, rewriting its body and binding the
    variable again preserves meaning**, as `closeOpen_rewritesClosed` does for a quantifier. The
    variable `x` must not occur free in the body, and every free variable of the body must carry
    a type annotation. -/
theorem closeOpen_rewritesClosed_abs {m m' : T.mono.base.Metadata} {n : String}
    {ty : Option LMonoTy}
    {body r : LExprM T} {x : T.Identifier}
    (hfresh : ∀ t, (x, t) ∉ LExpr.freeVars body)
    (hann : ∀ y t, (y, t) ∈ LExpr.freeVars body → t.isSome)
    (hr : LExpr.RewritesClosed tc op (LExpr.varOpen 0 (x, ty) body) r) :
    LExpr.RewritesClosed tc op (.abs m n ty body)
      (.abs m n ty (LExpr.substFvarsLifting r [(x, .bvar m' 0)])) := by
  have hvars : ∀ y, y ∈ LExpr.freeVars r → y ∈ LExpr.freeVars body ∨ y = (x, ty) :=
    fun y hy => freeVars_varOpen (hr.2 y hy)
  refine ⟨?_, ?_⟩
  · intro τ h
    cases ty with
    | none => cases h
    | some aty =>
      obtain ⟨rty, hτ, hb⟩ := HasTypeA.abs_inv h
      subst hτ
      have hopen := varOpen_HasTypeA (x := x) hb
      obtain ⟨hr', eqr⟩ := hr.1 _ hopen
      have hlc := HasTypeA_nil_lcAt hr'
      obtain ⟨hrΔ, h_annot, hclose⟩ := closeOpen_typed_body (m' := m') hfresh hann hvars hr'
      have h_wt : List.Rel₂ (LExpr.HasTypeA [aty]) ([(x, (.bvar m' 0 : LExprM T))].map Prod.snd)
          [aty] := .cons (.bvar rfl) .nil
      refine ⟨.abs hclose, fun fv vt bv => ?_⟩
      cases bv
      rw [denote_abs .nil hclose _, denote_abs .nil hb h]
      funext v
      let fv' := fv.withArgs [(x, LMonoTy.substTyVars vt aty)] (.cons v .nil)
      have h1 := substFvarsLifting_denote tc op fv vt (.cons v .nil) hrΔ hclose
        (sortBindings := [(x, LMonoTy.substTyVars vt aty)]) (.cons v .nil) rfl rfl
        (tys := [aty]) rfl rfl h_wt (by simp [denoteArgs, denote_bvar]; rfl) h_annot
      rw [h1, denote_irrel_of_lcAt tc op fv' vt hlc hrΔ hr' _ .nil, eqr fv' vt .nil,
        varOpen_denote tc op fv' vt hb hopen]
      have hx : fv' x (LMonoTy.substTyVars vt aty) = v := by
        simp [fv', IdentInterp.withArgs]
      rw [hx]
      refine denote_ext tc vt (fun _ _ _ => rfl) (fun y t hy => ?_) (fun _ _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) _ _
      have hne : y ≠ x := fun hyx => hfresh (some t) (hyx ▸ hy)
      simp [fv', IdentInterp.withArgs, hne]
  · intro y hy
    simp only [LExpr.freeVars] at hy ⊢
    exact closeOpen_freeVars hvars y hy

end -- public section

end Lambda
