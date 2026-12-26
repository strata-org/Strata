/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.LExpr

/-!
## Embedding the expressions that read variables into any location type

An expression whose locations are all variables is an expression of every location type, by
reading each variable as the location that is it.  Typing, annotation and denotation commute with
this embedding, given that the state of the larger location type gives each variable the value
the variable state gives it.  Core's expressions are thereby the fragment of every other
language's expressions that reads only variables, and the semantics of the other language is Core's
there.
-/

namespace Lambda

public section

namespace LExpr

variable {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]

/-- Rebuilding the location that is a variable, with any children, gives that location. -/
class EmbedsVars (T : LExprParamsT) (L : Type) (I : outParam Type) [LocShape T L I] : Prop where
  mapChildren_ofVar : ∀ (x : Identifier I)
    (f : (c : LExpr T L) → c ∈ LocShape.children (T := T) (I := I) (LocShape.ofVar (T := T) x : L) →
      LExpr T L),
    LocShape.mapChildren (T := T) (I := I) (LocShape.ofVar (T := T) x : L) f =
      LocShape.ofVar (T := T) x

/-- The variable locations of Core are rebuilt as themselves. -/
instance {T : LExprParamsT} {I : Type} : EmbedsVars T (Identifier I) I where
  mapChildren_ofVar _ _ := rfl

/-- The expression of any location type that reads the variables an expression reads. -/
@[expose] def embedVars : LExpr T.mono (Identifier I) → LExpr T.mono L
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m x ty => .read m (LocShape.ofVar (T := T.mono) x) ty
  | .abs m n ty e => .abs m n ty (embedVars e)
  | .quant m k n ty tr e => .quant m k n ty (embedVars tr) (embedVars e)
  | .app m f e => .app m (embedVars f) (embedVars e)
  | .ite m c t e => .ite m (embedVars c) (embedVars t) (embedVars e)
  | .eq m a b => .eq m (embedVars a) (embedVars b)

/-- Annotating the free variables commutes with the embedding. -/
theorem annotateFvars_embedVars [EmbedsVars T.mono L I] (ann : Identifier I → Option LMonoTy)
    (e : LExpr T.mono (Identifier I)) :
    annotateFvars (T := T) (I := I) ann (embedVars (L := L) e) =
      embedVars (L := L) (annotateFvars (T := T) (I := I) ann e) := by
  induction e with
  | const => simp [embedVars]
  | op => simp [embedVars]
  | bvar => simp [embedVars]
  | read m x ty =>
    simp [embedVars, EmbedsVars.mapChildren_ofVar, LawfulLocShape.toVar?_ofVar]
  | abs _ _ _ e ih => simp [embedVars, ih]
  | quant _ _ _ _ tr e ihtr ihe => simp [embedVars, ihtr, ihe]
  | app _ f e ihf ihe => simp [embedVars, ihf, ihe]
  | ite _ c t e ihc iht ihe => simp [embedVars, ihc, iht, ihe]
  | eq _ a b iha ihb => simp [embedVars, iha, ihb]

/-- Type checking commutes with the embedding. -/
theorem typeCheck_embedVars (Δ : List LMonoTy) (e : LExpr T.mono (Identifier I)) :
    typeCheck (T := T) (L := L) (I := I) Δ (embedVars e) =
      typeCheck (T := T) (L := Identifier I) (I := I) Δ e := by
  induction e generalizing Δ with
  | const => simp [embedVars]
  | op _ _ ty => cases ty <;> simp [embedVars]
  | bvar => simp [embedVars]
  | read _ x ty =>
    cases ty <;> simp [embedVars, LawfulLocShape.children_ofVar]
  | abs _ _ ty e ih => cases ty <;> simp [embedVars, ih]
  | quant _ _ _ ty tr e ihtr ihe => cases ty <;> simp [embedVars, ihtr, ihe]
  | app _ f e ihf ihe => simp [embedVars, ihf, ihe]
  | ite _ c t e ihc iht ihe => simp [embedVars, ihc, iht, ihe]
  | eq _ a b iha ihb => simp [embedVars, iha, ihb]

/-- The embedding does not change the variables an expression reads. -/
theorem getVars_embedVars (e : LExpr T.mono (Identifier I)) :
    LExpr.LExpr.getVars (I := I) (embedVars (L := L) e) = LExpr.LExpr.getVars (I := I) e := by
  induction e with
  | const => simp [embedVars]
  | op => simp [embedVars]
  | bvar => simp [embedVars]
  | read m x ty =>
    simp [embedVars, LawfulLocShape.vars_ofVar, LawfulLocShape.children_ofVar]
  | abs _ _ _ e ih => simp [embedVars, ih]
  | quant _ _ _ _ tr e ihtr ihe => simp [embedVars, ihtr, ihe]
  | app _ f e ihf ihe => simp [embedVars, ihf, ihe]
  | ite _ c t e ihc iht ihe => simp [embedVars, ihc, iht, ihe]
  | eq _ a b iha ihb => simp [embedVars, iha, ihb]

/-- Well-typed expressions stay well typed under the embedding. -/
theorem HasTypeA.embedVars {Δ : List LMonoTy} {e : LExpr T.mono (Identifier I)} {τ : LMonoTy}
    (h : HasTypeA Δ e τ) : HasTypeA Δ (embedVars (L := L) e) τ :=
  (HasTypeA_iff_typeCheck (I := I) _ _ _).2
    ((typeCheck_embedVars Δ e).trans ((HasTypeA_iff_typeCheck (I := I) _ _ _).1 h))

/-- Denotations of equal expressions are equal. -/
theorem denote_cast_expr {V : Type} {tc : TyConstrInterp} {op : OpInterp tc}
    [LocValuation tc L V] {fv : V} {vt : TyVarVal} {Δ : List LMonoTy}
    {bv : BVarVal tc vt Δ} {e₁ e₂ : LExpr T.mono L} {τ : LMonoTy} (he : e₁ = e₂)
    (h₁ : HasTypeA Δ e₁ τ) (h₂ : HasTypeA Δ e₂ τ) :
    LExpr.denote tc op fv vt bv e₁ τ h₁ = LExpr.denote tc op fv vt bv e₂ τ h₂ := by
  subst he; rfl

end LExpr

end

section

namespace LExpr

variable {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]

/-- The embedding preserves denotation relationally: a valuation of the larger location type that
gives each variable location the value the variable valuation gives the variable. -/
theorem Denotes.embedVars {V₁ V₂ : Type} {tc : TyConstrInterp} {op : OpInterp tc}
    [LocValuation tc (Identifier I) V₁] [LocValuation tc L V₂] [EmbedsVars T.mono L I]
    {fv₁ : V₁} {fv₂ : V₂} {vt : TyVarVal}
    (hval : ∀ (x : Identifier I) (s : LSort),
      LocValuation.val (tcInterp := tc) fv₂ (LocShape.ofVar (T := T.mono) x : L) [] s =
        LocValuation.val (tcInterp := tc) fv₁ x [] s)
    {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} {e : LExpr T.mono (Identifier I)} {τ : LMonoTy}
    {h : HasTypeA Δ e τ} {v : TyDenote tc vt τ}
    (hD : Denotes tc op fv₁ vt bv e τ h v) :
    Denotes tc op fv₂ vt bv (embedVars (L := L) e) τ (HasTypeA.embedVars h) v := by
  induction hD with
  | const bvarVal => exact .const bvarVal
  | op bvarVal => exact .op bvarVal
  | read bvarVal hch ih =>
    rename_i m l ty h τs hs vs
    have hs1 : LocShape.children (T := T.mono) (I := I) (LocShape.ofVar (T := T.mono) l : L) = [] :=
      LawfulLocShape.children_ofVar l
    have D := @Denotes.read T L I _ _ V₂ tc op _ fv₂ vt _ bvarVal m
      (LocShape.ofVar (T := T.mono) l : L) ty (HasTypeA.embedVars (L := L) h)
      (fun c hc => absurd hc (by rw [hs1]; simp)) (fun c hc => absurd hc (by rw [hs1]; simp))
      (fun c hc => absurd hc (by rw [hs1]; simp)) (fun c hc => absurd hc (by rw [hs1]; simp))
    have key : ∀ (xs ys : List (Σ s : LSort, SortDenote tc s)) (s : LSort), xs = [] → ys = [] →
        LocValuation.val (tcInterp := tc) fv₂ (LocShape.ofVar (T := T.mono) l : L) xs s =
          LocValuation.val (tcInterp := tc) fv₁ l ys s := by
      intro xs ys s hx hy
      subst hx hy
      exact hval l s
    refine Eq.mp (congrArg (fun w => Denotes tc op fv₂ vt bvarVal
      (LExpr.embedVars (L := L) (LExpr.read m l (some ty) : LExpr T.mono (Identifier I))) ty
      (LExpr.HasTypeA.embedVars h) w) ?_) D
    exact key _ _ _ (by simp [hs1]) (by simp)
  | bvar bvarVal => exact .bvar bvarVal
  | abs bvarVal _ ih => exact .abs bvarVal ih
  | app bvarVal _ _ ihf iha => exact .app bvarVal ihf iha
  | ite_true bvarVal _ _ ihc iht => exact .ite_true bvarVal ihc iht
  | ite_false bvarVal _ _ ihc ihe => exact .ite_false bvarVal ihc ihe
  | eq_true bvarVal _ _ ih1 ih2 => exact .eq_true bvarVal ih1 ih2
  | eq_false bvarVal _ _ hne ih1 ih2 => exact .eq_false bvarVal ih1 ih2 hne
  | quant_all_true bvarVal _ ih => exact .quant_all_true bvarVal ih
  | quant_all_false bvarVal w _ ih => exact .quant_all_false bvarVal w ih
  | quant_exist_true bvarVal w _ ih => exact .quant_exist_true bvarVal w ih
  | quant_exist_false bvarVal _ ih => exact .quant_exist_false bvarVal ih

end LExpr

end

public section

namespace LExpr

variable {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]

/-- The denotation of an embedded expression is the denotation of the expression, given a valuation
of the larger location type that gives each variable location the value the variable valuation
gives the variable. -/
theorem denote_embedVars {V₁ V₂ : Type} {tc : TyConstrInterp} {op : OpInterp tc}
    [LocValuation tc (Identifier I) V₁] [LocValuation tc L V₂] [EmbedsVars T.mono L I]
    {fv₁ : V₁} {fv₂ : V₂} {vt : TyVarVal}
    (hval : ∀ (x : Identifier I) (s : LSort),
      LocValuation.val (tcInterp := tc) fv₂ (LocShape.ofVar (T := T.mono) x : L) [] s =
        LocValuation.val (tcInterp := tc) fv₁ x [] s)
    {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} {e : LExpr T.mono (Identifier I)} {τ : LMonoTy}
    (h : HasTypeA Δ e τ) :
    LExpr.denote tc op fv₂ vt bv (embedVars (L := L) e) τ (HasTypeA.embedVars h) =
      LExpr.denote tc op fv₁ vt bv e τ h :=
  (Denotes_denote (Denotes.embedVars hval (denote_Denotes tc op fv₁ vt bv e τ h))).symm

/-- **Simulation.**  Evaluating the embedding of an expression in a state of a larger location type
is evaluating the expression in a state of the variables, provided the larger state gives each
variable the annotation, the definedness and the value the variable state gives it. -/
theorem denoteEval_embedVars [DecidableEq T.IDMeta] [EmbedsVars T.mono L I]
    {S₁ S₂ : Type 1} [LocState T (Identifier I) I S₁] [LocState T L I S₂]
    (M : ModeledFactory T) (σ₁ : S₁) (σ₂ : S₂)
    (hann : LocState.ann (T := T) (L := L) σ₂ = LocState.ann (T := T) (L := Identifier I) σ₁)
    (hdef : ∀ e : LExpr T.mono (Identifier I),
      LocState.defines (T := T) (L := L) σ₂ M.model.tcInterp (embedVars e) ↔
        LocState.defines (T := T) (L := Identifier I) σ₁ M.model.tcInterp e)
    (hval : ∀ (x : Identifier I) (s : LSort),
      (letI := M.model.allInhabited
       letI := LocState.valInst (T := T) (L := L) (S := S₂) M.model.tcInterp
       LocValuation.val (tcInterp := M.model.tcInterp)
         (LocState.valuation (T := T) (L := L) M.model.tcInterp M.model.opInterp σ₂)
         (LocShape.ofVar (T := T.mono) x : L) [] s) =
      (letI := M.model.allInhabited
       letI := LocState.valInst (T := T) (L := Identifier I) (S := S₁) M.model.tcInterp
       LocValuation.val (tcInterp := M.model.tcInterp)
         (LocState.valuation (T := T) (L := Identifier I) M.model.tcInterp M.model.opInterp σ₁)
         x [] s))
    (e : LExpr T.mono (Identifier I)) :
    LExpr.denoteEval M σ₂ (embedVars (L := L) e) = LExpr.denoteEval M σ₁ e := by
  have hA : annotateFvars (T := T) (I := I) (LocState.ann (T := T) (L := L) σ₂)
      (embedVars (L := L) e) =
      embedVars (L := L)
        (annotateFvars (T := T) (I := I) (LocState.ann (T := T) (L := Identifier I) σ₁) e) := by
    rw [annotateFvars_embedVars, hann]
  have hT : typeCheck (T := T) (L := L) (I := I) []
      (annotateFvars (T := T) (I := I) (LocState.ann (T := T) (L := L) σ₂) (embedVars (L := L) e)) =
      typeCheck (T := T) (L := Identifier I) (I := I) []
        (annotateFvars (T := T) (I := I) (LocState.ann (T := T) (L := Identifier I) σ₁) e) := by
    rw [hA, typeCheck_embedVars]
  unfold LExpr.denoteEval
  by_cases hd : LocState.defines (T := T) (L := Identifier I) σ₁ M.model.tcInterp e
  · rw [ite_eq_left ((hdef e).2 hd), ite_eq_left hd]
    split
    · rename_i τ h₂
      split
      · rename_i hg
        split
        · rename_i τ' h₁
          have hτ : τ' = τ := by
            rw [hT] at h₂
            exact Option.some.inj (h₁.symm.trans h₂)
          subst hτ
          rw [ite_eq_left hg]
          congr 1
          unfold LExpr.denoteEvalResult
          letI := M.model.allInhabited
          letI i₂ := LocState.valInst (T := T) (L := L) (S := S₂) M.model.tcInterp
          letI i₁ := LocState.valInst (T := T) (L := Identifier I) (S := S₁) M.model.tcInterp
          have h₁' := LExpr.typeCheck_to_HasTypeA h₁
          have key := (denote_cast_expr (op := M.model.opInterp) (vt := M.tyVarVal) (bv := .nil) hA
            (LExpr.typeCheck_to_HasTypeA h₂) (HasTypeA.embedVars h₁')).trans
            (denote_embedVars (op := M.model.opInterp) (vt := M.tyVarVal) (bv := .nil)
              (fun x s => hval x s) h₁')
          exact congrArg (SemValue.mk M.model.tcInterp (LMonoTy.substTyVars M.tyVarVal τ')) key
        · rename_i h₁
          rw [hT] at h₂
          exact absurd (h₁.symm.trans h₂) (by simp)
      · rename_i hg
        split
        · rename_i τ' h₁
          have hτ : τ' = τ := by
            rw [hT] at h₂
            exact Option.some.inj (h₁.symm.trans h₂)
          subst hτ
          rw [ite_eq_right hg]
        · rename_i h₁
          rw [hT] at h₂
          try exact absurd (h₁.symm.trans h₂) (by simp)
    · rename_i h₂
      split
      · rename_i τ' h₁
        rw [hT] at h₂
        exact absurd (h₁.symm.trans h₂) (by simp)
      · rfl
  · rw [ite_eq_right (fun h => hd ((hdef e).1 h)), ite_eq_right hd]

end LExpr

end

end Lambda
