/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.DL.Lambda.Denote.LExprDenote
public import Strata.DL.Lambda.LExprWF
public import Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWFProps

import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.Util.Tactics

/-!
## Substitution and Denotation

Proves that bound-variable operations commute with denotation.

- `substK_denote` — generalized depth-k substitution commutes with `denote`
- `subst_denote` / `varOpen_denote` — substitution and variable opening commute with `denote`
- `liftBVars_denote` — lifting bound variable indices preserves denotation
- `Den.liftBVars_one` — the same for a `Den` fact, past one more binder
- `betaReduceK_typeCheck` / `betaReduceK_denote` — substituting for a bound variable at any
  depth keeps the type and denotes the body at the replacement's value
- `substFvarsLifting_denote` — free variable substitution with lifting commutes with `denote`
- `denote_varClose` / `denote_varClose_of_agree` — closing a free variable into a bound one
  commutes with `denote`, the bound variable holding the free variable's value
- `IdentInterp.withArgs_cons_self` / `IdentInterp.withArgs_cons_of_ne` — reading a variable
  valuation that `withArgs` overrides
-/

namespace Lambda

variable {T : LExprParams}
variable (tcInterp : TyConstrInterp)
variable (opInterp : OpInterp tcInterp)
variable (fvarVal : FreeVarVal T tcInterp)
variable (vt : TyVarVal)

/-! ### Generalized substK_denote -/

/-- Generalized substitution lemma: `substK k` at depth `k` in a context
    `Δ₁ ++ [aty]` with `|Δ₁| = k`. The substituted value `v` must be locally
    closed and well-typed in the empty context. -/
theorem substK_denote
    {body : LExprM T} {s : T.mono.base.Metadata → LExprM T}
    {aty τ : LMonoTy}
    {Δ₁ : List LMonoTy}
    {val : TyDenote tcInterp vt aty}
    (bvarVal₁ : BVarVal tcInterp vt Δ₁)
    (h_body : LExpr.HasTypeA (Δ₁ ++ [aty]) body τ)
    (h_v : ∀ m, LExpr.HasTypeA [] (s m) aty)
    (h_subst : LExpr.HasTypeA Δ₁ (LExpr.substK Δ₁.length s body) τ)
    (h_lc : ∀ m, LExpr.lcAt 0 (s m) = true)
    (h_denote_eq : ∀ m, LExpr.denote tcInterp opInterp fvarVal vt .nil (s m) aty (h_v m) = val)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal₁
        (LExpr.substK Δ₁.length s body) τ h_subst =
      LExpr.denote tcInterp opInterp fvarVal vt
        (HList.append bvarVal₁ (.cons val .nil))
        body τ h_body := by
  induction body generalizing Δ₁ τ with
  | const m c =>
    simp only [LExpr.substK] at h_subst ⊢
    have h1 := HasTypeA.const_inv h_subst
    have h2 := HasTypeA.const_inv h_body
    subst h1
    exact (Denotes_denote (Denotes.const bvarVal₁)).symm.trans
          (Denotes_denote (Denotes.const _))
  | op m o ty =>
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_body) (by simp)
    | some ty =>
      simp only [LExpr.substK] at h_subst ⊢
      have h1 := HasTypeA.op_inv h_subst; subst h1
      exact (Denotes_denote (Denotes.op bvarVal₁)).symm.trans
            (Denotes_denote (Denotes.op _))
  | read m x ty =>
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_body) (by simp)
    | some ty =>
      simp only [LExpr.substK, LocShape.mapChildren_identifier] at h_subst ⊢
      have h1 := HasTypeA.fvar_inv h_subst; subst h1
      exact (Denotes_denote (Denotes.read_var bvarVal₁)).symm.trans
            (Denotes_denote (Denotes.read_var _))
  | bvar m i =>
    simp only [LExpr.substK]
    split
    · rename_i h_eq
      have h_ieq : i = Δ₁.length := by grind
      subst h_ieq
      simp only [LExpr.substK, BEq.rfl, ↓reduceIte] at h_subst
      have h_lookup := HasTypeA.bvar_inv h_body
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos,
    Std.le_refl, List.getElem_append_right, Nat.sub_self, List.getElem_cons_zero, Option.some.injEq] at h_lookup; subst h_lookup
      rw [denote_irrel_of_lcAt tcInterp opInterp fvarVal vt (h_lc m) h_subst (h_v m) bvarVal₁ .nil]
      rw [h_denote_eq m]
      rw [denote_bvar tcInterp opInterp fvarVal vt _ h_body]
      exact (HList.get_append_cons_self bvarVal₁
        val .nil
        (HasTypeA.bvar_inv h_body)).symm
    · rename_i h_ne
      simp only [LExpr.substK, h_ne, Bool.false_eq_true, ↓reduceIte] at h_subst
      rw [denote_bvar tcInterp opInterp fvarVal vt bvarVal₁ h_subst,
          denote_bvar tcInterp opInterp fvarVal vt _ h_body]
      exact (HList.get_append_left bvarVal₁ _ i (HasTypeA.bvar_inv h_body) (HasTypeA.bvar_inv h_subst)).symm
  | app m fn arg ih_fn ih_arg =>
    simp only [LExpr.substK] at h_subst ⊢
    let ⟨aty_b, h_fn_b, h_arg_b⟩ := HasTypeA.app_inv h_body
    let ⟨aty_s, h_fn_s, h_arg_s⟩ := HasTypeA.app_inv h_subst
    have h_aty : aty_s = aty_b := by
      have h1 := LExpr.HasTypeA_to_typeCheck h_fn_s
      rw [substK_typeCheck h_v] at h1
      have h2 := LExpr.HasTypeA_to_typeCheck h_fn_b
      rw [h1] at h2; cases h2; rfl
    subst h_aty
    rw [denote_app bvarVal₁ h_fn_s h_arg_s h_subst,
        denote_app _ h_fn_b h_arg_b h_body,
        ih_fn bvarVal₁ h_fn_b h_fn_s,
        ih_arg bvarVal₁ h_arg_b h_arg_s]
  | abs m name ty sub_body ih =>
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_body) (by simp)
    | some aty' =>
      simp only [LExpr.substK] at h_subst ⊢
      let ⟨rty_b, h_eq_b, h_body_b⟩ := HasTypeA.abs_inv h_body
      let ⟨rty_s, h_eq_s, h_body_s⟩ := HasTypeA.abs_inv h_subst
      subst h_eq_b
      cases h_eq_s
      rw [denote_abs bvarVal₁ h_body_s h_subst,
          denote_abs _ h_body_b h_body]
      funext x
      exact ih (.cons x bvarVal₁) h_body_b h_body_s
  | ite m c t e ih_c ih_t ih_e =>
    simp only [LExpr.substK] at h_subst ⊢
    let ⟨h_c_b, h_t_b, h_e_b⟩ := HasTypeA.ite_inv h_body
    let ⟨h_c_s, h_t_s, h_e_s⟩ := HasTypeA.ite_inv h_subst
    rw [denote_ite bvarVal₁ h_c_s h_t_s h_e_s h_subst,
        denote_ite _ h_c_b h_t_b h_e_b h_body,
        ih_c bvarVal₁ h_c_b h_c_s,
        ih_t bvarVal₁ h_t_b h_t_s,
        ih_e bvarVal₁ h_e_b h_e_s]
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.substK] at h_subst ⊢
    let ⟨ty_b, h_τ_b, h_1_b, h_2_b⟩ := HasTypeA.eq_inv h_body
    let ⟨ty_s, h_τ_s, h_1_s, h_2_s⟩ := HasTypeA.eq_inv h_subst
    subst h_τ_b
    have h_ty : ty_s = ty_b := by
      have h1 := LExpr.HasTypeA_to_typeCheck h_1_s
      rw [substK_typeCheck h_v] at h1
      have h2 := LExpr.HasTypeA_to_typeCheck h_1_b
      rw [h1] at h2; cases h2; rfl
    subst h_ty
    by_cases heq : LExpr.denote tcInterp opInterp fvarVal vt bvarVal₁
        (LExpr.substK Δ₁.length s e1) ty_s h_1_s =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal₁
        (LExpr.substK Δ₁.length s e2) ty_s h_2_s
    · rw [denote_eq_true bvarVal₁ h_1_s h_2_s h_subst heq,
          denote_eq_true _ h_1_b h_2_b h_body
            (by rw [← ih1 bvarVal₁ h_1_b h_1_s, ← ih2 bvarVal₁ h_2_b h_2_s]; exact heq)]
    · rw [denote_eq_false bvarVal₁ h_1_s h_2_s h_subst heq,
          denote_eq_false _ h_1_b h_2_b h_body
            (by rw [← ih1 bvarVal₁ h_1_b h_1_s, ← ih2 bvarVal₁ h_2_b h_2_s]; exact heq)]
  | quant m qk name qty tr sub_body ih_tr ih_body =>
    cases qty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_body) (by simp)
    | some qty' =>
      simp only [LExpr.substK] at h_subst ⊢
      let ⟨_, h_τ_b, h_tr_b, h_body_b⟩ := HasTypeA.quant_inv h_body
      let ⟨_, h_τ_s, h_tr_s, h_body_s⟩ := HasTypeA.quant_inv h_subst
      subst h_τ_b
      exact denote_quant_congr h_body_s h_body_b h_subst h_body fun x => by
        specialize ih_body (.cons x bvarVal₁) h_body_b h_body_s
        simp only [List.length_cons, List.cons_append] at ih_body
        exact ih_body

/-- Bound-variable substitution commutes with denotation. -/
theorem subst_denote
    {body : LExprM T} {v : LExprM T}
    {aty τ : LMonoTy}
    (h_body : LExpr.HasTypeA [aty] body τ)
    (h_v : LExpr.HasTypeA [] v aty)
    (h_subst : LExpr.HasTypeA [] (LExpr.subst (fun _ => v) body) τ)
    (h_lc : LExpr.lcAt 0 v = true)
    : LExpr.denote tcInterp opInterp fvarVal vt .nil
        (LExpr.subst (fun _ => v) body) τ h_subst =
      LExpr.denote tcInterp opInterp fvarVal vt
        (.cons (LExpr.denote tcInterp opInterp fvarVal vt .nil v aty h_v) .nil) body τ h_body := by
  exact substK_denote (Δ₁ := []) (s := fun _ => v)
    (val := LExpr.denote tcInterp opInterp fvarVal vt .nil v aty h_v)
    (bvarVal₁ := HList.nil) (h_body := h_body) (h_v := fun _ => h_v)
    (h_subst := h_subst) (h_lc := fun _ => h_lc) (h_denote_eq := fun _ => rfl)

/-- `varOpen` commutes with denotation: opening a bound variable with a free
variable `x` and then denoting under `fvarVal` is the same as denoting the
original body under `bvarVal` extended with `fvarVal x`. -/
public theorem varOpen_denote
    {body : LExprM T} {x : Identifier T.IDMeta}
    {aty τ : LMonoTy}
    (h_body : LExpr.HasTypeA [aty] body τ)
    (h_open : LExpr.HasTypeA [] (LExpr.varOpen 0 (x, some aty) body) τ)
    : LExpr.denote tcInterp opInterp fvarVal vt .nil
        (LExpr.varOpen 0 (x, some aty) body) τ h_open =
      LExpr.denote tcInterp opInterp fvarVal vt
        (.cons (fvarVal x (LMonoTy.substTyVars vt aty)) .nil) body τ h_body := by
  unfold LExpr.varOpen
  exact substK_denote (Δ₁ := []) (s := fun m => .read m x (some aty))
    (val := fvarVal x (LMonoTy.substTyVars vt aty))
    (bvarVal₁ := HList.nil) (h_body := h_body)
    (h_v := fun m => LExpr.typeCheck_to_HasTypeA (by simp))
    (h_subst := h_open)
    (h_lc := fun _ => by simp [LExpr.lcAt])
    (h_denote_eq := fun m => by rw [denote_fvar _ _ _ _ _ _])

/-! ### Closing a free variable -/

/-- Closing the free variable `x` past the context `Δ₁` types the result in the extended
    context as `e` types in `Δ₁`, when `e` has no loose bound variable there. -/
theorem typeCheck_varClose [DecidableEq T.IDMeta] [BEq T.Metadata] [LawfulBEq T.Metadata]
    {Δ₁ : List LMonoTy} {x : Identifier T.IDMeta} {τx : LMonoTy} {e : LExprM T}
    (hlc : e.lcAt Δ₁.length = true) :
    LExpr.typeCheck (Δ₁ ++ [τx]) (LExpr.varClose Δ₁.length (x, some τx) e) =
      LExpr.typeCheck Δ₁ e := by
  have heq : LExpr.substK Δ₁.length (fun m => .read m x (some τx))
      (LExpr.varClose Δ₁.length (x, some τx) e) = e :=
    LExpr.varOpen_varClose_when_lcAt (x := (x, some τx)) hlc (Nat.le_refl _)
  rw [← substK_typeCheck (s := fun m => .read m x (some τx))
    (fun m => LExpr.typeCheck_to_HasTypeA (by simp)), heq]

/-- Denotations of equal expressions agree. -/
theorem denote_congr_expr {Δ : List LMonoTy} {bv : BVarVal tcInterp vt Δ}
    {e₁ e₂ : LExprM T} {τ : LMonoTy} (h : e₁ = e₂)
    (h₁ : LExpr.HasTypeA Δ e₁ τ) (h₂ : LExpr.HasTypeA Δ e₂ τ) :
    LExpr.denote tcInterp opInterp fvarVal vt bv e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt bv e₂ τ h₂ := by
  subst h; rfl

/-- **Closing a free variable.**  Turning the free variable `x` of `e` into the bound variable
    past the context `Δ₁` keeps the denotation, the new bound variable holding the value of
    `x`. -/
theorem denote_varClose [DecidableEq T.IDMeta] [BEq T.Metadata] [LawfulBEq T.Metadata]
    {Δ₁ : List LMonoTy} (bv₁ : BVarVal tcInterp vt Δ₁) {e : LExprM T} {τ τx : LMonoTy}
    {x : Identifier T.IDMeta} (he : LExpr.HasTypeA Δ₁ e τ)
    (hc : LExpr.HasTypeA (Δ₁ ++ [τx]) (LExpr.varClose Δ₁.length (x, some τx) e) τ) :
    LExpr.denote tcInterp opInterp fvarVal vt bv₁ e τ he =
      LExpr.denote tcInterp opInterp fvarVal vt
        (bv₁.append (.cons (fvarVal x (τx.substTyVars vt)) .nil))
        (LExpr.varClose Δ₁.length (x, some τx) e) τ hc := by
  have heq : LExpr.substK Δ₁.length (fun m => .read m x (some τx))
      (LExpr.varClose Δ₁.length (x, some τx) e) = e :=
    LExpr.varOpen_varClose_when_lcAt (x := (x, some τx)) (HasTypeA_lcAt he) (Nat.le_refl _)
  have he' : LExpr.HasTypeA Δ₁ (LExpr.substK Δ₁.length (fun m => .read m x (some τx))
      (LExpr.varClose Δ₁.length (x, some τx) e)) τ := by rw [heq]; exact he
  have hs := substK_denote tcInterp opInterp fvarVal vt (s := fun m => .read m x (some τx))
    (val := fvarVal x (τx.substTyVars vt)) bv₁ hc
    (fun m => LExpr.typeCheck_to_HasTypeA (by simp))
    he' (fun _ => by simp [LExpr.lcAt]) (fun m => by rw [denote_fvar _ _ _ _ _ _])
  exact (denote_congr_expr tcInterp opInterp fvarVal vt heq.symm he he').trans hs

/-- **Closing a free variable, under another valuation.**  Turning the free variable `x` of
    `e` into the bound variable past the context `Δ₁`, holding `val`, keeps the denotation
    under `fvarVal'` reading `val` at `x`, when the denotation of the result is under a
    valuation `fvarVal` that agrees with `fvarVal'` on the other free variables of `e`. -/
theorem denote_varClose_of_agree [DecidableEq T.IDMeta] [BEq T.Metadata]
    [LawfulBEq T.Metadata] {fvarVal' : FreeVarVal T tcInterp} {Δ₁ : List LMonoTy}
    (bv₁ : BVarVal tcInterp vt Δ₁) {e : LExprM T} {τ τx : LMonoTy}
    {x : Identifier T.IDMeta} {val : TyDenote tcInterp vt τx} (he : LExpr.HasTypeA Δ₁ e τ)
    (hc : LExpr.HasTypeA (Δ₁ ++ [τx]) (LExpr.varClose Δ₁.length (x, some τx) e) τ)
    (hx : fvarVal' x (τx.substTyVars vt) = val)
    (hfv : ∀ y ty, (y, some ty) ∈ e.freeVars → ¬(y = x ∧ ty = τx) →
      fvarVal' y (ty.substTyVars vt) = fvarVal y (ty.substTyVars vt)) :
    LExpr.denote tcInterp opInterp fvarVal' vt bv₁ e τ he =
      LExpr.denote tcInterp opInterp fvarVal vt (bv₁.append (.cons val .nil))
        (LExpr.varClose Δ₁.length (x, some τx) e) τ hc := by
  rw [denote_varClose tcInterp opInterp fvarVal' vt bv₁ he hc, hx]
  refine denote_ext tcInterp vt (fun _ _ _ => rfl) (fun y ty hy => ?_) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) hc hc
  obtain ⟨hy, hne⟩ := LExpr.mem_freeVars_varClose.mp hy
  exact hfv y ty hy (fun ⟨h1, h2⟩ => hne ⟨h1, by rw [h2]⟩)

/-! ### liftBVars and denotation -/

/-- `liftBVars` preserves `typeCheck`: lifting bvar indices past an inserted
block doesn't change the type. -/
theorem liftBVars_typeCheck
    (e : LExprM T)
    {Δ₁ Δ_insert Δ_outer : List LMonoTy}
    : LExpr.typeCheck (Δ₁ ++ Δ_insert ++ Δ_outer) (LExpr.liftBVars Δ_insert.length e Δ₁.length)
      = LExpr.typeCheck (Δ₁ ++ Δ_outer) e := by
  induction e generalizing Δ₁ with
  | const => simp [LExpr.liftBVars]
  | op m o ty => cases ty <;> simp [LExpr.liftBVars]
  | read m name ty => cases ty <;> simp [LExpr.liftBVars]
  | bvar m i =>
    simp only [LExpr.liftBVars, LExpr.typeCheck]
    split
    · -- i ≥ Δ₁.length: shifted to i + Δ_insert.length
      rename_i h_ge
      simp only [LExpr.typeCheck]
      grind
    · -- i < Δ₁.length: not shifted
      rename_i h_lt
      simp only [LExpr.typeCheck]
      grind
  | abs m name ty body ih =>
    simp only [List.append_assoc, LExpr.liftBVars]
    cases ty with
    | none => simp
    | some aty =>
      simp
      specialize ih (Δ₁ := aty :: Δ₁)
      grind
  | quant m qk name ty tr body ih_tr ih_body =>
    simp only [List.append_assoc, LExpr.liftBVars]
    cases ty with
    | none => simp
    | some qty =>
      simp
      specialize ih_tr (Δ₁ := qty :: Δ₁)
      specialize ih_body (Δ₁ := qty :: Δ₁)
      grind
  | app m fn arg ih_fn ih_arg =>
    simp [LExpr.liftBVars]
    grind
  | ite m c t e ih_c ih_t ih_e =>
    simp [LExpr.liftBVars]
    grind
  | eq m e1 e2 ih1 ih2 =>
    simp [LExpr.liftBVars]
    grind

/-- If `liftBVars` is well-typed in the extended context, then the original
expression is well-typed in the outer context. -/
theorem liftBVars_hasTypeA_inv
    {e : LExprM T} {τ : LMonoTy}
    {Δ_body Δ_outer : List LMonoTy}
    (h : LExpr.HasTypeA (Δ_body ++ Δ_outer) (LExpr.liftBVars Δ_body.length e) τ)
    : LExpr.HasTypeA Δ_outer e τ := by
  rw [LExpr.HasTypeA_iff_typeCheck] at h ⊢
  have hty := liftBVars_typeCheck (Δ₁ := []) (Δ_insert := Δ_body) (Δ_outer := Δ_outer) (e := e)
  simp only [List.nil_append, List.length_nil] at hty
  rw [hty] at h
  exact h

/-- Lifting bound variable indices preserves denotation: inserting a block
`Δ_insert` into the middle of the bvar context (between `Δ₁` and `Δ_outer`)
and shifting bvar indices accordingly doesn't change the denotation. -/
theorem liftBVars_denote
    {e : LExprM T} {τ : LMonoTy}
    {Δ₁ Δ_insert Δ_outer : List LMonoTy}
    (h_orig : LExpr.HasTypeA (Δ₁ ++ Δ_outer) e τ)
    (h_lifted : LExpr.HasTypeA (Δ₁ ++ (Δ_insert ++ Δ_outer)) (LExpr.liftBVars Δ_insert.length e Δ₁.length) τ)
    (bv₁ : BVarVal tcInterp vt Δ₁)
    (bv_insert : BVarVal tcInterp vt Δ_insert)
    (bv_outer : BVarVal tcInterp vt Δ_outer)
    : LExpr.denote tcInterp opInterp fvarVal vt (HList.append bv₁ (HList.append bv_insert bv_outer))
        (LExpr.liftBVars Δ_insert.length e Δ₁.length) τ h_lifted =
      LExpr.denote tcInterp opInterp fvarVal vt (HList.append bv₁ bv_outer) e τ h_orig := by
  induction e generalizing Δ₁ bv₁ τ with
  | const m c =>
    simp only [LExpr.liftBVars] at h_lifted ⊢
    unfold LExpr.denote; rfl
  | op m o ty =>
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_orig) (by simp)
    | some ty =>
      simp only [LExpr.liftBVars] at h_lifted ⊢
      have h1 := HasTypeA.op_inv h_lifted; have h2 := HasTypeA.op_inv h_orig
      subst h1; unfold LExpr.denote; rfl
  | read m name ty =>
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_orig) (by simp)
    | some ty =>
      simp only [LExpr.liftBVars, LocShape.mapChildren_identifier] at h_lifted ⊢
      have h1 := HasTypeA.fvar_inv h_lifted; have h2 := HasTypeA.fvar_inv h_orig
      subst h1; unfold LExpr.denote; rfl
  | bvar m i =>
    simp only [LExpr.liftBVars] at h_lifted ⊢
    by_cases h_ge : i ≥ Δ₁.length
    · -- i ≥ |Δ₁|: shifted to i + |Δ_insert|
      simp only [ge_iff_le, h_ge, ↓reduceIte] at h_lifted ⊢
      rw [denote_bvar _ _ _ _ _ h_lifted, denote_bvar _ _ _ _ _ h_orig]
      rw [HList.get_append_right bv₁ (bv_insert.append bv_outer) (i + Δ_insert.length)
            (HasTypeA.bvar_inv h_lifted)
            (by have := HasTypeA.bvar_inv h_orig; grind)
            (by simp; omega)]
      rw [HList.get_append_right bv_insert bv_outer (i + Δ_insert.length - Δ₁.length)
            (by have := HasTypeA.bvar_inv h_orig; grind)
            (by have := HasTypeA.bvar_inv h_orig; grind)]
      rw [HList.get_append_right bv₁ bv_outer i (HasTypeA.bvar_inv h_orig)
            (by have := HasTypeA.bvar_inv h_orig; grind)
            (by omega)]
      congr 1; omega
      grind
    · -- i < |Δ₁|: not shifted
      simp only [ge_iff_le, h_ge, ↓reduceIte] at h_lifted ⊢
      rw [denote_bvar _ _ _ _ _ h_lifted, denote_bvar _ _ _ _ _ h_orig]
      have h_bv := HasTypeA.bvar_inv h_orig
      rw [HList.get_append_left bv₁ (bv_insert.append bv_outer) i
            (HasTypeA.bvar_inv h_lifted)
            (by grind)]
      rw [HList.get_append_left bv₁ bv_outer i (HasTypeA.bvar_inv h_orig)
            (by grind)]
  | app m fn arg ih_fn ih_arg =>
    simp only [LExpr.liftBVars] at h_lifted ⊢
    let ⟨aty_l, h_fn_l, h_arg_l⟩ := HasTypeA.app_inv h_lifted
    let ⟨aty_o, h_fn_o, h_arg_o⟩ := HasTypeA.app_inv h_orig
    have h_aty : aty_l = aty_o := by
      have h1 := LExpr.HasTypeA_to_typeCheck h_fn_l
      rw [←List.append_assoc] at h1
      rw [liftBVars_typeCheck] at h1
      have h2 := LExpr.HasTypeA_to_typeCheck h_fn_o
      rw [h1] at h2; cases h2; rfl
    subst h_aty
    rw [denote_app _ h_fn_l h_arg_l h_lifted, denote_app _ h_fn_o h_arg_o h_orig,
        ih_fn h_fn_o h_fn_l bv₁, ih_arg h_arg_o h_arg_l bv₁]
  | abs m name ty body ih =>
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_orig) (by simp)
    | some aty =>
      simp only [LExpr.liftBVars] at h_lifted ⊢
      let ⟨rty_l, h_eq_l, h_body_l⟩ := HasTypeA.abs_inv h_lifted
      let ⟨rty_o, h_eq_o, h_body_o⟩ := HasTypeA.abs_inv h_orig
      subst h_eq_l
      cases h_eq_o
      rw [denote_abs _ h_body_l h_lifted, denote_abs _ h_body_o h_orig]
      funext x
      exact ih h_body_o h_body_l (.cons x bv₁)
  | ite m c t e ih_c ih_t ih_e =>
    simp only [LExpr.liftBVars] at h_lifted ⊢
    let ⟨h_c_l, h_t_l, h_e_l⟩ := HasTypeA.ite_inv h_lifted
    let ⟨h_c_o, h_t_o, h_e_o⟩ := HasTypeA.ite_inv h_orig
    rw [denote_ite _ h_c_l h_t_l h_e_l h_lifted,
        denote_ite _ h_c_o h_t_o h_e_o h_orig,
        ih_c h_c_o h_c_l bv₁, ih_t h_t_o h_t_l bv₁, ih_e h_e_o h_e_l bv₁]
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.liftBVars] at h_lifted ⊢
    let ⟨ty_l, h_τ_l, h_1_l, h_2_l⟩ := HasTypeA.eq_inv h_lifted
    let ⟨ty_o, h_τ_o, h_1_o, h_2_o⟩ := HasTypeA.eq_inv h_orig
    subst h_τ_o
    have h_ty : ty_l = ty_o := by
      have h1 := LExpr.HasTypeA_to_typeCheck h_1_l
      rw [show Δ₁ ++ (Δ_insert ++ Δ_outer) = Δ₁ ++ Δ_insert ++ Δ_outer from (List.append_assoc ..).symm] at h1
      rw [liftBVars_typeCheck] at h1
      have h2 := LExpr.HasTypeA_to_typeCheck h_1_o
      rw [h1] at h2; cases h2; rfl
    subst h_ty
    by_cases heq : LExpr.denote tcInterp opInterp fvarVal vt
        (HList.append bv₁ (HList.append bv_insert bv_outer))
        (LExpr.liftBVars Δ_insert.length e1 Δ₁.length) ty_l h_1_l =
      LExpr.denote tcInterp opInterp fvarVal vt
        (HList.append bv₁ (HList.append bv_insert bv_outer))
        (LExpr.liftBVars Δ_insert.length e2 Δ₁.length) ty_l h_2_l
    · rw [denote_eq_true _ h_1_l h_2_l h_lifted heq,
          denote_eq_true _ h_1_o h_2_o h_orig
            (by rw [← ih1 h_1_o h_1_l bv₁, ← ih2 h_2_o h_2_l bv₁]; exact heq)]
    · rw [denote_eq_false _ h_1_l h_2_l h_lifted heq,
          denote_eq_false _ h_1_o h_2_o h_orig
            (by rw [← ih1 h_1_o h_1_l bv₁, ← ih2 h_2_o h_2_l bv₁]; exact heq)]
  | quant m qk name qty tr body ih_tr ih_body =>
    cases qty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_orig) (by simp)
    | some qty' =>
      simp only [LExpr.liftBVars] at h_lifted ⊢
      let ⟨_, h_τ_l, h_tr_l, h_body_l⟩ := HasTypeA.quant_inv h_lifted
      let ⟨_, h_τ_o, h_tr_o, h_body_o⟩ := HasTypeA.quant_inv h_orig
      subst h_τ_o
      have h_ih_body : ∀ x : TyDenote tcInterp vt qty',
          LExpr.denote tcInterp opInterp fvarVal vt
            (.cons x (HList.append bv₁ (HList.append bv_insert bv_outer)))
            (LExpr.liftBVars Δ_insert.length body (Δ₁.length + 1)) .bool h_body_l =
          LExpr.denote tcInterp opInterp fvarVal vt
            (.cons x (HList.append bv₁ bv_outer)) body .bool h_body_o := by
        intro x
        exact ih_body h_body_o h_body_l (.cons x bv₁)
      exact denote_quant_congr h_body_l h_body_o h_lifted h_orig h_ih_body

variable {tcInterp opInterp fvarVal vt} in
/-- A term shifted past one more binder (`liftBVars 1`) denotes, under a valuation with one more
value in front, what it denotes. -/
theorem Den.liftBVars_one {Δ : List LMonoTy} {bv : BVarVal tcInterp vt Δ}
    {e : LExprM T} {τ σ : LMonoTy} {x : TyDenote tcInterp vt τ}
    (dx : Den tcInterp opInterp fvarVal vt bv e τ x) (y : TyDenote tcInterp vt σ) :
    Den tcInterp opInterp fvarVal vt (.cons y bv) (LExpr.liftBVars 1 e) τ x := by
  obtain ⟨h, dx⟩ := dx
  have htc := liftBVars_typeCheck (T := T) e (Δ₁ := []) (Δ_insert := [σ]) (Δ_outer := Δ)
  have hl : LExpr.HasTypeA (σ :: Δ) (LExpr.liftBVars 1 e) τ := by
    have h' := h
    rw [LExpr.HasTypeA_iff_typeCheck] at h' ⊢
    exact htc.trans h'
  refine ⟨hl, ?_⟩
  have heq := liftBVars_denote tcInterp opInterp fvarVal vt
    (Δ₁ := []) (Δ_insert := [σ]) h hl .nil (.cons y .nil) bv
  have hv := Denotes_denote dx
  have hd := denote_Denotes tcInterp opInterp fvarVal vt (.cons y bv) (LExpr.liftBVars 1 e) τ hl
  rw [show LExpr.denote tcInterp opInterp fvarVal vt (.cons y bv) (LExpr.liftBVars 1 e) τ hl = x
    from heq.trans hv.symm] at hd
  exact hd

/-! ### denoteArgs indexing -/

/-- The i-th element of `denoteArgs` is the denotation of the i-th expression. -/
theorem denoteArgs_get
    {exprs : List (LExprM T)} {tys : List LMonoTy} {e : LExprM T} {ty : LMonoTy}
    (h_wt : List.Rel₂ (LExpr.HasTypeA Δ) exprs tys)
    (i : Nat)
    (h_e : exprs[i]? = some e) (h_ty : tys[i]? = some ty)
    (h_sort : (tys.map (LMonoTy.substTyVars vt))[i]? = some (LMonoTy.substTyVars vt ty))
    : (denoteArgs (tcInterp := tcInterp) (opInterp := opInterp) fvarVal vt bvarVal exprs tys h_wt).get i h_sort
      = LExpr.denote tcInterp opInterp fvarVal vt bvarVal e ty (List.Rel₂.get? h_wt i h_e h_ty) := by
  induction h_wt generalizing i with
  | nil => simp at h_e
  | cons h_head h_tail ih =>
    cases i with
    | zero =>
      simp only [List.length_cons, Nat.zero_lt_succ, getElem?_pos, List.getElem_cons_zero,
    Option.some.injEq] at h_e h_ty; cases h_e; cases h_ty
      simp [denoteArgs]
    | succ n =>
      simp only [List.getElem?_cons_succ] at h_e h_ty
      simp only [denoteArgs]
      exact ih n h_e h_ty (by simpa using h_sort)

/-! ### withArgs lemmas -/

/-- If `name` is not in the keys of `sortBindings`, then `withArgs` falls
through to the original `fvarVal`. -/
theorem IdentInterp.withArgs_not_mem [DecidableEq T.IDMeta]
    {sortBindings : List (Identifier T.IDMeta × LSort)}
    (h_args : HList (SortDenote tcInterp) (sortBindings.map Prod.snd))
    (h_not_mem : name ∉ sortBindings.map Prod.fst)
    : (fvarVal.withArgs sortBindings h_args) name s = fvarVal name s := by
  fun_induction IdentInterp.withArgs <;> simp_all

/-- If `name` is the i-th key of `sortBindings` (first occurrence), then
`withArgs` returns the i-th element of `vals`. -/
theorem IdentInterp.withArgs_get [DecidableEq T.IDMeta]
    (fvarVal : IdentInterp T tcInterp)
    (sortBindings : List (Identifier T.IDMeta × LSort))
    (vals : HList (SortDenote tcInterp) (sortBindings.map Prod.snd))
    (name : Identifier T.IDMeta) (s : LSort)
    (i : Nat)
    (h_key : (sortBindings.map Prod.fst)[i]? = some name)
    (h_sort : (sortBindings.map Prod.snd)[i]? = some s)
    (h_first : ∀ j < i, (sortBindings.map Prod.fst)[j]? ≠ some name)
    : (fvarVal.withArgs sortBindings vals) name s = vals.get i h_sort := by
  fun_induction IdentInterp.withArgs generalizing i with
  | case1 =>
    -- sortBindings = [], vals = .nil
    simp at h_key
  | case2 rest vs v =>
    have : i = 0 := by
      cases i with
      | zero => rfl
      | succ i' =>
        specialize h_first 0 (by omega)
        simp_all
    subst_vars
    rfl
  | case3 =>
    have: i ≠ 0 := by
      intros heq; subst_vars; simp only [List.map_cons, List.length_cons, List.length_map, Nat.zero_lt_succ, getElem?_pos,
    List.getElem_cons_zero, Option.some.injEq] at h_sort; subst_vars; contradiction
    cases i <;> try contradiction
    rename_i IH i'
    simp only [HList.get_cons_succ]
    apply IH
    · simpa using h_key
    · intro j hj
      have := h_first (j + 1) (by omega)
      simpa using this
  | case4 =>
    have: i ≠ 0 := by
      intros heq; subst_vars; simp only [List.map_cons, List.length_cons, List.length_map, Nat.zero_lt_succ, getElem?_pos,
    List.getElem_cons_zero, Option.some.injEq] at h_key; subst_vars; contradiction
    cases i <;> try contradiction
    rename_i IH i'
    simp only [HList.get_cons_succ]
    apply IH
    · simpa using h_key
    · intro j hj
      have := h_first (j + 1) (by omega)
      simpa using this

/-- `withArgs` maps the first binding's name, at its sort, to the first value. -/
public theorem IdentInterp.withArgs_cons_self [DecidableEq T.IDMeta] {tc : TyConstrInterp}
    (fv : IdentInterp T tc) (name : Identifier T.IDMeta) (s : LSort)
    (rest : List (Identifier T.IDMeta × LSort)) (v : SortDenote tc s)
    (vs : HList (SortDenote tc) (rest.map Prod.snd)) :
    (fv.withArgs ((name, s) :: rest) (.cons v vs)) name s = v := by
  simp [IdentInterp.withArgs]

/-- `withArgs` reads a name other than the first binding's from the remaining bindings. -/
public theorem IdentInterp.withArgs_cons_of_ne [DecidableEq T.IDMeta] {tc : TyConstrInterp}
    (fv : IdentInterp T tc) {name x : Identifier T.IDMeta} {s₁ : LSort} (s : LSort)
    (rest : List (Identifier T.IDMeta × LSort)) (v : SortDenote tc s₁)
    (vs : HList (SortDenote tc) (rest.map Prod.snd)) (hne : x ≠ name) :
    (fv.withArgs ((name, s₁) :: rest) (.cons v vs)) x s = (fv.withArgs rest vs) x s := by
  simp [IdentInterp.withArgs, hne]

private theorem subLiftM_const {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : Map Tbase.Identifier (LExprM Tbase)) (m : Tbase.mono.base.Metadata) (c : LConst) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.const m c : LExprM Tbase) d = .const m c := by
  rw [LExpr.substFvarsLifting.go]

private theorem subLiftM_op {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : Map Tbase.Identifier (LExprM Tbase)) (m : Tbase.mono.base.Metadata)
    (o : Tbase.Identifier) (ty : Option LMonoTy) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.op m o ty : LExprM Tbase) d = .op m o ty := by
  rw [LExpr.substFvarsLifting.go]

private theorem subLiftM_bvar {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : Map Tbase.Identifier (LExprM Tbase)) (m : Tbase.mono.base.Metadata) (i d : Nat) :
    LExpr.substFvarsLifting.go sm (.bvar m i : LExprM Tbase) d = .bvar m i := by
  rw [LExpr.substFvarsLifting.go]

private theorem subLiftM_read {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : Map Tbase.Identifier (LExprM Tbase)) (m : Tbase.mono.base.Metadata)
    (x : Identifier Tbase.IDMeta) (ty : Option LMonoTy) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.read m x ty : LExprM Tbase) d =
      match Map.find? sm x with
      | some to => LExpr.replaceMetadata1 m (LExpr.liftBVars d to)
      | none => .read m x ty := by
  rw [LExpr.substFvarsLifting.go]
  cases h : Map.find? sm x <;> simp [h]

private theorem subLiftM_abs {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : Map Tbase.Identifier (LExprM Tbase)) (m : Tbase.mono.base.Metadata) (n : String)
    (ty : Option LMonoTy) (b : LExprM Tbase) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.abs m n ty b) d =
      .abs m n ty (LExpr.substFvarsLifting.go sm b (d + 1)) := by
  rw [LExpr.substFvarsLifting.go]

private theorem subLiftM_quant {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : Map Tbase.Identifier (LExprM Tbase)) (m : Tbase.mono.base.Metadata) (k : QuantifierKind)
    (n : String) (ty : Option LMonoTy) (tr b : LExprM Tbase) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.quant m k n ty tr b) d =
      .quant m k n ty (LExpr.substFvarsLifting.go sm tr (d + 1))
        (LExpr.substFvarsLifting.go sm b (d + 1)) := by
  rw [LExpr.substFvarsLifting.go]

private theorem subLiftM_app {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : Map Tbase.Identifier (LExprM Tbase)) (m : Tbase.mono.base.Metadata)
    (f a : LExprM Tbase) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.app m f a) d =
      .app m (LExpr.substFvarsLifting.go sm f d) (LExpr.substFvarsLifting.go sm a d) := by
  rw [LExpr.substFvarsLifting.go]

private theorem subLiftM_ite {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : Map Tbase.Identifier (LExprM Tbase)) (m : Tbase.mono.base.Metadata)
    (c t e : LExprM Tbase) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.ite m c t e) d =
      .ite m (LExpr.substFvarsLifting.go sm c d) (LExpr.substFvarsLifting.go sm t d)
        (LExpr.substFvarsLifting.go sm e d) := by
  rw [LExpr.substFvarsLifting.go]

private theorem subLiftM_eq {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : Map Tbase.Identifier (LExprM Tbase)) (m : Tbase.mono.base.Metadata)
    (a b : LExprM Tbase) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.eq m a b) d =
      .eq m (LExpr.substFvarsLifting.go sm a d) (LExpr.substFvarsLifting.go sm b d) := by
  rw [LExpr.substFvarsLifting.go]

private theorem subLift_const {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : List (Tbase.Identifier × LExprM Tbase)) (m : Tbase.mono.base.Metadata) (c : LConst) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.const m c : LExprM Tbase) d = .const m c :=
  subLiftM_const sm m c d

private theorem subLift_op {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : List (Tbase.Identifier × LExprM Tbase)) (m : Tbase.mono.base.Metadata)
    (o : Tbase.Identifier) (ty : Option LMonoTy) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.op m o ty : LExprM Tbase) d = .op m o ty :=
  subLiftM_op sm m o ty d

private theorem subLift_bvar {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : List (Tbase.Identifier × LExprM Tbase)) (m : Tbase.mono.base.Metadata) (i d : Nat) :
    LExpr.substFvarsLifting.go sm (.bvar m i : LExprM Tbase) d = .bvar m i :=
  subLiftM_bvar sm m i d

private theorem subLift_read {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : List (Tbase.Identifier × LExprM Tbase)) (m : Tbase.mono.base.Metadata)
    (x : Identifier Tbase.IDMeta) (ty : Option LMonoTy) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.read m x ty : LExprM Tbase) d =
      match Map.find? sm x with
      | some to => LExpr.replaceMetadata1 m (LExpr.liftBVars d to)
      | none => .read m x ty :=
  subLiftM_read sm m x ty d

private theorem subLift_abs {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : List (Tbase.Identifier × LExprM Tbase)) (m : Tbase.mono.base.Metadata) (n : String)
    (ty : Option LMonoTy) (b : LExprM Tbase) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.abs m n ty b) d =
      .abs m n ty (LExpr.substFvarsLifting.go sm b (d + 1)) :=
  subLiftM_abs sm m n ty b d

private theorem subLift_quant {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : List (Tbase.Identifier × LExprM Tbase)) (m : Tbase.mono.base.Metadata) (k : QuantifierKind)
    (n : String) (ty : Option LMonoTy) (tr b : LExprM Tbase) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.quant m k n ty tr b) d =
      .quant m k n ty (LExpr.substFvarsLifting.go sm tr (d + 1))
        (LExpr.substFvarsLifting.go sm b (d + 1)) :=
  subLiftM_quant sm m k n ty tr b d

private theorem subLift_app {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : List (Tbase.Identifier × LExprM Tbase)) (m : Tbase.mono.base.Metadata)
    (f a : LExprM Tbase) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.app m f a) d =
      .app m (LExpr.substFvarsLifting.go sm f d) (LExpr.substFvarsLifting.go sm a d) :=
  subLiftM_app sm m f a d

private theorem subLift_ite {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : List (Tbase.Identifier × LExprM Tbase)) (m : Tbase.mono.base.Metadata)
    (c t e : LExprM Tbase) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.ite m c t e) d =
      .ite m (LExpr.substFvarsLifting.go sm c d) (LExpr.substFvarsLifting.go sm t d)
        (LExpr.substFvarsLifting.go sm e d) :=
  subLiftM_ite sm m c t e d

private theorem subLift_eq {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    (sm : List (Tbase.Identifier × LExprM Tbase)) (m : Tbase.mono.base.Metadata)
    (a b : LExprM Tbase) (d : Nat) :
    LExpr.substFvarsLifting.go sm (.eq m a b) d =
      .eq m (LExpr.substFvarsLifting.go sm a d) (LExpr.substFvarsLifting.go sm b d) :=
  subLiftM_eq sm m a b d

/-- `go` preserves `typeCheck` when fvar annotations match binding types. -/
private theorem go_typeCheck [DecidableEq T.IDMeta]
    {bindings : List (T.Identifier × LExprM T)}
    {Δ_outer : List LMonoTy}
    {tys : List LMonoTy}
    (h_wt : List.Rel₂ (LExpr.HasTypeA Δ_outer) (bindings.map Prod.snd) tys)
    {e : LExprM T} {Δ_body : List LMonoTy}
    (h_annot : fvars_annotated_by (bindings.map Prod.fst |>.zip tys) e)
    : LExpr.typeCheck (Δ_body ++ Δ_outer) (LExpr.substFvarsLifting.go bindings e Δ_body.length)
      = LExpr.typeCheck (Δ_body ++ Δ_outer) e := by
  induction e generalizing Δ_body with
  | const => simp [subLift_const]
  | op => simp [subLift_op]
  | bvar => simp [subLift_bvar]
  | read m name ty =>
    simp only [subLift_read]
    cases ty with
    | none =>
      simp[Lambda.fvars_annotated_by] at h_annot
    | some ty =>
      cases hfind : Map.find? bindings name with
      | none => rfl
      | some e' =>
        simp only
        have h := liftBVars_typeCheck e' (Δ₁ := []) (Δ_insert := Δ_body) (Δ_outer := Δ_outer)
        simp only [List.nil_append, List.length_nil] at h
        rw[typeCheck_replaceMetadata1, h]
        -- Need: typeCheck Δ_outer e' = some ty
        -- From find?_zip: get ty' with find? tyMap name = some ty' and index i
        -- From h_annot: ty = ty'
        -- From Rel₂.get?: HasTypeA Δ_outer e' ty'
        have hlen : tys.length = bindings.length := by
          have h := h_wt.length_eq.symm
          grind
        obtain ⟨ty', i, hfind_zip, hsnd, htys⟩ := Map.find?_zip hfind hlen
        have hty_eq := h_annot ty' hfind_zip
        subst hty_eq
        rw [LExpr.typeCheck_read_some_core]
        exact (LExpr.HasTypeA_iff_typeCheck _ _ _).mp (h_wt.get? i hsnd htys)
  | app m fn arg ih_fn ih_arg =>
    simp only [subLift_app, LExpr.typeCheck_app_eqn, beq_iff_eq, Option.bind_eq_bind]
    rw [ih_fn h_annot.1, ih_arg h_annot.2]
  | abs m name ty body ih =>
    simp only [subLift_abs]
    cases ty with
    | none => simp
    | some aty =>
      simp only [LExpr.typeCheck_abs_some, Option.bind_eq_bind]
      have h_len : (aty :: Δ_body).length = Δ_body.length + 1 := by simp
      rw [← h_len]
      have h_cons : aty :: (Δ_body ++ Δ_outer) = (aty :: Δ_body) ++ Δ_outer := by simp
      rw [h_cons]
      rw [ih (Δ_body := aty :: Δ_body) h_annot]
  | ite m c t e ih_c ih_t ih_e =>
    simp only [subLift_ite, LExpr.typeCheck_ite_eqn, beq_iff_eq, Option.bind_eq_bind]
    rw [ih_c h_annot.1, ih_t h_annot.2.1, ih_e h_annot.2.2]
  | eq m e1 e2 ih1 ih2 =>
    simp only [subLift_eq, LExpr.typeCheck_eq_eqn, beq_iff_eq, Option.bind_eq_bind]
    rw [ih1 h_annot.1, ih2 h_annot.2]
  | quant m qk name ty tr body ih_tr ih_body =>
    simp only [subLift_quant]
    cases ty with
    | none => simp
    | some qty =>
      simp only [LExpr.typeCheck_quant_some, beq_iff_eq, Option.bind_eq_bind]
      have h_len : (qty :: Δ_body).length = Δ_body.length + 1 := by simp
      rw [← h_len]
      have h_cons : qty :: (Δ_body ++ Δ_outer) = (qty :: Δ_body) ++ Δ_outer := by simp
      rw [h_cons]
      rw [ih_tr (Δ_body := qty :: Δ_body) h_annot.1,
          ih_body (Δ_body := qty :: Δ_body) h_annot.2]

/-- `substFvarsLifting` preserves `typeCheck` when fvar annotations match binding types. -/
theorem substFvarsLifting_typeCheck [DecidableEq T.IDMeta]
    {bindings : List (T.Identifier × LExprM T)}
    {Δ : List LMonoTy}
    {tys : List LMonoTy}
    (h_wt : List.Rel₂ (LExpr.HasTypeA Δ) (bindings.map Prod.snd) tys)
    {e : LExprM T} {τ : LMonoTy}
    (h_annot : fvars_annotated_by (bindings.map Prod.fst |>.zip tys) e)
    (h : LExpr.HasTypeA Δ e τ)
    : LExpr.HasTypeA Δ (LExpr.substFvarsLifting e bindings) τ := by
  simp only [LExpr.substFvarsLifting]
  split
  · exact h
  · rw [LExpr.HasTypeA_iff_typeCheck] at h ⊢
    have h_tc := go_typeCheck (Δ_body := []) h_wt h_annot
    simp only [List.nil_append, List.length_nil] at h_tc
    rw [h_tc, h]

/-! ### Free-variable substitution commutes with denotation -/

/-- Inner lemma: `go` at depth `|Δ_body|` commutes with denotation. -/
private theorem substFvarsLifting_go_denote [DecidableEq T.IDMeta]
    {bindings : List (T.Identifier × LExprM T)}
    {sortBindings : List (Identifier T.IDMeta × LSort)}
    {Δ_outer : List LMonoTy}
    (bvarVal_outer : BVarVal tcInterp vt Δ_outer)
    (h_args : HList (SortDenote tcInterp) (sortBindings.map Prod.snd))
    (h_keys : bindings.map Prod.fst = sortBindings.map Prod.fst)
    {tys : List LMonoTy}
    (h_tys_len : tys.length = bindings.length)
    (h_sorts : sortBindings.map Prod.snd = tys.map (LMonoTy.substTyVars vt))
    (h_wt : List.Rel₂ (LExpr.HasTypeA Δ_outer) (bindings.map Prod.snd) tys)
    (h_denotes : h_args = HList.cast h_sorts.symm
        (denoteArgs tcInterp opInterp fvarVal vt bvarVal_outer (bindings.map Prod.snd) tys h_wt))
    {body : LExprM T} {τ : LMonoTy}
    {Δ_body : List LMonoTy}
    (bvarVal_body : BVarVal tcInterp vt Δ_body)
    (h_body : LExpr.HasTypeA (Δ_body ++ Δ_outer) body τ)
    (h_annot : fvars_annotated_by (bindings.map Prod.fst |>.zip tys) body)
    (h_subst : LExpr.HasTypeA (Δ_body ++ Δ_outer)
        (LExpr.substFvarsLifting.go bindings body Δ_body.length) τ)
    : LExpr.denote tcInterp opInterp fvarVal vt
        (HList.append bvarVal_body bvarVal_outer)
        (LExpr.substFvarsLifting.go bindings body Δ_body.length) τ h_subst =
      LExpr.denote tcInterp opInterp
        (fvarVal.withArgs sortBindings h_args)
        vt (HList.append bvarVal_body bvarVal_outer) body τ h_body := by
  induction body generalizing Δ_body τ with
  | const m c =>
    simp [subLift_const, LExpr.denote] at h_subst ⊢
  | op m o ty =>
    simp only [subLift_op] at h_subst ⊢
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_body) (by simp)
    | some ty => unfold LExpr.denote; rfl
  | bvar m i =>
    simp only [subLift_bvar] at h_subst ⊢
    rw [denote_bvar _ _ _ _ _ h_subst, denote_bvar _ _ _ _ _ h_body]
  | read m name ty =>
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_body) (by simp)
    | some ty =>
      simp only [subLift_read] at h_subst ⊢
      -- Lean does not let us generalize directly, use tactic
      generalize_lhs_last_arg
      rename_i heq;
      revert heq
      clear h_subst
      cases hfind : Map.find? bindings name with
      | some e =>
        rename_i hfind
        simp only
        intro heq0
        -- The inserted copy carries the replaced occurrence's root metadata,
        -- which does not affect its denotation.
        rw [denote_replaceMetadata1 _ _ _ _ _ m heq0]
        have heq := HasTypeA_of_replaceMetadata1 m heq0
        -- LHS: liftBVars_denote with Δ₁=[], Δ_insert=Δ_body
        -- Need h_orig : HasTypeA Δ_outer e τ from h_wt and hfind
        have h_orig : LExpr.HasTypeA Δ_outer e τ := by
          exact liftBVars_hasTypeA_inv heq
        have h_lift := liftBVars_denote (tcInterp := tcInterp) (opInterp := opInterp)
          (fvarVal := fvarVal) (vt := vt) (Δ₁ := []) h_orig heq .nil bvarVal_body bvarVal_outer
        simp only [List.nil_append, HList.append, List.length_nil] at h_lift
        rw [h_lift]
        -- RHS: denote_fvar then withArgs_mem
        rw [denote_fvar _ _ _ _ _ h_body]
        -- Goal: denote ... e τ h_orig = fvar_inv ▸ withArgs ... name (ty.substTyVars vt)
        -- Step 1: subst τ = ty from fvar_inv
        have h_ty_eq := HasTypeA.fvar_inv h_body
        subst h_ty_eq
        simp only
        -- Goal: denote ... e τ h_orig = withArgs ... name (τ.substTyVars vt)
        -- Get index from Map.find?_index
        obtain ⟨i, h_key_b, h_val_b, h_first_bindings⟩ := Map.find?_index hfind
        have h_key : (sortBindings.map Prod.fst)[i]? = some name := by
          rw [← h_keys]; exact h_key_b
        have h_sort : (sortBindings.map Prod.snd)[i]? = some (LMonoTy.substTyVars vt τ) := by
          have h_i_lt : i < tys.length := by
            rw [h_tys_len]
            have ⟨h_bound, _⟩ := List.getElem?_eq_some_iff.mp h_val_b
            simp only [List.length_map, gt_iff_lt] at h_bound ⊢; exact h_bound
          have h_tys_eq : tys[i]? = some tys[i] :=
            List.getElem?_eq_some_iff.mpr ⟨h_i_lt, rfl⟩
          have h_wt_i := List.Rel₂.get? h_wt i h_val_b h_tys_eq
          have h_eq := HasTypeA_unique h_wt_i h_orig
          rw [h_sorts, List.getElem?_map, h_tys_eq, h_eq]; simp
        have h_first : ∀ j < i, (sortBindings.map Prod.fst)[j]? ≠ some name := by
          intro j hj; rw [← h_keys]; exact h_first_bindings j hj
        rw [IdentInterp.withArgs_get (tcInterp := tcInterp) fvarVal sortBindings h_args name _ i h_key h_sort h_first]
        rw [h_denotes, HList.get_cast]
        · have h_tys_eq : tys[i]? = some τ := by
            have h_i_lt : i < tys.length := by
              rw [h_tys_len]
              have ⟨h_bound, _⟩ := List.getElem?_eq_some_iff.mp h_val_b
              simp only [List.length_map, gt_iff_lt] at h_bound ⊢; exact h_bound
            have h_tys_i := List.getElem?_eq_some_iff.mpr ⟨h_i_lt, rfl⟩
            have h_wt_i := List.Rel₂.get? h_wt i h_val_b h_tys_i
            rw [HasTypeA_unique h_wt_i h_orig] at h_tys_i
            exact h_tys_i
          rw [denoteArgs_get _ _ _ _ h_wt i h_val_b h_tys_eq]
        · rw [← h_sorts]; exact h_sort
      | none =>
        -- find? name = none
        rename_i hfind
        simp only
        intros h_subst
        rw [denote_fvar _ _ _ _ _ h_subst, denote_fvar _ _ _ _ _ h_body]
        congr 1
        have h_not_mem : name ∉ (bindings.map Prod.fst) := by
          have hkey := Map.find?_of_not_mem_values _ hfind
          rw [Map.keys_eq_map_fst bindings] at hkey
          exact hkey
        rw [h_keys] at h_not_mem
        exact (IdentInterp.withArgs_not_mem _ fvarVal h_args h_not_mem).symm
  | app m fn arg ih_fn ih_arg =>
    simp only [subLift_app] at h_subst ⊢
    let ⟨aty_s, h_fn_s, h_arg_s⟩ := HasTypeA.app_inv h_subst
    let ⟨aty_b, h_fn_b, h_arg_b⟩ := HasTypeA.app_inv h_body
    have h_aty : aty_s = aty_b := by
      have h1 := LExpr.HasTypeA_to_typeCheck h_fn_s
      have h_annot_fn := h_annot.1
      rw [go_typeCheck h_wt h_annot_fn] at h1
      have h2 := LExpr.HasTypeA_to_typeCheck h_fn_b
      rw [h1] at h2; cases h2; rfl
    subst h_aty
    rw [denote_app _ h_fn_s h_arg_s h_subst, denote_app _ h_fn_b h_arg_b h_body]
    rw [ih_fn bvarVal_body h_fn_b h_annot.1 h_fn_s, ih_arg bvarVal_body h_arg_b h_annot.2 h_arg_s]
  | abs m name ty body' ih =>
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_body) (by simp)
    | some aty =>
      simp only [subLift_abs] at h_subst ⊢
      let ⟨rty_b, h_eq_b, h_body_b⟩ := HasTypeA.abs_inv h_body
      let ⟨rty_s, h_eq_s, h_body_s⟩ := HasTypeA.abs_inv h_subst
      subst h_eq_b; cases h_eq_s
      rw [denote_abs _ h_body_s h_subst, denote_abs _ h_body_b h_body]
      funext x
      exact ih (.cons x bvarVal_body) h_body_b h_annot h_body_s
  | ite m c t e ih_c ih_t ih_e =>
    simp only [subLift_ite] at h_subst ⊢
    let ⟨h_c_b, h_t_b, h_e_b⟩ := HasTypeA.ite_inv h_body
    let ⟨h_c_s, h_t_s, h_e_s⟩ := HasTypeA.ite_inv h_subst
    rw [denote_ite _ h_c_s h_t_s h_e_s h_subst,
        denote_ite _ h_c_b h_t_b h_e_b h_body,
        ih_c bvarVal_body h_c_b h_annot.1 h_c_s,
        ih_t bvarVal_body h_t_b h_annot.2.1 h_t_s,
        ih_e bvarVal_body h_e_b h_annot.2.2 h_e_s]
  | eq m e1 e2 ih1 ih2 =>
    simp only [subLift_eq] at h_subst ⊢
    let ⟨ty_b, h_τ_b, h_1_b, h_2_b⟩ := HasTypeA.eq_inv h_body
    let ⟨ty_s, h_τ_s, h_1_s, h_2_s⟩ := HasTypeA.eq_inv h_subst
    subst h_τ_b
    have h_ty : ty_s = ty_b := by
      have h1 := LExpr.HasTypeA_to_typeCheck h_1_s
      rw [go_typeCheck h_wt h_annot.1] at h1
      have h2 := LExpr.HasTypeA_to_typeCheck h_1_b
      rw [h1] at h2; cases h2; rfl
    subst h_ty
    by_cases heq : LExpr.denote tcInterp opInterp fvarVal vt
        (HList.append bvarVal_body bvarVal_outer)
        (LExpr.substFvarsLifting.go bindings e1 Δ_body.length) ty_s h_1_s =
      LExpr.denote tcInterp opInterp fvarVal vt
        (HList.append bvarVal_body bvarVal_outer)
        (LExpr.substFvarsLifting.go bindings e2 Δ_body.length) ty_s h_2_s
    · rw [denote_eq_true _ h_1_s h_2_s h_subst heq,
          denote_eq_true _ h_1_b h_2_b h_body
            (by rw [← ih1 bvarVal_body h_1_b h_annot.1 h_1_s,
                     ← ih2 bvarVal_body h_2_b h_annot.2 h_2_s]; exact heq)]
    · rw [denote_eq_false _ h_1_s h_2_s h_subst heq,
          denote_eq_false _ h_1_b h_2_b h_body
            (by rw [← ih1 bvarVal_body h_1_b h_annot.1 h_1_s,
                     ← ih2 bvarVal_body h_2_b h_annot.2 h_2_s]; exact heq)]
  | quant m qk name qty tr sub_body ih_tr ih_body =>
    cases qty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h_body) (by simp)
    | some qty' =>
      simp only [subLift_quant] at h_subst ⊢
      let ⟨_, h_τ_b, h_tr_b, h_body_b⟩ := HasTypeA.quant_inv h_body
      let ⟨_, h_τ_s, h_tr_s, h_body_s⟩ := HasTypeA.quant_inv h_subst
      subst h_τ_b
      have h_ih_body : ∀ x : TyDenote tcInterp vt qty',
          LExpr.denote tcInterp opInterp fvarVal vt
            (.cons x (HList.append bvarVal_body bvarVal_outer))
            (LExpr.substFvarsLifting.go bindings sub_body (Δ_body.length + 1)) .bool h_body_s =
          LExpr.denote tcInterp opInterp (fvarVal.withArgs sortBindings h_args) vt
            (.cons x (HList.append bvarVal_body bvarVal_outer)) sub_body .bool h_body_b := by
        intro x
        have h_ih := ih_body (.cons x bvarVal_body) h_body_b h_annot.2 h_body_s
        rw [show (HList.cons x bvarVal_body).append bvarVal_outer =
            HList.cons x (HList.append bvarVal_body bvarVal_outer) from rfl] at h_ih
        exact h_ih
      exact denote_quant_congr h_body_s h_body_b h_subst h_body h_ih_body

/-- Free-variable substitution commutes with denotation (generalized to
arbitrary bound-variable context for replacements). -/
theorem substFvarsLifting_denote [DecidableEq T.IDMeta]
    {body : LExprM T} {τ : LMonoTy}
    {bindings : List (T.Identifier × LExprM T)}
    {sortBindings : List (Identifier T.IDMeta × LSort)}
    {Δ_outer : List LMonoTy}
    (bvarVal_outer : BVarVal tcInterp vt Δ_outer)
    (h_body : LExpr.HasTypeA Δ_outer body τ)
    (h_subst : LExpr.HasTypeA Δ_outer (LExpr.substFvarsLifting body bindings) τ)
    (h_args : HList (SortDenote tcInterp) (sortBindings.map Prod.snd))
    (h_keys : bindings.map Prod.fst = sortBindings.map Prod.fst)
    (h_len : bindings.length = sortBindings.length)
    {tys : List LMonoTy}
    (h_tys_len : tys.length = bindings.length)
    (h_sorts : sortBindings.map Prod.snd = tys.map (LMonoTy.substTyVars vt))
    (h_wt : List.Rel₂ (LExpr.HasTypeA Δ_outer) (bindings.map Prod.snd) tys)
    (h_denotes : h_args = HList.cast h_sorts.symm
        (denoteArgs tcInterp opInterp fvarVal vt bvarVal_outer (bindings.map Prod.snd) tys h_wt))
    (h_annot : fvars_annotated_by (bindings.map Prod.fst |>.zip tys) body)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal_outer
        (LExpr.substFvarsLifting body bindings) τ h_subst =
      LExpr.denote tcInterp opInterp
        (fvarVal.withArgs sortBindings h_args)
        vt bvarVal_outer body τ h_body := by
  unfold LExpr.substFvarsLifting at h_subst ⊢
  split
  · -- bindings.isEmpty = true → bindings = [], sortBindings = []
    rename_i h_empty
    have h_bindings_nil : bindings = [] := by
      cases bindings with
      | nil => rfl
      | cons => simp [Map.isEmpty] at h_empty
    have h_sort_nil : sortBindings = [] := by
      have : sortBindings.length = 0 := by rw [← h_len, h_bindings_nil]; simp
      exact List.eq_nil_of_length_eq_zero this
    subst h_bindings_nil h_sort_nil
    cases h_args
    exact denote_ext tcInterp vt
      (by intros; rfl) (by intro n ty _; rfl) (by intros; rfl) (by intros; rfl)
      _ h_body
  · -- bindings.isEmpty = false → apply go_denote with Δ_body = [], bvarVal_body = .nil
    rename_i h_not_empty
    simp only [h_not_empty, Bool.false_eq_true, ↓reduceIte] at h_subst
    have h_go := substFvarsLifting_go_denote (tcInterp := tcInterp) (opInterp := opInterp)
      (fvarVal := fvarVal) (vt := vt)
      bvarVal_outer h_args h_keys h_tys_len h_sorts h_wt h_denotes
      (Δ_body := []) .nil h_body h_annot (by simp [h_subst])
    simp only [HList.append, List.length_nil] at h_go
    exact h_go

/-! ## `substFvars` denotation (via locally closed replacements) -/

/-- Free-variable substitution commutes with denotation: for locally closed
replacement terms, substituting free variables and then evaluating equals
evaluating the original body under an extended free-variable valuation. -/
theorem substFvars_denote [DecidableEq T.IDMeta]
    {body : LExprM T} {τ : LMonoTy}
    {bindings : List (T.Identifier × LExprM T)}
    {sortBindings : List (Identifier T.IDMeta × LSort)}
    {Δ_outer : List LMonoTy}
    (bvarVal_outer : BVarVal tcInterp vt Δ_outer)
    (h_body : LExpr.HasTypeA Δ_outer body τ)
    (h_subst : LExpr.HasTypeA Δ_outer (LExpr.substFvars body bindings) τ)
    (h_args : HList (SortDenote tcInterp) (sortBindings.map Prod.snd))
    (h_keys : bindings.map Prod.fst = sortBindings.map Prod.fst)
    (h_len : bindings.length = sortBindings.length)
    {tys : List LMonoTy}
    (h_tys_len : tys.length = bindings.length)
    (h_sorts : sortBindings.map Prod.snd = tys.map (LMonoTy.substTyVars vt))
    (h_wt : List.Rel₂ (LExpr.HasTypeA Δ_outer) (bindings.map Prod.snd) tys)
    (h_denotes : h_args = HList.cast h_sorts.symm
        (denoteArgs tcInterp opInterp fvarVal vt bvarVal_outer (bindings.map Prod.snd) tys h_wt))
    (h_annot : fvars_annotated_by (bindings.map Prod.fst |>.zip tys) body)
    (h_lc : ∀ (k : T.Identifier) (v : LExprM T), Map.find? bindings k = some v → LExpr.lcAt 0 v = true)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal_outer
        (LExpr.substFvars body bindings) τ h_subst =
      LExpr.denote tcInterp opInterp
        (fvarVal.withArgs sortBindings h_args)
        vt bvarVal_outer body τ h_body := by
  have h_eq : body.substFvars bindings = body.substFvarsLifting bindings :=
    LExpr.substFvars_eq_substFvarsLifting_of_lcAt h_lc
  revert h_eq
  generalize body.substFvars bindings = e' at h_subst ⊢
  intros h_eq
  subst h_eq
  exact substFvarsLifting_denote _ _ _ _ bvarVal_outer h_body h_subst h_args h_keys h_len
    h_tys_len h_sorts h_wt h_denotes h_annot

public section

variable (tc : TyConstrInterp) (op : OpInterp tc)

/-! ## Substituting for a bound variable at any depth -/

/-- `betaReduceK` at depth `|Δ₁|` removes the bound variable at that depth from the
    context, given a replacement of its type in the context outside it. -/
theorem betaReduceK_typeCheck {s : T.mono.base.Metadata → LExprM T} {aty : LMonoTy}
    {Δ : List LMonoTy} (h_s : ∀ m, LExpr.typeCheck Δ (s m) = some aty) :
    ∀ (e : LExprM T) (Δ₁ : List LMonoTy),
      LExpr.typeCheck (Δ₁ ++ Δ) (LExpr.betaReduceK Δ₁.length s e) =
        LExpr.typeCheck (Δ₁ ++ aty :: Δ) e
  | .const .., _ => by simp
  | .op _ _ ty, _ => by cases ty <;> simp
  | .read _ _ ty, _ => by cases ty <;> simp
  | .bvar m i, Δ₁ => by
    simp only [LExpr.betaReduceK]
    by_cases hk : i = Δ₁.length
    · subst hk
      simp only [BEq.rfl, ↓reduceIte, LExpr.typeCheck_bvar_core]
      have hlift := liftBVars_typeCheck (s m) (Δ₁ := []) (Δ_insert := Δ₁) (Δ_outer := Δ)
      simp only [List.nil_append, List.length_nil] at hlift
      rw [hlift, h_s m]
      simp
    · have hne : (i == Δ₁.length) = false := by simpa using hk
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : i > Δ₁.length
      · simp only [hgt, ↓reduceIte, LExpr.typeCheck_bvar_core]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have : i - Δ₁.length = (i - 1 - Δ₁.length) + 1 := by omega
        rw [this, List.getElem?_cons_succ]
      · simp only [hgt, ↓reduceIte, LExpr.typeCheck_bvar_core]
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  | .abs _ _ ty b, Δ₁ => by
    cases ty with
    | none => simp
    | some aty' =>
      simp only [LExpr.betaReduceK, LExpr.typeCheck_abs_some_core]
      have hbr := betaReduceK_typeCheck h_s b (aty' :: Δ₁)
      simp only [List.length_cons, List.cons_append] at hbr
      rw [hbr]
  | .quant _ _ _ ty tr b, Δ₁ => by
    cases ty with
    | none => simp
    | some qty =>
      simp only [LExpr.betaReduceK, LExpr.typeCheck_quant_some_core]
      have h1 := betaReduceK_typeCheck h_s tr (qty :: Δ₁)
      have h2 := betaReduceK_typeCheck h_s b (qty :: Δ₁)
      simp only [List.length_cons, List.cons_append] at h1 h2
      rw [h1, h2]
  | .app _ f a, Δ₁ => by
    simp only [LExpr.betaReduceK, LExpr.typeCheck_app_core]
    rw [betaReduceK_typeCheck h_s f Δ₁, betaReduceK_typeCheck h_s a Δ₁]
  | .ite _ c t e, Δ₁ => by
    simp only [LExpr.betaReduceK, LExpr.typeCheck_ite_core]
    rw [betaReduceK_typeCheck h_s c Δ₁, betaReduceK_typeCheck h_s t Δ₁,
      betaReduceK_typeCheck h_s e Δ₁]
  | .eq _ a b, Δ₁ => by
    simp only [LExpr.betaReduceK, LExpr.typeCheck_eq_core]
    rw [betaReduceK_typeCheck h_s a Δ₁, betaReduceK_typeCheck h_s b Δ₁]

/-- `HList.get` returns the same element at two indices that are equal. -/
private theorem HList.get_congr_idx {α : Type} {f : α → Type} {as : List α} {a : α}
    (xs : HList f as) {i j : Nat} (hij : i = j) (h : as[i]? = some a) (h' : as[j]? = some a) :
    xs.get i h = xs.get j h' := by
  subst hij; rfl

section Denote

variable (fv : FreeVarVal T tc) (vt : TyVarVal)

/-- `betaReduceK` at depth `|Δ₁|` denotes what the expression denotes with the value of
    the replacement bound at that depth. The replacement lives in the context `Δ` outside
    the substituted variable and may mention it. -/
theorem betaReduceK_denote {s : T.mono.base.Metadata → LExprM T} {aty : LMonoTy}
    {Δ : List LMonoTy} (h_s : ∀ m, LExpr.HasTypeA Δ (s m) aty) (bv : BVarVal tc vt Δ)
    (val : TyDenote tc vt aty)
    (h_val : ∀ m, LExpr.denote tc op fv vt bv (s m) aty (h_s m) = val) :
    ∀ (e : LExprM T) (Δ₁ : List LMonoTy) (bv₁ : BVarVal tc vt Δ₁) (τ : LMonoTy)
      (h_e : LExpr.HasTypeA (Δ₁ ++ aty :: Δ) e τ)
      (h_r : LExpr.HasTypeA (Δ₁ ++ Δ) (LExpr.betaReduceK Δ₁.length s e) τ),
      LExpr.denote tc op fv vt (bv₁.append bv) (LExpr.betaReduceK Δ₁.length s e) τ h_r =
        LExpr.denote tc op fv vt (bv₁.append (.cons val bv)) e τ h_e := by
  intro e
  induction e with
  | const m c =>
    intro Δ₁ bv₁ τ h_e h_r
    have h1 := HasTypeA.const_inv h_e
    subst h1
    simp only [LExpr.betaReduceK] at h_r ⊢
    exact (Denotes_denote (Denotes.const _)).symm.trans (Denotes_denote (Denotes.const _))
  | op m o ty =>
    intro Δ₁ bv₁ τ h_e h_r
    cases ty with
    | none => cases h_e
    | some ty =>
      have h1 := HasTypeA.op_inv h_e; subst h1
      simp only [LExpr.betaReduceK] at h_r ⊢
      exact (Denotes_denote (Denotes.op _)).symm.trans (Denotes_denote (Denotes.op _))
  | read m x ty =>
    intro Δ₁ bv₁ τ h_e h_r
    cases ty with
    | none => cases h_e
    | some ty =>
      have h1 := HasTypeA.fvar_inv h_e; subst h1
      simp only [LExpr.betaReduceK, LocShape.mapChildren_identifier] at h_r ⊢
      exact (Denotes_denote (Denotes.read_var _)).symm.trans (Denotes_denote (Denotes.read_var _))
  | bvar m i =>
    intro Δ₁ bv₁ τ h_e h_r
    have h_look := HasTypeA.bvar_inv h_e
    by_cases hk : i = Δ₁.length
    · subst hk
      have hτ : τ = aty := by simpa using h_look.symm
      subst hτ
      simp only [LExpr.betaReduceK, BEq.rfl, ↓reduceIte] at h_r ⊢
      rw [denote_bvar tc op fv vt _ h_e, HList.get_append_cons_self bv₁ val bv]
      have h_o : LExpr.HasTypeA ([] ++ Δ) (s m) τ := h_s m
      have h_l : LExpr.HasTypeA ([] ++ (Δ₁ ++ Δ))
          (LExpr.liftBVars Δ₁.length (s m) ([] : List LMonoTy).length) τ := h_r
      have := liftBVars_denote tc op fv vt h_o h_l HList.nil bv₁ bv
      exact this.trans (h_val m)
    · have hne : (i == Δ₁.length) = false := by simpa using hk
      by_cases hgt : i > Δ₁.length
      · simp only [LExpr.betaReduceK, hne, Bool.false_eq_true, ↓reduceIte, hgt] at h_r ⊢
        rw [denote_bvar tc op fv vt _ h_r, denote_bvar tc op fv vt _ h_e]
        have hl₁ : Δ[i - 1 - Δ₁.length]? = some τ := by
          have := HasTypeA.bvar_inv h_r
          rwa [List.getElem?_append_right (by omega)] at this
        have hl₂ : (aty :: Δ)[i - Δ₁.length]? = some τ := by
          rwa [List.getElem?_append_right (by omega)] at h_look
        rw [HList.get_append_right bv₁ bv (i - 1) _ hl₁ (by omega),
          HList.get_append_right bv₁ (.cons val bv) i _ hl₂ (by omega),
          HList.get_congr_idx (.cons val bv) (show i - Δ₁.length = (i - 1 - Δ₁.length) + 1 by omega)
            hl₂ (by simpa using hl₁),
          HList.get_cons_succ]
      · simp only [LExpr.betaReduceK, hne, Bool.false_eq_true, ↓reduceIte, hgt] at h_r ⊢
        rw [denote_bvar tc op fv vt _ h_r, denote_bvar tc op fv vt _ h_e]
        have hlt : i < Δ₁.length := by omega
        have hl : Δ₁[i]? = some τ := by
          rwa [List.getElem?_append_left hlt] at h_look
        rw [HList.get_append_left bv₁ bv i _ hl, HList.get_append_left bv₁ (.cons val bv) i _ hl]
  | app m f a ih_f ih_a =>
    intro Δ₁ bv₁ τ h_e h_r
    simp only [LExpr.betaReduceK] at h_r ⊢
    obtain ⟨aty_e, hf_e, ha_e⟩ := HasTypeA.app_inv h_e
    obtain ⟨aty_r, hf_r, ha_r⟩ := HasTypeA.app_inv h_r
    have h_aty : aty_r = aty_e := by
      have h1 := LExpr.HasTypeA_to_typeCheck ha_r
      rw [betaReduceK_typeCheck (fun m => LExpr.HasTypeA_to_typeCheck (h_s m))] at h1
      have h2 := LExpr.HasTypeA_to_typeCheck ha_e
      rw [h1] at h2; cases h2; rfl
    subst h_aty
    rw [denote_app _ hf_r ha_r h_r, denote_app _ hf_e ha_e h_e,
      ih_f Δ₁ bv₁ _ hf_e hf_r, ih_a Δ₁ bv₁ _ ha_e ha_r]
  | abs m n ty b ih =>
    intro Δ₁ bv₁ τ h_e h_r
    cases ty with
    | none => cases h_e
    | some aty' =>
      simp only [LExpr.betaReduceK] at h_r ⊢
      obtain ⟨rty_e, hτ_e, hb_e⟩ := HasTypeA.abs_inv h_e
      obtain ⟨rty_r, hτ_r, hb_r⟩ := HasTypeA.abs_inv h_r
      subst hτ_e
      cases hτ_r
      rw [denote_abs _ hb_r h_r, denote_abs _ hb_e h_e]
      funext x
      exact ih (aty' :: Δ₁) (.cons x bv₁) _ hb_e hb_r
  | ite m c t f ih_c ih_t ih_f =>
    intro Δ₁ bv₁ τ h_e h_r
    simp only [LExpr.betaReduceK] at h_r ⊢
    obtain ⟨hc_e, ht_e, hf_e⟩ := HasTypeA.ite_inv h_e
    obtain ⟨hc_r, ht_r, hf_r⟩ := HasTypeA.ite_inv h_r
    rw [denote_ite _ hc_r ht_r hf_r h_r, denote_ite _ hc_e ht_e hf_e h_e,
      ih_c Δ₁ bv₁ _ hc_e hc_r, ih_t Δ₁ bv₁ _ ht_e ht_r, ih_f Δ₁ bv₁ _ hf_e hf_r]
  | eq m a b ih_a ih_b =>
    intro Δ₁ bv₁ τ h_e h_r
    simp only [LExpr.betaReduceK] at h_r ⊢
    obtain ⟨ty_e, hτ_e, ha_e, hb_e⟩ := HasTypeA.eq_inv h_e
    obtain ⟨ty_r, hτ_r, ha_r, hb_r⟩ := HasTypeA.eq_inv h_r
    subst hτ_e
    have h_ty : ty_r = ty_e := by
      have h1 := LExpr.HasTypeA_to_typeCheck ha_r
      rw [betaReduceK_typeCheck (fun m => LExpr.HasTypeA_to_typeCheck (h_s m))] at h1
      have h2 := LExpr.HasTypeA_to_typeCheck ha_e
      rw [h1] at h2; cases h2; rfl
    subst h_ty
    by_cases heq : LExpr.denote tc op fv vt (bv₁.append (.cons val bv)) a ty_r ha_e =
        LExpr.denote tc op fv vt (bv₁.append (.cons val bv)) b ty_r hb_e
    · rw [denote_eq_true _ ha_r hb_r h_r
        (by rw [ih_a Δ₁ bv₁ _ ha_e ha_r, ih_b Δ₁ bv₁ _ hb_e hb_r]; exact heq),
        denote_eq_true _ ha_e hb_e h_e heq]
    · rw [denote_eq_false _ ha_r hb_r h_r
        (by rw [ih_a Δ₁ bv₁ _ ha_e ha_r, ih_b Δ₁ bv₁ _ hb_e hb_r]; exact heq),
        denote_eq_false _ ha_e hb_e h_e heq]
  | quant m k n ty tr b ih_tr ih_b =>
    intro Δ₁ bv₁ τ h_e h_r
    cases ty with
    | none => cases h_e
    | some qty =>
      simp only [LExpr.betaReduceK] at h_r ⊢
      obtain ⟨_, hτ_e, _, hb_e⟩ := HasTypeA.quant_inv h_e
      obtain ⟨_, _, _, hb_r⟩ := HasTypeA.quant_inv h_r
      subst hτ_e
      exact denote_quant_congr hb_r hb_e h_r h_e fun x =>
        ih_b (qty :: Δ₁) (.cons x bv₁) _ hb_e hb_r

end Denote

end -- public section
