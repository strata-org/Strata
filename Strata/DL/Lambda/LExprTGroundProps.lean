/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprTEraseProps
public import Strata.DL.Lambda.LExprAliasFree
import all Strata.DL.Lambda.LExprT
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprTProps
import all Strata.DL.Lambda.LExprTypeSpec
import all Strata.DL.Lambda.LExprTypeSpecProps
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LTyUnify
import Strata.Util.Tactics

/-! # Resolution keeps ground annotations

`LExpr.resolve` annotates every operator and binder with the type it infers. When the input
already annotates each operator and binder with a type that has no type variable and no alias
(`LExpr.AnnotsGround`), the inferred type is that annotation, under every substitution that
absorbs the resolver's: the output, in its `unresolved` form, is the input up to the annotations
of its free variables (`LExpr.eraseFvarTys`).

Key definitions: `LExpr.eraseFvarTys`, `LExpr.AnnotsGround`.

Key theorem: `LExpr.resolve_unresolved_eraseFvarTys`.
-/

namespace Lambda

open Strata.Util (HMap HMaps)

public section

namespace LExpr

variable {T : LExprParams}

/-- `e` with the annotation of every free variable dropped. -/
@[expose] def eraseFvarTys : LExpr T.mono → LExpr T.mono
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .fvar m x _ => .fvar m x none
  | .abs m n ty e => .abs m n ty (eraseFvarTys e)
  | .quant m k n ty tr e => .quant m k n ty (eraseFvarTys tr) (eraseFvarTys e)
  | .app m f a => .app m (eraseFvarTys f) (eraseFvarTys a)
  | .ite m c t e => .ite m (eraseFvarTys c) (eraseFvarTys t) (eraseFvarTys e)
  | .eq m a b => .eq m (eraseFvarTys a) (eraseFvarTys b)

/-- The annotation `ty` is a type with no type variable and no alias among `aliases`. -/
@[expose] def GroundAnnot (aliases : List TypeAlias) (ty : Option LMonoTy) : Prop :=
  ∃ τ, ty = some τ ∧ τ.freeVars = [] ∧ LMonoTy.aliasFree aliases τ

/-- Every operator and binder of `e` is annotated with a type that has no type variable and no
alias among `aliases` (`GroundAnnot`). -/
@[expose] def AnnotsGround (aliases : List TypeAlias) : LExpr T.mono → Prop
  | .const .. | .bvar .. | .fvar .. => True
  | .op _ _ ty => GroundAnnot aliases ty
  | .abs _ _ ty e => GroundAnnot aliases ty ∧ AnnotsGround aliases e
  | .quant _ _ _ ty tr e => GroundAnnot aliases ty ∧ AnnotsGround aliases tr ∧
      AnnotsGround aliases e
  | .app _ f a => AnnotsGround aliases f ∧ AnnotsGround aliases a
  | .ite _ c t e => AnnotsGround aliases c ∧ AnnotsGround aliases t ∧ AnnotsGround aliases e
  | .eq _ a b => AnnotsGround aliases a ∧ AnnotsGround aliases b

/-- Opening a bound variable keeps the annotations of operators and binders. -/
private theorem AnnotsGround_varOpen {aliases : List TypeAlias} (k : Nat)
    (x : IdentT LMonoTy T.IDMeta) (e : LExpr T.mono) (h : e.AnnotsGround aliases) :
    (LExpr.varOpen k x e).AnnotsGround aliases := by
  induction e generalizing k with
  | bvar m i =>
    simp only [LExpr.varOpen, LExpr.substK]
    split <;> trivial
  | _ => simp_all [LExpr.varOpen, LExpr.substK, AnnotsGround]

/-- Dropping free-variable annotations commutes with opening a bound variable. -/
private theorem eraseFvarTys_varOpen (k : Nat) (x : T.Identifier) (t : LMonoTy)
    (e : LExpr T.mono) :
    (LExpr.varOpen k (x, some t) e).eraseFvarTys = LExpr.varOpen k (x, none) e.eraseFvarTys := by
  induction e generalizing k with
  | bvar m i =>
    simp only [LExpr.varOpen, LExpr.substK, eraseFvarTys]
    split <;> rfl
  | _ => simp_all [LExpr.varOpen, LExpr.substK, eraseFvarTys]

/-- Closing a variable of a resolved expression, then dropping free-variable annotations, is
dropping them, then closing the unannotated variable. -/
private theorem eraseFvarTys_unresolved_varCloseT [DecidableEq T.IDMeta] (k : Nat)
    (x : T.Identifier) (et : LExprT T.mono) :
    (LExpr.unresolved (LExpr.varCloseT k x et)).eraseFvarTys =
      LExpr.varClose k (x, none) (LExpr.unresolved et).eraseFvarTys := by
  induction et generalizing k with
  | fvar m y ty =>
    simp only [LExpr.varCloseT]
    split <;> rename_i hxy <;>
      simp_all [LExpr.unresolved, eraseFvarTys, LExpr.varClose]
  | abs m name ty b ih =>
    simp only [LExpr.varCloseT, LExpr.unresolved]
    split <;> simp only [eraseFvarTys, LExpr.varClose, ih (k + 1)]
  | _ => simp_all [LExpr.varCloseT, LExpr.unresolved, eraseFvarTys, LExpr.varClose]

/-- Dropping free-variable annotations keeps the variables. -/
theorem getVars_eraseFvarTys (e : LExpr T.mono) :
    LExpr.getVars e.eraseFvarTys = LExpr.getVars e := by
  induction e <;> simp only [eraseFvarTys, LExpr.getVars, *]

/-- Closing the binder variable after opening with it gives back the expression with its
free-variable annotations dropped, when the variable is not free in it. -/
private theorem varClose_varOpen_eraseFvarTys [DecidableEq T.IDMeta] (k : Nat)
    (x : T.Identifier) (e : LExpr T.mono) (hx : x ∉ LExpr.getVars e) :
    LExpr.varClose k (x, none) (LExpr.varOpen k (x, none) e.eraseFvarTys) = e.eraseFvarTys := by
  refine LExpr.varClose_of_varOpen fun hmem => hx ?_
  rw [← getVars_eraseFvarTys, getVars_eq_freeVars_idents]
  exact List.mem_map.mpr ⟨(x, none), hmem, rfl⟩

variable [ToString T.IDMeta] [DecidableEq T.IDMeta] [Hashable T.IDMeta]
  [Std.ToFormat T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)]
  [Std.ToFormat T.Metadata]

omit [ToString T.IDMeta] [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- Instantiating a type with no type variable and no alias gives the type itself. -/
private theorem instantiateWithCheck_ground {C : LContext T} {Env Env' : TEnv T.IDMeta}
    {τ τ' : LMonoTy} (hv : τ.freeVars = []) (ha : LMonoTy.aliasFree Env.context.aliases τ)
    (h : LMonoTy.instantiateWithCheck τ C Env = .ok (τ', Env')) : τ' = τ := by
  obtain ⟨τi, Envi, Envr, hi, hr⟩ := LMonoTy.instantiateWithCheck_decompose τ C Env τ' Env' h
  obtain ⟨S, -, hm, hc, -⟩ := LMonoTys.instantiateEnv_subst _ _ _ _ _ hi
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true,
    LMonoTy.subst_ground S τ hv] at hm
  subst hm
  rw [resolveAliases_aliasFree τi Envi (hc ▸ ha)] at hr
  cases hr
  rfl

omit [ToString T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- A binder annotated with a type with no type variable and no alias is typed by it. -/
private theorem typeBoundVar_ground {C : LContext T} {Env Env1 : TEnv T.IDMeta}
    {ty : Option LMonoTy} {avoid : List T.Identifier} {xv : T.Identifier} {xty : LMonoTy}
    (hg : GroundAnnot Env.context.aliases ty)
    (h : typeBoundVar C Env ty avoid = .ok (xv, xty, Env1)) : ty = some xty := by
  obtain ⟨τ, rfl, hv, ha⟩ := hg
  simp only [typeBoundVar, Bind.bind, Except.bind] at h
  cases hl : liftGenEnv (HasGen.genVar avoid) Env with
  | error _ => rw [hl] at h; simp at h
  | ok r =>
    obtain ⟨xv', Envg⟩ := r
    have hcg := liftGenEnv_context Env xv' Envg hl
    rw [hl] at h
    simp only at h
    cases hi : LMonoTy.instantiateWithCheck τ C Envg with
    | error _ => rw [hi] at h; simp at h
    | ok r =>
      obtain ⟨τ', Envi⟩ := r
      rw [hi] at h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2.1, instantiateWithCheck_ground hv (hcg ▸ ha) hi]

omit [ToString T.IDMeta] [DecidableEq T.IDMeta] [Hashable T.IDMeta] [Std.ToFormat T.IDMeta]
  [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- The `unresolved` form of a resolved operator node, after a substitution. -/
private theorem unresolved_applySubstT_op (m : T.Metadata) (ty : LMonoTy) (o : T.Identifier)
    (oty : Option LMonoTy) (S : Subst) :
    unresolved (applySubstT (.op ⟨m, ty⟩ o oty : LExprT T.mono) S) =
      .op m o (some (LMonoTy.subst S ty)) := rfl

omit [ToString T.IDMeta] [DecidableEq T.IDMeta] [Hashable T.IDMeta] [Std.ToFormat T.IDMeta]
  [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- The `unresolved` form of a resolved quantifier node, after a substitution. -/
private theorem unresolved_applySubstT_quant (m : T.Metadata) (ty : LMonoTy) (qk : QuantifierKind)
    (n : String) (bty : LMonoTy) (tr b : LExprT T.mono) (S : Subst) :
    unresolved (applySubstT (.quant ⟨m, ty⟩ qk n bty tr b : LExprT T.mono) S) =
      .quant m qk n (some (LMonoTy.subst S ty)) (unresolved (applySubstT tr S))
        (unresolved (applySubstT b S)) := rfl

omit [ToString T.IDMeta] [DecidableEq T.IDMeta] [Hashable T.IDMeta] [Std.ToFormat T.IDMeta]
  [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- The `unresolved` form of a resolved abstraction node whose type is a function type, after a
substitution. -/
private theorem unresolved_applySubstT_abs (m : T.Metadata) (mty a r : LMonoTy) (n : String)
    (bty : Option LMonoTy) (b : LExprT T.mono) (S : Subst)
    (h : LMonoTy.subst S mty = .tcons "arrow" [a, r]) :
    unresolved (applySubstT (.abs ⟨m, mty⟩ n bty b : LExprT T.mono) S) =
      .abs m n (some a) (unresolved (applySubstT b S)) := by
  simp only [applySubstT, replaceMetadata, unresolved, h, LMonoTy.isArrow]

omit [ToString T.IDMeta] [DecidableEq T.IDMeta] [Hashable T.IDMeta] [Std.ToFormat T.IDMeta]
  [HasGen T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- The type a substitution gives a ground annotation's type variables is the annotation. -/
private theorem subst_eq_of_unify {S S1 : Subst} {ty τ : LMonoTy} (hS : Subst.absorbs S S1)
    (hu : LMonoTy.subst S1 ty = LMonoTy.subst S1 τ) (hv : τ.freeVars = []) :
    LMonoTy.subst S ty = τ := by
  rw [← LMonoTy.subst_absorbs S S1 ty hS, hu, LMonoTy.subst_absorbs S S1 τ hS,
    LMonoTy.subst_ground S τ hv]

omit [ToString T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- `resolveAux` keeps the ground annotations of its input, under every substitution that
absorbs its final one. -/
private theorem resolveAux_unresolved_eraseFvarTys (C : LContext T) (Env Env' : TEnv T.IDMeta)
    (e : LExpr T.mono) (et : LExprT T.mono) (h_res : resolveAux C Env e = .ok (et, Env'))
    (h_envwf : TEnvWF Env) (h_ne : Env.context.types ≠ []) (h_fwf : FactorySigWF C.functions) :
    e.AnnotsGround Env.context.aliases → ∀ S, Subst.absorbs S Env'.stateSubstInfo.subst →
      (unresolved (applySubstT et S)).eraseFvarTys = e.eraseFvarTys := by
  apply resolveAux_ind
    (P := fun e et _ Env Env' => e.AnnotsGround Env.context.aliases →
      ∀ S, Subst.absorbs S Env'.stateSubstInfo.subst →
        (unresolved (applySubstT et S)).eraseFvarTys = e.eraseFvarTys)
    (e := e) (et := et) (C := C) (Env := Env) (Env' := Env')
    (h_res := h_res) (h_envwf := h_envwf) (h_ne := h_ne) (h_fwf := h_fwf)
  case h_const =>
    intro m c et C Env Env' h_res _ _ _ _ S _
    obtain ⟨-, -, rfl, -⟩ := resolveAux_const_shape C Env Env' m c et h_res
    rfl
  case h_op =>
    intro m o oty et C Env Env' h_res _ _ _ hg S hS
    obtain ⟨τ, rfl, hv, ha⟩ := hg
    simp only [resolveAux, Bind.bind, Except.bind] at h_res
    elim_err h_res with func hfunc
    elim_err h_res with scheme htype
    elim_err h_res with pr hinst
    obtain ⟨ty, Env1⟩ := pr
    dsimp only at h_res
    elim_err h_res with v2 hinst2
    obtain ⟨ann', Env2⟩ := v2
    dsimp only at h_res
    elim_err h_res with S1 hmap
    simp only [Except.ok.injEq, Prod.mk.injEq] at h_res
    obtain ⟨rfl, rfl⟩ := h_res
    have hc := LTy_instantiateWithCheck_context' _ _ _ _ _ hinst
    rw [instantiateWithCheck_ground hv (hc ▸ ha) hinst2] at hmap
    have hu := Constraints.unify_sound _ _ _ (unify_of_mapError hmap) _ (List.mem_singleton_self _)
    rw [unresolved_applySubstT_op, subst_eq_of_unify hS hu hv]
  case h_fvar =>
    intro m x fty et C Env Env' h_res _ _ _ _ S _
    obtain ⟨ty, -, rfl⟩ := resolveAux_fvar_shape C Env Env' m x fty et h_res
    rfl
  case h_app =>
    intro m e1 e2 et C Env Env' e1t Env1 e2t Env2 fresh EnvG substInfo
      _ _ _ _ _ hEt hEnv' hab1 hab2 _ _ _ _ _ _ _ h_ctx1 _ h_ctx2 ih1 ih2 hg S hS
    subst hEt
    rw [hEnv'] at hS
    simp only [AnnotsGround] at hg
    have ih1 := ih1 hg.1 S (Subst.absorbs_trans _ _ _ hab1 hS)
    have ih2 := ih2 (h_ctx1.2 ▸ hg.2) S (Subst.absorbs_trans _ _ _ hab2 hS)
    simp only [applySubstT, replaceMetadata, unresolved, eraseFvarTys] at ih1 ih2 ⊢
    rw [ih1, ih2]
  case h_abs =>
    intro m name bty body et C Env Env' xv xty Env1 et_body Env2
      _ hBound _ hEt hEnv' _ _ _ _ _ h_aliases ih hg S hS
    subst hEt hEnv'
    simp only [AnnotsGround] at hg
    have hty := typeBoundVar_ground hg.1 hBound
    have hxv := typeBoundVar_xv_not_mem_avoid C Env bty xv xty Env1 hBound
    have ih := ih (h_aliases ▸ AnnotsGround_varOpen 0 _ body hg.2) S hS
    obtain ⟨τ, hτ, hv, -⟩ := hg.1
    subst hty
    cases hτ
    have hxv' : xv ∉ LExpr.getVars body := by
      rw [getVars_eq_freeVars_idents]
      exact hxv
    have hS' : Subst.absorbs S Env2.stateSubstInfo.subst := hS
    rw [unresolved_applySubstT_abs (a := xty)
      (r := LMonoTy.subst S (toLMonoTy (LExpr.varCloseT 0 xv et_body))) (h := by
      simp only [LMonoTy.subst_tcons_pair, LMonoTy.subst_absorbs S _ _ hS',
        LMonoTy.subst_ground S _ hv])]
    simp only [eraseFvarTys]
    rw [applySubstT_varCloseT_comm, eraseFvarTys_unresolved_varCloseT, ih, eraseFvarTys_varOpen,
      varClose_varOpen_eraseFvarTys 0 xv body hxv']
  case h_quant =>
    intro m qk name bty triggers body et C Env Env' xv xty Env1 et_body Env2 et_tr Env3 substInfo
      _ hBound _ _ hUnify hEt hEnv' hab32 _ _ _ _ _ h_aliases _ h_ctx2 ihBody ihTr hg S hS
    subst hEt hEnv'
    have hS3 : Subst.absorbs S Env3.stateSubstInfo.subst :=
      Subst.absorbs_trans _ _ _ (Constraints.unify_absorbs _ _ _ hUnify) hS
    simp only [AnnotsGround] at hg
    have hty := typeBoundVar_ground hg.1 hBound
    have hxv := typeBoundVar_xv_not_mem_avoid C Env bty xv xty Env1 hBound
    simp only [List.map_append, List.mem_append, not_or] at hxv
    have ihB := ihBody (h_aliases ▸ AnnotsGround_varOpen 0 _ body hg.2.2) S
      (Subst.absorbs_trans _ _ _ hab32 hS3)
    have ihT := ihTr (h_ctx2.2 ▸ h_aliases ▸ AnnotsGround_varOpen 0 _ triggers hg.2.1) S hS3
    obtain ⟨τ, hτ, hv, -⟩ := hg.1
    subst hty
    cases hτ
    have hS' : Subst.absorbs S substInfo.subst := hS
    have hgv : ∀ g : LExpr T.mono, xv ∉ List.map (fun x => x.fst) g.freeVars →
        xv ∉ LExpr.getVars g := fun g h => by rw [getVars_eq_freeVars_idents]; exact h
    rw [unresolved_applySubstT_quant, LMonoTy.subst_absorbs S _ _ hS',
      LMonoTy.subst_ground S _ hv]
    simp only [eraseFvarTys]
    rw [applySubstT_varCloseT_comm, eraseFvarTys_unresolved_varCloseT, ihT, eraseFvarTys_varOpen,
      varClose_varOpen_eraseFvarTys 0 xv triggers (hgv _ hxv.1), applySubstT_varCloseT_comm,
      eraseFvarTys_unresolved_varCloseT, ihB, eraseFvarTys_varOpen,
      varClose_varOpen_eraseFvarTys 0 xv body (hgv _ hxv.2)]
  case h_eq =>
    intro m e1 e2 et C Env Env' e1t Env1 e2t Env2 substInfo
      _ _ _ hUnify hEt hEnv' _ hab21 _ _ _ _ h_ctx1 _ h_ctx2 ih1 ih2 hg S hS
    subst hEt
    rw [hEnv'] at hS
    have hS2 := Subst.absorbs_trans _ _ _ (Constraints.unify_absorbs _ _ _ hUnify) hS
    simp only [AnnotsGround] at hg
    have ih1 := ih1 hg.1 S (Subst.absorbs_trans _ _ _ hab21 hS2)
    have ih2 := ih2 (h_ctx1.2 ▸ hg.2) S hS2
    simp only [applySubstT, replaceMetadata, unresolved, eraseFvarTys] at ih1 ih2 ⊢
    rw [ih1, ih2]
  case h_ite =>
    intro m c th el et C Env Env' ct Env1 tht Env2 elt Env3 substInfo
      _ _ _ _ hUnify hEt hEnv' hab21 hab32 _ _ _ _ h_ctx1 _ h_ctx2 _ h_ctx3 ihc iht ihe hg S hS
    subst hEt
    rw [hEnv'] at hS
    have hS3 := Subst.absorbs_trans _ _ _ (Constraints.unify_absorbs _ _ _ hUnify) hS
    have hS2 := Subst.absorbs_trans _ _ _ hab32 hS3
    simp only [AnnotsGround] at hg
    have ihc := ihc hg.1 S (Subst.absorbs_trans _ _ _ hab21 hS2)
    have iht := iht (h_ctx1.2 ▸ hg.2.1) S hS2
    have ihe := ihe (h_ctx2.2 ▸ hg.2.2) S hS3
    simp only [applySubstT, replaceMetadata, unresolved, eraseFvarTys] at ihc iht ihe ⊢
    rw [ihc, iht, ihe]

omit [ToString T.IDMeta] [Std.ToFormat (LFunc T)] [Std.ToFormat T.Metadata] in
/-- **Resolution keeps ground annotations**: when every operator and binder of `e` is annotated
with a type that has no type variable and no alias of the context (`AnnotsGround`), the output of
`LExpr.resolve`, under every substitution that absorbs the resolver's final one, is `e` up to
the annotations of its free variables. -/
theorem resolve_unresolved_eraseFvarTys {C : LContext T} {Env Env' : TEnv T.IDMeta}
    {e : LExpr T.mono} {et : LExprT T.mono}
    (h : LExpr.resolve C Env e = .ok (et, Env'))
    (h_envwf : TEnvWF Env)
    (h_fwf : FactorySigWF C.functions)
    (hg : e.AnnotsGround Env.context.aliases)
    (S : Subst)
    (hS : Subst.absorbs S Env'.stateSubstInfo.subst) :
    (unresolved (applySubstT et S)).eraseFvarTys = e.eraseFvarTys := by
  obtain ⟨Env0, etAux, haux, hsub, hwf, hne0, -, h0⟩ := resolve_resolveAux_init e et C Env Env' h
  have hal : Env0.context.aliases = Env.context.aliases := by
    subst h0
    split <;> rfl
  rw [← hsub, applySubstT_absorbs S _ hS]
  exact resolveAux_unresolved_eraseFvarTys C Env0 Env' e etAux haux (hwf h_envwf) hne0 h_fwf
    (hal ▸ hg) S hS

end LExpr

end

end Lambda
