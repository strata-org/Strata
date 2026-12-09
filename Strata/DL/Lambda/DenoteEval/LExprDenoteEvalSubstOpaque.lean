/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
import Strata.DL.Lambda.LExprEvalFuelProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.ConcreteEvalSubstOpaque
import all Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.Denote.InterpSubstOpaque
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.LSortProps
import all Strata.DL.Lambda.FactoryProps

/-! # Evaluation in a model read through an opaque-type substitution

`Interp.substOpaque` reads a model `M` of a factory through an opaque-type substitution `σ`: its
sort `s` denotes what `s.substOpaque σ` denotes in `M`. A value `w` of the substituted model
and a value `v` of `M` correspond (`SemValue.PullsBack σ tc w v`) when `v`'s sort is the
substitution of `w`'s and they hold the same element; two stores correspond when they bind the
same variables to corresponding values (`ValStore.PullsBack`).

`LExpr.denoteEval_pullBack` compares two instances `e.applyTypeSubst S_t` and
`e.applyTypeSubst S_s` of an expression `e` that `σ` leaves alone: evaluated in corresponding
stores, under the substituted model and under `M`, they give corresponding values when reading
each type variable of `e` in the first world and substituting gives its reading in the second.
-/

public section

namespace Lambda

variable {T : LExprParams}

/-- The value `v` of a model with type-constructor interpretation `tc` is the value `w` of the
    model read through `σ` (`TyConstrInterp.substOpaque`): its sort is the substitution of the
    sort of `w`, and it holds the same element. -/
@[expose] def SemValue.PullsBack (σ : OpaqueTypeSubst) (tc : TyConstrInterp) (w v : SemValue) :
    Prop :=
  w.tc = tc.substOpaque σ ∧ v.tc = tc ∧ v.sort = w.sort.substOpaque σ ∧ HEq w.val v.val

/-- The store `σs` of a model with type-constructor interpretation `tc` binds the variables the
    store `σt` of the model read through `σ` binds, to corresponding values
    (`SemValue.PullsBack`). -/
@[expose] def ValStore.PullsBack (σ : OpaqueTypeSubst) (tc : TyConstrInterp) (σt σs : ValStore T) :
    Prop :=
  ∀ x, Option.Rel (SemValue.PullsBack σ tc) (σt x) (σs x)

variable [DecidableEq T.IDMeta]

omit [DecidableEq T.IDMeta] in
/-- The free-variable occurrences of an instance of `e` carry the instances of its annotations. -/
private theorem LExpr.freeVars_applyTypeSubst (S : Subst) (e : LExpr T.mono) :
    (e.applyTypeSubst S).freeVars = e.freeVars.map (fun p => (p.1, p.2.map (LMonoTy.subst S))) :=
  by rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType, freeVars_replaceUserProvidedType]

/-- An instance of `e` whose annotations are the sorts of the values a store holds is left alone
    by annotating it with them. -/
private theorem LExpr.annotateFvars_applyTypeSubst_self {S : Subst} {σ : ValStore T}
    {e : LExpr T.mono}
    (h : ∀ x ty?, (x, ty?) ∈ e.freeVars → ∃ ty, ty? = some ty ∧ σ.ann x = some (ty.subst S)) :
    (e.applyTypeSubst S).annotateFvars σ.ann = e.applyTypeSubst S := by
  refine LExpr.annotateFvars_eq_self _ fun x ty? hx => ?_
  rw [LExpr.freeVars_applyTypeSubst] at hx
  obtain ⟨⟨y, t?⟩, hy, he⟩ := List.mem_map.mp hx
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨ty, rfl, hann⟩ := h _ _ hy
  exact ⟨_, rfl, hann⟩

omit [DecidableEq T.IDMeta] in
/-- Reading a stored value of the interpretation at its sort gives its element. -/
private theorem ValStore.fvarVal_heq_of {tc : TyConstrInterp} [TyConstrInterp.AllInhabited tc]
    {σ : ValStore T} {x : Identifier T.IDMeta} {v : SemValue} (hx : σ x = some v)
    (htc : v.tc = tc) {s : LSort} (hs : v.sort = s) : HEq (σ.fvarVal tc x s) v.val := by
  obtain ⟨tc₀, s₀, val⟩ := v
  simp only at htc hs
  subst htc hs
  simp only [ValStore.fvarVal, hx, Option.bind_some, SemValue.read, and_self, ↓reduceDIte,
    Option.getD_some]
  exact cast_heq _ _

omit [DecidableEq T.IDMeta] in
/-- Denotations of equal expressions at equal types under equal valuations are related. -/
private theorem denote_heq_of_eqs {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt₁ vt₂ : TyVarVal} (hvt : vt₁ = vt₂) {e₁ e₂ : LExpr T.mono} (he : e₁ = e₂)
    {τ₁ τ₂ : LMonoTy} (hτ : τ₁ = τ₂) (h₁ : LExpr.HasTypeA [] e₁ τ₁) (h₂ : LExpr.HasTypeA [] e₂ τ₂) :
    HEq (LExpr.denote tc op fv vt₁ .nil e₁ τ₁ h₁) (LExpr.denote tc op fv vt₂ .nil e₂ τ₂ h₂) := by
  subst hvt; exact denote_heq_congr he hτ h₁ h₂

/-- **Instances of an expression evaluate to corresponding values in corresponding stores.**
    Let `Mt` be a model `Ms` read through `σ` (same factory, `Interp.substOpaque`), with
    type-variable valuations `vt'` and `vt`, and `e` an expression with its own typing that `σ`
    leaves alone, whose constants keep datatype sorts under `σ`. When reading a type variable
    instantiated by `S_t` with `vt'` and substituting gives its reading instantiated by `S_s`
    with `vt`, and corresponding stores hold at each free-variable occurrence of `e` values whose
    sorts are its annotation instantiated by `S_t`, respectively `S_s`, the two instances of `e`
    evaluate to corresponding values whenever both evaluate. -/
theorem LExpr.denoteEval_pullBack {σ : OpaqueTypeSubst} (hσ : σ.AvoidsBuiltins)
    {Ms Mt : ModeledFactory T}
    (htc : Mt.model.tcInterp = Ms.model.tcInterp.substOpaque σ)
    (hop : HEq Mt.model.opInterp (Ms.model.opInterp.substOpaque hσ))
    {S_t S_s : Subst}
    (hvt : ∀ x, (match S_t.find? x with
        | some t => LMonoTy.substTyVars Mt.tyVarVal t | none => Mt.tyVarVal x).substOpaque σ =
      (match S_s.find? x with
        | some t => LMonoTy.substTyVars Ms.tyVarVal t | none => Ms.tyVarVal x))
    {σt σs : ValStore T} (hst : ValStore.PullsBack σ Ms.model.tcInterp σt σs)
    {e : LExpr T.mono} {τ₀ : LMonoTy} (hτ₀ : LExpr.HasTypeA [] e τ₀) (he : e.substOpaque σ = e)
    (hk : ∀ c ∈ e.getConsts, c.dataSortsKept σ = true)
    (hann_t : ∀ x ty?, (x, ty?) ∈ e.freeVars → ∃ ty, ty? = some ty ∧
      σt.ann x = some (ty.subst S_t))
    (hann_s : ∀ x ty?, (x, ty?) ∈ e.freeVars → ∃ ty, ty? = some ty ∧
      σs.ann x = some (ty.subst S_s))
    {w v : SemValue}
    (ht : (e.applyTypeSubst S_t).denoteEval Mt σt = some w)
    (hs : (e.applyTypeSubst S_s).denoteEval Ms σs = some v) :
    SemValue.PullsBack σ Ms.model.tcInterp w v := by
  obtain ⟨Ft, ⟨tct, opt, hinht, hict, haxt, hcct⟩, vt'⟩ := Mt
  obtain ⟨Fs, ⟨tc, op, hinhs, hics, haxs, hccs⟩, vt⟩ := Ms
  simp only at htc hop hvt ht hs hst ⊢
  subst htc
  obtain rfl := eq_of_heq hop
  obtain ⟨-, τt, hτt, -, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp ht
  obtain ⟨-, τs, hτs, -, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp hs
  have hAt := LExpr.annotateFvars_applyTypeSubst_self hann_t
  have hAs := LExpr.annotateFvars_applyTypeSubst_self hann_s
  have hsubt : LExpr.HasTypeA [] (e.applyTypeSubst S_t) (τ₀.subst S_t) := by
    simpa using applyTypeSubst_typeCheck S_t hτ₀
  have hsubs : LExpr.HasTypeA [] (e.applyTypeSubst S_s) (τ₀.subst S_s) := by
    simpa using applyTypeSubst_typeCheck S_s hτ₀
  have hτt_eq : τt = τ₀.subst S_t := by
    have h1 := LExpr.HasTypeA_to_typeCheck hτt
    rw [hAt, LExpr.HasTypeA_to_typeCheck hsubt] at h1
    exact (Option.some.inj h1).symm
  have hτs_eq : τs = τ₀.subst S_s := by
    have h1 := LExpr.HasTypeA_to_typeCheck hτs
    rw [hAs, LExpr.HasTypeA_to_typeCheck hsubs] at h1
    exact (Option.some.inj h1).symm
  have h' := LExpr.HasTypeA.substOpaque hσ hτ₀ hk
  have hτσ : τ₀.substOpaque σ = τ₀ := by
    have h1 := LExpr.HasTypeA_to_typeCheck h'
    rw [List.map_nil, he, LExpr.HasTypeA_to_typeCheck hτ₀] at h1
    exact (Option.some.inj h1).symm
  let VT : TyVarVal := fun x => match S_t.find? x with
    | some t => LMonoTy.substTyVars vt' t | none => vt' x
  let VS : TyVarVal := fun x => match S_s.find? x with
    | some t => LMonoTy.substTyVars vt t | none => vt x
  have hVS : VT.substOpaque σ = VS := funext hvt
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show LMonoTy.substTyVars vt τs = (LMonoTy.substTyVars vt' τt).substOpaque σ
    rw [hτt_eq, hτs_eq, substTyVars_subst, substTyVars_subst, LMonoTy.substTyVars_substOpaque,
      hτσ]
    exact congrArg (LMonoTy.substTyVars · τ₀) hVS.symm
  · let fvt := @ValStore.fvarVal T (tc.substOpaque σ) hinht σt
    let fvs := @ValStore.fvarVal T tc hinhs σs
    have hfv : ∀ x ty, (x, some ty) ∈ e.freeVars →
        fvt x (ty.substTyVars VT) = (fvs.substOpaque hσ) x (ty.substTyVars VT) := by
      intro x ty hx
      obtain ⟨ty', hty', hann⟩ := hann_t x (some ty) hx
      cases hty'
      obtain ⟨wx, hwx, hwsort⟩ : ∃ wx, σt x = some wx ∧ wx.sort.toMonoTy = ty.subst S_t := by
        simpa [ValStore.ann] using hann
      have hrel := hst x
      rw [hwx] at hrel
      obtain ⟨vx, hvx, hpb⟩ : ∃ vx, σs x = some vx ∧ SemValue.PullsBack σ tc wx vx := by
        generalize hox : σs x = ox at hrel
        cases hrel with
        | some h => exact ⟨_, rfl, h⟩
      have hsx : ty.substTyVars VT = wx.sort := by
        rw [show ty.substTyVars VT = (ty.subst S_t).substTyVars vt' from
          (substTyVars_subst vt' S_t ty).symm, ← hwsort, LSort.toMonoTy_substTyVars]
      apply eq_of_heq
      refine (ValStore.fvarVal_heq_of hwx hpb.1 hsx.symm).trans (hpb.2.2.2.trans ?_)
      refine (ValStore.fvarVal_heq_of hvx hpb.2.1
        (s := (ty.substTyVars VT).substOpaque σ) (by rw [hpb.2.2.1, hsx])).symm.trans ?_
      exact (cast_heq _ _).symm
    have htd_t : TyDenote (tc.substOpaque σ) vt' (τ₀.subst S_t) =
        TyDenote (tc.substOpaque σ) VT τ₀ := by
      unfold TyDenote; rw [substTyVars_subst]; rfl
    have htd_s : TyDenote tc vt (τ₀.subst S_s) = TyDenote tc VS τ₀ := by
      unfold TyDenote; rw [substTyVars_subst]; rfl
    have e1 := denote_heq_of_eqs (op := op.substOpaque hσ) (fv := fvt) (vt₁ := vt') rfl hAt
      hτt_eq hτt hsubt
    have e2 := denote_applyTypeSubst (tc.substOpaque σ) (op.substOpaque hσ) fvt (vt := vt')
      (vt' := VT) rfl hτ₀ hsubt htd_t
    have e3 := denote_substOpaque_of_agree hσ tc op fvt fvs VT hτ₀ h' hk hfv
    have e4 := denote_heq_of_eqs (op := op) (fv := fvs) hVS he hτσ h' hτ₀
    have e5 := denote_applyTypeSubst tc op fvs (vt := vt) (vt' := VS) rfl hτ₀ hsubs htd_s
    have e6 := denote_heq_of_eqs (op := op) (fv := fvs) (vt₁ := vt) rfl hAs hτs_eq hτs hsubs
    exact e1.trans ((heq_of_eq e2).trans ((cast_heq _ _).trans (e3.trans (e4.trans
      ((cast_heq _ _).symm.trans ((heq_of_eq e5).symm.trans e6.symm))))))

/-- **An instance of a typed expression evaluates** at a ground instance of its type, in a store
    holding at each free-variable occurrence a value of the model whose sort is the instance of
    the annotation: to a value of the model of that sort. -/
theorem LExpr.denoteEval_applyTypeSubst_of_typed {M : ModeledFactory T} {σ : ValStore T}
    {S : Subst} {e : LExpr T.mono} {τ : LMonoTy} (hτ : LExpr.HasTypeA [] e τ)
    (hg : (τ.subst S).IsGround)
    (hann : ∀ x ty?, (x, ty?) ∈ e.freeVars → ∃ ty, ty? = some ty ∧
      σ.ann x = some (ty.subst S))
    (hwf : ∀ x v, σ x = some v → v.tc = M.model.tcInterp) :
    ∃ v, (e.applyTypeSubst S).denoteEval M σ = some v ∧ v.tc = M.model.tcInterp ∧
      v.sort.toMonoTy = τ.subst S := by
  have hA := LExpr.annotateFvars_applyTypeSubst_self hann
  have hsub : LExpr.HasTypeA [] (e.applyTypeSubst S) (τ.subst S) := by
    simpa using applyTypeSubst_typeCheck S hτ
  have hsub' : ((e.applyTypeSubst S).annotateFvars σ.ann).HasTypeA [] (τ.subst S) := by
    rw [hA]; exact hsub
  refine ⟨_, LExpr.denoteEval_eq_some_iff.mpr ⟨?_, _, hsub', hg, rfl⟩, rfl, ?_⟩
  · intro x hx
    rw [Lambda.getVars_applyTypeSubst, getVars_eq_freeVars_idents] at hx
    obtain ⟨⟨y, ty?⟩, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ty, -, hann⟩ := hann y ty? hy
    obtain ⟨v, hv, -⟩ : ∃ v, σ y = some v ∧ _ := by
      simpa [ValStore.ann] using hann
    exact ⟨v, hv, hwf y v hv⟩
  · show (LMonoTy.substTyVars M.tyVarVal (τ.subst S)).toMonoTy = τ.subst S
    rw [hg.substTyVars_eq M.tyVarVal refTyVarVal]
    exact hg

omit [DecidableEq T.IDMeta] in
/-- Stores that correspond after changing one variable to corresponding values. -/
theorem ValStore.PullsBack.update {σ : OpaqueTypeSubst} {tc : TyConstrInterp}
    {σt σs σt' σs' : ValStore T} {x : Identifier T.IDMeta} {w v : SemValue}
    (h : ValStore.PullsBack σ tc σt σs) (hwv : SemValue.PullsBack σ tc w v)
    (ht : σt' x = some w) (htf : ∀ y, x ≠ y → σt' y = σt y)
    (hs : σs' x = some v) (hsf : ∀ y, x ≠ y → σs' y = σs y) :
    ValStore.PullsBack σ tc σt' σs' := fun y => by
  by_cases hxy : x = y
  · subst hxy; rw [ht, hs]; exact .some hwv
  · rw [htf y hxy, hsf y hxy]; exact h y

omit [DecidableEq T.IDMeta] in
/-- A variable the second of corresponding stores binds, the first binds, to a corresponding
    value. -/
theorem ValStore.PullsBack.of_some {σ : OpaqueTypeSubst} {tc : TyConstrInterp}
    {σt σs : ValStore T} (h : ValStore.PullsBack σ tc σt σs) {x : Identifier T.IDMeta}
    {v : SemValue} (hv : σs x = some v) :
    ∃ w, σt x = some w ∧ SemValue.PullsBack σ tc w v := by
  have hx := h x
  rw [hv] at hx
  generalize hw : σt x = ow at hx
  cases hx with
  | some h => exact ⟨_, rfl, h⟩

omit [DecidableEq T.IDMeta] in
/-- A variable the first of corresponding stores binds, the second binds, to a corresponding
    value. -/
theorem ValStore.PullsBack.of_some' {σ : OpaqueTypeSubst} {tc : TyConstrInterp}
    {σt σs : ValStore T} (h : ValStore.PullsBack σ tc σt σs) {x : Identifier T.IDMeta}
    {w : SemValue} (hw : σt x = some w) :
    ∃ v, σs x = some v ∧ SemValue.PullsBack σ tc w v := by
  have hx := h x
  rw [hw] at hx
  generalize hv : σs x = ov at hx
  cases hx with
  | some h => exact ⟨_, rfl, h⟩

omit [DecidableEq T.IDMeta] in
/-- Corresponding stores bind the same variables. -/
theorem ValStore.PullsBack.isSome_eq {σ : OpaqueTypeSubst} {tc : TyConstrInterp}
    {σt σs : ValStore T} (h : ValStore.PullsBack σ tc σt σs) (x : Identifier T.IDMeta) :
    (σt x).isSome = (σs x).isSome := by
  have hx := h x
  revert hx
  generalize σt x = a
  generalize σs x = b
  intro hx
  cases hx <;> rfl

/-- Corresponding Boolean values are the same Boolean. -/
theorem SemValue.PullsBack.ofBool_iff {σ : OpaqueTypeSubst} (hσ : σ.AvoidsBuiltins)
    {tc : TyConstrInterp} {w v : SemValue}
    (h : SemValue.PullsBack σ tc w v) (hw : w.sort = .bool) (b : Bool) :
    w = SemValue.ofBool (tc.substOpaque σ) b ↔ v = SemValue.ofBool tc b := by
  obtain ⟨tcw, sw, valw⟩ := w
  obtain ⟨tcv, sv, valv⟩ := v
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4 hw
  subst h1 h2 hw
  have h3' : sv = LSort.bool := by
    rw [h3]
    cases hb : σ "bool" with
    | none => simp [LSort.bool, LSort.substOpaque, hb]
    | some s => exact absurd (hσ _ _ hb) (by decide)
  subst h3'
  unfold SemValue.ofBool
  constructor
  · intro hb
    obtain ⟨-, -, hv⟩ := SemValue.mk.inj hb
    rw [eq_of_heq (h4.symm.trans hv)]
  · intro hb
    obtain ⟨-, -, hv⟩ := SemValue.mk.inj hb
    rw [eq_of_heq (h4.trans hv)]

/-- The type of an instance of a typed expression that evaluates is ground. -/
theorem LExpr.denoteEval_applyTypeSubst_isGround {M : ModeledFactory T} {σ : ValStore T}
    {S : Subst} {e : LExpr T.mono} {τ : LMonoTy} (hτ : LExpr.HasTypeA [] e τ)
    (hann : ∀ x ty?, (x, ty?) ∈ e.freeVars → ∃ ty, ty? = some ty ∧
      σ.ann x = some (ty.subst S))
    {v : SemValue} (h : (e.applyTypeSubst S).denoteEval M σ = some v) :
    (τ.subst S).IsGround ∧ v.sort = LMonoTy.substTyVars M.tyVarVal (τ.subst S) := by
  obtain ⟨-, τs, hτs, hg, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp h
  have hA := LExpr.annotateFvars_applyTypeSubst_self hann
  have hsub : LExpr.HasTypeA [] (e.applyTypeSubst S) (τ.subst S) := by
    simpa using applyTypeSubst_typeCheck S hτ
  have h1 := LExpr.HasTypeA_to_typeCheck hτs
  rw [hA, LExpr.HasTypeA_to_typeCheck hsub] at h1
  obtain rfl := Option.some.inj h1
  exact ⟨hg, rfl⟩

/-! ### Ground instances of types -/

omit [DecidableEq T.IDMeta] in
/-- **The sorts of two instances of a type correspond** when reading a type variable
    instantiated by `S_t` with `vt'` and substituting gives its reading instantiated by `S_s`
    with `vt`, and `σ` leaves the type alone. -/
theorem LMonoTy.substTyVars_subst_pullBack {σ : OpaqueTypeSubst} {S_t S_s : Subst}
    {vt' vt : TyVarVal}
    (hvt : ∀ x, (match S_t.find? x with
        | some t => LMonoTy.substTyVars vt' t | none => vt' x).substOpaque σ =
      (match S_s.find? x with | some t => LMonoTy.substTyVars vt t | none => vt x))
    {τ : LMonoTy} (hτ : τ.substOpaque σ = τ) :
    (LMonoTy.substTyVars vt' (τ.subst S_t)).substOpaque σ =
      LMonoTy.substTyVars vt (τ.subst S_s) := by
  rw [substTyVars_subst, substTyVars_subst, LMonoTy.substTyVars_substOpaque, hτ]
  exact congrArg (LMonoTy.substTyVars · τ) (funext hvt)

/-! ### Choosing the substitution for corresponding worlds -/

omit [DecidableEq T.IDMeta] in
/-- Substituting a nullary type constructor gives the sort `σ` maps its name to, or the
    constructor itself when `σ` leaves the name unmapped. -/
private theorem LSort.substOpaque_nullary (σ : OpaqueTypeSubst) (n : String) :
    (LSort.tcons n []).substOpaque σ = (σ n).getD (.tcons n []) := rfl

open Classical in
/-- **A substitution reading the first world back into the second.**  Let `S_t` instantiate
    type variables at nullary type constructors named in `opqs`, one name per variable, and
    `S_s` instantiate at most the type variables `S_t` does. For a valuation `vt` of the second
    world, there is a substitution `σ`, mapping only names satisfying `q`, and a map `φ` of
    sorts, read back by `σ`, such that reading a type variable instantiated by `S_t` under the
    valuation `φ ∘ vt` and substituting gives its reading instantiated by `S_s` under `vt`. -/
theorem exists_pullBack_subst {q : String → Bool}
    (hq : ∀ n, q n = true → (LSort.tcons n []).isDataSort = true)
    (hqs : ∀ n suf, q n = true → q (n ++ suf) = true)
    {opqs : List String} (hopq : ∀ n ∈ opqs, q n = true) {S_t S_s : Subst} (vt : TyVarVal)
    (hSt : ∀ x t, S_t.find? x = some t → ∃ n ∈ opqs, t = .tcons n [])
    (hinj : ∀ x y n, S_t.find? x = some (.tcons n []) → S_t.find? y = some (.tcons n []) →
      x = y)
    (hdom : ∀ x, S_t.find? x = none → S_s.find? x = none) :
    ∃ (σ : OpaqueTypeSubst) (_ : σ.AvoidsBuiltins) (φ : LSort → LSort),
      (∀ n s, σ n = some s → q n = true) ∧ (∀ s, (φ s).substOpaque σ = s) ∧
      ∀ x, (match S_t.find? x with
          | some t => LMonoTy.substTyVars (fun y => φ (vt y)) t | none => φ (vt x)).substOpaque σ =
        (match S_s.find? x with | some t => LMonoTy.substTyVars vt t | none => vt x) := by
  let VS : TyIdentifier → LSort := fun x =>
    match S_s.find? x with | some t => LMonoTy.substTyVars vt t | none => vt x
  let suf : String := String.ofList (List.replicate ((opqs.map String.length).sum + 1) '#')
  have hsuf : ∀ n m, m ∈ opqs → n ++ suf ≠ m := by
    intro n m hm he
    have hl := congrArg String.length he
    rw [String.length_append] at hl
    have h1 : suf.length = (opqs.map String.length).sum + 1 := by simp [suf]
    have h2 : ∀ l : List String, m ∈ l → m.length ≤ (l.map String.length).sum := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons b bs ih =>
        rcases List.mem_cons.mp hl with rfl | hl
        · simp
        · have := ih hl; simp only [List.map_cons, List.sum_cons]; omega
    have := h2 opqs hm
    omega
  let σ : OpaqueTypeSubst := fun m =>
    if h : ∃ a, S_t.find? a = some (.tcons m []) then some (VS (Classical.choose h))
    else if h' : ∃ n, q n = true ∧ m = n ++ suf then some (.tcons (Classical.choose h') [])
    else none
  let sh : OpaqueTypeSubst := fun n => if q n then some (.tcons (n ++ suf) []) else none
  have hσq : ∀ n s, σ n = some s → q n = true := by
    intro n s h
    simp only [σ] at h
    split at h
    · rename_i hx
      obtain ⟨a, ha⟩ := hx
      obtain ⟨m, hm, he⟩ := hSt a _ ha
      cases he; exact hopq _ hm
    · split at h
      · rename_i hx
        obtain ⟨m, hm, rfl⟩ := hx
        exact hqs m suf hm
      · cases h
  have hσ : σ.AvoidsBuiltins := fun n s h => hq n (hσq n s h)
  -- `σ` reads a shifted name back
  have hback : ∀ n, q n = true → σ (n ++ suf) = some (.tcons n []) := by
    intro n hn
    have hno : ¬ ∃ a, S_t.find? a = some (.tcons (n ++ suf) []) := by
      rintro ⟨a, ha⟩
      obtain ⟨m, hm, he⟩ := hSt a _ ha
      injection he with he'
      exact hsuf n m hm he'
    have hex : ∃ n', q n' = true ∧ n ++ suf = n' ++ suf := ⟨n, hn, rfl⟩
    have hsuf_eq := (Classical.choose_spec hex).2
    simp only [σ, hno, hex, ↓reduceDIte]
    rw [(String.append_left_inj suf).mp hsuf_eq.symm]
  -- `σ` maps no other name outside the opaque names
  have hnone : ∀ m, q m = false → σ m = none := by
    intro m hm
    cases h : σ m with
    | none => rfl
    | some s => rw [hσq m s h] at hm; cases hm
  have key : ∀ s : LSort, (s.substOpaque sh).substOpaque σ = s := by
    intro s
    induction s using LSort.ind with
    | htcons name args ih =>
      cases args with
      | nil =>
        rw [LSort.substOpaque_nullary sh]
        cases hq' : q name with
        | true =>
          simp only [sh, hq', ↓reduceIte, Option.getD_some]
          rw [LSort.substOpaque_nullary, hback name hq']
          rfl
        | false =>
          simp only [sh, hq', Bool.false_eq_true, ↓reduceIte, Option.getD_none]
          rw [LSort.substOpaque_nullary, hnone name hq']
          rfl
      | cons a as =>
        show LSort.substOpaque σ (LSort.tcons name
          (a.substOpaque sh :: LSort.substOpaque.map sh as)) = _
        show LSort.tcons name (LSort.substOpaque.map σ
          (a.substOpaque sh :: LSort.substOpaque.map sh as)) = _
        rw [LSort.substOpaque_map_eq, LSort.substOpaque_map_eq, ← List.map_cons, List.map_map]
        congr 1
        exact (List.map_congr_left fun b hb => ih b hb).trans (List.map_id _)
    | hbitvec n => rfl
  refine ⟨σ, hσ, fun s => s.substOpaque sh, hσq, key, fun x => ?_⟩
  cases hx : S_t.find? x with
  | some t =>
    obtain ⟨n, hn, rfl⟩ := hSt x t hx
    simp only [LMonoTy.substTyVars, LMonoTy.substTyVars.map]
    have hex : ∃ a, S_t.find? a = some (.tcons n []) := ⟨x, hx⟩
    rw [LSort.substOpaque_nullary]
    simp only [σ, hex, ↓reduceDIte, Option.getD_some]
    rw [hinj _ _ _ (Classical.choose_spec hex) hx]
  | none =>
    simp only [hdom x hx]
    exact key (vt x)

/-! ### Values and stores of the first world for those of the second -/

section Lift
open Classical

variable {σ : OpaqueTypeSubst} (hσ : σ.AvoidsBuiltins) (tc : TyConstrInterp) {φ : LSort → LSort}
  (hφ : ∀ s, (φ s).substOpaque σ = s)

/-- A value of the model read through `σ` corresponding to a value `v` of the model `tc`: at
    the sort `s` when `σ` reads `s` as the sort of `v`, otherwise at `φ` of the sort of `v`. -/
noncomputable def SemValue.liftTo (s : Option LSort) (v : SemValue) : SemValue :=
  if h : v.tc = tc ∧ ∃ s', s = some s' ∧ s'.substOpaque σ = v.sort then
    ⟨tc.substOpaque σ, Classical.choose h.2,
      cast (by rw [SortDenote_substOpaque hσ, (Classical.choose_spec h.2).2, h.1]) v.val⟩
  else if h' : v.tc = tc then
    ⟨tc.substOpaque σ, φ v.sort, cast (by rw [SortDenote_substOpaque hσ, hφ, h']) v.val⟩
  else v

/-- The lifted value corresponds to the value. -/
theorem SemValue.liftTo_pullsBack (s : Option LSort) {v : SemValue} (hv : v.tc = tc) :
    SemValue.PullsBack σ tc (SemValue.liftTo hσ tc hφ s v) v := by
  unfold SemValue.liftTo
  split
  · rename_i h
    exact ⟨rfl, hv, (Classical.choose_spec h.2).2.symm, cast_heq _ _⟩
  · exact ⟨rfl, hv, (hφ _).symm, cast_heq _ _⟩

/-- The lifted value is at the sort `s` when `σ` reads `s` as the sort of the value. -/
theorem SemValue.liftTo_sort {s : LSort} {v : SemValue} (hv : v.tc = tc)
    (hs : s.substOpaque σ = v.sort) : (SemValue.liftTo hσ tc hφ (some s) v).sort = s := by
  unfold SemValue.liftTo
  have h : v.tc = tc ∧ ∃ s', some s = some s' ∧ s'.substOpaque σ = v.sort := ⟨hv, s, rfl, hs⟩
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (Option.some.inj (Classical.choose_spec h.2).1).symm

end Lift

/-- Values corresponding to one value at one sort are equal. -/
theorem SemValue.PullsBack.eq_of_sort {σ : OpaqueTypeSubst} {tc : TyConstrInterp}
    {w₁ w₂ v : SemValue}
    (h₁ : SemValue.PullsBack σ tc w₁ v) (h₂ : SemValue.PullsBack σ tc w₂ v)
    (hs : w₁.sort = w₂.sort) : w₁ = w₂ := by
  obtain ⟨tc₁, s₁, v₁⟩ := w₁
  obtain ⟨tc₂, s₂, v₂⟩ := w₂
  obtain ⟨e1, -, -, h1⟩ := h₁
  obtain ⟨e2, -, -, h2⟩ := h₂
  simp only at e1 e2 hs h1 h2
  subst e1 e2 hs
  rw [eq_of_heq (h1.trans h2.symm)]

/-- A value of the second world corresponds to one value of the first at most. -/
theorem SemValue.PullsBack.eq_right {σ : OpaqueTypeSubst} {tc : TyConstrInterp}
    {w v₁ v₂ : SemValue}
    (h₁ : SemValue.PullsBack σ tc w v₁) (h₂ : SemValue.PullsBack σ tc w v₂) : v₁ = v₂ := by
  obtain ⟨tc₁, s₁, x₁⟩ := v₁
  obtain ⟨tc₂, s₂, x₂⟩ := v₂
  obtain ⟨-, e1, f1, h1⟩ := h₁
  obtain ⟨-, e2, f2, h2⟩ := h₂
  simp only at e1 e2 f1 f2 h1 h2
  subst e1 e2 f1 f2
  rw [eq_of_heq (h1.symm.trans h2)]

end Lambda

end -- public section
