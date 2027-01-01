/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.Denote.CallOfLFuncDenote
import all Strata.DL.Lambda.LExprEval
import all Strata.DL.Lambda.Denote.LExprDenoteConstrs
import Strata.DL.Lambda.Denote.LExprDenoteConsts
import all Strata.DL.Lambda.TypeFactoryWF
import Strata.Util.RealProps

/-!
## Syntactic Equality Soundness

Proves that the syntactic `eql` function is sound: if `eql` returns `some true`
the denotations are equal, and if it returns `some false` they differ, in any bound-variable
context.

- `eql_true_implies_denote_eqOpen` — `eql = some true` implies equal denotations in a context `Δ`
- `eql_false_implies_denote_neOpen` — `eql = some false` implies distinct denotations in a
  context `Δ`
- `eql_true_implies_denote_eq`, `eql_false_implies_denote_ne` — the same in the empty context
-/

namespace Lambda

variable {T : LExprParams}
variable (tcInterp : TyConstrInterp)
variable (opInterp : OpInterp tcInterp)
variable (fvarVal : FreeVarVal T tcInterp)
variable (vt : TyVarVal)

section
variable [DecidableEq T.IDMeta] [Inhabited T.mono.base.IDMeta]

/-! ## `eqModuloMeta` soundness -/

theorem eqModuloMeta_true_implies_denote_eq
    {Δ : List LMonoTy}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h₁ : LExpr.HasTypeA Δ e₁ τ)
    (h₂ : LExpr.HasTypeA Δ e₂ τ)
    (heql : LExpr.eqModuloMeta e₁ e₂ = true)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₂ τ h₂ := by
    unfold LExpr.eqModuloMeta at heql
    have heq: (e₁.eraseMetadata = e₂.eraseMetadata) := by
      unfold BEq.beq instBEqLExprOfIdentifier at heql
      simp only at heql
      rw[LExpr.beq_eq] at heql
      exact heql
    rw[denote_replaceMetadata _ _ _ _ bvarVal (fun _ => ()) h₁]
    rw[denote_replaceMetadata _ _ _ _ bvarVal (fun _ => ()) h₂]
    unfold LExpr.eraseMetadata at heq
    generalize replaceMetadata_HasTypeA (fun _ => ()) h₁ = ht₁
    generalize e₁.replaceMetadata (fun _ => ()) = e₁' at *
    subst heq
    rfl

/-! ## `denoteConst` injectivity -/

/-- For constants of the same type that are `LConst.eqDecidable` (well typed, of a sort
without `Map`, holding no datatype value), `denoteConst` is injective: distinct constants of the same
type have distinct denotations. -/
theorem denoteConst_injective
    (c1 c2 : LConst)
    (h1 : c1.eqDecidable = true) (h2 : c2.eqDecidable = true)
    (hty : c1.ty = c2.ty)
    (heq : (hty ▸ denoteConst tcInterp opInterp vt c1 : TyDenote tcInterp vt c2.ty) =
            denoteConst tcInterp opInterp vt c2)
    : c1 = c2 := by
  simp only [LConst.eqDecidable, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
  have key : ∀ (t : LMonoTy) (ht : c1.ty = t),
      constVal tcInterp opInterp (t.substTyVars vt) c1 = some (ht ▸ denoteConst tcInterp opInterp vt c1) := by
    intro t ht; subst ht; exact constVal_denoteConst (tcInterp := tcInterp) (opInterp := opInterp) vt h1.1.1
  have hv1 := key c2.ty hty
  rw [heq] at hv1
  have hs : (c2.ty.substTyVars vt).hasMap = false := by
    rw [LConst.ty_of_wt h2.1.1, LSort.toMonoTy_substTyVars]; exact h2.1.2
  exact constVal_injective c1 c2 (LConst.hasMapLit_eq_false_of_constVal c1 hs h1.2 hv1) h1.2 hv1
    (constVal_denoteConst (tcInterp := tcInterp) (opInterp := opInterp) vt h2.1.1)

/-! ## `eqlCombine` helpers -/

/-- If foldl of eqlCombine returns `some true`, the initial accumulator was `some true`. -/
theorem foldl_eqlCombine_init_true
    {l : List α}
    {f : α → Option Bool}
    {init : Option Bool}
    (h : List.foldl (fun acc x => LExpr.eqlCombine acc (f x)) init l = some true)
    : init = some true := by
  induction l generalizing init with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    have := ih h
    unfold LExpr.eqlCombine at this
    split at this <;> simp_all

/-- If foldl of eqlCombine starting from `none` returns `some false`,
then some element of the list maps to `some false`. -/
theorem foldl_eqlCombine_none_to_false
    {l : List α}
    {f : α → Option Bool}
    (h : List.foldl (fun acc x => LExpr.eqlCombine acc (f x)) none l = some false)
    : ∃ (i : Nat) (a : α), l[i]? = some a ∧ f a = some false := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    match hfx : f x with
    | some false =>
      exact ⟨0, x, List.getElem?_cons_zero .. , hfx⟩
    | some true =>
      have hsimp : LExpr.eqlCombine none (some true) = none := by unfold LExpr.eqlCombine; rfl
      rw [hfx, hsimp] at h
      have ⟨i', a, ha, hfa⟩ := ih h
      exact ⟨i' + 1, a, by simp [ha], hfa⟩
    | none =>
      have hsimp : LExpr.eqlCombine none none = none := by unfold LExpr.eqlCombine; rfl
      rw [hfx, hsimp] at h
      have ⟨i', a, ha, hfa⟩ := ih h
      exact ⟨i' + 1, a, by simp [ha], hfa⟩

/-- If `g` preserves `.val`, then foldl over `(l.map g).zip l2` equals
foldl over `l.zip l2` for any function that only accesses `.val`. -/
theorem foldl_zip_map_subtype_eq
    {α β γ : Type _} {P Q : α → Prop}
    (l : List { x : α // P x }) (l2 : List β)
    (g : { x : α // P x } → { x : α // Q x })
    (f : γ → α → β → γ)
    (init : γ)
    (hg : ∀ x, (g x).val = x.val)
    : List.foldl (fun acc x => f acc x.1.val x.2) init ((l.map g).zip l2) =
      List.foldl (fun acc x => f acc x.1.val x.2) init (l.zip l2) := by
  induction l generalizing l2 init with
  | nil => rfl
  | cons a rest ih =>
    cases l2 with
    | nil => rfl
    | cons b rest2 =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      rw [hg a]
      exact ih rest2 _

/-- If foldl eqlCombine over `attach.zip` returns `some true`, then each
individual pair has `eql = some true`. -/
theorem eqlCombine_attach_zip_all_true
    {F : @Factory T}
    {args1 args2 : List (LExprM T)}
    (h : List.foldl (fun acc x =>
      LExpr.eqlCombine acc (LExpr.eql F x.1.val x.snd)) (some true) (args1.attach.zip args2) = some true)
    (i : Nat) (a1 a2 : LExprM T)
    (ha1 : args1[i]? = some a1) (ha2 : args2[i]? = some a2)
    : LExpr.eql F a1 a2 = some true := by
  induction args1 generalizing args2 i with
  | nil => simp at ha1
  | cons x1 rest1 ih_ind =>
    cases args2 with
    | nil => simp at ha2
    | cons x2 rest2 =>
      simp only [List.attach_cons, List.zip_cons_cons, List.foldl_cons] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero] at ha1 ha2
        cases ha1; cases ha2
        have hinit := foldl_eqlCombine_init_true h
        unfold LExpr.eqlCombine at hinit
        split at hinit <;> try contradiction
        assumption
      | succ n =>
        simp only [List.getElem?_cons_succ] at ha1 ha2
        have hinit := foldl_eqlCombine_init_true h
        rw [hinit] at h
        have heq := foldl_zip_map_subtype_eq rest1.attach rest2
            (fun x => ⟨x.val, List.mem_cons_of_mem x1 x.property⟩)
            (fun acc a b => LExpr.eqlCombine acc (LExpr.eql F a b))
            (some true) (fun _ => rfl)
        simp only [heq] at h
        exact ih_ind h n ha1 ha2


/-- If the eql foldl returns `some true` and each element of args1 satisfies
the IH (eql true → denote eq) in the context `Δ` under the bound-variable valuation `bvarVal`,
then pointwise denotations there are equal. -/
private theorem eql_foldl_implies_denote_eq_pointwiseOpen
    {F : @Factory T} {Δ : List LMonoTy} (bvarVal : BVarVal tcInterp vt Δ)
    {args1 args2 : List (LExprM T)}
    (argTys : List LMonoTy)
    (ih : ∀ a1 ∈ args1, ∀ a2
      {τ : LMonoTy} (ht1 : LExpr.HasTypeA Δ a1 τ) (ht2 : LExpr.HasTypeA Δ a2 τ),
      OpsConsistent F a1 → OpsConsistent F a2 →
      LExpr.eql F a1 a2 = some true →
        LExpr.denote tcInterp opInterp fvarVal vt bvarVal a1 τ ht1 =
        LExpr.denote tcInterp opInterp fvarVal vt bvarVal a2 τ ht2)
    (hoc₁ : ∀ a ∈ args1, OpsConsistent F a)
    (hoc₂ : ∀ a ∈ args2, OpsConsistent F a)
    (heql_fold : List.foldl (fun acc x =>
      LExpr.eqlCombine acc (LExpr.eql F x.1.val x.snd)) (some true) (args1.attach.zip args2) =
        some true)
    : ∀ (i : Nat) (a1 a2 : LExprM T) (τ : LMonoTy),
      args1[i]? = some a1 → args2[i]? = some a2 → argTys[i]? = some τ →
      ∀ (ht1 : LExpr.HasTypeA Δ a1 τ) (ht2 : LExpr.HasTypeA Δ a2 τ),
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal a1 τ ht1 =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal a2 τ ht2 := by
  intro i a1 a2 τ ha1 ha2 hτ ht1 ht2
  have hmem1 : a1 ∈ args1 := List.mem_iff_getElem?.mpr ⟨i, ha1⟩
  have hmem2 : a2 ∈ args2 := List.mem_iff_getElem?.mpr ⟨i, ha2⟩
  have heql_i := eqlCombine_attach_zip_all_true heql_fold i a1 a2 ha1 ha2
  exact ih a1 hmem1 a2 ht1 ht2 (hoc₁ a1 hmem1) (hoc₂ a2 hmem2) heql_i

/-- If the eql foldl returns `some true` and each element of args1 satisfies
the IH (eql true → denote eq), then pointwise denotations are equal. -/
theorem eql_foldl_implies_denote_eq_pointwise
    {F : @Factory T}
    {args1 args2 : List (LExprM T)}
    (argTys : List LMonoTy)
    (ih : ∀ a1 ∈ args1, ∀ a2 (fvarVal' : FreeVarVal T tcInterp)
      {τ : LMonoTy} (ht1 : LExpr.HasTypeA [] a1 τ) (ht2 : LExpr.HasTypeA [] a2 τ),
      OpsConsistent F a1 → OpsConsistent F a2 →
      LExpr.eql F a1 a2 = some true →
        LExpr.denote tcInterp opInterp fvarVal' vt .nil a1 τ ht1 =
        LExpr.denote tcInterp opInterp fvarVal' vt .nil a2 τ ht2)
    (hoc₁ : ∀ a ∈ args1, OpsConsistent F a)
    (hoc₂ : ∀ a ∈ args2, OpsConsistent F a)
    (heql_fold : List.foldl (fun acc x =>
      LExpr.eqlCombine acc (LExpr.eql F x.1.val x.snd)) (some true) (args1.attach.zip args2) = some true)
    : ∀ (i : Nat) (a1 a2 : LExprM T) (τ : LMonoTy),
      args1[i]? = some a1 → args2[i]? = some a2 → argTys[i]? = some τ →
      ∀ (ht1 : LExpr.HasTypeA [] a1 τ) (ht2 : LExpr.HasTypeA [] a2 τ),
      LExpr.denote tcInterp opInterp fvarVal vt .nil a1 τ ht1 =
      LExpr.denote tcInterp opInterp fvarVal vt .nil a2 τ ht2 := by
  exact eql_foldl_implies_denote_eq_pointwiseOpen tcInterp opInterp fvarVal vt .nil argTys
    (fun a1 h a2 _ ht1 ht2 => ih a1 h a2 fvarVal ht1 ht2) hoc₁ hoc₂ heql_fold

omit [DecidableEq T.IDMeta] [Inhabited T.mono.base.IDMeta] in
/-- Replacing, in an expression typed in the context `Γ`, the bound variable of index `k`, of
type `aty` in `Γ`, by a free variable annotated with `aty` keeps the type the expression checks
at in `Γ`. -/
private theorem substK_fvar_typeCheck {Γ : List LMonoTy} {x : Identifier T.IDMeta}
    {aty : LMonoTy} (e : LExprM T) : ∀ {k : Nat}, Γ[k]? = some aty →
    LExpr.typeCheck Γ (LExpr.substK k (fun m => .read m x (some aty)) e) =
      LExpr.typeCheck Γ e := by
  induction e generalizing Γ with
  | bvar m i =>
    intro k hk
    simp only [LExpr.substK_bvar]
    split <;> simp_all
  | abs m name ty body ih =>
    intro k hk
    cases ty <;> simp [LExpr.typeCheck,
      ih (Γ := _ :: _) (k := k + 1) (by simpa using hk)]
  | quant m qk name ty tr body ihtr ihb =>
    intro k hk
    cases ty <;> simp [LExpr.typeCheck,
      ihtr (Γ := _ :: _) (k := k + 1) (by simpa using hk),
      ihb (Γ := _ :: _) (k := k + 1) (by simpa using hk)]
  | _ => intro k hk; simp_all [LExpr.typeCheck]

omit [DecidableEq T.IDMeta] [Inhabited T.mono.base.IDMeta] in
/-- Replacing, in an expression typed in the context `Γ`, the bound variable of index `k`, of
type `aty` in `Γ`, by a free variable `x` annotated with `aty` keeps the denotation under a
bound-variable valuation `bv` that gives that bound variable the value `fvarVal` gives `x`. -/
private theorem substK_fvar_denote {x : Identifier T.IDMeta} {aty : LMonoTy}
    (e : LExprM T) :
    ∀ {Γ : List LMonoTy} (bv : BVarVal tcInterp vt Γ) {k : Nat} (hk : Γ[k]? = some aty),
      bv.get k hk = fvarVal x (aty.substTyVars vt) → ∀ {τ : LMonoTy}
      (h : LExpr.HasTypeA Γ e τ)
      (h' : LExpr.HasTypeA Γ (LExpr.substK k (fun m => .read m x (some aty)) e) τ),
      LExpr.denote tcInterp opInterp fvarVal vt bv
          (LExpr.substK k (fun m => .read m x (some aty)) e) τ h' =
        LExpr.denote tcInterp opInterp fvarVal vt bv e τ h := by
  induction e with
  | const m c => intro Γ bv k hk hx τ h h'; simp only [LExpr.substK_const]
  | op m o ty => intro Γ bv k hk hx τ h h'; simp only [LExpr.substK_op]
  | read m y ty =>
    intro Γ bv k hk hx τ h h'; simp only [LExpr.substK_read, LocShape.mapChildren_identifier]
  | bvar m i =>
    intro Γ bv k hk hx τ h h'
    simp only [LExpr.substK_bvar] at h' ⊢
    split
    · rename_i hik
      obtain rfl : i = k := by simpa using hik
      obtain rfl : τ = aty := Option.some.inj ((HasTypeA.bvar_inv h).symm.trans hk)
      simp only [BEq.rfl, ↓reduceIte] at h' ⊢
      rw [denote_bvar tcInterp opInterp fvarVal vt bv h,
        denote_fvar tcInterp opInterp fvarVal vt bv h']
      exact hx.symm
    · simp only [*, Bool.false_eq_true, ↓reduceIte] at h' ⊢
  | abs m name ty b ih =>
    intro Γ bv k hk hx τ h h'
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
    | some aty' =>
      simp only [LExpr.substK_abs] at h' ⊢
      obtain ⟨rty, rfl, hb⟩ := HasTypeA.abs_inv h
      obtain ⟨rty', hr, hb'⟩ := HasTypeA.abs_inv h'
      cases hr
      rw [denote_abs bv hb' h', denote_abs bv hb h]
      funext v
      exact ih (.cons v bv) (k := k + 1) (by simpa using hk) hx hb hb'
  | quant m qk name qty tr b ihtr ihb =>
    intro Γ bv k hk hx τ h h'
    cases qty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
    | some qty' =>
      simp only [LExpr.substK_quant] at h' ⊢
      obtain ⟨_, rfl, _, hb⟩ := HasTypeA.quant_inv h
      obtain ⟨_, _, _, hb'⟩ := HasTypeA.quant_inv h'
      exact denote_quant_congr hb' hb h' h fun v =>
        ihb (.cons v bv) (k := k + 1) (by simpa using hk) hx hb hb'
  | app m f a ihf iha =>
    intro Γ bv k hk hx τ h h'
    simp only [LExpr.substK_app] at h' ⊢
    obtain ⟨aty₁, hf, ha⟩ := HasTypeA.app_inv h
    obtain ⟨aty₂, hf', ha'⟩ := HasTypeA.app_inv h'
    obtain rfl : aty₂ = aty₁ := by
      have h1 := LExpr.HasTypeA_to_typeCheck hf'
      rw [substK_fvar_typeCheck _ hk, LExpr.HasTypeA_to_typeCheck hf] at h1
      cases h1; rfl
    rw [denote_app bv hf' ha' h', denote_app bv hf ha h, ihf bv hk hx hf hf', iha bv hk hx ha ha']
  | ite m c t f ihc iht ihf =>
    intro Γ bv k hk hx τ h h'
    simp only [LExpr.substK_ite] at h' ⊢
    obtain ⟨hc, ht, hf⟩ := HasTypeA.ite_inv h
    obtain ⟨hc', ht', hf'⟩ := HasTypeA.ite_inv h'
    rw [denote_ite bv hc' ht' hf' h', denote_ite bv hc ht hf h, ihc bv hk hx hc hc',
      iht bv hk hx ht ht', ihf bv hk hx hf hf']
  | eq m a b iha ihb =>
    intro Γ bv k hk hx τ h h'
    simp only [LExpr.substK_eq] at h' ⊢
    obtain ⟨ty, rfl, ha, hb⟩ := HasTypeA.eq_inv h
    obtain ⟨ty', _, ha', hb'⟩ := HasTypeA.eq_inv h'
    obtain rfl : ty' = ty := by
      have h1 := LExpr.HasTypeA_to_typeCheck ha'
      rw [substK_fvar_typeCheck _ hk, LExpr.HasTypeA_to_typeCheck ha] at h1
      cases h1; rfl
    by_cases heq : LExpr.denote tcInterp opInterp fvarVal vt bv a ty' ha =
        LExpr.denote tcInterp opInterp fvarVal vt bv b ty' hb
    · rw [denote_eq_true bv ha' hb' h'
          (by rw [iha bv hk hx ha ha', ihb bv hk hx hb hb']; exact heq),
        denote_eq_true bv ha hb h heq]
    · rw [denote_eq_false bv ha' hb' h'
          (by rw [iha bv hk hx ha ha', ihb bv hk hx hb hb']; exact heq),
        denote_eq_false bv ha hb h heq]

omit [DecidableEq T.IDMeta] [Inhabited T.mono.base.IDMeta] in
/-- Opening the outermost bound variable of a body typed in the context `aty :: Δ` with a free
variable `x` annotated with `aty` keeps the type in that context. -/
private theorem varOpen_HasTypeAOpen {Δ : List LMonoTy} {body : LExprM T}
    {x : Identifier T.IDMeta} {aty τ : LMonoTy} (h : LExpr.HasTypeA (aty :: Δ) body τ) :
    LExpr.HasTypeA (aty :: Δ) (LExpr.varOpen 0 (x, some aty) body) τ :=
  LExpr.typeCheck_to_HasTypeA
    ((substK_fvar_typeCheck (Γ := aty :: Δ) body rfl).trans (LExpr.HasTypeA_to_typeCheck h))

omit [DecidableEq T.IDMeta] [Inhabited T.mono.base.IDMeta] in
/-- Opening the outermost bound variable of a body typed in the context `aty :: Δ` with a free
variable `x` keeps the denotation under a bound-variable valuation whose first value is the one
`fvarVal` gives `x`. -/
private theorem varOpen_denoteOpen {Δ : List LMonoTy} (bv : BVarVal tcInterp vt Δ)
    {body : LExprM T} {x : Identifier T.IDMeta} {aty τ : LMonoTy}
    (h : LExpr.HasTypeA (aty :: Δ) body τ)
    (h' : LExpr.HasTypeA (aty :: Δ) (LExpr.varOpen 0 (x, some aty) body) τ) :
    LExpr.denote tcInterp opInterp fvarVal vt (.cons (fvarVal x (aty.substTyVars vt)) bv)
        (LExpr.varOpen 0 (x, some aty) body) τ h' =
      LExpr.denote tcInterp opInterp fvarVal vt (.cons (fvarVal x (aty.substTyVars vt)) bv)
        body τ h :=
  substK_fvar_denote tcInterp opInterp fvarVal vt body _ (k := 0) rfl rfl h h'

/-! ## Main `eql` soundness theorems -/

/-- If `eql` returns `some true`, then the denotations in the context `Δ` under the
bound-variable valuation `bvarVal` are equal. -/
theorem eql_true_implies_denote_eqOpen
    {Δ : List LMonoTy} (bvarVal : BVarVal tcInterp vt Δ)
    {F : @Factory T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (h₁ : LExpr.HasTypeA Δ e₁ τ)
    (h₂ : LExpr.HasTypeA Δ e₂ τ)
    (hoc₁ : OpsConsistent F e₁)
    (hoc₂ : OpsConsistent F e₂)
    (hfwf : FactoryWF F)
    (hcwf : FactoryG.ConstrWellFormed F tf)
    (heql : LExpr.eql F e₁ e₂ = some true)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₂ τ h₂ := by
    fun_induction LExpr.eql F e₁ e₂ generalizing τ fvarVal Δ bvarVal with
    | case1 e1 e2 hmod =>
      exact eqModuloMeta_true_implies_denote_eq tcInterp opInterp fvarVal vt bvarVal h₁ h₂ hmod
    | case2 m1 c1 m2 c2 hnotmod =>
      have hceq : c1 = c2 := by
        simp only [LConst.eql] at heql
        split at heql
        · rename_i h; simpa using h
        · split at heql <;> simp at heql
      subst c2
      obtain rfl := HasTypeA.const_inv h₁
      rw [denote_const, denote_const]
      try rfl
    | case3 => contradiction
    | case4 m1 pn1 ty1 body1 m2 pn2 ty2 body2 htyeq hclosed hnotmod ih =>
      have hty : ty1 = ty2 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at htyeq; exact htyeq
      subst hty
      cases ty1 with
      | none => exact absurd (LExpr.HasTypeA_to_typeCheck h₁) (by simp)
      | some aty =>
        have ⟨rty1, hτ1, hbody1⟩ := HasTypeA.abs_inv h₁
        have ⟨rty2, hτ2, hbody2⟩ := HasTypeA.abs_inv h₂
        have hrty : rty1 = rty2 := by
          have ha: LMonoTy.arrow aty rty1 = LMonoTy.arrow aty rty2 := by
            rw [← hτ1, ← hτ2]
          cases ha; rfl
        subst hrty
        subst hτ1
        rw [denote_abs bvarVal hbody1 h₁, denote_abs bvarVal hbody2 h₂]
        funext x
        let fvarVal' : FreeVarVal T tcInterp := fun name sort =>
          if h : name = ⟨"x", default⟩ ∧ sort = LMonoTy.substTyVars vt aty
          then h.2 ▸ x
          else fvarVal name sort
        have hclosed1 : body1.closed = true := by grind
        have hclosed2 : body2.closed = true := by grind
        have hext1 := @denote_closed_fvarVal_irrel _ tcInterp opInterp vt _ _ _ fvarVal fvarVal'
          (.cons x bvarVal) hclosed1 hbody1 hbody1
        have hext2 := @denote_closed_fvarVal_irrel _ tcInterp opInterp vt _ _ _ fvarVal fvarVal'
          (.cons x bvarVal) hclosed2 hbody2 hbody2
        rw [hext1, hext2]
        have hfv'x : fvarVal' ⟨"x", default⟩ (LMonoTy.substTyVars vt aty) = x := by
          simp [fvarVal']
        have hvo1 := varOpen_denoteOpen (x := ⟨"x", default⟩) tcInterp opInterp fvarVal' vt
          bvarVal hbody1 (varOpen_HasTypeAOpen hbody1)
        have hvo2 := varOpen_denoteOpen (x := ⟨"x", default⟩) tcInterp opInterp fvarVal' vt
          bvarVal hbody2 (varOpen_HasTypeAOpen hbody2)
        rw [hfv'x] at hvo1 hvo2
        rw [← hvo1, ← hvo2]
        exact ih fvarVal' (.cons x bvarVal) (varOpen_HasTypeAOpen hbody1)
          (varOpen_HasTypeAOpen hbody2)
          (OpsConsistent_varOpen (show OpsConsistent F body1 from hoc₁))
          (OpsConsistent_varOpen (show OpsConsistent F body2 from hoc₂)) heql
    | case5 => contradiction
    | case6 => contradiction
    | case7 => contradiction
    | case8 e1 e2 hnotmod callee1 args1 f1 callee2 args2 f2 hcall1 hcall2 hnotconstr =>
      have heql' : none = some true := by
        rw [hcall1, hcall2] at heql; simp [hnotconstr] at heql
      contradiction
    | case9 e1 e2 hnotmod callee1 args1 f1 callee2 args2 f2 hcall1 hcall2 hisconstr hdiffname =>
      have heql' : some false = some true := by
        rw [hcall1, hcall2] at heql; simp [hisconstr, hdiffname] at heql
      contradiction
    | case10 e1 e2 hnotmod callee1 args1 f1 callee2 args2 f2 hcall1 hcall2 hisconstr hsamename
        _ _ _ _ ih_args =>
      obtain ⟨argTys1, ty_op1, m1, name1, h_args1, hty_op1, h_callee1, hdenote1⟩ :=
        callOfLFunc_denoteOpen tcInterp opInterp fvarVal vt bvarVal hcall1 h₁
      obtain ⟨argTys2, ty_op2, m2, name2, h_args2, hty_op2, h_callee2, hdenote2⟩ :=
        callOfLFunc_denoteOpen tcInterp opInterp fvarVal vt bvarVal hcall2 h₂
      obtain ⟨_, name1', _, hcallee1', hget1⟩ := FactoryG.callOfLFunc_getElem? hcall1
      obtain ⟨_, name2', _, hcallee2', hget2⟩ := FactoryG.callOfLFunc_getElem? hcall2
      rw [h_callee1] at hcallee1'; cases hcallee1'
      rw [h_callee2] at hcallee2'; cases hcallee2'
      have hname1 := FactoryG.getElem?_name hget1
      have hname2 := FactoryG.getElem?_name hget2
      have hsamename' : f1.name.name = f2.name.name := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsamename; exact hsamename
      have hnames_eq : name1.name = name2.name := by rw [← hname1, ← hname2, hsamename']
      have hf_eq : f1 = f2 := by
        have h := hnames_eq ▸ hget2
        rw [hget1] at h
        exact Option.some.inj h
      subst hf_eq
      rw [hdenote1, hdenote2]
      rw [hnames_eq]
      have hlen1 := h_args1.length_eq.symm.trans (FactoryG.callOfLFunc_arity hcall1)
      have hlen2 := h_args2.length_eq.symm.trans (FactoryG.callOfLFunc_arity hcall2)
      have hlen : argTys1.length = argTys2.length := by omega
      subst hty_op1; subst hty_op2
      split at heql
      · rename_i _ args1' f1' _ args2' f2' heq1' heq2'
        rw [hcall1] at heq1'; cases heq1'
        rw [hcall2] at heq2'; cases heq2'
        simp only [Bool.or_self, Bool.not_eq_eq_eq_not, Bool.not_true, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, Option.ite_none_left_eq_some,
          Bool.not_eq_false] at heql
        obtain ⟨hconstr, heql_fold⟩ := heql
        have hoc_args1 := OpsConsistent_callOfLFunc_args hoc₁ hcall1
        have hoc_args2 := OpsConsistent_callOfLFunc_args hoc₂ hcall2
        have hargTys := constr_callOfLFunc_argTys_eqOpen'
          hcall1 hcall2 h_args1 h_args2
          hoc₁ hoc₂ hfwf hcwf hconstr
          ⟨m1, name1, h_callee1⟩ ⟨m2, name2, h_callee2⟩
        subst hargTys
        congr 1
        have hpw := eql_foldl_implies_denote_eq_pointwiseOpen tcInterp opInterp fvarVal vt
          bvarVal argTys1 (fun a1 h a2 => ih_args a1 h a2 fvarVal bvarVal) hoc_args1 hoc_args2
          heql_fold
        exact denoteArgs_eq_of_denote_eq tcInterp opInterp fvarVal vt bvarVal h_args1 h_args2 hpw
      · contradiction
    | case11 e1 e2 hnotmod hnotconst hnotabs hnotconstabs hnotabsconst hnotbothcall =>
      split at heql
      · have := hnotbothcall _ _ _ _ _ _ ‹_› ‹_›
        contradiction
      · contradiction

/-- If `eql` returns `some true`, then the denotations of terms typed in the empty context are
equal (`eql_true_implies_denote_eqOpen` at the empty context). -/
theorem eql_true_implies_denote_eq
    {F : @Factory T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (h₂ : LExpr.HasTypeA [] e₂ τ)
    (hoc₁ : OpsConsistent F e₁)
    (hoc₂ : OpsConsistent F e₂)
    (hfwf : FactoryWF F)
    (hcwf : FactoryG.ConstrWellFormed F tf)
    (heql : LExpr.eql F e₁ e₂ = some true)
    : LExpr.denote tcInterp opInterp fvarVal vt .nil e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt .nil e₂ τ h₂ :=
  eql_true_implies_denote_eqOpen tcInterp opInterp fvarVal vt .nil h₁ h₂ hoc₁ hoc₂ hfwf hcwf heql

/-- If foldl eqlCombine over `attach.zip` returns `some false`, then some
individual pair has `eql = some false`. -/
theorem eqlCombine_attach_zip_some_false
    {F : @Factory T}
    {args1 args2 : List (LExprM T)}
    (h : List.foldl (fun acc x =>
      LExpr.eqlCombine acc (LExpr.eql F x.1.val x.snd)) (some true) (args1.attach.zip args2) = some false)
    : ∃ (i : Nat) (a1 a2 : LExprM T),
        args1[i]? = some a1 ∧ args2[i]? = some a2 ∧
        a1 ∈ args1 ∧
        LExpr.eql F a1 a2 = some false := by
  induction args1 generalizing args2 with
  | nil => simp at h
  | cons x1 rest1 ih =>
    cases args2 with
    | nil => simp at h
    | cons x2 rest2 =>
      simp only [List.attach_cons, List.zip_cons_cons, List.foldl_cons] at h
      have heqlcomb_true : ∀ v, LExpr.eqlCombine (some true) v = v := by
        intro v; unfold LExpr.eqlCombine; cases v with | none => rfl | some b => cases b <;> rfl
      rw [heqlcomb_true] at h
      match heql : LExpr.eql F x1 x2 with
      | some false =>
        exact ⟨0, x1, x2, List.getElem?_cons_zero .., List.getElem?_cons_zero ..,
               List.mem_cons_self .., heql⟩
      | some true =>
        rw [heql] at h
        have heq := foldl_zip_map_subtype_eq rest1.attach rest2
            (fun x => ⟨x.val, List.mem_cons_of_mem x1 x.property⟩)
            (fun acc a b => LExpr.eqlCombine acc (LExpr.eql F a b))
            (some true) (fun _ => rfl)
        simp only [heq] at h
        have ⟨i', a1, a2, ha1, ha2, hmem, hfeql⟩ := ih h
        exact ⟨i' + 1, a1, a2, by simp [ha1], by simp [ha2],
               List.mem_cons_of_mem _ hmem, hfeql⟩
      | none =>
        rw [heql] at h
        have heq := foldl_zip_map_subtype_eq rest1.attach rest2
            (fun x => ⟨x.val, List.mem_cons_of_mem x1 x.property⟩)
            (fun acc a b => LExpr.eqlCombine acc (LExpr.eql F a b))
            none (fun _ => rfl)
        simp only [heq] at h
        have ⟨j, p, hj, hfeql⟩ := foldl_eqlCombine_none_to_false h
        refine ⟨j + 1, p.1.val, p.2, ?_, ?_, List.mem_cons_of_mem _ p.1.property, hfeql⟩
        · simp only [List.getElem?_cons_succ]; grind
        · simp only [List.getElem?_cons_succ]; grind

/-- If `eql` returns `some false`, then the denotations in the context `Δ` under the
bound-variable valuation `bvarVal` are not equal. -/
theorem eql_false_implies_denote_neOpen
    {Δ : List LMonoTy} (bvarVal : BVarVal tcInterp vt Δ)
    {F : @Factory T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (h₁ : LExpr.HasTypeA Δ e₁ τ)
    (h₂ : LExpr.HasTypeA Δ e₂ τ)
    (hoc₁ : OpsConsistent F e₁)
    (hoc₂ : OpsConsistent F e₂)
    (hfwf : FactoryWF F)
    (hcwf : FactoryG.ConstrWellFormed F tf)
    (htfwf : TypeFactoryWF tf)
    (heql : LExpr.eql F e₁ e₂ = some false)
    (hConstrIC : ConstrInterpConsistent tcInterp opInterp F)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₁ τ h₁ ≠
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₂ τ h₂ := by
  fun_induction LExpr.eql F e₁ e₂ generalizing τ fvarVal Δ bvarVal with
  | case1 e1 e2 hmod =>
    simp at heql
  | case2 m1 c1 m2 c2 hnotmod =>
    have ⟨hneq, hd1, hd2⟩ : c1 ≠ c2 ∧ c1.eqDecidable = true ∧ c2.eqDecidable = true := by
      simp only [LConst.eql] at heql
      split at heql
      · simp at heql
      · split at heql
        · rename_i hne hd
          simp only [Bool.and_eq_true] at hd
          exact ⟨by simpa using hne, hd⟩
        · simp at heql
    have hty1 : τ = c1.ty := by cases h₁; rfl
    have hty2 : τ = c2.ty := by cases h₂; rfl
    have htyeq : c1.ty = c2.ty := by rw [← hty1, ← hty2]
    intro heq
    have hdenote_eq : (htyeq ▸ denoteConst tcInterp opInterp vt c1 : TyDenote tcInterp vt c2.ty) =
        denoteConst tcInterp opInterp vt c2 := by
      subst hty1
      rw [denote_const tcInterp opInterp fvarVal vt bvarVal h₁,
          denote_const tcInterp opInterp fvarVal vt bvarVal h₂] at heq
      grind
    exact hneq (denoteConst_injective tcInterp opInterp vt c1 c2 hd1 hd2 htyeq hdenote_eq)
  | case3 m1 pn1 ty1 body1 m2 pn2 ty2 body2 htyneq hnotmod =>
    have htyneq' : ty1 ≠ ty2 := by simp only [bne_iff_ne, ne_eq] at htyneq; exact htyneq
    exfalso
    apply htyneq'
    cases h₁ with | abs hbody1 => cases h₂ with | abs hbody2 => rfl
  | case4 m1 pn1 ty1 body1 m2 pn2 ty2 body2 htyeq hclosed hnotmod ih =>
    have hty : ty1 = ty2 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at htyeq; exact htyeq
    subst hty
    cases ty1 with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h₁) (by simp)
    | some aty =>
      have ⟨rty1, hτ1, hbody1⟩ := HasTypeA.abs_inv h₁
      have ⟨rty2, hτ2, hbody2⟩ := HasTypeA.abs_inv h₂
      have hrty : rty1 = rty2 := by
        have ha : LMonoTy.arrow aty rty1 = LMonoTy.arrow aty rty2 := by rw [← hτ1, ← hτ2]
        cases ha; rfl
      subst hrty; subst hτ1
      rw [denote_abs bvarVal hbody1 h₁, denote_abs bvarVal hbody2 h₂]
      intro habs_eq
      have hih := ih fvarVal
        (.cons (fvarVal ⟨"x", default⟩ (LMonoTy.substTyVars vt aty)) bvarVal)
        (varOpen_HasTypeAOpen hbody1) (varOpen_HasTypeAOpen hbody2)
        (OpsConsistent_varOpen (show OpsConsistent F body1 from hoc₁))
        (OpsConsistent_varOpen (show OpsConsistent F body2 from hoc₂)) heql
      apply hih
      rw [varOpen_denoteOpen tcInterp opInterp fvarVal vt bvarVal hbody1,
        varOpen_denoteOpen tcInterp opInterp fvarVal vt bvarVal hbody2]
      exact congrFun habs_eq _
  | case5 => contradiction
  | case6 m1 c m2 pn ty body =>
    exfalso
    have hty1 : τ = c.ty := by cases h₁; rfl
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h₂) (by simp)
    | some aty =>
      have ⟨rty, hty2, _⟩ := HasTypeA.abs_inv h₂
      rw [hty1] at hty2
      exact LConst.ty_ne_arrow c _ _ hty2
  | case7 m1 pn ty body m2 c =>
    exfalso
    have hty2 : τ = c.ty := by cases h₂; rfl
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h₁) (by simp)
    | some aty =>
      have ⟨rty, hty1, _⟩ := HasTypeA.abs_inv h₁
      rw [hty2] at hty1
      exact LConst.ty_ne_arrow c _ _ hty1
  | case8 e1 e2 hnotmod callee1 args1 f1 callee2 args2 f2 hcall1 hcall2 hnotconstr =>
    rw [hcall1, hcall2] at heql; simp [hnotconstr] at heql
  | case9 e1 e2 hnotmod callee1 args1 f1 callee2 args2 f2 hcall1 hcall2 hisconstr hdiffname =>
    have hconstr1 : f1.isConstr = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
        Bool.not_eq_false] at hisconstr
      exact hisconstr.1
    have hconstr2 : f2.isConstr = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
        Bool.not_eq_false] at hisconstr
      exact hisconstr.2
    have hdiff : f1.name.name ≠ f2.name.name := by
      simp only [bne_iff_ne, ne_eq] at hdiffname; exact hdiffname
    exact callOfLFunc_constr_disjoint_denoteOpen tcInterp opInterp fvarVal vt bvarVal
      h₁ h₂ hcall1 hcall2 hconstr1 hconstr2 hdiff hoc₁ hoc₂ hfwf hcwf htfwf hConstrIC
  | case10 e1 e2 hnotmod callee1 args1 f1 callee2 args2 f2 hcall1 hcall2 hisconstr hsamename
      _ _ _ _ ih_args =>
    have hconstr1 : f1.isConstr = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
        Bool.not_eq_false] at hisconstr
      exact hisconstr.1
    have hsamename' : f1.name.name = f2.name.name := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsamename; exact hsamename
    obtain ⟨_, name1, _, hcallee1, hget1⟩ := FactoryG.callOfLFunc_getElem? hcall1
    obtain ⟨_, name2, _, hcallee2, hget2⟩ := FactoryG.callOfLFunc_getElem? hcall2
    have hname1 := FactoryG.getElem?_name hget1
    have hname2 := FactoryG.getElem?_name hget2
    have hnames_eq : name1.name = name2.name := by rw [← hname1, ← hname2, hsamename']
    have hf_eq : f1 = f2 := by
      have h := hnames_eq ▸ hget2; rw [hget1] at h; exact Option.some.inj h
    subst hf_eq
    intro heq_denote
    have hinj := callOfLFunc_constr_injective_denoteOpen tcInterp opInterp fvarVal vt bvarVal
      h₁ h₂ hcall1 hcall2 hconstr1 hoc₁ hoc₂ hfwf hcwf hConstrIC heq_denote
    rw [hcall1, hcall2] at heql
    simp only [Bool.or_self, Bool.not_eq_eq_eq_not, Bool.not_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, Option.ite_none_left_eq_some, Bool.not_eq_false] at heql
    obtain ⟨_, heql_fold⟩ := heql
    obtain ⟨i, a1, a2, ha1, ha2, hmem1, heql_i⟩ :=
      eqlCombine_attach_zip_some_false heql_fold
    obtain ⟨argTys1, ty_op1, m_op1, name_op1, h_args1, hty_op1, hcallee_op1, _⟩ :=
      callOfLFunc_denoteOpen tcInterp opInterp fvarVal vt bvarVal hcall1 h₁
    obtain ⟨argTys2, ty_op2, m_op2, name_op2, h_args2, hty_op2, hcallee_op2, _⟩ :=
      callOfLFunc_denoteOpen tcInterp opInterp fvarVal vt bvarVal hcall2 h₂
    obtain ⟨σ, hσ, ha1_ty⟩ := List.Rel₂.getElem?_some h_args1 ha1
    obtain ⟨σ', hσ', ha2_ty⟩ := List.Rel₂.getElem?_some h_args2 ha2
    have hargTys_eq : argTys1 = argTys2 :=
      constr_callOfLFunc_argTys_eqOpen' hcall1 hcall2 h_args1 h_args2 hoc₁ hoc₂ hfwf hcwf
        hconstr1 ⟨m_op1, name_op1, hty_op1 ▸ hcallee_op1⟩
        ⟨m_op2, name_op2, hty_op2 ▸ hcallee_op2⟩
    have hσ_eq : σ = σ' := by rw [hargTys_eq] at hσ; rw [hσ] at hσ'; exact Option.some.inj hσ'
    subst hσ_eq
    have hoc_args1 := OpsConsistent_callOfLFunc_args hoc₁ hcall1
    have hoc_args2 := OpsConsistent_callOfLFunc_args hoc₂ hcall2
    have hmem2 : a2 ∈ args2 := by rw [List.mem_iff_getElem?]; exact ⟨i, ha2⟩
    have hne := ih_args a1 hmem1 a2 fvarVal bvarVal ha1_ty ha2_ty (hoc_args1 a1 hmem1)
      (hoc_args2 a2 hmem2) heql_i
    exact hne (hinj i a1 a2 σ ha1 ha2 ha1_ty ha2_ty)
  | case11 e1 e2 hnotmod hnotconst hnotabs hnotconstabs hnotabsconst hnotbothcall =>
    split at heql
    · have := hnotbothcall _ _ _ _ _ _ ‹_› ‹_›; contradiction
    · contradiction

/-- If `eql` returns `some false`, then the denotations of terms typed in the empty context
differ (`eql_false_implies_denote_neOpen` at the empty context). -/
theorem eql_false_implies_denote_ne
    {F : @Factory T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (h₂ : LExpr.HasTypeA [] e₂ τ)
    (hoc₁ : OpsConsistent F e₁)
    (hoc₂ : OpsConsistent F e₂)
    (hfwf : FactoryWF F)
    (hcwf : FactoryG.ConstrWellFormed F tf)
    (htfwf : TypeFactoryWF tf)
    (heql : LExpr.eql F e₁ e₂ = some false)
    (hConstrIC : ConstrInterpConsistent tcInterp opInterp F)
    : LExpr.denote tcInterp opInterp fvarVal vt .nil e₁ τ h₁ ≠
      LExpr.denote tcInterp opInterp fvarVal vt .nil e₂ τ h₂ :=
  eql_false_implies_denote_neOpen tcInterp opInterp fvarVal vt .nil h₁ h₂ hoc₁ hoc₂ hfwf hcwf htfwf
    heql hConstrIC

end

end Lambda
