/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.AbstractCalls
public import Strata.DL.Lambda.Denote.LExprDenote
import all Strata.Languages.Core.Axiom
import all Strata.Languages.Core.AbstractCalls
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListUtilsProps

/-! # Properties of `Lemma.forallAbstractingCalls`

A Boolean formula quantified over binders (`Lemma.forallOver`) is Boolean, when the formula has
no loose bound variable and each binder's free occurrences carry the binder's type
(`hasTypeA_forallOver`), and when it holds it gives the formula under every valuation of its free
variables (`denote_of_forallOver`). A lemma whose calls to the functions of a block are
abstracted (`Lemma.forallAbstractingCalls`) is Boolean when the calls are annotated as type
checking leaves them (`hasTypeA_forallAbstractingCalls`), and when it holds it gives the lemma's
formula for every interpretation of those functions (`denote_of_forallAbstractingCalls`).

## Key definitions

* `Lemma.AbstractCalls.AnnotAs` — every free occurrence of a variable carries a given type
* `Lemma.AbstractCalls.CallsAnnotated` — every call of a function of a block is annotated as
  type checking leaves it
-/

public section

namespace Core

open Lambda

/-- **Every free occurrence of `x` in `e` carries the type `τ`.** -/
def Lemma.AbstractCalls.AnnotAs (x : CoreIdent) (τ : LMonoTy) : Expression.Expr → Prop
  | .fvar _ y ty => y = x → ty = some τ
  | .abs _ _ _ e => AnnotAs x τ e
  | .quant _ _ _ _ tr e => AnnotAs x τ tr ∧ AnnotAs x τ e
  | .app _ a b | .eq _ a b => AnnotAs x τ a ∧ AnnotAs x τ b
  | .ite _ c t e => AnnotAs x τ c ∧ AnnotAs x τ t ∧ AnnotAs x τ e
  | _ => True

open Lemma.AbstractCalls

/-- Closing `x` by name is closing it at its type, when its occurrences carry that type. -/
private theorem closeVarByName_eq {x : CoreIdent} {τ : LMonoTy} :
    ∀ (k : Nat) (e : Expression.Expr), AnnotAs x τ e →
      closeVarByName k x e = LExpr.varClose k (x, some τ) e := by
  intro k e
  induction e generalizing k with
  | fvar m y ty =>
    intro h
    simp only [AnnotAs] at h
    by_cases hy : y = x
    · subst hy; simp [closeVarByName, LExpr.varClose, h rfl]
    · simp [closeVarByName, LExpr.varClose, hy, Ne.symm hy]
  | _ => simp_all [AnnotAs, closeVarByName, LExpr.varClose]

/-- Closing a variable keeps the types of the occurrences of every other. -/
private theorem AnnotAs_closeVarByName {x y : CoreIdent} {τ : LMonoTy} :
    ∀ (k : Nat) (e : Expression.Expr), AnnotAs x τ e → AnnotAs x τ (closeVarByName k y e) := by
  intro k e
  induction e generalizing k with
  | fvar m z ty =>
    intro h
    simp only [closeVarByName]
    split <;> simp_all [AnnotAs]
  | _ => simp_all [AnnotAs, closeVarByName]

/-- Quantifying keeps the types of the free occurrences. -/
private theorem AnnotAs_forallOver {x : CoreIdent} {τ : LMonoTy} (e : Expression.Expr)
    (h : AnnotAs x τ e) : ∀ bs, AnnotAs x τ (Lemma.forallOver bs e)
  | [] => h
  | (_, _) :: bs => ⟨trivial, AnnotAs_closeVarByName 0 _ (AnnotAs_forallOver e h bs)⟩

/-- Quantifying an expression without loose bound variables leaves none. -/
private theorem lcAt_forallOver (e : Expression.Expr) (he : e.lcAt 0 = true) :
    ∀ bs : List (CoreIdent × LMonoTy), (∀ p ∈ bs, AnnotAs p.1 p.2 e) →
      (Lemma.forallOver bs e).lcAt 0 = true
  | [], _ => he
  | (y, τ) :: bs, hann => by
    have hI := lcAt_forallOver e he bs fun p hp => hann p (List.mem_cons_of_mem _ hp)
    have hA := AnnotAs_forallOver e (hann _ List.mem_cons_self) bs
    show (LExpr.quant _ _ _ _ _ (closeVarByName 0 y (Lemma.forallOver bs e))).lcAt 0 = true
    rw [closeVarByName_eq 0 _ hA]
    simp [LExpr.lcAt, LExpr.noTrigger, LExpr.lcAt_varClose hI]

/-- **A Boolean formula quantified over binders is Boolean**, when it has no loose bound variable
    and the free occurrences of each binder carry the binder's type. -/
theorem hasTypeA_forallOver :
    ∀ (bs : List (CoreIdent × LMonoTy)) (e : Expression.Expr), e.HasTypeA [] .bool →
      e.lcAt 0 = true → (∀ p ∈ bs, AnnotAs p.1 p.2 e) →
      (Lemma.forallOver bs e).HasTypeA [] .bool
  | [], _, he, _, _ => he
  | (x, τ) :: bs, e, he, hlc, hann => by
    have hI := hasTypeA_forallOver bs e he hlc fun p hp => hann p (List.mem_cons_of_mem _ hp)
    have hlc' := lcAt_forallOver e hlc bs fun p hp => hann p (List.mem_cons_of_mem _ hp)
    show (LExpr.quant _ _ _ _ _ (closeVarByName 0 x (Lemma.forallOver bs e))).HasTypeA [] .bool
    rw [closeVarByName_eq 0 _ (AnnotAs_forallOver e (hann _ List.mem_cons_self) bs)]
    exact .quant (τ_tr := τ) (.bvar rfl) (LExpr.typeCheck_to_HasTypeA
      ((typeCheck_varClose (Δ₁ := []) hlc').trans (LExpr.HasTypeA_to_typeCheck hI)))

variable {tc : TyConstrInterp} {op : OpInterp tc} (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)

/-- **A formula quantified over binders that holds gives the formula**, under every valuation
    of its free variables, when the free occurrences of each binder carry the binder's type. -/
theorem denote_of_forallOver :
    ∀ (bs : List (CoreIdent × LMonoTy)) (e : Expression.Expr), e.lcAt 0 = true →
      (∀ p ∈ bs, AnnotAs p.1 p.2 e) →
      ∀ (h : (Lemma.forallOver bs e).HasTypeA [] .bool),
      (LExpr.denote tc op fv vt .nil _ .bool h : Bool) = true →
      ∃ he : e.HasTypeA [] .bool, (LExpr.denote tc op fv vt .nil e .bool he : Bool) = true
  | [], _, _, _, h, hd => ⟨h, hd⟩
  | (x, τ) :: bs, e, he, hann, h, hd => by
    have hA := AnnotAs_forallOver e (hann _ List.mem_cons_self) bs
    have hlc := lcAt_forallOver e he bs fun p hp => hann p (List.mem_cons_of_mem _ hp)
    have h' : (LExpr.quant axiomLoc .all x.name (some τ) (LExpr.noTrigger axiomLoc)
        (LExpr.varClose 0 (x, some τ) (Lemma.forallOver bs e)) : Expression.Expr).HasTypeA
          [] .bool := by
      rw [← closeVarByName_eq 0 _ hA]; exact h
    obtain ⟨_, _, hq, -, -, hb⟩ := HasTypeA.quant_inv_opt h'
    cases hq
    have hI : (Lemma.forallOver bs e).HasTypeA [] .bool := LExpr.typeCheck_to_HasTypeA
      ((typeCheck_varClose (Δ₁ := []) hlc).symm.trans (LExpr.HasTypeA_to_typeCheck hb))
    refine denote_of_forallOver bs e he (fun p hp => hann p (List.mem_cons_of_mem _ hp)) hI ?_
    rw [denote_varClose tc op fv vt (Δ₁ := []) .nil hI hb]
    cases hv : (LExpr.denote tc op fv vt _ _ .bool hb : Bool)
    · have hfalse := denote_quant_all_false (m := axiomLoc) (name := x.name)
        (tr := LExpr.noTrigger axiomLoc) .nil hb h' _ hv
      have heq : Lemma.forallOver ((x, τ) :: bs) e = LExpr.quant axiomLoc .all x.name (some τ)
          (LExpr.noTrigger axiomLoc) (LExpr.varClose 0 (x, some τ) (Lemma.forallOver bs e)) := by
        show LExpr.quant _ _ _ _ _ (closeVarByName 0 x (Lemma.forallOver bs e)) = _
        rw [closeVarByName_eq 0 _ hA]
      rw [denote_congr_expr tc op fv vt heq h h', hfalse] at hd
      cases hd
    · rfl

/-! ## Abstracting calls -/

/-- **`e'` is `e` with calls abstracted**: some annotated operators `f` of `e` replaced by a
    variable `x` of the operator's type, where `σ` maps `x` to `f` and `ρ` maps `x` to that
    type. -/
private inductive Abstracts (σ : String → Option String) (ρ : String → Option LMonoTy) :
    Expression.Expr → Expression.Expr → Prop where
  | call {m : ExpressionMetadata} {f x : CoreIdent} {ty : LMonoTy} :
      σ x.name = some f.name → ρ x.name = some ty →
      Abstracts σ ρ (.op m f (some ty)) (.fvar coreLoc x (some ty))
  | op {m : ExpressionMetadata} {f : CoreIdent} {ty : Option LMonoTy} :
      Abstracts σ ρ (.op m f ty) (.op m f ty)
  | const {m : ExpressionMetadata} {c} : Abstracts σ ρ (.const m c) (.const m c)
  | bvar {m : ExpressionMetadata} {i : Nat} : Abstracts σ ρ (.bvar m i) (.bvar m i)
  | fvar {m : ExpressionMetadata} {y : CoreIdent} {ty : Option LMonoTy} :
      Abstracts σ ρ (.fvar m y ty) (.fvar m y ty)
  | abs {m n ty b b'} : Abstracts σ ρ b b' → Abstracts σ ρ (.abs m n ty b) (.abs m n ty b')
  | quant {m k n ty tr tr' b b'} : Abstracts σ ρ tr tr' → Abstracts σ ρ b b' →
      Abstracts σ ρ (.quant m k n ty tr b) (.quant m k n ty tr' b')
  | app {m a a' b b'} : Abstracts σ ρ a a' → Abstracts σ ρ b b' →
      Abstracts σ ρ (.app m a b) (.app m a' b')
  | ite {m c c' t t' f f'} : Abstracts σ ρ c c' → Abstracts σ ρ t t' → Abstracts σ ρ f f' →
      Abstracts σ ρ (.ite m c t f) (.ite m c' t' f')
  | eq {m a a' b b'} : Abstracts σ ρ a a' → Abstracts σ ρ b b' →
      Abstracts σ ρ (.eq m a b) (.eq m a' b')

/-- Abstracting calls keeps the typing. -/
private theorem Abstracts.hasTypeA {σ ρ} {e e' : Expression.Expr} (hab : Abstracts σ ρ e e') :
    ∀ {Δ τ}, e.HasTypeA Δ τ → e'.HasTypeA Δ τ := by
  induction hab with
  | call => intro _ _ h; cases HasTypeA.op_inv h; exact .fvar
  | op | const | bvar | fvar => exact id
  | abs _ ih => intro _ _ h; cases h; exact .abs (ih ‹_›)
  | quant _ _ ih1 ih2 => intro _ _ h; cases h; exact .quant (ih1 ‹_›) (ih2 ‹_›)
  | app _ _ ih1 ih2 => intro _ _ h; cases h; exact .app (ih1 ‹_›) (ih2 ‹_›)
  | ite _ _ _ ih1 ih2 ih3 => intro _ _ h; cases h; exact .ite (ih1 ‹_›) (ih2 ‹_›) (ih3 ‹_›)
  | eq _ _ ih1 ih2 => intro _ _ h; cases h; exact .eq (ih1 ‹_›) (ih2 ‹_›)

/-- **Abstracting calls keeps the denotation** under a valuation that gives each abstracted
    variable its operator's interpretation and agrees with the original one on the free
    variables of the original expression. -/
private theorem Abstracts.denote_eq {σ ρ} {fv' : FreeVarVal CoreLParams tc}
    (hσ : ∀ (x : CoreIdent) g, σ x.name = some g → ∀ s, fv' x s = op g s)
    {e e' : Expression.Expr} (hab : Abstracts σ ρ e e') :
    (∀ n ty, (n, some ty) ∈ e.freeVars → ∀ s, fv' n s = fv n s) →
    ∀ {Δ τ} (bv : BVarVal tc vt Δ) (h : e.HasTypeA Δ τ) (h' : e'.HasTypeA Δ τ),
      LExpr.denote tc op fv' vt bv e' τ h' = LExpr.denote tc op fv vt bv e τ h := by
  induction hab with
  | call hs _ =>
    intro _ _ _ bv h h'
    cases HasTypeA.op_inv h
    rw [denote_fvar, denote_op, hσ _ _ hs]
  | op | const | bvar =>
    intro _ _ _ bv h h'
    exact denote_ext tc vt (fun _ _ _ => rfl) (by simp [LExpr.freeVars])
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) h' h
  | fvar =>
    intro hfv _ _ bv h h'
    exact denote_ext tc vt (fun _ _ _ => rfl) (fun n ty hn => hfv n ty hn _)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) h' h
  | abs hb ih =>
    intro hfv _ _ bv h h'
    cases h with | abs h =>
    rw [denote_abs bv (hb.hasTypeA h) h', denote_abs bv h]
    funext x
    exact ih (fun n ty hn => hfv n ty (by simpa [LExpr.freeVars] using hn)) (.cons x bv) _ _
  | quant htr hb _ ih =>
    intro hfv _ _ bv h h'
    cases h with | quant _ h =>
    exact denote_quant_congr (hb.hasTypeA h) h h' _ fun x =>
      ih (fun n ty hn => hfv n ty (by simp [LExpr.freeVars, hn])) (.cons x bv) _ _
  | app ha hb iha ihb =>
    intro hfv _ _ bv h h'
    cases h with | app h1 h2 =>
    rw [denote_app bv (ha.hasTypeA h1) (hb.hasTypeA h2) h', denote_app bv h1 h2,
      iha (fun n ty hn => hfv n ty (by simp [LExpr.freeVars, hn])),
      ihb (fun n ty hn => hfv n ty (by simp [LExpr.freeVars, hn]))]
  | ite hc ht hf ihc iht ihf =>
    intro hfv _ _ bv h h'
    cases h with | ite h1 h2 h3 =>
    rw [denote_ite bv (hc.hasTypeA h1) (ht.hasTypeA h2) (hf.hasTypeA h3) h',
      denote_ite bv h1 h2 h3, ihc (fun n ty hn => hfv n ty (by simp [LExpr.freeVars, hn])),
      iht (fun n ty hn => hfv n ty (by simp [LExpr.freeVars, hn])),
      ihf (fun n ty hn => hfv n ty (by simp [LExpr.freeVars, hn]))]
  | eq ha hb iha ihb =>
    intro hfv _ _ bv h h'
    cases h with | eq h1 h2 =>
    have e1 := iha (fun n ty hn => hfv n ty (by simp [LExpr.freeVars, hn])) bv h1 (ha.hasTypeA h1)
    have e2 := ihb (fun n ty hn => hfv n ty (by simp [LExpr.freeVars, hn])) bv h2 (hb.hasTypeA h2)
    by_cases hq : LExpr.denote tc op fv vt bv _ _ h1 = LExpr.denote tc op fv vt bv _ _ h2
    · rw [denote_eq_true bv _ _ h' (by rw [e1, e2, hq]), denote_eq_true bv h1 h2 _ hq]
    · rw [denote_eq_false bv _ _ h' (by rw [e1, e2]; exact hq), denote_eq_false bv h1 h2 _ hq]

/-- Abstracting calls leaves no loose bound variable. -/
private theorem Abstracts.lcAt {σ ρ} {e e' : Expression.Expr} (hab : Abstracts σ ρ e e') :
    ∀ k, e.lcAt k = true → e'.lcAt k = true := by
  induction hab <;> simp_all [LExpr.lcAt]

/-- The free occurrences of a variable that is no abstracted variable keep their types. -/
private theorem Abstracts.annotAs_of_none {σ ρ} {e e' : Expression.Expr} (hab : Abstracts σ ρ e e')
    {y : CoreIdent} {τ : LMonoTy} (hy : ρ y.name = none) : AnnotAs y τ e → AnnotAs y τ e' := by
  induction hab with
  | call _ hr => intro _ hx; subst hx; simp_all
  | _ => simp_all [AnnotAs]

/-- The occurrences of an abstracted variable carry its type, when it is no free variable of
    the original expression. -/
private theorem Abstracts.annotAs_of_some {σ ρ} {e e' : Expression.Expr}
    (hab : Abstracts σ ρ e e') {y : CoreIdent} {τ : LMonoTy} (hy : ρ y.name = some τ) :
    (∀ ty, (y, ty) ∉ e.freeVars) → AnnotAs y τ e' := by
  induction hab with
  | call _ hr => intro _ hx; subst hx; simp_all
  | fvar => intro h hx; subst hx; simp [LExpr.freeVars] at h
  | _ => simp_all [AnnotAs, LExpr.freeVars]

/-- `σ'` and `ρ'` extend `σ` and `ρ`. -/
private def Extends (σ σ' : String → Option String) (ρ ρ' : String → Option LMonoTy) : Prop :=
  (∀ n g, σ n = some g → σ' n = some g) ∧ ∀ n t, ρ n = some t → ρ' n = some t

/-- Maps extend themselves. -/
private theorem Extends.refl {σ ρ} : Extends σ σ ρ ρ := ⟨fun _ _ => id, fun _ _ => id⟩

/-- Extending maps is transitive. -/
private theorem Extends.trans {σ₁ σ₂ σ₃ ρ₁ ρ₂ ρ₃} (h₁ : Extends σ₁ σ₂ ρ₁ ρ₂)
    (h₂ : Extends σ₂ σ₃ ρ₂ ρ₃) : Extends σ₁ σ₃ ρ₁ ρ₃ :=
  ⟨fun _ _ h => h₂.1 _ _ (h₁.1 _ _ h), fun _ _ h => h₂.2 _ _ (h₁.2 _ _ h)⟩

/-- An abstraction of calls under maps `σ` and `ρ` is one under any maps extending them. -/
private theorem Abstracts.mono {σ ρ σ' ρ'} (hx : Extends σ σ' ρ ρ') {e e' : Expression.Expr}
    (hab : Abstracts σ ρ e e') : Abstracts σ' ρ' e e' := by
  induction hab with
  | call hs hr => exact .call (hx.1 _ _ hs) (hx.2 _ _ hr)
  | op => exact .op
  | const => exact .const
  | bvar => exact .bvar
  | fvar => exact .fvar
  | abs _ ih => exact .abs ih
  | quant _ _ ih1 ih2 => exact .quant ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | ite _ _ _ ih1 ih2 ih3 => exact .ite ih1 ih2 ih3
  | eq _ _ ih1 ih2 => exact .eq ih1 ih2

/-- **Every call of a function of `fns` in `e` is annotated, and a call of a monomorphic one
    with the function's declared type**, as type checking leaves them. -/
def Lemma.AbstractCalls.CallsAnnotated (fns : List Function) : Expression.Expr → Prop
  | .op _ f ty => ∀ func, fns.find? (·.name.name == f.name) = some func →
      ∃ t, ty = some t ∧
        (func.typeArgs.isEmpty → t = LMonoTy.mkArrow' func.output func.inputs.values)
  | .abs _ _ _ e => CallsAnnotated fns e
  | .quant _ _ _ _ tr e => CallsAnnotated fns tr ∧ CallsAnnotated fns e
  | .app _ a b | .eq _ a b => CallsAnnotated fns a ∧ CallsAnnotated fns b
  | .ite _ c t e => CallsAnnotated fns c ∧ CallsAnnotated fns t ∧ CallsAnnotated fns e
  | _ => True

/-- What the state of `abstractFunctions` keeps, for the names `U₀` the new variables avoid:
    `σ` and `ρ` give each new variable its function and type. -/
private structure AbsInv (fns : List Function) (U₀ : String → Prop) (σ : String → Option String)
    (ρ : String → Option LMonoTy) (st : AbstractState) : Prop where
  shared : ∀ g x, (g, x) ∈ st.shared → σ x.name = some g ∧ ∀ func,
    fns.find? (·.name.name == g) = some func → func.typeArgs.isEmpty →
      ρ x.name = some (LMonoTy.mkArrow' func.output func.inputs.values)
  vars : ∀ x ty, (x, ty) ∈ st.vars → ρ x.name = some ty
  used₀ : ∀ n, U₀ n → n ∈ st.used
  domσ : ∀ n g, σ n = some g → n ∈ st.used ∧ ¬U₀ n
  domρ : ∀ n t, ρ n = some t → n ∈ st.used ∧ ¬U₀ n

/-- `functionType` returns an annotation `t` of a call unchanged, and leaves the state, when a
    monomorphic function's annotation is its declared type. -/
private theorem functionType_run {func : Function} {t : LMonoTy} (st : AbstractState)
    (ht : func.typeArgs.isEmpty → t = LMonoTy.mkArrow' func.output func.inputs.values) :
    (functionType func (some t)).run st = pure (t, st) := by
  by_cases he : func.typeArgs.isEmpty <;> simp_all [functionType]

/-- `varFor` reuses the variable it already shares for a monomorphic function, and leaves the
    state. -/
private theorem varFor_run_some {func : Function} {t : LMonoTy} (st : AbstractState)
    (ht : func.typeArgs.isEmpty → t = LMonoTy.mkArrow' func.output func.inputs.values)
    {x : CoreIdent}
    (hl : (if func.typeArgs.isEmpty then st.shared.lookup func.name.name else none) = some x) :
    (varFor func (some t)).run st = pure (.fvar coreLoc x (some t), st) := by
  simp only [List.isEmpty_iff] at hl
  simp [varFor, functionType_run st ht, hl]

/-- `varFor` without a shared variable for the function makes a fresh one of the call's type,
    and records it as shared, as quantified and as used. -/
private theorem varFor_run_none {func : Function} {t : LMonoTy} (st : AbstractState)
    (ht : func.typeArgs.isEmpty → t = LMonoTy.mkArrow' func.output func.inputs.values)
    (hl : (if func.typeArgs.isEmpty then st.shared.lookup func.name.name else none) = none) :
    let x : CoreIdent := ⟨Strata.Name.freshName st.used s!"{func.name.name}_fn", ()⟩
    (varFor func (some t)).run st = pure (.fvar coreLoc x (some t),
      { st with shared := (func.name.name, x) :: st.shared, vars := (x, t) :: st.vars,
                used := st.used.insert x.name }) := by
  simp only [List.isEmpty_iff] at hl
  simp [varFor, functionType_run st ht, hl]

/-- **`abstractFunctions` abstracts calls**, extending the maps of the abstracted variables. -/
private theorem abstractFunctions_spec (fns : List Function) (U₀ : String → Prop) :
    ∀ (e : Expression.Expr), CallsAnnotated fns e → ∀ σ ρ st, AbsInv fns U₀ σ ρ st →
      ∃ σ' ρ', Extends σ σ' ρ ρ' ∧ AbsInv fns U₀ σ' ρ' ((abstractFunctions fns e).run st).2 ∧
        Abstracts σ' ρ' e ((abstractFunctions fns e).run st).1 := by
  intro e
  induction e with
  | op m f ty =>
    intro hc σ ρ st hI
    cases hf : fns.find? (·.name.name == f.name) with
    | none =>
      refine ⟨σ, ρ, ⟨fun _ _ => id, fun _ _ => id⟩, ?_⟩
      simp only [abstractFunctions, hf]
      exact ⟨hI, .op⟩
    | some func =>
      obtain ⟨t, rfl, ht⟩ := hc func hf
      have hname := List.find?_some hf
      simp only [beq_iff_eq] at hname
      simp only [abstractFunctions, hf]
      cases hl : (if func.typeArgs.isEmpty then st.shared.lookup func.name.name else none) with
      | some x =>
        rw [varFor_run_some st ht hl]
        obtain ⟨hE, hl⟩ : func.typeArgs.isEmpty = true ∧ st.shared.lookup func.name.name = some x
          := by by_cases h : func.typeArgs.isEmpty <;> simp_all
        obtain ⟨hs, hr⟩ := hI.shared _ _ (List.mem_of_lookup_eq_some hl)
        refine ⟨σ, ρ, .refl, hI, .call (hname ▸ hs) ?_⟩
        rw [hr func (by rw [hname]; exact hf) hE, ht hE]
      | none =>
        rw [varFor_run_none st ht hl]
        have hfr := Strata.Name.freshName_not_mem st.used s!"{func.name.name}_fn"
        generalize Strata.Name.freshName st.used s!"{func.name.name}_fn" = xn at hfr ⊢
        have hσ : ∀ n g, σ n = some g → n ≠ xn := fun n g h hn => hfr (hn ▸ (hI.domσ n g h).1)
        have hρ : ∀ n t, ρ n = some t → n ≠ xn := fun n t h hn => hfr (hn ▸ (hI.domρ n t h).1)
        refine ⟨fun n => if n = xn then some f.name else σ n,
          fun n => if n = xn then some t else ρ n, ⟨fun n g h => ?_, fun n t h => ?_⟩,
          ⟨fun g y hy => ?_, fun y ty hy => ?_, fun n hn => ?_, fun n g h => ?_, fun n t' h => ?_⟩,
          .call (by simp) (by simp)⟩
        · simp [hσ n g h, h]
        · simp [hρ n t h, h]
        · rcases List.mem_cons.mp hy with hy | hy
          · cases hy
            refine ⟨by simp [hname], fun func' hf' _ => ?_⟩
            rw [hname, hf] at hf'
            cases hf'
            simp [ht ‹_›]
          · obtain ⟨hs, hr⟩ := hI.shared g y hy
            exact ⟨by simp [hσ _ _ hs, hs], fun func' hf' he => by simp [hρ _ _ (hr func' hf' he),
              hr func' hf' he]⟩
        · rcases List.mem_cons.mp hy with hy | hy
          · cases hy; simp
          · simp [hρ _ _ (hI.vars y ty hy), hI.vars y ty hy]
        · exact Std.HashSet.mem_insert.mpr (.inr (hI.used₀ n hn))
        · by_cases hn : n = xn
          · subst hn; exact ⟨Std.HashSet.mem_insert_self, fun h0 => hfr (hI.used₀ _ h0)⟩
          · simp only [hn, ite_false] at h
            exact ⟨Std.HashSet.mem_insert.mpr (.inr (hI.domσ n g h).1), (hI.domσ n g h).2⟩
        · by_cases hn : n = xn
          · subst hn; exact ⟨Std.HashSet.mem_insert_self, fun h0 => hfr (hI.used₀ _ h0)⟩
          · simp only [hn, ite_false] at h
            exact ⟨Std.HashSet.mem_insert.mpr (.inr (hI.domρ n t' h).1), (hI.domρ n t' h).2⟩
  | app m a b iha ihb =>
    intro hc σ ρ st hI
    obtain ⟨σ1, ρ1, hx1, hI1, ha1⟩ := iha hc.1 σ ρ st hI
    obtain ⟨σ2, ρ2, hx2, hI2, ha2⟩ := ihb hc.2 σ1 ρ1 _ hI1
    exact ⟨σ2, ρ2, hx1.trans hx2, hI2, .app (ha1.mono hx2) ha2⟩
  | eq m a b iha ihb =>
    intro hc σ ρ st hI
    obtain ⟨σ1, ρ1, hx1, hI1, ha1⟩ := iha hc.1 σ ρ st hI
    obtain ⟨σ2, ρ2, hx2, hI2, ha2⟩ := ihb hc.2 σ1 ρ1 _ hI1
    exact ⟨σ2, ρ2, hx1.trans hx2, hI2, .eq (ha1.mono hx2) ha2⟩
  | quant m k n ty tr b iha ihb =>
    intro hc σ ρ st hI
    obtain ⟨σ1, ρ1, hx1, hI1, ha1⟩ := iha hc.1 σ ρ st hI
    obtain ⟨σ2, ρ2, hx2, hI2, ha2⟩ := ihb hc.2 σ1 ρ1 _ hI1
    exact ⟨σ2, ρ2, hx1.trans hx2, hI2, .quant (ha1.mono hx2) ha2⟩
  | ite m c t f ihc iht ihf =>
    intro hc σ ρ st hI
    obtain ⟨σ1, ρ1, hx1, hI1, ha1⟩ := ihc hc.1 σ ρ st hI
    obtain ⟨σ2, ρ2, hx2, hI2, ha2⟩ := iht hc.2.1 σ1 ρ1 _ hI1
    obtain ⟨σ3, ρ3, hx3, hI3, ha3⟩ := ihf hc.2.2 σ2 ρ2 _ hI2
    exact ⟨σ3, ρ3, (hx1.trans hx2).trans hx3, hI3,
      .ite ((ha1.mono hx2).mono hx3) (ha2.mono hx3) ha3⟩
  | abs m n ty b ih =>
    intro hc σ ρ st hI
    obtain ⟨σ1, ρ1, hx1, hI1, ha1⟩ := ih hc σ ρ st hI
    exact ⟨σ1, ρ1, hx1, hI1, .abs ha1⟩
  | const => exact fun _ σ ρ _ hI => ⟨σ, ρ, .refl, hI, .const⟩
  | bvar => exact fun _ σ ρ _ hI => ⟨σ, ρ, .refl, hI, .bvar⟩
  | fvar => exact fun _ σ ρ _ hI => ⟨σ, ρ, .refl, hI, .fvar⟩

/-- The run of `abstractFunctions` in `Lemma.forallAbstractingCalls fns typeArgs binders e`
    abstracts the calls of `e` under maps `σ` and `ρ` that give no binder and no free variable of
    `e` a function or a type, and each new variable it quantifies carries its type in the
    result. -/
private theorem forallAbstractingCalls_run (fns : List Function) (typeArgs : List TyIdentifier)
    (binders : List (CoreIdent × LMonoTy)) (e : Expression.Expr) (hcalls : CallsAnnotated fns e) :
    let used := Std.HashSet.ofList (binders.map (·.1.name) ++ e.freeVars.map (·.1.name))
    let tyUsed := Std.HashSet.ofList
      (typeArgs ++ binders.flatMap (LMonoTy.freeVars ·.2) ++ annotTyVars e)
    let r := (abstractFunctions fns e).run { used, tyUsed }
    ∃ σ ρ, Abstracts σ ρ e r.1 ∧ (∀ p ∈ r.2.vars.reverse, AnnotAs p.1 p.2 r.1) ∧
      ∀ n ∈ binders.map (·.1.name) ++ e.freeVars.map (·.1.name), σ n = none ∧ ρ n = none := by
  intro used tyUsed r
  have hI0 : AbsInv fns (· ∈ binders.map (·.1.name) ++ e.freeVars.map (·.1.name))
      (fun _ => none) (fun _ => none) { used, tyUsed } :=
    ⟨by simp, by simp, fun n hn => by simpa [used] using hn, by simp, by simp⟩
  obtain ⟨σ, ρ, -, hI, hab⟩ := abstractFunctions_spec fns _ e hcalls _ _ _ hI0
  refine ⟨σ, ρ, hab, fun p hp => ?_, fun n hn => ⟨?_, ?_⟩⟩
  · exact hab.annotAs_of_some (hI.vars _ _ (List.mem_reverse.mp hp)) fun ty hmem =>
      (hI.domρ _ _ (hI.vars _ _ (List.mem_reverse.mp hp))).2
        (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1.name)) hmem))
  · exact Option.eq_none_iff_forall_ne_some.mpr fun g hs => (hI.domσ n g hs).2 hn
  · exact Option.eq_none_iff_forall_ne_some.mpr fun t hr => (hI.domρ n t hr).2 hn

/-- **A Boolean lemma with its calls abstracted is Boolean**, when the lemma's formula has no
    loose bound variable, the free occurrences of each binder carry the binder's type, and the
    calls of the functions of `fns` are annotated as type checking leaves them. -/
theorem hasTypeA_forallAbstractingCalls (fns : List Function) (typeArgs : List TyIdentifier)
    (binders : List (CoreIdent × LMonoTy)) (e : Expression.Expr) (he : e.HasTypeA [] .bool)
    (hlc : e.lcAt 0 = true) (hann : ∀ p ∈ binders, AnnotAs p.1 p.2 e)
    (hcalls : CallsAnnotated fns e) :
    (Lemma.forallAbstractingCalls fns typeArgs binders e).HasTypeA [] .bool := by
  obtain ⟨σ, ρ, hab, hvars, hU⟩ := forallAbstractingCalls_run fns typeArgs binders e hcalls
  have hlc' := hab.lcAt 0 hlc
  exact hasTypeA_forallOver binders _
    (hasTypeA_forallOver _ _ (hab.hasTypeA he) hlc' hvars) (lcAt_forallOver _ hlc' _ hvars)
    fun p hp => AnnotAs_forallOver _
      (hab.annotAs_of_none (hU _ (List.mem_append_left _ (List.mem_map_of_mem hp))).2
        (hann p hp)) _

/-- **A lemma with its calls abstracted gives the lemma's formula**, for every interpretation
    of the functions of `fns`: when `Lemma.forallAbstractingCalls fns typeArgs binders e` holds
    under every valuation of its free variables, so does `e`, if `e` is Boolean, has no loose
    bound variable, the free occurrences of each binder in `e` carry the binder's type, and the
    calls of the functions of `fns` in `e` are annotated as type checking leaves them. -/
theorem denote_of_forallAbstractingCalls (fns : List Function) (typeArgs : List TyIdentifier)
    (binders : List (CoreIdent × LMonoTy)) (e : Expression.Expr) (he : e.HasTypeA [] .bool)
    (hlc : e.lcAt 0 = true) (hann : ∀ p ∈ binders, AnnotAs p.1 p.2 e)
    (hcalls : CallsAnnotated fns e)
    (hv : ∀ fv : FreeVarVal CoreLParams tc, (LExpr.denote tc op fv vt .nil _ .bool
      (hasTypeA_forallAbstractingCalls fns typeArgs binders e he hlc hann hcalls) : Bool) = true)
    (fv₀ : FreeVarVal CoreLParams tc) :
    (LExpr.denote tc op fv₀ vt .nil e .bool he : Bool) = true := by
  obtain ⟨σ, ρ, hab, hvars, hU⟩ := forallAbstractingCalls_run fns typeArgs binders e hcalls
  have hlc' := hab.lcAt 0 hlc
  let fv : FreeVarVal CoreLParams tc := fun y s => match σ y.name with
    | some g => op g s
    | none => fv₀ y s
  obtain ⟨hb, hdb⟩ := denote_of_forallOver fv vt binders _ (lcAt_forallOver _ hlc' _ hvars)
    (fun p hp => AnnotAs_forallOver _ (hab.annotAs_of_none
      (hU _ (List.mem_append_left _ (List.mem_map_of_mem hp))).2 (hann p hp)) _) _ (hv fv)
  obtain ⟨he', hde'⟩ := denote_of_forallOver fv vt _ _ hlc' hvars hb hdb
  rw [← Abstracts.denote_eq fv₀ vt (fv' := fv) (fun x g hs s => by simp [fv, hs]) hab
    (fun n ty hn s => by
      simp [fv, (hU _ (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1.name)) hn))).1])
    .nil he he']
  exact hde'

end Core

end -- public section
