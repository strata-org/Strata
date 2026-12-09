/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteEq
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.LExprProps

/-! # Terms with the same types and denotations

`LExpr.TypesAs Δ e e'`: `e'` has every type `e` has under the bound-variable types `Δ`.
`LExpr.Same opInterp fvarVal bv e e'`: `e` and `e'` denote the same under the bound-variable
values `bv`, at every type both have. Together they say that `e'` may replace `e`.

Key theorems:

* terms equal up to metadata have the same types and denotations (`LExpr.beq_typeCheck`,
  `LExpr.beq_typesAs`, `LExpr.beq_same`);
* a term with no loose bound variable has the same types under every bound-variable typing
  (`LExpr.hasTypeA_lc`; its denotation is `denote_irrel_of_lcAt`);
* terms rebuilt from parts with the same types and denotations have the same types and
  denotations (`LExpr.app_congr`, `LExpr.eq_congr`, `LExpr.ite_congr`, `LExpr.abs_congr`,
  `LExpr.quant_congr`, `LExpr.quant_congr_trigger`), and an equation has those of its swap
  (`LExpr.eq_swap`). -/

namespace Lambda

public section

variable {T : LExprParams}

/-- `e'` has every type `e` has under the bound-variable types `Δ`. -/
@[expose] def LExpr.TypesAs (Δ : List LMonoTy) (e e' : LExprM T) : Prop :=
  ∀ τ, LExpr.HasTypeA Δ e τ → LExpr.HasTypeA Δ e' τ

/-- `e` and `e'` denote the same under the bound-variable values `bv`, the operator
    interpretation `opInterp` and the free-variable values `fvarVal`, at every type both
    have. -/
@[expose] def LExpr.Same {tcInterp : TyConstrInterp} (opInterp : OpInterp tcInterp)
    (fvarVal : FreeVarVal T tcInterp) {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tcInterp vt Δ) (e e' : LExprM T) : Prop :=
  ∀ τ (h : LExpr.HasTypeA Δ e τ) (h' : LExpr.HasTypeA Δ e' τ),
    LExpr.denote tcInterp opInterp fvarVal vt bv e' τ h' =
      LExpr.denote tcInterp opInterp fvarVal vt bv e τ h

variable {tcInterp : TyConstrInterp} {opInterp : OpInterp tcInterp}
  {fvarVal : FreeVarVal T tcInterp} {vt : TyVarVal}

/-- A term has every type it has. -/
theorem LExpr.TypesAs.refl (Δ : List LMonoTy) (e : LExprM T) : LExpr.TypesAs Δ e e :=
  fun _ h => h

/-- Having every type of another term is transitive. -/
theorem LExpr.TypesAs.trans {Δ : List LMonoTy} {a b c : LExprM T}
    (h1 : LExpr.TypesAs Δ a b) (h2 : LExpr.TypesAs Δ b c) : LExpr.TypesAs Δ a c :=
  fun τ h => h2 τ (h1 τ h)

/-- A term denotes what it denotes. -/
theorem LExpr.Same.refl {Δ : List LMonoTy} (bv : BVarVal tcInterp vt Δ) (e : LExprM T) :
    LExpr.Same opInterp fvarVal bv e e := fun _ _ _ => rfl

/-- `Same` is transitive through a middle term typed wherever the first is. -/
theorem LExpr.Same.trans {Δ : List LMonoTy} {bv : BVarVal tcInterp vt Δ} {a b c : LExprM T}
    (hab : LExpr.TypesAs Δ a b) (h1 : LExpr.Same opInterp fvarVal bv a b)
    (h2 : LExpr.Same opInterp fvarVal bv b c) : LExpr.Same opInterp fvarVal bv a c :=
  fun τ ha hc => (h2 τ (hab τ ha) hc).trans (h1 τ ha (hab τ ha))

/-! ## Terms equal up to metadata -/

section Metadata

variable [DecidableEq T.IDMeta]

/-- Terms equal up to metadata type check alike. -/
theorem LExpr.beq_typeCheck {e e' : LExprM T} (h : e.beqIgnoringMetadata e' = true)
    (Δ : List LMonoTy) : LExpr.typeCheck Δ e = LExpr.typeCheck Δ e' := by
  have he := LExpr.eraseMetadata_eq_of_beqIgnoringMetadata h
  unfold LExpr.eraseMetadata at he
  rw [replaceMetadata_typeCheck (e := e) (fun _ => ()),
    replaceMetadata_typeCheck (e := e') (fun _ => ()), he]

/-- Terms equal up to metadata have the same types. -/
theorem LExpr.beq_typesAs {e e' : LExprM T} (h : e.beqIgnoringMetadata e' = true)
    (Δ : List LMonoTy) : LExpr.TypesAs Δ e e' := fun τ ht => by
  rw [LExpr.HasTypeA_iff_typeCheck, ← LExpr.beq_typeCheck h]
  exact LExpr.HasTypeA_to_typeCheck ht

/-- Terms equal up to metadata have the same types, read the other way. -/
theorem LExpr.beq_typesAs' {e e' : LExprM T} (h : e.beqIgnoringMetadata e' = true)
    (Δ : List LMonoTy) : LExpr.TypesAs Δ e' e := fun τ ht => by
  rw [LExpr.HasTypeA_iff_typeCheck, LExpr.beq_typeCheck h]
  exact LExpr.HasTypeA_to_typeCheck ht

/-- Terms equal up to metadata denote the same. -/
theorem LExpr.beq_same [Inhabited T.mono.base.IDMeta] {e e' : LExprM T}
    (h : e.beqIgnoringMetadata e' = true) {Δ : List LMonoTy} (bv : BVarVal tcInterp vt Δ) :
    LExpr.Same opInterp fvarVal bv e e' :=
  fun _ h1 h2 => (eqModuloMeta_true_implies_denote_eq _ _ _ _ bv h1 h2
    ((LExpr.beq_eq e.eraseMetadata e'.eraseMetadata).mpr
      (LExpr.eraseMetadata_eq_of_beqIgnoringMetadata h))).symm

end Metadata

/-! ## Closed terms -/

/-- A term with no loose bound variable has the same types under every bound-variable
    typing. -/
theorem LExpr.hasTypeA_lc {e : LExprM T} (hlc : LExpr.lcAt 0 e = true)
    {Δ Δ' : List LMonoTy} {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ) : LExpr.HasTypeA Δ' e τ := by
  rw [LExpr.HasTypeA_iff_typeCheck] at h ⊢
  rw [typeCheck_of_lcAt hlc] at h ⊢
  exact h

/-! ## Rebuilding terms -/

/-- An application rebuilt from parts that keep their types and denotations. -/
theorem LExpr.app_congr {Δ : List LMonoTy} {m : T.Metadata} {f a f' a' : LExprM T}
    (hf : LExpr.TypesAs Δ f f') (ha : LExpr.TypesAs Δ a a') :
    LExpr.TypesAs Δ (.app m f a) (.app m f' a') ∧
    ∀ bv : BVarVal tcInterp vt Δ, LExpr.Same opInterp fvarVal bv f f' →
      LExpr.Same opInterp fvarVal bv a a' →
      LExpr.Same opInterp fvarVal bv (.app m f a) (.app m f' a') := by
  refine ⟨fun τ h => ?_, fun bv hdf hda τ h h' => ?_⟩
  · cases h with
    | app h1 h2 => exact .app (hf _ h1) (ha _ h2)
  · cases h with
    | app h1 h2 =>
    cases h' with
    | app h1' h2' =>
    obtain rfl := HasTypeA_unique h2' (ha _ h2)
    rw [denote_app bv h1 h2, denote_app bv h1' h2', hdf _ h1 h1', hda _ h2 h2']

/-- An equation rebuilt from sides that keep their types and denotations. -/
theorem LExpr.eq_congr {Δ : List LMonoTy} {m : T.Metadata} {a b a' b' : LExprM T}
    (ha : LExpr.TypesAs Δ a a') (hb : LExpr.TypesAs Δ b b') :
    LExpr.TypesAs Δ (.eq m a b) (.eq m a' b') ∧
    ∀ bv : BVarVal tcInterp vt Δ, LExpr.Same opInterp fvarVal bv a a' →
      LExpr.Same opInterp fvarVal bv b b' →
      LExpr.Same opInterp fvarVal bv (.eq m a b) (.eq m a' b') := by
  refine ⟨fun τ h => ?_, fun bv hda hdb τ h h' => ?_⟩
  · cases h with
    | eq h1 h2 => exact .eq (ha _ h1) (hb _ h2)
  · cases h with
    | eq h1 h2 =>
    cases h' with
    | eq h1' h2' =>
    obtain rfl := HasTypeA_unique h1' (ha _ h1)
    have e1 := hda _ h1 h1'
    have e2 := hdb _ h2 h2'
    by_cases hd : LExpr.denote tcInterp opInterp fvarVal vt bv a _ h1 =
      LExpr.denote tcInterp opInterp fvarVal vt bv b _ h2
    · rw [denote_eq_true bv h1 h2 _ hd,
        denote_eq_true bv h1' h2' _ (by rw [e1, e2]; exact hd)]
    · rw [denote_eq_false bv h1 h2 _ hd,
        denote_eq_false bv h1' h2' _ (by rw [e1, e2]; exact hd)]

/-- An equation and its swap have the same types and denotations. -/
theorem LExpr.eq_swap {Δ : List LMonoTy} {m m' : T.Metadata} {a b : LExprM T} :
    LExpr.TypesAs Δ (.eq m a b) (.eq m' b a) ∧
    ∀ bv : BVarVal tcInterp vt Δ, LExpr.Same opInterp fvarVal bv (.eq m a b) (.eq m' b a) := by
  refine ⟨fun τ h => ?_, fun bv τ h h' => ?_⟩
  · cases h with
    | eq h1 h2 => exact .eq h2 h1
  · cases h with
    | eq h1 h2 =>
    cases h' with
    | eq h2' h1' =>
    obtain rfl := HasTypeA_unique h1' h1
    by_cases hd : LExpr.denote tcInterp opInterp fvarVal vt bv a _ h1 =
      LExpr.denote tcInterp opInterp fvarVal vt bv b _ h2
    · rw [denote_eq_true bv h1 h2 _ hd, denote_eq_true bv h2' h1' _ hd.symm]
    · rw [denote_eq_false bv h1 h2 _ hd, denote_eq_false bv h2' h1' _ (Ne.symm hd)]

/-- An abstraction rebuilt from a body that keeps its type, and its denotation at every value
    of the bound variable. -/
theorem LExpr.abs_congr {Δ : List LMonoTy} {m : T.Metadata} {name : String}
    {ty : Option LMonoTy} {b b' : LExprM T}
    (hb : ∀ aty, ty = some aty → LExpr.TypesAs (aty :: Δ) b b') :
    LExpr.TypesAs Δ (.abs m name ty b) (.abs m name ty b') ∧
    ∀ bv : BVarVal tcInterp vt Δ,
      (∀ aty, ty = some aty → ∀ x : TyDenote tcInterp vt aty,
        LExpr.Same opInterp fvarVal (.cons x bv) b b') →
      LExpr.Same opInterp fvarVal bv (.abs m name ty b) (.abs m name ty b') := by
  refine ⟨fun τ h => ?_, fun bv hdb τ h h' => ?_⟩
  · obtain ⟨aty, rty, rfl, rfl, hbody⟩ := HasTypeA.abs_inv_opt h
    exact .abs (hb aty rfl _ hbody)
  · obtain ⟨aty, rty, rfl, rfl, hbody⟩ := HasTypeA.abs_inv_opt h
    obtain ⟨aty', rty', hty', hτ', hbody'⟩ := HasTypeA.abs_inv_opt h'
    cases hty'
    obtain rfl : rty' = rty := by
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, true_and, and_true]
        at hτ'
      exact hτ'.symm
    rw [denote_abs bv hbody h, denote_abs bv hbody' h']
    funext x
    exact hdb aty rfl x _ hbody hbody'

/-- A quantifier rebuilt from a body that keeps its type, and its denotation at every value of
    the bound variable. -/
theorem LExpr.quant_congr {Δ : List LMonoTy} {m : T.Metadata} {k : QuantifierKind}
    {name : String} {ty : Option LMonoTy} {tr b b' : LExprM T}
    (hb : ∀ aty, ty = some aty → LExpr.TypesAs (aty :: Δ) b b') :
    LExpr.TypesAs Δ (.quant m k name ty tr b) (.quant m k name ty tr b') ∧
    ∀ bv : BVarVal tcInterp vt Δ,
      (∀ aty, ty = some aty → ∀ x : TyDenote tcInterp vt aty,
        LExpr.Same opInterp fvarVal (.cons x bv) b b') →
      LExpr.Same opInterp fvarVal bv (.quant m k name ty tr b) (.quant m k name ty tr b') := by
  refine ⟨fun τ h => ?_, fun bv hdb τ h h' => ?_⟩
  · obtain ⟨qty, τtr, rfl, rfl, htr, hbody⟩ := HasTypeA.quant_inv_opt h
    exact .quant htr (hb qty rfl _ hbody)
  · obtain ⟨qty, τtr, rfl, rfl, _, hbody⟩ := HasTypeA.quant_inv_opt h
    obtain ⟨qty', -, hq, -, -, hbody'⟩ := HasTypeA.quant_inv_opt h'
    cases hq
    exact (denote_quant_congr hbody hbody' h h' (fun x => (hdb qty rfl x _ hbody hbody').symm)).symm

/-- A conditional rebuilt from parts that keep their types and denotations. -/
theorem LExpr.ite_congr {Δ : List LMonoTy} {m : T.Metadata} {c t e c' t' e' : LExprM T}
    (hc : LExpr.TypesAs Δ c c') (ht : LExpr.TypesAs Δ t t') (he : LExpr.TypesAs Δ e e') :
    LExpr.TypesAs Δ (.ite m c t e) (.ite m c' t' e') ∧
    ∀ bv : BVarVal tcInterp vt Δ, LExpr.Same opInterp fvarVal bv c c' →
      LExpr.Same opInterp fvarVal bv t t' → LExpr.Same opInterp fvarVal bv e e' →
      LExpr.Same opInterp fvarVal bv (.ite m c t e) (.ite m c' t' e') := by
  refine ⟨fun τ h => ?_, fun bv hdc hdt hde τ h h' => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := HasTypeA.ite_inv h
    exact .ite (hc _ h1) (ht _ h2) (he _ h3)
  · obtain ⟨h1, h2, h3⟩ := HasTypeA.ite_inv h
    obtain ⟨h1', h2', h3'⟩ := HasTypeA.ite_inv h'
    rw [denote_ite bv h1 h2 h3 h, denote_ite bv h1' h2' h3' h', hdc _ h1 h1', hdt _ h2 h2',
      hde _ h3 h3']

/-- A quantifier rebuilt from a trigger and a body that keep their types, and a body that keeps
    its denotation at every value of the bound variable: the trigger does not take part in the
    denotation. -/
theorem LExpr.quant_congr_trigger {Δ : List LMonoTy} {m : T.Metadata} {k : QuantifierKind}
    {name : String} {ty : Option LMonoTy} {tr b tr' b' : LExprM T}
    (htr : ∀ aty, ty = some aty → LExpr.TypesAs (aty :: Δ) tr tr')
    (hb : ∀ aty, ty = some aty → LExpr.TypesAs (aty :: Δ) b b') :
    LExpr.TypesAs Δ (.quant m k name ty tr b) (.quant m k name ty tr' b') ∧
    ∀ bv : BVarVal tcInterp vt Δ,
      (∀ aty, ty = some aty → ∀ x : TyDenote tcInterp vt aty,
        LExpr.Same opInterp fvarVal (.cons x bv) b b') →
      LExpr.Same opInterp fvarVal bv (.quant m k name ty tr b) (.quant m k name ty tr' b') := by
  refine ⟨fun τ h => ?_, fun bv hdb τ h h' => ?_⟩
  · obtain ⟨qty, τtr, rfl, rfl, htrT, hbody⟩ := HasTypeA.quant_inv_opt h
    exact .quant (htr qty rfl _ htrT) (hb qty rfl _ hbody)
  · obtain ⟨qty, τtr, rfl, rfl, _, hbody⟩ := HasTypeA.quant_inv_opt h
    obtain ⟨qty', -, hq, -, -, hbody'⟩ := HasTypeA.quant_inv_opt h'
    cases hq
    exact (denote_quant_congr hbody hbody' h h' (fun x => (hdb qty rfl x _ hbody hbody').symm)).symm

end -- public section

end Lambda
