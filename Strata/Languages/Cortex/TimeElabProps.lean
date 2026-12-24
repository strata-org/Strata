/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.TypeCheck
import all Strata.Languages.Cortex.TimeElab
import all Strata.Languages.Cortex.TypeCheck
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import Strata.DL.Lambda.LExprWFProps
public import Strata.DL.Lambda.Denote.LExprDenoteCongr
public import Strata.DL.Lambda.LExprTGroundProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.Languages.Cortex.TypeCheckProps
import all Strata.DL.Lambda.Denote.LExprResolveAnnotated
import all Strata.DL.Lambda.LExprAnnotRel
import Strata.DL.Lambda.LExprTypeEnvProps
import Strata.Util.ExceptProps
import Strata.Languages.Cortex.SemanticsProps
public import Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import Strata.Languages.Cortex.CopyAssignedInputsProps
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.TypeFactory
import Strata.DL.Lambda.TypeFactoryProps
import Strata.DL.Lambda.LExprTypeEnvProps
import all Strata.DL.Lambda.FactoryProps
import Strata.DL.Str.ConvertProps
import Strata.Util.HMapsProps
import Strata.DL.Lambda.LExprTypeSpecProps

/-! # Properties of the elaboration of time binders

Key theorems:
- `FvRel.eval_eq`: two Core terms of the same shape whose free variables differ only by names
  the store binds alike evaluate alike;
- `LocExpr.imm_elabC` and `Imm.name`: the elaboration with some variables immutable, read as
  values, differs from the all-mutable one only in those reads, and so do their namings;
- `ceval_isMut_elabAnnot`: elaborating the immutable variables of an annotation as values keeps
  its value when each of them has, at every stamp the annotation reads it at
  (`TypeCheck.annotReads`), its current value; it generalizes `ceval_immutable_elabAnnot` from
  a single read `x@t`;
- `annotCheck_HasTypeA`: a check that `TypeCheck.annotCheck` accepts has a resolved
  elaboration that is well typed (`HasTypeA`) at a type unifying with `M Bool`;
- `annotCheck_HasTypeA_mBool`: under some substitution of its type variables that elaboration
  is well typed at exactly `M Bool`;
- `annotCheck_HasTypeA_elabAnnot`: the meaning term of such a check, the normal form of
  `elabAnnot e` annotated by the sorts of a store (`hatAnn`), is well typed at `Bool`;
- `Stamps.bind_ann_ident` and `ceval_denote_elabAnnot_bind`: the premises of
  `ceval_denote_elabAnnot` in the store of an
  annotation (`Stamps.bind`), from the sorts of the recorded states (`Stamps.SortsAt`) and
  distinct stamp values;
- `timeTypeCheck_annotCheck`, `timeTypeCheck_elabWellTyped` and `run_timeTypeCheck`: the checks of
  a program that `TypeCheck.run` accepts, its postconditions, `assert`, `assume` and `cover`
  commands and loop invariants, have well-typed elaborations (`ElabWellTyped`);
- `entryRead_ne_oldIdent`: a variable a check reads at `entry` is no `old` name;
- `run_elabWellTyped`: the same from `TypeCheck.run`, with the frame types closed by
  `TypeCheck.frameTysClosed`;
- `timeTypeCheck_sigWF` and `run_elabWellTyped_sigWF`: the functions of the context of the
  elaborations of a program that the checker accepts have well-formed signatures, so
  `run_elabWellTyped` holds without that premise;
- `timeTypeCheck_fieldsClosed` and `run_elabWellTyped_closed`: the erased field types of a program
  the checker accepts are closed, so `run_elabWellTyped_sigWF` holds without that premise;
- `elabContext_stampConstrs` and `stampVal_inj`: the context of the elaborations declares the
  datatype of the stamps (`stampDatatype`), and in every interpretation of a factory that
  declares its constructors, distinct stamps denote distinct values.
- `ceval_denote_elabAnnot_stamps`: `ceval_denote_elabAnnot_bind` without its premise on stamp
  values, for a modeled factory that declares the constructors of `stampDatatype`.

Key definitions: `FvRel` (terms that differ in the names of free variables), `Imm` (terms that
differ in reads of immutable variables), `LocExpr.noStampOp` (no operator named like those of
the stamp literals), `Stamps.SortsAt` (the state a stamp reads gives a variable its sort),
`oldTysOf` (the types of a procedure's postconditions), `ElabWellTyped` (a well-typed
elaboration of a check).
-/

namespace Cortex.Sem

open Lambda

public section

/-! ## Terms that differ in the names of free variables -/

/-- `E'` is `E` with some reads of free variables renamed: each read of `x` in `E` is a read of
`x` or of a name `y` with `R x y` in `E'`, at the same annotation. -/
inductive FvRel (R : Core.CoreIdent → Core.CoreIdent → Prop) : CExpr → CExpr → Prop
  | refl (e : CExpr) : FvRel R e e
  | read {m x y ty} : R x y → FvRel R (.read m x ty) (.read m y ty)
  | app {m f f' a a'} : FvRel R f f' → FvRel R a a' → FvRel R (.app m f a) (.app m f' a')
  | abs {m n ty b b'} : FvRel R b b' → FvRel R (.abs m n ty b) (.abs m n ty b')
  | quant {m k n ty tr tr' b b'} : FvRel R tr tr' → FvRel R b b' →
      FvRel R (.quant m k n ty tr b) (.quant m k n ty tr' b')
  | ite {m c c' t t' e e'} : FvRel R c c' → FvRel R t t' → FvRel R e e' →
      FvRel R (.ite m c t e) (.ite m c' t' e')
  | eq {m a a' b b'} : FvRel R a a' → FvRel R b b' → FvRel R (.eq m a b) (.eq m a' b')

namespace FvRel

variable {R : Core.CoreIdent → Core.CoreIdent → Prop}

/-- The renaming read backwards. -/
theorem symm {a b : CExpr} (h : FvRel R a b) : FvRel (fun x y => R y x) b a := by
  induction h with
  | refl => exact .refl _
  | read h => exact .read h
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | abs _ ih => exact .abs ih
  | quant _ _ ih1 ih2 => exact .quant ih1 ih2
  | ite _ _ _ ih1 ih2 ih3 => exact .ite ih1 ih2 ih3
  | eq _ _ ih1 ih2 => exact .eq ih1 ih2

/-- A renamed read whose new name is a free variable of the renamed term satisfies every
relation that holds of such reads. -/
theorem restrict {Q : Core.CoreIdent → Core.CoreIdent → Prop} {a b : CExpr} (h : FvRel R a b)
    (hq : ∀ x y ty, R x y → (y, ty) ∈ b.freeVars → Q x y) : FvRel Q a b := by
  induction h with
  | refl => exact .refl _
  | @read m x y ty h => exact .read (hq x y ty h (by simp))
  | app _ _ ih1 ih2 =>
    exact .app (ih1 fun x y ty h m => hq x y ty h (by simp [LExpr.freeVars_app, m]))
      (ih2 fun x y ty h m => hq x y ty h (by simp [LExpr.freeVars_app, m]))
  | abs _ ih => exact .abs (ih fun x y ty h m => hq x y ty h (by simpa [LExpr.freeVars_abs]))
  | quant _ _ ih1 ih2 =>
    exact .quant (ih1 fun x y ty h m => hq x y ty h (by simp [LExpr.freeVars_quant, m]))
      (ih2 fun x y ty h m => hq x y ty h (by simp [LExpr.freeVars_quant, m]))
  | ite _ _ _ ih1 ih2 ih3 =>
    exact .ite (ih1 fun x y ty h m => hq x y ty h (by simp [LExpr.freeVars_ite, m]))
      (ih2 fun x y ty h m => hq x y ty h (by simp [LExpr.freeVars_ite, m]))
      (ih3 fun x y ty h m => hq x y ty h (by simp [LExpr.freeVars_ite, m]))
  | eq _ _ ih1 ih2 =>
    exact .eq (ih1 fun x y ty h m => hq x y ty h (by simp [LExpr.freeVars_eq, m]))
      (ih2 fun x y ty h m => hq x y ty h (by simp [LExpr.freeVars_eq, m]))

/-- Annotating the free variables keeps the renaming when renamed names have the same
annotation. -/
theorem annotate {a b : CExpr} (h : FvRel R a b) (ann : Core.CoreIdent → Option LMonoTy)
    (hann : ∀ x y, R x y → ann x = ann y) :
    FvRel R (a.annotateFvars ann) (b.annotateFvars ann) := by
  induction h with
  | refl => exact .refl _
  | read h =>
    simp only [LExpr.annotateFvars_read_identifier, hann _ _ h]; exact .read h
  | app _ _ ih1 ih2 => simp only [LExpr.annotateFvars_app]; exact .app ih1 ih2
  | abs _ ih => simp only [LExpr.annotateFvars_abs]; exact .abs ih
  | quant _ _ ih1 ih2 => simp only [LExpr.annotateFvars_quant]; exact .quant ih1 ih2
  | ite _ _ _ ih1 ih2 ih3 => simp only [LExpr.annotateFvars_ite]; exact .ite ih1 ih2 ih3
  | eq _ _ ih1 ih2 => simp only [LExpr.annotateFvars_eq]; exact .eq ih1 ih2

/-- A free variable of the original term is one of the renamed term, or is renamed to one. -/
theorem mem_freeVars {a b : CExpr} (h : FvRel R a b) :
    ∀ x ty, (x, ty) ∈ a.freeVars → ∃ y, (x = y ∨ R x y) ∧ (y, ty) ∈ b.freeVars := by
  induction h with
  | refl => exact fun x _ hx => ⟨x, .inl rfl, hx⟩
  | read h =>
    intro x ty hx
    simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨_, .inr h, by simp⟩
  | app _ _ ih1 ih2 | eq _ _ ih1 ih2 =>
    intro x ty hx
    simp only [LExpr.freeVars_app, LExpr.freeVars_eq, List.mem_append] at hx ⊢
    exact hx.elim (fun h => (ih1 x ty h).imp fun _ h => ⟨h.1, .inl h.2⟩)
      (fun h => (ih2 x ty h).imp fun _ h => ⟨h.1, .inr h.2⟩)
  | abs _ ih => simpa [LExpr.freeVars_abs] using ih
  | quant _ _ ih1 ih2 =>
    intro x ty hx
    simp only [LExpr.freeVars_quant, List.mem_append] at hx ⊢
    exact hx.elim (fun h => (ih1 x ty h).imp fun _ h => ⟨h.1, .inl h.2⟩)
      (fun h => (ih2 x ty h).imp fun _ h => ⟨h.1, .inr h.2⟩)
  | ite _ _ _ ih1 ih2 ih3 =>
    intro x ty hx
    simp only [LExpr.freeVars_ite, List.mem_append] at hx ⊢
    exact (hx.elim (fun h => h.elim (fun h => (ih1 x ty h).imp fun _ h => ⟨h.1, .inl (.inl h.2)⟩)
      (fun h => (ih2 x ty h).imp fun _ h => ⟨h.1, .inl (.inr h.2)⟩))
      (fun h => (ih3 x ty h).imp fun _ h => ⟨h.1, .inr h.2⟩))

/-- The renamed term has every type the original has. -/
theorem typesAs {a b : CExpr} (h : FvRel R a b) : ∀ Δ, LExpr.TypesAs Δ a b := by
  induction h with
  | refl => exact fun Δ => .refl Δ _
  | read => intro Δ τ h; cases h; exact .read (fun c hc => by simp at hc)
  | app _ _ ih1 ih2 =>
    intro Δ τ h
    cases h with | app h1 h2 => exact .app (ih1 _ _ h1) (ih2 _ _ h2)
  | abs _ ih =>
    intro Δ τ h
    obtain ⟨aty, rty, rfl, rfl, hb⟩ := HasTypeA.abs_inv_opt h
    exact .abs (ih _ _ hb)
  | quant _ _ ih1 ih2 =>
    intro Δ τ h
    obtain ⟨qty, τtr, rfl, rfl, htr, hb⟩ := HasTypeA.quant_inv_opt h
    exact .quant (ih1 _ _ htr) (ih2 _ _ hb)
  | ite _ _ _ ih1 ih2 ih3 =>
    intro Δ τ h
    obtain ⟨h1, h2, h3⟩ := HasTypeA.ite_inv h
    exact .ite (ih1 _ _ h1) (ih2 _ _ h2) (ih3 _ _ h3)
  | eq _ _ ih1 ih2 =>
    intro Δ τ h
    cases h with | eq h1 h2 => exact .eq (ih1 _ _ h1) (ih2 _ _ h2)

section
variable {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal Core.CoreLParams tc}
  {vt : TyVarVal}

/-- The renamed term denotes what the original denotes, when renamed names have the same
values. -/
theorem same {a b : CExpr} (h : FvRel R a b) (hfv : ∀ x y s, R x y → fv x s = fv y s) :
    ∀ {Δ} (bv : BVarVal tc vt Δ), LExpr.Same op fv bv a b := by
  induction h with
  | refl => exact fun bv => .refl bv _
  | read h =>
    intro Δ bv τ h1 h2
    cases h1; rw [denote_fvar, denote_fvar, hfv _ _ _ h]
  | app h1 h2 ih1 ih2 =>
    exact fun bv => (LExpr.app_congr (h1.typesAs _) (h2.typesAs _)).2 bv (ih1 bv) (ih2 bv)
  | abs h1 ih =>
    exact fun bv => (LExpr.abs_congr fun aty _ => h1.typesAs (aty :: _)).2 bv
      fun _ _ x => ih (.cons x bv)
  | quant h1 h2 ih1 ih2 =>
    intro Δ bv τ hq hq'
    obtain ⟨qty, τtr, rfl, rfl, htr, hb⟩ := HasTypeA.quant_inv_opt hq
    obtain ⟨qty', -, hqq, -, -, hb'⟩ := HasTypeA.quant_inv_opt hq'
    cases hqq
    exact denote_quant_congr hb' hb hq' hq fun x => ih2 (.cons x bv) _ hb hb'
  | ite h1 h2 h3 ih1 ih2 ih3 =>
    intro Δ bv τ hi hi'
    obtain ⟨c1, t1, e1⟩ := HasTypeA.ite_inv hi
    obtain ⟨c2, t2, e2⟩ := HasTypeA.ite_inv hi'
    rw [denote_ite bv c1 t1 e1 hi, denote_ite bv c2 t2 e2 hi', ih1 bv _ c1 c2, ih2 bv _ t1 t2,
      ih3 bv _ e1 e2]
  | eq h1 h2 ih1 ih2 =>
    exact fun bv => (LExpr.eq_congr (h1.typesAs _) (h2.typesAs _)).2 bv (ih1 bv) (ih2 bv)
end

/-- Evaluation of a term implies that of a renaming of it, when the store binds the renamed
names alike, to the same value. -/
private theorem eval_of {F : Fac} {σ : Store} {a b : CExpr} (h : FvRel R a b)
    (hσ : ∀ x y, R x y → σ x = σ y) {v : SemValue} (hv : Core.Expression.eval F σ a = some v) :
    Core.Expression.eval F σ b = some v := by
  obtain ⟨hd, τ, hτ, hg, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp hv
  have ha := h.annotate (ValStore.ann (T := Core.CoreLParams) σ) fun x y hr => by
    simp [ValStore.ann, hσ x y hr]
  have hτ' := ha.typesAs [] τ hτ
  refine (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mpr ⟨fun y hy => ?_, τ, hτ', hg, ?_⟩
  · rw [getVars_eq_freeVars_idents] at hy
    obtain ⟨⟨y', ty⟩, hy0, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x, hx, hm⟩ := h.symm.mem_freeVars _ _ hy0
    have hyx : σ y' = σ x := hx.elim (· ▸ rfl) fun hr => (hσ x y' hr).symm
    rw [hyx]
    exact hd x (by rw [getVars_eq_freeVars_idents]; exact List.mem_map.mpr ⟨_, hm, rfl⟩)
  · unfold LExpr.denoteEvalResult
    congr 1
    letI := F.model.allInhabited
    exact (ha.same (fun x y s hr => by
      simp [LocState.valuation, hσ x y hr]) .nil τ hτ hτ').symm

/-- **Renaming free variables to names the store binds alike keeps the value.** -/
theorem eval_eq {F : Fac} {σ : Store} {a b : CExpr} (h : FvRel R a b)
    (hσ : ∀ x y, R x y → σ x = σ y) : Core.Expression.eval F σ a = Core.Expression.eval F σ b :=
  Option.ext fun _ => ⟨eval_of h hσ, eval_of h.symm fun x y hr => (hσ y x hr).symm⟩

/-- A renaming keeps holding for a weaker relation. -/
theorem mono {R' : Core.CoreIdent → Core.CoreIdent → Prop} {a b : CExpr} (h : FvRel R a b)
    (hr : ∀ x y, R x y → R' x y) : FvRel R' a b := by
  induction h with
  | refl => exact .refl _
  | read h => exact .read (hr _ _ h)
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | abs _ ih => exact .abs ih
  | quant _ _ ih1 ih2 => exact .quant ih1 ih2
  | ite _ _ _ ih1 ih2 ih3 => exact .ite ih1 ih2 ih3
  | eq _ _ ih1 ih2 => exact .eq ih1 ih2

end FvRel

/-! ## Immutable variables as values -/

/-- Whether `n` is the name of an operator of the stamp literals (`stampLit`). -/
@[expose] def stampOpName (n : String) : Bool :=
  n == "$stamp.entry" || n == "$stamp.current" || n == "$stamp.label"

mutual
/-- Whether no operator of a Cortex expression is named like an operator of the stamp literals,
names a program cannot write. -/
@[expose] def LocExpr.noStampOp : LocExpr → Bool
  | .const _ _ | .bvar _ _ => true
  | .op _ o _ => !stampOpName o.name
  | .read _ l _ => Location.noStampOp l
  | .abs _ _ _ e => LocExpr.noStampOp e
  | .quant _ _ _ _ tr e => LocExpr.noStampOp tr && LocExpr.noStampOp e
  | .app _ f e => LocExpr.noStampOp f && LocExpr.noStampOp e
  | .ite _ c t e => LocExpr.noStampOp c && LocExpr.noStampOp t && LocExpr.noStampOp e
  | .eq _ a b => LocExpr.noStampOp a && LocExpr.noStampOp b
/-- Whether no operator of a location's expressions is named like an operator of the stamp
literals. -/
@[expose] def Location.noStampOp : Location → Bool
  | .var _ => true
  | .field r _ => LocExpr.noStampOp r
  | .elem a i => LocExpr.noStampOp a && LocExpr.noStampOp i
  | .stateAt e _ => LocExpr.noStampOp e
end

/-- A term that is not a stamp literal, and not an operator named `$stamp.label`: no application
of it is a stamp literal. -/
@[expose] def NoStampHead (E : CExpr) : Prop :=
  stampOf? E = none ∧ ∀ m o ty, E = .op m o ty → o.name ≠ "$stamp.label"

/-- Whether naming an application `f a` names its parts: `f` is not the read of a variable, or `a`
is not a stamp literal. -/
@[expose] def NameSplits (f a : CExpr) : Prop :=
  (∀ m x ann, f ≠ .read m x ann) ∨ stampOf? a = none

/-- An application of a term with no stamp head is not a stamp literal. -/
private theorem stampOf_app_of {f : CExpr} (h : NoStampHead f) (m : Core.ExpressionMetadata)
    (a : CExpr) : stampOf? (.app m f a) = none := by
  have h2 := h.2
  unfold stampOf?
  split
  all_goals simp_all only [ne_eq, LExpr.app.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
  exact fun hn => absurd hn.1 (h2 _ _ _ rfl)

/-- An application to an application has no stamp head. -/
private theorem noStampHead_app_app (m m' : Core.ExpressionMetadata) (f g b : CExpr) :
    NoStampHead (.app m f (.app m' g b)) :=
  ⟨by unfold stampOf?; split <;> simp_all, fun _ _ _ h => nomatch h⟩

/-- An application of an application has no stamp head. -/
private theorem noStampHead_app_of_app (m m' : Core.ExpressionMetadata) (f a b : CExpr) :
    NoStampHead (.app m (.app m' f a) b) :=
  ⟨by unfold stampOf?; split <;> simp_all, fun _ _ _ h => nomatch h⟩

/-- An application to arguments whose first one is an application has no stamp head. -/
private theorem noStampHead_mkApp (m : Core.ExpressionMetadata) (F : CExpr) (m' g b) :
    ∀ as : List CExpr, NoStampHead (LExpr.mkApp m F (.app m' g b :: as)) := by
  suffices h : ∀ (as : List CExpr) G, (∃ m₁ f₁ a₁, G = .app m₁ f₁ a₁) → ∀ a,
      NoStampHead (LExpr.mkApp m G (a :: as)) by
    intro as
    cases as with
    | nil => exact noStampHead_app_app m m' F g b
    | cons a as => exact h as _ ⟨_, _, _, rfl⟩ a
  intro as
  induction as with
  | nil => rintro G ⟨m₁, f₁, a₁, rfl⟩ a; exact noStampHead_app_of_app m m₁ f₁ a₁ a
  | cons a' as ih => rintro G ⟨m₁, f₁, a₁, rfl⟩ a; exact ih _ ⟨_, _, _, rfl⟩ a'

/-- An operator not named like an operator of the stamp literals has no stamp head. -/
private theorem noStampHead_op (m : Core.ExpressionMetadata) (o : Core.CoreIdent) (ty)
    (h : stampOpName o.name = false) : NoStampHead (.op m o ty) := by
  simp only [stampOpName, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  refine ⟨?_, fun _ _ _ he => ?_⟩
  · cases ty <;> simp [stampOf?, h]
  · cases he; exact h.2

mutual
/-- The elaboration that builds no redex of an expression with no operator named like an
operator of the stamp literals has no stamp head. -/
private theorem LocExpr.noStampHead_elabC (Γ isMut c st) : ∀ e : LocExpr,
    LocExpr.noStampOp e → NoStampHead (LocExpr.elabC Γ isMut false e c st)
  | .const _ _, _ => ⟨by simp [LocExpr.elabC, stampOf?], fun _ _ _ h => nomatch h⟩
  | .bvar _ _, _ => ⟨by simp [LocExpr.elabC, stampOf?], fun _ _ _ h => nomatch h⟩
  | .op m o ty, h => by
    simp only [LocExpr.elabC]
    split
    · exact noStampHead_mkApp _ _ _ _ _ _
    · simp only [LocExpr.noStampOp, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      exact noStampHead_op _ _ _ h
  | .read m l ty, h => Location.noStampHead_elabC Γ isMut c st m ty l h
  | .abs .., _ => ⟨by simp [LocExpr.elabC, stampOf?], fun _ _ _ h => nomatch h⟩
  | .quant .., _ => ⟨by simp [LocExpr.elabC, stampOf?], fun _ _ _ h => nomatch h⟩
  | .ite .., _ => ⟨by simp [LocExpr.elabC, stampOf?], fun _ _ _ h => nomatch h⟩
  | .eq .., _ => ⟨by simp [LocExpr.elabC, stampOf?], fun _ _ _ h => nomatch h⟩
  | .app m f a, h => by
    simp only [LocExpr.noStampOp, Bool.and_eq_true] at h
    exact ⟨stampOf_app_of (LocExpr.noStampHead_elabC Γ isMut c st f h.1) m _,
      fun _ _ _ h => nomatch h⟩
/-- The elaboration of a read, as `LocExpr.noStampHead_elabC`. -/
private theorem Location.noStampHead_elabC (Γ isMut c st m ty) : ∀ l : Location,
    Location.noStampOp l → NoStampHead (Location.elabC Γ isMut false m ty l c st)
  | .var x, _ => by
    simp only [Location.elabC]
    split
    · exact ⟨by simp [stampOf?], fun _ _ _ h => nomatch h⟩
    · exact ⟨by simp [stampOf?], fun _ _ _ h => nomatch h⟩
  | .field r f, _ => by
    simp only [Location.elabC]
    split
    · exact noStampHead_app_of_app _ _ _ _ _
    · exact noStampHead_app_of_app _ _ _ _ _
  | .elem a i, _ => by
    simp only [Location.elabC]
    split
    · exact noStampHead_app_of_app _ _ _ _ _
    · exact noStampHead_app_of_app _ _ _ _ _
  | .stateAt e t, h => LocExpr.noStampHead_elabC Γ isMut c (some t) e h
end

/-- `E'` is `E` with values `x` of variables `x` with `isMut x = false` replaced by reads
`x̂ t` of the stamp-dependent `x` at stamp literals: the elaboration of an expression whose
immutable variables are values, against the elaboration with every variable mutable. -/
inductive Imm (isMut : Core.CoreIdent → Bool) : CExpr → CExpr → Prop
  | refl (e : CExpr) : Imm isMut e e
  | var {m x A t} : isMut x = false →
      Imm isMut (.read m x A) (.app m (.read m x (A.map hatTy)) (stampLit t))
  | app {m f f' a a'} : Imm isMut f f' → Imm isMut a a' → NameSplits f a → NameSplits f' a' →
      Imm isMut (.app m f a) (.app m f' a')
  | abs {m n ty b b'} : Imm isMut b b' → Imm isMut (.abs m n ty b) (.abs m n ty b')
  | quant {m k n ty tr tr' b b'} : Imm isMut tr tr' → Imm isMut b b' →
      Imm isMut (.quant m k n ty tr b) (.quant m k n ty tr' b')
  | ite {m c c' t t' e e'} : Imm isMut c c' → Imm isMut t t' → Imm isMut e e' →
      Imm isMut (.ite m c t e) (.ite m c' t' e')
  | eq {m a a' b b'} : Imm isMut a a' → Imm isMut b b' → Imm isMut (.eq m a b) (.eq m a' b')

/-- Naming an application that splits names its parts. -/
private theorem name_app_split {f a : CExpr} (h : NameSplits f a) (m : Core.ExpressionMetadata) :
    name (.app m f a) = .app m (name f) (name a) := by
  rcases h with h | h
  · cases f <;> first | rfl | exact absurd rfl (h _ _ _)
  · cases f <;> simp [name, h]

/-- The reads of the parts of an application that splits are reads of the application. -/
private theorem stampReads_app_split {f a : CExpr} (h : NameSplits f a)
    (m : Core.ExpressionMetadata) :
    TypeCheck.stampReads f ⊆ TypeCheck.stampReads (.app m f a) ∧
      TypeCheck.stampReads a ⊆ TypeCheck.stampReads (.app m f a) := by
  by_cases hf : ∃ m' x ann, f = .read m' x ann
  · obtain ⟨m', x, ann, rfl⟩ := hf
    have hs : stampOf? a = none := h.resolve_left fun hn => hn _ _ _ rfl
    simp [TypeCheck.stampReads, hs]
  · have he : TypeCheck.stampReads (.app m f a) =
        TypeCheck.stampReads f ++ TypeCheck.stampReads a := by
      cases f <;> first | exact absurd ⟨_, _, _, rfl⟩ hf | rfl
    rw [he]; exact ⟨List.subset_append_left _ _, List.subset_append_right _ _⟩

/-- Related applications of non-reads. -/
private theorem Imm.appN {isMut} {m : Core.ExpressionMetadata} {f f' a a' : CExpr}
    (h1 : Imm isMut f f') (h2 : Imm isMut a a') (hn : ∀ m x ann, f ≠ .read m x ann)
    (hn' : ∀ m x ann, f' ≠ .read m x ann) : Imm isMut (.app m f a) (.app m f' a') :=
  .app h1 h2 (.inl hn) (.inl hn')

/-- **Naming related elaborations renames reads**: the named terms differ only in reads of
immutable variables `x`, read as `x` on the left and as `t.ident x` on the right, for a read
`(t, x)` of the right. -/
theorem Imm.name {isMut} {E E' : CExpr} (h : Imm isMut E E') :
    FvRel (fun x y => isMut x = false ∧ ∃ t, y = t.ident x ∧ (t, x) ∈ TypeCheck.stampReads E')
      (Sem.name E) (Sem.name E') := by
  induction h with
  | refl => exact .refl _
  | @var m x A t hx =>
    have hA : (A.map hatTy).map unhatTy = A := by cases A <;> rfl
    simp only [Sem.name, stampOf_stampLit, hA]
    exact .read ⟨hx, t, rfl, by simp [TypeCheck.stampReads, stampOf_stampLit]⟩
  | @app m f f' a a' _ _ hs hs' ih1 ih2 =>
    rw [name_app_split hs, name_app_split hs']
    obtain ⟨s1, s2⟩ := stampReads_app_split hs' m
    exact .app (ih1.mono fun _ _ ⟨hx, t, e, hm⟩ => ⟨hx, t, e, s1 hm⟩)
      (ih2.mono fun _ _ ⟨hx, t, e, hm⟩ => ⟨hx, t, e, s2 hm⟩)
  | abs _ ih => exact .abs (ih.mono fun _ _ ⟨hx, t, e, hm⟩ => ⟨hx, t, e, by
      simpa [TypeCheck.stampReads] using hm⟩)
  | quant _ _ ih1 ih2 =>
    exact .quant (ih1.mono fun _ _ ⟨hx, t, e, hm⟩ => ⟨hx, t, e, by simp [TypeCheck.stampReads, hm]⟩)
      (ih2.mono fun _ _ ⟨hx, t, e, hm⟩ => ⟨hx, t, e, by simp [TypeCheck.stampReads, hm]⟩)
  | ite _ _ _ ih1 ih2 ih3 =>
    exact .ite (ih1.mono fun _ _ ⟨hx, t, e, hm⟩ => ⟨hx, t, e, by simp [TypeCheck.stampReads, hm]⟩)
      (ih2.mono fun _ _ ⟨hx, t, e, hm⟩ => ⟨hx, t, e, by simp [TypeCheck.stampReads, hm]⟩)
      (ih3.mono fun _ _ ⟨hx, t, e, hm⟩ => ⟨hx, t, e, by simp [TypeCheck.stampReads, hm]⟩)
  | eq _ _ ih1 ih2 =>
    exact .eq (ih1.mono fun _ _ ⟨hx, t, e, hm⟩ => ⟨hx, t, e, by simp [TypeCheck.stampReads, hm]⟩)
      (ih2.mono fun _ _ ⟨hx, t, e, hm⟩ => ⟨hx, t, e, by simp [TypeCheck.stampReads, hm]⟩)

/-- Guarding two bodies alike (`guardObj`) keeps them in `Imm`. -/
private theorem Imm.guardObj {isMut : Core.CoreIdent → Bool} {b b' : CExpr}
    (hb : Imm isMut b b') (Γ : UnorderedProgram) (ty : Option LMonoTy)
    (k : Lambda.QuantifierKind) (h o : CExpr) :
    Imm isMut (guardObj Γ ty k h o b) (guardObj Γ ty k h o b') := by
  have hs : ∀ (f a : CExpr), (∀ m x ann, f ≠ .read m x ann) → NameSplits f a := fun _ _ => .inl
  unfold Sem.guardObj
  split
  · cases k <;> exact .app (.app (.refl _) (.refl _) (hs _ _ nofun) (hs _ _ nofun)) hb
      (hs _ _ nofun) (hs _ _ nofun)
  · exact hb

/-- Guarding two bodies alike by the range of their binder (`guardRangeAt`) keeps them in `Imm`. -/
private theorem Imm.guardRangeAt {isMut : Core.CoreIdent → Bool} {b b' : CExpr}
    (hb : Imm isMut b b') (Γ : UnorderedProgram) (ty : Option LMonoTy)
    (k : Lambda.QuantifierKind) (h : CExpr) :
    Imm isMut (Sem.guardRangeAt Γ ty k h b) (Sem.guardRangeAt Γ ty k h b') := by
  have hs : ∀ (f a : CExpr), (∀ m x ann, f ≠ .read m x ann) → NameSplits f a := fun _ _ => .inl
  unfold Sem.guardRangeAt
  cases Sem.rangeAt Γ ty h with
  | none => exact hb
  | some g =>
    cases k <;> exact .app (.app (.refl _) (.refl _) (hs _ _ nofun) (hs _ _ nofun)) hb
      (hs _ _ nofun) (hs _ _ nofun)

mutual
/-- **The elaboration under `isMut` against the all-mutable one**: at a literal stamp, they
differ only in the values of the variables `x` with `isMut x = false`, which the all-mutable
elaboration reads as `x̂ t`. -/
theorem LocExpr.imm_elabC (Γ : UnorderedProgram) (isMut : Core.CoreIdent → Bool) :
    ∀ (e : LocExpr) (c : List Bool) (t : StateLabel), LocExpr.noStampOp e →
    Imm isMut (LocExpr.elabC Γ isMut false e c (some t))
      (LocExpr.elabC Γ (fun _ => true) false e c (some t))
  | .const _ _, _, _, _ | .bvar _ _, _, _, _ | .op .., _, _, _ => .refl _
  | .read m l ty, c, t, h => Location.imm_elabC Γ isMut m ty l c t h
  | .abs _ _ _ e, c, t, h => .abs (LocExpr.imm_elabC Γ isMut e _ t h)
  | .quant _ _ _ _ tr e, c, t, h => by
    simp only [LocExpr.noStampOp, Bool.and_eq_true] at h
    exact .quant (LocExpr.imm_elabC Γ isMut tr _ t h.1)
      (((LocExpr.imm_elabC Γ isMut e _ t h.2).guardRangeAt ..).guardObj ..)
  | .app _ f e, c, t, h => by
    simp only [LocExpr.noStampOp, Bool.and_eq_true] at h
    exact .app (LocExpr.imm_elabC Γ isMut f c t h.1) (LocExpr.imm_elabC Γ isMut e c t h.2)
      (.inr (LocExpr.noStampHead_elabC Γ isMut c _ e h.2).1)
      (.inr (LocExpr.noStampHead_elabC Γ _ c _ e h.2).1)
  | .ite _ a b e, c, t, h => by
    simp only [LocExpr.noStampOp, Bool.and_eq_true] at h
    exact .ite (LocExpr.imm_elabC Γ isMut a c t h.1.1) (LocExpr.imm_elabC Γ isMut b c t h.1.2)
      (LocExpr.imm_elabC Γ isMut e c t h.2)
  | .eq _ a b, c, t, h => by
    simp only [LocExpr.noStampOp, Bool.and_eq_true] at h
    exact .eq (LocExpr.imm_elabC Γ isMut a c t h.1) (LocExpr.imm_elabC Γ isMut b c t h.2)
/-- The elaboration of a read, as `LocExpr.imm_elabC`. -/
theorem Location.imm_elabC (Γ : UnorderedProgram) (isMut : Core.CoreIdent → Bool) (m ty) :
    ∀ (l : Location) (c : List Bool) (t : StateLabel), Location.noStampOp l →
    Imm isMut (Location.elabC Γ isMut false m ty l c (some t))
      (Location.elabC Γ (fun _ => true) false m ty l c (some t))
  | .var x, c, t, _ => by
    cases hx : isMut x
    · simp only [Location.elabC, hx, Bool.false_eq_true, ite_false, ite_true, ← Option.map_map]
      exact .var hx
    · simp only [Location.elabC, hx, ite_true]; exact .refl _
  | .field r f, c, t, h => by
    have ih := LocExpr.imm_elabC Γ isMut r c t h
    simp only [Location.elabC]
    split
    · simp only [readT, apiCall, LExpr.mkApp]
      exact .appN (.appN (.appN (.refl _) (.refl _) nofun nofun) ih nofun nofun) (.refl _) nofun
        nofun
    · exact .appN (.refl _) ih nofun nofun
  | .elem a i, c, t, h => by
    simp only [Location.noStampOp, Bool.and_eq_true] at h
    have iha := LocExpr.imm_elabC Γ isMut a c t h.1
    have ihi := LocExpr.imm_elabC Γ isMut i c t h.2
    simp only [Location.elabC]
    split
    · simp only [elemAtT, selectT, readT, apiCall, LExpr.mkApp]
      exact .appN (.appN (.refl _) (.appN (.appN (.appN (.refl _) (.refl _) nofun nofun) iha nofun
        nofun) (.refl _) nofun nofun) nofun nofun) ihi nofun nofun
    · exact .app (.refl _) (.app iha ihi (.inr (LocExpr.noStampHead_elabC Γ isMut c _ i h.2).1)
        (.inr (LocExpr.noStampHead_elabC Γ _ c _ i h.2).1)) (.inl nofun) (.inl nofun)
  | .stateAt e t', c, _, h => LocExpr.imm_elabC Γ isMut e c t' h
end

/-- **Immutable variables as values, for whole annotations** (plan step 16): elaborating the
variables `x` with `isMut x = false` as values instead of stamp-dependent reads keeps the value
of the named normal form of an annotation `e`, when each such `x` that the annotation reads at a
stamp `t` (`TypeCheck.annotReads`) has the same value at `t` as now.

Premises: `e` has no binder whose type erases to `$Stamp` (`noStampBinder`), and no operator
named like an operator of the stamp literals (`noStampOp`). -/
theorem ceval_isMut_elabAnnot (Γ : UnorderedProgram) (F : Fac) (σ : Store)
    (isMut : Core.CoreIdent → Bool) (e : LocExpr) (h : LocExpr.noStampBinder Γ e)
    (hop : LocExpr.noStampOp e)
    (hσ : ∀ t x, isMut x = false → (t, x) ∈ TypeCheck.annotReads Γ e → σ (t.ident x) = σ x) :
    Core.Expression.eval F σ (name (norm (LocExpr.elabAnnot Γ isMut e))) =
      Core.Expression.eval F σ (name (norm (LocExpr.elabAnnot Γ (fun _ => true) e))) := by
  rw [norm_elabAnnot _ _ _ h, norm_elabAnnot _ _ _ h]
  refine FvRel.eval_eq (LocExpr.imm_elabC Γ isMut e [] .current hop).name ?_
  rintro x y ⟨hx, t, rfl, ht⟩
  exact (hσ t x hx (by rwa [TypeCheck.annotReads, norm_elabAnnot _ _ _ h])).symm

/-! ## Typing of the elaborations -/

/-- A function of no type arguments and no inputs whose output has no type variable has a
well-formed signature. -/
private theorem elabFunc_sigWF (n : String) (t : LMonoTy) (h : t.freeVars = []) :
    LFuncSigWF (TypeCheck.elabFunc n [] [] t) :=
  ⟨List.nodup_nil, nofun, fun _ hm => (nomatch hm),
    by show t.freeVars ⊆ []; simp [h]⟩

/-- Declaring functions of well-formed signatures keeps `FactorySigWF`. -/
private theorem sigWF_foldl_add : ∀ (fs : List (LFunc Core.CoreLParams)) (C : TypeCheck.Ctx),
    FactorySigWF C.functions → (∀ f ∈ fs, LFuncSigWF f) →
    FactorySigWF (fs.foldl (fun C f => C.addFactoryFunction f) C).functions
  | [], _, h, _ => h
  | f :: fs, C, h, hf => sigWF_foldl_add fs _
    (factorySigWF_addFactoryFunction C f h (hf f (.head _))) fun g hg => hf g (.tail _ hg)

/-- The type environment in which `TypeCheck.typeElab` types the term `t`: the heap at `T Heap`
and each free variable `x` of `elabTerm t` that `tys` types at `T (tys x)`. -/
private def elabEnv (tys : TypeCheck.Tys) (t : CExpr) : TypeCheck.Env :=
  TypeCheck.envOf ((heapIdent, hatTy heapTy) ::
    (Imperative.HasFvars.getFvars (P := Core.Expression) (TypeCheck.elabTerm t)).filterMap
      fun x => (tys[x.name]?).map fun ty => (x, hatTy ty))

/-- The resolver's typed elaboration `et` of a term `t` that `TypeCheck.typeElab` accepts is the
output of `LExpr.resolve` in a context of functions of well-formed signatures, from the type
environment `elabEnv tys t`, well formed and with its aliases resolved, when the context's
function signatures are well formed and the field types, the element types and the variable
types are closed. -/
private theorem typeElab_resolve {prog : UnorderedProgram} {C : TypeCheck.Ctx}
    {tys : TypeCheck.Tys} {e : Expr} {t : CExpr} {et : LExprTM Core.CoreLParams}
    (het : TypeCheck.typeElab prog C tys e t = .ok et)
    (hC : FactorySigWF C.functions)
    (hfld : ∀ r d, prog.findField? r = some d → (fieldMonoTy prog d).freeVars = [])
    (hel : ∀ t ∈ TypeCheck.elemAnnots e, (eraseMono prog t).freeVars = [])
    (htys : ∀ (x : String) (t : LMonoTy), tys[x]? = some t → t.freeVars = []) :
    ∃ (C' : TypeCheck.Ctx) (Env' : TypeCheck.Env),
      LExpr.resolve C' (elabEnv tys t) (TypeCheck.elabTerm t) = .ok (et, Env') ∧
        LExpr.TEnvWF (T := Core.CoreLParams) (elabEnv tys t) ∧ FactorySigWF C'.functions ∧
        (elabEnv tys t).context.AliasesResolved := by
  unfold TypeCheck.typeElab at het
  simp only [Except.bind_is_ok] at het
  obtain ⟨⟨et', Env'⟩, hres, hpe⟩ := het
  cases Except.pure_is_ok.1 hpe
  refine ⟨_, Env', Except.mapError_ok_h' hres, ?_, ?_, ?_⟩
  · refine TypeCheck.envOf_TEnvWF fun p hp => ?_
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hp
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hx
      simp [hatTy, LMonoTy.arrow, LMonoTy.freeVars, LMonoTys.freeVars, stampTy,
        htys _ _ ht]
  · refine sigWF_foldl_add _ _ hC fun f hf => ?_
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨r, -, hr⟩ := List.mem_filterMap.1 hf
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hr
      exact elabFunc_sigWF _ _
        (by simp [fieldTy, LMonoTy.freeVars, LMonoTys.freeVars, hfld r d hd])
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hf
      exact elabFunc_sigWF _ _ (by
        simp [fieldTy, elemMapTy, LMonoTy.freeVars, LMonoTys.freeVars,
          hel t (List.mem_eraseDups.1 ht)])
  · intro a ha
    simp [elabEnv, TypeCheck.envOf, TEnv.addInNewestContext, TEnv.pushEmptyContext,
      TEnv.updateContext, TEnv.context, TEnv.default] at ha

/-- If the annotation check of `annotCheck` accepts the check `e`, the resolver's typed
elaboration of `e` is well typed in the empty context at its inferred type, and that type
unifies with `M Bool`. The premises ask that the context's function signatures are
well formed and that the field types, the element types and the variable types are
closed. -/
theorem annotCheck_HasTypeA {prog : UnorderedProgram} {C : TypeCheck.Ctx}
    {tys : TypeCheck.Tys} {pos : String} {e : Expr}
    (h : TypeCheck.annotCheck prog C tys pos e = .ok ())
    (hC : FactorySigWF C.functions)
    (hfld : ∀ r d, prog.findField? r = some d → (fieldMonoTy prog d).freeVars = [])
    (hel : ∀ t ∈ TypeCheck.elemAnnots e, (eraseMono prog t).freeVars = [])
    (htys : ∀ (x : String) (t : LMonoTy), tys[x]? = some t → t.freeVars = []) :
    ∃ et, TypeCheck.typeElab prog C tys e (LocExpr.elabM prog (fun _ => true) e) = .ok et ∧
      LExpr.HasTypeA [] et.unresolved et.toLMonoTy ∧
      (Constraints.unify [(et.toLMonoTy, TypeCheck.mBoolTy)]
        (TEnv.default : TypeCheck.Env).stateSubstInfo).isOk := by
  unfold TypeCheck.annotCheck at h
  obtain ⟨et, het, h⟩ := (Except.bind_is_ok _ _ _).1 h
  have het := Except.mapError_ok_h' het
  obtain ⟨_, _, hres, hwf, hfwf, hal⟩ := typeElab_resolve het hC hfld hel htys
  refine ⟨et, het, resolve_HasTypeA _ _ _ _ _ hres hwf hfwf hal, ?_⟩
  dsimp only at h
  split at h
  · assumption
  · cases h

/-- A resolved term whose type unifies with `M Bool` is well typed at `M Bool` under a
substitution that absorbs the resolver's final one. -/
private theorem resolve_mBool {C' : TypeCheck.Ctx} {env Env' : TypeCheck.Env} {t : CExpr}
    {et : LExprTM Core.CoreLParams} (hres : LExpr.resolve C' env t = .ok (et, Env'))
    (hwf : LExpr.TEnvWF (T := Core.CoreLParams) env) (hfwf : FactorySigWF C'.functions)
    (hal : env.context.AliasesResolved)
    (hu : (Constraints.unify [(et.toLMonoTy, TypeCheck.mBoolTy)]
      (TEnv.default : TypeCheck.Env).stateSubstInfo).isOk) :
    ∃ S, Subst.absorbs S Env'.stateSubstInfo.subst ∧
      LExpr.HasTypeA [] (LExpr.applySubstT et S).unresolved TypeCheck.mBoolTy := by
  cases hS1 : Constraints.unify [(et.toLMonoTy, TypeCheck.mBoolTy)]
      (TEnv.default : TypeCheck.Env).stateSubstInfo with
  | error => rw [hS1] at hu; cases hu
  | ok S1 =>
    have hb : LMonoTy.subst S1.subst et.toLMonoTy = TypeCheck.mBoolTy := by
      rw [Constraints.unify_sound _ _ _ hS1 _ (.head _), LMonoTy.subst_ground _ _ rfl]
    have hidem : LExpr.applySubstT et Env'.stateSubstInfo.subst = et := by
      obtain ⟨-, etAux, -, h_et, -⟩ := LExpr.resolve_resolveAux_init _ _ _ _ _ hres
      rw [← h_et, LExpr.applySubstT_absorbs _ _
        (Subst.absorbs_refl _ Env'.stateSubstInfo.isWF)]
    have hcomp : ∀ m, LMonoTy.subst (Subst.renameAfter Env'.stateSubstInfo.subst S1.subst) m =
        LMonoTy.subst S1.subst (LMonoTy.subst Env'.stateSubstInfo.subst m) := fun m =>
      (LMonoTy.subst_subst_of_pointwise _ _ _ m fun x _ => by
        have hf := Strata.Util.HMaps.find?_append
          (Strata.Util.HMaps.mapValues (LMonoTy.subst S1.subst) Env'.stateSubstInfo.subst)
          S1.subst x
        rw [Strata.Util.HMaps.find?_mapValues] at hf
        cases hS : Strata.Util.HMaps.find? Env'.stateSubstInfo.subst x with
        | none =>
          rw [hS] at hf
          rw [LMonoTy.subst_ftvar_of_none hS]
          exact LMonoTy.subst_ftvar_congr x hf.symm
        | some t =>
          rw [hS] at hf
          rw [LMonoTy.subst_ftvar_of_some hS, Subst.renameAfter, LMonoTy.subst_ftvar_of_some hf]).symm
    have habs : Subst.absorbs (Subst.renameAfter Env'.stateSubstInfo.subst S1.subst)
        Env'.stateSubstInfo.subst := fun a t ha => by
      rw [hcomp, hcomp, LMonoTy.subst_idempotent_value _ _ _ ha Env'.stateSubstInfo.isWF,
        LMonoTy.subst_ftvar_of_some ha]
    refine ⟨_, habs, ?_⟩
    have hty := resolve_HasTypeA_subst _ _ _ _ _ hres hwf hfwf hal _ habs
    rwa [LExpr.applySubstT_toLMonoTy, hcomp, ← LExpr.applySubstT_toLMonoTy, hidem, hb] at hty

/-- **A check types at exactly `M Bool`.** If the annotation check of `annotCheck` accepts the
check `e`, some substitution of the type variables of the resolver's typed elaboration of `e`
makes it well typed (`HasTypeA`) in the empty context at the type `M Bool`. The premises are
those of `annotCheck_HasTypeA`. -/
theorem annotCheck_HasTypeA_mBool {prog : UnorderedProgram} {C : TypeCheck.Ctx}
    {tys : TypeCheck.Tys} {pos : String} {e : Expr}
    (h : TypeCheck.annotCheck prog C tys pos e = .ok ())
    (hC : FactorySigWF C.functions)
    (hfld : ∀ r d, prog.findField? r = some d → (fieldMonoTy prog d).freeVars = [])
    (hel : ∀ t ∈ TypeCheck.elemAnnots e, (eraseMono prog t).freeVars = [])
    (htys : ∀ (x : String) (t : LMonoTy), tys[x]? = some t → t.freeVars = []) :
    ∃ et S, TypeCheck.typeElab prog C tys e (LocExpr.elabM prog (fun _ => true) e) = .ok et ∧
      LExpr.HasTypeA [] (LExpr.applySubstT et S).unresolved TypeCheck.mBoolTy := by
  unfold TypeCheck.annotCheck at h
  obtain ⟨et, het, h⟩ := (Except.bind_is_ok _ _ _).1 h
  have het := Except.mapError_ok_h' het
  obtain ⟨_, _, hres, hwf, hfwf, hal⟩ := typeElab_resolve het hC hfld hel htys
  dsimp only at h
  split at h
  case isFalse => cases h
  obtain ⟨S, -, hS⟩ := resolve_mBool hres hwf hfwf hal ‹_›
  exact ⟨et, S, het, hS⟩

/-! ## The meaning term of a check is well typed -/

/-- `TypeCheck.elabTerm` changes only the annotations of free variables: it keeps the term up to
them, its variables, and ground annotations. -/
private theorem elabTerm_erase : ∀ t : CExpr,
    (TypeCheck.elabTerm t).eraseFvarTys = t.eraseFvarTys ∧
      LExpr.LExpr.getVars (TypeCheck.elabTerm t) = LExpr.LExpr.getVars t ∧
      (t.AnnotsGround [] → (TypeCheck.elabTerm t).AnnotsGround [])
  | .const .. | .bvar .. | .op .. => by simp [TypeCheck.elabTerm]
  | .read .. => by simp [TypeCheck.elabTerm, LExpr.eraseFvarTys, LExpr.AnnotsGround]
  | .abs m n ty b => by
    obtain ⟨h1, h2, h3⟩ := elabTerm_erase b
    simp_all [TypeCheck.elabTerm, LExpr.eraseFvarTys, LExpr.AnnotsGround]
  | .quant m k n ty tr b => by
    obtain ⟨h1, h2, h3⟩ := elabTerm_erase tr
    obtain ⟨h4, h5, h6⟩ := elabTerm_erase b
    simp_all [TypeCheck.elabTerm, LExpr.eraseFvarTys, LExpr.AnnotsGround]
  | .app m f a => by
    obtain ⟨h1, h2, h3⟩ := elabTerm_erase f
    obtain ⟨h4, h5, h6⟩ := elabTerm_erase a
    simp_all [TypeCheck.elabTerm, LExpr.eraseFvarTys, LExpr.AnnotsGround]
  | .ite m c a b => by
    obtain ⟨h1, h2, h3⟩ := elabTerm_erase c
    obtain ⟨h4, h5, h6⟩ := elabTerm_erase a
    obtain ⟨h7, h8, h9⟩ := elabTerm_erase b
    simp_all [TypeCheck.elabTerm, LExpr.eraseFvarTys, LExpr.AnnotsGround]
  | .eq m a b => by
    obtain ⟨h1, h2, h3⟩ := elabTerm_erase a
    obtain ⟨h4, h5, h6⟩ := elabTerm_erase b
    simp_all [TypeCheck.elabTerm, LExpr.eraseFvarTys, LExpr.AnnotsGround]

/-- A term equal to a well-typed `e1` up to the annotations of free variables is well typed at
the same type once annotated with `A`, when `A` gives each free variable of `e1` its
annotation there. -/
private theorem hasTypeA_annotate_of_erase (A : Core.CoreIdent → Option LMonoTy) :
    ∀ {Δ : List LMonoTy} {e1 : CExpr} {τ : LMonoTy}, e1.HasTypeA Δ τ → ∀ e2 : CExpr,
      e1.eraseFvarTys = e2.eraseFvarTys →
      (∀ x a, (x, some a) ∈ e1.freeVars → A x = some a) → (e2.annotateFvars A).HasTypeA Δ τ := by
  intro Δ e1 τ h
  induction h with
  | const hw =>
    intro e2 he _; cases e2 <;> simp only [LExpr.eraseFvarTys, LExpr.const.injEq, reduceCtorEq] at he; obtain ⟨rfl, rfl⟩ := he
    rw [LExpr.annotateFvars_const]; exact .const hw
  | op =>
    intro e2 he _; cases e2 <;> simp only [LExpr.eraseFvarTys, LExpr.op.injEq, reduceCtorEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    rw [LExpr.annotateFvars_op]; exact .op
  | read hc =>
    intro e2 he hA; cases e2 <;> simp only [LExpr.eraseFvarTys, LExpr.read.injEq, and_true, reduceCtorEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hA
    rw [LExpr.annotateFvars_read_identifier, hA _ _ ⟨rfl, rfl⟩]
    exact .read (by simp [LocShape.children])
  | bvar hl =>
    intro e2 he _; cases e2 <;> simp only [LExpr.eraseFvarTys, LExpr.bvar.injEq, reduceCtorEq] at he; obtain ⟨rfl, rfl⟩ := he
    rw [LExpr.annotateFvars_bvar]; exact .bvar hl
  | abs _ ih =>
    intro e2 he hA; cases e2 <;> simp only [LExpr.eraseFvarTys, LExpr.abs.injEq, reduceCtorEq] at he; obtain ⟨rfl, rfl, rfl, hb⟩ := he
    rw [LExpr.annotateFvars_abs]; exact .abs (ih _ hb (by simpa using hA))
  | quant _ _ ih1 ih2 =>
    intro e2 he hA; cases e2 <;> simp only [LExpr.eraseFvarTys, LExpr.quant.injEq, reduceCtorEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, h1, h2⟩ := he
    rw [LExpr.annotateFvars_quant]
    exact .quant (ih1 _ h1 fun x a h => hA x a (by simp [h]))
      (ih2 _ h2 fun x a h => hA x a (by simp [h]))
  | app _ _ ih1 ih2 =>
    intro e2 he hA; cases e2 <;> simp only [LExpr.eraseFvarTys, LExpr.app.injEq, reduceCtorEq] at he; obtain ⟨rfl, h1, h2⟩ := he
    rw [LExpr.annotateFvars_app]
    exact .app (ih1 _ h1 fun x a h => hA x a (by simp [h]))
      (ih2 _ h2 fun x a h => hA x a (by simp [h]))
  | ite _ _ _ ih1 ih2 ih3 =>
    intro e2 he hA; cases e2 <;> simp only [LExpr.eraseFvarTys, LExpr.ite.injEq, reduceCtorEq] at he; obtain ⟨rfl, h1, h2, h3⟩ := he
    rw [LExpr.annotateFvars_ite]
    exact .ite (ih1 _ h1 fun x a h => hA x a (by simp [h]))
      (ih2 _ h2 fun x a h => hA x a (by simp [h])) (ih3 _ h3 fun x a h => hA x a (by simp [h]))
  | eq _ _ ih1 ih2 =>
    intro e2 he hA; cases e2 <;> simp only [LExpr.eraseFvarTys, LExpr.eq.injEq, reduceCtorEq] at he; obtain ⟨rfl, h1, h2⟩ := he
    rw [LExpr.annotateFvars_eq]
    exact .eq (ih1 _ h1 fun x a h => hA x a (by simp [h]))
      (ih2 _ h2 fun x a h => hA x a (by simp [h]))

/-- Every type resolves to itself without aliases. -/
private theorem sourceTyResolves_nil : ∀ t : LMonoTy, SourceTyResolves [] t t
  | .ftvar _ => .ftvar
  | .bitvec _ => .bitvec
  | .tcons _ args => .tcons (sourceTysResolve_nil args) rfl
where sourceTysResolve_nil : ∀ ts : List LMonoTy, SourceTysResolve [] ts ts
  | [] => .nil
  | t :: ts => .cons (sourceTyResolves_nil t) (sourceTysResolve_nil ts)

/-- The variables the environment `TypeCheck.envOf G` declares are those of `G`, at their
monomorphic types. -/
private theorem envOf_find {G : TypeCheck.Gamma} {x : Core.CoreIdent} {s : LTy}
    (h : (TypeCheck.envOf G).context.types.find? x = some s) :
    ∃ t, (x, t) ∈ G ∧ s = .forAll [] t := by
  simp only [TypeCheck.envOf, TEnv.addInNewestContext, TEnv.pushEmptyContext,
      TEnv.updateContext, TEnv.context, TEnv.default] at h
  rw [show Strata.Util.HMaps.push [] Strata.Util.HMap.empty = [Strata.Util.HMap.empty] from rfl,
    Strata.Util.HMaps.find?_addInNewest, Strata.Util.HMap.find?_empty, Option.none_or,
    Strata.Util.HMaps.find?_nil, Option.or_none, Strata.Util.HMap.find?_ofList_findSome?] at h
  obtain ⟨p, hp, hq⟩ := List.exists_of_findSome?_eq_some h
  split at hq
  · cases hq
    obtain ⟨⟨y, t⟩, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact ⟨t, beq_iff_eq.1 ‹_› ▸ hy, rfl⟩
  · cases hq

/-- **The meaning term of a check is well typed at `Bool`.** If the annotation check of
`annotCheck` accepts the check `e`, the normal form of `elabAnnot e`, its free variables
annotated `$Stamp → A` for the sort `A` that `ann` gives them (`hatAnn`), is well typed
(`HasTypeA`) in the empty context at `Bool`: it is the term whose denotation
`ceval_denote_elabAnnot` gives as the value of `e`.

Premises: those of `annotCheck_HasTypeA`; every operator and binder of the elaboration
`elabM e` is annotated with a closed type (`AnnotsGround`, `hg`); `ann` gives
the heap its sort `Heap` (`hheap`) and each variable `x` of the elaboration that `tys` types
the type `tys x` (`hvar`). -/
theorem annotCheck_HasTypeA_elabAnnot {prog : UnorderedProgram} {C : TypeCheck.Ctx}
    {tys : TypeCheck.Tys} {pos : String} {e : Expr}
    (h : TypeCheck.annotCheck prog C tys pos e = .ok ())
    (hC : FactorySigWF C.functions)
    (hfld : ∀ r d, prog.findField? r = some d → (fieldMonoTy prog d).freeVars = [])
    (hel : ∀ t ∈ TypeCheck.elemAnnots e, (eraseMono prog t).freeVars = [])
    (htys : ∀ (x : String) (t : LMonoTy), tys[x]? = some t → t.freeVars = [])
    (hg : (LocExpr.elabM prog (fun _ => true) e).AnnotsGround [])
    {ann : Core.CoreIdent → Option LMonoTy} (hheap : ann heapIdent = some heapTy)
    (hvar : ∀ x ty, x ∈ LExpr.LExpr.getVars (LocExpr.elabM prog (fun _ => true) e) →
      tys[x.name]? = some ty → ann x = some ty) :
    ((norm (LocExpr.elabAnnot prog (fun _ => true) e)).annotateFvars (hatAnn ann)).HasTypeA []
      .bool := by
  unfold TypeCheck.annotCheck at h
  obtain ⟨et, het, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨_, Env', hres, hwf, hfwf, hal⟩ :=
    typeElab_resolve (Except.mapError_ok_h' het) hC hfld hel htys
  dsimp only at h
  split at h
  case isFalse => cases h
  obtain ⟨S, habs, hty⟩ := resolve_mBool hres hwf hfwf hal ‹_›
  obtain ⟨he1, he2, he3⟩ := elabTerm_erase _
  have herase := LExpr.resolve_unresolved_eraseFvarTys hres hwf hfwf (he3 hg) S habs
  have hmono : MonoScope (elabEnv tys (LocExpr.elabM prog (fun _ => true) e)).context :=
    by unfold MonoScope; intro z tz hz; obtain ⟨_, -, rfl⟩ := envOf_find hz; rfl
  have hA : ∀ x a, (x, some a) ∈ (LExpr.applySubstT et S).unresolved.freeVars →
      hatAnn ann x = some a := fun x a hm => by
    obtain ⟨ty, hty, rfl⟩ := resolve_fvarAnnots_agree _ _ _ _ _ hres hwf hfwf hmono S habs x a hm
    obtain ⟨sch, hsch⟩ := resolve_fvar_declared _ _ _ _ _ hres S hm
    obtain ⟨t, ht, rfl⟩ := envOf_find hsch
    rw [TContext.resolveTypes_find? hsch, SourceTyResolves.unique
      (TContext.resolveTy_sourceTyResolves (T := Core.CoreLParams) _ t) (sourceTyResolves_nil t)] at hty
    cases hty
    rcases List.mem_cons.1 ht with ht | ht
    · cases ht; rw [hatAnn, hheap, LMonoTy.subst_ground S (hatTy heapTy) rfl]; rfl
    · obtain ⟨y, hy, hx⟩ := List.mem_filterMap.1 ht
      obtain ⟨ty, hty, hxy⟩ := Option.map_eq_some_iff.1 hx
      cases hxy
      have hy : x ∈ LExpr.LExpr.getVars (LocExpr.elabM prog (fun _ => true) e) := he2 ▸ hy
      rw [hatAnn, hvar x ty hy hty, LMonoTy.subst_ground _ _ (by
        simp [hatTy, LMonoTy.arrow, LMonoTy.freeVars, LMonoTys.freeVars, stampTy,
          htys _ _ hty])]
      rfl
  have hM := hasTypeA_annotate_of_erase (hatAnn ann) hty _ (herase.trans he1) hA
  rw [annotateFvars_norm]
  refine HasTypeA_norm _ ?_
  simp only [LocExpr.elabAnnot, LExpr.annotateFvars_app, hatHeap, stampLit, LExpr.annotateFvars_op,
    LExpr.annotateFvars_read_identifier, hatAnn, hheap, Option.map_some]
  exact .app (.app hM (.read (by simp [LocShape.children]))) .op

/-! ## The sort premise in the store of an annotation -/

/-- The states that the time stamps of `T` record give `x` its sort in `σ` at the stamp `t`: at
`entry`, the entry state, for a variable that is no `old` name and whose `old` name is no name at
a snapshot label; at a snapshot label `l`, which has no `$`, the state the snapshot `l` last
recorded, for a variable that is no `old` name. A recorded state reads `x` from `σ` when it does
not bind it (`EntryVals.read`). -/
@[expose] def Stamps.SortsAt (T : Stamps) (σ : Store) : StateLabel → Core.CoreIdent → Prop
  | .entry, x => (∀ z, x ≠ oldIdent z) ∧ (¬ ∃ l w, oldIdent x = labelIdent l w) ∧
      (T.entry.read σ x).map (·.sort) = (σ x).map (·.sort)
  | .current, _ => True
  | .custom l, x => (∀ z, x ≠ oldIdent z) ∧ '$' ∉ l.toList ∧
      ∀ E, T.snapshots l = some E → (E.read σ x).map (·.sort) = (σ x).map (·.sort)

/-- **The sort premise `hsort` in a stamped store.** In the store of an annotation,
`Stamps.bind T σ`, the name `t.ident x` has the sort of `x` when the state that `t` reads gives
`x` its sort in `σ` (`Stamps.SortsAt`). -/
theorem Stamps.bind_ann_ident {T : Stamps} {σ : Store} {t : StateLabel} {x : Core.CoreIdent}
    (h : T.SortsAt σ t x) :
    ValStore.ann (T := Core.CoreLParams) (T.bind σ) (t.ident x) =
      ValStore.ann (T := Core.CoreLParams) (T.bind σ) x := by
  have hm : ∀ a b : Option SemValue, a.map (·.sort) = b.map (·.sort) →
      a.map (·.sort.toMonoTy) = b.map (·.sort.toMonoTy) := fun a b hab =>
    (Option.map_map _ _ a).symm.trans ((congrArg (Option.map LSort.toMonoTy) hab).trans
      (Option.map_map _ _ b))
  unfold ValStore.ann
  cases t with
  | entry =>
    rw [StateLabel.ident, Stamps.bind_oldIdent T σ h.2.1, Stamps.bind_of_ne h.1]
    exact hm _ _ h.2.2
  | current => rfl
  | custom l =>
    rw [StateLabel.ident, Stamps.bind_labelIdent T σ h.2.1, Stamps.bind_of_ne h.1]
    cases hE : T.snapshots l with
    | none => rfl
    | some E => exact hm _ _ (h.2.2 E hE)

/-- `ceval_denote_elabAnnot` in the store of an annotation, `Stamps.bind T σ`, and in the stamp
environment `hatVal` of that store: its premise `hsort` holds when each variable `x` that `e`
reads at a stamp `t` gets its sort in `σ` from the state `t` reads (`Stamps.SortsAt`), and its
premise `H` when distinct stamps denote distinct values (`hinj`). -/
theorem ceval_denote_elabAnnot_bind (Γ : UnorderedProgram) (M : ModeledFactory Core.CoreLParams)
    (T : Stamps) (σ : Store) (e : LocExpr) (he : LocExpr.noStampBinder Γ e)
    (hrd : ∀ t x, (t, x) ∈ TypeCheck.annotReads Γ e → T.SortsAt σ t x)
    (hinj : ∀ t t', stampVal _ M.model.opInterp M.tyVarVal t =
      stampVal _ M.model.opInterp M.tyVarVal t' → t = t')
    {v : SemValue} (hv : ceval Γ M (T.bind σ) e = some v) :
    ∃ τ h, v = ⟨M.model.tcInterp, τ.substTyVars M.tyVarVal,
      LExpr.denote M.model.tcInterp M.model.opInterp
        (hatVal _ M.model.opInterp M.tyVarVal
          (letI := M.model.allInhabited;
            ValStore.fvarVal (T := Core.CoreLParams) M.model.tcInterp (T.bind σ))) M.tyVarVal .nil
        ((norm (LocExpr.elabAnnot Γ (fun _ => true) e)).annotateFvars
          (hatAnn (ValStore.ann (T := Core.CoreLParams) (T.bind σ)))) τ h⟩ :=
  ceval_denote_elabAnnot_hatVal Γ M _ e he (fun t x hm => Stamps.bind_ann_ident (hrd t x hm))
    hinj hv

/-- A read at a snapshot label that the type checker accepts (`TypeCheck.stampRefusal?`) is at a
label without `$`. -/
theorem stampRefusal?_custom {ent : List String} {st : TypeCheck.TimeFacts} {l : String}
    {x : Core.CoreIdent} (h : TypeCheck.stampRefusal? ent st (.custom l, x) = none) :
    '$' ∉ l.toList := fun hl => by
  simp [TypeCheck.stampRefusal?, String.contains_char_eq, hl] at h

/-! ## The checks of a program the type checker accepts -/

/-- A bind in `Except` whose continuation never stops a loop never stops it. -/
private theorem bind_ne_done {ε α : Type} {m : Except ε α} {k : α → Except ε (ForInStep PUnit)}
    {u : PUnit} (hk : ∀ x, k x ≠ .ok (.done u)) : (m >>= k) ≠ .ok (.done u) := by
  cases m with
  | error e => nofun
  | ok x => exact hk x

/-- Each step of a loop over `l` in `Except` that succeeds and never stops succeeds at each
element. -/
private theorem forIn_mem_ok {α ε : Type} :
    ∀ {l : List α} {f : α → PUnit → Except ε (ForInStep PUnit)},
      forIn l PUnit.unit f = .ok PUnit.unit → (∀ a u, f a PUnit.unit ≠ .ok (.done u)) →
      ∀ {a}, a ∈ l → ∃ r, f a PUnit.unit = .ok r
  | [], _, _, _, _, ha => nomatch ha
  | a :: l, f, h, hne, b, hb => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := (Except.bind_is_ok _ _ _).1 h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨r, hr⟩
    · cases r with
      | done u => exact absurd hr (hne a u)
      | yield u => exact forIn_mem_ok h hne hb

/-- Closes the goal that a loop body of `TypeCheck.timeTypeCheck`, a chain of binds ending in
`pure (.yield ())`, never stops its loop. -/
local macro "ne_done" : tactic => `(tactic| (
  repeat (first | refine bind_ne_done fun _ => ?_ | split)
  all_goals intro h; first | cases h |
    (obtain ⟨_, -, h⟩ := (Except.bind_is_ok _ _ _).1 h; cases h)))

/-- The first part of a successful bind of a `PUnit` computation succeeds. -/
private theorem bind_unit_ok {ε β : Type} {m : Except ε PUnit} {k : PUnit → Except ε β} {r : β}
    (h : (m >>= k) = .ok r) : m = .ok PUnit.unit ∧ k PUnit.unit = .ok r := by
  obtain ⟨⟨⟩, hm, hk⟩ := (Except.bind_is_ok _ _ _).1 h
  exact ⟨hm, hk⟩

/-- The types of a procedure's postconditions: the frame types `tys` of `p`, with the `old` name
of each input, output and global at its type, as `TypeCheck.timeTypeCheck` builds them. -/
@[expose] def oldTysOf (prog : UnorderedProgram) (p : Procedure) (tys : TypeCheck.Tys) :
    Except String TypeCheck.Tys :=
  (p.inputs ++ p.outputs ++ prog.globals).foldlM (init := tys) fun acc (x, t) => do
    TypeCheck.bindTys acc ⟨(Core.CoreIdent.mkOld x.name).name, ()⟩
      (← TypeCheck.eraseTy TypeCheck.Form.elab prog t)

/-- **`TypeCheck.timeTypeCheck` checks each check of a program at `M Bool`**
(`TypeCheck.annotCheck`), in the context of the elaborations (`TypeCheck.elabContext`): each
postcondition of a procedure in the types of its frame and of the `old` names (`oldTysOf`), and
each `assert`, `assume` and `cover` command and each loop invariant of its body in the types of
its frame (`TypeCheck.frameTys`). -/
theorem timeTypeCheck_annotCheck {prog : UnorderedProgram}
    (h : TypeCheck.timeTypeCheck prog = .ok ()) :
    ∃ C, TypeCheck.elabContext prog = .ok C ∧ ∀ p ∈ prog.procedures,
      ∃ tys, TypeCheck.frameTys TypeCheck.Form.elab prog p = .ok tys ∧
        (∃ oldTys, oldTysOf prog p tys = .ok oldTys ∧ ∀ post ∈ p.ensures,
          ∃ pos, TypeCheck.annotCheck prog C oldTys pos post.cond = .ok ()) ∧
        ∀ b, p.body = some b →
          (∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e, TypeCheck.checkOf? c = some e →
            ∃ pos, TypeCheck.annotCheck prog C tys pos e = .ok ()) ∧
          ∀ inv ∈ b.invariants, ∀ ne ∈ inv.invariants,
            ∃ pos, TypeCheck.annotCheck prog C tys pos ne.2 = .ok () := by
  unfold TypeCheck.timeTypeCheck at h
  simp only [Except.bind_is_ok] at h
  obtain ⟨C, hC, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨⟩, hp, -⟩ := h
  refine ⟨C, hC, fun p hp' => ?_⟩
  obtain ⟨r, hr⟩ := forIn_mem_ok hp (fun _ _ => by ne_done) hp'
  obtain ⟨tys, htys, hr⟩ := (Except.bind_is_ok _ _ _).1 hr
  obtain ⟨-, hr⟩ := bind_unit_ok hr
  obtain ⟨old, hold, hr⟩ := (Except.bind_is_ok _ _ _).1 hr
  obtain ⟨hens, hr⟩ := bind_unit_ok hr
  refine ⟨tys, htys, ⟨old, hold, fun post hpost => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨r, hr⟩ := forIn_mem_ok hens (fun _ _ => bind_ne_done fun _ h => by cases h) hpost
    exact ⟨_, (bind_unit_ok hr).1⟩
  · rw [hb] at hr
    obtain ⟨hbl, hr⟩ := bind_unit_ok hr
    obtain ⟨hinv, -⟩ := bind_unit_ok hr
    refine ⟨fun lb hlb c hc e he => ?_, fun inv hinv' ne hne => ?_⟩
    · obtain ⟨r, hr⟩ := forIn_mem_ok hbl (fun _ _ => by ne_done) hlb
      obtain ⟨hcs, -⟩ := bind_unit_ok hr
      obtain ⟨r, hr⟩ := forIn_mem_ok hcs (fun _ _ => by ne_done) hc
      simp only [he] at hr
      exact ⟨_, (bind_unit_ok hr).1⟩
    · obtain ⟨r, hr⟩ := forIn_mem_ok hinv (fun _ _ => by ne_done) hinv'
      obtain ⟨hns, -⟩ := bind_unit_ok hr
      obtain ⟨r, hr⟩ := forIn_mem_ok hns (fun _ _ => bind_ne_done fun _ h => by cases h) hne
      exact ⟨_, (bind_unit_ok hr).1⟩

/-- **The functions of the context of the elaborations have well-formed signatures** when
`TypeCheck.timeTypeCheck` accepts the program: it refuses the program otherwise. -/
theorem timeTypeCheck_sigWF {prog : UnorderedProgram} (h : TypeCheck.timeTypeCheck prog = .ok ())
    {C : TypeCheck.Ctx} (hC : TypeCheck.elabContext prog = .ok C) : FactorySigWF C.functions := by
  unfold TypeCheck.timeTypeCheck at h
  obtain ⟨C', hC', h⟩ := (Except.bind_is_ok _ _ _).1 h
  cases hC.symm.trans hC'
  obtain ⟨⟨⟩, hs, -⟩ := (Except.bind_is_ok _ _ _).1 h
  split at hs
  · exact FactoryG.sigWFb_sound ‹_›
  · cases hs

/-- **The field types of a program the time checker accepts are closed**: the erased type of
each field has no type variable. -/
theorem timeTypeCheck_fieldsClosed {prog : UnorderedProgram}
    (h : TypeCheck.timeTypeCheck prog = .ok ()) :
    ∀ r d, prog.findField? r = some d → (fieldMonoTy prog d).freeVars = [] := by
  intro r d hd
  unfold TypeCheck.timeTypeCheck at h
  obtain ⟨C, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨⟨⟩, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨⟨⟩, hs, -⟩ := (Except.bind_is_ok _ _ _).1 h
  split at hs
  · cases hs
  · rename_i hn
    simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?,
      Option.bind_eq_some_iff] at hd
    obtain ⟨c, hc, hd⟩ := hd
    have hm := List.find?_eq_none.1 hn (c.name, d) (List.mem_flatMap.2
      ⟨c, List.mem_of_find?_eq_some hc, List.mem_map.2 ⟨d, List.mem_of_find?_eq_some hd, rfl⟩⟩)
    simpa using hm

/-- **The `f$heap` types of a program the time checker accepts are closed**: the type
`StateFunc.heapFnTy` of each state-reading function has no type variable. -/
theorem timeTypeCheck_stateFuncsClosed {prog : UnorderedProgram}
    (h : TypeCheck.timeTypeCheck prog = .ok ()) :
    ∀ f ∈ prog.stateFunctions, (f.heapFnTy prog).freeVars = [] := by
  intro f hf
  unfold TypeCheck.timeTypeCheck at h
  obtain ⟨C, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨⟨⟩, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨⟨⟩, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨⟨⟩, hs, -⟩ := (Except.bind_is_ok _ _ _).1 h
  split at hs
  · cases hs
  · rename_i hn
    have hm := List.find?_eq_none.1 hn f hf
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, not_or] at hm
    simpa using hm.1

/-- The elaboration of the check `e` is well typed in the context `C` with the variable types
`tys`, when its array elements are read at closed types: the resolver types it
(`TypeCheck.typeElab`) at a type `τ` that unifies with `M Bool`, and the resolved term has
type `τ` in the empty context (`HasTypeA`). -/
@[expose] def ElabWellTyped (prog : UnorderedProgram) (C : TypeCheck.Ctx) (tys : TypeCheck.Tys)
    (e : Expr) : Prop :=
  (∀ t ∈ TypeCheck.elemAnnots e, (eraseMono prog t).freeVars = []) →
    ∃ et, TypeCheck.typeElab prog C tys e (LocExpr.elabM prog (fun _ => true) e) = .ok et ∧
      LExpr.HasTypeA [] et.unresolved et.toLMonoTy ∧
      (Constraints.unify [(et.toLMonoTy, TypeCheck.mBoolTy)]
        (TEnv.default : TypeCheck.Env).stateSubstInfo).isOk

/-- **The checks of a program that `TypeCheck.timeTypeCheck` accepts have well-typed
elaborations** (`ElabWellTyped`): its postconditions in the types of the frame and of the `old`
names (`oldTysOf`), and its `assert`, `assume` and `cover` commands and its loop invariants in
the types of the frame (`TypeCheck.frameTys`). The premises ask that the functions of the
context of the elaborations have well-formed signatures, and that the field types and the
variable types are closed. -/
theorem timeTypeCheck_elabWellTyped {prog : UnorderedProgram}
    (h : TypeCheck.timeTypeCheck prog = .ok ())
    (hC : ∀ C, TypeCheck.elabContext prog = .ok C → FactorySigWF C.functions)
    (hfld : ∀ r d, prog.findField? r = some d → (fieldMonoTy prog d).freeVars = [])
    (hcl : ∀ p ∈ prog.procedures, ∀ tys, TypeCheck.frameTys TypeCheck.Form.elab prog p = .ok tys →
      (∀ (x : String) t, tys[x]? = some t → t.freeVars = []) ∧
      ∀ old, oldTysOf prog p tys = .ok old → ∀ (x : String) t, old[x]? = some t → t.freeVars = []) :
    ∃ C, TypeCheck.elabContext prog = .ok C ∧ ∀ p ∈ prog.procedures,
      ∃ tys, TypeCheck.frameTys TypeCheck.Form.elab prog p = .ok tys ∧
        (∃ old, oldTysOf prog p tys = .ok old ∧
          ∀ post ∈ p.ensures, ElabWellTyped prog C old post.cond) ∧
        ∀ b, p.body = some b →
          (∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e, TypeCheck.checkOf? c = some e →
            ElabWellTyped prog C tys e) ∧
          ∀ inv ∈ b.invariants, ∀ ne ∈ inv.invariants, ElabWellTyped prog C tys ne.2 := by
  obtain ⟨C, hC', hp⟩ := timeTypeCheck_annotCheck h
  refine ⟨C, hC', fun p hp' => ?_⟩
  obtain ⟨tys, htys, ⟨old, hold, hens⟩, hb⟩ := hp p hp'
  have ht := hcl p hp' tys htys
  have wt : ∀ T e pos, TypeCheck.annotCheck prog C T pos e = .ok () →
      (∀ (x : String) t, T[x]? = some t → t.freeVars = []) → ElabWellTyped prog C T e :=
    fun _ _ _ ha hT hel => annotCheck_HasTypeA ha (hC C hC') hfld hel hT
  refine ⟨tys, htys, ⟨old, hold, fun post hpost => ?_⟩, fun b hb' => ?_⟩
  · obtain ⟨pos, ha⟩ := hens post hpost
    exact wt _ _ _ ha (ht.2 old hold)
  · obtain ⟨hc, hi⟩ := hb b hb'
    refine ⟨fun lb hlb c hc' e he => ?_, fun inv hinv ne hne => ?_⟩
    · obtain ⟨pos, ha⟩ := hc lb hlb c hc' e he
      exact wt _ _ _ ha ht.1
    · obtain ⟨pos, ha⟩ := hi inv hinv ne hne
      exact wt _ _ _ ha ht.1

/-- A program that `TypeCheck.run` accepts passes `TypeCheck.timeTypeCheck`. -/
theorem run_timeTypeCheck {F : TypeCheck.Form} {prog q : UnorderedProgram}
    (h : TypeCheck.run F prog = .ok q) : TypeCheck.timeTypeCheck prog = .ok () := by
  unfold TypeCheck.run at h
  simp only [Except.bind_is_ok] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨⟩, ht, -⟩ := h
  exact ht

/-- **A variable that a check reads at `entry` is no `old` name**, when the type checker accepts
the read (`TypeCheck.stampRefusal?` in the entry names of the procedure `p`: the heap, the inputs
and the globals) and no parameter and no global has the prefix `old `
(`HeapExplicit.paramsOldClean`). -/
theorem entryRead_ne_oldIdent {Γ : UnorderedProgram} {p : Procedure} {st : TypeCheck.TimeFacts}
    {x : Core.CoreIdent} (hold : HeapExplicit.paramsOldClean Γ = true) (hp : p ∈ Γ.procedures)
    (h : TypeCheck.stampRefusal? (heapIdent.name :: p.inputs.map (·.1.name) ++
      Γ.globals.map (·.1.name)) st (.entry, x) = none) (z : Core.CoreIdent) : x ≠ oldIdent z := by
  simp only [HeapExplicit.paramsOldClean, HeapExplicit.oldParam?, Option.isNone_iff_eq_none,
    List.find?_eq_none, List.mem_append, List.mem_flatMap, Bool.not_eq_true] at hold
  have hx : x.name ∈ heapIdent.name :: p.inputs.map (·.1.name) ++ Γ.globals.map (·.1.name) := by
    simp only [TypeCheck.stampRefusal?] at h
    split at h
    · assumption
    · cases h
  refine fun he => absurd (congrArg (·.name) he) ?_
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_cons.1 hx with hx | hx
    · intro hn
      have hc := congrArg String.toList (hx.symm.trans hn)
      simp [heapIdent, oldIdent_toList] at hc
    · obtain ⟨⟨x', t⟩, hx', hn⟩ := List.mem_map.1 hx
      exact CopyAssignedInputs.ne_oldIdent (hn ▸ hold (x', t) (.inl ⟨p, hp, .inl hx'⟩)) z
  · obtain ⟨⟨x', t⟩, hx', hn⟩ := List.mem_map.1 hx
    exact CopyAssignedInputs.ne_oldIdent (hn ▸ hold (x', t) (.inr hx')) z

/-! ## Closed frame types -/

mutual
/-- Reading the reference types as two closed types keeps the type variables. -/
private theorem refsTo_freeVars {F F' : TypeCheck.Form} (prog : UnorderedProgram)
    (hF : F.ref.freeVars = F'.ref.freeVars) :
    ∀ t, (TypeCheck.refsTo F prog t).freeVars = (TypeCheck.refsTo F' prog t).freeVars
  | .tcons n args => by
    unfold TypeCheck.refsTo
    split
    · exact hF
    · simp only [LMonoTy.freeVars]; exact refsToList_freeVars prog hF args
  | .ftvar _ | .bitvec _ => rfl
/-- `refsTo_freeVars` on each type of a list. -/
private theorem refsToList_freeVars {F F' : TypeCheck.Form} (prog : UnorderedProgram)
    (hF : F.ref.freeVars = F'.ref.freeVars) :
    ∀ ts, LMonoTys.freeVars (TypeCheck.refsToList F prog ts) =
      LMonoTys.freeVars (TypeCheck.refsToList F' prog ts)
  | [] => rfl
  | t :: ts => by
    simp only [TypeCheck.refsToList, LMonoTys.freeVars_of_cons, refsTo_freeVars prog hF t,
      refsToList_freeVars prog hF ts]
end

/-- A type that `TypeCheck.closedTy` accepts erases, in the form of the elaborations, to a closed
type. -/
private theorem eraseTy_closed {prog : UnorderedProgram} {t : Core.Expression.Ty} {m : LMonoTy}
    (hc : TypeCheck.closedTy prog t = true)
    (h : TypeCheck.eraseTy TypeCheck.Form.elab prog t = .ok m) :
    m.freeVars = [] := by
  unfold TypeCheck.eraseTy at h
  unfold TypeCheck.closedTy at hc
  split at h
  · next m' hm =>
    cases h
    rw [hm] at hc
    rw [TypeCheck.eraseMono, refsTo_freeVars (F := .elab) (F' := .source) prog
      (by simp [TypeCheck.Form.elab, TypeCheck.Form.source, compositeTy, LMonoTy.freeVars,
        LMonoTys.freeVars])]
    exact List.isEmpty_iff.1 hc
  · cases h

/-- Declaring a variable at a closed type keeps the declared types closed. -/
private theorem bindTys_closed {tys tys' : TypeCheck.Tys} {x : Core.Expression.Ident}
    {t : LMonoTy} (h : TypeCheck.bindTys tys x t = .ok tys') (ht : t.freeVars = [])
    (hc : ∀ (y : String) u, tys[y]? = some u → u.freeVars = []) :
    ∀ (y : String) u, tys'[y]? = some u → u.freeVars = [] := by
  unfold TypeCheck.bindTys at h
  split at h
  · split at h
    · cases h; exact hc
    · cases h
  · cases h
    intro y u hu
    rw [Std.HashMap.getElem?_insert] at hu
    split at hu
    · cases hu; exact ht
    · exact hc y u hu

/-- Declaring the variables of a list at the elaboration forms of types that `closedTy` accepts
keeps the declared types closed. -/
private theorem foldlM_bindTys_closed {prog : UnorderedProgram} (key : Core.Expression.Ident →
      Core.Expression.Ident) :
    ∀ (xs : List (Core.Expression.Ident × Core.Expression.Ty)) (tys tys' : TypeCheck.Tys),
      (∀ x ∈ xs, TypeCheck.closedTy prog x.2 = true) →
      (∀ (y : String) u, tys[y]? = some u → u.freeVars = []) →
      xs.foldlM (fun acc (x, t) => do
        TypeCheck.bindTys acc (key x) (← TypeCheck.eraseTy TypeCheck.Form.elab prog t)) tys =
          .ok tys' →
      ∀ (y : String) u, tys'[y]? = some u → u.freeVars = [] := fun xs tys tys' hx hc h =>
  Except.foldlM_inv _ (fun T => ∀ (y : String) u, T[y]? = some u → u.freeVars = []) xs tys tys'
    hc (fun T a T' ha hT hs => by
      obtain ⟨m, hm, hs⟩ := (Except.bind_is_ok _ _ _).1 hs
      exact bindTys_closed hs (eraseTy_closed (hx a ha) hm) hT) h

/-- The frame types of a procedure (`TypeCheck.frameTys`) are closed when the checker's frame
types are (`TypeCheck.frameTysClosed`). -/
private theorem frameTys_closed {prog : UnorderedProgram} {p : Procedure} {tys : TypeCheck.Tys}
    (hcl : TypeCheck.frameTysClosed prog = true) (hp : p ∈ prog.procedures)
    (h : TypeCheck.frameTys TypeCheck.Form.elab prog p = .ok tys) :
    ∀ (y : String) u, tys[y]? = some u → u.freeVars = [] := by
  unfold TypeCheck.frameTys at h
  simp only [Except.bind_is_ok] at h
  obtain ⟨acc, hacc, h⟩ := h
  simp only [TypeCheck.frameTysClosed, Bool.and_eq_true, List.all_eq_true] at hcl
  obtain ⟨⟨⟨hg, -⟩, -⟩, hps⟩ := hcl
  obtain ⟨hio, hb⟩ := hps p hp
  have hacc := foldlM_bindTys_closed id _ ∅ acc (fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hio x hx
    · exact hg x hx) (fun _ _ hu => by simp at hu) hacc
  cases hbd : p.body with
  | none =>
    rw [hbd] at h
    cases Except.pure_is_ok.1 h
    exact hacc
  | some b =>
    rw [hbd] at h
    rw [hbd] at hb
    simp only [Option.all_some, List.all_eq_true] at hb
    obtain ⟨acc2, h2, h⟩ := (Except.bind_is_ok _ _ _).1 h
    have hc2 : ∀ (y : String) u, acc2[y]? = some u → u.freeVars = [] :=
      Except.foldlM_inv _ (fun T => ∀ (y : String) u, T[y]? = some u → u.freeVars = []) _ acc acc2
        hacc (fun T lb T' hlb hT hs => Except.foldlM_inv _
          (fun T => ∀ (y : String) u, T[y]? = some u → u.freeVars = []) _ T T' hT
          (fun U c U' hc hU hs => by
            split at hs
            · obtain ⟨m, hm, hs⟩ := (Except.bind_is_ok _ _ _).1 hs
              have hct := hb lb hlb _ hc
              exact bindTys_closed hs (eraseTy_closed hct hm) hU
            · cases Except.pure_is_ok.1 hs
              exact hU) hs) h2
    exact Except.foldlM_inv _ (fun T => ∀ (y : String) u, T[y]? = some u → u.freeVars = []) _
      acc2 tys hc2 (fun T _ T' _ hT hs => bindTys_closed hs
        (by simp [TypeCheck.Form.elab, compositeTy, LMonoTy.freeVars, LMonoTys.freeVars]) hT) h

/-- **The checks of a program that `TypeCheck.run` accepts have well-typed elaborations**
(`ElabWellTyped`, as in `timeTypeCheck_elabWellTyped`), when the checker's frame types are closed
(`TypeCheck.frameTysClosed`, which `TypeCheck.inputsOk` checks), the functions of the context
of the elaborations have well-formed signatures, and the field types are closed. -/
theorem run_elabWellTyped {F : TypeCheck.Form} {prog q : UnorderedProgram}
    (h : TypeCheck.run F prog = .ok q) (hcl : TypeCheck.frameTysClosed prog = true)
    (hC : ∀ C, TypeCheck.elabContext prog = .ok C → FactorySigWF C.functions)
    (hfld : ∀ r d, prog.findField? r = some d → (fieldMonoTy prog d).freeVars = []) :
    ∃ C, TypeCheck.elabContext prog = .ok C ∧ ∀ p ∈ prog.procedures,
      ∃ tys, TypeCheck.frameTys TypeCheck.Form.elab prog p = .ok tys ∧
        (∃ old, oldTysOf prog p tys = .ok old ∧
          ∀ post ∈ p.ensures, ElabWellTyped prog C old post.cond) ∧
        ∀ b, p.body = some b →
          (∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e, TypeCheck.checkOf? c = some e →
            ElabWellTyped prog C tys e) ∧
          ∀ inv ∈ b.invariants, ∀ ne ∈ inv.invariants, ElabWellTyped prog C tys ne.2 := by
  refine timeTypeCheck_elabWellTyped (run_timeTypeCheck h) hC hfld fun p hp tys htys => ?_
  have ht := frameTys_closed hcl hp htys
  refine ⟨ht, fun old hold => foldlM_bindTys_closed
    (fun x => ⟨(Core.CoreIdent.mkOld x.name).name, ()⟩)
    (p.inputs ++ p.outputs ++ prog.globals) tys old (fun x hx => ?_) ht hold⟩
  simp only [TypeCheck.frameTysClosed, Bool.and_eq_true, List.all_eq_true] at hcl
  rcases List.mem_append.1 hx with hx | hx
  · exact (hcl.2 p hp).1 x hx
  · exact hcl.1.1.1 x hx

/-- **The checks of a program that `TypeCheck.run` accepts have well-typed elaborations**
(`ElabWellTyped`, as in `run_elabWellTyped`), when the checker's frame types are closed
(`TypeCheck.frameTysClosed`) and the field types are closed: `TypeCheck.timeTypeCheck` refuses
a program whose context of the elaborations has a function with an ill-formed signature. -/
theorem run_elabWellTyped_sigWF {F : TypeCheck.Form} {prog q : UnorderedProgram}
    (h : TypeCheck.run F prog = .ok q) (hcl : TypeCheck.frameTysClosed prog = true)
    (hfld : ∀ r d, prog.findField? r = some d → (fieldMonoTy prog d).freeVars = []) :
    ∃ C, TypeCheck.elabContext prog = .ok C ∧ ∀ p ∈ prog.procedures,
      ∃ tys, TypeCheck.frameTys TypeCheck.Form.elab prog p = .ok tys ∧
        (∃ old, oldTysOf prog p tys = .ok old ∧
          ∀ post ∈ p.ensures, ElabWellTyped prog C old post.cond) ∧
        ∀ b, p.body = some b →
          (∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e, TypeCheck.checkOf? c = some e →
            ElabWellTyped prog C tys e) ∧
          ∀ inv ∈ b.invariants, ∀ ne ∈ inv.invariants, ElabWellTyped prog C tys ne.2 :=
  run_elabWellTyped h hcl (fun _ hC => timeTypeCheck_sigWF (run_timeTypeCheck h) hC) hfld

/-- **The checks of a program that `TypeCheck.run` accepts have well-typed elaborations**
(`ElabWellTyped`, as in `run_elabWellTyped`), when the checker's frame types are closed
(`TypeCheck.frameTysClosed`): `TypeCheck.timeTypeCheck` refuses a program whose context of the
elaborations has a function with an ill-formed signature or that has a field whose erased type
has a type variable. -/
theorem run_elabWellTyped_closed {F : TypeCheck.Form} {prog q : UnorderedProgram}
    (h : TypeCheck.run F prog = .ok q) (hcl : TypeCheck.frameTysClosed prog = true) :
    ∃ C, TypeCheck.elabContext prog = .ok C ∧ ∀ p ∈ prog.procedures,
      ∃ tys, TypeCheck.frameTys TypeCheck.Form.elab prog p = .ok tys ∧
        (∃ old, oldTysOf prog p tys = .ok old ∧
          ∀ post ∈ p.ensures, ElabWellTyped prog C old post.cond) ∧
        ∀ b, p.body = some b →
          (∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e, TypeCheck.checkOf? c = some e →
            ElabWellTyped prog C tys e) ∧
          ∀ inv ∈ b.invariants, ∀ ne ∈ inv.invariants, ElabWellTyped prog C tys ne.2 :=
  run_elabWellTyped_sigWF h hcl (timeTypeCheck_fieldsClosed (run_timeTypeCheck h))

/-! ## Distinct stamps -/

/-- **Distinct stamps denote distinct values** in every interpretation of a factory that declares
the constructors of the datatype of the stamps (`stampDatatype`): the constructors are disjoint,
the label constructor is injective, and a label is determined by its code-point string. -/
theorem stampVal_inj {F : @Factory Core.CoreLParams} (I : Interp F)
    (hF : ∀ c ∈ stampDatatype.constrs, constrFunc (T := Core.CoreLParams) c stampDatatype ∈
      F.toArray) (vt : TyVarVal) :
    ∀ t t', stampVal I.tcInterp I.opInterp vt t = stampVal I.tcInterp I.opInterp vt t' →
      t = t' := by
  have hd := I.constrConsistent.constr_disjoint
  have mE := hF _ (.head _)
  have mC := hF _ (.tail _ (.head _))
  have mL := hF _ (.tail _ (.tail _ (.head _)))
  have dEC : stampVal I.tcInterp I.opInterp vt .entry ≠ stampVal I.tcInterp I.opInterp vt .current :=
    hd _ _ mE mC rfl rfl (by decide) vt rfl .nil .nil
  have dEL : ∀ l, stampVal I.tcInterp I.opInterp vt .entry ≠
      stampVal I.tcInterp I.opInterp vt (.custom l) := fun l =>
    hd _ _ mE mL rfl rfl (by decide) vt rfl .nil (.cons (Strata.Str.StrOf.ofLeanString l) .nil)
  have dCL : ∀ l, stampVal I.tcInterp I.opInterp vt .current ≠
      stampVal I.tcInterp I.opInterp vt (.custom l) := fun l =>
    hd _ _ mC mL rfl rfl (by decide) vt rfl .nil (.cons (Strata.Str.StrOf.ofLeanString l) .nil)
  have iL : ∀ l l', stampVal I.tcInterp I.opInterp vt (.custom l) =
      stampVal I.tcInterp I.opInterp vt (.custom l') → l = l' := fun l l' h => by
    have hi := I.constrConsistent.constr_injective _ mL rfl vt
      (.cons (Strata.Str.StrOf.ofLeanString l) .nil) (.cons (Strata.Str.StrOf.ofLeanString l') .nil) h
    obtain ⟨hl, -⟩ := HList.cons.inj hi
    exact Option.some.inj ((Strata.Str.StrOf.toLeanString?_ofLeanString l).symm.trans
      (hl ▸ Strata.Str.StrOf.toLeanString?_ofLeanString l'))
  rintro (_ | _ | l) (_ | _ | l') h
  · rfl
  · exact absurd h dEC
  · exact absurd h (dEL l')
  · exact absurd h.symm dEC
  · rfl
  · exact absurd h (dCL l')
  · exact absurd h.symm (dEL l)
  · exact absurd h.symm (dCL l)
  · exact congrArg _ (iL l l' h)


/-- **The context of the elaborations declares the constructors of the datatype of the stamps**
(`stampDatatype`). -/
theorem elabContext_stampConstrs {prog : UnorderedProgram} {C : TypeCheck.Ctx}
    (h : TypeCheck.elabContext prog = .ok C) :
    ∀ c ∈ stampDatatype.constrs, constrFunc (T := Core.CoreLParams) c stampDatatype ∈
      C.functions.toArray := by
  unfold TypeCheck.elabContext at h
  obtain ⟨C0, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨C1, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨C2, h2, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨C3, fs3, h3, h⟩ : ∃ (C3 : TypeCheck.Ctx) (fs3 : List (LFunc Core.CoreLParams)),
      C3.functions = C2.functions ∧
      pure (List.foldl (fun C f => LContext.addFactoryFunction C f) C3 fs3) = Except.ok C := by
    dsimp only at h
    split at h
    · rw [pure_bind] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      · exact ⟨C2, _, rfl, h⟩
    · obtain ⟨C3, h3, h⟩ := (Except.bind_is_ok _ _ _).1 h
      obtain ⟨k, -, h3⟩ := (Except.bind_is_ok _ _ _).1 (Except.mapError_ok_h' h3)
      cases h3
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      · exact ⟨{ C2 with knownTypes := k }, _, rfl, h⟩
  cases Except.pure_is_ok.1 h
  intro c hc
  obtain ⟨fs, hfs⟩ := foldl_addFactoryFunction_toList C3 _ (fun f => f)
  rw [← Array.mem_toList_iff, hfs, h3]
  refine List.mem_append_left _ ?_
  obtain ⟨fgen, hgen, hl⟩ := LContext.addMutualBlock_functions_toList (Except.mapError_ok_h' h2)
  rw [hl]
  refine List.mem_append_right _ ?_
  simp only [genBlockFactory, List.isEmpty_cons, Bool.false_eq_true, ite_false,
    FactoryG.tryAddAll] at hgen
  rw [← Array.foldlM_toList] at hgen
  rw [FactoryG.toList_toArray_foldlM_tryPush _ _ _ hgen]
  simp only [FactoryG.default, Array.toList_empty, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, List.nil_append, List.mem_append, List.mem_map,
    List.mem_flatMap]
  exact .inr (.inl ⟨c, hc, rfl⟩)

/-- `ceval_denote_elabAnnot_bind` for a modeled factory that declares the constructors of the
datatype of the stamps (`stampDatatype`): distinct stamps then denote distinct values, so the
premise on stamp values is not needed. -/
theorem ceval_denote_elabAnnot_stamps (Γ : UnorderedProgram)
    (M : ModeledFactory Core.CoreLParams)
    (hM : ∀ c ∈ stampDatatype.constrs, constrFunc (T := Core.CoreLParams) c stampDatatype ∈
      M.factory.toArray)
    (T : Stamps) (σ : Store) (e : LocExpr) (he : LocExpr.noStampBinder Γ e)
    (hrd : ∀ t x, (t, x) ∈ TypeCheck.annotReads Γ e → T.SortsAt σ t x)
    {v : SemValue} (hv : ceval Γ M (T.bind σ) e = some v) :
    ∃ τ h, v = ⟨M.model.tcInterp, τ.substTyVars M.tyVarVal,
      LExpr.denote M.model.tcInterp M.model.opInterp
        (hatVal _ M.model.opInterp M.tyVarVal
          (letI := M.model.allInhabited;
            ValStore.fvarVal (T := Core.CoreLParams) M.model.tcInterp (T.bind σ))) M.tyVarVal .nil
        ((norm (LocExpr.elabAnnot Γ (fun _ => true) e)).annotateFvars
          (hatAnn (ValStore.ann (T := Core.CoreLParams) (T.bind σ)))) τ h⟩ :=
  ceval_denote_elabAnnot_bind Γ M T σ e he hrd (stampVal_inj M.model hM M.tyVarVal) hv

end

end Cortex.Sem
