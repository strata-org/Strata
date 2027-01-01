/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.TypeCheckRel
public import Strata.Languages.Cortex.CopyAssignedInputsSim
import all Strata.Languages.Cortex.TypeCheckRel
import all Strata.Languages.Cortex.TypeCheck
import all Strata.Languages.Cortex.TimeElab
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import Strata.Languages.Cortex.CopyAssignedInputsProps
import all Strata.DL.Lambda.LExpr
import Strata.Languages.Cortex.LowerDynamicProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalResolve

/-! # Properties of the relations between the input and the output of the type checker

## Key theorems

- `annotReads_of_freeVars_lower`: every name the erasure of a check reads is one that the binding
  check of `timeCheck` examines, a read of the named normal form of its elaboration
  (`stampReads_of_freeVars_name`).
- `stampedReads_of_freeVars_lower`: every name the erasure of an expression reads is one
  that `stampedReads` collects.
- `ExprRel.eval`, `ExprRel.getFvars`: related expressions have the same value and the same free
  variables.
- `ExprRel.substFvars`, `ExprRel.app`, `conjoin_rel`, `pred_rel`: the relation is closed under
  substitution, application and the constraint predicates of related constrained types.
- `BaseRel.evalStateE`: the erasures of related base commands run alike.
- `ProgRel.eraseExpr_eq`, `ProgRel.findProcedure_rel`, `ProgRel.dispatch_eq`: what the semantics
  reads of related programs is equal or related.
- `ProgRel.checkedCmd_rel`, `ProgRel.blockCmds_rel`: the checks the semantics runs around related
  commands are related.
- `ProgRel.callFrame_rel`, `ProgRel.listedFields_rel`, `ProgRel.newWrites_rel`, `ProgRel.procFrame_rel`:
  calls, allocations and frames of related programs are related.
-/

namespace Cortex.TypeCheck

open Lambda Imperative Cortex.Sem

public section

/-! ## The names the binding check reads -/

/-- **Every name of a named normal form is checked**: each free variable of `Sem.name t` is the
name `t'.ident x` of a pair of a stamp `t'` and a variable `x` that `stampReads t` collects. -/
theorem stampReads_of_freeVars_name (t : CExpr) {x : Core.CoreIdent} {ty : Option LMonoTy}
    (h : (x, ty) ∈ (Sem.name t).freeVars) : ∃ p ∈ stampReads t, x = p.1.ident p.2 := by
  fun_induction Sem.name t
  case case8 e _ _ _ _ _ _ => cases e <;> simp_all [stampReads] <;> grind
  all_goals simp_all [stampReads] <;> grind

/-- **Every name the erasure of a check reads is checked.** For a check `e` with no binder whose
type erases to `$Stamp`, each free variable of its erasure is the name of a read of its named
normal form (`annotReads`), which the binding check of `timeCheck` examines: the named normal
form is the erasure (`name_norm_elabAnnot`). -/
theorem annotReads_of_freeVars_lower {Γ : UnorderedProgram} {e : Expr}
    (hb : LocExpr.noStampBinder Γ e) {x : Core.CoreIdent} {ty : Option LMonoTy}
    (h : (x, ty) ∈ (LocExpr.lower Γ e).freeVars) : ∃ p ∈ annotReads Γ e, x = p.1.ident p.2 := by
  rw [← name_norm_elabAnnot Γ e hb] at h
  exact stampReads_of_freeVars_name _ h

/-- **Every name the erasure reads is collected.** Each free variable of the erasure of `e` at the
ambient stamp `s` is the name `t.ident x` of a pair of a stamp `t` and a variable `x` that
`stampedReads` collects. -/
theorem stampedReads_of_freeVars_lower {Γ : UnorderedProgram}
    {e : Expr} {s : StateLabel} {x : Core.CoreIdent} {ty : Option LMonoTy}
    (h : (x, ty) ∈ (LocExpr.lower Γ e s).freeVars) :
    ∃ p ∈ stampedReads Γ e s, x = p.1.ident p.2 := by
  have hx := HeapExplicit.LocExpr.freeVars_lower Γ e x ty h
  rw [← stampedReads_ident e s] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact ⟨p, hp, rfl⟩

/-! ## Related expressions -/

/-- Every expression is related to itself. -/
theorem ExprRel.refl (Γ : UnorderedProgram) (e : Expr) : ExprRel Γ e e := ⟨rfl, rfl⟩

/-- **Related expressions have the same value**, in every store. -/
theorem ExprRel.eval {Γ : UnorderedProgram} {e e' : Expr} (h : ExprRel Γ e e') (f : Fac)
    (σ : Store) : Core.Expression.eval f σ (Sem.eraseExpr Γ e') =
      Core.Expression.eval f σ (Sem.eraseExpr Γ e) := by
  change LExpr.denoteEval f σ _ = LExpr.denoteEval f σ _
  rw [← LExpr.denoteEval_eraseFvarTys f σ (Sem.eraseExpr Γ e'), h.1,
    LExpr.denoteEval_eraseFvarTys f σ (Sem.eraseExpr Γ e)]

/-- Related expressions evaluate alike. -/
theorem ExprRel.ceval {Γ : UnorderedProgram} {e e' : Expr} (h : ExprRel Γ e e') (f : Fac)
    (σ : Store) : Sem.ceval Γ f σ e' = Sem.ceval Γ f σ e := h.eval f σ

/-- **The erasures of related expressions have the same free variables.** -/
theorem ExprRel.getFvars {Γ : UnorderedProgram} {e e' : Expr} (h : ExprRel Γ e e') :
    HasFvars.getFvars (P := Core.Expression) (Sem.eraseExpr Γ e') =
      HasFvars.getFvars (P := Core.Expression) (Sem.eraseExpr Γ e) := by
  have hv := congrArg LExpr.LExpr.getVars h.1
  rw [LExpr.getVars_eraseFvarTys (Sem.eraseExpr Γ e'), LExpr.getVars_eraseFvarTys] at hv
  exact hv

mutual
/-- Dropping the type annotations keeps the variables an expression reads. -/
theorem fvs_stripTys : ∀ e : Expr, LocExpr.fvs (stripTys e) = LocExpr.fvs e
  | .const .. | .op .. | .bvar .. => by simp [stripTys]
  | .read m l ty => fvs_stripTys_read m ty l
  | .abs _ _ _ e => by simp only [stripTys, LExpr.getVars_abs]; exact fvs_stripTys e
  | .quant _ _ _ _ x y | .app _ x y | .eq _ x y => by
    simp only [stripTys, LExpr.getVars_quant, LExpr.getVars_app, LExpr.getVars_eq,
      fvs_stripTys x, fvs_stripTys y]
  | .ite _ c x y => by
    simp only [stripTys, LExpr.getVars_ite, fvs_stripTys c, fvs_stripTys x, fvs_stripTys y]
/-- `fvs_stripTys` for a read. -/
theorem fvs_stripTys_read (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ l : Location, LocExpr.fvs (stripTys (.read m l ty)) = LocExpr.fvs (.read m l ty)
  | .var x => by simp [stripTys, stripLocTys, LocExpr.fvs]
  | .field r f => by
    simp only [stripTys, stripLocTys, LocExpr.fvs_read_field]; exact fvs_stripTys r
  | .elem x i => by
    simp only [stripTys, stripLocTys, LocExpr.fvs_read_elem, fvs_stripTys x, fvs_stripTys i]
  | .stateAt e _ => by
    simp only [stripTys, stripLocTys, LocExpr.fvs_read_stateAt]; exact fvs_stripTys e
end

mutual
/-- Dropping the type annotations keeps whether an expression at a stamp reads a location that
is not a variable. -/
theorem hasRead_stripTys {rd : ReadsOf} : ∀ (e : Expr) (s : StateLabel := .current),
    (stripTys e).hasRead s rd = e.hasRead s rd
  | .const .., _ | .op .., _ | .bvar .., _ => rfl
  | .read _ l _, s => hasRead_stripLocTys l s
  | .abs _ _ _ e, s => by simp only [stripTys, LocExpr.hasRead]; exact hasRead_stripTys e s
  | .quant _ _ _ _ x y, s | .app _ x y, s | .eq _ x y, s => by
    simp only [stripTys, LocExpr.hasRead, hasRead_stripTys x s, hasRead_stripTys y s]
  | .ite _ c x y, s => by
    simp only [stripTys, LocExpr.hasRead, hasRead_stripTys c s, hasRead_stripTys x s,
      hasRead_stripTys y s]
/-- Dropping the type annotations keeps whether the read of a location at a stamp reads a
location that is not a variable. -/
theorem hasRead_stripLocTys {rd : ReadsOf} : ∀ (l : Location) (s : StateLabel := .current),
    (stripLocTys l).hasRead s rd = l.hasRead s rd
  | .var _, s => by cases s <;> rfl
  | .field _ _, _ | .elem _ _, _ => rfl
  | .stateAt e t, _ => hasRead_stripTys e t
end

/-- Related expressions read the same variables. -/
theorem ExprRel.fvs {Γ : UnorderedProgram} {e e' : Expr} (h : ExprRel Γ e e') :
    LocExpr.fvs e' = LocExpr.fvs e := by
  rw [← fvs_stripTys e', h.2, fvs_stripTys]

mutual
/-- Dropping the type annotations keeps whether an expression has a time binder. -/
theorem timePure_stripTys : ∀ e : Expr, (stripTys e).timePure = e.timePure
  | .const .. | .op .. | .bvar .. => rfl
  | .read _ l _ => timePure_stripLocTys l
  | .abs _ _ _ e => by simp only [stripTys, LocExpr.timePure]; exact timePure_stripTys e
  | .quant _ _ _ _ x y | .app _ x y | .eq _ x y => by
    simp only [stripTys, LocExpr.timePure, timePure_stripTys x, timePure_stripTys y]
  | .ite _ c x y => by
    simp only [stripTys, LocExpr.timePure, timePure_stripTys c, timePure_stripTys x,
      timePure_stripTys y]
/-- Dropping the type annotations keeps whether the read of a location has a time binder. -/
theorem timePure_stripLocTys : ∀ l : Location, (stripLocTys l).timePure = l.timePure
  | .var _ | .stateAt _ _ => rfl
  | .field r _ => by simp only [stripLocTys, Location.timePure]; exact timePure_stripTys r
  | .elem a i => by
    simp only [stripLocTys, Location.timePure, timePure_stripTys a, timePure_stripTys i]
end

/-- Related expressions both have a time binder, or neither has. -/
theorem ExprRel.timePure {Γ : UnorderedProgram} {e e' : Expr} (h : ExprRel Γ e e') :
    e'.timePure = e.timePure := by
  rw [← timePure_stripTys e', h.2, timePure_stripTys]

/-- Related expressions both read a location that is not a variable, or neither does. -/
theorem ExprRel.hasRead {Γ : UnorderedProgram} {e e' : Expr} {rd : ReadsOf} (h : ExprRel Γ e e') :
    e'.hasRead .current rd = e.hasRead .current rd := by
  rw [← hasRead_stripTys e', h.2, hasRead_stripTys]

/-- Related applications are the applications of related functions to related arguments. -/
theorem ExprRel.app_iff {Γ : UnorderedProgram} {m : Core.ExpressionMetadata} {a a' b b' : Expr} :
    ExprRel Γ (.app m a b) (.app m a' b') ↔ ExprRel Γ a a' ∧ ExprRel Γ b b' := by
  simp only [ExprRel, Sem.eraseExpr, LocExpr.lower, LExpr.eraseFvarTys, stripTys,
    LExpr.app.injEq, true_and]
  grind

/-- Related reads of a field are the reads of the field of related receivers. -/
theorem ExprRel.field_iff {Γ : UnorderedProgram} {m : Core.ExpressionMetadata}
    {ty ty' : Option LMonoTy} {f : FieldRef} {r r' : Expr} :
    ExprRel Γ (.read m (.field r f) ty) (.read m (.field r' f) ty') ↔ ExprRel Γ r r' := by
  simp only [ExprRel, Sem.eraseExpr, LocExpr.lower, Location.lower, stripTys, stripLocTys,
    LExpr.read.injEq, Location.field.injEq, true_and, and_true]
  cases Γ.findField? f <;>
    simp [readT, apiCall, LExpr.mkApp, unsupportedRead, LExpr.eraseFvarTys]

/-- Related reads of an element are the reads, at annotations the relation reads alike, of
related elements of related arrays. -/
theorem ExprRel.elem_iff {Γ : UnorderedProgram} {m : Core.ExpressionMetadata}
    {ty ty' : Option LMonoTy} {a a' i i' : Expr} :
    ExprRel Γ (.read m (.elem a i) ty) (.read m (.elem a' i') ty') ↔
      ty'.map (Sem.eraseMono Γ) = ty.map (Sem.eraseMono Γ) ∧ ExprRel Γ a a' ∧ ExprRel Γ i i' := by
  cases ty <;> cases ty' <;>
    simp only [ExprRel, Sem.eraseExpr, LocExpr.lower, Location.lower, elemAtT, selectT, apiCall,
      LExpr.mkApp, elemMapTy, List.foldr_cons, LMonoTy.arrow, List.foldr_nil, readT, elemsField,
      StateLabel.ident_current, LExpr.eraseFvarTys, unsupportedRead, LExpr.app.injEq,
      LExpr.op.injEq, Option.some.injEq, LMonoTy.tcons.injEq, List.cons.injEq, reduceCtorEq,
      and_false, false_and, and_true, true_and, and_self, Identifier.mk.injEq, stripTys,
      stripLocTys, LExpr.read.injEq, Location.elem.injEq, Option.map_some, Option.map_none]
  all_goals grind

/-- Related abstractions have binder annotations the relation reads alike and related bodies. -/
theorem ExprRel.abs_iff {Γ : UnorderedProgram} {m : Core.ExpressionMetadata} {n : String}
    {ty ty' : Option LMonoTy} {b b' : Expr} :
    ExprRel Γ (.abs m n ty b) (.abs m n ty' b') ↔
      ty'.map (Sem.eraseMono Γ) = ty.map (Sem.eraseMono Γ) ∧ ExprRel Γ b b' := by
  simp only [ExprRel, Sem.eraseExpr, LocExpr.lower, LExpr.eraseFvarTys, stripTys,
    LExpr.abs.injEq, true_and]
  grind

/-- Bodies guarded by the range of a binder (`guardRange`) whose free variables erase alike have
free variables that erase alike. -/
theorem eraseFvarTys_guardRange_inj {Γ : UnorderedProgram} {ty : Option LMonoTy}
    {k : QuantifierKind} {s : StateLabel} {b b' : Core.CoreExpr}
    (h : (guardRange Γ ty k s b).eraseFvarTys = (guardRange Γ ty k s b').eraseFvarTys) :
    b.eraseFvarTys = b'.eraseFvarTys := by
  unfold guardRange at h
  revert h
  cases quantRange Γ ty s with
  | none => exact id
  | some g =>
    cases k <;> simp only [Option.elim, guardQ, boolOpT, LExpr.eraseFvarTys, LExpr.app.injEq,
      true_and] <;> exact id

/-- Related quantifications have the same binder annotation and related triggers and bodies. -/
theorem ExprRel.quant_iff {Γ : UnorderedProgram} {m : Core.ExpressionMetadata}
    {k : QuantifierKind} {n : String} {ty ty' : Option LMonoTy} {tr tr' b b' : Expr} :
    ExprRel Γ (.quant m k n ty tr b) (.quant m k n ty' tr' b') ↔
      ty' = ty ∧ ExprRel Γ tr tr' ∧ ExprRel Γ b b' := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [stripTys, LExpr.quant.injEq, true_and] at h2
    obtain ⟨rfl, h2t, h2b⟩ := h2
    simp only [Sem.eraseExpr, LocExpr.lower, LExpr.eraseFvarTys, LExpr.quant.injEq, true_and,
      eraseFvarTys_guardObj, guardObj_inj] at h1
    exact ⟨rfl, ⟨h1.1, h2t⟩, ⟨eraseFvarTys_guardRange_inj h1.2, h2b⟩⟩
  · rintro ⟨rfl, ⟨h1t, h2t⟩, ⟨h1b, h2b⟩⟩
    refine ⟨?_, by simp only [stripTys, h2t, h2b]⟩
    simp only [Sem.eraseExpr] at h1t h1b
    simp only [Sem.eraseExpr, LocExpr.lower, LExpr.eraseFvarTys, eraseFvarTys_guardObj, h1t,
      eraseFvarTys_guardRange_congr h1b]

/-- Related conditionals have related conditions and branches. -/
theorem ExprRel.ite_iff {Γ : UnorderedProgram} {m : Core.ExpressionMetadata}
    {c c' t t' u u' : Expr} :
    ExprRel Γ (.ite m c t u) (.ite m c' t' u') ↔
      ExprRel Γ c c' ∧ ExprRel Γ t t' ∧ ExprRel Γ u u' := by
  simp only [ExprRel, Sem.eraseExpr, LocExpr.lower, LExpr.eraseFvarTys, stripTys,
    LExpr.ite.injEq, true_and]
  grind

/-- Related equations have related sides. -/
theorem ExprRel.eq_iff {Γ : UnorderedProgram} {m : Core.ExpressionMetadata} {a a' b b' : Expr} :
    ExprRel Γ (.eq m a b) (.eq m a' b') ↔ ExprRel Γ a a' ∧ ExprRel Γ b b' := by
  simp only [ExprRel, Sem.eraseExpr, LocExpr.lower, LExpr.eraseFvarTys, stripTys,
    LExpr.eq.injEq, true_and]
  grind

/-- Related functions applied to related arguments are related. -/
theorem ExprRel.app {Γ : UnorderedProgram} {a a' b b' : Expr} (ha : ExprRel Γ a a')
    (hb : ExprRel Γ b b') (m : Core.ExpressionMetadata) :
    ExprRel Γ (.app m a b) (.app m a' b') :=
  ExprRel.app_iff.2 ⟨ha, hb⟩

/-- Related functions applied to related arguments, one after the other, are related. -/
theorem ExprRel.mkApp {Γ : UnorderedProgram} {f f' : Expr} (hf : ExprRel Γ f f')
    {args args' : List Expr} (h : List.Rel₂ (ExprRel Γ) args args') :
    ExprRel Γ (mkApp f args) (mkApp f' args') := by
  induction h generalizing f f' with
  | nil => exact hf
  | cons ha _ ih => exact ih (hf.app ha _)

/-- Calls of an operator on related arguments are related. -/
theorem ExprRel.mkCall {Γ : UnorderedProgram} (n : String) {args args' : List Expr}
    (h : List.Rel₂ (ExprRel Γ) args args') : ExprRel Γ (mkCall n args) (mkCall n args') :=
  (ExprRel.refl Γ _).mkApp h

/-- Disjunctions of related expressions are related. -/
theorem ExprRel.mkOr {Γ : UnorderedProgram} {a a' b b' : Expr} (ha : ExprRel Γ a a')
    (hb : ExprRel Γ b b') : ExprRel Γ (Cortex.mkOr a b) (Cortex.mkOr a' b') :=
  (ExprRel.refl Γ _).mkApp (.cons ha (.cons hb .nil))

/-- Conjunctions of related expressions are related. -/
theorem ExprRel.andT {Γ : UnorderedProgram} {a a' b b' : Expr} (ha : ExprRel Γ a a')
    (hb : ExprRel Γ b b') : ExprRel Γ (Sem.andT a b) (Sem.andT a' b') :=
  (ExprRel.refl Γ _).mkApp (.cons ha (.cons hb .nil))

/-! ## Related lists and options -/

/-- Lists related element by element by a relation that keeps a predicate find related
elements, or none in both. -/
theorem find?_optRel {α : Type} {R : α → α → Prop} {p : α → Bool}
    (hp : ∀ a b, R a b → p b = p a) : ∀ {l l' : List α}, List.Rel₂ R l l' →
      OptRel R (l.find? p) (l'.find? p)
  | _, _, .nil => trivial
  | a :: _, _ :: _, .cons hab hs => by
    rw [List.find?_cons, List.find?_cons, hp _ _ hab]
    split
    · exact hab
    · exact find?_optRel hp hs

/-- Lists of pairs with the same keys and related values, by `R`, have related lookups. -/
theorem lookup_optRel {α β : Type} [BEq α] {R : β → β → Prop} {k : α} :
    ∀ {l l' : List (α × β)}, List.Rel₂ (fun a b => b.1 = a.1 ∧ R a.2 b.2) l l' →
      OptRel R (l.lookup k) (l'.lookup k)
  | _, _, .nil => trivial
  | a :: _, _ :: _, .cons hab hs => by
    simp only [List.lookup, hab.1]
    split
    · exact hab.2
    · exact lookup_optRel hs

/-! ## Substitutions -/

mutual
/-- `ExprRel.substFvars` by recursion on the expression. -/
private theorem substFvars_rel {Γ : UnorderedProgram} {σ σ' : List (String × Expr)}
    (hσ : List.Rel₂ (fun a b => b.1 = a.1 ∧ ExprRel Γ a.2 b.2) σ σ') :
    ∀ e e' : Expr, ExprRel Γ e e' → ExprRel Γ (substFvars σ e) (substFvars σ' e')
  | .read m l ty, e', h => substFvars_rel_read hσ m ty l e' h
  | .const m c, e', h | .op m c _, e', h | .bvar m c, e', h => by
    have hs := h.2
    cases e' <;> simp only [stripTys, reduceCtorEq] at hs
    all_goals simpa only [substFvars, mapExpr] using h
  | .abs m n ty b, e', h => by
    cases e' with
    | abs m' n' ty' b' =>
      have hs := h.2
      simp only [stripTys, LExpr.abs.injEq] at hs
      obtain ⟨rfl, rfl, -, -⟩ := hs
      obtain ⟨ht, hb⟩ := ExprRel.abs_iff.1 h
      simpa only [substFvars, mapExpr] using ExprRel.abs_iff.2 ⟨ht, substFvars_rel hσ b _ hb⟩
    | _ => simp [ExprRel, stripTys] at h
  | .quant m k n ty tr b, e', h => by
    cases e' with
    | quant m' k' n' ty' tr' b' =>
      have hs := h.2
      simp only [stripTys, LExpr.quant.injEq] at hs
      obtain ⟨rfl, rfl, rfl, -, -, -⟩ := hs
      obtain ⟨ht, htr, hb⟩ := ExprRel.quant_iff.1 h
      simpa only [substFvars, mapExpr] using
        ExprRel.quant_iff.2 ⟨ht, substFvars_rel hσ tr _ htr, substFvars_rel hσ b _ hb⟩
    | _ => simp [ExprRel, stripTys] at h
  | .app m a b, e', h => by
    cases e' with
    | app m' a' b' =>
      have hs := h.2
      simp only [stripTys, LExpr.app.injEq] at hs
      obtain ⟨rfl, -, -⟩ := hs
      obtain ⟨ha, hb⟩ := ExprRel.app_iff.1 h
      simpa only [substFvars, mapExpr] using
        ExprRel.app_iff.2 ⟨substFvars_rel hσ a _ ha, substFvars_rel hσ b _ hb⟩
    | _ => simp [ExprRel, stripTys] at h
  | .ite m c t u, e', h => by
    cases e' with
    | ite m' c' t' u' =>
      have hs := h.2
      simp only [stripTys, LExpr.ite.injEq] at hs
      obtain ⟨rfl, -, -, -⟩ := hs
      obtain ⟨hc, ht, hu⟩ := ExprRel.ite_iff.1 h
      simpa only [substFvars, mapExpr] using ExprRel.ite_iff.2
        ⟨substFvars_rel hσ c _ hc, substFvars_rel hσ t _ ht, substFvars_rel hσ u _ hu⟩
    | _ => simp [ExprRel, stripTys] at h
  | .eq m a b, e', h => by
    cases e' with
    | eq m' a' b' =>
      have hs := h.2
      simp only [stripTys, LExpr.eq.injEq] at hs
      obtain ⟨rfl, -, -⟩ := hs
      obtain ⟨ha, hb⟩ := ExprRel.eq_iff.1 h
      simpa only [substFvars, mapExpr] using
        ExprRel.eq_iff.2 ⟨substFvars_rel hσ a _ ha, substFvars_rel hσ b _ hb⟩
    | _ => simp [ExprRel, stripTys] at h
/-- `substFvars_rel` on a read. -/
private theorem substFvars_rel_read {Γ : UnorderedProgram} {σ σ' : List (String × Expr)}
    (hσ : List.Rel₂ (fun a b => b.1 = a.1 ∧ ExprRel Γ a.2 b.2) σ σ')
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) (e' : Expr), ExprRel Γ (.read m l ty) e' →
      ExprRel Γ (substFvars σ (.read m l ty)) (substFvars σ' e')
  | .var x, e', h => by
    cases e' with
    | read m' l' ty' =>
      cases l' with
      | var x' =>
        have hs := h.2
        simp only [stripTys, stripLocTys, LExpr.read.injEq, Location.var.injEq] at hs
        obtain ⟨rfl, rfl, -⟩ := hs
        simp only [substFvars, mapExpr]
        have hl := lookup_optRel (k := x'.name) hσ
        rcases h1 : σ.lookup x'.name with _ | a <;> rcases h2 : σ'.lookup x'.name with _ | b <;>
          simp only [h1, h2, OptRel] at hl ⊢
        · simpa only [mapLocExprsIn] using h
        · exact hl
      | _ => simp [ExprRel, stripTys, stripLocTys] at h
    | _ => simp [ExprRel, stripTys] at h
  | .field r f, e', h => by
    cases e' with
    | read m' l' ty' =>
      cases l' with
      | field r' f' =>
        have hs := h.2
        simp only [stripTys, stripLocTys, LExpr.read.injEq, Location.field.injEq] at hs
        obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := hs
        simpa only [substFvars, mapExpr, mapLocExprsIn] using
          ExprRel.field_iff.2 (substFvars_rel hσ r _ (ExprRel.field_iff.1 h))
      | _ => simp [ExprRel, stripTys, stripLocTys] at h
    | _ => simp [ExprRel, stripTys] at h
  | .elem a i, e', h => by
    cases e' with
    | read m' l' ty' =>
      cases l' with
      | elem a' i' =>
        have hs := h.2
        simp only [stripTys, stripLocTys, LExpr.read.injEq] at hs
        obtain ⟨rfl, -, -⟩ := hs
        obtain ⟨ht, ha, hi⟩ := ExprRel.elem_iff.1 h
        simpa only [substFvars, mapExpr, mapLocExprsIn] using
          ExprRel.elem_iff.2 ⟨ht, substFvars_rel hσ a _ ha, substFvars_rel hσ i _ hi⟩
      | _ => simp [ExprRel, stripTys, stripLocTys] at h
    | _ => simp [ExprRel, stripTys] at h
  | .stateAt _ _, e', h => by
    cases e' with
    | read m' l' ty' =>
      cases l' with
      | stateAt _ _ => simpa only [substFvars, mapExpr, mapLocExprsIn] using h
      | _ => simp [ExprRel, stripTys, stripLocTys] at h
    | _ => simp [ExprRel, stripTys] at h
end

/-- **Substitutions of related expressions for the same names in related expressions are
related.** -/
theorem ExprRel.substFvars {Γ : UnorderedProgram} {e e' : Expr} (h : ExprRel Γ e e')
    {σ σ' : List (String × Expr)} (hσ : List.Rel₂ (fun a b => b.1 = a.1 ∧ ExprRel Γ a.2 b.2) σ σ') :
    ExprRel Γ (Cortex.substFvars σ e) (Cortex.substFvars σ' e') :=
  substFvars_rel hσ e e' h

/-- An option related to itself by a reflexive relation. -/
theorem OptRel.refl {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) : ∀ o, OptRel R o o
  | none => trivial
  | some a => hR a

/-- Related options with their alternatives related are related. -/
theorem OptRel.orElse {α : Type} {R : α → α → Prop} {a a' : Option α} (h : OptRel R a a')
    {b b' : Unit → Option α} (hb : OptRel R (b ()) (b' ())) :
    OptRel R (a.orElse b) (a'.orElse b') := by
  cases a <;> cases a' <;> simp_all [OptRel, Option.orElse]

/-! ## Related constrained types -/

/-- Related constrained types have the same name, base type, binder, freeness and
component. -/
theorem ConsRel.same {Γ : UnorderedProgram} {c c' : ConstrainedDecl} (h : ConsRel Γ c c') :
    c'.name = c.name ∧ c'.base = c.base ∧ c'.binder = c.binder ∧ c'.free = c.free ∧
      c'.component = c.component :=
  ⟨congrArg (·.name) h.1, congrArg (·.base) h.1, congrArg (·.binder) h.1, congrArg (·.free) h.1,
    congrArg (·.component) h.1⟩

/-- Related constrained types have the same property summary. -/
theorem ConsRel.summary {Γ : UnorderedProgram} {c c' : ConstrainedDecl} (h : ConsRel Γ c c') :
    c'.summary = c.summary :=
  congrArg (·.summary) h.1

/-- Related constrained types give their checks the same metadata (`constraintMd`). -/
private theorem constraintMd_rel {Γ : UnorderedProgram} {cs cs' : List ConstrainedDecl}
    (hcs : List.Rel₂ (ConsRel Γ) cs cs') : constraintMd cs' = constraintMd cs := by
  have hf : ∀ t, (cs'.find? (·.name == t)).bind (·.summary) = (cs.find? (·.name == t)).bind (·.summary) := by
    intro t
    induction hcs with
    | nil => rfl
    | @cons c c' _ _ hc _ ih =>
      rw [List.find?_cons, List.find?_cons, hc.same.1]
      cases c.name == t <;> simp [ih, hc.summary]
  funext t md
  simp only [constraintMd, hf]

/-- **The atoms of the constraints of related constrained types are related**, on related
expressions. -/
theorem atomsFuel_rel {Γ : UnorderedProgram} {cs cs' : List ConstrainedDecl}
    (hcs : List.Rel₂ (ConsRel Γ) cs cs') {e e' : Expr} (he : ExprRel Γ e e') :
    ∀ k n, List.Rel₂ (fun a b => b.1 = a.1 ∧ ExprRel Γ a.2 b.2) (atomsFuel cs n e k)
      (atomsFuel cs' n e' k)
  | 0, _ => .nil
  | k + 1, n => by
    have hf := find?_optRel (p := (·.name == n)) (fun _ _ h => by rw [h.same.1]) hcs
    simp only [atomsFuel]
    revert hf
    cases cs.find? (·.name == n) <;> cases cs'.find? (·.name == n) <;> simp only [OptRel] <;>
      intro hf
    all_goals first | exact .nil | exact hf.elim | skip
    · rename_i c c'
      obtain ⟨-, hb, hx, hfr, -⟩ := hf.same
      rw [hb, hx, hfr]
      refine List.Rel₂.append ?_ (.cons ⟨rfl, ?_⟩ .nil)
      · cases conTyName? c.base
        · exact .nil
        · exact atomsFuel_rel hcs he k _
      · exact hf.2.1.substFvars (.cons ⟨rfl, he⟩ .nil)

/-- The chains of a constrained type in related lists are related. -/
theorem chainFuel_rel {Γ : UnorderedProgram} {cs cs' : List ConstrainedDecl}
    (hcs : List.Rel₂ (ConsRel Γ) cs cs') :
    ∀ k n, List.Rel₂ (ConsRel Γ) (chainFuel cs n k) (chainFuel cs' n k)
  | 0, _ => .nil
  | k + 1, n => by
    have hf := find?_optRel (p := (·.name == n)) (fun _ _ h => by rw [h.same.1]) hcs
    simp only [chainFuel]
    revert hf
    cases cs.find? (·.name == n) <;> cases cs'.find? (·.name == n) <;> simp only [OptRel] <;>
      intro hf
    all_goals first | exact .nil | exact hf.elim | skip
    · rename_i c c'
      obtain ⟨-, hb, -⟩ := hf.same
      rw [hb]
      refine .cons hf ?_
      cases conTyName? c.base
      · exact .nil
      · exact chainFuel_rel hcs k _

/-- The first type of related chains whose constraints meet related tests is the same. -/
theorem firstOkTy_rel {R : ConstrainedDecl → ConstrainedDecl → Prop}
    {ok ok' : ConstrainedDecl → Bool} (hR : ∀ c c', R c c' → ok' c' = ok c ∧ c'.name = c.name) :
    ∀ {l l' : List ConstrainedDecl}, List.Rel₂ R l l' → firstOkTy ok' l' = firstOkTy ok l
  | _, _, .nil => rfl
  | c :: l, c' :: l', .cons h hs => by
    have hall : (c' :: l').all ok' = (c :: l).all ok := by
      simp only [List.all_cons, (hR c c' h).1]
      congr 1
      clear h
      induction hs with
      | nil => rfl
      | cons h _ ih => simp only [List.all_cons, (hR _ _ h).1, ih]
    simp only [firstOkTy, hall, (hR c c' h).2, firstOkTy_rel hR hs]

/-- Conjunctions of related lists of expressions are related. -/
theorem conjoin_rel {Γ : UnorderedProgram} {es es' : List Expr}
    (h : List.Rel₂ (ExprRel Γ) es es') : OptRel (ExprRel Γ) (conjoin es) (conjoin es') := by
  have hf : ∀ {a a' : Expr} {l l' : List Expr}, ExprRel Γ a a' → List.Rel₂ (ExprRel Γ) l l' →
      ExprRel Γ (l.foldl mkAnd a) (l'.foldl mkAnd a') := by
    intro a a' l l' ha hl
    induction hl generalizing a a' with
    | nil => exact ha
    | cons hb _ ih => exact ih ((ExprRel.refl Γ _).mkApp (.cons ha (.cons hb .nil)))
  cases h with
  | nil => trivial
  | cons ha hs => exact hf ha hs

/-- **The constraint predicates of related constrained types are related**, on related
expressions. -/
theorem pred_rel {Γ : UnorderedProgram} {cs cs' : List ConstrainedDecl}
    (hcs : List.Rel₂ (ConsRel Γ) cs cs') {e e' : Expr} (he : ExprRel Γ e e') (n : String)
    (b : Bool) : OptRel (ExprRel Γ) (pred cs n e b) (pred cs' n e' b) := by
  unfold pred
  rw [← hcs.length_eq]
  refine conjoin_rel ?_
  have ha := atomsFuel_rel hcs he (cs.length + 1) n
  generalize atomsFuel cs n e (cs.length + 1) = l at ha
  generalize atomsFuel cs' n e' (cs.length + 1) = l' at ha
  induction ha with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.filter_cons, hab.1]
    split
    · exact .cons hab.2 ih
    · exact ih

/-- The constrained types whose constraints the relation checks, of programs whose constrained
types are related and that have the same composites, are related. -/
theorem semConstrained_rel {Γ Γ₀ : UnorderedProgram} (hk : Γ₀.composites = Γ.composites)
    (hcs : List.Rel₂ (ConsRel Γ) Γ.constrained Γ₀.constrained) :
    List.Rel₂ (ConsRel Γ) (semConstrained Γ) (semConstrained Γ₀) := by
  have hn : isCompositeName Γ₀ = isCompositeName Γ := by
    funext n; simp only [isCompositeName, isClassName, hk]
  unfold semConstrained
  rw [hn]
  generalize Γ.constrained = cs at hcs
  generalize Γ₀.constrained = cs' at hcs
  induction hcs with
  | nil => exact .nil
  | @cons c c' _ _ h _ ih =>
    refine .cons ?_ ih
    obtain ⟨hn', hb, hx, hfr, hcp⟩ := h.same
    have hsm := h.summary
    dsimp only
    rw [hn']
    split
    · refine ⟨?_, h.2.1.andT ?_, h.2.2⟩
      · simp only [hb, hx, hfr, hcp, hsm]
      · rw [hb, hx]; exact ExprRel.refl _ _
    · exact h

/-- Related constrained types give the same constrained bases. -/
theorem constrainedBase_rel {Γ : UnorderedProgram} {cs cs' : List ConstrainedDecl}
    (hcs : List.Rel₂ (ConsRel Γ) cs cs') :
    ∀ k n, constrainedBase cs' n k = constrainedBase cs n k
  | 0, _ => rfl
  | k + 1, n => by
    have hf := find?_optRel (p := (·.name == n)) (fun _ _ h => by rw [h.same.1]) hcs
    simp only [constrainedBase]
    revert hf
    cases cs.find? (·.name == n) <;> cases cs'.find? (·.name == n) <;> simp only [OptRel] <;>
      intro hf
    all_goals first | rfl | trivial | exact hf.elim | skip
    rw [hf.same.2.1]
    simp only [constrainedBase_rel hcs k]

/-- Related constrained types give the same value types. -/
theorem constrainedValueTy_rel {Γ : UnorderedProgram} {cs cs' : List ConstrainedDecl}
    (hcs : List.Rel₂ (ConsRel Γ) cs cs') : constrainedValueTy cs' = constrainedValueTy cs := by
  have ha : arrayValueTy cs' = arrayValueTy cs := by
    funext t; simp only [arrayValueTy, constrainedBase_rel hcs]
  funext t
  induction t with
  | ftvar | bitvec => rfl
  | tcons n args ih =>
    cases args with
    | nil => simp only [constrainedValueTy, constrainedBase_rel hcs, ha]
    | cons x xs =>
      rw [LowerDynamic.constrainedValueTy_cons, LowerDynamic.constrainedValueTy_cons, ha,
        List.map_congr_left fun t ht => ih t ht]

/-- Related options have equal images by a function that related elements agree on. -/
theorem OptRel.map_eq {α β : Type} {R : α → α → Prop} {g : α → β}
    (hg : ∀ a b, R a b → g b = g a) : ∀ {o o' : Option α}, OptRel R o o' → o'.map g = o.map g
  | none, none, _ => rfl
  | some _, some _, h => congrArg some (hg _ _ h)

/-- Related options have equal binds by a function that related elements agree on. -/
theorem OptRel.bind_eq {α β : Type} {R : α → α → Prop} {g : α → Option β}
    (hg : ∀ a b, R a b → g b = g a) : ∀ {o o' : Option α}, OptRel R o o' → o'.bind g = o.bind g
  | none, none, _ => rfl
  | some _, some _, h => hg _ _ h

/-- Lists related element by element have equal filter-maps by a function that related
elements agree on. -/
theorem filterMap_rel₂ {α β : Type} {R : α → α → Prop} {g : α → Option β}
    (hg : ∀ a b, R a b → g b = g a) {l l' : List α} (h : List.Rel₂ R l l') :
    l'.filterMap g = l.filterMap g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.filterMap_cons, hg _ _ hab, ih]

/-! ## Related procedures, bodies and commands -/

/-- Related procedures have the same name, parameters, `throws` clause, metadata, `modifies`
clause and externality. -/
theorem ProcRel.same {Γ : UnorderedProgram} {p p' : Procedure} (h : ProcRel Γ p p') :
    p'.name = p.name ∧ p'.inputs = p.inputs ∧ p'.outputs = p.outputs ∧ p'.throws = p.throws ∧
      p'.md = p.md ∧ p'.modifies = p.modifies :=
  ⟨congrArg (·.name) h.eq, congrArg (·.inputs) h.eq, congrArg (·.outputs) h.eq,
    congrArg (·.throws) h.eq, congrArg (·.md) h.eq, congrArg (·.modifies) h.eq⟩

/-- Related bodies have the same entry, handlers and opacity. -/
theorem BodyRel.same {Γ : UnorderedProgram} {b b' : Body} (h : BodyRel Γ b b') :
    b'.cfg.entry = b.cfg.entry ∧ b'.handlers = b.handlers ∧ b'.isOpaque = b.isOpaque :=
  ⟨congrArg (·.cfg.entry) h.1, congrArg (·.handlers) h.1, congrArg (·.isOpaque) h.1⟩

/-- Related preconditions have the same metadata and freeness. -/
theorem PreRel.same {Γ : UnorderedProgram} {a b : Precondition} (h : PreRel Γ a b) :
    b.md = a.md ∧ b.free = a.free :=
  ⟨congrArg (·.md) h.1, congrArg (·.free) h.1⟩

/-- Related postconditions have the same label, metadata and freeness. -/
theorem PostRel.same {Γ : UnorderedProgram} {a b : Postcondition} (h : PostRel Γ a b) :
    b.label = a.label ∧ b.md = a.md ∧ b.free = a.free :=
  ⟨congrArg (·.label) h.1, congrArg (·.md) h.1, congrArg (·.free) h.1⟩

/-- Related procedures are both abstract or both not. -/
theorem ProcRel.isAbstract {Γ : UnorderedProgram} {p p' : Procedure} (h : ProcRel Γ p p') :
    p'.isAbstract = p.isAbstract := by
  have hb := h.body
  unfold Procedure.isAbstract
  revert hb
  unfold BodyOptRel
  cases p.body <;> cases p'.body <;> simp only [OptRel] <;> intro hb
  all_goals first | trivial | exact hb.elim | exact hb.same.2.2

/-- Every expression of a list is related to itself. -/
theorem exprRel₂_refl (Γ : UnorderedProgram) (l : List Expr) : List.Rel₂ (ExprRel Γ) l l :=
  List.Rel₂.refl (ExprRel.refl Γ) l

/-- Lists related element by element have the same `any` by a predicate that related elements
agree on. -/
theorem any_rel₂ {α β : Type} {R : α → β → Prop} {g : α → Bool} {g' : β → Bool}
    (hg : ∀ a b, R a b → g' b = g a) {l : List α} {l' : List β} (h : List.Rel₂ R l l') :
    l'.any g' = l.any g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.any_cons, hg _ _ hab, ih]

/-- Lists related element by element have the same left folds by steps that related elements
agree on. -/
theorem foldl_rel₂ {α β γ : Type} {R : α → β → Prop} {g : γ → α → γ} {g' : γ → β → γ}
    (hg : ∀ m a b, R a b → g' m b = g m a) {l : List α} {l' : List β} (h : List.Rel₂ R l l')
    (m : γ) : l'.foldl g' m = l.foldl g m := by
  induction h generalizing m with
  | nil => rfl
  | cons hab _ ih => simp only [List.foldl_cons, hg _ _ _ hab, ih]

/-- Related commands mention the same array types. -/
theorem CmdRel.arrayTys {Γ : UnorderedProgram} {c c' : IRCmd} (h : CmdRel Γ c c') :
    cmdArrayTys c' = cmdArrayTys c := by
  cases c <;> cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  case cmd.cmd b b' => cases b <;> cases b' <;> simp_all [BaseRel, cmdArrayTys, baseArrayTys]
  all_goals simp_all [cmdArrayTys]

/-- Related bodies mention the same array types. -/
theorem BodyRel.arrayTys {Γ : UnorderedProgram} {b b' : Body} (h : BodyRel Γ b b') :
    bodyArrayTys b' = bodyArrayTys b :=
  (h.2.1.flatMap_eq fun ⟨_, _⟩ ⟨_, _⟩ hb => hb.2.1.flatMap_eq fun _ _ hc => hc.arrayTys.symm).symm

/-- Related procedures mention the same array types. -/
theorem ProcRel.arrayTys {Γ : UnorderedProgram} {p p' : Procedure} (h : ProcRel Γ p p') :
    procArrayTys p' = procArrayTys p := by
  simp only [procArrayTys, h.same.2.1, h.same.2.2.1,
    OptRel.map_eq (fun _ _ hb => BodyRel.arrayTys hb) h.body]

/-! ## Related events and checks -/

open CopyAssignedInputs (EvRel SameCond)

/-- Every location is related to itself. -/
theorem LocRel.refl (Γ : UnorderedProgram) : ∀ l : Location, LocRel Γ l l
  | .var _ => rfl
  | .field r _ => ⟨rfl, ExprRel.refl Γ r⟩
  | .elem _ _ => ⟨rfl, rfl⟩
  | .stateAt _ _ => ⟨rfl, rfl⟩

/-- Related locations are both variables, the same variable, or neither is a variable. -/
theorem LocRel.toIdent? {Γ : UnorderedProgram} {l l' : Location} (h : LocRel Γ l l') :
    CortexExpression.toIdent? l' = CortexExpression.toIdent? l := by
  cases l <;> cases l' <;> simp only [LocRel] at h <;> first | exact h.elim | skip
  · rw [h]
  all_goals rfl

/-- The erasures of related base commands read `$heap` alike. -/
theorem BaseRel.readsHeap {Γ : UnorderedProgram} {c c' : Cmd CortexExpression}
    (h : BaseRel Γ c c') : (eraseCmd Γ c').readsHeap = (eraseCmd Γ c).readsHeap := by
  cases c <;> cases c' <;> simp only [BaseRel] at h <;> (try exact h.elim)
  case set.set l _ _ l' _ _ =>
    cases l <;> cases l' <;> simp only [LocRel] at h <;> first | exact h.1.elim | rfl
  all_goals first | rfl | simp only [eraseCmd, Cmd.readsHeap, h.2.2.getFvars]

/-- The expressions of related locations all have no time binder, or not all of them. -/
private theorem LocRel.timePure {Γ : UnorderedProgram} {l l' : Location} (h : LocRel Γ l l') :
    l'.exprs.all (·.timePure) = l.exprs.all (·.timePure) := by
  cases l <;> cases l' <;> simp only [LocRel] at h <;> (try exact h.elim)
  all_goals first
    | rfl
    | (obtain ⟨rfl, rfl⟩ := h; rfl)
    | simp only [Location.exprs, List.all_cons, List.all_nil, h.2.timePure]

/-- The expressions of related base commands all have no time binder, or not all of them. -/
theorem BaseRel.timePure {Γ : UnorderedProgram} {c c' : Cmd CortexExpression}
    (h : BaseRel Γ c c') :
    (IRCmd.cmd c').exprs.all (·.timePure) = (IRCmd.cmd c).exprs.all (·.timePure) := by
  cases c <;> cases c' <;> simp only [BaseRel] at h <;> (try exact h.elim)
  case init.init _ _ e _ _ _ e' _ =>
    cases e <;> cases e' <;> simp only [RhsRel, and_false] at h
    · simp only [IRCmd.exprs, List.all_cons, List.all_nil, h.2.2.2.timePure]
    · rfl
  case set.set l e _ l' e' _ =>
    cases e <;> cases e' <;> simp only [RhsRel, and_false] at h
    · simp only [IRCmd.exprs, List.all_append, List.all_cons, List.all_nil, LocRel.timePure h.1,
        h.2.2.timePure]
    · simp only [IRCmd.exprs, LocRel.timePure h.1]
  all_goals simp only [IRCmd.exprs, List.all_cons, List.all_nil, h.2.2.timePure]

/-- Related base commands are both writes of a location that is not a variable, or neither
is. -/
theorem BaseRel.noLocWrite {Γ : UnorderedProgram} {c c' : Cmd CortexExpression}
    (h : BaseRel Γ c c') : NoLocWrite c' ↔ NoLocWrite c := by
  cases c <;> cases c' <;> simp only [BaseRel] at h <;> (try exact h.elim)
  case set.set l _ _ l' _ _ =>
    simp only [NoLocWrite, Cmd.set.injEq]
    constructor <;> intro hn _ _ _ ⟨rfl, rfl, rfl⟩ hl
    · exact hn _ _ _ ⟨rfl, rfl, rfl⟩ (h.1.toIdent?.trans hl)
    · exact hn _ _ _ ⟨rfl, rfl, rfl⟩ (h.1.toIdent?.symm.trans hl)
  all_goals simp [NoLocWrite]

/-- Related base commands both read a location that is not a variable, or neither does. -/
theorem BaseRel.cmdHasRead {Γ : UnorderedProgram} {c c' : Cmd CortexExpression} {rd : ReadsOf}
    (h : BaseRel Γ c c') : cmdHasRead c' rd = cmdHasRead c rd := by
  cases c <;> cases c' <;> simp only [BaseRel] at h <;> (try exact h.elim)
  case init.init _ _ e _ _ _ e' _ =>
    cases e <;> cases e' <;> simp only [RhsRel] at h <;> (try exact h.2.2.2.elim)
    all_goals first | rfl | exact ExprRel.hasRead h.2.2.2
  case set.set _ e _ _ e' _ =>
    cases e <;> cases e' <;> simp only [RhsRel] at h <;> (try exact h.2.2.elim)
    all_goals first | rfl | exact ExprRel.hasRead h.2.2
  all_goals exact ExprRel.hasRead h.2.2

/-- The events of related base commands, in the same store, are related. -/
theorem BaseRel.emitted {Γ : UnorderedProgram} {c c' : Cmd CortexExpression}
    (h : BaseRel Γ c c') (f : Fac) (σ : Store) :
    List.Rel₂ SameCond (Cmd.emittedEvents (P := Core.Expression) (eraseCmd Γ c) f σ)
      (Cmd.emittedEvents (P := Core.Expression) (eraseCmd Γ c') f σ) := by
  cases c <;> cases c' <;> simp only [BaseRel] at h <;> (try exact h.elim)
  case set.set l _ md l' _ _ =>
    obtain ⟨hl, rfl, -⟩ := h
    cases l <;> cases l' <;> simp only [LocRel] at hl <;> first | exact hl.elim | exact .nil |
      exact .cons ⟨rfl, rfl, rfl, rfl⟩ .nil
  all_goals first
    | exact .nil
    | (obtain ⟨rfl, rfl, he⟩ := h
       exact .cons ⟨rfl, rfl, rfl, he.eval f σ⟩ .nil)
    | (obtain ⟨rfl, rfl, he⟩ := h
       exact .cons ⟨rfl, rfl, rfl, he.eval f σ⟩ (.cons ⟨rfl, rfl, rfl, he.eval f σ⟩ .nil))

/-- Related checks are related in a check that reads `$thrown`-like guards. -/
theorem BaseRel.guardCheck {Γ : UnorderedProgram} {c c' : Cmd CortexExpression}
    (h : BaseRel Γ c c') (v : String) : BaseRel Γ (Sem.guardCheck v c) (Sem.guardCheck v c') := by
  cases c <;> cases c' <;> simp only [BaseRel] at h <;> (try exact h.elim)
  all_goals first
    | exact h
    | (obtain ⟨rfl, rfl, he⟩ := h
       exact ⟨rfl, rfl, (ExprRel.refl _ _).mkOr he⟩)

/-- Every base command is related to itself. -/
theorem BaseRel.refl (Γ : UnorderedProgram) (c : Cmd CortexExpression) : BaseRel Γ c c := by
  cases c with
  | init _ _ e _ => exact ⟨rfl, rfl, rfl, by cases e <;> first | trivial | exact ExprRel.refl _ _⟩
  | set l e _ =>
    exact ⟨LocRel.refl Γ l, rfl, by cases e <;> first | trivial | exact ExprRel.refl _ _⟩
  | _ => exact ⟨rfl, rfl, ExprRel.refl _ _⟩

/-- Related options are both absent, or both present with related values. -/
theorem OptRel.cases {α : Type} {R : α → α → Prop} {o o' : Option α} (h : OptRel R o o') :
    (o = none ∧ o' = none) ∨ ∃ a a', o = some a ∧ o' = some a' ∧ R a a' := by
  cases o <;> cases o' <;> simp_all [OptRel]

/-- An option related to a present one is present, with a related value. -/
theorem OptRel.exists_of_some {α : Type} {R : α → α → Prop} {a : α} {o' : Option α}
    (h : OptRel R (some a) o') : ∃ b, o' = some b ∧ R a b := by
  cases o' with
  | none => exact h.elim
  | some b => exact ⟨b, rfl, h⟩

/-- Lists related element by element have images related element by element, by maps that
send related elements to related ones. -/
theorem rel₂_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → γ}
    {g : β → δ} (hfg : ∀ a b, R a b → S (f a) (g b)) {l : List α} {l' : List β}
    (h : List.Rel₂ R l l') : List.Rel₂ S (l.map f) (l'.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hfg _ _ hab) ih

/-- **The erasures of related base commands run alike**: run by the base-command rules from the
same state, with an evaluation that related expressions agree on, they reach the same state, with
events related one by one (`SameCond`). -/
theorem BaseRel.evalStateE {Γ : UnorderedProgram} {S : Type _} {store : S → Store}
    {eval : Fac → S → CExpr → Option SemValue}
    {Init Update : S → Core.Expression.Ident → SemValue → S → Prop}
    (heval : ∀ f s e e', ExprRel Γ e e' →
      eval f s (Sem.eraseExpr Γ e') = eval f s (Sem.eraseExpr Γ e))
    {c c' : Cmd CortexExpression} (h : BaseRel Γ c c') {f : Fac} {σ σ' : S}
    {evs : Trace Core.Expression}
    (hE : EvalCmdStateE Core.Expression store eval Init Update f σ (eraseCmd Γ c) σ' evs) :
    ∃ evs', EvalCmdStateE Core.Expression store eval Init Update f σ (eraseCmd Γ c') σ' evs' ∧
      List.Rel₂ SameCond evs evs' := by
  cases c <;> cases c' <;> simp only [BaseRel] at h <;> (try exact h.elim)
  case init.init _ _ e _ _ _ e' _ =>
    obtain ⟨rfl, rfl, rfl, he⟩ := h
    cases e <;> cases e' <;> simp only [RhsRel] at he <;> (try exact he.elim)
    all_goals cases hE
    · exact ⟨[], .eval_init (by rw [heval _ _ _ _ he]; assumption) ‹_› ‹_› ‹_›, .nil⟩
    · exact ⟨[], .eval_init_unconstrained ‹_› ‹_› ‹_›, .nil⟩
  case set.set l e _ l' e' _ =>
    obtain ⟨hl, rfl, he⟩ := h
    cases l <;> cases l' <;> simp only [LocRel] at hl <;> (try exact hl.elim)
    rotate_left
    iterate 3
      cases hE
      exact ⟨_, .eval_assume, .cons ⟨rfl, rfl, rfl, rfl⟩ .nil⟩
    subst hl
    cases e <;> cases e' <;> simp only [RhsRel] at he <;> (try exact he.elim)
    all_goals cases hE
    · exact ⟨[], .eval_set (by rw [heval _ _ _ _ he]; assumption) ‹_› ‹_› ‹_›, .nil⟩
    · exact ⟨[], .eval_set_nondet ‹_› ‹_› ‹_›, .nil⟩
  all_goals obtain ⟨rfl, rfl, he⟩ := h
  all_goals cases hE
  · exact ⟨_, .eval_assert, .cons ⟨rfl, rfl, rfl, he.eval _ _⟩
      (.cons ⟨rfl, rfl, rfl, he.eval _ _⟩ .nil)⟩
  · exact ⟨_, .eval_check, .cons ⟨rfl, rfl, rfl, he.eval _ _⟩ .nil⟩
  · exact ⟨_, .eval_assume, .cons ⟨rfl, rfl, rfl, he.eval _ _⟩ .nil⟩
  · exact ⟨_, .eval_cover, .cons ⟨rfl, rfl, rfl, he.eval _ _⟩ .nil⟩

/-- Lists related element by element, zipped after the same list, are related pair by pair. -/
theorem zip_rel₂ {α β : Type} {R : β → β → Prop} {l l' : List β} (h : List.Rel₂ R l l') :
    ∀ ks : List α, List.Rel₂ (fun a b => b.1 = a.1 ∧ R a.2 b.2) (ks.zip l) (ks.zip l') := by
  induction h with
  | nil => intro ks; cases ks <;> exact .nil
  | cons hab _ ih => intro ks; cases ks with
    | nil => exact .nil
    | cons k ks => exact .cons ⟨rfl, hab⟩ (ih ks)

/-- The branches of the same condition, related, are related. -/
theorem rel₂_ite {α β : Type} {R : α → β → Prop} {p : Prop} [Decidable p] {a b : List α}
    {a' b' : List β} (ha : List.Rel₂ R a a') (hb : List.Rel₂ R b b') :
    List.Rel₂ R (if p then a else b) (if p then a' else b') := by
  by_cases h : p
  · simpa only [h, ↓reduceIte] using ha
  · simpa only [h, ↓reduceIte] using hb

/-- Base commands related one by one, as Cortex commands, are related one by one. -/
theorem BaseRel.map_cmd {Γ : UnorderedProgram} {l l' : List (Cmd CortexExpression)}
    (h : List.Rel₂ (BaseRel Γ) l l') : List.Rel₂ (CmdRel Γ) (l.map .cmd) (l'.map .cmd) :=
  rel₂_map (f := IRCmd.cmd) (g := IRCmd.cmd) (fun _ _ h => h) h

/-- Lists related element by element have related filters by a predicate that related elements
agree on. -/
theorem filter_rel₂ {α : Type} {R : α → α → Prop} {p : α → Bool}
    (hp : ∀ a b, R a b → p b = p a) {l l' : List α} (h : List.Rel₂ R l l') :
    List.Rel₂ R (l.filter p) (l'.filter p) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.filter_cons, hp _ _ hab]
    split
    · exact .cons hab ih
    · exact ih

/-- Events made from related elements are related. -/
theorem EvRel.map {α β : Type} {R : α → β → Prop} {g : α → Event Core.Expression}
    {g' : β → Event Core.Expression} (hg : ∀ a b, R a b → SameCond (g a) (g' b)) {l : List α}
    {l' : List β} (h : List.Rel₂ R l l') : EvRel (l.map g) (l'.map g') := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hg _ _ hab) ih

/-- Related expressions evaluate, after their erasure, to the same values. -/
theorem evalExpressions_rel {Γ : UnorderedProgram} {f : Fac} {σ : Store} {args args' : List Expr}
    (h : List.Rel₂ (ExprRel Γ) args args') {vs : List SemValue}
    (hE : EvalExpressions (P := Core.Expression) f σ (args.map (Sem.eraseExpr Γ)) vs) :
    EvalExpressions (P := Core.Expression) f σ (args'.map (Sem.eraseExpr Γ)) vs := by
  induction h generalizing vs with
  | nil => exact hE
  | cons hab _ ih =>
    cases hE with
    | eval_some hd hv hs =>
      exact .eval_some (hab.getFvars ▸ hd) ((hab.eval f σ).trans hv) (ih hs)

/-- Related procedures have the same `modifies` frame. -/
theorem ProcRel.modifiesOf {Γ : UnorderedProgram} {p p' : Procedure}
    (h : ProcRel Γ p p') : p'.modifiesOf = p.modifiesOf := by
  rw [h.eq]
  rfl

/-- Related procedures have the same outputs that are not inputs. -/
theorem ProcRel.chosenOutputs {Γ : UnorderedProgram} {p p' : Procedure}
    (h : ProcRel Γ p p') : chosenOutputs p' = chosenOutputs p := by
  rw [h.eq]
  rfl

/-- Related procedures have the same targets of their outputs that are not inputs. -/
theorem ProcRel.outOnlyLhs {Γ : UnorderedProgram} {p p' : Procedure}
    (h : ProcRel Γ p p') : outOnlyLhs p' = outOnlyLhs p := by
  rw [h.eq]
  rfl

/-- Related procedures both have a body or both have none. -/
theorem ProcRel.body_isNone {Γ : UnorderedProgram} {p p' : Procedure}
    (h : ProcRel Γ p p') : p'.body.isNone = p.body.isNone := by
  have hb := h.body
  unfold BodyOptRel at hb
  rcases hb.cases with ⟨h1, h2⟩ | ⟨_, _, h1, h2, -⟩ <;> rw [h1, h2] <;> rfl

/-- The contracts of related procedures read the same globals. -/
theorem ProcRel.contractReads {Γ : UnorderedProgram} {p p' : Procedure}
    (h : ProcRel Γ p p') (gs : List String) : p'.contractReads gs = p.contractReads gs := by
  obtain ⟨-, hin, hout, -⟩ := h.same
  have hconds : List.Rel₂ (ExprRel Γ) (p.requires.map (·.cond) ++ p.ensures.map (·.cond))
      (p'.requires.map (·.cond) ++ p'.ensures.map (·.cond)) :=
    (rel₂_map (fun _ _ h => h.2) h.requires).append (rel₂_map (fun _ _ h => h.2) h.ensures)
  unfold Procedure.contractReads
  dsimp only
  rw [hin, hout]
  congr 1
  funext g
  rw [any_rel₂ (fun a b hab => by rw [show HasFvars.getFvars (P := CortexExpression) b =
    HasFvars.getFvars (P := CortexExpression) a from hab.fvs]) hconds]

/-- Related commands have the same metadata. -/
theorem CmdRel.md {Γ : UnorderedProgram} {c c' : IRCmd}
    (h : CmdRel Γ c c') : Sem.IRCmd.md c' = Sem.IRCmd.md c := by
  cases c <;> cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  case cmd.cmd b b' =>
    cases b <;> cases b' <;> simp only [BaseRel] at h <;> (try exact h.elim)
    all_goals first
      | (obtain ⟨-, -, rfl, -⟩ := h; rfl)
      | (obtain ⟨-, rfl, -⟩ := h; rfl)
  all_goals simp only [Sem.IRCmd.md, h]

/-! ## What the relation reads of related programs -/

/-- An expression whose annotation-free form is that of a read of the field `f` with the
metadata `m` is such a read. -/
private theorem strip_field_inv {m : Core.ExpressionMetadata} {ty : Option LMonoTy}
    {f : FieldRef} {r e : Expr} (h : stripTys e = stripTys (.read m (.field r f) ty)) :
    ∃ r' ty', e = .read m (.field r' f) ty' := by
  cases e with
  | read m' l ty' =>
    cases l with
    | field r' f' =>
      simp only [stripTys, stripLocTys, LExpr.read.injEq, Location.field.injEq] at h
      obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := h
      exact ⟨r', ty', rfl⟩
    | _ => simp [stripTys, stripLocTys] at h
  | _ => simp [stripTys] at h

/-- A base command related to an assignment of a read of the field `r` to the variable `x`
assigns a read of `r`, with the same metadata, to `x`. -/
private theorem BaseRel.fieldRead_inv {Γ : UnorderedProgram} {c : Cmd CortexExpression}
    {x : Core.Expression.Ident}
    {m : Core.ExpressionMetadata} {o : Expr} {r : FieldRef} {ty : Option LMonoTy} {md : MD}
    (h : BaseRel Γ (.set (.var x) (.det (.read m (.field o r) ty)) md) c) :
    ∃ o' ty', c = .set (.var x) (.det (.read m (.field o' r) ty')) md := by
  cases c with
  | set l e md' =>
    obtain ⟨hl, rfl, he⟩ := h
    cases l with
    | var x' =>
      cases e with
      | det e =>
        obtain ⟨o', ty', rfl⟩ := strip_field_inv he.2
        exact ⟨o', ty', by rw [show x' = x from hl]⟩
      | nondet => exact he.elim
    | _ => exact hl.elim
  | _ => exact h.elim

/-- A base command related by `BaseRel` to an assignment of a read of the field `r` to the
variable `x` assigns a read of `r`, with the same metadata, to `x`. -/
private theorem BaseRel.fieldRead_inv' {Γ : UnorderedProgram} {c : Cmd CortexExpression}
    {x : Core.Expression.Ident}
    {m : Core.ExpressionMetadata} {o : Expr} {r : FieldRef} {ty : Option LMonoTy} {md : MD}
    (h : BaseRel Γ c (.set (.var x) (.det (.read m (.field o r) ty)) md)) :
    ∃ o' ty', c = .set (.var x) (.det (.read m (.field o' r) ty')) md := by
  cases c with
  | set l e md' =>
    obtain ⟨hl, rfl, he⟩ := h
    cases l with
    | var x' =>
      cases e with
      | det e =>
        obtain ⟨o', ty', rfl⟩ := strip_field_inv he.2.symm
        exact ⟨o', ty', by rw [show x = x' from hl]⟩
      | nondet => exact he.elim
    | _ => exact hl.elim
  | _ => exact h.elim

/-- A base command that `IRCmd.fieldRead?` reads as a field read is an assignment of a read of
that field to that variable. -/
private theorem fieldRead?_some {c : Cmd CortexExpression} {x : Core.Expression.Ident}
    {o : Expr} {r : FieldRef} {md : MD} (h : (IRCmd.cmd c).fieldRead? = some (x, o, r, md)) :
    ∃ m ty, c = .set (.var x) (.det (.read m (.field o r) ty)) md := by
  unfold IRCmd.fieldRead? at h
  split at h
  · rename_i heq
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    cases heq
    exact ⟨_, _, rfl⟩
  · cases h

mutual
/-- **Related expressions have the same Core term as constraints with given ranges**
(`LocExpr.lowerRangeWith`): the relation reads their operators, binders and variables alike. -/
private theorem lowerRangeWith_rel {Γ : UnorderedProgram} (R : Option LMonoTy → Option CExpr) :
    ∀ e e' : Expr, ExprRel Γ e e' → LocExpr.lowerRangeWith Γ R e' = LocExpr.lowerRangeWith Γ R e
  | .const m c, e', h | .bvar m c, e', h => by
    have hs := h.2
    cases e' <;> simp only [stripTys, reduceCtorEq] at hs
    all_goals (obtain ⟨rfl, rfl⟩ := hs; rfl)
  | .op m o ty, e', h => by
    cases e' with
    | op m' o' ty' =>
      have hs := h.2
      simp only [stripTys, LExpr.op.injEq, and_true] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have h1 := h.1
      simp only [Sem.eraseExpr, LocExpr.lower] at h1
      simp only [LocExpr.lowerRangeWith]
      cases hf : Γ.findStateFunc? o'.name with
      | some f => rfl
      | none =>
        simp only [hf, LExpr.eraseFvarTys, LExpr.op.injEq, true_and] at h1
        rw [h1]
    | _ => simp [ExprRel, stripTys] at h
  | .read m l ty, e', h => by
    cases e' with
    | read m' l' ty' =>
      have hs := h.2
      simp only [stripTys, LExpr.read.injEq, and_true] at hs
      obtain ⟨rfl, hl⟩ := hs
      simp only [LocExpr.lowerRangeWith]
      exact lowerRangeWith_rel_read R _ ty ty' l l' h hl
    | _ => simp [ExprRel, stripTys] at h
  | .abs m n ty b, e', h => by
    cases e' with
    | abs m' n' ty' b' =>
      have hs := h.2
      simp only [stripTys, LExpr.abs.injEq] at hs
      obtain ⟨rfl, rfl, -, -⟩ := hs
      obtain ⟨ht, hb⟩ := ExprRel.abs_iff.1 h
      simp only [LocExpr.lowerRangeWith, ht, lowerRangeWith_rel R b b' hb]
    | _ => simp [ExprRel, stripTys] at h
  | .quant m k n ty tr b, e', h => by
    cases e' with
    | quant m' k' n' ty' tr' b' =>
      have hs := h.2
      simp only [stripTys, LExpr.quant.injEq] at hs
      obtain ⟨rfl, rfl, rfl, -, -, -⟩ := hs
      obtain ⟨rfl, htr, hb⟩ := ExprRel.quant_iff.1 h
      simp only [LocExpr.lowerRangeWith, lowerRangeWith_rel R tr tr' htr,
        lowerRangeWith_rel R b b' hb]
    | _ => simp [ExprRel, stripTys] at h
  | .app m a b, e', h => by
    cases e' with
    | app m' a' b' =>
      have hs := h.2
      simp only [stripTys, LExpr.app.injEq] at hs
      obtain ⟨rfl, -, -⟩ := hs
      obtain ⟨ha, hb⟩ := ExprRel.app_iff.1 h
      simp only [LocExpr.lowerRangeWith, lowerRangeWith_rel R a a' ha, lowerRangeWith_rel R b b' hb]
    | _ => simp [ExprRel, stripTys] at h
  | .ite m c t u, e', h => by
    cases e' with
    | ite m' c' t' u' =>
      have hs := h.2
      simp only [stripTys, LExpr.ite.injEq] at hs
      obtain ⟨rfl, -, -, -⟩ := hs
      obtain ⟨hc, ht, hu⟩ := ExprRel.ite_iff.1 h
      simp only [LocExpr.lowerRangeWith, lowerRangeWith_rel R c c' hc, lowerRangeWith_rel R t t' ht,
        lowerRangeWith_rel R u u' hu]
    | _ => simp [ExprRel, stripTys] at h
  | .eq m a b, e', h => by
    cases e' with
    | eq m' a' b' =>
      have hs := h.2
      simp only [stripTys, LExpr.eq.injEq] at hs
      obtain ⟨rfl, -, -⟩ := hs
      obtain ⟨ha, hb⟩ := ExprRel.eq_iff.1 h
      simp only [LocExpr.lowerRangeWith, lowerRangeWith_rel R a a' ha, lowerRangeWith_rel R b b' hb]
    | _ => simp [ExprRel, stripTys] at h
/-- `lowerRangeWith_rel` for the reads of related locations. -/
private theorem lowerRangeWith_rel_read {Γ : UnorderedProgram} (R : Option LMonoTy → Option CExpr)
    (m : Core.ExpressionMetadata) (ty ty' : Option LMonoTy) :
    ∀ l l' : Location, ExprRel Γ (.read m l ty) (.read m l' ty') →
      stripLocTys l' = stripLocTys l →
      Location.lowerRangeWith Γ R m l' = Location.lowerRangeWith Γ R m l
  | .field r f, .field r' f', h, hl => by
    simp only [stripLocTys, Location.field.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp only [Location.lowerRangeWith, lowerRangeWith_rel R r r' (ExprRel.field_iff.1 h)]
  | .field _ _, .var _, _, hl | .field _ _, .elem .., _, hl | .field _ _, .stateAt .., _, hl => by
    simp [stripLocTys] at hl
  | .var _, l', _, hl | .elem .., l', _, hl | .stateAt .., l', _, hl => by
    cases l' <;> simp_all [stripLocTys, Location.lowerRangeWith]
end

/-- **Related expressions have the same Core term as constraints at a fuel**
(`LocExpr.lowerRangeF`). -/
private theorem lowerRangeF_rel {Γ : UnorderedProgram} (fuel : Nat) (e e' : Expr)
    (h : ExprRel Γ e e') : LocExpr.lowerRangeF Γ fuel e' = LocExpr.lowerRangeF Γ fuel e := by
  cases fuel <;> simp only [LocExpr.lowerRangeF] <;> exact lowerRangeWith_rel _ e e' h

/-- **Related expressions have the same Core term as constraints** (`LocExpr.lowerRange`): the
relation reads their operators, binders and variables alike. -/
private theorem lowerRange_rel {Γ : UnorderedProgram} :
    ∀ e e' : Expr, ExprRel Γ e e' → LocExpr.lowerRange Γ e' = LocExpr.lowerRange Γ e :=
  fun e e' h => lowerRangeF_rel _ e e' h

/-- Related constrained types give the same class at the end of the chain of bases
(`classBase?`). -/
private theorem classBase?_rel {Γ : UnorderedProgram} {cs cs' : List ConstrainedDecl}
    (hcs : List.Rel₂ (ConsRel Γ) cs cs') (classes : List TypeName) :
    ∀ n k, classBase? classes cs' n k = classBase? classes cs n k
  | _, 0 => rfl
  | n, k + 1 => by
    have hf := find?_optRel (p := (·.name == n)) (fun _ _ h => by rw [h.same.1]) hcs
    simp only [classBase?]
    have ih : ∀ n, classBase? classes cs' n k = classBase? classes cs n k :=
      fun n => classBase?_rel hcs classes n k
    generalize cs.find? (·.name == n) = o at hf
    generalize cs'.find? (·.name == n) = o' at hf
    match o, o', hf with
    | none, none, _ => rfl
    | some _, none, hf => exact hf.elim
    | none, some _, hf => exact hf.elim
    | some c, some c', hf =>
      have hb : c'.base = c.base := hf.same.2.1
      simp only [ih]
      rcases c with ⟨_, base, _⟩; rcases c' with ⟨_, base', _⟩
      dsimp only at hb; subst hb
      obtain ⟨vs, t⟩ := base'
      cases t <;> try rfl
      rename_i b args
      cases args <;> rfl

namespace ProgRel

variable {Γ Γ' : UnorderedProgram} (hc : ProgRel Γ Γ')
include hc

/-- Related programs have the same composites. -/
theorem composites_eq : Γ'.composites = Γ.composites := congrArg (·.composites) hc.eq

/-- Related programs have the same globals. -/
theorem globals_eq : Γ'.globals = Γ.globals := congrArg (·.globals) hc.eq

/-- Related programs read types alike. -/
theorem eraseMono_eq : Sem.eraseMono Γ' = Sem.eraseMono Γ := by
  funext t
  simp only [Sem.eraseMono, constrainedValueTy_rel hc.cons,
    HeapExplicit.eraseRefs_congr hc.composites_eq]

/-- Related programs give quantifier binders the same ranges (`quantRange`): related constrained
types have related constraints, which give the same Core terms (`lowerRange_rel`). -/
theorem quantRange_eq : quantRange Γ' = quantRange Γ := by
  have hm := hc.eraseMono_eq
  have hk := hc.composites_eq
  have hs : Γ'.stateFunctions = Γ.stateFunctions := congrArg (·.stateFunctions) hc.eq
  have hb := binderTags_congr hm hk
  have hsub := UnorderedProgram.isSubtype_congr hk
  have hr : classRange Γ' = classRange Γ := by
    funext c o s; simp only [classRange, hk, hsub]
  have hany : ∀ c, Γ'.constrained.any (·.name == c) = Γ.constrained.any (·.name == c) := by
    intro c
    have hcs := hc.cons
    generalize Γ.constrained = cs at hcs
    generalize Γ'.constrained = cs' at hcs
    induction hcs with
    | nil => rfl
    | cons h _ ih => simp only [List.any_cons, h.same.1, ih]
  have hlen : Γ'.constrained.length = Γ.constrained.length := hc.cons.length_eq.symm
  have hh : hasRangeTy Γ' = hasRangeTy Γ := by
    funext ty
    cases ty with
    | none => rfl
    | some t => cases t <;> simp only [hasRangeTy, hany]
  have hrw : ∀ P, rangeWith Γ' P = rangeWith Γ P := by
    intro P; funext ty h
    unfold rangeWith
    simp only [hb, hany, hk, hsub, hlen, classBase?_rel hc.cons]
  have hpw : ∀ L : Expr → Option CExpr, (∀ e e', ExprRel Γ e e' → L e' = L e) →
      predRangeWith Γ' L = predRangeWith Γ L := by
    intro L hL; funext c
    have ha := atomsFuel_rel hc.cons (ExprRel.refl Γ (mkFvar quantRangeVar))
      (Γ.constrained.length + 1) c
    have hm : (rangeAtoms Γ' c).mapM L = (rangeAtoms Γ c).mapM L := by
      simp only [rangeAtoms, hlen]
      generalize atomsFuel Γ.constrained c (mkFvar quantRangeVar) (Γ.constrained.length + 1) = l
        at ha
      generalize atomsFuel Γ'.constrained c (mkFvar quantRangeVar) (Γ.constrained.length + 1) = l'
        at ha
      induction ha with
      | nil => rfl
      | cons hab _ ih => simp only [List.map_cons, List.mapM_cons, hL _ _ hab.2, ih]
    simp only [predRangeWith, hm]
  have hF : ∀ n, LocExpr.lowerRangeF Γ' n = LocExpr.lowerRangeF Γ n := by
    intro n
    induction n with
    | zero => funext e; exact LocExpr.lowerRangeWith_congr hm hs (findField?_congr hk) hb hh _ e
    | succ n ih =>
      funext e
      simp only [LocExpr.lowerRangeF, ih, hpw _ (lowerRangeF_rel n), hrw]
      exact LocExpr.lowerRangeWith_congr hm hs (findField?_congr hk) hb hh _ e
  have hl : LocExpr.lowerRange Γ' = LocExpr.lowerRange Γ := by
    funext e; simp only [LocExpr.lowerRange, hlen, hF]
  have hpred : ∀ c, predRange Γ' c = predRange Γ c := by
    intro c
    have ha := atomsFuel_rel hc.cons (ExprRel.refl Γ (mkFvar quantRangeVar))
      (Γ.constrained.length + 1) c
    have hm : (rangeAtoms Γ' c).mapM (LocExpr.lowerRange Γ) =
        (rangeAtoms Γ c).mapM (LocExpr.lowerRange Γ) := by
      simp only [rangeAtoms, hlen]
      generalize atomsFuel Γ.constrained c (mkFvar quantRangeVar) (Γ.constrained.length + 1) = l
        at ha
      generalize atomsFuel Γ'.constrained c (mkFvar quantRangeVar) (Γ.constrained.length + 1) = l'
        at ha
      induction ha with
      | nil => rfl
      | cons hab _ ih => simp only [List.map_cons, List.mapM_cons, lowerRange_rel _ _ hab.2, ih]
    simp only [predRange, hl, hm]
  funext ty s
  unfold quantRange
  simp only [hb, hany, hk, hr, hlen, classBase?_rel hc.cons, hpred]

/-- The calls of the output's operators and quantifiers read what those of the input read. -/
theorem sfReads : Γ'.sfReads = Γ.sfReads :=
  UnorderedProgram.sfReads_congr (congrArg (·.stateFunctions) hc.eq)
    (binderTags_congr hc.eraseMono_eq hc.composites_eq) hc.quantRange_eq

/-- Related programs read type schemes alike. -/
theorem eraseTy_eq : Sem.eraseTy Γ' = Sem.eraseTy Γ := by
  funext t; cases t; simp only [Sem.eraseTy, hc.eraseMono_eq]

/-- Related programs read expressions alike. -/
theorem eraseExpr_eq : Sem.eraseExpr Γ' = Sem.eraseExpr Γ := by
  funext e
  exact LocExpr.lower_congr hc.eraseMono_eq (fun r => by rw [hc.eq]; rfl)
    (congrArg (·.stateFunctions) hc.eq) hc.composites_eq hc.quantRange_eq e

/-- Related expressions read the heap alike. -/
theorem readsHeapE_rel {e e' : Expr} (he : ExprRel Γ e e') : readsHeapE Γ' e' = readsHeapE Γ e := by
  have hv := congrArg LExpr.LExpr.getVars he.1
  rw [LExpr.getVars_eraseFvarTys, LExpr.getVars_eraseFvarTys, getVars_eq_freeVars_idents,
    getVars_eq_freeVars_idents] at hv
  have hx : ∀ g : Core.Expression.Expr, (LExpr.freeVars g).any (·.1 == heapIdent) =
      ((LExpr.freeVars g).map Prod.fst).any (· == heapIdent) := fun g => by
    simp [List.any_map, Function.comp_def]
  simp only [readsHeapE, hc.eraseExpr_eq, hx, hv]

/-- Related programs read at a field the constraint of the same type. -/
theorem readTy_eq : readTy Γ' = readTy Γ := by
  have hn : isCompositeName Γ' = isCompositeName Γ := by
    funext n; simp only [isCompositeName, isClassName, hc.composites_eq]
  funext t
  simp only [readTy, readTyOf, ← hc.cons.length_eq]
  refine firstOkTy_rel (fun c c' h => ⟨?_, h.same.1⟩) (chainFuel_rel hc.cons _ t)
  simp only [readOk, hn, hc.readsHeapE_rel h.2.1, h.same.2.2.2.1, h.same.1]

/-- Related programs read base commands alike. -/
theorem eraseCmd_eq : eraseCmd Γ' = eraseCmd Γ := by
  funext c
  exact eraseCmd_congr hc.eraseMono_eq (fun r => by rw [hc.eq]; rfl) (congrArg (·.stateFunctions)
      hc.eq) hc.composites_eq hc.quantRange_eq c

/-- Related programs evaluate alike. -/
theorem ceval_eq : Sem.ceval Γ' = Sem.ceval Γ := by
  funext f σ e; simp only [Sem.ceval, hc.eraseExpr_eq]

/-- Related programs have the same field types. -/
theorem fieldMonoTy_eq : fieldMonoTy Γ' = fieldMonoTy Γ := by
  funext d; simp only [fieldMonoTy, hc.eraseMono_eq]

/-- Related programs have the same composites by name. -/
theorem findComposite_eq : Γ'.findComposite? = Γ.findComposite? := by
  rw [hc.eq]; rfl

/-- Related programs have the same fields. -/
theorem findField_eq : Γ'.findField? = Γ.findField? := by
  rw [hc.eq]; rfl

/-- Related programs give values the same classes. -/
theorem semDynType_eq : semDynType Γ' = semDynType Γ := by
  rw [hc.eq]; rfl

/-- Related programs give values the same types. -/
theorem semDynTy_eq : semDynTy Γ' = semDynTy Γ := by
  rw [hc.eq]; rfl

/-- Related programs tag heaps alike. -/
theorem wellTagged_eq : WellTagged Γ' = WellTagged Γ := by
  rw [hc.eq]; rfl

/-- Related programs have the same fields with their declarations. -/
theorem programFields_eq : programFields Γ' = programFields Γ := by
  rw [hc.eq]; rfl

/-- Related programs have the same components of element types. -/
theorem component?_eq : Γ'.component? = Γ.component? := by
  funext t
  cases t with
  | tcons n args =>
    cases args with
    | nil =>
      simp only [UnorderedProgram.component?]
      refine OptRel.bind_eq (fun _ _ h => ?_)
        (find?_optRel (p := (·.name == n)) (fun _ _ h => by rw [h.same.1]) hc.cons)
      rw [h.same.2.1, h.same.2.2.2.2]
    | cons => rfl
  | _ => rfl

/-- Related programs have the same subtyping of composites. -/
theorem isSubtype_eq : Γ'.isSubtype = Γ.isSubtype :=
  HeapExplicit.isSubtype_congr hc.composites_eq

/-- Related programs have the same subtyping. -/
theorem isSubtypeTy_eq : Γ'.isSubtypeTy = Γ.isSubtypeTy := by
  have hcomp := hc.component?_eq
  have hsub := hc.isSubtype_eq
  have ha : Γ'.covariantArrays = Γ.covariantArrays := congrArg (·.covariantArrays) hc.eq
  have hp : Γ'.arrayParents = Γ.arrayParents := congrArg (·.arrayParents) hc.eq
  have hgo : ∀ n a b, UnorderedProgram.isSubtypeTy.go Γ' n a b =
      UnorderedProgram.isSubtypeTy.go Γ n a b := by
    intro n a b
    fun_induction UnorderedProgram.isSubtypeTy.go Γ' n a b <;>
      simp_all [UnorderedProgram.isSubtypeTy.go]
  have hk : Γ'.constrained.filterMap (·.component) = Γ.constrained.filterMap (·.component) :=
    filterMap_rel₂ (fun _ _ h => h.same.2.2.2.2) hc.cons
  funext a b
  simp only [UnorderedProgram.isSubtypeTy, hgo, hk]

/-- Related programs have the same components. -/
theorem componentOf_eq : Γ'.componentOf = Γ.componentOf := by
  funext t; simp only [UnorderedProgram.componentOf, hc.component?_eq]

/-- Related programs test types alike. -/
theorem typeTest_eq : TypeTest Γ' = TypeTest Γ := by
  funext f v t b; simp only [TypeTest, hc.semDynTy_eq, hc.isSubtypeTy_eq]

/-- Related programs test components alike. -/
theorem componentTest_eq : ComponentTest Γ' = ComponentTest Γ := by
  funext f v a b; simp only [ComponentTest, hc.semDynTy_eq, hc.isSubtypeTy_eq, hc.componentOf_eq]

/-- Related programs read fields with the same events. -/
theorem readEvents_eq : readEvents Γ' = readEvents Γ := by
  funext; simp only [readEvents, hc.fieldMonoTy_eq, hc.eraseExpr_eq]

/-- Related programs check indices with the same events. -/
theorem boundsEvents_eq : boundsEvents Γ' = boundsEvents Γ := by
  funext; simp only [boundsEvents, hc.eraseExpr_eq]

/-- Related programs check lengths with the same events. -/
theorem negLenEvents_eq : negLenEvents Γ' = negLenEvents Γ := by
  funext; simp only [negLenEvents, hc.eraseExpr_eq]

/-- Related programs give a new object the same fields. -/
theorem newFields_eq : newFields Γ' = newFields Γ := by
  funext ty; simp only [newFields, hc.isSubtypeTy_eq, hc.programFields_eq]

/-- Related programs read the same entry values. -/
theorem entryOld_eq : entryOld Γ' = entryOld Γ := by
  funext ins outs σ x; simp only [entryOld, hc.globals_eq]

/-- Related programs have the same array types. -/
theorem arrayTys_eq : arrayTys Γ' = arrayTys Γ := by
  have hk : Γ'.constrained.flatMap (fun c => tysArrayTys [c.base]) =
      Γ.constrained.flatMap (fun c => tysArrayTys [c.base]) :=
    (hc.cons.flatMap_eq fun _ _ h => by rw [h.same.2.1]).symm
  have hp : Γ'.procedures.flatMap procArrayTys = Γ.procedures.flatMap procArrayTys :=
    (hc.procs.flatMap_eq fun _ _ h => h.arrayTys.symm).symm
  simp only [arrayTys, hk, hp, hc.composites_eq, hc.globals_eq]

/-- Related programs have the same element types. -/
theorem elemTys_eq : elemTys Γ' = elemTys Γ := by
  simp only [elemTys, hc.arrayTys_eq, hc.eraseMono_eq]

/-- Related programs close heaps alike. -/
theorem heapClosed_eq : HeapClosed Γ' = HeapClosed Γ := by
  funext f h
  simp only [HeapClosed, hc.fieldMonoTy_eq, hc.elemTys_eq, hc.findField_eq]

/-- Related programs check the constraints of values alike. -/
theorem checkedConstraint_eq : CheckedConstraint Γ' = CheckedConstraint Γ := by
  funext f t w
  have key : ∀ u, (∀ p, pred Γ'.constrained u (mkFvar "$w") true = some p →
        (∀ ty, (heapIdent, ty) ∉ (Sem.eraseExpr Γ p).freeVars) →
        apiHolds f [("$w", w)] (Sem.eraseExpr Γ p)) =
      (∀ p, pred Γ.constrained u (mkFvar "$w") true = some p →
        (∀ ty, (heapIdent, ty) ∉ (Sem.eraseExpr Γ p).freeVars) →
        apiHolds f [("$w", w)] (Sem.eraseExpr Γ p)) := fun u => by
    have hr := pred_rel hc.cons (ExprRel.refl Γ (mkFvar "$w")) u true
    rcases hr.cases with ⟨h1, h2⟩ | ⟨p, p', h1, h2, hp⟩
    · simp [h1, h2]
    · simp only [h1, h2, Option.some.injEq, forall_eq']
      have hv := congrArg LExpr.LExpr.getVars hp.1
      rw [LExpr.getVars_eraseFvarTys, LExpr.getVars_eraseFvarTys, getVars_eq_freeVars_idents,
        getVars_eq_freeVars_idents] at hv
      have hfr : ∀ e : Expr, (∀ ty, (heapIdent, ty) ∉ (Sem.eraseExpr Γ e).freeVars) ↔
          heapIdent ∉ (Sem.eraseExpr Γ e).freeVars.map Prod.fst := fun e => by
        simp only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists]
      rw [hfr p', hfr p, hv]
      unfold apiHolds apiEval; rw [hp.eval]
  simp only [CheckedConstraint, hc.eraseExpr_eq, hc.readTy_eq]
  apply propext
  constructor
  · intro h u p hu; exact cast (key u) (h u · hu) p
  · intro h u p hu; exact cast (key u).symm (h u · hu) p

/-- Related programs constrain the fields of objects alike. -/
theorem objConstrained_eq : ObjConstrained Γ' = ObjConstrained Γ := by
  funext f h o
  simp only [ObjConstrained, hc.composites_eq, hc.findField_eq, hc.isSubtypeTy_eq,
    hc.fieldMonoTy_eq, hc.checkedConstraint_eq]

/-- Related programs bound the heaps of abstract calls alike. -/
theorem cortexGrows_eq : CortexGrows Γ' = CortexGrows Γ := by
  funext f h h'
  simp only [CortexGrows, HeapConstrained, hc.wellTagged_eq, hc.heapClosed_eq,
    hc.objConstrained_eq]

/-- Related programs have the same names of the heap API. -/
theorem heapApiNames_eq : heapApiNames Γ' = heapApiNames Γ := by
  simp only [heapApiNames, hc.programFields_eq, hc.arrayTys_eq]

/-- Related programs find related procedures by name, or none in both. -/
theorem findProcedure_rel (n : ProcName) :
    OptRel (ProcRel Γ) (Γ.findProcedure? n) (Γ'.findProcedure? n) :=
  find?_optRel (fun _ _ h => by rw [h.same.1]) hc.procs

/-- Related programs have the same ancestors of composites. -/
theorem ancestors_eq : Γ'.ancestors = Γ.ancestors := by
  have hpar : Γ'.parents = Γ.parents := by
    funext n; simp only [UnorderedProgram.parents, hc.findComposite_eq]
  have hgo : ∀ k fr sn, UnorderedProgram.ancestors.go Γ' k fr sn =
      UnorderedProgram.ancestors.go Γ k fr sn := by
    intro k
    induction k with
    | zero => intro fr sn; rfl
    | succ k ih => intro fr sn; cases fr <;> simp only [UnorderedProgram.ancestors.go, ih, hpar]
  funext n; simp only [UnorderedProgram.ancestors, hgo, hpar, hc.composites_eq]

/-- Related programs dispatch alike. -/
theorem dispatch_eq : Γ'.dispatch = Γ.dispatch := by
  have hiso : ∀ n, (Γ'.findProcedure? n).isSome = (Γ.findProcedure? n).isSome := fun n => by
    have h := hc.findProcedure_rel n
    revert h
    cases Γ.findProcedure? n <;> cases Γ'.findProcedure? n <;> simp [OptRel]
  funext o m t
  simp only [UnorderedProgram.dispatch, UnorderedProgram.dispatchTargets,
    UnorderedProgram.overriders, hiso, hc.isSubtypeTy_eq, hc.ancestors_eq, hc.isSubtype_eq,
    hc.composites_eq]

/-- Related programs name the same constrained types. -/
theorem constrainedName_eq : constrainedName? Γ' = constrainedName? Γ := by
  funext t
  simp only [constrainedName?]
  congr 1
  funext n
  exact any_rel₂ (fun _ _ h => by rw [h.same.1]) hc.cons

/-- Related programs give the same constrained parameters to a procedure. -/
theorem procConstrained_eq : procConstrained Γ' = procConstrained Γ := by
  funext q
  have h := find?_optRel (p := (·.name == q)) (fun _ _ h => by rw [h.same.1]) hc.procs.reverse
  simp only [procConstrained]
  revert h
  cases (Γ.procedures.reverse.find? (·.name == q)) <;>
    cases (Γ'.procedures.reverse.find? (·.name == q)) <;> simp only [OptRel] <;> intro h
  all_goals first | trivial | exact h.elim | skip
  rw [h.same.2.1, h.same.2.2.1, hc.constrainedName_eq]

/-- Related programs add constrained variables alike. -/
theorem addConstrainedVar_eq : addConstrainedVar Γ' = addConstrainedVar Γ := by
  funext m x t; simp only [addConstrainedVar, hc.constrainedName_eq]

/-- Related programs and related bodies have the same constrained variables. -/
theorem constrainedVars_rel (ps : List (Core.Expression.Ident × LTy)) {b b' : Option Body}
    (hb : BodyOptRel Γ b b') : constrainedVars Γ' ps b' = constrainedVars Γ ps b := by
  unfold constrainedVars
  rw [hc.addConstrainedVar_eq]
  revert hb
  unfold BodyOptRel
  cases b <;> cases b' <;> simp only [OptRel] <;> intro hb
  all_goals first | trivial | exact hb.elim | skip
  refine foldl_rel₂ (fun m _ _ hl => ?_) hb.2.1 _
  refine foldl_rel₂ (fun m c c' hc => ?_) hl.2.1 _
  cases c <;> cases c' <;> (try rename_i a a'; cases a <;> cases a') <;>
    simp_all [CmdRel, BaseRel]

/-- Related procedures of related programs have the same constrained variables. -/
theorem procVars_rel {p p' : Procedure} (h : ProcRel Γ p p') : procVars Γ' p' = procVars Γ p := by
  simp only [procVars, h.same.2.1, h.same.2.2.1, hc.constrainedVars_rel _ h.body]

/-- Related checks, run in the same state, have related events. -/
theorem checkEvents_rel {cs cs' : List (Cmd CortexExpression)} (h : List.Rel₂ (BaseRel Γ) cs cs')
    (f : Fac) (σ : Store) : EvRel (checkEvents Γ cs f σ) (checkEvents Γ' cs' f σ) := by
  unfold checkEvents EvRel
  rw [hc.eraseCmd_eq]
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.flatMap_cons]
    exact (hab.emitted f σ).append ih

/-- Related checks, each run in the store it reads, have related events. -/
theorem stateCheckEvents_rel {cs cs' : List (Cmd CortexExpression)}
    (h : List.Rel₂ (BaseRel Γ) cs cs') (s : CState) :
    EvRel (stateCheckEvents Γ cs s) (stateCheckEvents Γ' cs' s) := by
  unfold stateCheckEvents
  induction h with
  | nil => exact EvRel.nil
  | cons hab _ ih =>
    simp only [List.flatMap_cons]
    rw [congrFun hc.eraseCmd_eq, hab.readsHeap]
    exact (hc.checkEvents_rel (.cons hab .nil) _ _).append ih

/-- **The checks of a constrained type on related expressions are related.** -/
theorem checkOf_rel {e e' : Expr} (he : ExprRel Γ e e') (a : Bool) (t : String) (md : MD) :
    List.Rel₂ (BaseRel Γ) (checkOf Γ a t e md) (checkOf Γ' a t e' md) := by
  unfold checkOf
  rcases (pred_rel (semConstrained_rel hc.composites_eq hc.cons) he t a).cases with
    ⟨h1, h2⟩ | ⟨p, p', h1, h2, hp⟩
  · rw [h1, h2]; exact .nil
  · rw [h1, h2, constraintMd_rel hc.cons]; cases a <;> exact .cons ⟨rfl, rfl, hp⟩ .nil

/-- The assumptions at reads of related expressions are related. -/
theorem readCheckOf_rel {e e' : Expr} (he : ExprRel Γ e e') (t : String) (md : MD) :
    List.Rel₂ (BaseRel Γ) (readCheckOf Γ t e md) (readCheckOf Γ' t e' md) := by
  simp only [readCheckOf, hc.readTy_eq]
  cases readTy Γ t with
  | none => exact .nil
  | some u => exact hc.checkOf_rel he false u md

/-- The checks of related casts are related. -/
theorem castCheckOf_rel {e e' : Expr} (he : ExprRel Γ e e') (m : CastMode) (t : String)
    (md : MD) : List.Rel₂ (BaseRel Γ) (castCheckOf Γ m t e md) (castCheckOf Γ' m t e' md) := by
  cases m
  · exact hc.checkOf_rel he true t md
  · exact hc.readCheckOf_rel he t md

/-- The checks of a variable are related. -/
theorem checkVar_rel (vars : List (String × String)) (a : Bool) (x : Core.Expression.Ident)
    (md : MD) : List.Rel₂ (BaseRel Γ) (checkVar Γ vars a x md) (checkVar Γ' vars a x md) := by
  unfold checkVar
  split
  · exact hc.checkOf_rel (ExprRel.refl _ _) _ _ _
  · exact .nil

/-- The assumptions after nondeterministic writes of a variable are related. -/
theorem havocCheck_rel (vars : List (String × String)) (x : Core.Expression.Ident) (md : MD) :
    List.Rel₂ (BaseRel Γ) (havocCheck Γ vars x md) (havocCheck Γ' vars x md) := by
  unfold havocCheck
  split
  · exact hc.readCheckOf_rel (ExprRel.refl _ _) _ _
  · exact .nil

/-- The checks before calls with related arguments are related. -/
theorem callPreChecks_rel {args args' : List Expr} (h : List.Rel₂ (ExprRel Γ) args args')
    (q : ProcName) (md : MD) :
    List.Rel₂ (BaseRel Γ) (callPreChecks Γ q args md) (callPreChecks Γ' q args' md) := by
  unfold callPreChecks
  rw [hc.procConstrained_eq]
  refine List.Rel₂.flatMap ?_ (zip_rel₂ h _)
  rintro ⟨t?, a⟩ ⟨t', a'⟩ ⟨h1, ha⟩
  dsimp only at h1 ha ⊢
  subst h1
  cases t' with
  | none => exact .nil
  | some t => exact hc.checkOf_rel ha _ _ _

/-- The checks after a call are related. -/
theorem callPostChecks_rel (vars : List (String × String)) (lhs : List Core.Expression.Ident)
    (q : ProcName) (md : MD) :
    List.Rel₂ (BaseRel Γ) (callPostChecks Γ vars lhs q md) (callPostChecks Γ' vars lhs q md) := by
  have hf : ∀ {α : Type} (l : List α) {g g' : α → List (Cmd CortexExpression)},
      (∀ a, List.Rel₂ (BaseRel Γ) (g a) (g' a)) →
        List.Rel₂ (BaseRel Γ) (l.flatMap g) (l.flatMap g') := fun {_} l {_ _} hg =>
    List.Rel₂.flatMap (R := Eq) (fun a _ h => by subst h; exact hg a)
      (List.Rel₂.refl (fun _ => rfl) l)
  unfold callPostChecks
  rw [hc.procConstrained_eq]
  dsimp only
  refine rel₂_ite (rel₂_map (R := BaseRel Γ) (fun _ _ h => BaseRel.guardCheck h _) ?_) ?_
  all_goals refine hf _ fun a => ?_
  all_goals obtain ⟨t?, x⟩ := a
  all_goals refine List.Rel₂.append ?_ (rel₂_ite .nil (hc.checkVar_rel vars true x md))
  all_goals cases t? with
    | none => exact .nil
    | some t => exact hc.checkOf_rel (ExprRel.refl _ _) _ _ _

/-- **The checked forms of related base commands are related.** -/
theorem checkedBaseCmd_rel {c c' : Cmd CortexExpression} (h : BaseRel Γ c c')
    (vars : List (String × String)) :
    List.Rel₂ (BaseRel Γ) (checkedBaseCmd Γ vars c) (checkedBaseCmd Γ' vars c') := by
  have h0 := h
  cases c <;> cases c' <;> simp only [BaseRel] at h <;> (try exact h.elim)
  case init.init _ _ e _ _ _ e' _ =>
    obtain ⟨rfl, -, rfl, he⟩ := h
    cases e <;> cases e' <;> simp only [RhsRel] at he <;> (try exact he.elim)
    all_goals first
      | exact .cons h0 (hc.checkVar_rel _ _ _ _)
      | exact .cons h0 (hc.havocCheck_rel _ _ _)
  case set.set l e _ l' e' _ =>
    obtain ⟨hl, rfl, he⟩ := h
    cases e <;> cases e' <;> simp only [RhsRel] at he <;> (try exact he.elim) <;>
      cases l <;> cases l' <;> simp only [LocRel] at hl <;> (try exact hl.elim)
    all_goals first
      | (subst hl; exact .cons h0 (hc.checkVar_rel _ _ _ _))
      | (subst hl; exact .cons h0 (hc.havocCheck_rel _ _ _))
      | exact .cons h0 .nil
  all_goals exact .cons h0 .nil

/-- **Related `new`s write the same fields.** -/
theorem listedFields_rel {inits inits' : List (FieldRef × Expr)}
    (hi : List.Rel₂ (fun a b => b.1 = a.1 ∧ ExprRel Γ a.2 b.2) inits inits') (ty : TypeName) :
    listedFields Γ' ty inits' = listedFields Γ ty inits := by
  simp only [listedFields, hc.newFields_eq]
  congr 1; funext rd
  rcases (lookup_optRel (k := rd.1) hi).cases with ⟨h1, h2⟩ | ⟨_, _, h1, h2, -⟩ <;> simp [h1, h2]

/-- **Related `new`s check the same constraints.** -/
theorem newChecks_rel {inits inits' : List (FieldRef × Expr)}
    (hi : List.Rel₂ (fun a b => b.1 = a.1 ∧ ExprRel Γ a.2 b.2) inits inits') (ty : TypeName)
    (md : MD) : List.Rel₂ (BaseRel Γ) (newChecks Γ ty inits md) (newChecks Γ' ty inits' md) := by
  unfold newChecks
  rw [hc.listedFields_rel hi]
  induction listedFields Γ ty inits with
  | nil => exact .nil
  | cons rd l ih =>
    obtain ⟨r, d⟩ := rd
    refine List.Rel₂.append ?_ ih
    rcases (lookup_optRel (k := r) hi).cases with ⟨h1, h2⟩ | ⟨_, _, h1, h2, hee⟩
    · simp only [h1, h2]; exact .nil
    · simp only [h1, h2]; exact hc.checkOf_rel hee _ _ _

/-- **The checked forms of related commands are related.** -/
theorem checkedCmd_rel {c c' : IRCmd} (h : CmdRel Γ c c') (vars : List (String × String)) :
    List.Rel₂ (CmdRel Γ) (checkedCmd Γ vars c) (checkedCmd Γ' vars c') := by
  have h0 := h
  have hv : ∀ a x md, List.Rel₂ (CmdRel Γ) ((checkVar Γ vars a x md).map .cmd)
      ((checkVar Γ' vars a x md).map .cmd) := fun a x md =>
    BaseRel.map_cmd (hc.checkVar_rel vars a x md)
  have hk : ∀ x t md, List.Rel₂ (CmdRel Γ)
      ((readCheckOf Γ t (mkFvar x.name) md ++
        (if vars.lookup x.name == some t then [] else checkVar Γ vars true x md)).map .cmd)
      ((readCheckOf Γ' t (mkFvar x.name) md ++
        (if vars.lookup x.name == some t then [] else checkVar Γ' vars true x md)).map .cmd) :=
    fun x t md => BaseRel.map_cmd
      ((hc.readCheckOf_rel (ExprRel.refl _ _) _ _).append (rel₂_ite .nil (hc.checkVar_rel _ _ _ _)))
  cases c <;> cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  case cmd.cmd c c' =>
    rcases hf : (IRCmd.cmd c).fieldRead? with _ | ⟨x, o, r, md⟩
    · rcases hf' : (IRCmd.cmd c').fieldRead? with _ | ⟨x, o, r, md⟩
      · by_cases hn : NoLocWrite c
        · rw [checkedCmd_cmd_of_fieldRead_none hf hn,
            checkedCmd_cmd_of_fieldRead_none hf' ((BaseRel.noLocWrite h).2 hn)]
          exact BaseRel.map_cmd (hc.checkedBaseCmd_rel h vars)
        cases c <;> cases c' <;> simp only [BaseRel] at h <;> (try exact h.elim) <;>
          try (simp [NoLocWrite] at hn; done)
        case set.set l e _ l' e' _ =>
          obtain ⟨hl, rfl, he⟩ := h
          cases l <;> cases l' <;> simp only [LocRel] at hl <;> (try exact hl.elim)
          case var.var => simp [NoLocWrite, Location.toIdent?] at hn
          case field.field =>
            obtain ⟨rfl, -⟩ := hl
            cases e <;> cases e' <;> simp only [RhsRel] at he <;> (try exact he.elim)
            · simp only [checkedCmd]
              rw [hc.findField_eq]
              split
              · exact (BaseRel.map_cmd (hc.checkOf_rel he _ _ _)).append (.cons h0 .nil)
              · exact .cons h0 .nil
            · exact .cons h0 .nil
          case elem.elem => cases e <;> exact .cons h0 .nil
          case stateAt.stateAt => cases e <;> exact .cons h0 .nil
      · obtain ⟨m, ty, rfl⟩ := fieldRead?_some hf'
        obtain ⟨o', ty', rfl⟩ := BaseRel.fieldRead_inv' h
        simp [IRCmd.fieldRead?] at hf
    · obtain ⟨m, ty, rfl⟩ := fieldRead?_some hf
      obtain ⟨o', ty', rfl⟩ := BaseRel.fieldRead_inv h
      simp only [checkedCmd]
      rw [hc.findField_eq]
      cases Γ.findField? r with
      | none => exact .cons h0 .nil
      | some d => exact .cons h0 (hk _ _ _)
  case instanceOf.instanceOf _ o _ _ x o' t md =>
    obtain ⟨rfl, rfl, rfl, ho⟩ := h
    unfold checkedCmd
    rw [hc.findComposite_eq]
    have hb : OptRel (ExprRel Γ)
        ((conTyName? t).filter (fun n => (Γ.findComposite? n).isNone &&
          (LTy.toMonoType? t >>= arrayElem?).isNone) >>= fun n => pred Γ.constrained n o)
        ((conTyName? t).filter (fun n => (Γ.findComposite? n).isNone &&
          (LTy.toMonoType? t >>= arrayElem?).isNone) >>= fun n => pred Γ'.constrained n o') := by
      cases (conTyName? t).filter _ with
      | none => trivial
      | some n => exact pred_rel hc.cons ho n false
    rcases hb.cases with ⟨h1, h2⟩ | ⟨p, p', h1, h2, hp⟩
    · simp only [h1, h2]; exact .cons h0 .nil
    · simp only [h1, h2]; exact .cons ⟨rfl, rfl, hp⟩ (hv _ _ _)
  case call.call _ _ args _ _ _ args' _ =>
    obtain ⟨rfl, rfl, rfl, ha⟩ := h
    exact ((BaseRel.map_cmd (hc.callPreChecks_rel ha _ _)).append (.cons h0 .nil)).append
      (BaseRel.map_cmd (hc.callPostChecks_rel _ _ _ _))
  case virtualCall.virtualCall =>
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
    exact .cons h0 (BaseRel.map_cmd (hc.callPostChecks_rel _ _ _ _))
  case cast.cast =>
    obtain ⟨rfl, rfl, rfl, rfl, he⟩ := h
    exact .cons ⟨rfl, rfl, he⟩ (BaseRel.map_cmd
      ((hc.castCheckOf_rel (ExprRel.refl _ _) _ _ _).append
        (rel₂_ite .nil (hc.checkVar_rel _ _ _ _))))
  case readElem.readElem _ _ _ _ _ x a i t md =>
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    cases t
    exact .cons h0 (hk _ _ _)
  case arrayLength.arrayLength =>
    obtain ⟨rfl, rfl, -⟩ := h
    exact .cons h0 (hv _ _ _)
  case instanceOfComponent.instanceOfComponent =>
    obtain ⟨rfl, rfl, -⟩ := h
    exact .cons h0 (hv _ _ _)
  case new.new =>
    obtain ⟨rfl, rfl, rfl, hi⟩ := h
    exact (BaseRel.map_cmd (hc.newChecks_rel hi _ _)).append (.cons h0 .nil)
  all_goals exact .cons h0 .nil

/-- **The commands run for related blocks of related frames are related.** -/
theorem blockCmds_rel {fr fr' : Fr} (hfr : FrRel Γ fr fr') {blk blk' : LBlock}
    (hcs : List.Rel₂ (CmdRel Γ) blk.cmds blk'.cmds) (ht : TransRel Γ blk.transfer blk'.transfer) :
    List.Rel₂ (CmdRel Γ) (fr.blockCmds Γ blk) (fr'.blockCmds Γ' blk') := by
  unfold Fr.blockCmds
  rw [hfr.vars]
  refine (List.Rel₂.flatMap (R := CmdRel Γ) (fun _ _ h => hc.checkedCmd_rel h fr.vars)
    hcs).append ?_
  generalize blk.transfer = tr at ht ⊢
  generalize blk'.transfer = tr' at ht ⊢
  cases tr <;> cases tr' <;> simp only [TransRel] at ht
  · exact .nil
  · exact BaseRel.map_cmd hfr.exits
  · exact .nil

/-! ### Calls -/

/-- Related procedures have contracts that read the same globals. -/
theorem contractGlobals_rel {p p' : Procedure} (h : ProcRel Γ p p') :
    contractGlobals Γ' p' = contractGlobals Γ p := by
  unfold contractGlobals
  rw [hc.globals_eq, h.contractReads]

/-- Calls of related procedures pass and copy back the same globals. -/
theorem callGlobals_rel {p p' : Procedure} (h : ProcRel Γ p p') :
    callGlobals Γ' p' = callGlobals Γ p := by
  unfold callGlobals
  rw [hc.contractGlobals_rel h, hc.globals_eq, h.body_isNone, h.same.2.2.2.2.2, h.modifiesOf]

/-- Related procedures may write the same globals. -/
theorem writtenGlobals_rel {p p' : Procedure} (h : ProcRel Γ p p') :
    writtenGlobals Γ' p' = writtenGlobals Γ p := by
  unfold writtenGlobals
  rw [hc.globals_eq, h.modifiesOf]

/-- Calls of related abstract procedures havoc alike. -/
theorem havoc_rel {p p' : Procedure} (h : ProcRel Γ p p') (f : Fac) :
    Havoc Γ' f p' = Havoc Γ f p := by
  unfold Havoc
  rw [hc.writtenGlobals_rel h, h.same.2.2.1]

/-- Calls of related procedures copy the globals back alike. -/
theorem globalsBack_rel {p p' : Procedure} (h : ProcRel Γ p p') (f : Fac) :
    GlobalsBack Γ' f p' = GlobalsBack Γ f p := by
  unfold GlobalsBack
  rw [hc.callGlobals_rel h]

/-- **A callee frame of a call with related arguments is one of the related procedure.** -/
theorem callFrame_rel {p p' : Procedure} (h : ProcRel Γ p p') {args args' : List Expr}
    (ha : List.Rel₂ (ExprRel Γ) args args') {f : Fac} {σ σ₀ : Store}
    {lhs : List Core.Expression.Ident} (hf : CallFrame Γ f σ p args lhs σ₀) :
    CallFrame Γ' f σ p' args' lhs σ₀ := by
  obtain ⟨gvals, ins, outs, σG, σI, h1, h2, h3, h4, h5, h6⟩ := hf
  refine ⟨gvals, ins, outs, σG, σI, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hc.callGlobals_rel h]
  · rwa [hc.callGlobals_rel h]
  · rw [hc.eraseExpr_eq]
    exact evalExpressions_rel ha h3
  · rwa [h.same.2.1]
  · rwa [h.outOnlyLhs]
  · rwa [h.chosenOutputs]

/-- The precondition events of calls of related procedures are related. -/
theorem requiresEvents_rel {p p' : Procedure} (h : ProcRel Γ p p') (md : MD) (f : Fac)
    (σ₀ : Store) : EvRel (requiresEvents Γ p md f σ₀) (requiresEvents Γ' p' md f σ₀) := by
  unfold requiresEvents
  rw [hc.eraseExpr_eq, h.same.1]
  refine EvRel.map (fun a b hab => ?_) h.requires
  have hmd : preconditionMd md b = preconditionMd md a := by rw [hab.1]; rfl
  rw [hab.same.2, hmd]
  cases a.free
  · exact ⟨rfl, rfl, rfl, hab.2.eval _ _⟩
  · exact ⟨rfl, rfl, rfl, hab.2.eval _ _⟩

/-- The assumed postcondition events of calls of related abstract procedures are related. -/
theorem assumeEnsuresEvents_rel {p p' : Procedure} (h : ProcRel Γ p p') (f : Fac)
    (σ₀ : Store) (h₀ : SemValue) (σ₁ : Store) :
    EvRel (assumeEnsuresEvents Γ p f σ₀ h₀ σ₁) (assumeEnsuresEvents Γ' p' f σ₀ h₀ σ₁) := by
  unfold assumeEnsuresEvents postEventsAt
  rw [hc.eraseExpr_eq, hc.entryOld_eq, h.same.2.1, h.same.2.2.1]
  refine EvRel.map (fun a b hab => ?_) h.ensures
  rw [hab.same.1, hab.same.2.1]
  exact ⟨rfl, rfl, rfl, hab.2.eval _ _⟩

/-- The postcondition events of a normal return of procedures with related postconditions are
related. -/
theorem ensuresEvents_rel {ens ens' : List Postcondition} (h : List.Rel₂ (PostRel Γ) ens ens')
    (ins outs : List Core.Expression.Ident) (σ₀ : Store) (s : CState) :
    EvRel (ensuresEvents Γ ens ins outs σ₀ s) (ensuresEvents Γ' ens' ins outs σ₀ s) := by
  unfold ensuresEvents postEventsAt
  rw [hc.eraseExpr_eq, hc.entryOld_eq]
  refine EvRel.map (fun a b hab => ?_) (filter_rel₂ (fun a b hab => by rw [hab.same.2.2]) h)
  rw [hab.same.1, hab.same.2.1]
  exact ⟨rfl, rfl, rfl, hab.2.eval _ _⟩

/-- A failed precondition of an unwrap fails in the related procedure. -/
theorem unwrapFails_rel {pre pre' : Precondition} (h : PreRel Γ pre pre') {f : Fac}
    {x : Core.Expression.Ident} {n : SemValue} (hu : UnwrapFails Γ f x n pre) :
    UnwrapFails Γ' f x n pre' := by
  unfold UnwrapFails at *
  rw [hc.eraseExpr_eq, h.same.2, h.2.eval]
  exact hu

/-- The events of failed preconditions of related unwraps are related. -/
theorem unwrapEvent_rel {pre pre' : Precondition} (h : PreRel Γ pre pre') (f : Fac)
    (x : Core.Expression.Ident) (n : SemValue) (md : MD) :
    EvRel [unwrapEvent Γ f x n pre md] [unwrapEvent Γ' f x n pre' md] := by
  have hmd : preconditionMd md pre' = preconditionMd md pre := by rw [h.1]; rfl
  unfold unwrapEvent
  rw [hc.eraseExpr_eq, hmd]
  exact .cons ⟨rfl, rfl, rfl, h.2.eval _ _⟩ .nil

/-- The summaries of exceptions escaping related commands are the same. -/
theorem raiseSummary_rel {c c' : IRCmd} (h : CmdRel Γ c c') :
    raiseSummary Γ' c' = raiseSummary Γ c := by
  have hs : ∀ q, raiseSummary.callSummary Γ' q = raiseSummary.callSummary Γ q := fun q => by
    unfold raiseSummary.callSummary
    rw [OptRel.bind_eq (fun a b hab => hab.same.2.2.2.1) (hc.findProcedure_rel q)]
  cases c <;> cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  case call.call =>
    obtain ⟨-, rfl, -⟩ := h
    exact hs _
  case virtualCall.virtualCall =>
    obtain ⟨-, rfl, rfl, -⟩ := h
    exact hs _
  all_goals rfl

/-- The checks at the entry of related procedures are related. -/
theorem entryChecks_rel {p p' : Procedure} (h : ProcRel Γ p p') :
    List.Rel₂ (BaseRel Γ) (entryChecks Γ p) (entryChecks Γ' p') := by
  obtain ⟨-, hin, hout, -, hmd, -⟩ := h.same
  unfold entryChecks
  rw [hin, hout, hmd, hc.constrainedVars_rel _ h.body]
  exact List.Rel₂.flatMap (R := Eq) (fun a _ h => by subst h; exact hc.checkVar_rel _ _ _ _)
    (List.Rel₂.refl (fun _ => rfl) _)

/-- The checks of a normal return of related procedures are related. -/
theorem exitChecks_rel {p p' : Procedure} (h : ProcRel Γ p p') :
    List.Rel₂ (BaseRel Γ) (exitChecks Γ p) (exitChecks Γ' p') := by
  obtain ⟨-, hin, hout, -, hmd, -⟩ := h.same
  unfold exitChecks
  rw [hin, hout, hmd, hc.constrainedVars_rel _ h.body]
  refine List.Rel₂.flatMap (R := Eq) (fun a _ h => ?_) (List.Rel₂.refl (fun _ => rfl) _)
  subst h
  refine rel₂_map (fun c c' hcc => ?_) (hc.checkVar_rel _ _ _ _)
  split
  · exact hcc.guardCheck _
  · exact hcc

/-- **The frames of related procedures' related bodies are related.** -/
theorem procFrame_rel {p p' : Procedure} (h : ProcRel Γ p p') {b b' : Body}
    (hb : BodyRel Γ b b') : FrRel Γ (procFrame Γ p b) (procFrame Γ' p' b') where
  body := hb
  throws := h.same.2.2.2.1
  vars := hc.procVars_rel h
  exits := hc.exitChecks_rel h

/-! ### Allocations -/

/-- The constrained types of a name in related programs are related. -/
theorem findConstrained_rel (o : Option String) :
    OptRel (ConsRel Γ) (o.bind fun n => Γ.constrained.find? (·.name == n))
      (o.bind fun n => Γ'.constrained.find? (·.name == n)) := by
  cases o with
  | none => trivial
  | some n => exact find?_optRel (fun a b h => by rw [h.same.1]) hc.cons

/-- **The writes of a `new` are those of the related `new`.** -/
theorem newWrites_rel {inits inits' : List (FieldRef × Expr)}
    (hi : List.Rel₂ (fun a b => b.1 = a.1 ∧ ExprRel Γ a.2 b.2) inits inits') {f : Fac}
    {σ : Store} {h o : SemValue} :
    ∀ {fs : List (FieldRef × FieldDecl)} {h₁ h' : SemValue},
      NewWrites Γ f σ h o inits fs h₁ h' → NewWrites Γ' f σ h o inits' fs h₁ h'
  | [], _, _, hw => hw
  | (r, d) :: _, _, _, ⟨e, w, h₂, hd, he, hv, hs, ht, hwr, hw⟩ => by
    rcases (lookup_optRel (k := r) hi).cases with ⟨h1, -⟩ | ⟨_, e', h1, h2, hee⟩
    · rw [h1] at he
      exact absurd he (by simp)
    · rw [h1] at he
      cases he
      refine ⟨e', w, h₂, ?_, h2, ?_, hs, ?_, ?_, newWrites_rel hi hw⟩
      · rwa [hc.findField_eq]
      · rwa [hc.ceval_eq, hee.ceval]
      · rwa [hc.fieldMonoTy_eq]
      · rwa [hc.fieldMonoTy_eq]

/-- A value that satisfies the constraint of a type satisfies it in the related program. -/
theorem elemConstraint_rel {f : Fac} {t : LMonoTy} {w : SemValue}
    (hw : ElemConstraint Γ f t w) : ElemConstraint Γ' f t w := by
  intro n p' hn hp'
  rw [hc.constrainedName_eq] at hn
  rcases (pred_rel hc.cons (ExprRel.refl Γ (mkFvar "$w")) n false).cases with
    ⟨-, h2⟩ | ⟨p, _, h1, h2, hp⟩
  · rw [h2] at hp'
    cases hp'
  · rw [h2] at hp'
    cases hp'
    unfold apiHolds apiEval
    rw [hc.eraseExpr_eq, hp.eval]
    exact hw n p hn h1

/-- An inhabited element type is inhabited in the related program. -/
theorem elemInhabited_rel {f : Fac} {t : LMonoTy} (h : ElemInhabited Γ f t) :
    ElemInhabited Γ' f t := by
  obtain ⟨w, hty, hw⟩ := h
  exact ⟨w, by rwa [hc.eraseMono_eq], hc.elemConstraint_rel hw⟩

end ProgRel

end -- public section

end Cortex.TypeCheck
