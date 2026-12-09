/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.OperationalSemantics
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
public import Strata.DL.Lambda.Denote.LExprSemanticsConsistent
public import Strata.DL.Lambda.FactoryProps
public import Strata.DL.Lambda.LExprWFProps
public import Strata.DL.Lambda.LExprEvalSound
import Strata.Util.HListProps
import Strata.DL.Lambda.LExprEvalFuelProps
public import Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import Strata.DL.Lambda.LExprWF
import Strata.DL.Lambda.LExpr
import Strata.DL.Lambda.Factory
import Strata.DL.Lambda.LExprType
import all Strata.Util.ListMap
import all Strata.DL.Lambda.LExprRenameOps
import all Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.FactoryWF
public import Strata.DL.Lambda.LExprEvalAnnotateProps
import all Strata.DL.Lambda.LExprEvalAnnotateProps
import all Strata.DL.Lambda.OperationalSemanticsProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalMeta
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCongr

/-! # The Lambda evaluator keeps the values expressions have in a store

`LExpr.denoteEval` evaluates an expression in a store by annotating each free variable with
the sort of its stored value and taking the denotation. `LExpr.eval` under no variable values,
as `Simplify.fold` runs it, reduces the expression as written, free variables and their
annotations included. Each reduction step commutes with re-annotating free variables: the
equality check `eql` keeps its conclusions, substitutions commute, and the factory's concrete
evaluators do not read the annotations (`FactoryG.EvalAnnotates`). So the reduction of the
re-annotated expression is the re-annotated reduction, and the reducer's soundness for the
denotation (`eval_denote_soundAt`) gives that `LExpr.eval` keeps the value an expression has in
every store.

## Key results

- `eql_annotateFvars`, `eql_ne_false_of_annotateFvars` — re-annotation keeps the conclusions
  of `eql`.
- `Step.annotateFvars`, `StepStar.annotateFvars` — reduction under no variable values commutes
  with re-annotation.
- `OpsConsistent.of_R` — the declarative operator consistency gives the computed one.
- `OpsConsistent.to_R` — the computed operator consistency gives the declarative one.
- `OpsConsistentR_substFvarsLifting`, `OpsConsistentR_annotateFvars` — substitution and
  re-annotation keep operator consistency.
- `eval_annotateFvars_denote` — `LExpr.eval` under no variable values keeps the denotation of
  an expression re-annotated by any annotation covering its free variables.
- `denoteEval_eval_noValues` — `LExpr.eval` under no variable values keeps values in a store.
-/

namespace Lambda

public section

namespace LExpr

variable {T : LExprParams} [DecidableEq T.IDMeta]

omit [DecidableEq T.IDMeta] in
/-- Substituting from an environment with no bindings is the identity. -/
private theorem substFvarsFromEnv_none (e : LExprM T) :
    LExpr.substFvarsFromEnv (fun _ => none : Env T) e = e := by
  induction e <;> simp_all

end LExpr

end -- public section

/-! ## Evaluation keeps values

The step conditions on factories (`FactoryG.StepWFOn`, `Env.StepWF`) are not public, so
neither are the results that assume them. -/

namespace LExpr

variable {T : LExprParams} [DecidableEq T.IDMeta]

/-- The empty environment is well-formed for stepping. -/
def noValuesStepWF (F : @Factory T) : Env.StepWF F (fun _ => none) where
  typed := ⟨[], (fun _ _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  lc _ _ h := nomatch h
  ops _ _ h := nomatch h
  annot _ _ h := nomatch h

/-- An expression is annotated by the empty type map exactly when each of its free variables
    carries an annotation. -/
private theorem fvars_annotated_by_nil_iff {e : LExprM T} :
    fvars_annotated_by ([] : Map T.Identifier LMonoTy) e ↔
      ∀ y ∈ LExpr.freeVars e, y.2.isSome := by
  induction e with
  | read m x ty => cases ty <;> simp [fvars_annotated_by, Map.find?]
  | const | op | bvar => simp [fvars_annotated_by]
  | abs _ _ _ _ ih => simpa [fvars_annotated_by, LExpr.freeVars] using ih
  | app _ _ _ ih1 ih2 | eq _ _ _ ih1 ih2 | quant _ _ _ _ _ _ ih1 ih2 =>
    simp only [fvars_annotated_by, LExpr.freeVars, List.mem_append, ih1, ih2]
    constructor
    · rintro ⟨h1, h2⟩ y (hy | hy)
      · exact h1 y hy
      · exact h2 y hy
    · intro h; exact ⟨fun y hy => h y (.inl hy), fun y hy => h y (.inr hy)⟩
  | ite _ _ _ _ ih1 ih2 ih3 =>
    simp only [fvars_annotated_by, LExpr.freeVars, List.mem_append, ih1, ih2, ih3]
    constructor
    · rintro ⟨h1, h2, h3⟩ y ((hy | hy) | hy)
      · exact h1 y hy
      · exact h2 y hy
      · exact h3 y hy
    · intro h
      exact ⟨fun y hy => h y (.inl (.inl hy)), fun y hy => h y (.inl (.inr hy)),
        fun y hy => h y (.inr hy)⟩

omit [DecidableEq T.IDMeta] in
/-- **The declarative operator consistency gives the computed one** over a factory whose
    functions have well-formed signatures: an operator annotated with some instance of its
    function's signature is annotated with the instance `opTypeSubst` finds. -/
theorem OpsConsistent.of_R {F : @Factory T} (hsig : FactorySigWF F) {e : LExprM T}
    (h : OpsConsistentR F e) : OpsConsistent F e := by
  induction h with
  | const | bvar | read => unfold OpsConsistent; trivial
  | op_notin hn => unfold OpsConsistent; rw [hn]; trivial
  | op_in hfn hty =>
    have hwf := hsig.lfuncs_wf _ (FactoryG.getElem?_is_some_implies_mem hfn)
    exact opsConsistent_op_of_instance hfn hwf.inputs_typevars_in_typeArgs
      hwf.output_typevars_in_typeArgs ⟨_, hty⟩
  | app _ _ ih1 ih2 | eq _ _ ih1 ih2 | quant _ _ ih1 ih2 =>
    unfold OpsConsistent; exact ⟨ih1, ih2⟩
  | abs _ ih => unfold OpsConsistent; exact ih
  | ite _ _ _ ih1 ih2 ih3 => unfold OpsConsistent; exact ⟨ih1, ih2, ih3⟩

omit [DecidableEq T.IDMeta] in
/-- The computed operator consistency gives the declarative one. -/
theorem OpsConsistent.to_R {F : @Factory T} {e : LExprM T} (h : OpsConsistent F e) :
    OpsConsistentR F e := by
  induction e with
  | const => exact .const h
  | bvar => exact .bvar
  | read => exact .read
  | op m name ty =>
    unfold OpsConsistent at h
    cases hfn : F[name.name]? with
    | none => exact .op_notin hfn
    | some fn =>
      rw [hfn] at h
      simp only at h
      split at h
      · split at h
        · exact .op_in hfn h
        · exact h.elim
      · exact h.elim
  | app _ _ _ ih1 ih2 => unfold OpsConsistent at h; exact .app (ih1 h.1) (ih2 h.2)
  | abs _ _ _ _ ih => unfold OpsConsistent at h; exact .abs (ih h)
  | ite _ _ _ _ ih1 ih2 ih3 =>
    unfold OpsConsistent at h; exact .ite (ih1 h.1) (ih2 h.2.1) (ih3 h.2.2)
  | eq _ _ _ ih1 ih2 => unfold OpsConsistent at h; exact .eq (ih1 h.1) (ih2 h.2)
  | quant _ _ _ _ _ _ ih1 ih2 => unfold OpsConsistent at h; exact .quant (ih1 h.1) (ih2 h.2)

omit [DecidableEq T.IDMeta] in
/-- Lifting bound variables keeps operator consistency. -/
private theorem OpsConsistentR_liftBVars {F : @Factory T} (n : Nat) {e : LExprM T}
    (h : OpsConsistentR F e) : ∀ c, OpsConsistentR F (LExpr.liftBVars n e c) := by
  induction h with
  | const hc => intro c; simp only [LExpr.liftBVars]; exact .const hc
  | bvar => intro c; simp only [LExpr.liftBVars]; split <;> exact .bvar
  | read => intro c; simp only [LExpr.liftBVars, LocShape.mapChildren_identifier]; exact .read
  | op_notin hn => intro c; simp only [LExpr.liftBVars]; exact .op_notin hn
  | op_in hfn hty => intro c; simp only [LExpr.liftBVars]; exact .op_in hfn hty
  | app _ _ ih1 ih2 => intro c; simp only [LExpr.liftBVars]; exact .app (ih1 c) (ih2 c)
  | abs _ ih => intro c; simp only [LExpr.liftBVars]; exact .abs (ih _)
  | ite _ _ _ ih1 ih2 ih3 =>
    intro c; simp only [LExpr.liftBVars]; exact .ite (ih1 c) (ih2 c) (ih3 c)
  | eq _ _ ih1 ih2 => intro c; simp only [LExpr.liftBVars]; exact .eq (ih1 c) (ih2 c)
  | quant _ _ ih1 ih2 => intro c; simp only [LExpr.liftBVars]; exact .quant (ih1 _) (ih2 _)

omit [DecidableEq T.IDMeta] in
/-- Replacing the root metadata keeps operator consistency. -/
private theorem OpsConsistentR_replaceMetadata1 {F : @Factory T} (m : T.Metadata)
    {e : LExprM T} (h : OpsConsistentR F e) : OpsConsistentR F
        (LExpr.replaceMetadata1 m e) := by
  cases h with
  | const hc => exact .const hc
  | bvar => exact .bvar
  | read => exact .read
  | op_notin hn => exact .op_notin hn
  | op_in hfn hty => exact .op_in hfn hty
  | app h1 h2 => exact .app h1 h2
  | abs h1 => exact .abs h1
  | ite h1 h2 h3 => exact .ite h1 h2 h3
  | eq h1 h2 => exact .eq h1 h2
  | quant h1 h2 => exact .quant h1 h2

/-- Substituting expressions consistent with a factory keeps operator consistency. -/
theorem OpsConsistentR_substFvarsLifting {F : @Factory T}
    {sm : Map T.Identifier (LExprM T)} (hsm : ∀ k v, sm.find? k = some v → OpsConsistentR F v)
    {e : LExprM T} (h : OpsConsistentR F e) : OpsConsistentR F
        (LExpr.substFvarsLifting e sm) := by
  unfold LExpr.substFvarsLifting
  split
  · exact h
  · suffices H : ∀ d, OpsConsistentR F (LExpr.substFvarsLifting.go sm e d) from H 0
    induction h with
    | read =>
      intro d
      simp only [LExpr.substFvarsLifting.go, LocShape.toVar?_identifier]
      split
      · rename_i v hv
        exact OpsConsistentR_replaceMetadata1 _ (OpsConsistentR_liftBVars _ (hsm _ v hv) _)
      · exact .read
    | const hc => intro d; simp only [LExpr.substFvarsLifting.go]; exact .const hc
    | bvar => intro d; simp only [LExpr.substFvarsLifting.go]; exact .bvar
    | op_notin hn => intro d; simp only [LExpr.substFvarsLifting.go]; exact .op_notin hn
    | op_in hfn hty => intro d; simp only [LExpr.substFvarsLifting.go]; exact .op_in hfn hty
    | app _ _ ih1 ih2 => intro d; simp only [LExpr.substFvarsLifting.go]; exact .app (ih1 d) (ih2 d)
    | abs _ ih => intro d; simp only [LExpr.substFvarsLifting.go]; exact .abs (ih _)
    | ite _ _ _ ih1 ih2 ih3 =>
      intro d; simp only [LExpr.substFvarsLifting.go]; exact .ite (ih1 d) (ih2 d) (ih3 d)
    | eq _ _ ih1 ih2 => intro d; simp only [LExpr.substFvarsLifting.go]; exact .eq (ih1 d) (ih2 d)
    | quant _ _ ih1 ih2 =>
      intro d; simp only [LExpr.substFvarsLifting.go]; exact .quant (ih1 _) (ih2 _)

omit [DecidableEq T.IDMeta] in
/-- Re-annotating free variables keeps declarative operator consistency. -/
theorem OpsConsistentR_annotateFvars {F : @Factory T}
    (A : Identifier T.IDMeta → Option LMonoTy) {e : LExprM T} (h : OpsConsistentR F e) :
    OpsConsistentR F (e.annotateFvars A) := by
  induction h with
  | const hc => simp only [LExpr.annotateFvars_const]; exact .const hc
  | bvar => simp only [LExpr.annotateFvars_bvar]; exact .bvar
  | read => simp only [LExpr.annotateFvars_read_identifier]; exact .read
  | op_notin hn => simp only [LExpr.annotateFvars_op]; exact .op_notin hn
  | op_in hfn hty => simp only [LExpr.annotateFvars_op]; exact .op_in hfn hty
  | app _ _ ih1 ih2 => simp only [LExpr.annotateFvars_app]; exact .app ih1 ih2
  | abs _ ih => simp only [LExpr.annotateFvars_abs]; exact .abs ih
  | ite _ _ _ ih1 ih2 ih3 => simp only [LExpr.annotateFvars_ite]; exact .ite ih1 ih2 ih3
  | eq _ _ ih1 ih2 => simp only [LExpr.annotateFvars_eq]; exact .eq ih1 ih2
  | quant _ _ ih1 ih2 => simp only [LExpr.annotateFvars_quant]; exact .quant ih1 ih2

/-! ## Re-annotating free variables commutes with equality checks -/

section Annotate

omit [DecidableEq T.IDMeta] in
/-- Re-annotating free variables keeps equality up to metadata. -/
private theorem eraseMetadata_annotateFvars_congr (A : Identifier T.IDMeta → Option LMonoTy)
    {a b : LExprM T} (h : a.eraseMetadata = b.eraseMetadata) :
    (a.annotateFvars A).eraseMetadata = (b.annotateFvars A).eraseMetadata := by
  induction a generalizing b <;> cases b <;>
    simp_all [LExpr.eraseMetadata, LExpr.replaceMetadata] <;> grind

/-- Syntactic equality up to metadata survives re-annotating free variables. -/
private theorem eqModuloMeta_annotateFvars (A : Identifier T.IDMeta → Option LMonoTy)
    {a b : LExprM T} (h : LExpr.eqModuloMeta a b = true) :
    LExpr.eqModuloMeta (a.annotateFvars A) (b.annotateFvars A) = true := by
  rw [LExpr.eqModuloMeta_iff] at h ⊢
  exact eraseMetadata_annotateFvars_congr A h

omit [DecidableEq T.IDMeta] in
/-- Re-annotating the free variables of a closed expression leaves it unchanged. -/
theorem annotateFvars_of_closed (A : Identifier T.IDMeta → Option LMonoTy)
    {e : LExprM T} (h : e.closed = true) : e.annotateFvars A = e := by
  apply annotateFvars_of_getVars_nil
  rw [getVars_eq_freeVars_idents]
  simp only [LExpr.closed, List.isEmpty_iff] at h
  simp [h]

omit [DecidableEq T.IDMeta] in
/-- Zipped lists with equal images under `f` pair elements with equal images. -/
private theorem map_eq_of_mem_zip {α β : Type} {f : α → β} :
    ∀ {l₁ l₂ : List α}, l₁.map f = l₂.map f → ∀ {a b}, (a, b) ∈ l₁.zip l₂ → f a = f b
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a₁ :: l₁, a₂ :: l₂, h, a, b, hm => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact h.1
    · exact map_eq_of_mem_zip h.2 hm

omit [DecidableEq T.IDMeta] in
/-- Combining equality checks none of which is `some false` gives no `some false`. -/
private theorem foldl_eqlCombine_ne_false {α : Type} (g : α → Option Bool) :
    ∀ (l : List α) (init : Option Bool), init ≠ some false → (∀ x ∈ l, g x ≠ some false) →
      l.foldl (fun acc x => LExpr.eqlCombine acc (g x)) init ≠ some false
  | [], _, hi, _ => hi
  | x :: l, init, hi, hg => by
    refine foldl_eqlCombine_ne_false g l _ ?_ fun y hy => hg y (.tail _ hy)
    have hx := hg x (.head _)
    simp only
    generalize g x = y at hx ⊢
    rcases init with _ | ⟨_ | _⟩ <;> rcases y with _ | ⟨_ | _⟩ <;> simp_all [LExpr.eqlCombine]

/-- **Expressions that agree once their free variables are re-annotated are never checked
    unequal**: re-annotation can only make `eql` see more terms equal. -/
theorem eql_ne_false_of_annotateFvars [Inhabited T.IDMeta] (F : @Factory T)
    (A : Identifier T.IDMeta → Option LMonoTy) (a b : LExprM T) :
    LExpr.eqModuloMeta (a.annotateFvars A) (b.annotateFvars A) = true →
      LExpr.eql F a b ≠ some false := by
  fun_induction LExpr.eql F a b
  case case1 => simp
  case case2 h => intro hA; exact absurd hA (by simpa [LExpr.annotateFvars] using h)
  case case3 hty _ =>
    intro hA
    rw [LExpr.eqModuloMeta_iff] at hA
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata] at hA
    simp_all
  case case4 hcl h _ =>
    intro hA
    simp only [Bool.and_eq_true] at hcl
    simp only [LExpr.annotateFvars, annotateFvars_of_closed A hcl.1,
      annotateFvars_of_closed A hcl.2] at hA
    exact absurd hA h
  case case5 => simp
  case case6 => intro hA; rw [LExpr.eqModuloMeta_iff] at hA; simp [LExpr.eraseMetadata,
    LExpr.replaceMetadata] at hA
  case case7 => intro hA; rw [LExpr.eqModuloMeta_iff] at hA; simp [LExpr.eraseMetadata,
    LExpr.replaceMetadata] at hA
  case case8 e1 e2 _ _ _ _ _ _ _ h1 h2 hnc _ _ _ _ =>
    intro _; rw [h1, h2]; simp [hnc]
  case case9 e1 e2 _ _ _ _ _ _ _ h1 h2 hnc hnd _ _ _ _ =>
    intro hA
    rw [LExpr.eqModuloMeta_iff] at hA
    have hc := callOfLFunc_eraseMetadata_congr F _ _ false hA
    rw [callOfLFunc_annotateFvars, callOfLFunc_annotateFvars, h1, h2] at hc
    simp only [Option.map_some] at hc
    simp [hc.1] at hnd
  case case10 e1 e2 _ _ _ _ _ _ _ h1 h2 hnc hnd _ _ _ _ ih =>
    intro hA
    rw [h1, h2]; simp only [hnc, hnd, ↓reduceIte, Bool.false_eq_true]
    rw [LExpr.eqModuloMeta_iff] at hA
    have hc := callOfLFunc_eraseMetadata_congr F _ _ false hA
    rw [callOfLFunc_annotateFvars, callOfLFunc_annotateFvars, h1, h2] at hc
    simp only [Option.map_some, List.map_map] at hc
    rw [foldl_attach_zip_eq_eql]
    refine foldl_eqlCombine_ne_false (fun x : LExprM T × LExprM T => LExpr.eql F x.1 x.2)
      _ (some true) (by simp) ?_
    rintro ⟨a1, a2⟩ hm
    refine ih a1 (List.of_mem_zip hm).1 a2 ?_
    rw [LExpr.eqModuloMeta_iff]
    exact map_eq_of_mem_zip (f := LExpr.eraseMetadata ∘ LExpr.annotateFvars A) hc.2.1 hm
  case case11 h1 =>
    intro _; split
    · rename_i hc1 hc2; exact (h1 _ _ _ _ _ _ hc1 hc2).elim
    · simp


omit [DecidableEq T.IDMeta] in
/-- Only a constant re-annotates to a constant. -/
private theorem annotateFvars_eq_const {A : Identifier T.IDMeta → Option LMonoTy}
    {e : LExprM T} {m c} (h : e.annotateFvars A = .const m c) : e = .const m c := by
  cases e <;> simp_all

omit [DecidableEq T.IDMeta] in
/-- Only an abstraction re-annotates to an abstraction, of the same binder. -/
private theorem annotateFvars_eq_abs {A : Identifier T.IDMeta → Option LMonoTy}
    {e : LExprM T} {m n ty b} (h : e.annotateFvars A = .abs m n ty b) :
    ∃ b', e = .abs m n ty b' := by
  cases e <;> simp_all

/-- `eql` on re-annotated calls whose originals are neither constants nor abstractions in
    the same position, and are not equal up to metadata once re-annotated, compares the
    calls' re-annotated arguments. -/
private theorem eql_annotateFvars_call [Inhabited T.IDMeta] (F : @Factory T)
    (A : Identifier T.IDMeta → Option LMonoTy) {e1 e2 o1 o2 : LExprM T}
    {args1 args2 : List (LExprM T)} {f1 f2 : LFunc T}
    (h1 : F.callOfLFunc e1 false = some (o1, args1, f1))
    (h2 : F.callOfLFunc e2 false = some (o2, args2, f2))
    (hcc : ∀ m c1 m' c2, e1 = .const m c1 → e2 = .const m' c2 → False)
    (haa : ∀ m n ty b m' n' ty' b', e1 = .abs m n ty b → e2 = .abs m' n' ty' b' → False)
    (hca : ∀ m c m' n ty b, e1 = .const m c → e2 = .abs m' n ty b → False)
    (hac : ∀ m n ty b m' c, e1 = .abs m n ty b → e2 = .const m' c → False)
    (hA : ¬LExpr.eqModuloMeta (e1.annotateFvars A) (e2.annotateFvars A) = true) :
    LExpr.eql F (e1.annotateFvars A) (e2.annotateFvars A) =
      if (!f1.isConstr || !f2.isConstr) = true then none
      else if (f1.name.name != f2.name.name) = true then some false
      else ((args1.zip args2).map fun p => (p.1.annotateFvars A, p.2.annotateFvars A)).foldl
        (fun acc x => LExpr.eqlCombine acc (LExpr.eql F x.1 x.2)) (some true) := by
  rw [LExpr.eql.eq_5 F _ _
    (fun _ _ _ _ he1 he2 => hcc _ _ _ _ (annotateFvars_eq_const he1) (annotateFvars_eq_const he2))
    (fun _ _ _ _ _ _ _ _ he1 he2 => by
      obtain ⟨_, rfl⟩ := annotateFvars_eq_abs he1; obtain ⟨_, rfl⟩ := annotateFvars_eq_abs he2
      exact haa _ _ _ _ _ _ _ _ rfl rfl)
    (fun _ _ _ _ _ _ he1 he2 => by
      obtain ⟨_, rfl⟩ := annotateFvars_eq_abs he2
      exact hca _ _ _ _ _ _ (annotateFvars_eq_const he1) rfl)
    (fun _ _ _ _ _ _ he1 he2 => by
      obtain ⟨_, rfl⟩ := annotateFvars_eq_abs he1
      exact hac _ _ _ _ _ _ rfl (annotateFvars_eq_const he2))]
  simp only [hA, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hc1 hc2
    rw [callOfLFunc_annotateFvars, h1] at hc1; rw [callOfLFunc_annotateFvars, h2] at hc2
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc1 hc2
    obtain ⟨-, rfl, rfl⟩ := hc1; obtain ⟨-, rfl, rfl⟩ := hc2
    rw [foldl_attach_zip_eq_eql, List.zip_map]
    rfl
  · rename_i hn
    exact (hn _ _ _ _ _ _ (by rw [callOfLFunc_annotateFvars, h1]; rfl)
      (by rw [callOfLFunc_annotateFvars, h2]; rfl)).elim

omit [DecidableEq T.IDMeta] in
/-- `eqlCombine` keeps every conclusion of arguments that keep theirs. -/
private theorem eqlCombine_mono {o1 o2 o1' o2' : Option Bool}
    (h1 : ∀ b, o1 = some b → o1' = some b) (h2 : ∀ b, o2 = some b → o2' = some b) :
    ∀ b, LExpr.eqlCombine o1 o2 = some b → LExpr.eqlCombine o1' o2' = some b := by
  rcases o1 with _ | ⟨_ | _⟩ <;> rcases o2 with _ | ⟨_ | _⟩ <;>
    rcases o1' with _ | ⟨_ | _⟩ <;> rcases o2' with _ | ⟨_ | _⟩ <;>
    simp_all [LExpr.eqlCombine]

omit [DecidableEq T.IDMeta] in
/-- Combining checks each of which keeps its conclusion keeps the combined conclusion. -/
private theorem foldl_eqlCombine_mono {α : Type} (g g' : α → Option Bool) :
    ∀ (l : List α), (∀ x ∈ l, ∀ b, g x = some b → g' x = some b) →
    ∀ init init', (∀ b, init = some b → init' = some b) → ∀ r,
      l.foldl (fun acc x => LExpr.eqlCombine acc (g x)) init = some r →
      l.foldl (fun acc x => LExpr.eqlCombine acc (g' x)) init' = some r
  | [], _, _, _, hi, r, h => hi r h
  | x :: l, hg, _, _, hi, r, h =>
    foldl_eqlCombine_mono g g' l (fun y hy => hg y (.tail _ hy)) _ _
      (eqlCombine_mono hi (hg x (.head _))) r h

/-- **Re-annotating free variables keeps every conclusion of `eql`.** -/
theorem eql_annotateFvars [Inhabited T.IDMeta] (F : @Factory T)
    (A : Identifier T.IDMeta → Option LMonoTy) (a b : LExprM T) :
    ∀ {r : Bool}, LExpr.eql F a b = some r →
      LExpr.eql F (a.annotateFvars A) (b.annotateFvars A) = some r := by
  intro r h
  by_cases hA : LExpr.eqModuloMeta (a.annotateFvars A) (b.annotateFvars A) = true
  · have hne := eql_ne_false_of_annotateFvars F A a b hA
    rw [h] at hne
    cases r
    · exact absurd rfl hne
    · unfold LExpr.eql; simp [hA]
  revert r hA
  fun_induction LExpr.eql F a b
  case case1 h => intro _ _ hA; exact absurd (eqModuloMeta_annotateFvars A h) hA
  case case2 => intro _ h hA; simp only [LExpr.annotateFvars] at hA ⊢; simp_all [LExpr.eql]
  case case3 => intro _ h hA; simp only [LExpr.annotateFvars] at hA ⊢; simp_all [LExpr.eql]
  case case4 hcl hne ih =>
    intro _ h _
    simp only [Bool.and_eq_true] at hcl
    simp only [LExpr.annotateFvars, annotateFvars_of_closed A hcl.1,
      annotateFvars_of_closed A hcl.2]
    simp only [LExpr.eql, hne, LExpr.closed] at *
    simp_all
  case case5 => simp
  case case6 => intro _ h hA; simp only [LExpr.annotateFvars] at hA ⊢; simp_all [LExpr.eql]
  case case7 => intro _ h hA; simp only [LExpr.annotateFvars] at hA ⊢; simp_all [LExpr.eql]
  case case8 e1 e2 _ _ _ _ _ _ _ h1 h2 hnc _ _ _ _ =>
    intro _ h _; rw [h1, h2] at h; simp [hnc] at h
  case case11 h1 =>
    intro _ h _; revert h; split
    · rename_i hc1 hc2; exact (h1 _ _ _ _ _ _ hc1 hc2).elim
    · simp
  case case9 e1 e2 _ _ _ _ _ _ _ h1 h2 hnc hnd hcc haa hca hac =>
    intro _ h hA
    rw [h1, h2] at h; simp only [hnc, hnd, ↓reduceIte, Bool.false_eq_true] at h
    cases h
    rw [eql_annotateFvars_call F A h1 h2 hcc haa hca hac hA]
    simp only [hnc, hnd, ↓reduceIte, Bool.false_eq_true]
  case case10 e1 e2 _ _ _ _ _ _ _ h1 h2 hnc hnd hcc haa hca hac ih =>
    intro r h hA
    rw [h1, h2] at h; simp only [hnc, hnd, ↓reduceIte, Bool.false_eq_true] at h
    rw [foldl_attach_zip_eq_eql] at h
    rw [eql_annotateFvars_call F A h1 h2 hcc haa hca hac hA]
    simp only [hnc, hnd, ↓reduceIte, Bool.false_eq_true, List.foldl_map]
    refine foldl_eqlCombine_mono (fun x : LExprM T × LExprM T => LExpr.eql F x.1 x.2)
      _ _ ?_ _ _ (fun _ h => h) r h
    rintro ⟨a1, a2⟩ hm b hb
    by_cases hA' : LExpr.eqModuloMeta (a1.annotateFvars A) (a2.annotateFvars A) = true
    · have hne := eql_ne_false_of_annotateFvars F A a1 a2 hA'
      simp only at hb ⊢
      rw [hb] at hne
      cases b
      · exact absurd rfl hne
      · unfold LExpr.eql; simp [hA']
    · exact ih a1 (List.of_mem_zip hm).1 a2 hb hA'


/-! ### Re-annotating free variables commutes with substitutions -/

omit [DecidableEq T.IDMeta] in
/-- Re-annotating free variables commutes with replacing the root metadata. -/
private theorem annotateFvars_replaceMetadata1 (A : Identifier T.IDMeta → Option LMonoTy)
    (m : T.Metadata) (e : LExprM T) :
    (LExpr.replaceMetadata1 m e).annotateFvars A =
      LExpr.replaceMetadata1 m (e.annotateFvars A) := by
  cases e <;> simp [LExpr.replaceMetadata1]

omit [DecidableEq T.IDMeta] in
/-- Re-annotating free variables commutes with lifting bound variables. -/
private theorem annotateFvars_liftBVars (A : Identifier T.IDMeta → Option LMonoTy) (n : Nat)
    (e : LExprM T) (c : Nat) :
    (LExpr.liftBVars n e c).annotateFvars A = LExpr.liftBVars n (e.annotateFvars A) c := by
  induction e generalizing c <;> simp_all [LExpr.liftBVars] <;> split <;> simp

omit [DecidableEq T.IDMeta] in
/-- Re-annotating free variables commutes with beta-substituting for a bound variable. -/
private theorem annotateFvars_betaReduceK (A : Identifier T.IDMeta → Option LMonoTy)
    (v : LExprM T) (k : Nat) (b : LExprM T) :
    (LExpr.betaReduceK k (fun _ => v) b).annotateFvars A =
      LExpr.betaReduceK k (fun _ => v.annotateFvars A) (b.annotateFvars A) := by
  induction b generalizing k with
  | bvar m i =>
    simp only [LExpr.annotateFvars_bvar, LExpr.betaReduceK_bvar]
    split
    · simp_all [annotateFvars_liftBVars]
    · split <;> simp
  | _ => simp_all

/-- Looking up a key in a map with mapped values maps the value found. -/
private theorem find?_map_snd {α β : Type} [DecidableEq α] (g : β → β) :
    ∀ (m : Map α β) (a : α),
      Map.find? (m.map fun p => (p.1, g p.2)) a = (Map.find? m a).map g
  | [], _ => rfl
  | (b, v) :: m, a => by
    simp only [List.map_cons, Map.find?]
    split <;> simp_all [find?_map_snd g m a]

/-- Substituting a map that binds every free variable of `e` and then re-annotating gives the
    substitution of the re-annotated values. -/
private theorem annotateFvars_substFvarsLifting_go (A : Identifier T.IDMeta → Option LMonoTy)
    (sm : Map T.Identifier (LExprM T)) (e : LExprM T) (d : Nat)
    (hb : ∀ x ∈ LExpr.LExpr.getVars e, (sm.find? x).isSome = true) :
    (LExpr.substFvarsLifting.go sm e d).annotateFvars A =
      LExpr.substFvarsLifting.go (sm.map fun p => (p.1, p.2.annotateFvars A)) e d := by
  obtain ⟨sm', hsm'⟩ : ∃ sm' : Map T.Identifier (LExprM T),
      sm' = sm.map fun p => (p.1, p.2.annotateFvars A) := ⟨_, rfl⟩
  have hfind := find?_map_snd (LExpr.annotateFvars A) sm
  rw [← hsm'] at hfind ⊢
  clear hsm'
  induction e generalizing d with
  | read m x ty =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hb x (by simp))
    simp [hv, hfind, annotateFvars_replaceMetadata1, annotateFvars_liftBVars]
  | _ => simp_all

/-- Re-annotating free variables commutes with substituting a map that binds every free
    variable of `e`, whose values are re-annotated in turn. -/
private theorem annotateFvars_substFvarsLifting (A : Identifier T.IDMeta → Option LMonoTy)
    (sm : Map T.Identifier (LExprM T)) (e : LExprM T)
    (hb : ∀ x ∈ LExpr.LExpr.getVars e, (sm.find? x).isSome = true) :
    (LExpr.substFvarsLifting e sm).annotateFvars A =
      LExpr.substFvarsLifting e (sm.map fun p => (p.1, p.2.annotateFvars A)) := by
  unfold LExpr.substFvarsLifting
  cases sm with
  | nil =>
    simp only [Map.isEmpty, List.map_nil, ↓reduceIte]
    apply annotateFvars_of_getVars_nil
    exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => by simpa [Map.find?] using hb x hx
  | cons p sm =>
    simp only [Map.isEmpty, List.map_cons, Bool.false_eq_true, ↓reduceIte]
    exact annotateFvars_substFvarsLifting_go A _ e 0 hb



omit [DecidableEq T.IDMeta] in
/-- Re-annotating free variables keeps their names. -/
private theorem annotateFvars_getVars_names (A : Identifier T.IDMeta → Option LMonoTy)
    (e : LExprM T) :
    (LExpr.freeVars (e.annotateFvars A)).map Prod.fst = (LExpr.freeVars e).map Prod.fst := by
  rw [← getVars_eq_freeVars_idents, ← getVars_eq_freeVars_idents, getVars_annotateFvars]

/-- **A reduction step under no variable values commutes with re-annotating free
    variables**, on a term consistent with a factory whose function bodies mention only
    their parameters and whose evaluators do not read free-variable annotations. -/
theorem Step.annotateFvars [Inhabited T.IDMeta] {F : @Factory T}
    (hIdent : ∀ a b : T.Identifier, a.name = b.name → a = b) (hWF : FactoryWF F)
    (hEA : F.EvalAnnotates) (A : Identifier T.IDMeta → Option LMonoTy)
    {e₁ e₂ : LExprM T} (hstep : Step F (fun _ => none) e₁ e₂)
    (hOps : OpsConsistent F e₁) :
    Step F (fun _ => none) (e₁.annotateFvars A) (e₂.annotateFvars A) := by
  induction hstep with
  | expand_fvar _ _ h => exact nomatch h
  | beta e1 e2 eres heq =>
    subst heq
    simp only [LExpr.betaReduce, LExpr.betaReduceWith, annotateFvars_betaReduceK,
      LExpr.annotateFvars_app, LExpr.annotateFvars_abs]
    exact .beta _ _ _ rfl
  | reduce_2 _ _ _ _ ih =>
    simp only [LExpr.annotateFvars_app]; exact .reduce_2 _ _ _ (ih hOps.2)
  | reduce_1 _ _ _ _ ih =>
    simp only [LExpr.annotateFvars_app]; exact .reduce_1 _ _ _ (ih hOps.1)
  | ite_reduce_then =>
    simp only [LExpr.annotateFvars_ite, LExpr.annotateFvars_const]; exact .ite_reduce_then _ _
  | ite_reduce_else =>
    simp only [LExpr.annotateFvars_ite, LExpr.annotateFvars_const]; exact .ite_reduce_else _ _
  | ite_reduce_cond _ _ _ _ _ ih =>
    simp only [LExpr.annotateFvars_ite]; exact .ite_reduce_cond _ _ _ _ (ih hOps.1)
  | ite_reduce_then_branch _ _ _ _ _ ih =>
    simp only [LExpr.annotateFvars_ite]; exact .ite_reduce_then_branch _ _ _ _ (ih hOps.2.1)
  | ite_reduce_else_branch _ _ _ _ _ ih =>
    simp only [LExpr.annotateFvars_ite]; exact .ite_reduce_else_branch _ _ _ _ (ih hOps.2.2)
  | eq_reduce_true _ _ h =>
    simp only [LExpr.annotateFvars_eq, LExpr.annotateFvars_const]
    exact .eq_reduce_true _ _ (eql_annotateFvars F A _ _ h)
  | eq_reduce_false _ _ h =>
    simp only [LExpr.annotateFvars_eq, LExpr.annotateFvars_const]
    exact .eq_reduce_false _ _ (eql_annotateFvars F A _ _ h)
  | eq_reduce_lhs _ _ _ _ ih =>
    simp only [LExpr.annotateFvars_eq]; exact .eq_reduce_lhs _ _ _ (ih hOps.1)
  | eq_reduce_rhs _ _ _ _ ih =>
    simp only [LExpr.annotateFvars_eq]; exact .eq_reduce_rhs _ _ _ (ih hOps.2)
  | expand_fn e callee fnbody new_body args fn tySubst hcall hbody hts hnew =>
    subst hnew
    obtain ⟨S, hS, -⟩ := OpsConsistent_callOfLFunc hOps hcall
    have hts' := LFuncG.computeTypeSubst_of_opTypeSubst (args := args) hS
    rw [hts] at hts'; cases hts'
    obtain ⟨_, _, _, -, -, hlen⟩ := callOfLFunc_eq_some hcall
    have hmem := callOfLFunc_func_mem F e callee args fn false hcall
    have hcall' : F.callOfLFunc (e.annotateFvars A) =
        some (callee, args.map (·.annotateFvars A), fn) := by
      rw [callOfLFunc_annotateFvars, hcall]; rfl
    refine .expand_fn _ _ _ _ _ _ tySubst hcall' hbody
      (LFuncG.computeTypeSubst_of_opTypeSubst hS) ?_
    erw [annotateFvars_substFvarsLifting]
    · rw [List.zip_map_right]; rfl
    · intro x hx
      rw [getVars_applyTypeSubst] at hx
      exact Map.find?_zip_isSome _ _ (by rw [hlen, ListMap.keys_eq_map_fst]; exact List.length_map _) x
        (lfunc_body_getVars_subset_keys hIdent fn (hWF.lfuncs_wf fn hmem) fnbody hbody x hx)
  | eval_fn e callee e' args fn denotefn hcall hce hres =>
    have hmem := callOfLFunc_func_mem F e callee args fn false hcall
    have hcall' : F.callOfLFunc (e.annotateFvars A) =
        some (callee, args.map (·.annotateFvars A), fn) := by
      rw [callOfLFunc_annotateFvars, hcall]; rfl
    exact .eval_fn _ _ _ _ _ _ hcall' hce (hEA fn hmem denotefn hce _ _ _ _ A hres.symm).symm
  | abs_subst_fvars body x hx =>
    rw [substFvarsFromEnv_none]
    simp only [LExpr.annotateFvars]
    simpa only [substFvarsFromEnv_none] using
      Step.abs_subst_fvars (F := F) (rf := fun _ => none) (body.annotateFvars A) x (by rwa [annotateFvars_getVars_names])
  | quant_subst_fvars_body tr body x hx =>
    rw [substFvarsFromEnv_none]
    simp only [LExpr.annotateFvars]
    simpa only [substFvarsFromEnv_none] using
      Step.quant_subst_fvars_body (F := F) (rf := fun _ => none) (tr.annotateFvars A) (body.annotateFvars A) x (by rwa [annotateFvars_getVars_names])
  | quant_subst_fvars_trigger tr body x hx =>
    rw [substFvarsFromEnv_none]
    simp only [LExpr.annotateFvars]
    simpa only [substFvarsFromEnv_none] using
      Step.quant_subst_fvars_trigger (F := F) (rf := fun _ => none) (tr.annotateFvars A) (body.annotateFvars A) x (by rwa [annotateFvars_getVars_names])


omit [DecidableEq T.IDMeta] in
/-- Re-annotating free variables keeps operator consistency. -/
private theorem OpsConsistent_annotateFvars {F : @Factory T} (A : Identifier T.IDMeta → Option LMonoTy)
    {e : LExprM T} (h : OpsConsistent F e) : OpsConsistent F (e.annotateFvars A) := by
  induction e with
  | read => simp only [LExpr.annotateFvars_read_identifier]; exact OpsConsistent.read
  | const | op | bvar => simpa using h
  | abs _ _ _ _ ih => simp only [LExpr.annotateFvars_abs]; unfold OpsConsistent at h ⊢; exact ih h
  | app _ _ _ ih1 ih2 =>
    simp only [LExpr.annotateFvars_app]; unfold OpsConsistent at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
  | eq _ _ _ ih1 ih2 =>
    simp only [LExpr.annotateFvars_eq]; unfold OpsConsistent at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
  | quant _ _ _ _ _ _ ih1 ih2 =>
    simp only [LExpr.annotateFvars_quant]; unfold OpsConsistent at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ _ ih1 ih2 ih3 =>
    simp only [LExpr.annotateFvars_ite]; unfold OpsConsistent at h ⊢
    exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩

omit [DecidableEq T.IDMeta] in
/-- Re-annotating by a map that annotates every free variable annotates them all. -/
private theorem annotateFvars_annotated (A : Identifier T.IDMeta → Option LMonoTy) {e : LExprM T}
    (h : ∀ x ∈ LExpr.LExpr.getVars e, (A x).isSome = true) :
    ∀ y ∈ LExpr.freeVars (e.annotateFvars A), y.2.isSome = true := by
  induction e with
  | read m x ty =>
    have hx := h x (by simp)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hx
    simp [ht]
  | const | op | bvar => simp
  | abs _ _ _ _ ih => simpa using ih (by simpa using h)
  | _ => simp_all; grind

/-- **Reduction steps under no variable values commute with re-annotating free variables.** -/
theorem StepStar.annotateFvars [Inhabited T.IDMeta] {F : @Factory T}
    (hIdent : ∀ a b : T.Identifier, a.name = b.name → a = b) (hWF : FactoryWF F)
    (hEA : F.EvalAnnotates) (hBody : FactoryG.BodyOpsConsistentOn F)
    (hEval : FactoryG.EvalOpsConsistentOn F) (A : Identifier T.IDMeta → Option LMonoTy)
    {e₁ e₂ : LExprM T} (hsteps : StepStar F (fun _ => none) e₁ e₂)
    (hOps : OpsConsistent F e₁) :
    StepStar F (fun _ => none) (e₁.annotateFvars A) (e₂.annotateFvars A) := by
  induction hsteps with
  | refl => exact .refl _
  | step _ _ _ hstep _ ih =>
    exact .step _ _ _ (Step.annotateFvars hIdent hWF hEA A hstep hOps)
      (ih (Step.OpsConsistent_preservedOn hstep hOps (fun _ _ h => nomatch h) hBody hEval))

end Annotate

omit [DecidableEq T.IDMeta] in
/-- Typing carries over between expressions equal up to metadata. -/
private theorem HasTypeA_of_eraseMetadata_eq' {Δ : List LMonoTy} {τ : LMonoTy} {e e' : LExprM T}
    (h : e.eraseMetadata = e'.eraseMetadata) (ht : LExpr.HasTypeA Δ e τ) :
    LExpr.HasTypeA Δ e' τ := by
  rw [LExpr.HasTypeA_iff_typeCheck] at ht ⊢
  rw [replaceMetadata_typeCheck (e := e') (fun _ => ()), ← LExpr.eraseMetadata, ← h,
    LExpr.eraseMetadata, ← replaceMetadata_typeCheck]
  exact ht

omit [DecidableEq T.IDMeta] in
/-- Denotations agree between expressions equal up to metadata. -/
private theorem denote_eq_of_eraseMetadata_eq [Inhabited T.IDMeta] (tc : TyConstrInterp)
    (op : OpInterp tc) (fv : FreeVarVal T tc) (vt : TyVarVal) {τ : LMonoTy}
    {e e' : LExprM T} (h : e.eraseMetadata = e'.eraseMetadata)
    (ht : LExpr.HasTypeA [] e τ) (ht' : LExpr.HasTypeA [] e' τ) :
    LExpr.denote tc op fv vt .nil e τ ht = LExpr.denote tc op fv vt .nil e' τ ht' := by
  rw [denote_replaceMetadata tc op fv vt .nil (fun _ => ()) ht,
    denote_replaceMetadata tc op fv vt .nil (fun _ => ()) ht']
  unfold LExpr.eraseMetadata at h
  congr 1

/-- **`LExpr.eval` under no variable values keeps the denotation of an expression whose free
    variables `A` annotates**, re-annotated by `A`, at every free-variable and type-variable
    valuation, in a model consistent with the factory: the re-annotated reduct is typed at the
    same type, and denotes the same. -/
theorem eval_annotateFvars_denote [DecidableEq T.Metadata] [Inhabited T.IDMeta]
    [Std.ToFormat T.Metadata] [Std.ToFormat T.IDMeta] [Traceable LExpr.EvalProvenance T.Metadata]
    {F : @Factory T} {tf : @TypeFactory T.IDMeta} {fuel : Nat}
    (hIdent : ∀ a b : T.Identifier, a.name = b.name → a = b)
    (hWF : FactoryG.WF F tf) (hSWF : FactoryG.StepWFOn F []) (hEA : F.EvalAnnotates)
    (A : Identifier T.IDMeta → Option LMonoTy) {e : LExprM T} (hOps : OpsConsistent F e)
    (hAnn : ∀ y ∈ LExpr.freeVars (e.annotateFvars A), y.2.isSome = true)
    {τ : LMonoTy} (hτ : (e.annotateFvars A).HasTypeA [] τ) :
    ∃ hτ' : ((LExpr.eval fuel F (fun _ => none : Env T) e).fst.annotateFvars A).HasTypeA [] τ,
      ∀ (tc : TyConstrInterp) (op : OpInterp tc) (fv : FreeVarVal T tc) (vt : TyVarVal),
        FactoryG.InterpConsistent tc op F → ConstrInterpConsistent tc op F →
        LExpr.denote tc op fv vt .nil (e.annotateFvars A) τ hτ =
          LExpr.denote tc op fv vt .nil
            ((LExpr.eval fuel F (fun _ => none : Env T) e).fst.annotateFvars A) τ hτ' := by
  obtain ⟨e'', hsteps, herase⟩ := eval_StepStar F (fun _ => none) e _ fuel hWF.factoryWF rfl
  have hsA := StepStar.annotateFvars hIdent hWF.factoryWF hEA hSWF.bodyOps hSWF.evalOps A hsteps
    hOps
  have hOpsA := OpsConsistent_annotateFvars A hOps
  have hAnn' : fvars_annotated_by ([] : Map T.Identifier LMonoTy) (e.annotateFvars A) :=
    fvars_annotated_by_nil_iff.mpr hAnn
  have hτ'' := (StepStar.type_preservedOn hsA hτ (noValuesStepWF F) hSWF hOpsA hAnn').1
  have herA := eraseMetadata_annotateFvars_congr A herase
  refine ⟨HasTypeA_of_eraseMetadata_eq' herA hτ'', fun tc op fv vt hIC hCC => ?_⟩
  rw [StepStar.denote_preservedAt tc op fv vt hsA hτ hτ'' (noValuesStepWF F) hSWF hWF hIC hCC
    (fun _ _ _ h => nomatch h) hOpsA hAnn']
  exact denote_eq_of_eraseMetadata_eq _ _ _ _ herA _ _

/-- **`LExpr.eval` under no variable values keeps the value an expression has in a store**,
    in a model that interprets the factory's functions and constructors as the factory computes
    them, when the factory is well formed, its reduction steps keep operators consistent, and its
    evaluators do not read free-variable annotations (`FactoryG.EvalAnnotates`), for identifiers
    their names determine: if `e`
    has a value in `σ`, its evaluation has the same one. The evaluation re-annotates free
    variables from `σ`, and reduction commutes with that re-annotation
    (`StepStar.annotateFvars`). -/
theorem denoteEval_eval_noValues [DecidableEq T.Metadata] [Inhabited T.IDMeta]
    [Std.ToFormat T.Metadata] [Std.ToFormat T.IDMeta] [Traceable LExpr.EvalProvenance T.Metadata]
    {M : ModeledFactory T} {F : @Factory T} {tf : @TypeFactory T.IDMeta} {fuel : Nat}
    (hIdent : ∀ a b : T.Identifier, a.name = b.name → a = b)
    (hWF : FactoryG.WF F tf) (hSWF : FactoryG.StepWFOn F [])
    (hIC : FactoryG.InterpConsistent M.model.tcInterp M.model.opInterp F)
    (hCC : ConstrInterpConsistent M.model.tcInterp M.model.opInterp F)
    (hEA : F.EvalAnnotates) {σ : ValStore T} {e : LExprM T}
    (hOps : OpsConsistent F e) {v : SemValue} (h : e.denoteEval M σ = some v) :
    (LExpr.eval fuel F (fun _ => none : Env T) e).fst.denoteEval M σ = some v := by
  obtain ⟨hdef, τ, hτ, hg, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp h
  letI := M.model.allInhabited
  obtain ⟨hτ₂, hden⟩ := eval_annotateFvars_denote (fuel := fuel) hIdent hWF hSWF hEA σ.ann hOps
    (annotateFvars_annotated σ.ann fun x hx => by
      obtain ⟨w, hw, -⟩ := hdef x hx
      simp [ValStore.ann, hw]) hτ
  have hdef₂ : σ.Defines M.model.tcInterp (LExpr.eval fuel F (fun _ => none) e).fst :=
    fun x hx => hdef x (eval_getVars_subset hIdent F _ hWF.factoryWF (fun _ _ h => by simp at h)
      fuel e x hx)
  rw [LExpr.denoteEval_of_hasTypeA hdef₂ hτ₂ hg]
  congr 1
  rw [LExpr.denoteEvalResult_core, LExpr.denoteEvalResult_core]
  congr 1
  exact (hden _ _ _ _ hIC hCC).symm

end LExpr

end Lambda
