/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.FunctionInlining
import all Strata.Transform.FunctionInlining
public import Strata.Languages.Core.ProcedureProps
import all Strata.Languages.Core.ProcedureProps

/-! # Properties of the function-inlining transform

Key results:

- `FunctionInlining.mapProgramExprs_id` — the program-level expression mapper
  with the identity is the identity (on top of `Procedure.mapExprs_id`, the
  program-level analog of `Statements.mapExprs_id`).
- `Strata.inlineFuncDefsC_fst`, `FunctionInlining.mapProgramExprsC_fst` — the flagged
  inliner and mapper compute what the plain ones do.
- `Strata.inlineFuncDefsC_unchanged`, `FunctionInlining.mapProgramExprsC_unchanged` — when
  the flag is false, the output is the input.
-/

public section

namespace Core

/-- `FunctionInlining.mapProgramExprs` with the identity is the identity. -/
theorem FunctionInlining.mapProgramExprs_id (pgm : Program) :
    FunctionInlining.mapProgramExprs id pgm = pgm := by
  simp only [FunctionInlining.mapProgramExprs]
  congr 1
  refine Eq.trans (List.map_congr_left ?_) (List.map_id pgm.decls)
  intro d _
  cases d with
  | ax a md => cases a; rfl
  | proc p md =>
    show Decl.proc (Procedure.mapExprs id p) md = id (Decl.proc p md)
    rw [Procedure.mapExprs_id]
    rfl
  | _ => rfl

open Lambda

/-- `inlineFuncDefs.go` with its children rewritten. -/
private def rebuild (F : Lambda.Factory CoreLParams) (fuel : Nat) (e : LExpr CoreLParams.mono) :
    LExpr CoreLParams.mono :=
  match e with
  | .app m f a => .app m (Strata.inlineFuncDefs.go F id fuel f) (Strata.inlineFuncDefs.go F id fuel a)
  | .ite m c t el => .ite m (Strata.inlineFuncDefs.go F id fuel c) (Strata.inlineFuncDefs.go F id fuel t)
      (Strata.inlineFuncDefs.go F id fuel el)
  | .abs m n ty b => .abs m n ty (Strata.inlineFuncDefs.go F id fuel b)
  | .quant m k n ty tr b => .quant m k n ty (Strata.inlineFuncDefs.go F id fuel tr)
      (Strata.inlineFuncDefs.go F id fuel b)
  | .eq m l r => .eq m (Strata.inlineFuncDefs.go F id fuel l) (Strata.inlineFuncDefs.go F id fuel r)
  | other => other

/-- One unfolding of `inlineFuncDefs.go`: rewrite the children, then inline the call at the
    node if its function has a body, re-inlining the result while fuel remains. -/
private theorem go_eq (F : Lambda.Factory CoreLParams) (fuel : Nat) (e : LExpr CoreLParams.mono) :
    Strata.inlineFuncDefs.go F id fuel e =
      match Strata.tryInlineCall F (rebuild F fuel e) with
      | some inl => (match fuel with | 0 => inl | f + 1 => Strata.inlineFuncDefs.go F id f inl)
      | none => rebuild F fuel e := by
  rw [Strata.inlineFuncDefs.go.eq_def]
  cases e <;> rfl

/-- The flagged inliner computes what `inlineFuncDefs.go` does. -/
private theorem inlineFuncDefsC_fst_go (F : Lambda.Factory CoreLParams) :
    ∀ (fuel : Nat) (e : LExpr CoreLParams.mono),
      (Strata.inlineFuncDefsC F fuel e).1 = Strata.inlineFuncDefs.go F id fuel e := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel IH =>
  have hnode : ∀ (e : LExpr CoreLParams.mono) (r : LExpr CoreLParams.mono × Bool),
      r.1 = rebuild F fuel e →
      (match Strata.tryInlineCall F r.1 with
        | some inlined => (match fuel with
          | 0 => (inlined, true)
          | f + 1 => ((Strata.inlineFuncDefsC F f inlined).1, true))
        | none => r).1 = Strata.inlineFuncDefs.go F id fuel e := by
    intro e r hr
    rw [go_eq, ← hr]
    rcases Strata.tryInlineCall F r.1 with _ | inl
    · rfl
    · rcases fuel with _ | f
      · rfl
      · exact IH f (by omega) inl
  intro e
  induction e with
  | app m f a ihf iha =>
    rw [Strata.inlineFuncDefsC]; refine hnode (.app m f a) _ ?_; simp only [rebuild, ihf, iha]
  | ite m c t el ihc iht ihe =>
    rw [Strata.inlineFuncDefsC]; refine hnode (.ite m c t el) (.ite m (Strata.inlineFuncDefsC F fuel c).1 (Strata.inlineFuncDefsC F fuel t).1 (Strata.inlineFuncDefsC F fuel el).1, (Strata.inlineFuncDefsC F fuel c).2 || (Strata.inlineFuncDefsC F fuel t).2 || (Strata.inlineFuncDefsC F fuel el).2) ?_; simp only [rebuild, ihc, iht, ihe]
  | abs m n ty b ih =>
    rw [Strata.inlineFuncDefsC]; refine hnode (.abs m n ty b) (.abs m n ty (Strata.inlineFuncDefsC F fuel b).1, (Strata.inlineFuncDefsC F fuel b).2) ?_; simp only [rebuild, ih]
  | quant m k n ty tr b ihtr ihb =>
    rw [Strata.inlineFuncDefsC]; refine hnode (.quant m k n ty tr b) (.quant m k n ty (Strata.inlineFuncDefsC F fuel tr).1 (Strata.inlineFuncDefsC F fuel b).1, (Strata.inlineFuncDefsC F fuel tr).2 || (Strata.inlineFuncDefsC F fuel b).2) ?_; simp only [rebuild, ihtr, ihb]
  | eq m l r ihl ihr =>
    rw [Strata.inlineFuncDefsC]; refine hnode (.eq m l r) (.eq m (Strata.inlineFuncDefsC F fuel l).1 (Strata.inlineFuncDefsC F fuel r).1, (Strata.inlineFuncDefsC F fuel l).2 || (Strata.inlineFuncDefsC F fuel r).2) ?_; simp only [rebuild, ihl, ihr]
  | const m c =>
    rw [Strata.inlineFuncDefsC]
    · exact hnode (.const m c) (.const m c, false) rfl
    all_goals (intros; contradiction)
  | op m o ty =>
    rw [Strata.inlineFuncDefsC]
    · exact hnode (.op m o ty) (.op m o ty, false) rfl
    all_goals (intros; contradiction)
  | bvar m i =>
    rw [Strata.inlineFuncDefsC]
    · exact hnode (.bvar m i) (.bvar m i, false) rfl
    all_goals (intros; contradiction)
  | fvar m x ty =>
    rw [Strata.inlineFuncDefsC]
    · exact hnode (.fvar m x ty) (.fvar m x ty, false) rfl
    all_goals (intros; contradiction)

/-- **The flagged inliner computes what `inlineFuncDefs` does**, with the identity hook. -/
theorem inlineFuncDefsC_fst (F : Lambda.Factory CoreLParams) (fuel : Nat)
    (e : LExpr CoreLParams.mono) :
    (Strata.inlineFuncDefsC F fuel e).1 = Strata.inlineFuncDefs F id e fuel :=
  inlineFuncDefsC_fst_go F fuel e

/-- **When the flagged inliner reports no change, it returns its input.** -/
theorem inlineFuncDefsC_unchanged (F : Lambda.Factory CoreLParams) :
    ∀ (fuel : Nat) (e : LExpr CoreLParams.mono),
      (Strata.inlineFuncDefsC F fuel e).2 = false → (Strata.inlineFuncDefsC F fuel e).1 = e := by
  intro fuel e
  induction e with
  | app m f a ihf iha =>
    rw [Strata.inlineFuncDefsC]
    split
    · intro h; cases fuel <;> simp at h
    · intro h; simp only [Bool.or_eq_false_iff] at h ⊢; rw [ihf h.1, iha h.2]
  | ite m c t el ihc iht ihe =>
    rw [Strata.inlineFuncDefsC]
    split
    · intro h; cases fuel <;> simp at h
    · intro h; simp only [Bool.or_eq_false_iff] at h ⊢; rw [ihc h.1.1, iht h.1.2, ihe h.2]
  | abs m n ty b ih =>
    rw [Strata.inlineFuncDefsC]
    split
    · intro h; cases fuel <;> simp at h
    · intro h; simp only at h ⊢; rw [ih h]
  | quant m k n ty tr b ihtr ihb =>
    rw [Strata.inlineFuncDefsC]
    split
    · intro h; cases fuel <;> simp at h
    · intro h; simp only [Bool.or_eq_false_iff] at h ⊢; rw [ihtr h.1, ihb h.2]
  | eq m l r ihl ihr =>
    rw [Strata.inlineFuncDefsC]
    split
    · intro h; cases fuel <;> simp at h
    · intro h; simp only [Bool.or_eq_false_iff] at h ⊢; rw [ihl h.1, ihr h.2]
  | const m c =>
    rw [Strata.inlineFuncDefsC]
    · split <;> intro h <;> (try cases fuel) <;> simp_all
    all_goals (intros; contradiction)
  | op m o ty =>
    rw [Strata.inlineFuncDefsC]
    · split <;> intro h <;> (try cases fuel) <;> simp_all
    all_goals (intros; contradiction)
  | bvar m i =>
    rw [Strata.inlineFuncDefsC]
    · split <;> intro h <;> (try cases fuel) <;> simp_all
    all_goals (intros; contradiction)
  | fvar m x ty =>
    rw [Strata.inlineFuncDefsC]
    · split <;> intro h <;> (try cases fuel) <;> simp_all
    all_goals (intros; contradiction)

/-- The program `mapProgramExprsC` returns is the one `mapProgramExprs` returns. -/
theorem FunctionInlining.mapProgramExprsC_fst
    (f : LExpr CoreLParams.mono → LExpr CoreLParams.mono × Bool) (p : Program) :
    (FunctionInlining.mapProgramExprsC f p).1 =
      FunctionInlining.mapProgramExprs (fun e => (f e).1) p := by
  unfold FunctionInlining.mapProgramExprsC FunctionInlining.mapProgramExprs
  simp only [Program.mk.injEq, and_true]
  generalize p.decls = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldr_cons, List.map_cons]
    cases d <;> simp only [List.cons.injEq, true_and] <;> exact ih


/-- **When the flagged mapper reports no change, it returns its input**, for a transform whose
    own flag is false only on an unchanged expression. -/
theorem FunctionInlining.mapProgramExprsC_unchanged
    (f : LExpr CoreLParams.mono → LExpr CoreLParams.mono × Bool)
    (hf : ∀ e, (f e).2 = false → (f e).1 = e) (p : Program) :
    (FunctionInlining.mapProgramExprsC f p).2 = false →
      (FunctionInlining.mapProgramExprsC f p).1 = p := by
  obtain ⟨ds⟩ := p
  unfold FunctionInlining.mapProgramExprsC
  simp only
  suffices h : ∀ ds : List Decl,
      (ds.foldr (fun d (acc : List Decl × Bool) =>
        match d with
        | .ax ax md => (.ax { ax with e := (f ax.e).1 } md :: acc.1, acc.2 || (f ax.e).2)
        | .lemma l md => (.lemma { l with e := (f l.e).1 } md :: acc.1, acc.2 || (f l.e).2)
        | .proc q md =>
          (.proc (q.mapExprs (fun e => (f e).1)) md :: acc.1,
            acc.2 || decide (q.mapExprs (fun e => (f e).1) ≠ q))
        | other => (other :: acc.1, acc.2)) ([], false)).2 = false →
      (ds.foldr (fun d (acc : List Decl × Bool) =>
        match d with
        | .ax ax md => (.ax { ax with e := (f ax.e).1 } md :: acc.1, acc.2 || (f ax.e).2)
        | .lemma l md => (.lemma { l with e := (f l.e).1 } md :: acc.1, acc.2 || (f l.e).2)
        | .proc q md =>
          (.proc (q.mapExprs (fun e => (f e).1)) md :: acc.1,
            acc.2 || decide (q.mapExprs (fun e => (f e).1) ≠ q))
        | other => (other :: acc.1, acc.2)) ([], false)).1 = ds by
    intro h0; simp only [Program.mk.injEq, and_true]; exact h ds h0
  intro ds
  induction ds with
  | nil => intro _; rfl
  | cons d ds ih =>
    simp only [List.foldr_cons]
    cases d with
    | ax a md =>
      simp only [Bool.or_eq_false_iff]
      rintro ⟨h1, h2⟩
      rw [ih h1, hf _ h2]
    | lemma l md =>
      simp only [Bool.or_eq_false_iff]
      rintro ⟨h1, h2⟩
      rw [ih h1, hf _ h2]
    | proc q md =>
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Classical.not_not]
      rintro ⟨h1, h2⟩
      rw [ih h1, h2]
    | _ => intro h; simp only at h ⊢; rw [ih h]

end Core

end -- public section
