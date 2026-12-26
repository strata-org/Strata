/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingLemma
import Strata.Languages.Core.Typing.Props.ProgramTypeProps

/-! # Simplifying a program keeps it typed

Simplify rewrites the procedures (`simplifyProcedure`) and the lemmas (`simplifyLemma`) of a
program from one context `base` and keeps its other declarations. When the context each
declaration of a well-typed program is typed in is `CtxOK` for `base`, the rewritten program is
well typed from the same context (`ProgramWellTyped.of_simplify`): it declares the same names, and
each rewritten declaration is typed in the context the original is typed in.

Key theorems: `ProgramWellTyped.of_simplify`. -/

public section

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Simplify

/-- **Simplifying the procedures and lemmas of a well-typed program keeps it well typed.** Let
    every context a declaration of `p` is typed in be `CtxOK` for `base`, every procedure of `p`
    have no type parameters and no control-flow graph body and a structured body without loops or
    calls whose expressions are `ExprOK` over the factory of `base` and conditions
    operator-consistent over its fold factory, and every lemma of `p` be operator-consistent
    over the fold factory and have ground annotations. Then `p` with its procedures and lemmas
    simplified from `base` is well typed from the context `p` is. -/
theorem ProgramWellTyped.of_simplify {C0 : LContext CoreLParams} {ts : TypeScopes} {p : Program}
    {base : Ctx} (h : ProgramWellTyped C0 ts p)
    (hctx : ∀ pre rest C, pre ++ rest = p.decls → DeclsWellTyped p C0 ts pre C → CtxOK C base)
    (hprocs : ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs = [] ∧
      (∀ g o, q.body ≠ .cfg g o) ∧
      (∀ c ∈ q.spec.preconditions.values ++ q.spec.postconditions.values,
        OpsConsistent base.foldFactory c.expr) ∧ ∀ ss opq, q.body = .structured ss opq →
        Block.exprsOKIn base.factory (fun x => q.paramTys.lookup x) ss ∧
          Block.noLoops ss = true ∧ Statements.noCalls ss = true)
    (hlemmas : ∀ l md, Decl.lemma l md ∈ p.decls →
      OpsConsistent base.foldFactory l.e ∧ annotTyVars l.e = [])
    {f : Decl → Decl} (hfp : ∀ q md, f (.proc q md) = .proc (simplifyProcedure base q) md)
    (hfl : ∀ l md, f (.lemma l md) = .lemma { l with e := simplifyLemma base l.e } md)
    (hfo : ∀ d, (∀ q md, d ≠ .proc q md) → (∀ l md, d ≠ .lemma l md) → f d = d) :
    ProgramWellTyped C0 ts { p with decls := p.decls.map f } := by
  have hfd : ∀ d, declNameKind (f d) = declNameKind d ∧ (f d).names = d.names := fun d => by
    cases d with
    | proc q md =>
      rw [hfp]
      exact ⟨rfl, by simp only [Decl.names, Decl.name, simplifyProcedure_header]⟩
    | lemma l md => rw [hfl]; exact ⟨rfl, rfl⟩
    | _ => rw [hfo _ (by intro _ _ h; cases h) (by intro _ _ h; cases h)]; exact ⟨rfl, rfl⟩
  have hnames : ∀ k, programNamesOfKind { p with decls := p.decls.map f } k =
      programNamesOfKind p k := fun k => by
    unfold programNamesOfKind
    simp only
    induction p.decls with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, List.filter_cons, (hfd d).1]
      split <;> simp only [List.flatMap_cons, (hfd d).2, ih]
  obtain ⟨hnd, C', hds⟩ := h
  refine ⟨fun k => hnames k ▸ hnd k, C', ?_⟩
  suffices hsuf : ∀ pre ds C C'', pre ++ ds = p.decls → DeclsWellTyped p C0 ts pre C →
      DeclsWellTyped p C ts ds C'' →
      DeclsWellTyped { p with decls := p.decls.map f } C ts (ds.map f) C'' from
    hsuf [] _ _ _ rfl (.nil _ _) hds
  intro pre ds C C'' hpre hpt hd
  clear hds hnd
  induction hd generalizing pre with
  | nil => exact .nil _ _
  | cons C C₁ C₂ ts d ds hd _ ih =>
    have hC := hctx pre (d :: ds) C hpre hpt
    have hmem : d ∈ p.decls := hpre ▸ List.mem_append_right _ (List.mem_cons_self ..)
    refine .cons _ _ _ _ _ _ ?_ (ih hctx (pre ++ [d]) (by rw [List.append_assoc]; exact hpre)
      (hpt.append (.cons _ _ _ _ _ _ hd (.nil _ _))))
    cases hd with
    | proc _ q md hp =>
      obtain ⟨hta, hcfg, hops, hss⟩ := hprocs q md hmem
      rw [hfp]
      exact .proc _ _ _ _ (simplifyProcedure_typed hC hp
        (fun n hn => (hnames .type) ▸ hn) hops hta hcfg hss)
    | lemma _ l md hwt hnodup hsub =>
      have hl := simplifyLemma_typed hC hwt (hlemmas l md hmem).1 (hlemmas l md hmem).2
      rw [hfl]
      exact .lemma _ _ _ _ hl.1 hnodup fun v hv => by rw [hl.2] at hv; cases hv
    | _ =>
      rw [hfo _ (by intro _ _ h; cases h) (by intro _ _ h; cases h)]
      constructor <;> assumption

end Core.SimplifyTyping

end
