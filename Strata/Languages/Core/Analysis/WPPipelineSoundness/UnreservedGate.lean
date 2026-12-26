/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.StoreFrame
public import Strata.Transform.NondetElimCoreCorrect
public import Strata.Transform.InsertLoopInvariantAssertsCoreCorrect
import Strata.DL.Imperative.Logic.TraceRelationsProps

/-! # Contracts on an entry with dropped names

Dropping from the entry store names that a contract does not mention (`Core.Logic.dropEnv`)
keeps what the contract reads: a check reading no dropped name holds as before
(`checkAsPredicate_dropEnv`), the entry with the names dropped satisfies the preconditions when
the entry does (`contractPre_dropEnv`), and a final environment meets the postconditions when
its copy with the names dropped does (`contractPost_of_dropEnv`). Axioms and `distinct`
declarations reading no dropped name hold at the entry with the names dropped exactly when they
hold at the entry (`axiomsBefore_dropEnv`).

Key theorems: `checkAsPredicate_dropEnv`, `contractPre_dropEnv`, `contractPost_of_dropEnv`,
`axiomsBefore_dropEnv`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Core.Logic Imperative

variable {gb mp : String}

/-! ## Contracts on the dropped entry -/

/-- A condition read over `F` in an environment over `F` holds as it holds with names it does
    not read dropped. -/
theorem checkAsPredicate_dropEnv {N : Expression.Ident → Bool} {F : Lambda.Factory CoreLParams}
    {ρ : Imperative.Env Expression} (hF : ρ.factory.factory = F) {l : CoreLabel}
    {c : Procedure.Check}
    (hav : NamesAvoid N (HasFvars.getFvars (P := Expression) c.expr)) :
    Hoare.Procedure.checkAsPredicate F (dropEnv N ρ) l c ↔
      Hoare.Procedure.checkAsPredicate F ρ l c :=
  forall_congr' fun w => (denoteBasedInterp_stableUnder_dropArg N F w
    { factory := ρ.factory, store := ρ.store, label := l, expr := c.expr, metadata := c.md } _
    ⟨rfl, hF, hav⟩).symm

/-- The free variables of a pre- or postcondition of a contract mentioning no dropped name. -/
private theorem check_fvars {N : Expression.Ident → Bool} {q : Procedure}
    (h : ContractNamesAvoid N q) {l : CoreLabel} {c : Procedure.Check}
    (hc : (l, c) ∈ q.spec.preconditions.toList ∨ (l, c) ∈ q.spec.postconditions.toList) :
    NamesAvoid N (HasFvars.getFvars (P := Expression) c.expr) := fun x hx =>
  h.2 c.expr (hc.elim (fun hc => List.mem_append_left _ (List.mem_map.2 ⟨_, hc, rfl⟩))
    fun hc => List.mem_append_right _ (List.mem_map.2 ⟨_, hc, rfl⟩)) x (List.mem_append_left _ hx)

/-- **A contract mentioning no dropped name admits the entry with the names dropped.** -/
theorem contractPre_dropEnv {N : Expression.Ident → Bool} {F : Lambda.Factory CoreLParams}
    {q : Procedure} (hav : ContractNamesAvoid N q) {ρ : Imperative.Env Expression}
    (h : Hoare.Procedure.contractPreUnscoped F q ρ) :
    Hoare.Procedure.contractPreUnscoped F q (dropEnv N ρ) := by
  obtain ⟨hpre, hF, hold, hin, hout⟩ := h
  have hn : ∀ x ∈ contractEntryNames q, (dropEnv N ρ).store x = ρ.store x :=
    fun x hx => by simp [dropEnv, dropStore, hav.1 x hx]
  refine ⟨fun l c hc => (checkAsPredicate_dropEnv hF (check_fvars hav (.inl hc))).2 (hpre l c hc),
    hF, fun id hid => ?_, fun id ty hid => ?_, fun id ty hid => ?_⟩
  · rw [hn _ (List.mem_append_right _ (List.mem_map.2 ⟨id, hid, rfl⟩)),
      hn _ (List.mem_append_left _ (List.mem_append_right _ hid))]
    exact hold id hid
  · rw [hn id (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨_, hid, rfl⟩))))]
    exact hin id ty hid
  · rw [hn id (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨_, hid, rfl⟩))))]
    exact hout id ty hid

/-- **A contract mentioning no dropped name ends in its postcondition** at an environment over
    `F` when it does with the names dropped. -/
theorem contractPost_of_dropEnv {N : Expression.Ident → Bool} {F : Lambda.Factory CoreLParams}
    {q : Procedure} (hav : ContractNamesAvoid N q) {ρ : Imperative.Env Expression}
    (hF : ρ.factory.factory = F) (h : Hoare.Procedure.contractPost F q (dropEnv N ρ)) :
    Hoare.Procedure.contractPost F q ρ := fun l c hc ha =>
  (checkAsPredicate_dropEnv hF (check_fvars hav (.inr hc))).1 (h l c hc ha)

/-- **The axioms and `distinct` declarations before a procedure hold at the entry with names
    they do not read dropped exactly when they hold at the entry.** -/
theorem axiomsBefore_dropEnv {N : Expression.Ident → Bool} {n : String} {p : Program}
    (hav : ∀ d ∈ p.declsBeforeProcedure n, exprsNamesAvoid N (entryFormulas d))
    (ρ : Imperative.Env Expression) :
    Core.Specification.AxiomsBeforeProcedureDecl n p (dropEnv N ρ) ↔
      Core.Specification.AxiomsBeforeProcedureDecl n p ρ := by
  unfold Core.Specification.AxiomsBeforeProcedureDecl
  simp only [dropEnv]
  generalize p.declsBeforeProcedure n = l at hav ⊢
  induction l with
  | nil => exact Iff.rfl
  | cons d ds ih =>
    have hd := hav d List.mem_cons_self
    have hev : ∀ e ∈ entryFormulas d, Lambda.LExpr.denoteEval ρ.factory
        (dropStore N ρ.store) e = Lambda.LExpr.denoteEval ρ.factory ρ.store e :=
      fun e he => eval_dropStore _ _ fun x hx => hd e he x (List.mem_append_left _ hx)
    have ih := ih fun d' hd' => hav d' (List.mem_cons_of_mem _ hd')
    cases d with
    | ax a md =>
      exact and_congr (iff_of_eq (congrArg (· = _) (hev a.e (by simp [entryFormulas])))) ih
    | distinct nm es md =>
      exact and_congr
        ⟨List.Pairwise.imp_of_mem fun ha hb h => by
          rwa [← hev _ ha, ← hev _ hb],
          List.Pairwise.imp_of_mem fun ha hb h => by rwa [hev _ ha, hev _ hb]⟩ ih
    | _ => exact ih

end Core.Specification.Analysis.WPPipeline

end -- public section
