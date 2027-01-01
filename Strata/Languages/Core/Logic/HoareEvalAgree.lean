/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.Hoare
public import Strata.Languages.Core.Logic.ContractToHoareTriple
public import Strata.DL.Imperative.BigStep.Sem
public import Strata.DL.Imperative.Logic.TraceRelations
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Lambda.Factory
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.BigStep.SemProps
import Strata.DL.Imperative.BigStep.Adequacy
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.Logic.TraceRelationsProps
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.Languages.Core.Logic.LangDefProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Core.Logic.ContractToHoareTripleProps
import Strata.DL.Lambda.LExprProps
import Strata.Languages.Core.ProcedureProps
import all Strata.Languages.Core.Procedure
import Strata.Util.ListUtilsProps

/-! # Hoare triples across a map of the expressions of statements

`EvalAgree F F' r Q` says that `F'` reads every expression `r e` as `F` reads `e`, for `e`
satisfying `Q`, with the same carriers. A run of statements whose expressions satisfy `Q` under
`F` is then a run of the statements with their expressions mapped by `r` under `F'`, with the
same outcome and corresponding events, so a triple on the mapped statements over the factory of
`F'` gives one on the statements over the factory of `F` (`triple_of_evalAgree`). The same
holds of a CFG whose commands and guards are mapped (`tripleUnstructured_of_evalAgree`). Contract
preconditions and postconditions carry over the same way (`contractPre_of_evalAgree`,
`contractPost_of_evalAgree`). The two factories have the same `true` (`EvalAgree.ttVal`). A
pass that renames operators uses this with the model of its output's factory.
-/

namespace Core.Logic

open Core Lambda Imperative

public section

/-! ## Running statements whose expressions are mapped -/

section EvalAgree

/-- `F'` reads every expression `r e` as `F` reads `e`, for `e` satisfying `Q`, with the same
    interpretation of type constructors (so the same values of each type), and reads variables as
    the store holds them. -/
structure EvalAgree (F F' : Expression.Factory) (r : Expression.Expr → Expression.Expr)
    (Q : Expression.Expr → Prop) : Prop where
  tc : F'.model.tcInterp = F.model.tcInterp
  eval : ∀ e, Q e → ∀ σ, Expression.eval F' σ (r e) = Expression.eval F σ e
  var : WellFormedSemanticEvalVar (P := Expression) F'

variable {F F' : Expression.Factory} {r : Expression.Expr → Expression.Expr}
  {Q : Expression.Expr → Prop}

/-- The two factories give each value the same types. -/
private theorem EvalAgree.valueOfTy (h : EvalAgree F F' r Q) (v : Expression.Val)
    (ty : Expression.Ty) :
    HasVal.valueOfTy F' v ty ↔ HasVal.valueOfTy F v ty := by
  show (v.tc = F'.model.tcInterp ∧ _) ↔ (v.tc = F.model.tcInterp ∧ _)
  rw [h.tc]

/-- The two factories give each stored value the same types. -/
private theorem EvalAgree.valueOfStoredTy (h : EvalAgree F F' r Q) (σ : SemanticStore Expression)
    (x : Expression.Ident) (v : Expression.Val) :
    HasVal.valueOfStoredTy (P := Expression) F' σ x v ↔
      HasVal.valueOfStoredTy (P := Expression) F σ x v := by
  simp only [HasVal.valueOfStoredTy, h.valueOfTy]

/-- The two factories have the same `true`. -/
theorem EvalAgree.ttVal (h : EvalAgree F F' r Q) :
    HasBool.ttVal (P := Expression) F' = HasBool.ttVal F := by
  show Lambda.SemValue.ofBool F'.model.tcInterp Bool.true =
    Lambda.SemValue.ofBool F.model.tcInterp Bool.true
  rw [h.tc]

/-- The two factories have the same `false`. -/
private theorem EvalAgree.ffVal (h : EvalAgree F F' r Q) :
    HasBool.ffVal (P := Expression) F' = HasBool.ffVal F := by
  show Lambda.SemValue.ofBool F'.model.tcInterp Bool.false =
    Lambda.SemValue.ofBool F.model.tcInterp Bool.false
  rw [h.tc]

/-- An event of a run under `F` and its counterpart under `F'`: a counterpart in the sense of
    `Event.WeakensAssume evalInterp`, each captured under its own factory. -/
@[expose] def EventAgree (F F' : Expression.Factory) (e e' : Event Expression) : Prop :=
  Event.WeakensAssume BigStep.evalInterp e e' ∧ e.condition.factory = F ∧
    e'.condition.factory = F'

/-- A captured condition under `F` and its image under `F'` hold alike. -/
private theorem EvalAgree.holds_iff (h : EvalAgree F F' r Q) {e : Expression.Expr} (he : Q e)
    (σ : SemanticStore Expression) (l : String) (md : MetaData Expression) :
    (BigStep.evalInterp : ConditionInterp Expression).holds ()
        { factory := F, store := σ, label := l, expr := e, metadata := md } ↔
      (BigStep.evalInterp : ConditionInterp Expression).holds ()
        { factory := F', store := σ, label := l, expr := r e, metadata := md } := by
  show Expression.eval F σ e = some (HasBool.ttVal F) ↔
    Expression.eval F' σ (r e) = some (HasBool.ttVal F')
  rw [h.eval e he, h.ttVal]

/-- A command run under `F` is a run of the mapped command under `F'`, with the same store
    change and corresponding events. -/
private theorem cmd_agree (h : EvalAgree F F' r Q) {c : Cmd Expression}
    {σ σ' : SemanticStore Expression} {evs : List (Event Expression)}
    (hQ : ∀ e ∈ Statement.collectExprs (.cmd (.cmd c)), Q e)
    (hrun : EvalCmdE Expression F σ c σ' evs) :
    ∃ evs', BigStep.EvalE F' σ (Command.mapExpr r (.cmd c)) σ' evs' ∧
      List.Rel₂ (EventAgree F F') evs evs' := by
  cases hrun with
  | eval_init hev hinit hty hwf =>
    refine ⟨[], ?_, .nil⟩
    have he := hQ _ (by rw [Statement.collectExprs_init]; exact List.mem_singleton_self _)
    exact EvalCmdE.eval_init ((h.eval _ he _).trans hev) hinit ((h.valueOfTy _ _).2 hty) h.var
  | eval_init_unconstrained hinit hty hwf =>
    exact ⟨[], EvalCmdE.eval_init_unconstrained hinit ((h.valueOfTy _ _).2 hty) h.var, .nil⟩
  | eval_set hev hupd hst hwf =>
    refine ⟨[], ?_, .nil⟩
    have he := hQ _ (by rw [Statement.collectExprs_set]; exact List.mem_singleton_self _)
    exact EvalCmdE.eval_set ((h.eval _ he _).trans hev) hupd ((h.valueOfStoredTy _ _ _).2 hst)
      h.var
  | eval_set_nondet hupd hst hwf =>
    exact ⟨[], EvalCmdE.eval_set_nondet hupd ((h.valueOfStoredTy _ _ _).2 hst) h.var, .nil⟩
  | eval_assert =>
    have he := hQ _ (by rw [Statement.collectExprs_assert]; exact List.mem_singleton_self _)
    exact ⟨_, EvalCmdE.eval_assert,
      .cons ⟨⟨rfl, rfl, fun _ => h.holds_iff he _ _ _⟩, rfl, rfl⟩
        (.cons ⟨⟨rfl, rfl, fun _ => (h.holds_iff he _ _ _).1⟩, rfl, rfl⟩ .nil)⟩
  | eval_check =>
    have he := hQ _ (by rw [Statement.collectExprs_check]; exact List.mem_singleton_self _)
    exact ⟨_, EvalCmdE.eval_check,
      .cons ⟨⟨rfl, rfl, fun _ => h.holds_iff he _ _ _⟩, rfl, rfl⟩ .nil⟩
  | eval_assume =>
    have he := hQ _ (by rw [Statement.collectExprs_assume]; exact List.mem_singleton_self _)
    exact ⟨_, EvalCmdE.eval_assume,
      .cons ⟨⟨rfl, rfl, fun _ => (h.holds_iff he _ _ _).1⟩, rfl, rfl⟩ .nil⟩
  | eval_cover =>
    have he := hQ _ (by rw [Statement.collectExprs_cover]; exact List.mem_singleton_self _)
    exact ⟨_, EvalCmdE.eval_cover,
      .cons ⟨⟨rfl, rfl, fun _ => h.holds_iff he _ _ _⟩, rfl, rfl⟩ .nil⟩

/-- A guard entering or exiting under `F` does so mapped under `F'`. -/
private theorem guard_agree (h : EvalAgree F F' r Q) {σ : SemanticStore Expression}
    {g : ExprOrNondet Expression} (hQ : ∀ e ∈ ExprOrNondet.toList g, Q e) :
    (BigStep.guardEnters F σ g → BigStep.guardEnters F' σ (g.map r)) ∧
    (BigStep.guardExits F σ g → BigStep.guardExits F' σ (g.map r)) := by
  cases g with
  | det e =>
    have he := hQ e (by simp [ExprOrNondet.toList])
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · show Expression.eval F' σ (r e) = some (HasBool.ttVal F')
      rw [h.eval e he, h.ttVal]; exact hg
    · show Expression.eval F' σ (r e) = some (HasBool.ffVal F')
      rw [h.eval e he, h.ffVal]; exact hg
  | nondet => exact ⟨id, id⟩

mutual
/-- **A run of a statement list under `F` is a run of the mapped list under `F'`**, from the same
    store with the same outcome and corresponding events, when every expression of the list
    satisfies `Q`. -/
private theorem evalAgree_run (h : EvalAgree F F' r Q) :
    ∀ {ss : List Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)}
      {o : BigStep.Outcome Expression}, BigStep.BRun F ss σ evs o →
    (∀ e ∈ Statements.collectExprs ss, Q e) →
    ∃ evs', BigStep.BRun F' (Statements.mapExprs r ss) σ evs' o ∧
      List.Rel₂ (EventAgree F F') evs evs'
  | _, _, _, _, .nil, _ => ⟨[], .nil, .nil⟩
  | _, _, _, _, .cons_normal h1 h2, hQ => by
    simp only [Statements.collectExprs_cons, List.mem_append] at hQ
    obtain ⟨e1, h1', r1⟩ := evalAgree_runS h h1 fun e he => hQ e (.inl he)
    obtain ⟨e2, h2', r2⟩ := evalAgree_run h h2 fun e he => hQ e (.inr he)
    exact ⟨e1 ++ e2, .cons_normal h1' h2', r1.append r2⟩
  | _, _, _, _, .cons_exit h1, hQ => by
    simp only [Statements.collectExprs_cons, List.mem_append] at hQ
    obtain ⟨e1, h1', r1⟩ := evalAgree_runS h h1 fun e he => hQ e (.inl he)
    exact ⟨e1, .cons_exit h1', r1⟩

/-- A run of a statement under `F` is a run of the mapped statement under `F'`, from the same
    store with the same outcome and corresponding events, when every expression of the statement
    satisfies `Q`. -/
private theorem evalAgree_runS (h : EvalAgree F F' r Q) :
    ∀ {s : Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)}
      {o : BigStep.Outcome Expression}, BigStep.BRunS F s σ evs o →
    (∀ e ∈ Statement.collectExprs s, Q e) →
    ∃ evs', BigStep.BRunS F' (Statement.mapExprs r s) σ evs' o ∧
      List.Rel₂ (EventAgree F F') evs evs'
  | _, _, _, _, .cmd (c := .cmd c) hc, hQ => by
    obtain ⟨evs', h', hr⟩ := cmd_agree h hQ hc
    rw [Statement.mapExprs_cmd]
    exact ⟨evs', .cmd h', hr⟩
  | _, _, _, _, .cmd (c := .call _ _ _ _) hc, _ => hc.elim
  | _, _, _, _, .ite_true hg hrun, hQ => by
    simp only [Statement.collectExprs_ite, List.mem_append] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_run h hrun fun e he => hQ e (.inl (.inr he))
    rw [Statement.mapExprs_ite]
    exact ⟨evs', .ite_true ((guard_agree h fun e he => hQ e (.inl (.inl he))).1 hg) h', hr⟩
  | _, _, _, _, .ite_false hg hrun, hQ => by
    simp only [Statement.collectExprs_ite, List.mem_append] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_run h hrun fun e he => hQ e (.inr he)
    rw [Statement.mapExprs_ite]
    exact ⟨evs', .ite_false ((guard_agree h fun e he => hQ e (.inl (.inl he))).2 hg) h', hr⟩
  | _, _, _, _, .ite_nondet_true hrun, hQ => by
    simp only [Statement.collectExprs_ite, List.mem_append] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_run h hrun fun e he => hQ e (.inl (.inr he))
    rw [Statement.mapExprs_ite]
    exact ⟨evs', .ite_nondet_true h', hr⟩
  | _, _, _, _, .ite_nondet_false hrun, hQ => by
    simp only [Statement.collectExprs_ite, List.mem_append] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_run h hrun fun e he => hQ e (.inr he)
    rw [Statement.mapExprs_ite]
    exact ⟨evs', .ite_nondet_false h', hr⟩
  | _, _, _, _, .block hrun, hQ => by
    simp only [Statement.collectExprs_block] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_run h hrun hQ
    rw [Statement.mapExprs_block]
    exact ⟨evs', .block h', hr⟩
  | _, _, _, _, .exit, _ => by
    rw [Statement.mapExprs_exit]; exact ⟨[], .exit, .nil⟩
  | _, _, _, _, .loop_exit hg, hQ => by
    simp only [Statement.collectExprs_loop, List.mem_append] at hQ
    rw [Statement.mapExprs_loop]
    exact ⟨[], .loop_exit ((guard_agree h fun e he => hQ e (.inl (.inl (.inl he)))).2 hg),
      .nil⟩
  | _, _, _, _, .loop_iter hg hbody hrest, hQ => by
    have hQ' := hQ
    simp only [Statement.collectExprs_loop, List.mem_append] at hQ
    obtain ⟨e1, h1', r1⟩ := evalAgree_run h hbody fun e he => hQ e (.inr he)
    obtain ⟨e2, h2', r2⟩ := evalAgree_runS h hrest hQ'
    rw [Statement.mapExprs_loop] at h2' ⊢
    exact ⟨e1 ++ e2, .loop_iter ((guard_agree h fun e he => hQ e (.inl (.inl (.inl he)))).1 hg)
      h1' h2', r1.append r2⟩
  | _, _, _, _, .loop_break hg hbody, hQ => by
    simp only [Statement.collectExprs_loop, List.mem_append] at hQ
    obtain ⟨e1, h1', r1⟩ := evalAgree_run h hbody fun e he => hQ e (.inr he)
    rw [Statement.mapExprs_loop]
    exact ⟨e1, .loop_break ((guard_agree h fun e he => hQ e (.inl (.inl (.inl he)))).1 hg)
      h1', r1⟩
end

mutual
/-- **A reach of a statement list under `F` is a reach of the mapped list under `F'`**, from the
    same store with corresponding events, when every expression of the list satisfies `Q`. -/
private theorem evalAgree_reach (h : EvalAgree F F' r Q) :
    ∀ {ss : List Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)},
    BigStep.BReach F ss σ evs → (∀ e ∈ Statements.collectExprs ss, Q e) →
    ∃ evs', BigStep.BReach F' (Statements.mapExprs r ss) σ evs' ∧
      List.Rel₂ (EventAgree F F') evs evs'
  | _, _, _, .here h1, hQ => by
    simp only [Statements.collectExprs_cons, List.mem_append] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_reachS h h1 fun e he => hQ e (.inl he)
    exact ⟨evs', .here h', hr⟩
  | _, _, _, .later h1 h2, hQ => by
    simp only [Statements.collectExprs_cons, List.mem_append] at hQ
    obtain ⟨e1, h1', r1⟩ := evalAgree_runS h h1 fun e he => hQ e (.inl he)
    obtain ⟨e2, h2', r2⟩ := evalAgree_reach h h2 fun e he => hQ e (.inr he)
    exact ⟨e1 ++ e2, .later h1' h2', r1.append r2⟩

/-- A reach of a statement under `F` is a reach of the mapped statement under `F'`, from the
    same store with corresponding events, when every expression of the statement satisfies
    `Q`. -/
private theorem evalAgree_reachS (h : EvalAgree F F' r Q) :
    ∀ {s : Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)},
    BigStep.BReachS F s σ evs → (∀ e ∈ Statement.collectExprs s, Q e) →
    ∃ evs', BigStep.BReachS F' (Statement.mapExprs r s) σ evs' ∧
      List.Rel₂ (EventAgree F F') evs evs'
  | _, _, _, .cmd (c := .cmd c) hc hne, hQ => by
    obtain ⟨evs', h', hr⟩ := cmd_agree h hQ hc
    have hne' : evs' ≠ [] := fun h0 => hne (by subst h0; cases hr; rfl)
    rw [Statement.mapExprs_cmd]
    exact ⟨evs', .cmd h' hne', hr⟩
  | _, _, _, .cmd (c := .call _ _ _ _) hc _, _ => hc.elim
  | _, _, _, .ite_true hg hrun, hQ => by
    simp only [Statement.collectExprs_ite, List.mem_append] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_reach h hrun fun e he => hQ e (.inl (.inr he))
    rw [Statement.mapExprs_ite]
    exact ⟨evs', .ite_true ((guard_agree h fun e he => hQ e (.inl (.inl he))).1 hg) h', hr⟩
  | _, _, _, .ite_false hg hrun, hQ => by
    simp only [Statement.collectExprs_ite, List.mem_append] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_reach h hrun fun e he => hQ e (.inr he)
    rw [Statement.mapExprs_ite]
    exact ⟨evs', .ite_false ((guard_agree h fun e he => hQ e (.inl (.inl he))).2 hg) h', hr⟩
  | _, _, _, .ite_nondet_true hrun, hQ => by
    simp only [Statement.collectExprs_ite, List.mem_append] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_reach h hrun fun e he => hQ e (.inl (.inr he))
    rw [Statement.mapExprs_ite]
    exact ⟨evs', .ite_nondet_true h', hr⟩
  | _, _, _, .ite_nondet_false hrun, hQ => by
    simp only [Statement.collectExprs_ite, List.mem_append] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_reach h hrun fun e he => hQ e (.inr he)
    rw [Statement.mapExprs_ite]
    exact ⟨evs', .ite_nondet_false h', hr⟩
  | _, _, _, .block hrun, hQ => by
    simp only [Statement.collectExprs_block] at hQ
    obtain ⟨evs', h', hr⟩ := evalAgree_reach h hrun hQ
    rw [Statement.mapExprs_block]
    exact ⟨evs', .block h', hr⟩
  | _, _, _, .loop_here hg hbody, hQ => by
    simp only [Statement.collectExprs_loop, List.mem_append] at hQ
    obtain ⟨e1, h1', r1⟩ := evalAgree_reach h hbody fun e he => hQ e (.inr he)
    rw [Statement.mapExprs_loop]
    exact ⟨e1, .loop_here ((guard_agree h fun e he => hQ e (.inl (.inl (.inl he)))).1 hg) h1',
      r1⟩
  | _, _, _, .loop_later hg hbody hrest, hQ => by
    have hQ' := hQ
    simp only [Statement.collectExprs_loop, List.mem_append] at hQ
    obtain ⟨e1, h1', r1⟩ := evalAgree_run h hbody fun e he => hQ e (.inr he)
    obtain ⟨e2, h2', r2⟩ := evalAgree_reachS h hrest hQ'
    rw [Statement.mapExprs_loop] at h2' ⊢
    exact ⟨e1 ++ e2, .loop_later ((guard_agree h fun e he => hQ e (.inl (.inl (.inl he)))).1 hg)
      h1' h2', r1.append r2⟩
end

/-- Corresponding events give corresponding traces (`Trace.WeakensAssumes evalInterp`), whose
    events are captured under `F` and under `F'`. -/
private theorem eventAgree_traces {s t : Trace Expression} (h : List.Rel₂ (EventAgree F F') s t) :
    Trace.WeakensAssumes BigStep.evalInterp s t ∧ (∀ ev ∈ s, ev.condition.factory = F) ∧
      ∀ ev ∈ t, ev.condition.factory = F' := by
  induction h with
  | nil => exact ⟨.nil, nofun, nofun⟩
  | cons he _ ih =>
    obtain ⟨hw, hs, ht⟩ := ih
    refine ⟨.cons he.1 hw, fun ev hev => ?_, fun ev hev => ?_⟩
    · rcases List.mem_cons.mp hev with rfl | hev
      · exact he.2.1
      · exact hs ev hev
    · rcases List.mem_cons.mp hev with rfl | hev
      · exact he.2.2
      · exact ht ev hev

/-- **A triple on mapped statements gives one on the statements.**  Let every entry `ρ` of the
    statements `ss`, which make no call, have a counterpart over the same store: a runtime factory
    `E'` over `Fout` reading every expression of `ss` mapped by `r` as `ρ.factory` reads it
    (`EvalAgree`), at which the triple's precondition and gate hold and whose postcondition at a
    store gives the postcondition at that store over `ρ.factory`. Then the triple on the mapped
    statements over `Fout` gives the triple on `ss` over `Fin`. -/
theorem triple_of_evalAgree {π π' : String → Option Procedure}
    {params params' : Core.Logic.InitEnvWFParams} {Fin Fout : Lambda.Factory CoreLParams}
    {Pre Post Pre' Post' : Imperative.Env Expression → Prop} {ss : List Statement}
    (hnc : Statements.noCalls ss = Bool.true)
    (hentry : ∀ ρ, Pre ρ → Core.Logic.BlockInitEnvWF params ss ρ →
      ∃ (E' : Expression.Factory) (Q : Expression.Expr → Prop), EvalAgree ρ.factory E' r Q ∧
        (∀ e ∈ Statements.collectExprs ss, Q e) ∧ ρ.factory.factory = Fin ∧
        E'.factory = Fout ∧ Pre' ⟨ρ.store, E'⟩ ∧
        Core.Logic.BlockInitEnvWF params' (Statements.mapExprs r ss) ⟨ρ.store, E'⟩ ∧
        ∀ σ, Post' ⟨σ, E'⟩ → Post ⟨σ, ρ.factory⟩)
    (ht : Core.Logic.Hoare.Triple π' params' Pre' (Statements.mapExprs r ss) Post' Fout) :
    Core.Logic.Hoare.Triple π params Pre ss Post Fin := by
  intro ρ hp hg
  obtain ⟨σ, E⟩ := ρ
  obtain ⟨E', Q, hA, hQ, hFin, hFout, hp', hg', hpost⟩ := hentry _ hp hg
  obtain ⟨hvalid, hpostt⟩ := ht ⟨σ, E'⟩ hp' hg'
  have hWB := hg'.bool
  refine ⟨fun cfg trace hrun => ?_, fun ρ' trace hterm hreach => ?_⟩
  · rcases Classical.em (trace = []) with rfl | htr
    · exact Trace.AssertionsValid.nil
    have h' := Core.Logic.star_evalE hrun hnc
    obtain ⟨evs', hb', hrel⟩ := evalAgree_reach hA (BigStep.star_breach h' htr) hQ
    obtain ⟨cfg', hc'⟩ := BigStep.breach_star hWB hb'
    have hrun' := Core.Logic.star_core π' hc'
    obtain ⟨hw, hs, ht'⟩ := eventAgree_traces hrel
    have hv' := (assertionsValid_denote_iff fun ev hev => by
      rw [ht' ev hev]; exact hFout).1 (hvalid _ _ hrun')
    exact (assertionsValid_denote_iff fun ev hev => by
      rw [hs ev hev]; exact hFin).2 (hw.assertionsValid_reflect hv')
  · have key : ∀ (o : BigStep.Outcome Expression),
        BigStep.BRun E ss σ trace o →
        (∀ evs', BigStep.BRun E' (Statements.mapExprs r ss) σ evs' o →
          (Core.Logic.EventLang.coreBlock π').traceStar
            ((Core.Logic.EventLang.coreBlock π').stmtCfg (Statements.mapExprs r ss) ⟨σ, E'⟩)
            evs' (BigStep.oCfg E' o) → Trace.Reachable Expression
              (Core.Logic.DenoteBasedInterp Fout) evs' → Post' ⟨o.store, E'⟩) →
        Post ⟨o.store, E⟩ := by
      intro o hb hk
      obtain ⟨evs', hb'', hrel⟩ := evalAgree_run hA hb hQ
      obtain ⟨hw, hs, ht'⟩ := eventAgree_traces hrel
      have hrunT := Core.Logic.star_core π' (BigStep.brun_star hWB hb'')
      have hreach' : Trace.Reachable Expression (Core.Logic.DenoteBasedInterp Fout) evs' := by
        refine (reachable_denote_iff fun ev hev => by rw [ht' ev hev]; exact hFout).2 ?_
        obtain ⟨w, hw'⟩ := (reachable_denote_iff fun ev hev => by
          rw [hs ev hev]; exact hFin).1 hreach
        exact ⟨w, hw.assumptionsHold_transfer hw'⟩
      exact hpost _ (hk evs' hb'' hrunT hreach')
    rcases hterm with hterm | ⟨l, hterm⟩
    · have h' := Core.Logic.star_evalE hterm hnc
      have hE := starE_preserves_factory h'
      obtain ⟨σ', E₁⟩ := ρ'
      simp only at hE
      subst hE
      exact key (.normal σ') (BigStep.star_brun.1 h') fun evs' _ hrunT hr =>
        hpostt _ _ (.inl hrunT) hr
    · have h' := Core.Logic.star_evalE hterm hnc
      have hE := starE_preserves_factory h'
      obtain ⟨σ', E₁⟩ := ρ'
      simp only at hE
      subst hE
      exact key (.exit l σ') (BigStep.star_brun.2 h') fun evs' _ hrunT hr =>
        hpostt _ _ (.inr ⟨l, hrunT⟩) hr

/-! ### Runs of CFGs whose expressions are mapped -/

/-- **The commands and guards of a CFG satisfy `Q`**: every command of every block is a base
    command (no call) whose expressions satisfy `Q`, and every guard of a conditional jump
    satisfies `Q`. -/
@[expose] def DetCFG.ExprsSatisfy (Q : Expression.Expr → Prop) (cfg : Core.DetCFG) : Prop :=
  ∀ lb ∈ cfg.blocks,
    (∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c' ∧ ∀ e ∈ Statement.collectExprs (.cmd c), Q e) ∧
    ∀ e lt lf md, lb.2.transfer = .goto (.det e) lt lf md → Q e

/-- A CFG configuration of a run of `cfg` under `F` and its counterpart in a run of `cfg` with
    its commands and guards mapped by `r` under `F'`: the same control point and store, the
    residual commands of a block of `cfg` and their images. -/
private inductive CfgAgree (F F' : Expression.Factory) (r : Expression.Expr → Expression.Expr)
    (cfg : Core.DetCFG) :
    CFGConfig String Command Expression → CFGConfig String Command Expression → Prop where
  | atBlock (t : String) (σ : SemanticStore Expression) :
      CfgAgree F F' r cfg (.atBlock cfg t ⟨σ, F⟩)
        (.atBlock (Core.DetCFG.mapCmdsGuards cfg (Command.mapExpr r) r) t ⟨σ, F'⟩)
  | inBlock {t : String} {cs : List Command} {tr : TransferCmd String Expression}
      {σ : SemanticStore Expression} (lb : String × BasicBlock String Command Expression)
      (hlb : lb ∈ cfg.blocks) (hcs : cs <:+ lb.2.cmds) (htr : tr = lb.2.transfer) :
      CfgAgree F F' r cfg (.inBlock cfg t cs tr ⟨σ, F⟩)
        (.inBlock (Core.DetCFG.mapCmdsGuards cfg (Command.mapExpr r) r) t
          (cs.map (Command.mapExpr r)) (tr.mapGuard r) ⟨σ, F'⟩)
  | terminal (σ : SemanticStore Expression) :
      CfgAgree F F' r cfg (.terminal ⟨σ, F⟩) (.terminal ⟨σ, F'⟩)

/-- A base command run under `F` is a run of the mapped command under `F'`, with corresponding
    events, in Core's command semantics. -/
private theorem cmdE_agree (h : EvalAgree F F' r Q) {π π' : String → Option Procedure}
    {c : Cmd Expression} {σ σ' : SemanticStore Expression} {evs : List (Event Expression)}
    (hQ : ∀ e ∈ Statement.collectExprs (.cmd (.cmd c)), Q e)
    (hrun : EvalCommandE π F σ (.cmd c) σ' evs) :
    ∃ evs', EvalCommandE π' F' σ (Command.mapExpr r (.cmd c)) σ' evs' ∧
      List.Rel₂ (EventAgree F F') evs evs' := by
  cases hrun with
  | cmd_sem h0 =>
    obtain ⟨evs', h', hrel⟩ := cmd_agree h hQ h0
    refine ⟨evs', ?_, hrel⟩
    revert h'
    cases c with
    | init n ty e md => cases e <;> exact fun h' => EvalCommandE.cmd_sem h'
    | set n e md => cases e <;> exact fun h' => EvalCommandE.cmd_sem h'
    | _ => exact fun h' => EvalCommandE.cmd_sem h'

/-- One step of a CFG run under `F` is a step of the mapped CFG's run under `F'`, with
    corresponding events and configurations. -/
private theorem cfgAgree_step (h : EvalAgree F F' r Q) {π π' : String → Option Procedure}
    {cfg : Core.DetCFG} (hQ : DetCFG.ExprsSatisfy Q cfg)
    {c₁ c₂ c₁' : CFGConfig String Command Expression} {evs : List (Event Expression)}
    (hs : StepCFGE Expression (EvalCommandE π) c₁ evs c₂) (hr : CfgAgree F F' r cfg c₁ c₁') :
    ∃ evs' c₂', StepCFGE Expression (EvalCommandE π') c₁' evs' c₂' ∧
      List.Rel₂ (EventAgree F F') evs evs' ∧ CfgAgree F F' r cfg c₂ c₂' := by
  cases hr with
  | atBlock t σ =>
    cases hs with
    | fetch hlook =>
      rename_i b
      refine ⟨[], _, .fetch (by rw [Core.DetCFG.lookup_mapCmdsGuards, hlook]; rfl), .nil,
        .inBlock (t, b) (List.mem_of_lookup_eq_some hlook) (List.suffix_refl _) rfl⟩
  | inBlock lb hlb hcs htr =>
    have hlbQ := hQ lb hlb
    cases hs with
    | step_cmd hcmd =>
      rename_i c cs σ' evs0
      obtain ⟨c', rfl, hc⟩ := hlbQ.1 _ (hcs.subset List.mem_cons_self)
      obtain ⟨evs', h', hrel⟩ := cmdE_agree (π' := π') h hc hcmd
      exact ⟨evs', _, .step_cmd h', hrel,
        .inBlock lb hlb ((List.suffix_cons _ _).trans hcs) htr⟩
    | goto_true hbc =>
      rename_i e lt lf md
      have he := hlbQ.2 e lt lf md htr.symm
      refine ⟨[], _, ?_, .nil, .atBlock lt _⟩
      rw [TransferCmd.mapGuard_condGoto]
      refine .goto_true ?_
      show Expression.eval F' _ (r e) = _
      rw [h.eval e he, h.ttVal]
      exact hbc
    | goto_false hbc =>
      rename_i e lt lf md
      have he := hlbQ.2 e lt lf md htr.symm
      refine ⟨[], _, ?_, .nil, .atBlock lf _⟩
      rw [TransferCmd.mapGuard_condGoto]
      refine .goto_false ?_
      show Expression.eval F' _ (r e) = _
      rw [h.eval e he, h.ffVal]
      exact hbc
    | nondet_true =>
      refine ⟨[], _, ?_, .nil, .atBlock _ _⟩
      rw [TransferCmd.mapGuard_nondetGoto]
      exact .nondet_true
    | nondet_false =>
      refine ⟨[], _, ?_, .nil, .atBlock _ _⟩
      rw [TransferCmd.mapGuard_nondetGoto]
      exact .nondet_false
    | finish =>
      refine ⟨[], _, ?_, .nil, .terminal _⟩
      rw [TransferCmd.mapGuard_finish]
      exact .finish
  | terminal σ => cases hs

/-- **A CFG run under `F` is a run of the mapped CFG under `F'`**, with corresponding events and
    configurations, when the CFG's commands and guards are mapped agreeably. -/
private theorem cfgAgree_star (h : EvalAgree F F' r Q) {π π' : String → Option Procedure}
    {cfg : Core.DetCFG} (hQ : DetCFG.ExprsSatisfy Q cfg)
    {c₁ c₂ c₁' : CFGConfig String Command Expression} {evs : List (Event Expression)}
    (hs : ReflTransTrace (StepCFGE Expression (EvalCommandE π)) c₁ evs c₂)
    (hr : CfgAgree F F' r cfg c₁ c₁') :
    ∃ evs' c₂', ReflTransTrace (StepCFGE Expression (EvalCommandE π')) c₁' evs' c₂' ∧
      List.Rel₂ (EventAgree F F') evs evs' ∧ CfgAgree F F' r cfg c₂ c₂' := by
  induction hs generalizing c₁' with
  | refl => exact ⟨[], c₁', .refl _, .nil, hr⟩
  | step x e y rest z hxy _ ih =>
    obtain ⟨e', y', hxy', hrel, hry⟩ := cfgAgree_step (π' := π') h hQ hxy hr
    obtain ⟨rest', z', hyz', hrel', hrz⟩ := ih hry
    exact ⟨e' ++ rest', z', .step _ _ _ _ _ hxy' hyz', hrel.append hrel', hrz⟩

/-- **A CFG triple on mapped commands and guards gives one on the CFG.**  Let every entry `ρ` of
    the CFG `cfg`, none of whose commands is a call, have a counterpart over the same store: a
    runtime factory `E'` over `Fout` reading every command and guard of `cfg` mapped by `r` as
    `ρ.factory` reads them (`EvalAgree`), at which the precondition and gate of the mapped CFG
    hold, and whose postcondition at an exit store gives the postcondition at that store over
    `ρ.factory`. Then the triples of the mapped CFG over `Fout`, pinned to each entry, give those
    of `cfg` over `Fin`. -/
theorem tripleUnstructured_of_evalAgree {π π' : String → Option Procedure}
    {params params' : Core.Logic.InitEnvWFParams} {Fin Fout : Lambda.Factory CoreLParams}
    {Pre Pre' : Imperative.Env Expression → Prop}
    {Post Post' : Imperative.Env Expression → Imperative.Env Expression → Prop}
    {cfg : Core.DetCFG}
    (hentry : ∀ ρ, Pre ρ → Core.Logic.CFGInitEnvWF params cfg ρ →
      ∃ (E' : Expression.Factory) (Q : Expression.Expr → Prop), EvalAgree ρ.factory E' r Q ∧
        DetCFG.ExprsSatisfy Q cfg ∧ ρ.factory.factory = Fin ∧ E'.factory = Fout ∧
        Pre' ⟨ρ.store, E'⟩ ∧
        Core.Logic.CFGInitEnvWF params' (Core.DetCFG.mapCmdsGuards cfg (Command.mapExpr r) r)
          ⟨ρ.store, E'⟩ ∧
        ∀ σ, Post' ⟨ρ.store, E'⟩ ⟨σ, E'⟩ → Post ρ ⟨σ, ρ.factory⟩)
    (ht : ∀ ρE, Core.Logic.Hoare.TripleUnstructured π' params' (fun ρ => Pre' ρ ∧ ρ = ρE)
      (Core.DetCFG.mapCmdsGuards cfg (Command.mapExpr r) r) (Post' ρE) Fout) :
    ∀ ρE, Core.Logic.Hoare.TripleUnstructured π params (fun ρ => Pre ρ ∧ ρ = ρE) cfg
      (Post ρE) Fin := by
  intro ρE ρ ⟨hp, hρ⟩ hg
  subst hρ
  obtain ⟨σ, E⟩ := ρ
  obtain ⟨E', Q, hA, hQ, hFin, hFout, hp', hg', hpost⟩ := hentry _ hp hg
  obtain ⟨hvalid, hpostt⟩ := ht ⟨σ, E'⟩ ⟨σ, E'⟩ ⟨hp', rfl⟩ hg'
  refine ⟨fun c trace hrun => ?_, fun ρ' trace hterm hreach => ?_⟩
  · obtain ⟨evs', c', hrun', hrel, -⟩ :=
      cfgAgree_star (π' := π') hA hQ hrun (.atBlock cfg.entry σ)
    obtain ⟨hw, hs, ht'⟩ := eventAgree_traces hrel
    have hv' := (assertionsValid_denote_iff fun ev hev => by
      rw [ht' ev hev]; exact hFout).1 (hvalid c' evs' hrun')
    exact (assertionsValid_denote_iff fun ev hev => by
      rw [hs ev hev]; exact hFin).2 (hw.assertionsValid_reflect hv')
  · have hrunT : ReflTransTrace (StepCFGE Expression (EvalCommandE π))
        (.atBlock cfg cfg.entry ⟨σ, E⟩) trace (.terminal ρ') := by
      rcases hterm with h | ⟨_, h⟩ <;> exact h
    obtain ⟨evs', c', hrun', hrel, hr⟩ :=
      cfgAgree_star (π' := π') hA hQ hrunT (.atBlock cfg.entry σ)
    cases hr with
    | terminal σ' =>
      obtain ⟨hw, hs, ht'⟩ := eventAgree_traces hrel
      have hreach' : Trace.Reachable Expression (Core.Logic.DenoteBasedInterp Fout) evs' := by
        refine (reachable_denote_iff fun ev hev => by rw [ht' ev hev]; exact hFout).2 ?_
        obtain ⟨w, hw'⟩ := (reachable_denote_iff fun ev hev => by
          rw [hs ev hev]; exact hFin).1 hreach
        exact ⟨w, hw.assumptionsHold_transfer hw'⟩
      exact hpost σ' (hpostt ⟨σ', E'⟩ evs' (.inl hrun') hreach')

end EvalAgree

/-! ## Contract clauses across a map of expressions -/

section CheckAgree

variable {E E' : Expression.Factory} {r : Expression.Expr → Expression.Expr}
  {Q : Expression.Expr → Prop}

/-- A contract check holds over the input's factory when its image holds over the output's. -/
private theorem checkAsPredicate_mapExpr_iff (hA : EvalAgree E E' r Q)
    {Fin Fout : Lambda.Factory CoreLParams}
    (hE : E.factory = Fin) (hE' : E'.factory = Fout) {σ : SemanticStore Expression}
    {l : CoreLabel} {c : Procedure.Check} (hq : Q c.expr) :
    Core.Logic.Hoare.Procedure.checkAsPredicate Fout ⟨σ, E'⟩ l { c with expr := r c.expr } ↔
      Core.Logic.Hoare.Procedure.checkAsPredicate Fin ⟨σ, E⟩ l c := by
  unfold Core.Logic.Hoare.Procedure.checkAsPredicate
  constructor
  · intro h w
    have h' := (Core.Logic.denoteBasedInterp_holds_iff_of_factory hE' ⟨fun _ => False⟩).1 (h _)
    refine (Core.Logic.denoteBasedInterp_holds_iff_of_factory hE w).2 ?_
    simp only at h' ⊢
    change Expression.eval E' σ (r c.expr) = _ at h'
    change Expression.eval E σ c.expr = _
    rw [← hA.eval _ hq, ← hA.ttVal]
    exact h'
  · intro h w
    have h' := (Core.Logic.denoteBasedInterp_holds_iff_of_factory hE ⟨fun _ => False⟩).1 (h _)
    refine (Core.Logic.denoteBasedInterp_holds_iff_of_factory hE' w).2 ?_
    simp only at h' ⊢
    change Expression.eval E σ c.expr = _ at h'
    change Expression.eval E' σ (r c.expr) = _
    rw [hA.eval _ hq, hA.ttVal]
    exact h'

/-- The contract precondition over the input's factory gives its image's. -/
theorem contractPre_of_evalAgree (hA : EvalAgree E E' r Q)
    {Fin Fout : Lambda.Factory CoreLParams} (hE' : E'.factory = Fout) {proc : Procedure}
    (hq : ∀ lc ∈ proc.spec.preconditions.toList, Q lc.2.expr) {σ : SemanticStore Expression}
    (h : Core.Logic.Hoare.Procedure.contractPre Fin proc ⟨σ, E⟩) :
    Core.Logic.Hoare.Procedure.contractPre Fout (proc.mapAllExprs r) ⟨σ, E'⟩ := by
  obtain ⟨hpre, hE, hrest⟩ := h
  refine ⟨fun l c hm => ?_, hE', hrest⟩
  obtain ⟨⟨l0, c0⟩, hm0, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact (checkAsPredicate_mapExpr_iff hA hE hE' (hq _ hm0)).2 (hpre l0 c0 hm0)

/-- The contract postcondition of the image over the output's factory gives the input's. -/
theorem contractPost_of_evalAgree (hA : EvalAgree E E' r Q)
    {Fin Fout : Lambda.Factory CoreLParams} (hE : E.factory = Fin) (hE' : E'.factory = Fout)
    {proc : Procedure} (hq : ∀ lc ∈ proc.spec.postconditions.toList, Q lc.2.expr)
    {σ : SemanticStore Expression}
    (h : Core.Logic.Hoare.Procedure.contractPost Fout (proc.mapAllExprs r) ⟨σ, E'⟩) :
    Core.Logic.Hoare.Procedure.contractPost Fin proc ⟨σ, E⟩ := by
  intro l c hm hattr
  have hm' : (l, { c with expr := r c.expr }) ∈ (proc.mapAllExprs r).spec.postconditions.toList :=
    List.mem_map_of_mem (f := fun (lc : CoreLabel × Procedure.Check) =>
      (lc.1, { lc.2 with expr := r lc.2.expr })) hm
  exact (checkAsPredicate_mapExpr_iff hA hE hE' (hq _ hm)).1 (h l _ hm' hattr)

end CheckAgree

end -- public section

end Core.Logic
