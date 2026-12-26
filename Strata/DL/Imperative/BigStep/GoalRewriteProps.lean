/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.BigStep.GoalRewrite
import Strata.DL.Imperative.StmtProps
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.Util.ListUtilsProps
import all Strata.DL.Imperative.BigStep.GoalRewrite

/-! # Rewriting goals under facts preserves failures: the proofs

A sound pass (`GoalRewrite.Sound`) keeps the runs and reaches of a loop-free list
(`Block.noLoops`) whose commands it is sound on (`CmdsOk`) in both directions,
with corresponding events from the source to the rewrite (`Pass.run_fwd`, `Pass.run_bwd`,
`Pass.reach_fwd`, `Pass.reach_bwd`), so a failure of the source is a failure of the rewrite
of the same target (`Pass.fails_of_fails`), and conversely where the source's goals have
values (`Pass.fails_of_fails_out`). The proofs read the big-step semantics (`BRun`,
`BReach`) by recursion on the program.

Traces that correspond event for event up to the first assumption that fails
(`UpToFailedAssume`) keep what an assertion claims, since an assertion after a failed
assumption claims nothing. Where the first trace's occurrences of an assertion have values,
its validity and its satisfiability carry back from the second trace to the first
(`upToFailedAssume_assertionValid`, `upToFailedAssume_assertionSatisfiable`), and so does the
validity of every assertion where all the first trace's goals have values
(`UpToFailedAssumeValued`, `upToFailedAssumeValued_assertionsValid`). A failure carries over
from the first trace to the second (`upToFailedAssume_assertFails`), and back where the first
trace's occurrences of the assertion have values (`upToFailedAssume_assertFails_rev`).

Key theorems: `Pass.run_fwd`, `Pass.run_bwd`, `Pass.reach_fwd`, `Pass.reach_bwd`,
`Pass.fails_of_fails`, `Pass.fails_of_fails_out`, `Pass.stmts_noLoops`,
`upToFailedAssume_assertionValid`, `upToFailedAssumeValued_assertionsValid`,
`upToFailedAssume_assertionSatisfiable`, `upToFailedAssume_assertFails`,
`upToFailedAssume_assertFails_rev`. -/

namespace Imperative
namespace BigStep
namespace GoalRewrite

public section

variable {P : PureExpr} {D : Type}

/-! ## Events -/

/-- Corresponding traces appended correspond. -/
private theorem rel₂_append {a a' b b' : List (Event P)} (ha : List.Rel₂ EvRel a a')
    (hb : List.Rel₂ EvRel b b') : List.Rel₂ EvRel (a ++ b) (a' ++ b') := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

mutual

/-- The rewrite of a list without loops has no loops. -/
theorem Pass.stmts_noLoops (π : Pass P D) : ∀ (ss : PStmts P) (d : D),
    Block.noLoops ss = true → Block.noLoops (π.stmts d ss).1 = true
  | [], _, _ => by simp [Pass.stmts, Block.noLoops, Block.allSubstmts]
  | s :: rest, d, h => by
    simp only [Block.noLoops, Block.allSubstmts, Bool.and_eq_true, Pass.stmts] at h ⊢
    exact ⟨π.stmt_noLoops s d h.1, π.stmts_noLoops rest _ h.2⟩

/-- The rewrite of a statement without loops has no loops. -/
private theorem Pass.stmt_noLoops (π : Pass P D) : ∀ (s : PStmt P) (d : D),
    Stmt.noLoops s = true → Stmt.noLoops (π.stmt d s).1 = true
  | .cmd (.cmd _), _, _ => by simp [Pass.stmt, Stmt.noLoops, Stmt.allSubstmts, Stmt.isNotLoop]
  | .cmd (.call ..), _, _ => by simp [Pass.stmt, Stmt.noLoops, Stmt.allSubstmts, Stmt.isNotLoop]
  | .block _ ss _, d, h => by
    simp only [Stmt.noLoops, Stmt.allSubstmts, Stmt.isNotLoop, Bool.true_and,
      Pass.stmt] at h ⊢
    exact π.stmts_noLoops ss d h
  | .ite _ ts es _, d, h => by
    simp only [Stmt.noLoops, Stmt.allSubstmts, Stmt.isNotLoop, Bool.true_and,
      Bool.and_eq_true, Pass.stmt] at h ⊢
    exact ⟨π.stmts_noLoops ts d h.1, π.stmts_noLoops es d h.2⟩
  | .loop .., _, h => by simp [Stmt.noLoops, Stmt.allSubstmts, Stmt.isNotLoop] at h
  | .exit .., _, _ => by simp [Pass.stmt, Stmt.noLoops, Stmt.allSubstmts, Stmt.isNotLoop]

end

variable [HasBool P] [HasFvar P]
omit [HasFvar P] in
/-- Corresponding traces have the same assumptions. -/
theorem assumeOk_of_rel₂ {evs evs' : List (Event P)} (h : List.Rel₂ EvRel evs evs')
    (hA : AssumeOk evs) : AssumeOk evs' := by
  intro c hc
  induction h with
  | nil => simp at hc
  | @cons e e' es es' he _ ih =>
    rcases List.mem_cons.mp hc with hc | hc
    · subst hc
      cases e <;> simp only [EvRel] at he
      subst he
      exact hA _ (List.mem_cons_self ..)
    · exact ih (fun c h => hA c (List.mem_cons_of_mem _ h)) hc

omit [HasFvar P] in
/-- The traces corresponding to a trace have its assumptions. -/
private theorem assumeOk_of_rel₂_rev {evs evs' : List (Event P)}
    (h : List.Rel₂ EvRel evs evs') (hA : AssumeOk evs') : AssumeOk evs := by
  intro c hc
  induction h with
  | nil => simp at hc
  | @cons e e' es es' he _ ih =>
    rcases List.mem_cons.mp hc with hc | hc
    · subst hc
      cases e' <;> simp only [EvRel] at he
      subst he
      exact hA _ (List.mem_cons_self ..)
    · exact ih (fun c h => hA c (List.mem_cons_of_mem _ h)) hc

omit [HasFvar P] in
/-- The assumptions of an appended trace hold in each part. -/
theorem assumeOk_append {a b : List (Event P)} (h : AssumeOk (a ++ b)) :
    AssumeOk a ∧ AssumeOk b :=
  ⟨fun c hc => h c (List.mem_append_left _ hc), fun c hc => h c (List.mem_append_right _ hc)⟩

/-! ## Commands -/

/-- A command run corresponds to a run of the command related to it, from the same
    store to the same store. -/
private theorem cmd_fwd {F : P.Factory} {R : P.Expr → P.Expr → Prop} {c c' : Cmd P}
    {σ σ' : SemanticStore P} {evs : List (Event P)} (hR : ∀ e e', R e e' →
      ∀ v, P.eval F σ e = some v → P.eval F σ e' = some v)
    (hc : CmdRel R c c') (h : EvalCmdE P F σ c σ' evs) :
    ∃ evs', EvalCmdE P F σ c' σ' evs' ∧ List.Rel₂ EvRel evs evs' := by
  cases hc with
  | same =>
    refine ⟨evs, h, ?_⟩
    clear hR
    cases h <;> repeat first | exact .nil | refine .cons ?_ .nil
    all_goals simp [EvRel, ArgRel]
  | assert he =>
    cases h
    exact ⟨_, .eval_assert, .cons ⟨rfl, rfl, rfl, rfl, hR _ _ he⟩ .nil⟩
  | check he =>
    cases h
    exact ⟨_, .eval_check, .cons ⟨rfl, rfl, rfl, rfl, hR _ _ he⟩ .nil⟩
  | cover he =>
    cases h
    exact ⟨_, .eval_cover, .cons ⟨rfl, rfl, rfl, rfl, hR _ _ he⟩ .nil⟩

/-- A run of the related command corresponds to a run of the command. -/
private theorem cmd_bwd {F : P.Factory} {R : P.Expr → P.Expr → Prop} {c c' : Cmd P}
    {σ σ' : SemanticStore P} {evs' : List (Event P)} (hR : ∀ e e', R e e' →
      ∀ v, P.eval F σ e = some v → P.eval F σ e' = some v)
    (hc : CmdRel R c c') (h : EvalCmdE P F σ c' σ' evs') :
    ∃ evs, EvalCmdE P F σ c σ' evs ∧ List.Rel₂ EvRel evs evs' := by
  cases hc with
  | same =>
    refine ⟨evs', h, ?_⟩
    clear hR
    cases h <;> repeat first | exact .nil | refine .cons ?_ .nil
    all_goals simp [EvRel, ArgRel]
  | assert he =>
    cases h
    exact ⟨_, .eval_assert, .cons ⟨rfl, rfl, rfl, rfl, hR _ _ he⟩ .nil⟩
  | check he =>
    cases h
    exact ⟨_, .eval_check, .cons ⟨rfl, rfl, rfl, rfl, hR _ _ he⟩ .nil⟩
  | cover he =>
    cases h
    exact ⟨_, .eval_cover, .cons ⟨rfl, rfl, rfl, rfl, hR _ _ he⟩ .nil⟩


/-! ## Runs and reaches -/

variable {F : P.Factory} {π : Pass P D} {γ : D → SemanticStore P → Prop}
  {ok : Cmd P → Prop}

mutual

/-- **A run of a loop-free list is a run of its rewrite**, with corresponding events and the
    same outcome; the facts after the list hold at its normal end. -/
theorem Pass.run_fwd (hS : Sound F π γ ok) : ∀ (ss : PStmts P) {d : D} {σ : SemanticStore P}
    {evs : List (Event P)} {o : Outcome P}, γ d σ → BRun F ss σ evs o → AssumeOk evs →
    CmdsOk ok ss → Block.noLoops ss = true →
    ∃ evs', BRun F (π.stmts d ss).1 σ evs' o ∧ List.Rel₂ EvRel evs evs' ∧
      ∀ σ1, o = .normal σ1 → γ (π.stmts d ss).2 σ1
  | [], _, _, _, _, hγ, h, _, hok, hss => by
    cases h
    exact ⟨[], .nil, .nil, fun _ h => by cases h; exact hγ⟩
  | s :: rest, _, _, _, _, hγ, h, hA, hok, hss => by
    rw [Block.noLoops_cons, Bool.and_eq_true] at hss
    simp only [Pass.stmts]
    cases h with
    | cons_normal h1 h2 =>
      obtain ⟨hA1, hA2⟩ := assumeOk_append hA
      obtain ⟨e1, r1, m1, p1⟩ := Pass.runS_fwd hS s hγ h1 hA1 hok.1 hss.1
      obtain ⟨e2, r2, m2, p2⟩ := Pass.run_fwd hS rest (p1 _ rfl) h2 hA2 hok.2 hss.2
      exact ⟨e1 ++ e2, .cons_normal r1 r2, rel₂_append m1 m2, p2⟩
    | cons_exit h1 =>
      obtain ⟨e1, r1, m1, _⟩ := Pass.runS_fwd hS s hγ h1 hA hok.1 hss.1
      exact ⟨e1, .cons_exit r1, m1, fun _ h => by cases h⟩

/-- **A run of a loop-free statement is a run of its rewrite**: `Pass.run_fwd` for one
    statement. -/
private theorem Pass.runS_fwd (hS : Sound F π γ ok) : ∀ (s : PStmt P) {d : D} {σ : SemanticStore P}
    {evs : List (Event P)} {o : Outcome P}, γ d σ → BRunS F s σ evs o → AssumeOk evs →
    StmtCmdsOk ok s → Stmt.noLoops s = true →
    ∃ evs', BRunS F (π.stmt d s).1 σ evs' o ∧ List.Rel₂ EvRel evs evs' ∧
      ∀ σ1, o = .normal σ1 → γ (π.stmt d s).2 σ1
  | .cmd (.cmd c), d, σ, evs, _, hγ, h, hA, hok, hss => by
    simp only [Pass.stmt]
    cases h with
    | cmd h =>
      obtain ⟨evs', h', hr⟩ := cmd_fwd (fun _ _ he => he σ hγ) (hS.cmd_rel d c hok) h
      exact ⟨evs', .cmd h', hr, fun _ he => by cases he; exact hS.cmd_post d c σ _ evs hok hγ h hA⟩
  | .cmd (.call ..), _, _, _, _, _, h, _, hok, hss => by
    cases h with
    | cmd h => exact h.elim
  | .block l ss md, d, σ, evs, _, hγ, h, hA, hok, hss => by
    rw [Stmt.noLoops_block] at hss
    have h0 := h
    simp only [Pass.stmt]
    cases h with
    | block h =>
      obtain ⟨e', r, m, _⟩ := Pass.run_fwd hS ss hγ h hA hok hss
      exact ⟨e', .block r, m, fun σ1 he => hS.forget_post d _ σ evs σ1 hγ (he ▸ h0)⟩
  | .ite c ts es md, d, σ, evs, _, hγ, h, hA, hok, hss => by
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hss
    have h0 := h
    simp only [Pass.stmt]
    cases h with
    | ite_true hc h =>
      obtain ⟨e', r, m, _⟩ := Pass.run_fwd hS ts hγ h hA hok.1 hss.1
      exact ⟨e', .ite_true hc r, m, fun σ1 he => hS.forget_post d _ σ evs σ1 hγ (he ▸ h0)⟩
    | ite_false hc h =>
      obtain ⟨e', r, m, _⟩ := Pass.run_fwd hS es hγ h hA hok.2 hss.2
      exact ⟨e', .ite_false hc r, m, fun σ1 he => hS.forget_post d _ σ evs σ1 hγ (he ▸ h0)⟩
    | ite_nondet_true h =>
      obtain ⟨e', r, m, _⟩ := Pass.run_fwd hS ts hγ h hA hok.1 hss.1
      exact ⟨e', .ite_nondet_true r, m, fun σ1 he => hS.forget_post d _ σ evs σ1 hγ (he ▸ h0)⟩
    | ite_nondet_false h =>
      obtain ⟨e', r, m, _⟩ := Pass.run_fwd hS es hγ h hA hok.2 hss.2
      exact ⟨e', .ite_nondet_false r, m, fun σ1 he => hS.forget_post d _ σ evs σ1 hγ (he ▸ h0)⟩
  | .loop .., _, _, _, _, _, _, _, _, hss => by simp [Stmt.noLoops_loop] at hss
  | .exit .., _, _, _, _, _, h, _, hok, hss => by
    cases h
    exact ⟨[], .exit, .nil, fun _ h => by cases h⟩

end

mutual

/-- **A run of the rewrite of a loop-free list is a run of the list**, with corresponding
    events and the same outcome; the facts after the list hold at its normal end. -/
theorem Pass.run_bwd (hS : Sound F π γ ok) : ∀ (ss : PStmts P) {d : D} {σ : SemanticStore P}
    {evs' : List (Event P)} {o : Outcome P}, γ d σ → BRun F (π.stmts d ss).1 σ evs' o →
    AssumeOk evs' →
    CmdsOk ok ss → Block.noLoops ss = true →
    ∃ evs, BRun F ss σ evs o ∧ List.Rel₂ EvRel evs evs' ∧
      ∀ σ1, o = .normal σ1 → γ (π.stmts d ss).2 σ1
  | [], _, _, _, _, hγ, h, _, hok, hss => by
    simp only [Pass.stmts] at h ⊢
    cases h
    exact ⟨[], .nil, .nil, fun _ h => by cases h; exact hγ⟩
  | s :: rest, _, _, _, _, hγ, h, hA, hok, hss => by
    rw [Block.noLoops_cons, Bool.and_eq_true] at hss
    simp only [Pass.stmts] at h ⊢
    cases h with
    | cons_normal h1 h2 =>
      obtain ⟨hA1, hA2⟩ := assumeOk_append hA
      obtain ⟨e1, r1, m1, p1⟩ := Pass.runS_bwd hS s hγ h1 hA1 hok.1 hss.1
      obtain ⟨e2, r2, m2, p2⟩ := Pass.run_bwd hS rest (p1 _ rfl) h2 hA2 hok.2 hss.2
      exact ⟨e1 ++ e2, .cons_normal r1 r2, rel₂_append m1 m2, p2⟩
    | cons_exit h1 =>
      obtain ⟨e1, r1, m1, _⟩ := Pass.runS_bwd hS s hγ h1 hA hok.1 hss.1
      exact ⟨e1, .cons_exit r1, m1, fun _ h => by cases h⟩

/-- **A run of the rewrite of a loop-free statement is a run of it**: `Pass.run_bwd` for one
    statement. -/
private theorem Pass.runS_bwd (hS : Sound F π γ ok) : ∀ (s : PStmt P) {d : D} {σ : SemanticStore P}
    {evs' : List (Event P)} {o : Outcome P}, γ d σ → BRunS F (π.stmt d s).1 σ evs' o →
    AssumeOk evs' →
    StmtCmdsOk ok s → Stmt.noLoops s = true →
    ∃ evs, BRunS F s σ evs o ∧ List.Rel₂ EvRel evs evs' ∧
      ∀ σ1, o = .normal σ1 → γ (π.stmt d s).2 σ1
  | .cmd (.cmd c), d, σ, evs', _, hγ, h, hA, hok, hss => by
    simp only [Pass.stmt] at h ⊢
    cases h with
    | cmd h =>
      obtain ⟨evs, h', hr⟩ := cmd_bwd (fun _ _ he => he σ hγ) (hS.cmd_rel d c hok) h
      exact ⟨evs, .cmd h', hr, fun _ he => by
        cases he; exact hS.cmd_post d c σ _ evs hok hγ h' (assumeOk_of_rel₂_rev hr hA)⟩
  | .cmd (.call ..), _, _, _, _, _, h, _, hok, hss => by
    simp only [Pass.stmt] at h
    cases h with
    | cmd h => exact h.elim
  | .block l ss md, d, σ, _, _, hγ, h, hA, hok, hss => by
    rw [Stmt.noLoops_block] at hss
    simp only [Pass.stmt] at h ⊢
    cases h with
    | block h =>
      obtain ⟨e, r, m, _⟩ := Pass.run_bwd hS ss hγ h hA hok hss
      exact ⟨e, .block r, m, fun σ1 he => hS.forget_post d _ σ e σ1 hγ (he ▸ .block r)⟩
  | .ite c ts es md, d, σ, _, _, hγ, h, hA, hok, hss => by
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hss
    simp only [Pass.stmt] at h ⊢
    cases h with
    | ite_true hc h =>
      obtain ⟨e, r, m, _⟩ := Pass.run_bwd hS ts hγ h hA hok.1 hss.1
      exact ⟨e, .ite_true hc r, m, fun σ1 he =>
        hS.forget_post d _ σ e σ1 hγ (he ▸ .ite_true hc r)⟩
    | ite_false hc h =>
      obtain ⟨e, r, m, _⟩ := Pass.run_bwd hS es hγ h hA hok.2 hss.2
      exact ⟨e, .ite_false hc r, m, fun σ1 he =>
        hS.forget_post d _ σ e σ1 hγ (he ▸ .ite_false hc r)⟩
    | ite_nondet_true h =>
      obtain ⟨e, r, m, _⟩ := Pass.run_bwd hS ts hγ h hA hok.1 hss.1
      exact ⟨e, .ite_nondet_true r, m, fun σ1 he =>
        hS.forget_post d _ σ e σ1 hγ (he ▸ .ite_nondet_true r)⟩
    | ite_nondet_false h =>
      obtain ⟨e, r, m, _⟩ := Pass.run_bwd hS es hγ h hA hok.2 hss.2
      exact ⟨e, .ite_nondet_false r, m, fun σ1 he =>
        hS.forget_post d _ σ e σ1 hγ (he ▸ .ite_nondet_false r)⟩
  | .loop .., _, _, _, _, _, _, _, _, hss => by simp [Stmt.noLoops_loop] at hss
  | .exit .., _, _, _, _, _, h, _, hok, hss => by
    simp only [Pass.stmt] at h ⊢
    cases h
    exact ⟨[], .exit, .nil, fun _ h => by cases h⟩

end


mutual

/-- **A reach of a loop-free list is a reach of its rewrite**, with corresponding events. -/
theorem Pass.reach_fwd (hS : Sound F π γ ok) : ∀ (ss : PStmts P) {d : D} {σ : SemanticStore P}
    {evs : List (Event P)}, γ d σ → BReach F ss σ evs → AssumeOk evs →
    CmdsOk ok ss → Block.noLoops ss = true →
    ∃ evs', BReach F (π.stmts d ss).1 σ evs' ∧ List.Rel₂ EvRel evs evs'
  | [], _, _, _, _, h, _, hok, hss => by cases h
  | s :: rest, _, _, _, hγ, h, hA, hok, hss => by
    rw [Block.noLoops_cons, Bool.and_eq_true] at hss
    simp only [Pass.stmts]
    cases h with
    | here h =>
      obtain ⟨e, r, m⟩ := Pass.reachS_fwd hS s hγ h hA hok.1 hss.1
      exact ⟨e, .here r, m⟩
    | later h1 h2 =>
      obtain ⟨hA1, hA2⟩ := assumeOk_append hA
      obtain ⟨e1, r1, m1, p1⟩ := Pass.runS_fwd hS s hγ h1 hA1 hok.1 hss.1
      obtain ⟨e2, r2, m2⟩ := Pass.reach_fwd hS rest (p1 _ rfl) h2 hA2 hok.2 hss.2
      exact ⟨e1 ++ e2, .later r1 r2, rel₂_append m1 m2⟩

/-- **A reach of a loop-free statement is a reach of its rewrite**: `Pass.reach_fwd` for one
    statement. -/
private theorem Pass.reachS_fwd (hS : Sound F π γ ok) :
    ∀ (s : PStmt P) {d : D} {σ : SemanticStore P}
    {evs : List (Event P)}, γ d σ → BReachS F s σ evs → AssumeOk evs →
    StmtCmdsOk ok s → Stmt.noLoops s = true →
    ∃ evs', BReachS F (π.stmt d s).1 σ evs' ∧ List.Rel₂ EvRel evs evs'
  | .cmd (.cmd c), d, σ, _, hγ, h, _, hok, hss => by
    simp only [Pass.stmt]
    cases h with
    | cmd h hne =>
      obtain ⟨evs', h', hr⟩ := cmd_fwd (fun _ _ he => he σ hγ) (hS.cmd_rel d c hok) h
      exact ⟨evs', .cmd h' (hr.ne_nil hne), hr⟩
  | .cmd (.call ..), _, _, _, _, h, _, hok, hss => by
    cases h with
    | cmd h => exact h.elim
  | .block _ ss _, _, _, _, hγ, h, hA, hok, hss => by
    rw [Stmt.noLoops_block] at hss
    simp only [Pass.stmt]
    cases h with
    | block h =>
      obtain ⟨e, r, m⟩ := Pass.reach_fwd hS ss hγ h hA hok hss
      exact ⟨e, .block r, m⟩
  | .ite _ ts es _, _, _, _, hγ, h, hA, hok, hss => by
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hss
    simp only [Pass.stmt]
    cases h with
    | ite_true hc h =>
      obtain ⟨e, r, m⟩ := Pass.reach_fwd hS ts hγ h hA hok.1 hss.1
      exact ⟨e, .ite_true hc r, m⟩
    | ite_false hc h =>
      obtain ⟨e, r, m⟩ := Pass.reach_fwd hS es hγ h hA hok.2 hss.2
      exact ⟨e, .ite_false hc r, m⟩
    | ite_nondet_true h =>
      obtain ⟨e, r, m⟩ := Pass.reach_fwd hS ts hγ h hA hok.1 hss.1
      exact ⟨e, .ite_nondet_true r, m⟩
    | ite_nondet_false h =>
      obtain ⟨e, r, m⟩ := Pass.reach_fwd hS es hγ h hA hok.2 hss.2
      exact ⟨e, .ite_nondet_false r, m⟩
  | .loop .., _, _, _, _, _, _, _, hss => by simp [Stmt.noLoops_loop] at hss
  | .exit .., _, _, _, _, h, _, hok, hss => by cases h

end

mutual

/-- **A reach of the rewrite of a loop-free list is a reach of the list**, with corresponding
    events. -/
theorem Pass.reach_bwd (hS : Sound F π γ ok) : ∀ (ss : PStmts P) {d : D} {σ : SemanticStore P}
    {evs' : List (Event P)}, γ d σ → BReach F (π.stmts d ss).1 σ evs' → AssumeOk evs' →
    CmdsOk ok ss → Block.noLoops ss = true →
    ∃ evs, BReach F ss σ evs ∧ List.Rel₂ EvRel evs evs'
  | [], _, _, _, _, h, _, hok, hss => by
    simp only [Pass.stmts] at h
    cases h
  | s :: rest, _, _, _, hγ, h, hA, hok, hss => by
    rw [Block.noLoops_cons, Bool.and_eq_true] at hss
    simp only [Pass.stmts] at h
    cases h with
    | here h =>
      obtain ⟨e, r, m⟩ := Pass.reachS_bwd hS s hγ h hA hok.1 hss.1
      exact ⟨e, .here r, m⟩
    | later h1 h2 =>
      obtain ⟨hA1, hA2⟩ := assumeOk_append hA
      obtain ⟨e1, r1, m1, p1⟩ := Pass.runS_bwd hS s hγ h1 hA1 hok.1 hss.1
      obtain ⟨e2, r2, m2⟩ := Pass.reach_bwd hS rest (p1 _ rfl) h2 hA2 hok.2 hss.2
      exact ⟨e1 ++ e2, .later r1 r2, rel₂_append m1 m2⟩

/-- **A reach of the rewrite of a loop-free statement is a reach of it**: `Pass.reach_bwd` for
    one statement. -/
private theorem Pass.reachS_bwd (hS : Sound F π γ ok) :
    ∀ (s : PStmt P) {d : D} {σ : SemanticStore P}
    {evs' : List (Event P)}, γ d σ → BReachS F (π.stmt d s).1 σ evs' → AssumeOk evs' →
    StmtCmdsOk ok s → Stmt.noLoops s = true →
    ∃ evs, BReachS F s σ evs ∧ List.Rel₂ EvRel evs evs'
  | .cmd (.cmd c), d, σ, _, hγ, h, _, hok, hss => by
    simp only [Pass.stmt] at h
    cases h with
    | cmd h hne =>
      obtain ⟨evs, h', hr⟩ := cmd_bwd (fun _ _ he => he σ hγ) (hS.cmd_rel d c hok) h
      exact ⟨evs, .cmd h' fun h0 => by subst h0; cases hr; exact hne rfl, hr⟩
  | .cmd (.call ..), _, _, _, _, h, _, hok, hss => by
    simp only [Pass.stmt] at h
    cases h with
    | cmd h => exact h.elim
  | .block _ ss _, _, _, _, hγ, h, hA, hok, hss => by
    rw [Stmt.noLoops_block] at hss
    simp only [Pass.stmt] at h
    cases h with
    | block h =>
      obtain ⟨e, r, m⟩ := Pass.reach_bwd hS ss hγ h hA hok hss
      exact ⟨e, .block r, m⟩
  | .ite _ ts es _, _, _, _, hγ, h, hA, hok, hss => by
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hss
    simp only [Pass.stmt] at h
    cases h with
    | ite_true hc h =>
      obtain ⟨e, r, m⟩ := Pass.reach_bwd hS ts hγ h hA hok.1 hss.1
      exact ⟨e, .ite_true hc r, m⟩
    | ite_false hc h =>
      obtain ⟨e, r, m⟩ := Pass.reach_bwd hS es hγ h hA hok.2 hss.2
      exact ⟨e, .ite_false hc r, m⟩
    | ite_nondet_true h =>
      obtain ⟨e, r, m⟩ := Pass.reach_bwd hS ts hγ h hA hok.1 hss.1
      exact ⟨e, .ite_nondet_true r, m⟩
    | ite_nondet_false h =>
      obtain ⟨e, r, m⟩ := Pass.reach_bwd hS es hγ h hA hok.2 hss.2
      exact ⟨e, .ite_nondet_false r, m⟩
  | .loop .., _, _, _, _, _, _, _, hss => by simp [Stmt.noLoops_loop] at hss
  | .exit .., _, _, _, _, h, _, hok, hss => by
    simp only [Pass.stmt] at h
    cases h

end

/-! ## Failures -/
omit [HasFvar P] in
/-- A failing event is no assumption, so it adds none to a trace. -/
private theorem assumeOk_snoc {evs : List (Event P)} {ev : Event P} {t : AssertId P}
    {e : P.Expr} (hA : AssumeOk evs) (he : FailsAt t e ev) : AssumeOk (evs ++ [ev]) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hA c hc
  · cases ev <;> simp_all [FailsAt]

omit [HasFvar P] in
/-- The event corresponding to a failing event fails the same target, with its own
    condition. -/
private theorem failsAt_rel {ev ev' : Event P} {t : AssertId P} {e : P.Expr}
    (he : FailsAt t e ev) (hr : EvRel ev ev') : FailsAt t ev'.condition.expr ev' := by
  cases ev <;> cases ev' <;> simp only [EvRel, ArgRel, FailsAt, Event.condition] at he hr ⊢
  all_goals first
    | exact he.elim
    | exact hr.elim
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := hr
       obtain ⟨hl, hm, -, hv⟩ := he
       have hv' := h5 _ hv
       rw [h1, h2] at hv'
       exact ⟨h3 ▸ hl, h4 ▸ hm, trivial, hv'⟩)

omit [HasFvar P] in
/-- A trace that corresponds to a trace ending in a failure of `t` ends in a failure of
    `t`. -/
private theorem fails_rel {evs : List (Event P)} {ev : Event P} {t : AssertId P} {e : P.Expr}
    {c : List (Event P)} (hr : List.Rel₂ EvRel (evs ++ [ev]) c) (hA : AssumeOk evs)
    (he : FailsAt t e ev) :
    ∃ evs' ev', c = evs' ++ [ev'] ∧ AssumeOk evs' ∧ FailsAt t ev'.condition.expr ev' := by
  obtain ⟨evs', l, rfl, hr1, hr2⟩ := List.Rel₂.append_inv hr
  cases hr2 with
  | cons he' hn =>
    cases hn
    exact ⟨evs', _, rfl, assumeOk_of_rel₂ hr1 hA, failsAt_rel he he'⟩

/-- **Rewriting keeps failures.** If `ss` has no loops, the facts `d` hold at `σ`, every
    command of `ss` satisfies `ok`, and `ss` fails `t` from `σ`, its rewrite fails `t` from
    `σ`, with the rewritten condition. -/
theorem Pass.fails_of_fails (hS : Sound F π γ ok) {ss : PStmts P} {d : D} {σ : SemanticStore P}
    (hγ : γ d σ) (hok : CmdsOk ok ss) (hss : Block.noLoops ss = true) {t : AssertId P}
    {e : P.Expr} (h : Fails F ss σ t e) :
    ∃ e', Fails F (π.stmts d ss).1 σ t e' := by
  obtain ⟨evs, ev, hb, hA, he⟩ := h
  obtain ⟨c, hb', hr⟩ := Pass.reach_fwd hS ss hγ hb (assumeOk_snoc hA he) hok hss
  obtain ⟨evs', ev', rfl, hA', he'⟩ := fails_rel hr hA he
  exact ⟨_, evs', ev', hb', hA', he'⟩

omit [HasFvar P] in
/-- An event whose corresponding event fails `t` fails `t` too, with its own condition,
    when its condition has a value. -/
private theorem failsAt_rel_rev {ev ev' : Event P} {t : AssertId P} {e' : P.Expr}
    (he : FailsAt t e' ev') (hr : EvRel ev ev')
    (hdef : ∃ v, P.eval ev.condition.factory ev.condition.store ev.condition.expr = some v) :
    FailsAt t ev.condition.expr ev := by
  cases ev <;> cases ev' <;> simp only [EvRel, ArgRel, FailsAt, Event.condition] at he hr hdef ⊢
  all_goals first
    | exact he.elim
    | exact hr.elim
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := hr
       obtain ⟨hl, hm, -, hv⟩ := he
       obtain ⟨w, hw⟩ := hdef
       have hw' := h5 w hw
       rw [← h1, ← h2] at hv
       rw [hv] at hw'
       cases hw'
       exact ⟨h3.symm ▸ hl, h4.symm ▸ hm, trivial, h1 ▸ hw⟩)

/-- **Rewriting adds no failures where the goals have values.** If `ss` has no loops, the
    facts `d` hold at `σ`, every command of `ss` satisfies `ok`, the goals of `ss` have values
    (`GoalsDefined`), and the rewrite of `ss` fails `t` from `σ`, then `ss` fails `t` from
    `σ`, with the original condition. -/
theorem Pass.fails_of_fails_out (hS : Sound F π γ ok) {ss : PStmts P} {d : D}
    {σ : SemanticStore P} (hγ : γ d σ) (hok : CmdsOk ok ss) (hss : Block.noLoops ss = true)
    (hdef : GoalsDefined F ss σ)
    {t : AssertId P}
    {e' : P.Expr} (h : Fails F (π.stmts d ss).1 σ t e') : ∃ e, Fails F ss σ t e := by
  obtain ⟨evs', ev', hb, hA, he⟩ := h
  obtain ⟨c, hb', hr⟩ := Pass.reach_bwd hS ss hγ hb (assumeOk_snoc hA he) hok hss
  obtain ⟨evs, l, rfl, hr1, hr2⟩ := List.Rel₂.append_inv hr.flip
  replace hr1 := hr1.flip
  cases hr2.flip with
  | cons hev hn =>
    cases hn
    rename_i ev
    have hgoal : ∀ a, ev ≠ .assume a := by
      rintro a rfl
      cases ev' <;> simp only [EvRel, FailsAt] at hev he
    exact ⟨_, evs, ev, hb', assumeOk_of_rel₂_rev hr1 hA,
      failsAt_rel_rev he hev (hdef evs ev hb' hgoal)⟩

/-! ## Traces up to a failed assumption -/

omit [HasFvar P] in
/-- Empty traces correspond. -/
theorem upTo_nil {R : Event P → Event P → Prop} : UpToFailedAssume R [] [] :=
  fun n _ => by simpa using List.Rel₂.nil

omit [HasFvar P] in
/-- Traces related event for event correspond up to a failed assumption. -/
theorem upTo_of_rel₂ {R : Event P → Event P → Prop} {a b : List (Event P)}
    (h : List.Rel₂ R a b) : UpToFailedAssume R a b :=
  fun n _ => List.Rel₂.take h n

omit [HasFvar P] in
/-- Corresponding traces of the same length, followed by traces that correspond where the
    first ones' assumptions hold, correspond. -/
theorem upTo_append {R : Event P → Event P → Prop} {a a' b b' : List (Event P)}
    (hl : a.length = a'.length) (ha : UpToFailedAssume R a a')
    (hb : AssumeOk a → UpToFailedAssume R b b') : UpToFailedAssume R (a ++ b) (a' ++ b') := by
  intro n hA
  rw [List.take_append] at hA
  rw [List.take_append, List.take_append, ← hl]
  obtain ⟨h1, h2⟩ := assumeOk_append hA
  refine List.Rel₂.append (ha n h1) ?_
  by_cases hm : n - a.length = 0
  · rw [hm]; simpa using List.Rel₂.nil
  · rw [List.take_of_length_le (by omega)] at h1
    exact hb h1 _ h2

omit [HasFvar P] in
/-- **An event reached with the assumptions before it holding has a counterpart** in a trace
    corresponding to its trace up to a failed assumption: at the same place, related to it,
    after events related to those before it. -/
private theorem upTo_occurrence {R : Event P → Event P → Prop} {t t' : List (Event P)}
    (hu : UpToFailedAssume R t t') {pre post : List (Event P)} {ev : Event P}
    (ht : t = pre ++ ev :: post) (hA : AssumeOk (pre ++ [ev])) :
    ∃ pre' ev', t' = pre' ++ ev' :: t'.drop (pre.length + 1) ∧ List.Rel₂ R pre pre' ∧
      R ev ev' := by
  have htake : t.take (pre.length + 1) = pre ++ [ev] := by
    rw [ht, List.take_append, List.take_of_length_le (by omega)]
    simp
  have hr := hu (pre.length + 1) (htake ▸ hA)
  rw [htake] at hr
  obtain ⟨pre', l', hsplit, hrp, hrl⟩ := List.Rel₂.append_inv hr
  cases hrl with
  | cons he hn =>
    cases hn
    rename_i ev'
    refine ⟨pre', ev', ?_, hrp, he⟩
    calc t' = t'.take (pre.length + 1) ++ t'.drop (pre.length + 1) :=
          (List.take_append_drop _ _).symm
      _ = _ := by rw [hsplit]; simp

omit [HasFvar P] in
/-- An assertion adds no assumption to a trace. -/
private theorem assumeOk_snoc_assert {pre : List (Event P)} {a : EventArg P}
    (hA : AssumeOk pre) : AssumeOk (pre ++ [.assert a]) := fun c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · exact hA c hc
  · simp at hc

omit [HasFvar P] in
/-- A check-only assertion adds no assumption to a trace. -/
private theorem assumeOk_snoc_check {pre : List (Event P)} {a : EventArg P}
    (hA : AssumeOk pre) : AssumeOk (pre ++ [.check a]) := fun c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · exact hA c hc
  · simp at hc

omit [HasFvar P] in
/-- **An assertion of the source reached with its assumptions holding has a counterpart** in
    a trace corresponding to it by `EvRel` up to a failed assumption: an assertion at the same
    place with the same label, metadata, factory and store, reached with its assumptions
    holding, whose goal has the value of the source's wherever the source's has one. -/
theorem upToFailedAssume_assert {t t' : List (Event P)} (hu : UpToFailedAssume EvRel t t')
    {pre post : List (Event P)} {a : EventArg P}
    (ht : t = pre ++ .assert a :: post ∨ t = pre ++ .check a :: post)
    (hA : AssumeOk pre) :
    ∃ pre' a', (t' = pre' ++ .assert a' :: t'.drop (pre.length + 1) ∨
        t' = pre' ++ .check a' :: t'.drop (pre.length + 1)) ∧ AssumeOk pre' ∧
      ArgRel a a' := by
  rcases ht with ht | ht
  · obtain ⟨pre', ev', ht', hrp, he⟩ := upTo_occurrence hu ht (assumeOk_snoc_assert hA)
    cases ev' with
    | assume _ | check _ | cover _ => simp only [EvRel] at he
    | assert a' => exact ⟨pre', a', .inl ht', assumeOk_of_rel₂ hrp hA, he⟩
  · obtain ⟨pre', ev', ht', hrp, he⟩ := upTo_occurrence hu ht (assumeOk_snoc_check hA)
    cases ev' with
    | assume _ | assert _ | cover _ => simp only [EvRel] at he
    | check a' => exact ⟨pre', a', .inr ht', assumeOk_of_rel₂ hrp hA, he⟩

omit [HasFvar P] in
/-- **Validity of an assertion carries back along traces corresponding by `EvRel` up to a
    failed assumption**, where the source's occurrences of it have values: if every occurrence
    of `aid` in `t'` holds after assumptions that hold, so does every occurrence in `t`. The
    corresponding occurrence keeps the source goal's value, which is then `true`. -/
theorem upToFailedAssume_assertionValid {t t' : List (Event P)}
    (hu : UpToFailedAssume EvRel t t') {aid : AssertId P} (hdef : AssertHasValues aid t)
    (hv : Trace.AssertionValid P evalInterp aid t') :
    Trace.AssertionValid P evalInterp aid t := by
  rw [Trace.AssertionValid_iff_occurrences] at hv ⊢
  intro pre a post ht hl hm w hA
  obtain ⟨pre', a', ht', hA', hf, hs, hla, hmd, hval⟩ := upToFailedAssume_assert hu ht hA
  obtain ⟨v, hv0⟩ := hdef pre a post ht hl hm hA
  have hok := hv pre' a' _ ht' (hla ▸ hl) (hmd ▸ hm) w hA'
  have hv1 := hval v hv0
  change P.eval _ _ _ = some (HasBool.ttVal a'.factory) at hok
  change P.eval _ _ _ = some (HasBool.ttVal a.factory)
  rw [hf, hs, hok] at hv1
  rw [hv0, ← hv1, hf]

omit [HasFvar P] in
/-- **`UpToFailedAssumeValued EvRel` carries the validity of every assertion back**: every
    assertion of `t` holds after assumptions that hold when every assertion of `t'` does. -/
theorem upToFailedAssumeValued_assertionsValid {t t' : List (Event P)}
    (h : UpToFailedAssumeValued EvRel t t') (hv : Trace.AssertionsValid P evalInterp t') :
    Trace.AssertionsValid P evalInterp t := by
  rw [Trace.AssertionsValid_iff_occurrences] at hv ⊢
  intro pre a post ht w hA
  have hv' : Trace.AssertionValid P evalInterp ⟨a.label, a.metadata⟩ t' := by
    rw [Trace.AssertionValid_iff_occurrences]
    exact fun pre c post ht _ _ w hw => hv pre c post ht w hw
  have hvalid := upToFailedAssume_assertionValid h.1 (h.2 ⟨a.label, a.metadata⟩) hv'
  rw [Trace.AssertionValid_iff_occurrences] at hvalid
  exact hvalid pre a post ht rfl rfl w hA

/-! ## Satisfiability and failures along corresponding traces -/

omit [HasBool P] [HasFvar P] in
/-- Assumption satisfaction ignores an event that is no assumption. -/
private theorem assumptionsHold_mid {I : ConditionInterp P} {w : I.World}
    {acc pre : List (Event P)} {e : Event P} (he : ∀ c, e ≠ .assume c) :
    Trace.AssumptionsHold P I w (acc ++ e :: pre) ↔ Trace.AssumptionsHold P I w (acc ++ pre) := by
  cases e with
  | assume c => exact absurd rfl (he c)
  | assert c | check c | cover c =>
    simp only [Trace.AssumptionsHold_append, Trace.assumptionsHold_cons_assert,
      Trace.assumptionsHold_cons_check, Trace.assumptionsHold_cons_cover]

omit [HasBool P] [HasFvar P] in
/-- An occurrence of an assertion (`assert` or `check`) with condition `c` in a trace headed
    by `e` is either `e` itself, or an occurrence in the tail. -/
private theorem occurrence_cons {e : Event P} {rest pre post : List (Event P)} {c : EventArg P}
    (h : e :: rest = pre ++ .assert c :: post ∨ e :: rest = pre ++ .check c :: post) :
    (pre = [] ∧ (e = .assert c ∨ e = .check c)) ∨
      ∃ pre', pre = e :: pre' ∧
        (rest = pre' ++ .assert c :: post ∨ rest = pre' ++ .check c :: post) := by
  cases pre with
  | nil =>
    left
    refine ⟨rfl, ?_⟩
    rcases h with h | h <;> simp only [List.nil_append, List.cons.injEq] at h <;> simp [h.1]
  | cons p pre =>
    right
    refine ⟨pre, ?_, ?_⟩ <;> rcases h with h | h <;>
      simp only [List.cons_append, List.cons.injEq] at h <;> simp [h]

omit [HasBool P] [HasFvar P] in
/-- An assertion is satisfiable in a trace, after the assumptions `acc`, exactly when one of
    its occurrences (an `assert` or a `check` event) holds in a world where `acc` and the
    assumptions before it hold. -/
private theorem assertionSatisfiableFrom_iff (I : ConditionInterp P) (aid : AssertId P) :
    ∀ (acc t : List (Event P)), Trace.AssertionSatisfiableFrom P I aid acc t ↔
      ∃ pre c post, (t = pre ++ .assert c :: post ∨ t = pre ++ .check c :: post) ∧
        c.label = aid.label ∧ c.metadata = aid.md ∧
        ∃ w, Trace.AssumptionsHold P I w (acc ++ pre) ∧ I.holds w c
  | _, [] => by simp [Trace.AssertionSatisfiableFrom]
  | acc, .assume c :: rest => by
    simp only [Trace.AssertionSatisfiableFrom]
    rw [assertionSatisfiableFrom_iff I aid _ rest]
    constructor
    · rintro ⟨pre, c', post, ht, hl, hm, w, hw, hc⟩
      exact ⟨.assume c :: pre, c', post, by rcases ht with rfl | rfl <;> simp, hl, hm, w,
        by simpa using hw, hc⟩
    · rintro ⟨pre, c', post, ht, hl, hm, w, hw, hc⟩
      rcases occurrence_cons ht with ⟨rfl, he | he⟩ | ⟨pre', rfl, ht'⟩
      · cases he
      · cases he
      · exact ⟨pre', c', post, ht', hl, hm, w, by simpa using hw, hc⟩
  | acc, .assert c :: rest => by
    simp only [Trace.AssertionSatisfiableFrom]
    rw [assertionSatisfiableFrom_iff I aid acc rest]
    constructor
    · rintro (⟨hl, hm, w, hw, hc⟩ | ⟨pre, c', post, ht, hl, hm, w, hw, hc⟩)
      · exact ⟨[], c, rest, .inl rfl, hl, hm, w, by simpa using hw, hc⟩
      · exact ⟨.assert c :: pre, c', post, by rcases ht with rfl | rfl <;> simp, hl, hm, w,
          (assumptionsHold_mid (by simp)).2 hw, hc⟩
    · rintro ⟨pre, c', post, ht, hl, hm, w, hw, hc⟩
      rcases occurrence_cons ht with ⟨rfl, he | he⟩ | ⟨pre', rfl, ht'⟩
      · cases he
        exact .inl ⟨hl, hm, w, by simpa using hw, hc⟩
      · cases he
      · exact .inr ⟨pre', c', post, ht', hl, hm, w, (assumptionsHold_mid (by simp)).1 hw, hc⟩
  | acc, .check c :: rest => by
    simp only [Trace.AssertionSatisfiableFrom]
    rw [assertionSatisfiableFrom_iff I aid acc rest]
    constructor
    · rintro (⟨hl, hm, w, hw, hc⟩ | ⟨pre, c', post, ht, hl, hm, w, hw, hc⟩)
      · exact ⟨[], c, rest, .inr rfl, hl, hm, w, by simpa using hw, hc⟩
      · exact ⟨.check c :: pre, c', post, by rcases ht with rfl | rfl <;> simp, hl, hm, w,
          (assumptionsHold_mid (by simp)).2 hw, hc⟩
    · rintro ⟨pre, c', post, ht, hl, hm, w, hw, hc⟩
      rcases occurrence_cons ht with ⟨rfl, he | he⟩ | ⟨pre', rfl, ht'⟩
      · cases he
      · cases he
        exact .inl ⟨hl, hm, w, by simpa using hw, hc⟩
      · exact .inr ⟨pre', c', post, ht', hl, hm, w, (assumptionsHold_mid (by simp)).1 hw, hc⟩
  | acc, .cover c :: rest => by
    simp only [Trace.AssertionSatisfiableFrom]
    rw [assertionSatisfiableFrom_iff I aid acc rest]
    constructor
    · rintro ⟨pre, c', post, ht, hl, hm, w, hw, hc⟩
      exact ⟨.cover c :: pre, c', post, by rcases ht with rfl | rfl <;> simp, hl, hm, w,
        (assumptionsHold_mid (by simp)).2 hw, hc⟩
    · rintro ⟨pre, c', post, ht, hl, hm, w, hw, hc⟩
      rcases occurrence_cons ht with ⟨rfl, he | he⟩ | ⟨pre', rfl, ht'⟩
      · cases he
      · cases he
      · exact ⟨pre', c', post, ht', hl, hm, w, (assumptionsHold_mid (by simp)).1 hw, hc⟩

omit [HasFvar P] in
/-- **An assertion of the rewrite reached with its assumptions holding has a counterpart in
    the source**, along traces corresponding by `EvRel` from the source to the rewrite: an
    assertion at the same place with the same label, metadata, factory and store,
    reached with its assumptions holding, whose goal's value the rewrite's has. -/
theorem upToFailedAssume_assert_rev {t t' : List (Event P)}
    (hu : UpToFailedAssume (fun e' e => EvRel e e') t' t)
    {pre' post' : List (Event P)} {a' : EventArg P}
    (ht : t' = pre' ++ .assert a' :: post' ∨ t' = pre' ++ .check a' :: post')
    (hA : AssumeOk pre') :
    ∃ pre a, (t = pre ++ .assert a :: t.drop (pre'.length + 1) ∨
        t = pre ++ .check a :: t.drop (pre'.length + 1)) ∧ AssumeOk pre ∧
      ArgRel a a' := by
  rcases ht with ht | ht
  · obtain ⟨pre, ev, ht', hrp, he⟩ := upTo_occurrence hu ht (assumeOk_snoc_assert hA)
    cases ev with
    | assume _ | check _ | cover _ => simp only [EvRel] at he
    | assert a => exact ⟨pre, a, .inl ht', assumeOk_of_rel₂_rev (List.Rel₂.flip hrp) hA, he⟩
  · obtain ⟨pre, ev, ht', hrp, he⟩ := upTo_occurrence hu ht (assumeOk_snoc_check hA)
    cases ev with
    | assume _ | assert _ | cover _ => simp only [EvRel] at he
    | check a => exact ⟨pre, a, .inr ht', assumeOk_of_rel₂_rev (List.Rel₂.flip hrp) hA, he⟩

omit [HasFvar P] in
/-- **Satisfiability of an assertion carries back along traces corresponding by `EvRel` from
    the source to the rewrite**, where the source's occurrences of it have values: an
    occurrence of `aid` in the rewrite's trace `t'` that holds after assumptions that hold has
    one in the source's trace `t` that does. -/
theorem upToFailedAssume_assertionSatisfiable {t t' : List (Event P)}
    (hu : UpToFailedAssume (fun e' e => EvRel e e') t' t) {aid : AssertId P}
    (hdef : AssertHasValues aid t)
    (hs : Trace.AssertionSatisfiable P evalInterp aid t') :
    Trace.AssertionSatisfiable P evalInterp aid t := by
  unfold Trace.AssertionSatisfiable at hs ⊢
  rw [assertionSatisfiableFrom_iff] at hs ⊢
  obtain ⟨pre', a', post', ht', hl, hm, ⟨⟩, hw, hc⟩ := hs
  have hA : AssumeOk pre' := by simpa using hw
  obtain ⟨pre, a, ht, hA', hf, hs, hla, hmd, hval⟩ := upToFailedAssume_assert_rev hu ht' hA
  obtain ⟨v, hv⟩ := hdef pre a _ ht (hla ▸ hl) (hmd ▸ hm) hA'
  have hv' := hval v hv
  change P.eval _ _ _ = some (HasBool.ttVal a'.factory) at hc
  rw [← hf, ← hs] at hc
  rw [hc] at hv'
  refine ⟨pre, a, _, ht, hla ▸ hl, hmd ▸ hm, (), by simpa using hA', ?_⟩
  change P.eval _ _ _ = some (HasBool.ttVal a.factory)
  rw [hv, hv']

omit [HasFvar P] in
/-- **A failure carries over along traces corresponding by `EvRel`**: an occurrence of `aid`
    in `t` that fails after assumptions that hold has one in `t'` that does. -/
theorem upToFailedAssume_assertFails {t t' : List (Event P)} (hu : UpToFailedAssume EvRel t t')
    {aid : AssertId P} (h : AssertFails aid t) : AssertFails aid t' := by
  obtain ⟨pre, a, post, ht, hl, hm, hA, hv⟩ := h
  obtain ⟨pre', a', ht', hA', hf, hs, hla, hmd, hval⟩ := upToFailedAssume_assert hu ht hA
  have hv' := hval _ hv
  rw [hf, hs] at hv'
  exact ⟨pre', a', _, ht', hla ▸ hl, hmd ▸ hm, hA', hf ▸ hv'⟩

omit [HasFvar P] in
/-- **A failure carries back along traces corresponding by `EvRel` from the source to the
    rewrite**, where the source's occurrences of the assertion have values. -/
theorem upToFailedAssume_assertFails_rev {t t' : List (Event P)}
    (hu : UpToFailedAssume (fun e' e => EvRel e e') t' t) {aid : AssertId P}
    (hdef : AssertHasValues aid t) (h : AssertFails aid t') : AssertFails aid t := by
  obtain ⟨pre', a', post', ht', hl, hm, hA, hv⟩ := h
  obtain ⟨pre, a, ht, hA', hf, hs, hla, hmd, hval⟩ := upToFailedAssume_assert_rev hu ht' hA
  obtain ⟨w, hw⟩ := hdef pre a _ ht (hla ▸ hl) (hmd ▸ hm) hA'
  have hw' := hval w hw
  rw [← hf, ← hs] at hv
  rw [hv] at hw'
  refine ⟨pre, a, _, ht, hla ▸ hl, hmd ▸ hm, hA', ?_⟩
  rw [hw, hw']

end -- public section

end GoalRewrite
end BigStep
end Imperative
