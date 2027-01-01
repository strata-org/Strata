/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.BigStep.DesugarAsserts
public import Strata.DL.Imperative.BigStep.Adequacy

/-! # Desugaring an assertion into a check and an assumption

An `assert l e md` emits the check of its condition and then its assumption, in one step
(`EvalCmdE.eval_assert`). `Block.desugarAsserts` rewrites each `assert l e md` of a statement
list, at every depth, into `check l e md` followed by `assume l e md`, which emit the same two
events in two steps.

* A list and its desugaring have the same big-step runs, with the same events and outcomes
  (`brun_desugarAsserts_iff`), and the same small-step runs to a terminal or an exiting
  configuration (`star_desugarAsserts_iff`).
* Every reach of the list is a reach of its desugaring (`breach_desugarAsserts`). A reach of the
  desugaring is a reach of the list, or stops at the check of a desugared `assert`, and the list
  reaches that check followed by its assumption (`breach_of_desugarAsserts`).
* Every small-step run of the desugaring matches a run of the list with the same events, a run
  stopped between the check and the assumption of a desugared `assert` matching the list's run
  through that `assert`'s step (`star_of_desugarAsserts`); every small-step run of the list is
  one of the desugaring (`star_desugarAsserts`).
* The desugaring has no `assert` (`Block.noAsserts_desugarAsserts`).
* So a failure of the list is a failure of the desugaring (`fails_desugarAsserts`), and a
  failure of the desugaring is one of the list, or is observed at the check of an `assert` of
  the list that fails, the list's reach ending with that check and its assumption
  (`FailsAtAssert`, `fails_of_desugarAsserts`; `failsE_of_desugarAsserts` under the reference
  event semantics).

Key definition: `FailsAtAssert`. -/

namespace Imperative

public section

variable {P : PureExpr}

namespace BigStep

variable [HasBool P] [HasFvar P] {F : P.Factory}

/-! ## Lists of one statement and concatenations -/

/-- A run of the list of a statement is a run of the statement. -/
private theorem brun_single_inv {s : PStmt P} {σ : SemanticStore P} {evs : List (Event P)}
    {o : Outcome P} (h : BRun F [s] σ evs o) : BRunS F s σ evs o := by
  cases h with
  | cons_normal h1 h2 => cases h2; simpa using h1
  | cons_exit h1 => exact h1

/-- A reach of the list of a statement is a reach of the statement. -/
private theorem breach_single_inv {s : PStmt P} {σ : SemanticStore P} {evs : List (Event P)}
    (h : BReach F [s] σ evs) : BReachS F s σ evs := by
  cases h with
  | here h => exact h
  | later _ h2 => cases h2

/-- A run of `a ++ b` is a run of `a` ending normally followed by a run of `b`, or a run of `a`
    that exits. -/
private theorem brun_append_inv : ∀ {a b : PStmts P} {σ : SemanticStore P} {t : List (Event P)}
    {o : Outcome P}, BRun F (a ++ b) σ t o →
    (∃ σ1 t1 t2, BRun F a σ t1 (.normal σ1) ∧ BRun F b σ1 t2 o ∧ t = t1 ++ t2) ∨
      ∃ l σ1, o = .exit l σ1 ∧ BRun F a σ t o
  | [], _, _, _, _, h => .inl ⟨_, [], _, .nil, h, rfl⟩
  | _ :: _, _, _, _, _, .cons_normal h1 h2 =>
    match brun_append_inv h2 with
    | .inl ⟨σ1, t1, t2, ha, hb, ht⟩ =>
      .inl ⟨σ1, _ ++ t1, t2, .cons_normal h1 ha, hb, by simp [ht]⟩
    | .inr ⟨l, σ1, ho, ha⟩ => .inr ⟨l, σ1, ho, .cons_normal h1 ha⟩
  | _ :: _, _, _, _, _, .cons_exit h1 => .inr ⟨_, _, rfl, .cons_exit h1⟩

/-- A reach of `a ++ b` is a reach of `a`, or a run of `a` ending normally followed by a reach
    of `b`. -/
private theorem breach_append_inv' : ∀ {a b : PStmts P} {σ : SemanticStore P} {t : List (Event P)},
    BReach F (a ++ b) σ t → BReach F a σ t ∨
      ∃ σ1 t1 t2, BRun F a σ t1 (.normal σ1) ∧ BReach F b σ1 t2 ∧ t = t1 ++ t2
  | [], _, _, _, h => .inr ⟨_, [], _, .nil, h, rfl⟩
  | _ :: _, _, _, _, .here h => .inl (.here h)
  | _ :: _, _, _, _, .later h1 h2 =>
    match breach_append_inv' h2 with
    | .inl h => .inl (.later h1 h)
    | .inr ⟨σ1, t1, t2, ha, hb, ht⟩ => .inr ⟨σ1, _ ++ t1, t2, .cons_normal h1 ha, hb, by simp [ht]⟩

/-! ## Runs -/

/-- The run of an `assert` from `σ` is the run of its check and then its assumption. -/
private theorem brun_assert_desugar {l : String} {e : P.Expr} {md : MetaData P}
    {σ σ' : SemanticStore P} {evs : List (Event P)}
    (h : EvalE F σ (.cmd (.assert l e md)) σ' evs) :
    BRun F (Cmd.desugarAssert (.assert l e md)) σ evs (.normal σ') := by
  obtain ⟨rfl, rfl⟩ := EvalCmdE.assert_inv h
  exact .cons_normal (evs1 := [_]) (.cmd (c := .cmd (.check l e md)) .eval_check)
    (.cons_normal (evs1 := [_]) (.cmd (c := .cmd (.assume l e md)) .eval_assume) .nil)

/-- A run of a loop over a desugared body is a run of the loop over the body, when every run of
    the desugared body is a run of the body. -/
private theorem loop_of_desugarAsserts {g : ExprOrNondet P} {m : Option P.Expr}
    {inv : List (String × P.Expr)} {body : PStmts P} {md : MetaData P}
    (hb : ∀ {σ evs o}, BRun F (Block.desugarAsserts body) σ evs o → BRun F body σ evs o) :
    ∀ {s σ evs o}, BRunS F s σ evs o → s = .loop g m inv (Block.desugarAsserts body) md →
      BRunS F (.loop g m inv body md) σ evs o
  | _, _, _, _, .loop_exit hg, h => by cases h; exact .loop_exit hg
  | _, _, _, _, .loop_iter hg h1 h2, h => by
    have ih := loop_of_desugarAsserts hb h2 h
    cases h; exact .loop_iter hg (hb h1) ih
  | _, _, _, _, .loop_break hg h1, h => by cases h; exact .loop_break hg (hb h1)
  | _, _, _, _, .cmd _, h | _, _, _, _, .ite_true _ _, h | _, _, _, _, .ite_false _ _, h
  | _, _, _, _, .ite_nondet_true _, h | _, _, _, _, .ite_nondet_false _, h
  | _, _, _, _, .block _, h | _, _, _, _, .exit, h => by cases h

mutual
/-- A run of a list is a run of its desugaring, with the same events and outcome. -/
theorem brun_desugarAsserts : ∀ {ss : PStmts P} {σ : SemanticStore P} {evs : List (Event P)}
    {o : Outcome P}, BRun F ss σ evs o → BRun F (Block.desugarAsserts ss) σ evs o
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons_normal h1 h2 => brun_append (brunS_desugarAsserts h1) (brun_desugarAsserts h2)
  | _, _, _, _, .cons_exit h1 => brun_append_exit (brunS_desugarAsserts h1)

/-- A run of a statement is a run of its desugaring, with the same events and outcome. -/
private theorem brunS_desugarAsserts : ∀ {s : PStmt P} {σ : SemanticStore P} {evs : List (Event P)}
    {o : Outcome P}, BRunS F s σ evs o → BRun F (Stmt.desugarAsserts s) σ evs o
  | _, _, _, _, .cmd (c := .cmd c) h => by
    cases c with
    | assert l e md => exact brun_assert_desugar h
    | _ => exact brun_single (.cmd h)
  | _, _, _, _, .cmd (c := .call ..) h => h.elim
  | _, _, _, _, .ite_true hc h => brun_single (.ite_true hc (brun_desugarAsserts h))
  | _, _, _, _, .ite_false hc h => brun_single (.ite_false hc (brun_desugarAsserts h))
  | _, _, _, _, .ite_nondet_true h => brun_single (.ite_nondet_true (brun_desugarAsserts h))
  | _, _, _, _, .ite_nondet_false h => brun_single (.ite_nondet_false (brun_desugarAsserts h))
  | _, _, _, _, .block h => brun_single (.block (brun_desugarAsserts h))
  | _, _, _, _, .exit => brun_single .exit
  | _, _, _, _, .loop_exit hg => brun_single (.loop_exit hg)
  | _, _, _, _, .loop_iter hg h1 h2 => brun_single (.loop_iter hg (brun_desugarAsserts h1)
      (brun_single_inv (brunS_desugarAsserts h2)))
  | _, _, _, _, .loop_break hg h1 => brun_single (.loop_break hg (brun_desugarAsserts h1))
end

mutual
/-- A run of the desugaring of a list is a run of the list, with the same events and outcome. -/
theorem brun_of_desugarAsserts : ∀ (ss : PStmts P) {σ : SemanticStore P}
    {evs : List (Event P)} {o : Outcome P},
    BRun F (Block.desugarAsserts ss) σ evs o → BRun F ss σ evs o
  | [], _, _, _, h => h
  | s :: ss, _, _, _, h => by
    simp only [Block.desugarAsserts] at h
    rcases brun_append_inv h with ⟨σ1, t1, t2, h1, h2, rfl⟩ | ⟨l, σ1, rfl, h1⟩
    · exact .cons_normal (brunS_of_desugarAsserts s h1) (brun_of_desugarAsserts ss h2)
    · exact .cons_exit (brunS_of_desugarAsserts s h1)

/-- A run of the desugaring of a statement is a run of the statement, with the same events and
    outcome. -/
private theorem brunS_of_desugarAsserts : ∀ (s : PStmt P) {σ : SemanticStore P}
    {evs : List (Event P)} {o : Outcome P},
    BRun F (Stmt.desugarAsserts s) σ evs o → BRunS F s σ evs o
  | .cmd (.cmd (.event .assert l e md)), _, _, _, h => by
    simp only [Stmt.desugarAsserts, Cmd.desugarAssert] at h
    cases h with
    | cons_normal h1 h2 =>
      cases h1 with
      | cmd h1 =>
        obtain ⟨rfl, rfl⟩ := EvalCmdE.check_inv h1
        have h3 := brun_single_inv h2
        cases h3 with
        | cmd h4 =>
          obtain ⟨rfl, rfl⟩ := EvalCmdE.assume_inv h4
          exact .cmd (c := .cmd (.assert l e md)) .eval_assert
    | cons_exit h1 => cases h1
  | .cmd (.cmd (.event .check _ _ _)), _, _, _, h => brun_single_inv h
  | .cmd (.cmd (.event .assume _ _ _)), _, _, _, h => brun_single_inv h
  | .cmd (.cmd (.event .cover _ _ _)), _, _, _, h => brun_single_inv h
  | .cmd (.cmd (.init _ _ _ _)), _, _, _, h => brun_single_inv h
  | .cmd (.cmd (.set _ _ _)), _, _, _, h => brun_single_inv h
  | .cmd (.call ..), _, _, _, h => brun_single_inv h
  | .block _ ss _, _, _, _, h => by
    simp only [Stmt.desugarAsserts] at h
    cases brun_single_inv h with
    | block h' => exact .block (brun_of_desugarAsserts ss h')
  | .ite _ tss ess _, _, _, _, h => by
    simp only [Stmt.desugarAsserts] at h
    cases brun_single_inv h with
    | ite_true hc h' => exact .ite_true hc (brun_of_desugarAsserts tss h')
    | ite_false hc h' => exact .ite_false hc (brun_of_desugarAsserts ess h')
    | ite_nondet_true h' => exact .ite_nondet_true (brun_of_desugarAsserts tss h')
    | ite_nondet_false h' => exact .ite_nondet_false (brun_of_desugarAsserts ess h')
  | .loop _ _ _ body _, _, _, _, h => by
    simp only [Stmt.desugarAsserts] at h
    exact loop_of_desugarAsserts (fun h => brun_of_desugarAsserts body h) (brun_single_inv h) rfl
  | .exit _ _, _, _, _, h => brun_single_inv h
end

/-- **A list and its desugaring have the same big-step runs**, with the same events and
    outcomes. -/
theorem brun_desugarAsserts_iff {ss : PStmts P} {σ : SemanticStore P} {evs : List (Event P)}
    {o : Outcome P} : BRun F (Block.desugarAsserts ss) σ evs o ↔ BRun F ss σ evs o :=
  ⟨brun_of_desugarAsserts ss, brun_desugarAsserts⟩

/-! ## Reaches -/

mutual
/-- A reach of a list is a reach of its desugaring, with the same events. -/
theorem breach_desugarAsserts : ∀ {ss : PStmts P} {σ : SemanticStore P} {evs : List (Event P)},
    BReach F ss σ evs → BReach F (Block.desugarAsserts ss) σ evs
  | _, _, _, .here h => breach_append_left (breachS_desugarAsserts h)
  | _, _, _, .later h1 h2 =>
    breach_append_run (brunS_desugarAsserts h1) (breach_desugarAsserts h2)

/-- A reach of a statement is a reach of its desugaring, with the same events. -/
private theorem breachS_desugarAsserts : ∀ {s : PStmt P} {σ : SemanticStore P} {evs : List (Event P)},
    BReachS F s σ evs → BReach F (Stmt.desugarAsserts s) σ evs
  | _, _, _, .cmd (c := .cmd c) h hne => by
    cases c with
    | assert l e md =>
      obtain ⟨rfl, rfl⟩ := EvalCmdE.assert_inv h
      exact .later (evs1 := [_]) (.cmd (c := .cmd (.check l e md)) .eval_check)
        (.here (.cmd (c := .cmd (.assume l e md)) .eval_assume (by simp)))
    | _ => exact .here (.cmd h hne)
  | _, _, _, .cmd (c := .call ..) h _ => h.elim
  | _, _, _, .ite_true hc h => .here (.ite_true hc (breach_desugarAsserts h))
  | _, _, _, .ite_false hc h => .here (.ite_false hc (breach_desugarAsserts h))
  | _, _, _, .ite_nondet_true h => .here (.ite_nondet_true (breach_desugarAsserts h))
  | _, _, _, .ite_nondet_false h => .here (.ite_nondet_false (breach_desugarAsserts h))
  | _, _, _, .block h => .here (.block (breach_desugarAsserts h))
  | _, _, _, .loop_here hg h => .here (.loop_here hg (breach_desugarAsserts h))
  | _, _, _, .loop_later hg h1 h2 => .here (.loop_later hg (brun_desugarAsserts h1)
      (breach_single_inv (breachS_desugarAsserts h2)))
end

/-- The events `evs` of a reach of the desugaring of `s`, as a reach of `s` sees them: a reach of
    `s` emitting them, or `evs` end at the check of a desugared `assert` and a reach of `s`
    emits them followed by the assumption of the same condition. -/
abbrev ReachedOrAtCheck (R : List (Event P) → Prop) (evs : List (Event P)) : Prop :=
  R evs ∨ ∃ pre a, evs = pre ++ [.check a] ∧ R (pre ++ [.check a, .assume a])

/-- A reach of a loop over a desugared body is seen by the loop over the body
    (`ReachedOrAtCheck`), when the reaches and the runs of the desugared body are. -/
private theorem loopReach_of_desugarAsserts {g : ExprOrNondet P} {m : Option P.Expr}
    {inv : List (String × P.Expr)} {body : PStmts P} {md : MetaData P}
    (hr : ∀ {σ evs o}, BRun F (Block.desugarAsserts body) σ evs o → BRun F body σ evs o)
    (hb : ∀ {σ evs}, BReach F (Block.desugarAsserts body) σ evs →
      ReachedOrAtCheck (BReach F body σ) evs) :
    ∀ {s σ evs}, BReachS F s σ evs → s = .loop g m inv (Block.desugarAsserts body) md →
      ReachedOrAtCheck (BReachS F (.loop g m inv body md) σ) evs
  | _, _, _, .loop_here hg h, hs => by
    cases hs
    rcases hb h with h' | ⟨pre, a, rfl, h'⟩
    · exact .inl (.loop_here hg h')
    · exact .inr ⟨pre, a, rfl, .loop_here hg h'⟩
  | _, _, _, .loop_later (evs1 := evs1) hg h1 h2, hs => by
    have ih := loopReach_of_desugarAsserts hr hb h2 hs
    cases hs
    rcases ih with h' | ⟨pre, a, rfl, h'⟩
    · exact .inl (.loop_later hg (hr h1) h')
    · exact .inr ⟨evs1 ++ pre, a, by simp, by simpa using .loop_later hg (hr h1) h'⟩
  | _, _, _, .cmd _ _, hs | _, _, _, .ite_true _ _, hs | _, _, _, .ite_false _ _, hs
  | _, _, _, .ite_nondet_true _, hs | _, _, _, .ite_nondet_false _, hs
  | _, _, _, .block _, hs => by cases hs

mutual
/-- **A reach of the desugaring of a list is seen by the list** (`ReachedOrAtCheck`): it is a
    reach of the list, or it stops at the check of a desugared `assert` and the list reaches that
    check followed by its assumption. -/
theorem breach_of_desugarAsserts : ∀ (ss : PStmts P) {σ : SemanticStore P}
    {evs : List (Event P)},
    BReach F (Block.desugarAsserts ss) σ evs → ReachedOrAtCheck (BReach F ss σ) evs
  | [], _, _, h => nomatch h
  | s :: ss, _, _, h => by
    simp only [Block.desugarAsserts] at h
    rcases breach_append_inv' h with h | ⟨σ1, t1, t2, h1, h2, rfl⟩
    · rcases breachS_of_desugarAsserts s h with h' | ⟨pre, a, rfl, h'⟩
      · exact .inl (.here h')
      · exact .inr ⟨pre, a, rfl, .here h'⟩
    · have h1 := brunS_of_desugarAsserts s h1
      rcases breach_of_desugarAsserts ss h2 with h' | ⟨pre, a, rfl, h'⟩
      · exact .inl (.later h1 h')
      · exact .inr ⟨t1 ++ pre, a, by simp, by simpa using .later h1 h'⟩

/-- A reach of the desugaring of a statement is seen by the statement (`ReachedOrAtCheck`). -/
private theorem breachS_of_desugarAsserts : ∀ (s : PStmt P) {σ : SemanticStore P}
    {evs : List (Event P)},
    BReach F (Stmt.desugarAsserts s) σ evs → ReachedOrAtCheck (BReachS F s σ) evs
  | .cmd (.cmd (.event .assert l e md)), _, _, h => by
    simp only [Stmt.desugarAsserts, Cmd.desugarAssert] at h
    rcases h with ⟨⟨h1, -⟩⟩ | ⟨⟨h1⟩, h2⟩
    · obtain ⟨rfl, rfl⟩ := EvalCmdE.check_inv h1
      exact .inr ⟨[], _, rfl, .cmd (c := .cmd (.assert l e md)) .eval_assert (by simp)⟩
    · obtain ⟨rfl, rfl⟩ := EvalCmdE.check_inv h1
      cases breach_single_inv h2 with
      | cmd h2 =>
        obtain ⟨rfl, rfl⟩ := EvalCmdE.assume_inv h2
        exact .inl (.cmd (c := .cmd (.assert l e md)) .eval_assert (by simp))
  | .cmd (.cmd (.event .check _ _ _)), _, _, h => .inl (breach_single_inv h)
  | .cmd (.cmd (.event .assume _ _ _)), _, _, h => .inl (breach_single_inv h)
  | .cmd (.cmd (.event .cover _ _ _)), _, _, h => .inl (breach_single_inv h)
  | .cmd (.cmd (.init _ _ _ _)), _, _, h => .inl (breach_single_inv h)
  | .cmd (.cmd (.set _ _ _)), _, _, h => .inl (breach_single_inv h)
  | .cmd (.call ..), _, _, h => .inl (breach_single_inv h)
  | .block _ ss _, _, _, h => by
    simp only [Stmt.desugarAsserts] at h
    cases breach_single_inv h with
    | block h =>
      rcases breach_of_desugarAsserts ss h with h' | ⟨pre, a, rfl, h'⟩
      · exact .inl (.block h')
      · exact .inr ⟨pre, a, rfl, .block h'⟩
  | .ite _ tss ess _, _, _, h => by
    simp only [Stmt.desugarAsserts] at h
    cases breach_single_inv h with
    | ite_true hc h =>
      rcases breach_of_desugarAsserts tss h with h' | ⟨pre, a, rfl, h'⟩
      · exact .inl (.ite_true hc h')
      · exact .inr ⟨pre, a, rfl, .ite_true hc h'⟩
    | ite_false hc h =>
      rcases breach_of_desugarAsserts ess h with h' | ⟨pre, a, rfl, h'⟩
      · exact .inl (.ite_false hc h')
      · exact .inr ⟨pre, a, rfl, .ite_false hc h'⟩
    | ite_nondet_true h =>
      rcases breach_of_desugarAsserts tss h with h' | ⟨pre, a, rfl, h'⟩
      · exact .inl (.ite_nondet_true h')
      · exact .inr ⟨pre, a, rfl, .ite_nondet_true h'⟩
    | ite_nondet_false h =>
      rcases breach_of_desugarAsserts ess h with h' | ⟨pre, a, rfl, h'⟩
      · exact .inl (.ite_nondet_false h')
      · exact .inr ⟨pre, a, rfl, .ite_nondet_false h'⟩
  | .loop _ _ _ body _, _, _, h => by
    simp only [Stmt.desugarAsserts] at h
    exact loopReach_of_desugarAsserts (fun h => brun_of_desugarAsserts body h)
      (fun h => breach_of_desugarAsserts body h) (breach_single_inv h) rfl
  | .exit _ _, _, _, h => by
    simp only [Stmt.desugarAsserts] at h
    nomatch breach_single_inv h
end

/-! ## Failures -/

/-- The list `ss` fails the target `t` with the condition `e` at an `assert`, observed at its
    check: a reach of `ss` ends with the check and the assumption of an `assert` whose check is a
    failing occurrence of `t` with the condition `e`, every assumption before it evaluating to
    `true`. -/
@[expose] def FailsAtAssert (F : P.Factory) (ss : PStmts P) (σ : SemanticStore P)
    (t : AssertId P) (e : P.Expr) : Prop :=
  ∃ evs a, BReach F ss σ (evs ++ [.check a, .assume a]) ∧
    Trace.AssumptionsHold P evalInterp () evs ∧ FailsAt t e (.check a)

/-- A failure of a list is a failure of its desugaring. -/
theorem fails_desugarAsserts {ss : PStmts P} {σ : SemanticStore P} {t : AssertId P}
    {e : P.Expr} (h : Fails F ss σ t e) : Fails F (Block.desugarAsserts ss) σ t e :=
  let ⟨evs, ev, hr, hA, hf⟩ := h
  ⟨evs, ev, breach_desugarAsserts hr, hA, hf⟩

/-- **A failure of the desugaring is a failure of the list, or a failure at an `assert` of the
    list observed at its check** (`FailsAtAssert`): a failing check of the desugaring that is
    not one of the list's is the check of a desugared `assert`, which the list's reach emits
    followed by its assumption. -/
theorem fails_of_desugarAsserts {ss : PStmts P} {σ : SemanticStore P} {t : AssertId P}
    {e : P.Expr} (h : Fails F (Block.desugarAsserts ss) σ t e) :
    Fails F ss σ t e ∨ FailsAtAssert F ss σ t e := by
  obtain ⟨evs, ev, hr, hA, hf⟩ := h
  rcases breach_of_desugarAsserts ss hr with hr' | ⟨pre, a, he, hr'⟩
  · exact .inl ⟨evs, ev, hr', hA, hf⟩
  · obtain ⟨rfl, rfl⟩ := List.append_inj' he rfl |>.imp id List.singleton_inj.1
    exact .inr ⟨evs, a, hr', hA, hf⟩

/-! ## Small-step runs under the reference event semantics -/

/-- **A list and its desugaring have the same small-step runs** to a terminal or an exiting
    configuration under the reference event semantics, with the same events. -/
theorem star_desugarAsserts_iff [HasBoolOps P] (hWB : WellFormedSemanticEvalBool (P := P) F)
    {ss : PStmts P} {σ : SemanticStore P} {tr : List (Event P)} {o : Outcome P} :
    StepStmtStarE P EvalE (.stmts (Block.desugarAsserts ss) { store := σ, factory := F }) tr
        (oCfg F o) ↔
      StepStmtStarE P EvalE (.stmts ss { store := σ, factory := F }) tr (oCfg F o) := by
  have hrun : ∀ {L : PStmts P}, StepStmtStarE P EvalE (.stmts L { store := σ, factory := F }) tr
      (oCfg F o) → BRun F L σ tr o := fun h => by
    cases o with
    | normal σ' => exact star_brun.1 h
    | exit l σ' => exact star_brun.2 h
  exact ⟨fun h => brun_star hWB (brun_of_desugarAsserts ss (hrun h)),
    fun h => brun_star hWB (brun_desugarAsserts (hrun h))⟩

/-- **A failure of the desugaring under the reference event semantics is a failure of the list,
    or a failure at an `assert` of the list observed at its check** (`FailsAtAssert`); a failure
    of the list is a failure of the desugaring. -/
theorem failsE_of_desugarAsserts [HasBoolOps P] (hWB : WellFormedSemanticEvalBool (P := P) F)
    {ss : PStmts P} {σ : SemanticStore P} {t : AssertId P} {e : P.Expr} :
    (FailsE F ss σ t e → FailsE F (Block.desugarAsserts ss) σ t e) ∧
      (FailsE F (Block.desugarAsserts ss) σ t e → FailsE F ss σ t e ∨ FailsAtAssert F ss σ t e) :=
  ⟨fun h => fails_failsE hWB (fails_desugarAsserts (failsE_fails h)),
    fun h => (fails_of_desugarAsserts (failsE_fails h)).imp_left (fails_failsE hWB)⟩

/-- **Every small-step run of the desugaring matches a run of the list with the same events**,
    under the reference event semantics: a run of the list emitting the same events, or, when the
    run of the desugaring stops between the check and the assumption of a desugared `assert`, a
    run of the list emitting those events followed by that assumption, in the one step of the
    `assert`. -/
theorem star_of_desugarAsserts [HasBoolOps P] (hWB : WellFormedSemanticEvalBool (P := P) F)
    {ss : PStmts P} {σ : SemanticStore P} {tr : List (Event P)} {c' : Config P (CmdExt P)}
    (h : StepStmtStarE P EvalE (.stmts (Block.desugarAsserts ss) { store := σ, factory := F }) tr
      c') :
    ReachedOrAtCheck
      (fun t => ∃ c, StepStmtStarE P EvalE (.stmts ss { store := σ, factory := F }) t c) tr := by
  by_cases htr : tr = []
  · subst htr; exact .inl ⟨_, .refl _⟩
  rcases breach_of_desugarAsserts ss (star_breach h htr) with h' | ⟨pre, a, rfl, h'⟩
  · exact .inl (breach_star hWB h')
  · exact .inr ⟨pre, a, rfl, breach_star hWB h'⟩

/-- Every small-step run of a list is a run of its desugaring with the same events, under the
    reference event semantics. -/
theorem star_desugarAsserts [HasBoolOps P] (hWB : WellFormedSemanticEvalBool (P := P) F)
    {ss : PStmts P} {σ : SemanticStore P} {tr : List (Event P)} {c : Config P (CmdExt P)}
    (h : StepStmtStarE P EvalE (.stmts ss { store := σ, factory := F }) tr c) :
    ∃ c', StepStmtStarE P EvalE (.stmts (Block.desugarAsserts ss) { store := σ, factory := F })
      tr c' := by
  by_cases htr : tr = []
  · subst htr; exact ⟨_, .refl _⟩
  exact breach_star hWB (breach_desugarAsserts (star_breach h htr))

end BigStep

/-! ## No `assert` after desugaring -/

mutual
/-- The desugaring of a statement has no `assert` (`Block.noAsserts`). -/
private theorem Stmt.noAsserts_desugarAsserts :
    ∀ s : Stmt P (CmdExt P), Block.noAsserts (Stmt.desugarAsserts s) = true
  | .cmd (.cmd (.event k _ _ _)) => by
    cases k <;> simp [Stmt.desugarAsserts, Cmd.desugarAssert, Block.noAsserts, Block.allCmds,
      Stmt.allCmds, CmdExt.isNotAssert]
  | .cmd (.cmd (.init ..)) | .cmd (.cmd (.set ..)) | .cmd (.call ..) | .exit .. => by
    simp [Stmt.desugarAsserts, Cmd.desugarAssert, Block.noAsserts, Block.allCmds, Stmt.allCmds,
      CmdExt.isNotAssert]
  | .block _ ss _ => by
    simpa [Stmt.desugarAsserts, Block.noAsserts, Block.allCmds, Stmt.allCmds] using
      Block.noAsserts_desugarAsserts ss
  | .ite _ tss ess _ => by
    have ht := Block.noAsserts_desugarAsserts tss
    have he := Block.noAsserts_desugarAsserts ess
    simp only [Block.noAsserts] at ht he
    simp [Stmt.desugarAsserts, Block.noAsserts, Block.allCmds, Stmt.allCmds, ht, he]
  | .loop _ _ _ body _ => by
    simpa [Stmt.desugarAsserts, Block.noAsserts, Block.allCmds, Stmt.allCmds] using
      Block.noAsserts_desugarAsserts body

/-- **The desugaring of a list has no `assert`** (`Block.noAsserts`). -/
theorem Block.noAsserts_desugarAsserts :
    ∀ ss : List (Stmt P (CmdExt P)), Block.noAsserts (Block.desugarAsserts ss) = true
  | [] => by simp [Block.desugarAsserts, Block.noAsserts, Block.allCmds]
  | s :: ss => by
    have h1 := Stmt.noAsserts_desugarAsserts s
    have h2 := Block.noAsserts_desugarAsserts ss
    simp only [Block.desugarAsserts, Block.noAsserts] at h1 h2 ⊢
    exact Block.allCmds_append_true h1 h2
end

end -- public section

end Imperative
