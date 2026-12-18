/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Imperative.StmtProps
import Strata.Languages.Core.PathExplorerProps

/-! # Runs of declarations

Runs of `init` commands, as the statements checking a procedure declare its parameters and the
`old` snapshots of its in-out parameters: they emit no event and do not exit (`init_run_nil`,
`inits_run_nil`, `inits_no_exit`), and a terminating run of nondeterministic declarations or of
snapshot declarations binds what they declare (`nondetInits_terminal`, `oldInits_terminal`).
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- A run of an `init` command emits no event. -/
theorem init_run_nil {π : String → Option Procedure} {x : CoreIdent}
    {ty : Lambda.LTy} {e : ExprOrNondet Expression} {md : MetaData Expression}
    {ρ : Imperative.Env Expression} {tr : Trace Expression} {cfg : Config Expression Command}
    (h : StepStmtStarE Expression (EvalCommandE π)
      (.stmt (Stmt.cmd (CmdExt.cmd (Cmd.init x ty e md))) ρ) tr cfg) : tr = [] := by
  cases h with
  | refl => rfl
  | step _ e₁ _ rest _ hs hr =>
    cases hs with
    | step_cmd hc =>
      have he := EvalCmdE.emitted_eq (evalCommandE_cmd_inv hc)
      cases hr with
      | refl => simpa [Cmd.emittedEvents] using he
      | step _ _ _ _ _ hs' _ => cases hs'

/-- A run of a list of `init` commands emits no event. -/
theorem inits_run_nil {π : String → Option Procedure} :
    ∀ (ss : List Statement),
      (∀ s ∈ ss, ∃ x ty e md, s = Stmt.cmd (CmdExt.cmd (Cmd.init x ty e md))) →
      ∀ {ρ : Imperative.Env Expression} {tr : Trace Expression} {cfg : Config Expression Command},
      StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ) tr cfg → tr = []
  | [], _, ρ, tr, cfg, h => by
    cases h with
    | refl => rfl
    | step _ _ _ _ _ hs hr =>
      cases hs with
      | step_stmts_nil =>
        cases hr with
        | refl => rfl
        | step _ _ _ _ _ h' _ => cases h'
  | s :: rest, hs, ρ, tr, cfg, h => by
    obtain ⟨x, ty, e, md, rfl⟩ := hs s List.mem_cons_self
    rcases stmts_cons_headE (EvalCommandE π) h with ⟨-, rfl⟩ | hseq
    · rfl
    rcases seq_run_decomposeE (EvalCommandE π) hseq with
      ⟨_, -, h1⟩ | ⟨_, tr₁, tr₂, rfl, h1, h2⟩ | ⟨_, _, -, h1⟩
    · exact init_run_nil h1
    · rw [init_run_nil h1, inits_run_nil rest (fun s h => hs s (List.mem_cons_of_mem _ h)) h2]
      rfl
    · exact init_run_nil h1

/-- A terminating run of a command is one step of it. -/
theorem cmd_terminal {π : String → Option Procedure} {c : Command}
    {ρ ρ' : Imperative.Env Expression} {tr : Trace Expression}
    (h : StepStmtStarE Expression (EvalCommandE π) (.stmt (Stmt.cmd c) ρ) tr (.terminal ρ')) :
    EvalCommandE π ρ.factory ρ.store c ρ'.store tr ∧ ρ'.factory = ρ.factory := by
  cases h with
  | step _ e₁ _ rest _ hs hr =>
    cases hs with
    | step_cmd hc =>
      cases hr with
      | refl => exact ⟨by simpa using hc, rfl⟩
      | step _ _ _ _ _ hs' _ => cases hs'

/-- A terminating run of a statement list with a head is a terminating run of the head, then
    one of the rest. -/
private theorem stmts_cons_terminal {π : String → Option Procedure} {s : Statement}
    {rest : List Statement} {ρ ρ' : Imperative.Env Expression} {tr : Trace Expression}
    (h : StepStmtStarE Expression (EvalCommandE π) (.stmts (s :: rest) ρ) tr (.terminal ρ')) :
    ∃ ρm tr₁ tr₂, tr = tr₁ ++ tr₂ ∧
      StepStmtStarE Expression (EvalCommandE π) (.stmt s ρ) tr₁ (.terminal ρm) ∧
      StepStmtStarE Expression (EvalCommandE π) (.stmts rest ρm) tr₂ (.terminal ρ') := by
  rcases stmts_cons_headE (EvalCommandE π) h with ⟨h1, -⟩ | hseq
  · cases h1
  rcases seq_run_decomposeE (EvalCommandE π) hseq with
    ⟨_, h1, -⟩ | ⟨ρm, tr₁, tr₂, rfl, h1, h2⟩ | ⟨_, _, h1, -⟩
  · cases h1
  · exact ⟨ρm, tr₁, tr₂, rfl, h1, h2⟩
  · cases h1

/-- **A terminating run of nondeterministic declarations** keeps the factory and every binding,
    binds each declared name to a value of its declared type, and leaves every other name
    alone. -/
theorem nondetInits_terminal {π : String → Option Procedure} :
    ∀ (xs : List (CoreIdent × Lambda.LMonoTy)) {ρ ρ' : Imperative.Env Expression}
      {tr : Trace Expression},
      StepStmtStarE Expression (EvalCommandE π)
        (.stmts (xs.map fun (x, ty) => Statement.init x (Lambda.LTy.forAll [] ty) .nondet #[]) ρ)
        tr (.terminal ρ') →
      ρ'.factory = ρ.factory ∧ (∀ y v, ρ.store y = some v → ρ'.store y = some v) ∧
      (∀ y, y ∉ xs.map (·.1) → ρ'.store y = ρ.store y) ∧
      ∀ p ∈ xs, ∃ v, ρ'.store p.1 = some v ∧
        HasVal.valueOfTy ρ.factory v (Lambda.LTy.forAll [] p.2)
  | [], ρ, ρ', tr, h => by
    cases h with
    | step _ _ _ _ _ hs hr =>
      cases hs with
      | step_stmts_nil =>
        cases hr with
        | refl => exact ⟨rfl, fun _ _ h => h, fun _ _ => rfl, fun _ h => by cases h⟩
        | step _ _ _ _ _ h' _ => cases h'
  | (x, ty) :: xs, ρ, ρ', tr, h => by
    obtain ⟨ρm, tr₁, tr₂, -, h1, h2⟩ := stmts_cons_terminal h
    obtain ⟨hc, hfm⟩ := cmd_terminal h1
    obtain ⟨v, hv, hx0, hx1, hfr, -⟩ := EvalCmdE.init_nondet_inv (evalCommandE_cmd_inv hc)
    obtain ⟨hf, hext, hoth, hall⟩ := nondetInits_terminal xs h2
    refine ⟨hf.trans hfm, fun y w hy => hext y w ?_, fun y hy => ?_, fun p hp => ?_⟩
    · by_cases hyx : x = y
      · subst hyx; rw [hx0] at hy; cases hy
      · rw [hfr y hyx]; exact hy
    · simp only [List.map_cons, List.mem_cons, not_or] at hy
      rw [hoth y hy.2, hfr y (Ne.symm hy.1)]
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨v, hext _ _ hx1, hv⟩
      · obtain ⟨w, hw, hwt⟩ := hall p hp
        exact ⟨w, hw, by rw [← hfm]; exact hwt⟩

/-- The snapshot declaration `init (old x) : ty := x` of the in-out parameter `(x, ty)`, as
    `ProcBodyVerify.oldInits` writes it. -/
abbrev oldInit (p : CoreIdent × Lambda.LMonoTy) : Statement :=
  Statement.init (CoreIdent.mkOld p.1.name) (Lambda.LTy.forAll [] p.2)
    (.det (Lambda.LExpr.read (ExprSourceLoc.synthesized "transform") p.1 none)) #[]

/-- **A terminating run of snapshot declarations** from a store that binds each parameter to a
    value of the factory's model keeps the factory and every binding, binds each snapshot name to
    the value its parameter has, and leaves every other name alone, when the snapshot names are
    distinct and none is a parameter's name. -/
theorem oldInits_terminal {π : String → Option Procedure} :
    ∀ (xs : List (CoreIdent × Lambda.LMonoTy)) {ρ ρ' : Imperative.Env Expression}
      {tr : Trace Expression},
      (∀ p ∈ xs, ∃ w, ρ.store p.1 = some w ∧ w.tc = ρ.factory.model.tcInterp) →
      (xs.map fun p => CoreIdent.mkOld p.1.name).Nodup →
      (∀ p ∈ xs, ∀ q ∈ xs, CoreIdent.mkOld p.1.name ≠ q.1) →
      StepStmtStarE Expression (EvalCommandE π) (.stmts (xs.map oldInit) ρ) tr (.terminal ρ') →
      ρ'.factory = ρ.factory ∧ (∀ y v, ρ.store y = some v → ρ'.store y = some v) ∧
      (∀ y, y ∉ xs.map (fun p => CoreIdent.mkOld p.1.name) → ρ'.store y = ρ.store y) ∧
      ∀ p ∈ xs, ρ'.store (CoreIdent.mkOld p.1.name) = ρ.store p.1
  | [], ρ, ρ', tr, _, _, _, h => by
    cases h with
    | step _ _ _ _ _ hs hr =>
      cases hs with
      | step_stmts_nil =>
        cases hr with
        | refl => exact ⟨rfl, fun _ _ h => h, fun _ _ => rfl, fun _ h => by cases h⟩
        | step _ _ _ _ _ h' _ => cases h'
  | (x, ty) :: xs, ρ, ρ', tr, hval, hnd, hdis, h => by
    obtain ⟨ρm, tr₁, tr₂, -, h1, h2⟩ := stmts_cons_terminal h
    obtain ⟨hc, hfm⟩ := cmd_terminal h1
    obtain ⟨v, hev, hx0, hx1, hfr, -, -⟩ := EvalCmdE.init_det_inv (evalCommandE_cmd_inv hc)
    obtain ⟨w, hw, hwtc⟩ := hval (x, ty) List.mem_cons_self
    have hxv : ρ.store x = some v := by
      rw [hw, ← hev]
      exact (Lambda.LExpr.denoteEval_fvar hw hwtc).symm
    have hnd' := (List.nodup_cons.1 hnd)
    obtain ⟨hf, hext, hoth, hall⟩ := oldInits_terminal xs (fun q hq => by
        have hqx : CoreIdent.mkOld x.name ≠ q.1 :=
          hdis (x, ty) List.mem_cons_self q (List.mem_cons_of_mem _ hq)
        rw [hfm, hfr q.1 hqx]
        exact hval q (List.mem_cons_of_mem _ hq)) hnd'.2
      (fun p hp q hq => hdis p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)) h2
    refine ⟨hf.trans hfm, fun y w hy => hext y w ?_, fun y hy => ?_, fun p hp => ?_⟩
    · by_cases hyx : CoreIdent.mkOld x.name = y
      · subst hyx; rw [hx0] at hy; cases hy
      · rw [hfr y hyx]; exact hy
    · simp only [List.map_cons, List.mem_cons, not_or] at hy
      rw [hoth y hy.2, hfr y (Ne.symm hy.1)]
    · rcases List.mem_cons.1 hp with rfl | hp
      · rw [hoth _ hnd'.1, hx1, hxv]
      · have hpx : CoreIdent.mkOld x.name ≠ p.1 := hdis (x, ty) List.mem_cons_self p
          (List.mem_cons_of_mem _ hp)
        rw [hall p hp, hfr p.1 hpx]

/-- A run of a command does not exit. -/
private theorem cmd_no_exit {π : String → Option Procedure} {c : Command}
    {ρ ρ' : Imperative.Env Expression} {tr : Trace Expression} {l : String}
    (h : StepStmtStarE Expression (EvalCommandE π) (.stmt (Stmt.cmd c) ρ) tr (.exiting l ρ')) :
    False := by
  cases h with
  | step _ _ _ _ _ hs hr =>
    cases hs with
    | step_cmd _ =>
      cases hr with
      | step _ _ _ _ _ hs' _ => cases hs'

/-- A run of a list of `init` commands does not exit. -/
theorem inits_no_exit {π : String → Option Procedure} :
    ∀ (ss : List Statement),
      (∀ s ∈ ss, ∃ x ty e md, s = Stmt.cmd (CmdExt.cmd (Cmd.init x ty e md))) →
      ∀ {ρ ρ' : Imperative.Env Expression} {tr : Trace Expression} {l : String},
      ¬ StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ) tr (.exiting l ρ')
  | [], _, ρ, ρ', tr, l, h => by
    cases h with
    | step _ _ _ _ _ hs hr =>
      cases hs with
      | step_stmts_nil =>
        cases hr with
        | step _ _ _ _ _ h' _ => cases h'
  | s :: rest, hs, ρ, ρ', tr, l, h => by
    obtain ⟨x, ty, e, md, rfl⟩ := hs s List.mem_cons_self
    rcases stmts_cons_headE (EvalCommandE π) h with ⟨h1, -⟩ | hseq
    · cases h1
    rcases seq_run_decomposeE (EvalCommandE π) hseq with
      ⟨_, h1, -⟩ | ⟨_, _, _, -, -, h2⟩ | ⟨_, _, -, h1⟩
    · cases h1
    · exact inits_no_exit rest (fun s h => hs s (List.mem_cons_of_mem _ h)) h2
    · exact cmd_no_exit h1

end -- public section

end Core.SymExec
