/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.Denote

/-! # Equivalence of Core's monadic and relational statement semantics

The monadic run of a Core statement (`denoteStmt`) and Core's relational semantics have the same
observations: every oracle's run is a relational observation (`denoteStmt_sound`), and every
relational observation is some oracle's run (`denoteStmt_complete`). For terminating runs in body
mode this reads as an equivalence with `CoreStepStarE` (`denoteStmt_terminal_iff`). The same
holds for the monadic run of a CFG from its entry block (`denoteCFG`) and the CFG semantics
`StepCFGE` (`denoteCFG_sound`, `denoteCFG_complete`, `denoteCFG_terminal_iff`).

Key theorems: `denoteStmt_sound`, `denoteStmt_complete`, `denoteStmt_terminal_iff`,
`denoteCFG_sound`, `denoteCFG_complete`, `denoteCFG_terminal_iff`.
-/

namespace Core.Monadic

open Imperative hiding CallMode
open Imperative.Monadic Strata.Semantics.Monadic

public section

/-- **monadic ⇒ relational.** For every oracle, the observation of the monadic run of the Core
    statement `s` from `ρ₀` is an observation of its relational runs, when the evaluator of the
    start factory is well formed. -/
theorem denoteStmt_sound (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (s : Statement) (ρ₀ : Imperative.Env Expression) (ω : Oracle Expression Ref)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory) :
    RelObs p.findProcByString? mode chk (.stmt (.stmt s ρ₀))
      (Obs.ofRun (denoteStmt p mode chk scope s ρ₀ (MState.init ω))) :=
  denote_sound p.findProcByString? mode chk scope ω (.stmt (.stmt s ρ₀)) hwf

/-- **relational ⇒ monadic.** Every observation of the relational runs of the Core statement `s`
    from `ρ₀` is the observation of its monadic run for some oracle, when the evaluator of the
    start factory is well formed. -/
theorem denoteStmt_complete (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (s : Statement) (ρ₀ : Imperative.Env Expression) (o : Obs Expression)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory)
    (h : RelObs p.findProcByString? mode chk (.stmt (.stmt s ρ₀)) o) :
    ∃ ω : Oracle Expression Ref, Obs.ofRun (denoteStmt p mode chk scope s ρ₀ (MState.init ω)) = o :=
  denote_complete p.findProcByString? mode chk scope (.stmt (.stmt s ρ₀)) o hwf h

/-- **Both directions**, terminating runs, against `CoreStepStarE`. -/
theorem denoteStmt_terminal_iff (p : Program) (chk : Event Expression → Bool) (scope : String)
    (s : Statement) (ρ₀ ρ : Imperative.Env Expression) (tr : Trace Expression)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory) :
    (∃ ω : Oracle Expression Ref,
        Obs.ofRun (denoteStmt p .body chk scope s ρ₀ (MState.init ω)) = .normal ρ tr) ↔
      CoreStepStarE p.findProcByString? (.stmt s ρ₀) tr (.terminal ρ) ∧ ChecksPass chk tr := by
  constructor
  · rintro ⟨ω, h⟩
    have hs := denoteStmt_sound p .body chk scope s ρ₀ ω hwf
    rw [h] at hs
    cases hs with
    | normal hrun hterm hp =>
      obtain ⟨c', rfl, hr⟩ := starAnyE_stmt hrun
      rcases c' with _ | _ | ρ' | _ | _ | _ <;> simp only [AnyConfig.TerminalAt] at hterm
      subst hterm
      exact ⟨hr, hp⟩
  · rintro ⟨hr, hp⟩
    exact denoteStmt_complete p .body chk scope s ρ₀ _ hwf (.normal (stmtRun_lift hr) rfl hp)

/-- **monadic ⇒ relational**, CFGs: every oracle's run of a CFG from its entry block is a
    relational observation of the CFG's runs. -/
theorem denoteCFG_sound (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (g : Imperative.DetCFG Expression Command) (ρ₀ : Imperative.Env Expression)
    (ω : Oracle Expression Ref)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory) :
    RelObs p.findProcByString? mode chk (.cfg (.atBlock g g.entry ρ₀))
      (Obs.ofRun (denoteCFG p mode chk scope g ρ₀ (MState.init ω))) :=
  denote_sound p.findProcByString? mode chk scope ω (.cfg (.atBlock g g.entry ρ₀)) hwf

/-- **relational ⇒ monadic**, CFGs: every relational observation of a CFG's runs from its entry
    block is some oracle's run. -/
theorem denoteCFG_complete (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (g : Imperative.DetCFG Expression Command) (ρ₀ : Imperative.Env Expression)
    (o : Obs Expression) (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory)
    (h : RelObs p.findProcByString? mode chk (.cfg (.atBlock g g.entry ρ₀)) o) :
    ∃ ω : Oracle Expression Ref, Obs.ofRun (denoteCFG p mode chk scope g ρ₀ (MState.init ω)) = o :=
  denote_complete p.findProcByString? mode chk scope (.cfg (.atBlock g g.entry ρ₀)) o hwf h

/-- **Both directions**, terminating runs of a CFG, against `StepCFGE`: some oracle's body-mode
    run of a CFG ends normally in `ρ` with trace `tr` exactly when a `StepCFGE` run from its entry
    block reaches the terminal configuration in `ρ` with trace `tr` and its checks pass. -/
theorem denoteCFG_terminal_iff (p : Program) (chk : Event Expression → Bool) (scope : String)
    (g : Imperative.DetCFG Expression Command) (ρ₀ ρ : Imperative.Env Expression)
    (tr : Trace Expression) (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory) :
    (∃ ω : Oracle Expression Ref,
        Obs.ofRun (denoteCFG p .body chk scope g ρ₀ (MState.init ω)) = .normal ρ tr) ↔
      ReflTransTrace (StepCFGE Expression (EvalCommandE p.findProcByString?))
          (.atBlock g g.entry ρ₀) tr (.terminal ρ) ∧ ChecksPass chk tr := by
  constructor
  · rintro ⟨ω, h⟩
    have hs := denoteCFG_sound p .body chk scope g ρ₀ ω hwf
    rw [h] at hs
    cases hs with
    | normal hrun hterm hp =>
      obtain ⟨c', rfl, hr⟩ := starAnyE_cfg hrun
      rcases c' with _ | _ | ρ' <;> simp only [AnyConfig.TerminalAt] at hterm
      subst hterm
      exact ⟨hr, hp⟩
  · rintro ⟨hr, hp⟩
    exact denoteCFG_complete p .body chk scope g ρ₀ _ hwf (.normal (cfgRun_lift hr) rfl hp)

end -- public section

end Core.Monadic
