/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.ProcedureCorrectness
public import Strata.DL.Imperative.Monadic.CompositionalEquiv

/-! # The compositional monadic semantics of Core

Core's instance of the compositional semantics (`cdenote`) over the reference runtime `Ref`: a
statement (`cdenoteStmt`), a CFG from its entry block (`cdenoteCFG`) or any CFG configuration
(`cdenoteCFGConf`), and the run of a procedure body followed by its postconditions
(`cverifyProcedure`). Each equals its machine counterpart, by
`cdenote_eq_denote`, so the equivalences of the machine with Core's relational semantics
transfer, in both directions:

- statements: `cdenoteStmt_sound` (compositional ⇒ relational), `cdenoteStmt_complete`
  (relational ⇒ compositional), and `cdenoteStmt_terminal_iff` against `CoreStepStarE`;
- CFGs from their entry block: `cdenoteCFG_sound`, `cdenoteCFG_complete` and
  `cdenoteCFG_terminal_iff` against `StepCFGE`, and the same for every CFG configuration
  (`cdenoteCFGConf_sound`, `cdenoteCFGConf_complete`, `cdenoteCFGConf_terminal_iff`);
- procedure correctness: `procedureAssertsValidOnTraces_comp_iff`,
  `procedureAssertsValidOnTraces_denote_comp_iff` and `deductiveClaim_comp_iff`, with
  `CompAssertsValid` the `noFail` reading of `cverifyProcedure`;
- verdicts of deductive verification on `coreEntries`, structured and CFG entries alike:
  `verdictCorrect_valid_comp_iff`, with `CompVerdictValid` the `noFail` reading of `cdenote`.

Key definitions: `cdenoteStmt`, `cdenoteCFG`, `cdenoteCFGConf`, `cverifyProcedure`,
`CompAssertsValid`, `CompVerdictValid`, `compRequestSemantics`.
-/

namespace Core.Monadic

open Imperative hiding CallMode
open Imperative.Monadic Strata.Semantics.Monadic Strata.Logic

public section

universe w

/-- The compositional run of a Core statement from `ρ₀`, with the program's procedures as
    callees. -/
@[expose] noncomputable def cdenoteStmt (p : Program) (mode : CallMode)
    (chk : Event Expression → Bool) (scope : String) (s : Statement)
    (ρ₀ : Imperative.Env Expression) :
    M (MState Expression Ref) PEmpty.{2} (Event Expression) (Outcome Expression Ref) :=
  cdenote Ref p.findProcByString? mode chk scope (MAnyConfig.ofConfig (.stmt (.stmt s ρ₀)))

/-- The compositional run of a Core CFG configuration, with the program's procedures as
    callees. -/
@[expose] noncomputable def cdenoteCFGConf (p : Program) (mode : CallMode)
    (chk : Event Expression → Bool) (scope : String) (c : CFGConfig String Command Expression) :
    M (MState Expression Ref) PEmpty.{2} (Event Expression) (Outcome Expression Ref) :=
  cdenote Ref p.findProcByString? mode chk scope (MAnyConfig.ofConfig (.cfg c))

/-- The compositional run of a Core CFG from its entry block in `ρ₀`, as `denoteCFG`. -/
@[expose] noncomputable def cdenoteCFG (p : Program) (mode : CallMode)
    (chk : Event Expression → Bool) (scope : String) (g : Imperative.DetCFG Expression Command)
    (ρ₀ : Imperative.Env Expression) :
    M (MState Expression Ref) PEmpty.{2} (Event Expression) (Outcome Expression Ref) :=
  cdenoteCFGConf p mode chk scope (.atBlock g g.entry ρ₀)

/-- The compositional run of a procedure body as its verification does, as `verifyProcedure`. -/
@[expose] noncomputable def cverifyProcedure (p : Program) (mode : CallMode)
    (chk : Event Expression → Bool) (name : String) (ρ₀ : Imperative.Env Expression) :
    M (MState Expression Ref) PEmpty.{2} (Event Expression) (Outcome Expression Ref) :=
  match p.findProcByString? name with
  | none => M.stuck
  | some proc => do
    let r ← cdenote Ref p.findProcByString? mode chk name
      (MAnyConfig.ofConfig (proc.body.startConfig ρ₀))
    commit Ref chk (Core.Specification.postconditionAsserts proc (proc.body.finalEnv ρ₀ r.env.toEnv))
    pure r

/-- The compositional semantics of Core statements, as an instance of the framework. -/
@[expose, instance_reducible] noncomputable def compRequestSemantics :
    Strata.Semantics.Monadic.Semantics.{1, 1} Request where
  m := M (MState Expression Ref) PEmpty.{2} (Event Expression)
  Result := Outcome Expression Ref
  denote r := cdenoteStmt r.prog r.mode r.chk r.scope r.stmt r.env

/-- The compositional run of a statement is its machine run. -/
theorem cdenoteStmt_eq (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (s : Statement) (ρ₀ : Imperative.Env Expression) :
    cdenoteStmt p mode chk scope s ρ₀ = denoteStmt p mode chk scope s ρ₀ :=
  cdenote_eq_denote _ _ _ _ _ _

/-- The compositional run of a CFG configuration is its machine run. -/
private theorem cdenoteCFGConf_eq (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (c : CFGConfig String Command Expression) :
    cdenoteCFGConf p mode chk scope c =
      denote Ref p.findProcByString? mode chk scope (MAnyConfig.ofConfig (.cfg c)) :=
  cdenote_eq_denote _ _ _ _ _ _

/-- The compositional run of a CFG from its entry block is its machine run. -/
theorem cdenoteCFG_eq (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (g : Imperative.DetCFG Expression Command) (ρ₀ : Imperative.Env Expression) :
    cdenoteCFG p mode chk scope g ρ₀ = denoteCFG p mode chk scope g ρ₀ :=
  cdenoteCFGConf_eq p mode chk scope (.atBlock g g.entry ρ₀)

/-- The compositional run of a procedure's verification is its machine run. -/
theorem cverifyProcedure_eq (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (name : String) (ρ₀ : Imperative.Env Expression) :
    cverifyProcedure p mode chk name ρ₀ = verifyProcedure p mode chk name ρ₀ := by
  unfold cverifyProcedure verifyProcedure
  cases p.findProcByString? name
  · rfl
  · simp only [cdenote_eq_denote]

/-- The compositional instance denotes every request by the machine run of its statement. -/
theorem compRequestSemantics_denote (r : Request) :
    compRequestSemantics.denote r = denoteStmt r.prog r.mode r.chk r.scope r.stmt r.env :=
  cdenoteStmt_eq _ _ _ _ _ _

/-! ## Statements -/

/-- **compositional ⇒ relational.** For every oracle, the observation of the compositional run
    of a statement is a relational observation. -/
theorem cdenoteStmt_sound (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (s : Statement) (ρ₀ : Imperative.Env Expression) (ω : Oracle Expression Ref)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory) :
    RelObs p.findProcByString? mode chk (.stmt (.stmt s ρ₀))
      (Obs.ofRun (cdenoteStmt p mode chk scope s ρ₀ (MState.init ω))) :=
  cdenoteStmt_eq p mode chk scope s ρ₀ ▸ denoteStmt_sound p mode chk scope s ρ₀ ω hwf

/-- **relational ⇒ compositional.** Every relational observation of a statement is the
    observation of its compositional run for some oracle. -/
theorem cdenoteStmt_complete (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (s : Statement) (ρ₀ : Imperative.Env Expression) (o : Obs Expression)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory)
    (h : RelObs p.findProcByString? mode chk (.stmt (.stmt s ρ₀)) o) :
    ∃ ω : Oracle Expression Ref,
      Obs.ofRun (cdenoteStmt p mode chk scope s ρ₀ (MState.init ω)) = o :=
  cdenoteStmt_eq p mode chk scope s ρ₀ ▸ denoteStmt_complete p mode chk scope s ρ₀ o hwf h

/-- **Both directions** (compositional ⇒ relational and relational ⇒ compositional), terminating
    runs in body mode, against `CoreStepStarE`. -/
theorem cdenoteStmt_terminal_iff (p : Program) (chk : Event Expression → Bool) (scope : String)
    (s : Statement) (ρ₀ ρ : Imperative.Env Expression) (tr : Trace Expression)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory) :
    (∃ ω : Oracle Expression Ref,
        Obs.ofRun (cdenoteStmt p .body chk scope s ρ₀ (MState.init ω)) = .normal ρ tr) ↔
      CoreStepStarE p.findProcByString? (.stmt s ρ₀) tr (.terminal ρ) ∧ ChecksPass chk tr := by
  simp only [cdenoteStmt_eq]
  exact denoteStmt_terminal_iff p chk scope s ρ₀ ρ tr hwf

/-! ## CFG configurations -/

/-- **compositional ⇒ relational.** For every oracle, the observation of the compositional run
    of a CFG configuration is a relational observation. -/
theorem cdenoteCFGConf_sound (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (c : CFGConfig String Command Expression) (ω : Oracle Expression Ref)
    (hwf : WellFormedSemanticEvalVar (P := Expression) c.getEnv.factory) :
    RelObs p.findProcByString? mode chk (.cfg c)
      (Obs.ofRun (cdenoteCFGConf p mode chk scope c (MState.init ω))) :=
  cdenoteCFGConf_eq p mode chk scope c ▸
    denote_sound p.findProcByString? mode chk scope ω (.cfg c) hwf

/-- **relational ⇒ compositional.** Every relational observation of a CFG configuration is the
    observation of its compositional run for some oracle. -/
theorem cdenoteCFGConf_complete (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (c : CFGConfig String Command Expression) (o : Obs Expression)
    (hwf : WellFormedSemanticEvalVar (P := Expression) c.getEnv.factory)
    (h : RelObs p.findProcByString? mode chk (.cfg c) o) :
    ∃ ω : Oracle Expression Ref,
      Obs.ofRun (cdenoteCFGConf p mode chk scope c (MState.init ω)) = o :=
  cdenoteCFGConf_eq p mode chk scope c ▸
    denote_complete p.findProcByString? mode chk scope (.cfg c) o hwf h

/-- **Both directions** (compositional ⇒ relational and relational ⇒ compositional), terminating
    runs of a CFG configuration in body mode, against `StepCFGE` over `EvalCommandE`. -/
theorem cdenoteCFGConf_terminal_iff (p : Program) (chk : Event Expression → Bool) (scope : String)
    (c : CFGConfig String Command Expression) (ρ : Imperative.Env Expression)
    (tr : Trace Expression)
    (hwf : WellFormedSemanticEvalVar (P := Expression) c.getEnv.factory) :
    (∃ ω : Oracle Expression Ref,
        Obs.ofRun (cdenoteCFGConf p .body chk scope c (MState.init ω)) = .normal ρ tr) ↔
      ReflTransTrace (StepCFGE Expression (EvalCommandE p.findProcByString?)) c tr (.terminal ρ) ∧
        ChecksPass chk tr := by
  constructor
  · rintro ⟨ω, h⟩
    have hs := cdenoteCFGConf_sound p .body chk scope c ω hwf
    rw [h] at hs
    cases hs with
    | normal hrun hterm hp =>
      obtain ⟨c', rfl, hr⟩ := starAnyE_cfg hrun
      rcases c' with _ | _ | ρ' <;> simp only [AnyConfig.TerminalAt] at hterm
      subst hterm
      exact ⟨hr, hp⟩
  · rintro ⟨hr, hp⟩
    exact cdenoteCFGConf_complete p .body chk scope c _ hwf (.normal (cfgRun_lift hr) rfl hp)

/-- **compositional ⇒ relational**, CFGs: every oracle's compositional run of a CFG from its entry
    block is a relational observation of the CFG's runs. -/
theorem cdenoteCFG_sound (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (g : Imperative.DetCFG Expression Command) (ρ₀ : Imperative.Env Expression)
    (ω : Oracle Expression Ref)
    (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory) :
    RelObs p.findProcByString? mode chk (.cfg (.atBlock g g.entry ρ₀))
      (Obs.ofRun (cdenoteCFG p mode chk scope g ρ₀ (MState.init ω))) :=
  cdenoteCFG_eq p mode chk scope g ρ₀ ▸ denoteCFG_sound p mode chk scope g ρ₀ ω hwf

/-- **relational ⇒ compositional**, CFGs: every relational observation of a CFG's runs from its
    entry block is some oracle's compositional run. -/
theorem cdenoteCFG_complete (p : Program) (mode : CallMode) (chk : Event Expression → Bool)
    (scope : String) (g : Imperative.DetCFG Expression Command) (ρ₀ : Imperative.Env Expression)
    (o : Obs Expression) (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory)
    (h : RelObs p.findProcByString? mode chk (.cfg (.atBlock g g.entry ρ₀)) o) :
    ∃ ω : Oracle Expression Ref,
      Obs.ofRun (cdenoteCFG p mode chk scope g ρ₀ (MState.init ω)) = o :=
  cdenoteCFG_eq p mode chk scope g ρ₀ ▸ denoteCFG_complete p mode chk scope g ρ₀ o hwf h

/-- **Both directions** (compositional ⇒ relational and relational ⇒ compositional), terminating
    runs of a CFG from its entry block, against `StepCFGE`. -/
theorem cdenoteCFG_terminal_iff (p : Program) (chk : Event Expression → Bool) (scope : String)
    (g : Imperative.DetCFG Expression Command) (ρ₀ ρ : Imperative.Env Expression)
    (tr : Trace Expression) (hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory) :
    (∃ ω : Oracle Expression Ref,
        Obs.ofRun (cdenoteCFG p .body chk scope g ρ₀ (MState.init ω)) = .normal ρ tr) ↔
      ReflTransTrace (StepCFGE Expression (EvalCommandE p.findProcByString?))
          (.atBlock g g.entry ρ₀) tr (.terminal ρ) ∧ ChecksPass chk tr := by
  simp only [cdenoteCFG_eq]
  exact denoteCFG_terminal_iff p chk scope g ρ₀ ρ tr hwf

/-! ## Procedure correctness -/

/-- The compositional reading of a procedure's correctness: `MonadicAssertsValid` with
    `cverifyProcedure`. -/
@[expose] def CompAssertsValid (I : ConditionInterp.{1, w} Expression)
    (params : Core.Logic.InitEnvWFParams) (name : String) (p : Program) : Prop :=
  (∃ proc ss opq, p.findProcByString? name = some proc ∧ proc.body = .structured ss opq) ∧
  ∀ proc, p.findProcByString? name = some proc →
    ∀ (w : I.World) (ρ₀ : Imperative.Env Expression) (ω : Oracle Expression Ref),
      Core.Specification.ProcEntryEnv params name p proc ρ₀ →
      wp (cverifyProcedure p .body (chkOf I w) name ρ₀) (fun _ _ => True) EPost.noFail
        (MState.init ω)

/-- The compositional and the machine readings of a procedure's correctness agree. -/
theorem compAssertsValid_iff (I : ConditionInterp.{1, w} Expression)
    (params : Core.Logic.InitEnvWFParams) (name : String) (p : Program) :
    CompAssertsValid I params name p ↔ MonadicAssertsValid I params name p := by
  simp only [CompAssertsValid, MonadicAssertsValid, cverifyProcedure_eq]

/-- **Both directions** (relational ⇒ compositional and compositional ⇒ relational): Core's
    trace-based procedure correctness is the `noFail` reading of `cverifyProcedure`, for every
    world and every oracle. -/
theorem procedureAssertsValidOnTraces_comp_iff (I : ConditionInterp.{1, w} Expression)
    (params : Core.Logic.InitEnvWFParams) (name : String) (p : Program) :
    Core.Specification.ProcedureAssertsValidOnTraces I params name p ↔
      CompAssertsValid I params name p :=
  (procedureAssertsValidOnTraces_iff I params name p).trans
    (compAssertsValid_iff I params name p).symm

/-- **Both directions** (relational ⇒ compositional and compositional ⇒ relational), conditions
    read by denotation (the `.deductive` claim of one procedure). -/
theorem procedureAssertsValidOnTraces_denote_comp_iff (params : Core.Logic.InitEnvWFParams)
    (name : String) (p : Program) :
    Core.Specification.ProcedureAssertsValidOnTraces.denote params name p ↔
      CompAssertsValid (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure name))
        params name p :=
  procedureAssertsValidOnTraces_comp_iff _ params name p

/-- **Both directions** (relational ⇒ compositional and compositional ⇒ relational): every entry
    point of `input` is correct on event traces, with conditions read by denotation over the
    factory visible before it, exactly when every entry point has a structured body and, from
    every entry environment, in every world and for every oracle, its run of `cverifyProcedure`
    does not fail a check. The left side is what a passing `.deductive` result claims in
    `CoreVerifierModel`. -/
theorem deductiveClaim_comp_iff (params : Core.Logic.InitEnvWFParams)
    (input : Core.Specification.Analysis.CoreVerifierInput) :
    (∀ procName ∈ input.entryPoints,
        Core.Specification.ProcedureAssertsValidOnTraces.denote params procName input.prog) ↔
      ∀ procName ∈ input.entryPoints,
        CompAssertsValid
          (Core.Logic.DenoteBasedInterp (input.prog.factoryBeforeProcedure procName))
          params procName input.prog :=
  forall₂_congr fun procName _ =>
    procedureAssertsValidOnTraces_denote_comp_iff params procName input.prog

/-! ## Verdicts of deductive verification -/

section Verdict

open Core.Specification.Analysis

/-- The compositional reading of a `valid` verdict about assertion `a`: `MonadicVerdictValid` with
    `cdenote`. -/
@[expose] def CompVerdictValid (I : ConditionInterp.{1, w} Expression)
    (input : CoreVerifierInput) (a : AssertId Expression) : Prop :=
  ∀ e, coreEntries.entries input e → ∀ (wd : I.World) (ω : Oracle Expression Ref),
    wp (cdenote Ref input.prog.findProcByString? .body
        (chkKeep I (fun c => c.label = a.label ∧ c.metadata = a.md) wd) e.procName
        (MAnyConfig.ofConfig (e.proc.body.startConfig e.ρ₀)))
      (fun _ _ => True) EPost.noFail (MState.init ω)

/-- The compositional and the machine readings of a `valid` verdict agree. -/
theorem compVerdictValid_iff (I : ConditionInterp.{1, w} Expression) (input : CoreVerifierInput)
    (a : AssertId Expression) : CompVerdictValid I input a ↔ MonadicVerdictValid I input a := by
  simp only [CompVerdictValid, MonadicVerdictValid, cdenote_eq_denote]

/-- **Both directions** (relational ⇒ compositional and compositional ⇒ relational): a `valid`
    verdict about assertion `a` on the entries of a Core program (`coreEntries`, structured and
    CFG bodies) is correct exactly when its compositional reading holds. -/
theorem verdictCorrect_valid_comp_iff (I : ConditionInterp.{1, w} Expression)
    (input : CoreVerifierInput) (a : AssertId Expression) :
    Strata.Analysis.VerdictCorrect I coreEntries input a .valid ↔ CompVerdictValid I input a :=
  (verdictCorrect_valid_iff I input a).trans (compVerdictValid_iff I input a).symm

end Verdict

end -- public section

end Core.Monadic
