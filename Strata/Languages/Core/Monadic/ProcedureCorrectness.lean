/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.Equiv
public import Strata.Languages.Core.Analysis.DeductiveVerification
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.DL.Imperative.StmtSemanticsProps

/-! # Core procedure correctness through the monadic semantics

Core's trace-based procedure correctness (`ProcedureAssertsValidOnTraces`) is the partial
correctness `noFail` reading of `verifyProcedure`, in every world and for every oracle
(`MonadicAssertsValid`): no run of the body, and no check of the postconditions after a finished
run, fails a check before every other rejected check.

A `valid` verdict of deductive verification about an assertion `a`, on the entries of a Core
program (`coreEntries`, with structured and CFG bodies), is correct exactly when, from every
entry, in every world and for every oracle, the monadic run of the entry procedure's body with
the checks for `a` does not fail a check (`MonadicVerdictValid`, `verdictCorrect_valid_iff`).

Key definitions: `MonadicAssertsValid`, `MonadicVerdictValid`. Key theorems:
`procedureAssertsValidOnTraces_iff`, `procedureAssertsValidOnTraces_denote_iff`,
`deductiveClaim_iff`, `verdictCorrect_valid_iff`.
-/

namespace Core.Monadic

open Imperative hiding CallMode
open Imperative.Monadic Strata.Semantics.Monadic Strata.Logic

public section

universe w

/-- The monadic reading of a procedure's correctness: the procedure is structured, and from every
    entry environment, in every world `w` and for every oracle, the run of `verifyProcedure`
    with the checks of `w` does not fail a check. `EPost.noFail` refuses only `failed` exits, so
    a run that gets stuck, is blocked or diverges satisfies it: the reading says that no reached
    assertion is rejected by `chkOf I w` before every other rejected check, not that every
    assertion is reached or that the run finishes. The run is in body mode, where the events of a
    callee are delivered only when it returns, so a failing check inside a callee that does not
    return is not observed. -/
@[expose] def MonadicAssertsValid (I : ConditionInterp.{1, w} Expression)
    (params : Core.Logic.InitEnvWFParams) (name : String) (p : Program) : Prop :=
  (∃ proc ss opq, p.findProcByString? name = some proc ∧ proc.body = .structured ss opq) ∧
  ∀ proc, p.findProcByString? name = some proc →
    ∀ (w : I.World) (ρ₀ : Imperative.Env Expression) (ω : Oracle Expression Ref),
      Core.Specification.ProcEntryEnv params name p proc ρ₀ →
      wp (verifyProcedure p .body (chkOf I w) name ρ₀) (fun _ _ => True) EPost.noFail
        (MState.init ω)

section Lemmas

section Generic

variable {P : PureExpr} {CmdT : Type} {chk : Event P → Bool}

/-- A traced run of any step relation whose first rejected check is an assertion has a prefix
    whose checks pass, followed by a step whose first rejected check is that assertion. -/
private theorem failed_parts_rel {α : Type _} {r : α → Trace P → α → Prop} {c c' : α}
    {T : Trace P} (h : ReflTransTrace r c T c') (hfra : FirstRejectIsAssert chk T) :
    ∃ tr c₂ pre e post c₃, ReflTransTrace r c tr c₂ ∧ ChecksPass chk tr ∧
      r c₂ (pre ++ e :: post) c₃ ∧ ChecksPass chk pre ∧ e.isAssertion = true ∧
      chk e = false := by
  induction h with
  | refl => obtain ⟨_ | _, _, _, h, -⟩ := hfra <;> cases h
  | step x evs y rest z hs _ ih =>
    rcases FirstRejectIsAssert.append hfra with ⟨pre, e, post, rfl, hp, hae, ha⟩ | ⟨hpe, hfr⟩
    · exact ⟨[], x, pre, e, post, y, .refl _, nofun, hs, hp, hae, ha⟩
    · obtain ⟨tr, c₂, pre, e, post, c₃, hr, hp, hst, hpre, hae, ha⟩ := ih hfr
      exact ⟨evs ++ tr, c₂, pre, e, post, c₃, .step _ _ _ _ _ hs hr, ChecksPass.append.2 ⟨hpe, hp⟩,
        hst, hpre, hae, ha⟩

/-- A run observed as failing ended with a rejected check. -/
private theorem ofRun_failed {r : Option (Except (Exit PEmpty (Event Expression))
    (Outcome Expression Ref) × MState Expression Ref)} {T : Trace Expression}
    (h : Obs.ofRun r = .failed T) : ∃ c s, r = some (.error (.failed c), s) := by
  rcases r with _ | ⟨(e | _ | _ | _) | (_ | _), s⟩ <;>
    first | (cases h; done) | exact ⟨_, _, rfl⟩ | exact nomatch e

/-- A run observed as ending normally in `ρ` with trace `T` returned such an outcome. -/
private theorem ofRun_normal {r : Option (Except (Exit PEmpty (Event Expression))
    (Outcome Expression Ref) × MState Expression Ref)} {ρ : Imperative.Env Expression}
    {T : Trace Expression} (h : Obs.ofRun r = .normal ρ T) :
    ∃ ρm s, r = some (.ok (.normal ρm), s) ∧ ρm.toEnv = ρ ∧ s.trace = T := by
  rcases r with _ | ⟨(e | _ | _ | _) | (_ | _), s⟩ <;>
    first | (cases h; done) | exact nomatch e | (cases h; exact ⟨_, _, rfl, rfl, rfl⟩)

/-- A run observed as exiting with `l` in `ρ` with trace `T` returned such an outcome. -/
private theorem ofRun_exiting {r : Option (Except (Exit PEmpty (Event Expression))
    (Outcome Expression Ref) × MState Expression Ref)} {l : String} {ρ : Imperative.Env Expression}
    {T : Trace Expression} (h : Obs.ofRun r = .exiting l ρ T) :
    ∃ ρm s, r = some (.ok (.exiting l ρm), s) ∧ ρm.toEnv = ρ ∧ s.trace = T := by
  rcases r with _ | ⟨(e | _ | _ | _) | (_ | _), s⟩ <;>
    first | (cases h; done) | exact nomatch e | (cases h; exact ⟨_, _, rfl, rfl, rfl⟩)

end Generic

variable {chk : Event Expression → Bool} {p : Program} {name : String} {proc : Procedure}
  {ss : List Statement} {opq : Bool}
  {ρ₀ : Imperative.Env Expression} {s : MState Expression Ref}

/-- The run of `verifyProcedure` for a structured procedure: the body's run, then the check of
    its postconditions at the body's final environment. -/
private theorem verifyProcedure_eq (hf : p.findProcByString? name = some proc)
    (hb : proc.body = .structured ss opq) :
    verifyProcedure p .body chk name ρ₀ s =
      match denote Ref p.findProcByString? .body chk name
          (MAnyConfig.ofConfig (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀))) s with
      | none => none
      | some (.error e, s') => some (.error e, s')
      | some (.ok r, s') =>
        match commit Ref chk (Core.Specification.postconditionAsserts proc r.env.toEnv) s' with
        | none => none
        | some (.error e, s'') => some (.error e, s'')
        | some (.ok _, s'') => some (.ok r, s'') := by
  simp only [verifyProcedure, hf, hb, Body.startConfig, Body.finalEnv, M.bind_apply]
  rcases denote Ref p.findProcByString? .body chk name _ s with _ | ⟨_ | r, s'⟩
  · rfl
  · rfl
  · dsimp only
    rcases commit Ref chk _ s' with _ | ⟨_ | _, s''⟩ <;> rfl

/-- `verifyProcedure` fails when the body's run fails. -/
private theorem verify_fail_of_body (hf : p.findProcByString? name = some proc)
    (hb : proc.body = .structured ss opq) {c : Event Expression} {s' : MState Expression Ref}
    (hd : denote Ref p.findProcByString? .body chk name
      (MAnyConfig.ofConfig (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀))) s = some (.error (.failed c),
          s')) :
    ¬ wp (verifyProcedure p .body chk name ρ₀) (fun _ _ => True) EPost.noFail s := by
  simp only [wp, verifyProcedure_eq hf hb, hd, EPost.noFail, EPost.partial]
  exact fun h => h ⟨c, rfl⟩

/-- `verifyProcedure` fails when the body's run finishes and the check of its postconditions
    fails. -/
private theorem verify_fail_of_post (hf : p.findProcByString? name = some proc)
    (hb : proc.body = .structured ss opq) {r : Outcome Expression Ref} {c : Event Expression}
    {s' s'' : MState Expression Ref}
    (hd : denote Ref p.findProcByString? .body chk name
      (MAnyConfig.ofConfig (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀))) s = some (.ok r, s'))
    (hc : commit Ref chk (Core.Specification.postconditionAsserts proc r.env.toEnv) s' =
      some (.error (.failed c), s'')) :
    ¬ wp (verifyProcedure p .body chk name ρ₀) (fun _ _ => True) EPost.noFail s := by
  simp only [wp, verifyProcedure_eq hf hb, hd, hc, EPost.noFail, EPost.partial]
  exact fun h => h ⟨c, rfl⟩

/-- When `verifyProcedure` fails, the body's run fails, or it finishes and the check of its
    postconditions fails. -/
private theorem verify_fail_cases (hf : p.findProcByString? name = some proc)
    (hb : proc.body = .structured ss opq)
    (h : ¬ wp (verifyProcedure p .body chk name ρ₀) (fun _ _ => True) EPost.noFail s) :
    (∃ c s', denote Ref p.findProcByString? .body chk name
      (MAnyConfig.ofConfig (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀))) s = some (.error (.failed c),
          s')) ∨
    ∃ r s' c s'', denote Ref p.findProcByString? .body chk name
      (MAnyConfig.ofConfig (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀))) s = some (.ok r, s') ∧
      commit Ref chk (Core.Specification.postconditionAsserts proc r.env.toEnv) s' =
        some (.error (.failed c), s'') := by
  unfold wp at h
  rw [verifyProcedure_eq hf hb] at h
  cases hd : denote Ref p.findProcByString? .body chk name
      (MAnyConfig.ofConfig (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀))) s with
  | none => rw [hd] at h; exact (h trivial).elim
  | some x =>
    rw [hd] at h
    obtain ⟨e | r, s'⟩ := x
    · cases e with
      | failed c => exact .inl ⟨c, s', rfl⟩
      | _ => exact (h (by simp [EPost.noFail, EPost.partial])).elim
    · cases hc : commit Ref chk (Core.Specification.postconditionAsserts proc r.env.toEnv) s' with
      | none => simp only [hc] at h; exact (h trivial).elim
      | some y =>
        simp only [hc] at h
        obtain ⟨e | _, s''⟩ := y
        · cases e with
          | failed c => exact .inr ⟨r, s', c, s'', rfl, hc⟩
          | _ => exact (h (by simp [EPost.noFail, EPost.partial])).elim
        · exact (h trivial).elim

end Lemmas

/-- **Both directions**: Core's trace-based procedure correctness is the monadic partial-correctness
    `noFail` reading of `verifyProcedure`, for every world and every oracle. -/
theorem procedureAssertsValidOnTraces_iff (I : ConditionInterp.{1, w} Expression)
    (params : Core.Logic.InitEnvWFParams) (name : String) (p : Program) :
    Core.Specification.ProcedureAssertsValidOnTraces I params name p ↔
      MonadicAssertsValid I params name p := by
  constructor
  · intro h
    have h0 := h.assertsValid ⟨"", #[]⟩
    unfold Core.Specification.AssertValidOnTracesInProcedure
      Core.Specification.AssertSpecInProcedure at h0
    obtain ⟨proc, ss, opq, hf, hb, -⟩ := h0
    refine ⟨⟨proc, ss, opq, hf, hb⟩, fun proc' hf' w ρ₀ ω hent => ?_⟩
    obtain rfl : proc = proc' := Option.some.inj (hf.symm.trans hf')
    have hwf : WellFormedSemanticEvalVar (P := Expression) ρ₀.factory := hent.1.var
    have hvalid : ∀ cfg T, ReflTransTrace (StepStmtE Expression (EvalCmdExtE p.findProcByString?))
        (.stmt (Stmt.block "" ss #[]) ρ₀) T cfg → ¬ FirstRejectIsAssert (chkOf I w) T :=
      fun cfg T hr => (assertionsValid_iff_noRejectedAssert I T).1
        (Trace.AssertionsValid.of_all_assertionValid I fun a => by
          have h1 := h.assertsValid a
          unfold Core.Specification.AssertValidOnTracesInProcedure
            Core.Specification.AssertSpecInProcedure at h1
          obtain ⟨proc₁, ss₁, opq₁, hf₁, hb₁, hv⟩ := h1
          obtain rfl : proc = proc₁ := Option.some.inj (hf.symm.trans hf₁)
          obtain rfl : ss = ss₁ := (Body.structured.inj (hb.symm.trans hb₁)).1
          exact hv ρ₀ cfg T hent hr) w
    refine Classical.byContradiction fun hn => ?_
    have hs := denote_sound p.findProcByString? .body (chkOf I w) name ω
      (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀)) hwf
    rcases verify_fail_cases hf hb hn with ⟨c, s', hd⟩ | ⟨r, s', c, s'', hd, hc⟩
    · rw [hd] at hs
      simp only [Obs.ofRun] at hs
      generalize s'.trace = T at hs
      cases hs with
      | @failed tr pre post _ _ a hrun hp hst hpre ha =>
        obtain ⟨cfg, -, hr⟩ := starAnyE_stmt (ReflTransTrace.trans _ hrun (rtt_single hst))
        exact hvalid _ _ hr ⟨tr ++ pre, .assert a, post, by simp, ChecksPass.append.2 ⟨hp, hpre⟩,
          rfl, ha⟩
      | @failedCheck tr pre post _ _ a hrun hp hst hpre ha =>
        obtain ⟨cfg, -, hr⟩ := starAnyE_stmt (ReflTransTrace.trans _ hrun (rtt_single hst))
        exact hvalid _ _ hr ⟨tr ++ pre, .check a, post, by simp, ChecksPass.append.2 ⟨hp, hpre⟩,
          rfl, ha⟩
    · have hcr := commit_res (chkOf I w)
        (Core.Specification.postconditionAsserts proc r.env.toEnv) s'
      rw [hc] at hcr
      obtain ⟨pre, post, ev, heq, hpre, hasn, ha, -⟩ := hcr
      have hcon : ∀ T ρ', ChecksPass (chkOf I w) T →
          (Core.Logic.EventLang.coreBlock p.findProcByString?).TerminatesAt
            [Stmt.block "" ss #[]] ρ₀ T ρ' → r.env.toEnv = ρ' → False := fun T ρ' hp ht hρ => by
        have hv := (assertionsValid_iff_noRejectedAssert I _).1
          (h.contract proc ss opq hf hb ρ₀ ρ' T hent ht) w
        subst hρ
        exact hv ⟨T ++ pre, ev, post, by rw [heq, List.append_assoc],
          ChecksPass.append.2 ⟨hp, hpre⟩, hasn, ha⟩
      rw [hd] at hs
      cases r with
      | normal ρm =>
        simp only [Obs.ofRun] at hs
        generalize s'.trace = T at hs
        cases hs with
        | normal hrun hterm hp =>
          obtain ⟨c', rfl, hr⟩ := starAnyE_stmt hrun
          rcases c' with _ | _ | ρ' | _ | _ | _ <;> simp only [AnyConfig.TerminalAt] at hterm
          subst hterm
          exact hcon _ _ hp (.inl ((stmts_single_terminalE _).2 hr)) rfl
      | exiting l ρm =>
        simp only [Obs.ofRun] at hs
        generalize s'.trace = T at hs
        cases hs with
        | exiting hrun hp =>
          obtain ⟨c', hc', hr⟩ := starAnyE_stmt hrun
          cases hc'
          exact hcon _ _ hp (.inr ⟨l, (stmts_single_exitingE _).2 hr⟩) rfl
  · intro hm
    unfold MonadicAssertsValid at hm
    obtain ⟨⟨proc, ss, opq, hf, hb⟩, h⟩ := hm
    have key : ∀ ρ₀, Core.Specification.ProcEntryEnv params name p proc ρ₀ → ∀ cfg T,
        ReflTransTrace (StepStmtE Expression (EvalCmdExtE p.findProcByString?))
          (.stmt (Stmt.block "" ss #[]) ρ₀) T cfg → ∀ w, ¬ FirstRejectIsAssert (chkOf I w) T := by
      intro ρ₀ hent cfg T hr w hfra
      obtain ⟨tr, c₂, pre, e, post, c₃, hrun, hp, hst, hpre, hae, ha⟩ := failed_parts_rel hr hfra
      cases e <;> simp only [Event.isAssertion, Bool.false_eq_true] at hae
      · obtain ⟨ω, hω⟩ := denote_complete p.findProcByString? .body (chkOf I w) name
          (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀)) _ hent.1.var
          (.failed (stmtRun_lift hrun) hp (.stmt hst) hpre ha)
        obtain ⟨c, s, hd⟩ := ofRun_failed hω
        exact verify_fail_of_body hf hb hd (h proc hf w ρ₀ ω hent)
      · obtain ⟨ω, hω⟩ := denote_complete p.findProcByString? .body (chkOf I w) name
          (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀)) _ hent.1.var
          (.failedCheck (stmtRun_lift hrun) hp (.stmt hst) hpre ha)
        obtain ⟨c, s, hd⟩ := ofRun_failed hω
        exact verify_fail_of_body hf hb hd (h proc hf w ρ₀ ω hent)
    refine ⟨⟨proc, hf⟩, fun a => ⟨proc, ss, opq, hf, hb, fun ρ₀ cfg T hent hr =>
      Trace.AssertionValid.of_assertionsValid I a
        ((assertionsValid_iff_noRejectedAssert I T).2 (key ρ₀ hent cfg T hr))⟩, ?_⟩
    intro proc' ss' opq' hf' hb' ρ₀ ρ' T hent hterm
    obtain rfl : proc = proc' := Option.some.inj (hf.symm.trans hf')
    obtain rfl : ss = ss' := (Body.structured.inj (hb.symm.trans hb')).1
    refine (assertionsValid_iff_noRejectedAssert I _).2 fun w hfra => ?_
    rcases FirstRejectIsAssert.append hfra with hT | ⟨hp, pre, a, post, heq, hpre, hae, ha⟩
    · rcases hterm with hr | ⟨l, hr⟩
      · exact key ρ₀ hent _ T ((stmts_single_terminalE _).1 hr) w hT
      · exact key ρ₀ hent _ T ((stmts_single_exitingE _).1 hr) w hT
    · have hcf : ∀ s : MState Expression Ref, ∃ c s'',
          commit Ref (chkOf I w) (pre ++ a :: post) s = some (.error (.failed c), s'') := by
        intro s
        cases a <;> simp only [Event.isAssertion, Bool.false_eq_true] at hae
        · exact ⟨_, _, commit_failed _ hpre ha s⟩
        · exact ⟨_, _, commit_failedCheck _ hpre ha s⟩
      have hpost : ∀ (r : Outcome Expression Ref) (s : MState Expression Ref)
          (ω : Oracle Expression Ref),
          denote Ref p.findProcByString? .body (chkOf I w) name
            (MAnyConfig.ofConfig (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀))) (MState.init ω) =
            some (.ok r, s) → r.env.toEnv = ρ' → False := fun r s ω hd hρ => by
        obtain ⟨c, s'', hcs⟩ := hcf s
        exact verify_fail_of_post hf hb hd (by rw [hρ, heq]; exact hcs) (h proc hf w ρ₀ ω hent)
      rcases hterm with hr | ⟨l, hr⟩
      · obtain ⟨ω, hω⟩ := denote_complete p.findProcByString? .body (chkOf I w) name
          (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀)) _ hent.1.var
          (.normal (stmtRun_lift ((stmts_single_terminalE _).1 hr)) rfl hp)
        obtain ⟨ρm, s, hd, hρ, -⟩ := ofRun_normal hω
        exact hpost _ s ω hd hρ
      · obtain ⟨ω, hω⟩ := denote_complete p.findProcByString? .body (chkOf I w) name
          (.stmt (.stmt (Stmt.block "" ss #[]) ρ₀)) _ hent.1.var
          (.exiting (stmtRun_lift ((stmts_single_exitingE _).1 hr)) hp)
        obtain ⟨ρm, s, hd, hρ, -⟩ := ofRun_exiting hω
        exact hpost _ s ω hd hρ

/-- **Both directions**, conditions read by denotation (the `.deductive` claim of one procedure). -/
theorem procedureAssertsValidOnTraces_denote_iff (params : Core.Logic.InitEnvWFParams)
    (name : String)
    (p : Program) :
    Core.Specification.ProcedureAssertsValidOnTraces.denote params name p ↔
      MonadicAssertsValid (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure name))
        params name p :=
  procedureAssertsValidOnTraces_iff _ params name p

/-- **Both directions** (trace-based ⇒ monadic and monadic ⇒ trace-based): every entry point of
    `input` is correct on event traces, with conditions read by denotation over the factory
    visible before it, exactly when every entry point has a structured body and, from every entry
    environment, in every world and for every oracle, its run of `verifyProcedure` does not fail
    a check. The left side is what a passing `.deductive` result claims in `CoreVerifierModel`. -/
theorem deductiveClaim_iff (params : Core.Logic.InitEnvWFParams)
    (input : Core.Specification.Analysis.CoreVerifierInput) :
    (∀ procName ∈ input.entryPoints,
        Core.Specification.ProcedureAssertsValidOnTraces.denote params procName input.prog) ↔
      ∀ procName ∈ input.entryPoints,
        MonadicAssertsValid
          (Core.Logic.DenoteBasedInterp (input.prog.factoryBeforeProcedure procName))
          params procName input.prog :=
  forall₂_congr fun procName _ =>
    procedureAssertsValidOnTraces_denote_iff params procName input.prog

/-! ## Verdicts of deductive verification -/

section Verdict

open Core.Specification.Analysis

/-- The `noFail` reading of a run fails exactly when the run fails a check. -/
private theorem not_wp_noFail_iff
    {x : M (MState Expression Ref) PEmpty.{2} (Event Expression) (Outcome Expression Ref)}
    {s : MState Expression Ref} :
    ¬ wp x (fun _ _ => True) EPost.noFail s ↔ ∃ c s', x s = some (.error (.failed c), s') := by
  unfold wp
  rcases x s with _ | ⟨(e | c | _ | _) | r, s'⟩
  · simp [EPost.noFail, EPost.partial]
  · exact nomatch e
  · simp [EPost.noFail, EPost.partial]
  · simp [EPost.noFail, EPost.partial]
  · simp [EPost.noFail, EPost.partial]
  · simp

/-- Some bounded run from an entry of a Core program raises `trace` exactly when a run of either
    kind from the configuration the entry procedure's body, structured or CFG, starts in raises
    it. -/
private theorem raises_iff (input : CoreVerifierInput) (e : CoreEntry) (trace : Trace Expression) :
    (∃ n, coreEntries.Raises input e n trace) ↔
      ∃ c, ReflTransTrace (StepAnyE (EvalCmdExtE input.prog.findProcByString?))
        (e.proc.body.startConfig e.ρ₀) trace c := by
  show (∃ n cfg, (coreEventLang (coreStart input.prog e).1).ReachesWithin n
    (coreStart input.prog e).2 trace cfg) ↔ _
  cases hb : e.proc.body with
  | structured ss opq =>
    rw [show coreStart input.prog e = ⟨(input.prog, true), (Core.Logic.EventLang.core
        input.prog.findProcByString?).stmtCfg (Stmt.block "" ss #[]) e.ρ₀⟩ by
      simp [coreStart, hb]]
    simp only [Body.startConfig]
    constructor
    · rintro ⟨n, cfg, h⟩
      exact ⟨.stmt cfg, stmtRun_lift (reflTransTrace_iff_reflTransTraceN.2 ⟨n, h⟩)⟩
    · rintro ⟨c, h⟩
      obtain ⟨c', rfl, hr⟩ := starAnyE_stmt h
      obtain ⟨n, hn⟩ := reflTransTrace_iff_reflTransTraceN.1 hr
      exact ⟨n, c', hn⟩
  | cfg g opq =>
    rw [show coreStart input.prog e = ⟨(input.prog, false), (Core.Logic.EventLang.coreCFG
        input.prog.findProcByString?).stmtCfg g e.ρ₀⟩ by
      simp [coreStart, hb]]
    simp only [Body.startConfig]
    constructor
    · rintro ⟨n, cfg, h⟩
      exact ⟨.cfg cfg, cfgRun_lift (reflTransTrace_iff_reflTransTraceN.2 ⟨n, h⟩)⟩
    · rintro ⟨c, h⟩
      obtain ⟨c', rfl, hr⟩ := starAnyE_cfg h
      obtain ⟨n, hn⟩ := reflTransTrace_iff_reflTransTraceN.1 hr
      exact ⟨n, c', hn⟩
  | abstract =>
    rw [show coreStart input.prog e = ⟨(input.prog, true), (Core.Logic.EventLang.core
        input.prog.findProcByString?).stmtCfg (Stmt.block "" [] #[]) e.ρ₀⟩ by
      simp [coreStart, hb]]
    simp only [Body.startConfig]
    constructor
    · rintro ⟨n, cfg, h⟩
      exact ⟨.stmt cfg, stmtRun_lift (reflTransTrace_iff_reflTransTraceN.2 ⟨n, h⟩)⟩
    · rintro ⟨c, h⟩
      obtain ⟨c', rfl, hr⟩ := starAnyE_stmt h
      obtain ⟨n, hn⟩ := reflTransTrace_iff_reflTransTraceN.1 hr
      exact ⟨n, c', hn⟩

/-- The monadic reading of a `valid` verdict about assertion `a`: from every entry of the
    program, in every world `w` and for every oracle, the body-mode run of the entry procedure's
    body, structured or CFG, with the checks of `w` for the occurrences of `a` (`chkKeep`), does
    not fail a check. As for `MonadicAssertsValid`, a run that gets stuck, is blocked or
    diverges satisfies `EPost.noFail`, so the reading says that no reached occurrence of `a` is
    rejected, not that every occurrence is reached. The run is in body mode, where the events of
    a callee are delivered only when it returns, so a failing check inside a callee that does not
    return is not observed. -/
@[expose] def MonadicVerdictValid (I : ConditionInterp.{1, w} Expression)
    (input : CoreVerifierInput) (a : AssertId Expression) : Prop :=
  ∀ e, coreEntries.entries input e → ∀ (wd : I.World) (ω : Oracle Expression Ref),
    wp (denote Ref input.prog.findProcByString? .body
        (chkKeep I (fun c => c.label = a.label ∧ c.metadata = a.md) wd) e.procName
        (MAnyConfig.ofConfig (e.proc.body.startConfig e.ρ₀)))
      (fun _ _ => True) EPost.noFail (MState.init ω)

/-- **Both directions**: a `valid` verdict about assertion `a` on the entries of a Core program
    (`coreEntries`, whose CFG bodies run in `EventLang.coreCFG` and structured bodies in
    `EventLang.core`) is correct exactly when its monadic reading holds. -/
theorem verdictCorrect_valid_iff (I : ConditionInterp.{1, w} Expression)
    (input : CoreVerifierInput) (a : AssertId Expression) :
    Strata.Analysis.VerdictCorrect I coreEntries input a .valid ↔
      MonadicVerdictValid I input a := by
  have hwf : ∀ e, coreEntries.entries input e → WellFormedSemanticEvalVar (P := Expression)
      (e.proc.body.startConfig e.ρ₀).getEnv.factory := fun e he => by
    obtain ⟨-, -, params, hent⟩ := he
    cases e.proc.body <;> exact hent.1.var
  constructor
  · intro h e he wd ω
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨c, s', hd⟩ := not_wp_noFail_iff.1 hn
    have hs := denote_sound input.prog.findProcByString? .body
      (chkKeep I (fun c => c.label = a.label ∧ c.metadata = a.md) wd) e.procName ω
      (e.proc.body.startConfig e.ρ₀) (hwf e he)
    rw [hd] at hs
    simp only [Obs.ofRun] at hs
    generalize s'.trace = T at hs
    cases hs with
    | @failed tr pre post _ _ a' hrun hp hst hpre ha =>
      obtain ⟨n, hn⟩ := (raises_iff input e _).2 ⟨_, ReflTransTrace.trans _ hrun (rtt_single hst)⟩
      exact (assertionValid_iff_noRejectedAssert I a _).1 (h e he n _ hn) wd
        ⟨tr ++ pre, .assert a', post, by simp, ChecksPass.append.2 ⟨hp, hpre⟩, rfl, ha⟩
    | @failedCheck tr pre post _ _ a' hrun hp hst hpre ha =>
      obtain ⟨n, hn⟩ := (raises_iff input e _).2 ⟨_, ReflTransTrace.trans _ hrun (rtt_single hst)⟩
      exact (assertionValid_iff_noRejectedAssert I a _).1 (h e he n _ hn) wd
        ⟨tr ++ pre, .check a', post, by simp, ChecksPass.append.2 ⟨hp, hpre⟩, rfl, ha⟩
  · intro hm e he n trace hr
    refine (assertionValid_iff_noRejectedAssert I a trace).2 fun wd hfra => ?_
    obtain ⟨c, hc⟩ := (raises_iff input e trace).1 ⟨n, hr⟩
    obtain ⟨tr, c₂, pre, a', post, c₃, hrun, hp, hst, hpre, hae, ha⟩ := failed_parts_rel hc hfra
    cases a' <;> simp only [Event.isAssertion, Bool.false_eq_true] at hae
    · obtain ⟨ω, hω⟩ := denote_complete input.prog.findProcByString? .body _ e.procName _ _
        (hwf e he) (.failed hrun hp hst hpre ha)
      obtain ⟨c', s, hd⟩ := ofRun_failed hω
      exact not_wp_noFail_iff.2 ⟨c', s, hd⟩ (hm e he wd ω)
    · obtain ⟨ω, hω⟩ := denote_complete input.prog.findProcByString? .body _ e.procName _ _
        (hwf e he) (.failedCheck hrun hp hst hpre ha)
      obtain ⟨c', s, hd⟩ := ofRun_failed hω
      exact not_wp_noFail_iff.2 ⟨c', s, hd⟩ (hm e he wd ω)

end Verdict

end -- public section

end Core.Monadic
