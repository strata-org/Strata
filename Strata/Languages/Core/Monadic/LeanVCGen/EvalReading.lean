/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.DeductiveVerification
public import Strata.Languages.Core.Analysis.DeductiveVerificationProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.Util.RelationsProps

/-! # Reading the conditions of an entry by evaluation and by denotation

Every condition a run from an entry captures is over the entry's runtime factory, which
`ProcEntryEnv` pins to the factory declared before the entry procedure. On conditions over a
factory `F`, `DenoteBasedInterp F` and evaluation agree
(`evalInterp_holds_iff_denoteBasedInterp`), so the two readings of a `valid` verdict agree on
those entries.

Key theorem: `verdictCorrect_valid_evalInterp_iff`.
-/

public section

namespace Core.Specification

open Core Core.Logic Imperative Strata.Logic Imperative.Logic

namespace Analysis

/-- Every event a traced run of `r` emits is over the factory of its start, when every step
    emits events over the factory of its source and preserves that factory. -/
private theorem events_over_of_run {A E F : Type _} {r : A → List E → A → Prop}
    (fac : A → F) (evf : E → F)
    (hr : ∀ a tr b, r a tr b → (∀ e ∈ tr, evf e = fac a) ∧ fac b = fac a)
    {a : A} {tr : List E} {b : A} (h : ReflTransTrace r a tr b) :
    ∀ e ∈ tr, evf e = fac a := by
  induction h with
  | refl => nofun
  | step _ _ _ _ _ hs _ ih =>
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact (hr _ _ _ hs).1 e he
    · exact (ih e he).trans (hr _ _ _ hs).2

/-- A structured step emits events over the factory of its source, when its commands do. -/
private theorem stmtStep_events_over {R : EvalCmdParamE Expression Command (Event Expression)}
    (hR : ∀ fac σ c σ' evs, R fac σ c σ' evs → ∀ e ∈ evs, e.condition.factory = fac)
    {c : Config Expression Command} {tr : Trace Expression} {c' : Config Expression Command}
    (h : StepStmtE Expression R c tr c') :
    (∀ e ∈ tr, e.condition.factory = c.getEnv.factory) ∧ c'.getEnv.factory = c.getEnv.factory := by
  refine ⟨?_, (stepE_preserves_factory h).symm⟩
  induction h with
  | step_cmd hc => exact hR _ _ _ _ _ hc
  | step_seq_inner _ ih => simpa [Config.getEnv] using ih
  | step_block_body _ ih => simpa [Config.getEnv] using ih
  | _ => simp

/-- A CFG step emits events over the factory of its source, when its commands do. -/
private theorem cfgStep_events_over {R : EvalCmdParamE Expression Command (Event Expression)}
    (hR : ∀ fac σ c σ' evs, R fac σ c σ' evs → ∀ e ∈ evs, e.condition.factory = fac)
    {c : CFGConfig String Command Expression} {tr : Trace Expression}
    {c' : CFGConfig String Command Expression} (h : StepCFGE Expression R c tr c') :
    (∀ e ∈ tr, e.condition.factory = c.getEnv.factory) ∧ c'.getEnv.factory = c.getEnv.factory :=
  ⟨by cases h with
    | step_cmd hc => exact hR _ _ _ _ _ hc
    | _ => simp, h.preserves_factory.symm⟩

/-- The assertions and assumptions a call emits for a list of clauses are over the call's
    factory. -/
private theorem assertThenAssumeEvents_over {fac : Expression.Factory} {σ : CoreStore}
    {assertMd assumeMd : MetaData Expression → MetaData Expression}
    {checks : ListMap String (Imperative.Check Expression)} :
    ∀ e ∈ Calls.assertThenAssumeEvents fac σ assertMd assumeMd checks,
      e.condition.factory = fac := by
  intro e he
  obtain ⟨_, _, -, ⟨-, rfl⟩ | rfl⟩ := Calls.mem_assertThenAssumeEvents he <;> rfl

/-- The assumptions a call emits for a list of clauses are over the call's factory. -/
private theorem assumeEvents_over {fac : Expression.Factory} {σ : CoreStore}
    {checks : ListMap String (Imperative.Check Expression)} :
    ∀ e ∈ Calls.assumeEvents fac σ checks, e.condition.factory = fac := by
  intro e he
  simp only [Calls.assumeEvents, List.mem_map] at he
  obtain ⟨_, -, rfl⟩ := he
  rfl

/-- A command, a call included, emits events over the factory it runs under: a call runs its
    callee's body, or reads its contract, under the same factory. -/
private theorem evalCommandE_events_over {π : String → Option Procedure}
    {fac : Expression.Factory} {σ : CoreStore} {c : Command} {σ' : CoreStore}
    {evs : Trace Expression} (h : EvalCommandE π fac σ c σ' evs) :
    ∀ e ∈ evs, e.condition.factory = fac :=
  EvalCmdExtE.induct (motive := fun fac _ _ _ evs _ => ∀ e ∈ evs, e.condition.factory = fac) h
    (fun h => by cases h <;> simp [Event.condition])
    (fun {_ _ _ _ _ _ _ bodyEvents _ fac _} _ _ _ _ _ ih => by
      have hb : ∀ e ∈ bodyEvents, e.condition.factory = fac := by
        rcases ih with ⟨_, _, _, -, -, hrun⟩ | ⟨_, _, _, -, -, hrun⟩
        · exact events_over_of_run _ _
            (fun _ _ _ hs => stmtStep_events_over (fun _ _ _ _ _ h => h.2) hs) hrun
        · exact events_over_of_run _ _
            (fun _ _ _ hs => cfgStep_events_over (fun _ _ _ _ _ h => h.2) hs) hrun
      intro e he
      rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · exact assertThenAssumeEvents_over e he
        · exact hb e he
      · exact assertThenAssumeEvents_over e he)
    (fun _ _ _ _ _ e he => (List.mem_append.1 he).elim (assertThenAssumeEvents_over e)
      (assumeEvents_over e))

/-- Every event a run from an entry of a Core program raises is over the entry's runtime
    factory. -/
private theorem raises_events_over {input : CoreVerifierInput} {w : CoreEntry} {n : Nat}
    {tr : Trace Expression} (h : coreEntries.Raises input w n tr) :
    ∀ e ∈ tr, e.condition.factory = w.ρ₀.factory := by
  simp only [Strata.Logic.ProgramEntries.Raises, coreEntries] at h
  cases hb : w.proc.body with
  | structured ss opq =>
    rw [show coreStart input.prog w = ⟨(input.prog, true), (Core.Logic.EventLang.core
        input.prog.findProcByString?).stmtCfg (Stmt.block "" ss #[]) w.ρ₀⟩ by
      simp [coreStart, hb]] at h
    obtain ⟨_, h⟩ := h
    exact events_over_of_run (·.getEnv.factory) _
      (fun _ _ _ hs => stmtStep_events_over (fun _ _ _ _ _ h => evalCommandE_events_over h) hs)
      (reflTransTrace_iff_reflTransTraceN.2 ⟨n, h⟩)
  | cfg g opq =>
    rw [show coreStart input.prog w = ⟨(input.prog, false), (Core.Logic.EventLang.coreCFG
        input.prog.findProcByString?).stmtCfg g w.ρ₀⟩ by simp [coreStart, hb]] at h
    obtain ⟨_, h⟩ := h
    dsimp only [coreEventLang, Core.Logic.EventLang.coreCFG, EventLang.ReachesWithin,
      EventLang.cfgE] at h
    exact events_over_of_run (·.getEnv.factory) _
      (fun _ _ _ hs => cfgStep_events_over (fun _ _ _ _ _ h => evalCommandE_events_over h) hs)
      (reflTransTrace_iff_reflTransTraceN.2 ⟨n, h⟩)
  | abstract =>
    rw [show coreStart input.prog w = ⟨(input.prog, true), (Core.Logic.EventLang.core
        input.prog.findProcByString?).stmtCfg (Stmt.block "" [] #[]) w.ρ₀⟩ by
      simp [coreStart, hb]] at h
    obtain ⟨_, h⟩ := h
    exact events_over_of_run (·.getEnv.factory) _
      (fun _ _ _ hs => stmtStep_events_over (fun _ _ _ _ _ h => evalCommandE_events_over h) hs)
      (reflTransTrace_iff_reflTransTraceN.2 ⟨n, h⟩)

/-- On a trace over `F`, assertion validity read by evaluation is assertion validity read by
    `DenoteBasedInterp F`. -/
private theorem assertionsValidFromP_iff {F : Lambda.Factory CoreLParams}
    {keep : EventArg Expression → Prop} : ∀ (asm rest : Trace Expression),
    (∀ e ∈ asm ++ rest, e.condition.factory.factory = F) →
    (Trace.AssertionsValidFromP Expression Imperative.BigStep.evalInterp keep asm rest ↔
      Trace.AssertionsValidFromP Expression (DenoteBasedInterp F) keep asm rest)
  | _, [], _ => Iff.rfl
  | asm, .assume c :: rest, hF => by
    simp only [Trace.AssertionsValidFromP]
    exact assertionsValidFromP_iff _ rest (by simpa using hF)
  | asm, .cover c :: rest, hF => by
    simp only [Trace.AssertionsValidFromP]
    exact assertionsValidFromP_iff asm rest fun e he =>
      hF e (List.mem_append.2 ((List.mem_append.1 he).imp_right (List.mem_cons_of_mem _)))
  | asm, .assert c :: rest, hF => by
    simp only [Trace.AssertionsValidFromP]
    have hA : ∀ w, Trace.AssumptionsHold Expression (DenoteBasedInterp F) w asm ↔
        Trace.AssumptionsHold Expression Imperative.BigStep.evalInterp () asm := fun w =>
      forall_congr' fun d => imp_congr_right fun hd =>
        (Core.Logic.evalInterp_holds_iff_denoteBasedInterp w _
          (hF (.assume d) (List.mem_append_left _ hd))).symm
    have hC := fun w =>
      (Core.Logic.evalInterp_holds_iff_denoteBasedInterp w c (hF (.assert c) (by simp))).symm
    refine and_congr ⟨fun h hk w hw => (hC w).2 (h hk () ((hA w).1 hw)),
      fun h hk _ hw => (hC ⟨fun _ => False⟩).1 (h hk _ ((hA _).2 hw))⟩
      (assertionsValidFromP_iff asm rest fun e he =>
        hF e (List.mem_append.2 ((List.mem_append.1 he).imp_right (List.mem_cons_of_mem _))))
  | asm, .check c :: rest, hF => by
    simp only [Trace.AssertionsValidFromP]
    have hA : ∀ w, Trace.AssumptionsHold Expression (DenoteBasedInterp F) w asm ↔
        Trace.AssumptionsHold Expression Imperative.BigStep.evalInterp () asm := fun w =>
      forall_congr' fun d => imp_congr_right fun hd =>
        (Core.Logic.evalInterp_holds_iff_denoteBasedInterp w _
          (hF (.assume d) (List.mem_append_left _ hd))).symm
    have hC := fun w =>
      (Core.Logic.evalInterp_holds_iff_denoteBasedInterp w c (hF (.check c) (by simp))).symm
    refine and_congr ⟨fun h hk w hw => (hC w).2 (h hk () ((hA w).1 hw)),
      fun h hk _ hw => (hC ⟨fun _ => False⟩).1 (h hk _ ((hA _).2 hw))⟩
      (assertionsValidFromP_iff asm rest fun e he =>
        hF e (List.mem_append.2 ((List.mem_append.1 he).imp_right (List.mem_cons_of_mem _))))

/-- **Both directions**: on the entries of `coreEntries` for the procedure `n` of `p`, the
    verdict `valid` about `a` read by evaluation (`Imperative.BigStep.evalInterp`) is correct
    exactly when it is correct read by denotation over the factory `p` declares before `n`
    (`DenoteBasedInterp (p.factoryBeforeProcedure n)`). -/
theorem verdictCorrect_valid_evalInterp_iff (p : Program) (n : String)
    (a : Imperative.AssertId Expression) :
    Strata.Analysis.VerdictCorrect Imperative.BigStep.evalInterp coreEntries ⟨[n], p⟩ a .valid ↔
      Strata.Analysis.VerdictCorrect (DenoteBasedInterp (p.factoryBeforeProcedure n))
        coreEntries ⟨[n], p⟩ a .valid := by
  have key : ∀ w, coreEntries.entries ⟨[n], p⟩ w → ∀ m tr, coreEntries.Raises ⟨[n], p⟩ w m tr →
      (Trace.AssertionValid Expression Imperative.BigStep.evalInterp a tr ↔
        Trace.AssertionValid Expression (DenoteBasedInterp (p.factoryBeforeProcedure n)) a tr) := by
    rintro w ⟨hn, -, -, -, -, hF⟩ m tr hr
    obtain rfl : w.procName = n := List.mem_singleton.1 hn
    exact assertionsValidFromP_iff [] tr fun e he =>
      (congrArg (·.factory) (raises_events_over hr e he)).trans hF
  exact ⟨fun h w hw m tr hr => (key w hw m tr hr).1 (h w hw m tr hr),
    fun h w hw m tr hr => (key w hw m tr hr).2 (h w hw m tr hr)⟩

end Analysis

end Core.Specification

end -- public section
