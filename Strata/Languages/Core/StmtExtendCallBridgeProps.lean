/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Statement
public import Strata.Languages.Core.Logic.LangDefProps
public import Strata.DL.Imperative.StmtExtendCallBridgeProps
public import Strata.DL.Imperative.Logic.Termination
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps

/-! # Core-specific residue of the call-free bridge

The generic call-free bridge between extended (`CmdExt P`) and base (`Cmd P`)
Imperative syntax, and all of its command-generic properties, live in
`Strata.DL.Imperative.StmtExtendCallBridge(Props)`.  Core specializes that bridge
at its expression type `Expression` (so `CmdExt Expression = Command`) simply by
using the generic `embed*` / `project*` API.

This module keeps only what is genuinely Core-specific — the facts that mention a
concrete call predicate or Core's init-environment well-formedness, and cannot be
stated at the generic layer:

* projection succeeds exactly on the call-free fragment, phrased with Core's
  `Statement.isNotCall` / `Statements.noCalls`; and
* Core `BlockInitEnvWF` transports across projection and embedding
  (`Core.Logic`), phrased with `InitEnvWFParams` and both the Core and generic
  `BlockInitEnvWF`; and
* through the embedding, the runs of a call-free Core statement list are runs over base
  commands, so every event they emit is captured under the entry's factory
  (`Core.Logic.coreBlock_events_factory`, `coreBlock_terminatesAt_events_factory`) and a
  completed run keeps the entry's factory and its defined bindings
  (`Core.Logic.coreBlock_terminatesAt_env`).

It also proves the same for one command with calls: every event an `EvalCommandE` step emits
is captured under the factory it runs with (`Core.Logic.evalCommandE_events_factory`), and every
event a run of a Core CFG emits under the factory the run starts with
(`Core.Logic.cfgRun_events_factory`).

Everything else (inversion, round trips, injectivity, analysis commutation, and
the native event-step/star correspondence) is reused from the generic module. -/

public section

namespace Core

open Imperative

/-! ## Projection succeeds exactly on the call-free fragment

These are the only bridge facts that mention Core's concrete call predicates
`Statement.isNotCall` / `Statements.noCalls`, so they stay Core-side. -/

mutual
/-- A Core statement all of whose substatements are non-calls projects
successfully to a base statement. -/
theorem projectStmt_some_of_allSubstmts {s : Statement}
    (h : Imperative.Stmt.allSubstmts Statement.isNotCall s = true) :
    ∃ b, projectStmt s = some b := by
  cases s with
  | cmd c =>
      cases c with
      | cmd cc => exact ⟨.cmd cc, by simp [projectStmt, projectCommand]⟩
      | call pn _ as md => simp [Stmt.allSubstmts, Statement.isNotCall] at h
  | block label ss md =>
      simp only [Stmt.allSubstmts, Statement.isNotCall, Bool.true_and] at h
      obtain ⟨bs, hbs⟩ := projectStmts_some_of_allSubstmts h
      exact ⟨.block label bs md, by simp [projectStmt, hbs]⟩
  | ite cond tss ess md =>
      simp only [Stmt.allSubstmts, Statement.isNotCall, Bool.true_and, Bool.and_eq_true] at h
      obtain ⟨tbs, htbs⟩ := projectStmts_some_of_allSubstmts h.1
      obtain ⟨ebs, hebs⟩ := projectStmts_some_of_allSubstmts h.2
      exact ⟨.ite cond tbs ebs md, by simp [projectStmt, htbs, hebs]⟩
  | loop guard measure invariant body md =>
      simp only [Stmt.allSubstmts, Statement.isNotCall, Bool.true_and] at h
      obtain ⟨bbs, hbbs⟩ := projectStmts_some_of_allSubstmts h
      exact ⟨.loop guard measure invariant bbs md, by simp [projectStmt, hbbs]⟩
  | exit label md => exact ⟨.exit label md, by simp [projectStmt]⟩
  | typeDecl tc md => exact ⟨.typeDecl tc md, by simp [projectStmt]⟩

/-- A Core statement list all of whose substatements are non-calls projects
successfully to base statements. -/
theorem projectStmts_some_of_allSubstmts {ss : Statements}
    (h : Imperative.Block.allSubstmts Statement.isNotCall ss = true) :
    ∃ bs, projectStmts ss = some bs := by
  cases ss with
  | nil => exact ⟨[], by simp [projectStmts]⟩
  | cons s rest =>
      simp only [Block.allSubstmts, Bool.and_eq_true] at h
      obtain ⟨b, hb⟩ := projectStmt_some_of_allSubstmts h.1
      obtain ⟨bs, hbs⟩ := projectStmts_some_of_allSubstmts h.2
      exact ⟨b :: bs, by simp [projectStmts, hb, hbs]⟩
end

/-- A call-free list of Core statements is the embedding of its projection:
    projection succeeds and re-embeds to the original. -/
theorem noCalls_projectStmts {ss : Statements} (h : Statements.noCalls ss = true) :
    ∃ bs, projectStmts ss = some bs ∧ embedStmts bs = ss := by
  simp only [Statements.noCalls] at h
  obtain ⟨bs, hbs⟩ := projectStmts_some_of_allSubstmts h
  exact ⟨bs, hbs, embedStmts_projectStmts hbs⟩

/-! ## The embedding lands in the call-free fragment -/

mutual
/-- Every substatement of an embedded base statement is a non-call. -/
theorem embedStmt_allSubstmts_isNotCall (s : Imperative.Stmt Expression (Cmd Expression)) :
    Imperative.Stmt.allSubstmts Statement.isNotCall (embedStmt s) = true := by
  cases s with
  | cmd c => simp [embedStmt, Imperative.Stmt.allSubstmts, Statement.isNotCall]
  | block lbl ss md =>
      simp only [embedStmt, Imperative.Stmt.allSubstmts, Statement.isNotCall, Bool.true_and]
      exact embedStmts_allSubstmts_isNotCall ss
  | ite cond tss ess md =>
      simp only [embedStmt, Imperative.Stmt.allSubstmts, Statement.isNotCall, Bool.true_and]
      rw [Bool.and_eq_true]; exact ⟨embedStmts_allSubstmts_isNotCall tss,
                                  embedStmts_allSubstmts_isNotCall ess⟩
  | loop g m inv body md =>
      simp only [embedStmt, Imperative.Stmt.allSubstmts, Statement.isNotCall, Bool.true_and]
      exact embedStmts_allSubstmts_isNotCall body
  | exit lbl md => simp [embedStmt, Imperative.Stmt.allSubstmts, Statement.isNotCall]
  | typeDecl t md => simp [embedStmt, Imperative.Stmt.allSubstmts, Statement.isNotCall]

/-- Every substatement of an embedded base statement list is a non-call. -/
theorem embedStmts_allSubstmts_isNotCall (ss : List (Imperative.Stmt Expression (Cmd Expression))) :
    Imperative.Block.allSubstmts Statement.isNotCall (embedStmts ss) = true := by
  cases ss with
  | nil => simp [embedStmts, Imperative.Block.allSubstmts]
  | cons s rest =>
      simp only [embedStmts, Imperative.Block.allSubstmts]
      rw [Bool.and_eq_true]; exact ⟨embedStmt_allSubstmts_isNotCall s,
                                  embedStmts_allSubstmts_isNotCall rest⟩
end

/-- The embedding of any base block is call-free. -/
theorem noCalls_embedStmts (ss : List (Imperative.Stmt Expression (Cmd Expression))) :
    Statements.noCalls (embedStmts ss) = true :=
  embedStmts_allSubstmts_isNotCall ss

/-- A Core block that projects successfully is call-free: projection succeeds
    exactly on the call-free fragment. -/
theorem noCalls_of_projectStmts_ok {ss : Statements}
    {bs : List (Imperative.Stmt Expression (Cmd Expression))}
    (h : projectStmts ss = some bs) : Statements.noCalls ss = true := by
  have hemb : embedStmts bs = ss := embedStmts_projectStmts h
  rw [← hemb]; exact noCalls_embedStmts bs

end Core

namespace Core.Logic

open Core Imperative Strata.Logic Imperative.Logic

variable (π : String → Option Procedure)

/-- **Output transport.**  Re-establish the full Core `BlockInitEnvWF` on an
    *embedded* base block `embedStmts bs` from the corresponding base
    conditions stated over `bs`.

    The statement-independent fields (evaluator well-formedness, store
    well-definedness, reserved-prefix freshness, factory-declaredness) are passed
    through verbatim; the block-shaped fields (`defsUndefined`,
    `definedVarsNotReserved`, `exitsNotReserved`, `defUseOk`, `initTypesInhabited`,
    `fvarTypesOk`, `measuresTyped`, and the
    `readWritesDefined` it subsumes) are discharged by rewriting each Core
    analysis on `embedStmts bs` to the corresponding base analysis on `bs`. -/
theorem BlockInitEnvWF.ofBaseEmbed {params : InitEnvWFParams}
    {bs : List (Imperative.Stmt Expression (Cmd Expression))}
    {ρ : Imperative.Env Expression}
    (hwf : WellFormedSemanticEval (P := Expression) ρ.factory)
    (hsv : Imperative.WellFormedStore ρ.store ρ.factory)
    (hdefs : ∀ n ∈ Block.definedVars (C := Cmd Expression) bs false, (ρ.store n).isNone)
    (hdnr : ∀ n ∈ Block.definedVars (C := Cmd Expression) bs false, ∀ p ∈ params.prefixIdents,
      ¬ p.toList.isPrefixOf n.name.toList)
    (hres : ∀ n, (ρ.store n).isSome → ∀ p ∈ params.prefixIdents,
      ¬ p.toList.isPrefixOf n.name.toList)
    (hlab : ∀ l ∈ Block.labels bs, ∀ p ∈ params.prefixBlockLabels,
      ¬ p.toList.isPrefixOf l.toList)
    (hdu : Block.defUseWellFormed (C := Cmd Expression)
      (fun n => (ρ.store n).isSome) params.declaredFuncs bs = Bool.true)
    (hfd : ∀ nm, Core.isNameInFactory nm = Bool.true → params.declaredFuncs ⟨nm, ()⟩ = Bool.true)
    (hrfd : ∀ f : Expression.Ident, f.name ∈ ρ.factory.factory →
      params.declaredFuncs f = Bool.true)
    (hinit : Block.InitTypesInhabited (P := Expression) (C := Cmd Expression) ρ.factory bs)
    (hty : ∃ Γ, StoreHasTyping ρ.factory ρ.store Γ ∧
      Block.fvarTypesWellAnnotated (C := Cmd Expression) Γ bs)
    (hmt : ∀ m ∈ Block.measures (C := Cmd Expression) bs,
      Expression.HasType (Expression.annotationTyping m) m (HasInt.intTy (P := Expression))) :
    BlockInitEnvWF params (embedStmts bs) ρ := by
  refine BlockInitEnvWF.of_defUseOk hwf hsv ?_ ?_ hres
    (by rw [Imperative.embedStmts_labels]; exact hlab) ?_ hfd hrfd ?_ ?_
    (by rw [Imperative.embedStmts_measures]; exact hmt)
  · intro n hn; exact hdefs n (by rwa [Imperative.embedStmts_definedVars] at hn)
  · intro n hn; exact hdnr n (by rwa [Imperative.embedStmts_definedVars] at hn)
  · rw [Imperative.embedStmts_defUseWellFormed (P := Expression)]; exact hdu
  · exact (Imperative.embedStmts_InitTypesInhabited ρ.factory bs).mpr hinit
  · obtain ⟨Γ, hσ, hw⟩ := hty
    exact ⟨Γ, hσ, by rw [Imperative.embedStmts_fvarTypesWellAnnotated]; exact hw⟩

/-- **Input transport (to the generic gate).**  A Core `BlockInitEnvWF` on `ss`
    weakens to the generic `Imperative.Logic.BlockInitEnvWF` on the base block
    `bs` that `ss` projects to, with the same `params`.  This is the bridged
    analogue of `BlockInitEnvWF.toImperative`, exposing the
    generic base-language gate for the projected block. -/
theorem BlockInitEnvWF.toImperativeProject {params : InitEnvWFParams}
    {ss : Statements}
    {bs : List (Imperative.Stmt Expression (Cmd Expression))}
    {ρ : Imperative.Env Expression}
    (h : BlockInitEnvWF params ss ρ) (hp : projectStmts ss = some bs) :
    Imperative.Logic.BlockInitEnvWF (P := Expression)
      (CmdT := Cmd Expression) params bs ρ := by
  have hemb : embedStmts bs = ss := embedStmts_projectStmts hp
  have hdefs : Block.definedVars (C := Command) ss false =
      Block.definedVars (C := Cmd Expression) bs false := by
    rw [← hemb, Imperative.embedStmts_definedVars]
  have htouched : Block.touchedVars (C := Command) ss =
      Block.touchedVars (C := Cmd Expression) bs := by
    rw [← hemb, Imperative.embedStmts_touchedVars]
  refine
    { toWellFormedSemanticEval := h.toWellFormedSemanticEval
      storeWellDefined := h.storeWellDefined
      readWritesDefined := ?_
      defsUndefined := ?_
      definedVarsNotReserved := ?_
      reservedFresh := h.reservedFresh
      exitsNotReserved := fun l hl => h.exitsNotReserved l
        (by rw [← hemb, Imperative.embedStmts_labels]; exact hl)
      defUseOk := ?_
      initTypesInhabited := ?_
      fvarTypesOk := ?_ }
  · intro ident htouchedBase hnotDefinedBase
    exact h.readWritesDefined ident (by rwa [htouched]) (by rwa [hdefs])
  · intro ident hdefinedBase
    exact h.defsUndefined ident (by rwa [hdefs])
  · intro ident hdefinedBase name heq pfx hpfx
    exact h.definedVarsNotReserved ident (by rwa [hdefs]) name heq pfx hpfx
  · have hdu := h.defUseOk
    rw [← hemb,
      Imperative.embedStmts_defUseWellFormed (P := Expression)] at hdu
    exact hdu
  · have hinitTypes := h.initTypesInhabited
    rw [← hemb] at hinitTypes
    exact (Imperative.embedStmts_InitTypesInhabited ρ.factory bs).mp hinitTypes
  · obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
    rw [← hemb, Imperative.embedStmts_fvarTypesWellAnnotated] at hw
    exact ⟨Γ, hσ, hw⟩

/-- Extract every Core initial-environment condition for the projected base
block `bs`. -/
theorem blockInitEnvWF_projectBase {params : InitEnvWFParams} {ss : Statements}
    {bs : List (Imperative.Stmt Expression (Cmd Expression))} {ρ : Imperative.Env Expression}
    (h : BlockInitEnvWF params ss ρ) (hp : projectStmts ss = some bs) :
    WellFormedSemanticEval (P := Expression) ρ.factory
    ∧ Imperative.WellFormedStore ρ.store ρ.factory
    ∧ (∀ n ∈ Block.definedVars (C := Cmd Expression) bs false, (ρ.store n).isNone)
    ∧ (∀ n ∈ Block.definedVars (C := Cmd Expression) bs false, ∀ p ∈ params.prefixIdents,
        ¬ p.toList.isPrefixOf n.name.toList)
    ∧ (∀ n, (ρ.store n).isSome → ∀ p ∈ params.prefixIdents,
        ¬ p.toList.isPrefixOf n.name.toList)
    ∧ (∀ l ∈ Block.labels bs, ∀ p ∈ params.prefixBlockLabels,
        ¬ p.toList.isPrefixOf l.toList)
    ∧ Block.defUseWellFormed (C := Cmd Expression)
        (fun n => (ρ.store n).isSome) params.declaredFuncs bs = Bool.true
    ∧ (∀ nm, Core.isNameInFactory nm = Bool.true → params.declaredFuncs ⟨nm, ()⟩ = Bool.true)
    ∧ (∀ f : Expression.Ident, f.name ∈ ρ.factory.factory → params.declaredFuncs f = Bool.true)
    ∧ Block.InitTypesInhabited (P := Expression) (C := Cmd Expression) ρ.factory bs
    ∧ (∃ Γ, StoreHasTyping ρ.factory ρ.store Γ ∧
        Block.fvarTypesWellAnnotated (C := Cmd Expression) Γ bs)
    ∧ (∀ m ∈ Block.measures (C := Cmd Expression) bs,
        Expression.HasType (Expression.annotationTyping m) m (HasInt.intTy (P := Expression))) := by
  have hemb : embedStmts bs = ss := embedStmts_projectStmts hp
  refine ⟨h.toWellFormedSemanticEval, h.storeWellDefined, ?_, ?_, h.reservedFreshCore,
    fun l hl => h.exitsNotReserved l (by rw [← hemb, Imperative.embedStmts_labels]; exact hl),
    ?_, h.factoryDeclared, h.runtimeFactoryDeclared, ?_, ?_,
    fun m hm => h.measuresTyped m (by rw [← hemb, Imperative.embedStmts_measures]; exact hm)⟩
  · intro n hn
    exact h.defsUndefined n (by rw [← hemb, Imperative.embedStmts_definedVars]; exact hn)
  · intro n hn
    exact h.definedVarsNotReservedCore n
      (by rw [← hemb, Imperative.embedStmts_definedVars]; exact hn)
  · have hdefUse := h.defUseOk
    rw [← hemb, Imperative.embedStmts_defUseWellFormed (P := Expression)] at hdefUse
    exact hdefUse
  · have hinitTypes := h.initTypesInhabited
    rw [← hemb] at hinitTypes
    exact (Imperative.embedStmts_InitTypesInhabited ρ.factory bs).mp hinitTypes
  · obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
    rw [← hemb, Imperative.embedStmts_fvarTypesWellAnnotated] at hw
    exact ⟨Γ, hσ, hw⟩

/-- Projecting a call-free Core block to base statements and re-embedding it
preserves `BlockInitEnvWF`. -/
theorem blockInitEnvWF_project_embed {params : InitEnvWFParams} {ss : Statements}
    {bs : List (Imperative.Stmt Expression (Cmd Expression))} {ρ : Imperative.Env Expression}
    (h : BlockInitEnvWF params ss ρ) (hp : projectStmts ss = some bs) :
    BlockInitEnvWF params (embedStmts bs) ρ := by
  obtain ⟨hwf, hsv, hdefs, hdnr, hres, hlab, hdu, hfd, hrfd, hinit, hty, hmt⟩ :=
    blockInitEnvWF_projectBase h hp
  exact BlockInitEnvWF.ofBaseEmbed hwf hsv hdefs hdnr hres hlab hdu hfd hrfd hinit hty hmt

/-! ## Runs of call-free statement lists -/

/-- Through the embedding, a run of a call-free Core statement list `ss` from `ρ₀` is a run over
    base commands: from the base statements `bs` that `ss` embeds, to a base configuration whose
    embedding is the run's last configuration. -/
private theorem coreBlock_baseRun {π : String → Option Procedure} {ss : Statements}
    {ρ₀ : Imperative.Env Expression} {trace : Trace Expression}
    {cfg : Config Expression Command} (hnc : Statements.noCalls ss = Bool.true)
    (h : (EventLang.coreBlock π).traceStar ((EventLang.coreBlock π).stmtCfg ss ρ₀) trace cfg) :
    ∃ bs c, cfg = embedConfig c ∧
      StepStmtStarE Expression (EvalCmdE Expression) (.stmts bs ρ₀) trace c := by
  obtain ⟨bs, _, hemb⟩ := noCalls_projectStmts hnc
  have hsrc : (EventLang.coreBlock π).stmtCfg ss ρ₀ = embedConfig (.stmts bs ρ₀) := by
    simp only [EventLang.coreBlock, EventLang.imperativeBlockE, embedConfig, hemb]
  rw [hsrc] at h
  obtain ⟨c, hc, hrun⟩ := Imperative.embedConfig_stepStarE_rev π h
  exact ⟨bs, c, hc, hrun⟩

/-- **Every event of a call-free Core run is captured under the entry's factory.**  For a
    call-free Core statement list `ss`, every event of every trace of `ss` from `ρ₀` has the
    factory of `ρ₀`. -/
theorem coreBlock_events_factory {π : String → Option Procedure} {ss : Statements}
    {ρ₀ : Imperative.Env Expression} {trace : Trace Expression}
    {cfg : Config Expression Command} (hnc : Statements.noCalls ss = Bool.true)
    (h : (EventLang.coreBlock π).traceStar ((EventLang.coreBlock π).stmtCfg ss ρ₀) trace cfg) :
    ∀ ev ∈ trace, ev.condition.factory = ρ₀.factory := by
  obtain ⟨_, _, _, hrun⟩ := coreBlock_baseRun hnc h
  exact starE_events_factory (fac := fun ev => ev.condition.factory)
    evalCmdE_events_factory hrun

/-- **Every event of a completed call-free Core run is captured under the entry's factory.**  For
    a call-free Core statement list `ss` and a run of `ss` from `ρ₀` ending normally or by an
    `exit`, every event of its trace has the factory of `ρ₀`. -/
theorem coreBlock_terminatesAt_events_factory {π : String → Option Procedure} {ss : Statements}
    {ρ₀ ρ' : Imperative.Env Expression} {trace : Trace Expression}
    (hnc : Statements.noCalls ss = Bool.true)
    (h : (EventLang.coreBlock π).TerminatesAt ss ρ₀ trace ρ') :
    ∀ ev ∈ trace, ev.condition.factory = ρ₀.factory := by
  rcases h with h | ⟨_, h⟩ <;> exact coreBlock_events_factory hnc h

/-- **A completed call-free Core run keeps the entry's factory and its bindings.**  For a
    call-free Core statement list `ss` and a run of `ss` from `ρ₀` ending normally or by an
    `exit` in `ρ'`: `ρ'` has the factory of `ρ₀`, and every variable defined in `ρ₀` is defined
    in `ρ'`. -/
theorem coreBlock_terminatesAt_env {π : String → Option Procedure} {ss : Statements}
    {ρ₀ ρ' : Imperative.Env Expression} {trace : Trace Expression}
    (hnc : Statements.noCalls ss = Bool.true)
    (h : (EventLang.coreBlock π).TerminatesAt ss ρ₀ trace ρ') :
    ρ'.factory = ρ₀.factory ∧
      ∀ x, (ρ₀.store x).isSome = Bool.true → (ρ'.store x).isSome = Bool.true := by
  obtain ⟨bs, c, hc, hrun⟩ : ∃ bs c, (c = .terminal ρ' ∨ ∃ l, c = .exiting l ρ') ∧
      StepStmtStarE Expression (EvalCmdE Expression) (.stmts bs ρ₀) trace c := by
    rcases h with h | ⟨l, h⟩
    · obtain ⟨bs, c, hc, hrun⟩ := coreBlock_baseRun hnc h
      exact ⟨bs, c, .inl (Imperative.embedConfig_injective (hc.symm.trans (by rfl))), hrun⟩
    · obtain ⟨bs, c, hc, hrun⟩ := coreBlock_baseRun hnc h
      exact ⟨bs, c, .inr ⟨l, Imperative.embedConfig_injective (hc.symm.trans (by rfl))⟩, hrun⟩
  have hdef : ∀ x, (ρ₀.store x).isSome = Bool.true → Config.varsDefined (· = x) c :=
    fun x hx => Config.varsDefined_star_ofE evalCmdE_preserves_isSome hrun fun _ hy => hy ▸ hx
  rcases hc with rfl | ⟨_, rfl⟩ <;>
    exact ⟨(starE_preserves_factory hrun).symm, fun x hx => hdef x hx x rfl⟩

/-- A command emits only events captured under the factory it runs with. -/
theorem evalCommandE_events_factory {π : String → Option Procedure}
    {f : Expression.Factory} {σ σ' : SemanticStore Expression} {c : Command}
    {e : Trace Expression} (h : EvalCommandE π f σ c σ' e) :
    ∀ ev ∈ e, ev.condition.factory = f := by
  have hcfg : ∀ {EvalCmd : EvalCmdParamE Expression Command (Event Expression)},
      (∀ {f σ c σ' emitted}, EvalCmd f σ c σ' emitted → ∀ ev ∈ emitted, ev.condition.factory = f) →
      ∀ {c c' : CFGConfig String Command Expression} {tr : Trace Expression},
      StepCFGStarE Expression EvalCmd c tr c' → ∀ ev ∈ tr,
          ev.condition.factory = c.getEnv.factory := by
    intro EvalCmd hcmd c c' tr hrun
    induction hrun with
    | refl => simp
    | step _ _ _ _ _ hstep _ ih =>
      intro ev hev
      rcases List.mem_append.mp hev with h | h
      · cases hstep with
        | step_cmd he => exact hcmd he ev h
        | _ => simp at h
      · exact (ih ev h).trans (StepCFGE.preserves_factory hstep).symm
  have hdef : ∀ {f σ a b checks}, ∀ ev ∈ Calls.assertThenAssumeEvents (P := Expression) f σ a b
      checks, ev.condition.factory = f := by
    intro f σ a b checks ev hev
    simp only [Calls.assertThenAssumeEvents, List.mem_flatMap] at hev
    obtain ⟨_, _, hx⟩ := hev
    split at hx <;>
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx <;>
      rcases hx with rfl | rfl <;> rfl
  induction h using EvalCmdExtE.induct with
  | cmd_sem h => exact evalCmdE_events_factory h
  | call_sem _ _ _ _ _ ih =>
    intro ev hev
    simp only [List.mem_append] at hev
    rcases hev with (hev | hev) | hev
    · exact hdef ev (by simpa only [Calls.preconditionEvents, Calls.postconditionEvents] using hev)
    · rcases ih with ⟨_, _, _, _, _, hrun⟩ | ⟨_, _, _, _, _, hrun⟩
      · exact starE_events_factory (fac := fun ev => ev.condition.factory)
          (fun ⟨_, hm⟩ => hm) hrun ev hev
      · exact hcfg (fun ⟨_, hm⟩ => hm) hrun ev hev
    · exact hdef ev (by simpa only [Calls.preconditionEvents, Calls.postconditionEvents] using hev)
  | call_abstract_sem =>
    intro ev hev
    simp only [List.mem_append] at hev
    rcases hev with hev | hev
    · exact hdef ev (by simpa only [Calls.preconditionEvents, Calls.postconditionEvents] using hev)
    · simp only [Calls.assumeEvents, List.mem_map] at hev
      obtain ⟨_, _, rfl⟩ := hev
      rfl

/-- Every event a run of a Core CFG emits captures its condition under the factory the run
    starts with. -/
theorem cfgRun_events_factory {c c' : CFGConfig String Command Expression}
    {tr : Trace Expression} (h : ReflTransTrace (StepCFGE (l := String) Expression
      (EvalCommandE π)) c tr c') :
    ∀ ev ∈ tr, ev.condition.factory = c.getEnv.factory := by
  induction h with
  | refl => simp
  | step _ e _ _ _ hstep _ ih =>
    intro ev hev
    rcases List.mem_append.mp hev with h | h
    · cases hstep with
      | step_cmd he => exact evalCommandE_events_factory he ev h
      | _ => simp at h
    · exact (ih ev h).trans (StepCFGE.preserves_factory hstep).symm

end Core.Logic

end -- public section
