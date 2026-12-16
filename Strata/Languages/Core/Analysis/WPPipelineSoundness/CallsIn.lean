/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.LangDef
public import Strata.Languages.Core.Procedure
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.DL.Imperative.StmtSemanticsProps
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Stmt

/-! # Runs whose calls stay among names on which two procedure lookups agree

A run of Core statements under a procedure lookup `π₁` is a run under `π₂` when every call it
reaches names a procedure on which the two agree. `callsIn g` says that every call of a statement
list, CFG or procedure body names a procedure `g` admits; when `π₁` and `π₂` agree on the
names `g` admits and the bodies `π₁` finds under those names only call such names, runs from a
statement list or CFG whose calls `g` admits carry from `π₁` to `π₂`.

## Key theorems

- `coreBlock_traceStar_of_callsIn`, `coreCFG_traceStar_of_callsIn`.
- `Procedure.callsIn_instantiateTypes`.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative

/-- Whether a statement is not a call, or is a call of a procedure `g` admits. -/
@[expose] def Statement.callIn (g : String → Bool) : Statement → Bool
  | .cmd (.call n _ _ _) => g n
  | _ => Bool.true

/-- Whether a command is not a call, or is a call of a procedure `g` admits. -/
@[expose] def Command.callIn (g : String → Bool) : Command → Bool
  | .call n _ _ _ => g n
  | _ => Bool.true

/-- Every call of `ss`, at any depth, names a procedure `g` admits. -/
@[expose] def Statements.callsIn (g : String → Bool) (ss : Statements) : Bool :=
  Block.allSubstmts (Statement.callIn g) ss

/-- Every call of a command of a block of `cfg` names a procedure `g` admits. -/
@[expose] def DetCFG.callsIn (g : String → Bool) (cfg : Core.DetCFG) : Bool :=
  cfg.blocks.all fun lb => lb.2.cmds.all (Command.callIn g)

/-- Every call of the body names a procedure `g` admits; an abstract body calls nothing. -/
@[expose] def Body.callsIn (g : String → Bool) : Procedure.Body → Bool
  | .structured ss _ => Statements.callsIn g ss
  | .cfg cfg _ => DetCFG.callsIn g cfg
  | .abstract => Bool.true

mutual
/-- Retyping a statement list keeps the names its calls use. -/
private theorem block_callsIn_mapTys (g : String → Bool) (f : Lambda.LMonoTy → Lambda.LMonoTy) :
    ∀ ss : Statements, Block.allSubstmts (Statement.callIn g) (mapStmtsTys f ss) =
      Block.allSubstmts (Statement.callIn g) ss
  | [] => by simp [mapStmtsTys, Block.mapExpr, Block.allSubstmts]
  | s :: ss => by
    have h₁ := stmt_callsIn_mapTys g f s
    have h₂ := block_callsIn_mapTys g f ss
    simp only [mapStmtsTys, mapStmtTys] at h₁ h₂ ⊢
    simp only [Block.mapExpr, Block.allSubstmts, h₁, h₂]

/-- Retyping a statement keeps the names its calls use. -/
private theorem stmt_callsIn_mapTys (g : String → Bool) (f : Lambda.LMonoTy → Lambda.LMonoTy) :
    ∀ s : Statement, Stmt.allSubstmts (Statement.callIn g) (mapStmtTys f s) =
      Stmt.allSubstmts (Statement.callIn g) s
  | .cmd c => by
    cases c with
    | cmd c => cases c <;> simp [mapStmtTys, Stmt.mapExpr, mapCmdTys, mapCmdWith,
        Stmt.allSubstmts, Statement.callIn]
    | call => simp [mapStmtTys, Stmt.mapExpr, mapCmdTys, mapCmdWith, Stmt.allSubstmts,
        Statement.callIn]
  | .exit l md => by simp [mapStmtTys, Stmt.mapExpr]
  | .block l ss md => by
    have h := block_callsIn_mapTys g f ss
    simp only [mapStmtsTys] at h
    simp [mapStmtTys, Stmt.mapExpr, Stmt.allSubstmts, Statement.callIn, h]
  | .ite c tss ess md => by
    have h₁ := block_callsIn_mapTys g f tss
    have h₂ := block_callsIn_mapTys g f ess
    simp only [mapStmtsTys] at h₁ h₂
    cases c <;> simp [mapStmtTys, Stmt.mapExpr, Stmt.allSubstmts, Statement.callIn, h₁, h₂]
  | .loop g' m inv body md => by
    have h := block_callsIn_mapTys g f body
    simp only [mapStmtsTys] at h
    cases g' <;> simp [mapStmtTys, Stmt.mapExpr, Stmt.allSubstmts, Statement.callIn, h]
end

/-- Retyping a command keeps the name it calls. -/
private theorem command_callIn_mapTys (g : String → Bool) (f : Lambda.LMonoTy → Lambda.LMonoTy)
    (c : Command) : Command.callIn g (mapCmdTys f c) = Command.callIn g c := by
  cases c with
  | cmd c => cases c <;> rfl
  | call => rfl

/-- An instance of a procedure calls what the procedure calls. -/
theorem Procedure.callsIn_instantiateTypes {g : String → Bool} {q qi : Procedure}
    {tys : List Expression.Ty} (h : q.instantiateTypes tys = some qi) :
    Body.callsIn g qi.body = Body.callsIn g q.body := by
  unfold Procedure.instantiateTypes at h
  split at h
  · split at h <;> cases h
    rfl
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Procedure.mapTys]
  split <;> rename_i hb <;> rw [hb]
  · exact block_callsIn_mapTys g _ _
  · simp [Body.callsIn, DetCFG.callsIn, DetCFG.mapCmdsGuards, Function.comp_def,
      command_callIn_mapTys]

/-- Every statement still to run in the configuration has only calls `g` admits. -/
private def ConfigCallsIn (g : String → Bool) : Imperative.Config Expression Command → Prop
  | .stmt s _ => Statements.callsIn g [s] = Bool.true
  | .stmts ss _ => Statements.callsIn g ss = Bool.true
  | .terminal _ | .exiting _ _ => True
  | .block _ _ c => ConfigCallsIn g c
  | .seq c ss => ConfigCallsIn g c ∧ Statements.callsIn g ss = Bool.true

/-- A step under `R₁` from a configuration whose calls `g` admits is a step under `R₂` to such a
    configuration, when `R₁` gives `R₂` on commands whose calls `g` admits. -/
private theorem step_callsIn {g : String → Bool}
    {R₁ R₂ : Imperative.EvalCmdParamE Expression Command (Imperative.Event Expression)}
    (hR : ∀ f σ c σ' e, Command.callIn g c = Bool.true → R₁ f σ c σ' e → R₂ f σ c σ' e)
    {c c' : Imperative.Config Expression Command} {e : List (Imperative.Event Expression)}
    (hs : Imperative.StepStmtE Expression R₁ c e c') (hI : ConfigCallsIn g c) :
    Imperative.StepStmtE Expression R₂ c e c' ∧ ConfigCallsIn g c' := by
  induction hs with
  | step_cmd h =>
    rename_i cmd _ _ _
    refine ⟨.step_cmd (hR _ _ _ _ _ ?_ h), trivial⟩
    cases cmd <;> simp_all [ConfigCallsIn, Statements.callsIn, Block.allSubstmts,
      Stmt.allSubstmts, Statement.callIn, Command.callIn]
  | step_seq_inner _ ih =>
    obtain ⟨h1, h2⟩ := ih hI.1
    exact ⟨.step_seq_inner h1, h2, hI.2⟩
  | step_block_body _ ih =>
    obtain ⟨h1, h2⟩ := ih hI
    exact ⟨.step_block_body h1, h2⟩
  | _ =>
    refine ⟨by constructor <;> assumption, ?_⟩
    simp_all [ConfigCallsIn, Statements.callsIn, Block.allSubstmts, Stmt.allSubstmts]

/-- A run under `R₁` from a configuration whose calls `g` admits is a run under `R₂`, when `R₁`
    gives `R₂` on commands whose calls `g` admits. -/
private theorem star_callsIn {g : String → Bool}
    {R₁ R₂ : Imperative.EvalCmdParamE Expression Command (Imperative.Event Expression)}
    (hR : ∀ f σ c σ' e, Command.callIn g c = Bool.true → R₁ f σ c σ' e → R₂ f σ c σ' e)
    {c c' : Imperative.Config Expression Command} {t : List (Imperative.Event Expression)}
    (hs : Imperative.StepStmtStarE Expression R₁ c t c') (hI : ConfigCallsIn g c) :
    Imperative.StepStmtStarE Expression R₂ c t c' := by
  induction hs with
  | refl => exact .refl _
  | step _ _ _ _ _ h1 _ ih =>
    obtain ⟨h1', hI'⟩ := step_callsIn hR h1 hI
    exact .step _ _ _ _ _ h1' (ih hI')

/-- Every command still to run in the CFG configuration, and every command of its CFG, has only
    calls `g` admits. -/
private def CFGConfigCallsIn (g : String → Bool) :
    Imperative.CFGConfig String Command Expression → Prop
  | .atBlock cfg _ _ => DetCFG.callsIn g cfg = Bool.true
  | .inBlock cfg _ cs _ _ => DetCFG.callsIn g cfg = Bool.true ∧ cs.all (Command.callIn g)
  | .terminal _ => True

/-- A CFG step under `R₁` from a configuration whose calls `g` admits is a step under `R₂` to
    such a configuration, when `R₁` gives `R₂` on commands whose calls `g` admits. -/
private theorem cfgStep_callsIn {g : String → Bool}
    {R₁ R₂ : Imperative.EvalCmdParamE Expression Command (Imperative.Event Expression)}
    (hR : ∀ f σ c σ' e, Command.callIn g c = Bool.true → R₁ f σ c σ' e → R₂ f σ c σ' e)
    {c c' : Imperative.CFGConfig String Command Expression}
    {e : List (Imperative.Event Expression)}
    (hs : Imperative.StepCFGE Expression R₁ c e c') (hI : CFGConfigCallsIn g c) :
    Imperative.StepCFGE Expression R₂ c e c' ∧ CFGConfigCallsIn g c' := by
  cases hs with
  | fetch hb =>
    refine ⟨.fetch hb, hI, ?_⟩
    exact List.all_eq_true.1 hI _ (List.mem_of_lookup_eq_some hb)
  | step_cmd h =>
    simp only [CFGConfigCallsIn, List.all_cons, Bool.and_eq_true] at hI
    exact ⟨.step_cmd (hR _ _ _ _ _ hI.2.1 h), hI.1, hI.2.2⟩
  | goto_true h => exact ⟨.goto_true h, hI.1⟩
  | goto_false h => exact ⟨.goto_false h, hI.1⟩
  | nondet_true => exact ⟨.nondet_true, hI.1⟩
  | nondet_false => exact ⟨.nondet_false, hI.1⟩
  | finish => exact ⟨.finish, trivial⟩

/-- A CFG run under `R₁` from a configuration whose calls `g` admits is a run under `R₂`, when
    `R₁` gives `R₂` on commands whose calls `g` admits. -/
private theorem cfgStar_callsIn {g : String → Bool}
    {R₁ R₂ : Imperative.EvalCmdParamE Expression Command (Imperative.Event Expression)}
    (hR : ∀ f σ c σ' e, Command.callIn g c = Bool.true → R₁ f σ c σ' e → R₂ f σ c σ' e)
    {c c' : Imperative.CFGConfig String Command Expression}
    {t : List (Imperative.Event Expression)}
    (hs : Imperative.StepCFGStarE Expression R₁ c t c') (hI : CFGConfigCallsIn g c) :
    Imperative.StepCFGStarE Expression R₂ c t c' := by
  induction hs with
  | refl => exact .refl _
  | step _ _ _ _ _ h1 _ ih =>
    obtain ⟨h1', hI'⟩ := cfgStep_callsIn hR h1 hI
    exact .step _ _ _ _ _ h1' (ih hI')

/-- **A command run whose calls stay among agreeing names carries between lookups**: when the
    procedure lookups `π₁` and `π₂` agree on every name `g` admits (`hagree`), and every body
    `π₁` finds under such a name calls only names `g` admits (`hclosed`), a run under `π₁` of a
    command whose call `g` admits is a run under `π₂`. -/
private theorem evalCommandE_callsIn {π₁ π₂ : String → Option Procedure} {g : String → Bool}
    (hagree : ∀ n q, g n = Bool.true → π₁ n = some q → π₂ n = some q)
    (hclosed : ∀ n q, g n = Bool.true → π₁ n = some q → Body.callsIn g q.body = Bool.true)
    {fac : Expression.Factory} {σ σ' : CoreStore} {c : Command} {evs : Trace Expression}
    (h : EvalCommandE π₁ fac σ c σ' evs) :
    Command.callIn g c = Bool.true → EvalCommandE π₂ fac σ c σ' evs := by
  induction h using Imperative.EvalCmdExtE.induct with
  | cmd_sem h => exact fun _ => .cmd_sem h
  | call_sem hcallee hno hentry _ hexit ih =>
    intro hn
    obtain ⟨q, hq, hi⟩ := Option.bind_eq_some_iff.1 hcallee
    have hp := (Procedure.callsIn_instantiateTypes hi).trans (hclosed _ q hn hq)
    refine .call_sem (Option.bind_eq_some_iff.2 ⟨q, hagree _ q hn hq, hi⟩) hno hentry ?_ hexit
    rcases ih with ⟨ss, ρ', opq, hb, hs, hr⟩ | ⟨cfg, ρ', opq, hb, hs, hr⟩
    · rw [hb, ← hs]
      rw [hb] at hp
      refine Imperative.BigStepE.structured (star_callsIn (fun _ _ _ _ _ hc hm => hm.2 hc) hr ?_)
      simpa [ConfigCallsIn, Statements.callsIn, Block.allSubstmts, Stmt.allSubstmts,
        Statement.callIn, Body.callsIn] using hp
    · rw [hb, ← hs]
      rw [hb] at hp
      exact Imperative.BigStepE.cfg (cfgStar_callsIn (fun _ _ _ _ _ hc hm => hm.2 hc) hr hp)
  | call_abstract_sem hcallee hb hentry hhavoc hexit =>
    intro hn
    obtain ⟨q, hq, hi⟩ := Option.bind_eq_some_iff.1 hcallee
    exact .call_abstract_sem (Option.bind_eq_some_iff.2 ⟨q, hagree _ q hn hq, hi⟩) hb hentry
      hhavoc hexit

/-- **Runs of a statement list whose calls stay among agreeing names carry between lookups**:
    when `π₁` and `π₂` agree on the names `g` admits (`π₁ n = some q → π₂ n = some q`), and every
    procedure `π₁` finds under such a name has a body whose calls `g` admits, a run under `π₁`
    from a statement list whose calls `g` admits is a run under `π₂`. -/
theorem coreBlock_traceStar_of_callsIn {π₁ π₂ : String → Option Procedure} {g : String → Bool}
    (hagree : ∀ n q, g n = Bool.true → π₁ n = some q → π₂ n = some q)
    (hclosed : ∀ n q, g n = Bool.true → π₁ n = some q → Body.callsIn g q.body = Bool.true)
    {ss : Statements} {ρ : Imperative.Env Expression}
    {t : List (Imperative.Event Expression)} {c' : Imperative.Config Expression Command}
    (hss : Statements.callsIn g ss = Bool.true)
    (h : (Core.Logic.EventLang.coreBlock π₁).traceStar (.stmts ss ρ) t c') :
    (Core.Logic.EventLang.coreBlock π₂).traceStar (.stmts ss ρ) t c' :=
  star_callsIn (fun _ _ _ _ _ hc h => evalCommandE_callsIn hagree hclosed h hc) h hss

/-- **Runs of a CFG whose calls stay among agreeing names carry between lookups**, as
    `coreBlock_traceStar_of_callsIn` for statement lists. -/
theorem coreCFG_traceStar_of_callsIn {π₁ π₂ : String → Option Procedure} {g : String → Bool}
    (hagree : ∀ n q, g n = Bool.true → π₁ n = some q → π₂ n = some q)
    (hclosed : ∀ n q, g n = Bool.true → π₁ n = some q → Body.callsIn g q.body = Bool.true)
    {cfg : Core.DetCFG} {ρ : Imperative.Env Expression}
    {t : List (Imperative.Event Expression)} {c' : Imperative.CFGConfig String Command Expression}
    (hcfg : DetCFG.callsIn g cfg = Bool.true)
    (h : (Core.Logic.EventLang.coreCFG π₁).traceStar (.atBlock cfg cfg.entry ρ) t c') :
    (Core.Logic.EventLang.coreCFG π₂).traceStar (.atBlock cfg cfg.entry ρ) t c' :=
  cfgStar_callsIn (R₁ := EvalCommandE π₁)
    (fun _ _ _ _ _ hc h => evalCommandE_callsIn hagree hclosed h hc) h hcfg

end Core.Specification.Analysis.WPPipeline

end
