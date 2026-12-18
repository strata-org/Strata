/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.OverapproxProc
public import Strata.Languages.Core.PathExplorer.OblEnd
public import Strata.Transform.ContextualRewrite
public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Languages.Core.PathExplorer.ProcStartCFG
import Strata.Languages.Core.PathExplorer.RefSemWellTypedCFG
import Strata.Languages.Core.PathExplorer.BridgeCFG
import Strata.Languages.Core.PathExplorer.PhaseRun
import Strata.Languages.Core.PathExplorer.Overapprox
import Strata.Languages.Core.PathExplorer.ProcStart
import Strata.Languages.Core.PathExplorer.FactorySwap
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import Strata.Languages.Core.Logic.LangDefProps
import Strata.Languages.Core.PathExplorerProps

/-! # The symexec phase's obligation procedure over-approximates a checked CFG body

For a procedure `q` with the CFG body `g`, the path explorer (`--vcgen symexec`) runs the
wrapped CFG `wrapProcCFG q g` (`cfgProcStart`), and the source, as the passive VC generator
states it, is `PassiveVC.verifyCFG q g`. The over-approximation for one procedure, in the form
of the passive VC generator's `PassiveVC.obligationProc_cfg_overapproximatesTraces`, follows
through `overapprox_gen` from three lemmas:
* `cfg_proc_failure_matched`: a failing check of a run of the wrapped CFG from its entry
  configuration (`cfgEntryConfig`) has a matching obligation in the explorer's tree (the CFG
  instance of `RefSim` and the typing of CFG runs);
* `verifyCFG_bridge`: a run of `verifyCFG q g` claiming a failure has a run of the wrapped CFG
  from its entry configuration claiming a failure at the same check (the source bridge);
* `symExecProc_tree_cfg`: the tree, scoping and typing facts of the phase's run of a CFG
  procedure.
The lemmas here are private; `PathExplorerOverapproxCFGCorrect` states the result
(`symExecProc_cfg_overapproximatesTraces`).
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- The failures of a run of `verifyCFG q g` are matched in the tree of the phase's run of `q`
    (`FailureMatched`): under every factory `Mx` with `E`'s functions that evaluates as the
    entry's, the run of the wrapped CFG the bridge gives is run under `Mx`. -/
private theorem cfg_failure_matched {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {g : Core.DetCFG}
    {o : Bool} (hb : q.body = .cfg g o) (hfo : ProcFormalsOK q)
    (hcyc : (Imperative.CFG.cycleLabelsWith g.succMap [g.entry]).isEmpty = true)
    (hscope : CFGScopes q g) (hspec : ProcSpecTyped q)
    (hnc : ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c')
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
      (opsInstantiated E.exprEnv.config.factory) = true)
    {r0 : Result} (hr0 : symExecProcRun options p moreFns free q = some r0)
    (hc0 : r0.completeness = .complete)
    {π : String → Option Procedure} {params : Core.Logic.InitEnvWFParams}
    {ρ : Imperative.Env Expression}
    (hwf : Core.Logic.CFGInitEnvWF params (PassiveVC.verifyCFG q g) ρ)
    (hCP : PassiveVC.CFGPre (PassiveVC.verifyCFG q g))
    {c : CFGConfig String Command Expression} {trace : Trace Expression}
    (hrun : StepCFGStarE Expression (EvalCommandE π)
      (.atBlock (PassiveVC.verifyCFG q g) (PassiveVC.verifyCFG q g).entry ρ) trace c)
    {k : Bool} {t : AssertId Expression} {e : Expression.Expr} (hk : WP.ClaimK k t e trace)
    {Mx : Expression.Factory} (hMx : SameEval ρ.factory Mx)
    (hMxF : Mx.factory = E.exprEnv.config.factory) :
    ∃ trace1 e1, WP.ClaimK k t e1 trace1 ∧
      (∀ ev ∈ trace1, ev.condition.factory = ρ.factory) ∧
      FailureMatched ρ.factory Mx r0.nodes trace1 := by
  have hr0e := symExecProcRun_some hE hr0
  obtain ⟨ent, trace1, c1, e1, hent, hfev, hrun1, hk1⟩ :=
    verifyCFG_bridge hfo hcyc hscope hnc hwf hCP hrun hk
  refine ⟨trace1, e1, hk1, hfev, fun evs0 ev htr hA hevM => ?_⟩
  subst htr
  have hφ := hMx.preserves
  have hrun2 := StepCFGStarE.mapFactory hφ (fun _ _ _ _ _ h => EvalCmdExtE.mapFactory hφ h) hrun1
  rw [show (cfgEntryConfig ρ.factory q g ent).mapFactory (swapFactory ρ.factory Mx) =
      cfgEntryConfig Mx q g ent by
    simp [cfgEntryConfig, CFGConfig.mapFactory, Env.mapFactory],
    List.map_append, List.map_singleton] at hrun2
  have h := cfg_proc_failure_matched (symExecCfg options E.exprEnv.config.fuel) symExecMaxSteps
    symExecRunFuel Mx q .unit none (E.exprEnv.config.factory.toArray.toList.map (·.name.name))
    s!"{symExecProcIndex p q}_" hb hCP hscope hspec hfo (by rw [hMxF]; exact hF) hfree
    (fun x hx => ⟨(hent x hx).1.trans hMx.tc, (hent x hx).2⟩) hag (by rw [hMxF]; exact hops)
    hrun2 (by rw [hMxF, hr0e]; exact hc0) rfl hA hevM
  rw [hMxF, hr0e] at h
  exact h

open Imperative.Specification.Transform in
/-- **The obligation procedure body of a CFG procedure over-approximates its checked CFG**, for
    the phase's run `r0` of `q` with each obligation's metadata extended by `mark` into `r'`, the
    source under `π` and the target under `πo`: for a CFG with distinct formals none named
    `old x`, no reachable cycle, reads scoped as the type checker scopes them, a typed contract
    and no call, whose wrapped CFG has ground annotations and operators at instances of the
    explored factory's functions (which meets `ExplorerFactoryOK`), with closed axioms before
    `q`, run symbols that avoid `q`'s names, and a complete run. -/
private theorem symExecProc_cfg_overapproximatesTraces_gen
    {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams} {p : Program}
    {q : Procedure} {g : Core.DetCFG} {o : Bool} (hb : q.body = .cfg g o)
    (hfo : ProcFormalsOK q)
    (hcyc : (Imperative.CFG.cycleLabelsWith g.succMap [g.entry]).isEmpty = true)
    (hscope : CFGScopes q g) (hspec : ProcSpecTyped q)
    (hnc : ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c')
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
      (opsInstantiated E.exprEnv.config.factory) = true)
    {r0 : Result} (hr0 : symExecProcRun options p moreFns free q = some r0)
    (hc0 : r0.completeness = .complete)
    {mark : String → MetaData Expression → MetaData Expression}
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext) {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md })
    (π πo : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E) (fun _ _ => True) (Core.Logic.EventLang.coreCFG π)
      (PassiveVC.coreBlockTerminalExits πo)
      (fun _ => some (oblProcBody q.header.name.name r' (axiomsBefore p q)
        (symExecRestBlocks (axiomsBefore p q) r')))
      (fun c => c = PassiveVC.verifyCFG q g ∧ PassiveVC.CFGPre c)
      params (PassiveVC.cfgTgtParams params) := by
  intro st st' hT hpre ρ₀ ρ₀' hRin hwf
  cases Option.some.inj hT
  obtain ⟨rfl, hCP⟩ := hpre
  obtain ⟨rfl, hent⟩ := hRin
  have hr0e := symExecProcRun_some hE hr0
  obtain ⟨hshape, hnocont, hscoped, hcond, ⟨vars, hdecls, hdeclsOK⟩, hroot, ⟨tpre, hty⟩, hnt⟩ :=
    symExecProc_tree_cfg (options := options) (E := E) hb hfo hCP hscope hspec hag hF hops hfree
      (symExecProcIndex p q) mark hcl (r' := r') (by rw [hr', ← hr0e]) (by rw [hu', ← hr0e])
  have hρ : ({ ρ₀ with store := fun _ => none } : Imperative.Env Expression) =
      { store := fun _ => none, factory := ρ₀.factory } := by cases ρ₀; rfl
  obtain ⟨hp, ⟨ρ'', tr'', ht⟩, hg⟩ := overapprox_gen (L := Core.Logic.EventLang.coreCFG π)
    params hcl hmark hr' hshape hnocont hscoped hcond hdecls hdeclsOK hroot hty hnt
    (st := PassiveVC.verifyCFG q g) hent hwf.toWellFormedSemanticEval
    (fun c trace hrun k t e hk Mx hMx hMxF =>
      cfg_failure_matched hb hfo hcyc hscope hspec hnc hag hfree hE hF hops hr0 hc0 hwf
        hCP
        hrun hk hMx hMxF) πo
  exact ⟨fun c trace hrun => by
      obtain ⟨c', tr', h1, h2⟩ := hp c trace hrun
      exact ⟨c', tr', hρ ▸ h1, h2⟩,
    fun _ _ _ => ⟨ρ'', tr'', hρ ▸ ht, trivial, trivial⟩,
    fun _ _ _ _ => ⟨ρ'', tr'', hρ ▸ ht, trivial, trivial⟩,
    hρ ▸ hg⟩

end -- public section

end Core.SymExec
