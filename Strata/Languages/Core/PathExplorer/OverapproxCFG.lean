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
import all Strata.Languages.Core.PathExplorer.PhaseRun
import Strata.Languages.Core.PathExplorer.RefSimMergeCoverCFG
import Strata.Languages.Core.PathExplorer.TreeRun.ScopeAny
import Strata.DL.Imperative.BigStep.Adequacy
import Strata.Languages.Core.PathExplorer.Overapprox
import Strata.Languages.Core.PathExplorer.ProcStart
import all Strata.Languages.Core.PathExplorer.FactorySwap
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
* `cfg_proc_failure_matched_anyPolicy`: a failing check of a run of the wrapped CFG from its
  entry configuration (`cfgEntryConfig`) has a matching obligation in the tree of the explorer's
  run under any merge policy (the CFG instance of `RefSim` and the typing of CFG runs);
* `verifyCFG_bridge`: a run of `verifyCFG q g` claiming a failure has a run of the wrapped CFG
  from its entry configuration claiming a failure at the same check (the source bridge);
* `symExecProc_tree_cfg`: the tree, scoping and typing facts of the phase's run of a CFG
  procedure under any merge policy.
So, for a procedure the type checker accepts (`ProcWellTyped`), the obligation procedure body
over-approximates the checked CFG under any merge policy
(`symExecProc_cfg_overapproximatesTraces_gen`), and its failure half, that every failing run of
`verifyCFG q g` has a run of the obligation procedure body failing at the same check, is
`symExecProc_cfg_failingPrefix`. The lemmas here are private except
`symExecProc_cfg_failingPrefix`; `PathExplorerOverapproxCFGCorrect` states the result
(`symExecProc_cfg_overapproximatesTraces`).
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- Under any merge policy, the failures of a run of `verifyCFG q g` are matched in the tree of
    the phase's run of `q` under `pol` (`FailureMatched`), for a procedure the type checker
    accepts (`ProcWellTyped`, over global scopes that bind nothing): under every factory `Mx`
    with `E`'s functions that evaluates as the entry's, the run of the wrapped CFG the bridge
    gives is run under `Mx`. -/
private theorem verifyCFG_matched {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {g : Core.DetCFG}
    {o : Bool} (hb : q.body = .cfg g o) (hfo : ProcFormalsOK q)
    (hcyc : (Imperative.CFG.cycleLabelsWith g.succMap [g.entry]).isEmpty = true)
    {P : Program} {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    (hwtq : TypeSpec.ProcWellTyped P C ts q) (hts : ∀ x, ts.find? x = none)
    (hnc : ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c')
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
      (opsInstantiated E.exprEnv.config.factory) = true)
    {pol : MergePolicy} {r0 : Result}
    (hr0 : symExecProcRunWith options p moreFns free pol q = some r0)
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
  have hr0e := symExecProcRunWith_some hE hr0
  obtain ⟨R, Γs, hW, -⟩ := wrapProcCFG_wellTyped_of_proc hwtq hts hb
  have hscope : CFGScopes q g := ⟨P, C, ts, R, Γs, hts, hW⟩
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
  have h := cfg_proc_failure_matched_anyPolicy (symExecCfg options E.exprEnv.config.fuel)
    symExecMaxSteps symExecRunFuel Mx q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{symExecProcIndex p q}_" pol
    hb hwtq hts hCP hfo (by rw [hMxF]; exact hF) hfree
    (fun x hx => ⟨(hent x hx).1.trans hMx.tc, (hent x hx).2⟩) hag (by rw [hMxF]; exact hops)
    hrun2 (by rw [hMxF, hr0e]; exact hc0) rfl hA hevM
  rw [hMxF, hr0e] at h
  obtain ⟨o, ho, V, hmo⟩ := h
  obtain ⟨j, n, hj, hon⟩ := Result.mem_node_of_mem_obligations ho
  exact ⟨j, n, hj, o, hon, V, hmo⟩

open Imperative.Specification.Transform in
/-- **Under any merge policy, the obligation procedure body of a CFG procedure over-approximates
    its checked CFG**, for the phase's run `r0` of `q` under the merge policy `pol`
    (`symExecProcRunWith`), with each obligation's metadata extended by `mark` into `r'`, the
    source under `π` and the target under `πo`: for a CFG with distinct formals none named
    `old x`, no reachable cycle and no call, of a procedure the type checker accepts
    (`ProcWellTyped`, over global scopes that bind nothing), whose wrapped CFG has ground
    annotations and operators at instances of the explored factory's functions (which meets
    `ExplorerFactoryOK`), with closed axioms before `q`, run symbols that avoid `q`'s names, and
    a complete run. -/
private theorem symExecProc_cfg_overapproximatesTraces_gen
    {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams} {p : Program}
    {q : Procedure} {g : Core.DetCFG} {o : Bool} (hb : q.body = .cfg g o)
    (hfo : ProcFormalsOK q)
    (hcyc : (Imperative.CFG.cycleLabelsWith g.succMap [g.entry]).isEmpty = true)
    {P : Program} {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    (hwtq : TypeSpec.ProcWellTyped P C ts q) (hts : ∀ x, ts.find? x = none)
    (hnc : ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c')
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
      (opsInstantiated E.exprEnv.config.factory) = true)
    {pol : MergePolicy} {r0 : Result}
    (hr0 : symExecProcRunWith options p moreFns free pol q = some r0)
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
  have hr0e := symExecProcRunWith_some hE hr0
  obtain ⟨R, Γs, hW, -⟩ := wrapProcCFG_wellTyped_of_proc hwtq hts hb
  have hscope : CFGScopes q g := ⟨P, C, ts, R, Γs, hts, hW⟩
  have hspec : ProcSpecTyped q :=
    ⟨C, ts, hts, hwtq.preconditionsTyped, hwtq.postconditionsTyped⟩
  obtain ⟨hshape, hscoped, hcond, ⟨vars, hdecls, hdeclsOK⟩, hroot, ⟨tpre, hty⟩, hnt⟩ :=
    symExecProc_tree_cfg (options := options) (E := E) hb hfo hCP hscope hspec hag hF
      hops hfree (symExecProcIndex p q) mark pol hcl (r' := r') (by rw [hr', ← hr0e])
      (by rw [hu', ← hr0e])
  have hρ : ({ ρ₀ with store := fun _ => none } : Imperative.Env Expression) =
      { store := fun _ => none, factory := ρ₀.factory } := by cases ρ₀; rfl
  obtain ⟨hp, ⟨ρ'', tr'', ht⟩, hg⟩ := overapprox_gen (L := Core.Logic.EventLang.coreCFG π)
    params hcl hmark hr' hshape hscoped hcond hdecls hdeclsOK hroot hty hnt
    (st := PassiveVC.verifyCFG q g) hent hwf.toWellFormedSemanticEval
    (fun c trace hrun k t e hk Mx hMx hMxF =>
      verifyCFG_matched hb hfo hcyc hwtq hts hnc hag hfree hE hF hops hr0 hc0 hwf hCP
        hrun hk hMx hMxF) πo
  exact ⟨fun c trace hrun => by
      obtain ⟨c', tr', h1, h2⟩ := hp c trace hrun
      exact ⟨c', tr', hρ ▸ h1, h2⟩,
    fun _ _ _ => ⟨ρ'', tr'', hρ ▸ ht, trivial, trivial⟩,
    fun _ _ _ _ => ⟨ρ'', tr'', hρ ▸ ht, trivial, trivial⟩,
    hρ ▸ hg⟩

/-- **The symexec phase's obligation procedure reflects the failing prefixes of a checked CFG
    body**, under any merge policy. For the phase's run `r0` of `q` under the merge policy `pol`
    (`symExecProcRunWith`), complete, with each obligation's metadata extended by `mark` into
    `r'`, under the conditions of `symExecProc_cfg_overapproximatesTraces`: when `verifyCFG q g`
    meets `CFGPre`, every run of it from an entry `ρ₀` meeting `SymExecEntryAt` and
    `CFGInitEnvWF` that claims a failure of `t` at a check of kind `k` has a run of `q`'s
    obligation procedure body, as a block, from `ρ₀`'s factory and the empty store, that claims a
    failure of `t` with its metadata followed by some entries, and `r'` has an obligation. -/
theorem symExecProc_cfg_failingPrefix {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {g : Core.DetCFG}
    {o : Bool} (hb : q.body = .cfg g o) (hfo : ProcFormalsOK q)
    (hcyc : (Imperative.CFG.cycleLabelsWith g.succMap [g.entry]).isEmpty = true)
    {P : Program} {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    (hwtq : TypeSpec.ProcWellTyped P C ts q) (hts : ∀ x, ts.find? x = none)
    (hnc : ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c')
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
      (opsInstantiated E.exprEnv.config.factory) = true)
    {pol : MergePolicy} {r0 : Result}
    (hr0 : symExecProcRunWith options p moreFns free pol q = some r0)
    (hc0 : r0.completeness = .complete)
    {mark : String → MetaData Expression → MetaData Expression}
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext) {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md })
    {π πo : String → Option Procedure} {params : Core.Logic.InitEnvWFParams}
    {ρ₀ : Imperative.Env Expression}
    (hwf : Core.Logic.CFGInitEnvWF params (PassiveVC.verifyCFG q g) ρ₀)
    (hCP : PassiveVC.CFGPre (PassiveVC.verifyCFG q g)) (hent : SymExecEntryAt p q E ρ₀)
    {c : CFGConfig String Command Expression} {trace : Trace Expression}
    (hrun : StepCFGStarE Expression (EvalCommandE π)
      (.atBlock (PassiveVC.verifyCFG q g) (PassiveVC.verifyCFG q g).entry ρ₀) trace c)
    {k : Bool} {t : AssertId Expression} {e : Expression.Expr} (hclm : WP.ClaimK k t e trace) :
    r'.obligations ≠ [] ∧ ∃ c' ext e' evs', StepStmtStarE Expression (EvalCommandE πo)
        (.stmts [Stmt.block "" (oblProcBody q.header.name.name r' (axiomsBefore p q)
            (symExecRestBlocks (axiomsBefore p q) r')) #[]]
          { ρ₀ with store := fun _ => none }) evs' c' ∧
      WP.ClaimK k { t with md := t.md ++ ext } e' evs' := by
  obtain ⟨hax, hX⟩ := hent
  have hr0e := symExecProcRunWith_some hE hr0
  obtain ⟨R, Γs, hW, -⟩ := wrapProcCFG_wellTyped_of_proc hwtq hts hb
  have hscope : CFGScopes q g := ⟨P, C, ts, R, Γs, hts, hW⟩
  have hspec : ProcSpecTyped q :=
    ⟨C, ts, hts, hwtq.preconditionsTyped, hwtq.postconditionsTyped⟩
  obtain ⟨hsig, htext, -⟩ := cfgProc_startTyped (symExecCfg options E.exprEnv.config.fuel)
    E.exprEnv.config.factory (E.exprEnv.config.factory.toArray.toList.map (·.name.name))
    s!"{symExecProcIndex p q}_" hb hfo hCP hscope hspec hag hF hops hfree
  have hts' : TreeShaped r0.nodes :=
    hr0e ▸ exploreProcWith_cfg_treeShaped _ _ _ _ q _ _ _ _ free pol hb
  have hroot : ∀ n, r0.nodes[0]? = some n → n.startSnap = ([], []) :=
    hr0e ▸ exploreProcWith_cfg_rootEmpty _ _ _ _ q _ _ _ _ free pol hb
  have hty := hr0e ▸ exploreProcWith_cfg_typed _ _ _ _ q .unit none _ _ free pol hb hF
    hfree hsig htext
  have : DecidablePred (TreeD r'.nodes) := fun _ => Classical.propDecidable _
  obtain ⟨hshape, hscoped, hcond, vars, hdecls, hdeclsOK, -, -⟩ :=
    symExecProc_tree_of q.header.name.name mark hts' hroot hty hcl hr' hu'
  let Mx := withTable ρ₀.factory E.exprEnv.config.factory
    (ContextualRewrite.modelOf_of_extrasModeled rfl hX)
  have hMx : SameEval ρ₀.factory Mx := sameEval_withTable _ _ _
  have hax0 := axiomsBefore_hold hax hcl
  have haxM : ∀ a ∈ axiomsBefore p q, ∀ σ,
      Expression.eval Mx σ a.2.1 = some (HasBool.ttVal Mx) := fun a ha σ =>
    (hMx.eval σ a.2.1).symm.trans ((hax0 a ha σ).trans (congrArg some hMx.ttVal))
  have hwf0 := hwf.toWellFormedSemanticEval
  obtain ⟨trace1, e1, hk1, hfev, hm⟩ := verifyCFG_matched hb hfo hcyc hwtq hts hnc
    hag hfree hE hF hops hr0 hc0 hwf hCP hrun hclm hMx rfl
  obtain ⟨o', ext, e', tr, hmo, hreach, hcl2⟩ := claim_of_matched hMx hr' hmark hshape hscoped
    hcond (by simpa using hMx.preserves.wfVar hwf0.var) hdecls (hdeclsOK Mx) haxM hfev hm hk1
  -- The reach is a small-step run of the body as a block, under `EvalCommandE πo`.
  have hWB : WellFormedSemanticEvalBool (P := Expression) Mx := fun σ e => by
    rw [← hMx.eval, ← hMx.eval, ← hMx.ttVal, ← hMx.ffVal]
    exact hwf0.bool σ e
  obtain ⟨c2, hrun2⟩ := BigStep.breach_star hWB (BigStep.BReach.here (rest := [])
    (BigStep.BReachS.block (l := "") (md := #[]) hreach))
  have hrun2' := Core.Logic.star_core πo hrun2
  have hφ := hMx.symm.preserves
  have hrun3 := StepStmtStarE.mapFactory hφ (fun _ _ _ _ _ h => EvalCmdExtE.mapFactory hφ h)
    hrun2'
  have hρ : ({ ρ₀ with store := fun _ => none } : Imperative.Env Expression) =
      { store := fun _ => none, factory := ρ₀.factory } := by cases ρ₀; rfl
  simp only [Config.mapFactory, Env.mapFactory, swapFactory_self] at hrun3
  exact ⟨List.ne_nil_of_mem hmo, _, ext, e', _, hρ ▸ hrun3, claimK_mapFactory hφ hcl2⟩

end -- public section

end Core.SymExec
