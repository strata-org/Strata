/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.PhaseRun
public import Strata.Languages.Core.PathExplorer.Overapprox
public import Strata.Languages.Core.PathExplorer.OblDefUse
import Strata.DL.Imperative.MetaDataProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.BigStep.Adequacy
import Strata.Languages.Core.Logic.LangDefProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import all Strata.Languages.Core.PathExplorer.PhaseRun
import all Strata.Languages.Core.PathExplorer.Overapprox
import all Strata.Languages.Core.PathExplorer.FactorySwap
import all Strata.Languages.Core.Verifier
public import Strata.DL.Imperative.Analysis.Definitions
import Strata.Transform.PassiveVC.CFGCore
import all Strata.Transform.PassiveVCOverapproxCorrect

/-! # The symexec phase's obligation procedure reflects the failing prefixes of the checked body

For a procedure `q` of `p` with a structured body, the run of `q` that the symexec phase
(`--vcgen symexec`, the path explorer) makes in per-path mode (`symExecProcRun`), with its
single checks marked (`markOnlyObls`), gives `q`'s obligation procedure body (`oblProcBody`).
A run of the statements checking `q`'s body against its contract (`PassiveVC.verifyStmts`) that
claims a failure has a run of that body, from the entry's factory and the empty store, that
claims the same failure up to an extension of its metadata
(`symExecProc_structured_failingPrefix`), as `PassiveVC.ClaimReflectedMdExt` asks. That body meets
`BlockInitEnvWF oblEntryParams` from the empty store under every factory with a well-formed
evaluator (`symExecProc_structured_gate`).
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- Marking a single check (`markOnlyMd`) extends its metadata. -/
private theorem markOnlyMd_ext (counts : Std.HashMap (Imperative.AssertId Expression) Nat)
    (l : String) (md : MetaData Expression) : ∃ ext, markOnlyMd counts l md = md ++ ext := by
  unfold markOnlyMd
  split
  · exact ⟨_, MetaData.pushElem_eq_append _ _ _⟩
  · exact ⟨#[], by simp⟩

/-- **The symexec phase's obligation procedure reflects the failing prefixes of a checked
    body.** Let `q` be a procedure of `p` with a structured body without calls or loops, well
    formed for
    verification, whose axioms declared before it are closed, such that the statements checking
    its body against its contract (`PassiveVC.verifyStmts`) are well typed with nothing in scope
    once their snapshot reads are typed (the typing part of `PassiveVC.StructuredPre`), its body
    is kept by `PassiveVC.typeOldSnapshots`, and the statements a run executes have ground
    annotations. Let the declarations of `p` evaluate to `E`,
    whose factory meets `ExplorerFactoryOK` and is the one at instances of whose functions `q`'s
    statements annotate operators, and let the phase's run of `q` in per-path mode
    (`symExecProcRun`) be complete with result `r0`; let `r'` be `r0` with each obligation's
    metadata extended (`mark`). Then from every environment `ρ₀` whose factory has a
    well-formed evaluator, which meets `SymExecEntryAt` (the axioms and `distinct` declarations
    before `q` hold, and the functions of `E`'s table beyond its own are modeled), and which
    leaves unbound the names the checked body declares, when that body reads only names it
    declares: every run of `q`'s checked body (`PassiveVC.verifyStmts`) that claims a failure of
    `t` at a check of kind `k` has a run of `q`'s obligation procedure body, as a block, from
    `ρ₀`'s factory and the empty store, that claims a failure of `t` with its metadata followed
    by some entries, and `r'` has an obligation. Given distinct snapshot names of `q`'s in-out parameters, none a
    parameter's name. The run is first framed to the empty store (`PassiveVC.frame_run`). -/
theorem symExecProc_structured_failingPrefix {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {body : List Statement}
    {opq : Bool}
    (hb : q.body = .structured body opq)
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts q body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    (hwf : ProcFormalsOK q)
    (hnc : Statements.noCalls body = true) (hnl : Block.noLoops body = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {r0 : Result} (hr0 : symExecProcRun options p moreFns free q = some r0)
    (hc : r0.completeness = .complete)
    {mark : String → MetaData Expression → MetaData Expression}
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext) {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md })
    (hnd : (q.header.getInoutParams.toList.map fun x => CoreIdent.mkOld x.1.name).Nodup)
    (hdis : ∀ x ∈ q.header.getInoutParams.toList, ∀ y ∈ q.header.getInoutParams.toList,
      CoreIdent.mkOld x.1.name ≠ y.1)
    {π πo : String → Option Procedure} {ρ₀ : Imperative.Env Expression}
    (hwf0 : WellFormedSemanticEval (P := Expression) ρ₀.factory)
    (hfv : Block.freeVars (PassiveVC.verifyStmts q body) = [])
    (hdef : ∀ x ∈ Block.definedVars (C := Command) (PassiveVC.verifyStmts q body) false,
      ρ₀.store x = none)
    (hent : SymExecEntryAt p q E ρ₀)
    {k : Bool} {t : AssertId Expression} {e : Expression.Expr} {evs : Trace Expression}
    {c : Config Expression Command}
    (hrun : StepStmtStarE Expression (EvalCommandE π) (.stmts (PassiveVC.verifyStmts q body) ρ₀)
      evs c)
    (hclm : WP.ClaimK k t e evs) :
    r'.obligations ≠ [] ∧ ∃ c' ext e' evs', StepStmtStarE Expression (EvalCommandE πo)
        (.stmts [Stmt.block "" (oblProcBody q.header.name.name r' (axiomsBefore p q)
            (symExecRestBlocks (axiomsBefore p q) r')) #[]]
          { ρ₀ with store := fun _ => none }) evs' c' ∧
      WP.ClaimK k { t with md := t.md ++ ext } e' evs' := by
  obtain ⟨hax, hX⟩ := hent
  have hr0e := symExecProcRun_some hE hr0
  have : DecidablePred (TreeD r'.nodes) := fun _ => Classical.propDecidable _
  obtain ⟨hfg, hann, hGT⟩ := tree_facts_pre hwt hsnap hnc hag hops
  obtain ⟨hshape, hnocont, hscoped, hcond, vars, hdecls, hdeclsOK, -, -⟩ :=
    symExecProc_tree (options := options) (E := E) hb hfg hann hF hGT hfree
      (symExecProcIndex p q) mark hcl (r' := r') (by rw [hr', ← hr0e]) (by rw [hu', ← hr0e])
  let Mx := withTable ρ₀.factory E.exprEnv.config.factory
    (ContextualRewrite.modelOf_of_extrasModeled rfl hX)
  have hMx : SameEval ρ₀.factory Mx := sameEval_withTable _ _ _
  have hax0 := axiomsBefore_hold hax hcl
  have haxM : ∀ a ∈ axiomsBefore p q, ∀ σ,
      Expression.eval Mx σ a.2.1 = some (HasBool.ttVal Mx) := fun a ha σ =>
    (hMx.eval σ a.2.1).symm.trans ((hax0 a ha σ).trans (congrArg some hMx.ttVal))
  -- Frame the run to the empty store, as the passive VC generator does.
  obtain ⟨hncv, hnlv⟩ := PassiveVC.verifyStmts_noCalls_noLoops q hnc hnl
  obtain ⟨c1, evs1, hrun1, hrel, -⟩ := PassiveVC.frame_run hncv hnlv hfv hdef hrun
  obtain ⟨e1, hclm1⟩ := PassiveVC.claimK_of_evLe hclm
    (hrel.imp fun _ _ => PassiveVC.evLe_of_evRelI)
  obtain ⟨o', ext, e', tr, hmo, hreach, hcl2⟩ := verifyStmts_claim
    (symExecCfg options E.exprEnv.config.fuel) symExecMaxSteps symExecRunFuel q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{symExecProcIndex p q}_"
    hb hwt hsnap hag hwf hnd hdis (F := ρ₀.factory) hMx hF hfree hops
    (hr0e.symm ▸ hc) (by rw [hr', ← hr0e]; rfl) hmark hshape hnocont hscoped hcond
    (by simpa using hMx.preserves.wfVar hwf0.var) hdecls (hdeclsOK Mx) haxM hrun1 hclm1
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

/-- **The symexec phase's obligation procedure body is well formed to run from the empty
    store.** Under the conditions of `symExecProc_structured_failingPrefix` on `q` and its run,
    `q`'s obligation procedure body, as a block, meets `BlockInitEnvWF` under `oblEntryParams` from
    the empty store and every factory whose evaluator is well formed. -/
theorem symExecProc_structured_gate {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams}
    {p : Program} {q : Procedure} {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq)
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts q body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    (hnc : Statements.noCalls body = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {r0 : Result} (hr0 : symExecProcRun options p moreFns free q = some r0)
    {mark : String → MetaData Expression → MetaData Expression} {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md })
    {M : Expression.Factory} (hM : WellFormedSemanticEval (P := Expression) M) :
    Core.Logic.BlockInitEnvWF oblEntryParams
      [Stmt.block "" (oblProcBody q.header.name.name r' (axiomsBefore p q)
          (symExecRestBlocks (axiomsBefore p q) r')) #[]]
      { store := fun _ => none, factory := M } := by
  have hr0e := symExecProcRun_some hE hr0
  obtain ⟨hfg, hann, hGT⟩ := tree_facts_pre hwt hsnap hnc hag hops
  obtain ⟨hshape, hnocont, -, -, -, -, -, hroot, pre, hty⟩ :=
    symExecProc_tree (options := options) (E := E) hb hfg hann hF hGT hfree
      (symExecProcIndex p q) mark hcl (r' := r') (by rw [hr', ← hr0e]) (by rw [hu', ← hr0e])
  exact oblProcBody_blockInitEnvWF hshape hnocont hroot hty _ hcl hM

end -- public section

end Core.SymExec
