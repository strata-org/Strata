/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerOverapproxCorrect
public import Strata.Languages.Core.PathExplorer.OverapproxCFG
import all Strata.Languages.Core.PathExplorer.OverapproxCFG
import Strata.Languages.Core.PathExplorer.Overapprox
import Strata.Languages.Core.PathExplorer.OverapproxProc
import all Strata.Languages.Core.PathExplorer.PhaseRun
import all Strata.Languages.Core.PathExplorer.FactorySwap
import Strata.Languages.Core.PathExplorer.ProcStartCFG
import all Strata.Languages.Core.PathExplorer.RefSemEntry
import Strata.Transform.PassiveVCGenCoreProgramProps
import Strata.Transform.ContextualRewriteProps
import Strata.Util.ListUtilsProps
import all Strata.Languages.Core.PathExplorer.OpsTyped
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.Languages.Core.PathExplorerProps

/-! # The symexec phase checks every procedure, structured or CFG

For each procedure `q` of the input with a CFG body `g`, the symexec phase explores the wrapped
CFG `wrapProcCFG q g` (an entry block of precondition assumes, `g`'s blocks, one exit block of
postcondition checks; a conditional jump forks on its guard, a nondeterministic jump on a fresh
symbol) and writes an obligation procedure. These theorems prove that its body
(`symExecOblBody`, run in `PassiveVC.coreBlockTerminalExits`) over-approximates the CFG the
passive VC generator checks (`PassiveVC.verifyCFG q g`, run in `EventLang.coreCFG`): every
failing run of the source has a run of the obligation body failing at the same check. They
cover the path explorer (`--vcgen symexec`) in per-path mode (`--vcgen symexec:per-path`, merge
policy `.never`), in the form of `PassiveVC.obligationProc_cfg_overapproximatesTraces`.
* `symExecProc_cfg_overapproximatesTraces`: for the phase's run of one procedure with a CFG body.
* `symExecPhase_cfgProc_overapproximatesTraces`: for a run of the phase, on a procedure with a
  CFG body.
* `symExecPhase_checks_every_procedure`: for a run of the phase, on every procedure whose body
  is not abstract (structured or CFG; `SymExecChecksProc`).
* `symExecPhase_checks_every_procedure_of_typed`, `_of_noFuncs` and `_of_typeCheck`: the same
  for a well-typed program, with the factory and operator premises discharged.

**Premises.** The per-procedure theorem takes, for `q` and `g`:
* `hfo`: `q`'s formals have distinct names, none named `old x` (`ProcFormalsOK`);
* `hcyc`: no cycle is reachable from `g`'s entry, the check `Program.noCFGCycles` makes;
* `hscope`: `g`'s reads are scoped as the type checker scopes them (`CFGScopes`, per-block scopes
  from `TypeSpec.CFGWellTypedWith`), which rules out jumps to missing blocks and gives distinct
  labels (`CFGScopes.labelsNodup`) and keeps the snapshot reads of `g`'s commands typed
  (`CFGScopes.snapshotsTyped`);
* `hspec`: `q`'s pre- and postconditions are typed (`ProcSpecTyped`), so the postcondition
  checks of the exit block are typed on every run that reaches it and the checked
  postconditions annotate every free variable (`ProcSpecTyped.ensuresAnn`);
* `hnc`: `g` makes no call; `hag`: the wrapped CFG has ground annotations; `hcl`, `hfree`,
  `hE`, `hF`, `hops`, `hr0`, `hc0`: as in the structured theorem, with `hops` over the commands
  and conditional jumps of the wrapped CFG.
The phase theorems derive `hfo` from `hio` and `TypeSpec.ProcWellTyped`; `hcyc` and `hnc` from
the facts the phase requires (`symExecRequires`); `hscope`, `hspec` and `hag`
(`wrapProcCFG_annGround`) from `hpwt` and the monomorphism the phase requires; and `hfree` from
`htrust` (`procNamesFree_of_symExecFree_cfg`). They take `hfac`, `hops`, `htrust` and `hio` as
the structured theorems do.

**The source predicate.** For a structured body the source is `PassiveVC.verifyStmts q body`,
with no predicate: `PassiveVC.StructuredPre`, which the structured theorems of
`PathExplorerOverapproxCorrect` ask of it, follows from the typing and the monomorphism the
phase requires (`structuredPre_of_run`, by `PassiveVC.structuredPre_verifyStmts_of_procWellTyped`).
For a CFG body the source is `PassiveVC.verifyCFG q g` when it meets `PassiveVC.CFGPre`; no
lemma derives `CFGPre` from Core's type checker, which types a CFG per block, so every theorem
here assumes it.

**Limitations.**
* Per-path mode only: the merge policy is `.never` (`hpol`); the path explorer's default mode,
  `merged`, is not covered.
* The theorems are about programs the phase accepts: a CFG with a reachable cycle, or with a
  call, is refused by the phase (`failedRequires`), and so is an incomplete run
  (`symExecIncomplete`). The loops of a CFG body are cut before the phase, by `cfgLoopElim`,
  which these theorems do not cover.
* `CFGPre` stays in the source predicate (above).
* The limitations of `PathExplorerOverapproxCorrect` that are not about the body kind apply
  here too: the lemmas' obligation procedures are not covered, `htrust` is not discharged along
  the pipeline, the corollaries exclude datatypes, extra functions and polymorphic functions and
  take `hlit` (`ProcNoDataLits`) and `hflit`, and only the direction from the input to the output
  is proved.

The proofs reuse private lemmas through `import all` of `PathExplorer/PhaseRun` (the facts of a
program the phase accepts, `structuredPre_of_run`) and `PathExplorer/OpsTyped`
(`symExecDeclEnv_cfgOpsOK_of_typed`, beside its structured twin): statements about steps of
those proofs, kept private there.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- The expressions of a procedure's checked body annotate operators at instances of the
    functions of `F`: for a structured body, its statements wrapped in the contract
    (`stmtOpsOK`); for a CFG body, the commands and conditional jumps of the wrapped CFG
    (`wrapProcCFG`). -/
@[expose] def ProcOpsOK (F : Lambda.Factory CoreLParams) (q : Procedure) : Prop :=
  match q.body with
  | .structured body _ => Block.allSubstmts (stmtOpsOK F) (q.contractWrapped body) = true
  | .cfg g _ => (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all (opsInstantiated F) = true
  | .abstract => True

/-- **No run of the CFG checking `g` against `q`'s contract claims a failure**
    (`PassiveVC.verifyCFG q g`, run under `EventLang.coreCFG π`), from an entry related by
    `SymExecEntry p q E` where it meets `initEnvWF`, when it satisfies `CFGPre`. -/
@[expose] def SymExecNoFailureCFG (p : Program) (q : Procedure) (E : Env) (g : Core.DetCFG)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) : Prop :=
  ∀ ρ₀ ρ₀', SymExecEntry p q E ρ₀ ρ₀' →
    PassiveVC.CFGPre (PassiveVC.verifyCFG q g) →
    (Core.Logic.EventLang.coreCFG π).initEnvWF params (PassiveVC.verifyCFG q g) ρ₀ →
    ∀ cfg trace, (Core.Logic.EventLang.coreCFG π).traceStar
      ((Core.Logic.EventLang.coreCFG π).stmtCfg (PassiveVC.verifyCFG q g) ρ₀) trace cfg →
    ¬ ∃ k t e, WP.ClaimK k t e trace

/-- **No run of the checked source of `q` claims a failure**, from an entry related by
    `SymExecEntry p q E` where it meets its language's `initEnvWF`: for a structured body,
    `SymExecNoFailure`; for a CFG body `g`, `SymExecNoFailureCFG`. -/
@[expose] def SymExecNoFailureProc (p : Program) (q : Procedure) (E : Env)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) : Prop :=
  (∃ body o, q.body = .structured body o ∧ SymExecNoFailure p q E body π params) ∨
  (∃ g o, q.body = .cfg g o ∧ SymExecNoFailureCFG p q E g π params)

open Imperative.Specification.Transform in
/-- **The list `ss'` over-approximates the checked source of `q`**, from every entry related by
    `SymExecEntry p q E`, with gate `PassiveVC.cfgTgtParams params`, as
    `PassiveVC.ObligationOverapproximates` states it for the passive VC generator: for a
    structured body, `PassiveVC.verifyStmts q body`, over `EventLang.coreBlock`; for a CFG body
    `g`, `PassiveVC.verifyCFG q g` when it satisfies `CFGPre`, over `EventLang.coreCFG`, with
    `ss'` run in `PassiveVC.coreBlockTerminalExits`. -/
@[expose] def SymExecOverapproximates (p : Program) (q : Procedure) (E : Env)
    (π : String → Option Procedure)
    (params : Core.Logic.InitEnvWFParams) (ss' : List Statement) :
    Prop :=
  (∃ body o, q.body = .structured body o ∧
    OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E) (fun _ _ => True) (Core.Logic.EventLang.coreBlock π)
      (Core.Logic.EventLang.coreBlock π) (fun _ => some ss')
      (fun ss => ss = PassiveVC.verifyStmts q body)
      params (PassiveVC.cfgTgtParams params)) ∨
  (∃ g o, q.body = .cfg g o ∧
    OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E) (fun _ _ => True) (Core.Logic.EventLang.coreCFG π)
      (PassiveVC.coreBlockTerminalExits π) (fun _ => some ss')
      (fun c => c = PassiveVC.verifyCFG q g ∧ PassiveVC.CFGPre c)
      params (PassiveVC.cfgTgtParams params))

/-- **`q` is checked in `p'`**, whatever its body: an obligation procedure of `q` in `p'`
    over-approximates its checked source (`SymExecOverapproximates`), or no run of that source
    claims a failure (`SymExecNoFailureProc`). -/
@[expose] def SymExecChecksProc (p p' : Program) (q : Procedure) (E : Env)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) : Prop :=
  (∃ ss', Decl.obligationProc q.header.name ss' ∈ p'.decls ∧
    SymExecOverapproximates p q E π params ss') ∨
  SymExecNoFailureProc p q E π params

/-! ## The facts of a well-typed procedure with a CFG body -/

/-- **The wrapped CFG of a procedure without type parameters has ground annotations**, when its
    annotations mention only its type parameters (`TypeSpec.ProcWellTyped.annotTyVarsBound`): the
    commands and conditional jumps of `wrapProcCFG q g`. -/
private theorem wrapProcCFG_annGround {q : Procedure}
    (hbound : ∀ v ∈ procCollect annotTyVars LMonoTy.freeVars q, v ∈ q.header.typeArgs)
    {g : Core.DetCFG} {o : Bool} (hb : q.body = .cfg g o) (hmono : q.header.typeArgs = []) :
    (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true := by
  rw [hmono] at hbound
  have hck : ∀ m : ListMap CoreLabel Procedure.Check,
      (∀ v ∈ m.values.flatMap (fun chk => annotTyVars chk.expr), v ∈ ([] : List String)) →
      ∀ x ∈ m.toList, DefInline.annGround x.2.expr = true := fun m hm x hx =>
    annGround_of_annotTyVars (fun v hv => hm v (List.mem_flatMap.2 ⟨x.2, by
      rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hx, hv⟩)) rfl
  have hpre := hck q.spec.preconditions fun v hv => hbound v (by
    unfold procCollect; exact List.mem_append_left _ (List.mem_append_left _ hv))
  have hpost := hck q.spec.postconditions fun v hv => hbound v (by
    unfold procCollect; exact List.mem_append_left _ (List.mem_append_right _ hv))
  have hbody : ∀ v ∈ bodyCollect annotTyVars LMonoTy.freeVars q.body, v ∈ ([] : List String) :=
    fun v hv => hbound v (by unfold procCollect; exact List.mem_append_right _ hv)
  rw [hb] at hbody
  -- The expressions of `g`'s commands and conditional jumps.
  have hg : ∀ lb ∈ g.blocks, ∀ e, ((∃ c ∈ lb.2.cmds, e ∈ Statement.cmdExprs c) ∨
      ∃ lt lf md, lb.2.transfer = .condGoto e lt lf md) → DefInline.annGround e = true := by
    intro lb hlb e he
    refine annGround_of_annotTyVars (fun v hv => hbody v (List.mem_flatMap.2 ⟨lb, hlb, ?_⟩)) rfl
    obtain ⟨l, b⟩ := lb
    rcases he with ⟨c, hc, he⟩ | ⟨lt, lf, md, ht⟩
    · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, ?_⟩))
      unfold cmdCollect
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hv⟩)
    · refine List.mem_append_right _ ?_
      dsimp only at ht ⊢
      rw [ht]
      exact hv
  rw [List.all_eq_true]
  intro e he
  rcases mem_cfgExprs_wrapProcCFG he with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, -, rfl⟩ | ⟨lb, hlb, he⟩
  · rfl
  · exact hpre x hx
  · exact hpost x hx
  · exact hg lb hlb e he

open Imperative.Specification.Transform in
/-- **The symexec phase's obligation procedure over-approximates the checked CFG body of a
    procedure**, in the form of the passive VC generator's per-procedure theorem
    (`PassiveVC.obligationProc_cfg_overapproximatesTraces`). Let `q` be a procedure with the CFG
    body `g` whose formals have distinct names none named `old x` (`hfo`), with no cycle reachable
    from its entry (`hcyc`, the check `Program.noCFGCycles` makes), whose reads are scoped as the
    type checker scopes them (`hscope`, which gives distinct labels), whose pre- and postconditions
    are typed (`hspec`), which makes no call (`hnc`), whose wrapped CFG (`wrapProcCFG`) has ground
    annotations (`hag`), and none of whose names the run's symbols could take (`hfree`); let the
    axioms declared before `q` in `p` be closed (`hcl`). Let the declarations of `p` evaluate to `E`
    (`hE`), whose factory meets `ExplorerFactoryOK` (`hF`) and at instances of whose functions the
    wrapped CFG's commands and conditional jumps annotate operators (`hops`); let the symexec
    phase's run of `q` (`symExecProcRun`) be complete with result `r0` (`hr0`, `hc0`). Then
    `PassiveVC.verifyCFG q g`, when it satisfies `CFGPre`, is over-approximated by the obligation
    procedure body the phase writes from `r0` (`symExecOblBody`), run in
    `PassiveVC.coreBlockTerminalExits`, from every entry related by `SymExecEntry`:
    * every finite run has a finite run of the body reflecting its last failure up to metadata
      (`ClaimReflectedMdExt`);
    * every terminating run, and so every exiting one, has a terminating run of the body;
    * the body satisfies `BlockInitEnvWF (PassiveVC.cfgTgtParams params)` there. -/
theorem symExecProc_cfg_overapproximatesTraces {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {g : Core.DetCFG}
    {o : Bool} (hb : q.body = .cfg g o) (hfo : ProcFormalsOK q)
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
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E) (fun _ _ => True) (Core.Logic.EventLang.coreCFG π)
      (PassiveVC.coreBlockTerminalExits π) (fun _ => some (symExecOblBody p q r0))
      (fun c => c = PassiveVC.verifyCFG q g ∧ PassiveVC.CFGPre c)
      params (PassiveVC.cfgTgtParams params) :=
  symExecProc_cfg_overapproximatesTraces_gen hb hfo hcyc hscope hspec hnc hag hcl hfree hE hF hops
    hr0 hc0 (markOnlyMd_ext (checkCounts p)) rfl rfl π π params

/-- **A failing run of a checked CFG body needs an obligation**: under the conditions of
    `symExecProc_cfg_overapproximatesTraces`, from an entry that meets `SymExecEntryAt`, a run of
    `PassiveVC.verifyCFG q g` that claims a failure makes the phase's run of `q` have an
    obligation. -/
private theorem cfg_claim_obligations {options : VerifyOptions}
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
    {ρ : Imperative.Env Expression} (hent : SymExecEntryAt p q E ρ)
    (hwf : Core.Logic.CFGInitEnvWF params (PassiveVC.verifyCFG q g) ρ)
    (hCP : PassiveVC.CFGPre (PassiveVC.verifyCFG q g))
    {c : CFGConfig String Command Expression} {trace : Trace Expression}
    (hrun : StepCFGStarE Expression (EvalCommandE π)
      (.atBlock (PassiveVC.verifyCFG q g) (PassiveVC.verifyCFG q g).entry ρ) trace c)
    {k : Bool} {t : AssertId Expression} {e : Expression.Expr} (hk : WP.ClaimK k t e trace) :
    r0.obligations ≠ [] := by
  obtain ⟨-, hX⟩ := hent
  let Mx := withTable ρ.factory E.exprEnv.config.factory
    (ContextualRewrite.modelOf_of_extrasModeled rfl hX)
  have hMx : SameEval ρ.factory Mx := sameEval_withTable _ _ _
  obtain ⟨trace1, e1, hk1, -, hm⟩ := cfg_failure_matched hb hfo hcyc hscope hspec
    hnc hag hfree hE hF hops hr0 hc0 hwf hCP hrun hk hMx rfl
  obtain ⟨evs0, ev, rfl, hA, hf, -⟩ := hk1
  have hφ := hMx.preserves
  have hA' : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) ()
      (evs0.map (Event.mapFactory (swapFactory ρ.factory Mx))) :=
    (Trace.AssumptionsHold.mapFactory_iff fun e _ =>
      (evalInterp_holds_mapFactory hφ e.condition).symm).1 hA
  obtain ⟨i, o, ho, -, -⟩ := hm evs0 _ rfl hA' (by
    intro a h
    cases ev with
    | assume _ => exact hf
    | assert _ | check _ | cover _ => cases h)
  obtain ⟨j, n, hj, hon⟩ := mem_chainObls i o ho
  exact List.ne_nil_of_mem (Result.mem_obligations_of_node hj hon)

open Imperative.Specification.Transform Specification.Analysis in
/-- **The symexec phase over-approximates the checked CFG body of a procedure**, in per-path
    mode. Let the phase run on a well-typed program `p` (global scopes bind nothing) with output
    `p'`, and let `q` be a procedure of `p` with the CFG body `g`, none of whose formals is named
    `old x` (`hio`). Assume that the explored factory meets `ExplorerFactoryOK` (`hfac`), that
    the commands and conditional jumps of `q`'s wrapped CFG (`wrapProcCFG`) annotate operators at
    its instances (`hops`) and that the recorded identifier prefixes are trusted soundly
    (`htrust`). Then the declarations of `p` evaluate to an environment `E`, and the phase's run
    of `q` (`symExecProcRun`) has a result `r0` such that, for the obligation procedure body the
    phase writes from it (`symExecOblBody p q r0`):
    * when `r0` has obligations, the obligation procedure of `q` with that body is in `p'`;
    * when `r0` has none, no run of `PassiveVC.verifyCFG q g`, from an entry related by
      `SymExecEntry p q E` where it satisfies `CFGPre` and `CFGInitEnvWF`, claims a failure
      (`SymExecNoFailureCFG`);
    * `PassiveVC.verifyCFG q g`, when it satisfies `CFGPre`, is over-approximated by the body, run
      in `PassiveVC.coreBlockTerminalExits`, from every entry related by `SymExecEntry p q E`
      (`symExecProc_cfg_overapproximatesTraces`). -/
theorem symExecPhase_cfgProc_overapproximatesTraces {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options moreFns policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    {C : LContext CoreLParams} {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped C ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) {g : Core.DetCFG} {o : Bool}
    (hb : q.body = .cfg g o)
    (hio : FormalsNotOld q)
    (hfac : ∀ E, symExecDeclEnv options p moreFns = some E →
      ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : ∀ E, symExecDeclEnv options p moreFns = some E →
      (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
        (opsInstantiated E.exprEnv.config.factory) = true)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p moreFns = some E ∧ ∃ r0,
      symExecProcRun options p moreFns (symExecFree s p) q = some r0 ∧
      (r0.obligations ≠ [] → Decl.obligationProc q.header.name (symExecOblBody p q r0) ∈
        p'.decls) ∧
      (r0.obligations = [] → SymExecNoFailureCFG p q E g π params) ∧
      OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
        (SymExecEntry p q E) (fun _ _ => True) (Core.Logic.EventLang.coreCFG π)
        (PassiveVC.coreBlockTerminalExits π) (fun _ => some (symExecOblBody p q r0))
        (fun c => c = PassiveVC.verifyCFG q g ∧ PassiveVC.CFGPre c)
        params (PassiveVC.cfgTgtParams params) := by
  have hnd := hpwt.1 .proc
  have hcl := axiomsBefore_closed hpwt hts0 q
  obtain ⟨C0, hproc⟩ := hpwt.procWellTyped hmem
  have hwfq : ProcFormalsOK q := ⟨hproc.inputsNodup, hproc.outputsNodup, hio⟩
  have hfree := procNamesFree_of_symExecFree_cfg htrust hmem hproc hts0 hb
  have hna : q.body.isAbstract = false := by rw [hb]; rfl
  obtain ⟨hreq, E, hEenv, r0, hrun0, hcomp, hoblMem⟩ :=
    symExecPhase_procRun hrun hpol hnd hmem hna
  have hcyc := cyc_of_requires hreq hmem hb
  have hnc := cfgNoCall_of_requires hreq hmem hb
  have hspec : ProcSpecTyped q :=
    ⟨C0, ts0, hts0, hproc.preconditionsTyped, hproc.postconditionsTyped⟩
  have hmono := mono_of_requires hreq hmem
  have hag := wrapProcCFG_annGround hproc.annotTyVarsBound hb hmono
  have hbt := hproc.bodyTyped
  rw [hb] at hbt
  have hscope : CFGScopes q g := by
    cases hbt with
    | cfg _ R Γ _ hW => exact ⟨p, C0, ts0, R, Γ, hts0, hW⟩
  have hF := hfac E hEenv
  have hops := hops E hEenv
  refine ⟨E, hEenv, r0, hrun0, hoblMem,
    fun h0 ρ₀ _ hR hCP hwf cfg trace hr hk => ?_,
    symExecProc_cfg_overapproximatesTraces hb hwfq hcyc hscope hspec hnc hag
      hcl hfree hEenv hF hops hrun0 hcomp π params⟩
  · obtain ⟨-, hent⟩ := hR
    obtain ⟨k, t, e, hk⟩ := hk
    exact cfg_claim_obligations hb hwfq hcyc hscope hspec hnc hag hfree hEenv hF hops
      hrun0 hcomp hent hwf hCP hr hk h0

open Imperative.Specification.Transform Specification.Analysis in
/-- **The symexec phase checks every procedure**, structured or CFG, in per-path mode. Let the
    phase run on a well-typed program `p` (global scopes bind nothing) with output `p'`, and let
    `q` be a procedure of `p` whose body is not abstract, none of whose formals is named
    `old x` (`hio`). Assume that the explored factory meets `ExplorerFactoryOK` (`hfac`), that
    `q`'s checked body annotates operators at its instances (`hops`, `ProcOpsOK`) and that the
    recorded identifier prefixes are trusted soundly (`htrust`). Then the declarations of `p`
    evaluate to an environment `E`, and either `p'` has an obligation procedure for `q` whose
    body over-approximates `q`'s checked source, or no run of that source claims a failure
    (`SymExecChecksProc`). The source is `PassiveVC.verifyStmts q body` for a structured body,
    or `PassiveVC.verifyCFG q g` when it meets `PassiveVC.CFGPre`. -/
theorem symExecPhase_checks_every_procedure {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options moreFns policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    {C : LContext CoreLParams} {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped C ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) (hab : q.body ≠ .abstract)
    (hio : FormalsNotOld q)
    (hfac : ∀ E, symExecDeclEnv options p moreFns = some E →
      ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : ∀ E, symExecDeclEnv options p moreFns = some E →
      ProcOpsOK E.exprEnv.config.factory q)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p moreFns = some E ∧
      SymExecChecksProc p p' q E π params := by
  rcases hb : q.body with ⟨body, opq⟩ | ⟨g, o⟩ | _
  · obtain ⟨E, hE, h⟩ := symExecPhase_checks_every_structured_procedure hrun hpol hpwt hts0
      hmem hb hio hfac (fun E hE => by have h := hops E hE; simp only [ProcOpsOK, hb] at h; exact h)
      htrust π params
    have hsp := structuredPre_of_run hrun hpwt hts0 hmem hb
    refine ⟨E, hE, ?_⟩
    rcases h with ⟨ss', hm, hov⟩ | hno
    · exact .inl ⟨ss', hm, .inl ⟨body, opq, hb,
        overapprox_of_structuredPre hsp hov fun _ h => h⟩⟩
    · exact .inr (.inl ⟨body, opq, hb, hno⟩)
  · obtain ⟨E, hE, r0, -, hem, hno, hov⟩ :=
      symExecPhase_cfgProc_overapproximatesTraces hrun hpol hpwt hts0 hmem hb hio hfac
        (fun E hE => by have h := hops E hE; simp only [ProcOpsOK, hb] at h; exact h)
        htrust π params
    refine ⟨E, hE, ?_⟩
    by_cases h : r0.obligations = []
    · exact .inr (.inr ⟨g, o, hb, hno h⟩)
    · exact .inl ⟨_, hem h, .inr ⟨g, o, hb, hov⟩⟩
  · exact absurd hb hab

/-! ## Discharging `hfac` and `hops` for a well-typed program -/

/-- The expressions of a procedure's checked body hold no datatype value in a constant: for a
    structured body, its statements wrapped in the contract (`stmtNoDataLits`); for a CFG body,
    the commands and conditional jumps of the wrapped CFG (`wrapProcCFG`). -/
@[expose] def ProcNoDataLits (q : Procedure) : Prop :=
  match q.body with
  | .structured body _ => Block.allSubstmts stmtNoDataLits (q.contractWrapped body) = true
  | .cfg g _ => (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
      (fun e => e.getConsts.all (!·.hasData)) = true
  | .abstract => True

/-- **The checked body of a procedure passes `ProcOpsOK`** under the factory the symexec phase
    explores under, for a program well typed from `initTyContext` that declares no datatype, run
    without extra functions, when it holds no datatype value in a constant (`ProcNoDataLits`). -/
private theorem symExecDeclEnv_procOpsOK_of_typed {options : VerifyOptions} {p : Program} {E : Env}
    {ts0 : TypeSpec.TypeScopes} (hpwt : TypeSpec.ProgramWellTyped initTyContext ts0 p)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    (hE : symExecDeclEnv options p Lambda.FactoryG.default = some E)
    {q : Procedure} {md : MetaData Expression} (hmem : Decl.proc q md ∈ p.decls)
    (hlit : ProcNoDataLits q) : ProcOpsOK E.exprEnv.config.factory q := by
  revert hlit
  unfold ProcNoDataLits ProcOpsOK
  rcases hb : q.body with ⟨body, opq⟩ | ⟨g, o⟩ | _ <;> intro hlit
  · exact symExecDeclEnv_stmtOpsOK_of_typed hpwt hdt hE hmem hb hlit
  · exact symExecDeclEnv_cfgOpsOK_of_typed hpwt hdt hE hmem hb hlit
  · trivial

open Imperative.Specification.Transform Specification.Analysis in
/-- **The symexec phase checks every procedure of a well-typed program**, structured or CFG, run
    without extra functions: `symExecPhase_checks_every_procedure` for a program well typed from
    `initTyContext` that declares no datatype and only monomorphic functions. The factory and
    operator premises are discharged (`symExecDeclEnv_explorerFactoryOK_of_typed`,
    `symExecDeclEnv_procOpsOK_of_typed`); a CFG body's source still needs `PassiveVC.CFGPre`. It
    assumes that no constant in the expressions of `p`'s declarations (`hflit`) or of `q`'s
    checked body (`hlit`, `ProcNoDataLits`) holds a datatype value. -/
theorem symExecPhase_checks_every_procedure_of_typed {options : VerifyOptions}
    {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options Lambda.FactoryG.default policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped initTyContext ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    (hfmono : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, f.typeArgs = [])
    (hflit : (p.decls.all fun d => d.ownExprs.all fun e => e.getConsts.all (!·.hasData)) = true)
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) (hab : q.body ≠ .abstract)
    (hio : FormalsNotOld q) (hlit : ProcNoDataLits q)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p Lambda.FactoryG.default = some E ∧
      SymExecChecksProc p p' q E π params :=
  symExecPhase_checks_every_procedure hrun hpol hpwt hts0 hmem hab hio
    (fun _ hE => symExecDeclEnv_explorerFactoryOK_of_typed hpwt hts0 hE hdt hfmono
      (funcBodies_noDataLits hflit))
    (fun _ hE => symExecDeclEnv_procOpsOK_of_typed hpwt hdt hE hmem hlit) htrust π params

open Imperative.Specification.Transform Specification.Analysis in
/-- **The symexec phase checks every procedure of a well-typed program that declares no function
    and no datatype**, run without extra functions: `symExecPhase_checks_every_procedure_of_typed`
    with its conditions on functions vacuous. -/
theorem symExecPhase_checks_every_procedure_of_noFuncs {options : VerifyOptions}
    {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options Lambda.FactoryG.default policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped initTyContext ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls) (hnf : ∀ d ∈ p.decls, d.funcs = [])
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) (hab : q.body ≠ .abstract)
    (hio : FormalsNotOld q) (hlit : ProcNoDataLits q)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p Lambda.FactoryG.default = some E ∧
      SymExecChecksProc p p' q E π params :=
  symExecPhase_checks_every_procedure hrun hpol hpwt hts0 hmem hab hio
    (fun _ hE => symExecDeclEnv_explorerFactoryOK_of_typed hpwt hts0 hE hdt
      (fun d hd f hf => by rw [hnf d hd] at hf; cases hf)
      (fun d hd f hf => by rw [hnf d hd] at hf; cases hf))
    (fun _ hE => symExecDeclEnv_procOpsOK_of_typed hpwt hdt hE hmem hlit) htrust π params

open Imperative.Specification.Transform Specification.Analysis in
/-- **The symexec phase checks every procedure of a program the type checker returns**, run
    without extra functions: `symExecPhase_checks_every_procedure_of_typed` for the phase run on
    the output `p` of `Core.typeCheck`, whose typing (`typeCheck_sound_output`,
    `default_types_find?`) and formals (`typeCheck_output_ioNotOld`) the type checker
    establishes. What remains: the CFG analyses of the input are correct (`hana`), the run is in
    per-path mode (`hpol`) with sound trust in the recorded identifier prefixes (`htrust`), `p`
    declares no datatype (`hdt`) and only monomorphic functions (`hfmono`), and no constant of the
    declarations' expressions (`hflit`) or of `q`'s checked body (`hlit`) holds a datatype
    value. -/
theorem symExecPhase_checks_every_procedure_of_typeCheck
    {options tcOptions : VerifyOptions} {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {program p p' : Program}
    (htc : Core.typeCheck tcOptions program = .ok p) (hana : program.CFGAnalysesCorrect)
    (hrun : (symExecPipelinePhase options Lambda.FactoryG.default policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    (hfmono : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, f.typeArgs = [])
    (hflit : (p.decls.all fun d => d.ownExprs.all fun e => e.getConsts.all (!·.hasData)) = true)
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) (hab : q.body ≠ .abstract) (hlit : ProcNoDataLits q)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p Lambda.FactoryG.default = some E ∧
      SymExecChecksProc p p' q E π params :=
  symExecPhase_checks_every_procedure_of_typed hrun hpol
    (typeCheck_sound_output tcOptions program p htc hana).1 default_types_find? hdt hfmono hflit
    hmem hab (typeCheck_output_ioNotOld tcOptions program p _ _ htc q md hmem) hlit htrust π params

end -- public section

end Core.SymExec
