/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.OverapproxProc
public import Strata.Languages.Core.PathExplorer.OblEnd
public import Strata.Languages.Core.PipelinePhaseProps
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorer.PhaseRun
import all Strata.Languages.Core.PathExplorer.OverapproxProc
import all Strata.Languages.Core.PathExplorer.RefSemEntry
import Strata.Languages.Core.PathExplorer.RefSemWellTypedAnn
import Strata.Transform.PassiveVCStructuredPreTypeCheck
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.Languages.Core.PathExplorer.TreeRun
import all Strata.Languages.Core.PathExplorer.Typing
import all Strata.Languages.Core.Verifier
import Strata.Languages.Core.ProgramFactProps
public import Strata.Languages.Core.PathExplorer.FactoryOK
public import Strata.Languages.Core.PathExplorer.OpsTyped
import Strata.DL.Imperative.StmtProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.BigStep.Adequacy
import Strata.Languages.Core.Logic.LangDefProps
public import Strata.Transform.WP.WPCoreCorrect
import Strata.Transform.CoreSpecificationProps
import Strata.Languages.Core.Typing.Soundness.Core
import Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorer.ProcStart

/-! # The symexec phase over-approximates the checked bodies of procedures

These theorems cover the path explorer (`--vcgen symexec`) in per-path mode
(`--vcgen symexec:per-path`, merge policy `.never`); its default mode, `merged`, is not yet
covered. The symexec phase (`symExecPipelinePhase`) writes, for each procedure `q` of its input
with a structured body and obligations, an obligation procedure whose body is `symExecOblBody`.
This module proves that body over-approximates the statement list checking `q`'s body against its
contract (`PassiveVC.verifyStmts`), in the framework of `Strata/Transform/Specification.lean`
(`OverapproximatesTraces2UptoWhen`):

* `symExecProc_structured_overapproximatesTraces`: for the symexec phase's run of one procedure;
* `symExecPhase_structuredProc_overapproximatesTraces`: for a run of the symexec phase, with the
  body written from the phase's run of the procedure (`symExecProcRun`), the obligation procedure in
  the output when the run has obligations, and no failing run of the checked body when it has
  none;
* `symExecPhase_checks_every_structured_procedure`: the disjunction of the two cases
  (`SymExecChecks`: an obligation procedure over-approximates, or `SymExecNoFailure`), in the
  spirit of `PassiveVC.passiveVCPipelinePhase_checks_every_procedure`;
* `symExecPhase_checks_every_structured_procedure_of_typed`: the same for a program well typed from
  the type checker's initial context that declares no datatype and only monomorphic functions, run
  without extra functions, with `hfac` and `hops` discharged
  (`PathExplorer/OpsTyped`) and `StructuredPre` dropped from the source predicate;
  `symExecPhase_checks_every_structured_procedure_of_noFuncs`, its case of a program that declares
  no function;
* `symExecPhase_checks_every_structured_procedure_of_typeCheck`: `_of_typed` for the phase run on
  the program `Core.typeCheck` returns, with the typing premises and `hio` discharged.

The target is the obligation procedure's body itself, as the phase emits it
(`Decl.obligationProc`, `symExecOblBody`); the proofs run it as a block and drop the block
(`Specification.overapproximatesTraces_body_of_block`). On the way, the obligation procedure
body runs to its end (`symExecProc_terminates`). The target runs from `SymExecEntry`
(`PathExplorer/PhaseRun`): the source's factory and the empty store, from a source entry meeting
`SymExecEntryAt`, where the axioms and `distinct` declarations before `q` hold and the factory
models the functions of the explored factory's table beyond its own. The verifier's entry
(`ContextualRewrite.VerifierEntry`), with the extra functions modeled as the contextual rewrite
phase's theorems ask, is such an entry (`SymExecEntry.of_verifierEntry`), and one exists
wherever the axioms and `distinct` declarations before `q` hold under the explored factory's
table (`SymExecEntry.of_factory`).

The lemmas about one procedure's run that the proofs read (the typing of the explorer's start
store, the typing of the run's nodes, termination, and the over-approximation for an entry
relation) are in `PathExplorer/ProcStart`.

**Premises.** The phase theorems take:
* `hfac`: the factory the symexec phase explores under meets `ExplorerFactoryOK`; `hops`: the
  statements a run executes annotate operators at instances of its functions (`stmtOpsOK`).
  `PathExplorer/OpsTyped` proves both for a program well typed from `initTyContext`, without
  datatypes, with monomorphic functions, run without extra functions, whose function bodies and
  checked statements hold no datatype value in a constant (`stmtNoDataLits`).
* `htrust`: the transform state trusts the input's recorded identifier prefixes only when they
  cover its internal names (`IdentPrefixTrustSound`).
* `hio`: no formal of `q` is named `old x` (`FormalsNotOld`, the `ProcFormalsOK.ioNotOld` field
  of the facts about `q`'s formals the proofs read); `TypeSpec.ProcWellTyped` gives the other two
  fields, and the per-procedure theorem takes all of them.
* The per-procedure theorem takes a body without calls and without loops (`hnc`, `hnl`); the
  phase theorems derive both from the facts the phase requires (`symExecRequires`). As in the
  passive VC generator, the proof first frames a run of the checked statements to the empty
  store (`PassiveVC.frame_run`), which needs a loop-free list.
* `TypeSpec.ProgramWellTyped` of the input, in global scopes that bind nothing (`hpwt`,
  `hts0`). In `symExecProc_structured_overapproximatesTraces`,
  `symExecPhase_structuredProc_overapproximatesTraces` and
  `symExecPhase_checks_every_structured_procedure`, the source predicate also asks
  `PassiveVC.StructuredPre` of the checked statements, as the passive VC generator's theorems do.
  It
  follows from `hpwt`, `hts0` and the monomorphism the phase requires
  (`PassiveVC.structuredPre_verifyStmts_of_procWellTyped`), and the corollaries `_of_typed`,
  `_of_noFuncs` and `_of_typeCheck` drop it.

**At the type checker's output.** The output of `Core.typeCheck` is well typed in the scopes
`TEnv.default` starts from, which bind nothing (`typeCheck_sound_output`,
`default_types_find?`), and no formal of its procedures is named `old x`
(`typeCheck_output_ioNotOld`): `symExecPhase_checks_every_structured_procedure_of_typeCheck` runs
the phase on that output. Under `--vcgen symexec` the pipeline runs other phases in between: those
of `transformLinkedPhases` (`eraseAscriptions`, the procedure filters, `cfgLoopElim`, `callElim`,
`termCheck`, `precondElim`, `seqTotalize`, `insertLoopInvariantAsserts`, `loopElim`) and of
`preSymbolicEvalPipelinePhases` (`genOpaqueTypeParams`, `monomorphizeFunctions`, `simplify`,
`nondetElim`). Mainline states that a phase keeps programs well typed
(`Specification.PhasePreservesWellTypedWhen`, composed along a list of phases by
`Specification.Analysis.PhasesRun.preservesWellTyped`) and proves it of
`insertLoopInvariantAsserts`, `loopElim` and `genOpaqueTypeParams`
(`InsertLoopInvAsserts.insertLoopInvariantAssertsPipelinePhase_preservesWellTyped`,
`LoopElim.loopElimPipelinePhase_preservesWellTyped`,
`GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesWellTyped`); the other phases of
the two lists have no such lemma, and no lemma carries `hio` across a phase.

**Limitations.**
* Per-path mode only: the merge policy is `.never` (`hpol`); the default mode, `merged`, is not
  covered.
* The theorems are about programs the phase accepts. On a program it does not accept (loops,
  calls, polymorphic procedures, an incomplete run: `failedRequires`, `symExecIncomplete`), the
  phase throws, and no verdict is reported.
* Structured bodies only.
* No theorem covers the contents of the lemmas' obligation procedure (`…$lemmas`,
  `…$lemmas$seg<k>`): each is about the obligation procedure named after an input procedure.
  That every obligation procedure's name is unique, given the input's unique names, is
  `symExecPhase_procLemmaNamesUnique`.
* `htrust` is an assumption that no lemma discharges along the pipeline:
  `identPrefixTrustSound_update` carries it across a phase that keeps the recorded prefixes
  covering the internal names (`PipelinePhase.KeepsIdentPrefixesCovered`), and no phase is
  proved to.
* The corollaries that discharge `hfac` and `hops`
  (`symExecPhase_checks_every_structured_procedure_of_typed`, `_of_noFuncs` and `_of_typeCheck`)
  exclude datatype declarations (`hdt`), extra functions and polymorphic functions (`hfmono`), and
  take no datatype value in the constants of the checked statements (`hlit`) and of the expressions
  the declarations carry outside their statements (`hflit`, in the form of `MonoPre.noDataLits`).
  Type checking rejects such constants (`LExpr.inferConst_hasData`); no lemma lifts that to the
  program `Core.typeCheck` returns, so `_of_typeCheck` takes `hlit` and `hflit`, as it takes `hdt`
  and `hfmono`. The type checker's soundness proofs record only that datatype values name
  constructors (`LExpr.CtorsIn`, `TypeSpec.ScopesAnnotAgree.ctorsKnown`), which a datatype
  constant can meet; deriving `hlit` and `hflit` needs the absence of datatype constants carried
  through those proofs, a follow-up.
* Only the direction from the input to the output: a procedure of the input has an obligation
  procedure in the output. There is no analogue of
  `PassiveVC.passiveVCPipelinePhase_overapproximatesTraces`, which goes from the output to the
  input.

**Differences from the passive VC generator's theorems**
(`PassiveVC.obligationProc_structured_overapproximatesTraces` and the phase theorems).
* The entry relation `SymExecEntry`, in place of `EmptyStoreEntry`. The obligation procedure
  body assumes the axioms before `q`.
* The target's gate is `BlockInitEnvWF (PassiveVC.cfgTgtParams params)`, every operator
  declared, in place of `BlockInitEnvWF (WP.wpTgtParams params)`: the obligation procedure body
  calls operators the explorer introduces, and goes to the solver, not to a later phase.
* The premises above, which the passive VC generator's theorems do not take.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-! ## The entry relation -/

/-- **The verifier's entry is a symexec entry**: an environment at the verifier's entry for `q`
    (`ContextualRewrite.VerifierEntry`) whose factory models the functions of `E`'s table beyond
    the table `q` sees, as the contextual rewrite phase's theorems ask, is related by
    `SymExecEntry` to itself with the empty store. -/
theorem SymExecEntry.of_verifierEntry {p : Program} {q : Procedure} {E : Env}
    {ρ : Imperative.Env Expression} (hv : ContextualRewrite.VerifierEntry p q ρ)
    (hX : ContextualRewrite.ExtrasModeled E.exprEnv.config.factory
      (p.factoryBeforeProcedure q.header.name.name) ρ.factory) :
    SymExecEntry p q E ρ { ρ with store := fun _ => none } :=
  ⟨rfl, hv.2, by rw [hv.1]; exact hX⟩

/-- **A symexec entry exists where the axioms hold under `E`'s table**: an environment whose
    factory's table is `E`'s and where the axioms and `distinct` declarations before `q` hold
    (`Specification.AxiomsBeforeProcedureDecl`) is related by
    `SymExecEntry` to itself with the empty store (`ContextualRewrite.extrasModeled_self`). -/
theorem SymExecEntry.of_factory {p : Program} {q : Procedure} {E : Env}
    {ρ : Imperative.Env Expression} (hf : ρ.factory.factory = E.exprEnv.config.factory)
    (hax : Specification.AxiomsBeforeProcedureDecl q.header.name.name p ρ) :
    SymExecEntry p q E ρ { ρ with store := fun _ => none } :=
  ⟨rfl, hax, by rw [hf]; exact ContextualRewrite.extrasModeled_self hf⟩

/-- **No run of the statements checking `q`'s body against its contract claims a failure**
    (`PassiveVC.verifyStmts`, run under `π`), from an entry related by `SymExecEntry p q E`
    where they meet `initEnvWF`. -/
@[expose] def SymExecNoFailure (p : Program) (q : Procedure) (E : Env) (body : List Statement)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) : Prop :=
  ∀ ρ₀ ρ₀', SymExecEntry p q E ρ₀ ρ₀' →
    (Core.Logic.EventLang.coreBlock π).initEnvWF params (PassiveVC.verifyStmts q body) ρ₀ →
    ∀ cfg trace, (Core.Logic.EventLang.coreBlock π).traceStar
      ((Core.Logic.EventLang.coreBlock π).stmtCfg (PassiveVC.verifyStmts q body) ρ₀) trace cfg →
    ¬ ∃ k t e, WP.ClaimK k t e trace

open Imperative.Specification.Transform in
/-- **`q` is checked in `p'`**: an obligation procedure of `q` in `p'` over-approximates the
    statements checking `q`'s body against its contract when they meet `pre`, from every entry
    related by `SymExecEntry p q E`, with gate `PassiveVC.cfgTgtParams params`; or no run of
    those statements claims a failure (`SymExecNoFailure`). -/
@[expose] def SymExecChecks (p p' : Program) (q : Procedure) (E : Env) (body : List Statement)
    (pre : List Statement → Prop) (π : String → Option Procedure)
    (params : Core.Logic.InitEnvWFParams) : Prop :=
  (∃ ss', Decl.obligationProc q.header.name ss' ∈ p'.decls ∧
    OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E) (fun _ _ => True) (Core.Logic.EventLang.coreBlock π)
      (Core.Logic.EventLang.coreBlock π) (fun _ => some ss')
      (fun ss => ss = PassiveVC.verifyStmts q body ∧ pre ss)
      params (PassiveVC.cfgTgtParams params)) ∨
  SymExecNoFailure p q E body π params

open Imperative.Specification.Transform in
/-- **The symexec phase's obligation procedure over-approximates the checked body of a
    procedure**, in the form of the passive VC generator's per-procedure theorem
    (`PassiveVC.obligationProc_structured_overapproximatesTraces`). Let `q` be a procedure with
    the structured body `body` without calls (`hnc`) or loops (`hnl`), whose formals have
    distinct names none named `old x` (`hfo`), whose body `PassiveVC.typeOldSnapshots` keeps
    (`hsnap`), whose contract-wrapped statements have ground annotations (`hag`), and none of
    whose names the run's symbols could take (`hfree`); let the axioms declared before `q` in
    `p` be closed (`hcl`). Let the declarations of `p` evaluate to `E` (`hE`), whose factory
    meets `ExplorerFactoryOK` (`hF`) and at instances of whose functions `q`'s contract-wrapped
    statements annotate operators (`hops`); let the symexec phase's run of `q`
    (`symExecProcRun`) be complete with result `r0` (`hr0`, `hc0`). Then the statement list
    checking `q`'s body against its contract (`PassiveVC.verifyStmts`), when it satisfies
    `StructuredPre`, is over-approximated by the obligation procedure body the phase writes
    from `r0` (`symExecOblBody`), from every entry related by `SymExecEntry`:
    * every finite run has a finite run of the body reflecting its last failure up to metadata
      (`ClaimReflectedMdExt`);
    * every terminating run has a terminating run of the body;
    * there is no exiting run;
    * the body satisfies `BlockInitEnvWF (PassiveVC.cfgTgtParams params)` there. -/
theorem symExecProc_structured_overapproximatesTraces {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {body : List Statement}
    {opq : Bool} (hb : q.body = .structured body opq)
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    (hfo : ProcFormalsOK q)
    (hnc : Statements.noCalls body = true) (hnl : Block.noLoops body = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {r0 : Result} (hr0 : symExecProcRun options p moreFns free q = some r0)
    (hc0 : r0.completeness = .complete)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E) (fun _ _ => True) (Core.Logic.EventLang.coreBlock π)
      (Core.Logic.EventLang.coreBlock π) (fun _ => some (symExecOblBody p q r0))
      (fun ss => ss = PassiveVC.verifyStmts q body ∧ PassiveVC.StructuredPre ss)
      params (PassiveVC.cfgTgtParams params) :=
  symExecProc_structured_overapproximatesTraces_gen hb hsnap hag hfo hnc hnl hcl hfree hE hF
    hops hr0 hc0 (markOnlyMd_ext (checkCounts p)) rfl rfl π π params

/-- **A failing run of a procedure's checked body needs an obligation**: under the conditions of
    `symExecProc_structured_overapproximatesTraces`, from an entry that meets `SymExecEntryAt`, a
    run of the statement list
    checking `q`'s body against its contract that claims a failure makes the marked run `r'`
    have an obligation. -/
private theorem symExecProc_claim_obligations {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {body : List Statement}
    {opq : Bool} (hb : q.body = .structured body opq)
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts q body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    (hwfq : ProcFormalsOK q)
    (hnc : Statements.noCalls body = true) (hnl : Block.noLoops body = true)
    (hfv : Block.freeVars (PassiveVC.verifyStmts q body) = [])
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {r0 : Result} (hr0 : symExecProcRun options p moreFns free q = some r0)
    (hc0 : r0.completeness = .complete)
    {mark : String → MetaData Expression → MetaData Expression}
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext) {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md })
    {π : String → Option Procedure} {params : Core.Logic.InitEnvWFParams}
    {ρ₀ : Imperative.Env Expression}
    (hent : SymExecEntryAt p q E ρ₀)
    (hwf : (Core.Logic.EventLang.coreBlock π).initEnvWF params (PassiveVC.verifyStmts q body) ρ₀)
    {cfg : Config Expression Command} {trace : Trace Expression}
    (hrun : (Core.Logic.EventLang.coreBlock π).traceStar
      ((Core.Logic.EventLang.coreBlock π).stmtCfg (PassiveVC.verifyStmts q body) ρ₀) trace cfg)
    {k : Bool} {t : AssertId Expression} {e : Expression.Expr} (hk : WP.ClaimK k t e trace) :
    r'.obligations ≠ [] := by
  obtain ⟨hnd, hdis⟩ := inout_olds_wf hwfq
  exact (symExecProc_structured_failingPrefix (πo := π) hb hwt hsnap hag hwfq hnc hnl hcl hfree hE
    hF hops hr0 hc0 hmark hr' hu' hnd hdis hwf.toWellFormedSemanticEval hfv
    (fun x hx => Option.isNone_iff_eq_none.1 (hwf.defsUndefined x hx)) hent hrun hk).1

/-! ## The symexec phase -/

/-- A successful run of the symexec phase's obligation program found no required fact failing. -/
private theorem symExec_requires {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams}
    {policy : Option MergePolicy} {p P : Program} {stats : Statistics} {free : Bool}
    {pfx : List String}
    (h : symExecObligationProgramWithPrefixes options p moreFns policy free = .ok (P, stats, pfx)) :
    failedRequires p = [] := by
  unfold symExecObligationProgramWithPrefixes at h
  simp only [symExecRunProc] at h
  cases hreq : failedRequires p with
  | nil => rfl
  | cons => simp only [hreq] at h; exact absurd h nofun

/-- A required fact with an executable check holds of a program none of whose required facts
    fails. -/
private theorem check_of_requires {p : Program} (h : failedRequires p = [])
    {f : ProgramFact} (hf : f ∈ symExecRequires) {chk : Program → Bool}
    (hc : f.check? = some chk) : chk p = true := by
  have hfilter := List.filter_eq_nil_iff.1 h f hf
  simp only [hc, Bool.not_eq_true', Bool.not_eq_false] at hfilter
  cases hh : chk p
  · exact absurd hh (by simpa using hfilter)
  · rfl

/-- The structured body of a procedure of a program the symexec phase accepts makes no call. -/
private theorem noCall_of_requires {p : Program} (h : failedRequires p = []) {q : Procedure}
    {md : MetaData Expression} (hq : Decl.proc q md ∈ p.decls) {body : List Statement}
    {opq : Bool} (hb : q.body = .structured body opq) :
    Statements.noCalls body = true :=
  Program.allStatements_of_proc (check_of_requires h (f := .noCalls) (by simp [symExecRequires])
    rfl) hq hb

/-- The structured body of a procedure of a program the symexec phase accepts has no loop. -/
private theorem noLoop_of_requires {p : Program} (h : failedRequires p = []) {q : Procedure}
    {md : MetaData Expression} (hq : Decl.proc q md ∈ p.decls) {body : List Statement}
    {opq : Bool} (hb : q.body = .structured body opq) :
    Block.noLoops body = true :=
  Program.allStatements_of_proc (check_of_requires h (f := .noLoops) (by simp [symExecRequires])
    rfl) hq hb

/-- A procedure of a program the symexec phase accepts has no type parameters. -/
private theorem mono_of_requires {p : Program} (h : failedRequires p = []) {q : Procedure}
    {md : MetaData Expression} (hq : Decl.proc q md ∈ p.decls) : q.header.typeArgs = [] := by
  have hp := check_of_requires h (f := .noPolymorphicProcedures) (by simp [symExecRequires]) rfl
  simp only [Program.noPolymorphicProcedures, List.all_eq_true] at hp
  have := hp _ hq
  simpa using this

/-- Marking single checks (`markOnlyObls`) keeps whether a run has obligations. -/
private theorem markOnlyObls_obligations_eq_nil
    (counts : Std.HashMap (Imperative.AssertId Expression) Nat) (r : Result) :
    (markOnlyObls counts r).obligations = [] ↔ r.obligations = [] := by
  simp [markOnlyObls, Result.obligations, List.flatMap_eq_nil_iff]

open Imperative.Specification.Transform Specification.Analysis in
/-- **The symexec phase over-approximates the checked body of a procedure**, in per-path mode,
    in the form of the passive VC generator's phase theorems
    (`PassiveVC.passiveVCPipelinePhase_checks_every_procedure`). Let a run of the symexec phase
    (`symExecPipelinePhase`, merge policy `.never`) from a state `s` whose trust in the recorded
    identifier prefixes is sound for `p` (`IdentPrefixTrustSound`) turn `p` into `p'`, where `p`
    is well typed (`TypeSpec.ProgramWellTyped`) in global scopes that bind nothing, and let `q`
    be a procedure of `p` with a structured body, no formal of which is named `old x` (`hio`).
    Let the factory the phase explores under meet `ExplorerFactoryOK` (`hfac`), and let `q`'s
    contract-wrapped statements annotate operators at instances of its functions (`hops`). Then
    the declarations of `p` evaluate to an environment `E` (`symExecDeclEnv`, a function, so
    `E` is the one `hfac` and `hops` speak of), and the phase's run of `q` (`symExecProcRun`)
    has a result `r0` such that, for the obligation procedure body the phase writes from it
    (`symExecOblBody p q r0`):
    * when `r0` has obligations, the obligation procedure of `q` with that body is in `p'`;
    * when `r0` has none, no run of the statement list checking `q`'s body against its contract
      (`PassiveVC.verifyStmts`), from an entry related by `SymExecEntry p q E` where that list
      satisfies `initEnvWF`, claims a failure (`SymExecNoFailure`);
    * that statement list, when it satisfies `StructuredPre`, is over-approximated by the body
      from every entry related by `SymExecEntry p q E`
      (`symExecProc_structured_overapproximatesTraces`).

    At the output of `Core.typeCheck`, `hpwt` and `hts0` hold (`typeCheck_sound_output`, in the
    scopes `TEnv.default` starts from, which bind nothing, `default_types_find?`), and so does
    `hio` (`typeCheck_output_ioNotOld`). They are assumptions at this phase's input: of the
    phases the pipeline runs between type checking and this phase, only
    `insertLoopInvariantAsserts`, `loopElim` and `genOpaqueTypeParams` are proved to keep
    programs well typed (`Specification.PhasePreservesWellTypedWhen`), and none to keep `hio`. -/
theorem symExecPhase_structuredProc_overapproximatesTraces {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options moreFns policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    {C : LContext CoreLParams} {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped C ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq)
    (hio : FormalsNotOld q)
    (hfac : ∀ E, symExecDeclEnv options p moreFns = some E →
      ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : ∀ E, symExecDeclEnv options p moreFns = some E →
      Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p moreFns = some E ∧ ∃ r0,
      symExecProcRun options p moreFns (symExecFree s p) q = some r0 ∧
      (r0.obligations ≠ [] → Decl.obligationProc q.header.name (symExecOblBody p q r0) ∈
        p'.decls) ∧
      (r0.obligations = [] → SymExecNoFailure p q E body π params) ∧
      OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
        (SymExecEntry p q E) (fun _ _ => True) (Core.Logic.EventLang.coreBlock π)
        (Core.Logic.EventLang.coreBlock π) (fun _ => some (symExecOblBody p q r0))
        (fun ss => ss = PassiveVC.verifyStmts q body ∧ PassiveVC.StructuredPre ss)
        params (PassiveVC.cfgTgtParams params) := by
  have hnd := hpwt.1 .proc
  have hcl := axiomsBefore_closed hpwt hts0 q
  obtain ⟨C0, hproc⟩ := hpwt.procWellTyped hmem
  have hwfq : ProcFormalsOK q := ⟨hproc.inputsNodup, hproc.outputsNodup, hio⟩
  have hfree := procNamesFree_of_symExecFree_structured htrust hmem hb
  obtain ⟨P0, stats, pfx, hprog, hdecls', -⟩ := symExecPhase_runs hrun
  change symExecObligationProgramWithPrefixes options p moreFns policy (symExecFree s p) =
    .ok (P0, stats, pfx) at hprog
  have hreq := symExec_requires hprog
  have hnc := noCall_of_requires hreq hmem hb
  have hnl := noLoop_of_requires hreq hmem hb
  have hfv := (ProcBodyVerify.verifyStmts_closed_of_procWellTyped hproc hts0 hb).1
  have hmono := mono_of_requires hreq hmem
  have hwt := PassiveVC.wellTyped_verifyStmts_of_procWellTyped hproc hts0 hmono hb
  have hsnap := PassiveVC.typeOldSnapshots_body_of_procWellTyped hproc hts0 hmono hb
  have hag := wrapped_annGround hproc.annotTyVarsBound hb hmono
  generalize hfr : symExecFree s p = free at hprog hfree
  have hna : q.body.isAbstract = false := by rw [hb]; rfl
  obtain ⟨decls, distincts, deferred, stats0, E, idx, hE, hidx, hcomp, hobl⟩ :=
    toSymExec_oblProc hprog hnd hmem hna
  have hEenv : symExecDeclEnv options p moreFns = some E := by
    unfold symExecDeclEnv
    rw [hE]
  have hF := hfac E hEenv
  have hops := hops E hEenv
  have hr0 : symExecExploreProc options E.exprEnv.config.fuel E.exprEnv.config.factory
      (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) policy idx q free =
      (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
        symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
        (pol := .never) (procNamesFree := free)).result := by
    unfold symExecExploreProc
    rw [hpol]
    exact exploreProcWith_collect_result_free _ _ _ _ _ _ _ _ _ _ _
  unfold symExecRunProc at hobl
  rw [hr0] at hcomp hobl
  generalize hr0def : (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
    symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
    (pol := .never) (procNamesFree := free)).result = r0 at hcomp hobl
  have hrun0 : symExecProcRun options p moreFns free q = some r0 := by
    rw [symExecProcRun_eq, hEenv, ← hidx]
    exact congrArg some hr0def
  subst hfr
  refine ⟨E, hEenv, r0, hrun0, fun hob => ?_,
    fun h0 ρ₀ _ hR hwf cfg trace hr hk => ?_,
    symExecProc_structured_overapproximatesTraces hb hsnap hag hwfq hnc hnl hcl hfree hEenv hF
      hops hrun0 hcomp π params⟩
  · have hmem := hobl _ rfl (fun h => hob ((markOnlyObls_obligations_eq_nil _ _).1 h))
    unfold symExecOblBody
    rw [hdecls']
    exact hmem
  · obtain ⟨-, hent⟩ := hR
    obtain ⟨k, t, e, hk⟩ := hk
    exact symExecProc_claim_obligations hb hwt hsnap hag hwfq hnc hnl hfv hcl hfree hEenv hF hops
      hrun0 hcomp (markOnlyMd_ext (checkCounts p)) rfl rfl hent hwf hr hk
      ((markOnlyObls_obligations_eq_nil _ _).2 h0)

open Imperative.Specification.Transform Specification.Analysis in
/-- **The symexec phase checks every procedure with a structured body**, in per-path mode, in
    the spirit of `PassiveVC.passiveVCPipelinePhase_checks_every_procedure`: under the
    conditions of `symExecPhase_structuredProc_overapproximatesTraces`, the declarations of `p`
    evaluate to an environment `E` (the one `hfac` and `hops` speak of), and either `p'` has an
    obligation procedure for `q` whose body over-approximates the statement list checking `q`'s
    body against its contract (`PassiveVC.verifyStmts`) when it satisfies `StructuredPre`, from
    every entry related by `SymExecEntry p q E`; or no run of that statement list, from such an
    entry where it satisfies `initEnvWF`, claims a failure (`SymExecChecks`).
    It differs from the passive VC generator's theorem in these ways:
    * the second disjunct, for a procedure whose run has no obligations, for which the phase
      writes no obligation procedure;
    * the target runs from `SymExecEntry p q E` (the empty store, where the axioms and `distinct`
      declarations before `q` hold and the extra functions are modeled), in place of
      `EmptyStoreEntry`, and its gate is `PassiveVC.cfgTgtParams params`, every operator
      declared, in place of `WP.wpTgtParams params`;
    * the premises `hio`, `hfac` and `hops` are taken for the procedure `q`;
    * the run is in per-path mode (`hpol`), its trust in the recorded identifier prefixes is
      sound (`htrust`), and the input is well typed in scopes that bind nothing (`hpwt`,
      `hts0`).
    `hpwt`, `hts0` and `hio` hold at the type checker's output, with the caveat
    `symExecPhase_structuredProc_overapproximatesTraces` states; `StructuredPre` follows from them
    and the phase's run (`symExecPhase_checks_every_structured_procedure_of_typed` drops it). -/
theorem symExecPhase_checks_every_structured_procedure {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options moreFns policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    {C : LContext CoreLParams} {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped C ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq)
    (hio : FormalsNotOld q)
    (hfac : ∀ E, symExecDeclEnv options p moreFns = some E →
      ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : ∀ E, symExecDeclEnv options p moreFns = some E →
      Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p moreFns = some E ∧
      SymExecChecks p p' q E body PassiveVC.StructuredPre π params := by
  obtain ⟨E, hE, r0, -, hem, hno, hov⟩ :=
    symExecPhase_structuredProc_overapproximatesTraces hrun hpol hpwt hts0 hmem hb hio hfac hops
      htrust π params
  refine ⟨E, hE, ?_⟩
  by_cases h : r0.obligations = []
  · exact .inr (hno h)
  · exact .inl ⟨_, hem h, hov⟩

/-- **The statement list checking a procedure of the symexec phase's input meets
    `StructuredPre`** when the input is well typed in global scopes that bind nothing: the phase
    requires monomorphic procedures (`PassiveVC.structuredPre_verifyStmts_of_procWellTyped`). -/
private theorem structuredPre_of_run {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options moreFns policy).Runs s p s' p')
    {C : LContext CoreLParams} {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped C ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq) :
    PassiveVC.StructuredPre (PassiveVC.verifyStmts q body) := by
  obtain ⟨P0, stats, pfx, hprog, -, -⟩ := symExecPhase_runs hrun
  change symExecObligationProgramWithPrefixes options p moreFns policy (symExecFree s p) =
    .ok (P0, stats, pfx) at hprog
  obtain ⟨C0, hproc⟩ := hpwt.procWellTyped hmem
  exact PassiveVC.structuredPre_verifyStmts_of_procWellTyped hproc hts0
    (mono_of_requires (symExec_requires hprog) hmem) hb

open Imperative.Specification.Transform Specification.Analysis in
/-- `symExecPhase_checks_every_structured_procedure` for a well-typed program run without extra
    functions, with `hfac` and `hops` discharged and `StructuredPre` dropped from the source
    predicate, given that no function body holds a datatype value in a constant. -/
private theorem checks_every_structured_procedure_of_typed_bodies {options : VerifyOptions}
    {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options Lambda.FactoryG.default policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped initTyContext ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    (hfmono : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, f.typeArgs = [])
    (hflit : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ e, f.body = some e →
      ∀ c ∈ e.getConsts, c.hasData = false)
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq)
    (hio : FormalsNotOld q)
    (hlit : Block.allSubstmts stmtNoDataLits (q.contractWrapped body) = true)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p Lambda.FactoryG.default = some E ∧
      SymExecChecks p p' q E body (fun _ => True) π params := by
  obtain ⟨E, hE, h⟩ :=
    symExecPhase_checks_every_structured_procedure hrun hpol hpwt hts0 hmem hb hio
    (fun _ hE => symExecDeclEnv_explorerFactoryOK_of_typed hpwt hts0 hE hdt hfmono hflit)
    (fun _ hE => symExecDeclEnv_stmtOpsOK_of_typed hpwt hdt hE hmem hb hlit)
    htrust π params
  have hsp := structuredPre_of_run hrun hpwt hts0 hmem hb
  refine ⟨E, hE, h.imp (fun ⟨ss', hm, hov⟩ => ⟨ss', hm, fun st st' hT hst => ?_⟩) id⟩
  obtain ⟨rfl, -⟩ := hst
  exact hov _ st' hT ⟨rfl, hsp⟩

open Imperative.Specification.Transform Specification.Analysis in
/-- **The symexec phase checks every procedure with a structured body of a well-typed program**,
    run without extra functions: `symExecPhase_checks_every_structured_procedure` for a program well
    typed from the type checker's initial context (`initTyContext`) that declares no datatype and
    only monomorphic functions, with `hfac` and `hops` discharged
    (`symExecDeclEnv_explorerFactoryOK_of_typed`, `symExecDeclEnv_stmtOpsOK_of_typed`) and
    `StructuredPre` dropped from the source predicate (`structuredPre_of_run`). What remains of
    `hfac` and `hops` is that no constant of the expressions `p`'s declarations carry outside
    their statements (`hflit`, the form of `MonoPre.noDataLits`, which covers the function
    bodies: `funcBodies_noDataLits`) or of `q`'s contract-wrapped statements (`hlit`) holds a
    datatype value: type checking rejects such constants (`LExpr.inferConst_hasData`), but
    `TypeSpec.ProgramWellTyped` does not record that. -/
theorem symExecPhase_checks_every_structured_procedure_of_typed {options : VerifyOptions}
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
    (hmem : Decl.proc q md ∈ p.decls) {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq)
    (hio : FormalsNotOld q)
    (hlit : Block.allSubstmts stmtNoDataLits (q.contractWrapped body) = true)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p Lambda.FactoryG.default = some E ∧
      SymExecChecks p p' q E body (fun _ => True) π params :=
  checks_every_structured_procedure_of_typed_bodies hrun hpol hpwt hts0 hdt hfmono
    (funcBodies_noDataLits hflit) hmem hb hio hlit htrust π params

open Imperative.Specification.Transform Specification.Analysis in
/-- **The symexec phase checks every procedure with a structured body of a well-typed program
    that declares no function and no datatype**, run without extra functions:
    `symExecPhase_checks_every_structured_procedure_of_typed` with its conditions on functions
    vacuous. -/
theorem symExecPhase_checks_every_structured_procedure_of_noFuncs {options : VerifyOptions}
    {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options Lambda.FactoryG.default policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped initTyContext ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls) (hnf : ∀ d ∈ p.decls, d.funcs = [])
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq)
    (hio : FormalsNotOld q)
    (hlit : Block.allSubstmts stmtNoDataLits (q.contractWrapped body) = true)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p Lambda.FactoryG.default = some E ∧
      SymExecChecks p p' q E body (fun _ => True) π params :=
  checks_every_structured_procedure_of_typed_bodies hrun hpol hpwt hts0 hdt
    (fun d hd f hf => by rw [hnf d hd] at hf; cases hf)
    (fun d hd f hf => by rw [hnf d hd] at hf; cases hf) hmem hb hio hlit htrust π params

open Imperative.Specification.Transform Specification.Analysis in
/-- **The symexec phase checks every procedure with a structured body of a program the type
    checker returns**, run without extra functions:
    `symExecPhase_checks_every_structured_procedure_of_typed` for the phase run on the output `p` of
    `Core.typeCheck`, whose typing (`hpwt`, `hts0`: `typeCheck_sound_output`, `default_types_find?`)
    and formals (`hio`: `typeCheck_output_ioNotOld`) the type checker establishes. What remains: the
    CFG analyses of the input are correct (`hana`, which `typeCheck_sound_output` takes), the run is
    in per-path mode (`hpol`) with sound trust in the recorded identifier prefixes (`htrust`), `p`
    declares no datatype (`hdt`) and only monomorphic functions (`hfmono`), and no constant of the
    declarations' expressions (`hflit`) or of `q`'s contract-wrapped statements (`hlit`) holds a
    datatype value. -/
theorem symExecPhase_checks_every_structured_procedure_of_typeCheck
    {options tcOptions : VerifyOptions} {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {program p p' : Program}
    (htc : Core.typeCheck tcOptions program = .ok p) (hana : program.CFGAnalysesCorrect)
    (hrun : (symExecPipelinePhase options Lambda.FactoryG.default policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    (hfmono : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, f.typeArgs = [])
    (hflit : (p.decls.all fun d => d.ownExprs.all fun e => e.getConsts.all (!·.hasData)) = true)
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq)
    (hlit : Block.allSubstmts stmtNoDataLits (q.contractWrapped body) = true)
    (htrust : IdentPrefixTrustSound s p)
    (π : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    ∃ E, symExecDeclEnv options p Lambda.FactoryG.default = some E ∧
      SymExecChecks p p' q E body (fun _ => True) π params :=
  symExecPhase_checks_every_structured_procedure_of_typed hrun hpol
    (typeCheck_sound_output tcOptions program p htc hana).1 default_types_find? hdt hfmono hflit
    hmem hb (typeCheck_output_ioNotOld tcOptions program p _ _ htc q md hmem) hlit htrust π params

end -- public section

end Core.SymExec
