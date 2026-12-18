/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CFGLoopElimProps
import all Strata.Transform.CFGLoopElimProps
public import Strata.Languages.Core.Logic.HoareUnstructured
import Strata.Languages.Core.StmtExtendCallBridgeProps
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.DL.Imperative.Logic.TraceInterpProps

/-! # CFG loop elimination correctness

Over Core's event language for CFG bodies (`EventLang.coreCFG`), cutting the loops of a CFG
(`CFGLoopElim.cutLoops`) is a trace over-approximation (`Core.CFGLoopElim.overapproximatesTraces`),
for an input satisfying the well-formedness the CFG type checker establishes (`WF.WFCFGProp`)
whose computed dominators are sound (`Imperative.CFG.DomSound`).  A trace of the output is
related to one of the input through an intermediate trace with the invariant checks inserted,
from which the events of the loop iterations other than the replayed one are dropped (see
the simulation in `CFGLoopElimProps`).

The output's entry gate asks for the variables of the invariants of the cut headers, which the
input's gate asks for too: the variables a CFG reads (`HasVarsImp.readVars`) include those of the
loop invariants of its blocks.  `CFGLoopElimTest` shows what the cut makes of a body outside
`WF.WFCFGProp`'s scoping of locals, and of one whose invariant reads a variable its entry may
leave unbound, which the gate excludes.

The Core pass `cfgLoopElim` that the pipeline runs applies `cutLoops` to each CFG body; the
result holds for each such body and the body the pass leaves in its place
(`Core.CFGLoopElim.overapproximatesTraces_coreProgram`).

A failing assertion of a run of the input fails, in the same world, on a run of the output from
the same entry (`Core.CFGLoopElim.failingAssert`), so validity of every assertion of the output
gives that of the input (`Core.CFGLoopElim.assertValid`, and
`Core.CFGLoopElim.assertValid_coreProgram` for `cfgLoopElim`).

Key definitions: `Imperative.CFG.DomSound`, `CutCheck`, `cutLoopsBody`.
A Core Hoare triple over a factory `F` on the output gives the triple on the input
(`Core.Logic.Hoare.TripleUnstructured`; `Core.CFGLoopElim.triple`, and
`Core.CFGLoopElim.triple_coreProgram` for `cfgLoopElim`).

Key theorems: `overapproximatesTraces`, `overapproximatesTraces_coreProgram`, `failingAssert`,
`assertValid`, `assertValid_coreProgram`, `triple`, `triple_coreProgram`. -/

namespace Core.CFGLoopElim

open Core Core.Logic Imperative Imperative.Specification Imperative.Specification.Transform
  Strata.Logic

public section

variable (π : String → Option Procedure)

/-- **CFG loop elimination over-approximates the traces of a Core CFG body.**  For a CFG `g`
    satisfying `WF.WFCFGProp p proc g` (which the CFG type checker establishes: distinct block
    labels, and reachable blocks reading and assigning CFG-locals only where a declaration
    dominates them), whose computed dominators are sound (`Imperative.CFG.DomSound`), and whose
    loops `cutLoops` cuts into `g'`, from every entry environment `ρ₀` satisfying
    `CFGInitEnvWF params g`:
    * every finite trace of `g` has a trace of `g'` related to it through an intermediate trace
      with the invariant checks inserted (`Trace.InsertsAsserts`, `Trace.InsertsCheckedAssumes`
      with the cut's assertions `CutCheck`), the target ending with the intermediate's last event
      after events from which those of other iterations are dropped (`Trace.MayDropEvents`) and
      `true` assumptions are inserted (`Trace.InsertsTrueAssumes`);
    * every terminating run of `g` has a run of `g'` ending in the same environment, with a
      trace related to the source's in the same two steps;
    * `g'` satisfies `CFGInitEnvWF params` at `ρ₀`.

    This carries no assertion validity: the first step may insert an assertion after the
    source's last event, so the prefix relation relates `[assert c]` to `[assert a]` for any `a`,
    and a failing assertion of `g` can be matched by one of `g'` that holds.  Whether the prefix
    clause can keep the source's last event at the end of the target is not proved here; assertion
    validity is proved directly from the simulation instead (`failingAssert`, `assertValid`). -/
theorem overapproximatesTraces (procName : String) (p : Program) (proc : Procedure)
    (params : InitEnvWFParams) :
    OverapproximatesTraces2UptoWhen
      (RComp
        (RComp (Trace.InsertsAsserts (WellFormedSemanticEval (P := Expression)))
          (Trace.InsertsCheckedAssumes (WellFormedSemanticEval (P := Expression)) CutCheck []))
        (Trace.HasExtraEvents
          (Trace.PreservesLastEvent (RComp Trace.MayDropEvents
            (Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression)))))
          (Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression)) [])))
      (RComp
        (RComp (Trace.InsertsAsserts (WellFormedSemanticEval (P := Expression)))
          (Trace.InsertsCheckedAssumes (WellFormedSemanticEval (P := Expression)) CutCheck []))
        (RComp Trace.MayDropEvents
          (Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression)))))
      -- Both executions start from the same environment.
      (· = ·)
      -- Completed runs end in the same environment.
      (· = ·)
      (EventLang.coreCFG π) (EventLang.coreCFG π)
      (cutLoopsBody procName)
      (fun g => WF.WFCFGProp p proc g ∧ CFG.DomSound g)
      params params :=
  overapproximatesTraces_of_cutShape π _ p proc params
    (fun hT hnd => have ⟨_, h⟩ := cutLoops_of_cutLoopsBody hT; cutLoops_shape h hnd)
    (fun hT hnd hwf => have ⟨_, h⟩ := cutLoops_of_cutLoopsBody hT; cutLoops_initEnvWF h hnd hwf)

open Classical in
/-- **The Core pass over-approximates the traces of each CFG body.**  When `cfgLoopElim p`
    succeeds with `p'`, a procedure `proc` of `p` with a CFG body `g` has, at its position in
    `p'`, the procedure with a body `g'`, such that sending `g` to `g'`
    over-approximates traces as in `overapproximatesTraces` (CFG bodies have no decidable
    equality, so the transformation sending `g` to `g'` decides `s = g` classically). -/
theorem overapproximatesTraces_coreProgram (params : InitEnvWFParams) {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (h : cfgLoopElim p σ = (.ok (c, p'), σ'))
    {i : Nat} {proc : Procedure} {md : Imperative.MetaData Expression} {g : DetCFG}
    (hproc : p.decls[i]? = some (.proc proc md)) (hbody : proc.body = .cfg g opq) :
    ∃ g', p'.decls[i]? = some (.proc { proc with body := .cfg g' opq } md) ∧
      OverapproximatesTraces2UptoWhen
      (RComp
          (RComp (Trace.InsertsAsserts (WellFormedSemanticEval (P := Expression)))
            (Trace.InsertsCheckedAssumes (WellFormedSemanticEval (P := Expression)) CutCheck []))
          (Trace.HasExtraEvents
            (Trace.PreservesLastEvent (RComp Trace.MayDropEvents
              (Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression)))))
            (Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression)) [])))
        (RComp
          (RComp (Trace.InsertsAsserts (WellFormedSemanticEval (P := Expression)))
            (Trace.InsertsCheckedAssumes (WellFormedSemanticEval (P := Expression)) CutCheck []))
          (RComp Trace.MayDropEvents
            (Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression)))))
        -- Both executions start from the same environment.
        (· = ·)
        -- Completed runs end in the same environment.
        (· = ·)
        (EventLang.coreCFG π) (EventLang.coreCFG π)
        (fun s => if s = g then some g' else none)
        (fun s => WF.WFCFGProp p proc s ∧ CFG.DomSound s)
        params params := by
  obtain ⟨g', hT, hd⟩ := cfgLoopElim_body h hproc hbody
  obtain ⟨_, hcut⟩ := cutLoops_of_cutLoopsBody hT
  refine ⟨g', hd, overapproximatesTraces_of_cutShape π _ p proc params
    (fun hT' hnd => ?_) (fun hT' hnd hwf => ?_)⟩
  · split at hT'
    · cases hT'; subst ‹_ = g›; exact cutLoops_shape hcut hnd
    · cases hT'
  · split at hT'
    · cases hT'; subst ‹_ = g›; exact cutLoops_initEnvWF hcut hnd hwf
    · cases hT'

/-! ## Assertion validity

The relations above follow one run of the output per run of the input, and so do not carry
assertion validity back on their own: where the input takes a back edge, the output's assumption of
an invariant after the havoc is justified by the check of that invariant on another run of the
output, the one ending at the block the back edge goes to.  The results below combine the runs:
a failing assertion of a run of the input fails, in the same world, on a run of the output from
the same entry.  They hold for an interpretation that gives conditions with the same value the
same truth (`ConditionInterp.StableUnder (EventArg.SameValue …)`, as evaluation to `true` does,
`Core.InsertLoopInvAsserts.evalInterp_stableUnder`) and under which conditions evaluating to
`true` hold (`ConditionInterp.TrueStutterHolds`, `Core.LoopElim.evalInterp_trueStutterHolds`). -/

/-- **A failing assertion of the input fails in the output.**  For a CFG `g` satisfying
    `WF.WFCFGProp p proc g`, whose computed dominators are sound (`Imperative.CFG.DomSound`), and
    whose loops `cutLoops` cuts into `g'`, an interpretation `I` as above, and an entry `ρ₀`
    satisfying `CFGInitEnvWF params g`: if a run of `g` from `ρ₀` has an assertion or a check `a`
    that fails in a world `wd` where the assumptions before it hold, then `ρ₀` satisfies
    `CFGInitEnvWF params g'`, and a run of `g'` from `ρ₀` has an assertion or a check that fails
    in `wd` where the assumptions before it hold. -/
theorem failingAssert (procName : String) (p : Program) (proc : Procedure)
    (params : InitEnvWFParams) {g g' : DetCFG} (hT : cutLoopsBody procName g = some g')
    (hwf : WF.WFCFGProp p proc g) (hdom : CFG.DomSound g) {I : ConditionInterp Expression}
    (hstable : I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))))
    (htrue : I.TrueStutterHolds (WellFormedSemanticEval (P := Expression)))
    {ρ₀ : Imperative.Env Expression} (hinit : CFGInitEnvWF params g ρ₀)
    {cfg : CFGConfig String Command Expression} {trace pre post : Trace Expression}
    {a : EventArg Expression} {wd : I.World}
    (hrun : (EventLang.coreCFG π).traceStar ((EventLang.coreCFG π).stmtCfg g ρ₀) trace cfg)
    (htr : trace = pre ++ .assert a :: post ∨ trace = pre ++ .check a :: post)
    (hpre : Trace.AssumptionsHold Expression I wd pre) (hfail : ¬ I.holds wd a) :
    CFGInitEnvWF params g' ρ₀ ∧ ∃ cfg' trace' pre' a' post',
      (EventLang.coreCFG π).traceStar ((EventLang.coreCFG π).stmtCfg g' ρ₀) trace' cfg' ∧
      (trace' = pre' ++ .assert a' :: post' ∨ trace' = pre' ++ .check a' :: post') ∧
      Trace.AssumptionsHold Expression I wd pre' ∧ ¬ I.holds wd a' := by
  obtain ⟨c, hcut⟩ := cutLoops_of_cutLoopsBody hT
  obtain ⟨d, hshape, hback⟩ := cutLoops_shape_be hcut hwf.uniqueLabels
  refine ⟨cutLoops_initEnvWF hcut hwf.uniqueLabels hinit, Classical.byContradiction fun hn => ?_⟩
  refine hfail (assertHolds_of_cutShape π p proc params hshape hback hwf hdom hstable htrue hinit
    wd (fun cfg' τ hr pre' a' post' h hp => Classical.byContradiction fun ha => ?_) cfg trace hrun
    pre a post htr hpre)
  exact hn ⟨cfg', τ, pre', a', post', hr, h, hp, ha⟩

/-- **Assertion validity transported back through the cut.**  For `g`, `g'` and an
    interpretation `I` as in `failingAssert`: if every assertion of every run of `g'` from an
    entry satisfying `CFGInitEnvWF params g'` holds where the assumptions before it do, then so
    does every assertion of every run of `g` from an entry satisfying `CFGInitEnvWF params g`. -/
theorem assertValid (procName : String) (p : Program) (proc : Procedure)
    (params : InitEnvWFParams) {g g' : DetCFG} (hT : cutLoopsBody procName g = some g')
    (hwf : WF.WFCFGProp p proc g) (hdom : CFG.DomSound g) {I : ConditionInterp Expression}
    (hstable : I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))))
    (htrue : I.TrueStutterHolds (WellFormedSemanticEval (P := Expression)))
    (hvalid : AllAssertsValidOnTracesWhen (EventLang.coreCFG π) I (CFGInitEnvWF params g') g') :
    AllAssertsValidOnTracesWhen (EventLang.coreCFG π) I (CFGInitEnvWF params g) g := by
  intro ρ₀ cfg trace hinit hrun
  rw [Trace.AssertionsValid_iff_occurrences]
  intro pre a post htr wd hpre
  refine Classical.byContradiction fun hfail => ?_
  obtain ⟨hinit', cfg', trace', pre', a', post', hr, h, hp, ha⟩ :=
    failingAssert π procName p proc params hT hwf hdom hstable htrue hinit hrun htr hpre hfail
  exact ha ((Trace.AssertionsValid_iff_occurrences I).1 (hvalid ρ₀ cfg' trace' hinit' hr) pre' a'
    post' h wd hp)

/-- **The Core pass transports assertion validity back to each CFG body.**  When
    `cfgLoopElim p` succeeds with `p'`, a procedure `proc` of `p` with a CFG body `g` has, at its
    position in `p'`, the procedure with a body `g'`, such that, for `g`
    satisfying `WF.WFCFGProp p proc g` with sound computed dominators and an interpretation as
    in `failingAssert`, validity of every assertion of every run of `g'` from an entry satisfying
    `CFGInitEnvWF params g'` gives that of `g` from an entry satisfying `CFGInitEnvWF params g`. -/
theorem assertValid_coreProgram (params : InitEnvWFParams) {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (h : cfgLoopElim p σ = (.ok (c, p'), σ'))
    {i : Nat} {proc : Procedure} {md : Imperative.MetaData Expression} {g : DetCFG}
    (hproc : p.decls[i]? = some (.proc proc md)) (hbody : proc.body = .cfg g opq) :
    ∃ g', p'.decls[i]? = some (.proc { proc with body := .cfg g' opq } md) ∧
      ∀ {I : ConditionInterp Expression},
        I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))) →
        I.TrueStutterHolds (WellFormedSemanticEval (P := Expression)) →
        WF.WFCFGProp p proc g → CFG.DomSound g →
        AllAssertsValidOnTracesWhen (EventLang.coreCFG π) I (CFGInitEnvWF params g') g' →
        AllAssertsValidOnTracesWhen (EventLang.coreCFG π) I (CFGInitEnvWF params g) g := by
  obtain ⟨g', hT, hd⟩ := cfgLoopElim_body h hproc hbody
  exact ⟨g', hd, fun hstable htrue hwf hdom hvalid =>
    assertValid π proc.header.name.1 p proc params hT hwf hdom hstable htrue hvalid⟩

/-! ## Hoare triples

A Core triple over a factory `F` reads conditions by `DenoteBasedInterp F`, which gives a
condition captured under another factory a valuation-dependent truth; the runs of a triple start
from environments over `F` and capture every condition under their entry factory, so on them it
agrees with an interpretation that holds every condition captured under another factory. -/

/-- **A Hoare triple transported back through the cut.**  For a CFG `g` satisfying
    `WF.WFCFGProp p proc g`, whose computed dominators are sound (`Imperative.CFG.DomSound`), and
    whose loops `cutLoops` cuts into `g'`, and a precondition admitting only entry environments
    over `F`: a Core triple `{Pre} g' {Post}` over `F` (`Core.Logic.Hoare.TripleUnstructured`,
    read by `DenoteBasedInterp F`) at `params` gives the triple `{Pre} g {Post}` at `params`. -/
theorem triple (procName : String) (p : Program) (proc : Procedure) (params : InitEnvWFParams)
    {g g' : DetCFG} (hT : cutLoopsBody procName g = some g') (hwf : WF.WFCFGProp p proc g)
    (hdom : CFG.DomSound g) {F : Lambda.Factory CoreLParams}
    {Pre Post : Imperative.Env Expression → Prop} (hpin : ∀ ρ₀, Pre ρ₀ → ρ₀.factory.factory = F)
    (h : Core.Logic.Hoare.TripleUnstructured π params Pre g' Post F) :
    Core.Logic.Hoare.TripleUnstructured π params Pre g Post F := by
  obtain ⟨c, hcut⟩ := cutLoops_of_cutLoopsBody hT
  obtain ⟨d, hshape, hback⟩ := cutLoops_shape_be hcut hwf.uniqueLabels
  intro ρ₀ hpre hinit
  obtain ⟨hval, hpost⟩ := h ρ₀ hpre (cutLoops_initEnvWF hcut hwf.uniqueLabels hinit)
  have hF : ∀ {g₀ : DetCFG} {τ : Trace Expression} {c' : CFGConfig String Command Expression},
      ReflTransTrace (coreCFGStep π) (.atBlock g₀ g₀.entry ρ₀) τ c' →
      ∀ ev ∈ τ, ev.condition.factory.factory = F :=
    fun hr ev hev => (congrArg _ (cfgRun_events_factory π hr ev hev)).trans (hpin ρ₀ hpre)
  have hvw : ∀ wd, ∀ τ c'', TRun π g' ρ₀ τ c'' → ∀ pre a post,
      (τ = pre ++ .assert a :: post ∨ τ = pre ++ .check a :: post) →
      Trace.AssumptionsHold Expression (denoteOn F) wd pre → (denoteOn F).holds wd a :=
    fun wd τ c'' hr pre a post hτ hp _ =>
      (Trace.AssertionsValid_iff_occurrences _).1 (hval c'' τ hr) pre a post hτ wd
        (assumptionsHold_of_denoteOn (fun ev hev => hF hr ev (by
          rcases hτ with hτ | hτ <;> simp [hτ, hev])) hp)
  refine ⟨fun cfg trace hrun => ?_, fun ρ' trace hterm ⟨wd, hA⟩ => ?_⟩
  · rw [Trace.AssertionsValid_iff_occurrences]
    intro pre a post htr wd hp
    exact assertHolds_of_cutShape π p proc params hshape hback hwf hdom (denoteOn_stableUnder F)
      (denoteOn_trueStutterHolds F) hinit wd (fun c'' τ hr => hvw wd τ c'' hr) cfg trace hrun pre a
      post htr (fun c hc _ => hp c hc) (by
        rcases htr with h | h
        · exact hF hrun (.assert a) (by simp [h])
        · exact hF hrun (.check a) (by simp [h]))
  · have hrun : ReflTransTrace (coreCFGStep π) (.atBlock g g.entry ρ₀) trace (.terminal ρ') := by
      rcases hterm with h | ⟨_, h⟩ <;> exact h
    obtain ⟨t', ht', hJ⟩ := terminal_assumptions π params hshape hback hwf hdom
      (denoteOn_stableUnder F) (denoteOn_trueStutterHolds F) hinit
      (fun τ c'' hr pre a post hτ => hvw wd τ c'' hr pre a post hτ) hrun
    exact hpost ρ' t' (.inl ht') ⟨wd, assumptionsHold_of_denoteOn (hF ht')
      (hJ fun c hc _ => hA c hc)⟩

/-- **The Core pass transports Hoare triples back to each CFG body.**  When `cfgLoopElim p`
    succeeds with `p'`, a procedure `proc` of `p` with a CFG body `g` has, at its position in
    `p'`, the procedure with a body `g'`, such that, for `g` satisfying
    `WF.WFCFGProp p proc g` with sound computed dominators and a precondition admitting only
    entry environments over `F`, a Core triple `{Pre} g' {Post}` over `F` at `params` gives the
    triple `{Pre} g {Post}` at `params`. -/
theorem triple_coreProgram (params : InitEnvWFParams) {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (h : cfgLoopElim p σ = (.ok (c, p'), σ'))
    {i : Nat} {proc : Procedure} {md : Imperative.MetaData Expression} {g : DetCFG}
    (hproc : p.decls[i]? = some (.proc proc md)) (hbody : proc.body = .cfg g opq) :
    ∃ g', p'.decls[i]? = some (.proc { proc with body := .cfg g' opq } md) ∧
      ∀ {F : Lambda.Factory CoreLParams} {Pre Post : Imperative.Env Expression → Prop},
        WF.WFCFGProp p proc g → CFG.DomSound g → (∀ ρ₀, Pre ρ₀ → ρ₀.factory.factory = F) →
        Core.Logic.Hoare.TripleUnstructured π params Pre g' Post F →
        Core.Logic.Hoare.TripleUnstructured π params Pre g Post F := by
  obtain ⟨g', hT, hd⟩ := cfgLoopElim_body h hproc hbody
  exact ⟨g', hd, fun hwf hdom hpin ht =>
    triple π proc.header.name.1 p proc params hT hwf hdom hpin ht⟩

end -- public section

end Core.CFGLoopElim
