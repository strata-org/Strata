/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CallElimProps
public import Strata.Transform.SpecificationProps
public import Strata.Transform.SpecHoareConnection
public import Strata.Languages.Core.Logic.LangDef
public import Strata.Languages.Core.Logic.Hoare
public import Strata.Languages.Core.Typing.Spec.TypingSpec
import Strata.DL.Imperative.Logic.TraceRelationsProps
import Strata.Languages.Core.WFProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
public import Strata.Transform.CallElimPhase
import all Strata.Transform.CallElimPhase
import all Strata.Languages.Core.MarkerLabels

/-! # Call-elimination correctness

When the Core pass `CallElim.callElim' p avoid` succeeds with `p'`, each procedure of `p` with a
structured body `ss` has, at its position in `p'` shifted by the opaque types the pass declares,
a body `ss'` in which each call is replaced by its callee's contract, when `ss` defines no
temporary, which its gate guarantees.

* `CallElim.overapproximatesTraces_coreProgram`: run under the procedures of `p` and of `p'`,
  from an entry environment over the Lambda factory `F` which binds the formals of the procedure
  to values of their types and satisfies the gate of `ss` with `callElimPrefix` reserved, every
  finite trace of `ss` is related to a trace of `ss'` by
  `Trace.ImpliesReachabilityAndAssertValidityPerWorld` under `DenoteBasedInterp F`, every completed
  run of `ss` has a run of `ss'` ending the same way in an environment that extends the source's
  by temporaries (`Env.ExtendsWith isReserved`), and `ss'` satisfies the gate.
* `CallElim.triple_coreProgram`: a Core triple on `ss'` gives the triple on `ss`, for a
  postcondition that does not depend on the temporaries.

Key theorems: `Core.CallElim.overapproximatesTraces_coreProgram`,
`Core.CallElim.triple_coreProgram`. -/

namespace Core.CallElim

open Core Core.Logic Imperative Imperative.Logic Imperative.Specification
  Imperative.Specification.Transform Strata.Logic

public section

/-- **Call elimination over-approximates the traces of each procedure body.**  When
    `CallElim.callElim' p avoid` succeeds with `p'` from a well-formed generator, a procedure
    of `p` at position `i` with a structured body `ss` has, at
    position `k + i` of `p'`, a body `ss'` such that, run under the procedures of `p` and `p'`,
    from every entry environment over `F` whose factory satisfies the axioms before each
    callee of `ss`, whose store binds the formals of `proc` to values of their types and the `old`
    copies of its in-out formals to their values, and which satisfies `BlockInitEnvWF` of `ss`
    at `base` with `callElimPrefix` reserved:
    * every finite trace of `ss` is related to a trace of `ss'` by
      `Trace.ImpliesReachabilityAndAssertValidityPerWorld` under `DenoteBasedInterp F`;
    * every terminating or exiting run of `ss` has a run of `ss'` ending the same way, with a
      trace the source's is related to, in an environment that extends the source's by
      temporaries (`Env.ExtendsWith isReserved`);
    * `ss'` satisfies `BlockInitEnvWF base`.

    The trace relation compares the validity of whole traces world by world: once an assertion
    of the target fails in a world, nothing is claimed about the later assertions in that world
    (for example a check after a call whose `requires` fails), so it does not transport the
    verdicts of individual assertions.

    The premises ask that the callees meet their contracts and that the program be well typed
    and `ss` ground, which types the calls of `ss`; the callees' frames follow from the program
    being well formed, their output types from the semantics, and the gates of their structured
    bodies from the typing of the program. -/
theorem overapproximatesTraces_coreProgram {p p' : Program} {avoid c : Bool}
    {σ σ' : Transform.CoreTransformState} (h : CallElim.callElim' p avoid σ = (.ok (c, p'), σ'))
    (hgen : σ.genState.WF) (base cparams : InitEnvWFParams) {F : Lambda.Factory CoreLParams}
    {C0 : Lambda.LContext CoreLParams} {ts0 : TypeSpec.TypeScopes} {i : Nat} {proc : Procedure}
    {md : Imperative.MetaData Expression} {ss : Statements} {opq : Bool}
    -- No name with `callElimPrefix` starts with a prefix `base` reserves.
    (hpre : prefixesDisjoint base.prefixIdents
      (fun s => callElimPrefix.toList.isPrefixOf s.toList = Bool.true))
    -- Every callee instance a call may run meets its `contractTriple` at `cparams`.
    (hcontract : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      Hoare.Procedure.contractTriple p cparams n)
    -- `p` is well formed (`WF.WFProgramProp`).
    (hwfp : WF.WFProgramProp p)
    -- `p` is well typed (`TypeSpec.ProgramWellTyped`) in the context `C0` and the scopes `ts0`,
    -- as the output of `Core.typeCheck` is (`Core.typeCheck_sound_output`).
    (hwtp : TypeSpec.ProgramWellTyped C0 ts0 p)
    -- The functions of `C0` are Core's built-ins, as those of `Core.initTyContext` are.
    (hC0 : ∀ nm ∈ C0.functions, nm ∈ Core.Factory)
    -- The scopes `ts0` bind no variable, as those of `Core.typeCheck_sound_output` do.
    (hts0 : ∀ x, ts0.find? x = none)
    -- Unless `avoid` is set, no callee has a formal named like a temporary.
    (hformalsNotReserved : avoid = Bool.false → CalleeFormalsNotReserved p ss)
    -- `cparams` declares Core's built-ins and the functions declared before each callee.
    (hdecl : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ f : Expression.Ident, (Core.isNameInFactory f.name = Bool.true ∨
        f.name ∈ p.factoryBeforeProcedure n) → cparams.declaredFuncs f = Bool.true)
    -- `cparams` reserves no prefix of a formal, `old` name or local of a callee, or of a label
    -- of a structured callee (`CalleeNamesNotReserved`).
    (hnr : CalleeNamesNotReserved cparams p ss)
    -- The procedure at position `i` of `p` has the structured body `ss`.
    (hproc : p.decls[i]? = some (.proc proc md))
    (hbody : proc.body = .structured ss opq)
    -- The body declares its variables, and its calls carry type arguments, at ground
    -- monotypes (`Statements.Ground`).
    (hground : Statements.Ground ss)
    -- Each call of `ss` has a callee whose preceding factory `F` extends (`F` may be that
    -- factory itself, or the factory before a caller declared after the callee:
    -- `Program.factoryBeforeProcedure_extends`), and callee instances whose contracts can be
    -- written at the call site.
    (hcalls : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      (p.factoryBeforeProcedure n).Extends F ∧
      ∀ proc S, Program.Procedure.find? p ⟨n, ()⟩ = some proc →
        Procedure.ContractEmbeddable base.declaredFuncs
          (calleeInstance proc (tyArgs.getD []) S)) :
    ∃ k ss', p'.decls[k + i]? = some (.proc { proc with body := .structured ss' opq } md) ∧
      OverapproximatesTracesUptoWhen
        (Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F))
        -- Both executions start from the same environment, over `F` and satisfying the axioms
        -- before each callee of `ss`, whose store binds the formals of `proc` to values of their
        -- types and the `old` copies of its in-out formals to their values, as
        -- `Procedure.contractPre` asks.
        (fun (ρ ρ' : Imperative.Env Expression) => ρ = ρ' ∧ ρ.factory.factory = F ∧
          (∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
            ∀ σ, Core.Specification.AxiomsBeforeProcedureDecl n p ⟨σ, ρ.factory⟩) ∧
          Hoare.Procedure.inputAsPredicate proc ρ ∧ Hoare.Procedure.outputAsPredicate proc ρ ∧
          Hoare.Procedure.oldInoutAsPredicate proc ρ)
        -- Completed runs end in an environment the target's extends by temporaries.
        (Imperative.Env.ExtendsWith isReserved)
        (EventLang.coreBlock p.findProcByString?) (EventLang.coreBlock p'.findProcByString?)
        (fun (s : Statements) => if s = ss then some ss' else none)
        (fun _ => True) (base.extend [callElimPrefix]) base := by
  obtain ⟨k, -, hall⟩ := callElim'_body_blockRel h hgen
  obtain ⟨ss', hd, hrel⟩ := hall i proc md ss opq hproc hbody
  -- The body is typed in the scopes of `proc`, and declares each variable once.
  have hmem : Decl.proc proc md ∈ p.decls := List.mem_of_getElem? hproc
  obtain ⟨C1, hpt⟩ := hwtp.procWellTyped hmem
  have hbt := hpt.bodyTyped
  rw [hbody] at hbt
  cases hbt with
  | structured _ C' ts' _ htyped =>
  have hwproc : WF.WFProcedureProp p proc := List.Forall_mem_iff.1 hwfp.wfdecls _ hmem
  -- The body-level result relates final stores by `StoreRel`, which gives the extension.
  refine ⟨k, ss', hd, OverapproximatesTracesUptoWhen.mono_out
    (Rout := fun ρ ρ' => ρ'.factory = ρ.factory ∧ StoreRel ρ.store ρ'.store)
    (fun _ _ ⟨hf, hs⟩ => ⟨hf.symm, hs.extendsWith⟩)
    (fun s s'' ht hT ρ₀ ρ₀' ⟨hEq, hF, hax, hI, hO, hOld⟩ hwf => ?_)⟩
  subst hEq
  exact overapproximatesTraces_of_callReplaces _ base cparams hrel hpre
    hcontract
    (fun _ _ _ _ _ _ hf => hwfp.procedure hf)
    (fun n tyArgs args md hc proc hf => formals_avoided hf fun ha =>
      hformalsNotReserved ha n tyArgs args md hc proc hf)
    hwtp hC0 hts0 hdecl hnr htyped hground (hwproc.wfloclnd ss opq hbody)
    (fun n tyArgs args md hc => ⟨(hcalls n tyArgs args md hc).1,
      fun proc' hf => by
        obtain ⟨_, hpt'⟩ := hwtp.procWellTyped_of_find? hf
        exact ⟨⟨hpt'.typeArgsNodup, hpt'.noUndeclaredVars⟩,
          fun S => (hcalls n tyArgs args md hc).2 proc' S hf⟩⟩)
    s s'' ht hT ρ₀ ρ₀ ⟨rfl, hF, hax, storeHasTyping_procBodyScopes hts0 hwproc.inputsNodup
      hwproc.outputsNodup hwf.storeWellDefined hI hO hOld⟩ hwf

/-- **Call elimination transports Hoare triples back to each procedure body.**  When
    `CallElim.callElim' p avoid` succeeds with `p'`, a procedure body `ss` of `p` as in
    `overapproximatesTraces_coreProgram` has, at position `k + i` of `p'`, a body `ss'` such
    that, for a precondition admitting only entry environments over `F` whose factory satisfies
    the axioms before each callee of `ss` and whose store binds the formals of `proc` to values of
    their types and the `old` copies of its in-out formals to their values (as
    `Procedure.contractPre` does), and a postcondition that holds of an environment when it
    holds of every extension of it by temporaries (`Env.ExtendsWith isReserved`): a
    Core triple `{Pre} ss' {Post}` over `F` under the procedures of `p'` at `base` gives the
    triple `{Pre} ss {Post}` under the procedures of `p` at `base` with `callElimPrefix`
    reserved.  The premises are those of `overapproximatesTraces_coreProgram`. -/
theorem triple_coreProgram {p p' : Program} {avoid c : Bool}
    {σ σ' : Transform.CoreTransformState} (h : CallElim.callElim' p avoid σ = (.ok (c, p'), σ'))
    (hgen : σ.genState.WF) (base cparams : InitEnvWFParams) {F : Lambda.Factory CoreLParams}
    {C0 : Lambda.LContext CoreLParams} {ts0 : TypeSpec.TypeScopes} {i : Nat} {proc : Procedure}
    {md : Imperative.MetaData Expression} {ss : Statements} {opq : Bool}
    -- No name with `callElimPrefix` starts with a prefix `base` reserves.
    (hpre : prefixesDisjoint base.prefixIdents
      (fun s => callElimPrefix.toList.isPrefixOf s.toList = Bool.true))
    -- Every callee instance a call may run meets its `contractTriple` at `cparams`.
    (hcontract : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      Hoare.Procedure.contractTriple p cparams n)
    -- `p` is well formed (`WF.WFProgramProp`).
    (hwfp : WF.WFProgramProp p)
    -- `p` is well typed (`TypeSpec.ProgramWellTyped`) in the context `C0` and the scopes `ts0`,
    -- as the output of `Core.typeCheck` is (`Core.typeCheck_sound_output`).
    (hwtp : TypeSpec.ProgramWellTyped C0 ts0 p)
    -- The functions of `C0` are Core's built-ins, as those of `Core.initTyContext` are.
    (hC0 : ∀ nm ∈ C0.functions, nm ∈ Core.Factory)
    -- The scopes `ts0` bind no variable, as those of `Core.typeCheck_sound_output` do.
    (hts0 : ∀ x, ts0.find? x = none)
    -- Unless `avoid` is set, no callee has a formal named like a temporary.
    (hformalsNotReserved : avoid = Bool.false → CalleeFormalsNotReserved p ss)
    -- `cparams` declares Core's built-ins and the functions declared before each callee.
    (hdecl : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ f : Expression.Ident, (Core.isNameInFactory f.name = Bool.true ∨
        f.name ∈ p.factoryBeforeProcedure n) → cparams.declaredFuncs f = Bool.true)
    -- `cparams` reserves no prefix of a formal, `old` name or local of a callee, or of a label
    -- of a structured callee (`CalleeNamesNotReserved`).
    (hnr : CalleeNamesNotReserved cparams p ss)
    -- The procedure at position `i` of `p` has the structured body `ss`.
    (hproc : p.decls[i]? = some (.proc proc md))
    (hbody : proc.body = .structured ss opq)
    -- The body declares its variables, and its calls carry type arguments, at ground
    -- monotypes (`Statements.Ground`).
    (hground : Statements.Ground ss)
    -- Each call of `ss` has a callee whose preceding factory `F` extends (`F` may be that
    -- factory itself, or the factory before a caller declared after the callee:
    -- `Program.factoryBeforeProcedure_extends`), and callee instances whose contracts can be
    -- written at the call site.
    (hcalls : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      (p.factoryBeforeProcedure n).Extends F ∧
      ∀ proc S, Program.Procedure.find? p ⟨n, ()⟩ = some proc →
        Procedure.ContractEmbeddable base.declaredFuncs
          (calleeInstance proc (tyArgs.getD []) S)) :
    ∃ k ss', p'.decls[k + i]? = some (.proc { proc with body := .structured ss' opq } md) ∧
      ∀ {Pre Post : Imperative.Env Expression → Prop},
        -- `Pre` admits only entry environments over `F` satisfying the axioms before each
        -- callee of `ss`, binding the formals of `proc` as `Procedure.contractPre` asks.
        (∀ ρ, Pre ρ → ρ.factory.factory = F ∧
          (∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
            ∀ σ, Core.Specification.AxiomsBeforeProcedureDecl n p ⟨σ, ρ.factory⟩) ∧
          Hoare.Procedure.inputAsPredicate proc ρ ∧ Hoare.Procedure.outputAsPredicate proc ρ ∧
          Hoare.Procedure.oldInoutAsPredicate proc ρ) →
        (∀ ρ ρ' : Imperative.Env Expression, Imperative.Env.ExtendsWith isReserved ρ ρ' →
          Post ρ' → Post ρ) →
        Hoare.Triple p'.findProcByString? base Pre ss' Post F →
        Hoare.Triple p.findProcByString? (base.extend [callElimPrefix]) Pre ss Post F := by
  obtain ⟨k, ss', hd, hsem⟩ := overapproximatesTraces_coreProgram h hgen base cparams hpre
    hcontract hwfp hwtp hC0 hts0 hformalsNotReserved hdecl hnr hproc
    hbody hground hcalls
  refine ⟨k, ss', hd, fun {Pre Post} hpin hpost htriple => ?_⟩
  exact overapproximatesTraces2UptoWhen_triple_of_sourceRuns (EventLang.coreBlock _)
    (EventLang.coreBlock _) (DenoteBasedInterp F) _ _ _ _ _ _ _ ss ss'
    (ite_eq_left_iff.mpr fun h => absurd rfl h) hsem htriple
    trivial (fun _ => True) (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial)
    (fun ρ₀ hp _ => ⟨ρ₀, ⟨rfl, hpin ρ₀ hp⟩, hp⟩)
    (fun _ _ _ _ hr hv => hr.impliesAssertValidity hv)
    (fun _ _ _ _ hr hv hs => hr.reachable hv hs)
    (fun _ ρ' ρ'' _ _ _ _ hext hp => hpost ρ' ρ'' hext hp)

/-- **A run of the call-elimination phase is a run of `callElim'`.**  A successful run of
    `callElimPipelinePhase` on `p` from the state `s` runs `CallElim.callElim' p avoid` from a
    state with the generator of `s`, and returns its output with identifier prefixes recorded,
    which keeps its declarations. -/
theorem callElim'_of_callElimPipelinePhase {p out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (callElimPipelinePhase.transform p).run s = (.ok (b, out), s')) :
    ∃ avoid σ σ' p' pfxs, CallElim.callElim' p avoid σ = (.ok (b, p'), σ') ∧
      σ.genState = s.genState ∧ out = p'.addIdentPrefixes pfxs := by
  -- The phase claims its prefixes, rejects marker labels and labels with the prefix of its
  -- precondition assumptions, which leaves the state alone, and runs `callElim'`.
  have hinner : ∀ (free : Bool) (σ σ' : Transform.CoreTransformState) c o,
      ((do
        rejectMarkerLabels "call elimination" CallElim.callElimAssumePrefix p
        rejectMarkerLabels "call elimination" CallElim.callElimHavocPrefix p
        rejectMarkerLabels "call elimination" CallElim.callElimPrePrefix p
          (what := "precondition assumptions")
        CallElim.callElim' p (avoid := !free)) : Transform.CoreTransformM (Bool × Program)).run σ
        = (.ok (c, o), σ') → CallElim.callElim' p (!free) σ = (.ok (c, o), σ') := by
    intro free σ σ' c o hr
    cases h1 : Program.labelWithPrefix? CallElim.callElimAssumePrefix p <;>
    cases h2 : Program.labelWithPrefix? CallElim.callElimHavocPrefix p <;>
    cases h3 : Program.labelWithPrefix? CallElim.callElimPrePrefix p <;>
    simp only [rejectMarkerLabels, h1, h2, h3, ExceptT.run, bind, ExceptT.bind, ExceptT.mk,
      ExceptT.bindCont, StateT.bind, throw, throwThe, MonadExceptOf.throw, ExceptT.pure, pure,
      StateT.pure] at hr
    · exact hr
    all_goals cases hr
  simp only [callElimPipelinePhase] at h
  -- `withClaimedPrefixes` runs its transform from a state with the generator of `s`.
  obtain ⟨_, free, σ, out₀, ht, hg, rfl⟩ := Transform.withClaimedPrefixes_run h
  exact ⟨!free, σ, s', out₀, _, hinner free σ s' b out₀ ht, hg, rfl⟩

end -- public section

end Core.CallElim
