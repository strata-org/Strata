/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.SpecificationProps
public import Strata.Transform.SpecHoareConnection
public import Strata.Languages.Core.Logic.Hoare
public import Strata.Languages.Core.Logic.LangDef
public import Strata.DL.Imperative.Logic.HoareTemplate
public import Strata.Transform.InsertLoopInvariantAssertsCoreProps
import Strata.Transform.InsertLoopInvariantAssertsProps
import Strata.Languages.Core.Typing.Props.ProgramTypeProps
public import Strata.Transform.CoreSpecification
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.NameSetsProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Core.FactoryProps
import Strata.Transform.LoopElimProps
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.Logic.ContractToHoareTripleProps
import Strata.Transform.DeadDefElimProps
import Strata.DL.Lambda.LTyProps
import Strata.Util.HMapsProps
import Strata.Languages.Core.ProcedureProps

/-! # Core correctness of inserting loop invariant checks

Over Core's event language for statement lists (`EventLang.coreBlock`), the pass
`Core.insertLoopInvariantAsserts` that the verifier runs inserts the checks of the invariants
and measures of the loops of each procedure body.  When it succeeds from a well-formed generator
state, each call-free structured procedure body `ss` has, at its position in the output, a body
`ss'` such that sending `ss` to `ss'` is a trace over-approximation
(`Core.InsertLoopInvAsserts.overapproximatesTraces_coreProgram`).  From every entry environment
satisfying the gate `BlockInitEnvWF` at parameters reserving the prefix of the measure snapshot
variables (`prefixesReserved mp`), every finite trace and every terminating or
exiting run of `ss` has a trace or run of `ss'`, ending the same way in the same environment for
a run, whose trace is the source's with each condition captured in a store extended with measure
snapshots and with assertions inserted (`Trace.InsertsAsserts`), and then assumptions that
evaluate to `true` or copy the condition, with the same value, of an earlier inserted assertion
of an invariant (`Trace.InsertsCheckedAssumes`, with the inserted invariant assertions
`InsertLoopInvAsserts.InvCheck`).  `ss'` satisfies the gate at the parameters without that
reservation, when none of their prefixes is a prefix of the snapshot names' prefix
(`mp`) or starts with it.

The gate's `measuresTyped` gives each measure the integer type under its annotations, which,
with `fvarTypesOk`, makes it evaluate to an integer where its loop is entered: the measure
snapshot `init` of the output never blocks.

An inserted assumption of an invariant holds only where the assertion before it does, so
assertion validity transported back to the source
(`Core.InsertLoopInvAsserts.assertValid_coreProgram`) asks for the validity of the inserted
invariant assertions as well, under an interpretation for which conditions with the same value
hold alike and true conditions hold, as evaluation to `true`
(`Core.InsertLoopInvAsserts.evalInterp_stableUnder`,
`Core.LoopElim.evalInterp_trueStutterHolds`).  A verifier sound on event traces that passes
`ss'` makes every assertion of `ss` valid
(`Core.InsertLoopInvAsserts.validOnTracesVerifier_coreProgram`): it makes every assertion of `ss'`
valid, those of the invariants included.  The results are instances of the lemmas of
`InsertLoopInvariantAssertsCoreProps`, stated for every transformation whose outputs are images
of its inputs under `BlockRel []`.

The phase that runs the pass, `Core.insertLoopInvariantAssertsPipelinePhase`, keeps programs
well typed
(`Core.InsertLoopInvAsserts.insertLoopInvariantAssertsPipelinePhase_preservesWellTyped`
follows): the checks are booleans in the scopes of their loop, and each measure snapshot is
named apart from the variables in scope.  It carries the contract triple of a procedure with a
structured body, in a program without calls, back from its output
(`Core.InsertLoopInvAsserts.insertLoopInvariantAssertsPipelinePhase_preservesContractTriple`, a
`Specification.PhasePreservesContractTripleWhen`), to the input's at the same gate parameters:
the entries of a contract bind only the formals and their `old` copies, which the snapshot
prefix avoids.

Key theorems: `Core.InsertLoopInvAsserts.overapproximatesTraces_coreProgram`,
`Core.InsertLoopInvAsserts.assertValid_coreProgram`,
`Core.InsertLoopInvAsserts.triple_body_coreProgram`,
`Core.InsertLoopInvAsserts.insertLoopInvariantAssertsPipelinePhase_preservesContractTriple`,
`Core.InsertLoopInvAsserts.validOnTracesVerifier_coreProgram`,
`Core.InsertLoopInvAsserts.evalInterp_stableUnder`,
`Core.InsertLoopInvAsserts.insertLoopInvariantAssertsPipelinePhase_preservesWellTyped`. -/

namespace Core.InsertLoopInvAsserts

open Core Core.Logic Imperative Imperative.BigStep Imperative.InsertLoopInvAsserts
  Imperative.Specification Imperative.Specification.Transform Strata.Logic

public section

variable {mp : String}

variable (π : String → Option Procedure)

/-! The results below hold whichever loop numbers `taken` the pass avoids. -/

variable {taken : Std.HashSet String}

/-- Evaluation to `true` gives the same truth value to conditions with the same value. -/
theorem evalInterp_stableUnder (allowed : Expression.Factory → Prop) :
    (evalInterp : ConditionInterp Expression).StableUnder (EventArg.SameValue allowed) := by
  intro _ a b ⟨_, hf, _, hv⟩
  change Expression.eval a.factory a.store a.expr = some (HasBool.ttVal a.factory) ↔
    Expression.eval b.factory b.store b.expr = some (HasBool.ttVal b.factory)
  rw [hv, hf]

/-- **The Core pass over-approximates the traces of each procedure body.** When
    `Core.insertLoopInvariantAsserts p` succeeds with `p'` from a state whose generator state is
    well formed, a procedure of `p` with a structured body `ss` has, at its position in `p'`, a body
    `ss'` such that sending `ss` to `ss'` over-approximates traces as in
    `overapproximatesTraces_of_blockRel`, from every entry environment satisfying `BlockInitEnvWF`
    at `base` with `prefixesReserved mp` reserved. -/
theorem overapproximatesTraces_coreProgram (base : InitEnvWFParams)
    (hprefixes : ∀ p ∈ base.prefixIdents,
      ¬ p.toList.isPrefixOf mp.toList ∧ ¬ mp.toList.isPrefixOf p.toList)
    {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (hgen : σ.genState.WF)
    (h : insertLoopInvariantAsserts p taken mp σ = (.ok (c, p'), σ'))
    {i : Nat} {proc : Procedure} {md : Imperative.MetaData Expression} {ss : Statements}
    (hproc : p.decls[i]? = some (.proc proc md)) (hbody : proc.body = .structured ss opq) :
    ∃ ss', p'.decls[i]? = some (.proc { proc with body := .structured ss' opq } md) ∧
      OverapproximatesTracesUptoWhen
        (RComp (Trace.InsertsAsserts (WellFormedSemanticEval (P := Expression)))
          (Trace.InsertsCheckedAssumes (WellFormedSemanticEval (P := Expression)) InvCheck []))
        -- Both executions start from the same environment.
        (· = ·)
        -- Completed runs end in the same environment.
        (· = ·)
        (EventLang.coreBlock π) (EventLang.coreBlock π)
        (fun (s : Statements) => if s = ss then some ss' else none)
        (fun s => Statements.noCalls s = Bool.true) (base.extend (prefixesReserved mp)) base :=
  have ⟨ss', hd, hrel⟩ := insertLoopInvariantAsserts_body_blockRel hgen h hproc hbody
  ⟨ss', hd, overapproximatesTraces_of_blockRel π base hprefixes (single_blockRel hrel)⟩

/-- **The Core pass transports assertion validity back to each procedure body.**  When
    `Core.insertLoopInvariantAsserts p` succeeds with `p'` from a state whose generator state is
    well formed, a structured body `ss` of a procedure of `p` has, at its position in `p'`, a
    body `ss'` such that, for an interpretation `I` under which conditions with the same value
    hold alike and every condition that evaluates to `true` holds, under factories satisfying
    `WellFormedSemanticEval`, and given the validity on `ss'` of its inserted invariant
    assertions from every environment satisfying `BlockInitEnvWF base ss'`, sending `ss` to
    `ss'` preserves assertion validity when `ss` is call-free, from `BlockInitEnvWF` at `base`
    on `ss'` to `BlockInitEnvWF` at `base` with `prefixesReserved mp` reserved on `ss`. -/
theorem assertValid_coreProgram (base : InitEnvWFParams)
    (hprefixes : ∀ p ∈ base.prefixIdents,
      ¬ p.toList.isPrefixOf mp.toList ∧ ¬ mp.toList.isPrefixOf p.toList)
    {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (hgen : σ.genState.WF)
    (h : insertLoopInvariantAsserts p taken mp σ = (.ok (c, p'), σ'))
    {i : Nat} {proc : Procedure} {md : Imperative.MetaData Expression} {ss : Statements}
    (hproc : p.decls[i]? = some (.proc proc md)) (hbody : proc.body = .structured ss opq) :
    ∃ ss', p'.decls[i]? = some (.proc { proc with body := .structured ss' opq } md) ∧
      ∀ {I : ConditionInterp Expression},
        I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))) →
        I.TrueStutterHolds (WellFormedSemanticEval (P := Expression)) →
        (∀ ρ₀ cfg trace, BlockInitEnvWF base ss' ρ₀ →
          (EventLang.coreBlock π).traceStar ((EventLang.coreBlock π).stmtCfg ss' ρ₀) trace cfg →
          Trace.AssertionsValidFromP Expression I InvCheck [] trace) →
        AssertValidityPreservedWhen I (EventLang.coreBlock π) (EventLang.coreBlock π)
          (fun (s : Statements) => if s = ss then some ss' else none)
          (fun s => Statements.noCalls s = Bool.true) (base.extend (prefixesReserved mp)) base :=
  have ⟨ss', hd, hrel⟩ := insertLoopInvariantAsserts_body_blockRel hgen h hproc hbody
  ⟨ss', hd, fun {_} hstable htrue hchecks =>
    assertValidityPreservedWhen_single _ fun hnc _ hvalid =>
      assertValid_of_blockRel π base hprefixes hrel hnc hstable htrue hchecks hvalid⟩

/-- **The Core pass transports Hoare triples back to each procedure body.**  When
    `Core.insertLoopInvariantAsserts p` succeeds with `p'` from a state whose generator state is
    well formed, a call-free structured body `ss` of a procedure of `p` has, at its position in
    `p'`, a body `ss'` that declares variables only at monotypes when `ss` does, such that, for a
    precondition admitting only entry environments over `F`, when no prefix of `base` is a
    prefix of `mp` or starts with it:
    * a Core triple `{Pre} ss' {Post}` over `F` at `base` gives the triple `{Pre} ss {Post}` at
      `base` with `prefixesReserved mp` reserved;
    * for every type substitution `S`, a Core triple on `ss'` with its types mapped by `S` and
      wrapped in the procedure block at `base`, with calls resolved against any `π'`, gives the
      triple on `ss` alike at `base` with `prefixesReserved mp` reserved, with calls resolved
      against any `π`.
    The second form is what `insertLoopInvariantAssertsPipelinePhase_preservesContractTriple`
    reads at each instance of a procedure. -/
theorem triple_body_coreProgram (base : InitEnvWFParams)
    (hprefixes : ∀ p ∈ base.prefixIdents,
      ¬ p.toList.isPrefixOf mp.toList ∧ ¬ mp.toList.isPrefixOf p.toList)
    {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (hgen : σ.genState.WF)
    (h : insertLoopInvariantAsserts p taken mp σ = (.ok (c, p'), σ'))
    {i : Nat} {proc : Procedure} {md : Imperative.MetaData Expression} {ss : Statements}
    {opq : Bool} (hproc : p.decls[i]? = some (.proc proc md))
    (hbody : proc.body = .structured ss opq) (hnc : Statements.noCalls ss = Bool.true) :
    ∃ ss', p'.decls[i]? = some (.proc { proc with body := .structured ss' opq } md) ∧
      ((Imperative.Block.initTypes ss).all Lambda.LTy.isMonoType = Bool.true →
        (Imperative.Block.initTypes ss').all Lambda.LTy.isMonoType = Bool.true) ∧
      (∀ {F : Lambda.Factory CoreLParams} {Pre Post : Imperative.Env Expression → Prop},
        (∀ ρ₀, Pre ρ₀ → ρ₀.factory.factory = F) →
        Core.Logic.Hoare.Triple π base Pre ss' Post F →
        Core.Logic.Hoare.Triple π (base.extend (prefixesReserved mp)) Pre ss Post F) ∧
      ∀ (S : Lambda.Subst) {π π' : String → Option Procedure} {F : Lambda.Factory CoreLParams}
        {Pre Post : Imperative.Env Expression → Prop},
        (∀ ρ₀, Pre ρ₀ → ρ₀.factory.factory = F) →
        Core.Logic.Hoare.Triple π' base Pre
          [Imperative.Stmt.block "" (mapStmtsTys (Lambda.LMonoTy.subst S) ss') #[]] Post F →
        Core.Logic.Hoare.Triple π (base.extend (prefixesReserved mp)) Pre
          [Imperative.Stmt.block "" (mapStmtsTys (Lambda.LMonoTy.subst S) ss) #[]] Post F :=
  have ⟨ss', hd, hrel⟩ := insertLoopInvariantAsserts_body_blockRel hgen h hproc hbody
  ⟨ss', hd, fun hm => List.all_eq_true.2 fun ty hty => by
      rcases hrel.defs.2.2 ty hty with hty | rfl
      · exact List.all_eq_true.1 hm ty hty
      · exact Lambda.LTy.isMonoType_forAll_nil _,
    fun hpin h => triple_of_blockRel π base hprefixes hrel hnc hpin h,
    fun S _ _ _ _ _ hpin h => triple_procBlock_of_blockRel _ base hprefixes hrel hnc S hpin h⟩

/-- **A verifier run after the Core pass is sound on each procedure body.**  When
    `Core.insertLoopInvariantAsserts p` succeeds with `p'` from a state whose generator state is
    well formed, a call-free structured body `ss` of a procedure of `p` has, at its position in
    `p'`, a body `ss'` such that, for an interpretation `I` under which conditions with the same
    value hold alike and every condition that evaluates to `true` holds, under factories
    satisfying `WellFormedSemanticEval`, and a verifier `analyze` that passes only lists whose
    traces from entries satisfying `BlockInitEnvWF base` have every assertion valid under `I`:
    if `analyze` passes `ss'`, every assertion of every
    trace of `ss` from an entry satisfying `BlockInitEnvWF` at `base` with `prefixesReserved mp`
    reserved is valid under `I`. -/
theorem validOnTracesVerifier_coreProgram (base : InitEnvWFParams)
    (hprefixes : ∀ p ∈ base.prefixIdents,
      ¬ p.toList.isPrefixOf mp.toList ∧ ¬ mp.toList.isPrefixOf p.toList)
    {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (hgen : σ.genState.WF)
    (h : insertLoopInvariantAsserts p taken mp σ = (.ok (c, p'), σ'))
    {i : Nat} {proc : Procedure} {md : Imperative.MetaData Expression} {ss : Statements}
    (hproc : p.decls[i]? = some (.proc proc md)) (hbody : proc.body = .structured ss opq)
    (hnc : Statements.noCalls ss = Bool.true) :
    ∃ ss', p'.decls[i]? = some (.proc { proc with body := .structured ss' opq } md) ∧
      ∀ {I : ConditionInterp Expression},
        I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))) →
        I.TrueStutterHolds (WellFormedSemanticEval (P := Expression)) →
      ∀ {analyze : Statements → Bool},
        Analysis.ValidOnTracesVerifier (EventLang.coreBlock π) I (BlockInitEnvWF base)
          analyze →
        analyze ss' = Bool.true →
        AllAssertsValidOnTracesWhen (EventLang.coreBlock π) I
          (BlockInitEnvWF (base.extend (prefixesReserved mp)) ss) ss :=
  have ⟨ss', hd, hrel⟩ := insertLoopInvariantAsserts_body_blockRel hgen h hproc hbody
  ⟨ss', hd, fun {_} hstable htrue {_} hsound hpass ρ₀ cfg trace hwf htrace =>
    validOnTracesVerifier_of_blockRel π base hprefixes (single_blockRel hrel) hstable htrue
      hsound ss (by simpa [Analysis.thenVerify] using hpass) ρ₀ cfg trace ⟨hnc, hwf⟩ htrace⟩

/-! ## The pipeline phase, `insertLoopInvariantAssertsPipelinePhase` -/

/-- **The phase inserting loop invariant checks keeps programs well typed**
    (`TypeSpec.ProgramWellTyped`), in the same context. The snapshot names start with a prefix
    (`chosenPrefix`) that starts with `measurePrefix` and that no internal name of the input
    starts with, so they are apart from the formals and the variables the bodies declare. It ends
    with a well-formed generator state and the factory it started with
    (`insertLoopInvariantAssertsPipelinePhase_factory`). -/
theorem insertLoopInvariantAssertsPipelinePhase_preservesWellTyped :
    Specification.PhasePreservesWellTypedWhen (fun _ _ => True)
      insertLoopInvariantAssertsPipelinePhase := by
  intro C p s p' s' hwf hF hSC hknown _ hwt hrun
  have hcore : ∀ (nm : String) (f : Lambda.LFunc CoreLParams), Core.Factory[nm]? = some f →
      C.functions[nm]? = some f := fun nm f h => hSC ▸ hF.holdsCore nm f h
  have hfac := insertLoopInvariantAssertsPipelinePhase_factory hwf hrun
  obtain ⟨c, taken, σ, out, hins, hg, hdecls⟩ := insertLoopInvariantAsserts_of_pipelinePhase hrun
  obtain ⟨hrel, hwf'⟩ := insertLoopInvariantAsserts_blockRel (hg ▸ hwf) hins
  refine ⟨?_, hwf', hfac ▸ hF⟩
  rw [hfac, ← hSC]
  refine TypeSpec.ProgramWellTyped.of_bodyRel hwt (hdecls ▸ hrel) (fun d hd => hd)
    fun C' proc md ss ss' opq hd hb hss hext htypes hcalls hp => ?_
  have hq := Program.freshPrefix_prefix p measurePrefix
  exact procWellTyped_of_blockRel_prefix htypes hcalls hb hss
    (hext.functions _ _ (hcore _ _ coreFactory_boolNot))
    (hext.functions _ _ (hcore _ _ coreFactory_intLt))
    (hknown.trans hext.knownTypes)
    (by rw [String.startsWith_eq_isPrefixOf]; exact List.isPrefixOf_iff_prefix.2 hq)
    (fun y h => by rw [Strata.Util.HMaps.find?_nil y] at h; cases h)
    (fun y hy => Program.startsWith_freshPrefix_false measurePrefix_isInternal
      (Program.mem_internalNames_of_formal hd hy))
    (fun y hy => Program.startsWith_freshPrefix_false measurePrefix_isInternal
      (Program.mem_internalNames_of_body hd hb (.inl (List.mem_map_of_mem hy)))) hp


/-- **The phase inserting loop invariant checks carries contract triples back from its output**
    (`Specification.PhasePreservesContractTripleWhen`), at the same parameters `base`: when the
    procedure named `f` has a structured body, in a program that makes no call
    (`ProgramFact.noCalls`), the procedure named `f` in the output meeting its contract
    (`Core.Logic.Hoare.Procedure.contractTriple`) gives the procedure named `f` in the input meeting
    its own, at every instance of its type parameters, when no prefix of `base` is a prefix of the
    snapshot names' prefix (`measurePrefix`) or starts with it.  The contract's entries bind only
    the formals and their `old` copies (`Procedure.entryScopeAsPredicate`), which, like the
    variables of the body, are named apart from the snapshots: the snapshot prefix the phase
    chooses is fresh for the program's names. -/
theorem insertLoopInvariantAssertsPipelinePhase_preservesContractTriple (base : InitEnvWFParams)
    (hprefixes : ∀ p ∈ base.prefixIdents,
      ¬ p.toList.isPrefixOf measurePrefix.toList ∧ ¬ measurePrefix.toList.isPrefixOf p.toList) :
    Specification.PhasePreservesContractTripleWhen (fun _ p f =>
      (∀ proc, p.findProcByString? f = some proc → ∃ ss opq, proc.body = .structured ss opq) ∧
        ProgramFact.noCalls.holds p)
      base base insertLoopInvariantAssertsPipelinePhase := by
  intro C p s p' s' f hwf _ _ _ ⟨hpre, hncp⟩ _ hrun
  rw [insertLoopInvariantAssertsPipelinePhase_factory hwf hrun]
  obtain ⟨c, taken, σ, q, hins, hg, hdecls⟩ := insertLoopInvariantAsserts_of_pipelinePhase hrun
  have hrel := (insertLoopInvariantAsserts_blockRel (hg ▸ hwf) hins).1
  rw [← hdecls] at hrel
  refine Core.Logic.Hoare.Procedure.contractTriple_of_bodyRel_entryScope hrel fun proc hf => ?_
  obtain ⟨ss, opq, hb⟩ := hpre proc hf
  have hnc := ProgramFact.noCalls_of_findProcByString? hncp hf hb
  have hq := Program.freshPrefix_prefix p measurePrefix
  obtain ⟨md, _, hds, -⟩ := Program.findProcByString?_decomp hf
  have hd : Decl.proc proc md ∈ p.decls := hds ▸ List.mem_append_right _ List.mem_cons_self
  have hfresh : ∀ y : String, (Strata.Name.isInternal y = Bool.true → y ∈ p.internalNames) →
      ¬ (p.freshPrefix measurePrefix).toList.isPrefixOf y.toList := fun y hy hm => by
    have h := Program.startsWith_freshPrefix_false measurePrefix_isInternal hy
    rw [String.startsWith_eq_isPrefixOf, hm] at h
    cases h
  have hold : ∀ n, ¬ (p.freshPrefix measurePrefix).toList.isPrefixOf
      (CoreIdent.mkOld n).name.toList := fun n hm => by
    have hI := measurePrefix_isInternal
    rw [Strata.Name.isInternal, String.startsWith_eq_isPrefixOf] at hI
    have h := (List.isPrefixOf_iff_prefix.1 hI).trans (hq.trans (List.isPrefixOf_iff_prefix.1 hm))
    simp [CoreIdent.mkOld, CoreIdent.oldStr, Strata.Name.internalMarker] at h
  refine ⟨ss, opq, hb, fun ss' hss =>
    ⟨fun hm => List.all_eq_true.2 fun ty hty => ?_,
      fun S _ _ _ hpin hsc h ρ₀ hpre hwf =>
        triple_procBlock_of_blockRel _ base (prefixes_apart_of_prefix hq hprefixes) hss hnc S hpin
          h ρ₀ hpre (blockInitEnvWF_extend_of_fresh hwf (fun x hx => ?_) fun x hx => ?_)⟩⟩
  · rcases hss.defs.2.2 ty hty with hty | rfl
    · exact List.all_eq_true.1 hm ty hty
    · exact Lambda.LTy.isMonoType_forAll_nil _
  · rcases (Procedure.mem_entryScope proc x).1 (hsc ρ₀ hpre x hx) with hy | ⟨n, -, rfl⟩
    · exact hfresh _ (Program.mem_internalNames_of_formal hd (by
        rw [List.mem_append]; exact hy))
    · exact hold n.name
  · simp only [Imperative.Block.definedVars, Imperative.Stmt.definedVars, Bool.false_eq_true,
      ↓reduceIte, List.append_nil, mapStmtsTys_definedVars] at hx
    exact hfresh _ (Program.mem_internalNames_of_body hd hb (.inl (List.mem_map_of_mem hx)))

end -- public section

end Core.InsertLoopInvAsserts
