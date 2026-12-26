/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CoreSpecification
public import Strata.Languages.Core.Analysis.DeductiveVerification
public import Strata.DL.Imperative.Logic.TerminationProps
import Strata.Languages.Core.StatementSemanticsProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.Util.RelationsProps
import all Strata.Languages.Core.Procedure
import all Strata.Util.ListMap
import Strata.Languages.Core.ProcedureProps
import Strata.Util.ListMapProps
import Strata.Languages.Core.FactoryWF
import Strata.Languages.Core.FactoryProps
import Strata.Languages.Core.Typing.Props.FactoryBeforeProcedureProps

/-! # Core specification properties

Supporting results for `CoreSpecification`: projections of the typed
procedure-entry environment.

## Key results

- `mem_procVerifyInitIdents_of_input`, `mem_procVerifyInitIdents_of_output`, and
  `mem_procVerifyInitIdents_of_oldInout` identify required procedure-entry slots, and
  `procVerifyInitIdents_names` says their names are the procedure's entry scope.
- `ProcEnvWF.storeDefined`, `ProcEnvWF.inputTyped`, `ProcEnvWF.outputTyped`, and
  `ProcEnvWF.oldInoutTyped` project definedness and typed values from `ProcEnvWF`.
- `ProcEnvWF.of_sameSignature` — an entry environment carries over to a
  procedure with the same header and specification.
- `PhasePreservesWellTypedWhen.comp` — phases that keep programs well typed compose: running one
  and then the other keeps the program well typed; `Analysis.PhasesRun.preservesWellTyped` does
  the same for a sequence of phases (`Analysis.PhasesRun`) sharing a condition each of them keeps.
- `PhasePreservesContractTripleWhen.comp` — phases that carry contract triples back compose.
- `StateFactoryWF.core` — `Core.Factory` is a well-formed factory of a pipeline state.
- `overapproximatesTraces_body_of_block` — a target that runs a statement list as a block
  over-approximates as the list itself, when the list has no escaping `exit`.
-/

public section

namespace Core.Specification

open Core Core.Logic Imperative Strata.Logic Imperative.Logic

/-! ### Convenient projections of `ProcEnvWF.storeDefinedAndWellTyped` -/

/-- An input parameter (with its declared type) is one of the variables that
    must be initialized before the body runs. -/
theorem mem_procVerifyInitIdents_of_input {proc : Procedure}
    {id : Expression.Ident} {ty : Lambda.LMonoTy}
    (h : (id, ty) ∈ proc.header.inputs.toList) :
    (id, ty) ∈ procVerifyInitIdents proc := by
  unfold procVerifyInitIdents
  exact List.mem_append_left _ (List.mem_append_left _ h)

/-- An output parameter (with its declared type) is one of the variables that
    must be initialized before the body runs. -/
theorem mem_procVerifyInitIdents_of_output {proc : Procedure}
    {id : Expression.Ident} {ty : Lambda.LMonoTy}
    (h : (id, ty) ∈ proc.header.outputs.toList) :
    (id, ty) ∈ procVerifyInitIdents proc := by
  unfold procVerifyInitIdents
  exact List.mem_append_left _ (List.mem_append_right _ h)

/-- The old snapshot of an in-out parameter (with the parameter's original
    type) is one of the variables that must be initialized before the body
    runs. -/
theorem mem_procVerifyInitIdents_of_oldInout {proc : Procedure}
    {id : Expression.Ident} {ty : Lambda.LMonoTy}
    (h : (id, ty) ∈ proc.header.getInoutParams.toList) :
    (CoreIdent.mkOld id.name, ty) ∈ procVerifyInitIdents proc := by
  unfold procVerifyInitIdents
  exact List.mem_append_right _ (List.mem_map_of_mem h)

/-- The names of the variables that must be initialized before the body runs are the
    procedure's entry scope. -/
theorem procVerifyInitIdents_names (proc : Procedure) :
    (procVerifyInitIdents proc).map (·.1) = proc.entryScope := by
  rw [Procedure.entryScope_eq]
  simp only [procVerifyInitIdents, List.map_append, ListMap.keys_eq_map_fst, ListMap.toList]
  congr 1
  · exact List.map_append
  · exact List.map_map.trans
      (List.map_map (g := fun y : CoreIdent => CoreIdent.mkOld y.name) (f := Prod.fst)).symm

/-- Definedness projection: every variable that must be initialized holds
    *some* value. -/
theorem ProcEnvWF.storeDefined {params : InitEnvWFParams} {proc : Procedure}
    {ρ : Imperative.Env Expression} (h : ProcEnvWF params proc ρ)
    {id : Expression.Ident} {ty : Lambda.LMonoTy}
    (hm : (id, ty) ∈ procVerifyInitIdents proc) :
    (ρ.store id).isSome := by
  obtain ⟨v, hv, _⟩ := h.storeDefinedAndWellTyped id ty hm
  rw [hv]; rfl

/-- Typed-value projection for input parameters. -/
theorem ProcEnvWF.inputTyped {params : InitEnvWFParams} {proc : Procedure}
    {ρ : Imperative.Env Expression} (h : ProcEnvWF params proc ρ)
    {id : Expression.Ident} {ty : Lambda.LMonoTy}
    (hm : (id, ty) ∈ proc.header.inputs.toList) :
    ∃ v, ρ.store id = some v ∧
      HasVal.valueOfTy ρ.factory v (Lambda.LTy.forAll [] ty) :=
  h.storeDefinedAndWellTyped id ty (mem_procVerifyInitIdents_of_input hm)

/-- Typed-value projection for output parameters. -/
theorem ProcEnvWF.outputTyped {params : InitEnvWFParams} {proc : Procedure}
    {ρ : Imperative.Env Expression} (h : ProcEnvWF params proc ρ)
    {id : Expression.Ident} {ty : Lambda.LMonoTy}
    (hm : (id, ty) ∈ proc.header.outputs.toList) :
    ∃ v, ρ.store id = some v ∧
      HasVal.valueOfTy ρ.factory v (Lambda.LTy.forAll [] ty) :=
  h.storeDefinedAndWellTyped id ty (mem_procVerifyInitIdents_of_output hm)

/-- Typed-value projection for the old snapshots of in-out parameters. -/
theorem ProcEnvWF.oldInoutTyped {params : InitEnvWFParams} {proc : Procedure}
    {ρ : Imperative.Env Expression} (h : ProcEnvWF params proc ρ)
    {id : Expression.Ident} {ty : Lambda.LMonoTy}
    (hm : (id, ty) ∈ proc.header.getInoutParams.toList) :
    ∃ v, ρ.store (CoreIdent.mkOld id.name) = some v ∧
      HasVal.valueOfTy ρ.factory v (Lambda.LTy.forAll [] ty) :=
  h.storeDefinedAndWellTyped (CoreIdent.mkOld id.name) ty
    (mem_procVerifyInitIdents_of_oldInout hm)


/-- `ProcEnvWF` reads only a procedure's header, its specification and the
    well-formedness of its body. So an entry environment of `proc` is one of any
    `proc'` with the same header and specification whose body is well formed
    from it. -/
theorem ProcEnvWF.of_sameSignature {params : InitEnvWFParams} {proc proc' : Procedure}
    {ρ : Imperative.Env Expression} (h : ProcEnvWF params proc ρ)
    (h_header : proc'.header = proc.header) (h_spec : proc'.spec = proc.spec)
    (h_structured : ∀ ss opq, proc'.body = .structured ss opq →
      Core.Logic.BlockInitEnvWF params [Stmt.block "" ss #[]] ρ)
    (h_cfg : ∀ cfg opq, proc'.body = .cfg cfg opq → Core.Logic.CFGInitEnvWF params cfg ρ) :
    ProcEnvWF params proc' ρ where
  toWellFormedSemanticEval := h.toWellFormedSemanticEval
  storeValues := h.storeValues
  storeDefinedAndWellTyped id ty hm := by
    rw [procVerifyInitIdents, h_header] at hm
    exact h.storeDefinedAndWellTyped id ty hm
  oldInoutMatchesInout := by rw [h_header]; exact h.oldInoutMatchesInout
  storeOnlyEntryScope := by
    rw [Procedure.entryScope_of_header_eq h_header]
    exact h.storeOnlyEntryScope
  preconditionsHold := by rw [h_spec]; exact h.preconditionsHold
  structuredBodyWF := h_structured
  cfgBodyWF := h_cfg

/-! ### Composing phases that keep programs well typed -/

/-- **Phases that keep programs well typed compose.**  When `phase₁` keeps programs well typed
    under `Pre₁` and `phase₂` under `Pre₂`, a run of `phase₁` from `p` followed by a run of
    `phase₂` from the program and state it returns keeps `p` well typed, when
    `Pre₁` holds of `p` and `Pre₂` of the intermediate program in the context with the functions
    of the factory `phase₁` leaves. `phase₂` starts from the generator, the factory and the
    context `phase₁` left, and the run ends in a state whose generator is well formed and whose
    factory is well formed (`StateFactoryWF`). -/
theorem PhasePreservesWellTypedWhen.comp
    {Pre₁ Pre₂ : Lambda.LContext CoreLParams → Program → Prop}
    {phase₁ phase₂ : PipelinePhase}
    (h₁ : PhasePreservesWellTypedWhen Pre₁ phase₁) (h₂ : PhasePreservesWellTypedWhen Pre₂ phase₂)
    {C : Lambda.LContext CoreLParams} {p p₁ p' : Program}
    {s s₁ s' : Transform.CoreTransformState} (hwf : s.genState.WF)
    (hF : StateFactoryWF s.factory) (hfac : C.functions = s.factory)
    (hknown : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hpre₁ : Pre₁ C p) (hwt : TypeSpec.ProgramWellTyped C [] p)
    (hrun₁ : phase₁.Runs s p s₁ p₁) (hpre₂ : Pre₂ { C with functions := s₁.factory } p₁)
    (hrun₂ : phase₂.Runs s₁ p₁ s' p') :
    TypeSpec.ProgramWellTyped { C with functions := s'.factory } [] p' ∧ s'.genState.WF ∧
      StateFactoryWF s'.factory :=
  have ⟨hwt₁, hwf₁, hF₁⟩ := h₁ C p s p₁ s₁ hwf hF hfac hknown hpre₁ hwt hrun₁
  h₂ { C with functions := s₁.factory } p₁ s₁ p' s' hwf₁ hF₁ rfl hknown hpre₂ hwt₁ hrun₂

/-- **A sequence of phases that keep programs well typed keeps programs well typed.** When every
    phase of `phases` keeps programs well typed under `Inv`, and `Inv` carries over a run of each to
    the context with the functions of the factory the run leaves, a run of the sequence
    (`Analysis.PhasesRun`), from a state with a well-formed generator and a well-formed factory
    (`StateFactoryWF`), on a program well typed with `Inv` in a context whose functions are that
    factory and which registers `Core.KnownTypes`, returns a program well typed in the context with
    the functions of the final factory; each phase starts from the generator, the factory and the
    context the one before it left. -/
theorem Analysis.PhasesRun.preservesWellTyped
    {Inv : Lambda.LContext CoreLParams → Program → Prop}
    {phases : List PipelinePhase}
    (hkeep : ∀ phase ∈ phases, ∀ C s p s' p', Inv C p → phase.Runs s p s' p' →
      Inv { C with functions := s'.factory } p')
    (hpres : ∀ phase ∈ phases, PhasePreservesWellTypedWhen Inv phase)
    {C : Lambda.LContext CoreLParams} {p p' : Program}
    {s s' : Transform.CoreTransformState} (hwf : s.genState.WF)
    (hF : StateFactoryWF s.factory) (hfac : C.functions = s.factory)
    (hknown : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hinv : Inv C p) (hwt : TypeSpec.ProgramWellTyped C [] p)
    (hrun : Analysis.PhasesRun phases s p s' p') :
    TypeSpec.ProgramWellTyped { C with functions := s'.factory } [] p' ∧ s'.genState.WF ∧
      StateFactoryWF s'.factory := by
  induction hrun generalizing C with
  | nil =>
    refine ⟨?_, hwf, hF⟩
    rw [← hfac]
    exact hwt
  | @cons phase rest s p s₁ p₁ s' p' hone _ ih =>
    have hmem : phase ∈ phase :: rest := List.mem_cons_self
    have ⟨hwt₁, hwf₁, hF₁⟩ := hpres phase hmem C p s p₁ s₁ hwf hF hfac hknown hinv hwt hone
    exact ih (C := { C with functions := s₁.factory })
      (fun q hq => hkeep q (List.mem_cons_of_mem _ hq))
      (fun q hq => hpres q (List.mem_cons_of_mem _ hq)) hwf₁ hF₁ rfl hknown
      (hkeep phase hmem C s p s₁ p₁ hinv hone) hwt₁

/-! ### Composing phases that carry contract triples back -/

/-- **Phases that carry contract triples back compose.**  When `phase₁` carries contract
    triples back from `params₁` to `params` under `Pre₁` and keeps programs well typed under
    `Q₁`, and `phase₂` carries them back from `params₂` to `params₁` under `Pre₂`, a run of
    `phase₁` from `p` followed by a run of `phase₂` from the program and state it returns carries
    the contract of `f` at `params₂` in the final program, over the final factory, back to the
    contract of `f` at `params` in `p`, over the factory the runs start from, when `Pre₁` and
    `Q₁` hold of `p` and `Pre₂` of the intermediate program in the context with the functions of
    the factory `phase₁` leaves. -/
theorem PhasePreservesContractTripleWhen.comp
    {Pre₁ Pre₂ : Lambda.LContext CoreLParams → Program → String → Prop}
    {Q₁ : Lambda.LContext CoreLParams → Program → Prop}
    {params params₁ params₂ : InitEnvWFParams} {phase₁ phase₂ : PipelinePhase}
    (h₁ : PhasePreservesContractTripleWhen Pre₁ params params₁ phase₁)
    (hwt₁ : PhasePreservesWellTypedWhen Q₁ phase₁)
    (h₂ : PhasePreservesContractTripleWhen Pre₂ params₁ params₂ phase₂)
    {C : Lambda.LContext CoreLParams} {p p₁ p' : Program}
    {s s₁ s' : Transform.CoreTransformState} {f : String} (hwf : s.genState.WF)
    (hF : StateFactoryWF s.factory) (hfac : C.functions = s.factory)
    (hknown : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hwt : TypeSpec.ProgramWellTyped C [] p)
    (hpre₁ : Pre₁ C p f) (hq₁ : Q₁ C p) (hrun₁ : phase₁.Runs s p s₁ p₁)
    (hpre₂ : Pre₂ { C with functions := s₁.factory } p₁ f)
    (hrun₂ : phase₂.Runs s₁ p₁ s' p')
    (h : Core.Logic.Hoare.Procedure.contractTriple p' params₂ f s'.factory) :
    Core.Logic.Hoare.Procedure.contractTriple p params f s.factory :=
  have ⟨hwt', hwf₁, hF₁⟩ := hwt₁ C p s p₁ s₁ hwf hF hfac hknown hq₁ hwt hrun₁
  h₁ C p s p₁ s₁ f hwf hF hfac hknown hpre₁ hwt hrun₁
    (h₂ { C with functions := s₁.factory } p₁ s₁ p' s' f hwf₁ hF₁ rfl hknown hpre₂ hwt' hrun₂ h)

/-! ### The factory pipelines start from -/

/-- **Core's built-ins are a well-formed factory of a pipeline state** (`StateFactoryWF`):
    each built-in is well formed, the factory holds itself, its functions mention only its
    functions, its evaluators commute with renaming operators, and the type parameters of its
    functions occur in their signatures and are the only type variables of their annotations.
    No built-in is a constructor or has a body, and their axioms are well typed and hold no
    datatype value.
    Closedness and the type parameters are checked by the kernel on the built-in array; the
    evaluators commute with renaming because each is built by one of a few builders that do. -/
theorem StateFactoryWF.core : StateFactoryWF Core.Factory where
  toFactoryWF := Lambda.WFLFactory.toFactory_wf Core.WFFactory
  holdsCore := fun _ _ h => h
  exprsClosed := Core.Factory_exprsClosed
  concreteEvalRenamesOps := Core.Factory_concreteEvalRenamesOps
  typeParamsScoped := Core.Factory_typeParamsScoped
  notConstr := Core.TypeSpec.coreFactory_notConstr
  bodiesTyped f hf b hb := by
    rw [Core.TypeSpec.BuiltinLikeFactory.core.noBody f hf] at hb; cases hb
  axiomsTyped := Core.TypeSpec.coreFactory_axioms_hasTypeA
  noDataLits f hf e he c hc := by
    rw [Core.TypeSpec.BuiltinLikeFactory.core.noBody f hf, Option.toList_none,
      List.nil_append] at he
    exact Core.Factory_axioms_noDataLits f hf e he c hc

/-! ### Over-approximation through a block -/

open Imperative.Specification.Transform in
/-- **A target that runs a statement list as a block over-approximates as the list itself.** When
    the target of `T` run as a labeled block over-approximates its source, its body does too, if
    the body has no `exit` that escapes it, `Rout` ignores the scoping of the block's store, and
    the body meets the target's gate from the related entries, under parameters that may differ
    from the block's: a finite run of the block is a
    finite run of its body, and a terminating run of the block a terminating run of its body
    whose store the block's projects; the block, whose body does not escape, has no exiting
    run. -/
theorem overapproximatesTraces_body_of_block {Rt Rf : Relation (Trace Expression)}
    {Rin Rout : Relation (Imperative.Env Expression)} {π πo : String → Option Procedure}
    {T : Statements → Option Statements} {pre : Statements → Prop}
    {p₁ p₂ p₂' : Core.Logic.InitEnvWFParams} (l : String) (md : MetaData Expression)
    (h : OverapproximatesTraces2UptoWhen Rt Rf Rin Rout (Core.Logic.EventLang.coreBlock π)
      (Core.Logic.EventLang.coreBlock πo) (fun st => (T st).map fun ss => [Stmt.block l ss md])
      pre p₁ p₂')
    (hcov : ∀ st ss, T st = some ss → pre st → Block.exitsCoveredByBlocks [] ss)
    (hRout : ∀ ρ ρi σ, Rout ρ { ρi with store := projectStore σ ρi.store } → Rout ρ ρi)
    (hgate : ∀ st ss, T st = some ss → pre st → ∀ ρ ρ', Rin ρ ρ' →
      (Core.Logic.EventLang.coreBlock π).initEnvWF p₁ st ρ →
      (Core.Logic.EventLang.coreBlock πo).initEnvWF p₂ ss ρ') :
    OverapproximatesTraces2UptoWhen Rt Rf Rin Rout (Core.Logic.EventLang.coreBlock π)
      (Core.Logic.EventLang.coreBlock πo) T pre p₁ p₂ := by
  intro st ss hT hpre ρ ρ' hR hwf
  have hT' : (T st).map (fun ss => [Stmt.block l ss md]) = some [Stmt.block l ss md] := by
    rw [hT]; rfl
  obtain ⟨hp, ht, he, -⟩ := h st _ hT' hpre ρ ρ' hR hwf
  have hcov' : Block.exitsCoveredByBlocks [] [Stmt.block l ss md] :=
    ⟨(exitsCoveredByBlocks_weaken [] [l] (by simp)).2 ss (hcov st ss hT hpre), trivial⟩
  refine ⟨fun cfg tr hr => ?_, fun ρ1 tr hr => ?_, fun lbl ρ1 tr hr => ?_,
    hgate st ss hT hpre ρ ρ' hR hwf⟩
  · obtain ⟨cfg', tr', hr', hrel⟩ := hp cfg tr hr
    obtain ⟨c1, h1⟩ := singleton_prefixE hr'
    obtain ⟨c2, h2⟩ := stmt_block_prefixE h1
    exact ⟨c2, tr', h2, hrel⟩
  · obtain ⟨ρ2, tr', hr', hout, hrel⟩ := ht ρ1 tr hr
    have h1 : StepStmtStarE Expression (EvalCommandE πo) (.stmt (Stmt.block l ss md) ρ') tr'
        (.terminal ρ2) := by
      rcases stmts_cons_headE (EvalCommandE πo) hr' with ⟨hcfg, _⟩ | hseq
      · cases hcfg
      · obtain ⟨ρ₁, tr₁, tr₂, htr, hhead, htail⟩ := seq_reaches_terminalE (EvalCommandE πo) hseq
        obtain ⟨rfl, hcfg⟩ := stmts_nil_runE (EvalCommandE πo) htail
        rcases hcfg with hcfg | hcfg
        · cases hcfg
        · cases hcfg
          rw [htr, List.append_nil]
          exact hhead
    obtain ⟨ρi, hi | ⟨lbl, hi⟩, rfl⟩ := stmt_block_reaches_doneE (.inl h1)
    · exact ⟨ρi, tr', hi, hRout _ _ _ hout, hrel⟩
    · exact absurd hi (stmts_exitsCoveredByBlocks_noEscapeE _ ss (hcov st ss hT hpre) ρ' lbl ρi)
  · obtain ⟨ρ2, tr', hr', -, -⟩ := he lbl ρ1 tr hr
    exact absurd hr' (stmts_exitsCoveredByBlocks_noEscapeE _ _ hcov' ρ' lbl ρ2)

end Core.Specification

end -- public section
