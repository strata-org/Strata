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
  the same
  for a sequence of phases (`Analysis.PhasesRun`) sharing a condition each of them keeps.
- `PhasePreservesContractTripleWhen.comp` — phases that carry contract triples back compose.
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
  preconditionsHold := by rw [h_spec]; exact h.preconditionsHold
  structuredBodyWF := h_structured
  cfgBodyWF := h_cfg

/-! ### Composing phases that keep programs well typed -/

/-- **Phases that keep programs well typed compose.**  When `phase₁` keeps programs well typed
    under `Pre₁` and `phase₂` under `Pre₂`, a run of `phase₁` from `p` followed by a run of
    `phase₂` from the program and state it returns keeps `p` well typed in the same context and
    scopes, when `Pre₁` holds of `p` and `Pre₂` of the intermediate program. `phase₂` starts from
    the generator and the factory `phase₁` left, and the run ends in a state whose generator is
    well formed and whose factory holds `Core.Factory` and is held by the context. -/
theorem PhasePreservesWellTypedWhen.comp
    {Pre₁ Pre₂ : Lambda.LContext CoreLParams → TypeSpec.TypeScopes → Program → Prop}
    {phase₁ phase₂ : PipelinePhase}
    (h₁ : PhasePreservesWellTypedWhen Pre₁ phase₁) (h₂ : PhasePreservesWellTypedWhen Pre₂ phase₂)
    {C : Lambda.LContext CoreLParams} {ts : TypeSpec.TypeScopes} {p p₁ p' : Program}
    {s s₁ s' : Transform.CoreTransformState} (hwf : s.genState.WF)
    (hcore : ∀ (nm : String) (f : Lambda.LFunc CoreLParams), Core.Factory[nm]? = some f →
      s.factory[nm]? = some f)
    (hfac : ∀ (nm : String) (f : Lambda.LFunc CoreLParams), s.factory[nm]? = some f →
      C.functions[nm]? = some f)
    (hknown : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hpre₁ : Pre₁ C ts p) (hwt : TypeSpec.ProgramWellTyped C ts p)
    (hrun₁ : phase₁.Runs s p s₁ p₁) (hpre₂ : Pre₂ C ts p₁) (hrun₂ : phase₂.Runs s₁ p₁ s' p') :
    TypeSpec.ProgramWellTyped C ts p' ∧ s'.genState.WF ∧
      (∀ (nm : String) (f : Lambda.LFunc CoreLParams), Core.Factory[nm]? = some f →
        s'.factory[nm]? = some f) ∧
      (∀ (nm : String) (f : Lambda.LFunc CoreLParams), s'.factory[nm]? = some f →
        C.functions[nm]? = some f) :=
  have ⟨hwt₁, hwf₁, hcore₁, hfac₁⟩ := h₁ C ts p s p₁ s₁ hwf hcore hfac hknown hpre₁ hwt hrun₁
  h₂ C ts p₁ s₁ p' s' hwf₁ hcore₁ hfac₁ hknown hpre₂ hwt₁ hrun₂

/-- **A sequence of phases that keep programs well typed keeps programs well typed.**  When every
    phase of `phases` keeps programs well typed under `Inv` and keeps `Inv`, a run of the sequence
    (`Analysis.PhasesRun`), from a state with a well-formed generator and a factory holding
    `Core.Factory`, on a program well typed in a context holding that factory and
    `Core.KnownTypes`, with `Inv`, returns a program well typed in the same context and scopes;
    each phase starts from the generator and the factory the one before it left. -/
theorem Analysis.PhasesRun.preservesWellTyped
    {Inv : Lambda.LContext CoreLParams → TypeSpec.TypeScopes → Program → Prop}
    {phases : List PipelinePhase}
    (hkeep : ∀ phase ∈ phases, ∀ C ts s p s' p', Inv C ts p → phase.Runs s p s' p' →
      Inv C ts p')
    (hpres : ∀ phase ∈ phases, PhasePreservesWellTypedWhen Inv phase)
    {C : Lambda.LContext CoreLParams} {ts : TypeSpec.TypeScopes} {p p' : Program}
    {s s' : Transform.CoreTransformState} (hwf : s.genState.WF)
    (hcore : ∀ (nm : String) (f : Lambda.LFunc CoreLParams), Core.Factory[nm]? = some f →
      s.factory[nm]? = some f)
    (hfac : ∀ (nm : String) (f : Lambda.LFunc CoreLParams), s.factory[nm]? = some f →
      C.functions[nm]? = some f)
    (hknown : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hinv : Inv C ts p) (hwt : TypeSpec.ProgramWellTyped C ts p)
    (hrun : Analysis.PhasesRun phases s p s' p') :
    TypeSpec.ProgramWellTyped C ts p' ∧ s'.genState.WF ∧
      (∀ (nm : String) (f : Lambda.LFunc CoreLParams), Core.Factory[nm]? = some f →
        s'.factory[nm]? = some f) ∧
      (∀ (nm : String) (f : Lambda.LFunc CoreLParams), s'.factory[nm]? = some f →
        C.functions[nm]? = some f) := by
  induction hrun with
  | nil => exact ⟨hwt, hwf, hcore, hfac⟩
  | @cons phase rest s p s₁ p₁ s' p' hone _ ih =>
    have hmem : phase ∈ phase :: rest := List.mem_cons_self
    have ⟨hwt₁, hwf₁, hcore₁, hfac₁⟩ :=
      hpres phase hmem C ts p s p₁ s₁ hwf hcore hfac hknown hinv hwt hone
    exact ih (fun q hq => hkeep q (List.mem_cons_of_mem _ hq))
      (fun q hq => hpres q (List.mem_cons_of_mem _ hq)) hwf₁ hcore₁ hfac₁
      (hkeep phase hmem C ts s p s₁ p₁ hinv hone) hwt₁

/-! ### Composing phases that carry contract triples back -/

/-- **Phases that carry contract triples back compose.**  When `phase₁` carries contract
    triples back from `params₁` to `params` under `Pre₁` and keeps programs well typed under
    `Q₁`, and `phase₂` carries them back from `params₂` to `params₁` under `Pre₂`, a run of
    `phase₁` from `p` followed by a run of `phase₂` from the program and state it returns carries
    the contract of `f` at `params₂` in the final program back to the contract of `f` at `params`
    in `p`, when `Pre₁` and `Q₁` hold of `p` and `Pre₂` of the intermediate program. -/
theorem PhasePreservesContractTripleWhen.comp
    {Pre₁ Pre₂ : Lambda.LContext CoreLParams → TypeSpec.TypeScopes → Program → String → Prop}
    {Q₁ : Lambda.LContext CoreLParams → TypeSpec.TypeScopes → Program → Prop}
    {params params₁ params₂ : InitEnvWFParams} {phase₁ phase₂ : PipelinePhase}
    (h₁ : PhasePreservesContractTripleWhen Pre₁ params params₁ phase₁)
    (hwt₁ : PhasePreservesWellTypedWhen Q₁ phase₁)
    (h₂ : PhasePreservesContractTripleWhen Pre₂ params₁ params₂ phase₂)
    {C : Lambda.LContext CoreLParams} {ts : TypeSpec.TypeScopes} {p p₁ p' : Program}
    {s s₁ s' : Transform.CoreTransformState} {f : String} (hwf : s.genState.WF)
    (hcore : ∀ (nm : String) (fn : Lambda.LFunc CoreLParams), Core.Factory[nm]? = some fn →
      s.factory[nm]? = some fn)
    (hfac : ∀ (nm : String) (fn : Lambda.LFunc CoreLParams), s.factory[nm]? = some fn →
      C.functions[nm]? = some fn)
    (hknown : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hwt : TypeSpec.ProgramWellTyped C ts p) (hts : ∀ x, ts.find? x = none)
    (hpre₁ : Pre₁ C ts p f) (hq₁ : Q₁ C ts p) (hrun₁ : phase₁.Runs s p s₁ p₁)
    (hpre₂ : Pre₂ C ts p₁ f) (hrun₂ : phase₂.Runs s₁ p₁ s' p')
    (h : Core.Logic.Hoare.Procedure.contractTriple p' params₂ f) :
    Core.Logic.Hoare.Procedure.contractTriple p params f :=
  have ⟨hwt', hwf₁, hcore₁, hfac₁⟩ := hwt₁ C ts p s p₁ s₁ hwf hcore hfac hknown hq₁ hwt hrun₁
  h₁ C ts p s p₁ s₁ f hwf hcore hfac hknown hwt hts hpre₁ hrun₁
    (h₂ C ts p₁ s₁ p' s' f hwf₁ hcore₁ hfac₁ hknown hwt' hts hpre₂ hrun₂ h)

end Core.Specification

end -- public section
