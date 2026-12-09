/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.GenOpaqueTypeParamsProps
import all Strata.Transform.GenOpaqueTypeParamsProps
public import Strata.Languages.Core.Logic.ContractToHoareTriple
public import Strata.Transform.Specification
public import Strata.Transform.CoreSpecification
public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Languages.Core.Typing.Spec.ConfigTyping
import Strata.Languages.Core.Typing.Preservation.ProgressForever
public import Strata.Languages.Core.Logic.LangDef
public import Strata.Languages.Core.Logic.Hoare

/-! # Replacing type parameters by opaque types over-approximates (Core)

`genOpaqueTypeParamsPipelinePhase` rewrites the body of each polymorphic procedure with a
substitution `S` that sends each type parameter to a fresh nullary type constructor, its opaque
type, which the output declares (`Core.Statement.Statement.subst S` on each statement); a
procedure without type parameters is kept, with the empty substitution.  For a procedure of the
input with a structured body `ss`, the output has a procedure of the same name whose body is
`ss.map (Statement.subst S)` (`pipelinePhase_procSubstituted`), and sending `ss` to
that body is a trace over-approximation over Core's event language for statement lists
(`EventLang.coreBlock`), in the general form `OverapproximatesTracesUptoWhen`
(`Core.GenOpaqueTypeParams.overapproximatesTraces_coreProgram`):

* the source and target start from the same environment, whose model reads each type
  parameter as its opaque type;
* each event of a source trace has a counterpart in the target trace
  (`Trace.WeakensAssumes evalInterp`): an assertion or cover holds exactly when the source's
  does, an assumption whenever the source's does;
* terminating and exiting runs end in the same environment;
* the target satisfies the gate `BlockInitEnvWF` wherever the source does.

Reading a type parameter as its replacement makes the two bodies denote the same values: the
substitution changes an expression's annotations as changing the model's reading of type
variables would (`Lambda.denote_applyTypeSubst`), so an expression that evaluates keeps its
value. The source's conditions are typed under their own annotations, as type checking leaves
them (`Expression.HasType (Expression.annotationTyping e) e`, over `HasTypeA`), so each of them
evaluates and keeps its value. The argument does not depend on the opaque types being fresh.

The phase also changes the signature of each procedure it substitutes, so a Hoare triple on the
substituted body does not carry back as a triple on the source body.
`Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesContractTriple` carries
back the contract triple instead: the contract of the substituted procedure gives the contract
of every instance of the source's.
`Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesWellTyped` shows that the
phase keeps programs well typed (`Core.Specification.PhasePreservesWellTypedWhen`), and
`genOpaqueTypeParamsPipelinePhase_progresses` that its output then makes progress.

The proof replays a big-step run of the source on the target (`subst_run_rel`,
`subst_reach_rel` in `GenOpaqueTypeParamsProps.lean`). -/

public section

namespace Core
namespace GenOpaqueTypeParams

open Lambda Imperative Imperative.BigStep Imperative.Specification
  Imperative.Specification.Transform Core.Logic

/-! ## The Core pass, `genOpaqueTypeParamsPipelinePhase` -/

/-- **The pipeline phase over-approximates the traces of each procedure body.**  When
    `genOpaqueTypeParamsPipelinePhase` turns `p` into `out` from a well-formed generator state,
    a procedure of `p` with a structured body `ss` has a procedure of the same name in `out`
    whose body is `ss` with a substitution `S` of opaque types that `out` declares for type
    parameters of the procedure applied to every statement, and sending `ss` to that body
    over-approximates its traces: for a call-free `ss` whose conditions are typed under their
    own annotations, and every initial environment `ρ₀` that satisfies
    `BlockInitEnvWF params ss` and whose model reads each type parameter as its opaque type,
    * every finite trace of `ss` from `ρ₀` has a trace of the new body from `ρ₀` related by
      `Trace.WeakensAssumes evalInterp`;
    * every terminating or exiting run of `ss` from `ρ₀` has a run of the new body from `ρ₀`
      ending in the same way, in the same final environment, with such a trace;
    * the new body satisfies `BlockInitEnvWF params` at `ρ₀`.
    A procedure without type parameters is kept, with the empty substitution. -/
theorem overapproximatesTraces_coreProgram (π : String → Option Procedure)
    (params : InitEnvWFParams) {p out : Program} {changed : Bool}
    {s s' : Transform.CoreTransformState} (hwf : s.genState.WF)
    (h : (genOpaqueTypeParamsPipelinePhase.transform p).run s = (.ok (changed, out), s'))
    {proc : Procedure} {md : Imperative.MetaData Expression} {ss : Statements} {opq : Bool}
    (hproc : Decl.proc proc md ∈ p.decls) (hbody : proc.body = .structured ss opq) :
    ∃ (S : Subst) (proc' : Procedure), Decl.proc proc' md ∈ out.decls ∧
      proc'.header.name = proc.header.name ∧
      proc'.body = .structured (ss.map (Core.Statement.Statement.subst S)) opq ∧
      -- `S` sends only type parameters of `proc`, each to an opaque type `out` declares.
      (∀ tyVarId tyMono, S.find? tyVarId = some tyMono → tyVarId ∈ proc.header.typeArgs ∧
        ∃ n, tyMono = .tcons n [] ∧ Decl.opaqueType n ∈ out.decls) ∧
      OverapproximatesTracesUptoWhen (Trace.WeakensAssumes evalInterp)
        (fun (ρ ρ' : Imperative.Env Expression) => ρ = ρ' ∧
          ∀ tyVarId tyMono, S.find? tyVarId = some tyMono →
            LMonoTy.substTyVars ρ.factory.tyVarVal tyMono = ρ.factory.tyVarVal tyVarId)
        (· = ·) (EventLang.coreBlock π) (EventLang.coreBlock π)
        (fun (st : Statements) =>
          if st = ss then some (ss.map (Core.Statement.Statement.subst S)) else none)
        (fun st => Statements.noCalls st = true ∧
          Block.condsTyped (fun e ty => Expression.HasType (Expression.annotationTyping e) e ty)
            st)
        params params := by
  obtain ⟨S, proc', hm, hn, hb, hS⟩ := pipelinePhase_procSubstituted hwf h hproc hbody
  refine ⟨S, proc', hm, hn, hb, hS, fun (st : Statements) st' hT ⟨hnc, hc⟩ ρ₀ _ ⟨rfl, hQ⟩ hwf => ?_⟩
  simp only at hT
  obtain ⟨rfl, rfl⟩ : st = ss ∧ ss.map (Core.Statement.Statement.subst S) = st' := by
    split at hT
    · exact ⟨‹_›, Option.some.inj hT⟩
    · cases hT
  obtain ⟨σ₀, F⟩ := ρ₀
  have hWB := hwf.bool
  have hsw := hwf.storeWellDefined
  obtain ⟨Γ, hσ, hA⟩ := hwf.fvarTypesOk
  refine ⟨fun cfg trace h => ?_, fun ρ' trace h => ?_, fun l ρ' trace h => ?_,
    blockInitEnvWF_subst hwf⟩
  all_goals have h' := star_evalE h hnc
  · rcases Classical.em (trace = []) with rfl | htr
    · exact ⟨_, [], .refl _, .nil⟩
    obtain ⟨evs', hb, hm⟩ := subst_reach_rel hQ hsw hσ hA hc (star_breach h' htr)
    obtain ⟨cfg', hc⟩ := breach_star hWB hb
    exact ⟨cfg', evs', star_core π hc, Trace.WeakensAssumes.of_rel₂ hm⟩
  all_goals
    have hE := starE_preserves_factory h'
    obtain ⟨evs', hb, hm⟩ := subst_run_rel hQ hsw hσ hA hc
      (by first | exact star_brun.1 h' | exact star_brun.2 h')
    refine ⟨_, evs', star_core π (brun_star hWB hb), ?_, Trace.WeakensAssumes.of_rel₂ hm⟩
    cases ρ'
    exact hE ▸ rfl

/-- **The pipeline phase carries contract triples back**
    (`Core.Specification.PhasePreservesContractTripleWhen`).  When
    `genOpaqueTypeParamsPipelinePhase` turns a well-typed `p` into `out`, the contract triple of
    the procedure named `f` in `out` gives the one in `p`: its body, with each type parameter
    replaced by an opaque type, meeting its contract gives every instance of the procedure of `p`
    meeting it.  This holds for a procedure with a structured body whose formals, expressions
    and declarations, and the axioms and `distinct` declarations before it, mention no type name
    with the opaque prefix (`IsOpq`), in a program that makes no call (`ProgramFact.noCalls`),
    over a factory with no such name either (`FactoryHasNoOpaquePrefix`). The other conditions
    under which a model read through a substitution of opaque types is a model follow from the
    program being well typed.

    The premises restrict the proof, not the pass: a program whose type names already start with
    `opaqueTypePrefix` is transformed (the pass names its opaque types apart from them), but this
    theorem does not cover it.

    TODO: replace the prefix premises by the freshness of the names the pass mints (the domain
    of the substitution is disjoint from the type names of the factory, the axioms and the
    procedure), which `genAvoiding` gives.

    TODO: this theorem does not yet compose with the wp pipeline. Its obligation reads contracts
    over `runtimeFactoryOf s.factory` in standard models (`StdModel`), while this theorem reads
    `p.factoryBeforeProcedure f` and requires the contract of the output in every model. The
    variant that composes has `StdModel` on both sides (`Interp.substOpaque` keeps `StdModel`),
    factory premises over `s.factory`, and freshness in place of `FactoryHasNoOpaquePrefix`. -/
theorem genOpaqueTypeParamsPipelinePhase_preservesContractTriple (params : InitEnvWFParams) :
    Core.Specification.PhasePreservesContractTripleWhen
      (fun _ _ p f => ∃ (proc : Procedure) (ss : Statements) (opq : Bool),
          p.findProcByString? f = some proc ∧ proc.body = .structured ss opq ∧
          -- The factory before the procedure.
          FactoryHasNoOpaquePrefix (p.factoryBeforeProcedure f) ∧
          -- No type name of the formals, the expressions and the declarations, or of the axioms
          -- and `distinct` declarations before the procedure, has the opaque prefix.
          (∀ q ∈ proc.header.inputs.toList ++ proc.header.outputs.toList,
            q.2.allTyNames (!IsOpq ·) = true) ∧
          (∀ b ∈ procCollect (fun e => [e.allTyNames (!IsOpq ·)])
            (fun t => [t.allTyNames (!IsOpq ·)]) proc, b = true) ∧
          (∀ a md, Decl.ax a md ∈ p.declsBeforeProcedure f →
            a.e.allTyNames (!IsOpq ·) = true) ∧
          (∀ l es md, Decl.distinct l es md ∈ p.declsBeforeProcedure f → ∀ e ∈ es,
            e.allTyNames (!IsOpq ·) = true) ∧
          ProgramFact.noCalls.holds p)
      params params genOpaqueTypeParamsPipelinePhase := by
  rintro C ts p s out s' f hwf - - hK hW hts ⟨proc, ss, opq, hf, hbody, hF, hnames, hcol,
    haxn, hdistn, hncp⟩ ⟨_, h⟩
  -- The procedure is a declaration of the program, so its body makes no call.
  have hnc := ProgramFact.noCalls_of_findProcByString? hncp hf hbody
  exact contractTriple_of_declsOf (pipelinePhase_declsOf hwf h) hf hbody hF hW hts hK hnames
    hcol hnc haxn hdistn

/-- **The pipeline phase keeps programs well typed**
    (`Core.Specification.PhasePreservesWellTypedWhen`), in the same context, variable scopes and
    factory, when the variable scopes declare nothing, no procedure makes a call (the
    `ProgramFact.noCalls` the phase requires), and no type name has the opaque prefix (`IsOpq`):
    neither a type the program or a structured procedure body declares nor a known type of the
    context. Each opaque type the phase declares is typed as a new nullary type, and each
    substituted procedure or lemma is typed in the context that registers its opaque types.

    The pass names its opaque types apart from the names of the program (unless the prefix is
    claimed free) and of the factory, but not from the known types of the context, so the last
    premise is needed. The premises on the program's type names could be derived from the run
    instead (TODO). -/
theorem genOpaqueTypeParamsPipelinePhase_preservesWellTyped :
    Core.Specification.PhasePreservesWellTypedWhen
      (fun C ts p => (∀ x, ts.find? x = none) ∧
        ProgramFact.noCalls.holds p ∧
        (∀ n ∈ TypeSpec.programNamesOfKind p .type, IsOpq n.name = false) ∧
        (∀ proc md ss o, Decl.proc proc md ∈ p.decls → proc.body = .structured ss o →
          ∀ tc ∈ Block.localTypeDecls ss, IsOpq tc.name = false) ∧
        LContext.KnownTypesAll (fun n => IsOpq n = false) C)
      genOpaqueTypeParamsPipelinePhase := by
  rintro C ts p s p' s' hwf hcoreS hSC - ⟨hts, hnc, htn, hlt, hC⟩ hwt ⟨_, h⟩
  obtain ⟨hwt', hwf', hfac⟩ := pipelinePhase_wellTyped hwf hts hnc htn hlt hC hwt h
  exact ⟨hwt', hwf', hfac ▸ hcoreS, hfac ▸ hSC⟩

/-- **The pipeline phase returns a program that makes progress** (`Core.Program.Progresses`),
    under the conditions of `genOpaqueTypeParamsPipelinePhase_preservesWellTyped`: its output is
    well typed in variable scopes that declare nothing (`TypeSpec.ProgramWellTyped.progress`). -/
theorem genOpaqueTypeParamsPipelinePhase_progresses {C : Lambda.LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p p' : Program} {s s' : Transform.CoreTransformState}
    (hwf : s.genState.WF)
    (hcoreS : ∀ (nm : String) (f : Lambda.LFunc CoreLParams), Core.Factory[nm]? = some f →
      s.factory[nm]? = some f)
    (hSC : ∀ (nm : String) (f : Lambda.LFunc CoreLParams), s.factory[nm]? = some f →
      C.functions[nm]? = some f)
    (hK : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hts : ∀ x, ts.find? x = none) (hnc : ProgramFact.noCalls.holds p)
    (htn : ∀ n ∈ TypeSpec.programNamesOfKind p .type, IsOpq n.name = false)
    (hlt : ∀ proc md ss o, Decl.proc proc md ∈ p.decls → proc.body = .structured ss o →
      ∀ tc ∈ Block.localTypeDecls ss, IsOpq tc.name = false)
    (hC : LContext.KnownTypesAll (fun n => IsOpq n = false) C)
    (hwt : TypeSpec.ProgramWellTyped C ts p)
    (hrun : genOpaqueTypeParamsPipelinePhase.Runs s p s' p') : p'.Progresses ts :=
  TypeSpec.ProgramWellTyped.progress (genOpaqueTypeParamsPipelinePhase_preservesWellTyped C ts p
    s p' s' hwf hcoreS hSC hK ⟨hts, hnc, htn, hlt, hC⟩ hwt hrun).1 hts

end GenOpaqueTypeParams
end Core

end -- public section
