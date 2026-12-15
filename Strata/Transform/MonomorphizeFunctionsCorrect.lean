/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.MonomorphizeFunctionsProps
public import Strata.Transform.CoreSpecification
import all Strata.Transform.MonomorphizeFunctionsProps
import Strata.Util.HMapsProps
public import Strata.Languages.Core.Typing.Spec.ConfigTyping
import Strata.Languages.Core.Typing.Preservation.ProgressForever
public import Strata.Transform.MonomorphizeFunctionsCoreProps

/-! # `MonomorphizeFunctions`: lemma entries, well-typedness and contract triples

`MonomorphizeFunctions` renames every reference to a polymorphic function `f` at a ground
instantiation `τs` to `$__mono#f#τs`, adds a copy of `f` at `τs` under that name, drops the
polymorphic functions the program declares and keeps those of the factory. A model of the old
runtime factory gives a model of the new one that reads every renamed operator `$__mono#f#…`
as `f` (`demangleName`): the copy of `f` at `τs` is `f`'s definition at that instance, so it
is consistent with `f`'s interpretation at the instance's sort.

## Key results

- `Core.MonomorphizeFunctions.monomorphizeFunctions_reflectsLemmas` — the phase carries
  every lemma entry to one with the same name and metadata and the same value, under
  `MonoPre`
- `Core.MonomorphizeFunctions.monomorphizeFunctions_overapproximates` — the same, as the
  shared contract over every entry (`PhaseOverapproximatesFrom`)
- `Core.MonomorphizeFunctions.monomorphizeFunctions_noProcedures` — its output declares no
  procedure when its input declares none
- `Core.MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesWellTyped` — the
  phase keeps programs well typed (`PhasePreservesWellTypedWhen`), and
  `monomorphizeFunctionsPipelinePhase_progresses` — what it returns makes progress
- `Core.MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesContractTriple` — the
  contract triple of a procedure, structured or a control-flow graph, in the output gives the
  one in the input (`PhasePreservesContractTripleWhen`), at gate parameters that also declare
  the copies (`declareCopies`)

The supporting definitions and lemmas, the typing proof included, are in
`MonomorphizeFunctionsProps`; those of the contract triples are in
`MonomorphizeFunctionsCoreProps`.

The lemma entries are stated with the shared predicate `PhaseReflectsLemmas`
(`Strata/Languages/Core/Analysis/DeductiveVerification.lean`), the spec for transformations of
lemma programs; procedure bodies are outside it, and are covered by the contract triples.
-/

namespace Core.MonomorphizeFunctions

open Lambda Core.NameMangling Strata.PtrCache

/-! ## The phase reflects lemma entries -/

section Main

open Core.Specification.Analysis

/-- **`monomorphizeFunctions` reflects the declarations entry** from every state and program
    `MonoPre` admits: the model of the output's runtime factory reads each copy as the
    original at its instance, every lemma keeps its position among the lemmas, and every
    axiom, `distinct` declaration and lemma has the value it had. -/
public theorem monomorphizeFunctions_reflectsLemmas :
    PhaseReflectsLemmas MonoPre Strata.Core.passMonomorphizeFunctions := by
  intro s p s' p' hpre hrun ρ hentry
  have hnp : ∀ d ∈ p.decls, d.kind ≠ .proc := hpre.noProcs
  obtain ⟨q, hq, hdq⟩ := passMono_runs hrun
  obtain ⟨st, hinv, hdecls, hfac⟩ := run_ok hq
  replace hdecls := hdq.trans hdecls
  obtain ⟨hfac0, hstore⟩ := hentry
  have hg : RenOK (copyPrefixOf s p) (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory) :=
    monoRen_ok _ _
  generalize monoRen (collectPolymorphicFuncDecls p s.factory) s.factory = g at hg hinv hdecls hfac
  generalize collectPolymorphicFuncDecls p s.factory = P at hfac
  have hops : ∀ d ∈ p.decls, ∀ e ∈ d.ownExprs, OpsUnmangled (copyPrefixOf s p) e :=
    fun d hd e he => opsUnmangled_of_mem hpre hd he
  have htakeN : p.decls.take p.decls.length = p.decls := List.take_length
  have hzlen : (p.decls.map (topDecl g)).zipIdx.take p.decls.length =
      (p.decls.map (topDecl g)).zipIdx := List.take_of_length_le (by simp)
  have hdist : ((contributed s.factory p.decls).map (·.name.name)).Nodup := hpre.distinct
  obtain ⟨store, ⟨F, M, tv⟩⟩ := ρ
  dsimp only at hfac0 hstore ⊢
  subst hfac0
  have hsrc : ∀ f', f' ∈ (runtimeFactoryOf s'.factory p'.decls).toArray →
      ∃ lf ∈ contributed s.factory p.decls, FnInstance (copyPrefixOf s p) lf f' ∧
        ((f'.isConstr = true → f' = lf) ∧ (lf.isConstr = true → f' = lf)) := by
    intro f' h
    have hc := mem_contributed_of_runtimeFactoryOf h
    rw [hfac, hdecls, ← hzlen] at hc
    have := newFn_source (hpre.toSrc g) hg hinv p.decls.length hc
    rwa [htakeN] at this
  have hrel : ∀ n (hn : n ∈ runtimeFactoryOf s'.factory p'.decls),
      ∃ o, ∃ ho : o ∈ runtimeFactoryOf s.factory p.decls,
        FnInstance (copyPrefixOf s p) ((runtimeFactoryOf s.factory p.decls)[o]'ho) (_[n]'hn) := by
    intro n hn
    obtain ⟨lf, hlf, hinst, -, -⟩ := hsrc _ (Lambda.FactoryG.getElem_mem_toArray _ n hn)
    have hget := getElem?_runtimeFactoryOf_of_contributed hdist hlf
    exact ⟨lf.name.name, Lambda.FactoryG.getElem?_some_implies_mem hget, by
      rw [Lambda.FactoryG.getElem?_some_getElem hget]; exact hinst⟩
  have hnat : ConcreteEvalsCommuteDemangle (copyPrefixOf s p) (runtimeFactoryOf s.factory p.decls) := by
    intro o ho c hc md opTy args res _ h
    exact hpre.evals _
      (mem_contributed_of_runtimeFactoryOf (Lambda.FactoryG.getElem_mem_toArray _ o ho)) c hc md
      opTy args res h
  have hconstr : ∀ f' ∈ (runtimeFactoryOf s'.factory p'.decls).toArray, f'.isConstr = true →
      f' ∈ (runtimeFactoryOf s.factory p.decls).toArray ∧
        demangleName (copyPrefixOf s p) f'.name.name = f'.name.name := by
    intro f' hf' hc
    obtain ⟨lf, hlf, -, heq, -⟩ := hsrc f' hf'
    rw [heq hc]
    exact ⟨Lambda.FactoryG.getElem?_is_some_implies_mem
        (getElem?_runtimeFactoryOf_of_contributed hdist hlf),
      demangleName_of_not_prefix (hpre.unmangled lf hlf).1⟩
  have hcover := runtime_constr_cover (D' := p'.decls) (k := p.decls.length) (hpre.toSrc g)
    (by rw [hdecls, hzlen]) (by rwa [htakeN]) (by rwa [htakeN])
  rw [htakeN] at hcover
  let M₀ : ModeledFactory CoreLParams := ⟨runtimeFactoryOf s.factory p.decls, M, tv⟩
  have hev : ∀ e, OpsUnmangled (copyPrefixOf s p) e → ∀ σ,
      (e.renameOpNodes g).denoteEval (instModel M₀ hrel hnat hconstr hcover) σ =
        e.denoteEval M₀ σ :=
    fun e he σ => eval_instModel hg M₀ σ (he.opsKept g)
  refine ⟨⟨store, instModel M₀ hrel hnat hconstr hcover⟩, ⟨rfl, hstore⟩, ?_⟩
  intro i l md hl hval hfacts
  have hlops : OpsUnmangled (copyPrefixOf s p) l.e :=
    hops _ (List.mem_of_getElem? hl) l.e (by simp [Decl.ownExprs])
  have hLi : ((p.decls.map (topDecl g)).zipIdx)[i]? =
      some (.lemma { l with e := l.e.renameOpNodes g } md, i) := by
    simp [List.getElem?_zipIdx, hl, topDecl]
  obtain ⟨hidx, htake⟩ := List.flatMap_index _
    (updDecl g (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
      (copiesBySlotOf p (specsByFnOf st.specializedFnsInProg))) hLi
    (b := .lemma { l with e := l.e.renameOpNodes g } md) (by simp [updDecl, ownDecl])
  rw [← hdecls] at hidx htake
  refine ⟨_, { l with e := l.e.renameOpNodes g }, hidx, rfl, ?_, ?_, ?_⟩
  · show ((l.e.renameOpNodes g).denoteEval _ store).isSome
    rw [hev _ hlops]; exact hval
  · rw [htake]
    intro d hd c hc
    obtain ⟨⟨dT, j⟩, hx, hdx⟩ := List.mem_flatMap.mp hd
    obtain ⟨hj, hdT⟩ := List.mem_take_zipIdx hx
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hdT
    obtain ⟨d0, hd0, rfl⟩ := hdT
    have hd0m : d0 ∈ p.decls := List.mem_of_getElem? hd0
    have hf0 := hfacts d0 (List.mem_take_of_getElem? hj hd0)
    simp only [updDecl, List.mem_append] at hdx
    rcases hdx with hdx | hdx
    rotate_left
    · -- A copy is a function, which assumes nothing.
      simp only [placedCopies, List.mem_map] at hdx
      obtain ⟨x, -, rfl⟩ := hdx
      cases x <;> simp [placedDecl, declAssumes] at hc
    cases d0 with
    | ax a md' =>
      simp only [topDecl, ownDecl, List.mem_singleton] at hdx
      subst hdx
      simp only [declAssumes, List.mem_singleton] at hc
      subst hc
      have h0 := hf0 (declArg ⟨store, M₀⟩ a.name a.e md')
        (by simp only [declAssumes, List.mem_singleton]; rfl)
      simp only [declArg] at h0 ⊢
      change (a.e.renameOpNodes g).denoteEval _ store = _
      rw [hev _ (hops _ hd0m a.e (by simp [Decl.ownExprs]))]
      exact h0
    | distinct n es md' =>
      simp only [topDecl, ownDecl, List.mem_singleton] at hdx
      subst hdx
      simp only [declAssumes, List.orderedPairs_map, List.map_map, List.mem_map] at hc
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hc
      obtain ⟨ha, hb⟩ := List.mem_orderedPairs hab
      have h0 := hf0 (declArg ⟨store, M₀⟩ (toString n) (distinctPairExpr a b) md')
        (by simp only [declAssumes, List.mem_map]; exact ⟨(a, b), hab, rfl⟩)
      simp only [declArg, Function.comp_apply] at h0 ⊢
      change ((distinctPairExpr a b).renameOpNodes g).denoteEval _ store = _
      rw [hev _ (opsUnmangled_distinctPairExpr
        (hops _ hd0m a (by simpa [Decl.ownExprs] using ha))
        (hops _ hd0m b (by simpa [Decl.ownExprs] using hb)))]
      exact h0
    | func f md' =>
      simp only [topDecl, ownDecl] at hdx
      split at hdx
      · simp only [List.mem_singleton] at hdx; subst hdx; simp [declAssumes] at hc
      · simp at hdx
    | recFuncBlock fs md' =>
      simp only [topDecl, ownDecl] at hdx
      split at hdx
      · simp at hdx
      · simp only [List.mem_singleton] at hdx; subst hdx; simp [declAssumes] at hc
    | _ =>
      simp only [topDecl, ownDecl, List.mem_singleton] at hdx
      subst hdx; simp [declAssumes] at hc
  · intro h
    simp only [lemmaEvent, declArg] at h ⊢
    change (l.e.renameOpNodes g).denoteEval _ store = _ at h
    rw [hev _ hlops] at h
    exact h

/-- **`monomorphizeFunctions` overapproximates every entry** (`PhaseOverapproximatesFrom`,
    the shared contract over every entry) on the programs `MonoPre` admits, which have no
    procedures. -/
public theorem monomorphizeFunctions_overapproximates :
    PhaseOverapproximatesFrom (fun s p => MonoPre s p ∧ NoProcedures p)
      Strata.Core.passMonomorphizeFunctions :=
  monomorphizeFunctions_reflectsLemmas.overapproximates

/-- **`monomorphizeFunctions` keeps programs free of procedures.** -/
public theorem monomorphizeFunctions_noProcedures {s s' : Transform.CoreTransformState}
    {p p' : Program} (hnp : NoProcedures p)
    (hrun : Strata.Core.passMonomorphizeFunctions.Runs s p s' p') : NoProcedures p' := by
  obtain ⟨q, hq, hdq⟩ := passMono_runs hrun
  obtain ⟨st, -, hdecls, -⟩ := run_ok hq
  replace hdecls := hdq.trans hdecls
  intro d hd
  rw [hdecls] at hd
  obtain ⟨⟨dT, j⟩, hx, hdx⟩ := List.mem_flatMap.mp hd
  have hxm := List.mem_zipIdx_iff_getElem?.mp hx
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hxm
  obtain ⟨d0, hd0, rfl⟩ := hxm
  have hk := hnp d0 (List.mem_of_getElem? hd0)
  simp only [updDecl, List.mem_append] at hdx
  rcases hdx with hdx | hdx
  rotate_left
  · simp only [placedCopies, List.mem_map] at hdx
    obtain ⟨x, -, rfl⟩ := hdx
    cases x <;> simp [placedDecl, Decl.kind]
  cases d0 with
  | proc => exact absurd rfl hk
  | func f md =>
    simp only [topDecl, ownDecl] at hdx
    split at hdx
    · simp only [List.mem_singleton] at hdx; subst hdx; simp [Decl.kind]
    · simp at hdx
  | recFuncBlock fs md =>
    simp only [topDecl, ownDecl] at hdx
    split at hdx
    · simp at hdx
    · simp only [List.mem_singleton] at hdx; subst hdx; simp [Decl.kind]
  | _ =>
    simp only [topDecl, ownDecl, List.mem_singleton] at hdx
    subst hdx; simp [Decl.kind]

end Main

/-! ## The phase keeps programs well typed -/

section WellTyped

open Lambda

/-- **The pipeline phase keeps programs well typed**
    (`Core.Specification.PhasePreservesWellTypedWhen`), in the context with its functions replaced
    by the new factory, on programs that make no call and declare no polymorphic procedure or
    lemma; procedure bodies may be structured or control-flow graphs. -/
public theorem monomorphizeFunctionsPipelinePhase_preservesWellTyped :
    Core.Specification.PhasePreservesWellTypedWhen
      (fun _ p => ProgramFact.noCalls.holds p ∧
        ProgramFact.noPolymorphicProcedures.holds p ∧ ProgramFact.noPolymorphicLemmas.holds p)
      monomorphizeFunctionsPipelinePhase := by
  rintro C p s p' s' hwf hF hSC hKT ⟨hnc, hpp, hpl⟩ hwt ⟨_, h⟩
  obtain ⟨hwt', hgen, hcf, hcl', hev', hfwf', hsc', hnc', hb', ha', hd'⟩ :=
    pipelinePhase_wellTyped hF.holdsCore hF.exprsClosed hF.concreteEvalRenamesOps
      hF.toFactoryWF hF.typeParamsScoped hF.notConstr hF.bodiesTyped hF.axiomsTyped
      hF.noDataLits hSC hKT hnc hpp hpl Strata.Util.HMaps.find?_nil hwt h
  exact ⟨hwt', hgen ▸ hwf, ⟨hfwf', hcf, hcl', hev', hsc', hnc', hb', ha', hd'⟩⟩

/-- **The pipeline phase returns a program that makes progress** (`Core.Program.Progresses`),
    under the conditions of `monomorphizeFunctionsPipelinePhase_preservesWellTyped`: its output
    is well typed with no variable in scope (`TypeSpec.ProgramWellTyped.progress`). -/
public theorem monomorphizeFunctionsPipelinePhase_progresses {C : LContext CoreLParams}
    {p p' : Program} {s s' : Transform.CoreTransformState}
    (hwf : s.genState.WF)
    (hF : Core.Specification.StateFactoryWF s.factory)
    (hSC : C.functions = s.factory)
    (hK : KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hnc : ProgramFact.noCalls.holds p)
    (hpp : ProgramFact.noPolymorphicProcedures.holds p)
    (hpl : ProgramFact.noPolymorphicLemmas.holds p)
    (hwt : TypeSpec.ProgramWellTyped C [] p)
    (hrun : monomorphizeFunctionsPipelinePhase.Runs s p s' p') : p'.Progresses [] :=
  TypeSpec.ProgramWellTyped.progress (monomorphizeFunctionsPipelinePhase_preservesWellTyped C p
    s p' s' hwf hF hSC hK ⟨hnc, hpp, hpl⟩ hwt hrun).1 Strata.Util.HMaps.find?_nil

end WellTyped

/-! ## The phase carries contract triples back -/

section ContractTriple

/-- **The pipeline phase carries contract triples back** (`PhasePreservesContractTripleWhen`):
    on a well-typed program without calls or polymorphic procedures or lemmas, the contract of
    a procedure `f` in the output, at the parameters declaring the copies as well
    (`declareCopies`), gives that of `f` in the input, whether its body is structured or a
    control-flow graph. -/
public theorem monomorphizeFunctionsPipelinePhase_preservesContractTriple
    (params : Core.Logic.InitEnvWFParams) :
    Core.Specification.PhasePreservesContractTripleWhen
      (fun _ p _ => ProgramFact.noCalls.holds p ∧ ProgramFact.noPolymorphicProcedures.holds p ∧
        ProgramFact.noPolymorphicLemmas.holds p)
      params (declareCopies params) monomorphizeFunctionsPipelinePhase := by
  rintro C p s p' s' f hwf hF hSC hKT ⟨hnc, hpp, hpl⟩ hwt hrun ht
  have hcore' := (monomorphizeFunctionsPipelinePhase_preservesWellTyped C p s p' s' hwf hF hSC
    hKT ⟨hnc, hpp, hpl⟩ hwt hrun).2.2.holdsCore
  obtain ⟨_, h⟩ := hrun
  exact pipelinePhase_contractTriple hF hcore' hSC hKT hnc hpp hpl hwt h ht

end ContractTriple

end Core.MonomorphizeFunctions
