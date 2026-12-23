/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FilterProceduresChecked
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FilterProcedures
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeChecked
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeTyping
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.GroundAnnotsFacts
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalize
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeChecked
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizePolyReady
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeEval
import Strata.Languages.Core.Analysis.WPPipelineSoundness.BlockExprsAll
import Strata.Languages.Core.Analysis.WPPipelineSoundness.InternalNamesSubset
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeNames
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeDenote
import all Strata.Languages.Core.NameSets
import all Strata.Transform.SeqTotalize
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.DL.Util.Func
import Strata.Languages.Core.ProgramFactProps
import Strata.Languages.Core.FactoryProps
import Strata.DL.Imperative.StmtProps
import Strata.Util.ListMapProps

/-! # The obligations of the procedure filters and of `seqTotalize`

Without caller functions (`moreFns = Lambda.FactoryG.default`), the invariant `Inv` bounds the
state's factory by Core's built-ins (`StartFactoryBounded`): before `seqTotalize` every function
of it is a built-in, which totalization keeps as it is. So the definitions of the totalized
state's functions ignore operators outside a factory extending it
(`seqTotalizeDefsIgnoreFresh_default`).

Totalization renames the checked sequence operations to their total twins, Core built-ins
(`opNodes_tot`), and keeps every other operator node, every annotation and every function name,
so it keeps `ProgOpsOver N` for names `N` of no Core built-in (`seqTotalize_progOpsOver`). The
programs of `Inv moreFns .callFree` name their functions apart from Core's built-ins, so
totalization keeps the operators naming them annotated (`seqTotalizeOpsOverKeptOn_holds`).
The twins are not internal names, so totalization adds no internal name and keeps the record of
the claimed prefixes covering them (`seqTotalize_coverage`).
Every model of a factory with Core's checked sequence operations identifies each of them with
its total twin at every instance (`seqAgree_of_interp`), so a model of the declarations before
totalization is one of the totalized declarations with the same interpretations, and back;
totalization therefore keeps the expansion of standard models (`seqTotalize_modelsExpand`).

## Key theorems

- `filterProceduresFirst_holds`: the first `--procedures` filter meets
  `FilterProceduresFirstSound`.
- `filterProceduresSecond_holds` (in `FilterProcedures.lean`): the second filter meets
  `FilterProceduresSecondSound`.
- `seqTotalizeDefsIgnoreFresh_default`: without caller functions, the totalized state's
  functions meet `TotDefsIgnoreFresh`.
- `seqTotalize_progOpsOver`, `seqTotalizeOpsOverKeptOn_holds`: totalization keeps the
  operators naming program functions annotated.
- `seqTotalize_coverage`: totalization keeps the record of the claimed prefixes covering the
  internal names.
- `seqTotalize_modelsExpand`: totalization keeps the expansion of standard models.
- `seqTotalize_obligation`: `seqTotalize` meets `SeqTotalizeSound`.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda Core.SeqTotalize

/-- **The first `--procedures` filter meets its obligation** (`FilterProceduresFirstSound`):
    from a program and state in the typed segment of the invariant, the specifications of the
    filtered program's entries carry back to the input entries the route names them by, the
    filtered program and state are again in the typed segment, every procedure `ps` names is
    kept, and the free preconditions of every reached call and the contract of each procedure,
    when they hold of the input, hold of the filtered program. -/
theorem filterProceduresFirst_holds (ps : List String) :
    FilterProceduresFirstSound ps :=
  ⟨⟨filterProceduresFirst_routes ps _,
      fun _ _ _ _ h hrun => filterProceduresFirst_typed_post h hrun⟩,
    filterKeepsListed_holds ps _, filterProceduresFirst_forward ps _⟩

/-! ## The definitions of the totalized state's functions -/

/-- **Without caller functions, the state's factory before totalization holds only built-ins**:
    every function of it is the function of Core's factory of its name. -/
private theorem core_of_bounded {s : Transform.CoreTransformState}
    (h : StartFactoryBounded Lambda.FactoryG.default Bool.false Bool.false s) :
    ∀ (n : String) f, s.factory[n]? = some f → Core.Factory[n]? = some f := by
  obtain ⟨F₀, hF₀, hB⟩ := h
  obtain rfl : F₀ = Core.Factory := Except.ok.inj (hF₀.symm.trans addFactory_default)
  exact hB

/-- **Without caller functions, the definitions of the totalized state's functions read no
    operator outside a factory extending it** (`TotDefsIgnoreFresh`), from the invariant of
    `.callFree`: every function of the state is a built-in, which totalization keeps, so the
    locality of the state's functions (`StateFnsLocal.defsIgnoreFresh`) gives it. -/
theorem seqTotalizeDefsIgnoreFresh_default {s : Transform.CoreTransformState} {p : Program}
    (h : Inv Lambda.FactoryG.default .callFree s p) : TotDefsIgnoreFresh s := by
  have hc := core_of_bounded h.2.1.2
  have hid : ∀ (n : String) g, s.factory[n]? = some g → totLF g = g :=
    fun n g hg => totLF_core (hc n g hg)
  intro F' hF' f hf tc op op' hop hd
  obtain ⟨f₀, hf₀, rfl⟩ := Array.mem_map.1 (totalizeFactory_toArray s.factory ▸ hf)
  rw [hid _ _ (FactoryG.getElem?_eq_some_iff'.2 ⟨hf₀, rfl⟩)] at hd ⊢
  refine h.1.stateFnsLocal.defsIgnoreFresh F' (fun n g hg => hF' n g ?_) f₀ hf₀ tc op op' hop hd
  rw [totalizeFactory_getElem?, hg, Option.map_some, hid n g hg]

/-! ## The annotations of the operators naming program functions -/

/-- **`seqTotalize` keeps `ProgOpsOver N`, for names `N` of no Core built-in**: it renames the
    checked sequence operations to their total twins, Core built-ins (`opNodes_tot`), keeps
    every other operator node and every function name; a program without CFG bodies has a
    totalized procedure's contract and structured body the totalized ones (`totProc_eq`). -/
theorem seqTotalize_progOpsOver {N : String → Prop} {p : Program}
    (hc : ∀ q md, Decl.proc q md ∈ p.decls → ∀ g o, q.body ≠ .cfg g o)
    (hN : ∀ t, t ∈ Core.Factory → ¬ N t) (h : ProgOpsOver N p) :
    ProgOpsOver N { p with decls := p.decls.map totDecl } := by
  have hO : ∀ {A : String → Prop} {e}, OpsOver N A e → OpsOver N A (totalize e) :=
    fun he y hy hn => by
      rw [totalize_eq] at hy
      rcases opNodes_tot _ y hy with hy | ⟨n, t, ht, h1, -⟩
      · exact he y hy hn
      · rw [h1] at hn
        exact absurd hn (hN t (twin_mem_core ht))
  refine ⟨fun q' md' hq' => ?_, fun d hd f hf e he => ?_, fun a md ha => ?_,
    fun n es md hd e he => ?_, fun d hd f hf => ?_⟩
  · obtain ⟨d, hd, he⟩ := List.mem_map.1 hq'
    cases d <;> cases he
    rename_i q
    obtain ⟨hcon, hbody⟩ := h.procs q md' hd
    have hq := totProc_eq (hc q md' hd)
    rw [totProc_header, hq]
    refine ⟨fun c hc' => ?_, fun ss o hb => ?_⟩
    · simp only [Procedure.mapExprs] at hc'
      rcases List.mem_append.1 hc' with hc' | hc'
      all_goals obtain ⟨c₀, hc₀, rfl⟩ :=
        mem_values_map_check' (g := fun c => { c with expr := totalize c.expr }) hc'
      · exact hO (hcon c₀ (List.mem_append_left _ hc₀))
      · exact hO (hcon c₀ (List.mem_append_right _ hc₀))
    · obtain ⟨ss₀, hb₀, rfl, -⟩ := procExprs_tot (hc q md' hd) (hq ▸ hb)
      intro e he
      rw [allExprs_mapExprs, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      exact hO (hbody ss₀ o hb₀ e₀ he₀)
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    rw [exprs_totFn, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact hO (h.funcs d₀ hd₀ f₀ hf₀ e₀ he₀)
  · obtain ⟨d, hd, he⟩ := List.mem_map.1 ha
    cases d <;> cases he
    exact hO (h.axioms _ _ hd)
  · obtain ⟨d, hd, he'⟩ := List.mem_map.1 hd
    cases d <;> cases he'
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    exact hO (h.distinct _ _ _ hd e₀ he₀)
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    exact h.names d₀ hd₀ f₀ hf₀

/-- **Totalization keeps the operators of the program's functions annotated over the type
    parameters of their declaration, on the programs of the call-free segment**: from every
    state and program in `Inv moreFns .callFree`, the totalized program has `ProgOpsOver` for
    the names of its functions. The invariant has `ProgOpsOver` for the names of the program's
    functions, which are no Core built-in (`funcs_not_core`), and no CFG body
    (`totReady_of_inv`). -/
theorem seqTotalizeOpsOverKeptOn_holds (moreFns : Lambda.Factory CoreLParams)
    (s : Transform.CoreTransformState) (p : Program) (hinv : Inv moreFns .callFree s p) :
    ProgOpsOver (ProgFuncName { p with decls := p.decls.map totDecl })
      { p with decls := p.decls.map totDecl } := by
  have hops := hinv.2.2.2.2.2.1.2.1
  have hn := funcs_not_core hinv
  have hN : ∀ t, t ∈ Core.Factory → ¬ ProgFuncName p t :=
    fun _ ht ⟨d, hd, f, hf, he⟩ => hn d hd f hf (he ▸ ht)
  exact (seqTotalize_progOpsOver (fun q md hq => (totReady_of_inv hinv).noCfg q md hq) hN
    hops).own

/-! ## The obligation of `seqTotalize` -/

/-- The datatypes and functions declarations declare are those their totalizations declare. -/
private theorem declsNames_tot (ds : List Decl) :
    declsDatatypeNames (ds.map totDecl) = declsDatatypeNames ds ∧
      (ds.map totDecl).flatMap (fun d => d.funcNames.map (·.name)) =
        ds.flatMap (fun d => d.funcNames.map (·.name)) := by
  induction ds with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    simp only [List.map_cons, declsDatatypeNames, List.flatMap_cons] at ih ⊢
    rw [ih.1, ih.2]
    cases d with
    | type t => cases t <;> exact ⟨rfl, rfl⟩
    | recFuncBlock fs => simp [totDecl, Decl.funcNames, totFn]
    | _ => exact ⟨rfl, rfl⟩

/-- **Totalization keeps that standard models of the declarations before any procedure expand
    to one of all of them**: from a state and program in the invariant of `.callFree` whose
    standard models expand at the procedures (`ProcModelsExpand`), the totalized program's
    standard models over the totalized state's factory expand at its procedures, which sit at
    the positions of the input's procedures. A model of a totalized prefix is a model of the input
    prefix with the same interpretations, since every model identifies each checked sequence
    operation with its total twin at every instance (`seqAgree_of_interp`). Its expansion to the
    input program is in turn a model of the totalized program. -/
theorem seqTotalize_modelsExpand (moreFns : Lambda.Factory CoreLParams)
    (s s' : Transform.CoreTransformState) (p p' : Program) (hinv : Inv moreFns .callFree s p)
    (hme : ProcModelsExpand s.factory p) (hrun : seqTotalizePipelinePhase.Runs s p s' p') :
    ProcModelsExpand s'.factory p' := by
  obtain ⟨rfl, rfl⟩ := seqTotalize_runs hrun
  have hR := totReady_of_inv hinv
  intro i qp md hi M hM hSM hSC hSR ⟨σ, hA⟩
  obtain ⟨d, hd, hde⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ hi)
  obtain ⟨q, rfl⟩ : ∃ q, d = .proc q md := by
    cases d <;> simp only [totDecl, Decl.proc.injEq, reduceCtorEq] at hde
    exact ⟨_, by rw [hde.2]⟩
  obtain ⟨F, model, tv⟩ := M
  rw [← List.map_take] at hM hA
  rw [← List.map_drop]
  subst hM
  have hag := seqAgree_of_interp model
    (seqBuiltins_runtimeFactoryOf (seqBuiltins_totalizeFactory hR.builtins) _)
  have hds : ∀ d ∈ p.decls.take i, d ∈ p.decls := fun _ => List.mem_of_mem_take
  have hrel := runtimeFactoryOf_tot_rev hag (fun d hd => hR.decls d (hds d hd))
    (totalizeFactory_rel_rev hag s.factory hR.state)
  obtain ⟨M₁, hM₁, hS₁, hC₁, hR₁, hE⟩ :=
    hme i q md hd (Lambda.ModeledFactory.reframeAt ⟨_, model, tv⟩ hrel) rfl hSM hSC hSR
      ⟨σ, fun a md' ha => by
        rw [eval_reframeAt, ← eval_tot hag σ
          (hR.decls _ (hds _ ha) (by simp [Decl.kind]) a.e (by simp [Decl.ownExprs])),
          ← totalize_eq]
        exact hA _ md' (List.mem_map.2 ⟨_, ha, rfl⟩)⟩
  refine ⟨M₁.reframeAt (runtimeFactory_reframesAt hR (fun _ => id) M₁ hM₁), rfl, hS₁, hC₁, hR₁, ?_⟩
  unfold Program.funcNames at hE ⊢
  dsimp only at hE ⊢
  rw [(declsNames_tot _).1, (declsNames_tot _).2]
  exact hE

/-- **Totalization keeps the record of the claimed prefixes covering the internal names**: from a
    state and program in the invariant of `.callFree` whose record covers its internal names,
    the totalized program's record covers its internal names. Totalization keeps the record,
    and renames the checked sequence operations to their total twins, which are not internal
    names, so every internal name of the totalized program is one of the input's. -/
theorem seqTotalize_coverage {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program} (hinv : Inv moreFns .callFree s p)
    (hcov : p.identPrefixesCovered = Bool.true) (hrun : seqTotalizePipelinePhase.Runs s p s' p') :
    p'.identPrefixesCovered = Bool.true := by
  obtain ⟨rfl, rfl⟩ := seqTotalize_runs hrun
  exact Program.identPrefixesCovered_of_sub (p := p) rfl
    (internalNames_totDecls (totReady_of_inv hinv).noCfg) hcov

/-- **`seqTotalize` meets its obligation** (`SeqTotalizeSound`), with no hypothesis: from
    `.callFree` with expanding standard models, on a program without `assert`, it carries every
    specification back to the entry with its name, keeping every lemma, and ends in
    `.totalized`. -/
theorem seqTotalize_obligation : SeqTotalizeSound := by
  refine ⟨fun s p s' p' ⟨⟨hinv, _⟩, hna⟩ hrun => ?_, fun s p s' p' ⟨⟨hinv, hme⟩, _⟩ hrun => ?_⟩
  · obtain ⟨rfl, rfl⟩ := seqTotalize_runs hrun
    exact tot_routesSpecs (totReady_of_inv hinv) hna
  · have hM := seqTotalize_modelsExpand _ s s' p p' hinv hme hrun
    have hC := fun ht => seqTotalize_coverage hinv (hinv.1.prefixesCovered ht) hrun
    obtain ⟨rfl, rfl⟩ := seqTotalize_runs hrun
    exact seqTotalize_inv_checkedOn hinv (totReady_of_inv hinv)
      (seqTotalize_polyReady _ s p hinv) (seqTotalize_checkedKept _ s p hinv)
      (seqTotalizeDefsIgnoreFresh_default hinv) (seqTotalizeOpsOverKeptOn_holds _ s p hinv) hC hM
      (seqTotalize_typedOverState hinv)

end Core.Specification.Analysis.WPPipeline

end
