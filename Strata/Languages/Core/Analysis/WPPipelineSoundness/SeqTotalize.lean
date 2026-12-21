/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeInv
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeEval
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeTyped
import Strata.Languages.Core.Analysis.WPPipelineSoundness.BlockExprsAll
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeNames
import Strata.Languages.Core.NameSetsProps
import all Strata.DL.Util.Func
import Strata.Util.ListMapProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import all Strata.Transform.SeqTotalize
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.Analysis.DeductiveVerification
import Strata.Languages.Core.ProgramFactProps
import Strata.DL.Imperative.StmtProps

/-! # Soundness of `seqTotalize` in the default `--vcgen wp` pipeline

`seqTotalize` renames the checked sequence operations to their total twins in the program and
in the state's functions that are not built-ins. From `.callFree` it carries every specification
back along `idRoute` (`tot_routesSpecs`) and ends in `.totalized`
(`seqTotalize_inv_checkedOn`), given that totalization keeps what `genOpaqueTypeParams` reads of
the polymorphic procedures (`PolyReady`), the facts of type checking (`CheckedToTotalized`), the
definitions of the state's functions (`TotDefsIgnoreFresh`) and the annotations of the operators
naming the program's functions (`ProgOpsOver`).

Key definitions: `SeqTotalizePolyReadyPreserved`, `SeqTotalizeCheckedKept`.
Key theorems: `totReady_of_inv`, `wpBase_tot`, `seqTotalize_inv_checkedOn`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda Core.SeqTotalize

/-- A function Core's factory resolves is a built-in. -/
private theorem core_name_mem {n : String} {f : LFunc CoreLParams}
    (h : Core.Factory[n]? = some f) : f.name.name ∈ Core.Factory :=
  (FactoryG.getElem?_name h) ▸ FactoryG.getElem?_some_implies_mem h

/-- **A state that keeps the start factory resolves the checked sequence operations and their
    twins to Core's built-ins.** -/
theorem builtins_of_kept {moreFns : Lambda.Factory CoreLParams} {tot : Bool}
    {s : Transform.CoreTransformState} (hK : StartFactoryKept moreFns tot Bool.false s) :
    SeqBuiltins s.factory ∧ TwinBuiltins s.factory := by
  have hk := core_kept hK rfl
  obtain ⟨c1, c2, c3, c4⟩ := coreFactory_seqBuiltins
  obtain ⟨t1, t2, t3, t4⟩ := coreFactory_twinBuiltins
  exact ⟨⟨hk _ _ c1 (core_name_mem c1), hk _ _ c2 (core_name_mem c2), hk _ _ c3 (core_name_mem c3),
    hk _ _ c4 (core_name_mem c4)⟩, ⟨hk _ _ t1 (core_name_mem t1), hk _ _ t2 (core_name_mem t2),
    hk _ _ t3 (core_name_mem t3), hk _ _ t4 (core_name_mem t4)⟩⟩

/-- **The input invariant of `seqTotalize` makes it ready** (`TotReady`). -/
theorem totReady_of_inv {moreFns : Lambda.Factory CoreLParams} {s : Transform.CoreTransformState}
    {p : Program} (hinv : Inv moreFns .callFree s p) : TotReady s p := by
  obtain ⟨hB, ⟨hK, -⟩, -, hOA, -, -, hcfg, hnc, -, hCF, -⟩ := hinv
  have hSB := (builtins_of_kept hK).1
  refine ⟨hSB, fun f hf _ => ?_, fun d hd hk e he =>
    checkedAnn_of_opsConsistent hSB (hOA.1 d hd hk e he), fun q md ss o hq hb => ?_,
    fun q md hq g o hb => ?_, hB.contractsTyped⟩
  · have hann : ∀ e ∈ f.body.toList ++ f.axioms, CheckedAnn e := fun e he =>
      checkedAnn_of_opsConsistent hSB (hCF.funcOpsConsistent 0 f hf e (List.mem_append_left _ he))
    exact ⟨fun b hb => hann b (by simp [hb]), fun ax hax => hann ax (by simp [hax])⟩
  · refine ⟨Program.allStatements_of_proc hnc hq hb, fun e he => ?_⟩
    exact checkedAnn_of_opsConsistent hSB (hOA.2 q md ss o hq hb e he)
  · have h := List.all_eq_true.1 hcfg _ hq
    simp [Decl.isStructuredOrNonProc, hb, Imperative.Body.isCfg, Except.isOk, Except.toBool] at h

/-- `tot` keeps every expression fully annotated, binders included. -/
private theorem annotB_tot (e : Expression.Expr) : annotB (tot e) = annotB e := by
  induction e with
  | op m o ty =>
    simp only [tot]
    split <;> rfl
  | _ => simp_all [tot, annotB]

/-- **The definitions of the totalized state's functions read no operator outside a factory
    extending it** (`StateFnsLocal.defsIgnoreFresh` of the totalized state). -/
@[expose] def TotDefsIgnoreFresh (s : Transform.CoreTransformState) : Prop :=
  ∀ F' : Lambda.Factory CoreLParams,
    (∀ (n : String) g, (totalizeFactory s.factory)[n]? = some g → F'[n]? = some g) →
    ∀ f ∈ (totalizeFactory s.factory).toArray, ∀ (tc : Lambda.TyConstrInterp)
      (op op' : Lambda.OpInterp tc),
      (∀ n, n ∈ F' → op' n = op n) → FuncDefHolds F' tc op f → FuncDefHolds F' tc op' f

/-- A name of a factory is a name of every factory that finds each of its functions under its
    name. -/
private theorem mem_of_finds {F F' : Lambda.Factory CoreLParams}
    (hF' : ∀ (n : String) g, F[n]? = some g → F'[n]? = some g) {n : String} (h : n ∈ F) :
    n ∈ F' := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 ((FactoryG.mem_iff_getElem?_isSome _ _).1 h)
  exact (FactoryG.mem_iff_getElem?_isSome _ _).2 (by rw [hF' n g hg]; rfl)

/-- **The functions of the totalized state are local to it** (`StateFnsLocal`), given those of
    the state and the facts every segment keeps, and that their definitions read no operator
    outside a factory extending it (`TotDefsIgnoreFresh`): a total twin's axioms mention the
    operators of the original's, with checked sequence operations renamed to Core's twins, and
    its evaluator is the original's. -/
theorem stateFnsLocal_tot {moreFns : Lambda.Factory CoreLParams} {s : Transform.CoreTransformState}
    {p : Program} (hB : Base moreFns s p) (hK : StartFactoryKept moreFns Bool.false Bool.false s)
    (hD : TotDefsIgnoreFresh s) :
    StateFnsLocal { s with factory := totalizeFactory s.factory } := by
  obtain ⟨hSB, hTB⟩ := builtins_of_kept hK
  have hK' := startFactoryKept_tot hK
  have hcore := core_kept hK' rfl
  have htw : ∀ wf ∈ seqFuncs,
      (totalizeFactory s.factory)[wf.func.name.name]? = some wf.func :=
    seqFuncs_kept fun n f hf => hcore n f hf (core_name_mem hf)
  have hmemF : ∀ f ∈ (totalizeFactory s.factory).toArray, ∃ f₀, f₀ ∈ s.factory.toArray ∧
      totLF f₀ = f := fun f hf => Array.mem_map.1 (totalizeFactory_toArray s.factory ▸ hf)
  have hmemT : ∀ n, n ∈ totalizeFactory s.factory ↔ n ∈ s.factory :=
    runtimeFactoryOf_mem_tot s.factory []
  have hself : ∀ (n : String) g, s.factory[n]? = some g → s.factory[n]? = some g :=
    fun _ _ h => h
  refine ⟨hD, fun F' hF' f hf ax hax o ho => ?_, fun F' hF' f hf ce hce md opTy args r hr x hx
    hxn => ?_⟩
  · obtain ⟨f₀, hf₀, rfl⟩ := hmemF f hf
    have hax₀ := hB.stateFnsLocal.axiomOpsIn s.factory hself f₀ hf₀
    refine mem_of_finds hF' ?_
    by_cases hc : f₀.name.name ∈ Core.Factory
    · simp only [totLF, hc, ↓reduceIte] at hax
      exact (hmemT _).2 (hax₀ ax hax o ho)
    · simp only [totLF, hc, ↓reduceIte, totFn] at hax
      obtain ⟨ax₀, hax₀', rfl⟩ := List.mem_map.1 hax
      exact (FactoryG.mem_iff_getElem?_isSome _ _).2 (getOps_totalize_declared htw
        (fun o ho => (FactoryG.mem_iff_getElem?_isSome _ _).1 ((hmemT _).2 (hax₀ ax₀ hax₀' o ho)))
        o ho)
  · obtain ⟨f₀, hf₀, rfl⟩ := hmemF f hf
    have hce₀ : f₀.concreteEval = some ce := by
      unfold totLF at hce
      split at hce <;> exact hce
    exact hB.stateFnsLocal.evalOpsOutsideKept s.factory hself f₀ hf₀ ce hce₀ md opTy args r hr x
      hx fun h => hxn (mem_of_finds hF' ((hmemT _).2 h))

/-- **The facts every segment keeps hold after totalization**, given that the totalized state's
    functions are local to it and that the totalized program's record of the claimed prefixes
    covers its internal names when the state trusts it. -/
theorem wpBase_tot {moreFns : Lambda.Factory CoreLParams} {s : Transform.CoreTransformState}
    {p : Program} (hB : Base moreFns s p) (hK : StartFactoryKept moreFns Bool.false Bool.false s)
    (hR : TotReady s p) (hD : TotDefsIgnoreFresh s)
    (hC : s.identPrefixesTrusted = Bool.true →
      ({ p with decls := p.decls.map totDecl } : Program).identPrefixesCovered = Bool.true) :
    Base moreFns { s with factory := totalizeFactory s.factory }
      { p with decls := p.decls.map totDecl } := by
  obtain ⟨hSB, hTB⟩ := builtins_of_kept hK
  have hK' := startFactoryKept_tot hK
  have hcore₀ := core_kept hK rfl
  have hcore := core_kept hK' rfl
  have htw : ∀ ds : List Decl, ∀ wf ∈ seqFuncs,
      (runtimeFactoryOf (totalizeFactory s.factory) ds)[wf.func.name.name]? = some wf.func :=
    fun ds => seqFuncs_kept fun n f hf =>
      runtimeFactoryOf_extends _ ds _ _ (hcore n f hf (core_name_mem hf))
  have hmemF : ∀ f ∈ (totalizeFactory s.factory).toArray, ∃ f₀, f₀ ∈ s.factory.toArray ∧
      totLF f₀ = f := fun f hf => Array.mem_map.1 (totalizeFactory_toArray s.factory ▸ hf)
  have hmemT : ∀ n, n ∈ totalizeFactory s.factory ↔ n ∈ s.factory :=
    runtimeFactoryOf_mem_tot s.factory []
  have hopsT : ∀ e : Expression.Expr, (∀ o ∈ LExpr.getOps e, o.name ∈ s.factory) →
      ∀ o ∈ LExpr.getOps (totalize e), o.name ∈ totalizeFactory s.factory := fun e h o ho =>
    (FactoryG.mem_iff_getElem?_isSome _ _).2 (getOps_totalize_declared (F := totalizeFactory s.factory)
      (htw []) (fun o ho => (FactoryG.mem_iff_getElem?_isSome _ _).1 ((hmemT _).2 (h o ho))) o ho)
  refine ⟨fun d hd => ?_, fun q' md hq' tys qi' hi => ?_, fun d hd f hf => ?_, ?_,
    fun n hn q' md hq' => ?_, fun i d hd f hf e he o ho => ?_,
    fun d hd f hf pc hpc x hx => ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_,
    fun fac hfac d hd f hf => ?_,
    fun q' md hq' v hv => ?_, evalSoundWF_totalizeFactory hB.factorySound hSB hTB,
    fun q' md hq' lc hlc x hx => ?_, fun n es' md hd => ?_, fun n => ?_, hB.callerTrusted,
    funcNamesNotInState_tot hB.funcNamesNotInState, ?_, ?_, ?_, fun q' md hq' => ?_, hB.genWF,
    fun q' md hq' => ?_, fun f hf pc hpc => ?_, fun d hd f hf pc hpc => ?_,
    fun q' md hq' tys qi' body' opq hi hb' => ?_, fun n d hd e he => ?_, fun block md hd => ?_,
    fun block md hd => ?_, ?_, hC,
    Program.prefixesRecorded_of_sub (p := p) rfl (internalNames_totDecls hR.noCfg)
      hB.prefixesRecorded,
    ?_, stateFnsLocal_tot hB hK hD, fun l md hl => ?_,
    fun d hd f hf e he => ?_, fun block md hd => ?_⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [declFormulasTyped_tot]
    exact hB.declsTyped d₀ hd₀
  · obtain ⟨q, hq, rfl⟩ := proc_mem_tot hq'
    obtain ⟨qi, hqi, hr⟩ := (procTot_of_mem hR hq).instantiate_rev hi
    exact hr.contractChecksTyped (hB.contractsTyped q md hq tys qi hqi)
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    obtain ⟨h₁, h₂, h₃⟩ := hB.funcsTyped d₀ hd₀ f₀ hf₀
    refine ⟨fun b hb => ?_, fun ax hax => ?_, fun pc hpc => ?_⟩
    · obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
      rw [typeCheck_totalize]
      exact h₁ b₀ hb₀
    · obtain ⟨ax₀, hax₀, rfl⟩ := List.mem_map.1 hax
      rw [typeCheck_totalize]
      exact h₂ ax₀ hax₀
    · obtain ⟨pc₀, hpc₀, rfl⟩ := List.mem_map.1 hpc
      rw [typeCheck_totalize]
      exact h₃ pc₀ hpc₀
  · show (lemmaLabels (p.decls.map totDecl)).Nodup
    rw [lemmaLabels_tot]
    exact hB.lemmaNamesNodup
  · obtain ⟨q, hq, rfl⟩ := proc_mem_tot hq'
    rw [totProc_header]
    exact hB.lemmaNamesNotProcs n ((lemmaLabels_tot p.decls) ▸ hn) q md hq
  · simp only [List.getElem?_map] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    rw [funcExprs_tot] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    show ((runtimeFactoryOf (totalizeFactory s.factory) ((p.decls.map totDecl).take (i + 1)))[
      o.name]?).isSome
    rw [← List.map_take]
    refine getOps_totalize_declared (htw _) (fun o ho => ?_) o ho
    rw [← FactoryG.mem_iff_getElem?_isSome, runtimeFactoryOf_mem_tot,
      FactoryG.mem_iff_getElem?_isSome]
    exact hB.funcOpsDeclared i d₀ hd₀ f₀ hf₀ e₀ he₀ o ho
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    obtain ⟨pc₀, hpc₀, rfl⟩ := List.mem_map.1 hpc
    exact hB.funcPrecondsScoped d₀ hd₀ f₀ hf₀ pc₀ hpc₀ x (freeVars_totalize pc₀.expr ▸ hx)
  · obtain ⟨f₀, hf₀, rfl⟩ := hmemF f hf
    have h₀ := hB.stateFuncPrecondsScoped f₀ hf₀
    by_cases hc : f₀.name.name ∈ Core.Factory
    · simp only [totLF, hc, ↓reduceIte]
      intro pc hpc
      exact ⟨(h₀ pc hpc).1, fun o ho => (hmemT _).2 ((h₀ pc hpc).2 o ho)⟩
    · simp only [totLF, hc, ↓reduceIte]
      intro pc hpc
      obtain ⟨pc₀, hpc₀, rfl⟩ := List.mem_map.1 hpc
      exact ⟨fun x hx => (h₀ pc₀ hpc₀).1 x (freeVars_totalize _ ▸ hx), hopsT _ (h₀ pc₀ hpc₀).2⟩
  · obtain ⟨f₀, hf₀, rfl⟩ := hmemF f hf
    have h₀ := hB.stateFvarsAnnotatedOnce f₀ hf₀
    by_cases hc : f₀.name.name ∈ Core.Factory
    · simpa only [totLF, hc, ↓reduceIte] using h₀
    · simp only [totLF, hc, ↓reduceIte]
      intro e he
      simp only [totFn, Option.toList_map, ← List.map_append] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
      unfold FvarsAnnotatedOnce
      rw [freeVars_totalize]
      exact h₀ e₀ he₀
  · obtain ⟨f₀, hf₀, rfl⟩ := hmemF f hf
    unfold totLF
    split
    · exact hB.stateConstrsShaped f₀ hf₀
    · exact hB.stateConstrsShaped f₀ hf₀
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    exact hB.funcNamesFresh fac ((wpFactory_tot moreFns p) ▸ hfac) d₀ hd₀ f₀ hf₀
  · obtain ⟨q, hq, rfl⟩ := proc_mem_tot hq'
    obtain ⟨h₁, h₂⟩ := (procTot_of_mem hR hq).vars
    rw [h₁] at hv
    have := hB.framesOK q md hq v hv
    rwa [totProc_header, h₂]
  · obtain ⟨q, hq, rfl⟩ := proc_mem_tot hq'
    obtain ⟨lc₀, hlc₀, he⟩ := (procTot_of_mem hR hq).postVars lc hlc
    rw [he] at hx
    have := hB.postScoped q md hq lc₀ hlc₀ x hx
    simpa [Procedure.entryScope, Procedure.paramTys, totProc_header] using this
  · obtain ⟨d₀, hd₀, he⟩ := List.mem_map.1 hd
    cases d₀ <;> simp only [totDecl, Decl.distinct.injEq, reduceCtorEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨τ, hg, hes⟩ := hB.distinctsTyped _ _ _ hd₀
    refine ⟨τ, hg, fun e he => ?_⟩
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    rw [freeVars_totalize, typeCheck_totalize]
    exact hes e₀ he₀
  · show ConstrSortsKept (totalizeFactory s.factory)
      (runtimeFactoryOf (totalizeFactory s.factory)
        (({ p with decls := p.decls.map totDecl } : Program).declsBeforeProcedure n))
    rw [declsBefore_tot]
    exact constrSortsKept_tot (hB.constrSortsKept n)
  · intro d hd f hf g hg
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    obtain ⟨d₁, hd₁, hg₁⟩ := List.mem_flatMap.1 hg
    obtain ⟨d₂, hd₂, rfl⟩ := List.mem_map.1 hd₁
    have hdt : dtFns (totDecl d₂) = dtFns d₂ := by cases d₂ <;> rfl
    exact hB.funcNamesNotDatatype d₀ hd₀ f₀ hf₀ g (List.mem_flatMap.2 ⟨d₂, hd₂, hdt ▸ hg₁⟩)
  · obtain ⟨hO₁, hO₂⟩ := hB.stateOpsClosed
    refine ⟨fun fn hfn b hb => ?_, fun fn hfn ce hce md opTy args r hr => ?_⟩
    · obtain ⟨f₀, hf₀, rfl⟩ := hmemF fn hfn
      by_cases hc : f₀.name.name ∈ Core.Factory
      · simp only [totLF, hc, ↓reduceIte] at hb
        intro o ho
        exact (hmemT _).2 (hO₁ f₀ hf₀ b hb o ho)
      · simp only [totLF, hc, ↓reduceIte, totFn] at hb
        obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
        exact hopsT b₀ (hO₁ f₀ hf₀ b₀ hb₀)
    · obtain ⟨f₀, hf₀, rfl⟩ := hmemF fn hfn
      have hce₀ : f₀.concreteEval = some ce := by
        unfold totLF at hce
        split at hce <;> exact hce
      intro o ho
      exact (hO₂ f₀ hf₀ ce hce₀ md opTy args r hr o ho).imp_left (hmemT _).2
  · exact (congrArg List.Nodup (procNames_tot p.decls)).mpr hB.procNamesNodup
  · obtain ⟨q, hq, rfl⟩ := proc_mem_tot hq'
    rw [show (totProc q).header.oldNamesFresh = q.header.oldNamesFresh by rw [totProc_header]]
    exact hB.oldNamesFresh q md hq
  · obtain ⟨q, hq, rfl⟩ := proc_mem_tot hq'
    have hpt := procTot_of_mem hR hq
    obtain ⟨h₁, h₂, h₃⟩ := hB.contractsDeclTyped q md hq
    unfold ContractTyped
    rw [hpt.header, hpt.pre, hpt.post]
    refine ⟨h₁, fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨e₀, he₀, rfl⟩ := mem_totChecks he
      obtain ⟨ht, hv⟩ := h₂ e₀ he₀
      exact ⟨HasTypeA_tot ht, freeVars_tot e₀ ▸ hv⟩
    · obtain ⟨e₀, he₀, rfl⟩ := mem_totChecks he
      obtain ⟨ht, hv⟩ := h₃ e₀ he₀
      exact ⟨HasTypeA_tot ht, freeVars_tot e₀ ▸ hv⟩
  · obtain ⟨f₀, hf₀, rfl⟩ := hmemF f hf
    by_cases hc : f₀.name.name ∈ Core.Factory
    · simp only [totLF, hc, ↓reduceIte] at hpc ⊢
      exact hB.stateFuncPrecondsTyped f₀ hf₀ pc hpc
    · simp only [totLF, hc, ↓reduceIte] at hpc ⊢
      obtain ⟨pc₀, hpc₀, rfl⟩ := List.mem_map.1 hpc
      obtain ⟨h₁, h₂, h₃⟩ := hB.stateFuncPrecondsTyped f₀ hf₀ pc₀ hpc₀
      show PrecondTypedAtFormals _ (totalize pc₀.expr)
      rw [PrecondTypedAtFormals, totalize_eq, annotB_tot]
      exact ⟨h₁, HasTypeA_tot h₂, (fvars_annotated_tot _ _).2 h₃⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    obtain ⟨pc₀, hpc₀, rfl⟩ := List.mem_map.1 hpc
    obtain ⟨h₁, h₂⟩ := hB.funcPrecondsAnnotated d₀ hd₀ f₀ hf₀ pc₀ hpc₀
    show annotB (totalize pc₀.expr) = Bool.true ∧ fvars_annotated_by f₀.inputs (totalize pc₀.expr)
    rw [totalize_eq, annotB_tot]
    exact ⟨h₁, (fvars_annotated_tot _ _).2 h₂⟩
  · obtain ⟨q, hq, rfl⟩ := proc_mem_tot hq'
    obtain ⟨qi, hqi, hpt⟩ := (procTot_of_mem hR hq).instantiate_rev hi
    rcases hpt.body with ⟨ss, ss', o, hb, hb'', hr, -, -⟩ | ⟨-, hb''⟩
    · rw [hb''] at hb'
      cases hb'
      obtain ⟨D, hD⟩ := hB.bodiesDefUse q md hq tys qi ss _ hqi hb
      have htd := twinsDeclared_of (seqFuncs_kept fun n f hf => runtimeFactoryOf_extends _
        (p.declsBeforeProcedure q.header.name.name) _ _ (hcore₀ n f hf (core_name_mem hf)))
      have hdecl : (fun o : Expression.Ident => ((runtimeFactoryOf (totalizeFactory s.factory)
          ((p.declsBeforeProcedure q.header.name.name).map totDecl))[o.name]?).isSome) =
          fun o => ((runtimeFactoryOf s.factory
            (p.declsBeforeProcedure q.header.name.name))[o.name]?).isSome := by
        funext o
        rw [Bool.eq_iff_iff, ← FactoryG.mem_iff_getElem?_isSome, ← FactoryG.mem_iff_getElem?_isSome,
          runtimeFactoryOf_mem_tot]
      refine ⟨D, ?_⟩
      show Block.defUseWellFormed D (fun o => ((runtimeFactoryOf (totalizeFactory s.factory)
        (({ p with decls := p.decls.map totDecl } : Program).declsBeforeProcedure
          (totProc q).header.name.name))[o.name]?).isSome) _ = Bool.true
      rw [declsBefore_tot, totProc_header, hdecl]
      exact (wrel_contractWrapped hpt hr).defUse htd hD
    · rw [hb''] at hb'
      cases hb'
  · have hd' : d ∈ (p.declsBeforeProcedure n).map totDecl := declsBefore_tot p n ▸ hd
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd'
    cases d₀ <;> simp only [totDecl, assumedExprs, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at he
    case ax a md =>
      subst he
      rw [annotTyVars, exprAnnotTys_totalize]
      exact hB.axiomsTyVarFree n _ hd₀ a.e (List.mem_singleton_self _)
    case distinct n' es md =>
      obtain ⟨e₀, he₀, rfl⟩ := he
      rw [annotTyVars, exprAnnotTys_totalize]
      exact hB.axiomsTyVarFree n _ hd₀ e₀ he₀
  · obtain ⟨d₀, hd₀, he⟩ := List.mem_map.1 hd
    cases d₀ <;> simp only [totDecl, reduceCtorEq] at he
    cases he
    exact hB.blockTypeArgsNodup block md hd₀
  · obtain ⟨d₀, hd₀, he⟩ := List.mem_map.1 hd
    cases d₀ <;> simp only [totDecl, reduceCtorEq] at he
    cases he
    exact hB.datatypesApartKnown block md hd₀
  · simpa [List.flatMap_map, funcs_totDecl, List.map_flatMap, List.map_map, Function.comp_def,
      totFn] using hB.funcNamesNodup
  · intro d hd g hg
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [funcs_totDecl] at hg
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hg
    exact hB.funcFormalsNodup d₀ hd₀ f₀ hf₀
  · obtain ⟨d₀, hd₀, he⟩ := List.mem_map.1 hl
    cases d₀ <;> simp only [totDecl, Decl.lemma.injEq, reduceCtorEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have he := runtimeFactoryOf_extends (totalizeFactory s.factory) (p.decls.map totDecl)
    have hT := twinBuiltins_totalizeFactory hTB
    rw [totalize_eq]
    exact opsConsistent_tot (seqBuiltins_runtimeFactoryOf (seqBuiltins_totalizeFactory hSB) _)
      ⟨he _ _ hT.1, he _ _ hT.2.1, he _ _ hT.2.2.1, he _ _ hT.2.2.2⟩
      (opsConsistent_sameSigC (runtimeFactoryOf_sameSig s.factory p.decls)
        (isGroundConstr_congr_of_rel₂ (fun _ _ r => r) (runtimeFactoryOf_sameSigC _ _))
        (hB.lemmaOpsAnnotated _ _ hd₀))
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    have hex : (totFn f₀).exprs = f₀.exprs.map totalize := by
      cases hb : f₀.body <;> cases hm : f₀.measure <;>
        simp [Strata.DL.Util.Func.exprs, totFn, hb, hm]
    rw [hex, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    unfold FvarsAnnotatedOnce
    rw [freeVars_totalize]
    exact hB.funcsFvarsOnce d₀ hd₀ f₀ hf₀ e₀ he₀
  · obtain ⟨d₀, hd₀, he⟩ := List.mem_map.1 hd
    cases d₀ <;> simp only [totDecl, reduceCtorEq] at he
    cases he
    exact hB.blockFieldsScoped block md hd₀

/-- **Totalization keeps the annotations of the program's functions over their type
    parameters** (`ProgFuncAnnotsGround`): it keeps every annotation (`exprAnnotTys_totalize`)
    and every function's type parameters. -/
theorem progFuncAnnotsGround_tot {p : Program} (h : ProgFuncAnnotsGround p) :
    ProgFuncAnnotsGround { p with decls := p.decls.map totDecl } := by
  intro d hd f hf e he
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
  rw [funcs_totDecl] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
  have hex : (totFn f₀).exprs = f₀.exprs.map totalize := by
    cases hb : f₀.body <;> cases hm : f₀.measure <;>
      simp [Strata.DL.Util.Func.exprs, totFn, hb, hm]
  rw [hex, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  intro a ha
  rw [annotTyVars, exprAnnotTys_totalize] at ha
  exact h d₀ hd₀ f₀ hf₀ e₀ he₀ a ha

/-- An operator node of `tot e` is one of `e`, or a total twin at the annotation of a checked
    operation node of `e`. -/
theorem opNodes_tot_cases (e : Expression.Expr) : ∀ x ∈ opNodes (tot e), x ∈ opNodes e ∨
    ∃ n t, twin? n = some t ∧ x.1 = ⟨t, ()⟩ ∧ ((⟨n, ()⟩ : CoreIdent), x.2) ∈ opNodes e := by
  induction e with
  | op m o ty =>
    intro x hx
    obtain ⟨n, ⟨⟩⟩ := o
    simp only [tot] at hx
    split at hx
    · rename_i t ht
      simp only [opNodes, List.mem_singleton] at hx
      subst hx
      exact .inr ⟨n, t, ht, rfl, List.mem_singleton_self _⟩
    · exact .inl hx
  | _ =>
    simp only [tot, opNodes, List.mem_append] at *
    grind

/-- A contract clause of a map whose clauses are rewritten one by one is the rewrite of a clause
    of the map. -/
private theorem mem_values_map_check' {m : ListMap CoreLabel Procedure.Check}
    {g : Procedure.Check → Procedure.Check} {c : Procedure.Check}
    (hc : c ∈ ListMap.values (m.map fun (l, c) => (l, g c))) : ∃ c₀ ∈ m.values, c = g c₀ := by
  obtain ⟨_, hx⟩ := ListMap.mem_values (m.map _ : ListMap _ _) c hc
  obtain ⟨⟨l, c₀⟩, ha, he⟩ := List.mem_map.1 hx
  cases he
  refine ⟨c₀, ?_, rfl⟩
  rw [ListMap.values_eq_map_snd]
  exact List.mem_map_of_mem (f := Prod.snd) ha

/-- **Totalization keeps every operator annotated over the type parameters of its declaration**
    (`ProgOpsOver (fun _ => True)`): it renames the checked sequence operations to their total
    twins at their annotations and keeps every other operator node; a program without CFG bodies
    has a totalized procedure's contract and structured body the totalized ones. -/
private theorem seqTotalize_opsOverAll {p : Program}
    (hc : ∀ q md, Decl.proc q md ∈ p.decls → ∀ g o, q.body ≠ .cfg g o)
    (h : ProgOpsOver (fun _ => True) p) :
    ProgOpsOver (fun _ => True) { p with decls := p.decls.map totDecl } := by
  have hO : ∀ {A : String → Prop} {e}, OpsOver (fun _ => True) A e →
      OpsOver (fun _ => True) A (totalize e) := fun he y hy _ => by
    rw [totalize_eq] at hy
    rcases opNodes_tot_cases _ y hy with hy | ⟨n, t, -, -, hn⟩
    · exact he y hy trivial
    · exact he (⟨n, ()⟩, y.2) hn trivial
  refine ⟨fun q' md' hq' => ?_, fun d hd f hf e he => ?_, fun a md ha => ?_,
    fun n es md hd e he => ?_, fun _ _ _ _ => trivial⟩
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
    have hex : (totFn f₀).exprs = f₀.exprs.map totalize := by
      cases hb : f₀.body <;> cases hm : f₀.measure <;>
        simp [Strata.DL.Util.Func.exprs, totFn, hb, hm]
    rw [hex, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact hO (h.funcs d₀ hd₀ f₀ hf₀ e₀ he₀)
  · obtain ⟨d, hd, he⟩ := List.mem_map.1 ha
    cases d <;> cases he
    exact hO (h.axioms _ _ hd)
  · obtain ⟨d, hd, he'⟩ := List.mem_map.1 hd
    cases d <;> cases he'
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    exact hO (h.distinct _ _ _ hd e₀ he₀)

/-- **Totalization keeps the procedures' annotations and declared types over their type
    parameters** (`ProgProcAnnotsOver`): it keeps every annotation (`exprAnnotTys_totalize`),
    every procedure header and every declared type (`allDeclTys_mapExprs`); a program without CFG
    bodies has a totalized procedure's contract and structured body the totalized ones. -/
private theorem seqTotalize_procAnnotsOver {p : Program}
    (hc : ∀ q md, Decl.proc q md ∈ p.decls → ∀ g o, q.body ≠ .cfg g o)
    (h : ProgProcAnnotsOver p) : ProgProcAnnotsOver { p with decls := p.decls.map totDecl } := by
  have hO : ∀ {A : String → Prop} {e}, TyVarsIn A e → TyVarsIn A (totalize e) := fun he a ha =>
    he a (by rwa [annotTyVars, exprAnnotTys_totalize] at ha)
  intro q' md' hq'
  obtain ⟨d, hd, he⟩ := List.mem_map.1 hq'
  cases d <;> cases he
  rename_i q
  obtain ⟨hcon, hbody, hpar, hdecl⟩ := h q md' hd
  have hq := totProc_eq (hc q md' hd)
  rw [totProc_header, hq]
  refine ⟨fun c hc' => ?_, fun ss o hb => ?_, hpar, fun ss o hb => ?_⟩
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
  · obtain ⟨ss₀, hb₀, rfl, -⟩ := procExprs_tot (hc q md' hd) (hq ▸ hb)
    exact allDeclTys_mapExprs totalize (hdecl ss₀ o hb₀)

/-- **Totalization establishes the invariant of segment `totalized`**, given that it keeps what
    `genOpaqueTypeParams` reads of the polymorphic procedures (`PolyReady`), the facts of type
    checking (`CheckedToTotalized`), the annotations of the operators naming the totalized
    program's functions (`ProgOpsOver`), the coverage of the internal names by the record of the
    claimed prefixes, the expansion of standard models (`ProcModelsExpand`) and the typing of the
    totalized program over the totalized state (`TypedOverState`). -/
theorem seqTotalize_inv_checkedOn {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState}
    {p : Program} (hinv : Inv moreFns .callFree s p) (hR : TotReady s p)
    (hP : PolyReady { s with factory := totalizeFactory s.factory }
      { p with decls := p.decls.map totDecl })
    (hC : CheckedToTotalized { s with factory := totalizeFactory s.factory }
      { p with decls := p.decls.map totDecl }) (hD : TotDefsIgnoreFresh s)
    (hO : ProgOpsOver (ProgFuncName { p with decls := p.decls.map totDecl })
      { p with decls := p.decls.map totDecl })
    (hCov : s.identPrefixesTrusted = Bool.true →
      ({ p with decls := p.decls.map totDecl } : Program).identPrefixesCovered = Bool.true)
    (hM : ProcModelsExpand (totalizeFactory s.factory) { p with decls := p.decls.map totDecl })
    (hTy : TypedOverState { s with factory := totalizeFactory s.factory }
      { p with decls := p.decls.map totDecl }) :
    Inv moreFns .totalized { s with factory := totalizeFactory s.factory }
      { p with decls := p.decls.map totDecl } := by
  obtain ⟨hB, ⟨hK, hKB⟩, hSA, -, hMono, ⟨hPF, -, hsig, hfa, hall, hpao⟩, hcfg, hnc, hPoly, -, -,
    -, hPD, -⟩ := hinv
  have hsig' : ProgSigTypeArgs { p with decls := p.decls.map totDecl } := fun d hd f hf => by
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    exact hsig d₀ hd₀ f₀ hf₀
  obtain ⟨hSB, hTB⟩ := builtins_of_kept hK
  have hK' := startFactoryKept_tot hK
  have hcore := core_kept hK' rfl
  have htw : ∀ ds : List Decl, ∀ wf ∈ seqFuncs,
      (runtimeFactoryOf (totalizeFactory s.factory) ds)[wf.func.name.name]? = some wf.func :=
    fun ds => seqFuncs_kept fun n f hf =>
      runtimeFactoryOf_extends _ ds _ _ (hcore n f hf (core_name_mem hf))
  have hnocfg : ∀ d ∈ p.decls, ∀ q md, d = .proc q md → ∀ g o, q.body ≠ .cfg g o := by
    rintro d hd q md rfl
    exact hR.noCfg q md hd
  refine ⟨⟨wpBase_tot hB hK hR hD hCov, hM⟩, ⟨hK', startFactoryBounded_tot hKB⟩,
    ⟨?_, fun q' md ss' opq hq' hb e he o ho => ?_⟩,
    monoBodiesTyped_tot hR hMono, ⟨programFuncsWF_tot hPF hSB hTB, hO, hsig',
      progFuncAnnotsGround_tot hfa, seqTotalize_opsOverAll (fun q md hq => hR.noCfg q md hq)
        hall, seqTotalize_procAnnotsOver (fun q md hq => hR.noCfg q md hq) hpao⟩, ?_, ?_,
    polyBodiesTyped_tot hR hPoly, hP, hC, ?_, hTy⟩
  · obtain ⟨hann, -⟩ := hSA
    simp only [ProgramFact.holds, Program.allExprs, List.all_eq_true, Bool.and_eq_true] at hann ⊢
    intro d hd
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    obtain ⟨h₁, h₂⟩ := hann d₀ hd₀
    rw [statements_totDecl (hnocfg d₀ hd₀), ownExprs_totDecl (hnocfg d₀ hd₀)]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [totalize_eq, fullyAnnotated_tot]
      exact h₁ y hy
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [totalize_eq, fullyAnnotated_tot]
      exact h₂ y hy
  · obtain ⟨q, hq, rfl⟩ := proc_mem_tot hq'
    obtain ⟨ss, hb₀, -, hex⟩ := procExprs_tot (hR.noCfg q md hq) hb
    rw [hex] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    show ((runtimeFactoryOf (totalizeFactory s.factory)
      (({ p with decls := p.decls.map totDecl } : Program).declsBeforeProcedure
        (totProc q).header.name.name))[o.name]?).isSome
    rw [declsBefore_tot, totProc_header]
    refine getOps_totalize_declared (htw _) (fun o ho => ?_) o ho
    rw [← FactoryG.mem_iff_getElem?_isSome, runtimeFactoryOf_mem_tot,
      FactoryG.mem_iff_getElem?_isSome]
    exact hSA.2 q md ss opq hq hb₀ e₀ he₀ o ho
  · simp only [ProgramFact.holds, Program.allStructured, List.all_eq_true] at hcfg ⊢
    intro d hd
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    cases d₀ with
    | proc q md =>
      have hq := totProc_eq (hR.noCfg q md hd₀)
      simp only [totDecl, Decl.isStructuredOrNonProc, hq]
      rcases h : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
      · simp [Procedure.mapExprs, h, Imperative.Body.isCfg, Except.isOk, Except.toBool]
      · exact absurd h (hR.noCfg q md hd₀ g o)
      · simp [Procedure.mapExprs, h, Imperative.Body.isCfg, Except.isOk, Except.toBool]
    | _ => rfl
  · simp only [ProgramFact.holds, Program.allStatements, List.all_eq_true] at hnc ⊢
    intro d hd
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    cases d₀ with
    | proc q md =>
      have hpt := procTot_of_mem hR hd₀
      simp only [totDecl, Decl.allStatements, Imperative.Body.allStatements]
      rcases hpt.body with ⟨ss, ss', o, -, hb', hr, -⟩ | ⟨-, hb'⟩
      · simp only [hb', Imperative.Body.statements]
        exact (BlockTot.noCalls hr).2
      · simp only [hb', Imperative.Body.statements]
        exact Block.allSubstmts_nil _
    | _ => exact Block.allSubstmts_nil _
  · intro i d' hi hk e' he' o ho
    rw [List.getElem?_map] at hi
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hi
    rw [ownExprs_totDecl (hnocfg d (List.mem_of_getElem? hd))] at he'
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he'
    show ((runtimeFactoryOf (totalizeFactory s.factory)
      ((p.decls.map totDecl).take i))[o.name]?).isSome
    rw [← List.map_take]
    refine getOps_totalize_declared (htw _) (fun o ho => ?_) o ho
    rw [← FactoryG.mem_iff_getElem?_isSome, runtimeFactoryOf_mem_tot,
      FactoryG.mem_iff_getElem?_isSome]
    exact hPD i d hd ((totDecl_kind_name d).1 ▸ hk) e₀ he₀ o ho

/-- **Totalization keeps what `genOpaqueTypeParams` reads of the polymorphic procedures**: from
    every state and program in the invariant of `.callFree`, the totalized program in the
    totalized state has its polymorphic bodies typed by the type checker's rules, with what
    Simplify needs at every instance (`PolyReady`). -/
@[expose] def SeqTotalizePolyReadyPreserved : Prop :=
  ∀ (moreFns : Lambda.Factory CoreLParams) (s : Transform.CoreTransformState) (p : Program),
    Inv moreFns .callFree s p →
      PolyReady { s with factory := totalizeFactory s.factory }
        { p with decls := p.decls.map totDecl }

/-- **Totalization keeps the facts of type checking** (extra fact): from every state and program
    in the invariant of `.callFree`, the totalized program in the totalized state has the facts
    of the type-checked program carried to `.totalized` (`CheckedToTotalized`). Totalization
    rewrites the expressions of every declaration and the functions of the state's factory. -/
@[expose] def SeqTotalizeCheckedKept : Prop :=
  ∀ (moreFns : Lambda.Factory CoreLParams) (s : Transform.CoreTransformState) (p : Program),
    Inv moreFns .callFree s p →
      CheckedToTotalized { s with factory := totalizeFactory s.factory }
        { p with decls := p.decls.map totDecl }

end Core.Specification.Analysis.WPPipeline
