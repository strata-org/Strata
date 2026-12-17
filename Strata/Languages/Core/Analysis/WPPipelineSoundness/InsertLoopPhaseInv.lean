/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopChecked
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopChecked
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopSimplifyReady
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAsserts
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAssertsPhase
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.PrecondElimGate
import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopPrefixes
import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopCondsSimplifyOK
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypedOverStatePhases
import Strata.Languages.Core.Analysis.WPPipelineSoundness.GroundAnnotsFacts
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyRuntime
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.Transform.InsertLoopInvariantAssertsProps
import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.Transform.Simplify
import all Strata.Transform.CoreTransform
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import Strata.Languages.Core.StatementCollectExprs

/-! # The phase inserting loop checks meets its obligation

The phase rewrites procedure bodies only and keeps the state's factory. No name of its input
starts with the snapshot prefix it chooses (`snapshotPrefix_unreserved`), so the checks it adds
keep the bodies typed, defined before use and annotated, and keep the facts of type checking the
totalized segment carries (`insertLoopCheckedKept_of_unreserved`). So every run from a
totalized state and program ends in a totalized one (`insertLoopPhase_inv`), and the phase meets
its obligation (`insertLoopInvariantAsserts_holds`).

Key theorems: `insertLoopPhase_inv`, `insertLoopInvariantAsserts_holds`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.InsertLoopPhase
open Core.Specification.Analysis.WPPipeline.InsertLoopPhaseFacts

open Core Imperative Lambda Imperative.InsertLoopInvAsserts Core.Logic
open _root_.Core.Specification.Analysis.WPPipeline.PrecondElim (extendBlock extendBlock_of_not_mem)

open _root_.Core.Specification.Analysis.WPPipeline.LoopElim (KeepsGF) in
/-- **A run of the phase inserting loop checks from a totalized state and program ends in a
    totalized one** (`Inv .totalized`): the phase rewrites procedure bodies only, keeps the
    state's factory, and adds checks over a snapshot prefix no name of its input starts with. -/
theorem insertLoopPhase_inv {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p')
    (hI : Inv Lambda.FactoryG.default .totalized s p) :
    Inv Lambda.FactoryG.default .totalized s' p' := by
  have hX := snapshotPrefix_unreserved p
  have hpoly := insertLoop_polyReady_of_loopFacts
    (insertLoopLoopExprsOK_of_condsTyped fun _ _ _ h => h.2.2.2.2.2.2.2.2.2.1.loopCondsTyped)
    insertLoopLoopReadsKept_holds h hI hX hI.2.2.2.2.2.2.2.2.2.1.polyBodiesIntKnown
  have hCK := insertLoopCheckedKept_of_unreserved hI h hX
  have hMs := hI.2.2.2.2.2.2.2.2.2.1.measuresTyped
  have hrec := insertLoop_prefixesRecorded h hI.1.prefixesRecorded hI.1.genWF
  have hTy := insertLoopInvariantAsserts_typedOverState hI h
  obtain ⟨hb, ⟨hsk, hsb⟩, hsa, hmb, hfw, hcfg, hnc, hpb, hpr⟩ := hI
  have hrel := insertLoopPhase_rel h hb.genWF
  generalize InsertLoopInvAsserts.chosenPrefix p = mp at hrel hX
  have hF := insertLoopPhase_factory h
  have hrt := BodyRewrite.bodyRewrite_runtimeFactory hrel s.factory
  have hdf : ∀ n, ((runtimeFactoryOf s.factory (p.declsBeforeProcedure n))["Bool.Not"]?).isSome
      = Bool.true ∧ ((runtimeFactoryOf s.factory (p.declsBeforeProcedure n))["Int.Lt"]?).isSome
      = Bool.true := fun n =>
    ⟨runtimeFactoryOf_isSome.2 (.inl (LoopElim.boolNotInFactory_of_startFactoryKept hsk)),
      runtimeFactoryOf_isSome.2 (.inl (intLtInFactory hsk))⟩
  have hnil : ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs = [] →
      q.instantiateTypes [] = some q := fun q _ _ hq => by
    simp [Core.Procedure.instantiateTypes, hq]
  have hΓ : ∀ (q : Core.Procedure), ContractNamesAvoid (insertLoopReservedOf mp) q →
      ∀ x ty, Imperative.WP.Tys.get? q.paramTys x = some ty →
        insertLoopReservedOf mp x = Bool.false :=
    fun q hq x ty hx => hq.1 x (mem_contractEntryNames hx)
  have hdecl : ∀ {q' md'}, Decl.proc q' md' ∈ p'.decls →
      (∃ q ss ss' o, Decl.proc q md' ∈ p.decls ∧ q.body = .structured ss o ∧ BlockRel mp [] ss ss' ∧
        q' = { q with body := .structured ss' o }) ∨ Decl.proc q' md' ∈ p.decls := fun hq' => by
    obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hbq, hr, he⟩ | ⟨-, rfl⟩⟩ :=
      BodyRewrite.bodyRewrite_decl hrel hq'
    · cases he
      exact .inl ⟨q, ss, ss', o, hd, hbq, hr, rfl⟩
    · exact .inr hd
  refine ⟨⟨BodyRewrite.bodyRewrite_wpBaseT hrel hF hrec hb.toBase
      (insertLoopPhase_genWF h hb.genWF) ?spec ?frames ?defUse,
      BodyRewrite.bodyRewrite_modelsExpand hrel hF hb.modelsExpand⟩, ?skf,
    ⟨BodyRewrite.bodyRewrite_allExprs hrel (fun ss ss' hr hs e he =>
      blockRel_exprs (P := fun e => e.fullyAnnotated = Bool.true)
        (LoopElim.fullyAnnotated_not) fullyAnnotated_lb fullyAnnotated_dec hr hs e he) hsa.1,
      ?ops⟩,
    ?mono, ?funcs, BodyRewrite.bodyRewrite_noCFGBodies hrel hcfg,
    BodyRewrite.bodyRewrite_allStatements hrel (fun _ _ hr hs => blockRel_noCalls hr hs)
      (fun _ _ h => h) hnc, ?poly, hpoly,
      hCK, insertLoop_propOpsDeclared h hb.genWF hpr.2.2.1, hTy⟩
  case spec =>
    intro q md ss ss' o tys qi' hq hbq hr hi
    obtain ⟨S, qi, hqi, -, rfl⟩ := instantiateTypes_of_blockRel' hbq hr hi
    exact ⟨qi, hqi, rfl⟩
  case frames =>
    intro q' md' hq' v hv
    obtain ⟨q, ss, ss', o, hd, hbq, hr, rfl⟩ | hd := hdecl hq'
    · obtain ⟨h₁, h₂⟩ := Core.InsertLoopInvAsserts.BlockRel.vars hr
      have hs := hb.framesOK q md' hd v (hbq ▸ h₁ v hv)
      exact List.mem_append.2 ((List.mem_append.1 (hbq ▸ hs :)).imp_right (h₂ v))
    · exact hb.framesOK q' md' hd v hv
  case defUse =>
    intro q' md' hq' tys qi' body opq hi hb'
    rw [hF, hrt]
    obtain ⟨q, ss, ss', o, hd, hbq, hr, rfl⟩ | hd := hdecl hq'
    · obtain ⟨S, qi, hqi, hqb, rfl⟩ := instantiateTypes_of_blockRel' hbq hr hi
      obtain ⟨rfl, rfl⟩ : mapStmtsTys (LMonoTy.subst S) ss' = body ∧ o = opq := by
        simpa using hb'
      obtain ⟨D, hD⟩ := hb.bodiesDefUse q md' hd tys qi _ o hqi hqb
      obtain ⟨hcav, hbav⟩ := hX.1 q md' hd
      exact ⟨_, defUse_contractWrapped (q := qi) (blockRel_mapStmtsTys S hr)
        (NondetElimPhase.blockNamesAvoid_contractWrapped (q := qi)
          (contractNamesAvoid_instantiateTypes hqi hcav) (blockNamesAvoid_map _ ss (hbav ss o hbq)))
        (hdf _).1 (hdf _).2 hD⟩
    · exact hb.bodiesDefUse q' md' hd tys qi' body opq hi hb'
  case skf => exact startFactoryFacts_of_factory_eq hF ⟨hsk, hsb⟩
  case ops =>
    intro q' md' body opq hq' hb' e he ob hob
    rw [hF, hrt]
    obtain ⟨q, ss, ss', o, hd, hbq, hr, rfl⟩ | hd := hdecl hq'
    · obtain ⟨rfl, rfl⟩ : ss' = body ∧ o = opq := by simpa using hb'
      have hs := hsa.2 q md' ss o hd hbq
      rw [BodyRewrite.allExprs_eq_blockExprs] at hs he
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · exact blockRel_exprs (P := fun e => ∀ o ∈ Lambda.LExpr.getOps e,
          ((runtimeFactoryOf s.factory
            (p.declsBeforeProcedure q.header.name.name))[o.name]?).isSome = Bool.true)
          (fun g hg o ho => (Core.not_getOps g o ho).elim (hg o) fun h => h ▸ (hdf _).1)
          (fun n o ho => (Core.not_getOps _ o ho).elim (fun ho =>
            (Core.lt_getOps _ _ o ho).elim (fun h => by
              simp [LawfulHasFvar.getOps_mkTypedFvar] at h) fun h => h.elim
              (fun h => by
                simp [HasInt.zero, LExpr.intConst, HasOps.getOps] at h)
              fun h => h ▸ (hdf _).2) fun h => h ▸ (hdf _).1)
          (fun n me hme o ho => (Core.lt_getOps _ _ o ho).elim (hme o) fun h => h.elim
            (fun h => by simp [LawfulHasFvar.getOps_mkTypedFvar] at h)
            fun h => h ▸ (hdf _).2)
          hr (fun e h' => hs e (List.mem_append_left _ (List.mem_append_left _ h'))) e he ob hob
      · exact hs e (List.mem_append_left _ (List.mem_append_right _ he)) ob hob
      · exact hs e (List.mem_append_right _ he) ob hob
    · exact hsa.2 q' md' body opq hd hb' e he ob hob
  case mono =>
    intro q' md' body opq hq' hta hb'
    obtain ⟨q, ss, ss', o, hd, hbq, hr, rfl⟩ | hd := hdecl hq'
    · obtain ⟨rfl, rfl⟩ : ss' = body ∧ o = opq := by simpa using hb'
      have hw := hmb q md' ss o hd hta hbq
      obtain ⟨hcav, hbav⟩ := hX.1 q md' hd
      by_cases hu : WP.isObligationUnit q = Bool.true
      · rwa [eq_of_obligationUnit hbq hr hu,
          show { q with body := .structured ss o } = q by cases q; cases hbq; rfl]
      · simp only [hu, Bool.false_eq_true, ite_false] at hw
        obtain ⟨D, hD⟩ := hb.bodiesDefUse q md' hd [] q ss o (hnil q md' hd hta) hbq
        have hav := NondetElimPhase.blockNamesAvoid_contractWrapped hcav (hbav ss o hbq)
        have hD' := (block_defUse_congr _ _ (fun x => D x && !insertLoopReservedOf mp x) _
          (fun x hx => by simp [hx]) hav).trans hD
        have hw' := wellTyped_contractWrapped hr hav
          (hMs q md' hd [] q (hnil q md' hd hta) (fun _ h => nomatch h) ss o hbq) (hΓ q hcav)
          (fun x hx => by simp_all) (hdf _).1 (hdf _).2 hD' hw
        split <;> first | exact hw' | exact ⟨_, hw'⟩
    · exact hmb q' md' body opq hd hta hb'
  case funcs =>
    have he := BodyRewrite.bodyRewrite_eraseBody hrel
    have hsub : ∀ {Q : Function → Prop}, (∀ d ∈ p.decls, ∀ f ∈ d.funcs, Q f) →
        ∀ d ∈ p'.decls, ∀ f ∈ d.funcs, Q f := fun hq d hd f hf =>
      (funcs_of_eraseBody he hd).elim fun d₀ ⟨hd₀, hfd⟩ => hq d₀ hd₀ f (hfd ▸ hf)
    refine ⟨fun d hd f hf => ?_, (insertLoop_opsOverAll hb.genWF h hfw.2.1).own, hsub hfw.2.2.1,
      hsub hfw.2.2.2.1, ⟨insertLoop_opsOverAll hb.genWF h hfw.2.2.2.2.1,
        insertLoop_procAnnotsOver hb.genWF h hfw.2.2.2.2.2⟩⟩
    rw [hF, runtimeFactoryOf_all_of_eraseBody he]
    exact hsub hfw.1 d hd f hf
  case poly =>
    intro q' md' hq' hta tys qi' hi hg body opq hb'
    obtain ⟨q, ss, ss', o, hd, hbq, hr, rfl⟩ | hd := hdecl hq'
    · obtain ⟨S, qi, hqi, hqb, rfl⟩ := instantiateTypes_of_blockRel' hbq hr hi
      obtain ⟨rfl, rfl⟩ : mapStmtsTys (LMonoTy.subst S) ss' = body ∧ o = opq := by
        simpa using hb'
      have hw := hpb q md' hd hta tys qi hqi hg _ o hqb
      obtain ⟨hcav, hbav⟩ := hX.1 q md' hd
      have hcav' := contractNamesAvoid_instantiateTypes hqi hcav
      obtain ⟨D, hD⟩ := hb.bodiesDefUse q md' hd tys qi _ o hqi hqb
      have hav := NondetElimPhase.blockNamesAvoid_contractWrapped hcav'
        (blockNamesAvoid_map (LMonoTy.subst S) ss (hbav ss o hbq))
      have hD' := (block_defUse_congr _ _ (fun x => D x && !insertLoopReservedOf mp x) _
        (fun x hx => by simp [hx]) hav).trans hD
      exact wellTyped_contractWrapped (q := qi) (blockRel_mapStmtsTys S hr) hav
        (hMs q md' hd tys qi hqi hg _ o hqb) (hΓ qi hcav') (fun x hx => by simp_all)
        (hdf _).1 (hdf _).2 hD' hw
    · exact hpb q' md' hd hta tys qi' hi hg body opq hb'

/-- **`insertLoopInvariantAsserts` meets its obligation** (`InsertLoopInvariantAssertsSound`): it
    carries specifications back to the entry with each name (`insertLoop_routesSpecs`) and ends
    every run from a totalized state and program in a totalized one (`insertLoopPhase_inv`). -/
theorem insertLoopInvariantAsserts_holds : InsertLoopInvariantAssertsSound :=
  ⟨insertLoop_routesSpecs _, fun _ _ _ _ hI h => insertLoopPhase_inv h hI⟩

end Core.Specification.Analysis.WPPipeline.InsertLoopPhase

end -- public section
