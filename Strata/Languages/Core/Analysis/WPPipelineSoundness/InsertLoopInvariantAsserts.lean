/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.Transform.CoreTransform
import all Strata.Transform.LoopElim
import all Strata.Languages.Core.MarkerLabels
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Procedure
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.Program
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.Languages.Core.Expressions
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.DL.Lambda.LTy
import all Strata.Util.ListMap
import all Strata.Languages.Core.Factory
import all Strata.Transform.Passive.Program
import all Strata.Transform.WP.WPCoreProgram
import all Strata.Transform.SeqTotalize
import all Strata.Transform.Passive.CoreTyped
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Imperative.BigStep.Adequacy
import all Strata.DL.Imperative.BigStep.Sem
import all Strata.DL.Imperative.CmdSemantics
import all Strata.DL.Imperative.Logic.TraceInterpProps
import all Strata.DL.Imperative.Logic.TraceRelationsProps
import all Strata.DL.Imperative.StmtProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprCtorsInProps
import all Strata.DL.Lambda.LExprEval
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Preconditions
import all Strata.DL.Util.StringGenProps
import all Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.DatatypeFnsApartKept
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryRestrict
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.FactorySwap
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransport
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.ProcedureWiseLift
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.StateFnsLocalFacts
import all Strata.Languages.Core.CoreGen
import all Strata.Languages.Core.CoreGenProps
import all Strata.Languages.Core.ExpressionsProps
import all Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import all Strata.Languages.Core.NameMangling
import all Strata.Languages.Core.NameSets
import all Strata.Languages.Core.NameSetsProps
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.StatementCollectExprs
import all Strata.Languages.Core.StatementProps
import all Strata.Languages.Core.StmtExtendCallBridgeProps
import all Strata.Transform.CloseLemmaTypeVars
import all Strata.Transform.ContextualRewrite
import all Strata.Transform.CoreTransformProps
import all Strata.Transform.DeadDefElimProps
import all Strata.Transform.GenOpaqueTypeParams
import all Strata.Transform.LoopElimCoreProps
import all Strata.Transform.LoopElimProps
import all Strata.Transform.MonomorphizeFunctionsProps
import all Strata.Transform.Passive.CoreProgram
import all Strata.Transform.Passive.Typed
import all Strata.Transform.Passive.WellTyped
import all Strata.Transform.PrecondElim
import all Strata.Util.ListUtilsProps
import all Strata.Util.NameProofs
public import Strata.DL.Lambda.DenoteEval.LExprDenoteAscription
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.AssertNoCFGBodies
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.BodyRewrite
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixUnreserved
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizePolyReady
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.UnreservedGate
public import Strata.Languages.Core.FactoryProps
public import Strata.Transform.Passive.CoreProgramProps
public import Strata.Transform.PhaseTransportBodies
public import Strata.Transform.SimplifyCorrect
public import Strata.Transform.WP.WPOutOps
public import Strata.Util.StateMProps

/-! # Names of a contract under type instantiation

Mapping types over expressions, commands, statements and contracts keeps the names they
mention, so an instance of a procedure whose contract mentions no name a selection `N` picks
has a contract that mentions none (`contractNamesAvoid_instantiateTypes`).

Key theorem: `contractNamesAvoid_instantiateTypes`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.InsertLoopPhase
open Core.Specification.Analysis.WPPipeline.InsertLoopPhaseFacts

open Core Imperative Lambda Core.Logic Imperative.InsertLoopInvAsserts
open _root_.Core.Specification.Analysis.WPPipeline.LoopElim (KeepsGF)

variable {mp : String}

/-! ## Names under type substitution -/

/-- Mapping the type annotations of an expression keeps the names it reads. -/
private theorem exprNames_map (φ : LMonoTy → LMonoTy) (e : Expression.Expr) :
    HasFvars.getFvars (P := Expression) (mapExprTys φ e) = HasFvars.getFvars (P := Expression) e ∧
    (HasFvars.getTypedFvars (P := Expression) (mapExprTys φ e)).map Prod.fst =
      (HasFvars.getTypedFvars (P := Expression) e).map Prod.fst := by
  refine ⟨getVars_replaceUserProvidedType e φ, ?_⟩
  simp only [HasFvars.getTypedFvars, Expression.typedFvars, mapExprTys]
  rw [LExpr.freeVars_replaceUserProvidedType]
  generalize LExpr.freeVars e = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, _ | τ⟩ := p
    · simpa using ih
    · simpa using ih

/-- Mapping the type annotations of expressions keeps them avoiding the names `N` selects. -/
private theorem exprsNamesAvoid_map {N : Expression.Ident → Bool} (φ : LMonoTy → LMonoTy)
    {es : List Expression.Expr} (h : exprsNamesAvoid N es) :
    exprsNamesAvoid N (es.map (mapExprTys φ)) := fun e he => by
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
  have ⟨h₁, h₂⟩ := exprNames_map φ e₀
  unfold NamesAvoid
  rw [h₁, h₂]
  exact h e₀ he₀

/-- A variable without annotation carries no type to map. -/
private theorem mapExprTys_mkFvar (φ : LMonoTy → LMonoTy) (x : Expression.Ident) :
    mapExprTys φ (HasFvar.mkFvar (P := Expression) x) = HasFvar.mkFvar (P := Expression) x := by
  simp [HasFvar.mkFvar, mapExprTys]

/-- Mapping the type annotations of call arguments maps the expressions passed for the
    callee's inputs. -/
private theorem getInputExprs_map (φ : LMonoTy → LMonoTy) (args : List (CallArg Expression)) :
    Calls.getInputExprs (args.map (CallArg.mapInput (mapExprTys φ))) =
      (Calls.getInputExprs args).map (mapExprTys φ) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    cases a <;>
      simp only [List.map_cons, Calls.getInputExprs, CallArg.mapInput, List.filterMap_cons]
        at ih ⊢ <;> simp [ih, mapExprTys_mkFvar]

/-- Mapping the type annotations of call arguments keeps the variables they write. -/
private theorem getLhs_map (φ : LMonoTy → LMonoTy) (args : List (CallArg Expression)) :
    CallArg.getLhs (args.map (CallArg.mapInput (mapExprTys φ))) = CallArg.getLhs args := by
  induction args with
  | nil => rfl
  | cons a args ih => cases a <;> simp_all [CallArg.getLhs, CallArg.mapInput]

/-- Mapping the type annotations of a choice keeps the names it reads. -/
private theorem guardNames_map (φ : LMonoTy → LMonoTy) (g : ExprOrNondet Expression) :
    (g.map (mapExprTys φ)).getVars = g.getVars ∧
      (g.map (mapExprTys φ)).getTypedVars.map Prod.fst = g.getTypedVars.map Prod.fst := by
  cases g with
  | nondet => exact ⟨rfl, rfl⟩
  | det e => exact exprNames_map φ e

/-- Mapping the type annotations of a command keeps it avoiding the names `N` selects. -/
private theorem cmdNamesAvoid_map {N : Expression.Ident → Bool} (φ : LMonoTy → LMonoTy)
    {c : Command} (h : cmdNamesAvoid N c) : cmdNamesAvoid N (mapCmdTys φ c) := by
  unfold cmdNamesAvoid at h ⊢
  rcases c with ((⟨x, ty, e, md⟩ | ⟨x, e, md⟩ | ⟨_ | _ | _, l, e, md⟩) |
    ⟨pn, ta, args, md⟩)
  · have ⟨h₁, h₂⟩ := guardNames_map φ e
    simp only [mapCmdTys, mapCmdWith, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
      HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars, HasVarsImp.definedVars,
      CmdExt.definedVars, Cmd.definedVars, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars,
      Cmd.getTypedVars, h₁, h₂] at h ⊢
    exact h
  · have ⟨h₁, h₂⟩ := guardNames_map φ e
    simp only [mapCmdTys, mapCmdWith, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
      HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars, HasVarsImp.definedVars,
      CmdExt.definedVars, Cmd.definedVars, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars,
      Cmd.getTypedVars, h₁, h₂] at h ⊢
    exact h
  all_goals try
    (have ⟨h₁, h₂⟩ := exprNames_map φ e
     simp only [mapCmdTys, mapCmdWith, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
      HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars, HasVarsImp.definedVars,
      CmdExt.definedVars, Cmd.definedVars, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars,
      Cmd.getTypedVars, h₁, h₂] at h ⊢
     exact h)
  have hr : ((Calls.getInputExprs args).map (mapExprTys φ)).flatMap
      (HasFvars.getFvars (P := Expression)) =
      (Calls.getInputExprs args).flatMap (HasFvars.getFvars (P := Expression)) := by
    simp only [List.flatMap_map, fun e => (exprNames_map φ e).1]
  have ht : (((Calls.getInputExprs args).map (mapExprTys φ)).flatMap
      (HasFvars.getTypedFvars (P := Expression))).map Prod.fst =
      ((Calls.getInputExprs args).flatMap (HasFvars.getTypedFvars (P := Expression))).map
        Prod.fst := by
    simp only [List.flatMap_map, List.map_flatMap, fun e => (exprNames_map φ e).2]
  simp only [mapCmdTys, mapCmdWith, HasVarsImp.readVars, CmdExt.readVars,
    HasVarsImp.modifiedVars, CmdExt.modifiedVars, HasVarsImp.definedVars, CmdExt.definedVars,
    HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, getInputExprs_map, getLhs_map, hr,
    ht] at h ⊢
  exact h

mutual
/-- Mapping the type annotations of a statement keeps it avoiding the names `N` selects. -/
private theorem stmtNamesAvoid_map {N : Expression.Ident → Bool} (φ : LMonoTy → LMonoTy) :
    ∀ (s : Statement), stmtNamesAvoid N s → stmtNamesAvoid N (mapStmtTys φ s)
  | .cmd _, h => by rw [mapStmtTys_cmd]; exact cmdNamesAvoid_map φ h
  | .block _ ss _, h => by rw [mapStmtTys_block]; exact blockNamesAvoid_map φ ss h
  | .ite g tss ess _, h => by
    rw [mapStmtTys_ite]
    have ⟨h₁, h₂⟩ := guardNames_map φ g
    refine ⟨?_, blockNamesAvoid_map φ tss h.2.1, blockNamesAvoid_map φ ess h.2.2⟩
    have hg : guardNamesAvoid N g := h.1
    unfold guardNamesAvoid at hg ⊢
    rw [h₁, h₂]
    exact hg
  | .loop g m inv body _, h => by
    rw [mapStmtTys_loop]
    have ⟨h₁, h₂⟩ := guardNames_map φ g
    refine ⟨?_, ?_, blockNamesAvoid_map φ body h.2.2⟩
    · have hg : guardNamesAvoid N g := h.1
      unfold guardNamesAvoid at hg ⊢
      rw [h₁, h₂]
      exact hg
    · have h' := exprsNamesAvoid_map φ h.2.1
      cases m <;> simpa [Function.comp_def] using h'
  | .exit _ _, h => by rw [mapStmtTys_exit]; exact h

/-- Mapping the type annotations of a statement list keeps it avoiding the names `N`
    selects. -/
private theorem blockNamesAvoid_map {N : Expression.Ident → Bool} (φ : LMonoTy → LMonoTy) :
    ∀ (ss : Statements), blockNamesAvoid N ss → blockNamesAvoid N (mapStmtsTys φ ss)
  | [], h => by rw [mapStmtsTys_nil]; exact h
  | s :: ss, h => by
    rw [mapStmtsTys_cons]
    exact ⟨stmtNamesAvoid_map φ s h.1, blockNamesAvoid_map φ ss h.2⟩
end

/-- Mapping the types of a signature keeps its names. -/
private theorem keys_mapTys (φ : LMonoTy → LMonoTy) (l : List (Identifier Unit × LMonoTy)) :
    ListMap.keys (l.map fun p => (p.fst, φ p.snd)) = ListMap.keys l := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (p.1 :: ·) ih

/-- Mapping the types of a signature keeps the first components of its entries. -/
private theorem fst_mapTys (φ : LMonoTy → LMonoTy) (l : List (Identifier Unit × LMonoTy)) :
    (l.map (fun p => (p.fst, φ p.snd))).map Prod.fst = l.map Prod.fst := by
  simp [List.map_map, Function.comp_def]

/-- Mapping the types of the signatures keeps the names of the in-out parameters. -/
private theorem inoutKeys_mapTys (φ : LMonoTy → LMonoTy)
    (ins outs : List (Identifier Unit × LMonoTy)) :
    ListMap.keys ((ins.map (fun p => (p.fst, φ p.snd))).filter
      (fun x => (ListMap.keys (outs.map (fun p => (p.fst, φ p.snd)))).contains x.1)) =
    ListMap.keys (ins.filter (fun x => (ListMap.keys outs).contains x.1)) := by
  rw [keys_mapTys φ outs, List.filter_map, keys_mapTys]
  rfl

/-- Mapping the expressions of contract clauses maps the list of their expressions. -/
private theorem checkExprs_map (φ : LMonoTy → LMonoTy)
    (l : List (CoreLabel × Procedure.Check)) :
    (l.map fun p => (p.1, { p.2 with expr := mapExprTys φ p.2.expr })).map (·.2.expr) =
      (l.map (·.2.expr)).map (mapExprTys φ) := by
  simp [List.map_map, Function.comp_def]

/-- Mapping the types of a procedure keeps its contract avoiding the names `N` selects. -/
private theorem contractNamesAvoid_mapTys {N : Expression.Ident → Bool} (φ : LMonoTy → LMonoTy)
    (ta : List TyIdentifier) {q : Core.Procedure} (h : ContractNamesAvoid N q) :
    ContractNamesAvoid N (q.mapTys φ ta) := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨?_, ?_⟩
  · have he : contractEntryNames (q.mapTys φ ta) = contractEntryNames q := by
      simp only [contractEntryNames, Procedure.mapTys, Procedure.Header.getInoutParams,
        Core.getInoutParams, ListMap.toList]
      erw [inoutKeys_mapTys, fst_mapTys, fst_mapTys]
    rw [he]
    exact h₁
  · have h := exprsNamesAvoid_map φ h₂
    rw [List.map_append] at h
    simp only [Procedure.mapTys, ListMap.toList]
    erw [checkExprs_map, checkExprs_map]
    exact h

/-- An instance of a procedure whose contract avoids the names `N` selects has a contract that
    avoids them. -/
theorem contractNamesAvoid_instantiateTypes {N : Expression.Ident → Bool}
    {q qi : Core.Procedure} {tys : List Expression.Ty} (hi : q.instantiateTypes tys = some qi)
    (h : ContractNamesAvoid N q) : ContractNamesAvoid N qi := by
  unfold Core.Procedure.instantiateTypes at hi
  repeat' split at hi
  all_goals first
    | (cases hi; exact h)
    | cases hi
    | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hi; exact contractNamesAvoid_mapTys _ _ h)

end Core.Specification.Analysis.WPPipeline.InsertLoopPhase

end -- public section
