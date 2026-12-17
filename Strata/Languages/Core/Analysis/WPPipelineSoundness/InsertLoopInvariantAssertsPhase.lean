/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.InstWellFormedSemanticsEval
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAsserts
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAsserts
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeRun
import Strata.Languages.Core.NameSetsProps
import Strata.Languages.Core.StatementCollectExprs
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NondetElim
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecordedDef
public import Strata.Transform.InsertLoopInvariantAssertsProps
import Strata.Transform.InsertLoopInvariantAssertsCoreProps
import Strata.Languages.Core.StatementProps
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
import Strata.Languages.Core.ProgramFactProps
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TyVarFreeOut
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
import Strata.DL.Lambda.LExprEvalFuelProps
import Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.LTy
import all Strata.Util.ListMap
import all Strata.Languages.Core.Factory
import all Strata.Transform.Passive.Program
import all Strata.Transform.WP.WPCoreProgram
import Strata.DL.Lambda.FactoryProps
import all Strata.Transform.SeqTotalize
import Strata.Languages.Core.ExpressionsProps
import all Strata.Transform.Passive.CoreTyped
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixUnreserved
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixNames

/-! # The phase inserting loop invariant checks in the wp soundness proof

The phase numbers the measure snapshot variables it introduces by loop numbers drawn from the
state's generator apart from a set of taken numbers. The snapshot prefix `mp` is one no internal
name of the program starts with (`InsertLoopInvAsserts.chosenPrefix`), so no name of the program
starts with it (`ProgramNamesUnreserved` over `insertLoopReservedOf mp`,
`snapshotPrefix_unreserved`).

A run of the phase is a run of `Core.insertLoopInvariantAsserts` at some taken numbers
(`insertLoopPhase_run_taken`); it keeps the state's factory and a well-formed generator
(`insertLoopPhase_factory`, `insertLoopPhase_genWF`), and replaces each structured body `ss` by a
body `ss'` with `BlockRel mp [] ss ss'` (`insertLoopPhase_rel`). Substituting types commutes with
the relation (`blockRel_mapStmtsTys`), so an instance of a rewritten procedure has the instance's
body with its checks inserted (`instantiateTypes_of_blockRel`), and mapping types keeps the names
a body and a contract mention (`blockNamesAvoid_map`, `contractNamesAvoid_instantiateTypes`).

The specification part follows from the lifting of procedure-wise phases with a shifted gate
(`procedureWiseLift_holds`): the contract triple of an instance's body after the rewrite at
the gate without the snapshot prefix gives the source's at every gate
(`insertLoopChecks_contract_anyGate`, `insertLoopPhase_procedureWise`; `insertLoop_routesSpecs`).

For the facts of `Base` after the phase (kept by `BodyRewrite.bodyRewrite_wpBaseT`), the checked
bodies modify nothing new (`InsertLoopInvAsserts.BlockRel.vars`), stay call-free
(`blockRel_noCalls`) and def-use well formed from names without the snapshot prefix
(`defUse_contractWrapped`, the factory having `Bool.Not` and `Int.Lt`). Their expressions keep a
property negation and the measure checks keep (`blockRel_exprs`), so the phase keeps `ProgOpsOver`
and `ProgProcAnnotsOver`
(`insertLoop_procAnnotsOver`) and `PropOpsDeclared` (`insertLoop_propOpsDeclared`), and their
contract-wrapped forms stay well typed (`wellTyped_contractWrapped`) when every measure is an
integer expression.

Key theorems: `insertLoop_routesSpecs`, `insertLoopPhase_procedureWise`,
`insertLoopPhase_run_taken`, `insertLoopPhase_rel`, `insertLoopPhase_factory`,
`insertLoopPhase_genWF`, `blockRel_mapStmtsTys`, `instantiateTypes_of_blockRel`,
`defUse_contractWrapped`, `wellTyped_contractWrapped`, `insertLoop_procAnnotsOver`,
`insertLoop_propOpsDeclared`, `initTypesMono_of_blockRel`, `insertLoopReserved_measureIdent`,
`instantiateTypes_of_blockRel'`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.InsertLoopPhase
open Core.Specification.Analysis.WPPipeline.InsertLoopPhaseFacts

open Core Imperative Lambda Core.Logic Imperative.InsertLoopInvAsserts
open _root_.Core.Specification.Analysis.WPPipeline.LoopElim (KeepsGF rel₂_mem)

variable {mp : String}

/-! ## The run of the phase -/

/-- A run of the phase is a run of `Core.insertLoopInvariantAsserts`, at some set of taken loop
    numbers, from a state with the generator and the factory of the first, whose output has the
    declarations of the phase's output. -/
theorem insertLoopPhase_run_taken {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p') :
    ∃ c p₀ taken s₀, insertLoopInvariantAsserts p taken (InsertLoopInvAsserts.chosenPrefix p) s₀ =
      (.ok (c, p₀), s') ∧
      s₀.genState = s.genState ∧ s₀.factory = s.factory ∧ p'.decls = p₀.decls := by
  obtain ⟨c, h⟩ := h
  have hT : insertLoopInvariantAssertsPipelinePhase.transform p = Transform.withClaimedPrefixes
      "insertLoopInvariantAsserts" [] p (fun _ => do
        rejectMarkerLabels "the insertion of loop invariant checks" insertLoopInvAssumePrefix p
        insertLoopInvariantAsserts p (InsertLoopInvAsserts.avoidedLoopNums p.internalNames
            (InsertLoopInvAsserts.chosenPrefix p) p)
          (InsertLoopInvAsserts.chosenPrefix p))
      (recorded := fun changed _ => if changed then
        [InsertLoopInvAsserts.chosenPrefix p, insertLoopInvAssumePrefix] else []) := rfl
  rw [hT] at h
  obtain ⟨-, s₀, p₀, h₀, hg, hf, hd⟩ := LoopElim.withClaimedPrefixes_run_gf h
  refine ⟨c, p₀,
      InsertLoopInvAsserts.avoidedLoopNums p.internalNames (InsertLoopInvAsserts.chosenPrefix p) p,
      s₀, ?_, hg, hf, hd⟩
  revert h₀
  simp only [rejectMarkerLabels]
  split
  · nofun
  · simp [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, pure,
      ExceptT.pure, StateT.pure]

/-- Inserting the checks of one loop, its number apart from `taken`, keeps a property that drawing
    a name keeps. -/
private theorem KeepsGF.insertInvariantAsserts
    {J : CoreGenState → Lambda.Factory CoreLParams → Prop}
    (hJ : ∀ γ F, J γ F → J (CoreGenState.gen ⟨"loop", ()⟩ γ).2 F) (taken : Std.HashSet String)
    (s : Statement) : KeepsGF J (Core.insertInvariantAsserts mp taken s) := by
  unfold Core.insertInvariantAsserts
  repeat (first
    | exact KeepsGF.pure _
    | exact KeepsGF.throw _
    | exact KeepsGF.genLoopNumAvoiding taken hJ
    | exact KeepsGF.incrementStat _ _
    | (refine KeepsGF.bind ?_ fun _ => ?_)
    | split)

/-- `Core.insertLoopInvariantAsserts` keeps a property that drawing a name keeps. -/
private theorem KeepsGF.insertLoopInvariantAsserts
    {J : CoreGenState → Lambda.Factory CoreLParams → Prop}
    (hJ : ∀ γ F, J γ F → J (CoreGenState.gen ⟨"loop", ()⟩ γ).2 F)
    (p : Program) (taken : Std.HashSet String) :
    KeepsGF J (Core.insertLoopInvariantAsserts p taken mp) := by
  unfold Core.insertLoopInvariantAsserts Transform.runProgramUntil Transform.runProgramUntilTyped
  dsimp only
  repeat (first
    | exact KeepsGF.pure _
    | (refine KeepsGF.forIn (fun _ _ => ?_) _ _)
    | (refine KeepsGF.bind (KeepsGF.runProgramTyped
        (fun _ => KeepsGF.insertInvariantAsserts hJ taken) _ _ ?_ ?_) fun _ => ?_)
    | split
    | (refine KeepsGF.bind ?_ fun _ => ?_)
    | dsimp only
    | (intro _ h; cases h; exact fun _ _ => KeepsGF.pure _))
  all_goals first
    | exact KeepsGF.pure _
    | (split <;> split <;> exact KeepsGF.pure _)
    | (intro _ h; cases h; done)

/-- A run of the phase keeps the state's factory. -/
theorem insertLoopPhase_factory {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p') : s'.factory = s.factory :=
  have ⟨_, _, _, s₀, h₀, _, hf, _⟩ := insertLoopPhase_run_taken h
  KeepsGF.insertLoopInvariantAsserts (J := fun _ F => F = s.factory) (fun _ _ h => h) p _ s₀ _ s'
    hf h₀

/-- A run of the phase from a well-formed generator state ends in one. -/
theorem insertLoopPhase_genWF {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p') (hs : s.genState.WF) :
    s'.genState.WF :=
  have ⟨_, _, _, s₀, h₀, hg, _, _⟩ := insertLoopPhase_run_taken h
  KeepsGF.insertLoopInvariantAsserts (J := fun γ _ => γ.WF)
    (fun γ _ h => (CoreGenState.WFMono γ _ _ _ rfl h).1) p _ s₀ _ s' (hg ▸ hs) h₀

/-- **A run of the phase from a well-formed generator state** replaces each structured body
    `ss` by a body `ss'` with the checks of its loops inserted under the snapshot prefix the phase
    chooses (`BlockRel (InsertLoopInvAsserts.chosenPrefix p) [] ss ss'`), keeping every other
    declaration. -/
theorem insertLoopPhase_rel {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p') (hs : s.genState.WF) :
    List.Rel₂ (Core.Decl.BodyRel (BlockRel (InsertLoopInvAsserts.chosenPrefix p) [])) p.decls
        p'.decls := by
  obtain ⟨c, p₀, _, s₀, h₀, hg, -, hd⟩ := insertLoopPhase_run_taken h
  rw [hd]
  exact (Core.InsertLoopInvAsserts.insertLoopInvariantAsserts_blockRel (hg ▸ hs) h₀).1

/-! ## Instances of a rewritten procedure -/

/-- The integer comparison operator, annotated with its ground type. -/
private theorem intLt_opExpr_eq : (Lambda.intLtFunc (T := CoreLParams)).opExpr =
    .op default ⟨"Int.Lt", ()⟩ (some (LMonoTy.arrow .int (LMonoTy.arrow .int .bool))) := rfl

/-- Mapping over an indexed map composes the functions. -/
private theorem map_mapIdx {α β γ : Type} (f : β → γ) (g : Nat → α → β) (l : List α) :
    (l.mapIdx g).map f = l.mapIdx fun i a => f (g i a) :=
  (List.mapIdx_eq_iff.2 fun i => by simp [List.getElem?_map, Function.comp_def]).symm

/-- An indexed map over a map composes the functions. -/
private theorem mapIdx_map {α β γ : Type} (h : α → γ) (g : Nat → γ → β) (l : List α) :
    (l.map h).mapIdx g = l.mapIdx fun i a => g i (h a) :=
  List.mapIdx_eq_iff.2 fun i => by simp [List.getElem?_map, Function.comp_def]

/-- Substituting types in the checked form of a loop gives the checked form of the loop with its
    guard, measure, invariants and checked body substituted. -/
private theorem mapStmtsTys_invChecked (S : Subst) (n : String) (g : ExprOrNondet Expression)
    (m : Option Expression.Expr) (inv : List (String × Expression.Expr)) (body : Statements)
    (md : MetaData Expression) :
    mapStmtsTys (LMonoTy.subst S) (Stmt.invChecked mp n g m inv body md) =
      Stmt.invChecked mp n (g.map (mapExprTys (LMonoTy.subst S) ·))
        (m.map (mapExprTys (LMonoTy.subst S) ·))
        (inv.map fun (l, e) => (l, mapExprTys (LMonoTy.subst S) e))
        (mapStmtsTys (LMonoTy.subst S) body) md := by
  have hint : mapLTyTys (LMonoTy.subst S) (HasInt.intTy (P := Expression)) =
      HasInt.intTy (P := Expression) := congrArg (LTy.forAll []) (LMonoTy.subst_ground _ _ rfl)
  have hzero : mapExprTys (LMonoTy.subst S) (HasInt.zero (P := Expression)) =
      HasInt.zero (P := Expression) := by
    simp [HasInt.zero, LExpr.intConst, mapExprTys]
  cases g <;> cases m <;>
    simp [Core.mapStmtsTys_eq_map, Stmt.invChecked, entryAsserts, entryAssumes,
      exitAssumes, loopBody, midAssumes, maintainAsserts, measurePre, measurePost,
      map_mapIdx, mapIdx_map, mapStmtTys_cmd, mapStmtTys_loop, mapCmdTys_assert, mapCmdTys_assume,
      mapCmdTys_init, HasPassiveCmds.assert, HasPassiveCmds.assume, HasInit.init,
      Core.mapExprTys_subst_not, Core.mapExprTys_subst_lt, Core.mapExprTys_subst_mkTypedFvar_int,
      ExprOrNondet.map, hint, hzero]

/-- The measure snapshot of a loop depends only on whether the loop has a measure. -/
private theorem measureVars_map (n : String) (f : Expression.Expr → Expression.Expr)
    (m : Option Expression.Expr) :
    measureVars mp (P := Expression) n (m.map f) = measureVars mp n m := by
  cases m <;> rfl

mutual
/-- Substituting types in a statement and in the statement with its loops' checks inserted keeps
    the second the first with its loops' checks inserted. -/
private theorem stmtRel_mapStmtTys (S : Subst) {E : List Expression.Ident} {s : Statement}
    {ss : Statements} : StmtRel mp E s ss →
    StmtRel mp E (mapStmtTys (LMonoTy.subst S) s) (mapStmtsTys (LMonoTy.subst S) ss)
  | .cmd => by rw [mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_cmd]; exact .cmd
  | .exit => by rw [mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_exit]; exact .exit
  | .block h => by
    rw [mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_block, mapStmtTys_block]
    exact .block (blockRel_mapStmtsTys S h)
  | .ite ht he => by
    rw [mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_ite, mapStmtTys_ite]
    exact .ite (blockRel_mapStmtsTys S ht) (blockRel_mapStmtsTys S he)
  | .loopBare h => by
    rw [mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_loop, mapStmtTys_loop]
    exact .loopBare (blockRel_mapStmtsTys S h)
  | .loop n hx hb => by
    rw [mapStmtTys_loop, mapStmtsTys_invChecked]
    exact .loop n (by rwa [measureVars_map])
      (by rw [measureVars_map]; exact blockRel_mapStmtsTys S hb)

/-- Substituting types in a statement list and in the list with its loops' checks inserted
    keeps the second the first with its loops' checks inserted. -/
theorem blockRel_mapStmtsTys (S : Subst) {E : List Expression.Ident} {ss ss' : Statements} :
    BlockRel mp E ss ss' →
    BlockRel mp E (mapStmtsTys (LMonoTy.subst S) ss) (mapStmtsTys (LMonoTy.subst S) ss')
  | .nil => by rw [mapStmtsTys_nil]; exact .nil
  | .cons hs hr => by
    rw [mapStmtsTys_cons, Core.mapStmtsTys_eq_map _ (_ ++ _), List.map_append,
      ← Core.mapStmtsTys_eq_map, ← Core.mapStmtsTys_eq_map]
    exact .cons (stmtRel_mapStmtTys S hs) (blockRel_mapStmtsTys S hr)
end

mutual
/-- A statement with its loops' checks inserted declares every `init` type the statement
    does. -/
private theorem stmtRel_initTypes_sub {E : List Expression.Ident} {s : Statement}
    {ss : Statements} : StmtRel mp E s ss → ∀ ty ∈ Stmt.initTypes s, ty ∈ Block.initTypes ss
  | .cmd, _, h | .exit, _, h => by simpa [Block.initTypes] using h
  | .block hb, ty, h | .loopBare hb, ty, h => by
    simpa [Block.initTypes, Stmt.initTypes] using blockRel_initTypes_sub hb ty h
  | .ite ht he, ty, h => by
    simp only [Stmt.initTypes, List.mem_append] at h
    simpa [Block.initTypes, Stmt.initTypes] using
      h.imp (blockRel_initTypes_sub ht ty) (blockRel_initTypes_sub he ty)
  | .loop _ _ hb, ty, h => by
    simp only [Stmt.initTypes] at h
    simp [Stmt.invChecked, loopBody, Block.initTypes_append, Block.initTypes, Stmt.initTypes,
      blockRel_initTypes_sub hb ty h]

/-- A list with its loops' checks inserted declares every `init` type the list does. -/
private theorem blockRel_initTypes_sub {E : List Expression.Ident} {ss ss' : Statements} :
    BlockRel mp E ss ss' → ∀ ty ∈ Block.initTypes ss, ty ∈ Block.initTypes ss'
  | .nil, _, h => h
  | .cons hs hr, ty, h => by
    rw [Block.initTypes_append, List.mem_append]
    simp only [Block.initTypes, List.mem_append] at h
    exact h.imp (stmtRel_initTypes_sub hs ty) (blockRel_initTypes_sub hr ty)
end

/-- Inserting the checks of a body's loops keeps whether every type it declares is a
    monotype. -/
theorem initTypesMono_of_blockRel {q : Core.Procedure} {ss ss' : Statements} {o : Bool}
    (hb : q.body = .structured ss o) (hr : BlockRel mp [] ss ss') :
    Core.Procedure.initTypesMono { q with body := .structured ss' o } = q.initTypesMono := by
  simp only [Procedure.initTypesMono, hb]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun h ty hty => h ty (blockRel_initTypes_sub hr ty hty), fun h ty hty =>
    (hr.defs.2.2 ty hty).elim (h ty) fun he => he ▸ rfl⟩

/-- An instance of a procedure whose body has its loops' checks inserted is the instance of the
    procedure with its body's loops' checks inserted: both bodies are the original ones with the
    instance's type substitution applied. -/
theorem instantiateTypes_of_blockRel {q : Core.Procedure} {ss ss' : Statements} {o : Bool}
    (hb : q.body = .structured ss o) (hr : BlockRel mp [] ss ss')
    {tys : List Expression.Ty} {qi : Core.Procedure} (hi : q.instantiateTypes tys = some qi) :
    ∃ S, qi.body = .structured (mapStmtsTys (LMonoTy.subst S) ss) o ∧
      Core.Procedure.instantiateTypes { q with body := .structured ss' o } tys =
        some { qi with body := .structured (mapStmtsTys (LMonoTy.subst S) ss') o } := by
  have hm := initTypesMono_of_blockRel hb hr
  unfold Core.Procedure.instantiateTypes at hi ⊢
  simp only [hm]
  split at hi <;> rename_i ha
  · split at hi <;> cases hi
    rename_i ht
    refine ⟨Subst.empty, ?_, ?_⟩ <;> rw [Statements.mapStmtsTys_subst_empty]
    · exact hb
    · simp [ha, ht]
  · split at hi <;> rename_i hl
    · cases hi
    split at hi <;> rename_i hmono
    · cases hi
    obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.1 hi
    refine ⟨Strata.Util.HMaps.ofScopes [q.header.typeArgs.zip ms],
      by simp [Procedure.mapTys, hb], ?_⟩
    simp only [ha, hl, hmono, hms, ite_false, Bool.false_eq_true, Option.map_some]
    rfl

/-! ## Calls of the checked bodies -/

/-- A statement list each of whose statements is a base command contains no call. -/
private theorem noCalls_baseCmds : ∀ l : Statements, (∀ s ∈ l, ∃ c, s = Stmt.cmd (CmdExt.cmd c)) →
    Block.allSubstmts Statement.isNotCall l = Bool.true
  | [], _ => Block.allSubstmts_nil _
  | s :: l, h => by
    obtain ⟨c, rfl⟩ := h s List.mem_cons_self
    rw [Block.allSubstmts_cons, Stmt.allSubstmts_cmd,
      noCalls_baseCmds l fun s hs => h s (List.mem_cons_of_mem _ hs)]
    rfl

mutual
/-- Inserting the checks of a call-free statement's loops keeps it call-free. -/
private theorem stmtRel_noCalls {E : List Expression.Ident} {s : Statement} {ss : Statements} :
    StmtRel mp E s ss → Stmt.allSubstmts Statement.isNotCall s = Bool.true →
      Block.allSubstmts Statement.isNotCall ss = Bool.true
  | .cmd, h | .exit, h => by simp [Block.allSubstmts_cons, h, Block.allSubstmts_nil]
  | .block hb, h | .loopBare hb, h => by
    simp only [Stmt.allSubstmts_block, Stmt.allSubstmts_loop, Bool.and_eq_true] at h
    simp [Block.allSubstmts_cons, Stmt.allSubstmts_block, Stmt.allSubstmts_loop,
      blockRel_noCalls hb h.2, Block.allSubstmts_nil, Statement.isNotCall]
  | .ite ht he, h => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at h
    simp [Block.allSubstmts_cons, Stmt.allSubstmts_ite, blockRel_noCalls ht h.2.1,
      blockRel_noCalls he h.2.2, Block.allSubstmts_nil, Statement.isNotCall]
  | .loop (g := g) (m := m) (inv := inv) (md := md) n _ hb, h => by
    rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at h
    unfold Stmt.invChecked loopBody
    simp only [Block.allSubstmts_append, Block.allSubstmts_cons, Block.allSubstmts_nil,
      Stmt.allSubstmts_loop, blockRel_noCalls hb h.2, Bool.and_true]
    rw [noCalls_baseCmds (entryAsserts n inv md), noCalls_baseCmds (entryAssumes n inv md),
      noCalls_baseCmds (midAssumes n inv md), noCalls_baseCmds (maintainAsserts n inv md),
      noCalls_baseCmds (exitAssumes n g inv md), noCalls_baseCmds (measurePre mp n m md),
      noCalls_baseCmds (measurePost mp n m md)]
    · rfl
    all_goals first
      | (intro s hs; cases m <;> simp only [measurePost, List.mem_cons, List.not_mem_nil,
            or_false, measurePre, CmdExt.hasInit_eq] at hs <;>
          (try rcases hs with rfl | rfl) <;> (try subst hs) <;> exact ⟨_, rfl⟩)
      | (intro s hs
         simp only [entryAsserts, entryAssumes, midAssumes, maintainAsserts, exitAssumes,
           List.mem_append, List.mem_mapIdx] at hs
         rcases hs with ⟨i, _, rfl⟩ | hs
         · exact ⟨_, rfl⟩
         · cases g <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;>
             (try subst hs) <;> exact ⟨_, rfl⟩)
      | (intro s hs
         simp only [entryAsserts, entryAssumes, midAssumes, maintainAsserts, List.mem_mapIdx] at hs
         exact hs.elim fun _ ⟨_, h⟩ => ⟨_, h.symm⟩)

/-- Inserting the checks of a call-free list's loops keeps it call-free. -/
private theorem blockRel_noCalls {E : List Expression.Ident} {ss ss' : Statements} :
    BlockRel mp E ss ss' → Block.allSubstmts Statement.isNotCall ss = Bool.true →
      Block.allSubstmts Statement.isNotCall ss' = Bool.true
  | .nil, h => h
  | .cons hs hr, h => by
    rw [Block.allSubstmts_cons, Bool.and_eq_true] at h
    rw [Block.allSubstmts_append, stmtRel_noCalls hs h.1, blockRel_noCalls hr h.2]
    rfl
end

/-! ## Contracts carried back -/

/-- The snapshot prefix the phase chooses in `p` starts with `InsertLoopInvAsserts.measurePrefix`.
-/
private theorem snapshotPrefix_extends (p : Program) :
    InsertLoopInvAsserts.measurePrefix.toList <+: (InsertLoopInvAsserts.chosenPrefix p).toList :=
  Program.freshPrefix_prefix p _

/-- **No name of a program starts with the snapshot prefix the phase chooses in it**
    (`InsertLoopInvAsserts.chosenPrefix`): the prefix is fresh for the program's internal
    names. -/
theorem snapshotPrefix_unreserved (p : Program) :
    ProgramNamesUnreserved (insertLoopReservedOf (InsertLoopInvAsserts.chosenPrefix p)) p :=
  programNamesUnreserved_freshPrefix (B := InsertLoopInvAsserts.measurePrefix)
    (by decide) fun q hq => by
      simp only [InsertLoopInvAsserts.prefixesReserved, List.mem_singleton] at hq
      exact hq ▸ List.prefix_refl _

/-- **The phase inserting loop checks rewrites each procedure on its own**, the contract triple
    of every instance at the gate without the snapshot prefixes giving the source's at every gate
    (`ProcedureContractReflectedShift insertLoopGate`), on a call-free program with structured
    bodies, from a well-formed generator state. -/
theorem insertLoopPhase_procedureWise {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p') (hgen : s.genState.WF)
    (hnc : ProgramFact.noCalls.holds p) (hcfg : ProgramFact.noCFGBodies.holds p) :
    ProcedureWise (ProcedureContractReflectedShift insertLoopGate s.factory p p') p p' := by
  have hrel := insertLoopPhase_rel h hgen
  have hX := snapshotPrefix_unreserved p
  have hmp := snapshotPrefix_extends p
  generalize InsertLoopInvAsserts.chosenPrefix p = mp at hrel hX hmp
  have he := BodyRewrite.bodyRewrite_eraseBody hrel
  unfold ProcedureWise
  refine (rel₂_mem hrel).imp fun d d' ⟨hm, hr⟩ => ?_
  rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _
  case proc =>
    rcases hb : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _ <;> simp only [Core.Decl.BodyRel, hb] at hr
    · obtain ⟨ss', hr, rfl⟩ := hr
      refine ⟨rfl, rfl, fun tys qi hi => ?_⟩
      obtain ⟨S, hqb, hi'⟩ := instantiateTypes_of_blockRel hb hr hi
      refine ⟨_, hi', id, ?_⟩
      rw [hqb]
      refine ⟨_, rfl, fun params htr => ?_⟩
      obtain ⟨hcav, hbav⟩ := hX.1 q md hm
      have hnc₀ := ProgramFact.noCalls_of_program hnc hm hb
      rw [BodyRewrite.bodyRewrite_runtimeFactory hrel] at htr
      simp only [← LoopElim.axiomsBefore_eq_of_eraseBody he] at htr
      exact insertLoopChecks_contract_anyGate _ _ params hmp (blockRel_mapStmtsTys S hr)
        ((Core.noCalls_mapStmtsTys _ ss).trans hnc₀)
        ((Core.noCalls_mapStmtsTys _ ss').trans (blockRel_noCalls hr hnc₀))
        (blockNamesAvoid_map _ ss (hbav ss o hb)) (contractNamesAvoid_instantiateTypes hi hcav)
        (fun ρ ⟨hax, hstd⟩ => ⟨(axiomsBefore_dropEnv (fun d hd => hX.2 d
          (List.takeWhile_subset _ hd)) ρ).2 hax, hstd⟩) htr
    · have hq := List.all_eq_true.1 hcfg _ hm
      simp [Decl.isStructuredOrNonProc, hb, Body.isCfg, Body.getCfg, Except.isOk,
        Except.toBool] at hq
    · subst hr
      refine ⟨rfl, rfl, fun tys qi hi => ⟨qi, hi, id, ?_⟩⟩
      rw [LoopElim.instantiateTypes_abstract hb hi]
      trivial
  all_goals exact hr

/-- **The phase inserting loop checks carries specifications back to the entry with each
    name**, from programs the totalized segment admits. -/
theorem insertLoop_routesSpecs (moreFns : Lambda.Factory CoreLParams) :
    PhaseRoutesSpecsFrom (Inv moreFns .totalized) (fun _ _ => idRoute)
      (fun _ _ _ _ => True) insertLoopInvariantAssertsPipelinePhase :=
  procedureWiseLift_holds insertLoopGate _ _ fun _ _ _ _ hI h =>
    have ⟨hb, _, _, _, _, hcfg, hnc, _⟩ := hI
    ⟨insertLoopPhase_factory h, insertLoopPhase_procedureWise h hb.genWF hnc hcfg⟩

/-! ## Def-use well-formedness of the checked bodies -/

open Core.SeqTotalize (totalizeFactory_getElem? totLF) in
/-- A state keeping the totalized start factory has integer comparison in its factory. -/
private theorem intLtInFactory {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} (h : StartFactoryKept moreFns Bool.true Bool.false s) :
    (s.factory["Int.Lt"]?).isSome = Bool.true := by
  obtain ⟨F₀, hF₀, hk⟩ := h
  have hb : F₀["Int.Lt"]? = some (Lambda.intLtFunc (T := CoreLParams)).func := by
    rw [Lambda.FactoryG.getElem?_addFactory hF₀, coreFactory_intLt]
    rfl
  have hm : (Lambda.intLtFunc (T := CoreLParams)).func.name.name ∈ Core.Factory :=
    Lambda.FactoryG.getElem?_some_implies_mem coreFactory_intLt
  simp [hk _ (Lambda.intLtFunc (T := CoreLParams)).func
    (by simp only [ite_true]; rw [totalizeFactory_getElem?, hb]; simp [totLF, hm]) (.inl rfl)]

/-- The conditions the checks insert read, annotate and refer to nothing new but the snapshot
    variables and the operators `Bool.Not` and `Int.Lt`, which `df` declares. -/
private theorem checkExprFacts' {df : Expression.Ident → Bool}
    (hn : df ⟨"Bool.Not", ()⟩ = Bool.true) (hl : df ⟨"Int.Lt", ()⟩ = Bool.true) :
    CheckExprFacts mp (P := Expression) df := by
  have hmFv : ∀ (n : String) x, x ∈ HasFvars.getFvars
      (HasFvar.mkTypedFvar (P := Expression) (measureIdent mp n) HasInt.intTy) →
      x = measureIdent mp n := fun n x hx =>
    List.mem_singleton.1 (LawfulHasFvars.mkTypedFvar_getFvars _ _ hx)
  have hmTy : ∀ (n : String) p, p ∈ HasFvars.getTypedFvars
      (HasFvar.mkTypedFvar (P := Expression) (measureIdent mp n) HasInt.intTy) →
      p = (measureIdent mp n, HasInt.intTy) := fun n p hp =>
    List.mem_singleton.1 (LawfulHasFvars.mkTypedFvar_getTypedFvars _ _ hp)
  have hmOps : ∀ (n : String), HasOps.getOps
      (HasFvar.mkTypedFvar (P := Expression) (measureIdent mp n) HasInt.intTy) = [] :=
    fun _ => LawfulHasFvar.getOps_mkTypedFvar _ _
  refine ⟨Core.not_getFvars, fun g o ho => (Core.not_getOps g o ho).imp_right fun h =>
    (h ▸ hn : df o = _), Core.not_getTypedFvars, fun n x hx => ?_, fun n o ho => ?_,
    fun n p hp => ?_, fun n m x hx => ?_, fun n m o ho => ?_, fun n m p hp => ?_⟩
  · exact (Core.lt_getFvars _ _ x (Core.not_getFvars _ x hx)).elim (hmFv n x)
      fun h => by simp [HasInt.zero, LExpr.intConst, HasFvars.getFvars] at h
  · rcases Core.not_getOps _ o ho with h | h
    · exact ((Core.lt_getOps _ _ o h).resolve_left (by simp [hmOps])).elim
        (fun h => by simp [HasInt.zero, LExpr.intConst, HasOps.getOps] at h) (· ▸ hl)
    · exact h ▸ hn
  · exact (Core.lt_getTypedFvars _ _ p (Core.not_getTypedFvars _ p hp)).elim (hmTy n p)
      fun h => by
        simp [HasInt.zero, LExpr.intConst, HasFvars.getTypedFvars, Expression.typedFvars] at h
  · exact (Core.lt_getFvars _ _ x hx).imp_right (hmFv n x)
  · exact (Core.lt_getOps _ _ o ho).imp_right fun h => h.elim (absurd · (by simp [hmOps])) (· ▸ hl)
  · exact (Core.lt_getTypedFvars _ _ p hp).imp_right (hmTy n p)

/-- The input arguments of a call are among the expressions it passes for the callee's
    inputs. -/
private theorem getInArgs_sub : ∀ args : List (CallArg Expression),
    ∀ e ∈ CallArg.getInArgs args, e ∈ Calls.getInputExprs args
  | [], _, h => h
  | a :: args, e, h => by
    cases a <;> simp only [CallArg.getInArgs, Calls.getInputExprs, List.filterMap_cons,
      List.mem_cons] at h ⊢
    · exact h.imp_right (getInArgs_sub args e)
    · exact .inr (getInArgs_sub args e h)
    · exact getInArgs_sub args e h

/-- Every name a command mentions in its identifiers is one it reads, modifies or defines. -/
private theorem cmd_idents_sub (c : Command) : ∀ x ∈ Stmt.idents (Stmt.cmd (P := Expression) c),
      x ∈ HasVarsImp.readVars (P := Expression) c ++ HasVarsImp.modifiedVars (P := Expression) c
        ++ HasVarsImp.definedVars (P := Expression) c Bool.false := by
  intro x hx
  rcases c with ((⟨y, ty, _ | e, md⟩ | ⟨y, _ | e, md⟩ | ⟨(_ | _ | _), l, e, md⟩) |
    ⟨pn, ta, args, md⟩) <;>
    simp only [Stmt.idents, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
      ExprOrNondet.getVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars,
      HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, Expression.locUses_eq, Expression.locVars_eq,
      List.append_nil, List.nil_append] at hx ⊢
  all_goals first
    | exact hx
    | (rcases hx with hx | hx <;> simp [hx]; done)
    | (rcases hx with hx | hx
       · obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
         simp only [List.mem_flatMap.2 ⟨e, getInArgs_sub args e he, hx⟩, true_or]
       · simp only [hx, or_true])

mutual
/-- A statement mentioning no name `N` selects has no identifier `N` selects. -/
private theorem stmt_idents_avoid {N : Expression.Ident → Bool} :
    ∀ (s : Statement), stmtNamesAvoid N s → ∀ x ∈ Stmt.idents s, N x = Bool.false
  | .cmd c, hav, x, hx => hav x (List.mem_append_left _ (cmd_idents_sub c x hx))
  | .block _ ss _, hav, x, hx => block_idents_avoid ss hav x (by simpa [Stmt.idents] using hx)
  | .ite g tss ess _, hav, x, hx => by
    simp only [Stmt.idents, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hav.1 x (List.mem_append_left _ hx)
    · exact block_idents_avoid tss hav.2.1 x hx
    · exact block_idents_avoid ess hav.2.2 x hx
  | .loop g m inv body _, hav, x, hx => by
    simp only [Stmt.idents, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hav.1 x (List.mem_append_left _ hx)
    · cases m with
      | none => simp at hx
      | some me => exact hav.2.1 me (by simp) x (List.mem_append_left _ (by simpa using hx))
    · obtain ⟨lp, hlp, hx⟩ := List.mem_flatMap.1 hx
      exact hav.2.1 lp.2 (List.mem_append_right _ (List.mem_map_of_mem hlp)) x
        (List.mem_append_left _ hx)
    · exact block_idents_avoid body hav.2.2 x hx
  | .exit _ _, _, _, hx => by simp [Stmt.idents] at hx

/-- A statement list mentioning no name `N` selects has no identifier `N` selects. -/
private theorem block_idents_avoid {N : Expression.Ident → Bool} :
    ∀ (ss : Statements), blockNamesAvoid N ss → ∀ x ∈ Block.idents ss, N x = Bool.false
  | [], _, _, hx => by simp [Block.idents] at hx
  | s :: ss, hav, x, hx => by
    simp only [Block.idents, List.mem_append] at hx
    exact hx.elim (stmt_idents_avoid s hav.1 x) (block_idents_avoid ss hav.2 x)
end

/-- Inserting the checks of two lists' loops inserts those of their concatenation. -/
private theorem blockRel_append {E : List Expression.Ident} {a a' b b' : Statements} :
    BlockRel mp E a a' → BlockRel mp E b b' → BlockRel mp E (a ++ b) (a' ++ b')
  | .nil, hb => hb
  | .cons hs ha, hb => by rw [List.append_assoc]; exact .cons hs (blockRel_append ha hb)

/-- A list of commands is related to itself. -/
private theorem blockRel_cmds {E : List Expression.Ident} :
    ∀ cs : List Command, BlockRel mp E (cs.map Stmt.cmd) (cs.map Stmt.cmd)
  | [] => .nil
  | _ :: cs => .cons .cmd (blockRel_cmds cs)

/-- A measure snapshot variable is reserved by the loop checks. -/
theorem insertLoopReserved_measureIdent (n : String) :
    (insertLoopReservedOf mp) (measureIdent mp (P := Expression) n) = Bool.true := by
  simp [insertLoopReservedOf, prefixesReserved, Core.InsertLoopInvAsserts.measureIdent_reserved n]

/-- Inserting the checks of a body's loops inserts those of its contract-wrapped form. -/
private theorem blockRel_contractWrapped {q : Core.Procedure} {ss ss' : Statements}
    (h : BlockRel mp [] ss ss') : BlockRel mp [] (q.contractWrapped ss) (q.contractWrapped ss') :=
  blockRel_append (blockRel_append (blockRel_cmds _) h) (blockRel_cmds _)

/-- **Inserting the checks of a body's loops keeps its contract-wrapped form def-use well
    formed**, from the names defined at its entry without the snapshot-prefixed ones, when the
    wrapped body mentions no snapshot-prefixed name and the declared operators include `Bool.Not`
    and `Int.Lt`. -/
theorem defUse_contractWrapped {q : Core.Procedure} {ss ss' : Statements}
    {D df : Expression.Ident → Bool} (hr : BlockRel mp [] ss ss')
    (hav : blockNamesAvoid (insertLoopReservedOf mp) (q.contractWrapped ss))
    (hn : df ⟨"Bool.Not", ()⟩ = Bool.true) (hl : df ⟨"Int.Lt", ()⟩ = Bool.true)
    (hw : Block.defUseWellFormed D df (q.contractWrapped ss) = Bool.true) :
    Block.defUseWellFormed (fun x => D x && !insertLoopReservedOf mp x) df
      (q.contractWrapped ss') = Bool.true := by
  have hw' : Block.defUseWellFormed (fun x => D x && !insertLoopReservedOf mp x) df
      (q.contractWrapped ss) = Bool.true :=
    (block_defUse_congr df _ _ _ (fun x hx => by simp [hx]) hav).trans hw
  exact (blockRel_contractWrapped hr).defUseWellFormed
    (Res := fun x => insertLoopReservedOf mp x = Bool.true)
    insertLoopReserved_measureIdent (fun _ h => nomatch h)
    (fun x hx => by simp [block_idents_avoid _ hav x hx]) (fun x => by simp)
    (fun x hx => by simp_all) (checkExprFacts' hn hl) hw'

/-! ## Typing of the checked bodies -/

/-- An integer variable is an integer Core expression. -/
private theorem typed_intFvar (x : Expression.Ident) :
    Expression.Typed (HasFvar.mkTypedFvar (P := Expression) x HasInt.intTy) HasInt.intTy :=
  ⟨.int, rfl, by decide, fun z τz hz => by
    simp only [HasFvar.mkTypedFvar, LTy.toMonoType?, LExpr.freeVars_read_identifier,
      List.mem_singleton, Prod.mk.injEq] at hz
    exact ⟨.int, hz.2, by decide⟩, .read (by simp)⟩

/-- Zero is an integer Core expression. -/
private theorem typed_zero : Expression.Typed (HasInt.zero (P := Expression)) HasInt.intTy :=
  ⟨.int, rfl, by decide, fun _ _ h => by simp [HasInt.zero, LExpr.intConst] at h, .const rfl⟩

/-- The comparison of two integer Core expressions is a Boolean Core expression. -/
private theorem typed_lt {a b : Expression.Expr} (ha : Expression.Typed a HasInt.intTy)
    (hb : Expression.Typed b HasInt.intTy) :
    Expression.Typed (HasIntOps.lt (P := Expression) a b) HasBool.boolTy := by
  obtain ⟨τa, hτa, -, hfa, hta⟩ := ha
  obtain ⟨τb, hτb, -, hfb, htb⟩ := hb
  cases hτa
  cases hτb
  refine ⟨.bool, rfl, by decide, fun x τ? h => ?_, ?_⟩
  · simp only [HasIntOps.lt, intLt_opExpr_eq, LExpr.freeVars, List.nil_append, List.mem_append] at h
    exact h.elim (hfa x τ?) (hfb x τ?)
  · show LExpr.HasTypeA [] (LExpr.app coreLoc (LExpr.app coreLoc
      (Lambda.intLtFunc (T := CoreLParams)).opExpr a) b) _
    rw [intLt_opExpr_eq]
    exact .app (.app .op hta) htb

open NondetElimPhase (GroundTy)

/-- `Γ'` types every name without the snapshot prefix as `Γ` does. -/
private def AgreeOffL (mp : String) (Γ Γ' : VarTyping Expression) : Prop :=
  ∀ x, insertLoopReservedOf mp x = Bool.false → Γ' x = Γ x

/-- The right-hand-side, condition and nondeterministic-value facts of `Statements.WellTyped`
    of a statement list under `Γ`, every assignment writing a variable of a ground type. -/
private def TyL (Γ : VarTyping Expression) (ss : Statements) : Prop :=
  Block.rhsTyped Expression.Typed Γ ss ∧ Block.condsTyped Expression.Typed ss ∧
    Block.nondetGround GroundTy (fun _ => True) Γ ss

/-- The typing after a statement list, each statement adding its definitions. -/
private def extL (Γ : VarTyping Expression) : Statements → VarTyping Expression
  | [] => Γ
  | s :: ss => extL (Γ.extend (Stmt.typedDefinedVars s)) ss

/-- The empty statement list has the typing facts `TyL` under every typing. -/
private theorem tyL_nil (Γ : VarTyping Expression) : TyL Γ [] := ⟨trivial, trivial, trivial⟩

/-- A statement list `s :: ss` has the typing facts `TyL` under `Γ` exactly when `s` has them
    under `Γ` and `ss` has them under `Γ` extended by the definitions of `s`. -/
private theorem tyL_cons {Γ : VarTyping Expression} {s : Statement} {ss : Statements} :
    TyL Γ (s :: ss) ↔ (Stmt.rhsTyped Expression.Typed Γ s ∧ Stmt.condsTyped Expression.Typed s ∧
      Stmt.nondetGround GroundTy (fun _ => True) Γ s) ∧
      TyL (Γ.extend (Stmt.typedDefinedVars s)) ss := by
  simp only [TyL, Block.rhsTyped, Block.condsTyped, Block.nondetGround]
  exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ => ⟨⟨a, c, e⟩, b, d, f⟩,
    fun ⟨⟨a, c, e⟩, b, d, f⟩ => ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩⟩

/-- A statement list `a ++ b` has the typing facts `TyL` under `Γ` exactly when `a` has them
    under `Γ` and `b` has them under the typing after `a`. -/
private theorem tyL_append {Γ : VarTyping Expression} :
    ∀ {a b : Statements}, TyL Γ (a ++ b) ↔ TyL Γ a ∧ TyL (extL Γ a) b
  | [], _ => ⟨fun h => ⟨tyL_nil Γ, h⟩, fun h => h.2⟩
  | s :: a, b => by
    rw [List.cons_append, tyL_cons, tyL_cons, tyL_append]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩
/-- Every statement of `l` is an assertion or an assumption of a Boolean condition. -/
private def BoolChecks (l : Statements) : Prop :=
  ∀ s ∈ l, ∃ lbl e md, Expression.Typed e HasBool.boolTy ∧
    (s = .cmd (.cmd (.assert lbl e md)) ∨ s = .cmd (.cmd (.assume lbl e md)))

/-- Assertions and assumptions of Boolean conditions have the typing facts under every typing and
    leave it as it is. -/
private theorem tyL_passive {Γ : VarTyping Expression} :
    ∀ {l : Statements}, BoolChecks l → TyL Γ l ∧ extL Γ l = Γ
  | [], _ => ⟨tyL_nil Γ, rfl⟩
  | s :: l, h => by
    obtain ⟨lbl, e, md, he, rfl | rfl⟩ := h s List.mem_cons_self <;>
    · have ⟨h₁, h₂⟩ := tyL_passive (Γ := Γ) (l := l) fun s hs => h s (List.mem_cons_of_mem _ hs)
      exact ⟨tyL_cons.2 ⟨⟨trivial, he, trivial⟩, h₁⟩, h₂⟩

/-- An indexed list of assertions or of assumptions of the invariants of a loop is a list of
    Boolean checks when the invariants are Boolean. -/
private theorem boolChecks_mapIdx (inv : List (String × Expression.Expr))
    (hinv : ∀ lp ∈ inv, Expression.Typed lp.2 HasBool.boolTy)
    (f : Nat → String × Expression.Expr → Statement)
    (hf : ∀ i x, ∃ lbl md, f i x = .cmd (.cmd (.assert lbl x.2 md)) ∨
      f i x = .cmd (.cmd (.assume lbl x.2 md))) :
    BoolChecks (inv.mapIdx f) := fun s hs => by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hs
  obtain ⟨lbl, md, h⟩ := hf i inv[i]
  exact ⟨lbl, _, md, hinv _ (List.getElem_mem hi), h⟩

/-- The typing after a statement list `a ++ b` is the typing after `b`, starting from the typing
    after `a`. -/
private theorem extL_append (Γ : VarTyping Expression) :
    ∀ a b : Statements, extL Γ (a ++ b) = extL (extL Γ a) b
  | [], _ => rfl
  | s :: a, b => extL_append (Γ.extend (Stmt.typedDefinedVars s)) a b

/-- Extending a typing at a snapshot-prefixed name keeps it agreeing off the snapshot
    prefix. -/
private theorem agreeOffL_extend_reserved {Γ Γ' : VarTyping Expression} (h : AgreeOffL mp Γ Γ')
    {g : Expression.Ident} (hg : insertLoopReservedOf mp g = Bool.true) (ty : Expression.Ty) :
    AgreeOffL mp Γ (Γ'.extend [(g, ty)]) := fun x hx => by
  have hne : (g == x) = Bool.false := by
    cases hgx : (g == x)
    · rfl
    · rw [beq_iff_eq] at hgx; subst hgx; simp [hx] at hg
  simp [VarTyping.extend, hne, h x hx]

/-- Extending agreeing typings with the same definitions keeps them agreeing. -/
private theorem agreeOffL_extend {Γ Γ' : VarTyping Expression} (h : AgreeOffL mp Γ Γ')
    (d : List (Expression.Ident × Expression.Ty)) : AgreeOffL mp (Γ.extend d) (Γ'.extend d) :=
  fun x hx => VarTyping.extend_congr d (h x hx)

/-- A command mentioning no snapshot-prefixed name keeps its typing facts under a typing agreeing
    off the snapshot prefix. -/
private theorem tyL_cmd {Γ Γ' : VarTyping Expression} (hΓ : AgreeOffL mp Γ Γ') {c : Command}
    (hav : cmdNamesAvoid (insertLoopReservedOf mp) c) (h : TyL Γ [.cmd c]) : TyL Γ' [.cmd c] := by
  obtain ⟨⟨hr, -⟩, ⟨hc, -⟩, ⟨hn, -⟩⟩ := h
  have hmod : ∀ x ∈ HasVarsImp.modifiedVars (P := Expression) c, Γ' x = Γ x := fun x hx =>
    hΓ x (hav x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
  refine ⟨⟨?_, trivial⟩, ⟨hc, trivial⟩, ⟨?_, trivial⟩⟩
  · match c, hr, hmod with
    | .cmd (.set x (.det e) md), hr, hmod =>
      exact fun y hy => (hr y hy).imp fun _ ⟨hT, he⟩ => ⟨(hmod y hy).trans hT, he⟩
    | .cmd (.set _ .nondet _), _, _ => trivial
    | .cmd (.init _ _ (.det _) _), hr, _ => exact hr
    | .cmd (.init _ _ .nondet _), _, _ => trivial
    | .cmd (.assert ..), _, _ | .cmd (.assume ..), _, _ | .cmd (.cover ..), _, _
    | .call .., _, _ => trivial
  · rcases c with ((_ | ⟨x, rhs, md⟩ | _) | _)
    case cmd.set => exact ⟨hn.1, fun y hy hN => (hn.2 y hy hN).imp fun _ ⟨hT, hg⟩ =>
      ⟨(hmod y hy).trans hT, hg⟩⟩
    all_goals exact hn

/-- The checks of the measure of loop `n` before an iteration have the typing facts, for an
    integer measure, and add the snapshot variable at the integer type. -/
private theorem tyL_measurePre (Γ : VarTyping Expression) (n : String)
    (m : Option Expression.Expr) (md : MetaData Expression)
    (hm : ∀ me ∈ m.toList, Expression.Typed me HasInt.intTy) :
    TyL Γ (measurePre mp (C := Command) n m md) ∧
      AgreeOffL mp Γ (extL Γ (measurePre mp (C := Command) n m md)) := by
  cases m with
  | none => exact ⟨tyL_nil Γ, fun _ _ => rfl⟩
  | some me =>
    refine ⟨tyL_cons.2 ⟨⟨hm me (by simp), trivial, fun _ => trivial, fun _ => ⟨.int, rfl,
      by decide⟩⟩, tyL_cons.2 ⟨⟨trivial, LoopElim.Expression.Typed_not (typed_lt (typed_intFvar _)
      typed_zero), trivial⟩, tyL_nil _⟩⟩, ?_⟩
    exact agreeOffL_extend (agreeOffL_extend_reserved (fun _ _ => rfl)
      (insertLoopReserved_measureIdent n) _) []

/-- The check of the measure of loop `n` after an iteration has the typing facts, for an integer
    measure, and leaves the typing as it is. -/
private theorem tyL_measurePost (Γ : VarTyping Expression) (n : String)
    (m : Option Expression.Expr) (md : MetaData Expression)
    (hm : ∀ me ∈ m.toList, Expression.Typed me HasInt.intTy) :
    TyL Γ (measurePost mp (C := Command) n m md) := by
  cases m with
  | none => exact tyL_nil Γ
  | some me =>
    exact tyL_cons.2 ⟨⟨trivial, typed_lt (hm me (by simp)) (typed_intFvar _), trivial⟩, tyL_nil _⟩

/-- The checks of the invariants of a loop are Boolean checks when its invariants are
    Boolean. -/
private theorem boolChecks_inv (n : String) (inv : List (String × Expression.Expr))
    (md : MetaData Expression) (hinv : ∀ lp ∈ inv, Expression.Typed lp.2 HasBool.boolTy) :
    BoolChecks (entryAsserts (C := Command) n inv md) ∧
      BoolChecks (entryAssumes (C := Command) n inv md) ∧
      BoolChecks (midAssumes (C := Command) n inv md) ∧
      BoolChecks (maintainAsserts (C := Command) n inv md) :=
  ⟨boolChecks_mapIdx inv hinv _ fun _ _ => ⟨_, _, .inl rfl⟩,
    boolChecks_mapIdx inv hinv _ fun _ _ => ⟨_, _, .inr rfl⟩,
    boolChecks_mapIdx inv hinv _ fun _ _ => ⟨_, _, .inr rfl⟩,
    boolChecks_mapIdx inv hinv _ fun _ _ => ⟨_, _, .inl rfl⟩⟩

/-- The assumptions after a loop are Boolean checks when its invariants and its deterministic
    guard are Boolean. -/
private theorem boolChecks_exit (n : String) (g : ExprOrNondet Expression)
    (inv : List (String × Expression.Expr)) (md : MetaData Expression)
    (hinv : ∀ lp ∈ inv, Expression.Typed lp.2 HasBool.boolTy)
    (hg : ∀ e, g = .det e → Expression.Typed e HasBool.boolTy) :
    BoolChecks (exitAssumes (C := Command) n g inv md) := fun s hs => by
  rcases List.mem_append.1 hs with hs | hs
  · exact boolChecks_mapIdx inv hinv _ (fun _ _ => ⟨_, _, .inr rfl⟩) s hs
  · cases g with
    | nondet => simp at hs
    | det e =>
      rw [List.mem_singleton.1 hs]
      exact ⟨_, _, _, LoopElim.Expression.Typed_not (hg e rfl), .inr rfl⟩

mutual
/-- **Inserting the checks of a statement's loops keeps its typing facts**, under any typing
    agreeing off the snapshot prefix with the source's, when the statement mentions no
    snapshot-prefixed name and its measures are integer expressions; the typings after both agree
    off the snapshot prefix. -/
private theorem stmtRel_typed {E : List Expression.Ident} {s : Statement} {ss : Statements} :
    StmtRel mp E s ss → ∀ Γ Γ', AgreeOffL mp Γ Γ' → stmtNamesAvoid (insertLoopReservedOf mp) s →
      (∀ me ∈ Stmt.measures s, Expression.Typed me HasInt.intTy) → TyL Γ [s] →
      TyL Γ' ss ∧ AgreeOffL mp (Γ.extend (Stmt.typedDefinedVars s)) (extL Γ' ss)
  | .cmd, _, _, hΓ, hav, _, h => ⟨tyL_cmd hΓ hav h, agreeOffL_extend hΓ _⟩
  | .exit, _, _, hΓ, _, _, _ =>
    ⟨tyL_cons.2 ⟨⟨trivial, trivial, trivial⟩, tyL_nil _⟩, agreeOffL_extend hΓ _⟩
  | .block hb, Γ, Γ', hΓ, hav, hm, ⟨⟨hr, _⟩, ⟨hc, _⟩, ⟨hn, _⟩⟩ =>
    have h := blockRel_typed hb Γ Γ' hΓ hav hm ⟨hr, hc, hn⟩
    ⟨tyL_cons.2 ⟨⟨h.1, h.2.1, h.2.2⟩, tyL_nil _⟩, agreeOffL_extend hΓ _⟩
  | .ite ht he, Γ, Γ', hΓ, hav, hm, ⟨⟨⟨hg, hrt, hre⟩, _⟩, ⟨⟨hct, hce⟩, _⟩, ⟨⟨hnt, hne⟩, _⟩⟩ =>
    have h₁ := blockRel_typed ht Γ Γ' hΓ hav.2.1 (fun me h => hm me (List.mem_append_left _ h))
      ⟨hrt, hct, hnt⟩
    have h₂ := blockRel_typed he Γ Γ' hΓ hav.2.2 (fun me h => hm me (List.mem_append_right _ h))
      ⟨hre, hce, hne⟩
    ⟨tyL_cons.2 ⟨⟨⟨hg, h₁.1, h₂.1⟩, ⟨h₁.2.1, h₂.2.1⟩, ⟨h₁.2.2, h₂.2.2⟩⟩, tyL_nil _⟩,
      agreeOffL_extend hΓ _⟩
  | .loopBare hb, Γ, Γ', hΓ, hav, hm, ⟨⟨hr, _⟩, ⟨⟨hg, hi, hc⟩, _⟩, ⟨hn, _⟩⟩ =>
    have h := blockRel_typed hb Γ Γ' hΓ hav.2.2 hm ⟨hr, hc, hn⟩
    ⟨tyL_cons.2 ⟨⟨h.1, ⟨hg, hi, h.2.1⟩, h.2.2⟩, tyL_nil _⟩, agreeOffL_extend hΓ _⟩
  | .loop (g := g) (m := m) (inv := inv) (body' := body') (md := md) n _ hb, Γ, Γ', hΓ, hav, hm,
      ⟨⟨hr, _⟩, ⟨⟨hg, hinv, hc⟩, _⟩, ⟨hn, _⟩⟩ => by
    have hmm : ∀ me ∈ m.toList, Expression.Typed me HasInt.intTy :=
      fun me h => hm me (List.mem_append_left _ h)
    obtain ⟨hA, hB, hM, hX⟩ := boolChecks_inv n inv md hinv
    obtain ⟨hA, hA'⟩ := tyL_passive (Γ := Γ') hA
    obtain ⟨hB, hB'⟩ := tyL_passive (Γ := Γ') hB
    obtain ⟨hM, hM'⟩ := tyL_passive (Γ := Γ') hM
    obtain ⟨hE, hE'⟩ := tyL_passive (Γ := Γ')
      (boolChecks_exit n g inv md hinv fun e he => by subst he; exact hg)
    obtain ⟨hP, hP'⟩ := tyL_measurePre Γ' n m md hmm
    have hΓ'' : AgreeOffL mp Γ (extL Γ' (midAssumes (C := Command) n inv md ++
        measurePre mp (C := Command) n m md)) := by
      rw [extL_append, hM']
      exact fun x hx => (hP' x hx).trans (hΓ x hx)
    have hbody := blockRel_typed hb Γ _ hΓ'' hav.2.2
      (fun me h => hm me (List.mem_append_right _ h)) ⟨hr, hc, hn⟩
    obtain ⟨hX, hX'⟩ := tyL_passive (Γ := extL Γ' (midAssumes (C := Command) n inv md ++
      measurePre mp (C := Command) n m md ++ (body'))) hX
    obtain ⟨hl₁, hl₂, hl₃⟩ : TyL Γ' (loopBody mp n m inv body' md) := by
      unfold loopBody
      refine tyL_append.2 ⟨tyL_append.2 ⟨tyL_append.2 ⟨tyL_append.2 ⟨hM, ?_⟩, hbody⟩, hX⟩, ?_⟩
      · rwa [hM']
      · rw [extL_append, hX']
        exact tyL_measurePost _ n m md hmm
    unfold Stmt.invChecked
    refine ⟨?_, ?_⟩
    · refine tyL_append.2 ⟨tyL_append.2 ⟨tyL_append.2 ⟨hA, ?_⟩, ?_⟩, ?_⟩
      · rwa [hA']
      · rw [extL_append, hA', hB']
        exact tyL_cons.2 ⟨⟨hl₁, ⟨hg, nofun, hl₂⟩, hl₃⟩, tyL_nil _⟩
      · rwa [extL_append, extL_append, hA', hB']
    · rw [extL_append, extL_append, extL_append, hA', hB']
      show AgreeOffL mp Γ (extL Γ' (exitAssumes n g inv md))
      rwa [hE']

/-- **Inserting the checks of a list's loops keeps its typing facts**, under any typing agreeing
    off the snapshot prefix with the source's, when the list mentions no snapshot-prefixed name
    and its measures are integer expressions. -/
private theorem blockRel_typed {E : List Expression.Ident} {ss ss' : Statements} :
    BlockRel mp E ss ss' → ∀ Γ Γ', AgreeOffL mp Γ Γ' →
      blockNamesAvoid (insertLoopReservedOf mp) ss →
      (∀ me ∈ Block.measures ss, Expression.Typed me HasInt.intTy) → TyL Γ ss → TyL Γ' ss'
  | .nil, _, _, _, _, _, _ => tyL_nil _
  | .cons hs hr, Γ, Γ', hΓ, hav, hm, h =>
    have ⟨h₁, h₂⟩ := tyL_cons.1 h
    have ⟨h₁', hΓ₁⟩ := stmtRel_typed hs Γ Γ' hΓ hav.1
      (fun me h => hm me (List.mem_append_left _ h)) (tyL_cons.2 ⟨h₁, tyL_nil _⟩)
    tyL_append.2 ⟨h₁', blockRel_typed hr _ _ hΓ₁ hav.2
      (fun me h => hm me (List.mem_append_right _ h)) h₂⟩
end

/-- A list of commands has no measure. -/
private theorem measures_cmds : ∀ cs : List Command,
    Block.measures (cs.map (Stmt.cmd (P := Expression))) = []
  | [] => rfl
  | _ :: cs => by simp [Block.measures, Stmt.measures, measures_cmds cs]

/-- **Inserting the checks of a body's loops keeps its contract-wrapped form well typed**, under
    a typing of no snapshot-prefixed name, when the wrapped body mentions no snapshot-prefixed
    name, its measures are integer expressions, and it is def-use well formed from names without
    the snapshot prefix over operators including `Bool.Not` and `Int.Lt`. -/
theorem wellTyped_contractWrapped {q : Core.Procedure} {ss ss' : Statements}
    {Γ : VarTyping Expression} {D df : Expression.Ident → Bool} (hr : BlockRel mp [] ss ss')
    (hav : blockNamesAvoid (insertLoopReservedOf mp) (q.contractWrapped ss))
    (hm : ∀ me ∈ Block.measures ss, Expression.Typed me HasInt.intTy)
    (hΓ : ∀ x ty, Γ x = some ty → insertLoopReservedOf mp x = Bool.false)
    (hDR : ∀ x, D x = Bool.true → insertLoopReservedOf mp x = Bool.false)
    (hn : df ⟨"Bool.Not", ()⟩ = Bool.true) (hl : df ⟨"Int.Lt", ()⟩ = Bool.true)
    (hdu : Block.defUseWellFormed D df (q.contractWrapped ss) = Bool.true)
    (hw : Statements.WellTyped Γ (q.contractWrapped ss)) :
    Statements.WellTyped Γ (q.contractWrapped ss') := by
  obtain ⟨⟨hrt, hc, hf⟩, N, hng⟩ := hw
  have hm' : ∀ me ∈ Block.measures (q.contractWrapped ss), Expression.Typed me HasInt.intTy := by
    simpa only [Imperative.Procedure.contractWrapped, Block.measures_append, measures_cmds,
      List.nil_append, List.append_nil] using hm
  obtain ⟨hrt', hc', hng'⟩ := blockRel_typed (blockRel_contractWrapped hr) Γ Γ (fun _ _ => rfl)
    hav hm' ⟨hrt, hc, NondetElimPhase.nondetGround_all_block N _ Γ hrt hng⟩
  refine ⟨⟨hrt', hc', ?_⟩, _, hng'⟩
  exact (blockRel_contractWrapped hr).fvarTypesWellAnnotated
    (Res := fun x => insertLoopReservedOf mp x = Bool.true)
    insertLoopReserved_measureIdent (fun _ h => nomatch h)
    (fun x hx => by simp [block_idents_avoid _ hav x hx]) (fun x hx => by simp [hDR x hx]) hdu
    (fun x ty hx => by simp [hΓ x ty hx]) (fun _ _ => rfl) (fun _ h => nomatch h)
    (checkExprFacts' hn hl) hf

/-! ## Expressions of the checked bodies -/

/-- The expressions of an indexed list of assertions or of assumptions of the invariants of a
    loop are the invariants. -/
private theorem blockExprs_mapIdx (inv : List (String × Expression.Expr))
    (f : Nat → String × Expression.Expr → Statement)
    (hf : ∀ i x, ∃ lbl md, f i x = .cmd (.cmd (.assert lbl x.2 md)) ∨
      f i x = .cmd (.cmd (.assume lbl x.2 md))) :
    ∀ e ∈ Core.Statements.collectExprs (inv.mapIdx f), e ∈ inv.map (·.2) := by
  suffices h : ∀ (l : Statements), (∀ s ∈ l, ∃ lbl e md, e ∈ inv.map (·.2) ∧
      (s = .cmd (.cmd (.assert lbl e md)) ∨ s = .cmd (.cmd (.assume lbl e md)))) →
      ∀ e ∈ Core.Statements.collectExprs l, e ∈ inv.map (·.2) by
    refine h _ fun s hs => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hs
    obtain ⟨lbl, md, h⟩ := hf i inv[i]
    exact ⟨lbl, _, md, List.mem_map_of_mem (List.getElem_mem hi), h⟩
  intro l hl
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons s l ih =>
    intro e he
    obtain ⟨lbl, e', md, he', rfl | rfl⟩ := hl s List.mem_cons_self <;>
    · simp only [collect_exprs, List.mem_append, List.mem_singleton] at he
      exact he.elim (fun h => h ▸ he') ((ih fun s hs => hl s (List.mem_cons_of_mem _ hs)) e)

mutual
/-- **Inserting the checks of a statement's loops keeps a property of its expressions** that
    negation keeps, that the lower-bound check of a snapshot has, and that the decrease check of
    a snapshot has for a measure that has it. -/
private theorem stmtRel_exprs {P : Expression.Expr → Prop}
    (hnot : ∀ g, P g → P (HasBoolOps.not (P := Expression) g)) (hlb : ∀ n, P (lbExpr mp n))
    (hdec : ∀ n me, P me → P (decExpr mp n me)) {E : List Expression.Ident} {s : Statement}
    {ss : Statements} : StmtRel mp E s ss → (∀ e ∈ Core.Statement.collectExprs s, P e) →
      ∀ e ∈ Core.Statements.collectExprs ss, P e
  | .cmd, h, e, he | .exit, h, e, he => by
    simp only [collect_exprs, List.append_nil] at he
    exact h e he
  | .block hb, h, e, he => by
    simp only [collect_exprs, List.append_nil] at he h
    exact blockRel_exprs hnot hlb hdec hb h e he
  | .ite ht he', h, e, he => by
    simp only [collect_exprs, List.append_nil, List.mem_append] at he h
    rcases he with (he | he) | he
    · exact h e (.inl (.inl he))
    · exact blockRel_exprs hnot hlb hdec ht (fun e h' => h e (.inl (.inr h'))) e he
    · exact blockRel_exprs hnot hlb hdec he' (fun e h' => h e (.inr h')) e he
  | .loopBare hb, h, e, he => by
    simp only [collect_exprs, List.append_nil,
      List.mem_append, Option.toList_none, List.map_nil] at he h
    rcases he with he | he
    · exact h e (.inl he)
    · exact blockRel_exprs hnot hlb hdec hb (fun e h' => h e (.inr h')) e he
  | .loop (g := g) (m := m) (inv := inv) (md := md) n _ hb, h, e, he => by
    simp only [collect_exprs, List.mem_append] at h
    have hg : ∀ e ∈ Imperative.ExprOrNondet.toList g, P e := fun e h' => h e (.inl (.inl (.inl h')))
    have hm : ∀ e ∈ m.toList, P e := fun e h' => h e (.inl (.inl (.inr h')))
    have hi : ∀ e ∈ inv.map (·.2), P e := fun e h' => h e (.inl (.inr h'))
    have hbd := blockRel_exprs hnot hlb hdec hb (fun e h' => h e (.inr h'))
    have hinv : ∀ (f : Nat → String × Expression.Expr → Statement),
        (∀ i x, ∃ lbl md, f i x = .cmd (.cmd (.assert lbl x.2 md)) ∨
          f i x = .cmd (.cmd (.assume lbl x.2 md))) →
        ∀ e ∈ Core.Statements.collectExprs (inv.mapIdx f), P e :=
      fun f hf e he => hi e (blockExprs_mapIdx inv f hf e he)
    simp only [Stmt.invChecked, loopBody, exitAssumes, Core.Statements.collectExprs_append,
      List.mem_append] at he
    rcases he with ((he | he) | he) | he | he
    · exact hinv _ (fun _ _ => ⟨_, _, .inl rfl⟩) e he
    · exact hinv _ (fun _ _ => ⟨_, _, .inr rfl⟩) e he
    · simp only [collect_exprs, Core.Statements.collectExprs_append,
        List.append_nil, Option.toList_none, List.map_nil, List.mem_append] at he
      rcases he with he | ((((he | he) | he) | he) | he)
      · exact hg e he
      · exact hinv _ (fun _ _ => ⟨_, _, .inr rfl⟩) e he
      · cases m with
        | none => simp [measurePre, collect_exprs] at he
        | some me =>
          simp only [measurePre, HasInit.init, HasPassiveCmds.assert, collect_exprs,
            ExprOrNondet.toList, List.append_nil, List.mem_append, List.mem_singleton] at he
          exact he.elim (fun h => h ▸ hm _ (List.mem_singleton_self _)) fun h => h ▸ hlb n
      · exact hbd e he
      · exact hinv _ (fun _ _ => ⟨_, _, .inl rfl⟩) e he
      · cases m with
        | none => simp [measurePost, collect_exprs] at he
        | some me =>
          simp only [measurePost, HasPassiveCmds.assert, collect_exprs, List.append_nil,
              List.mem_singleton] at he
          exact he ▸ hdec n me (hm me (List.mem_singleton_self _))
    · exact hinv _ (fun _ _ => ⟨_, _, .inr rfl⟩) e he
    · cases g with
      | nondet => simp [collect_exprs] at he
      | det ge =>
        simp only [HasPassiveCmds.assume, collect_exprs, List.append_nil, List.mem_singleton] at he
        exact he ▸ hnot ge (hg ge (List.mem_singleton_self _))

/-- **Inserting the checks of a list's loops keeps a property of its expressions**, as
    `stmtRel_exprs`. -/
private theorem blockRel_exprs {P : Expression.Expr → Prop}
    (hnot : ∀ g, P g → P (HasBoolOps.not (P := Expression) g)) (hlb : ∀ n, P (lbExpr mp n))
    (hdec : ∀ n me, P me → P (decExpr mp n me)) {E : List Expression.Ident} {ss ss' : Statements} :
    BlockRel mp E ss ss' → (∀ e ∈ Core.Statements.collectExprs ss, P e) →
      ∀ e ∈ Core.Statements.collectExprs ss', P e
  | .nil, _, e, he => nomatch he
  | .cons hs hr, h, e, he => by
    rw [Core.Statements.collectExprs_append, List.mem_append] at he
    simp only [collect_exprs, List.mem_append] at h
    exact he.elim (stmtRel_exprs hnot hlb hdec hs (fun e h' => h e (.inl h')) e)
      (blockRel_exprs hnot hlb hdec hr (fun e h' => h e (.inr h')) e)
end


/-- Every name the parameter typing of a procedure types is one of the names its contract reads
    at its entry. -/
private theorem mem_contractEntryNames {q : Core.Procedure} {x : Expression.Ident}
    {ty : Expression.Ty} (h : Imperative.WP.Tys.get? q.paramTys x = some ty) :
    x ∈ contractEntryNames q := by
  obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hp
  obtain rfl : p.1 = x := by simpa using List.find?_some hp
  unfold Core.Procedure.paramTys at hm
  unfold contractEntryNames Procedure.Header.getInoutParams Core.getInoutParams
  erw [ListMap.keys_eq_map_fst]
  simp only [List.mem_append, List.mem_map] at hm ⊢
  rcases hm with hm | hm <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
  · exact .inl (.inl ((List.mem_append.1 ha).imp (⟨a, ·, rfl⟩) (⟨a, ·, rfl⟩)))
  · exact .inr ⟨a.fst, ⟨a, ha, rfl⟩, rfl⟩

/-! ## The invariant after the phase -/

/-- The lower-bound check of a measure snapshot is fully annotated. -/
private theorem fullyAnnotated_lb (n : String) : (lbExpr (P := Expression) mp n).fullyAnnotated =
    Bool.true := LoopElim.fullyAnnotated_not _ (by
  simp [HasIntOps.lt, intLt_opExpr_eq, LExpr.fullyAnnotated, HasFvar.mkTypedFvar, HasInt.intTy,
    LTy.toMonoType?, HasInt.zero, LExpr.intConst])

/-- The decrease check of a fully annotated measure is fully annotated. -/
private theorem fullyAnnotated_dec (n : String) (me : Expression.Expr)
    (h : me.fullyAnnotated = Bool.true) : (decExpr (P := Expression) mp n me).fullyAnnotated =
      Bool.true := by
  simp [decExpr, HasIntOps.lt, intLt_opExpr_eq, LExpr.fullyAnnotated, HasFvar.mkTypedFvar,
    HasInt.intTy, LTy.toMonoType?, h]

/-- An instance of a procedure whose body has its loops' checks inserted is an instance of the
    procedure, with the instance's body the procedure's under the instance's type substitution,
    its loops' checks inserted. -/
theorem instantiateTypes_of_blockRel' {q : Core.Procedure} {ss ss' : Statements} {o : Bool}
    (hb : q.body = .structured ss o) (hr : BlockRel mp [] ss ss') {tys : List Expression.Ty}
    {qi' : Core.Procedure}
    (hi : Core.Procedure.instantiateTypes { q with body := .structured ss' o } tys = some qi') :
    ∃ S qi, q.instantiateTypes tys = some qi ∧
      qi.body = .structured (mapStmtsTys (LMonoTy.subst S) ss) o ∧
      qi' = { qi with body := .structured (mapStmtsTys (LMonoTy.subst S) ss') o } := by
  obtain ⟨qi, hqi, -⟩ := LoopElim.instantiateTypes_spec (q := q)
    (q' := { q with body := .structured ss' o }) rfl rfl (initTypesMono_of_blockRel hb hr) hi
  obtain ⟨S, hqb, hi'⟩ := instantiateTypes_of_blockRel hb hr hqi
  exact ⟨S, qi, hqi, hqb, Option.some.inj (hi.symm.trans hi')⟩

/-- Inserting checks leaves the body of an obligation unit unchanged. -/
private theorem eq_of_obligationUnit {q : Core.Procedure} {ss ss' : Statements} {o : Bool}
    (hb : q.body = .structured ss o) (hr : BlockRel mp [] ss ss')
    (hu : WP.isObligationUnit q = Bool.true) : ss' = ss := by
  simp only [WP.isObligationUnit, hb] at hu
  split at hu
  all_goals first
    | (rename_i heq; cases heq; rcases hr with _ | ⟨⟨⟩, ⟨⟩⟩; rfl)
    | cases hu

/-- **Comparing two expressions keeps their operators annotated over `A`**: if every
    operator of `a` and `b` whose name satisfies `N` is annotated over the type variables `A`, so
    is every such operator of `a < b`, since its operator `Int.Lt` has a ground annotation. -/
private theorem opsOver_lt' {N A : String → Prop} {a b : Expression.Expr} (ha : OpsOver N A a)
    (hb : OpsOver N A b) : OpsOver N A (HasIntOps.lt (P := Expression) a b) := fun x hx => by
  simp only [HasIntOps.lt, intLt_opExpr_eq, opNodes, List.mem_append, List.mem_singleton] at hx
  rcases hx with (rfl | hx) | hx
  · rintro _ t ⟨⟩ v ⟨⟩
  · exact ha x hx
  · exact hb x hx

/-- **`insertLoopInvariantAsserts` keeps the selected operators annotated over the type
    parameters of their declaration** (`ProgOpsOver`) from a state whose name generator is well
    formed: it rewrites each structured body into one whose new expressions are negations of the
    body's loop guards, lower-bound checks of measure snapshots and decrease checks of the body's
    measures (`blockRel_exprs`), whose operators have ground annotations beyond the body's, and
    keeps every other declaration. -/
private theorem insertLoop_opsOverAll {N : String → Prop} {s s' : Transform.CoreTransformState}
    {p p' : Program} (hwf : s.genState.WF)
    (hr : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p') (h : ProgOpsOver N p) :
    ProgOpsOver N p' := by
  have hrel := insertLoopPhase_rel hr hwf
  generalize InsertLoopInvAsserts.chosenPrefix p = mp at hrel
  have hm : ∀ {A : String → Prop} n, OpsOver N A (HasFvar.mkTypedFvar (P := Expression)
      (InsertLoopInvAsserts.measureIdent mp n) HasInt.intTy) := nofun
  have hz : ∀ {A : String → Prop}, OpsOver N A (HasInt.zero (P := Expression)) := nofun
  have hk : ∀ d' ∈ p'.decls, (∀ q md, d' ≠ .proc q md) → d' ∈ p.decls := fun d' hd' hnp => by
    obtain ⟨d, hdm, ⟨q, md, ss, ss', o, rfl, -, -, rfl⟩ | ⟨-, rfl⟩⟩ :=
      BodyRewrite.bodyRewrite_decl hrel hd'
    · exact (hnp _ _ rfl).elim
    · exact hdm
  have hf : ∀ d ∈ p'.decls, ∀ f ∈ d.funcs, d ∈ p.decls := fun d hd f hf =>
    hk d hd (by rintro q md rfl; simp [Decl.funcs] at hf)
  refine ⟨fun q' md' hq' => ?_, fun d hd f hf' => h.funcs d (hf d hd f hf') f hf',
    fun a md ha => h.axioms a md (hk _ ha nofun),
    fun n es md hd => h.distinct n es md (hk _ hd nofun),
    fun d hd f hf' => h.names d (hf d hd f hf') f hf'⟩
  obtain ⟨d, hdm, ⟨q, md, ss, ss', o, rfl, hb, hrl, he⟩ | ⟨-, rfl⟩⟩ :=
    BodyRewrite.bodyRewrite_decl hrel hq'
  · injection he with hq hmd
    subst hq hmd
    obtain ⟨hc, hbd⟩ := h.procs q md' hdm
    refine ⟨hc, fun ss₁ o₁ hb₁ => ?_⟩
    cases hb₁
    exact blockRel_exprs (fun _ hg => LoopElim.opsOver_not' hg)
      (fun n => LoopElim.opsOver_not' (opsOver_lt' (hm n) hz))
      (fun n _ hme => opsOver_lt' hme (hm n)) hrl (hbd ss o hb)
  · exact h.procs q' md' hdm

/-- A comparison of expressions annotated over `A` is annotated over `A`: its operator `Int.Lt`
    has a ground annotation. -/
private theorem tyVarsIn_lt' {A : String → Prop} {a b : Expression.Expr} (ha : TyVarsIn A a)
    (hb : TyVarsIn A b) : TyVarsIn A (HasIntOps.lt (P := Expression) a b) := fun x hx => by
  simp only [HasIntOps.lt, intLt_opExpr_eq, annotTyVars, exprAnnotTys, List.flatMap_append,
    List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · simp [LMonoTy.arrow, LMonoTy.int, LMonoTy.bool, LMonoTy.freeVars, LMonoTys.freeVars] at hx
  · exact ha x hx
  · exact hb x hx

/-- The snapshot variable of a measure has no type variable in its annotation. -/
private theorem tyVarsIn_intVar (A : String → Prop) (x : Expression.Ident) :
    TyVarsIn A (HasFvar.mkTypedFvar (P := Expression) x HasInt.intTy) := fun a ha => by
  simp [annotTyVars, HasFvar.mkTypedFvar, HasInt.intTy, LTy.toMonoType?,
    LMonoTy.freeVars, LMonoTys.freeVars] at ha

/-- If every statement of a list satisfies `Statement.AllDeclTys P`, then so does the list: every
    type an `init` in it declares a variable at, and every type argument of a call in it, satisfies
    `P`. -/
private theorem allDeclTys_of_forall {P : LTy → Prop} :
    ∀ l : Statements, (∀ s ∈ l, Statement.AllDeclTys P s) → Statements.AllDeclTys P l
  | [], _ => trivial
  | s :: l, h => ⟨h s List.mem_cons_self, allDeclTys_of_forall l fun t ht =>
      h t (List.mem_cons_of_mem _ ht)⟩

/-- Assertions and assumptions of invariants declare no type. -/
private theorem mapIdx_declTys {P : LTy → Prop} (inv : List (String × Expression.Expr))
    (f : Nat → String × Expression.Expr → Statement)
    (hf : ∀ i x, ∃ lbl md, f i x = .cmd (.cmd (.assert lbl x.2 md)) ∨
      f i x = .cmd (.cmd (.assume lbl x.2 md))) : Statements.AllDeclTys P (inv.mapIdx f) :=
  allDeclTys_of_forall _ fun s hs => by
    obtain ⟨i, -, rfl⟩ := List.mem_mapIdx.1 hs
    obtain ⟨lbl, md, h | h⟩ := hf i inv[i] <;> rw [h] <;> trivial

/-- The checked body of a loop declares the body's types and the integer type. -/
private theorem loopBody_declTys {P : LTy → Prop} (hint : P (HasInt.intTy (P := Expression)))
    (n : String)
    (m : Option Expression.Expr) (inv : List (String × Expression.Expr)) (body : Statements)
    (md : MetaData Expression) (hb : Statements.AllDeclTys P body) :
    Statements.AllDeclTys P (loopBody mp (P := Expression) (C := Command) n m inv body md) := by
  simp only [loopBody, Statements.allDeclTys_append]
  refine ⟨⟨⟨⟨mapIdx_declTys _ _ fun _ _ => ⟨_, _, .inr rfl⟩, ?_⟩, hb⟩,
    mapIdx_declTys _ _ fun _ _ => ⟨_, _, .inl rfl⟩⟩, ?_⟩ <;> cases m
  all_goals first | trivial | exact ⟨hint, trivial, trivial⟩

mutual
/-- Inserting the checks of a statement's loops declares the statement's types and the integer
    type. -/
private theorem stmtRel_declTys {P : LTy → Prop} (hint : P (HasInt.intTy (P := Expression))) :
    ∀ {E : List Expression.Ident} {s : Statement} {ss : Statements}, StmtRel mp E s ss →
      Statement.AllDeclTys P s → Statements.AllDeclTys P ss
  | _, _, _, .cmd, h | _, _, _, .exit, h => ⟨h, trivial⟩
  | _, _, _, .block hb, h | _, _, _, .loopBare hb, h => ⟨blockRel_declTys hint hb h, trivial⟩
  | _, _, _, .ite ht he, h => ⟨⟨blockRel_declTys hint ht h.1, blockRel_declTys hint he h.2⟩,
      trivial⟩
  | _, _, _, .loop (g := g) (m := m) (inv := inv) (md := md) n _ hb, h => by
    have hb' := loopBody_declTys (mp := mp) hint n m inv _ md (blockRel_declTys hint hb h)
    cases g <;> simp only [Stmt.invChecked, exitAssumes, Statements.allDeclTys_append] <;>
      exact ⟨⟨⟨mapIdx_declTys _ _ fun _ _ => ⟨_, _, .inl rfl⟩,
        mapIdx_declTys _ _ fun _ _ => ⟨_, _, .inr rfl⟩⟩, hb', trivial⟩,
        mapIdx_declTys _ _ fun _ _ => ⟨_, _, .inr rfl⟩, by trivial⟩

/-- Inserting the checks of the loops of a statement list declares only types the list declares
    and the integer type. -/
private theorem blockRel_declTys {P : LTy → Prop} (hint : P (HasInt.intTy (P := Expression))) :
    ∀ {E : List Expression.Ident} {ss ss' : Statements}, BlockRel mp E ss ss' →
      Statements.AllDeclTys P ss → Statements.AllDeclTys P ss'
  | _, _, _, .nil, _ => trivial
  | _, _, _, .cons hs hr, h => (Statements.allDeclTys_append _ _).2
      ⟨stmtRel_declTys hint hs h.1, blockRel_declTys hint hr h.2⟩
end

/-- **`insertLoopInvariantAsserts` keeps every annotation and declared type of a procedure over its
    type parameters** (`ProgProcAnnotsOver`) from a state whose name generator
    is well formed: it keeps every procedure header; a rewritten body's new expressions are
    negations of the body's loop guards and comparisons of the body's measures, the integer
    snapshot variables and `0`, whose operators carry ground annotations (`blockRel_exprs`); and
    it declares only the body's types and the integer type (`blockRel_declTys`). -/
theorem insertLoop_procAnnotsOver {s s' : Transform.CoreTransformState} {p p' : Program}
    (hwf : s.genState.WF) (hr : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p')
    (h : ProgProcAnnotsOver p) : ProgProcAnnotsOver p' := by
  have hrel := insertLoopPhase_rel hr hwf
  intro q' md' hq'
  obtain ⟨d, hdm, ⟨q, md, ss, ss', o, rfl, hb, hrl, he⟩ | ⟨-, rfl⟩⟩ :=
    BodyRewrite.bodyRewrite_decl hrel hq'
  · injection he with hq hmd
    subst hq hmd
    obtain ⟨hc, hbd, hpar, hdecl⟩ := h q md' hdm
    have hz : TyVarsIn (· ∈ q.header.typeArgs) (HasInt.zero (P := Expression)) := fun a ha => by
      simp [HasInt.zero, LExpr.intConst, annotTyVars] at ha
    refine ⟨hc, fun ss₁ o₁ hb₁ => ?_, hpar, fun ss₁ o₁ hb₁ => ?_⟩ <;> cases hb₁
    · exact blockRel_exprs (fun _ hg => LoopElim.tyVarsIn_not' hg)
        (fun n => LoopElim.tyVarsIn_not' (tyVarsIn_lt' (tyVarsIn_intVar _ _) hz))
        (fun n _ hme => tyVarsIn_lt' hme (tyVarsIn_intVar _ _)) hrl (hbd ss o hb)
    · exact blockRel_declTys ⟨_, rfl, fun a ha => by
        simp [LMonoTy.freeVars, LMonoTys.freeVars] at ha⟩ hrl (hdecl ss o hb)
  · exact h q' md' hdm

/-- **Inserting loop-invariant asserts keeps the operators of every axiom, lemma and `distinct`
    declaration declared before it** (`PropOpsDeclared`): each stays a function of the runtime
    factory over the state's factory of the declarations before it. -/
theorem _root_.Core.Specification.Analysis.WPPipeline.insertLoop_propOpsDeclared
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p') (hs : s.genState.WF)
    (hp : PropOpsDeclared s p) : PropOpsDeclared s' p' :=
  PropOpsDeclared.of_nonProcs (filter_nonProc_of_bodyRel (insertLoopPhase_rel h hs))
    (fun _ hn => insertLoopPhase_factory h ▸ hn) hp

end Core.Specification.Analysis.WPPipeline.InsertLoopPhase

end -- public section
