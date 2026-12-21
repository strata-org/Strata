/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProcedureType
public import Strata.Transform.CoreTypeCheckBody
public import Strata.Transform.FilterProceduresProps
import all Strata.DL.Imperative.CFG
import all Strata.DL.Imperative.CFGDominators
import all Strata.Languages.Core.ProcedureType
import all Strata.Languages.Core.ProcedureTypeProps
import all Strata.Languages.Core.WF
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Procedure
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.DL.Lambda.LExprTEraseProps
import all Strata.Languages.Core.Typing.Soundness.Core
import all Strata.Languages.Core.Typing.Soundness.Program
import all Strata.Languages.Core.Typing.Soundness.Procedure
import all Strata.Languages.Core.Typing.Soundness.ProcedureAnnotRel
import Strata.Languages.Core.Typing.Props.StatementEraseProps
import Strata.Util.ExceptProps
import Strata.Languages.Core.StatementProps

/-! # Type checking establishes the precondition of CFG loop elimination

CFG loop elimination is proved an over-approximation for a CFG whose block labels are distinct
and whose locals are scoped by the computed dominators (`Procedure.domScopedB`).  For every
procedure of a program that `Core.typeCheck` returns, a CFG body meets both
(`Core.CFGLoopElim.typeCheck_cfgLoopElimPre`): the CFG checker checks both of the CFG it is
given, and the CFG it stores has the same annotation erasure, on which the labels, the
dominators, the reachable labels and the variables each block reads, writes and declares
depend alone.

The procedure filter, which runs between type checking and CFG loop elimination, keeps it
(`Core.CFGLoopElim.filter_cfgLoopElimPre`).

Key theorems: `Core.CFGLoopElim.typeCheck_cfgLoopElimPre`,
`Core.CFGLoopElim.typeCheck_cfgLabelsNodup`, `Core.CFGLoopElim.filter_cfgLoopElimPre`. -/

namespace Core
namespace CFGLoopElim

open Lambda Imperative

/-- What the precondition reads of a block: its label, its targets, and the variables it reads,
    writes and declares. -/
private abbrev summ (lb : String × BasicBlock String Command Expression) :
    String × List String × List Expression.Ident × List Expression.Ident ×
      List Expression.Ident :=
  (lb.1, lb.2.transfer.targets, WF.blockReadVars lb.2, WF.blockSetTargets lb.2,
    WF.blockInitVars lb.2)

/-- `Procedure.domScopedB` over the block summaries. -/
private def domScopedS (dom : CFG.Dom.DomMap) (reachable : Std.HashSet String)
    (bs : List (String × List String × List Expression.Ident × List Expression.Ident ×
      List Expression.Ident)) : Bool :=
  let inits := Std.HashSet.ofList (bs.flatMap fun s => s.2.2.2.2)
  let groups := (bs.flatMap fun s => s.2.2.2.2.map (·, s.1)).groupValuesByKey (fun _ => true)
  bs.all fun s =>
    !(reachable.contains s.1) ||
    (s.2.2.1 ++ s.2.2.2.1).all fun x =>
      !(inits.contains x) || (groups.getD x []).any (fun d => CFG.Dom.dominates dom d s.1)

/-- `Procedure.domScopedB` reads a CFG through its block summaries. -/
private theorem domScopedB_eq (dom : CFG.Dom.DomMap) (reachable : Std.HashSet String)
    (g : DetCFG) :
    Procedure.domScopedB dom reachable g = domScopedS dom reachable (g.blocks.map summ) := by
  simp [Procedure.domScopedB, domScopedS, WF.cfgInitVars, Procedure.cfgInitDeclBlocks,
    List.flatMap_map, List.all_map, Function.comp_def]

/-- The predecessor map reads the blocks through their labels and successors. -/
private theorem predMapWith_map {B : Type} (f : B → List String) (bs : List (String × B)) :
    CFG.predMapWith f bs = CFG.predMapWith id (bs.map fun lb => (lb.1, f lb.2)) := by
  simp [CFG.predMapWith, List.forIn_map, List.foldl_map]

/-- The successor map reads the blocks through their labels and successors. -/
private theorem succMapWith_map {B : Type} (f : B → List String) (bs : List (String × B)) :
    CFG.succMapWith f bs = CFG.succMapWith id (bs.map fun lb => (lb.1, f lb.2)) := by
  simp [CFG.succMapWith, List.foldl_map]

/-- Two CFGs with the same entry and the same block summaries have the same labels and meet
    `Procedure.domScopedB` under their computed dominators and reachable labels alike. -/
private theorem pre_congr {g₁ g₂ : DetCFG} (he : g₁.entry = g₂.entry)
    (hb : g₁.blocks.map summ = g₂.blocks.map summ) :
    g₁.labels = g₂.labels ∧
      Procedure.domScopedB g₁.computeDominators g₁.reachableLabels g₁ =
        Procedure.domScopedB g₂.computeDominators g₂.reachableLabels g₂ := by
  have ht : g₁.blocks.map (fun lb => (lb.1, lb.2.transfer.targets)) =
      g₂.blocks.map (fun lb => (lb.1, lb.2.transfer.targets)) := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map fun s => (s.1, s.2.1)) hb
  have hl : g₁.labels = g₂.labels := by
    simpa [CFG.labels, List.map_map, Function.comp_def] using congrArg (List.map (·.1)) hb
  have hs : g₁.succMap = g₂.succMap := by
    rw [CFG.succMap, CFG.succMap, succMapWith_map _ g₁.blocks, succMapWith_map _ g₂.blocks, ht]
  have hp : g₁.predMap = g₂.predMap := by
    rw [CFG.predMap, CFG.predMap, predMapWith_map _ g₁.blocks, predMapWith_map _ g₂.blocks, ht]
  have hlen : g₁.blocks.length = g₂.blocks.length := by
    simpa [CFG.labels] using congrArg List.length hl
  have hdom : g₁.computeDominators = g₂.computeDominators := by
    unfold CFG.computeDominators CFG.computeIdoms CFG.dominatorsOfIdoms
    rw [hs, hp, he, hl]
  have hr : g₁.reachableLabels = g₂.reachableLabels := by
    unfold CFG.reachableLabels
    rw [hs, hlen, he]
  refine ⟨hl, ?_⟩
  rw [hdom, hr, domScopedB_eq, domScopedB_eq, hb]

/-- Erasing the annotations of a Core expression keeps its variables. -/
private theorem getVars_eraseTypes_core (e : Expression.Expr) :
    Lambda.LExpr.LExpr.getVars (Lambda.LExpr.eraseTypes e) = Lambda.LExpr.LExpr.getVars e :=
  LExpr.getVars_eraseTypes e

/-- Erasing the annotations of a call's arguments keeps the variables its inputs read. -/
private theorem inputVars_eraseTypes (args : List (CallArg Expression)) :
    (Calls.getInputExprs (args.map (CallArg.mapInput LExpr.eraseTypes))).flatMap
        (HasFvars.getFvars (P := Expression)) =
      (Calls.getInputExprs args).flatMap (HasFvars.getFvars (P := Expression)) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    cases a <;> simp_all [Calls.getInputExprs, CallArg.mapInput, HasFvars.getFvars,
      getVars_eraseTypes_core]

/-- Erasing the annotations of a command keeps the variables it reads, writes and declares. -/
private theorem vars_eraseAnnots (c : Command) :
    Command.readVars c.eraseAnnots = Command.readVars c ∧
    Command.modifiedVars c.eraseAnnots = Command.modifiedVars c ∧
    Command.definedVars c.eraseAnnots = Command.definedVars c := by
  cases c with
  | cmd c =>
    cases c with
    | init _ _ e _ | set _ e _ =>
      cases e <;> simp [Command.eraseAnnots, Command.mapExpr, CmdExt.readVars,
        CmdExt.modifiedVars, CmdExt.definedVars, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars,
        ExprOrNondet.getVars, HasFvars.getFvars, getVars_eraseTypes_core]
    | _ => simp [Command.eraseAnnots, Command.mapExpr, CmdExt.readVars, CmdExt.modifiedVars,
        CmdExt.definedVars, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars, HasFvars.getFvars,
        getVars_eraseTypes_core]
  | call => exact ⟨inputVars_eraseTypes _, CallArg.getLhs_map_congr _ _, rfl⟩

/-- Mapping the commands and guards of a CFG by functions that keep the variables they read,
    write and declare keeps the block summaries. -/
private theorem summ_mapCmdsGuards (g : DetCFG) {fc : Command → Command}
    {fg : Expression.Expr → Expression.Expr}
    (hc : ∀ c, Command.readVars (fc c) = Command.readVars c ∧
      Command.modifiedVars (fc c) = Command.modifiedVars c ∧
      Command.definedVars (fc c) = Command.definedVars c)
    (hg : ∀ e, HasFvars.getFvars (P := Expression) (fg e) = HasFvars.getFvars e) :
    (g.mapCmdsGuards fc fg).blocks.map summ = g.blocks.map summ := by
  simp only [DetCFG.mapCmdsGuards, List.map_map]
  refine List.map_congr_left fun ⟨l, ⟨cs, tr, md⟩⟩ _ => ?_
  have hr : (cs.map fc).flatMap Command.readVars = cs.flatMap Command.readVars := by
    simp [List.flatMap_map, (hc _).1]
  have hm : (cs.map fc).flatMap Command.modifiedVars = cs.flatMap Command.modifiedVars := by
    simp [List.flatMap_map, (hc _).2.1]
  have hd : (cs.map fc).flatMap Command.definedVars = cs.flatMap Command.definedVars := by
    simp [List.flatMap_map, (hc _).2.2]
  cases tr <;> simp [summ, WF.blockReadVars, WF.blockSetTargets, WF.blockInitVars,
    TransferCmd.guardFvars, TransferCmd.targets, hr, hm, hd, hg]

/-- Two CFGs with the same annotation erasure have the same labels and meet
    `Procedure.domScopedB` under their computed dominators and reachable labels alike. -/
private theorem pre_of_eraseAnnots {g₁ g₂ : DetCFG}
    (h : DetCFG.eraseAnnots g₁ = DetCFG.eraseAnnots g₂) :
    g₁.labels = g₂.labels ∧
      Procedure.domScopedB g₁.computeDominators g₁.reachableLabels g₁ =
        Procedure.domScopedB g₂.computeDominators g₂.reachableLabels g₂ := by
  have hs : ∀ g : DetCFG, (DetCFG.eraseAnnots g).blocks.map summ = g.blocks.map summ :=
    fun g => summ_mapCmdsGuards g vars_eraseAnnots fun e => getVars_eraseTypes_core e
  refine pre_congr (congrArg (·.entry) h :) ?_
  rw [← hs g₁, ← hs g₂, h]

/-- **The CFG checker checks the precondition** of the CFG it is given: a successful
    `CFG.typeCheck` run has distinct block labels and locals scoped by the computed
    dominators. -/
private theorem pre_of_typeCheck {C : Expression.TyContext} {Env : Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {loc : Strata.FileRange}
    {res : DetCFG × Expression.TyEnv} (hrun : CFG.typeCheck C Env P proc cfg loc = .ok res) :
    cfg.labels.Nodup ∧
      Procedure.domScopedB cfg.computeDominators cfg.reachableLabels cfg = Bool.true := by
  unfold CFG.typeCheck at hrun
  obtain ⟨hu, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  iterate 4 (obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun)
  obtain ⟨hds, -⟩ := Except.seq_guard_ok_iff.mp hrun
  unfold Procedure.checkDomScoped at hds
  exact ⟨Procedure.checkUniqueLabels_sound hu, (Except.ite_error_else_eq_ok.mp hds).1⟩

/-- **A procedure check establishes the precondition** of a CFG body it returns. -/
private theorem pre_of_typeCheckCore {sc ps : Thunk (Std.HashSet String)}
    {tn : Unit → List String} {C : Expression.TyContext} {Env Env' : Expression.TyEnv}
    {P : Program} {proc proc' : Procedure} {md : MetaData Expression} {g : DetCFG} {o : Bool}
    (h : Procedure.typeCheckCore sc ps C Env P proc md tn = .ok (proc', Env'))
    (hg : proc'.body = .cfg g o) :
    g.labels.Nodup ∧ Procedure.domScopedB g.computeDominators g.reachableLabels g = Bool.true := by
  obtain ⟨-, _, _, run⟩ := Procedure.typeCheckCore_ok_inv h
  cases hb : proc.body with
  | cfg c o' =>
    obtain ⟨loc, cOut, EnvX, hrun, hout⟩ := run.bodyCfg c o' hb
    rw [hout] at hg
    cases hg
    have he : DetCFG.eraseAnnots (DetCFG.mapCmdsGuards cOut
        (mapCmdTys (deskolemizeTy (Procedure.rigidNames sc ps C proc tn)))
        (mapExprTys (deskolemizeTy (Procedure.rigidNames sc ps C proc tn)))) =
        DetCFG.eraseAnnots _ :=
      (DetCFG.eraseAnnots_mapCmdsGuards _ _ _ (Command.eraseAnnots_mapCmdTys _)
        (LExpr.eraseTypes_mapExprTys _)).trans (CFG.typeCheck_eraseAnnots_eq hrun)
    obtain ⟨hl, hd⟩ := pre_of_eraseAnnots he
    obtain ⟨hl', hd'⟩ := pre_of_typeCheck hrun
    exact ⟨hl ▸ hl', hd.trans hd'⟩
  | structured ss o' =>
    obtain ⟨_, _, _, _, hout⟩ := run.bodyStructured ss o' hb
    rw [hout] at hg
    cases hg
  | abstract =>
    rw [run.bodyAbstract hb] at hg
    cases hg

public section

/-- **Type checking establishes the precondition of CFG loop elimination**: for every procedure
    of a program that `Core.typeCheck` returns, given a factory or not and whatever extra
    functions it adds, a CFG body has distinct block labels and its locals are scoped by its
    computed dominators (`Procedure.domScopedB`). -/
theorem typeCheck_cfgLoopElimPre (options : VerifyOptions) (program program' : Program)
    (factory : Option (Lambda.Factory CoreLParams)) (moreFns : Lambda.Factory CoreLParams)
    (h : Core.typeCheck options program factory moreFns = .ok program') :
    ∀ p md g opq, Decl.proc p md ∈ program'.decls → p.body = .cfg g opq →
      g.labels.Nodup ∧
        Procedure.domScopedB g.computeDominators g.reachableLabels g = Bool.true := by
  obtain ⟨_, _, -, ⟨_, hprog⟩, -⟩ :=
    typeCheck_extraFunctions_reduces options program program' factory moreFns h
  obtain ⟨out, hgo, rfl⟩ := Program.typeCheckIn_ok_inv _ _ _ _ program program' hprog
  intro p md g opq hp hg
  refine Program.typeCheck.goWith_out_forall program
    (fun d => ∀ q md g o, d = .proc q md → q.body = .cfg g o →
      g.labels.Nodup ∧
        Procedure.domScopedB g.computeDominators g.reachableLabels g = Bool.true)
    (fun d hk q md g o hd => by subst hd; simp [Decl.kind] at hk)
    (fun _ _ _ _ _ _ _ _ htc q md g o hd hg => by
      cases hd
      exact pre_of_typeCheckCore (Procedure.typeCheckIn_core_ok htc) hg)
    _ _ _ _ _ [] out _ hgo (fun _ hd => absurd hd List.not_mem_nil) _ hp p md g opq rfl hg

/-- **Type checking gives every CFG body distinct block labels**: for every procedure of a
    program that `Core.typeCheck` returns, given a factory or not and whatever extra functions
    it adds, the block labels of a CFG body are distinct. -/
theorem typeCheck_cfgLabelsNodup (options : VerifyOptions) (program program' : Program)
    (factory : Option (Lambda.Factory CoreLParams)) (moreFns : Lambda.Factory CoreLParams)
    (h : Core.typeCheck options program factory moreFns = .ok program') :
    ∀ p md g opq, Decl.proc p md ∈ program'.decls → p.body = .cfg g opq → g.labels.Nodup :=
  fun p md g opq hp hg => (typeCheck_cfgLoopElimPre options program program' factory moreFns h
    p md g opq hp hg).1

/-- **The precondition reaches CFG loop elimination through the procedure filter**: every
    procedure of the program a run of `filterProceduresPipelinePhase` returns on the output of
    `Core.typeCheck` meets the precondition of `typeCheck_cfgLoopElimPre`. -/
theorem filter_cfgLoopElimPre {options : VerifyOptions} {program program' out : Program}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    (h : Core.typeCheck options program factory moreFns = .ok program') {ps : List String}
    {k b : Bool} {s s' : Transform.CoreTransformState}
    (hf : ((filterProceduresPipelinePhase ps k).transform program').run s = (.ok (b, out), s')) :
    ∀ p md g opq, Decl.proc p md ∈ out.decls → p.body = .cfg g opq →
      g.labels.Nodup ∧
        Procedure.domScopedB g.computeDominators g.reachableLabels g = Bool.true :=
  fun p md g opq hp => typeCheck_cfgLoopElimPre options program program' factory moreFns h p md g
    opq (FilterProcedures.pipelinePhase_decls hf _ hp)

end -- public section

end CFGLoopElim
end Core
