/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.StdVCGen
public import Strata.Languages.Core.Monadic.Denote
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Meta

/-! # Equations of the machine step for Lean's built-in `vcgen`

`vcgen` reads a definition by pattern matching through its equation lemmas, and cannot use the
conditional equations Lean generates for an overlapping catch-all pattern. `MConfig.step` (its
`seq` and `block` cases with an inner configuration that is not finished) and `Machine.step` (its
`advance` case) have such patterns. The equations of this file restate those cases with the inner
constructor given, without conditions, so that `vcgen` steps the machine.

Key theorems: `step_seq_*`, `step_block_*`, `machine_step_advance_*`.
-/

namespace Imperative.Monadic.StdVCGenStep

open Lean Meta Elab Tactic

public section

open Strata.Semantics.Monadic

universe u v

variable {P : PureExpr.{u}} [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr]
  [DecidableEq P.Ty] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]
  (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (scope : String)

/-! ## `seq` and `block` around an unfinished configuration -/

/-- A statement under a `seq` steps as the statement does, with the result put back under the
    `seq`. -/
theorem step_seq_stmt (s : Stmt P (CmdExt P)) (ρ : REnv P R) (ss : List (Stmt P (CmdExt P))) :
    MConfig.step R π mode scope (.seq (.stmt s ρ) ss) =
      CfgStep.map R (.seq · ss) <$> MConfig.step R π mode scope (.stmt s ρ) := rfl

/-- A statement list under a `seq` steps as the list does, with the result put back under the
    `seq`. -/
theorem step_seq_stmts (ts : List (Stmt P (CmdExt P))) (ρ : REnv P R)
    (ss : List (Stmt P (CmdExt P))) :
    MConfig.step R π mode scope (.seq (.stmts ts ρ) ss) =
      CfgStep.map R (.seq · ss) <$> MConfig.step R π mode scope (.stmts ts ρ) := rfl

/-- A block under a `seq` steps as the block does, with the result put back under the `seq`. -/
theorem step_seq_block (l : Option String) (σp : RStore P R) (c : MConfig P R (CmdExt P))
    (ss : List (Stmt P (CmdExt P))) :
    MConfig.step R π mode scope (.seq (.block l σp c) ss) =
      CfgStep.map R (.seq · ss) <$> MConfig.step R π mode scope (.block l σp c) := rfl

/-- A `seq` under a `seq` steps as the inner `seq` does, with the result put back under the outer
    one. -/
theorem step_seq_seq (c : MConfig P R (CmdExt P)) (ts ss : List (Stmt P (CmdExt P))) :
    MConfig.step R π mode scope (.seq (.seq c ts) ss) =
      CfgStep.map R (.seq · ss) <$> MConfig.step R π mode scope (.seq c ts) := rfl

/-- A statement inside a block steps as the statement does, with the result put back inside the
    block. -/
theorem step_block_stmt (l : Option String) (σp : RStore P R) (s : Stmt P (CmdExt P))
    (ρ : REnv P R) :
    MConfig.step R π mode scope (.block l σp (.stmt s ρ)) =
      CfgStep.map R (.block l σp ·) <$> MConfig.step R π mode scope (.stmt s ρ) := rfl

/-- A statement list inside a block steps as the list does, with the result put back inside the
    block. -/
theorem step_block_stmts (l : Option String) (σp : RStore P R) (ts : List (Stmt P (CmdExt P)))
    (ρ : REnv P R) :
    MConfig.step R π mode scope (.block l σp (.stmts ts ρ)) =
      CfgStep.map R (.block l σp ·) <$> MConfig.step R π mode scope (.stmts ts ρ) := rfl

/-- A block inside a block steps as the inner block does, with the result put back inside the
    outer one. -/
theorem step_block_block (l : Option String) (σp : RStore P R) (l' : Option String)
    (σp' : RStore P R) (c : MConfig P R (CmdExt P)) :
    MConfig.step R π mode scope (.block l σp (.block l' σp' c)) =
      CfgStep.map R (.block l σp ·) <$> MConfig.step R π mode scope (.block l' σp' c) := rfl

/-- A `seq` inside a block steps as the `seq` does, with the result put back inside the block. -/
theorem step_block_seq (l : Option String) (σp : RStore P R) (c : MConfig P R (CmdExt P))
    (ts : List (Stmt P (CmdExt P))) :
    MConfig.step R π mode scope (.block l σp (.seq c ts)) =
      CfgStep.map R (.block l σp ·) <$> MConfig.step R π mode scope (.seq c ts) := rfl

/-! ## The `advance` case of the machine step -/

variable (chk : R.Event → Bool) (fs : List (Frame P R Hdr)) (sc : String)

/-- The machine step at a statement is `Machine.advance`, whatever the call frames. -/
theorem machine_step_stmt (s : Stmt P (CmdExt P)) (ρ : REnv P R) :
    Machine.step R π mode chk ⟨fs, sc, .stmt (.stmt s ρ)⟩ =
      Machine.advance R π mode chk ⟨fs, sc, .stmt (.stmt s ρ)⟩ := by
  cases fs <;> rfl

/-- The machine step at a statement list is `Machine.advance`, whatever the call frames. -/
theorem machine_step_stmts (ss : List (Stmt P (CmdExt P))) (ρ : REnv P R) :
    Machine.step R π mode chk ⟨fs, sc, .stmt (.stmts ss ρ)⟩ =
      Machine.advance R π mode chk ⟨fs, sc, .stmt (.stmts ss ρ)⟩ := by
  cases fs <;> rfl

/-- The machine step at a block is `Machine.advance`, whatever the call frames. -/
theorem machine_step_block (l : Option String) (σp : RStore P R) (c : MConfig P R (CmdExt P)) :
    Machine.step R π mode chk ⟨fs, sc, .stmt (.block l σp c)⟩ =
      Machine.advance R π mode chk ⟨fs, sc, .stmt (.block l σp c)⟩ := by
  cases fs <;> rfl

/-- The machine step at a `seq` configuration is `Machine.advance`, whatever the call frames. -/
theorem machine_step_seq (c : MConfig P R (CmdExt P)) (ss : List (Stmt P (CmdExt P))) :
    Machine.step R π mode chk ⟨fs, sc, .stmt (.seq c ss)⟩ =
      Machine.advance R π mode chk ⟨fs, sc, .stmt (.seq c ss)⟩ := by
  cases fs <;> rfl

/-- The machine step at the entry of a CFG block is `Machine.advance`, whatever the call frames. -/
theorem machine_step_atBlock (g : DetCFG P (CmdExt P)) (t : String) (ρ : REnv P R) :
    Machine.step R π mode chk ⟨fs, sc, .cfg (.atBlock g t ρ)⟩ =
      Machine.advance R π mode chk ⟨fs, sc, .cfg (.atBlock g t ρ)⟩ := by
  cases fs <;> rfl

/-- The machine step inside a CFG block is `Machine.advance`, whatever the call frames. -/
theorem machine_step_inBlock (g : DetCFG P (CmdExt P)) (t : String) (cs : List (CmdExt P))
    (tr : TransferCmd String P) (ρ : REnv P R) :
    Machine.step R π mode chk ⟨fs, sc, .cfg (.inBlock g t cs tr ρ)⟩ =
      Machine.advance R π mode chk ⟨fs, sc, .cfg (.inBlock g t cs tr ρ)⟩ := by
  cases fs <;> rfl

/-- With no call frame, a finished statement configuration ends the run normally. -/
theorem machine_step_nil_terminal (ρ : REnv P R) :
    Machine.step R π mode chk ⟨[], sc, .stmt (.terminal ρ)⟩ = pure (.inr (.normal ρ)) := rfl

/-- With no call frame, an exiting statement configuration ends the run with that exit. -/
theorem machine_step_nil_exiting (l : String) (ρ : REnv P R) :
    Machine.step R π mode chk ⟨[], sc, .stmt (.exiting l ρ)⟩ = pure (.inr (.exiting l ρ)) := rfl

/-- With no call frame, a finished CFG configuration ends the run normally. -/
theorem machine_step_nil_cfg_terminal (ρ : REnv P R) :
    Machine.step R π mode chk ⟨[], sc, .cfg (.terminal ρ)⟩ = pure (.inr (.normal ρ)) := rfl

/-- Under a call frame, a finished statement configuration returns to the caller (`Machine.pop`). -/
theorem machine_step_cons_terminal (fr : Frame P R Hdr) (ρ : REnv P R) :
    Machine.step R π mode chk ⟨fr :: fs, sc, .stmt (.terminal ρ)⟩ =
      Machine.pop R chk fr fs ρ.store := rfl

/-- Under a call frame, a finished CFG configuration returns to the caller with the store
    projected to the callee's entry store (`Machine.pop`). -/
theorem machine_step_cons_cfg_terminal (fr : Frame P R Hdr) (ρ : REnv P R) :
    Machine.step R π mode chk ⟨fr :: fs, sc, .cfg (.terminal ρ)⟩ =
      Machine.pop R chk fr fs (fr.entry.project ρ.store) := rfl

/-- Under a call frame, an exiting statement configuration is stuck. -/
theorem machine_step_cons_exiting (fr : Frame P R Hdr) (l : String) (ρ : REnv P R) :
    Machine.step R π mode chk ⟨fr :: fs, sc, .stmt (.exiting l ρ)⟩ = M.stuck := rfl

/-! ## Projections of a machine built by `Machine.mk` -/

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
  [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- The call frames of a machine built by `Machine.mk`, so that `vcgen` reduces the projection. -/
theorem machine_frames_mk (fs : List (Frame P R Hdr)) (sc : String) (c : MAnyConfig P R (CmdExt P)) :
    (Machine.mk fs sc c).frames = fs := rfl

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
  [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- The procedure of a machine built by `Machine.mk`, so that `vcgen` reduces the projection. -/
theorem machine_scope_mk (fs : List (Frame P R Hdr)) (sc : String) (c : MAnyConfig P R (CmdExt P)) :
    (Machine.mk fs sc c).scope = sc := rfl

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
  [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- The active configuration of a machine built by `Machine.mk`, so that `vcgen` reduces the
    projection. -/
theorem machine_cur_mk (fs : List (Frame P R Hdr)) (sc : String) (c : MAnyConfig P R (CmdExt P)) :
    (Machine.mk fs sc c).cur = c := rfl

end -- public section

/-- One round of `vcgen` on a goal `Std.WP.wp (iter (Machine.step ..) m) post E s` of Core's step
    semantics: unrolls the machine iteration once (`iter_eq_bind`), runs `vcgen` with the
    machine's definitions and the equations of this file until the next machine iteration
    (`until (iter _ _)`), and reduces the projections of the machines it reaches, which `vcgen`
    does not reduce in program arguments. -/
macro "lean_vcgen_step_round" : tactic => `(tactic| set_option experimental.vcgen true in
  open Std.Internal.Order in (
       rw [Strata.Semantics.Monadic.iter_eq_bind]
       vcgen (errorOnMissingSpec := false) [-Strata.Semantics.Monadic.StdSpec.iter_inv, Core.Monadic.StdVCGen.map_cfgStep_map, Core.Monadic.StdVCGen.map_cmdStep_toCfg, Strata.Semantics.Monadic.StdSpec.set_havoc,
        Strata.Semantics.Monadic.StdSpec.modify_havoc, Core.Monadic.StdVCGen.checkEvent_ofPure_assert, Core.Monadic.StdVCGen.checkEvent_ofPure_assume,
        Core.Monadic.StdVCGen.checkEvent_ofPure_check,
        Core.Monadic.StdVCGen.checkEvent_ofPure_cover, Imperative.Monadic.StdVCGenStep.machine_step_stmt, Imperative.Monadic.StdVCGenStep.machine_step_stmts, Imperative.Monadic.StdVCGenStep.machine_step_block,
        Imperative.Monadic.StdVCGenStep.machine_step_seq, Imperative.Monadic.StdVCGenStep.machine_step_atBlock, Imperative.Monadic.StdVCGenStep.machine_step_inBlock, Imperative.Monadic.StdVCGenStep.machine_step_nil_terminal,
        Imperative.Monadic.StdVCGenStep.machine_step_nil_exiting, Imperative.Monadic.StdVCGenStep.machine_step_nil_cfg_terminal, Imperative.Monadic.StdVCGenStep.machine_step_cons_terminal,
        Imperative.Monadic.StdVCGenStep.machine_step_cons_cfg_terminal, Imperative.Monadic.StdVCGenStep.machine_step_cons_exiting, Imperative.Monadic.StdVCGenStep.step_seq_stmt, Imperative.Monadic.StdVCGenStep.step_seq_stmts,
        Imperative.Monadic.StdVCGenStep.step_seq_block, Imperative.Monadic.StdVCGenStep.step_seq_seq, Imperative.Monadic.StdVCGenStep.step_block_stmt, Imperative.Monadic.StdVCGenStep.step_block_stmts, Imperative.Monadic.StdVCGenStep.step_block_block,
        Imperative.Monadic.StdVCGenStep.step_block_seq, Imperative.Monadic.Machine.advance, Imperative.Monadic.Machine.afterStep, Imperative.Monadic.Machine.pop, Imperative.Monadic.Machine.push,
        Imperative.Monadic.MAnyConfig.step, Imperative.Monadic.MConfig.step, Imperative.Monadic.MCFGConfig.step, Imperative.Monadic.deliver, Imperative.Monadic.cmdStep, Imperative.Monadic.baseStep, Imperative.Monadic.commit,
        Imperative.Monadic.require, Imperative.Monadic.pick, Imperative.Monadic.pickBranch, Imperative.Monadic.evalBool, Imperative.Monadic.closeBlock, Imperative.Monadic.callEntry, Imperative.Monadic.callExit, Imperative.Monadic.evalExprs,
        Imperative.Monadic.readValues, Imperative.Monadic.initStates, Imperative.Monadic.updateStates, Imperative.Monadic.contractCall, Imperative.Monadic.assertThenAssumeEventsR, Imperative.Monadic.preEvents, Imperative.Monadic.postEvents,
        Imperative.Monadic.assumeEventsR, Imperative.Monadic.opaqueCall, Imperative.Monadic.havocWith, Imperative.Monadic.opaqueStores, Imperative.Monadic.havocCandidates, Imperative.Monadic.bodyStart,
        Imperative.Monadic.keepFallback, Imperative.Monadic.guardVal] until (Strata.Semantics.Monadic.iter _ _);
       all_goals (try dsimp only [Imperative.Monadic.StdVCGenStep.machine_frames_mk, Imperative.Monadic.StdVCGenStep.machine_scope_mk, Imperative.Monadic.StdVCGenStep.machine_cur_mk])))

/-- `vcgen` with the step semantics' definitions, on a goal whose program has no machine
    iteration, until the next machine iteration (in a continuation). -/
macro "lean_vcgen_step_vcgen" : tactic => `(tactic| set_option experimental.vcgen true in
  open Std.Internal.Order in (
       vcgen (errorOnMissingSpec := false) [-Strata.Semantics.Monadic.StdSpec.iter_inv, Core.Monadic.StdVCGen.map_cfgStep_map, Core.Monadic.StdVCGen.map_cmdStep_toCfg, Strata.Semantics.Monadic.StdSpec.set_havoc,
        Strata.Semantics.Monadic.StdSpec.modify_havoc, Core.Monadic.StdVCGen.checkEvent_ofPure_assert, Core.Monadic.StdVCGen.checkEvent_ofPure_assume,
        Core.Monadic.StdVCGen.checkEvent_ofPure_check,
        Core.Monadic.StdVCGen.checkEvent_ofPure_cover, Imperative.Monadic.StdVCGenStep.machine_step_stmt, Imperative.Monadic.StdVCGenStep.machine_step_stmts, Imperative.Monadic.StdVCGenStep.machine_step_block,
        Imperative.Monadic.StdVCGenStep.machine_step_seq, Imperative.Monadic.StdVCGenStep.machine_step_atBlock, Imperative.Monadic.StdVCGenStep.machine_step_inBlock, Imperative.Monadic.StdVCGenStep.machine_step_nil_terminal,
        Imperative.Monadic.StdVCGenStep.machine_step_nil_exiting, Imperative.Monadic.StdVCGenStep.machine_step_nil_cfg_terminal, Imperative.Monadic.StdVCGenStep.machine_step_cons_terminal,
        Imperative.Monadic.StdVCGenStep.machine_step_cons_cfg_terminal, Imperative.Monadic.StdVCGenStep.machine_step_cons_exiting, Imperative.Monadic.StdVCGenStep.step_seq_stmt, Imperative.Monadic.StdVCGenStep.step_seq_stmts,
        Imperative.Monadic.StdVCGenStep.step_seq_block, Imperative.Monadic.StdVCGenStep.step_seq_seq, Imperative.Monadic.StdVCGenStep.step_block_stmt, Imperative.Monadic.StdVCGenStep.step_block_stmts, Imperative.Monadic.StdVCGenStep.step_block_block,
        Imperative.Monadic.StdVCGenStep.step_block_seq, Imperative.Monadic.Machine.advance, Imperative.Monadic.Machine.afterStep, Imperative.Monadic.Machine.pop, Imperative.Monadic.Machine.push,
        Imperative.Monadic.MAnyConfig.step, Imperative.Monadic.MConfig.step, Imperative.Monadic.MCFGConfig.step, Imperative.Monadic.deliver, Imperative.Monadic.cmdStep, Imperative.Monadic.baseStep, Imperative.Monadic.commit,
        Imperative.Monadic.require, Imperative.Monadic.pick, Imperative.Monadic.pickBranch, Imperative.Monadic.evalBool, Imperative.Monadic.closeBlock, Imperative.Monadic.callEntry, Imperative.Monadic.callExit, Imperative.Monadic.evalExprs,
        Imperative.Monadic.readValues, Imperative.Monadic.initStates, Imperative.Monadic.updateStates, Imperative.Monadic.contractCall, Imperative.Monadic.assertThenAssumeEventsR, Imperative.Monadic.preEvents, Imperative.Monadic.postEvents,
        Imperative.Monadic.assumeEventsR, Imperative.Monadic.opaqueCall, Imperative.Monadic.havocWith, Imperative.Monadic.opaqueStores, Imperative.Monadic.havocCandidates, Imperative.Monadic.bodyStart,
        Imperative.Monadic.keepFallback, Imperative.Monadic.guardVal] until (Strata.Semantics.Monadic.iter _ _)))

/-- Whether `t` is a `Std.WP.wp` goal whose program (not its postcondition) contains an `iter`. -/
meta def iterGoal (t : Expr) : Bool :=
  t.isAppOf ``Std.WP.WP.wp && t.getAppNumArgs > 7 &&
    ((t.getArg! 7).find? (·.isAppOf ``Strata.Semantics.Monadic.iter)).isSome

/-- Rounds of `lean_vcgen_step_round` on every goal that is a machine iteration, at most `n` in
    total; then `lean_vcgen_step_vcgen` on every goal that is still a `Std.WP.wp` goal. -/
elab "lean_vcgen_step_rounds " n:num : tactic => do
  let mut todo ← getGoals
  let mut leaves : Array MVarId := #[]
  let mut budget := n.getNat
  while !todo.isEmpty do
    let mut next := []
    for g in todo do
      if ← g.isAssigned then continue
      let t ← g.withContext do whnfR (← instantiateMVars (← g.getType))
      if iterGoal t then
        if budget == 0 then throwError "lean_vcgen_step: more than {n.getNat} machine steps"
        budget := budget - 1
        next := next ++ (← evalTacticAt (← `(tactic| lean_vcgen_step_round)) g)
      else if t.isAppOf ``Std.WP.WP.wp then
        next := next ++ (← evalTacticAt (← `(tactic| lean_vcgen_step_vcgen)) g)
      else leaves := leaves.push g
    todo := next
  replaceMainGoal leaves.toList

/-- Runs `vcgen` on a main goal `wp c post E s` over Core's step semantics, after `lean_vcgen_norm`
    and the bridge, for at most `n` rounds (`lean_vcgen_step_rounds`). -/
macro "lean_vcgen_step_run " n:num : tactic => `(tactic| open Std.Internal.Order in (
  lean_vcgen_norm
  rw [Strata.Semantics.Monadic.wp_eq_stdWP]
  simp only [Core.Monadic.denoteStmt, Core.Monadic.denoteCFG, Imperative.Monadic.denote,
    Imperative.Monadic.MAnyConfig.ofConfig, Imperative.Monadic.MConfig.ofConfig,
    Imperative.Monadic.MCFGConfig.ofConfig]
  lean_vcgen_step_rounds $n))

end Imperative.Monadic.StdVCGenStep
