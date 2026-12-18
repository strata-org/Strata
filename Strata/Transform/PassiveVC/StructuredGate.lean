/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.PassiveVCGen
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.Transform.PassiveVC.StructuredDDR
import all Strata.Transform.PassiveVCBracketContractCorrect
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Transform.PassiveVCGenCoreProgramProps
import all Strata.Transform.ProcBodyVerify
import all Strata.Transform.StructuredToUnstructured
import all Strata.Transform.StructuredToUnstructuredCorrect
import all Strata.Transform.StructuredToUnstructuredNondetCorrect
import all Strata.Transform.StructuredToUnstructuredScopes
public import Strata.DL.Imperative.Stmt
public import Strata.Transform.PassiveVC.BoolConnectives
public import Strata.Transform.PassiveVC.DefNames
public import Strata.Transform.PassiveVC.Gate
public import Strata.Transform.PassiveVC.StructuredDDR
public import Strata.Transform.PassiveVC.Typing
public import Strata.Transform.PassiveVC.TypingDefs

/-! # The obligation body of a structured body calls only declared functions

The target gate `BlockInitEnvWF (wpTgtParams params)` of the obligation procedure asks that
every function its body calls be declared by `params`. Every operator of the obligation body is
an operator of the checking list `verifyStmts p body` or one of the Boolean connectives
`Bool.And`, `Bool.Or`, `Bool.Implies`, `Bool.Not`: the lowering, the bracket and `convert` keep
the operators of their input, passification renames and substitutes only variables, and the
definitional obligations build only connectives. The source gate declares the operators of the
checking list, and the factory resolves the connectives (`BoolConnectivesResolved`).

Key definitions: `BlkOps`, `OpsE`, `CmdOps`, `ConnOps`.

Key theorems: `stmtsToBlocks_ops`, `stmtsToCFG_ops`, `structured_pcfg_ops` (lowering, bracket
and conversion), `passifyWith_ops` (passification), `defObligations_ops` (definitional
obligations), `structured_gate`. -/

/-! ## `stmtsToBlocks` keeps the operators of its input -/

namespace StructuredToUnstructuredCorrect.S2UTrace
open Imperative Imperative.StructuredToUnstructured
public section

/-- The commands of a block have their operators in `D`, and so has its branch condition. -/
@[expose] def BlkOps {CmdT : Type} [HasOpsImp Core.Expression CmdT]
    (D : Core.Expression.Ident → Prop) (b : BasicBlock String CmdT Core.Expression) : Prop :=
  (∀ c ∈ b.cmds, ∀ o ∈ HasOpsImp.getOps (P := Core.Expression) c, D o) ∧
    ∀ e lt lf md, b.transfer = .condGoto e lt lf md →
      ∀ o ∈ HasOps.getOps (P := Core.Expression) e, D o

/-- The blocks a flush emits have the pending commands, and go to the continuation or take the
    given transfer. -/
private theorem flush_shape (pfx k : String) (accum : List (Cmd Core.Expression))
    (tr? : Option (TransferCmd String Core.Expression)) (gen gen' : StringGenState)
    (entry : String) (blocks : BasicBlocks String (Cmd Core.Expression) Core.Expression)
    (h : flushCmds pfx accum tr? k gen = ((entry, blocks), gen')) :
    ∀ lb ∈ blocks, lb.2.cmds = accum.reverse ∧
      (lb.2.transfer = .jump k ∨ tr? = some lb.2.transfer) := by
  unfold flushCmds at h
  cases tr? with
  | none =>
    simp only at h
    split at h
    · simp only [pure, StateT.pure] at h
      injection h with hpair _
      injection hpair with _ hblocks
      subst hblocks
      simp
    · simp only [bind, StateT.bind, pure, StateT.pure, Id] at h
      injection h with hpair _
      injection hpair with _ hblocks
      subst hblocks
      simp
  | some tr =>
    simp only [bind, StateT.bind, pure, StateT.pure, Id] at h
    injection h with hpair _
    injection hpair with _ hblocks
    subst hblocks
    simp

/-- `BlkOps` of the blocks a flush emits, from the pending commands and the given transfer. -/
private theorem flush_ops {D : Core.Expression.Ident → Prop} {pfx k : String}
    {accum : List (Cmd Core.Expression)}
    {tr? : Option (TransferCmd String Core.Expression)} {gen gen' : StringGenState}
    {entry : String} {blocks : BasicBlocks String (Cmd Core.Expression) Core.Expression}
    (h : flushCmds pfx accum tr? k gen = ((entry, blocks), gen'))
    (ha : ∀ c ∈ accum, ∀ o ∈ Cmd.getOps c, D o)
    (ht : ∀ e lt lf md, tr? = some (.condGoto e lt lf md) →
      ∀ o ∈ HasOps.getOps (P := Core.Expression) e, D o) :
    ∀ lb ∈ blocks, BlkOps D lb.2 := fun lb hlb => by
  obtain ⟨hc, htr⟩ := flush_shape pfx k accum tr? gen gen' entry blocks h lb hlb
  refine ⟨fun c hc' o ho => ha c (by rw [hc] at hc'; exact List.mem_reverse.1 hc') o ho,
    fun e lt lf md he o ho => ?_⟩
  rcases htr with htr | htr
  · rw [he, TransferCmd.jump_eq_condGoto] at htr
    simp only [TransferCmd.condGoto.injEq] at htr
    rw [htr.1] at ho
    simp [HasBool.tt, Core.Core.true, Lambda.LExpr.boolConst, HasOps.getOps] at ho
  · exact ht e lt lf md (he ▸ htr) o ho

/-- **The lowering references only the operators of its input**: every block of the lowering of
    a loop-free list has its commands' and its branch condition's operators among those of the
    pending commands and of the list. -/
theorem stmtsToBlocks_ops (D : Core.Expression.Ident → Prop) (k : String)
    (ss : List (Stmt Core.Expression (Cmd Core.Expression)))
    (exitConts : List (Option String × String))
    (accum : List (Cmd Core.Expression)) (gen gen' : StringGenState) (entry : String)
    (blocks : BasicBlocks String (Cmd Core.Expression) Core.Expression)
    (h : stmtsToBlocks k ss exitConts accum gen = ((entry, blocks), gen'))
    (hnl : Block.noLoops ss = true) (ha : ∀ c ∈ accum, ∀ o ∈ Cmd.getOps c, D o)
    (hs : ∀ o ∈ Block.getOps ss, D o) : ∀ lb ∈ blocks, BlkOps D lb.2 := by
  induction k, ss, exitConts, accum using stmtsToBlocks.induct
    generalizing gen gen' entry blocks with
  | case1 | case6 =>
    unfold stmtsToBlocks at h
    exact flush_ops h ha nofun
  | case2 k exitConts accum c rest ih =>
    unfold stmtsToBlocks at h
    simp only [Block.getOps, Stmt.getOps, List.mem_append] at hs
    refine ih gen gen' entry blocks h
      (by rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2) (fun c' hc' o ho => ?_)
      fun o ho => hs o (.inr ho)
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact hs o (.inl ho)
    · exact ha c' hc' o ho
  | case3 k exitConts accum l body md rest ihR ihB =>
    obtain ⟨next, restBlocks, genRest, bodyEntry, bodyBlocks, genBody,
        accumEntry, accumBlocks, genFlush, hrestEq, hbodyEq, hflushEq,
        -, -, hshape⟩ :=
      blockDecompose' k gen gen' entry blocks accum l body md exitConts rest h
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_block] at hnl
    simp only [Block.getOps, Stmt.getOps, List.mem_append] at hs
    have hR := ihR gen genRest next restBlocks hrestEq hnl.2 nofun fun o ho => hs o (.inr ho)
    have hB := ihB next genRest genBody bodyEntry bodyBlocks hbodyEq hnl.1 nofun
      fun o ho => hs o (.inl ho)
    have hA := flush_ops hflushEq ha nofun
    have hL : BlkOps D ({ cmds := [], transfer := .jump bodyEntry } :
        BasicBlock String (Cmd Core.Expression) Core.Expression) :=
        ⟨nofun, fun e lt lf md he o ho => by
      rw [TransferCmd.jump_eq_condGoto] at he
      simp only [TransferCmd.condGoto.injEq] at he
      rw [← he.1] at ho
      simp [HasBool.tt, Core.Core.true, Lambda.LExpr.boolConst, HasOps.getOps] at ho⟩
    rcases hshape with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · intro lb hlb
      simp only [List.mem_append] at hlb
      rcases hlb with (h1 | h1) | h1
      · exact hA lb h1
      · exact hB lb h1
      · exact hR lb h1
    · intro lb hlb
      simp only [List.mem_append, List.mem_singleton] at hlb
      rcases hlb with ((h1 | rfl) | h1) | h1
      · exact hA _ h1
      · exact hL
      · exact hB lb h1
      · exact hR lb h1
  | case4 k exitConts accum c t f md rest ihR ihT ihF =>
    cases c with
    | det g =>
      obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
          accumBlocks, genRest, genCurrent, genThen, genElse, genFlush, accumEntry,
          hrestEq, -, hthenEq, helseEq, hflushEq, -, -, rfl⟩ :=
        iteDecompose k gen gen' entry blocks accum g t f md exitConts rest h
      rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
      simp only [Block.getOps, Stmt.getOps, ExprOrNondet.getOps, List.mem_append] at hs
      have hR := ihR gen genRest next restBlocks hrestEq hnl.2 nofun fun o ho => hs o (.inr ho)
      have hT := ihT next genCurrent genThen thenEntry thenBlocks hthenEq hnl.1.1 nofun
        fun o ho => hs o (.inl (.inl (.inr ho)))
      have hF := ihF next genThen genElse elseEntry elseBlocks helseEq hnl.1.2 nofun
        fun o ho => hs o (.inl (.inr ho))
      have hA := flush_ops hflushEq ha fun e lt lf md he o ho => by
        simp only [Option.some.injEq, TransferCmd.condGoto.injEq] at he
        rw [← he.1] at ho
        exact hs o (.inl (.inl (.inl ho)))
      intro lb hlb
      simp only [List.mem_append] at hlb
      rcases hlb with ((h1 | h1) | h1) | h1
      · exact hA lb h1
      · exact hT lb h1
      · exact hF lb h1
      · exact hR lb h1
    | nondet =>
      obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
          accumBlocks, genRest, genCurrent, genThen, genElse,
          hrestEq, -, hthenEq, helseEq, hflushEq, rfl⟩ :=
        iteNondetDecompose k gen gen' entry blocks accum t f md exitConts rest h
      rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
      simp only [Block.getOps, Stmt.getOps, ExprOrNondet.getOps, List.mem_append,
        List.nil_append] at hs
      have hR := ihR gen genRest next restBlocks hrestEq hnl.2 nofun fun o ho => hs o (.inr ho)
      have hT := ihT next genCurrent genThen thenEntry thenBlocks hthenEq hnl.1.1 nofun
        fun o ho => hs o (.inl (.inl ho))
      have hF := ihF next genThen genElse elseEntry elseBlocks helseEq hnl.1.2 nofun
        fun o ho => hs o (.inl (.inr ho))
      have hA := flush_ops hflushEq (fun c hc o ho => by
          rcases List.mem_append.1 hc with hc | hc
          · exact ha c hc o ho
          · rw [List.mem_singleton.1 hc] at ho
            simp [Cmd.getOps] at ho) fun e lt lf md he o ho => by
        simp only [Option.some.injEq, TransferCmd.condGoto.injEq] at he
        rw [← he.1] at ho
        simp [HasFvar.mkFvar, HasOps.getOps] at ho
      intro lb hlb
      simp only [List.mem_append] at hlb
      rcases hlb with ((h1 | h1) | h1) | h1
      · exact hA lb h1
      · exact hT lb h1
      · exact hF lb h1
      · exact hR lb h1
  | case5 =>
    rw [Block.noLoops_cons, Stmt.noLoops_loop] at hnl
    cases hnl

end
end StructuredToUnstructuredCorrect.S2UTrace

/-! ## The lowering, the bracket and `convert` keep the operators -/

namespace Core.PassiveVC
open Imperative Imperative.StructuredToUnstructured StructuredToUnstructuredCorrect.S2UTrace
public section

mutual
/-- The embedding of a statement keeps its operators. -/
private theorem embedStmt_getOps (s : Stmt Expression (Cmd Expression)) :
    Stmt.getOps (C := CmdExt Expression) (embedStmt s) = Stmt.getOps (C := Cmd Expression) s := by
  match s with
  | .cmd c => rfl
  | .block lbl ss md =>
    simp only [embedStmt, Stmt.getOps]
    exact embedStmts_getOps ss
  | .ite cond tss ess md =>
    simp only [embedStmt, Stmt.getOps]
    rw [embedStmts_getOps tss, embedStmts_getOps ess]
  | .loop g m inv body md =>
    simp only [embedStmt, Stmt.getOps]
    rw [embedStmts_getOps body]
  | .exit lbl md => rfl
termination_by structural s

/-- The embedding of a list keeps its operators. -/
private theorem embedStmts_getOps (ss : List (Stmt Expression (Cmd Expression))) :
    Block.getOps (C := CmdExt Expression) (embedStmts ss) =
      Block.getOps (C := Cmd Expression) ss := by
  match ss with
  | [] => rfl
  | s :: rest =>
    simp only [embedStmts, Block.getOps]
    rw [embedStmt_getOps s, embedStmts_getOps rest]
termination_by structural ss
end

/-- **The lowering of a call-free, loop-free list references only its operators**: every block
    of `stmtsToCFG ss` has its commands' and branch condition's operators in `D` when the
    operators of `ss` are. -/
theorem stmtsToCFG_ops (D : Expression.Ident → Prop) (ss : Statements)
    (hnc : Statements.noCalls ss = Bool.true) (hnl : Block.noLoops ss = Bool.true)
    (hs : ∀ o ∈ Block.getOps ss, D o) :
    ∀ lb ∈ (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).blocks,
      BlkOps D lb.2 := by
  obtain ⟨bs, -, hemb⟩ := Core.noCalls_projectStmts hnc
  have hnlB : Block.noLoops bs = Bool.true := by rw [← embedStmts_noLoops, hemb]; exact hnl
  have hsB : ∀ o ∈ Block.getOps bs, D o := fun o ho =>
    hs o (by rw [← hemb, embedStmts_getOps]; exact ho)
  have hg : Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss =
      embedCFG (Imperative.stmtsToCFG bs) := by
    rw [← hemb]; exact Imperative.stmtsToCFG_embed bs hnlB
  let r := stmtsToBlocks (StringGenState.gen endPrefix StringGenState.emp).1 bs
    ([] : List (Option String × String)) ([] : List (Cmd Expression))
    (StringGenState.gen endPrefix StringGenState.emp).2
  have hcfg : Imperative.stmtsToCFG bs = { entry := r.1.1, blocks := r.1.2 ++
      [((StringGenState.gen endPrefix StringGenState.emp).1,
        { cmds := [], transfer := .finish .empty })] } := by
    simp [Imperative.stmtsToCFG, stmtsToCFGM]; rfl
  have hr := stmtsToBlocks_ops D _ bs [] [] _ r.2 r.1.1 r.1.2 rfl hnlB nofun hsB
  rw [hg, hcfg]
  intro lb hlb
  simp only [embedCFG, List.mem_map, List.mem_append, List.mem_singleton] at hlb
  obtain ⟨lb0, h0, rfl⟩ := hlb
  have hb : BlkOps D lb0.2 := by
    rcases h0 with h0 | rfl
    · exact hr lb0 h0
    · exact ⟨nofun, fun _ _ _ _ h => nomatch h⟩
  refine ⟨fun c hc o ho => ?_, fun e lt lf md he => hb.2 e lt lf md he⟩
  simp only [embedBasicBlock, List.mem_map] at hc
  obtain ⟨c0, hc0, rfl⟩ := hc
  exact hb.1 c0 hc0 o ho

/-- **`uniquifyLabels` keeps the operators**: only block and `exit` labels change. -/
private theorem uniquifyLabels_getOps (env : List (String × String)) (ss : Statements)
    (st : Std.HashSet String × Std.HashMap String Nat) :
    Block.getOps ((uniquifyLabels env ss).run st).1 = Block.getOps ss := by
  revert env st
  induction [], ss using uniquifyLabels.induct with
  | case1 =>
    intro env st
    simp only [uniquifyLabels]
    rfl
  | case2 _ rest l b md ihR _ ihB =>
    intro env st
    obtain ⟨l', st1, heq⟩ : ∃ l' st1, (uniquifyLabels env (.block l b md :: rest)).run st =
        (.block l' ((uniquifyLabels ((l, l') :: env) b).run st1).1 md ::
          ((uniquifyLabels env rest).run ((uniquifyLabels ((l, l') :: env) b).run st1).2).1,
         ((uniquifyLabels env rest).run ((uniquifyLabels ((l, l') :: env) b).run st1).2).2) := by
      rw [uniquifyLabels]
      simp only [StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind]
      split
      split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    rw [heq]
    simp only [Block.getOps, Stmt.getOps, ihB, ihR]
  | case3 _ rest l md ihR =>
    intro env st
    obtain ⟨st1, heq⟩ : ∃ st1, (uniquifyLabels env (.exit l md :: rest)).run st =
        (.exit ((env.lookup l).getD l) md :: ((uniquifyLabels env rest).run st1).1,
         ((uniquifyLabels env rest).run st1).2) := by
      rw [uniquifyLabels]; exact ⟨_, rfl⟩
    rw [heq]
    simp only [Block.getOps, Stmt.getOps, ihR]
  | case4 _ rest c t f md ihR ihT ihF =>
    intro env st
    obtain ⟨st1, st2, st3, heq⟩ : ∃ st1 st2 st3,
        (uniquifyLabels env (.ite c t f md :: rest)).run st =
        (.ite c ((uniquifyLabels env t).run st1).1 ((uniquifyLabels env f).run st2).1 md ::
          ((uniquifyLabels env rest).run st3).1, ((uniquifyLabels env rest).run st3).2) :=
      by rw [uniquifyLabels]; exact ⟨_, _, _, rfl⟩
    rw [heq]
    simp only [Block.getOps, Stmt.getOps, ihT, ihF, ihR]
  | case5 _ rest g m i b md ihR ihB =>
    intro env st
    obtain ⟨st1, st2, heq⟩ : ∃ st1 st2,
        (uniquifyLabels env (.loop g m i b md :: rest)).run st =
        (.loop g m i ((uniquifyLabels env b).run st1).1 md ::
          ((uniquifyLabels env rest).run st2).1, ((uniquifyLabels env rest).run st2).2) :=
      by rw [uniquifyLabels]; exact ⟨_, _, rfl⟩
    rw [heq]
    simp only [Block.getOps, Stmt.getOps, ihB, ihR]
  | case6 _ rest s h1 h2 h3 h4 ihR =>
    intro env st
    obtain ⟨st1, heq⟩ : ∃ st1, (uniquifyLabels env (s :: rest)).run st =
        (s :: ((uniquifyLabels env rest).run st1).1, ((uniquifyLabels env rest).run st1).2) := by
      cases s with
      | block => exact (h1 _ _ _ rfl).elim
      | exit => exact (h2 _ _ rfl).elim
      | ite => exact (h3 _ _ _ _ rfl).elim
      | loop => exact (h4 _ _ _ _ _ rfl).elim
      | cmd => rw [uniquifyLabels] <;> first | exact ⟨_, rfl⟩ | nofun
    rw [heq]
    simp only [Block.getOps, ihR]

/-- Renaming variables by variables adds no operator. -/
private theorem renames_expr_ops (env : Renames) (e : Expression.Expr) :
    ∀ o ∈ Lambda.LExpr.getOps (env.expr e), o ∈ Lambda.LExpr.getOps e := by
  unfold Renames.expr
  split
  · exact fun _ h => h
  · refine Lambda.LExpr.getOps_substFvarsBy (fun x v hv => ?_) e
    simp only [Option.map_eq_some_iff] at hv
    obtain ⟨_, -, rfl⟩ := hv
    simp

mutual
/-- A statement's image under `uniquifyInits` has no operator the statement lacks. -/
private theorem StmtRelI.getOps {F : String → Prop} {R R' : Renames} {st st' : UState}
    {s s' : Statement} (h : StmtRelI F R st s s' R' st') :
    ∀ o ∈ Stmt.getOps s', o ∈ Stmt.getOps s := by
  cases h with
  | @initRen _ _ _ _ e _ _ _ _ _ _ =>
    cases e
    · exact renames_expr_ops _ _
    · exact fun _ h => h
  | @initKeep _ _ _ _ e _ _ =>
    cases e
    · exact renames_expr_ops _ _
    · exact fun _ h => h
  | set => exact renames_expr_ops _ _
  | havoc => exact fun _ h => h
  | assert => exact renames_expr_ops _ _
  | check => exact renames_expr_ops _ _
  | assume => exact renames_expr_ops _ _
  | cover => exact renames_expr_ops _ _
  | exit => exact fun _ h => h
  | block hb => exact ListRelI.getOps hb
  | @ite _ _ _ _ _ _ c _ _ _ _ _ ht hf =>
    intro o ho
    simp only [Stmt.getOps, List.mem_append] at ho ⊢
    rcases ho with (ho | ho) | ho
    · cases c
      · exact .inl (.inl (renames_expr_ops _ _ o ho))
      · exact .inl (.inl ho)
    · exact .inl (.inr (ListRelI.getOps ht o ho))
    · exact .inr (ListRelI.getOps hf o ho)

/-- A list's image under `uniquifyInits` has no operator the list lacks. -/
private theorem ListRelI.getOps {F : String → Prop} {R R' : Renames} {st st' : UState}
    {ss ss' : Statements} (h : ListRelI F R st ss ss' R' st') :
    ∀ o ∈ Block.getOps ss', o ∈ Block.getOps ss := by
  cases h with
  | nil => exact fun _ h => h
  | cons hs hr =>
    intro o ho
    simp only [Block.getOps, List.mem_append] at ho ⊢
    exact ho.imp (StmtRelI.getOps hs o) (ListRelI.getOps hr o)
end

/-- The operators of a statement of a list are operators of the list. -/
private theorem getOps_of_mem {s : Statement} : ∀ {ss : Statements}, s ∈ ss →
    ∀ o ∈ Stmt.getOps s, o ∈ Block.getOps ss
  | _ :: _, .head _, o, ho => by simp only [Block.getOps, List.mem_append]; exact .inl ho
  | _ :: _, .tail _ h, o, ho => by
    simp only [Block.getOps, List.mem_append]; exact .inr (getOps_of_mem h o ho)

/-- The operators of a concatenation are those of its parts. -/
private theorem getOps_append (a b : Statements) :
    Block.getOps (a ++ b) = Block.getOps a ++ Block.getOps b := by
  induction a with
  | nil => rfl
  | cons s a ih => simp only [List.cons_append, Block.getOps, ih, List.append_assoc]

/-- A command `commands` extracts is a statement of the list. -/
private theorem cmd_mem_of_commands {L : Statements} {c : Command} (h : c ∈ Statements.commands L) :
    Stmt.cmd c ∈ L := by
  simp only [Statements.commands, List.mem_filterMap] at h
  obtain ⟨s, hs, hc⟩ := h
  split at hc
  · cases hc
    exact hs
  · cases hc

/-- Every command the bracket of `verifyCFG` adds is a statement of `verifyStmts p body`. -/
private theorem reqs_ens_mem (p : Procedure) (body : Statements) :
    ∀ c ∈ (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++ requiresAssumes p.spec) ++
      ensuresCmds p.spec, Stmt.cmd c ∈ verifyStmts p body := by
  intro c hc
  rw [verifyStmts_split]
  simp only [List.mem_append] at hc ⊢
  rcases hc with ((hc | hc) | hc) | hc
  · exact .inl (.inl (.inl (cmd_mem_of_commands hc)))
  · exact .inl (.inl (.inr (cmd_mem_of_commands hc)))
  · exact .inl (.inr (List.mem_map_of_mem hc))
  · refine .inr (.inr (List.mem_map_of_mem ?_))
    simp only [ensuresCmds, Check.asserts, List.mem_map] at hc ⊢
    obtain ⟨x, hx, rfl⟩ := hc
    exact ⟨x, (List.mem_filter.1 hx).1, rfl⟩

/-- The negation of an expression has its operators and `Bool.Not`. -/
private theorem getOps_not (e : Expression.Expr) :
    ∀ o ∈ Lambda.LExpr.getOps (HasBoolOps.not (P := Expression) e),
      o ∈ Lambda.LExpr.getOps e ∨ o = (Lambda.boolNotFunc (T := Core.CoreLParams)).func.name := by
  intro o ho
  simp only [HasBoolOps.not] at ho
  split at ho
  · simp [Lambda.LExpr.boolConst] at ho
  · simp only [Lambda.LExpr.getOps, Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr,
      Lambda.LFuncDefined.opExpr, List.mem_append, List.mem_singleton] at ho
    exact ho.symm

/-- **The passive CFG of a structured body references only the operators of the checking list,
    and `Bool.Not`**: for a procedure `p` with the structured body `body` on which
    `procObligations` succeeds, the lowering `g` of `body` and the conversion `pcfg` of
    `verifyCFG p g`, every operator of every command of `pcfg` satisfies `D` when every operator
    of `verifyStmts p body` and `Bool.Not` do. -/
theorem structured_pcfg_ops {method : PassiveVCGen.VcMethod} {prefixes : List String}
    {p : Procedure} {avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    {body : Statements} {o : Bool} (hb : p.body = .structured body o)
    (h : procObligations method prefixes p avoid = .ok vc) {g : DetCFG}
    (hlow : lowerStructured p.header.name.name (structuredParams p) body = .ok g)
    {pcfg : PassiveVCGen.PCFG Expression}
    (hconv : StructuredToPassiveCFG.convert (verifyCFG p g) = .ok pcfg)
    (D : Expression.Ident → Prop) (hD : ∀ o ∈ Block.getOps (verifyStmts p body), D o)
    (hnot : D (Lambda.boolNotFunc (T := Core.CoreLParams)).func.name) :
    ∀ lb ∈ pcfg.blocks, ∀ c ∈ lb.2.cmds, ∀ o ∈ Cmd.getOps c, D o := by
  obtain ⟨-, -, -, hnc, hnl, -⟩ := procObligations_structured hb h
  obtain ⟨-, rfl⟩ := lowerStructured_ok hlow
  have hbody : ∀ o ∈ Block.getOps body, D o := fun o ho => hD o (by
    simp only [verifyStmts_split, getOps_append, List.mem_append]
    exact .inr (.inl ho))
  generalize hss1 : ((uniquifyLabels [] body).run ({}, {})).1 = ss1 at hconv
  have hk : KeepsShape body ss1 := hss1 ▸ uniquifyLabels_keeps [] body _
  have hops1 : Block.getOps ss1 = Block.getOps body := hss1 ▸ uniquifyLabels_getOps [] body _
  generalize hst0 : (({} : Std.HashSet String),
    Std.HashSet.ofList (Statements.varNames body ++ structuredParams p),
    ({} : Std.HashMap String Nat)) = st0 at hconv
  obtain ⟨R', hrel⟩ := uniquifyInits_listRelI (fun _ => True) {} ss1 st0 (hk.2.1.trans hnl)
    (hk.1.trans hnc) fun _ _ _ => trivial
  have hwf0 : UState.WF st0 := by subst hst0; intro n hn; simp at hn
  obtain ⟨hncS, hnlS, -⟩ := ListRelI.shape hrel hwf0
  have hops' := ListRelI.getOps hrel
  generalize ((uniquifyInits {} ss1).run st0).1 = ss' at hncS hnlS hops' hconv
  have hg := stmtsToCFG_ops D ss' hncS hnlS fun o ho => hbody o (hops1 ▸ hops' o ho)
  have hre := reqs_ens_mem p body
  generalize Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss' = g0 at hg hconv
  have hbr : ∀ lb ∈ (verifyCFG p g0).blocks, BlkOps D lb.2 := by
    intro lb hlb
    refine ⟨fun c hc o ho => ?_, fun e lt lf md he o ho => ?_⟩
    · rcases bracketCfgSpec_cmds lb hlb c hc with hc' | hc' | ⟨lb', hlb', hc'⟩
      · exact hD o (getOps_of_mem (hre c (List.mem_append_left _ hc')) o ho)
      · exact hD o (getOps_of_mem (hre c (List.mem_append_right _ hc')) o ho)
      · exact (hg lb' hlb').1 c hc' o ho
    · rcases bracketCfgSpec_mem hlb with ⟨lb0, h0, rfl⟩ | ⟨x, -, rfl⟩
      · rcases bracketBlock_condGoto he with he | he
        · exact (hg lb0 h0).2 e lt lf md he o ho
        · rw [he] at ho
          simp [HasBool.tt, Core.Core.true, Lambda.LExpr.boolConst, HasOps.getOps] at ho
      · cases he
  intro lb hlb c hc o ho
  rcases (convert_cmds hconv).1 lb hlb c hc with ⟨lb0, h0, hc0⟩ | ⟨lb0, h0, gd, lt, lf, md, ht, he⟩
  · exact (hbr lb0 h0).1 _ hc0 o ho
  · rcases he with rfl | rfl
    · exact (hbr lb0 h0).2 gd lt lf md ht o ho
    · rcases getOps_not gd o ho with ho | rfl
      · exact (hbr lb0 h0).2 gd lt lf md ht o ho
      · exact hnot

end
end Core.PassiveVC

/-! ## Passification keeps the operators -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- Every operator of `e` satisfies `D`. -/
@[expose] def OpsE (D : Expression.Ident → Prop) (e : Expression.Expr) : Prop :=
  ∀ o ∈ Lambda.LExpr.getOps e, D o

/-- Every operator of the command `c` satisfies `D`. -/
@[expose] def CmdOps (D : Expression.Ident → Prop) (c : Cmd Expression) : Prop :=
  ∀ o ∈ Cmd.getOps c, D o

section
variable {D : Expression.Ident → Prop}

/-- Substituting expressions whose operators satisfy `D` keeps the operators satisfying `D`. -/
private theorem OpsE.substFvars {e : Expression.Expr} (he : OpsE D e)
    {sm : Map Expression.Ident Expression.Expr} (hsm : ∀ x v, List.Mem (x, v) sm → OpsE D v) :
    OpsE D (Lambda.LExpr.substFvars e sm) := fun o ho => by
  rw [Lambda.LExpr.substFvars_eq_substFvarsBy (T := ⟨ExpressionMetadata, Unit⟩)] at ho
  rcases Lambda.LExpr.getOps_substFvarsBy_mem e _ o ho with ho | ⟨y, v, hv, ho⟩
  · exact he o ho
  · exact hsm y v (Map.find?_mem _ _ _ hv) o ho

/-- The free variable of an incarnation has no operator. -/
private theorem opsE_incFvar (nm : Naming) (tys : TyMap Expression) (x : Expression.Ident)
    (n : Nat) :
    OpsE D (incFvar nm tys x n) := fun o ho => by
  unfold incFvar at ho
  split at ho <;> simp [HasFvar.mkTypedFvar, HasFvar.mkFvar] at ho

/-- Renaming to incarnations keeps the operators satisfying `D`. -/
private theorem OpsE.rename {e : Expression.Expr} (he : OpsE D e) (nm : Naming)
    (tys : TyMap Expression)
    (m : IncMap Expression) : OpsE D (renameExpr nm tys m e) :=
  he.substFvars fun x v hp => by
    obtain ⟨x, -, he⟩ := List.mem_map.1 hp
    cases he
    exact opsE_incFvar nm tys x _

/-- An equality of expressions whose operators satisfy `D` has its operators satisfying `D`. -/
private theorem OpsE.eq {a b : Expression.Expr} (ha : OpsE D a) (hb : OpsE D b) :
    OpsE D (HasIntOps.eq a b) := fun o ho => by
  simp only [HasIntOps.eq, Lambda.LExpr.getOps, List.mem_append] at ho
  exact ho.elim (ha o) (hb o)

/-- `true` has no operator. -/
private theorem opsE_tt : OpsE D (HasBool.tt (P := Expression)) := fun _ h => by simp [HasBool.tt, Core.Core.true, Lambda.LExpr.boolConst] at h

/-- `false` has no operator. -/
private theorem opsE_ff : OpsE D (HasBool.ff (P := Expression)) := fun _ h => by simp [HasBool.ff, Core.Core.false, Lambda.LExpr.boolConst] at h

/-- The commands and definitions `processCmd` makes of a command whose operators satisfy `D`
    have their operators satisfying `D`. -/
private theorem processCmd_ops (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool)
    (k : Nat) (m : IncMap Expression) {c : Cmd Expression} (hc : CmdOps D c) :
    (∀ c' ∈ (processCmd nm tys inline k m c).2.2.1, CmdOps D c') ∧
      ∀ d ∈ (processCmd nm tys inline k m c).2.2.2.toList, OpsE D d.2 := by
  have hw : ∀ x rhs md, (∀ e, rhs = .det e → OpsE D e) →
      (∀ c' ∈ (processWrite nm tys inline k m x rhs md).2.2.1, CmdOps D c') ∧
      ∀ d ∈ (processWrite nm tys inline k m x rhs md).2.2.2.toList, OpsE D d.2 := by
    intro x rhs md he
    cases rhs with
    | det e =>
      simp only [processWrite]
      split
      · simp only [List.not_mem_nil, false_implies, implies_true, List.mem_singleton,
          forall_eq, true_and]
        exact (he e rfl).rename nm tys m
      · simp only [List.mem_singleton, forall_eq, List.not_mem_nil,
          false_implies, implies_true, and_true]
        exact (opsE_incFvar nm tys x k).eq ((he e rfl).rename nm tys m)
    | nondet => simp [processWrite]
  cases c with
  | init x ty rhs md => exact hw x rhs md fun e he => by subst he; exact hc
  | set x rhs md => exact hw x rhs md fun e he => by subst he; exact hc
  | assert l e md =>
    refine ⟨fun c' hc' => ?_, by simp [processCmd]⟩
    simp only [processCmd, List.mem_singleton] at hc'
    subst hc'
    exact OpsE.rename hc nm tys m
  | check l e md =>
    refine ⟨fun c' hc' => ?_, by simp [processCmd]⟩
    simp only [processCmd, List.mem_singleton] at hc'
    subst hc'
    exact OpsE.rename hc nm tys m
  | assume l e md =>
    refine ⟨fun c' hc' => ?_, by simp [processCmd]⟩
    simp only [processCmd, List.mem_singleton] at hc'
    subst hc'
    exact OpsE.rename hc nm tys m
  | cover l e md =>
    refine ⟨fun c' hc' => ?_, by simp [processCmd]⟩
    simp only [processCmd, List.mem_singleton] at hc'
    subst hc'
    exact OpsE.rename hc nm tys m

/-- The fold of `pcStep` over commands whose operators satisfy `D` keeps its outputs and
    definitions with operators satisfying `D`. -/
private theorem foldl_pcStep_ops (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) :
    ∀ (cs : List (Cmd Expression))
      (acc : Nat × IncMap Expression × Array (Cmd Expression) × Inlined Expression),
      (∀ c ∈ cs, CmdOps D c) →
      (∀ c ∈ acc.2.2.1.toList, CmdOps D c) → (∀ d ∈ acc.2.2.2.toList, OpsE D d.2) →
      (∀ c ∈ (cs.foldl (pcStep nm tys inline) acc).2.2.1.toList, CmdOps D c) ∧
        ∀ d ∈ (cs.foldl (pcStep nm tys inline) acc).2.2.2.toList, OpsE D d.2
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | c :: cs, acc, hcs, h1, h2 => by
    obtain ⟨hc, hd⟩ := processCmd_ops (D := D) nm tys inline acc.1 acc.2.1
      (hcs c List.mem_cons_self)
    refine foldl_pcStep_ops nm tys inline cs _ (fun c' h => hcs c' (List.mem_cons_of_mem _ h))
      (fun x hx => ?_) (fun d hd' => ?_)
    · simp only [pcStep, Array.toList_append, List.mem_append] at hx
      exact hx.elim (h1 x) (hc x)
    · simp only [pcStep, Array.toList_append, List.mem_append] at hd'
      exact hd'.elim (h2 d) (hd d)

/-- Every command of every body has its operators satisfying `D`. -/
@[expose] def BodiesOps (D : Expression.Ident → Prop)
    (bodies : Std.HashMap String (Array (Cmd Expression))) : Prop :=
  ∀ l, ∀ c ∈ (bodies.getD l #[]).toList, CmdOps D c

/-- Inserting a body whose commands have their operators satisfying `D` keeps `BodiesOps D`. -/
private theorem BodiesOps.insert {bodies : Std.HashMap String (Array (Cmd Expression))}
    (h : BodiesOps D bodies) {l : String} {a : Array (Cmd Expression)}
    (ha : ∀ c ∈ a.toList, CmdOps D c) : BodiesOps D (bodies.insert l a) := fun l' c hc => by
  rw [Std.HashMap.getD_insert] at hc
  split at hc
  · exact ha c hc
  · exact h l' c hc

/-- The equalities a join appends equate incarnations, which have no operator. -/
private theorem jSyncs_ops (nm : Naming) (tys : TyMap Expression)
    (joined : List (String × Expression.Ident × Nat)) (pexit : IncMap Expression) :
    ∀ c ∈ jSyncs nm tys joined pexit, CmdOps D c := by
  intro c hc
  simp only [jSyncs, List.mem_filterMap] at hc
  obtain ⟨⟨k, x, n⟩, -, hc⟩ := hc
  split at hc
  · cases hc
    exact (opsE_incFvar nm tys x n).eq (opsE_incFvar nm tys x _)
  · cases hc

/-- Appending a join's equalities to the predecessors' bodies keeps `BodiesOps D`. -/
private theorem jBodies_ops (nm : Naming) (tys : TyMap Expression)
    (joined : List (String × Expression.Ident × Nat)) :
    ∀ (pexits : List (String × IncMap Expression))
      (bodies : Std.HashMap String (Array (Cmd Expression))), BodiesOps D bodies →
      BodiesOps D (jBodies nm tys joined pexits bodies)
  | [], _, h => h
  | (pl, pe) :: ps, bodies, h => by
    unfold jBodies
    rw [List.foldl_cons]
    refine jBodies_ops nm tys joined ps _ (h.insert fun c hc => ?_)
    simp only [Array.toList_append, List.mem_append] at hc
    exact hc.elim (h pl c) (jSyncs_ops nm tys joined pe c)

/-- The bodies and the marks of a block's entry state have their operators satisfying `D`. -/
private theorem entryParts_ops (nm : Naming) (tys : TyMap Expression)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)
    {st : PState Expression} (h : BodiesOps D st.bodies) (l : String) :
    BodiesOps D (entryParts nm tys sameDef dbu preds idom st l).2.1 ∧
      ∀ c ∈ (entryParts nm tys sameDef dbu preds idom st l).2.2.2.toList, CmdOps D c := by
  unfold entryParts
  split
  · exact ⟨h, by simp⟩
  · exact ⟨h, by simp⟩
  · refine ⟨jBodies_ops nm tys _ _ _ h, fun c hc => ?_⟩
    simp only [joinParts] at hc
    split at hc
    · cases hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact opsE_tt

/-- The fold invariant: bodies and inlined definitions have their operators satisfying `D`. -/
@[expose] def OInv (D : Expression.Ident → Prop) (st : PState Expression) : Prop :=
  BodiesOps D st.bodies ∧ ∀ d ∈ st.inlined.toList, OpsE D d.2

/-- Passifying one block whose commands have their operators satisfying `D` keeps `OInv D`. -/
private theorem passifyLabel_oInv (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (blocks : Std.HashMap String (PBlock Expression))
    (hblk : ∀ l b, blocks.get? l = some b → ∀ c ∈ b.cmds, CmdOps D c)
    (preds : Std.HashMap String (List String))
    (idom : Std.HashMap String String) {st : PState Expression} (h : OInv D st) (l : String) :
    OInv D (passifyLabel nm tys inline sameDef dbu blocks preds idom st l) := by
  rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st l]
  obtain ⟨hb, hm⟩ := entryParts_ops (D := D) nm tys sameDef dbu preds idom h.1 l
  generalize entryParts nm tys sameDef dbu preds idom st l = J at hb hm
  unfold blockStep
  split
  · exact ⟨hb, h.2⟩
  · rename_i b hgb
    rw [processCmds_eq]
    obtain ⟨ho, hd⟩ := foldl_pcStep_ops (D := D) nm tys inline b.cmds (J.2.2.1, J.1, #[], #[])
      (hblk l b hgb) (by simp) (by simp)
    refine ⟨hb.insert fun c hc => ?_, fun d hd' => ?_⟩
    · simp only [Array.toList_append, List.mem_append] at hc
      exact (hc.elim (fun h => h.elim (hb l c) (hm c)) (ho c))
    · simp only [Array.toList_append, List.mem_append] at hd'
      exact hd'.elim (h.2 d) (hd d)

/-- Passifying blocks whose commands have their operators satisfying `D` keeps `OInv D`. -/
private theorem foldl_passifyLabel_oInv (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) (sameDef : Expression.Expr → Expression.Expr → Bool)
    (dbu : Bool) (blocks : Std.HashMap String (PBlock Expression))
    (hblk : ∀ l b, blocks.get? l = some b → ∀ c ∈ b.cmds, CmdOps D c)
    (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String) :
    ∀ (L : List String) (st : PState Expression), OInv D st →
      OInv D (L.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st)
  | [], _, h => h
  | l :: L, _, h => foldl_passifyLabel_oInv nm tys inline sameDef dbu blocks hblk preds idom L _
      (passifyLabel_oInv nm tys inline sameDef dbu blocks hblk preds idom h l)

/-- Substituting inlined definitions whose operators satisfy `D` keeps the operators
    satisfying `D`. -/
private theorem OpsE.substInlined {e : Expression.Expr} (he : OpsE D e)
    {sm : Std.HashMap String Expression.Expr} (hsm : ∀ k v, sm.get? k = some v → OpsE D v) :
    OpsE D (substInlined sm e) := by
  unfold PassiveVCGen.substInlined
  dsimp only
  split
  · exact he
  · refine he.substFvars fun x v hp => ?_
    obtain ⟨x', -, hx'⟩ := List.mem_filterMap.1 hp
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hx'
    obtain ⟨w, hw, rfl, rfl⟩ := hx'
    exact hsm _ _ hw

/-- The closed inlined definitions have their operators satisfying `D`. -/
private theorem foldl_sm_ops : ∀ (L : List (Expression.Ident × Expression.Expr))
    (sm : Std.HashMap String Expression.Expr), (∀ d ∈ L, OpsE D d.2) →
    (∀ k v, sm.get? k = some v → OpsE D v) →
    ∀ k v, (L.foldl (fun sm (v, e) => sm.insert (toString v) (substInlined sm e)) sm).get? k =
      some v → OpsE D v
  | [], _, _, h => h
  | (y, e) :: L, sm, hL, h => foldl_sm_ops L _ (fun d hd => hL d (List.mem_cons_of_mem _ hd))
      (fun k v hk => by
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hk
        split at hk
        · cases hk
          exact (hL (y, e) List.mem_cons_self).substInlined h
        · exact h k v (by rwa [Std.HashMap.get?_eq_getElem?]))

/-- **Passification adds no operator but those of `D`**: when every command of `p` has its
    operators satisfying `D`, so has every command of its passification. -/
theorem passifyWith_ops {p : PCFG Expression} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {dbu : Bool} {nm : Naming}
    {pq : Passified Expression} (h : passifyWith p inline sameDef dbu nm = .ok pq)
    (hp : ∀ lb ∈ p.blocks, ∀ c ∈ lb.2.cmds, CmdOps D c) :
    ∀ l b, pq.cfg.blockMap.get? l = some b → ∀ c ∈ b.cmds, CmdOps D c := by
  obtain ⟨hrep, -, rfl⟩ := passifyWith_ok h
  have hsplit : ∀ l b, (splitCriticalEdges p).blockMap.get? l = some b →
      ∀ c ∈ b.cmds, CmdOps D c := fun l b hb c hc => by
    obtain ⟨lb0, h0, hc0⟩ := (split_cmds (nodup_of_repeatedLabel hrep)).1 _ (blockMap_get hb) c hc
    exact hp lb0 h0 c hc0
  intro l b hb c hc
  have hm := blockMap_get hb
  simp only [List.mem_filterMap, Option.map_eq_some_iff] at hm
  obtain ⟨l', -, b', -, rfl, rfl⟩ := hm
  have hI := foldl_passifyLabel_oInv (D := D) nm (collectTypes (splitCriticalEdges p)) inline
    sameDef dbu (splitCriticalEdges p).blockMap hsplit (splitCriticalEdges p).predMap
    (CFG.computeIdomsDag (topoOrder (splitCriticalEdges p)) (splitCriticalEdges p).predMap
      (splitCriticalEdges p).entry) (topoOrder (splitCriticalEdges p))
    { counter := 1, exits := {}, counters := {}, bodies := {} }
    ⟨fun l c hc => by simp at hc, fun d hd => by simp at hd⟩
  generalize (topoOrder (splitCriticalEdges p)).foldl _ _ = st at hI hc
  have hsm := foldl_sm_ops (D := D) st.inlined.toList {} hI.2
    (fun k v hk => by simp at hk)
  rw [← Array.foldl_toList] at hc
  generalize (st.inlined.toList.foldl _ (∅ : Std.HashMap String Expression.Expr)) = sm
    at hsm hc
  dsimp only at hc
  split at hc
  · exact hI.1 _ c hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    have h0 := hI.1 _ c0 hc0
    cases c0 with
    | assert l e md => exact (show OpsE D e from h0).substInlined hsm
    | check l e md => exact (show OpsE D e from h0).substInlined hsm
    | assume l e md => exact (show OpsE D e from h0).substInlined hsm
    | cover l e md => exact (show OpsE D e from h0).substInlined hsm
    | init => exact h0
    | set => exact h0
end

end
end Core.PassiveVC

/-! ## The definitional obligations add only Boolean connectives -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- The names of the Boolean connectives the definitional obligations build satisfy `D`. -/
structure ConnOps (D : Expression.Ident → Prop) : Prop where
  and_ : D (Lambda.boolAndFunc (T := CoreLParams)).func.name
  or_ : D (Lambda.boolOrFunc (T := CoreLParams)).func.name
  imp : D (Lambda.boolImpliesFunc (T := CoreLParams)).func.name

section
variable {D : Expression.Ident → Prop} (hC : ConnOps D)
include hC

/-- A conjunction of expressions with operators in `D` has its operators in `D`. -/
private theorem OpsE.and {a b : Expression.Expr} (ha : OpsE D a) (hb : OpsE D b) :
    OpsE D (HasBoolOps.and a b) := fun o ho => by
  simp only [HasBoolOps.and, Lambda.LExpr.getOps, Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr,
    Lambda.LFuncDefined.opExpr, List.mem_append, List.mem_singleton] at ho
  rcases ho with (rfl | ho) | ho
  · exact hC.and_
  · exact ha o ho
  · exact hb o ho

/-- A disjunction of expressions with operators in `D` has its operators in `D`. -/
private theorem OpsE.or {a b : Expression.Expr} (ha : OpsE D a) (hb : OpsE D b) :
    OpsE D (HasBoolOps.or a b) := fun o ho => by
  simp only [HasBoolOps.or, Lambda.LExpr.getOps, Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr,
    Lambda.LFuncDefined.opExpr, List.mem_append, List.mem_singleton] at ho
  rcases ho with (rfl | ho) | ho
  · exact hC.or_
  · exact ha o ho
  · exact hb o ho

/-- An implication between expressions with operators in `D` has its operators in `D`. -/
private theorem OpsE.imp {a b : Expression.Expr} (ha : OpsE D a) (hb : OpsE D b) :
    OpsE D (HasBoolOps.imp a b) := fun o ho => by
  simp only [HasBoolOps.imp, Lambda.LExpr.getOps, Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr,
    Lambda.LFuncDefined.opExpr, List.mem_append, List.mem_singleton] at ho
  rcases ho with (rfl | ho) | ho
  · exact hC.imp
  · exact ha o ho
  · exact hb o ho

/-- The conjunction of a list of expressions with operators in `D` has its operators in `D`. -/
private theorem opsE_conjoin :
    ∀ {l : List Expression.Expr}, (∀ e ∈ l, OpsE D e) → OpsE D (conjoin l)
  | [], _ => opsE_tt
  | [e], h => h e List.mem_cons_self
  | e :: _ :: _, h => OpsE.and hC (h e List.mem_cons_self)
      (opsE_conjoin fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The disjunction of a list of expressions with operators in `D` has its operators in `D`. -/
private theorem opsE_disjoin :
    ∀ {l : List Expression.Expr}, (∀ e ∈ l, OpsE D e) → OpsE D (disjoin l)
  | [], _ => opsE_ff
  | [e], h => h e List.mem_cons_self
  | e :: _ :: _, h => OpsE.or hC (h e List.mem_cons_self)
      (opsE_disjoin fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The assumption-only WP of commands with operators in `D` has its operators in `D`. -/
private theorem opsE_wpAssumes {β : Expression.Expr} (hβ : OpsE D β) :
    ∀ {cs : List (Cmd Expression)}, (∀ c ∈ cs, CmdOps D c) → OpsE D (wpAssumes cs β)
  | [], _ => hβ
  | c :: cs, h => by
    have ih := opsE_wpAssumes hβ (cs := cs) fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    cases c with
    | assume l e md => exact OpsE.imp hC (h _ List.mem_cons_self) ih
    | _ => exact ih

/-- The WP up to an assertion of commands with operators in `D` has its operators in `D`. -/
private theorem opsE_wpToTarget (idx : Nat) :
    ∀ {cs : List (Cmd Expression)} (cur : Nat), (∀ c ∈ cs, CmdOps D c) →
      OpsE D (wpToTarget idx cs cur)
  | [], _, _ => opsE_tt
  | c :: cs, cur, h => by
    have ih := fun cur' => opsE_wpToTarget idx (cs := cs) cur'
      fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    cases c with
    | assume l e md => exact OpsE.imp hC (h _ List.mem_cons_self) (ih cur)
    | assert l e md | check l e md =>
      simp only [wpToTarget]
      split
      · exact h _ List.mem_cons_self
      · exact ih _
    | _ => exact ih cur
end

section
variable {D : Expression.Ident → Prop}

/-- A Boolean variable has no operator. -/
private theorem opsE_boolVar (x : Expression.Ident) :
    OpsE D (HasFvar.mkTypedFvar (P := Expression) x HasBool.boolTy) := fun _ h => by simp [HasFvar.mkTypedFvar] at h

/-- The SP loop's state within a block: definitions, precondition, facts and recorded entries
    with operators satisfying `D`. -/
@[expose] def SPInOps (D : Expression.Ident → Prop) (s : SPInner) : Prop :=
  (∀ d ∈ s.1.toList, OpsE D d.2) ∧ OpsE D s.2.2.2.1 ∧ OpsE D s.2.2.2.2.1 ∧
    ∀ k v, s.2.2.1.get? k = some v → OpsE D v.1 ∧ OpsE D v.2.1

/-- One command of the SP loop with operators in `D` keeps `SPInOps D`. -/
private theorem spCmdStep_ops (hC : ConnOps D) (naming : Naming) (labelKey : String → String)
    (label : String) {s : SPInner} (hs : SPInOps D s) {c : Cmd Expression} (hc : CmdOps D c) :
    SPInOps D (spCmdStep naming labelKey label s c) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  cases c with
  | assume l e md =>
    refine ⟨fun d hd => ?_, opsE_boolVar _, opsE_boolVar _, h4⟩
    simp only [spCmdStep, Array.toList_push, List.mem_append, List.mem_singleton] at hd
    rcases hd with (hd | rfl) | rfl
    · exact h1 d hd
    · exact OpsE.and hC h2 hc
    · exact OpsE.and hC h3 hc
  | init => exact ⟨h1, h2, h3, h4⟩
  | set => exact ⟨h1, h2, h3, h4⟩
  | _ =>
    refine ⟨h1, h2, h3, fun key v hv => ?_⟩
    simp only [spCmdStep, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hv
    split at hv
    · cases hv
      exact ⟨h3, h2⟩
    · exact h4 key v (by rwa [Std.HashMap.get?_eq_getElem?])

/-- The SP loop over commands with operators in `D` keeps `SPInOps D`. -/
private theorem foldl_spCmdStep_ops (hC : ConnOps D) (naming : Naming) (labelKey : String → String)
    (label : String) :
    ∀ (cs : List (Cmd Expression)) (s : SPInner), SPInOps D s → (∀ c ∈ cs, CmdOps D c) →
      SPInOps D (cs.foldl (spCmdStep naming labelKey label) s)
  | [], _, hs, _ => hs
  | c :: cs, _, hs, hcs => foldl_spCmdStep_ops hC naming labelKey label cs _
      (spCmdStep_ops hC naming labelKey label hs (hcs c List.mem_cons_self))
      fun c' h => hcs c' (List.mem_cons_of_mem _ h)

/-- The SP loop's state between blocks: definitions, recorded preconditions and facts, and
    recorded entries with operators satisfying `D`. -/
@[expose] def SPOutOps (D : Expression.Ident → Prop) (s : SPOuter) : Prop :=
  (∀ d ∈ s.1.toList, OpsE D d.2) ∧ (∀ l e, s.2.2.1.get? l = some e → OpsE D e) ∧
    (∀ l e, s.2.2.2.1.get? l = some e → OpsE D e) ∧
    ∀ k v, s.2.2.2.2.2.get? k = some v → OpsE D v.1 ∧ OpsE D v.2.1

/-- A map insertion keeps a property of the looked-up values. -/
private theorem get?_insert_of {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {Q : β → Prop} {m : Std.HashMap α β} (hm : ∀ k v, m.get? k = some v → Q v) {a : α} {b : β}
    (hb : Q b) : ∀ k v, (m.insert a b).get? k = some v → Q v := fun k v hv => by
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hv
  split at hv
  · cases hv
    exact hb
  · exact hm k v (by rwa [Std.HashMap.get?_eq_getElem?])

/-- One block of the SP loop with commands with operators in `D` keeps `SPOutOps D`. -/
private theorem spBlockStep_ops (hC : ConnOps D) (pq : Passified Expression) (naming : Naming)
    (labelKey : String → String) {s : SPOuter} (hs : SPOutOps D s) (label : String)
    (hc : ∀ c ∈ cmdsOf pq.cfg.blockMap label, CmdOps D c) :
    SPOutOps D (spBlockStep pq naming labelKey s label) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hI : SPInOps D (spBlockInit pq naming label s) := by
    refine ⟨fun d hd => ?_, opsE_boolVar _, ?_, h4⟩
    · simp only [spBlockInit, Array.toList_push, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact h1 d hd
      · dsimp only
        split
        · exact opsE_tt
        · refine opsE_disjoin hC fun e he => ?_
          obtain ⟨l, -, hl⟩ := List.mem_filterMap.1 he
          exact h2 l e hl
    · simp only [spBlockInit]
      split
      · exact opsE_tt
      · rcases hf : s.2.2.2.1.get? (pq.idom.getD label pq.cfg.entry) with _ | e
        · exact opsE_tt
        · exact h3 _ e hf
  obtain ⟨w1, w2, w3, w4⟩ := foldl_spCmdStep_ops hC naming labelKey label _ _ hI hc
  exact ⟨w1, get?_insert_of h2 w2, get?_insert_of h3 w3, w4⟩

/-- The SP loop over blocks with commands with operators in `D` keeps `SPOutOps D`. -/
private theorem sp_fold_ops (hC : ConnOps D) (pq : Passified Expression) (naming : Naming)
    (labelKey : String → String) (hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdOps D c) :
    ∀ (L : List String) (s : SPOuter), SPOutOps D s →
      SPOutOps D (L.foldl (spBlockStep pq naming labelKey) s)
  | [], _, hs => hs
  | l :: L, _, hs =>
    sp_fold_ops hC pq naming labelKey hc L _ (spBlockStep_ops hC pq naming labelKey hs l (hc l))

/-- The WP chain's state: definitions and map values with operators satisfying `D`. -/
@[expose] def WAOps (D : Expression.Ident → Prop)
    (st : Nat × Std.HashMap String Expression.Expr × Array (Expression.Ident × Expression.Expr)) :
    Prop :=
  (∀ d ∈ st.2.2.toList, OpsE D d.2) ∧ ∀ l e, st.2.1.get? l = some e → OpsE D e

/-- The WP chain over blocks with commands with operators in `D` keeps `WAOps D`. -/
private theorem wpAncStep_ops (hC : ConnOps D) (pq : Passified Expression) (naming : Naming)
    (tgt : String) (aIdx : Nat) (hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdOps D c) :
    ∀ (L : List String) st, WAOps D st → WAOps D (L.foldl (wpAncStep pq naming tgt aIdx) st)
  | [], _, h => h
  | l :: L, st, ⟨h1, h2⟩ => by
    refine wpAncStep_ops hC pq naming tgt aIdx hc L _ ⟨fun d hd => ?_,
      get?_insert_of h2 (opsE_boolVar _)⟩
    simp only [wpAncStep, Array.toList_push, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact h1 d hd
    · dsimp only
      split
      · exact opsE_wpToTarget hC aIdx 0 (hc tgt)
      · refine opsE_wpAssumes hC (opsE_conjoin hC fun e he => ?_) (hc l)
        obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 he
        exact h2 m e hm

/-- The goal map: goals and their definitions with operators satisfying `D`. -/
@[expose] def WGOps (D : Expression.Ident → Prop)
    (g : Std.HashMap (String × Nat) (Expression.Expr × List (Expression.Ident × Expression.Expr))) :
    Prop :=
  ∀ key e Ds, g.get? key = some (e, Ds) → OpsE D e ∧ ∀ d ∈ Ds, OpsE D d.2

/-- The WP loop over a block's commands with operators in `D` keeps `WGOps D`. -/
private theorem wpCmdStep_ops (hC : ConnOps D) (pq : Passified Expression) (naming : Naming)
    (tgt : String) (hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdOps D c) :
    ∀ (cs : List (Cmd Expression)) st, WGOps D st.2.1 →
      WGOps D (cs.foldl (wpCmdStep pq naming tgt) st).2.1
  | [], _, h => h
  | c :: cs, st, h => by
    refine wpCmdStep_ops hC pq naming tgt hc cs _ ?_
    cases c with
    | assert l ψ md | check l ψ md =>
      obtain ⟨k1, k2⟩ := wpAncStep_ops hC pq naming tgt st.2.2.2 hc
        (List.filter (ancestorsOf pq.preds tgt).contains pq.order.reverse) (st.1, ∅, #[])
        ⟨by simp, fun _ _ h => by simp at h⟩
      intro key e Ds hk
      simp only [wpCmdStep, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hk
      split at hk
      · cases hk
        refine ⟨?_, fun d hd => k1 d (by simpa using hd)⟩
        rcases hw : (List.foldl (wpAncStep pq naming tgt st.2.2.2) (st.1, ∅, #[])
            (List.filter (ancestorsOf pq.preds tgt).contains pq.order.reverse)).2.1[
              pq.cfg.entry]? with _ | e
        · exact opsE_tt
        · exact k2 _ e (by rwa [Std.HashMap.get?_eq_getElem?])
      · exact h key e Ds (by rwa [Std.HashMap.get?_eq_getElem?])
    | cover => exact h
    | assume => exact h
    | init => exact h
    | set => exact h

/-- The WP loop over blocks with commands with operators in `D` keeps `WGOps D`. -/
private theorem wp_fold_ops (hC : ConnOps D) (pq : Passified Expression) (naming : Naming)
    (hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdOps D c) :
    ∀ (L : List String) st, WGOps D st.2 → WGOps D (L.foldl (wpBlockStep pq naming) st).2
  | [], _, h => h
  | l :: L, st, h => by
    refine wp_fold_ops hC pq naming hc L _ ?_
    simp only [wpBlockStep]
    split
    · exact h
    · exact wpCmdStep_ops hC pq naming l hc _ (st.1, st.2, 0, 0) h

/-- **The definitional obligations reference no operator but those of the CFG and the
    connectives**: when every command of `p` has its operators satisfying `D` and the names of
    `Bool.And`, `Bool.Or` and `Bool.Implies` satisfy `D`, so does every operator of every
    expression of the definitional obligations of `p`. -/
theorem defObligations_ops (hC : ConnOps D) {method : VcMethod} {p : PCFG Expression}
    {labelKey : String → String} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {naming : Naming}
    {vc : DefVC Expression}
    (h : defObligations method p labelKey inline sameDef true naming = .ok vc)
    (hp : ∀ lb ∈ p.blocks, ∀ c ∈ lb.2.cmds, CmdOps D c) : ∀ e ∈ allExprs vc, OpsE D e := by
  obtain ⟨pq, hpq, hdefs, hobs⟩ := defObligations_prov h
  have hq := passifyWith_ops hpq hp
  have hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdOps D c := fun l c hc => by
    unfold cmdsOf at hc
    cases hb : pq.cfg.blockMap.get? l with
    | none => rw [hb] at hc; cases hc
    | some b => rw [hb] at hc; exact hq l b hb c hc
  obtain ⟨s1, -, -, s4⟩ := sp_fold_ops hC pq naming labelKey hc pq.order (#[], 0, ∅, ∅, ∅, ∅)
    ⟨by simp, fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  have hg : WGOps D (if (method == .wp) = true then
      (pq.order.foldl (wpBlockStep pq naming)
        ((pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).2.1, ∅)).2
      else ∅) := by
    split
    · exact wp_fold_ops hC pq naming hc pq.order _ fun _ _ _ h => by simp at h
    · exact fun _ _ _ h => by simp at h
  intro e he
  simp only [allExprs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨d, hd, rfl⟩ | ⟨o, ho, ⟨d, hd, rfl⟩ | (rfl | rfl | rfl)⟩
  · exact s1 d (hdefs ▸ hd)
  · obtain ⟨-, (⟨hnil, -⟩ | ⟨key, hk⟩)⟩ := hobs o ho
    · rw [hnil] at hd
      cases hd
    · exact (hg key _ _ hk).2 d hd
  · obtain ⟨⟨key, ls, hk⟩ | ⟨hf, -⟩, -⟩ := hobs o ho
    · exact (s4 key _ hk).1
    · exact hf ▸ opsE_tt
  · obtain ⟨⟨key, ls, hk⟩ | ⟨-, hp'⟩, -⟩ := hobs o ho
    · exact (s4 key _ hk).2
    · exact hp' ▸ opsE_ff
  · obtain ⟨-, ⟨-, hg' | ⟨l, qb, hq', lb, md, hm | hm | hm⟩⟩ | ⟨key, hk⟩⟩ := hobs o ho
    · exact hg' ▸ opsE_tt
    · exact hq l qb hq' _ hm
    · exact hq l qb hq' _ hm
    · exact hq l qb hq' _ hm
    · exact (hg key _ _ hk).1
end

end
end Core.PassiveVC

/-! ## The target gate -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.StructuredToPassiveCFG
public section


/-- An operator of a list is an operator of one of its statements. -/
private theorem mem_getOps_iff {o : Expression.Ident} :
    ∀ {L : Statements}, o ∈ Block.getOps L ↔ ∃ s ∈ L, o ∈ Stmt.getOps s
  | [] => by simp [Block.getOps]
  | s :: L => by
    simp only [Block.getOps, List.mem_append, List.mem_cons, exists_eq_or_imp, mem_getOps_iff]

/-- A list whose statements have no `exit` label has none. -/
private theorem labels_nil : ∀ {L : Statements}, (∀ s ∈ L, Stmt.labels s = []) →
    Block.labels L = []
  | [], _ => rfl
  | s :: L, h => by
    simp only [Block.labels, h s List.mem_cons_self, labels_nil fun t ht =>
      h t (List.mem_cons_of_mem _ ht), List.append_nil]

/-- A statement of `obSeg` is the declaration of a definition or the arm of an obligation. -/
private theorem mem_obSeg (name : String) (defs : List (Expression.Ident × Expression.Expr))
    {s : Statement} :
    ∀ (u : Nat) (obs : List (DefObligation Expression)), s ∈ obSeg name defs u obs →
      (∃ d ∈ defs, s = obDefStmt d) ∨ ∃ ob ∈ obs, s = obArm name ob
  | _, [], h => nomatch h
  | u, o :: obs, h => by
    simp only [obSeg, List.mem_append, List.mem_singleton, List.mem_map] at h
    rcases h with (⟨d, hd, rfl⟩ | rfl) | h
    · exact .inl ⟨d, List.mem_of_mem_take (List.mem_of_mem_drop hd), rfl⟩
    · exact .inr ⟨o, List.mem_cons_self, rfl⟩
    · exact (mem_obSeg name defs _ obs h).imp_right fun ⟨ob, hob, he⟩ =>
        ⟨ob, List.mem_cons_of_mem _ hob, he⟩

/-- The statements of the obligation body: the variable declarations, the declarations of the
    shared definitions and the arms of the obligations. -/
private theorem mem_obBody {name : String} {vc : DefVC Expression}
    {vars : List (Expression.Ident × Lambda.LMonoTy)} {s : Statement}
    (h : s ∈ (vc.obligations.foldl (obStep name vc.defs)
      ((vars.map obVarDecl).toArray, 0)).1.toList) :
    (∃ xt ∈ vars, s = obVarDecl xt) ∨ (∃ d ∈ vc.defs, s = obDefStmt d) ∨
      ∃ ob ∈ vc.obligations, s = obArm name ob := by
  rw [foldl_obStep_eq] at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ⟨xt, hxt, rfl⟩ | h
  · exact .inl ⟨xt, hxt, rfl⟩
  · exact .inr (mem_obSeg name vc.defs 0 _ h)

/-- **The obligation body has no `exit` label.** -/
private theorem obBody_labels {name : String} {vc : DefVC Expression}
    {vars : List (Expression.Ident × Lambda.LMonoTy)} :
    Block.labels (vc.obligations.foldl (obStep name vc.defs)
      ((vars.map obVarDecl).toArray, 0)).1.toList = [] := by
  refine labels_nil fun s hs => ?_
  rcases mem_obBody hs with ⟨xt, -, rfl⟩ | ⟨d, -, rfl⟩ | ⟨ob, -, rfl⟩
  · rfl
  · rfl
  · simp only [obArm, Stmt.labels]
    refine (labels_nil fun t ht => ?_).symm ▸ rfl
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (⟨l, -, rfl⟩ | ⟨d, -, rfl⟩) | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · split <;> rfl

/-- **Every operator of the obligation body is an operator of an expression of `vc`.** -/
private theorem obBody_ops {name : String} {vc : DefVC Expression}
    {vars : List (Expression.Ident × Lambda.LMonoTy)} {o : Expression.Ident}
    (h : o ∈ Block.getOps (vc.obligations.foldl (obStep name vc.defs)
      ((vars.map obVarDecl).toArray, 0)).1.toList) :
    ∃ e ∈ allExprs vc, o ∈ Lambda.LExpr.getOps e := by
  obtain ⟨s, hs, ho⟩ := mem_getOps_iff.1 h
  rcases mem_obBody hs with ⟨xt, -, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨ob, hob, rfl⟩
  · simp [obVarDecl, Stmt.getOps, CmdExt.getOps, Cmd.getOps, HasOpsImp.getOps] at ho
  · exact ⟨d.2, List.mem_append_left _ (List.mem_map_of_mem hd), ho⟩
  · have hE : ∀ e ∈ ob.goalDefs.map (·.2) ++ [ob.facts, ob.pre, ob.goal], e ∈ allExprs vc :=
      fun e he => List.mem_append_right _ (List.mem_flatMap.2 ⟨ob, hob, he⟩)
    simp only [obArm, Stmt.getOps, ExprOrNondet.getOps, Block.getOps,
      List.nil_append, List.append_nil] at ho
    obtain ⟨t, ht, ho⟩ := mem_getOps_iff.1 ho
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (⟨l, -, rfl⟩ | ⟨d, hd, rfl⟩) | rfl | rfl | rfl
    · simp [Lambda.LExpr.boolConst, HasOps.getOps, Stmt.getOps, CmdExt.getOps, Cmd.getOps, HasOpsImp.getOps] at ho
    · exact ⟨d.2, hE _ (by simp [List.mem_map_of_mem (f := (·.2)) hd]), ho⟩
    · exact ⟨ob.facts, hE _ (by simp), ho⟩
    · exact ⟨ob.pre, hE _ (by simp), ho⟩
    · refine ⟨ob.goal, hE _ (by simp), ?_⟩
      dsimp only at ho
      split at ho <;> exact ho

/-- **The obligation body of a structured body declares no new function**: for a procedure `p`
    with the structured body `body` on which `procObligations` succeeds, the lowering `g` of
    `body`, the conversion `pcfg` of `verifyCFG p g`, its definitional obligations `vc`, a list
    `vars` of obligation variables, and an entry `ρ₀` of
    the checking list (`BlockInitEnvWF params`): the obligation body satisfies the target gate
    `BlockInitEnvWF (wpTgtParams params)` from `ρ₀` with its store emptied when it satisfies the
    gate with every function declared (`cfgTgtParams structCoreParams`). -/
theorem structured_gate {params : Core.Logic.InitEnvWFParams} {p : Procedure}
    {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) {method : PassiveVCGen.VcMethod}
    {prefixes avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    (h : procObligations method prefixes p avoid = .ok vc) {g : DetCFG}
    (hlow : lowerStructured p.header.name.name (structuredParams p) body = .ok g)
    {pcfg : PCFG Expression} {lk : String → String} {names : List String}
    (hconv : convert (verifyCFG p g) = .ok pcfg)
    (hdo : defObligations method pcfg lk isFunctionTy beqIM true (Naming.avoiding names) = .ok vc)
    {vars : List (Expression.Ident × Lambda.LMonoTy)} {ρ₀ : Imperative.Env Expression}
    (hwf : Core.Logic.BlockInitEnvWF params (verifyStmts p body) ρ₀)
    (hBC : BoolConnectivesResolved ρ₀.factory)
    (hgate : Core.Logic.BlockInitEnvWF (cfgTgtParams structCoreParams)
      (vc.obligations.foldl (obStep p.header.name.name vc.defs)
        ((vars.map obVarDecl).toArray, 0)).1.toList { ρ₀ with store := fun _ => none }) :
    Core.Logic.BlockInitEnvWF (WP.wpTgtParams params)
      (vc.obligations.foldl (obStep p.header.name.name vc.defs)
        ((vars.map obVarDecl).toArray, 0)).1.toList { ρ₀ with store := fun _ => none } := by
  have hsrc : ∀ o ∈ Block.getOps (verifyStmts p body), params.declaredFuncs o = true :=
    Block.getOps_declared _ _ hwf.defUseOk
  have hC : ConnOps fun o => params.declaredFuncs o = true :=
    ⟨hwf.runtimeFactoryDeclared _
        (Lambda.FactoryG.getElem?_some_implies_mem hBC.and_ : "Bool.And" ∈ ρ₀.factory.factory),
      hwf.runtimeFactoryDeclared _
        (Lambda.FactoryG.getElem?_some_implies_mem hBC.or_ : "Bool.Or" ∈ ρ₀.factory.factory),
      hwf.runtimeFactoryDeclared _
        (Lambda.FactoryG.getElem?_some_implies_mem hBC.imp : "Bool.Implies" ∈ ρ₀.factory.factory)⟩
  have hall := defObligations_ops hC hdo (structured_pcfg_ops hb h hlow hconv _ hsrc
    (hwf.factoryDeclared _ boolNot_isNameInFactory))
  have hops : ∀ o ∈ Block.getOps (vc.obligations.foldl (obStep p.header.name.name vc.defs)
      ((vars.map obVarDecl).toArray, 0)).1.toList, params.declaredFuncs o = true := fun o ho =>
    (obBody_ops ho).elim fun e ⟨he, ho⟩ => hall e he o ho
  obtain ⟨⟨hsem, hsw, hrw, hdu, -, -, -, hdef, hit, hfv⟩, -, -, hms⟩ := hgate
  exact {
    toWellFormedSemanticEval := hsem
    storeWellDefined := hsw
    readWritesDefined := hrw
    defsUndefined := hdu
    definedVarsNotReserved := fun _ _ _ _ _ hp => nomatch hp
    reservedFresh := fun _ _ _ _ _ hp => nomatch hp
    exitsNotReserved := fun l hl => by rw [obBody_labels] at hl; exact nomatch hl
    defUseOk := (Block.defUseWellFormed_congr_ops _ _ fun o ho => (hops o ho).trans rfl).trans hdef
    initTypesInhabited := hit
    fvarTypesOk := hfv
    factoryDeclared := hwf.factoryDeclared
    runtimeFactoryDeclared := hwf.runtimeFactoryDeclared
    measuresTyped := hms }

end
end Core.PassiveVC
