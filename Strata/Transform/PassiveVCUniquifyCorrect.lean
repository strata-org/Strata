/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PassiveVCGenCoreProgram
public import Strata.DL.Imperative.StmtSemantics
import all Strata.Transform.PassiveVCGenCoreProgram

/-! # Renaming labels and declarations before lowering a structured body

Before lowering a structured body to a CFG, the passive VC phase renames block labels apart
(`Core.PassiveVC.uniquifyLabels`) and gives a fresh name to each declaration of a name
declared in a sibling scope (`Core.PassiveVC.uniquifyInits`). This file shows that a run of
the source list is matched by a run of the renamed list.

For labels the match is in lock step: the same events and the same environments; an exiting
configuration exits with the renamed label of the block it targets. It holds when every
`exit` of the source has an enclosing block of its label and the block labels of the output
are distinct (which the phase checks after renaming, `StructuredToUnstructured.userLabelsOk`).

Key definitions: `Imperative.LabelRename.StmtRel`, `Imperative.LabelRename.CfgRel`.

Key theorems: `Imperative.LabelRename.CfgRel.star`,
`Core.PassiveVC.uniquifyLabels_listRel`, `Core.PassiveVC.uniquifyLabels_run`. -/

public section

namespace Imperative
namespace LabelRename

variable {P : PureExpr} {C : Type}

mutual
/-- **A statement and its relabeling** under the map `E` from the labels of the enclosing
    source blocks (nearest first) to their new labels: the same statement up to block labels;
    an `exit l` becomes an `exit` of the new label of the nearest enclosing block labelled
    `l`; a block's new label is not the new label of an enclosing block. -/
inductive StmtRel : List (String × String) → Stmt P C → Stmt P C → Prop
  | cmd {E c} : StmtRel E (.cmd c) (.cmd c)
  | typeDecl {E t md} : StmtRel E (.typeDecl t md) (.typeDecl t md)
  | exit {E l l' md} : E.lookup l = some l' → StmtRel E (.exit l md) (.exit l' md)
  | block {E l l' b b' md} : l' ∉ E.map Prod.snd → ListRel ((l, l') :: E) b b' →
      StmtRel E (.block l b md) (.block l' b' md)
  | ite {E g t t' f f' md} : ListRel E t t' → ListRel E f f' →
      StmtRel E (.ite g t f md) (.ite g t' f' md)
  | loop {E g m i b b' md} : ListRel E b b' →
      StmtRel E (.loop g m i b md) (.loop g m i b' md)

/-- Two statement lists related pointwise by `StmtRel`. -/
inductive ListRel : List (String × String) → List (Stmt P C) → List (Stmt P C) → Prop
  | nil {E} : ListRel E [] []
  | cons {E s s' ss ss'} : StmtRel E s s' → ListRel E ss ss' → ListRel E (s :: ss) (s' :: ss')
end

/-- **A configuration and its relabeling** under the label map `E` of the enclosing blocks:
    the same environments and control state up to block labels (`StmtRel`); an exiting
    configuration of label `l` exits with the new label `E` gives `l`. -/
inductive CfgRel : List (String × String) → Config P C → Config P C → Prop
  | stmt {E s s' ρ} : StmtRel E s s' → CfgRel E (.stmt s ρ) (.stmt s' ρ)
  | stmts {E ss ss' ρ} : ListRel E ss ss' → CfgRel E (.stmts ss ρ) (.stmts ss' ρ)
  | terminal {E ρ} : CfgRel E (.terminal ρ) (.terminal ρ)
  | exiting {E l l' ρ} : E.lookup l = some l' → CfgRel E (.exiting l ρ) (.exiting l' ρ)
  | blockSome {E L L' σ c c'} : L' ∉ E.map Prod.snd → CfgRel ((L, L') :: E) c c' →
      CfgRel E (.block (some L) σ c) (.block (some L') σ c')
  | blockNone {E σ c c'} : CfgRel E c c' → CfgRel E (.block none σ c) (.block none σ c')
  | seq {E c c' ss ss'} : CfgRel E c c' → ListRel E ss ss' → CfgRel E (.seq c ss) (.seq c' ss')

/-- The relabeling of a terminal configuration is the same terminal configuration. -/
private theorem CfgRel.terminal_inv {E : List (String × String)} {ρ : Env P} {d : Config P C}
    (h : CfgRel E (.terminal ρ) d) : d = .terminal ρ := by
  cases h; rfl

/-- The relabeling of an exiting configuration exits, with the new label of its block. -/
private theorem CfgRel.exiting_inv {E : List (String × String)} {l : String} {ρ : Env P}
    {d : Config P C} (h : CfgRel E (.exiting l ρ) d) :
    ∃ l', E.lookup l = some l' ∧ d = .exiting l' ρ := by
  cases h with | exiting hl => exact ⟨_, hl, rfl⟩
section Analyses

mutual
/-- A relabeled statement has its `exit`s covered by the new labels of the enclosing blocks. -/
theorem StmtRel.exitsCovered {E : List (String × String)} {s s' : Stmt P C}
    (h : StmtRel E s s') : Stmt.exitsCoveredByBlocks (E.map Prod.snd) s' := by
  cases h with
  | cmd => trivial
  | typeDecl => trivial
  | exit hl => exact List.mem_map.2 ⟨_, List.mem_of_lookup_eq_some hl, rfl⟩
  | block _ hb => simpa [Stmt.exitsCoveredByBlocks] using ListRel.exitsCovered hb
  | ite ht hf => exact ⟨ListRel.exitsCovered ht, ListRel.exitsCovered hf⟩
  | loop hb => exact ListRel.exitsCovered hb

/-- A relabeled list has its `exit`s covered by the new labels of the enclosing blocks. -/
theorem ListRel.exitsCovered {E : List (String × String)} {ss ss' : List (Stmt P C)}
    (h : ListRel E ss ss') : Block.exitsCoveredByBlocks (E.map Prod.snd) ss' := by
  cases h with
  | nil => trivial
  | cons hs hr => exact ⟨StmtRel.exitsCovered hs, ListRel.exitsCovered hr⟩
end

variable [BEq P.Ident] [LawfulBEq P.Ident] [Hashable P.Ident] [HasFvars P]

mutual
/-- Relabeling keeps the free variables of a statement. -/
private theorem StmtRel.freeVars {E : List (String × String)} {s s' : Stmt P (CmdExt P)}
    (h : StmtRel E s s') : Stmt.freeVars s' = Stmt.freeVars s := by
  cases h with
  | cmd | typeDecl | exit => rfl
  | block _ hb => simp only [Stmt.freeVars, ListRel.freeVars hb]
  | ite ht hf => simp only [Stmt.freeVars, ListRel.freeVars ht, ListRel.freeVars hf]
  | loop hb => simp only [Stmt.freeVars, ListRel.freeVars hb]

/-- Relabeling keeps the free variables of a list. -/
private theorem ListRel.freeVars {E : List (String × String)} {ss ss' : List (Stmt P (CmdExt P))}
    (h : ListRel E ss ss') : Block.freeVars ss' = Block.freeVars ss := by
  cases h with
  | nil => rfl
  | cons hs hr =>
    have ih := ListRel.freeVars hr
    cases hs with
    | cmd => simp only [Block.freeVars, ih]
    | typeDecl | exit => simp only [Block.freeVars, Stmt.freeVars, ih]
    | block _ hb => simp only [Block.freeVars, Stmt.freeVars, ListRel.freeVars hb, ih]
    | ite ht hf =>
      simp only [Block.freeVars, Stmt.freeVars, ListRel.freeVars ht, ListRel.freeVars hf, ih]
    | loop hb => simp only [Block.freeVars, Stmt.freeVars, ListRel.freeVars hb, ih]
end

end Analyses

variable [HasBool P] {EventT : Type _} {EvalCmd : EvalCmdParamE P C EventT}

/-- One step of a configuration is matched by one step of its relabeling with the same
    events, to a related configuration. -/
private theorem CfgRel.step {E : List (String × String)} {c d c' : Config P C} {ev : List EventT}
    (h : StepStmtE P EvalCmd c ev d) (hr : CfgRel E c c') :
    ∃ d', StepStmtE P EvalCmd c' ev d' ∧ CfgRel E d d' := by
  induction h generalizing E c' with
  | step_cmd hc => cases hr with | stmt hs => cases hs; exact ⟨_, .step_cmd hc, .terminal⟩
  | step_block =>
    cases hr with
    | stmt hs => cases hs with
      | block hf hb => exact ⟨_, .step_block, .blockSome hf (.stmts hb)⟩
  | step_ite_true hc =>
    cases hr with
    | stmt hs => cases hs with
      | ite ht _ => exact ⟨_, .step_ite_true hc, .blockNone (.stmts ht)⟩
  | step_ite_false hc =>
    cases hr with
    | stmt hs => cases hs with
      | ite _ hf => exact ⟨_, .step_ite_false hc, .blockNone (.stmts hf)⟩
  | step_ite_nondet_true =>
    cases hr with
    | stmt hs => cases hs with
      | ite ht _ => exact ⟨_, .step_ite_nondet_true, .blockNone (.stmts ht)⟩
  | step_ite_nondet_false =>
    cases hr with
    | stmt hs => cases hs with
      | ite _ hf => exact ⟨_, .step_ite_nondet_false, .blockNone (.stmts hf)⟩
  | step_loop_enter hc =>
    cases hr with
    | stmt hs => cases hs with
      | loop hb =>
        exact ⟨_, .step_loop_enter hc, .seq (.blockNone (.stmts hb)) (.cons (.loop hb) .nil)⟩
  | step_loop_exit hc =>
    cases hr with | stmt hs => cases hs with | loop _ => exact ⟨_, .step_loop_exit hc, .terminal⟩
  | step_loop_nondet_enter =>
    cases hr with
    | stmt hs => cases hs with
      | loop hb =>
        exact ⟨_, .step_loop_nondet_enter, .seq (.blockNone (.stmts hb)) (.cons (.loop hb) .nil)⟩
  | step_loop_nondet_exit =>
    cases hr with
    | stmt hs => cases hs with | loop _ => exact ⟨_, .step_loop_nondet_exit, .terminal⟩
  | step_exit =>
    cases hr with | stmt hs => cases hs with | exit hl => exact ⟨_, .step_exit, .exiting hl⟩
  | step_typeDecl => cases hr with | stmt hs => cases hs; exact ⟨_, .step_typeDecl, .terminal⟩
  | step_stmts_nil => cases hr with | stmts hs => cases hs; exact ⟨_, .step_stmts_nil, .terminal⟩
  | step_stmts_cons =>
    cases hr with
    | stmts hs => cases hs with | cons h1 h2 => exact ⟨_, .step_stmts_cons, .seq (.stmt h1) h2⟩
  | step_seq_inner _ ih =>
    cases hr with
    | seq hc hs => obtain ⟨d', hd, hr'⟩ := ih hc; exact ⟨_, .step_seq_inner hd, .seq hr' hs⟩
  | step_seq_done => cases hr with | seq hc hs => cases hc; exact ⟨_, .step_seq_done, .stmts hs⟩
  | step_seq_exit =>
    cases hr with
    | seq hc _ => cases hc with | exiting hl => exact ⟨_, .step_seq_exit, .exiting hl⟩
  | step_block_body _ ih =>
    cases hr with
    | blockSome hf hc =>
      obtain ⟨d', hd, hr'⟩ := ih hc
      exact ⟨_, .step_block_body hd, .blockSome hf hr'⟩
    | blockNone hc => obtain ⟨d', hd, hr'⟩ := ih hc; exact ⟨_, .step_block_body hd, .blockNone hr'⟩
  | step_block_done =>
    cases hr with
    | blockSome _ hc => cases hc; exact ⟨_, .step_block_done, .terminal⟩
    | blockNone hc => cases hc; exact ⟨_, .step_block_done, .terminal⟩
  | step_block_exit_match hm =>
    cases hr with
    | blockSome _ hc =>
      cases hc with
      | exiting hl =>
        cases hm
        simp only [List.lookup, BEq.rfl, Option.some.injEq] at hl
        exact ⟨_, .step_block_exit_match (hl ▸ rfl), .terminal⟩
    | blockNone hc => cases hm
  | step_block_exit_mismatch hm =>
    cases hr with
    | blockSome hf hc =>
      cases hc with
      | exiting hl =>
        simp only [List.lookup] at hl
        split at hl
        · rename_i heq
          exact absurd (congrArg some (beq_iff_eq.1 heq).symm) hm
        · refine ⟨_, .step_block_exit_mismatch fun h => hf ?_, .exiting hl⟩
          cases h
          exact List.mem_map.2 ⟨_, List.mem_of_lookup_eq_some hl, rfl⟩
    | blockNone hc =>
      cases hc with | exiting hl => exact ⟨_, .step_block_exit_mismatch nofun, .exiting hl⟩

/-- A run of a configuration is matched by a run of its relabeling with the same trace, to a
    related configuration. -/
theorem CfgRel.star {E : List (String × String)} {c d c' : Config P C} {tr : List EventT}
    (h : ReflTransTrace (StepStmtE P EvalCmd) c tr d) (hr : CfgRel E c c') :
    ∃ d', ReflTransTrace (StepStmtE P EvalCmd) c' tr d' ∧ CfgRel E d d' := by
  induction h generalizing c' with
  | refl => exact ⟨_, .refl _, hr⟩
  | step _ _ _ _ _ h1 _ ih =>
    obtain ⟨m', hm, hr'⟩ := CfgRel.step h1 hr
    obtain ⟨d', hd, hr''⟩ := ih hr'
    exact ⟨d', .step _ _ _ _ _ hm hd, hr''⟩


end LabelRename
end Imperative

namespace Core
namespace PassiveVC

open Imperative Imperative.LabelRename

/-- A key of an association list has a value in it. -/
private theorem lookup_of_mem {E : List (String × String)} {l : String}
    (h : l ∈ E.map Prod.fst) : ∃ v, E.lookup l = some v := by
  induction E with
  | nil => simp at h
  | cons p E ih =>
    by_cases hl : l = p.1
    · exact ⟨p.2, by simp [List.lookup, hl]⟩
    · obtain ⟨v, hv⟩ := ih (by simpa [hl] using h)
      have hne : (l == p.1) = false := by simpa using hl
      exact ⟨v, by simp [List.lookup, hne, hv]⟩

/-- **`uniquifyLabels` relabels.**  The output of `uniquifyLabels env ss` from any state is a
    relabeling of `ss` (`ListRel env`) when every `exit` of `ss` has an enclosing block of its
    label or a label of `env`, and the block labels of the output and the new labels of `env`
    are distinct. -/
theorem uniquifyLabels_listRel (env : List (String × String)) (ss : Statements)
    (st : Std.HashSet String × Std.HashMap String Nat)
    (hcov : Block.exitsCoveredByBlocks (env.map Prod.fst) ss)
    (hnd : (Block.getBlockLabels ((uniquifyLabels env ss).run st).1 ++
      env.map Prod.snd).Nodup) :
    ListRel env ss ((uniquifyLabels env ss).run st).1 := by
  match ss with
  | [] => simp only [uniquifyLabels, StateT.run_pure]; exact .nil
  | .block l b md :: rest =>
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
    rw [heq] at hnd ⊢
    simp only [Block.getBlockLabels, Block.getBlockLabels.stmtGetBlockLabels] at hnd
    simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append] at hnd
    refine .cons (.block (by grind) (uniquifyLabels_listRel _ b _
      (by simpa [Stmt.exitsCoveredByBlocks] using hcov.1) ?_))
      (uniquifyLabels_listRel env rest _ hcov.2 ?_)
    · simp only [List.map_cons, List.nodup_append, List.nodup_cons]
      grind
    · simp only [List.nodup_append]
      grind
  | .exit l md :: rest =>
    obtain ⟨st1, heq⟩ : ∃ st1, (uniquifyLabels env (.exit l md :: rest)).run st =
        (.exit ((env.lookup l).getD l) md :: ((uniquifyLabels env rest).run st1).1,
         ((uniquifyLabels env rest).run st1).2) := by
      rw [uniquifyLabels]; exact ⟨_, rfl⟩
    rw [heq] at hnd ⊢
    simp only [Block.getBlockLabels, Block.getBlockLabels.stmtGetBlockLabels,
      List.nil_append] at hnd
    obtain ⟨v, hv⟩ := lookup_of_mem hcov.1
    exact .cons (.exit (by rw [hv]; rfl)) (uniquifyLabels_listRel env rest _ hcov.2 hnd)
  | .ite c t f md :: rest =>
    obtain ⟨st1, st2, st3, heq⟩ : ∃ st1 st2 st3,
        (uniquifyLabels env (.ite c t f md :: rest)).run st =
        (.ite c ((uniquifyLabels env t).run st1).1 ((uniquifyLabels env f).run st2).1 md ::
          ((uniquifyLabels env rest).run st3).1, ((uniquifyLabels env rest).run st3).2) :=
      by rw [uniquifyLabels]; exact ⟨_, _, _, rfl⟩
    rw [heq] at hnd ⊢
    simp only [Block.getBlockLabels, Block.getBlockLabels.stmtGetBlockLabels,
      List.nodup_append, List.mem_append] at hnd
    refine .cons (.ite (uniquifyLabels_listRel env t _ hcov.1.1 ?_)
      (uniquifyLabels_listRel env f _ hcov.1.2 ?_)) (uniquifyLabels_listRel env rest _ hcov.2 ?_)
    all_goals simp only [List.nodup_append]; grind
  | .loop g m i b md :: rest =>
    obtain ⟨st1, st2, heq⟩ : ∃ st1 st2,
        (uniquifyLabels env (.loop g m i b md :: rest)).run st =
        (.loop g m i ((uniquifyLabels env b).run st1).1 md ::
          ((uniquifyLabels env rest).run st2).1, ((uniquifyLabels env rest).run st2).2) :=
      by rw [uniquifyLabels]; exact ⟨_, _, rfl⟩
    rw [heq] at hnd ⊢
    simp only [Block.getBlockLabels, Block.getBlockLabels.stmtGetBlockLabels,
      List.nodup_append, List.mem_append] at hnd
    refine .cons (.loop (uniquifyLabels_listRel env b _ hcov.1 ?_))
      (uniquifyLabels_listRel env rest _ hcov.2 ?_)
    all_goals simp only [List.nodup_append]; grind
  | .cmd c :: rest =>
    obtain ⟨st1, heq⟩ : ∃ st1, (uniquifyLabels env (.cmd c :: rest)).run st =
        (.cmd c :: ((uniquifyLabels env rest).run st1).1,
         ((uniquifyLabels env rest).run st1).2) := by
      rw [uniquifyLabels] <;> first | exact ⟨_, rfl⟩ | nofun
    rw [heq] at hnd ⊢
    simp only [Block.getBlockLabels, Block.getBlockLabels.stmtGetBlockLabels,
      List.nil_append] at hnd
    exact .cons .cmd (uniquifyLabels_listRel env rest _ hcov.2 hnd)
  | .typeDecl t md :: rest =>
    obtain ⟨st1, heq⟩ : ∃ st1, (uniquifyLabels env (.typeDecl t md :: rest)).run st =
        (.typeDecl t md :: ((uniquifyLabels env rest).run st1).1,
         ((uniquifyLabels env rest).run st1).2) := by
      rw [uniquifyLabels] <;> first | exact ⟨_, rfl⟩ | nofun
    rw [heq] at hnd ⊢
    simp only [Block.getBlockLabels, Block.getBlockLabels.stmtGetBlockLabels,
      List.nil_append] at hnd
    exact .cons .typeDecl (uniquifyLabels_listRel env rest _ hcov.2 hnd)
termination_by sizeOf ss

variable {EventT : Type _} {EvalCmd : EvalCmdParamE Expression Command EventT}

/-- **A run of a body is a run of its relabeled body.**  When every `exit` of `ss` has an
    enclosing block of its label and the block labels of `uniquifyLabels [] ss` are distinct,
    every run of `ss` from `ρ` is matched by a run of `uniquifyLabels [] ss` from `ρ` with the
    same trace, ending in a related configuration (`CfgRel []`). -/
theorem uniquifyLabels_run (ss : Statements) (st : Std.HashSet String × Std.HashMap String Nat)
    (hcov : Block.exitsCoveredByBlocks [] ss)
    (hnd : (Block.getBlockLabels ((uniquifyLabels [] ss).run st).1).Nodup)
    {ρ : Imperative.Env Expression} {tr : List EventT} {c : Config Expression Command}
    (h : StepStmtStarE Expression EvalCmd (.stmts ss ρ) tr c) :
    ∃ c', StepStmtStarE Expression EvalCmd (.stmts ((uniquifyLabels [] ss).run st).1 ρ) tr c' ∧
      CfgRel [] c c' :=
  CfgRel.star h (.stmts (uniquifyLabels_listRel [] ss st hcov (by simpa using hnd)))

/-- **A terminating run of a body is a terminating run of its relabeled body**, with the same
    trace and final environment, under the conditions of `uniquifyLabels_run`. -/
theorem uniquifyLabels_terminal (ss : Statements)
    (st : Std.HashSet String × Std.HashMap String Nat)
    (hcov : Block.exitsCoveredByBlocks [] ss)
    (hnd : (Block.getBlockLabels ((uniquifyLabels [] ss).run st).1).Nodup)
    {ρ ρ' : Imperative.Env Expression} {tr : List EventT}
    (h : StepStmtStarE Expression EvalCmd (.stmts ss ρ) tr (.terminal ρ')) :
    StepStmtStarE Expression EvalCmd (.stmts ((uniquifyLabels [] ss).run st).1 ρ) tr
      (.terminal ρ') := by
  obtain ⟨c', hc', hr⟩ := uniquifyLabels_run ss st hcov hnd h
  exact hr.terminal_inv ▸ hc'

/-- **A body whose every `exit` has an enclosing block of its label has no exiting run**
    (under the conditions of `uniquifyLabels_run`): an exiting run of it would be matched by a
    run of its relabeling exiting with the label the empty label map gives. -/
theorem uniquifyLabels_not_exiting (ss : Statements)
    (st : Std.HashSet String × Std.HashMap String Nat)
    (hcov : Block.exitsCoveredByBlocks [] ss)
    (hnd : (Block.getBlockLabels ((uniquifyLabels [] ss).run st).1).Nodup)
    {ρ ρ' : Imperative.Env Expression} {tr : List EventT} {l : String}
    (h : StepStmtStarE Expression EvalCmd (.stmts ss ρ) tr (.exiting l ρ')) : False := by
  obtain ⟨c', -, hr⟩ := uniquifyLabels_run ss st hcov hnd h
  obtain ⟨_, hl, -⟩ := hr.exiting_inv
  cases hl

/-- **`uniquifyLabels` keeps the free variables** of a list whose `exit`s are covered, when the
    output's block labels are distinct. -/
theorem uniquifyLabels_freeVars (ss : Statements) (st : Std.HashSet String × Std.HashMap String Nat)
    (hcov : Block.exitsCoveredByBlocks [] ss)
    (hnd : (Block.getBlockLabels ((uniquifyLabels [] ss).run st).1).Nodup) :
    Block.freeVars ((uniquifyLabels [] ss).run st).1 = Block.freeVars ss :=
  (uniquifyLabels_listRel [] ss st hcov (by simpa using hnd)).freeVars

/-- The output of `uniquifyLabels` on a list without free variables has none (under the
    conditions of `uniquifyLabels_freeVars`). -/
theorem uniquifyLabels_freeVars_nil (ss : Statements)
    (st : Std.HashSet String × Std.HashMap String Nat)
    (hcov : Block.exitsCoveredByBlocks [] ss)
    (hnd : (Block.getBlockLabels ((uniquifyLabels [] ss).run st).1).Nodup)
    (h : Block.freeVars ss = []) : Block.freeVars ((uniquifyLabels [] ss).run st).1 = [] :=
  (uniquifyLabels_freeVars ss st hcov hnd).trans h

/-- **The output of `uniquifyLabels` has its `exit`s covered**, for a list whose `exit`s are
    covered, when the output's block labels are distinct. -/
theorem uniquifyLabels_exitsCovered (ss : Statements)
    (st : Std.HashSet String × Std.HashMap String Nat)
    (hcov : Block.exitsCoveredByBlocks [] ss)
    (hnd : (Block.getBlockLabels ((uniquifyLabels [] ss).run st).1).Nodup) :
    Block.exitsCoveredByBlocks [] ((uniquifyLabels [] ss).run st).1 :=
  (uniquifyLabels_listRel [] ss st hcov (by simpa using hnd)).exitsCovered

end PassiveVC
end Core
