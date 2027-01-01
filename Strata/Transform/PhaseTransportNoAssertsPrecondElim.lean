/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PhaseTransportNoAsserts
public import Strata.Transform.PhaseTransportPrecondElim
import all Strata.Transform.PhaseTransportPrecondElim
import all Strata.Transform.PrecondElim
import all Strata.Languages.Core.NameSets
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.CoreTransform
import all Strata.DL.Imperative.Stmt
import Strata.Transform.PrecondElimProps

/-! # Precondition elimination creates no `assert`

Precondition elimination inserts checks before the commands and in the CFG blocks of
procedure bodies, renames the checks it inserted, and adds well-formedness lemmas and, in the
`procedure` contract mode, well-formedness procedures whose bodies are checks and assumptions.
So it keeps a program without `assert` without one
(`Core.Transport.precondElim_keeps_noAsserts`).

Key theorems: `Core.Transport.transformStmts_noAsserts`,
`Core.Transport.precondElim_keeps_noAsserts`. -/

namespace Core
namespace Transport

open Imperative Transform PrecondElim

public section

/-- A property every step of a left fold over `l` keeps holds of the fold when it holds of its
    start. -/
private theorem foldl_inv {α β : Type} {P : β → Prop} {f : β → α → β} :
    ∀ (l : List α), (∀ b a, a ∈ l → P b → P (f b a)) → ∀ (b : β), P b → P (l.foldl f b)
  | [], _, _, h => h
  | a :: l, hf, b, h => foldl_inv l (fun b a' ha' => hf b a' (List.mem_cons_of_mem _ ha'))
      (f b a) (hf b a List.mem_cons_self h)

/-- **The checks of the preconditions of the calls in an expression are no `assert`s.** -/
private theorem collectPrecondAssertCmds_ok (F : @Lambda.Factory CoreLParams)
    (tyTaken : Std.HashSet String) (e : Expression.Expr) (lp : String)
    (md : MetaData Expression) (mark : Option (MetaDataElem.Field Expression)) :
    CmdsOK (collectPrecondAssertCmds F tyTaken e lp md mark) := by
  unfold collectPrecondAssertCmds
  dsimp only
  generalize hres : List.foldl _ _ (Lambda.collectWFObligations F e tyTaken) = res
  obtain ⟨a, b, r⟩ := res
  intro c hc
  rw [List.mem_reverse] at hc
  revert c
  show CmdsOK (a, b, r).2.2
  rw [← hres]
  refine foldl_inv (P := fun x : String × Nat × List Command => CmdsOK x.2.2) _ ?_ _
    fun _ h => nomatch h
  rintro ⟨_, _, acc⟩ ob - hacc c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · rfl
  · exact hacc c hc

/-- The checks of the preconditions of the calls in a command are no `assert`s. -/
private theorem collectCmdPrecondAssertCmds_ok (F : @Lambda.Factory CoreLParams)
    (tyTaken : Std.HashSet String) (c : Imperative.Cmd Expression)
    (mark : Option (MetaDataElem.Field Expression)) :
    CmdsOK (collectCmdPrecondAssertCmds F tyTaken c mark) := by
  unfold collectCmdPrecondAssertCmds
  split
  all_goals first
    | exact collectPrecondAssertCmds_ok _ _ _ _ _ _
    | (intro _ h; cases h)
    | (split
       · intro _ h; cases h
       · exact collectPrecondAssertCmds_ok _ _ _ _ _ _)

/-- The checks of the preconditions of the calls in the arguments of a call are no
    `assert`s. -/
private theorem collectCallPrecondAssertCmds_ok (F : @Lambda.Factory CoreLParams)
    (tyTaken : Std.HashSet String) (pname : String) (args : List Expression.Expr)
    (md : MetaData Expression) (mark : Option (MetaDataElem.Field Expression)) :
    CmdsOK (collectCallPrecondAssertCmds F tyTaken pname args md mark) := by
  intro c hc
  obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
  exact collectPrecondAssertCmds_ok _ _ _ _ _ _ c hc

/-- A list of command statements none of whose commands is an `assert` has no `assert`. -/
private theorem noAsserts_cmdStmts {cs : List Command} (h : CmdsOK cs) :
    Block.noAsserts (cs.map Stmt.cmd) = true :=
  (Block.noAsserts_cmds cs).2 h

mutual
/-- **Inserting the precondition checks of a list keeps it without `assert`.** -/
theorem transformStmts_noAsserts (mark : MetaDataElem.Field Expression)
    (tyTaken : Std.HashSet String) (ss : List Statement)
    (ac : Option (String × Expression.Expr)) (h : Block.noAsserts ss = true) :
    Post (transformStmts mark tyTaken ss ac) fun r => Block.noAsserts r.2 = true := by
  match ss with
  | [] =>
    rw [transformStmts]
    exact .pure Block.noAsserts_nil
  | s :: rest =>
    rw [Block.noAsserts_cons, Bool.and_eq_true] at h
    rw [transformStmts]
    refine .bind (Q₁ := fun r => Block.noAsserts r.2 = true) ?_ fun ⟨_, s'⟩ hs => ?_
    · split
      · exact .pure (by rw [Block.noAsserts_singleton]; exact h.1)
      · exact transformStmt_noAsserts mark tyTaken s h.1
    · refine .bind (transformStmts_noAsserts mark tyTaken rest _ h.2) fun ⟨_, r'⟩ hr => ?_
      exact .pure (by rw [Block.noAsserts_append, hs, hr]; rfl)
  termination_by sizeOf ss

/-- **Inserting the precondition checks of a statement keeps it without `assert`.** -/
private theorem transformStmt_noAsserts (mark : MetaDataElem.Field Expression)
    (tyTaken : Std.HashSet String) (s : Statement)
    (h : Stmt.allCmds CmdExt.isNotAssert s = true) :
    Post (transformStmt mark tyTaken s) fun r => Block.noAsserts r.2 = true := by
  match s with
  | .cmd (.cmd c) =>
    rw [transformStmt]
    refine .bind (Post.true _) fun F _ => ?_
    refine .bind (Post.true _) fun _ _ => .bind (Post.true _) fun _ _ => .pure ?_
    rw [Block.noAsserts_append, Block.noAsserts_singleton]
    exact Bool.and_eq_true_iff.2 ⟨noAsserts_cmdStmts (collectCmdPrecondAssertCmds_ok _ _ _ _), h⟩
  | .cmd (.call pname tyArgs args md) =>
    rw [transformStmt]
    refine .bind (Post.true _) fun F _ => ?_
    refine .bind (Post.true _) fun _ _ => .bind (Post.true _) fun _ _ => .pure ?_
    rw [Block.noAsserts_append, Block.noAsserts_singleton]
    exact Bool.and_eq_true_iff.2
      ⟨noAsserts_cmdStmts (collectCallPrecondAssertCmds_ok _ _ _ _ _ _), h⟩
  | .block l b md =>
    rw [Stmt.allCmds_isNotAssert_block] at h
    rw [transformStmt]
    refine .bind (Post.true _) fun F _ => ?_
    refine .bind (Post.true _) fun _ _ => ?_
    refine .bind (transformStmts_noAsserts mark tyTaken b none h) fun ⟨_, b'⟩ hb => ?_
    refine .bind (Post.true _) fun _ _ => .pure ?_
    rw [Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_block]
    exact hb
  | .ite c t e md =>
    rw [Stmt.allCmds_isNotAssert_ite, Bool.and_eq_true] at h
    rw [transformStmt]
    refine .bind (Post.true _) fun F _ => ?_
    refine .bind (Post.true _) fun _ _ => .bind (Post.true _) fun _ _ => ?_
    refine .bind (Post.true _) fun _ _ => ?_
    refine .bind (transformStmts_noAsserts mark tyTaken t none h.1) fun ⟨_, t'⟩ ht => ?_
    refine .bind (Post.true _) fun _ _ => ?_
    refine .bind (transformStmts_noAsserts mark tyTaken e none h.2) fun ⟨_, e'⟩ he => ?_
    refine .bind (Post.true _) fun _ _ => .pure ?_
    rw [Block.noAsserts_append, Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_ite, ht, he]
    refine Bool.and_eq_true_iff.2 ⟨?_, rfl⟩
    split
    · exact noAsserts_cmdStmts (collectPrecondAssertCmds_ok _ _ _ _ _ _)
    · exact Block.noAsserts_nil
  | .loop g m inv body md =>
    rw [Stmt.allCmds_isNotAssert_loop] at h
    rw [transformStmt]
    refine .bind (Post.true _) fun F _ => ?_
    refine .bind (Post.true _) fun _ _ => .bind (Post.true _) fun _ _ => ?_
    refine .bind (Post.true _) fun _ _ => ?_
    refine .bind (transformStmts_noAsserts mark tyTaken body none h) fun ⟨_, b'⟩ hb => ?_
    refine .bind (Post.true _) fun _ _ => .pure ?_
    have hc : ∀ e lp, Block.noAsserts (collectPrecondAsserts F tyTaken e lp md (some mark)) =
        true := fun _ _ => noAsserts_cmdStmts (collectPrecondAssertCmds_ok _ _ _ _ _ _)
    cases g <;> cases m <;> dsimp only
    all_goals
      simp only [Block.noAsserts_append, Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_loop,
        Bool.and_eq_true]
      repeat' constructor
    all_goals first
      | exact hc _ _
      | exact hb
      | exact Block.noAsserts_nil
      | (rw [Block.noAsserts_flatMap]
         intro x hx
         obtain ⟨⟨_, _⟩, -, rfl⟩ := List.mem_map.1 hx
         exact hc _ _)
  | .exit l md =>
    rw [transformStmt]
    refine .bind (Post.true _) fun F _ => .pure ?_
    rw [Block.noAsserts_singleton]
    exact h
  termination_by sizeOf s
end

/-- A command statement whose command is no `assert` has none. -/
private theorem stmt_ok_of_cmd (c : Command) (h : CmdExt.isNotAssert c = true) :
    Stmt.allCmds CmdExt.isNotAssert (Stmt.cmd (P := Expression) c) = true := by
  rw [Stmt.allCmds_isNotAssert_cmd]; exact h

/-- The commands of `if b then none else some x` have no `assert` when those of `x` have
    none. -/
private theorem cmdsOK_of_ite {b : Bool} {x cs : List Command} (h : CmdsOK x)
    (e : (if b = true then none else some x) = some cs) : CmdsOK cs := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at e
    subst e
    exact h
  · simp at e

/-- **Inserting the precondition checks of a CFG keeps it without `assert`**: it inserts checks
    before commands and at the end of blocks. -/
private theorem transformCFG_noAsserts (mark : MetaDataElem.Field Expression)
    (tyTaken : Std.HashSet String) (n : String) {g : DetCFG} (hg : CFGNoAsserts g) :
    Post (transformCFG mark tyTaken n g) fun r => CFGNoAsserts r.2 := by
  unfold transformCFG
  dsimp only
  split
  · exact .bind (Q₁ := fun _ => False) .throw fun _ h => h.elim
  · refine .bind (Post.true _) fun F _ =>
      .bind (runCFGCmdsTyped_noAsserts ?_ [] hg) fun ⟨c, g'⟩ hg' =>
        .bind (Post.true _) fun _ _ => .bind (Post.true _) fun _ _ => .pure ?_
    · intro _ cmd hcmd
      refine .bind (Post.true _) fun _ _ => .bind (Post.true _) fun _ _ => .pure ?_
      intro cs e
      refine cmdsOK_of_ite ?_ e
      refine cmdsOK_append.2 ⟨?_, fun c hc => ?_⟩
      · split
        · exact collectCmdPrecondAssertCmds_ok _ _ _ _
        · exact collectCallPrecondAssertCmds_ok _ _ _ _ _ _
      · rw [List.mem_singleton] at hc
        subst hc
        exact hcmd
    · intro lb hlb c hc
      obtain ⟨⟨⟨l, b⟩, as⟩, hmem, rfl⟩ := List.mem_map.1 hlb
      obtain ⟨hb, has⟩ := List.of_mem_zip hmem
      rcases List.mem_append.1 hc with hc | hc
      · exact hg' _ hb c hc
      · obtain ⟨⟨_, b0⟩, -, rfl⟩ := List.mem_map.1 has
        dsimp only at hc
        split at hc
        · exact collectPrecondAssertCmds_ok _ _ _ _ _ _ c hc
        · cases hc
        · cases hc

/-- The statements checking the well-formedness of a contract have no `assert`: checks of the
    preconditions of its calls and assumptions of its clauses. -/
private theorem contractCondStmts_noAsserts (F : @Lambda.Factory CoreLParams)
    (tyTaken : Std.HashSet String) (proc : Procedure)
    (pre post : Expression.Expr → Expression.Expr) :
    Block.noAsserts (contractCondStmts F tyTaken proc pre post) = true := by
  have hp : ∀ e al ul md, Block.noAsserts (processCondition F tyTaken e al ul md) = true := by
    intro e al ul md
    rw [processCondition, Block.noAsserts_append, Block.noAsserts_singleton,
      collectPrecondAsserts, noAsserts_cmdStmts (collectPrecondAssertCmds_ok _ _ _ _ _ _),
      Bool.true_and]
    exact stmt_ok_of_cmd _ rfl
  rw [contractCondStmts, Block.noAsserts_append]
  exact Bool.and_eq_true_iff.2 ⟨(Block.noAsserts_flatMap _ _).2 fun ⟨_, _⟩ _ => hp _ _ _ _,
    (Block.noAsserts_flatMap _ _).2 fun ⟨_, _⟩ _ => hp _ _ _ _⟩

/-- **The well-formedness procedure of a contract has no `assert`**: its body is checks and
    assumptions. -/
private theorem mkContractWFProc_noAsserts {F : @Lambda.Factory CoreLParams}
    {tyTaken taken : Std.HashSet String} {proc wf : Procedure} {labels : List String}
    (h : mkContractWFProc F tyTaken taken proc = some (wf, labels)) : BodyNoAsserts wf := by
  unfold mkContractWFProc at h
  dsimp only at h
  split at h
  · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  refine (bodyNoAsserts_structured rfl).2 ?_
  generalize hres : List.foldl _ _ (contractCondStmts F tyTaken proc _ _) = res
  obtain ⟨rev, nm, rl⟩ := res
  have key : ∀ s ∈ (rev, nm, rl).1, Stmt.allCmds CmdExt.isNotAssert s = true := by
    rw [← hres]
    refine foldl_inv (P := fun x : List Statement × Std.HashSet String × List String =>
      ∀ s ∈ x.1, Stmt.allCmds CmdExt.isNotAssert s = true) _ ?_ _ (fun _ h => nomatch h)
    rintro ⟨acc, names, labels⟩ s hs hacc
    dsimp only
    split
    · intro s' hs'
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact stmt_ok_of_cmd _ rfl
      · exact hacc s' hs'
    · intro s' hs'
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact (Block.noAsserts_iff _).1 (contractCondStmts_noAsserts _ _ _ _ _) _ hs
      · exact hacc s' hs'
  dsimp only
  rw [Block.noAsserts_iff]
  intro s hs
  rw [List.mem_reverse] at hs
  exact key s ((List.dropWhile_sublist _).subset hs)

/-! ## Renaming the inserted checks -/

mutual
/-- Relabelling the checks of a statement, by a relabelling that keeps each command's kind,
    keeps whether the statement has an `assert`. -/
private theorem stmt_mapChecksM_noAsserts {σ : Type} (g : Command → StateM σ Command)
    (fLoop : List String → MetaData Expression → StateM σ (MetaData Expression))
    (hg : ∀ c st, CmdExt.isNotAssert (g c st).1 = CmdExt.isNotAssert c)
    (s : Statement) (st : σ) :
    Stmt.allCmds CmdExt.isNotAssert (Statement.mapChecksM g fLoop s st).1 =
      Stmt.allCmds CmdExt.isNotAssert s := by
  match s with
  | .cmd c =>
    have h0 := hg c st
    simp only [Statement.mapChecksM, bind, StateT.bind, pure, StateT.pure]
    rcases h1 : g c st with ⟨a, s'⟩
    rw [h1] at h0
    dsimp only
    rw [Stmt.allCmds_isNotAssert_cmd, Stmt.allCmds_isNotAssert_cmd]
    exact h0
  | .block l b md =>
    have h0 := stmts_mapChecksM_noAsserts g fLoop hg b st
    simp only [Statement.mapChecksM, bind, StateT.bind, pure, StateT.pure]
    rcases h1 : Statements.mapChecksM g fLoop b st with ⟨a, s'⟩
    rw [h1] at h0
    dsimp only
    rw [Stmt.allCmds_isNotAssert_block, Stmt.allCmds_isNotAssert_block]
    exact h0
  | .ite c t e md =>
    have h0 := stmts_mapChecksM_noAsserts g fLoop hg t st
    simp only [Statement.mapChecksM, bind, StateT.bind, pure, StateT.pure]
    rcases h1 : Statements.mapChecksM g fLoop t st with ⟨a, s'⟩
    rw [h1] at h0
    dsimp only
    have h2 := stmts_mapChecksM_noAsserts g fLoop hg e s'
    rcases h3 : Statements.mapChecksM g fLoop e s' with ⟨a', s''⟩
    rw [h3] at h2
    dsimp only
    rw [Stmt.allCmds_isNotAssert_ite, Stmt.allCmds_isNotAssert_ite, ← h0, ← h2]
  | .loop g' m inv b md =>
    simp only [Statement.mapChecksM, bind, StateT.bind, pure, StateT.pure]
    rcases h1 : fLoop (List.map Prod.fst inv) md st with ⟨md', s'⟩
    dsimp only
    have h0 := stmts_mapChecksM_noAsserts g fLoop hg b s'
    rcases h3 : Statements.mapChecksM g fLoop b s' with ⟨a', s''⟩
    rw [h3] at h0
    rw [Stmt.allCmds_isNotAssert_loop, Stmt.allCmds_isNotAssert_loop]
    exact h0
  | .exit l md => rfl
  termination_by sizeOf s
/-- Relabelling the checks of a list, by a relabelling that keeps each command's kind, keeps
    whether the list has an `assert`. -/
private theorem stmts_mapChecksM_noAsserts {σ : Type} (g : Command → StateM σ Command)
    (fLoop : List String → MetaData Expression → StateM σ (MetaData Expression))
    (hg : ∀ c st, CmdExt.isNotAssert (g c st).1 = CmdExt.isNotAssert c)
    (ss : List Statement) (st : σ) :
    Block.noAsserts (Statements.mapChecksM g fLoop ss st).1 = Block.noAsserts ss := by
  match ss with
  | [] => rfl
  | s :: rest =>
    have h0 := stmt_mapChecksM_noAsserts g fLoop hg s st
    simp only [Statements.mapChecksM, bind, StateT.bind, pure, StateT.pure]
    rcases h1 : Statement.mapChecksM g fLoop s st with ⟨a, s'⟩
    rw [h1] at h0
    dsimp only
    have h2 := stmts_mapChecksM_noAsserts g fLoop hg rest s'
    rcases h3 : Statements.mapChecksM g fLoop rest s' with ⟨a', s''⟩
    rw [h3] at h2
    dsimp only
    rw [Block.noAsserts_cons, Block.noAsserts_cons, ← h0, ← h2]
  termination_by sizeOf ss
end

/-- **Relabelling the checks of a body keeps it without `assert`.** -/
private theorem mapCheckLabelsM_noAsserts {σ : Type}
    (f : String → MetaData Expression → StateM σ (String × MetaData Expression))
    (fLoop : List String → MetaData Expression → StateM σ (MetaData Expression))
    (q : Procedure) (hq : BodyNoAsserts q) (st : σ) :
    BodyNoAsserts { q with body := (Procedure.Body.mapCheckLabelsM f q.body fLoop st).1 } := by
  unfold Procedure.Body.mapCheckLabelsM
  rcases hb : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
  · simp only [bind, StateT.bind, pure, StateT.pure]
    rw [bodyNoAsserts_structured hb] at hq
    refine (bodyNoAsserts_structured rfl).2 ?_
    refine (stmts_mapChecksM_noAsserts _ _ (fun c st => ?_) ss st).trans hq
    split
    · rename_i k l e md
      rcases h : f l md st with ⟨⟨l', md'⟩, st'⟩
      simp only [StateT.bind, StateT.pure, h]
      cases k <;> rfl
    · rfl
  · rw [bodyNoAsserts_cfg hb] at hq
    simp only [bind, StateT.bind, pure, StateT.pure]
    refine (bodyNoAsserts_cfg rfl).2 fun lb hlb c hc => ?_
    dsimp only at hlb
    have key := stateM_mapM_loop_mem _ (fun (lb lb' : String ×
      BasicBlock String Command Expression) =>
      ∀ c' ∈ lb'.2.cmds, ∃ c ∈ lb.2.cmds, CmdExt.isNotAssert c' = CmdExt.isNotAssert c)
      (fun a st => ?_) g.blocks [] st lb hlb
    · rcases key with h | ⟨lb0, hb0, hr⟩
      · cases h
      · obtain ⟨c0, hc0, he⟩ := hr c hc
        rw [he]
        exact hq _ hb0 c0 hc0
    · obtain ⟨l, b⟩ := a
      intro c' hc'
      simp only [StateT.bind, StateT.pure] at hc'
      have key' := stateM_mapM_run_mem _ (fun c c' : Command =>
        CmdExt.isNotAssert c' = CmdExt.isNotAssert c) (fun c st => ?_) b.cmds st c' hc'
      · exact key'
      · split
        · rename_i k l e md
          rcases h : f l md st with ⟨⟨l', md'⟩, st'⟩
          cases k <;> rfl
        · rfl
  · simp only [pure, StateT.pure]
    exact bodyNoAsserts_abstract rfl

/-- **Renaming the inserted checks keeps every body without `assert`.** -/
private theorem freshenCheckLabels_noAsserts (mark : MetaDataElem.Field Expression)
    (global : Std.HashSet String) {ds : List Decl} (hd : EveryProc BodyNoAsserts { decls := ds }) :
    EveryProc BodyNoAsserts { decls := freshenCheckLabels mark global ds } := by
  intro q md hq
  obtain ⟨d, hd', hdq⟩ := List.mem_map.1 hq
  rcases d with _ | _ | _ | _ | ⟨p, md'⟩ | _ <;> try cases hdq
  exact mapCheckLabelsM_noAsserts _ _ p (hd p _ hd') _

/-! ## The pass -/

/-- The declarations `transformDecls` returns have bodies without `assert` when its input's
    have none. -/
private theorem transformDecls_noAsserts (cWF : ContractWFMode)
    (mark : MetaDataElem.Field Expression)
    (tyTaken taken listed generatedWF : Std.HashSet String) {decls : List Decl}
    (hd : ProcsOK decls BodyNoAsserts) :
    Post (precondElim.transformDecls cWF mark tyTaken taken listed generatedWF decls)
      fun r => ProcsOK r.2.1 BodyNoAsserts := by
  unfold precondElim.transformDecls
  dsimp only
  refine .bind (Post.forIn_loop
    (I := fun b : Std.HashSet String × Array Decl × Bool × Array String × List Decl =>
      ProcsOK b.2.1.toList BodyNoAsserts ∧ ProcsOK b.2.2.2.2 BodyNoAsserts)
    (J := fun b : Std.HashSet String × Array Decl × Bool × Array String × List Decl =>
      ProcsOK b.2.1.toList BodyNoAsserts)
    (fun b => b.2.2.2.2.length) ⟨nofun, hd⟩ fun b hb => ?_) fun r hr => .pure hr
  obtain ⟨tk, acc, ch, wl, rem⟩ := b
  obtain ⟨ha, hr⟩ := hb
  dsimp only at ha hr ⊢
  split
  · rename_i hne
    obtain ⟨d, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hrest : ProcsOK rest BodyNoAsserts := fun q md h => hr q md (List.mem_cons_of_mem _ h)
    simp only [List.head_cons, List.tail_cons]
    have hd1 : ProcsOK [d] BodyNoAsserts := fun q md h =>
      hr q md (List.mem_cons.2 (.inl (List.mem_singleton.1 h)))
    split
    · rename_i _ p md
      have hp : BodyNoAsserts p := hd1 p md (List.mem_singleton_self _)
      split
      · exact .pure ⟨⟨procsOK_push ha hd1, hrest⟩, by simp⟩
      refine .bind (Post.true _) fun F _ => ?_
      split
      all_goals
        repeat'
          first
          | exact .throw
          | refine .bind (transformStmts_noAsserts _ _ _ _ ((bodyNoAsserts_structured ‹_›).1 hp))
              fun _ hss => ?_
          | refine .bind (transformCFG_noAsserts _ _ _ ((bodyNoAsserts_cfg ‹_›).1 hp))
              fun _ hg => ?_
          | refine .bind (Post.pure (Q := fun r : Bool × Procedure => BodyNoAsserts r.2)
              (by first
                | exact (bodyNoAsserts_structured rfl).2 ‹_›
                | exact (bodyNoAsserts_cfg rfl).2 ‹_›
                | exact hp)) fun _ hp' => ?_
          | refine .bind (Post.true _) fun _ _ => ?_
          | refine .pure ⟨⟨?_, hrest⟩, by simp⟩
          | split
      all_goals dsimp only
      all_goals refine procsOK_push (procsOK_insertBeforeRun ha ?_) fun q md' h => ?_
      all_goals first
        | exact mkWFLemmas_procsOK _ _ _ _ _
        | exact fun _ _ h => absurd h List.not_mem_nil
        | (intro q' md'' h'
           cases List.mem_singleton.1 h'
           exact mkContractWFProc_noAsserts ‹_›)
        | (cases List.mem_singleton.1 h
           exact hp')
    all_goals
      repeat'
        first
        | exact .throw
        | refine .bind (Post.true _) fun _ _ => ?_
        | refine .pure ⟨⟨?_, hrest⟩, by simp⟩
        | split
    all_goals dsimp only
    all_goals first
      | exact procsOK_push ha hd1
      | exact procsOK_push (procsOK_app ha (mkFuncWFLemmas_procsOK _ _ _ _ _ _))
          fun _ _ h => by simp at h
      | exact procsOK_push (procsOK_app ha (mkWFLemmas_procsOK _ _ _ _ _))
          fun _ _ h => by simp at h
      | exact procsOK_push (procsOK_app (procsOK_app ha (procsOK_foldl_flatten _ _ _ _ _ _))
          fun _ _ h => by simp at h) fun _ _ h => by simp at h
  · exact .pure ha

/-- **Precondition elimination keeps every body without `assert`.** -/
private theorem precondElim_noAsserts_post (p : Program) (cWF : ContractWFMode)
    (tyTaken : Std.HashSet String) (hP : EveryProc BodyNoAsserts p) :
    Post (precondElim p cWF tyTaken) fun r => EveryProc BodyNoAsserts r.2 := by
  intro σ r σ' h
  have ht := transformDecls_noAsserts cWF (insertedCheckKey p) tyTaken
    (Std.HashSet.ofList p.takenNamesAndFuncs)
    (Std.HashSet.ofList (List.flatMap Decl.lemmaNames p.decls))
    (Std.HashSet.ofList (p.decls.flatMap fun
      | .proc q _ => q.header.lemmas.filter (Procedure.isWFProcName q.header.name.name)
      | _ => [])) (decls := p.decls) fun q md h => hP q md h
  unfold precondElim at h
  simp only [bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, MonadExcept.tryCatch,
    tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.lift, getFactory, setFactory,
    get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, modify,
    modifyGet, MonadStateOf.modifyGet, ExceptT.run, pure, ExceptT.pure,
    StateT.pure, Functor.map, StateT.map, EarlyReturnT.return, throw, throwThe,
    MonadExceptOf.throw, EarlyReturn.runK] at h
  generalize hr : precondElim.transformDecls _ _ _ _ _ _ _ σ = res at h
  obtain ⟨_ | ⟨c, ds, wl⟩, σ1⟩ := res
  all_goals simp only [StateT.pure, StateT.map, StateT.bind, StateT.modifyGet,
    ExceptT.bindCont, pure, bind] at h
  · cases h
  obtain ⟨⟨-, rfl⟩, -⟩ := h
  exact freshenCheckLabels_noAsserts _ _ fun q md hq => ht _ _ _ hr q md hq

/-- **Precondition elimination keeps a program without `assert` without one**, in either
    contract mode: it inserts checks into procedure bodies and adds lemmas and well-formedness
    procedures whose bodies are checks and assumptions (`mkContractWFProc_noAsserts`). -/
theorem precondElim_keeps_noAsserts (cWF : ContractWFMode) :
    PhaseKeeps (precondElimPipelinePhase cWF) Program.noAsserts := by
  refine PhaseKeeps.noAsserts_of_everyProc ?_
  intro prog out hr hP
  obtain ⟨s, s', b, h⟩ := hr
  refine Post.recordIdentPrefixes (Q := EveryProc BodyNoAsserts) (Post.withClaimedPrefixes
    (fun _ => .bind (Post.true _) fun _ _ => .bind (precondElim_noAsserts_post prog cWF _ hP)
      fun r hr => .bind (Post.true _) fun _ _ => .pure ?_) fun _ _ h => h)
    (fun _ _ h => h) _ _ _ h
  split
  · exact hr
  · exact hr

end -- public section

end Transport
end Core
