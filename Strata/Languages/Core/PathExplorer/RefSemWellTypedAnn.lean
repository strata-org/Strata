/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSemWellTyped
public import Strata.Languages.Core.PathExplorer.TreeRun
import all Strata.Languages.Core.PathExplorer.RefSemWellTyped
import Strata.DL.Imperative.StmtProps

/-! # Annotated reads and ground declarations, from the passive VC generator's typing

The statements a run of a structured procedure executes annotate every free variable of their
expressions (`stmtAnn`) when `PassiveVC.verifyStmts` is well typed with nothing in scope once its
snapshot reads are typed (the typing part of `PassiveVC.StructuredPre`) and the body is kept by
`PassiveVC.typeOldSnapshots` (`stmtAnn_of_structuredPre`).

Such a body declares only ground monotypes when it has no calls (`body_ground_pre`), and the
procedure's formals have ground types (`formals_ground_pre`).

Key results: `exprAnn_of_exprTyped`, `stmtAnn_of_structuredPre`, `body_ground_pre`,
`formals_ground_pre`.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- An expression typed under its own annotations annotates every free variable. -/
theorem exprAnn_of_exprTyped {e : Expression.Expr} {ty : Expression.Ty}
    (he : Expression.Typed e ty) : exprAnn e = true := by
  obtain ⟨-, -, -, hfa, -⟩ := he
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨τ, h, -⟩ := hfa p.1 p.2 hp
  simp [h]

mutual
/-- A statement whose right-hand sides and conditions are typed annotates every free variable of
    its expressions (`stmtAnn`) throughout. -/
private theorem stmt_ann_of :
    ∀ (s : Statement) {Γ : VarTyping Expression}, Stmt.rhsTyped Expression.Typed Γ s →
      Stmt.condsTyped Expression.Typed s → Stmt.allSubstmts stmtAnn s = true
  | .cmd (.cmd (.init x ty (.det e) md)), _, hr, _ => by
    rw [Stmt.allSubstmts_cmd]; exact exprAnn_of_exprTyped hr
  | .cmd (.cmd (.set x (.det e) md)), _, hr, _ => by
    rw [Stmt.allSubstmts_cmd]; obtain ⟨T, -, he⟩ := hr x (by simp); exact exprAnn_of_exprTyped he
  | .cmd (.cmd (.init _ _ .nondet _)), _, _, _ | .cmd (.cmd (.set _ .nondet _)), _, _, _
  | .cmd (.call _ _ _ _), _, _, _ => by rw [Stmt.allSubstmts_cmd]; rfl
  | .cmd (.cmd (.assert l e md)), _, _, hc | .cmd (.cmd (.check l e md)), _, _, hc
  | .cmd (.cmd (.assume l e md)), _, _, hc | .cmd (.cmd (.cover l e md)), _, _, hc => by
    rw [Stmt.allSubstmts_cmd]; exact exprAnn_of_exprTyped hc
  | .block _ ss _, _, hr, hc => by
    rw [Stmt.allSubstmts_block, Bool.and_eq_true]
    exact ⟨rfl, block_ann_of ss hr hc⟩
  | .ite (.det g) tss ess _, _, hr, hc => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨exprAnn_of_exprTyped hr.1, block_ann_of tss hr.2.1 hc.1, block_ann_of ess hr.2.2 hc.2⟩
  | .ite .nondet tss ess _, _, hr, hc => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨rfl, block_ann_of tss hr.2.1 hc.1, block_ann_of ess hr.2.2 hc.2⟩
  | .loop (.det g) _ _ body _, _, hr, hc => by
    rw [Stmt.allSubstmts_loop, Bool.and_eq_true]
    exact ⟨exprAnn_of_exprTyped hc.1, block_ann_of body hr hc.2.2⟩
  | .loop .nondet _ _ body _, _, hr, hc => by
    rw [Stmt.allSubstmts_loop, Bool.and_eq_true]
    exact ⟨rfl, block_ann_of body hr hc.2.2⟩
  | .exit _ _, _, _, _ => by rw [Stmt.allSubstmts_exit]; rfl

/-- Statements whose right-hand sides and conditions are typed annotate every free variable of
    their expressions (`stmtAnn`) throughout. -/
private theorem block_ann_of :
    ∀ (ss : List Statement) {Γ : VarTyping Expression}, Block.rhsTyped Expression.Typed Γ ss →
      Block.condsTyped Expression.Typed ss → Block.allSubstmts stmtAnn ss = true
  | [], _, _, _ => Block.allSubstmts_nil _
  | s :: ss, _, hr, hc => by
    rw [Block.allSubstmts_cons, Bool.and_eq_true]
    exact ⟨stmt_ann_of s hr.1 hc.1, block_ann_of ss hr.2 hc.2⟩
end

/-- **The statements a run of `p` executes annotate every free variable** (`stmtAnn`), when
    `PassiveVC.verifyStmts p body` is well typed with nothing in scope once its snapshot reads are
    typed and the body is kept by `PassiveVC.typeOldSnapshots`. -/
theorem stmtAnn_of_structuredPre {p : Procedure} {body : List Statement}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body) :
    Block.allSubstmts stmtAnn (p.contractWrapped body) = true := by
  rw [contractWrapped_eq]
  obtain ⟨⟨hr, hc, -⟩, -⟩ := wrapped_exprsTyped hwt hsnap
  exact block_ann_of _ hr hc

/-! ## A part of a well-typed statement list -/

/-- A well-typed concatenation has a well-typed first part. -/
private theorem wellTyped_append_left {Γ : VarTyping Expression} {a b : List Statement}
    (h : Statements.WellTyped Γ (a ++ b)) : Statements.WellTyped Γ a := by
  obtain ⟨hE, N, hN⟩ := h
  suffices key : ∀ {Γ : VarTyping Expression} {a : List Statement},
      Block.ExprsTyped Expression.Typed Γ (a ++ b) → Block.nondetGround GroundTy N Γ (a ++ b) →
      Block.ExprsTyped Expression.Typed Γ a ∧ Block.nondetGround GroundTy N Γ a from
    (key hE hN).elim fun h1 h2 => ⟨h1, N, h2⟩
  intro Γ a
  induction a generalizing Γ with
  | nil => intro _ _; exact ⟨⟨trivial, trivial, trivial⟩, trivial⟩
  | cons s a ih =>
    intro hE hN
    simp only [List.cons_append, Block.ExprsTyped, Block.rhsTyped, Block.condsTyped,
      Block.fvarTypesWellAnnotated, Block.nondetGround] at hE hN ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hE
    obtain ⟨⟨r, c, f⟩, n⟩ := ih ⟨h2, h4, h6⟩ hN.2
    exact ⟨⟨⟨h1, r⟩, ⟨h3, c⟩, h5, f⟩, hN.1, n⟩

/-! ## Ground declarations -/

mutual
/-- A statement without calls whose right-hand sides are typed and whose nondeterministic
    assignments write ground types declares only ground monotypes. -/
private theorem stmt_ground_of {N : CoreIdent → Prop} {f : Statement → Bool}
    (hf : ∀ n ty args md, f (.cmd (.call n ty args md)) = false) :
    ∀ (s : Statement) {Γ : VarTyping Expression}, Stmt.rhsTyped Expression.Typed Γ s →
      Stmt.nondetGround GroundTy N Γ s → Stmt.allSubstmts f s = true →
      Statement.Ground s
  | .cmd (.cmd (.init x ty (.det e) md)), _, hr, _, _ => by
    obtain ⟨τ, hτ, hg, -⟩ := hr
    exact groundTy_iff_groundMono.1 ⟨_, hτ, hg⟩
  | .cmd (.cmd (.init x ty .nondet md)), _, _, hn, _ => by
    simp only [Stmt.nondetGround, CmdExt.nondetGround, ExprOrNondet.feeds] at hn
    obtain ⟨τ, hτ, hg⟩ := hn.2 (hn.1 trivial)
    exact groundTy_iff_groundMono.1 ⟨_, hτ, hg⟩
  | .cmd (.cmd (.set _ _ _)), _, _, _, _ | .cmd (.cmd (.assert _ _ _)), _, _, _, _
  | .cmd (.cmd (.check _ _ _)), _, _, _, _ | .cmd (.cmd (.assume _ _ _)), _, _, _, _
  | .cmd (.cmd (.cover _ _ _)), _, _, _, _ => trivial
  | .cmd (.call _ _ _ _), _, _, _, hnc => by
    rw [Stmt.allSubstmts_cmd, hf] at hnc; cases hnc
  | .block _ ss _, _, hr, hn, hnc => by
    rw [Stmt.allSubstmts_block, Bool.and_eq_true] at hnc
    exact block_ground_of hf ss hr hn hnc.2
  | .ite _ tss ess _, _, hr, hn, hnc => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at hnc
    exact ⟨block_ground_of hf tss hr.2.1 hn.1 hnc.2.1, block_ground_of hf ess hr.2.2 hn.2 hnc.2.2⟩
  | .loop _ _ _ body _, _, hr, hn, hnc => by
    rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at hnc
    exact block_ground_of hf body hr hn hnc.2
  | .exit _ _, _, _, _, _ => trivial

/-- Statements without calls whose right-hand sides are typed and whose nondeterministic
    assignments write ground types declare only ground monotypes. -/
private theorem block_ground_of {N : CoreIdent → Prop} {f : Statement → Bool}
    (hf : ∀ n ty args md, f (.cmd (.call n ty args md)) = false) :
    ∀ (ss : List Statement) {Γ : VarTyping Expression}, Block.rhsTyped Expression.Typed Γ ss →
      Block.nondetGround GroundTy N Γ ss → Block.allSubstmts f ss = true →
      Statements.Ground ss
  | [], _, _, _, _ => trivial
  | s :: ss, _, hr, hn, hnc => by
    rw [Block.allSubstmts_cons, Bool.and_eq_true] at hnc
    exact ⟨stmt_ground_of hf s hr.1 hn.1 hnc.1, block_ground_of hf ss hr.2 hn.2 hnc.2⟩
end

/-- **A body without calls declares only ground monotypes** (`Statements.Ground`), when
    every statement of the body passes a check `f` that rejects calls, and
    `PassiveVC.verifyStmts p body` is well typed with nothing in scope once its snapshot reads are
    typed and the body is kept by `PassiveVC.typeOldSnapshots`. -/
theorem body_ground_pre {p : Procedure} {body : List Statement}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body) {f : Statement → Bool}
    (hf : ∀ n ty args md, f (.cmd (.call n ty args md)) = false)
    (hnc : Block.allSubstmts f body = true) : Statements.Ground body := by
  have hN := wrapped_exprsTyped hwt hsnap
  rw [List.append_assoc] at hN
  obtain ⟨⟨hr, -, -⟩, N, hn⟩ := wellTyped_append_left (wellTyped_append_right hN)
  exact block_ground_of hf body hr hn hnc

/-- A member of a well-typed statement list is well typed under the typing in scope at it. -/
private theorem wellTyped_mem :
    ∀ {Γ : VarTyping Expression} {L : List Statement}, Statements.WellTyped Γ L → ∀ s ∈ L,
      ∃ Γ', Statements.WellTyped Γ' [s]
  | _, [], _, _, hs => by cases hs
  | Γ, t :: L, h, s, hs => by
    have h := wellTyped_cons h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨Γ, h.1⟩
    · exact wellTyped_mem h.2 s hs

/-- **The formals of `p` have ground types**, when `PassiveVC.verifyStmts p body` is well typed
    with nothing in scope once its snapshot reads are typed: their unconstrained declarations
    write ground types (`Block.nondetGround`). -/
theorem formals_ground_pre {p : Procedure} {body : List Statement}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body))) :
    ∀ xt ∈ procFormals p, xt.2.IsGround := by
  have h := hwt
  unfold PassiveVC.verifyStmts at h
  rw [typeOldSnapshots_append, typeOldSnapshots_append] at h
  have h1 := wellTyped_append_left (wellTyped_append_left h)
  intro xt hxt
  have hmem : Statement.init xt.1 (.forAll [] xt.2) .nondet #[] ∈
      PassiveVC.typeOldSnapshots (ProcBodyVerify.paramInits p.header) := by
    unfold PassiveVC.typeOldSnapshots ProcBodyVerify.paramInits
    rw [List.map_map]
    exact List.mem_map.2 ⟨xt, hxt, rfl⟩
  obtain ⟨Γ', -, N, hn⟩ := wellTyped_mem h1 _ hmem
  simp only [Block.nondetGround, Stmt.nondetGround, CmdExt.nondetGround, ExprOrNondet.feeds,
    and_true] at hn
  obtain ⟨τ, hτ, hg⟩ := hn.2 (hn.1 trivial)
  simp only [LTy.toMonoType?, Option.some.injEq] at hτ
  exact hτ ▸ hg

end -- public section

end Core.SymExec
