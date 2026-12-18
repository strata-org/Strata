/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSemTyping
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCall
import all Strata.Languages.Core.PathExplorer.RefSemTyping
public import Strata.Languages.Core.PathExplorer.RefSemWellTyped
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
public import Strata.Transform.CoreSpecification
public import Strata.Languages.Core.Analysis.ProcedureCorrectness
import Strata.Util.ListMapProps
public import Strata.Languages.Core.WF
public import Strata.Languages.Core.Typing.Soundness.Core
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerFresh
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Transform.DefInlineRewriteCorrect
import Strata.DL.Lambda.LTyUnifyProps
import Strata.DL.Imperative.StmtProps

/-! # The procedure text the path explorer's proofs need

Premises the path explorer's proofs take from a procedure's text: its names avoid the run's
symbol prefix (`wrapped_noSym_procSymPrefix`), its statements annotate operators at instances of
the factory's functions (`stmtOpsOK`), and their annotations are ground (`stmtAnnGround`), which
follows from the annotation bound of the type checker's typing for a procedure without type
parameters (`wrapped_annGround`).

Key results (private to the module): `wrapped_noSym_procSymPrefix`, `wrapped_annGround`.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-! ## Premises from the procedure's text -/

/-- An expression whose variable names avoid the symbol prefix mentions no symbol name. -/
private theorem exprNoSym_of_getVars {pre : String} {e : Expression.Expr}
    (h : ∀ x ∈ LExpr.LExpr.getVars e, isSymName pre x = false) : exprNoSym pre e = true := by
  unfold exprNoSym
  rw [List.all_eq_true]
  intro ⟨x, ty⟩ hx
  simp [h x (LExpr.mem_getVars_of_mem_freeVars hx)]

/-- A guard whose variable names avoid the symbol prefix mentions no symbol name. -/
private theorem guardNoSym_of_getVars {pre : String} {g : ExprOrNondet Expression}
    (h : ∀ x ∈ g.getVars, isSymName pre x = false) : guardNoSym pre g = true := by
  cases g with
  | det e => exact exprNoSym_of_getVars h
  | nondet => rfl

mutual
/-- A statement whose read and declared names avoid the symbol prefix mentions no symbol name,
    nor does any statement nested in it. -/
private theorem stmt_noSym_of_vars {pre : String} :
    ∀ s : Statement, (∀ x ∈ Stmt.getVars s, isSymName pre x = false) →
      (∀ x ∈ Stmt.definedVars s false, isSymName pre x = false) →
      Stmt.allSubstmts (stmtNoSym pre) s = true
  | .cmd (.cmd c), hr, hd => by
    rw [Stmt.allSubstmts_cmd]
    simp only [Stmt.getVars] at hr
    cases c with
    | init x ty e md =>
      have hx : isSymName pre x = false := hd x (by
        simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars])
      simp only [stmtNoSym, cmdNoSym, hx, Bool.not_false, Bool.true_and]
      exact guardNoSym_of_getVars hr
    | set x e md => exact guardNoSym_of_getVars hr
    | assert l e md => exact exprNoSym_of_getVars hr
    | check l e md => exact exprNoSym_of_getVars hr
    | assume l e md => exact exprNoSym_of_getVars hr
    | cover l e md => exact exprNoSym_of_getVars hr
  | .cmd (.call ..), _, _ => by rw [Stmt.allSubstmts_cmd]; rfl
  | .block l ss md, hr, hd => by
    rw [Stmt.allSubstmts_block]
    simp only [Stmt.getVars] at hr
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hd
    simp only [stmtNoSym, Bool.true_and]
    exact block_noSym_of_vars ss hr hd
  | .ite g tss ess md, hr, hd => by
    rw [Stmt.allSubstmts_ite]
    simp only [Stmt.getVars] at hr
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hd
    simp only [stmtNoSym, Bool.and_eq_true]
    exact ⟨guardNoSym_of_getVars fun x hx => hr x (by simp [hx]),
      block_noSym_of_vars tss (fun x hx => hr x (by simp [hx])) (fun x hx => hd x (by simp [hx])),
      block_noSym_of_vars ess (fun x hx => hr x (by simp [hx])) (fun x hx => hd x (by simp [hx]))⟩
  | .loop g m inv body md, hr, hd => by
    rw [Stmt.allSubstmts_loop]
    simp only [Stmt.getVars] at hr
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hd
    simp only [stmtNoSym, Bool.and_eq_true]
    exact ⟨guardNoSym_of_getVars fun x hx => hr x (by simp [hx]),
      block_noSym_of_vars body (fun x hx => hr x (by simp [hx])) hd⟩
  | .exit l md, _, _ => by rw [Stmt.allSubstmts_exit]; rfl

/-- A block whose read and declared names avoid the symbol prefix mentions no symbol name. -/
private theorem block_noSym_of_vars {pre : String} :
    ∀ ss : List Statement, (∀ x ∈ Block.getVars ss, isSymName pre x = false) →
      (∀ x ∈ Block.definedVars ss false, isSymName pre x = false) → BlockNoSym pre ss
  | [], _, _ => Block.allSubstmts_nil _
  | s :: ss, hr, hd => by
    simp only [Block.getVars, Block.definedVars, List.mem_append] at hr hd
    simp only [BlockNoSym, Block.allSubstmts_cons, Bool.and_eq_true]
    exact ⟨stmt_noSym_of_vars s (fun x hx => hr x (Or.inl hx)) (fun x hx => hd x (Or.inl hx)),
      block_noSym_of_vars ss (fun x hx => hr x (Or.inr hx)) (fun x hx => hd x (Or.inr hx))⟩
end

/-- The run's symbol prefix: the precondition assumes, the structured body and the
    postcondition checks of `p` mention no name with it. -/
private theorem wrapped_noSym_procSymPrefix {p : Procedure} {extraNames : List String}
    {tag : String} {free : Bool} (hfree : ProcNamesFree free p) {body : List Statement}
    {opq : Bool} (hb : p.body = .structured body opq) :
    BlockNoSym (procSymPrefix p extraNames tag free) (p.contractWrapped body) := by
  rw [contractWrapped_eq]
  obtain ⟨hpre, hpost, hbody⟩ := procNoSym p extraNames tag free hfree
  rw [hb] at hbody
  exact wrapped_noSym (pres_noSym hpre) (posts_noSym hpost) hbody

/-- What the path explorer needs of a statement's own expressions beyond type checking: operators
    annotated at instances of the types of `F`'s functions (`opsInstantiated`). -/
@[expose] def stmtOpsOK (F : Lambda.Factory CoreLParams) (s : Statement) : Bool :=
  (stmtOwnCollect (fun e => [e]) (fun _ => []) s).all (opsInstantiated F)

/-- A statement's own expressions have ground annotations (`DefInline.annGround`). -/
@[expose] def stmtAnnGround (s : Statement) : Bool :=
  (stmtOwnCollect (fun e => [e]) (fun _ => []) s).all DefInline.annGround

/-- An expression none of whose annotations' type variables is collected has ground annotations
    (`DefInline.annGround`). -/
private theorem annGround_of_annotTyVars {e : Expression.Expr} {L : List String}
    (hL : ∀ v ∈ annotTyVars e, v ∈ L) (hnil : L = []) : DefInline.annGround e = true := by
  subst hnil
  refine DefInline.annGround_of_ground (LExpr.AnnGround.of_exprAnnotTys fun τ hτ => ?_)
  rw [List.eq_nil_iff_forall_not_mem]
  intro v hv
  exact List.not_mem_nil (hL v (List.mem_flatMap.2 ⟨τ, hτ, hv⟩))

/-- The type variables of the annotations of a statement's own expressions are among what the
    statement collects with `annotTyVars`. -/
private theorem own_annotTyVars {ft : LMonoTy → List String} {s : Statement}
    {e : Expression.Expr} (he : e ∈ stmtOwnCollect (fun e => [e]) (fun _ => []) s) :
    ∀ v ∈ annotTyVars e, v ∈ stmtCollect annotTyVars ft s := by
  intro v hv
  cases s with
  | cmd c =>
    rw [stmtCollect_cmd]
    simp only [stmtOwnCollect, cmdCollect_of_ft_nil, List.mem_flatMap, List.mem_singleton] at he
    have he' : e ∈ Statement.cmdExprs c := by
      first
      | exact he
      | (obtain ⟨a, ha, rfl⟩ := he; exact ha)
    simp only [cmdCollect]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, he', hv⟩)
  | ite g _ _ _ =>
    rw [stmtCollect_ite]
    simp only [stmtOwnCollect, List.mem_flatMap, List.mem_singleton] at he
    have he' : e ∈ g.toList := by
      first
      | exact he
      | (obtain ⟨a, ha, rfl⟩ := he; exact ha)
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, he', hv⟩)
  | loop g m i _ _ =>
    rw [stmtCollect_loop]
    simp only [stmtOwnCollect, List.mem_flatMap, List.mem_singleton] at he
    have he' : e ∈ Statement.loopExprs g m i := by
      first
      | exact he
      | (obtain ⟨a, ha, rfl⟩ := he; exact ha)
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, he', hv⟩)
  | block _ _ _ | exit _ _ => simp [stmtOwnCollect] at he

mutual
/-- A statement from which `annotTyVars` collects nothing has ground annotations in its own
    expressions and in those of every statement nested in it. -/
private theorem stmt_annGround_of_collect :
    ∀ s : Statement, (∀ v ∈ stmtCollect annotTyVars LMonoTy.freeVars s, v ∈ ([] : List String)) →
      Stmt.allSubstmts stmtAnnGround s = true
  | s, h => by
    have hown : stmtAnnGround s = true := by
      unfold stmtAnnGround
      rw [List.all_eq_true]
      intro e he
      exact annGround_of_annotTyVars (fun v hv => h v (own_annotTyVars he v hv)) rfl
    match s, h, hown with
    | .cmd c, _, hown => rw [Stmt.allSubstmts_cmd]; exact hown
    | .exit l md, _, hown => rw [Stmt.allSubstmts_exit]; exact hown
    | .block l ss md, h, hown =>
      rw [Stmt.allSubstmts_block, hown, Bool.true_and]
      rw [stmtCollect_block] at h
      exact block_annGround_of_collect ss h
    | .ite g tss ess md, h, hown =>
      rw [Stmt.allSubstmts_ite, hown, Bool.true_and, Bool.and_eq_true]
      rw [stmtCollect_ite] at h
      exact ⟨block_annGround_of_collect tss fun v hv =>
          h v (List.mem_append_right _ (List.mem_append_left _ hv)),
        block_annGround_of_collect ess fun v hv =>
          h v (List.mem_append_right _ (List.mem_append_right _ hv))⟩
    | .loop g m i body md, h, hown =>
      rw [Stmt.allSubstmts_loop, hown, Bool.true_and]
      rw [stmtCollect_loop] at h
      exact block_annGround_of_collect body fun v hv => h v (List.mem_append_right _ hv)

/-- A statement list from which `annotTyVars` collects nothing has ground annotations in every
    statement's own expressions. -/
private theorem block_annGround_of_collect :
    ∀ ss : List Statement,
      (∀ v ∈ stmtsCollect annotTyVars LMonoTy.freeVars ss, v ∈ ([] : List String)) →
      Block.allSubstmts stmtAnnGround ss = true
  | [], _ => Block.allSubstmts_nil _
  | s :: ss, h => by
    rw [stmtsCollect_cons] at h
    rw [Block.allSubstmts_cons, Bool.and_eq_true]
    exact ⟨stmt_annGround_of_collect s fun v hv => h v (List.mem_append_left _ hv),
      block_annGround_of_collect ss fun v hv => h v (List.mem_append_right _ hv)⟩
end

/-- The statement of a command whose expressions have ground annotations passes
    `stmtAnnGround`. -/
private theorem cmd_annGround {c : Imperative.Cmd Expression}
    (h : ∀ e ∈ c.readExprs, DefInline.annGround e = true) :
    stmtAnnGround (Stmt.cmd (CmdExt.cmd c)) = true := by
  have hcol : stmtOwnCollect (fun e => [e]) (fun _ => []) (Stmt.cmd (CmdExt.cmd c)) =
      c.readExprs.flatMap (fun e => [e]) := cmdCollect_of_ft_nil _ _
  unfold stmtAnnGround
  rw [hcol, List.all_eq_true]
  intro e he
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
  rw [List.mem_singleton] at he
  exact he ▸ h a ha

/-- Statements of commands whose expressions have ground annotations pass `stmtAnnGround`. -/
private theorem cmds_annGround {l : List (Imperative.Cmd Expression)}
    (h : ∀ c ∈ l, ∀ e ∈ c.readExprs, DefInline.annGround e = true) :
    Block.allSubstmts stmtAnnGround (l.map (fun c => Stmt.cmd (CmdExt.cmd c))) = true := by
  induction l with
  | nil => exact Block.allSubstmts_nil _
  | cons c l ih =>
    simp only [List.map_cons, Block.allSubstmts_cons, Stmt.allSubstmts_cmd, Bool.and_eq_true]
    exact ⟨cmd_annGround (h c (List.mem_cons_self ..)),
      ih fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

/-- In a procedure without type parameters whose annotations mention only its type parameters
    (`TypeSpec.ProcWellTyped.annotTyVarsBound`), with a structured body, the statements a run
    executes have ground annotations in their own expressions. -/
private theorem wrapped_annGround {p : Procedure}
    (hbound : ∀ v ∈ procCollect annotTyVars LMonoTy.freeVars p, v ∈ p.header.typeArgs)
    {body : List Statement} {opq : Bool}
    (hb : p.body = .structured body opq) (hmono : p.header.typeArgs = []) :
    Block.allSubstmts stmtAnnGround (p.contractWrapped body) = true := by
  rw [contractWrapped_eq]
  rw [hmono] at hbound
  have hbody : ∀ v ∈ stmtsCollect annotTyVars LMonoTy.freeVars body, v ∈ ([] : List String) :=
    fun v hv => hbound v (by
      unfold procCollect
      rw [hb]
      exact List.mem_append_right _ hv)
  have hpre : ∀ x ∈ p.spec.preconditions.toList, DefInline.annGround x.2.expr = true :=
    fun x hx => annGround_of_annotTyVars (fun v hv => hbound v (by
      unfold procCollect
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨x.2, ?_, hv⟩))
      rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hx)) rfl
  have hpost : ∀ x ∈ p.spec.postconditions.toList, DefInline.annGround x.2.expr = true :=
    fun x hx => annGround_of_annotTyVars (fun v hv => hbound v (by
      unfold procCollect
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x.2, ?_, hv⟩))
      rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hx)) rfl
  simp only [Block.allSubstmts_append, Bool.and_eq_true]
  refine ⟨⟨cmds_annGround ?_, block_annGround_of_collect body hbody⟩, cmds_annGround ?_⟩
  · intro c hc e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    simp only [HasPassiveCmds.assume, Imperative.Cmd.readExprs, List.mem_singleton] at he
    subst he
    exact hpre x hx
  · intro c hc e he
    obtain ⟨⟨l, ch⟩, hx, rfl⟩ := List.mem_map.1 hc
    cases hattr : ch.attr with
    | Free =>
      simp only [hattr, HasPassiveCmds.assume, Imperative.Cmd.readExprs,
        List.mem_singleton] at he
      subst he; rfl
    | Default =>
      simp only [hattr, HasPassiveCmds.check, Imperative.Cmd.readExprs,
        List.mem_singleton] at he
      subst he
      exact hpost _ hx

end -- public section

end Core.SymExec
