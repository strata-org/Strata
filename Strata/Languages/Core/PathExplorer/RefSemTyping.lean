/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimStructured
public import Strata.Languages.Core.Typing.Preservation.SmallStep
public import Strata.Languages.Core.Logic.LangDefProps
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.Languages.Core.InstExprTyping
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.StmtProps
public import Strata.Transform.DefInlineRewrite
import Strata.Transform.DefInlineRewriteCorrect
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.Typing.Props.CmdTypeSpecProps
import Strata.DL.Lambda.KnownTypesProps
import Strata.DL.Lambda.LExprTypeEnvProps
import Strata.Util.HMapsProps
import Strata.Util.ListMapProps
import all Strata.Languages.Core.InterpreterEvalSound
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd

/-! # Text checks along runs

The statements still to run along a reference run pass a check of their own text whenever the
statements it starts from do (`Config.AllSubstmts`, kept by every step). What the path
explorer needs of a statement's own text is `stmtTextOK`.

Key results: `Config.AllSubstmts.star`, `stmtTextOK`.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- Every statement the reference configuration `c` still runs, nested ones included, passes
    `f`. -/
@[expose] def Config.AllSubstmts (f : Statement → Bool) : Config Expression Command → Prop
  | .stmt s _ => Stmt.allSubstmts f s = true
  | .stmts ss _ => Block.allSubstmts f ss = true
  | .terminal _ | .exiting _ _ => True
  | .block _ _ inner => Config.AllSubstmts f inner
  | .seq inner ss => Config.AllSubstmts f inner ∧ Block.allSubstmts f ss = true

/-- One reference step keeps `Config.AllSubstmts`: the statements still to run after it are
    among those still to run before it. -/
private theorem Config.AllSubstmts.step {EventT : Type _}
    {EvalCmd : EvalCmdParamE Expression Command EventT}
    {f : Statement → Bool} {c c' : Config Expression Command} {evs : List EventT}
    (h : StepStmtE Expression EvalCmd c evs c') (hc : Config.AllSubstmts f c) :
    Config.AllSubstmts f c' := by
  induction h with
  | step_cmd => trivial
  | step_block =>
    simp only [Config.AllSubstmts, Stmt.allSubstmts_block, Bool.and_eq_true] at hc ⊢
    exact hc.2
  | step_ite_true | step_ite_nondet_true =>
    simp only [Config.AllSubstmts, Stmt.allSubstmts_ite, Bool.and_eq_true] at hc ⊢
    exact hc.2.1
  | step_ite_false | step_ite_nondet_false =>
    simp only [Config.AllSubstmts, Stmt.allSubstmts_ite, Bool.and_eq_true] at hc ⊢
    exact hc.2.2
  | step_loop_enter | step_loop_nondet_enter =>
    have h' := hc
    simp only [Config.AllSubstmts, Stmt.allSubstmts_loop, Bool.and_eq_true] at h' ⊢
    exact ⟨h'.2, by rw [Block.allSubstmts_cons, Block.allSubstmts_nil, Bool.and_true]; exact hc⟩
  | step_loop_exit | step_loop_nondet_exit | step_exit | step_stmts_nil => trivial
  | step_stmts_cons =>
    simp only [Config.AllSubstmts, Block.allSubstmts_cons, Bool.and_eq_true] at hc ⊢
    exact hc
  | step_seq_inner _ ih => exact ⟨ih hc.1, hc.2⟩
  | step_seq_done => exact hc.2
  | step_seq_exit => trivial
  | step_block_body _ ih => exact ih hc
  | step_block_done | step_block_exit_match | step_block_exit_mismatch => trivial

/-- Every statement still to run passes the check `f` (`Config.AllSubstmts`) along every
    reference run from a configuration where it does. -/
theorem Config.AllSubstmts.star {EventT : Type _}
    {EvalCmd : EvalCmdParamE Expression Command EventT}
    {f : Statement → Bool} {c c' : Config Expression Command} {evs : List EventT}
    (h : StepStmtStarE Expression EvalCmd c evs c') (hc : Config.AllSubstmts f c) :
    Config.AllSubstmts f c' := by
  induction h with
  | refl => exact hc
  | step _ _ _ _ _ hs _ ih => exact ih (hc.step hs)

/-! ## The text of a statement -/

/-- What the path explorer needs of a statement's own text (outside the statement lists nested in
    it): no name with the symbol prefix `pre` (`stmtNoSym`), and every expression of it with
    ground annotations (`DefInline.annGround`) and operators annotated at instances of the types
    of `F`'s functions (`opsInstantiated`). -/
@[expose] def stmtTextOK (pre : String) (F : Lambda.Factory CoreLParams) (s : Statement) : Bool :=
  stmtNoSym pre s && (stmtOwnCollect (fun e => [e]) (fun _ => []) s).all
    (fun e => DefInline.annGround e && opsInstantiated F e)

end -- public section

end Core.SymExec
