/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeModel
import all Strata.DL.Imperative.CmdSemantics
import Strata.DL.Imperative.BigStep.SemProps
public import Strata.Transform.CommonSubexprElimProps
import all Strata.Transform.CommonSubexprElimProps
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.InstExprTyping
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import Strata.DL.Imperative.StmtProps
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.AggregateTypesFactory

/-! # A body and its totalization run alike

`CmdTot`, `StmtTot` and `BlockTot` relate a command, statement or list to the same one with each
expression it evaluates or captures replaced by its totalization (`tot`), where the expression
annotates its checked sequence operations; `seqTotalize`'s rewrite of a call-free body whose
expressions annotate them is one such counterpart (`blockTot_mapExprs`). Under a factory that
evaluates each annotated expression as its totalization (`TotAgree`), a run or a reach of a list
has one of its counterpart, ending the same way, with events related by `EvTot`. The counterpart
keeps the free variables, operators, typing and shape of each expression, so the gate of a list,
the condition its entries meet in the per-body result, carries to its counterpart when the total
twins are declared (`gate_tot`).

## Key definitions

`CmdTot`, `StmtTot`, `BlockTot`, `EvTot`, `TotAgree`.

## Key theorems

- `blockTot_mapExprs`: the rewrite of such a body is its counterpart.
- `brun_tot`, `breach_tot`: runs and reaches of a list have runs and reaches of its counterpart.
- `gate_tot`: the gate carries to the counterpart.
-/

public section

namespace Core.SeqTotalize

open Core Imperative Imperative.BigStep Lambda

/-! ## A body and its totalized counterpart -/

/-- **A command and its counterpart**: the same command with each expression `e` it evaluates
    or captures replaced by `tot e`, where `e` annotates its checked sequence operations. -/
inductive CmdTot : Command → Command → Prop where
  | assert {l : String} {e : Expression.Expr} {md : MetaData Expression} :
      CheckedAnn e → CmdTot (.cmd (.assert l e md)) (.cmd (.assert l (tot e) md))
  | check {l : String} {e : Expression.Expr} {md : MetaData Expression} :
      CheckedAnn e → CmdTot (.cmd (.check l e md)) (.cmd (.check l (tot e) md))
  | assume {l : String} {e : Expression.Expr} {md : MetaData Expression} :
      CheckedAnn e → CmdTot (.cmd (.assume l e md)) (.cmd (.assume l (tot e) md))
  | cover {l : String} {e : Expression.Expr} {md : MetaData Expression} :
      CheckedAnn e → CmdTot (.cmd (.cover l e md)) (.cmd (.cover l (tot e) md))
  | initDet {x : Expression.Ident} {ty : Expression.Ty} {e : Expression.Expr}
      {md : MetaData Expression} :
      CheckedAnn e → CmdTot (.cmd (.init x ty (.det e) md)) (.cmd (.init x ty (.det (tot e)) md))
  | initNondet {x : Expression.Ident} {ty : Expression.Ty} {md : MetaData Expression} :
      CmdTot (.cmd (.init x ty .nondet md)) (.cmd (.init x ty .nondet md))
  | setDet {x : Expression.Ident} {e : Expression.Expr} {md : MetaData Expression} :
      CheckedAnn e → CmdTot (.cmd (.set x (.det e) md)) (.cmd (.set x (.det (tot e)) md))
  | setNondet {x : Expression.Ident} {md : MetaData Expression} :
      CmdTot (.cmd (.set x .nondet md)) (.cmd (.set x .nondet md))

mutual
/-- **A statement and its counterpart**: commands related by `CmdTot`, the conditions of
    deterministic `ite`s and loop guards annotated and replaced by `tot`, loop measures and
    invariants replaced by `tot`, nested lists related by `BlockTot`. -/
inductive StmtTot : Statement → Statement → Prop where
  | cmd {c c' : Command} : CmdTot c c' → StmtTot (.cmd c) (.cmd c')
  | block {l : String} {b b' : Statements} {md : MetaData Expression} :
      BlockTot b b' → StmtTot (.block l b md) (.block l b' md)
  | iteDet {c : Expression.Expr} {t t' e e' : Statements} {md : MetaData Expression} :
      CheckedAnn c → BlockTot t t' → BlockTot e e' →
      StmtTot (.ite (.det c) t e md) (.ite (.det (tot c)) t' e' md)
  | iteNondet {t t' e e' : Statements} {md : MetaData Expression} :
      BlockTot t t' → BlockTot e e' → StmtTot (.ite .nondet t e md) (.ite .nondet t' e' md)
  | loopDet {g : Expression.Expr} {m : Option Expression.Expr}
      {inv : List (String × Expression.Expr)} {b b' : Statements} {md : MetaData Expression} :
      CheckedAnn g → BlockTot b b' →
      StmtTot (.loop (.det g) m inv b md)
        (.loop (.det (tot g)) (m.map tot) (inv.map fun (l, e) => (l, tot e)) b' md)
  | loopNondet {m : Option Expression.Expr} {inv : List (String × Expression.Expr)}
      {b b' : Statements} {md : MetaData Expression} :
      BlockTot b b' →
      StmtTot (.loop .nondet m inv b md)
        (.loop .nondet (m.map tot) (inv.map fun (l, e) => (l, tot e)) b' md)
  | exit {l : String} {md : MetaData Expression} : StmtTot (.exit l md) (.exit l md)

/-- `StmtTot` for lists, statement by statement. -/
inductive BlockTot : Statements → Statements → Prop where
  | nil : BlockTot [] []
  | cons {s s' : Statement} {ss ss' : Statements} :
      StmtTot s s' → BlockTot ss ss' → BlockTot (s :: ss) (s' :: ss')
end

/-- `totalize` is `tot`, as functions. -/
theorem totalize_fun : totalize = tot := funext totalize_eq

mutual
/-- **A statement whose expressions annotate the checked sequence operations is related to its
    totalization.** -/
private theorem stmtTot_mapExpr :
    ∀ (s : Statement), (∀ e ∈ Statement.collectExprs s, CheckedAnn e) →
    Stmt.allSubstmts Statement.isNotCall s = Bool.true →
    StmtTot s (Stmt.mapExpr tot (Command.mapExpr tot) s)
  | .cmd (.cmd (.assert _ e _)), h, hn => by
    simp only [Stmt.mapExpr, Command.mapExpr]
    exact .cmd (.assert (h e (by simp)))
  | .cmd (.cmd (.check _ e _)), h, hn => by
    simp only [Stmt.mapExpr, Command.mapExpr]
    exact .cmd (.check (h e (by simp)))
  | .cmd (.cmd (.assume _ e _)), h, hn => by
    simp only [Stmt.mapExpr, Command.mapExpr]
    exact .cmd (.assume (h e (by simp)))
  | .cmd (.cmd (.cover _ e _)), h, hn => by
    simp only [Stmt.mapExpr, Command.mapExpr]
    exact .cmd (.cover (h e (by simp)))
  | .cmd (.cmd (.init _ _ (.det e) _)), h, hn => by
    simp only [Stmt.mapExpr, Command.mapExpr]
    exact .cmd (.initDet (h e (by simp [ExprOrNondet.toList])))
  | .cmd (.cmd (.init _ _ .nondet _)), _, _ => by
    simp only [Stmt.mapExpr, Command.mapExpr]
    exact .cmd .initNondet
  | .cmd (.cmd (.set _ (.det e) _)), h, hn => by
    simp only [Stmt.mapExpr, Command.mapExpr]
    exact .cmd (.setDet (h e (by simp [ExprOrNondet.toList])))
  | .cmd (.cmd (.set _ .nondet _)), _, _ => by
    simp only [Stmt.mapExpr, Command.mapExpr]
    exact .cmd .setNondet
  | .cmd (.call _ _ _ _), _, hn => by
    simp [Stmt.allSubstmts, Statement.isNotCall] at hn
  | .block _ ss _, h, hn => by
    simp only [Stmt.mapExpr]
    simp only [Stmt.allSubstmts, Bool.and_eq_true] at hn
    exact .block (blockTot_mapExpr ss (fun e he => h e (by simpa using he)) hn.2)
  | .ite (.det c) tss ess _, h, hn => by
    simp only [Stmt.mapExpr]
    simp only [Stmt.allSubstmts, Bool.and_eq_true] at hn
    exact .iteDet (h c (by simp [ExprOrNondet.toList]))
      (blockTot_mapExpr tss (fun e he => h e (by simp [he])) hn.2.1)
      (blockTot_mapExpr ess (fun e he => h e (by simp [he])) hn.2.2)
  | .ite .nondet tss ess _, h, hn => by
    simp only [Stmt.mapExpr]
    simp only [Stmt.allSubstmts, Bool.and_eq_true] at hn
    exact .iteNondet (blockTot_mapExpr tss (fun e he => h e (by simp [he])) hn.2.1)
      (blockTot_mapExpr ess (fun e he => h e (by simp [he])) hn.2.2)
  | .loop (.det g) m inv body _, h, hn => by
    simp only [Stmt.mapExpr]
    simp only [Stmt.allSubstmts, Bool.and_eq_true] at hn
    exact .loopDet (h g (by simp [ExprOrNondet.toList]))
      (blockTot_mapExpr body (fun e he => h e (by simp [he])) hn.2)
  | .loop .nondet m inv body _, h, hn => by
    simp only [Stmt.mapExpr]
    simp only [Stmt.allSubstmts, Bool.and_eq_true] at hn
    exact .loopNondet (blockTot_mapExpr body (fun e he => h e (by simp [he])) hn.2)
  | .exit _ _, _, _ => by
    simp only [Stmt.mapExpr]
    exact .exit
  termination_by s => sizeOf s

/-- `stmtTot_mapExpr` for lists. -/
private theorem blockTot_mapExpr :
    ∀ (ss : Statements), (∀ e ∈ Statements.collectExprs ss, CheckedAnn e) →
    Block.allSubstmts Statement.isNotCall ss = Bool.true →
    BlockTot ss (Block.mapExpr tot (Command.mapExpr tot) ss)
  | [], _, _ => by
    simp only [Block.mapExpr]
    exact .nil
  | s :: ss, h, hn => by
    simp only [Block.mapExpr]
    simp only [Block.allSubstmts, Bool.and_eq_true] at hn
    exact .cons (stmtTot_mapExpr s (fun e he => h e (by simp [he])) hn.1)
      (blockTot_mapExpr ss (fun e he => h e (by simp [he])) hn.2)
  termination_by ss => sizeOf ss
end

/-- `Statements.mapExprs` is `Block.mapExpr` with `Command.mapExpr`. -/
theorem mapExprs_eq_mapExpr (f : Expression.Expr → Expression.Expr) :
    ∀ ss : Statements, Statements.mapExprs f ss = Block.mapExpr f (Command.mapExpr f) ss
  | [] => by simp [Statements.mapExprs, Block.mapExpr]
  | s :: ss => by
    simp only [Statements.mapExprs, List.map_cons, Block.mapExpr]
    exact congrArg _ (mapExprs_eq_mapExpr f ss)

/-- Mapping the expressions of a command keeps its declared type and its call's type
    arguments. -/
private theorem allDeclTys_cmdMapExpr {P : LTy → Prop} (f : Expression.Expr → Expression.Expr)
    (c : Command) (h : Statement.AllDeclTys P (.cmd c)) :
    Statement.AllDeclTys P (.cmd (Command.mapExpr f c)) := by
  rcases c with c | ⟨n, tys, args, md⟩
  · cases c with
    | init n ty e md => cases e <;> exact h
    | set n e md => cases e <;> exact True.intro
    | _ => exact True.intro
  · exact h

mutual
/-- **Mapping the expressions of a statement keeps every type it declares at**
    (`Statement.AllDeclTys`). -/
private theorem allDeclTys_stmtMapExpr {P : LTy → Prop} (f : Expression.Expr → Expression.Expr) :
    ∀ s : Statement, Statement.AllDeclTys P s →
      Statement.AllDeclTys P (Stmt.mapExpr f (Command.mapExpr f) s)
  | .cmd c, h => by rw [Stmt.mapExpr]; exact allDeclTys_cmdMapExpr f c h
  | .block _ ss _, h => by rw [Stmt.mapExpr]; exact allDeclTys_blockMapExpr f ss h
  | .ite c t e _, h => by
    cases c <;> rw [Stmt.mapExpr] <;>
      exact ⟨allDeclTys_blockMapExpr f t h.1, allDeclTys_blockMapExpr f e h.2⟩
  | .loop g _ _ b _, h => by
    cases g <;> rw [Stmt.mapExpr] <;> exact allDeclTys_blockMapExpr f b h
  | .exit _ _, _ => by rw [Stmt.mapExpr]; trivial

/-- `allDeclTys_stmtMapExpr` for lists. -/
private theorem allDeclTys_blockMapExpr {P : LTy → Prop} (f : Expression.Expr → Expression.Expr) :
    ∀ ss : Statements, Statements.AllDeclTys P ss →
      Statements.AllDeclTys P (Block.mapExpr f (Command.mapExpr f) ss)
  | [], _ => by rw [Block.mapExpr]; trivial
  | s :: ss, h => by
    rw [Block.mapExpr]
    exact ⟨allDeclTys_stmtMapExpr f s h.1, allDeclTys_blockMapExpr f ss h.2⟩
end

/-- **Mapping the expressions of a statement list keeps every type it declares at.** -/
theorem allDeclTys_mapExprs {P : LTy → Prop} (f : Expression.Expr → Expression.Expr)
    {ss : Statements} (h : Statements.AllDeclTys P ss) :
    Statements.AllDeclTys P (Statements.mapExprs f ss) :=
  mapExprs_eq_mapExpr f ss ▸ allDeclTys_blockMapExpr f ss h

/-- **A call-free list whose expressions annotate the checked sequence operations is related
    to its totalization by `totalize`.** -/
theorem blockTot_mapExprs (ss : Statements)
    (h : ∀ e ∈ Statements.allExprs ss, CheckedAnn e) (hn : Statements.noCalls ss = Bool.true) :
    BlockTot ss (Statements.mapExprs totalize ss) := by
  rw [mapExprs_eq_mapExpr, totalize_fun]
  exact blockTot_mapExpr ss (fun e he =>
    h e (by rw [Statements.allExprs]; exact he)) hn

/-! ## Runs -/

/-- **An event and its counterpart**: the same kind, with its condition, which annotates its
    checked sequence operations, replaced by `tot`. -/
@[expose] def EvTot : Event Expression → Event Expression → Prop
  | .assert a, .assert b | .check a, .check b | .assume a, .assume b | .cover a, .cover b =>
    b = { a with expr := tot a.expr } ∧ CheckedAnn a.expr
  | _, _ => False

section Runs

variable {F : Expression.Factory}

/-- `F` evaluates each annotated expression as its totalization. -/
abbrev TotAgree (F : Expression.Factory) : Prop :=
  ∀ σ e, CheckedAnn e → Expression.eval F σ (tot e) = Expression.eval F σ e

/-- **A command and its counterpart run alike**, with related events. -/
private theorem evalE_cmdTot (hagr : TotAgree F) {σ σ' : SemanticStore Expression} {c c' : Command}
    {evs : List (Event Expression)} (hr : CmdTot c c') (hc : EvalE F σ c σ' evs) :
    ∃ evs', EvalE F σ c' σ' evs' ∧ List.Rel₂ EvTot evs evs' := by
  cases hr with
  | assert ha =>
    cases hc
    exact ⟨_, .eval_assert, .cons ⟨rfl, ha⟩ (.cons ⟨rfl, ha⟩ .nil)⟩
  | check ha =>
    cases hc
    exact ⟨_, .eval_check, .cons ⟨rfl, ha⟩ .nil⟩
  | assume ha =>
    cases hc
    exact ⟨_, .eval_assume, .cons ⟨rfl, ha⟩ .nil⟩
  | cover ha =>
    cases hc
    exact ⟨_, .eval_cover, .cons ⟨rfl, ha⟩ .nil⟩
  | initDet ha =>
    cases hc with
    | eval_init he hi ht hv => exact ⟨[], .eval_init ((hagr _ _ ha).trans he) hi ht hv, .nil⟩
  | initNondet =>
    cases hc with
    | eval_init_unconstrained hi ht hv => exact ⟨[], .eval_init_unconstrained hi ht hv, .nil⟩
  | setDet ha =>
    cases hc with
    | eval_set he hu hs hv => exact ⟨[], .eval_set ((hagr _ _ ha).trans he) hu hs hv, .nil⟩
  | setNondet =>
    cases hc with
    | eval_set_nondet hu hs hv => exact ⟨[], .eval_set_nondet hu hs hv, .nil⟩

mutual
/-- **A run of a list has a run of its counterpart**, ending the same way, with related
    events. -/
theorem brun_tot (hagr : TotAgree F) :
    ∀ {ss ss' : Statements} {σ : SemanticStore Expression} {evs : List (Event Expression)}
      {o : Outcome Expression}, BRun F ss σ evs o → BlockTot ss ss' →
      ∃ evs', BRun F ss' σ evs' o ∧ List.Rel₂ EvTot evs evs'
  | _, _, _, _, _, .nil, .nil => ⟨[], .nil, .nil⟩
  | _, _, _, _, _, .cons_normal h1 h2, .cons hs hr => by
    obtain ⟨e1, hr1, hi1⟩ := brunS_tot hagr h1 hs
    obtain ⟨e2, hr2, hi2⟩ := brun_tot hagr h2 hr
    exact ⟨e1 ++ e2, .cons_normal hr1 hr2, hi1.append hi2⟩
  | _, _, _, _, _, .cons_exit h1, .cons hs _ => by
    obtain ⟨e1, hr1, hi1⟩ := brunS_tot hagr h1 hs
    exact ⟨e1, .cons_exit hr1, hi1⟩

/-- `brun_tot` for one statement. -/
private theorem brunS_tot (hagr : TotAgree F) :
    ∀ {s s' : Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)}
      {o : Outcome Expression}, BRunS F s σ evs o → StmtTot s s' →
      ∃ evs', BRunS F s' σ evs' o ∧ List.Rel₂ EvTot evs evs'
  | _, _, _, _, _, .cmd hc, .cmd hr => by
    obtain ⟨evs', hc', hi⟩ := evalE_cmdTot hagr hr hc
    exact ⟨evs', .cmd hc', hi⟩
  | _, _, σ, _, _, .ite_true hc hr, .iteDet ha ht _ => by
    obtain ⟨e1, hr1, hi⟩ := brun_tot hagr hr ht
    exact ⟨e1, .ite_true ((hagr σ _ ha).trans hc) hr1, hi⟩
  | _, _, σ, _, _, .ite_false hc hr, .iteDet ha _ he => by
    obtain ⟨e1, hr1, hi⟩ := brun_tot hagr hr he
    exact ⟨e1, .ite_false ((hagr σ _ ha).trans hc) hr1, hi⟩
  | _, _, _, _, _, .ite_nondet_true hr, .iteNondet ht _ => by
    obtain ⟨e1, hr1, hi⟩ := brun_tot hagr hr ht
    exact ⟨e1, .ite_nondet_true hr1, hi⟩
  | _, _, _, _, _, .ite_nondet_false hr, .iteNondet _ he => by
    obtain ⟨e1, hr1, hi⟩ := brun_tot hagr hr he
    exact ⟨e1, .ite_nondet_false hr1, hi⟩
  | _, _, _, _, _, .block hr, .block hb => by
    obtain ⟨e1, hr1, hi⟩ := brun_tot hagr hr hb
    exact ⟨e1, .block hr1, hi⟩
  | _, _, _, _, _, .exit, .exit => ⟨[], .exit, .nil⟩
  | _, _, σ, _, _, .loop_exit hg, .loopDet ha _ =>
    ⟨[], .loop_exit ((hagr σ _ ha).trans hg), .nil⟩
  | _, _, _, _, _, .loop_exit _, .loopNondet _ => ⟨[], .loop_exit trivial, .nil⟩
  | _, _, σ, _, _, .loop_iter hg hb hr, .loopDet ha hbr => by
    obtain ⟨e1, hr1, hi1⟩ := brun_tot hagr hb hbr
    obtain ⟨e2, hr2, hi2⟩ := brunS_tot hagr hr (.loopDet ha hbr)
    exact ⟨e1 ++ e2, .loop_iter ((hagr σ _ ha).trans hg) hr1 hr2, hi1.append hi2⟩
  | _, _, _, _, _, .loop_iter _ hb hr, .loopNondet hbr => by
    obtain ⟨e1, hr1, hi1⟩ := brun_tot hagr hb hbr
    obtain ⟨e2, hr2, hi2⟩ := brunS_tot hagr hr (.loopNondet hbr)
    exact ⟨e1 ++ e2, .loop_iter trivial hr1 hr2, hi1.append hi2⟩
  | _, _, σ, _, _, .loop_break hg hb, .loopDet ha hbr => by
    obtain ⟨e1, hr1, hi1⟩ := brun_tot hagr hb hbr
    exact ⟨e1, .loop_break ((hagr σ _ ha).trans hg) hr1, hi1⟩
  | _, _, _, _, _, .loop_break _ hb, .loopNondet hbr => by
    obtain ⟨e1, hr1, hi1⟩ := brun_tot hagr hb hbr
    exact ⟨e1, .loop_break trivial hr1, hi1⟩
end

mutual
/-- **A reach of a list has a reach of its counterpart**, with related events. -/
theorem breach_tot (hagr : TotAgree F) :
    ∀ {ss ss' : Statements} {σ : SemanticStore Expression} {evs : List (Event Expression)},
      BReach F ss σ evs → BlockTot ss ss' →
      ∃ evs', BReach F ss' σ evs' ∧ List.Rel₂ EvTot evs evs'
  | _, _, _, _, .here h1, .cons hs _ => by
    obtain ⟨e1, hr1, hi1⟩ := breachS_tot hagr h1 hs
    exact ⟨e1, .here hr1, hi1⟩
  | _, _, _, _, .later h1 h2, .cons hs hr => by
    obtain ⟨e1, hr1, hi1⟩ := brunS_tot hagr h1 hs
    obtain ⟨e2, hr2, hi2⟩ := breach_tot hagr h2 hr
    exact ⟨e1 ++ e2, .later hr1 hr2, hi1.append hi2⟩

/-- `breach_tot` for one statement. -/
private theorem breachS_tot (hagr : TotAgree F) :
    ∀ {s s' : Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)},
      BReachS F s σ evs → StmtTot s s' →
      ∃ evs', BReachS F s' σ evs' ∧ List.Rel₂ EvTot evs evs'
  | _, _, _, _, .cmd hc hne, .cmd hr => by
    obtain ⟨evs', hc', hi⟩ := evalE_cmdTot hagr hr hc
    refine ⟨evs', .cmd hc' ?_, hi⟩
    rintro rfl
    cases hi with
    | nil => exact hne rfl
  | _, _, σ, _, .ite_true hc hr, .iteDet ha ht _ => by
    obtain ⟨e1, hr1, hi⟩ := breach_tot hagr hr ht
    exact ⟨e1, .ite_true ((hagr σ _ ha).trans hc) hr1, hi⟩
  | _, _, σ, _, .ite_false hc hr, .iteDet ha _ he => by
    obtain ⟨e1, hr1, hi⟩ := breach_tot hagr hr he
    exact ⟨e1, .ite_false ((hagr σ _ ha).trans hc) hr1, hi⟩
  | _, _, _, _, .ite_nondet_true hr, .iteNondet ht _ => by
    obtain ⟨e1, hr1, hi⟩ := breach_tot hagr hr ht
    exact ⟨e1, .ite_nondet_true hr1, hi⟩
  | _, _, _, _, .ite_nondet_false hr, .iteNondet _ he => by
    obtain ⟨e1, hr1, hi⟩ := breach_tot hagr hr he
    exact ⟨e1, .ite_nondet_false hr1, hi⟩
  | _, _, _, _, .block hr, .block hb => by
    obtain ⟨e1, hr1, hi⟩ := breach_tot hagr hr hb
    exact ⟨e1, .block hr1, hi⟩
  | _, _, σ, _, .loop_here hg hr, .loopDet ha hbr => by
    obtain ⟨e1, hr1, hi⟩ := breach_tot hagr hr hbr
    exact ⟨e1, .loop_here ((hagr σ _ ha).trans hg) hr1, hi⟩
  | _, _, _, _, .loop_here _ hr, .loopNondet hbr => by
    obtain ⟨e1, hr1, hi⟩ := breach_tot hagr hr hbr
    exact ⟨e1, .loop_here trivial hr1, hi⟩
  | _, _, σ, _, .loop_later hg hb hr, .loopDet ha hbr => by
    obtain ⟨e1, hr1, hi1⟩ := brun_tot hagr hb hbr
    obtain ⟨e2, hr2, hi2⟩ := breachS_tot hagr hr (.loopDet ha hbr)
    exact ⟨e1 ++ e2, .loop_later ((hagr σ _ ha).trans hg) hr1 hr2, hi1.append hi2⟩
  | _, _, _, _, .loop_later _ hb hr, .loopNondet hbr => by
    obtain ⟨e1, hr1, hi1⟩ := brun_tot hagr hb hbr
    obtain ⟨e2, hr2, hi2⟩ := breachS_tot hagr hr (.loopNondet hbr)
    exact ⟨e1 ++ e2, .loop_later trivial hr1 hr2, hi1.append hi2⟩
end

end Runs

/-! ## The gate -/

/-- `tot` keeps the free-variable occurrences and their annotations. -/
theorem freeVars_tot (e : Expression.Expr) : LExpr.freeVars (tot e) = LExpr.freeVars e := by
  induction e with
  | op m o ty =>
    simp only [tot]
    split <;> simp
  | _ => simp_all [tot]

/-- `tot` keeps the annotated free-variable occurrences. -/
theorem typedFvars_tot (e : Expression.Expr) :
    Expression.typedFvars (tot e) = Expression.typedFvars e := by
  simp only [Expression.typedFvars, freeVars_tot]

/-- Every operator of `tot e` is one of `e`, or a total twin. -/
theorem getOps_tot (e : Expression.Expr) :
    ∀ o ∈ LExpr.getOps (tot e), o ∈ LExpr.getOps e ∨ ∃ n, twin? n = some o.name := by
  induction e with
  | op m o ty =>
    intro x hx
    simp only [tot] at hx
    split at hx
    · rename_i t ht
      simp only [LExpr.getOps, List.mem_singleton] at hx
      subst hx
      exact .inr ⟨_, ht⟩
    · exact .inl hx
  | abs _ _ _ e ih => simpa [tot] using ih
  | quant _ _ _ _ tr e ih1 ih2 =>
    intro x hx
    simp only [tot, LExpr.getOps, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (ih1 x hx).imp_left .inl
    · exact (ih2 x hx).imp_left .inr
  | app _ f a ih1 ih2 =>
    intro x hx
    simp only [tot, LExpr.getOps, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (ih1 x hx).imp_left .inl
    · exact (ih2 x hx).imp_left .inr
  | ite _ c t e ih1 ih2 ih3 =>
    intro x hx
    simp only [tot, LExpr.getOps, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact (ih1 x hx).imp_left (.inl ∘ .inl)
    · exact (ih2 x hx).imp_left (.inl ∘ .inr)
    · exact (ih3 x hx).imp_left .inr
  | eq _ a b ih1 ih2 =>
    intro x hx
    simp only [tot, LExpr.getOps, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (ih1 x hx).imp_left .inl
    · exact (ih2 x hx).imp_left .inr
  | _ => exact fun _ h => .inl h

/-- The operators of `tot e` are declared when those of `e` and the total twins are. -/
theorem getOps_tot_all {decl : Expression.Ident → Bool}
    (hd : ∀ n t, twin? n = some t → decl ⟨t, ()⟩ = Bool.true) {e : Expression.Expr}
    (h : (LExpr.getOps e).all decl = Bool.true) : (LExpr.getOps (tot e)).all decl = Bool.true := by
  simp only [List.all_eq_true] at h ⊢
  intro o ho
  rcases getOps_tot e o ho with ho | ⟨n, hn⟩
  · exact h o ho
  · exact hd n _ hn

/-- **`tot` keeps the Core typing judgment.** -/
theorem hasType_tot {Γ : VarTyping Expression} {e : Expression.Expr} {ty : Expression.Ty}
    (h : Expression.HasType Γ e ty) : Expression.HasType Γ (tot e) ty := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := h
  exact ⟨τ, h1, h2, by rwa [getVars_tot], by rw [annotateFvars_tot]; exact HasTypeA_tot h4⟩

/-- A command and its counterpart read, write, define and declare alike. -/
private theorem CmdTot.vars {c c' : Command} (h : CmdTot c c') :
    CmdExt.readVars c' = CmdExt.readVars c ∧ CmdExt.definedVars c' = CmdExt.definedVars c ∧
      CmdExt.modifiedVars c' = CmdExt.modifiedVars c ∧
      CmdExt.typedReadVars c' = CmdExt.typedReadVars c ∧
      CmdExt.typedDefinedVars c' = CmdExt.typedDefinedVars c ∧
      CmdExt.initTypes c' = CmdExt.initTypes c := by
  cases h <;> simp [CmdExt.readVars, CmdExt.definedVars, CmdExt.modifiedVars,
    CmdExt.typedReadVars, CmdExt.typedDefinedVars, CmdExt.initTypes, Cmd.getVars,
    Cmd.definedVars, Cmd.modifiedVars, Cmd.getTypedVars, Cmd.typedDefinedVars, Cmd.initTypes,
    ExprOrNondet.getVars, ExprOrNondet.getTypedVars, HasFvars.getFvars, HasFvars.getTypedFvars,
    getVars_tot, typedFvars_tot]

/-- The operators of a command's counterpart are declared when those of the command and the
    total twins are. -/
private theorem CmdTot.ops {c c' : Command} (h : CmdTot c c') {decl : Expression.Ident → Bool}
    (hd : ∀ n t, twin? n = some t → decl ⟨t, ()⟩ = Bool.true)
    (hc : (CmdExt.getOps (P := Expression) c).all decl = Bool.true) :
    (CmdExt.getOps (P := Expression) c').all decl = Bool.true := by
  cases h <;> simp only [CmdExt.getOps, Cmd.getOps, HasOps.getOps] at hc ⊢
  all_goals first | exact getOps_tot_all hd hc | exact hc

/-- `tot` over the measure of a loop keeps its free variables. -/
private theorem measureVars_tot (m : Option Expression.Expr) :
    ((m.map tot).map HasFvars.getFvars).getD [] = (m.map (HasFvars.getFvars (P := Expression))).getD [] ∧
      ((m.map tot).map HasFvars.getTypedFvars).getD [] =
        (m.map (HasFvars.getTypedFvars (P := Expression))).getD [] := by
  cases m <;> simp [HasFvars.getFvars, HasFvars.getTypedFvars, getVars_tot, typedFvars_tot]

/-- `tot` over the invariants of a loop keeps their free variables. -/
private theorem invVars_tot (inv : List (String × Expression.Expr)) :
    ((inv.map fun (l, e) => (l, tot e)).flatMap fun lp => HasFvars.getFvars (P := Expression) lp.2) =
        inv.flatMap (fun lp => HasFvars.getFvars (P := Expression) lp.2) ∧
      ((inv.map fun (l, e) => (l, tot e)).flatMap
          fun lp => HasFvars.getTypedFvars (P := Expression) lp.2) =
        inv.flatMap (fun lp => HasFvars.getTypedFvars (P := Expression) lp.2) := by
  simp [List.flatMap_map, HasFvars.getFvars, HasFvars.getTypedFvars, getVars_tot, typedFvars_tot]

/-- `tot` keeps the free variables, as `HasFvars.getFvars` reads them. -/
private theorem hgv (e : Expression.Expr) :
    HasFvars.getFvars (P := Expression) (tot e) = HasFvars.getFvars e := getVars_tot e

mutual
/-- **A counterpart has the structure of its statement**: the same defined, modified and read
    variables, labels, declared types and annotation checks, and the measures replaced by
    `tot`. -/
theorem StmtTot.struct : ∀ {s s' : Statement}, StmtTot s s' →
    (∀ b, Stmt.definedVars s' b = Stmt.definedVars s b) ∧
      Stmt.modifiedVars s' = Stmt.modifiedVars s ∧ Stmt.labels s' = Stmt.labels s ∧
      Stmt.measures s' = (Stmt.measures s).map tot ∧ Stmt.getVars s' = Stmt.getVars s ∧
      Stmt.initTypes s' = Stmt.initTypes s ∧
      Stmt.typedDefinedVars s' = Stmt.typedDefinedVars s ∧
      ∀ Γ, Stmt.fvarTypesWellAnnotated Γ s → Stmt.fvarTypesWellAnnotated Γ s'
  | _, _, .cmd h => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.vars
    refine ⟨fun _ => h₂, h₃, rfl, rfl, h₁, h₆, h₅, fun Γ hΓ => ?_⟩
    simp only [Stmt.fvarTypesWellAnnotated, HasTypedVarsImp.typedReadVars] at hΓ ⊢
    rw [show CmdExt.typedReadVars _ = _ from h₄]
    exact hΓ
  | _, _, .block h => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -, h₈⟩ := BlockTot.struct h
    exact ⟨fun b => by simp only [Stmt.definedVars, h₁], by simp only [Stmt.modifiedVars, h₂],
      by simp only [Stmt.labels, h₃], by simp only [Stmt.measures, h₄],
      by simp only [Stmt.getVars, h₅], by simp only [Stmt.initTypes, h₆], rfl,
      fun Γ hΓ => h₈ Γ hΓ⟩
  | _, _, .iteDet _ ht he => by
    obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, -, t₈⟩ := BlockTot.struct ht
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, -, e₈⟩ := BlockTot.struct he
    refine ⟨fun b => by simp only [Stmt.definedVars, t₁, e₁],
      by simp only [Stmt.modifiedVars, t₂, e₂], by simp only [Stmt.labels, t₃, e₃],
      by simp only [Stmt.measures, t₄, e₄, List.map_append],
      by simp only [Stmt.getVars, t₅, e₅, ExprOrNondet.getVars, hgv],
      by simp only [Stmt.initTypes, t₆, e₆], rfl, fun Γ hΓ => ?_⟩
    obtain ⟨hc, hT, hE⟩ := hΓ
    refine ⟨?_, t₈ Γ hT, e₈ Γ hE⟩
    simpa [ExprOrNondet.getTypedVars, HasFvars.getTypedFvars, typedFvars_tot] using hc
  | _, _, .iteNondet ht he => by
    obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, -, t₈⟩ := BlockTot.struct ht
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, -, e₈⟩ := BlockTot.struct he
    exact ⟨fun b => by simp only [Stmt.definedVars, t₁, e₁],
      by simp only [Stmt.modifiedVars, t₂, e₂], by simp only [Stmt.labels, t₃, e₃],
      by simp only [Stmt.measures, t₄, e₄, List.map_append],
      by simp only [Stmt.getVars, t₅, e₅], by simp only [Stmt.initTypes, t₆, e₆], rfl,
      fun Γ ⟨hc, hT, hE⟩ => ⟨hc, t₈ Γ hT, e₈ Γ hE⟩⟩
  | _, _, .loopDet (m := m) (inv := inv) _ hb => by
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, -, b₈⟩ := BlockTot.struct hb
    obtain ⟨m₁, m₂⟩ := measureVars_tot m
    obtain ⟨i₁, i₂⟩ := invVars_tot inv
    refine ⟨fun b => by simp only [Stmt.definedVars, b₁], by simp only [Stmt.modifiedVars, b₂],
      by simp only [Stmt.labels, b₃],
      by cases m <;> simp [Stmt.measures, b₄],
      by simp only [Stmt.getVars, ExprOrNondet.getVars, b₅, m₁, i₁, hgv],
      by simp only [Stmt.initTypes, b₆], rfl, fun Γ hΓ => ?_⟩
    obtain ⟨hg, hm, hi, hB⟩ := hΓ
    refine ⟨?_, by rwa [m₂], by rwa [i₂], b₈ Γ hB⟩
    simpa [ExprOrNondet.getTypedVars, HasFvars.getTypedFvars, typedFvars_tot] using hg
  | _, _, .loopNondet (m := m) (inv := inv) hb => by
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, -, b₈⟩ := BlockTot.struct hb
    obtain ⟨m₁, m₂⟩ := measureVars_tot m
    obtain ⟨i₁, i₂⟩ := invVars_tot inv
    refine ⟨fun b => by simp only [Stmt.definedVars, b₁], by simp only [Stmt.modifiedVars, b₂],
      by simp only [Stmt.labels, b₃],
      by cases m <;> simp [Stmt.measures, b₄],
      by simp only [Stmt.getVars, b₅, m₁, i₁],
      by simp only [Stmt.initTypes, b₆], rfl, fun Γ hΓ => ?_⟩
    obtain ⟨hg, hm, hi, hB⟩ := hΓ
    exact ⟨hg, by rwa [m₂], by rwa [i₂], b₈ Γ hB⟩
  | _, _, .exit => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

/-- `StmtTot.struct` for lists. -/
theorem BlockTot.struct : ∀ {ss ss' : Statements}, BlockTot ss ss' →
    (∀ b, Block.definedVars ss' b = Block.definedVars ss b) ∧
      Block.modifiedVars ss' = Block.modifiedVars ss ∧ Block.labels ss' = Block.labels ss ∧
      Block.measures ss' = (Block.measures ss).map tot ∧ Block.getVars ss' = Block.getVars ss ∧
      Block.initTypes ss' = Block.initTypes ss ∧ True ∧
      ∀ Γ, Block.fvarTypesWellAnnotated Γ ss → Block.fvarTypesWellAnnotated Γ ss'
  | _, _, .nil => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, trivial, fun _ h => h⟩
  | _, _, .cons hs hr => by
    obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ := StmtTot.struct hs
    obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, -, r₈⟩ := BlockTot.struct hr
    exact ⟨fun b => by simp only [Block.definedVars, s₁, r₁],
      by simp only [Block.modifiedVars, s₂, r₂], by simp only [Block.labels, s₃, r₃],
      by simp only [Block.measures, s₄, r₄, List.map_append],
      by simp only [Block.getVars, s₅, r₅], by simp only [Block.initTypes, s₆, r₆], trivial,
      fun Γ ⟨hs', hr'⟩ => ⟨s₈ Γ hs', s₇ ▸ r₈ _ hr'⟩⟩
end

section DefUse

variable {decl : Expression.Ident → Bool}

/-- The total twins are declared. -/
abbrev TwinsDeclared (decl : Expression.Ident → Bool) : Prop :=
  ∀ n t, twin? n = some t → decl ⟨t, ()⟩ = Bool.true

/-- The operators of a totalized measure are declared when those of the measure are. -/
private theorem measureOps_tot (hd : TwinsDeclared decl) (m : Option Expression.Expr)
    (h : ((m.map (HasOps.getOps (P := Expression))).getD []).all decl = Bool.true) :
    (((m.map tot).map (HasOps.getOps (P := Expression))).getD []).all decl = Bool.true := by
  cases m with
  | none => rfl
  | some e => exact getOps_tot_all hd h

/-- The operators of totalized invariants are declared when those of the invariants are. -/
private theorem invOps_tot (hd : TwinsDeclared decl) (inv : List (String × Expression.Expr))
    (h : (inv.flatMap fun lp => HasOps.getOps (P := Expression) lp.2).all decl = Bool.true) :
    ((inv.map fun (l, e) => (l, tot e)).flatMap
      fun lp => HasOps.getOps (P := Expression) lp.2).all decl = Bool.true := by
  simp only [List.all_flatMap, List.all_map, List.all_eq_true] at h ⊢
  exact fun x hx => getOps_tot_all hd (List.all_eq_true.2 (h x hx))

mutual
/-- **A counterpart passes the def-use check its statement passes**, when the total twins are
    declared. -/
theorem StmtTot.defUse (hd : TwinsDeclared decl) : ∀ {s s' : Statement}, StmtTot s s' → ∀ {D : Expression.Ident → Bool},
    Stmt.defUseWellFormed D decl s = Bool.true → Stmt.defUseWellFormed D decl s' = Bool.true
  | _, _, .cmd h, D, hs => by
    obtain ⟨h₁, h₂, h₃, -, -, -⟩ := h.vars
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, HasVarsImp.readVars,
      HasVarsImp.modifiedVars, HasVarsImp.definedVars, HasOpsImp.getOps] at hs ⊢
    rw [h₁, h₂, h₃]
    exact ⟨hs.1, h.ops hd hs.2⟩
  | _, _, .block h, D, hs => BlockTot.defUse hd h hs
  | _, _, .iteDet _ ht he, D, hs => by
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, ExprOrNondet.getVars,
      ExprOrNondet.getOps, hgv] at hs ⊢
    exact ⟨⟨⟨hs.1.1.1, getOps_tot_all hd hs.1.1.2⟩, BlockTot.defUse hd ht hs.1.2⟩,
      BlockTot.defUse hd he hs.2⟩
  | _, _, .iteNondet ht he, D, hs => by
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨hs.1.1, BlockTot.defUse hd ht hs.1.2⟩, BlockTot.defUse hd he hs.2⟩
  | _, _, .loopDet (m := m) (inv := inv) _ hb, D, hs => by
    obtain ⟨m₁, -⟩ := measureVars_tot m
    obtain ⟨i₁, -⟩ := invVars_tot inv
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, ExprOrNondet.getVars,
      ExprOrNondet.getOps, hgv, m₁, i₁] at hs ⊢
    obtain ⟨⟨⟨⟨⟨⟨hg, hgo⟩, hm⟩, hmo⟩, hi⟩, hio⟩, hB⟩ := hs
    exact ⟨⟨⟨⟨⟨⟨hg, getOps_tot_all hd hgo⟩, hm⟩, measureOps_tot hd m hmo⟩, hi⟩,
      invOps_tot hd inv hio⟩, BlockTot.defUse hd hb hB⟩
  | _, _, .loopNondet (m := m) (inv := inv) hb, D, hs => by
    obtain ⟨m₁, -⟩ := measureVars_tot m
    obtain ⟨i₁, -⟩ := invVars_tot inv
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, m₁, i₁] at hs ⊢
    obtain ⟨⟨⟨⟨⟨⟨hg, hgo⟩, hm⟩, hmo⟩, hi⟩, hio⟩, hB⟩ := hs
    exact ⟨⟨⟨⟨⟨⟨hg, hgo⟩, hm⟩, measureOps_tot hd m hmo⟩, hi⟩, invOps_tot hd inv hio⟩,
      BlockTot.defUse hd hb hB⟩
  | _, _, .exit, _, hs => hs

/-- `StmtTot.defUse` for lists. -/
theorem BlockTot.defUse (hd : TwinsDeclared decl) : ∀ {ss ss' : Statements}, BlockTot ss ss' →
    ∀ {D : Expression.Ident → Bool},
    Block.defUseWellFormed D decl ss = Bool.true → Block.defUseWellFormed D decl ss' = Bool.true
  | _, _, .nil, _, hs => hs
  | _, _, .cons hs' hr, D, hs => by
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hs ⊢
    rw [(StmtTot.struct hs').1 true]
    exact ⟨StmtTot.defUse hd hs' hs.1, BlockTot.defUse hd hr hs.2⟩
end

end DefUse

/-- **Every total twin is a built-in.** -/
private theorem twin_isNameInFactory {n t : String} (h : twin? n = some t) :
    Core.isNameInFactory t = Bool.true := by
  have hm : ∀ f ∈ [seqSelectUnsafeFunc, seqUpdateUnsafeFunc, seqTakeUnsafeFunc,
      seqDropUnsafeFunc], Core.isNameInFactory f.func.name.name = Bool.true := by
    intro f hf
    refine isNameInFactory_of_mem f ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    rcases hf with rfl | rfl | rfl | rfl <;>
      repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
  unfold twin? at h
  split at h <;> cases h
  · exact hm seqSelectUnsafeFunc (by simp)
  · exact hm seqUpdateUnsafeFunc (by simp)
  · exact hm seqTakeUnsafeFunc (by simp)
  · exact hm seqDropUnsafeFunc (by simp)

/-- **The gate of a list carries to its counterpart**, from the same entry, when the total
    twins are declared. -/
theorem gate_tot {params : Logic.InitEnvWFParams} {ss ss' : Statements}
    (hrel : BlockTot ss ss') {ρ : Imperative.Env Expression}
    (hwf : Logic.BlockInitEnvWF params ss ρ) : Logic.BlockInitEnvWF params ss' ρ := by
  have hd : TwinsDeclared params.declaredFuncs := fun n t h =>
    hwf.factoryDeclared t (twin_isNameInFactory h)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -, h₈⟩ := BlockTot.struct hrel
  exact {
    toWellFormedSemanticEval := hwf.toWellFormedSemanticEval
    storeWellDefined := hwf.storeWellDefined
    readWritesDefined := fun x hx hnd => by
      refine hwf.readWritesDefined x ?_ (h₁ false ▸ hnd)
      simpa only [Block.touchedVars, Block.modifiedOrDefinedVars, h₁, h₂, h₅] using hx
    defsUndefined := fun x hx => hwf.defsUndefined x (h₁ false ▸ hx)
    definedVarsNotReserved := fun x hx => hwf.definedVarsNotReserved x (h₁ false ▸ hx)
    reservedFresh := hwf.reservedFresh
    exitsNotReserved := fun l hl => hwf.exitsNotReserved l (h₃ ▸ hl)
    defUseOk := BlockTot.defUse hd hrel hwf.defUseOk
    initTypesInhabited := fun ty hty => hwf.initTypesInhabited ty (h₆ ▸ hty)
    fvarTypesOk := ⟨hwf.fvarTypesOk.choose, hwf.fvarTypesOk.choose_spec.1,
      h₈ _ hwf.fvarTypesOk.choose_spec.2⟩
    factoryDeclared := hwf.factoryDeclared
    runtimeFactoryDeclared := hwf.runtimeFactoryDeclared
    measuresTyped := fun m hm => by
      rw [h₄] at hm
      obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm
      have ht : Expression.annotationTyping (tot m₀) = Expression.annotationTyping m₀ := by
        unfold Expression.annotationTyping
        rw [freeVars_tot]
      rw [ht]
      exact hasType_tot (hwf.measuresTyped m₀ hm₀) }

end Core.SeqTotalize
