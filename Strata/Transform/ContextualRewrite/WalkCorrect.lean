/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite
public import Strata.Transform.ContextualRewrite.EngineCorrect
public import Strata.DL.Imperative.BigStep.GoalRewrite
public import Strata.Languages.Core.StatementSemantics
import Strata.DL.Imperative.BigStep.Adequacy
import Strata.DL.Imperative.BigStep.PairedProps
import Strata.Languages.Core.Logic.LangDefProps
import Strata.DL.Imperative.BigStep.GoalRewriteProps
import all Strata.Transform.ContextualRewrite
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.Transform.ContextualRewrite.Rules
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LTy
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Languages.Core.StatementSemanticsProps
import Strata.DL.Imperative.CmdSemanticsProps
public import Strata.Languages.Core.InstExprTyping
import Strata.Util.ListUtilsProps
import Strata.Transform.ContextualRewrite.RulesCorrect.Connectives

/-! # The statement walk of contextual rewriting keeps traces

The walk (`stepStmts`) rewrites the goal of each `assert` and `check` of a statement list under
the facts it carries, and replaces the goal by `true` when it closes. Nothing else changes
(`stepStmts_goalsReplaced`), so the rewritten list runs exactly as the original does, and the
two traces differ only in the goals of assertions. Each such goal keeps its value as long as
every assumption before it holds, since the facts the walk carries hold at every point a run
reaches with its assumptions holding (`stepStmts_correspond`, over Core's event semantics, for
a list that makes no call). This rests on:

* commands (`stepCmd_post`): `assume e` learns `e`, which holds after it; `init x := e`
  records `x == e`, true after it when `e` does not mention `x`, and the facts before it still
  hold, since they mention only variables the store defines and `x` is not one
  (`Facts.holds_of_extends`); `set` and `havoc` forget what they write; a call forgets only its outputs and in-out arguments, the only
  variables of the caller's store it changes (`Calls.CallExit` writes back only to them, and
  the callee runs in a frame of its own); `assert` and `cover` change nothing;
* goals (`stepCmd_goal`): a goal replaced by `true` is `true` wherever the facts hold and it
  has a value (`closes_sound`);
* conditions (`assumeCond_sound`): a branch of a deterministic `if` starts from the facts
  before it with its condition, or the negation, assumed; a branch of `if *` from the facts
  before it; where the branches meet, the join holds (`Facts.join_sound`);
* loops: every iteration starts in a store that agrees, outside the variables the body writes
  (`Writes.ofStmts`), with the store before the loop, so the facts before it without
  those that mention a written variable hold there (`Facts.forget_sound`); the body is walked
  with the guard assumed, and the loop ends where the guard is false;
* blocks and exits: the facts at an `exit` go to the block it targets, which joins them with
  those at its end; the end of a list forgets the facts that mention a variable the list
  declares, which the scope's end removes from the store.

The hypotheses are those of the engine (`Env.Sound` in the run's model, the facts at the start
holding and well formed), that the list makes no call, which the phase's requirement `noCalls`
gives, and two about the expressions of the list, which type checking gives:
their operators are consistent with the function table, and they are fully annotated
(`WalkExprOk`); with the gate's typing of the store (`Block.fvarTypesWellAnnotated`), their
annotations then agree with the values the store holds at each point.

The phase requires `noCalls`, and the theorem is about lists that make no call. The proofs
read runs in the big-step semantics of call-free lists (`BigStep.BRun`, `BigStep.BReach`),
which agrees with the small-step one (`BigStep.Adequacy`), whose command steps are Core's on
commands that are not calls (`evalCommandE_iff_evalE`). The walk itself handles calls, and
the lemmas about commands are stated for Core's semantics with calls: a call forgets its
outputs, and the walk assumes nothing about the callee. A run of the list and a run of its
walk from one store take the same branches and iterations, so they are read together as a
paired run (`BigStep.PRun`, `BigStep.PReach`), whose command steps are the same step of the
same command, or an `assert` and the same `assert` with the goal `true`. One induction over
paired runs shows that the facts the walk carries hold at each point and that each replaced
goal is `true` there; it gives both directions, since a run of either list is half of a
paired run. The walk is read without its counts, which it only adds to, and with the facts
after every statement computed (`walkS`, `walkSs`): the walk skips the join at a statement
whose facts nothing after it reads, which changes neither the statements it writes nor the
facts it reads (`walkSL_agree`). -/

namespace Core.ContextualRewrite

open Lambda Imperative Imperative.BigStep.GoalRewrite

public section

/-! ## What the walk reads -/

/-- An expression the walk may rewrite or assume, for the function table `F`: its operators
    are annotated at instances of their signatures in `F`, and every operator, free variable
    and quantifier carries a type annotation. -/
@[expose] def WalkExprOk (F : Lambda.Factory CoreLParams) (e : Expression.Expr) : Prop :=
  OpsConsistentR F e ∧ LExpr.fullyAnnotated e = true

/-- The expressions of the command `c` that the walk reads satisfy `ok`: the goal of an
    `assert` or a `check`, the formula of an `assume`, the value of an `init`. -/
@[expose] def CmdExprsOk (ok : Expression.Expr → Prop) : Command → Prop
  | .cmd (.assert _ e _) => ok e
  | .cmd (.check _ e _) => ok e
  | .cmd (.assume _ e _) => ok e
  | .cmd (.init _ _ (.det e) _) => ok e
  | _ => True

/-- A deterministic condition satisfies `ok`; a nondeterministic one has nothing to check. -/
@[expose] def CondExprOk (ok : Expression.Expr → Prop) : ExprOrNondet Expression → Prop
  | .det e => ok e
  | .nondet => True

mutual

/-- The expressions of `s` that the walk reads satisfy `ok`: those of its commands, and the
    conditions of its `if`s and loops. -/
@[expose] def StmtExprsOk (ok : Expression.Expr → Prop) : Statement → Prop
  | .cmd c => CmdExprsOk ok c
  | .block _ ss _ => StmtsExprsOk ok ss
  | .ite c ts es _ => CondExprOk ok c ∧ StmtsExprsOk ok ts ∧ StmtsExprsOk ok es
  | .loop g _ _ body _ => CondExprOk ok g ∧ StmtsExprsOk ok body
  | .exit .. => True

/-- The expressions of each statement of `ss` that the walk reads satisfy `ok`. -/
@[expose] def StmtsExprsOk (ok : Expression.Expr → Prop) : Statements → Prop
  | [] => True
  | s :: rest => StmtExprsOk ok s ∧ StmtsExprsOk ok rest

end

/-- The goal of the `assert` or `check` `c` has a type under the typing its own annotations give
    its free variables (`Expression.HasType`, the judgment `TypeCheckWellTypes` asks of the
    expressions of a type-checked program); other commands have nothing to check. -/
@[expose] def CmdGoalTyped : Imperative.Cmd Expression → Prop
  | .assert _ e _ => ∃ ty, Expression.HasType (Expression.annotationTyping e) e ty
  | .check _ e _ => ∃ ty, Expression.HasType (Expression.annotationTyping e) e ty
  | _ => True

/-- **The goals of `ss` are typed**: the goal of each `assert` and `check` of `ss` has a type
    under the typing its own annotations give (`CmdGoalTyped`). This is about the program
    text. -/
@[expose] def GoalsTyped (ss : Statements) : Prop :=
  CmdsOk CmdGoalTyped ss

/-- The annotated free-variable occurrences of `e` agree with the values `σ` holds: a variable
    bound in `σ` is annotated with the sort of its value. -/
@[expose] def AnnotationsAgree (σ : SemanticStore Expression) (e : Expression.Expr) : Prop :=
  ∀ y ty v, (y, some ty) ∈ LExpr.freeVars e → σ y = some v → ty = v.sort.toMonoTy

/-! ## What the walk changes -/

/-- The command `c'` is `c`, or `c` is a `check` and `c'` the same command with the goal
    `true`. -/
inductive CmdGoalReplaced : Command → Command → Prop where
  | same : CmdGoalReplaced c c
  | check : CmdGoalReplaced (.cmd (.check l e md)) (.cmd (.check l (.true valueLoc) md))

mutual

/-- The statement `s'` is `s` with the goals of some `check`s replaced by `true`. -/
inductive StmtGoalsReplaced : Statement → Statement → Prop where
  | cmd : CmdGoalReplaced c c' → StmtGoalsReplaced (.cmd c) (.cmd c')
  | block : StmtsGoalsReplaced ss ss' → StmtGoalsReplaced (.block l ss md) (.block l ss' md)
  | ite : StmtsGoalsReplaced ts ts' → StmtsGoalsReplaced es es' →
      StmtGoalsReplaced (.ite c ts es md) (.ite c ts' es' md)
  | loop : StmtsGoalsReplaced b b' → StmtGoalsReplaced (.loop g m i b md) (.loop g m i b' md)
  | exit : StmtGoalsReplaced (.exit l md) (.exit l md)

/-- The statement list `ss'` is `ss` with the goals of some `check`s replaced by `true`. -/
inductive StmtsGoalsReplaced : Statements → Statements → Prop where
  | nil : StmtsGoalsReplaced [] []
  | cons : StmtGoalsReplaced s s' → StmtsGoalsReplaced ss ss' →
      StmtsGoalsReplaced (s :: ss) (s' :: ss')

end

/-! ### The walk without its counts

The walk's results do not depend on its counts: it only adds to them. `walkSL` and `walkSsL`
are the walk with the counts left out, and the walk's results are theirs from any counts
(`stepStmt_run_fst`, `stepStmts_run_fst'`). `walkS` and `walkSs` are the same walk with the
facts after every statement computed, which the proofs read: the two write the same
statements and exits, and give the same facts wherever a later statement reads them
(`walkSL_agree`). -/

/-- The goal of an `assert` after the walk under the facts `fs`. -/
private def goalP (env : Env Theories) (fs : Facts) (e : Expression.Expr) : Expression.Expr :=
  if e.isTrue then e
  else if fs.isDead then .true valueLoc
  else if (rewrite env fs e).1.isTrue then .true valueLoc
  else e

/-- The facts after assuming `e` under `fs`. -/
private def factP (env : Env Theories) (fs : Facts) (e : Expression.Expr) : Facts :=
  if fs.isDead then fs else fs.assume env e

/-- The facts after `init x : ty := e` under `fs`. -/
private def defP (env : Env Theories) (fs : Facts) (x : CoreIdent) (ty : Expression.Ty)
    (e : Expression.Expr) : Facts :=
  if e.hasBVar || (HasFvars.getFvars (P := Expression) e).contains x then fs
  else factP env fs (.eq valueLoc (.read valueLoc x ty.toMonoType?) e)

/-- The command after the walk and the facts after it. -/
private def cmdP (env : Env Theories) (fs : Facts) : Command → Command × Facts
  | .cmd (.assert l e md) => (.cmd (.assert l e md), fs)
  | .cmd (.check l e md) => (.cmd (.check l (goalP env fs e) md), fs)
  | .cmd (.cover l e md) => (.cmd (.cover l e md), fs)
  | .cmd (.assume l e md) => (.cmd (.assume l e md), factP env fs e)
  | .cmd (.init x ty (.det e) md) => (.cmd (.init x ty (.det e) md), defP env fs x ty e)
  | .cmd (.init x ty .nondet md) => (.cmd (.init x ty .nondet md), fs)
  | .cmd (.set x e md) => (.cmd (.set x e md), fs.forget [x])
  | .call n tys args md => (.call n tys args md, fs.forget (CallArg.getLhs args))

/-- The facts where the condition `c` has the value `b`, given `fs` before it. -/
private def condP (env : Env Theories) (fs : Facts) : ExprOrNondet Expression → Bool → Facts
  | .det e, b => factP env fs (if b then e else mkNot e)
  | .nondet, _ => fs

/-- The writes of the first statement of a list and of the rest, from those of the list. -/
private def splitW : Option (List Writes) → Option Writes × Option (List Writes)
  | some (w :: ws') => (some w, some ws')
  | _ => (none, none)

mutual
/-- The walk of `s` from the facts `fs`, without its counts. -/
private def walkS (env : Env Theories) (fs : Facts) (s : Statement) (w : Option Writes) :
    Statement × Facts × Exits :=
  match s with
  | .cmd c => ((.cmd (cmdP env fs c).1), (cmdP env fs c).2, [])
  | .block l ss md =>
    let r := closeScope ss true (walkSs env fs ss (Writes.part w 0))
    (.block l r.1 md, (r.2.2.partition (·.1 == l)).1.foldl (fun acc e => acc.join e.2) r.2.1,
      (r.2.2.partition (·.1 == l)).2)
  | .ite c ts es md =>
    let rt := closeScope ts true (walkSs env (condP env fs c true) ts (Writes.part w 0))
    let re := closeScope es true (walkSs env (condP env fs c false) es (Writes.part w 1))
    (.ite c rt.1 re.1 md, rt.2.1.join re.2.1, rt.2.2 ++ re.2.2)
  | .loop g m invs body md =>
    let wb := (Writes.part w 0).getD (Writes.ofStmts body)
    let entry := fs.forget (Writes.union wb).toList
    let rb := closeScope body true (walkSs env (condP env entry g true) body (some wb))
    (.loop g m invs rb.1 md, condP env entry g false, rb.2.2)
  | .exit l md => (.exit l md, Facts.unreachable, [(l, fs)])
  termination_by sizeOf s

/-- The walk of `ss` from the facts `fs`, without its counts. -/
private def walkSs (env : Env Theories) (fs : Facts) (ss : List Statement)
    (ws : Option (List Writes)) : List Statement × Facts × Exits :=
  match ss with
  | [] => ([], fs, [])
  | s :: rest =>
    let r1 := walkS env fs s (splitW ws).1
    let r2 := walkSs env r1.2.1 rest (splitW ws).2
    (r1.1 :: r2.1, r2.2.1, r1.2.2 ++ r2.2.2)
  termination_by sizeOf ss
end

mutual
/-- The walk of `s` from the facts `fs` as the phase runs it, without its counts: `live` says
    whether anything after `s` reads the facts after it (`stepStmt`). -/
private def walkSL (env : Env Theories) (fs : Facts) (s : Statement) (w : Option Writes)
    (live : Bool) : Statement × Facts × Exits :=
  match s with
  | .cmd c => ((.cmd (cmdP env fs c).1), (cmdP env fs c).2, [])
  | .block l ss md =>
    let r := closeScope ss live (walkSsL env fs ss (Writes.part w 0) live)
    (.block l r.1 md,
      if live then (r.2.2.partition (·.1 == l)).1.foldl (fun acc e => acc.join e.2) r.2.1
      else Facts.empty, (r.2.2.partition (·.1 == l)).2)
  | .ite c ts es md =>
    let rt := closeScope ts live (walkSsL env (condP env fs c true) ts (Writes.part w 0) live)
    let re := closeScope es live (walkSsL env (condP env fs c false) es (Writes.part w 1) live)
    (.ite c rt.1 re.1 md, if live then rt.2.1.join re.2.1 else Facts.empty, rt.2.2 ++ re.2.2)
  | .loop g m invs body md =>
    let wb := (Writes.part w 0).getD (Writes.ofStmts body)
    let entry := fs.forget (Writes.union wb).toList
    let rb := closeScope body false (walkSsL env (condP env entry g true) body (some wb) false)
    (.loop g m invs rb.1 md, condP env entry g false, rb.2.2)
  | .exit l md => (.exit l md, Facts.unreachable, [(l, fs)])
  termination_by sizeOf s

/-- The walk of `ss` from the facts `fs` as the phase runs it, without its counts. -/
private def walkSsL (env : Env Theories) (fs : Facts) (ss : List Statement)
    (ws : Option (List Writes)) (live : Bool) : List Statement × Facts × Exits :=
  match ss with
  | [] => ([], fs, [])
  | s :: rest =>
    let r1 := walkSL env fs s (splitW ws).1 (live || !rest.isEmpty)
    let r2 := walkSsL env r1.2.1 rest (splitW ws).2 live
    (r1.1 :: r2.1, r2.2.1, r1.2.2 ++ r2.2.2)
  termination_by sizeOf ss
end

/-- Two results of a walk agree: the same statements and exits, and, when `live` is true, the
    same facts after them. -/
private def WalkAgree {α : Type} (live : Bool) (r r' : α × Facts × Exits) : Prop :=
  r.1 = r'.1 ∧ r.2.2 = r'.2.2 ∧ (live = true → r.2.1 = r'.2.1)

/-- Leaving a scope keeps two results agreeing. -/
private theorem closeScope_agree (ss : List Statement) {live : Bool}
    {r r' : List Statement × Facts × Exits} (h : WalkAgree live r r') :
    WalkAgree live (closeScope ss live r) (closeScope ss true r') := by
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only [closeScope, WalkAgree]
  split
  · exact ⟨h1, h2, h3⟩
  · refine ⟨h1, by simp only [h2], fun hl => ?_⟩
    subst hl
    simp only [h3 rfl, ite_true]

mutual
/-- The walk as the phase runs it agrees with `walkS`: it writes the same statement and gives
    the same exits, and, when `live` is true, the same facts after it. -/
private theorem walkSL_agree (env : Env Theories) (fs : Facts) (s : Statement)
    (w : Option Writes) (live : Bool) :
    WalkAgree live (walkSL env fs s w live) (walkS env fs s w) := by
  match s with
  | .cmd c => rw [walkSL, walkS]; exact ⟨rfl, rfl, fun _ => rfl⟩
  | .block l ss md =>
    rw [walkSL, walkS]
    obtain ⟨h1, h2, h3⟩ := closeScope_agree ss (walkSsL_agree env fs ss (Writes.part w 0) live)
    refine ⟨by simp only [h1], by simp only [h2], fun hl => ?_⟩
    subst hl
    simp only [ite_true, h2, h3 rfl]
  | .ite c ts es md =>
    rw [walkSL, walkS]
    obtain ⟨t1, t2, t3⟩ :=
      closeScope_agree ts (walkSsL_agree env (condP env fs c true) ts (Writes.part w 0) live)
    obtain ⟨e1, e2, e3⟩ :=
      closeScope_agree es (walkSsL_agree env (condP env fs c false) es (Writes.part w 1) live)
    refine ⟨by simp only [t1, e1], by simp only [t2, e2], fun hl => ?_⟩
    subst hl
    simp only [ite_true, t3 rfl, e3 rfl]
  | .loop g m invs body md =>
    rw [walkSL, walkS]
    obtain ⟨b1, b2, -⟩ := closeScope_agree body (walkSsL_agree env
      (condP env (fs.forget (Writes.union ((Writes.part w 0).getD (Writes.ofStmts body))).toList)
        g true) body (some ((Writes.part w 0).getD (Writes.ofStmts body))) false)
    exact ⟨by simp only [b1], b2, fun _ => rfl⟩
  | .exit l md => rw [walkSL, walkS]; exact ⟨rfl, rfl, fun _ => rfl⟩
  termination_by sizeOf s

/-- The walk of a list as the phase runs it agrees with `walkSs`. -/
private theorem walkSsL_agree (env : Env Theories) (fs : Facts) (ss : List Statement)
    (ws : Option (List Writes)) (live : Bool) :
    WalkAgree live (walkSsL env fs ss ws live) (walkSs env fs ss ws) := by
  match ss with
  | [] => rw [walkSsL, walkSs]; exact ⟨rfl, rfl, fun _ => rfl⟩
  | s :: rest =>
    rw [walkSsL, walkSs]
    cases rest with
    | nil =>
      obtain ⟨h1, h2, h3⟩ := walkSL_agree env fs s (splitW ws).1 live
      simp only [List.isEmpty_nil, Bool.not_true, Bool.or_false] at h1 h2 h3 ⊢
      rw [walkSsL, walkSs]
      exact ⟨by simp only [h1], by simp only [h2], fun hl => by simp only [h3 hl]⟩
    | cons s' rest' =>
      obtain ⟨h1, h2, h3⟩ := walkSL_agree env fs s (splitW ws).1 true
      simp only [List.isEmpty_cons, Bool.not_false, Bool.or_true]
      rw [h3 rfl]
      obtain ⟨r1, r2, r3⟩ := walkSsL_agree env (walkS env fs s (splitW ws).1).2.1 (s' :: rest')
        (splitW ws).2 live
      exact ⟨by simp only [h1, r1], by simp only [h2, r2], fun hl => r3 hl⟩
  termination_by sizeOf ss
end

/-- Running a bind of the walk's monad runs its parts in order. -/
theorem WalkM.run_bind {α β : Type} (x : WalkM α) (f : α → WalkM β) (k : Counts) :
    (x >>= f).run k = (f (x.run k).1).run (x.run k).2 := rfl

/-- The facts `assumeFact` gives do not depend on the counts. -/
private theorem assumeFact_run_fst (env : Env Theories) (fs : Facts) (e : Expression.Expr)
    (k : Counts) : ((assumeFact env fs e).run k).1 = factP env fs e := by
  unfold assumeFact factP
  split <;> rfl

/-- The goal `replaceGoal` gives does not depend on the counts. -/
private theorem replaceGoal_run_fst (env : Env Theories) (fs : Facts) (e : Expression.Expr)
    (k : Counts) : ((replaceGoal env fs e).run k).1 = goalP env fs e := by
  unfold replaceGoal goalP
  by_cases h1 : e.isTrue = true
  · simp only [h1, ite_true]; rfl
  · by_cases h2 : fs.isDead = true
    · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true]; rfl
    · simp only [h1, h2, ite_false, Bool.false_eq_true]
      generalize rewrite env fs e = p
      obtain ⟨r, st⟩ := p
      by_cases h3 : r.isTrue = true
      · simp only [h3, ite_true]; rfl
      · simp only [h3, ite_false, Bool.false_eq_true]; rfl

/-- What `stepCmd` gives does not depend on the counts. -/
private theorem stepCmd_run_fst (env : Env Theories) (fs : Facts) (c : Command) (k : Counts) :
    ((stepCmd env fs c).run k).1 = cmdP env fs c := by
  cases c with
  | cmd c =>
    cases c with
    | init x ty e md =>
      cases e with
      | det e =>
        simp only [stepCmd, cmdP, defP, defineVar]
        split
        · rfl
        · simp only [WalkM.run_bind]; rw [assumeFact_run_fst]; rfl
      | nondet => rfl
    | set => rfl
    | assert => rfl
    | check l e md =>
      simp only [stepCmd, cmdP, WalkM.run_bind]; rw [replaceGoal_run_fst]; rfl
    | assume l e md =>
      simp only [stepCmd, cmdP, WalkM.run_bind]; rw [assumeFact_run_fst]; rfl
    | cover => rfl
  | call => rfl

/-- The facts `assumeCond` gives do not depend on the counts. -/
private theorem assumeCond_run_fst (env : Env Theories) (fs : Facts) (c : ExprOrNondet Expression)
    (b : Bool) (k : Counts) : ((assumeCond env fs c b).run k).1 = condP env fs c b := by
  cases c with
  | det e => exact assumeFact_run_fst _ _ _ _
  | nondet => rfl

mutual
/-- What `stepStmt` gives is `walkSL`, from any counts. -/
private theorem stepStmt_run_fst (env : Env Theories) (fs : Facts) (s : Statement)
    (w : Option Writes) (live : Bool) (k : Counts) :
    ((stepStmt env fs s w live).run k).1 = walkSL env fs s w live := by
  match s with
  | .cmd c =>
    rw [stepStmt, walkSL]; simp only [WalkM.run_bind, StateT.run_pure, stepCmd_run_fst]; rfl
  | .block l ss md =>
    rw [stepStmt, walkSL]; simp only [WalkM.run_bind, StateT.run_pure]
    rw [stepStmts_run_fst' env fs ss]; rfl
  | .ite c ts es md =>
    rw [stepStmt, walkSL]
    simp only [WalkM.run_bind, StateT.run_pure, assumeCond_run_fst]
    rw [stepStmts_run_fst' env _ ts, stepStmts_run_fst' env _ es]
    cases live <;> rfl
  | .loop g m invs body md =>
    rw [stepStmt, walkSL]
    simp only [WalkM.run_bind, StateT.run_pure, assumeCond_run_fst]
    rw [stepStmts_run_fst' env _ body]; rfl
  | .exit l md => rw [stepStmt, walkSL]; rfl
  termination_by sizeOf s

/-- What `stepStmts` gives is `walkSsL`, from any counts. -/
private theorem stepStmts_run_fst' (env : Env Theories) (fs : Facts) (ss : List Statement)
    (ws : Option (List Writes)) (live : Bool) (k : Counts) :
    ((stepStmts env fs ss ws live).run k).1 = walkSsL env fs ss ws live := by
  match ss with
  | [] => rw [stepStmts, walkSsL]; rfl
  | s :: rest =>
    rcases ws with _ | _ | ⟨w, ws'⟩
    · rw [stepStmts, walkSsL]
      · simp only [WalkM.run_bind, StateT.run_pure]
        rw [stepStmt_run_fst env fs s, stepStmts_run_fst' env _ rest]; rfl
      · intro w ws' h; cases h
    · rw [stepStmts, walkSsL]
      · simp only [WalkM.run_bind, StateT.run_pure]
        rw [stepStmt_run_fst env fs s, stepStmts_run_fst' env _ rest]; rfl
      · intro w ws' h; cases h
    · rw [stepStmts, walkSsL]
      simp only [WalkM.run_bind, StateT.run_pure]
      rw [stepStmt_run_fst env fs s, stepStmts_run_fst' env _ rest]; rfl
  termination_by sizeOf ss
end

/-- The statements `stepStmts` writes are those of `walkSs`, from any counts. -/
private theorem stepStmts_run_stmts (env : Env Theories) (fs : Facts) (ss : List Statement)
    (ws : Option (List Writes)) (live : Bool) (k : Counts) :
    ((stepStmts env fs ss ws live).run k).1.1 = (walkSs env fs ss ws).1 := by
  rw [stepStmts_run_fst']
  exact (walkSsL_agree env fs ss ws live).1

/-! ### Goals -/

/-- Leaving a scope keeps the statements. -/
private theorem closeScope_fst (ss : List Statement) (live : Bool)
    (r : List Statement × Facts × Exits) : (closeScope ss live r).1 = r.1 := by
  dsimp only [closeScope]; split <;> rfl

/-- The walk changes a command only by replacing the goal of a `check` by `true`. -/
private theorem cmdP_goalReplaced (env : Env Theories) (fs : Facts) (c : Command) :
    CmdGoalReplaced c (cmdP env fs c).1 := by
  rcases c with ((⟨x, ty, (e | _), md⟩ | ⟨x, e, md⟩ | ⟨(_ | _ | _ | _), l, e, md⟩) |
    ⟨n, tys, args, md⟩) <;>
    try exact .same
  all_goals
    simp only [cmdP, goalP]
    split
    · exact .same
    · split
      · exact .check
      · split
        · exact .check
        · exact .same

mutual
/-- The walk of a statement replaces only goals. -/
private theorem walkS_goalsReplaced (env : Env Theories) (fs : Facts) (s : Statement)
    (w : Option Writes) : StmtGoalsReplaced s (walkS env fs s w).1 := by
  match s with
  | .cmd c => rw [walkS]; exact .cmd (cmdP_goalReplaced env fs c)
  | .block l ss md =>
    rw [walkS]; simp only [closeScope_fst]; exact .block (walkSs_goalsReplaced env fs ss _)
  | .ite c ts es md =>
    rw [walkS]; simp only [closeScope_fst]
    exact .ite (walkSs_goalsReplaced env _ ts _) (walkSs_goalsReplaced env _ es _)
  | .loop g m invs body md =>
    rw [walkS]; simp only [closeScope_fst]; exact .loop (walkSs_goalsReplaced env _ body _)
  | .exit l md => rw [walkS]; exact .exit
  termination_by sizeOf s

/-- The walk of a list replaces only goals. -/
private theorem walkSs_goalsReplaced (env : Env Theories) (fs : Facts) (ss : List Statement)
    (ws : Option (List Writes)) : StmtsGoalsReplaced ss (walkSs env fs ss ws).1 := by
  match ss with
  | [] => rw [walkSs]; exact .nil
  | s :: rest =>
    rw [walkSs]
    exact .cons (walkS_goalsReplaced env fs s _) (walkSs_goalsReplaced env _ rest _)
  termination_by sizeOf ss
end

mutual
/-- A statement with goals replaced differs from it only in commands. -/
private theorem StmtGoalsReplaced.cmdRel : ∀ {s s' : Statement}, StmtGoalsReplaced s s' →
    BigStep.StmtCmdRel CmdGoalReplaced s s'
  | _, _, .cmd h => .cmd h
  | _, _, .block h => .block (StmtsGoalsReplaced.cmdRel h)
  | _, _, .ite h1 h2 => .ite (StmtsGoalsReplaced.cmdRel h1) (StmtsGoalsReplaced.cmdRel h2)
  | _, _, .loop h => .loop (StmtsGoalsReplaced.cmdRel h)
  | _, _, .exit => .exit

/-- A list with goals replaced differs from it only in commands. -/
private theorem StmtsGoalsReplaced.cmdRel : ∀ {ss ss' : Statements}, StmtsGoalsReplaced ss ss' →
    BigStep.StmtsCmdRel CmdGoalReplaced ss ss'
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (StmtGoalsReplaced.cmdRel h1) (StmtsGoalsReplaced.cmdRel h2)
end

mutual
/-- A statement with goals replaced makes the calls it makes. -/
theorem StmtGoalsReplaced.noCalls : ∀ {s s' : Statement}, StmtGoalsReplaced s s' →
    Statement.noCalls s' = Statement.noCalls s
  | _, _, .cmd h => by
    cases h <;> simp [Statement.noCalls, Stmt.allSubstmts, Statement.isNotCall]
  | _, _, .block h => by
    have hnc := StmtsGoalsReplaced.noCalls h
    simp only [Statement.noCalls, Statements.noCalls] at hnc ⊢
    simp only [Stmt.allSubstmts, Statement.isNotCall, hnc]
  | _, _, .ite h1 h2 => by
    have h1' := StmtsGoalsReplaced.noCalls h1
    have h2' := StmtsGoalsReplaced.noCalls h2
    simp only [Statement.noCalls, Statements.noCalls] at h1' h2' ⊢
    simp only [Stmt.allSubstmts, Statement.isNotCall, h1', h2']
  | _, _, .loop h => by
    have hnc := StmtsGoalsReplaced.noCalls h
    simp only [Statement.noCalls, Statements.noCalls] at hnc ⊢
    simp only [Stmt.allSubstmts, Statement.isNotCall, hnc]
  | _, _, .exit => rfl

/-- A list with goals replaced makes the calls it makes. -/
theorem StmtsGoalsReplaced.noCalls : ∀ {ss ss' : Statements}, StmtsGoalsReplaced ss ss' →
    Statements.noCalls ss' = Statements.noCalls ss
  | _, _, .nil => rfl
  | _, _, .cons h1 h2 => by
    have h1' := StmtGoalsReplaced.noCalls h1
    have h2' := StmtsGoalsReplaced.noCalls h2
    simp only [Statement.noCalls, Statements.noCalls] at h1' h2' ⊢
    simp only [Block.allSubstmts, h1', h2']
end

/-! ### Expressions and stores -/

/-- **A term that evaluates is one the engine is sound on**, when its operators are consistent,
    it is fully annotated, and its annotations agree with the store: evaluation binds every
    free variable. -/
theorem termOk_of_eval {F : Lambda.Factory CoreLParams} {M : Expression.Factory}
    {σ : SemanticStore Expression} {e : Expression.Expr} {v : Expression.Val}
    (hok : WalkExprOk F e) (hag : AnnotationsAgree σ e) (hv : Expression.eval M σ e = some v) :
    TermOk F σ e := by
  refine ⟨hok.1, fun y ty hy => ?_⟩
  obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp
    (freeVars_isSome_of_fullyAnnotated hok.2 y ty hy)
  obtain ⟨w, hw, -⟩ := LExpr.denoteEval_defines hv y (LExpr.mem_getVars_of_mem_freeVars hy)
  exact ⟨w, hw, congrArg some (hag y t w hy hw)⟩

/-- The store `σ` holds a value of the type `Γ` gives each variable it binds. Unlike
    `StoreHasTyping`, it does not require `σ` to bind the variables `Γ` types, so one typing
    can cover the variables of a graph, which are bound at different points. -/
@[expose] def TypedBy (M : Expression.Factory) (Γ : VarTyping Expression)
    (σ : SemanticStore Expression) : Prop :=
  ∀ x ty v, Γ x = some ty → σ x = some v → HasVal.valueOfTy M v ty

/-- A store that conforms to a typing is typed by it. -/
private theorem typedBy_of_storeHasTyping {M : Expression.Factory} {σ : SemanticStore Expression}
    {Γ : VarTyping Expression} (hσ : StoreHasTyping M σ Γ) : TypedBy M Γ σ := by
  intro x ty v hx hv
  obtain ⟨v', hv', ht⟩ := hσ x ty hx
  rw [hv] at hv'
  cases hv'
  exact ht

/-- In a store typed by `Γ`, the annotations of an expression that agree with `Γ` agree with
    the store. -/
theorem annotationsAgree_of_typing {M : Expression.Factory}
    {σ : SemanticStore Expression} {Γ : VarTyping Expression} {e : Expression.Expr}
    (hσ : TypedBy M Γ σ) (hann : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e)) :
    AnnotationsAgree σ e := by
  intro y ty v hy hv
  have hΓ : Γ y = some (.forAll [] ty) := hann y _ (by
    simp only [HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap]
    exact ⟨(y, some ty), hy, rfl⟩)
  have := Core.ty_eq_of_valueOfTy (hσ y _ v hΓ hv)
  cases this
  rfl

/-- The expressions of a command the walk reads agree with a store typed by a typing that
    annotates the command. -/
theorem cmdAgree_of_typing {M : Expression.Factory} {σ : SemanticStore Expression}
    {Γ : VarTyping Expression} {c : Command} (hσ : TypedBy M Γ σ)
    (hann : Stmt.fvarTypesWellAnnotated Γ (.cmd c)) : CmdExprsOk (AnnotationsAgree σ) c := by
  simp only [Stmt.fvarTypesWellAnnotated, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars]
    at hann
  rcases c with ((⟨x, ty, (e | _), md⟩ | ⟨x, e, md⟩ | ⟨(_ | _ | _ | _), l, e, md⟩) |
    ⟨n, tys, args, md⟩) <;>
    simp only [CmdExprsOk] <;>
    exact annotationsAgree_of_typing hσ (by simpa [Cmd.getTypedVars, ExprOrNondet.getTypedVars]
      using hann)

/-- A condition annotated by a typing of the store agrees with the store. -/
private theorem condAgree_of_typing {M : Expression.Factory} {σ : SemanticStore Expression}
    {Γ : VarTyping Expression} {c : ExprOrNondet Expression} (hσ : StoreHasTyping M σ Γ)
    (hann : Γ.annotates c.getTypedVars) : CondExprOk (AnnotationsAgree σ) c := by
  cases c with
  | det e => exact annotationsAgree_of_typing (typedBy_of_storeHasTyping hσ) hann
  | nondet => trivial

/-! ### Commands -/

/-- The table with no procedures. The command lemmas below are stated over Core's command
    semantics for any table; a step of `EvalE`, under which a call has no step, is one under
    every table, so they are read at this one for runs of call-free lists. -/
private def noProcs : String → Option Procedure := fun _ => none

/-- **On a command that is not a call, Core's command semantics is that of `BigStep.Sem`**:
    `EvalCommandE π` and `EvalE` agree, for every procedure table `π`. -/
theorem evalCommandE_iff_evalE (π : String → Option Procedure) {M : Expression.Factory}
    {σ σ' : SemanticStore Expression} {c : Command} {evs : List (Event Expression)}
    (hc : Statement.isNotCall (.cmd c) = true) :
    EvalCommandE π M σ c σ' evs ↔ BigStep.EvalE M σ c σ' evs := by
  cases c with
  | cmd c => exact ⟨fun h => by cases h; assumption, .cmd_sem⟩
  | call => simp [Statement.isNotCall] at hc

/-- A step of `EvalE` is a step of Core's command semantics, for every procedure table. -/
private theorem evalCommandE_of_evalE (π : String → Option Procedure) {M : Expression.Factory}
    {σ σ' : SemanticStore Expression} {c : Command} {evs : List (Event Expression)}
    (h : BigStep.EvalE M σ c σ' evs) : EvalCommandE π M σ c σ' evs := by
  cases c with
  | cmd c => exact .cmd_sem h
  | call => exact h.elim


/-- Writing back to `xs` changes no other variable. -/
private theorem updateStates_frame {σ σ' : SemanticStore Expression} {xs : List CoreIdent}
    {vs : List Expression.Val} (h : UpdateStates σ xs vs σ') : ∀ y, y ∉ xs → σ' y = σ y := by
  induction h with
  | update_none => intros; rfl
  | update_some hup _ ih =>
    intro y hy
    obtain ⟨_, _, hfr⟩ := hup
    rw [ih y (fun h => hy (List.mem_cons_of_mem _ h)),
      hfr y (fun h => hy (h ▸ List.mem_cons_self))]

/-- Assuming a formula that holds, as the walk does, keeps the facts holding and well formed. -/
private theorem factP_holds {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {σ : SemanticStore Expression}
    {fs : Facts} (hfs : fs.Holds M σ) (hwf : fs.WF env.functions) {e : Expression.Expr}
    (he : env.enabled = true → TermOk env.functions σ e ∧
      Expression.eval M σ e = some (HasBool.ttVal M)) :
    (factP env fs e).Holds M σ ∧ (factP env fs e).WF env.functions := by
  unfold factP
  split
  · exact ⟨hfs, hwf⟩
  · cases hen : env.enabled
    · rw [Facts.assume_disabled hen]; exact ⟨hfs, hwf⟩
    · obtain ⟨h1, h2⟩ := he hen
      exact Facts.assume_sound hE hfs hwf h1 h2

/-- Assuming a formula with consistent operators keeps the facts well formed. -/
private theorem factP_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {fs : Facts}
    (hwf : fs.WF env.functions) {e : Expression.Expr}
    (he : env.enabled = true → OpsConsistentR env.functions e) :
    (factP env fs e).WF env.functions := by
  unfold factP
  split
  · exact hwf
  · cases hen : env.enabled
    · rw [Facts.assume_disabled hen]; exact hwf
    · exact Facts.assume_wf hE hwf (he hen)

/-- **A command changes only the variables it writes or declares.** A base command writes its
    variable; a call writes back only to its outputs and in-out arguments
    (`Calls.CallExit`), the callee running in a frame of its own. -/
theorem modifiedOrDefinedVars_frame {π : String → Option Procedure}
    {M : Expression.Factory} {σ σ' : SemanticStore Expression} {c : Command}
    {evs : List (Event Expression)} (h : EvalCommandE π M σ c σ' evs) :
    ∀ x, x ∉ Command.modifiedOrDefinedVars c → σ' x = σ x := by
  intro x hx
  cases h with
  | cmd_sem h =>
    cases h with
    | eval_init _ hinit _ _ | eval_init_unconstrained hinit _ _ =>
      obtain ⟨_, _, hfr⟩ := hinit
      exact hfr x (fun h => hx (by simp [Command.modifiedOrDefinedVars, CmdExt.definedVars,
        CmdExt.modifiedVars, Cmd.definedVars, Cmd.modifiedVars, h]))
    | eval_set _ hup _ _ | eval_set_nondet hup _ _ =>
      obtain ⟨_, _, hfr⟩ := hup
      exact hfr x (fun h => hx (by simp [Command.modifiedOrDefinedVars, CmdExt.definedVars,
        CmdExt.modifiedVars, Cmd.definedVars, Cmd.modifiedVars, h]))
    | eval_assert | eval_check | eval_assume | eval_cover => rfl
  | call_sem _ _ _ _ hexit | call_abstract_sem _ _ _ _ hexit =>
    obtain ⟨_, _, _, hupd, _⟩ := hexit
    exact updateStates_frame hupd x (fun h => hx (by simp [Command.modifiedOrDefinedVars,
      CmdExt.definedVars, CmdExt.modifiedVars, h]))

/-- The negation of a formula that is `false` is `true`, when the engine is enabled. -/
private theorem eval_mkNot {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (hen : env.enabled = true)
    {σ : SemanticStore Expression} {e : Expression.Expr}
    (hv : Expression.eval M σ e = some (boolVal M false)) :
    Expression.eval M σ (mkNot e) = some (HasBool.ttVal M) := by
  show (LExpr.app valueLoc boolNotOp e).denoteEval M σ = some (SemValue.ofBool _ true)
  rw [boolNotOp_eq, LExpr.denoteEval_app_op_bool_iff (T := CoreLParams)]
  refine ⟨false, hv, ?_⟩
  have hn := (hE.conn hen).not "Bool.Not" (hE.negation hen).1
  show true = (M.model.opInterp "Bool.Not" (arrowS .bool .bool) : Bool → Bool) false
  rw [hn]; rfl

/-- The negation of a term the engine is sound on is one too, when the engine is enabled. -/
private theorem termOk_mkNot {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (hen : env.enabled = true)
    {σ : SemanticStore Expression} {e : Expression.Expr} (he : TermOk env.functions σ e) :
    TermOk env.functions σ (mkNot e) := by
  refine ⟨.app (hE.negation hen).2 he.ops, fun y t hy => he.ann y t ?_⟩
  simpa [mkNot, boolNotOp_eq, LExpr.freeVars] using hy

/-- The facts for a branch hold where the condition has the branch's value. -/
private theorem condP_sound {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {σ : SemanticStore Expression}
    {fs : Facts} (hfs : fs.Holds M σ) (hwf : fs.WF env.functions)
    {c : ExprOrNondet Expression} (hok : CondExprOk (WalkExprOk env.functions) c)
    (hag : CondExprOk (AnnotationsAgree σ) c) (b : Bool)
    (hb : ∀ e, c = .det e → Expression.eval M σ e = some (boolVal M b)) :
    (condP env fs c b).Holds M σ ∧ (condP env fs c b).WF env.functions := by
  cases c with
  | nondet => exact ⟨hfs, hwf⟩
  | det e =>
    have hv := hb e rfl
    have hterm := termOk_of_eval hok hag hv
    cases b with
    | true => exact factP_holds hE hfs hwf (fun _ => ⟨hterm, hv⟩)
    | false =>
      exact factP_holds hE hfs hwf (fun hen => ⟨termOk_mkNot hE hen hterm, eval_mkNot hE hen hv⟩)

/-- The facts for a branch are well formed. -/
private theorem condP_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {fs : Facts} (hwf : fs.WF env.functions)
    {c : ExprOrNondet Expression} (hok : CondExprOk (WalkExprOk env.functions) c) (b : Bool) :
    (condP env fs c b).WF env.functions := by
  cases c with
  | nondet => exact hwf
  | det e =>
    cases b with
    | true => exact factP_wf hE hwf (fun _ => hok.1)
    | false => exact factP_wf hE hwf (fun hen => show OpsConsistentR _ (mkNot e) from
        .app (hE.negation hen).2 hok.1)

/-- The facts after a command are well formed. -/
private theorem cmdP_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {fs : Facts} {c : Command}
    (hwf : fs.WF env.functions) (hok : CmdExprsOk (WalkExprOk env.functions) c) :
    (cmdP env fs c).2.WF env.functions := by
  rcases c with ((⟨x, ty, (e | _), md⟩ | ⟨x, e, md⟩ | ⟨(_ | _ | _ | _), l, e, md⟩) |
    ⟨n, tys, args, md⟩)
  · simp only [cmdP, defP]
    split
    · exact hwf
    · exact factP_wf hE hwf (fun _ => .eq .read hok.1)
  · exact hwf
  · simp only [cmdP]; exact Facts.forget_wf hwf _
  · exact hwf
  · exact hwf
  · exact factP_wf hE hwf (fun _ => hok.1)
  · exact hwf
  · simp only [cmdP]; exact Facts.forget_wf hwf _

/-- Facts that hold before an `init` hold after it: its variable is not defined before it. -/
private theorem holds_after_init {M : Expression.Factory} {σ σ' : SemanticStore Expression}
    {fs : Facts} {x : CoreIdent} {v : Expression.Val} (hfs : fs.Holds M σ)
    (hinit : InitState Expression σ x v σ') : fs.Holds M σ' := by
  obtain ⟨hx, -, hfr⟩ := hinit
  exact Facts.holds_of_extends hfs fun y hy => hfr y fun h => hy (h ▸ hx)

/-- The facts after a command hold after it, when its assumptions hold. -/
private theorem cmdP_post {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {π : String → Option Procedure}
    {σ σ' : SemanticStore Expression} {fs : Facts} {c : Command}
    {evs : List (Event Expression)} (hfs : fs.Holds M σ) (hwf : fs.WF env.functions)
    (hok : CmdExprsOk (WalkExprOk env.functions) c) (hag : CmdExprsOk (AnnotationsAgree σ) c)
    (hrun : EvalCommandE π M σ c σ' evs) (hA : AssumeOk evs) :
    (cmdP env fs c).2.Holds M σ' := by
  have hfr := modifiedOrDefinedVars_frame hrun
  have hforget : ∀ xs, (∀ y, y ∉ xs → y ∉ Command.modifiedOrDefinedVars c) →
      (fs.forget xs).Holds M σ' := fun xs h =>
    Facts.forget_sound hfs xs (fun y hy => hfr y (h y hy))
  rcases c with ((⟨x, ty, (e | _), md⟩ | ⟨x, e, md⟩ | ⟨(_ | _ | _ | _), l, e, md⟩) |
    ⟨n, tys, args, md⟩)
  · cases hrun with
    | cmd_sem h =>
      cases h with
      | eval_init hv hinit hty _ =>
        have hfs' : fs.Holds M σ' := holds_after_init hfs hinit
        simp only [cmdP, defP]
        split
        · exact hfs'
        · rename_i hcond
          have hxe : x ∉ HasFvars.getFvars (P := Expression) e := fun h => hcond (by simp [h])
          obtain ⟨-, hx', hfrx⟩ := hinit
          have hterm := termOk_of_eval hok hag hv
          have hagree : ∀ y t, (y, t) ∈ LExpr.freeVars e → σ y = σ' y := fun y t hy =>
            (hfrx y (fun h => hxe (h ▸ LExpr.mem_getVars_of_mem_freeVars hy))).symm
          refine (factP_holds hE hfs' hwf (fun _ => ⟨⟨.eq .read hok.1,
            fun y t hy => ?_⟩, ?_⟩)).1
          · simp only [LExpr.freeVars_eq, LExpr.freeVars_read_identifier, List.mem_append,
              List.mem_singleton] at hy
            rcases hy with hy | hy
            · cases hy
              exact ⟨_, hx', hty.2⟩
            · obtain ⟨w, hw, ht⟩ := hterm.ann y t hy
              exact ⟨w, (hagree y t hy) ▸ hw, ht⟩
          · show (LExpr.eq valueLoc (.read valueLoc x ty.toMonoType?) e).denoteEval M σ' =
              some (SemValue.ofBool _ true)
            refine LExpr.denoteEval_eq_true (LExpr.denoteEval_fvar hx' hty.1) ?_
            rw [← LExpr.denoteEval_congr e hagree]
            exact hv
  · cases hrun with
    | cmd_sem h =>
      cases h with
      | eval_init_unconstrained hinit _ _ => exact holds_after_init hfs hinit
  · simp only [cmdP]; exact hforget [x] (fun y hy => by
      simpa [Command.modifiedOrDefinedVars, CmdExt.definedVars, CmdExt.modifiedVars,
        Cmd.definedVars, Cmd.modifiedVars] using hy)
  · cases hrun with
    | cmd_sem h => cases h; exact hfs
  · cases hrun with
    | cmd_sem h => cases h; exact hfs
  · cases hrun with
    | cmd_sem h =>
      cases h
      have hev : Expression.eval M σ e = some (HasBool.ttVal M) :=
        hA _ (List.mem_singleton_self _)
      exact (factP_holds hE hfs hwf (fun _ => ⟨termOk_of_eval hok hag hev, hev⟩)).1
  · cases hrun with
    | cmd_sem h => cases h; exact hfs
  · simp only [cmdP]; exact hforget _ (fun y hy => by
      simpa [Command.modifiedOrDefinedVars, CmdExt.definedVars, CmdExt.modifiedVars] using hy)

/-- A goal the walk replaces, of an `assert` or a `check`, is `true` wherever the facts hold
    and it has a value. -/
private theorem cmdP_goal {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (fs : Facts)
    (hwf : fs.WF env.functions) (c : Command) :
    (cmdP env fs c).1 = c ∨
      ∃ (mk : String → Expression.Expr → MetaData Expression → Imperative.Cmd Expression)
        (l : String) (e : Expression.Expr) (md : MetaData Expression),
        (mk = .assert ∨ mk = .check) ∧ c = .cmd (mk l e md) ∧
        (cmdP env fs c).1 = .cmd (mk l (.true valueLoc) md) ∧
        ∀ σ, fs.Holds M σ → TermOk env.functions σ e → ∀ v, Expression.eval M σ e = some v →
          v = HasBool.ttVal M := by
  rcases c with ((⟨x, ty, (e | _), md⟩ | ⟨x, e, md⟩ | ⟨(_ | _ | _ | _), l, e, md⟩) |
    ⟨n, tys, args, md⟩) <;>
    try exact .inl rfl
  all_goals
    simp only [cmdP, goalP]
    split
    · exact .inl rfl
    · split
      · rename_i hd
        exact .inr ⟨_, l, e, md, by simp, rfl, rfl,
          fun σ hfs => absurd hfs (Facts.dead_sound hd)⟩
      · split
        · rename_i hd hr
          refine .inr ⟨_, l, e, md, by simp, rfl, rfl, fun σ hfs hterm v hv => ?_⟩
          exact closes_sound hE hfs hwf hterm (by simp [closes, hr]) hv
        · exact .inl rfl

/-! ### Scopes, joins and writes -/

/-- The variables a statement list declares at its top level, which its end forgets. -/
private def scopeVars (ss : List Statement) : List CoreIdent :=
  ss.filterMap fun | .cmd (.cmd (.init x ..)) => some x | _ => none

/-- Forgetting no variable keeps the facts. -/
private theorem forget_nil (fs : Facts) : fs.forget [] = fs := by
  unfold Facts.forget; simp

/-- Leaving a scope forgets the variables the scope declares, at its end and its exits. -/
private theorem closeScope_eq (ss : List Statement) (r : List Statement × Facts × Exits) :
    closeScope ss true r = (r.1, r.2.1.forget (scopeVars ss),
      r.2.2.map fun (l, f) => (l, f.forget (scopeVars ss))) := by
  dsimp only [closeScope]
  split
  · rename_i h
    have h' : scopeVars ss = [] := List.isEmpty_iff.mp h
    rw [h', forget_nil]
    simp only [forget_nil, List.map_id']
  · rfl

/-- Leaving a scope keeps facts well formed. -/
private theorem closeScope_wf {F : Lambda.Factory CoreLParams} (ss : List Statement)
    {r : List Statement × Facts × Exits} (h1 : r.2.1.WF F) (h2 : ∀ lf ∈ r.2.2, lf.2.WF F) :
    (closeScope ss true r).2.1.WF F ∧ ∀ lf ∈ (closeScope ss true r).2.2, lf.2.WF F := by
  rw [closeScope_eq]
  refine ⟨Facts.forget_wf h1 _, fun lf hlf => ?_⟩
  simp only [List.mem_map] at hlf
  obtain ⟨⟨l, f⟩, hm, rfl⟩ := hlf
  exact Facts.forget_wf (h2 _ hm) _

/-- Joining the facts of a list of exits is joining the list of their facts. -/
private theorem foldl_join_snd (l : List (String × Facts)) (acc : Facts) :
    l.foldl (fun acc e => acc.join e.2) acc = (l.map (·.2)).foldl Facts.join acc := by
  rw [List.foldl_map]

/-- Membership in a union of sets of variables. -/
private theorem mem_hunion {a b : Std.HashSet CoreIdent} {x : CoreIdent} :
    x ∈ a.union b ↔ x ∈ a ∨ x ∈ b := by
  simp only [Std.HashSet.union_eq, Std.HashSet.mem_iff_contains, Std.HashSet.contains_union,
    Bool.or_eq_true]

/-- Membership in the union of the variables of writes, onto a set. -/
private theorem mem_foldl_union {x : CoreIdent} :
    ∀ (ws : List Writes) (acc : Std.HashSet CoreIdent),
      x ∈ ws.foldl (fun acc w => acc.union w.vars) acc ↔ x ∈ acc ∨ ∃ w ∈ ws, x ∈ w.vars
  | [], _acc => by simp
  | w :: ws, acc => by
    rw [List.foldl_cons, mem_foldl_union ws, mem_hunion]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_assoc

/-- Membership in the union of the variables of writes. -/
private theorem mem_union_toList {x : CoreIdent} {ws : List Writes} :
    x ∈ (Writes.union ws).toList ↔ ∃ w ∈ ws, x ∈ w.vars := by
  rw [Std.HashSet.mem_toList]
  unfold Writes.union
  rw [mem_foldl_union]
  simp

/-- The writes of a nonempty list. -/
private theorem ofStmts_cons (s : Statement) (rest : List Statement) :
    Writes.ofStmts (s :: rest) = Writes.ofStmt s :: Writes.ofStmts rest := by
  rw [Writes.ofStmts]

/-- A variable a list does not write is one its first statement and the rest do not write. -/
private theorem not_mem_union_cons {x : CoreIdent} {s : Statement} {rest : List Statement}
    (h : x ∉ (Writes.union (Writes.ofStmts (s :: rest))).toList) :
    x ∉ (Writes.ofStmt s).vars ∧ x ∉ (Writes.union (Writes.ofStmts rest)).toList := by
  rw [ofStmts_cons, mem_union_toList] at h
  rw [mem_union_toList]
  simp only [List.mem_cons, exists_eq_or_imp, not_or] at h
  exact ⟨h.1, h.2⟩

/-- A block writes what its body writes. -/
private theorem vars_ofStmt_block {l : String} {ss : List Statement} {md : MetaData Expression}
    {x : CoreIdent} (h : x ∉ (Writes.ofStmt (.block l ss md)).vars) :
    x ∉ (Writes.union (Writes.ofStmts ss)).toList := by
  rw [Writes.ofStmt] at h
  simpa [Writes.vars, Std.HashSet.mem_toList] using h

/-- A loop writes what its body writes. -/
private theorem vars_ofStmt_loop {g : ExprOrNondet Expression} {m : Option Expression.Expr}
    {i : List (String × Expression.Expr)} {ss : List Statement} {md : MetaData Expression}
    {x : CoreIdent} (h : x ∉ (Writes.ofStmt (.loop g m i ss md)).vars) :
    x ∉ (Writes.union (Writes.ofStmts ss)).toList := by
  rw [Writes.ofStmt] at h
  simpa [Writes.vars, Std.HashSet.mem_toList] using h

/-- An `if` writes what its branches write. -/
private theorem vars_ofStmt_ite {c : ExprOrNondet Expression} {ts es : List Statement}
    {md : MetaData Expression} {x : CoreIdent} (h : x ∉ (Writes.ofStmt (.ite c ts es md)).vars) :
    x ∉ (Writes.union (Writes.ofStmts ts)).toList ∧
      x ∉ (Writes.union (Writes.ofStmts es)).toList := by
  rw [Writes.ofStmt] at h
  simp only [Writes.vars, mem_hunion, not_or] at h
  simpa [Std.HashSet.mem_toList] using h

/-- A command writes what it modifies or declares. -/
private theorem vars_ofStmt_cmd {c : Command} {x : CoreIdent}
    (h : x ∉ (Writes.ofStmt (.cmd c)).vars) : x ∉ Command.modifiedOrDefinedVars c := by
  rw [Writes.ofStmt] at h
  simpa [Writes.vars, Std.HashSet.mem_ofList] using h

/-- Leaving a scope keeps a variable the scope did not change. -/
private theorem projectStore_of_eq {σ σ1 : SemanticStore Expression} {x : CoreIdent}
    (h : σ1 x = σ x) : projectStore σ σ1 x = σ x := by
  unfold projectStore
  cases hσ : σ x with
  | none => simp
  | some _ => simpa [hσ] using h

/-- The writes the walk is given for a statement are its own, or none. -/
private def WOk (s : Statement) (w : Option Writes) : Prop :=
  w = none ∨ w = some (Writes.ofStmt s)

/-- The writes the walk is given for a list are its own, or none. -/
private def WsOk (ss : List Statement) (ws : Option (List Writes)) : Prop :=
  ws = none ∨ ws = some (Writes.ofStmts ss)

/-- Correct writes of a list give correct writes of its parts. -/
private theorem wsOk_cons {s : Statement} {rest : List Statement} {ws : Option (List Writes)}
    (h : WsOk (s :: rest) ws) : WOk s (splitW ws).1 ∧ WsOk rest (splitW ws).2 := by
  rcases h with rfl | rfl
  · exact ⟨.inl rfl, .inl rfl⟩
  · rw [ofStmts_cons]; exact ⟨.inr rfl, .inr rfl⟩

/-- Correct writes of a block give correct writes of its body. -/
private theorem wOk_block {l : String} {ss : List Statement} {md : MetaData Expression}
    {w : Option Writes} (h : WOk (.block l ss md) w) : WsOk ss (Writes.part w 0) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · rw [Writes.ofStmt]; exact .inr rfl

/-- Correct writes of an `if` give correct writes of its branches. -/
private theorem wOk_ite {c : ExprOrNondet Expression} {ts es : List Statement}
    {md : MetaData Expression} {w : Option Writes} (h : WOk (.ite c ts es md) w) :
    WsOk ts (Writes.part w 0) ∧ WsOk es (Writes.part w 1) := by
  rcases h with rfl | rfl
  · exact ⟨.inl rfl, .inl rfl⟩
  · rw [Writes.ofStmt]; exact ⟨.inr rfl, .inr rfl⟩

/-- With correct writes, a loop's walk forgets what its body writes. -/
private theorem wOk_loop {g : ExprOrNondet Expression} {m : Option Expression.Expr}
    {i : List (String × Expression.Expr)} {body : List Statement} {md : MetaData Expression}
    {w : Option Writes} (h : WOk (.loop g m i body md) w) :
    (Writes.part w 0).getD (Writes.ofStmts body) = Writes.ofStmts body := by
  rcases h with rfl | rfl
  · rfl
  · rw [Writes.ofStmt]; rfl

/-! ### The walk keeps facts well formed -/

mutual
/-- The walk of a statement keeps facts well formed. -/
private theorem walkS_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (fs : Facts) (s : Statement)
    (w : Option Writes) (hwf : fs.WF env.functions)
    (hok : StmtExprsOk (WalkExprOk env.functions) s) :
    (walkS env fs s w).2.1.WF env.functions ∧
      ∀ lf ∈ (walkS env fs s w).2.2, lf.2.WF env.functions := by
  match s with
  | .cmd c =>
    rw [walkS]
    exact ⟨cmdP_wf hE hwf hok, fun _ h => by cases h⟩
  | .block l ss md =>
    rw [walkS]
    simp only [StmtExprsOk] at hok
    have ih := walkSs_wf hE fs ss (Writes.part w 0) hwf hok
    have hc := closeScope_wf ss ih.1 ih.2
    rw [List.partition_eq_filter_filter]
    rw [foldl_join_snd]
    exact ⟨Facts.foldl_join_wf (fun f hf => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf; exact hc.2 p (List.mem_filter.mp hp).1) hc.1,
      fun p hp => hc.2 p (List.mem_filter.mp hp).1⟩
  | .ite c ts es md =>
    rw [walkS]
    simp only [StmtExprsOk] at hok
    have iht := walkSs_wf hE _ ts (Writes.part w 0) (condP_wf hE hwf hok.1 true) hok.2.1
    have ihe := walkSs_wf hE _ es (Writes.part w 1) (condP_wf hE hwf hok.1 false) hok.2.2
    have hct := closeScope_wf ts iht.1 iht.2
    have hce := closeScope_wf es ihe.1 ihe.2
    refine ⟨Facts.join_wf hct.1 hce.1, fun lf hlf => ?_⟩
    rcases List.mem_append.mp hlf with h | h
    · exact hct.2 lf h
    · exact hce.2 lf h
  | .loop g m invs body md =>
    rw [walkS]
    simp only [StmtExprsOk] at hok
    have hent := Facts.forget_wf hwf
      (Writes.union ((Writes.part w 0).getD (Writes.ofStmts body))).toList
    have ihb := walkSs_wf hE _ body (some ((Writes.part w 0).getD (Writes.ofStmts body)))
      (condP_wf hE hent hok.1 true) hok.2
    exact ⟨condP_wf hE hent hok.1 false, (closeScope_wf body ihb.1 ihb.2).2⟩
  | .exit l md =>
    rw [walkS]
    refine ⟨Facts.wf_unreachable _, fun lf hlf => ?_⟩
    simp only [List.mem_singleton] at hlf
    subst hlf; exact hwf
  termination_by sizeOf s

/-- The walk of a list keeps facts well formed. -/
private theorem walkSs_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (fs : Facts) (ss : List Statement)
    (ws : Option (List Writes)) (hwf : fs.WF env.functions)
    (hok : StmtsExprsOk (WalkExprOk env.functions) ss) :
    (walkSs env fs ss ws).2.1.WF env.functions ∧
      ∀ lf ∈ (walkSs env fs ss ws).2.2, lf.2.WF env.functions := by
  match ss with
  | [] => rw [walkSs]; exact ⟨hwf, fun _ h => by cases h⟩
  | s :: rest =>
    rw [walkSs]
    simp only [StmtsExprsOk] at hok
    have ih1 := walkS_wf hE fs s (splitW ws).1 hwf hok.1
    have ih2 := walkSs_wf hE _ rest (splitW ws).2 ih1.1 hok.2
    refine ⟨ih2.1, fun lf hlf => ?_⟩
    rcases List.mem_append.mp hlf with h | h
    · exact ih1.2 lf h
    · exact ih2.2 lf h
  termination_by sizeOf ss
end

/-! ### Runs of statement lists over Core's commands -/

section Runs

variable {π : String → Option Procedure} {M : Expression.Factory}

mutual
/-- A run changes only the variables its list writes or declares. -/
private theorem run_frame : ∀ {ss : List Statement} {σ : SemanticStore Expression}
    {tr : List (Event Expression)} {o : BigStep.Outcome Expression},
    BigStep.BRun M ss σ tr o →
    ∀ x, x ∉ (Writes.union (Writes.ofStmts ss)).toList → o.store x = σ x
  | _, _, _, _, .nil => fun _ _ => rfl
  | _, _, _, _, .cons_normal h1 h2 => fun x hx => by
    have ih1 := runS_frame h1
    have ih2 := run_frame h2
    obtain ⟨hx1, hx2⟩ := not_mem_union_cons hx
    exact (ih2 x hx2).trans (ih1 x hx1)
  | _, _, _, _, .cons_exit h1 => fun x hx => runS_frame h1 x (not_mem_union_cons hx).1

/-- A statement run changes only the variables the statement writes or declares. -/
private theorem runS_frame : ∀ {s : Statement} {σ : SemanticStore Expression}
    {tr : List (Event Expression)} {o : BigStep.Outcome Expression},
    BigStep.BRunS M s σ tr o →
    ∀ x, x ∉ (Writes.ofStmt s).vars → o.store x = σ x
  | _, _, _, _, .cmd h => fun x hx =>
    modifiedOrDefinedVars_frame (evalCommandE_of_evalE noProcs h) x (vars_ofStmt_cmd hx)
  | _, _, _, _, .ite_true _ h | _, _, _, _, .ite_nondet_true h => fun x hx => by
    have ih := run_frame h
    rw [BigStep.Outcome.proj_store]
    exact projectStore_of_eq (ih x (vars_ofStmt_ite hx).1)
  | _, _, _, _, .ite_false _ h | _, _, _, _, .ite_nondet_false h => fun x hx => by
    have ih := run_frame h
    rw [BigStep.Outcome.proj_store]
    exact projectStore_of_eq (ih x (vars_ofStmt_ite hx).2)
  | _, _, _, _, .block h => fun x hx => by
    have ih := run_frame h
    rw [BigStep.Outcome.block_store]
    exact projectStore_of_eq (ih x (vars_ofStmt_block hx))
  | _, _, _, _, .exit => fun _ _ => rfl
  | _, _, _, _, .loop_exit _ => fun _ _ => rfl
  | _, _, _, _, .loop_iter _ h1 h2 => fun x hx => by
    have ih1 := run_frame h1
    have ih2 := runS_frame h2
    exact (ih2 x hx).trans (projectStore_of_eq (ih1 x (vars_ofStmt_loop hx)))
  | _, _, _, _, .loop_break _ h => fun x hx => by
    have ih := run_frame h
    exact projectStore_of_eq (ih x (vars_ofStmt_loop hx))
end

/-- Leaving a scope keeps the store typed by a typing of the scope's start. -/
private theorem typing_proj {σ σ1 : SemanticStore Expression} {Γ : VarTyping Expression}
    (hσ : StoreHasTyping M σ Γ) (h1 : StoreHasTyping M σ1 Γ) :
    StoreHasTyping M (projectStore σ σ1) Γ := fun x ty hx => by
  obtain ⟨v, hv, _⟩ := hσ x ty hx
  simp only [projectStore, hv, Option.isSome_some, ite_true]
  exact h1 x ty hx

mutual
/-- A run keeps the store typed by a typing of its start. -/
private theorem run_typed : ∀ {ss : List Statement} {σ : SemanticStore Expression}
    {tr : List (Event Expression)} {o : BigStep.Outcome Expression},
    BigStep.BRun M ss σ tr o →
    ∀ {Γ : VarTyping Expression}, StoreHasTyping M σ Γ → StoreHasTyping M o.store Γ
  | _, _, _, _, .nil => fun h => h
  | _, _, _, _, .cons_normal h1 h2 => fun h => run_typed h2 (runS_typed h1 h)
  | _, _, _, _, .cons_exit h1 => fun h => runS_typed h1 h

/-- A statement run keeps the store typed by a typing of its start. -/
private theorem runS_typed : ∀ {s : Statement} {σ : SemanticStore Expression}
    {tr : List (Event Expression)} {o : BigStep.Outcome Expression},
    BigStep.BRunS M s σ tr o →
    ∀ {Γ : VarTyping Expression}, StoreHasTyping M σ Γ → StoreHasTyping M o.store Γ
  | _, _, _, _, .cmd h => fun hσ x ty hx =>
    evalCommandE_preserves_typedAt noProcs (evalCommandE_of_evalE noProcs h) (hσ x ty hx)
  | _, _, _, _, .ite_true _ h | _, _, _, _, .ite_nondet_true h
  | _, _, _, _, .ite_false _ h | _, _, _, _, .ite_nondet_false h => fun hσ => by
    rw [BigStep.Outcome.proj_store]; exact typing_proj hσ (run_typed h hσ)
  | _, _, _, _, .block h => fun hσ => by
    rw [BigStep.Outcome.block_store]; exact typing_proj hσ (run_typed h hσ)
  | _, _, _, _, .exit => fun h => h
  | _, _, _, _, .loop_exit _ => fun h => h
  | _, _, _, _, .loop_iter _ h1 h2 => fun hσ => runS_typed h2 (typing_proj hσ (run_typed h1 hσ))
  | _, _, _, _, .loop_break _ h => fun hσ => typing_proj hσ (run_typed h hσ)
end

/-- A statement that ends normally keeps the store typed by a typing of its start extended with
    the variable it declares. -/
private theorem runS_typed_extend {s : Statement} {σ σ1 : SemanticStore Expression}
    {tr : List (Event Expression)} (h : BigStep.BRunS M s σ tr (.normal σ1))
    {Γ : VarTyping Expression} (hσ : StoreHasTyping M σ Γ) :
    StoreHasTyping M σ1 (Γ.extend (Stmt.typedDefinedVars s)) := by
  by_cases hinit : ∃ x ty e md, s = .cmd (.cmd (.init x ty e md))
  · obtain ⟨x, ty, e, md, rfl⟩ := hinit
    cases h with
    | cmd h =>
      simp only [Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars,
        CmdExt.typedDefinedVars, Cmd.typedDefinedVars]
      rw [VarTyping.extend_singleton]
      exact Imperative.EvalCmdE.init_storeHasTyping h hσ
  · have hnil : Stmt.typedDefinedVars s = [] := by
      match s with
      | .cmd (.cmd (.init x ty e md)) => exact absurd ⟨x, ty, e, md, rfl⟩ hinit
      | .cmd (.cmd (.set ..)) | .cmd (.cmd (.assert ..)) | .cmd (.cmd (.check ..))
      | .cmd (.cmd (.assume ..)) | .cmd (.cmd (.cover ..)) | .cmd (.call ..) | .block .. | .ite ..
      | .loop .. | .exit .. => rfl
    rw [hnil, VarTyping.extend_nil]
    exact runS_typed h hσ

/-- The statement `s` does not declare `x` at its top level. -/
private def NoInit (x : CoreIdent) (s : Statement) : Prop :=
  ∀ y ty e md, s = .cmd (.cmd (.init y ty e md)) → y ≠ x

/-- A variable a list does not declare at its top level is not declared by its first
    statement or the rest. -/
private theorem scopeVars_cons {x : CoreIdent} {s : Statement} {rest : List Statement}
    (h : x ∉ scopeVars (s :: rest)) : NoInit x s ∧ x ∉ scopeVars rest := by
  refine ⟨fun y ty e md hs hyx => ?_, fun h' => h ?_⟩
  · subst hs hyx; exact h (by simp [scopeVars])
  · simp only [scopeVars, List.filterMap_cons]
    split <;> simp_all [scopeVars]

/-- A command leaves an unbound variable unbound unless it declares it. -/
private theorem evalCommandE_undef {σ σ' : SemanticStore Expression} {c : Command}
    {evs : List (Event Expression)} (h : EvalCommandE π M σ c σ' evs) {x : CoreIdent}
    (hx : σ x = none) (hn : NoInit x (.cmd c)) : σ' x = none := by
  cases h with
  | cmd_sem h =>
    cases h with
    | eval_init _ hinit _ _ | eval_init_unconstrained hinit _ _ =>
      obtain ⟨_, _, hfr⟩ := hinit
      rw [hfr x (hn _ _ _ _ rfl)]; exact hx
    | eval_set _ hup _ _ | eval_set_nondet hup _ _ =>
      obtain ⟨h0, _, hfr⟩ := hup
      rw [hfr x (fun h => by subst h; simp_all)]; exact hx
    | eval_assert | eval_check | eval_assume | eval_cover => exact hx
  | call_sem _ _ _ _ hexit | call_abstract_sem _ _ _ _ hexit =>
    obtain ⟨_, _, _, hupd, _⟩ := hexit
    exact UpdateStates_preserves_none hupd hx

/-- Leaving a scope unbinds what was unbound before it. -/
private theorem projectStore_none {σ σ1 : SemanticStore Expression} {x : CoreIdent}
    (hx : σ x = none) : projectStore σ σ1 x = none := by
  simp [projectStore, hx]

mutual
/-- A run leaves unbound a variable that is unbound at its start and that the list does not
    declare at its top level: declarations in nested scopes end with them. -/
private theorem run_undef : ∀ {ss : List Statement} {σ : SemanticStore Expression}
    {tr : List (Event Expression)} {o : BigStep.Outcome Expression},
    BigStep.BRun M ss σ tr o →
    ∀ x, σ x = none → x ∉ scopeVars ss → o.store x = none
  | _, _, _, _, .nil => fun _ h _ => h
  | _, _, _, _, .cons_normal h1 h2 => fun x hx hs => by
    have ih1 := runS_undef h1
    have ih2 := run_undef h2
    obtain ⟨hs1, hs2⟩ := scopeVars_cons hs
    exact ih2 x (ih1 x hx hs1) hs2
  | _, _, _, _, .cons_exit h1 => fun x hx hs => runS_undef h1 x hx (scopeVars_cons hs).1

/-- A statement run leaves unbound a variable that is unbound at its start and that the
    statement does not declare at its top level. -/
private theorem runS_undef : ∀ {s : Statement} {σ : SemanticStore Expression}
    {tr : List (Event Expression)} {o : BigStep.Outcome Expression},
    BigStep.BRunS M s σ tr o →
    ∀ x, σ x = none → NoInit x s → o.store x = none
  | _, _, _, _, .cmd h => fun _ hx hn => evalCommandE_undef (evalCommandE_of_evalE noProcs h) hx hn
  | _, _, _, _, .ite_true _ _ | _, _, _, _, .ite_nondet_true _
  | _, _, _, _, .ite_false _ _ | _, _, _, _, .ite_nondet_false _ => fun _ hx _ => by
    rw [BigStep.Outcome.proj_store]; exact projectStore_none hx
  | _, _, _, _, .block _ => fun _ hx _ => by
    rw [BigStep.Outcome.block_store]; exact projectStore_none hx
  | _, _, _, _, .exit => fun _ hx _ => hx
  | _, _, _, _, .loop_exit _ => fun _ hx _ => hx
  | _, _, _, _, .loop_iter _ _ h2 => fun x hx hn => by
    have ih2 := runS_undef h2
    exact ih2 x (projectStore_none hx) hn
  | _, _, _, _, .loop_break _ _ => fun _ hx _ => projectStore_none hx
end

/-! ### Typed goals have values -/

/-- The last of two traces that end alike ends like them. -/
private theorem append_eq_concat {α : Type _} {a b pre : List α} {x : α} (hb : b ≠ [])
    (h : a ++ b = pre ++ [x]) : ∃ pre', b = pre' ++ [x] := by
  obtain ⟨b', y, rfl⟩ := (List.eq_nil_or_concat b).resolve_left hb
  have hy : y = x := by simpa using congrArg List.getLast? h
  exact ⟨b', by rw [List.concat_eq_append, hy]⟩

mutual
/-- A reach of a list from a store typed by `Γ`, whose annotations agree with `Γ` and whose
    goals are typed, that ends with an assertion or a check-only assertion ends with one whose
    goal has a value. -/
private theorem breach_goal : ∀ {ss : List Statement} {σ : SemanticStore Expression}
    {tr : List (Event Expression)}, BigStep.BReach M ss σ tr →
    ∀ {Γ : VarTyping Expression}, StoreHasTyping M σ Γ → Block.fvarTypesWellAnnotated Γ ss →
      CmdsOk CmdGoalTyped ss → ∀ pre a, (tr = pre ++ [.assert a] ∨ tr = pre ++ [.check a]) →
        ∃ v, Expression.eval a.factory a.store a.expr = some v
  | _, _, _, .here h => fun hσ hann hty => breachS_goal h hσ hann.1 hty.1
  | _, _, _, .later h1 h2 => fun hσ hann hty pre a he => by
    rcases he with he | he
    · obtain ⟨pre', he'⟩ := append_eq_concat (BigStep.breach_ne_nil h2) he
      exact breach_goal h2 (runS_typed_extend h1 hσ) hann.2 hty.2 pre' a (.inl he')
    · obtain ⟨pre', he'⟩ := append_eq_concat (BigStep.breach_ne_nil h2) he
      exact breach_goal h2 (runS_typed_extend h1 hσ) hann.2 hty.2 pre' a (.inr he')

/-- A reach of a statement from a store typed by `Γ`, whose annotations agree with `Γ` and
    whose goals are typed, that ends with an assertion or a check-only assertion ends with one
    whose goal has a value. -/
private theorem breachS_goal : ∀ {s : Statement} {σ : SemanticStore Expression}
    {tr : List (Event Expression)}, BigStep.BReachS M s σ tr →
    ∀ {Γ : VarTyping Expression}, StoreHasTyping M σ Γ → Stmt.fvarTypesWellAnnotated Γ s →
      StmtCmdsOk CmdGoalTyped s → ∀ pre a, (tr = pre ++ [.assert a] ∨ tr = pre ++ [.check a]) →
        ∃ v, Expression.eval a.factory a.store a.expr = some v
  | _, _, _, .cmd h _ => fun hσ hann hty pre a he => by
    rename_i c _ _
    rcases c with (c | ⟨n, tys, args, md⟩)
    · change EvalCmdE _ _ _ _ _ _ at h
      cases h with
      | eval_assert =>
        exfalso
        rcases he with he | he <;> (have := congrArg List.getLast? he; simp at this)
      | eval_check =>
        cases pre with
        | cons _ _ => simp at he
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Event.check.injEq, reduceCtorEq,
            and_true, false_or] at he
          subst he
          simp only [Stmt.fvarTypesWellAnnotated, HasTypedVarsImp.typedReadVars,
            CmdExt.typedReadVars, Cmd.getTypedVars] at hann
          obtain ⟨ty, hte⟩ := hty
          obtain ⟨v, hv, -⟩ := Core.eval_of_annotates M _ _ _ ty hσ hann hte
          exact ⟨v, hv⟩
      | _ => cases pre <;> simp at he
    · exact absurd h id
  | _, _, _, .ite_true _ h | _, _, _, .ite_false _ h => fun hσ hann hty => by
    first
    | exact breach_goal h hσ hann.2.1 hty.1
    | exact breach_goal h hσ hann.2.2 hty.2
  | _, _, _, .ite_nondet_true h => fun hσ hann hty => breach_goal h hσ hann.2.1 hty.1
  | _, _, _, .ite_nondet_false h => fun hσ hann hty => breach_goal h hσ hann.2.2 hty.2
  | _, _, _, .block h => fun hσ hann hty => breach_goal h hσ hann hty
  | _, _, _, .loop_here _ h => fun hσ hann hty => breach_goal h hσ hann.2.2.2 hty
  | _, _, _, .loop_later _ h1 h2 => fun hσ hann hty pre a he => by
    rcases he with he | he
    · obtain ⟨pre', he'⟩ := append_eq_concat (BigStep.breachS_ne_nil h2) he
      exact breachS_goal h2 (typing_proj hσ (run_typed h1 hσ)) hann hty pre' a (.inl he')
    · obtain ⟨pre', he'⟩ := append_eq_concat (BigStep.breachS_ne_nil h2) he
      exact breachS_goal h2 (typing_proj hσ (run_typed h1 hσ)) hann hty pre' a (.inr he')
end

/-- The last two of two traces that end alike, after a nonempty second one: they end the second,
    or the second is the last alone and the first ends with the one before it. -/
private theorem append_eq_concat2 {α : Type _} {a b pre : List α} {x y : α} (hb : b ≠ [])
    (h : a ++ b = pre ++ [x, y]) : (∃ pre', b = pre' ++ [x, y]) ∨ (b = [y] ∧ a = pre ++ [x]) := by
  obtain ⟨b', z, rfl⟩ := (List.eq_nil_or_concat b).resolve_left hb
  obtain ⟨h1, h2⟩ := List.append_inj' (s₁ := a ++ b') (t₁ := [z]) (s₂ := pre ++ [x]) (t₂ := [y])
    (by simpa using h) rfl
  obtain rfl : z = y := by simpa using h2
  by_cases hb' : b' = []
  · subst hb'; exact .inr ⟨rfl, by simpa using h1⟩
  · obtain ⟨pre', h'⟩ := append_eq_concat hb' h1
    exact .inl ⟨pre', by simp [h']⟩

mutual
/-- A reach of a list from a store typed by `Γ`, whose annotations agree with `Γ` and whose
    goals are typed, that ends with a check and then the assumption of the same condition, ends
    with one whose goal has a value: the step of an `assert`, or a check whose run ends there. -/
private theorem breach_goal2 : ∀ {ss : List Statement} {σ : SemanticStore Expression}
    {tr : List (Event Expression)}, BigStep.BReach M ss σ tr →
    ∀ {Γ : VarTyping Expression}, StoreHasTyping M σ Γ → Block.fvarTypesWellAnnotated Γ ss →
      CmdsOk CmdGoalTyped ss → ∀ pre a, tr = pre ++ [.check a, .assume a] →
        ∃ v, Expression.eval a.factory a.store a.expr = some v
  | _, _, _, .here h => fun hσ hann hty => breachS_goal2 h hσ hann.1 hty.1
  | _, _, _, .later h1 h2 => fun hσ hann hty pre a he => by
    rcases append_eq_concat2 (BigStep.breach_ne_nil h2) he with ⟨pre', he'⟩ | ⟨-, he'⟩
    · exact breach_goal2 h2 (runS_typed_extend h1 hσ) hann.2 hty.2 pre' a he'
    · exact breachS_goal (BigStep.brunS_breach h1 (by simp [he'])) hσ hann.1 hty.1 pre a
        (.inr he')

/-- A reach of a statement from a store typed by `Γ`, whose annotations agree with `Γ` and
    whose goals are typed, that ends with a check and then the assumption of the same condition,
    ends with one whose goal has a value. -/
private theorem breachS_goal2 : ∀ {s : Statement} {σ : SemanticStore Expression}
    {tr : List (Event Expression)}, BigStep.BReachS M s σ tr →
    ∀ {Γ : VarTyping Expression}, StoreHasTyping M σ Γ → Stmt.fvarTypesWellAnnotated Γ s →
      StmtCmdsOk CmdGoalTyped s → ∀ pre a, tr = pre ++ [.check a, .assume a] →
        ∃ v, Expression.eval a.factory a.store a.expr = some v
  | _, _, _, .cmd h _ => fun hσ hann hty pre a he => by
    rename_i c _ _
    rcases c with (c | ⟨n, tys, args, md⟩)
    · change EvalCmdE _ _ _ _ _ _ at h
      cases h with
      | eval_assert =>
        cases pre with
        | cons _ pre => cases pre <;> simp at he
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Event.check.injEq, Event.assume.injEq,
            and_true] at he
          obtain ⟨rfl, -⟩ := he
          simp only [Stmt.fvarTypesWellAnnotated, HasTypedVarsImp.typedReadVars,
            CmdExt.typedReadVars, Cmd.getTypedVars] at hann
          obtain ⟨ty, hte⟩ := hty
          obtain ⟨v, hv, -⟩ := Core.eval_of_annotates M _ _ _ ty hσ hann hte
          exact ⟨v, hv⟩
      | _ => have := congrArg List.length he; simp at this <;> omega
    · exact absurd h id
  | _, _, _, .ite_true _ h | _, _, _, .ite_false _ h => fun hσ hann hty => by
    first
    | exact breach_goal2 h hσ hann.2.1 hty.1
    | exact breach_goal2 h hσ hann.2.2 hty.2
  | _, _, _, .ite_nondet_true h => fun hσ hann hty => breach_goal2 h hσ hann.2.1 hty.1
  | _, _, _, .ite_nondet_false h => fun hσ hann hty => breach_goal2 h hσ hann.2.2 hty.2
  | _, _, _, .block h => fun hσ hann hty => breach_goal2 h hσ hann hty
  | _, _, _, .loop_here _ h => fun hσ hann hty => breach_goal2 h hσ hann.2.2.2 hty
  | _, _, _, .loop_later _ h1 h2 => fun hσ hann hty pre a he => by
    rcases append_eq_concat2 (BigStep.breachS_ne_nil h2) he with ⟨pre', he'⟩ | ⟨-, he'⟩
    · exact breachS_goal2 h2 (typing_proj hσ (run_typed h1 hσ)) hann hty pre' a he'
    · exact breach_goal (BigStep.brun_breach h1 (by simp [he'])) hσ hann.2.2.2 hty pre a
        (.inr he')
end

end Runs

/-- **The typed goals of a call-free list have values** wherever a run reaches them: from an
    entry whose store is typed by a typing that the list's annotations agree with, every
    assertion and check-only assertion on a trace of the list has a goal with a value, whether
    or not the assumptions before it hold. A goal is a typed expression over variables the store
    holds values of the right types for, and such an expression evaluates. -/
theorem assertHasValues_of_typed (π : String → Option Procedure) {ss : Statements}
    (hnc : Statements.noCalls ss = true) (hty : GoalsTyped ss) {ρ : Imperative.Env Expression}
    (hΓ : ∃ Γ, StoreHasTyping ρ.factory ρ.store Γ ∧ Block.fvarTypesWellAnnotated Γ ss)
    (aid : AssertId Expression) {cfg} {tr : List (Event Expression)}
    (h : CoreStepStarE π (.stmts ss ρ) tr cfg) : AssertHasValues aid tr := by
  intro pre a post htr _ _ _
  obtain ⟨Γ, hσ, hann⟩ := hΓ
  have h' : StepStmtStarE Expression BigStep.EvalE
      (.stmts ss { store := ρ.store, factory := ρ.factory }) tr cfg :=
    Core.Logic.star_evalE (π := π) h hnc
  obtain ⟨e, he, htr⟩ : ∃ e, (e = .assert a ∨ e = .check a) ∧ tr = pre ++ e :: post := by
    rcases htr with htr | htr
    · exact ⟨_, .inl rfl, htr⟩
    · exact ⟨_, .inr rfl, htr⟩
  obtain ⟨_, post', hp, hpost⟩ := BigStep.star_prefix h' htr
  rcases hpost with rfl | ⟨a', rfl, rfl⟩
  · exact breach_goal (BigStep.star_breach hp (by simp)) hσ hann hty pre a
      (by rcases he with rfl | rfl <;> simp)
  · obtain rfl : a' = a := by rcases he with he | he <;> simp_all
    exact breach_goal2 (BigStep.star_breach hp (by simp)) hσ hann hty pre _ rfl

/-! ### The walk's results -/

/-- **The walk changes only goals**, each to `true`. -/
theorem stepStmts_goalsReplaced (env : Env Theories) (fs : Facts) (ss : Statements)
    (ws : Option (List Writes)) (live : Bool) (c : Counts) :
    StmtsGoalsReplaced ss ((stepStmts env fs ss ws live).run c).1.1 := by
  rw [stepStmts_run_stmts]
  exact walkSs_goalsReplaced env fs ss ws

/-- The statement list the phase writes for the body `ss` from the facts `fs`: the walk, with
    the engine off when the expressions of `ss` are too large (`Env.forExprs`). What the walk
    counts does not change it. -/
@[expose] def walkStmts (env : Env Theories) (fs : Facts) (ss : Statements) : Statements :=
  ((stepStmts (env.forExprs (stmtsExprs ss)) fs ss none false).run {}).1.1

/-- Turning the engine off for a large body keeps the function table. -/
theorem Env.forExprs_functions (env : Env Theories) (es : List Expression.Expr) :
    (env.forExprs es).functions = env.functions := by
  unfold Env.forExprs; split <;> rfl

/-- Turning the engine off for a large body keeps it sound: a disabled engine assumes nothing
    of the model. -/
theorem Env.Sound.forExprs {env : Env Theories} {tc : TyConstrInterp} {op : OpInterp tc}
    (h : env.Sound tc op) (es : List Expression.Expr) : (env.forExprs es).Sound tc op := by
  unfold Env.forExprs; split
  · exact ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
  · exact h

/-- The environment `envForExprs` gives is `Env.forExprs`, from any counts. -/
theorem envForExprs_run_fst (env : Env Theories) (es : List Expression.Expr) (k : Counts) :
    ((envForExprs env es).run k).1 = env.forExprs es := by
  unfold envForExprs Env.forExprs; split <;> rfl

/-- What the walk writes does not depend on the counts it starts from. -/
theorem stepStmts_run_fst (env : Env Theories) (fs : Facts) (ss : Statements)
    (ws : Option (List Writes)) (live : Bool) (c c' : Counts) :
    ((stepStmts env fs ss ws live).run c).1 = ((stepStmts env fs ss ws live).run c').1 := by
  rw [stepStmts_run_fst', stepStmts_run_fst']

/-! ## Traces -/

/-- **The runs of `ss'` from `ρ` correspond to those of `ss`, both ways**, over Core's event
    semantics: every prefix of a run of one has a prefix of a run of the other whose trace
    corresponds to it, event for event, up to the first assumption that fails (`EvRel`: equal
    assumptions, and assertions and covers that agree except for their goals, the goal of the
    rewritten list having the value of the original's wherever the original has one), and
    every run of one to its end or to an exit has a run of the other ending the same way in
    the same environment. -/
structure TracesCorrespond (π : String → Option Procedure) (ss ss' : Statements)
    (ρ : Imperative.Env Expression) : Prop where
  fwd : ∀ cfg tr, CoreStepStarE π (.stmts ss ρ) tr cfg →
    ∃ cfg' tr', CoreStepStarE π (.stmts ss' ρ) tr' cfg' ∧ UpToFailedAssume EvRel tr tr'
  fwdTerminal : ∀ ρ' tr, CoreStepStarE π (.stmts ss ρ) tr (.terminal ρ') →
    ∃ tr', CoreStepStarE π (.stmts ss' ρ) tr' (.terminal ρ') ∧ UpToFailedAssume EvRel tr tr'
  fwdExiting : ∀ l ρ' tr, CoreStepStarE π (.stmts ss ρ) tr (.exiting l ρ') →
    ∃ tr', CoreStepStarE π (.stmts ss' ρ) tr' (.exiting l ρ') ∧ UpToFailedAssume EvRel tr tr'
  bwd : ∀ cfg tr, CoreStepStarE π (.stmts ss' ρ) tr cfg →
    ∃ cfg' tr', CoreStepStarE π (.stmts ss ρ) tr' cfg' ∧
      UpToFailedAssume (fun e' e => EvRel e e') tr tr'
  bwdTerminal : ∀ ρ' tr, CoreStepStarE π (.stmts ss' ρ) tr (.terminal ρ') →
    ∃ tr', CoreStepStarE π (.stmts ss ρ) tr' (.terminal ρ') ∧
      UpToFailedAssume (fun e' e => EvRel e e') tr tr'
  bwdExiting : ∀ l ρ' tr, CoreStepStarE π (.stmts ss' ρ) tr (.exiting l ρ') →
    ∃ tr', CoreStepStarE π (.stmts ss ρ) tr' (.exiting l ρ') ∧
      UpToFailedAssume (fun e' e => EvRel e e') tr tr'

/-! ### Traces up to a failed assumption -/

/-- An event corresponds to itself. -/
theorem evRel_refl : ∀ e : Event Expression, EvRel e e
  | .assume _ => rfl
  | .assert _ | .check _ | .cover _ => ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

/-- Two events agree except, perhaps, for the goal of an assertion or a check-only assertion,
    which the second has replaced by `true`. -/
private def EvAgree (e e' : Event Expression) : Prop :=
  e = e' ∨ ∃ a, (e = .assert a ∧ e' = .assert { a with expr := (.true valueLoc) }) ∨
    (e = .check a ∧ e' = .check { a with expr := (.true valueLoc) })

/-- Traces that agree except for goals have the same assumptions. -/
private theorem assumeOk_of_agree {a b : List (Event Expression)} (h : List.Rel₂ EvAgree a b) :
    AssumeOk b → AssumeOk a := by
  intro hb c hc
  induction h with
  | nil => cases hc
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · rcases hxy with rfl | ⟨a, ⟨ha, -⟩ | ⟨ha, -⟩⟩
      · exact hb _ List.mem_cons_self
      · cases ha
      · cases ha
    · exact ih (fun c h => hb c (List.mem_cons_of_mem _ h)) hc

/-- Traces that agree except for goals and correspond one way correspond the other way. -/
private theorem upTo_flip {a b : List (Event Expression)} (hu : UpToFailedAssume EvRel a b)
    (hag : List.Rel₂ EvAgree a b) : UpToFailedAssume (fun e' e => EvRel e e') b a := fun n hA =>
  List.Rel₂.flip (hu n (assumeOk_of_agree (List.Rel₂.take hag n) hA))

/-! ### Paired runs of a list and of its walk -/

/-- A step of a command of a list paired with a step of the command at its place in the list's
    walk: the two are the same command, taking the same step, or an `assert` or a `check` and
    the same command with the goal `true`. -/
private def WalkPC : BigStep.PairedCmdRel Expression :=
  fun F σ c c' σ' evs evs' =>
    (c' = c ∧ evs' = evs ∧ BigStep.EvalE F σ c σ' evs) ∨
    (∃ l e md, c = .cmd (.check l e md) ∧ c' = .cmd (.check l (.true valueLoc) md) ∧ σ' = σ ∧
      evs = [.check { factory := F, store := σ, label := l, expr := e, metadata := md }] ∧
      evs' = [.check
        { factory := F, store := σ, label := l, expr := (.true valueLoc), metadata := md }])

section Paired

/-- A `check` steps under `EvalE`, emitting its check. -/
private theorem evalE_check {F : Expression.Factory} {σ : SemanticStore Expression} {l : String}
    {e : Expression.Expr} {md : MetaData Expression} :
    BigStep.EvalE F σ (.cmd (.check l e md)) σ
      [.check { factory := F, store := σ, label := l, expr := e, metadata := md }] :=
  EvalCmdE.eval_check

/-- A paired step steps the first command. -/
private theorem walkPC_left {F : Expression.Factory} {σ σ' : SemanticStore Expression}
    {c c' : Command} {evs evs' : List (Event Expression)} :
    WalkPC F σ c c' σ' evs evs' → BigStep.EvalE F σ c σ' evs := by
  rintro (⟨_, _, h⟩ | ⟨_, _, _, rfl, _, rfl, rfl, _⟩)
  · exact h
  · exact evalE_check

/-- A paired step steps the second command. -/
private theorem walkPC_right {F : Expression.Factory} {σ σ' : SemanticStore Expression}
    {c c' : Command} {evs evs' : List (Event Expression)} :
    WalkPC F σ c c' σ' evs evs' → BigStep.EvalE F σ c' σ' evs' := by
  rintro (⟨rfl, rfl, h⟩ | ⟨_, _, _, _, rfl, rfl, _, rfl⟩)
  · exact h
  · exact evalE_check

/-- A step of a command pairs with a step of the command with its goal replaced. -/
private theorem walkPC_of_left {F : Expression.Factory} {σ σ' : SemanticStore Expression}
    {c c' : Command} {evs : List (Event Expression)} (hc : CmdGoalReplaced c c')
    (h : BigStep.EvalE F σ c σ' evs) : ∃ evs', WalkPC F σ c c' σ' evs evs' := by
  cases hc with
  | same => exact ⟨evs, .inl ⟨rfl, rfl, h⟩⟩
  | check =>
    change EvalCmdE _ _ _ _ _ _ at h
    cases h; exact ⟨_, .inr ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A step of a command with its goal replaced pairs with a step of the command. -/
private theorem walkPC_of_right {F : Expression.Factory} {σ σ' : SemanticStore Expression}
    {c c' : Command} {evs' : List (Event Expression)} (hc : CmdGoalReplaced c c')
    (h : BigStep.EvalE F σ c' σ' evs') : ∃ evs, WalkPC F σ c c' σ' evs evs' := by
  cases hc with
  | same => exact ⟨evs', .inl ⟨rfl, rfl, h⟩⟩
  | check =>
    change EvalCmdE _ _ _ _ _ _ at h
    cases h; exact ⟨_, .inr ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The events of a paired step agree except for goals. -/
private theorem walkPC_agree {F : Expression.Factory} {σ σ' : SemanticStore Expression}
    {c c' : Command} {evs evs' : List (Event Expression)} :
    WalkPC F σ c c' σ' evs evs' → List.Rel₂ EvAgree evs evs' := by
  rintro (⟨_, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩)
  · exact List.Rel₂.refl (fun _ => .inl rfl) _
  · exact .cons (.inr ⟨_, .inr ⟨rfl, rfl⟩⟩) .nil

/-- The traces of a paired run agree except for goals. -/
private theorem prun_agree {F : Expression.Factory} {ss ss' : List Statement}
    {σ : SemanticStore Expression} {evs evs' : List (Event Expression)}
    {o : BigStep.Outcome Expression} (h : BigStep.PRun WalkPC F ss ss' σ evs evs' o) :
    List.Rel₂ EvAgree evs evs' :=
  BigStep.PRun.rel₂ (fun _ _ _ _ _ _ h => walkPC_agree h) h

/-- The traces of a paired statement run have the same length. -/
private theorem prunS_length {F : Expression.Factory} {s s' : Statement}
    {σ : SemanticStore Expression} {evs evs' : List (Event Expression)}
    {o : BigStep.Outcome Expression} (h : BigStep.PRunS WalkPC F s s' σ evs evs' o) :
    evs.length = evs'.length :=
  (BigStep.PRunS.rel₂ (fun _ _ _ _ _ _ h => walkPC_agree h) h).length_eq

/-- The traces of a paired run have the same length. -/
private theorem prun_length {F : Expression.Factory} {ss ss' : List Statement}
    {σ : SemanticStore Expression} {evs evs' : List (Event Expression)}
    {o : BigStep.Outcome Expression} (h : BigStep.PRun WalkPC F ss ss' σ evs evs' o) :
    evs.length = evs'.length :=
  (prun_agree h).length_eq

/-- A paired step emits events on the second side when it does on the first. -/
private theorem walkPC_ne {F : Expression.Factory} {σ σ' : SemanticStore Expression}
    {c c' : Command} {evs evs' : List (Event Expression)}
    (h : WalkPC F σ c c' σ' evs evs') : evs ≠ [] → evs' ≠ [] := by
  have hl := (walkPC_agree h).length_eq
  intro hne he; subst he; exact hne (List.eq_nil_of_length_eq_zero (by simpa using hl))

/-- A paired step emits events on the first side when it does on the second. -/
private theorem walkPC_ne' {F : Expression.Factory} {σ σ' : SemanticStore Expression}
    {c c' : Command} {evs evs' : List (Event Expression)}
    (h : WalkPC F σ c c' σ' evs evs') : evs' ≠ [] → evs ≠ [] := by
  have hl := (walkPC_agree h).length_eq
  intro hne he; subst he; exact hne (List.eq_nil_of_length_eq_zero (by simpa using hl.symm))

end Paired

/-! ### The facts the walk carries hold along a run -/

/-- The facts after a run hold where it ends: those at the end of the list where it ends
    normally, and those at an exit to the label it exits to. -/
private def OutHolds (M : Expression.Factory) : BigStep.Outcome Expression → Facts → Exits → Prop
  | .normal σ, fs, _ => fs.Holds M σ
  | .exit l σ, _, xs => ∃ f, (l, f) ∈ xs ∧ f.Holds M σ

/-- More exits keep what holds where a run ends. -/
private theorem OutHolds.mono {M : Expression.Factory} {o : BigStep.Outcome Expression}
    {fs : Facts} {xs ys : Exits} (h : ∀ p ∈ xs, p ∈ ys) :
    OutHolds M o fs xs → OutHolds M o fs ys := by
  cases o with
  | normal => exact id
  | exit l σ => exact fun ⟨f, hf, hh⟩ => ⟨f, h _ hf, hh⟩

/-- What holds where the first branch ends holds of the join. -/
private theorem OutHolds.join_left {M : Expression.Factory} {o : BigStep.Outcome Expression}
    {f g : Facts} {xs ys : Exits} : OutHolds M o f xs → OutHolds M o (f.join g) (xs ++ ys) := by
  cases o with
  | normal => exact fun h => Facts.join_sound (.inl h)
  | exit l σ => exact fun ⟨f, hf, hh⟩ => ⟨f, List.mem_append_left _ hf, hh⟩

/-- What holds where the second branch ends holds of the join. -/
private theorem OutHolds.join_right {M : Expression.Factory} {o : BigStep.Outcome Expression}
    {f g : Facts} {xs ys : Exits} : OutHolds M o g ys → OutHolds M o (f.join g) (xs ++ ys) := by
  cases o with
  | normal => exact fun h => Facts.join_sound (.inr h)
  | exit l σ => exact fun ⟨f, hf, hh⟩ => ⟨f, List.mem_append_right _ hf, hh⟩

/-- Leaving the scope of a list keeps what holds at its end and its exits, the facts that
    mention a variable it declares forgotten. -/
private theorem closeScope_holds {M : Expression.Factory} {o : BigStep.Outcome Expression}
    {ss : List Statement} {r : List Statement × Facts × Exits} {σp : SemanticStore Expression}
    (h : OutHolds M o r.2.1 r.2.2)
    (hund : ∀ x, σp x = none → x ∉ scopeVars ss → o.store x = none) :
    OutHolds M (o.proj σp) (closeScope ss true r).2.1 (closeScope ss true r).2.2 := by
  rw [closeScope_eq]
  have hag : ∀ x, x ∉ scopeVars ss → projectStore σp o.store x = o.store x := by
    intro x hx
    cases hσ : σp x with
    | none => rw [projectStore_none hσ, hund x hσ hx]
    | some _ => simp [projectStore, hσ]
  cases o with
  | normal σ1 => exact Facts.forget_sound h _ hag
  | exit l σ1 =>
    obtain ⟨f, hf, hh⟩ := h
    exact ⟨f.forget (scopeVars ss), List.mem_map.mpr ⟨(l, f), hf, rfl⟩,
      Facts.forget_sound hh _ hag⟩

/-- What holds at the end of a block's body and at its exits gives what holds after the
    block: the join of the end and of the exits that target it, and the other exits. -/
private theorem OutHolds.block {M : Expression.Factory} {o : BigStep.Outcome Expression}
    {l : String} {σp : SemanticStore Expression} {f : Facts} {xs : Exits}
    (h : OutHolds M (o.proj σp) f xs) :
    OutHolds M (o.block l σp) ((xs.partition (·.1 == l)).1.foldl (fun acc e => acc.join e.2) f)
      (xs.partition (·.1 == l)).2 := by
  rw [List.partition_eq_filter_filter, foldl_join_snd]
  cases o with
  | normal σ1 => exact Facts.foldl_join_sound_init _ h
  | exit l' σ1 =>
    obtain ⟨g, hg, hh⟩ := h
    simp only [BigStep.Outcome.block]
    split
    · rename_i hl
      subst hl
      refine Facts.foldl_join_sound
        (List.mem_map_of_mem (f := (·.2)) (List.mem_filter.mpr ⟨hg, ?_⟩)) hh _
      simp
    · rename_i hl
      exact ⟨g, List.mem_filter.mpr ⟨hg, by simpa using hl⟩, hh⟩

/-- The variables a loop's body writes, which its iterations may change; none for another
    statement. -/
private def loopW : Statement → List CoreIdent
  | .loop _ _ _ body _ => (Writes.union (Writes.ofStmts body)).toList
  | _ => []

/-- Facts that hold in a store agreeing everywhere with the current one hold in it. -/
private theorem pre_holds {M : Expression.Factory} {G : Prop} {fs : Facts}
    {σ : SemanticStore Expression}
    (h : G → ∃ σ0, fs.Holds M σ0 ∧ ∀ x, x ∉ ([] : List CoreIdent) → σ x = σ0 x) :
    G → fs.Holds M σ := fun g => by
  obtain ⟨σ0, h0, ha⟩ := h g
  have : σ = σ0 := funext fun x => ha x List.not_mem_nil
  subst this; exact h0

/-- The goal `true` is `true`. -/
theorem eval_true (M : Expression.Factory) (σ : SemanticStore Expression) :
    Expression.eval M σ (.true valueLoc) = some (HasBool.ttVal M) :=
  LExpr.denoteEval_boolConst

/-- A paired command step corresponds event for event, where the facts before the command
    hold: a `check` whose goal the walk replaces has a goal that is `true` wherever it has
    a value. -/
private theorem cmd_upTo {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp)
    {σ σ' : SemanticStore Expression} {fs : Facts} (hfs : fs.Holds M σ)
    (hwf : fs.WF env.functions) {c c' : Command} {evs evs' : List (Event Expression)}
    (hok : CmdExprsOk (WalkExprOk env.functions) c) (hag : CmdExprsOk (AnnotationsAgree σ) c)
    (hpc : WalkPC M σ c c' σ' evs evs') (hc' : c' = (cmdP env fs c).1) :
    UpToFailedAssume EvRel evs evs' := by
  rcases hpc with ⟨rfl, rfl, _⟩ | ⟨l, e, md, rfl, rfl, rfl, rfl, rfl⟩
  · exact upTo_of_rel₂ (List.Rel₂.refl evRel_refl _)
  · refine upTo_of_rel₂ (.cons ⟨rfl, rfl, rfl, rfl, fun v hv => ?_⟩ .nil)
    rcases cmdP_goal hE fs hwf _ with h | ⟨mk, l', e', md', hmk, heq, _, hgoal⟩
    · rw [← hc'] at h
      simp only [CmdExt.cmd.injEq, Cmd.check.injEq] at h
      rw [h.2.1]; exact hv
    · rcases hmk with rfl | rfl <;>
        simp only [CmdExt.cmd.injEq, Cmd.check.injEq] at heq <;>
        obtain ⟨-, rfl, -⟩ := heq <;>
        have := hgoal _ hfs (termOk_of_eval hok hag hv) v hv <;>
        subst this <;> exact eval_true _ _

section Sound

variable {env : Env Theories} {M : Expression.Factory}

mutual
/-- **The walk of a list keeps the events of a run**, paired with a run of its walk, up to
    the first assumption that fails, wherever its facts hold at the start; and the facts after
    the walk hold where the run ends, when its assumptions hold. -/
private theorem prun_sound (hE : env.Sound M.model.tcInterp M.model.opInterp) :
    ∀ {ss ss' : List Statement} {σ : SemanticStore Expression}
      {tr tr' : List (Event Expression)} {o : BigStep.Outcome Expression},
    BigStep.PRun WalkPC M ss ss' σ tr tr' o →
    ∀ (fs : Facts) (ws : Option (List Writes)), ss' = (walkSs env fs ss ws).1 → WsOk ss ws →
    fs.WF env.functions → StmtsExprsOk (WalkExprOk env.functions) ss →
    ∀ (Γ : VarTyping Expression), StoreHasTyping M σ Γ → Block.fvarTypesWellAnnotated Γ ss →
    ∀ (G : Prop), (G → fs.Holds M σ) →
      (G → UpToFailedAssume EvRel tr tr') ∧
      (G → AssumeOk tr → OutHolds M o (walkSs env fs ss ws).2.1 (walkSs env fs ss ws).2.2)
  | _, _, _, _, _, _, .nil => by
    intro fs ws _ _ _ _ Γ _ _ G hG
    rw [walkSs]
    exact ⟨fun _ => upTo_nil, fun g _ => hG g⟩
  | _, _, _, _, _, _, .cons_normal h1 h2 => by
    have ih1 := prunS_sound hE h1
    have ih2 := prun_sound hE h2
    have hl1 := prunS_length h1
    have hb1 := BigStep.PRunS.left (fun _ _ _ _ _ _ h => walkPC_left h) h1
    intro fs ws heq hws hwf hok Γ hσ hann G hG
    rw [walkSs] at heq ⊢
    simp only [List.cons.injEq] at heq
    simp only [StmtsExprsOk] at hok
    simp only [Block.fvarTypesWellAnnotated] at hann
    obtain ⟨hw1, hw2⟩ := wsOk_cons hws
    obtain ⟨u1, p1⟩ := ih1 _ _ heq.1 hw1 hwf hok.1 _ hσ hann.1 G (fun g => ⟨_, hG g, fun _ _ => rfl⟩)
    obtain ⟨u2, p2⟩ := ih2 _ _ heq.2 hw2 (walkS_wf hE fs _ _ hwf hok.1).1 hok.2
      _ (runS_typed_extend hb1 hσ) hann.2 (G ∧ AssumeOk _) (fun ⟨g, hA⟩ => p1 g hA)
    refine ⟨fun g => upTo_append hl1 (u1 g) (fun hA => u2 ⟨g, hA⟩), fun g hA => ?_⟩
    obtain ⟨hA1, hA2⟩ := assumeOk_append hA
    exact OutHolds.mono (fun p hp => List.mem_append_right _ hp) (p2 ⟨g, hA1⟩ hA2)
  | _, _, _, _, _, _, .cons_exit h1 => by
    have ih1 := prunS_sound hE h1
    intro fs ws heq hws hwf hok Γ hσ hann G hG
    rw [walkSs] at heq ⊢
    simp only [List.cons.injEq] at heq
    simp only [StmtsExprsOk] at hok
    simp only [Block.fvarTypesWellAnnotated] at hann
    obtain ⟨u1, p1⟩ := ih1 _ _ heq.1 (wsOk_cons hws).1 hwf hok.1 _ hσ hann.1 G
      (fun g => ⟨_, hG g, fun _ _ => rfl⟩)
    exact ⟨u1, fun g hA => OutHolds.mono (fun p hp => List.mem_append_left _ hp) (p1 g hA)⟩

/-- **The walk of a statement keeps the events of a run**, as `prun_sound` for lists. A loop
    runs again from stores that agree with a store where the facts before it hold, outside
    the variables its body writes (`loopW`). -/
private theorem prunS_sound (hE : env.Sound M.model.tcInterp M.model.opInterp) :
    ∀ {s s' : Statement} {σ : SemanticStore Expression}
      {tr tr' : List (Event Expression)} {o : BigStep.Outcome Expression},
    BigStep.PRunS WalkPC M s s' σ tr tr' o →
    ∀ (fs : Facts) (w : Option Writes), s' = (walkS env fs s w).1 → WOk s w →
    fs.WF env.functions → StmtExprsOk (WalkExprOk env.functions) s →
    ∀ (Γ : VarTyping Expression), StoreHasTyping M σ Γ → Stmt.fvarTypesWellAnnotated Γ s →
    ∀ (G : Prop), (G → ∃ σ0, fs.Holds M σ0 ∧ ∀ x, x ∉ loopW s → σ x = σ0 x) →
      (G → UpToFailedAssume EvRel tr tr') ∧
      (G → AssumeOk tr → OutHolds M o (walkS env fs s w).2.1 (walkS env fs s w).2.2)
  | _, _, _, _, _, _, .cmd hpc => by
    intro fs w heq _ hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq ⊢
    simp only [Stmt.cmd.injEq] at heq
    simp only [StmtExprsOk] at hok
    have hag := cmdAgree_of_typing (typedBy_of_storeHasTyping hσ) hann
    exact ⟨fun g => cmd_upTo hE (hG' g) hwf hok hag hpc heq,
      fun g hA => cmdP_post hE (hG' g) hwf hok hag
        (evalCommandE_of_evalE noProcs (walkPC_left hpc)) hA⟩
  | _, _, _, _, _, _, .ite_true hc h => by
    have ih := prun_sound hE h
    have hb := BigStep.PRun.left (fun _ _ _ _ _ _ h => walkPC_left h) h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq ⊢
    simp only [Stmt.ite.injEq, closeScope_fst] at heq
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    have hag := condAgree_of_typing hσ hann.1
    obtain ⟨u, p⟩ := ih _ _ heq.2.1 (wOk_ite hw).1 (condP_wf hE hwf hok.1 true) hok.2.1 _ hσ hann.2.1 G
      (fun g => (condP_sound hE (hG' g) hwf hok.1 hag true (fun e he => by cases he; exact hc)).1)
    exact ⟨u, fun g hA => OutHolds.join_left (closeScope_holds (p g hA)
      (fun x hx hs => run_undef hb x hx hs))⟩
  | _, _, _, _, _, _, .ite_false hc h => by
    have ih := prun_sound hE h
    have hb := BigStep.PRun.left (fun _ _ _ _ _ _ h => walkPC_left h) h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq ⊢
    simp only [Stmt.ite.injEq, closeScope_fst] at heq
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    have hag := condAgree_of_typing hσ hann.1
    obtain ⟨u, p⟩ := ih _ _ heq.2.2.1 (wOk_ite hw).2 (condP_wf hE hwf hok.1 false) hok.2.2 _ hσ
      hann.2.2 G
      (fun g => (condP_sound hE (hG' g) hwf hok.1 hag false (fun e he => by cases he; exact hc)).1)
    exact ⟨u, fun g hA => OutHolds.join_right (closeScope_holds (p g hA)
      (fun x hx hs => run_undef hb x hx hs))⟩
  | _, _, _, _, _, _, .ite_nondet_true h => by
    have ih := prun_sound hE h
    have hb := BigStep.PRun.left (fun _ _ _ _ _ _ h => walkPC_left h) h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq ⊢
    simp only [Stmt.ite.injEq, closeScope_fst] at heq
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    obtain ⟨u, p⟩ := ih _ _ heq.2.1 (wOk_ite hw).1 (condP_wf hE hwf hok.1 true) hok.2.1 _ hσ hann.2.1 G
      (fun g => (condP_sound hE (hG' g) hwf hok.1 trivial true (fun e he => by cases he)).1)
    exact ⟨u, fun g hA => OutHolds.join_left (closeScope_holds (p g hA)
      (fun x hx hs => run_undef hb x hx hs))⟩
  | _, _, _, _, _, _, .ite_nondet_false h => by
    have ih := prun_sound hE h
    have hb := BigStep.PRun.left (fun _ _ _ _ _ _ h => walkPC_left h) h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq ⊢
    simp only [Stmt.ite.injEq, closeScope_fst] at heq
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    obtain ⟨u, p⟩ := ih _ _ heq.2.2.1 (wOk_ite hw).2 (condP_wf hE hwf hok.1 false) hok.2.2 _ hσ
      hann.2.2 G
      (fun g => (condP_sound hE (hG' g) hwf hok.1 trivial false (fun e he => by cases he)).1)
    exact ⟨u, fun g hA => OutHolds.join_right (closeScope_holds (p g hA)
      (fun x hx hs => run_undef hb x hx hs))⟩
  | _, _, _, _, _, _, .block h => by
    have ih := prun_sound hE h
    have hb := BigStep.PRun.left (fun _ _ _ _ _ _ h => walkPC_left h) h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq ⊢
    simp only [Stmt.block.injEq, closeScope_fst] at heq
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    obtain ⟨u, p⟩ := ih _ _ heq.2.1 (wOk_block hw) hwf hok _ hσ hann G hG'
    exact ⟨u, fun g hA => OutHolds.block (closeScope_holds (p g hA)
      (fun x hx hs => run_undef hb x hx hs))⟩
  | _, _, _, _, _, _, .exit => by
    intro fs w _ _ _ _ Γ _ _ G hG
    rw [walkS]
    exact ⟨fun _ => upTo_nil, fun g _ => ⟨fs, List.mem_singleton_self _, pre_holds hG g⟩⟩
  | _, _, _, _, _, _, .loop_exit hg => by
    intro fs w _ hw hwf hok Γ hσ hann G hG
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    rw [walkS, wOk_loop hw]
    refine ⟨fun _ => upTo_nil, fun g _ => ?_⟩
    obtain ⟨σ0, h0, ha⟩ := hG g
    exact (condP_sound hE (Facts.forget_sound h0 _ ha) (Facts.forget_wf hwf _) hok.1
      (condAgree_of_typing hσ hann.1) false (fun e he => by subst he; exact hg)).1
  | _, _, _, _, _, _, .loop_iter hg h1 h2 => by
    have ih1 := prun_sound hE h1
    have ih2 := prunS_sound hE h2
    have hb1 := BigStep.PRun.left (fun _ _ _ _ _ _ h => walkPC_left h) h1
    have hl1 := prun_length h1
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have heq0 := heq
    have hok0 := hok
    have hann0 := hann
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    rw [walkS, wOk_loop hw] at heq
    simp only [Stmt.loop.injEq, closeScope_fst] at heq
    have hent : G → (fs.forget (Writes.union (Writes.ofStmts _)).toList).Holds M _ := fun g =>
      let ⟨_, h0, ha⟩ := hG g; Facts.forget_sound h0 _ ha
    obtain ⟨u1, -⟩ := ih1 _ _ heq.2.2.2.1 (.inr rfl) (condP_wf hE (Facts.forget_wf hwf _) hok.1 true)
      hok.2 _ hσ hann.2.2.2 G (fun g => (condP_sound hE (hent g) (Facts.forget_wf hwf _) hok.1
        (condAgree_of_typing hσ hann.1) true (fun e he => by subst he; exact hg)).1)
    have hfr1 := run_frame hb1
    obtain ⟨u2, p2⟩ := ih2 _ _ heq0 hw hwf hok0 _ (typing_proj hσ (run_typed hb1 hσ)) hann0
      G (fun g => by
        obtain ⟨σ0, h0, ha⟩ := hG g
        exact ⟨σ0, h0, fun x hx => (projectStore_of_eq (hfr1 x hx)).trans (ha x hx)⟩)
    refine ⟨fun g => upTo_append hl1 (u1 g) (fun _ => u2 g), fun g hA => ?_⟩
    exact p2 g (assumeOk_append hA).2
  | _, _, _, _, _, _, .loop_break hg h => by
    have ih := prun_sound hE h
    have hb := BigStep.PRun.left (fun _ _ _ _ _ _ h => walkPC_left h) h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    rw [walkS, wOk_loop hw] at heq ⊢
    simp only [Stmt.loop.injEq, closeScope_fst] at heq
    have hent : G → (fs.forget (Writes.union (Writes.ofStmts _)).toList).Holds M _ := fun g =>
      let ⟨_, h0, ha⟩ := hG g; Facts.forget_sound h0 _ ha
    obtain ⟨u, p⟩ := ih _ _ heq.2.2.2.1 (.inr rfl) (condP_wf hE (Facts.forget_wf hwf _) hok.1 true)
      hok.2 _ hσ hann.2.2.2 G (fun g => (condP_sound hE (hent g) (Facts.forget_wf hwf _) hok.1
        (condAgree_of_typing hσ hann.1) true (fun e he => by subst he; exact hg)).1)
    exact ⟨u, fun g hA => closeScope_holds (p g hA) (fun x hx hs => run_undef hb x hx hs)⟩
end

end Sound

section Reach

variable {env : Env Theories} {M : Expression.Factory}

mutual
/-- **The walk of a list keeps the events of a reach**, paired with a reach of its walk, up
    to the first assumption that fails, wherever its facts hold at the start. -/
private theorem preach_sound (hE : env.Sound M.model.tcInterp M.model.opInterp) :
    ∀ {ss ss' : List Statement} {σ : SemanticStore Expression}
      {tr tr' : List (Event Expression)},
    BigStep.PReach WalkPC M ss ss' σ tr tr' →
    ∀ (fs : Facts) (ws : Option (List Writes)), ss' = (walkSs env fs ss ws).1 → WsOk ss ws →
    fs.WF env.functions → StmtsExprsOk (WalkExprOk env.functions) ss →
    ∀ (Γ : VarTyping Expression), StoreHasTyping M σ Γ → Block.fvarTypesWellAnnotated Γ ss →
    ∀ (G : Prop), (G → fs.Holds M σ) → G → UpToFailedAssume EvRel tr tr'
  | _, _, _, _, _, .here h => by
    have ih := preachS_sound hE h
    intro fs ws heq hws hwf hok Γ hσ hann G hG
    rw [walkSs] at heq
    simp only [List.cons.injEq] at heq
    simp only [StmtsExprsOk] at hok
    simp only [Block.fvarTypesWellAnnotated] at hann
    exact ih _ _ heq.1 (wsOk_cons hws).1 hwf hok.1 _ hσ hann.1 G
      (fun g => ⟨_, hG g, fun _ _ => rfl⟩)
  | _, _, _, _, _, .later h1 h2 => by
    have ih1 := prunS_sound hE h1
    have ih2 := preach_sound hE h2
    have hl1 := prunS_length h1
    have hb1 := BigStep.PRunS.left (fun _ _ _ _ _ _ h => walkPC_left h) h1
    intro fs ws heq hws hwf hok Γ hσ hann G hG
    rw [walkSs] at heq
    simp only [List.cons.injEq] at heq
    simp only [StmtsExprsOk] at hok
    simp only [Block.fvarTypesWellAnnotated] at hann
    obtain ⟨hw1, hw2⟩ := wsOk_cons hws
    obtain ⟨u1, p1⟩ := ih1 _ _ heq.1 hw1 hwf hok.1 _ hσ hann.1 G
      (fun g => ⟨_, hG g, fun _ _ => rfl⟩)
    have u2 := ih2 _ _ heq.2 hw2 (walkS_wf hE fs _ _ hwf hok.1).1 hok.2
      _ (runS_typed_extend hb1 hσ) hann.2 (G ∧ AssumeOk _) (fun ⟨g, hA⟩ => p1 g hA)
    exact fun g => upTo_append hl1 (u1 g) (fun hA => u2 ⟨g, hA⟩)

/-- **The walk of a statement keeps the events of a reach**, as `preach_sound` for lists. -/
private theorem preachS_sound (hE : env.Sound M.model.tcInterp M.model.opInterp) :
    ∀ {s s' : Statement} {σ : SemanticStore Expression}
      {tr tr' : List (Event Expression)},
    BigStep.PReachS WalkPC M s s' σ tr tr' →
    ∀ (fs : Facts) (w : Option Writes), s' = (walkS env fs s w).1 → WOk s w →
    fs.WF env.functions → StmtExprsOk (WalkExprOk env.functions) s →
    ∀ (Γ : VarTyping Expression), StoreHasTyping M σ Γ → Stmt.fvarTypesWellAnnotated Γ s →
    ∀ (G : Prop), (G → ∃ σ0, fs.Holds M σ0 ∧ ∀ x, x ∉ loopW s → σ x = σ0 x) → G →
      UpToFailedAssume EvRel tr tr'
  | _, _, _, _, _, .cmd hpc _ _ => by
    intro fs w heq _ hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq
    simp only [Stmt.cmd.injEq] at heq
    simp only [StmtExprsOk] at hok
    exact fun g => cmd_upTo hE (hG' g) hwf hok
      (cmdAgree_of_typing (typedBy_of_storeHasTyping hσ) hann) hpc heq
  | _, _, _, _, _, .ite_true hc h => by
    have ih := preach_sound hE h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq
    simp only [Stmt.ite.injEq, closeScope_fst] at heq
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    exact ih _ _ heq.2.1 (wOk_ite hw).1 (condP_wf hE hwf hok.1 true) hok.2.1 _ hσ hann.2.1 G
      (fun g => (condP_sound hE (hG' g) hwf hok.1 (condAgree_of_typing hσ hann.1) true
        (fun e he => by cases he; exact hc)).1)
  | _, _, _, _, _, .ite_false hc h => by
    have ih := preach_sound hE h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq
    simp only [Stmt.ite.injEq, closeScope_fst] at heq
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    exact ih _ _ heq.2.2.1 (wOk_ite hw).2 (condP_wf hE hwf hok.1 false) hok.2.2 _ hσ hann.2.2 G
      (fun g => (condP_sound hE (hG' g) hwf hok.1 (condAgree_of_typing hσ hann.1) false
        (fun e he => by cases he; exact hc)).1)
  | _, _, _, _, _, .ite_nondet_true h => by
    have ih := preach_sound hE h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq
    simp only [Stmt.ite.injEq, closeScope_fst] at heq
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    exact ih _ _ heq.2.1 (wOk_ite hw).1 (condP_wf hE hwf hok.1 true) hok.2.1 _ hσ hann.2.1 G
      (fun g => (condP_sound hE (hG' g) hwf hok.1 trivial true (fun e he => by cases he)).1)
  | _, _, _, _, _, .ite_nondet_false h => by
    have ih := preach_sound hE h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq
    simp only [Stmt.ite.injEq, closeScope_fst] at heq
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    exact ih _ _ heq.2.2.1 (wOk_ite hw).2 (condP_wf hE hwf hok.1 false) hok.2.2 _ hσ hann.2.2 G
      (fun g => (condP_sound hE (hG' g) hwf hok.1 trivial false (fun e he => by cases he)).1)
  | _, _, _, _, _, .block h => by
    have ih := preach_sound hE h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have hG' := pre_holds hG
    rw [walkS] at heq
    simp only [Stmt.block.injEq, closeScope_fst] at heq
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    exact ih _ _ heq.2.1 (wOk_block hw) hwf hok _ hσ hann G hG'
  | _, _, _, _, _, .loop_here hg h => by
    have ih := preach_sound hE h
    intro fs w heq hw hwf hok Γ hσ hann G hG
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    rw [walkS, wOk_loop hw] at heq
    simp only [Stmt.loop.injEq, closeScope_fst] at heq
    have hent : G → (fs.forget (Writes.union (Writes.ofStmts _)).toList).Holds M _ := fun g =>
      let ⟨_, h0, ha⟩ := hG g; Facts.forget_sound h0 _ ha
    exact ih _ _ heq.2.2.2.1 (.inr rfl) (condP_wf hE (Facts.forget_wf hwf _) hok.1 true)
      hok.2 _ hσ hann.2.2.2 G (fun g => (condP_sound hE (hent g) (Facts.forget_wf hwf _) hok.1
        (condAgree_of_typing hσ hann.1) true (fun e he => by subst he; exact hg)).1)
  | _, _, _, _, _, .loop_later hg h1 h2 => by
    have ih1 := prun_sound hE h1
    have ih2 := preachS_sound hE h2
    have hb1 := BigStep.PRun.left (fun _ _ _ _ _ _ h => walkPC_left h) h1
    have hl1 := prun_length h1
    intro fs w heq hw hwf hok Γ hσ hann G hG
    have heq0 := heq
    have hok0 := hok
    have hann0 := hann
    simp only [StmtExprsOk] at hok
    simp only [Stmt.fvarTypesWellAnnotated] at hann
    rw [walkS, wOk_loop hw] at heq
    simp only [Stmt.loop.injEq, closeScope_fst] at heq
    have hent : G → (fs.forget (Writes.union (Writes.ofStmts _)).toList).Holds M _ := fun g =>
      let ⟨_, h0, ha⟩ := hG g; Facts.forget_sound h0 _ ha
    obtain ⟨u1, -⟩ := ih1 _ _ heq.2.2.2.1 (.inr rfl)
      (condP_wf hE (Facts.forget_wf hwf _) hok.1 true) hok.2 _ hσ hann.2.2.2 G
      (fun g => (condP_sound hE (hent g) (Facts.forget_wf hwf _) hok.1
        (condAgree_of_typing hσ hann.1) true (fun e he => by subst he; exact hg)).1)
    have hfr1 := run_frame hb1
    have u2 := ih2 _ _ heq0 hw hwf hok0 _ (typing_proj hσ (run_typed hb1 hσ)) hann0
      G (fun g => by
        obtain ⟨σ0, h0, ha⟩ := hG g
        exact ⟨σ0, h0, fun x hx => (projectStore_of_eq (hfr1 x hx)).trans (ha x hx)⟩)
    exact fun g => upTo_append hl1 (u1 g) (fun _ => u2 g)
end

end Reach

/-- The walk of a list from no counts is `walkSs`. -/
private theorem walkStmts_eq (env : Env Theories) (fs : Facts) (ss : Statements) :
    walkStmts env fs ss = (walkSs (env.forExprs (stmtsExprs ss)) fs ss none).1 := by
  unfold walkStmts; exact stepStmts_run_stmts _ fs ss none false {}

/-- The traces of a paired reach agree except for goals. -/
private theorem preach_agree {F : Expression.Factory}
    {ss ss' : List Statement} {σ : SemanticStore Expression} {evs evs' : List (Event Expression)}
    (h : BigStep.PReach WalkPC F ss ss' σ evs evs') : List.Rel₂ EvAgree evs evs' :=
  BigStep.PReach.rel₂ (fun _ _ _ _ _ _ h => walkPC_agree h) h

/-- An environment is its store with its factory. -/
private theorem env_eta (ρ : Imperative.Env Expression) {F : Expression.Factory}
    (h : ρ.factory = F) : ρ = { store := ρ.store, factory := F } := by
  cases ρ; cases h; rfl


/-! ### The walk keeps traces -/

/-- The walk keeps the traces of a call-free statement list (`stepStmts_correspond`), for
    the engine it is run with. -/
private theorem walkSs_correspond {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (π : String → Option Procedure)
    {ρ : Imperative.Env Expression} (hρ : ρ.factory = M)
    (hWB : WellFormedSemanticEvalBool (P := Expression) M) {fs : Facts}
    (hfs : fs.Holds M ρ.store) (hwf : fs.WF env.functions) {ss : Statements}
    (hnc : Statements.noCalls ss = true)
    (hok : StmtsExprsOk (WalkExprOk env.functions) ss)
    (hty : ∃ Γ, StoreHasTyping M ρ.store Γ ∧ Block.fvarTypesWellAnnotated Γ ss) :
    TracesCorrespond π ss (walkSs env fs ss none).1 ρ := by
  obtain ⟨Γ, hσ, hann⟩ := hty
  subst hρ
  have hgs := walkSs_goalsReplaced env fs ss none
  have hgr := hgs.cmdRel
  have hnc' : Statements.noCalls (walkSs env fs ss none).1 = true := hgs.noCalls.trans hnc
  have hL : ∀ σ c c' σ' evs, CmdGoalReplaced c c' → BigStep.EvalE ρ.factory σ c σ' evs →
      ∃ evs', WalkPC ρ.factory σ c c' σ' evs evs' := fun _ _ _ _ _ hc h => walkPC_of_left hc h
  have hR : ∀ σ c c' σ' evs', CmdGoalReplaced c c' → BigStep.EvalE ρ.factory σ c' σ' evs' →
      ∃ evs, WalkPC ρ.factory σ c c' σ' evs evs' := fun _ _ _ _ _ hc h => walkPC_of_right hc h
  have hl : ∀ σ c c' σ' evs evs', WalkPC ρ.factory σ c c' σ' evs evs' →
      BigStep.EvalE ρ.factory σ c σ' evs := fun _ _ _ _ _ _ h => walkPC_left h
  have hr : ∀ σ c c' σ' evs evs', WalkPC ρ.factory σ c c' σ' evs evs' →
      BigStep.EvalE ρ.factory σ c' σ' evs' := fun _ _ _ _ _ _ h => walkPC_right h
  have hne : ∀ σ c c' σ' evs evs', WalkPC ρ.factory σ c c' σ' evs evs' → evs ≠ [] →
      evs' ≠ [] := fun _ _ _ _ _ _ h => walkPC_ne h
  have hne' : ∀ σ c c' σ' evs evs', WalkPC ρ.factory σ c c' σ' evs evs' → evs' ≠ [] →
      evs ≠ [] := fun _ _ _ _ _ _ h => walkPC_ne' h
  have key := fun {tr tr' o} (h : BigStep.PRun WalkPC ρ.factory ss
      (walkSs env fs ss none).1 ρ.store tr tr' o) =>
    (prun_sound hE h fs none rfl (.inl rfl) hwf hok Γ hσ hann True (fun _ => hfs)).1 trivial
  have keyR := fun {tr tr'} (h : BigStep.PReach WalkPC ρ.factory ss
      (walkSs env fs ss none).1 ρ.store tr tr') =>
    preach_sound hE h fs none rfl (.inl rfl) hwf hok Γ hσ hann True (fun _ => hfs) trivial
  -- A Core run of a call-free list is a run over `EvalE`, from the environment `ρ`.
  have toE := fun {ss' : Statements} (hc : Statements.noCalls ss' = true) {tr c}
      (h : CoreStepStarE π (.stmts ss' ρ) tr c) =>
    (Core.Logic.star_evalE (π := π) h hc :
      StepStmtStarE Expression BigStep.EvalE (.stmts ss' { store := ρ.store, factory := ρ.factory })
        tr c)
  have toCore := fun {ss' : Statements} {tr c}
      (h : StepStmtStarE Expression BigStep.EvalE
        (.stmts ss' { store := ρ.store, factory := ρ.factory }) tr c) =>
    (Core.Logic.star_core π h : CoreStepStarE π (.stmts ss' ρ) tr c)
  refine ⟨fun cfg tr h => ?_, fun ρ' tr h => ?_, fun l ρ' tr h => ?_,
    fun cfg tr h => ?_, fun ρ' tr h => ?_, fun l ρ' tr h => ?_⟩
  · by_cases htr : tr = []
    · subst htr; exact ⟨_, [], .refl _, upTo_nil⟩
    · obtain ⟨tr', hp⟩ := BigStep.preach_of_left hL hne hgr
        (BigStep.star_breach (toE hnc h) htr)
      obtain ⟨cfg', hc⟩ := BigStep.breach_star hWB (BigStep.PReach.right hr hp)
      exact ⟨cfg', tr', toCore hc, keyR hp⟩
  · have h' := toE hnc h
    obtain ⟨tr', hp⟩ := BigStep.prun_of_left hL hgr (BigStep.star_brun.1 h')
    refine ⟨tr', ?_, key hp⟩
    rw [env_eta ρ' (starE_preserves_factory h').symm]
    exact toCore (BigStep.brun_star hWB (BigStep.PRun.right hr hp))
  · have h' := toE hnc h
    obtain ⟨tr', hp⟩ := BigStep.prun_of_left hL hgr (BigStep.star_brun.2 h')
    refine ⟨tr', ?_, key hp⟩
    rw [env_eta ρ' (starE_preserves_factory h').symm]
    exact toCore (BigStep.brun_star hWB (BigStep.PRun.right hr hp))
  · by_cases htr : tr = []
    · subst htr; exact ⟨_, [], .refl _, upTo_nil⟩
    · obtain ⟨tr0, hp⟩ := BigStep.preach_of_right hR hne' hgr
        (BigStep.star_breach (toE hnc' h) htr)
      obtain ⟨cfg0, hc⟩ := BigStep.breach_star hWB (BigStep.PReach.left hl hp)
      exact ⟨cfg0, tr0, toCore hc, upTo_flip (keyR hp) (preach_agree hp)⟩
  · have h' := toE hnc' h
    obtain ⟨tr0, hp⟩ := BigStep.prun_of_right hR hgr (BigStep.star_brun.1 h')
    refine ⟨tr0, ?_, upTo_flip (key hp) (prun_agree hp)⟩
    rw [env_eta ρ' (starE_preserves_factory h').symm]
    exact toCore (BigStep.brun_star hWB (BigStep.PRun.left hl hp))
  · have h' := toE hnc' h
    obtain ⟨tr0, hp⟩ := BigStep.prun_of_right hR hgr (BigStep.star_brun.2 h')
    refine ⟨tr0, ?_, upTo_flip (key hp) (prun_agree hp)⟩
    rw [env_eta ρ' (starE_preserves_factory h').symm]
    exact toCore (BigStep.brun_star hWB (BigStep.PRun.left hl hp))

/-- **The walk keeps the traces of a call-free statement list.** Let `env` be sound in the
    model `M` of the environment `ρ` the list starts from, the facts `fs` hold in `ρ`'s store
    and be well formed, the expressions of `ss` that the walk reads be well formed
    (`WalkExprOk`), the store be typed by a typing that annotates `ss`, and `M` respect Boolean
    negation, as the gate of Core's semantics says. Then the runs of `walkStmts env fs ss` from
    `ρ` correspond to those of `ss`, both ways (`TracesCorrespond`), for every procedure table
    `π`, when `ss` makes no call (`Statements.noCalls`). The runs are those of the big-step
    semantics of call-free lists, which agrees with Core's on them. -/
theorem stepStmts_correspond {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (π : String → Option Procedure)
    {ρ : Imperative.Env Expression} (hρ : ρ.factory = M)
    (hWB : WellFormedSemanticEvalBool (P := Expression) M) {fs : Facts}
    (hfs : fs.Holds M ρ.store) (hwf : fs.WF env.functions) {ss : Statements}
    (hnc : Statements.noCalls ss = true)
    (hok : StmtsExprsOk (WalkExprOk env.functions) ss)
    (hty : ∃ Γ, StoreHasTyping M ρ.store Γ ∧ Block.fvarTypesWellAnnotated Γ ss) :
    TracesCorrespond π ss (walkStmts env fs ss) ρ := by
  rw [walkStmts_eq]
  exact walkSs_correspond (hE.forExprs _) π hρ hWB hfs
    ((Env.forExprs_functions env _).symm ▸ hwf) hnc ((Env.forExprs_functions env _).symm ▸ hok)
    hty

/-! ## Commands and conditions

What the walk does at one command or one condition: the facts after a command hold and are
well formed, a goal it replaces holds where the facts hold, and a branch starts from facts
that hold. The proofs for control-flow graphs use these block by block
(`ContextualRewrite.CFGCorrect`). -/

/-- **The facts after a command hold after it** when they held before it and its assumptions
    hold: `assume` learns its formula, `init x := e` records `x == e`, writes forget what they
    write, and `assert` and `cover` change nothing. -/
theorem stepCmd_post {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {π : String → Option Procedure}
    {σ σ' : SemanticStore Expression} {fs : Facts} {c : Command}
    {evs : List (Event Expression)} (hfs : fs.Holds M σ) (hwf : fs.WF env.functions)
    (hok : CmdExprsOk (WalkExprOk env.functions) c) (hag : CmdExprsOk (AnnotationsAgree σ) c)
    (hrun : EvalCommandE π M σ c σ' evs) (hA : AssumeOk evs) (cnt : Counts) :
    ((stepCmd env fs c).run cnt).1.2.Holds M σ' := by
  rw [stepCmd_run_fst]
  exact cmdP_post hE hfs hwf hok hag hrun hA

/-- The facts after a command are well formed when those before it are. -/
theorem stepCmd_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {fs : Facts} {c : Command}
    (hwf : fs.WF env.functions) (hok : CmdExprsOk (WalkExprOk env.functions) c) (cnt : Counts) :
    ((stepCmd env fs c).run cnt).1.2.WF env.functions := by
  rw [stepCmd_run_fst]
  exact cmdP_wf hE hwf hok

/-- **A goal the walk replaces holds where the facts hold.** The command after the walk is the
    command, or an `assert` or a `check` whose goal is `true` in every store where the facts
    hold and the goal, a term the engine is sound on, has a value. -/
theorem stepCmd_goal {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (fs : Facts)
    (hwf : fs.WF env.functions) (c : Command) (cnt : Counts) :
    ((stepCmd env fs c).run cnt).1.1 = c ∨
      ∃ (mk : String → Expression.Expr → MetaData Expression → Imperative.Cmd Expression)
        (l : String) (e : Expression.Expr) (md : MetaData Expression),
        (mk = .assert ∨ mk = .check) ∧ c = .cmd (mk l e md) ∧
        ((stepCmd env fs c).run cnt).1.1 = .cmd (mk l (.true valueLoc) md) ∧
        ∀ σ, fs.Holds M σ → TermOk env.functions σ e → ∀ v, Expression.eval M σ e = some v →
          v = HasBool.ttVal M := by
  rw [stepCmd_run_fst]
  exact cmdP_goal hE fs hwf c

/-- **A branch starts from facts that hold.** Where the facts `fs` hold and the deterministic
    condition `c` has the value `b`, so do the facts the walk gives the branch it selects; a
    nondeterministic condition gives the facts before it. -/
theorem assumeCond_sound {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {σ : SemanticStore Expression}
    {fs : Facts} (hfs : fs.Holds M σ) (hwf : fs.WF env.functions)
    {c : ExprOrNondet Expression} (hok : CondExprOk (WalkExprOk env.functions) c)
    (hag : CondExprOk (AnnotationsAgree σ) c) (b : Bool)
    (hb : ∀ e, c = .det e → Expression.eval M σ e = some (boolVal M b)) (cnt : Counts) :
    ((assumeCond env fs c b).run cnt).1.Holds M σ ∧
      ((assumeCond env fs c b).run cnt).1.WF env.functions := by
  rw [assumeCond_run_fst]
  exact condP_sound hE hfs hwf hok hag b hb

end -- public section

end Core.ContextualRewrite
