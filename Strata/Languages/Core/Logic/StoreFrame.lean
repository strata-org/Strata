/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.DL.Imperative.BigStep.Adequacy
public import Strata.Languages.Core.Logic.Hoare
public import Strata.Languages.Core.Logic.LangDef
import Strata.Languages.Core.Logic.LangDefProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Imperative.StmtProps
import Strata.Transform.DeadDefElimProps
import Strata.Languages.Core.StmtExtendCallBridgeProps
import Strata.DL.Imperative.Logic.TraceInterpProps

/-! # Runs from a store with names the statements never mention

A call-free Core statement list that mentions none of the names `N` selects (`blockNamesAvoid`)
runs from a store holding such names as it runs from the store with them dropped
(`dropStore`): with the same events, their captured stores dropped alike, and the same outcome,
dropped alike (`brun_dropStore`, `breach_dropStore`). Its entry gate holds of the environment
with the names dropped (`blockInitEnvWF_dropEnv`), so a Core triple of the list at a gate whose
extra reserved prefixes start only dropped names gives its triple at the gate without them
(`triple_of_dropEnv`).

Key definitions: `dropStore`, `dropEnv`, `dropOutcome`.
Key theorems: `brun_dropStore`, `breach_dropStore`, `blockInitEnvWF_dropEnv`, `triple_of_dropEnv`,
`blockNamesAvoid_wrap`, `noCalls_wrap`, `eval_congr`, `eval_dropStore`, `dropStore_projectStore`,
`evalE_dropStore`, `block_definedVars_avoid`, `block_defUse_congr`,
`denoteBasedInterp_stableUnder_dropArg`. -/

public section

namespace Core.Logic

open Core Imperative Imperative.BigStep
open Core.Specification.Analysis.WPPipeline (NamesAvoid cmdNamesAvoid guardNamesAvoid
  exprsNamesAvoid stmtNamesAvoid blockNamesAvoid)

/-- The store `σ` without the names `N` selects. -/
@[expose] def dropStore (N : Expression.Ident → Bool) (σ : SemanticStore Expression) :
    SemanticStore Expression :=
  fun x => if N x then none else σ x

/-- The environment `ρ` with the names `N` selects dropped from its store. -/
@[expose] def dropEnv (N : Expression.Ident → Bool) (ρ : Imperative.Env Expression) :
    Imperative.Env Expression :=
  { ρ with store := dropStore N ρ.store }

/-- The captured condition `a` with the names `N` selects dropped from its store. -/
@[expose] def dropArg (N : Expression.Ident → Bool) (a : EventArg Expression) :
    EventArg Expression :=
  { a with store := dropStore N a.store }

/-- The event `ev` with the names `N` selects dropped from the store of its condition. -/
@[expose] def dropEvent (N : Expression.Ident → Bool) : Event Expression → Event Expression
  | .assert a => .assert (dropArg N a)
  | .check a => .check (dropArg N a)
  | .assume a => .assume (dropArg N a)
  | .cover a => .cover (dropArg N a)

/-- The outcome `o` with the names `N` selects dropped from its store. -/
@[expose] def dropOutcome (N : Expression.Ident → Bool) : Outcome Expression → Outcome Expression
  | .normal σ => .normal (dropStore N σ)
  | .exit l σ => .exit l (dropStore N σ)

/-- A statement list mentioning no name `N` selects, wrapped in a block, mentions none. -/
theorem blockNamesAvoid_wrap {N : Expression.Ident → Bool} {ss : Statements} {l : String}
    {md : MetaData Expression} (h : blockNamesAvoid N ss) :
    blockNamesAvoid N [Stmt.block l ss md] :=
  ⟨h, trivial⟩

/-- A call-free statement list wrapped in a block is call-free. -/
theorem noCalls_wrap {ss : Statements} {l : String} {md : MetaData Expression}
    (h : Statements.noCalls ss = Bool.true) :
    Statements.noCalls [Stmt.block l ss md] = Bool.true := by
  simpa [Statements.noCalls, Block.allSubstmts, Stmt.allSubstmts, Statement.isNotCall] using h

/-- Evaluation depends only on the store's bindings of the expression's free variables. -/
theorem eval_congr (F : Expression.Factory) {σ σ' : SemanticStore Expression}
    (e : Expression.Expr) (h : ∀ x ∈ HasFvars.getFvars (P := Expression) e, σ x = σ' x) :
    Expression.eval F σ e = Expression.eval F σ' e :=
  Lambda.LExpr.denoteEval_congr e fun x ty hx => h x (by
    show x ∈ Lambda.LExpr.LExpr.getVars e
    rw [Lambda.getVars_eq_freeVars_idents]
    exact List.mem_map.2 ⟨(x, ty), hx, rfl⟩)

/-- Dropping names does not change the evaluation of an expression reading none of them. -/
theorem eval_dropStore {N : Expression.Ident → Bool} (F : Expression.Factory)
    (σ : SemanticStore Expression) {e : Expression.Expr}
    (h : ∀ x ∈ HasFvars.getFvars (P := Expression) e, N x = Bool.false) :
    Expression.eval F (dropStore N σ) e = Expression.eval F σ e :=
  eval_congr F e fun x hx => by simp [dropStore, h x hx]

/-- Dropping names commutes with projecting a store through a parent store. -/
theorem dropStore_projectStore (N : Expression.Ident → Bool) (σp σ : SemanticStore Expression) :
    dropStore N (projectStore σp σ) = projectStore (dropStore N σp) (dropStore N σ) := by
  funext x
  by_cases hx : N x <;> simp [dropStore, projectStore, hx]

/-- What dropping names keeps of an event: its condition is captured over `F` and reads no name
    `N` selects. -/
@[expose] def EventAvoids (N : Expression.Ident → Bool) (F : Expression.Factory)
    (ev : Event Expression) : Prop :=
  ev.condition.factory = F ∧
    NamesAvoid N (HasFvars.getFvars (P := Expression) ev.condition.expr)

/-- Dropping names keeps an initialization of a name it keeps. -/
private theorem initState_dropStore {N : Expression.Ident → Bool} {σ σ' : SemanticStore Expression}
    {x : Expression.Ident} {v : Expression.Val} (hx : N x = Bool.false)
    (h : InitState Expression σ x v σ') :
    InitState Expression (dropStore N σ) x v (dropStore N σ') := by
  cases h with
  | init h₁ h₂ h₃ =>
    exact .init (by simp [dropStore, hx, h₁]) (by simp [dropStore, hx, h₂])
      fun y hy => by simp [dropStore, h₃ y hy]

/-- Dropping names keeps an update of a name it keeps. -/
private theorem updateState_dropStore {N : Expression.Ident → Bool}
    {σ σ' : SemanticStore Expression} {x : Expression.Ident} {v : Expression.Val}
    (hx : N x = Bool.false) (h : UpdateState Expression σ x v σ') :
    UpdateState Expression (dropStore N σ) x v (dropStore N σ') := by
  cases h with
  | update h₁ h₂ h₃ =>
    exact .update (by simpa [dropStore, hx] using h₁) (by simp [dropStore, hx, h₂])
      fun y hy => by simp [dropStore, h₃ y hy]

/-- **A command mentioning no dropped name runs from the dropped store** to the dropped final
    store, emitting its events with their stores dropped; every event it emits is captured over
    its factory and reads no dropped name. -/
theorem evalE_dropStore {N : Expression.Ident → Bool} {F : Expression.Factory}
    {σ σ' : SemanticStore Expression} {c : Command} {evs : List (Event Expression)}
    (h : EvalE F σ c σ' evs) (hav : cmdNamesAvoid N c) :
    EvalE F (dropStore N σ) c (dropStore N σ') (evs.map (dropEvent N)) ∧
      ∀ ev ∈ evs, EventAvoids N F ev := by
  cases c with
  | call => exact h.elim
  | cmd c =>
    change EvalCmdE Expression F σ c σ' evs at h
    change EvalCmdE Expression F _ c _ _ ∧ _
    have hr : ∀ y ∈ Cmd.getVars c, N y = Bool.false := fun y hy => hav y (by
      simp [HasVarsImp.readVars, CmdExt.readVars, hy])
    have hm : ∀ y ∈ Cmd.modifiedVars c, N y = Bool.false := fun y hy => hav y (by
      simp [HasVarsImp.modifiedVars, CmdExt.modifiedVars, hy])
    have hd : ∀ y ∈ Cmd.definedVars c, N y = Bool.false := fun y hy => hav y (by
      simp [HasVarsImp.definedVars, CmdExt.definedVars, hy])
    cases h with
    | eval_init he hi hty hwf =>
      exact ⟨.eval_init ((eval_dropStore F _ fun y hy => hr y hy).trans he)
        (initState_dropStore (hd _ (List.mem_singleton_self _)) hi) hty hwf, by simp⟩
    | eval_init_unconstrained hi hty hwf =>
      exact ⟨.eval_init_unconstrained
        (initState_dropStore (hd _ (List.mem_singleton_self _)) hi) hty hwf, by simp⟩
    | eval_set he hu hty hwf =>
      have hx := hm _ (List.mem_singleton_self _)
      obtain ⟨w, ty, hw, h₁, h₂⟩ := hty
      exact ⟨.eval_set ((eval_dropStore F _ fun y hy => hr y hy).trans he)
        (updateState_dropStore hx hu) ⟨w, ty, by simp [dropStore, hx, hw], h₁, h₂⟩ hwf, by simp⟩
    | eval_set_nondet hu hty hwf =>
      have hx := hm _ (List.mem_singleton_self _)
      obtain ⟨w, ty, hw, h₁, h₂⟩ := hty
      exact ⟨.eval_set_nondet (updateState_dropStore hx hu)
        ⟨w, ty, by simp [dropStore, hx, hw], h₁, h₂⟩ hwf, by simp⟩
    | eval_assert | eval_check | eval_assume | eval_cover =>
      refine ⟨by constructor, ?_⟩
      simpa [EventAvoids, NamesAvoid, Event.condition, Cmd.getVars] using hr

/-- Dropping names commutes with projecting an outcome through a parent store. -/
private theorem dropOutcome_proj (N : Expression.Ident → Bool) (σ : SemanticStore Expression)
    (o : Outcome Expression) :
    dropOutcome N (o.proj σ) = (dropOutcome N o).proj (dropStore N σ) := by
  cases o <;> simp [Outcome.proj, dropOutcome, dropStore_projectStore]

/-- Dropping names commutes with leaving a labelled block. -/
private theorem dropOutcome_block (N : Expression.Ident → Bool) (l : String)
    (σ : SemanticStore Expression) (o : Outcome Expression) :
    dropOutcome N (o.block l σ) = (dropOutcome N o).block l (dropStore N σ) := by
  cases o with
  | normal => simp [Outcome.block, dropOutcome, dropStore_projectStore]
  | exit l' σ' =>
    by_cases hl : l' = l <;> simp [Outcome.block, dropOutcome, dropStore_projectStore, hl]

/-- The free variables of a deterministic guard that reads no dropped name. -/
private theorem guard_fvars {N : Expression.Ident → Bool} {c : Expression.Expr}
    (h : guardNamesAvoid N (.det c)) :
    ∀ x ∈ HasFvars.getFvars (P := Expression) c, N x = Bool.false :=
  fun x hx => h x (by simp [ExprOrNondet.getVars, hx])

/-- A guard that reads no dropped name lets a loop enter from the dropped store when it does
    from the store. -/
private theorem guardEnters_dropStore {N : Expression.Ident → Bool} {F : Expression.Factory}
    {σ : SemanticStore Expression} {g : ExprOrNondet Expression} (hav : guardNamesAvoid N g)
    (h : guardEnters F σ g) : guardEnters F (dropStore N σ) g := by
  cases g with
  | det c => exact (eval_dropStore F σ (guard_fvars hav)).trans h
  | nondet => trivial

/-- A guard that reads no dropped name lets a loop stop at the dropped store when it does at
    the store. -/
private theorem guardExits_dropStore {N : Expression.Ident → Bool} {F : Expression.Factory}
    {σ : SemanticStore Expression} {g : ExprOrNondet Expression} (hav : guardNamesAvoid N g)
    (h : guardExits F σ g) : guardExits F (dropStore N σ) g := by
  cases g with
  | det c => exact (eval_dropStore F σ (guard_fvars hav)).trans h
  | nondet => trivial

/-- Events of two runs, each with what dropping names keeps of it. -/
private theorem eventAvoids_append {N : Expression.Ident → Bool} {F : Expression.Factory}
    {a b : List (Event Expression)} (ha : ∀ ev ∈ a, EventAvoids N F ev)
    (hb : ∀ ev ∈ b, EventAvoids N F ev) : ∀ ev ∈ a ++ b, EventAvoids N F ev :=
  fun ev hev => (List.mem_append.1 hev).elim (ha ev) (hb ev)

mutual
/-- **A statement list mentioning no dropped name runs from the dropped store**: with its
    events' stores dropped and its outcome's store dropped; every event of the run is captured
    over its factory and reads no dropped name. -/
theorem brun_dropStore {N : Expression.Ident → Bool} {F : Expression.Factory} :
    ∀ {ss : Statements} {σ : SemanticStore Expression} {evs : List (Event Expression)}
      {o : Outcome Expression}, BRun F ss σ evs o → blockNamesAvoid N ss →
      BRun F ss (dropStore N σ) (evs.map (dropEvent N)) (dropOutcome N o) ∧
        ∀ ev ∈ evs, EventAvoids N F ev
  | _, _, _, _, .nil, _ => ⟨.nil, by simp⟩
  | _, _, _, _, .cons_normal h₁ h₂, ⟨hs, hr⟩ =>
    have ⟨r₁, e₁⟩ := brunS_dropStore h₁ hs
    have ⟨r₂, e₂⟩ := brun_dropStore h₂ hr
    ⟨by simpa using BRun.cons_normal r₁ r₂, eventAvoids_append e₁ e₂⟩
  | _, _, _, _, .cons_exit h₁, ⟨hs, _⟩ =>
    have ⟨r₁, e₁⟩ := brunS_dropStore h₁ hs
    ⟨.cons_exit r₁, e₁⟩

/-- **A statement mentioning no dropped name runs from the dropped store**: with its events'
    stores dropped and its outcome's store dropped; every event of the run is captured over its
    factory and reads no dropped name. -/
private theorem brunS_dropStore {N : Expression.Ident → Bool} {F : Expression.Factory} :
    ∀ {s : Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)}
      {o : Outcome Expression}, BRunS F s σ evs o → stmtNamesAvoid N s →
      BRunS F s (dropStore N σ) (evs.map (dropEvent N)) (dropOutcome N o) ∧
        ∀ ev ∈ evs, EventAvoids N F ev
  | _, _, _, _, .cmd h, hav =>
    have ⟨r, e⟩ := evalE_dropStore h hav
    ⟨.cmd r, e⟩
  | _, σ, _, _, .ite_true (o := o) hc h, ⟨hg, ht, _⟩ =>
    have ⟨r, e⟩ := brun_dropStore h ht
    ⟨dropOutcome_proj N σ o ▸
      .ite_true ((eval_dropStore F σ (guard_fvars hg)).trans hc) r, e⟩
  | _, σ, _, _, .ite_false (o := o) hc h, ⟨hg, _, he⟩ =>
    have ⟨r, e⟩ := brun_dropStore h he
    ⟨dropOutcome_proj N σ o ▸
      .ite_false ((eval_dropStore F σ (guard_fvars hg)).trans hc) r, e⟩
  | _, σ, _, _, .ite_nondet_true (o := o) h, ⟨_, ht, _⟩ =>
    have ⟨r, e⟩ := brun_dropStore h ht
    ⟨dropOutcome_proj N σ o ▸ .ite_nondet_true r, e⟩
  | _, σ, _, _, .ite_nondet_false (o := o) h, ⟨_, _, he⟩ =>
    have ⟨r, e⟩ := brun_dropStore h he
    ⟨dropOutcome_proj N σ o ▸ .ite_nondet_false r, e⟩
  | _, σ, _, _, .block (l := l) (o := o) h, hav =>
    have ⟨r, e⟩ := brun_dropStore h hav
    ⟨dropOutcome_block N l σ o ▸ .block r, e⟩
  | _, _, _, _, .exit, _ => ⟨.exit, by simp⟩
  | _, _, _, _, .loop_exit hg, ⟨hga, _⟩ => ⟨.loop_exit (guardExits_dropStore hga hg), by simp⟩
  | _, σ, _, _, .loop_iter (σ1 := σ1) hg h₁ h₂, hav =>
    have ⟨r₁, e₁⟩ := brun_dropStore h₁ hav.2.2
    have ⟨r₂, e₂⟩ := brunS_dropStore h₂ hav
    ⟨by simpa using (BRunS.loop_iter (guardEnters_dropStore hav.1 hg) r₁
      (dropStore_projectStore N σ σ1 ▸ r₂)), eventAvoids_append e₁ e₂⟩
  | _, σ, _, _, .loop_break (σ1 := σ1) hg h, hav =>
    have ⟨r, e⟩ := brun_dropStore h hav.2.2
    ⟨by simpa [dropOutcome, dropStore_projectStore] using
      BRunS.loop_break (guardEnters_dropStore hav.1 hg) r, e⟩
end

mutual
/-- **A stopped run of a statement list mentioning no dropped name is a stopped run from the
    dropped store**, with its events' stores dropped; every event of it is captured over its
    factory and reads no dropped name. -/
theorem breach_dropStore {N : Expression.Ident → Bool} {F : Expression.Factory} :
    ∀ {ss : Statements} {σ : SemanticStore Expression} {evs : List (Event Expression)},
      BReach F ss σ evs → blockNamesAvoid N ss →
      BReach F ss (dropStore N σ) (evs.map (dropEvent N)) ∧ ∀ ev ∈ evs, EventAvoids N F ev
  | _, _, _, .here h, ⟨hs, _⟩ =>
    have ⟨r, e⟩ := breachS_dropStore h hs
    ⟨.here r, e⟩
  | _, _, _, .later h₁ h₂, ⟨hs, hr⟩ =>
    have ⟨r₁, e₁⟩ := brunS_dropStore h₁ hs
    have ⟨r₂, e₂⟩ := breach_dropStore h₂ hr
    ⟨by simpa using BReach.later r₁ r₂, eventAvoids_append e₁ e₂⟩

/-- **A stopped run of a statement mentioning no dropped name is a stopped run from the dropped
    store**, with its events' stores dropped; every event of it is captured over its factory and
    reads no dropped name. -/
private theorem breachS_dropStore {N : Expression.Ident → Bool} {F : Expression.Factory} :
    ∀ {s : Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)},
      BReachS F s σ evs → stmtNamesAvoid N s →
      BReachS F s (dropStore N σ) (evs.map (dropEvent N)) ∧ ∀ ev ∈ evs, EventAvoids N F ev
  | _, _, _, .cmd h hne, hav =>
    have ⟨r, e⟩ := evalE_dropStore h hav
    ⟨.cmd r (by simpa using hne), e⟩
  | _, σ, _, .ite_true hc h, ⟨hg, ht, _⟩ =>
    have ⟨r, e⟩ := breach_dropStore h ht
    ⟨.ite_true ((eval_dropStore F σ (guard_fvars hg)).trans hc) r, e⟩
  | _, σ, _, .ite_false hc h, ⟨hg, _, he⟩ =>
    have ⟨r, e⟩ := breach_dropStore h he
    ⟨.ite_false ((eval_dropStore F σ (guard_fvars hg)).trans hc) r, e⟩
  | _, _, _, .ite_nondet_true h, ⟨_, ht, _⟩ =>
    have ⟨r, e⟩ := breach_dropStore h ht
    ⟨.ite_nondet_true r, e⟩
  | _, _, _, .ite_nondet_false h, ⟨_, _, he⟩ =>
    have ⟨r, e⟩ := breach_dropStore h he
    ⟨.ite_nondet_false r, e⟩
  | _, _, _, .block h, hav =>
    have ⟨r, e⟩ := breach_dropStore h hav
    ⟨.block r, e⟩
  | _, _, _, .loop_here hg h, hav =>
    have ⟨r, e⟩ := breach_dropStore h hav.2.2
    ⟨.loop_here (guardEnters_dropStore hav.1 hg) r, e⟩
  | _, σ, _, .loop_later (σ1 := σ1) hg h₁ h₂, hav =>
    have ⟨r₁, e₁⟩ := brun_dropStore h₁ hav.2.2
    have ⟨r₂, e₂⟩ := breachS_dropStore h₂ hav
    ⟨by simpa using (BReachS.loop_later (guardEnters_dropStore hav.1 hg) r₁
      (dropStore_projectStore N σ σ1 ▸ r₂)), eventAvoids_append e₁ e₂⟩
end

/-! ## The entry gate on the dropped store -/

/-- Two Boolean tests that agree on every member of a list hold for all its members alike. -/
private theorem all_congr {l : List Expression.Ident} {f g : Expression.Ident → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

mutual
/-- A statement mentioning no dropped name defines none. -/
private theorem stmt_definedVars_avoid {N : Expression.Ident → Bool} :
    ∀ (s : Statement), stmtNamesAvoid N s → ∀ x ∈ Stmt.definedVars s Bool.false,
      N x = Bool.false
  | .cmd _, hav, x, hx => hav x (by simp only [Stmt.definedVars] at hx; simp [hx])
  | .block _ ss _, hav, x, hx =>
    block_definedVars_avoid ss hav x (by simpa [Stmt.definedVars] using hx)
  | .ite _ tss ess _, hav, x, hx => by
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false, List.mem_append] at hx
    exact hx.elim (block_definedVars_avoid tss hav.2.1 x) (block_definedVars_avoid ess hav.2.2 x)
  | .loop _ _ _ body _, hav, x, hx =>
    block_definedVars_avoid body hav.2.2 x (by simpa [Stmt.definedVars] using hx)
  | .exit _ _, _, _, hx => by simp [Stmt.definedVars] at hx

/-- A statement list mentioning no dropped name defines none. -/
theorem block_definedVars_avoid {N : Expression.Ident → Bool} :
    ∀ (ss : Statements), blockNamesAvoid N ss → ∀ x ∈ Block.definedVars ss Bool.false,
      N x = Bool.false
  | [], _, _, hx => by simp at hx
  | s :: ss, hav, x, hx => by
    simp only [Block.definedVars, List.mem_append] at hx
    exact hx.elim (stmt_definedVars_avoid s hav.1 x) (block_definedVars_avoid ss hav.2 x)
end

mutual
/-- Def-use well-formedness of a statement mentioning no dropped name depends only on which
    other names are defined. -/
private theorem stmt_defUse_congr {N : Expression.Ident → Bool} (df : Expression.Ident → Bool) :
    ∀ (s : Statement) (D D' : Expression.Ident → Bool), (∀ x, N x = Bool.false → D x = D' x) →
      stmtNamesAvoid N s → Stmt.defUseWellFormed D df s = Stmt.defUseWellFormed D' df s
  | .cmd c, D, D', hD, hav => by
    have h₁ := all_congr (f := D) (g := D') fun x hx => hD x
      (hav x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
    have h₂ := all_congr (f := D) (g := D') fun x hx => hD x
      (hav x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
    have h₃ := all_congr (f := fun n => decide ¬D n = Bool.true)
      (g := fun n => decide ¬D' n = Bool.true) fun x hx => by
        rw [hD x (hav x (List.mem_append_left _ (List.mem_append_right _ hx)))]
    simp only [Stmt.defUseWellFormed, h₁, h₂, h₃]
  | .block _ ss _, D, D', hD, hav => block_defUse_congr df ss D D' hD hav
  | .ite g tss ess _, D, D', hD, hav => by
    have h₁ := all_congr (f := D) (g := D') fun x hx => hD x (hav.1 x (List.mem_append_left _ hx))
    simp only [Stmt.defUseWellFormed, h₁, block_defUse_congr df tss D D' hD hav.2.1,
      block_defUse_congr df ess D D' hD hav.2.2]
  | .loop g m inv body _, D, D', hD, hav => by
    have h₁ := all_congr (f := D) (g := D') fun x hx => hD x (hav.1 x (List.mem_append_left _ hx))
    have h₂ := all_congr (f := D) (g := D')
      (l := (m.map (HasFvars.getFvars (P := Expression))).getD []) fun x hx => by
        cases m with
        | none => simp at hx
        | some me =>
          exact hD x (hav.2.1 me (List.mem_append_left _ (by simp))
            x (List.mem_append_left _ (by simpa using hx)))
    have h₃ := all_congr (f := D) (g := D')
      (l := inv.flatMap fun lp => HasFvars.getFvars (P := Expression) lp.2) fun x hx => by
        obtain ⟨lp, hlp, hx⟩ := List.mem_flatMap.1 hx
        exact hD x (hav.2.1 lp.2 (List.mem_append_right _ (List.mem_map_of_mem hlp))
          x (List.mem_append_left _ hx))
    simp only [Stmt.defUseWellFormed, h₁, h₂, h₃, block_defUse_congr df body D D' hD hav.2.2]
  | .exit _ _, _, _, _, _ => rfl

/-- Def-use well-formedness of a statement list mentioning no dropped name depends only on which
    other names are defined. -/
theorem block_defUse_congr {N : Expression.Ident → Bool} (df : Expression.Ident → Bool) :
    ∀ (ss : Statements) (D D' : Expression.Ident → Bool), (∀ x, N x = Bool.false → D x = D' x) →
      blockNamesAvoid N ss → Block.defUseWellFormed D df ss = Block.defUseWellFormed D' df ss
  | [], _, _, _, _ => rfl
  | s :: ss, D, D', hD, hav => by
    simp only [Block.defUseWellFormed]
    rw [stmt_defUse_congr df s D D' hD hav.1,
      block_defUse_congr df ss _ _ (fun x hx => by rw [hD x hx]) hav.2]
end

mutual
/-- The annotation check of a statement mentioning no dropped name depends only on how the
    other names are typed. -/
private theorem stmt_fvarTypes_congr {N : Expression.Ident → Bool} :
    ∀ (s : Statement) (Γ Γ' : VarTyping Expression), (∀ x, N x = Bool.false → Γ' x = Γ x) →
      stmtNamesAvoid N s → Stmt.fvarTypesWellAnnotated Γ s → Stmt.fvarTypesWellAnnotated Γ' s
  | .cmd _, _, _, hΓ, hav, h => VarTyping.annotates_congr h fun x _ hm =>
    hΓ x (hav x (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) hm)))
  | .block _ ss _, Γ, Γ', hΓ, hav, h => block_fvarTypes_congr ss Γ Γ' hΓ hav h
  | .ite _ tss ess _, Γ, Γ', hΓ, hav, h =>
    ⟨VarTyping.annotates_congr h.1 fun x _ hm =>
      hΓ x (hav.1 x (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) hm))),
      block_fvarTypes_congr tss Γ Γ' hΓ hav.2.1 h.2.1,
      block_fvarTypes_congr ess Γ Γ' hΓ hav.2.2 h.2.2⟩
  | .loop _ m inv body _, Γ, Γ', hΓ, hav, h =>
    ⟨VarTyping.annotates_congr h.1 fun x _ hm =>
      hΓ x (hav.1 x (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) hm))),
      VarTyping.annotates_congr h.2.1 fun x ty hm => by
        cases m with
        | none => simp at hm
        | some me =>
          exact hΓ x (hav.2.1 me (List.mem_append_left _ (by simp)) x
            (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) (a := (x, ty))
              (by simpa using hm)))),
      VarTyping.annotates_congr h.2.2.1 fun x ty hm => by
        obtain ⟨lp, hlp, hm⟩ := List.mem_flatMap.1 hm
        exact hΓ x (hav.2.1 lp.2 (List.mem_append_right _ (List.mem_map_of_mem hlp)) x
          (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) hm))),
      block_fvarTypes_congr body Γ Γ' hΓ hav.2.2 h.2.2.2⟩
  | .exit _ _, _, _, _, _, _ => trivial

/-- The annotation check of a statement list mentioning no dropped name depends only on how the
    other names are typed. -/
private theorem block_fvarTypes_congr {N : Expression.Ident → Bool} :
    ∀ (ss : Statements) (Γ Γ' : VarTyping Expression), (∀ x, N x = Bool.false → Γ' x = Γ x) →
      blockNamesAvoid N ss → Block.fvarTypesWellAnnotated Γ ss →
      Block.fvarTypesWellAnnotated Γ' ss
  | [], _, _, _, _, _ => trivial
  | s :: ss, Γ, Γ', hΓ, hav, h =>
    ⟨stmt_fvarTypes_congr s Γ Γ' hΓ hav.1 h.1,
      block_fvarTypes_congr ss _ _ (fun x hx => VarTyping.extend_congr _ (hΓ x hx)) hav.2 h.2⟩
end

/-- **The entry gate holds of the dropped environment**, for a statement list mentioning no
    dropped name, at gate parameters `params'` whose reserved prefixes are those of `params`
    or prefixes of dropped names only, with the same reserved block labels and declared
    functions. -/
theorem blockInitEnvWF_dropEnv {N : Expression.Ident → Bool} {params params' : InitEnvWFParams}
    {ss : Statements} {ρ : Imperative.Env Expression}
    (hpfx : ∀ p ∈ params'.prefixIdents, p ∈ params.prefixIdents ∨
      ∀ x : Expression.Ident, N x = Bool.false → ¬ p.toList.isPrefixOf x.name.toList)
    (hlab : params'.prefixBlockLabels = params.prefixBlockLabels)
    (hdf : params'.declaredFuncs = params.declaredFuncs)
    (hav : blockNamesAvoid N ss) (h : BlockInitEnvWF params ss ρ) :
    BlockInitEnvWF params' ss (dropEnv N ρ) := by
  have hdrop : ∀ x, (dropStore N ρ.store x).isSome → N x = Bool.false ∧ (ρ.store x).isSome :=
    fun x hx => by
      cases hN : N x
      · simpa [dropStore, hN] using hx
      · simp [dropStore, hN] at hx
  refine BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval
    (fun x v hx => h.storeWellDefined x v (by
      cases hN : N x <;> simp_all [dropEnv, dropStore]))
    (fun x hx => by
      cases hN : N x <;> simp [dropEnv, dropStore, hN, h.defsUndefined x hx])
    (fun x hx p hp => (hpfx p hp).elim (h.definedVarsNotReservedCore x hx p)
      fun hn => hn x (block_definedVars_avoid ss hav x hx))
    (fun x hx p hp => (hdrop x hx).elim fun hN hs =>
      (hpfx p hp).elim (h.reservedFreshCore x hs p) fun hn => hn x hN)
    (hlab ▸ h.exitsNotReserved) ?_ (hdf ▸ h.factoryDeclared) (hdf ▸ h.runtimeFactoryDeclared)
    h.initTypesInhabited ?_ h.measuresTyped
  · rw [hdf, ← h.defUseOk]
    exact block_defUse_congr _ ss _ _ (fun x hx => by simp [dropEnv, dropStore, hx]) hav
  · obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
    refine ⟨fun x => if N x then none else Γ x, fun x ty hx => ?_,
      block_fvarTypes_congr ss Γ _ (fun x hx => by simp [hx]) hav hw⟩
    cases hN : N x
    · simpa [dropEnv, dropStore, hN] using hσ x ty (by simpa [hN] using hx)
    · simp [hN] at hx

/-! ## Hoare triples from the dropped entry -/

/-- A captured condition `a` and its copy `b` with the names `N` selects dropped, where `a` is
    captured under a runtime factory over `Fl` and reads no dropped name. -/
@[expose] def DropArg (N : Expression.Ident → Bool) (Fl : Lambda.Factory CoreLParams)
    (a b : EventArg Expression) : Prop :=
  b = dropArg N a ∧ a.factory.factory = Fl ∧
    NamesAvoid N (HasFvars.getFvars (P := Expression) a.expr)

/-- Reading conditions over `Fl` gives a condition and its dropped copy the same truth. -/
theorem denoteBasedInterp_stableUnder_dropArg (N : Expression.Ident → Bool)
    (Fl : Lambda.Factory CoreLParams) :
    (DenoteBasedInterp Fl).StableUnder (DropArg N Fl) := by
  rintro w a _ ⟨rfl, hF, hav⟩
  change (_ ∧ _) ∨ (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
  simp only [dropArg, hF, ne_eq, not_true_eq_false, false_and, or_false, true_and]
  exact iff_of_eq (congrArg (· = _) (eval_dropStore a.factory a.store hav).symm)

/-- Events each captured under `F` and reading no dropped name match their dropped copies. -/
private theorem rel₂_dropEvent {N : Expression.Ident → Bool} {F : Expression.Factory} :
    ∀ {t : List (Event Expression)}, (∀ ev ∈ t, EventAvoids N F ev) →
      List.Rel₂ (Event.Matches (DropArg N F.factory)) t (t.map (dropEvent N))
  | [], _ => .nil
  | ev :: t, h => by
    obtain ⟨hF, hav⟩ := h ev List.mem_cons_self
    refine .cons ?_ (rel₂_dropEvent fun e he => h e (List.mem_cons_of_mem _ he))
    cases ev <;> exact ⟨rfl, congrArg _ hF, hav⟩

/-- **A Core triple from the entry with the dropped names gives the triple from the entry.**
    For a call-free statement list `ss` mentioning no name `N` selects, a precondition over
    `Fl` that survives dropping the names and a postcondition that a final environment over `Fl`
    meets when its copy with the names dropped does: the triple `{Pre} ss {Post}` at gate
    parameters `params'` gives it at `params`, when every prefix `params'` reserves is reserved
    by `params` or starts only dropped names, with the same reserved block labels and declared
    functions. -/
theorem triple_of_dropEnv (π : String → Option Procedure) {N : Expression.Ident → Bool}
    {params params' : InitEnvWFParams} {ss : Statements} {Fl : Lambda.Factory CoreLParams}
    {Pre Post : Imperative.Env Expression → Prop}
    (hpfx : ∀ p ∈ params'.prefixIdents, p ∈ params.prefixIdents ∨
      ∀ x : Expression.Ident, N x = Bool.false → ¬ p.toList.isPrefixOf x.name.toList)
    (hlab : params'.prefixBlockLabels = params.prefixBlockLabels)
    (hdf : params'.declaredFuncs = params.declaredFuncs)
    (hnc : Statements.noCalls ss = Bool.true) (hav : blockNamesAvoid N ss)
    (hpin : ∀ ρ, Pre ρ → ρ.factory.factory = Fl)
    (hpre : ∀ ρ, Pre ρ → Pre (dropEnv N ρ))
    (hpost : ∀ ρ, ρ.factory.factory = Fl → Post (dropEnv N ρ) → Post ρ)
    (h : Hoare.Triple π params' Pre ss Post Fl) : Hoare.Triple π params Pre ss Post Fl := by
  rintro ⟨σ, F⟩ hp hwf
  obtain ⟨hval, hpo⟩ := h _ (hpre _ hp) (blockInitEnvWF_dropEnv hpfx hlab hdf hav hwf)
  have hWB := hwf.toWellFormedSemanticEval.bool
  have hF : F.factory = Fl := hpin _ hp
  have hstab := denoteBasedInterp_stableUnder_dropArg N Fl
  have hsame : ∀ {a b}, DropArg N Fl a b → a.label = b.label ∧ a.metadata = b.metadata :=
    fun ⟨h, _⟩ => h ▸ ⟨rfl, rfl⟩
  have hcf : Core.Logic.CallFree (.stmts ss ⟨σ, F⟩) := hnc
  refine ⟨fun cfg trace hrun => ?_, fun ρ' trace hrun hr => ?_⟩
  · obtain ⟨hEA, cfg', hrun'⟩ : (∀ ev ∈ trace, EventAvoids N F ev) ∧ ∃ cfg',
        (EventLang.coreBlock π).traceStar (.stmts ss ⟨dropStore N σ, F⟩)
          (trace.map (dropEvent N)) cfg' := by
      by_cases ht : trace = []
      · subst ht
        exact ⟨by simp, _, .refl _⟩
      obtain ⟨hb, hEA⟩ := breach_dropStore
        (star_breach (Core.Logic.star_evalE hrun hcf) ht) hav
      obtain ⟨cfg', hs⟩ := breach_star hWB hb
      exact ⟨hEA, cfg', Core.Logic.star_core π hs⟩
    have hrel := hF ▸ rel₂_dropEvent hEA
    exact Trace.AssertionsValid.of_all_assertionValid _ fun aid =>
      Trace.AssertionValidFrom_matches_reflect hstab hsame aid .nil hrel
        (Trace.AssertionValid.of_assertionsValid _ aid (hval _ _ hrun'))
  · obtain ⟨hf, -⟩ := coreBlock_terminatesAt_env hnc hrun
    obtain ⟨ρ', F'⟩ := ρ'
    change F' = F at hf
    subst hf
    have hrun' : (EventLang.coreBlock π).TerminatesAt ss ⟨dropStore N σ, F'⟩
        (trace.map (dropEvent N)) ⟨dropStore N ρ', F'⟩ ∧ ∀ ev ∈ trace, EventAvoids N F' ev := by
      rcases hrun with hrun | ⟨l, hrun⟩
      · obtain ⟨hb, hEA⟩ := brun_dropStore ((star_brun (F := F')).1
          (Core.Logic.star_evalE hrun hcf)) hav
        exact ⟨.inl (Core.Logic.star_core π (brun_star hWB hb)), hEA⟩
      · obtain ⟨hb, hEA⟩ := brun_dropStore ((star_brun (F := F')).2
          (Core.Logic.star_evalE hrun hcf)) hav
        exact ⟨.inr ⟨l, Core.Logic.star_core π (brun_star hWB hb)⟩, hEA⟩
    have hrel := hF ▸ rel₂_dropEvent hrun'.2
    obtain ⟨w, hw⟩ := hr
    exact hpost _ hF (hpo _ _ hrun'.1 ⟨w, Trace.AssumptionsHold_matches_transfer hstab hrel hw⟩)

end Core.Logic

end -- public section
