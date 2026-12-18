/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.Hoare
public import Strata.Languages.Core.Logic.HoareTotal
public import Strata.DL.Imperative.Logic.HoareUnstructuredTemplate
import Strata.Languages.Core.StatementSemanticsProps
import Strata.DL.Imperative.CFGSemanticsProps

/-! # Hoare Logic for unstructured Core CFGs

Core-specific wrappers around the language-generic Hoare triples, instantiated
with `EventLang.coreCFG`. `Hoare.TripleUnstructuredWith` and `Hoare.TripleUnstructured`
are the CFG counterparts of `TripleWith` and `Triple` in
`Strata.Languages.Core.Logic.Hoare`; `HoareTotal.TripleUnstructuredWith` and
`HoareTotal.TripleUnstructured` are their total-correctness counterparts, for
`Strata.Languages.Core.Logic.HoareTotal`.

`Hoare.TripleUnstructured.of_blocks` is the block rule
(`Strata.DL.Imperative.Logic.HoareUnstructuredTemplate`): a precondition for every block, and
for every block an obligation (`Imperative.Logic.Hoare.BlockTriple`) about its commands, built
one command at a time from `Hoare.CmdTriple.set`, `Hoare.CmdTriple.init_nondet`,
`Hoare.CmdTriple.assert` and `Hoare.CmdTriple.assume_eval`. The total-correctness triple has no
block rule yet.
-/

public section

namespace Core.Logic

open Core Imperative Strata.Logic Imperative.Logic

namespace Hoare

variable (π : String → Option Procedure)

/-- Core CFG Hoare triple with an explicit event-condition interpretation. -/
@[expose] def TripleUnstructuredWith (conditionInterp : ConditionInterp Expression)
    (params : InitEnvWFParams)
    (Pre : Imperative.Env Expression → Prop) (cfg : Core.DetCFG)
    (Post : Imperative.Env Expression → Prop) : Prop :=
  Strata.Logic.Hoare.TripleWith (EventLang.coreCFG π)
    conditionInterp params Pre cfg Post

/-- **Core Hoare triple over an unstructured CFG**, with conditions read by evaluation
    in runtime factories over `factory`. The default is `Core.Factory`. -/
@[expose] def TripleUnstructured (params : InitEnvWFParams)
    (Pre : Imperative.Env Expression → Prop) (cfg : Core.DetCFG)
    (Post : Imperative.Env Expression → Prop)
    (factory : Lambda.Factory CoreLParams := Core.Factory) : Prop :=
  TripleUnstructuredWith π (DenoteBasedInterp factory) params Pre cfg Post

/-! ## The block rule

`TripleUnstructured.of_blocks` is `Imperative.Logic.Hoare.cfg_of_blocks` for Core: a precondition
for every block, and for every block a `BlockTriple` from its precondition to what its transfer
owes (`Imperative.TransferCmd.Post`). `BlockTriple.nil` and `BlockTriple.cons` build a
block's obligation one command at a time, and `CmdTriple.set`, `CmdTriple.init_nondet`,
`CmdTriple.assert` and `CmdTriple.assume_eval` are the obligations of Core's assignments,
declarations, assertions and assumptions. -/

/-- **Keeping a variable.**  A CFG none of whose commands modifies `y` keeps its value: a triple
    also takes the value `y` holds at entry to the exit; see `Core.Logic.Hoare.keep_var`. -/
theorem TripleUnstructured.keep_var (params : InitEnvWFParams) {cfg : Core.DetCFG}
    {factory : Lambda.Factory CoreLParams}
    {Pre Post : Imperative.Env Expression → Prop} {y : Expression.Ident} {v : Expression.Val}
    (h : TripleUnstructured π params Pre cfg Post (factory := factory))
    (hmod : y ∉ HasVarsImp.modifiedVars (P := Expression) cfg) :
    TripleUnstructured π params (fun ρ => Pre ρ ∧ ρ.store y = some v) cfg
      (fun ρ => Post ρ ∧ ρ.store y = some v) (factory := factory) := by
  rintro ρ₀ ⟨hp, hy⟩ hinit
  obtain ⟨hv, hq⟩ := h ρ₀ hp hinit
  refine ⟨hv, fun ρ' tr hr hre => ⟨hq ρ' tr hr hre, ?_⟩⟩
  rcases hr with hr | ⟨_, hr⟩ <;>
    exact cfg_run_keeps_of_not_modified (EvalCmd := EvalCommandE π)
      (c := .atBlock cfg cfg.entry ρ₀)
      (evalCommandE_keeps_of_not_modified π) (fun t b hb c hcm hyc => hmod (by
        simp only [HasVarsImp.modifiedVars, List.mem_flatMap]
        exact ⟨(t, b), hb, c, hcm, hyc⟩)) hr ⟨rfl, hy⟩

/-- **Keeping variables.**  A CFG none of whose commands modifies any of the variables `ys`
    keeps their values: a triple also takes the values `ys` hold at entry, those of the store
    `σ`, to the exit; see `Core.Logic.Hoare.keep_vars`. -/
theorem TripleUnstructured.keep_vars (params : InitEnvWFParams) {cfg : Core.DetCFG}
    {factory : Lambda.Factory CoreLParams}
    {Pre Post : Imperative.Env Expression → Prop} {ys : List Expression.Ident} {σ : CoreStore}
    (h : TripleUnstructured π params Pre cfg Post (factory := factory))
    (hmod : ∀ y ∈ ys, y ∉ HasVarsImp.modifiedVars (P := Expression) cfg) :
    TripleUnstructured π params (fun ρ => Pre ρ ∧ ∀ y ∈ ys, (σ y).isSome ∧ ρ.store y = σ y) cfg
      (fun ρ => Post ρ ∧ ∀ y ∈ ys, ρ.store y = σ y) (factory := factory) := by
  rintro ρ₀ ⟨hp, hy⟩ hinit
  obtain ⟨hv, hq⟩ := h ρ₀ hp hinit
  refine ⟨hv, fun ρ' tr hr hre => ⟨hq ρ' tr hr hre, fun y hyy => ?_⟩⟩
  obtain ⟨hs, he⟩ := hy y hyy
  obtain ⟨v, hσv⟩ := Option.isSome_iff_exists.mp hs
  rw [hσv] at he ⊢
  rcases hr with hr | ⟨_, hr⟩ <;>
    exact cfg_run_keeps_of_not_modified (EvalCmd := EvalCommandE π)
      (c := .atBlock cfg cfg.entry ρ₀)
      (evalCommandE_keeps_of_not_modified π) (fun t b hb c hcm hyc => hmod y hyy (by
        simp only [HasVarsImp.modifiedVars, List.mem_flatMap]
        exact ⟨(t, b), hb, c, hcm, hyc⟩)) hr ⟨rfl, he⟩

/-- **Keeping the runtime factory.**  No step of a CFG changes the runtime factory: a triple
    also takes the entry's runtime factory to the exit; see `Core.Logic.Hoare.keep_factory`. -/
theorem TripleUnstructured.keep_factory (params : InitEnvWFParams) {cfg : Core.DetCFG}
    {factory : Lambda.Factory CoreLParams}
    {Pre Post : Imperative.Env Expression → Prop} {E : Expression.Factory}
    (h : TripleUnstructured π params Pre cfg Post (factory := factory)) :
    TripleUnstructured π params (fun ρ => Pre ρ ∧ ρ.factory = E) cfg
      (fun ρ => Post ρ ∧ ρ.factory = E) (factory := factory) := by
  rintro ρ₀ ⟨hp, hE⟩ hinit
  obtain ⟨hv, hq⟩ := h ρ₀ hp hinit
  refine ⟨hv, fun ρ' tr hr hre => ⟨hq ρ' tr hr hre, ?_⟩⟩
  rcases hr with hr | ⟨_, hr⟩ <;> exact (StepCFGStarE.preserves_factory hr).symm.trans hE

/-- A triple whose precondition also requires a well-formed entry store holds without that
    requirement: the gate of every admitted entry gives it. -/
theorem TripleUnstructured.of_storeWF_pre (params : InitEnvWFParams) {cfg : Core.DetCFG}
    {factory : Lambda.Factory CoreLParams} {Pre Post : Imperative.Env Expression → Prop}
    (h : TripleUnstructured π params
      (fun ρ => Pre ρ ∧ Imperative.WellFormedStore ρ.store ρ.factory) cfg Post
      (factory := factory)) :
    TripleUnstructured π params Pre cfg Post (factory := factory) :=
  fun ρ₀ hpre hinit => h ρ₀ ⟨hpre, hinit.storeWellDefined⟩ hinit

/-- **The block rule for Core CFGs.**  A precondition `I l` for every block `l` of `cfg`, which
    the triple's precondition gives for the entry block, and from which every block's commands
    have valid assertions and lead to what its transfer owes, proves the triple of `cfg`. -/
theorem TripleUnstructured.of_blocks (params : InitEnvWFParams)
    {Pre Post : Imperative.Env Expression → Prop} {cfg : Core.DetCFG}
    {factory : Lambda.Factory CoreLParams} (I : String → Imperative.Env Expression → Prop)
    (hentry : ∀ ρ, Pre ρ → CFGInitEnvWF params cfg ρ → I cfg.entry ρ)
    (hblock : ∀ l b, cfg.blocks.lookup l = some b →
      Imperative.Logic.Hoare.BlockTriple (EvalCommandE π) (DenoteBasedInterp factory) (I l)
        b.cmds (Imperative.TransferCmd.Post I Post b.transfer)) :
    TripleUnstructured π params Pre cfg Post (factory := factory) :=
  Imperative.Logic.Hoare.cfg_of_blocks hentry hblock

/-- The obligation of an assignment `x := e` in a block: as `Core.Logic.Hoare.set`. -/
theorem CmdTriple.set {factory : Lambda.Factory CoreLParams}
    (x : Expression.Ident) (e : Expression.Expr) (md : Imperative.MetaData Expression)
    {Pre Post : Imperative.Env Expression → Prop}
    (hpost : ∀ (ρ₀ : Imperative.Env Expression) (σ' : CoreStore) (v : Expression.Val),
      Pre ρ₀ → Expression.eval ρ₀.factory ρ₀.store e = some v →
      Imperative.UpdateState Expression ρ₀.store x v σ' →
      Post { ρ₀ with store := σ' }) :
    Imperative.Logic.Hoare.CmdTriple (EvalCommandE π) (DenoteBasedInterp factory) Pre
      (.cmd (.set x (.det e) md)) Post := by
  intro ρ₀ hpre σ' evs hstep
  cases hstep with
  | cmd_sem hbase =>
    cases hbase with
    | eval_set heval hupdate _ _ =>
        exact ⟨True.intro, fun _ => hpost ρ₀ σ' _ hpre heval hupdate⟩

/-- The obligation of a declaration `var x : ty` in a block: as
    `Core.Logic.Hoare.init_nondet`. -/
theorem CmdTriple.init_nondet {factory : Lambda.Factory CoreLParams}
    (x : Expression.Ident) (ty : Expression.Ty) (md : Imperative.MetaData Expression)
    {Pre Post : Imperative.Env Expression → Prop}
    (hpost : ∀ (ρ₀ : Imperative.Env Expression) (σ' : CoreStore) (v : Expression.Val),
      Pre ρ₀ → Imperative.InitState Expression ρ₀.store x v σ' →
      HasVal.valueOfTy (P := Expression) ρ₀.factory v ty →
      Post { ρ₀ with store := σ' }) :
    Imperative.Logic.Hoare.CmdTriple (EvalCommandE π) (DenoteBasedInterp factory) Pre
      (.cmd (.init x ty .nondet md)) Post := by
  intro ρ₀ hpre σ' evs hstep
  cases hstep with
  | cmd_sem hbase =>
    cases hbase with
    | eval_init_unconstrained hinit hty _ =>
        exact ⟨True.intro, fun _ => hpost ρ₀ σ' _ hpre hinit hty⟩

/-- The obligation of an assertion in a block, where the precondition fixes the runtime
    factory to be over `factory`: the asserted condition evaluates to `true`, as in
    `Core.Logic.Hoare.assert_eval`. -/
theorem CmdTriple.assert {factory : Lambda.Factory CoreLParams}
    (label : String) (e : Expression.Expr) (md : Imperative.MetaData Expression)
    {Pre : Imperative.Env Expression → Prop}
    (hfac : ∀ (ρ₀ : Imperative.Env Expression), Pre ρ₀ → ρ₀.factory.factory = factory)
    (hvalid : ∀ (ρ₀ : Imperative.Env Expression), Pre ρ₀ →
      Expression.eval ρ₀.factory ρ₀.store e = some (HasBool.ttVal ρ₀.factory)) :
    Imperative.Logic.Hoare.CmdTriple (EvalCommandE π) (DenoteBasedInterp factory) Pre
      (.cmd (.assert label e md)) Pre := by
  intro ρ₀ hpre σ' evs hstep
  cases hstep with
  | cmd_sem hbase =>
    cases hbase with
    | eval_assert =>
      exact ⟨⟨fun _ _ _ => .inl ⟨hfac ρ₀ hpre, hvalid ρ₀ hpre⟩, True.intro⟩, fun _ => hpre⟩

/-- The obligation of a check (an assertion no assumption follows) in a block, where the
    precondition fixes the runtime factory to be over `factory`: the checked condition
    evaluates to `true`, as in `Core.Logic.Hoare.check_eval`. -/
theorem CmdTriple.check {factory : Lambda.Factory CoreLParams}
    (label : String) (e : Expression.Expr) (md : Imperative.MetaData Expression)
    {Pre : Imperative.Env Expression → Prop}
    (hfac : ∀ (ρ₀ : Imperative.Env Expression), Pre ρ₀ → ρ₀.factory.factory = factory)
    (hvalid : ∀ (ρ₀ : Imperative.Env Expression), Pre ρ₀ →
      Expression.eval ρ₀.factory ρ₀.store e = some (HasBool.ttVal ρ₀.factory)) :
    Imperative.Logic.Hoare.CmdTriple (EvalCommandE π) (DenoteBasedInterp factory) Pre
      (.cmd (.check label e md)) Pre := by
  intro ρ₀ hpre σ' evs hstep
  cases hstep with
  | cmd_sem hbase =>
    cases hbase with
    | eval_check =>
      exact ⟨⟨fun _ _ _ => .inl ⟨hfac ρ₀ hpre, hvalid ρ₀ hpre⟩, True.intro⟩, fun _ => hpre⟩

/-- The obligation of an assumption `assume e` in a block, where the precondition fixes the
    runtime factory to be over `factory`: the postcondition is owed where `e` evaluates to
    `true`, as `Core.Logic.Hoare.assume_eval`. -/
theorem CmdTriple.assume_eval {factory : Lambda.Factory CoreLParams}
    (label : String) (e : Expression.Expr) (md : Imperative.MetaData Expression)
    {Pre Post : Imperative.Env Expression → Prop}
    (hfac : ∀ (ρ₀ : Imperative.Env Expression), Pre ρ₀ → ρ₀.factory.factory = factory)
    (hpost : ∀ (ρ₀ : Imperative.Env Expression), Pre ρ₀ →
      Expression.eval ρ₀.factory ρ₀.store e = some (HasBool.ttVal ρ₀.factory) → Post ρ₀) :
    Imperative.Logic.Hoare.CmdTriple (EvalCommandE π) (DenoteBasedInterp factory) Pre
      (.cmd (.assume label e md)) Post := by
  intro ρ₀ hpre σ' evs hstep
  cases hstep with
  | cmd_sem hbase =>
    cases hbase with
    | eval_assume =>
      refine ⟨True.intro, fun ⟨world, hassum⟩ => ?_⟩
      rcases hassum _ List.mem_cons_self with ⟨_, heval⟩ | ⟨hne, _⟩
      · exact hpost ρ₀ hpre heval
      · exact absurd (hfac ρ₀ hpre) hne

end Hoare

namespace HoareTotal

variable (π : String → Option Procedure)

/-- Core CFG total-correctness Hoare triple with an explicit event-condition
    interpretation. -/
@[expose] def TripleUnstructuredWith (conditionInterp : ConditionInterp Expression)
    (params : InitEnvWFParams)
    (Pre : Imperative.Env Expression → Prop) (cfg : Core.DetCFG)
    (Post : Imperative.Env Expression → Prop) : Prop :=
  Strata.Logic.HoareTotal.TripleWith (EventLang.coreCFG π)
    conditionInterp params Pre cfg Post

/-- **Core total-correctness Hoare triple over an unstructured CFG**, with conditions read
    by evaluation in runtime factories over `factory`. The default is `Core.Factory`. -/
@[expose] def TripleUnstructured (params : InitEnvWFParams)
    (Pre : Imperative.Env Expression → Prop) (cfg : Core.DetCFG)
    (Post : Imperative.Env Expression → Prop)
    (factory : Lambda.Factory CoreLParams := Core.Factory) : Prop :=
  TripleUnstructuredWith π (DenoteBasedInterp factory) params Pre cfg Post

end HoareTotal

end Core.Logic

end -- public section
