/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.WalkCorrect
public import Strata.Transform.ContextualRewrite.CFGPass
import Strata.Util.RelationsProps
import Strata.DL.Imperative.CFGProps
import Strata.DL.Imperative.CFGDominatorsProps
import Strata.DL.Imperative.BigStep.GoalRewriteProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Languages.Core.StatementSemanticsProps
import Strata.Util.ListUtilsProps
import all Strata.Transform.ContextualRewrite
import all Strata.Transform.ContextualRewrite.Rules

/-! # The control-flow-graph driver of contextual rewriting keeps traces

`rewriteCFG` rewrites the goals of the blocks of a control-flow graph. It changes only goals,
each to `true` (`rewriteCFG_goalsReplaced`), and the runs of the rewritten graph correspond to
those of the original, both ways, event for event up to the first assumption that fails
(`rewriteCFG_correspond`, over Core's event semantics for graphs). The hypotheses are those of
the statement walk: the engine is sound in the run's model, the starting facts hold and are
well formed, the expressions are well formed, and the store is typed by a typing at the start
of each block that the annotations of the block agree with (`CFGTyped`).

The two graphs run in lockstep (`step_fwd`, `step_bwd`, `lockstep_fwd`, `lockstep_bwd`): the
same blocks, the same environments, and the same events except for the goals of the
assertions the driver replaces. Such a goal is `true` wherever it has a value, as long as the
assumptions before it hold, by an invariant of the runs of the original graph (`SimSem`):

* at the start of a block, the facts the driver rewrote it under hold (`entryOf`); within it,
  the facts after the commands run so far (`stepCmd_post`); the store is typed by the typing at
  the current point, since a command keeps the store typed by the typing extended with what it
  declares (`typedBy_cmd`), and a jump goes to a block whose typing that typing contains;
* the loop invariant (`LoopInv`): for each block `h` the driver treats as a loop header whose
  loops contain the current block, the store agrees, outside the variables those loops write,
  with a store where the join of the facts on the edges into `h` held.

A jump into a block `t` keeps the invariant (`enter_block`). The facts on the edge hold
(`assumeCond_sound`). When the block left is visited before `t`, those facts are among those
joined at `t` (`Facts.join_sound`). Otherwise it is a later predecessor of `t`, so it is in the
loops of `t`, and the loop invariant gives the entry facts of `t`, which are the join without
the facts that mention a variable the loops write (`Facts.forget_sound`). The loop invariant
moves along the jump because the loops of a header are closed under the edges into their
blocks other than the header (`naturalLoop_edge_closed`), and along a command because a command
writes only the variables it modifies or declares (`modifiedOrDefinedVars_frame`). At the start
of a run the loop invariant holds since the driver treats a block as a loop header only when it
is the entry or the entry is not in its loops.

The graph lemmas are those of `Imperative.CFGProps` and `Imperative.CFGDominatorsProps`,
stated here for the graph: the reverse post-order from the entry has every reachable block, once
(`reversePostorder_complete`, `reversePostorder_nodup`), the predecessor map has every edge
(`predMap_complete`), and `CFG.naturalLoop` has every block that reaches a later predecessor
without passing through the header (`naturalLoop_complete`). The driver itself is read as the
function of `ContextualRewrite.CFGPass` (`rewriteCFG_run_fst_eq`). -/

namespace Core.ContextualRewrite

open Lambda Imperative Imperative.BigStep.GoalRewrite CFGDriver

public section

/-! ## Graphs -/

/-- The graph `cfg` has an edge from the block `a` to the label `b`: `b` is a target of the
    jump of the block `cfg` runs at `a`. -/
@[expose] def CFGEdge (cfg : DetCFG) (a b : String) : Prop :=
  ∃ blk, cfg.blocks.lookup a = some blk ∧ b ∈ blk.transfer.targets

/-- A path of `cfg` from `a` to `b` that does not enter `h`: `a` is not `h`, and no edge of
    the path leads to `h`. -/
@[expose] def ReachAvoiding (cfg : DetCFG) (h a b : String) : Prop :=
  a ≠ h ∧ ReflTrans (fun x y => CFGEdge cfg x y ∧ y ≠ h) a b

/-- A reflexive-transitive path followed by one more step is a path. -/
private theorem reflTrans_snoc {α : Type} {r : α → α → Prop} {a b c : α} (h : ReflTrans r a b)
    (hbc : r b c) : ReflTrans r a c :=
  ReflTrans_Transitive r a b c h (.step b c c hbc (.refl c))

/-- A block that a lookup finds is one of the graph's blocks. -/
private theorem lookup_mem {cfg : DetCFG} {a : String} {blk : BasicBlock String Command Expression}
    (h : cfg.blocks.lookup a = some blk) : (a, blk) ∈ cfg.blocks := by
  obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.mp h
  rw [he]
  exact List.mem_append.mpr (.inr (.head _))

/-- **The reverse post-order from the entry lists every block reachable from it.** -/
theorem reversePostorder_complete {cfg : DetCFG} {l : String}
    (hnd : (cfg.blocks.map (·.1)).Nodup) (hr : ReflTrans (CFGEdge cfg) cfg.entry l)
    (hl : ∃ blk, cfg.blocks.lookup l = some blk) :
    l ∈ Imperative.CFG.reversePostorderFrom cfg.succMap [cfg.entry] := by
  have hkey : ∀ {a}, (∃ blk, cfg.blocks.lookup a = some blk) → cfg.succMap.contains a = true := by
    intro a ⟨blk, hb⟩
    rw [Imperative.CFG.succMap_contains, hb]
    rfl
  -- A walk of the successor map to `a`, followed by a path of `cfg` from `a`, reaches `l`.
  have hreach : ∀ {a ls}, Imperative.CFG.Walk (Imperative.CFG.Edge cfg.succMap) cfg.entry a ls →
      ReflTrans (CFGEdge cfg) a l → Imperative.CFG.Reaches cfg.succMap cfg.entry l := by
    intro a ls hw h
    clear hr hl hkey
    induction h generalizing ls with
    | refl => exact ⟨_, hw⟩
    | step x y z hxy _ ih =>
      obtain ⟨blk, hb, hy⟩ := hxy
      refine ih (hw.step ?_)
      show y ∈ cfg.succMap.getD x []
      rw [Imperative.CFG.succMap_getD hnd, hb]
      exact hy
  have hentry : cfg.succMap.contains cfg.entry = true := by
    cases hr with
    | refl => exact hkey hl
    | step _ _ _ he _ => exact hkey ⟨_, he.choose_spec.1⟩
  exact (Imperative.CFG.reversePostorderFrom_mem_iff hentry l).mpr
    ⟨hkey hl, hreach (.refl _) hr⟩

/-- The reverse post-order from the entry lists each block once. -/
theorem reversePostorder_nodup (cfg : DetCFG) :
    (Imperative.CFG.reversePostorderFrom cfg.succMap [cfg.entry]).Nodup := by
  cases hr : cfg.succMap.contains cfg.entry
  · rw [Imperative.CFG.reversePostorderFrom_of_not_contains hr]; exact List.nodup_nil
  · exact Imperative.CFG.reversePostorderFrom_nodup hr

/-- **The predecessor map has every edge.** -/
theorem predMap_complete {cfg : DetCFG} {a b : String} (h : CFGEdge cfg a b) :
    a ∈ (Imperative.CFG.predMap cfg).getD b [] := by
  obtain ⟨blk, hb, ht⟩ := h
  exact Imperative.CFG.predMap_complete' (lookup_mem hb) ht

/-- **`naturalLoop` is closed under the edges into its blocks other than the header** from
    blocks of `reachable`, and has the header and the sources in `reachable`. -/
private theorem naturalLoop_edge_closed {cfg : DetCFG} {reachable : Std.HashSet String} {h : String}
    {srcs : List String} :
    let loop := CFG.naturalLoop (Imperative.CFG.predMap cfg) reachable
      (CFG.predEdges (Imperative.CFG.predMap cfg)) h srcs
    h ∈ loop ∧ (∀ p ∈ srcs, p ∈ reachable → p ∈ loop) ∧
      ∀ x y, CFGEdge cfg x y → y ∈ loop → y ≠ h → x ∈ reachable → x ∈ loop := by
  obtain ⟨h1, h2, h3⟩ := CFG.naturalLoop_closed (Imperative.CFG.predMap cfg) reachable h srcs
  exact ⟨h1, h2, fun x y he hy hne hx => h3 y hy hne x (predMap_complete he) hx⟩

/-- **`naturalLoop` has every block that reaches a source without passing through the header**,
    when the blocks reachable from the entry are in `reachable`, and the header. -/
theorem naturalLoop_complete {cfg : DetCFG} {reachable : Std.HashSet String} {h : String}
    {srcs : List String}
    (hreach : ∀ x, ReflTrans (CFGEdge cfg) cfg.entry x → (∃ blk, cfg.blocks.lookup x = some blk) →
      x ∈ reachable) :
    let loop := CFG.naturalLoop (Imperative.CFG.predMap cfg) reachable
      (CFG.predEdges (Imperative.CFG.predMap cfg)) h srcs
    h ∈ loop ∧ ∀ b p, ReflTrans (CFGEdge cfg) cfg.entry b → p ∈ srcs →
      (∃ blk, cfg.blocks.lookup p = some blk) → ReachAvoiding cfg h b p → b ∈ loop := by
  obtain ⟨h1, h2, h3⟩ := naturalLoop_edge_closed (cfg := cfg) (reachable := reachable) (h := h)
    (srcs := srcs)
  refine ⟨h1, fun b p hb hp hpb hra => ?_⟩
  obtain ⟨-, hpath⟩ := hra
  clear h1
  induction hpath with
  | refl => exact h2 _ hp (hreach _ hb hpb)
  | step x y z hxy _ ih =>
    obtain ⟨blk, hx, _⟩ := hxy.1
    exact h3 x y hxy.1 (ih (reflTrans_snoc hb hxy.1) hp hpb) hxy.2 (hreach x hb ⟨blk, hx⟩)

/-! ## Stores -/

/-- A variable undefined before an `init` and defined after it is the variable declared, with
    the value given. -/
private theorem initState_new {σ σ' : SemanticStore Expression} {x y : Expression.Ident}
    {v w : Expression.Val} (h : InitState Expression σ x v σ') (hy : σ y = none)
    (hw : σ' y = some w) : y = x ∧ w = v := by
  obtain ⟨_, hx, hother⟩ := h
  by_cases hxy : x = y
  · subst hxy
    rw [hx] at hw
    cases hw
    exact ⟨rfl, rfl⟩
  · rw [hother y hxy, hy] at hw
    cases hw

/-- **A command keeps the store typed**, by the typing extended with the variable it declares
    at its declared type. -/
private theorem typedBy_cmd {π : String → Option Procedure} {M : Expression.Factory}
    {σ σ' : SemanticStore Expression} {c : Command} {evs : List (Event Expression)}
    {Γ : VarTyping Expression} (h : EvalCommandE π M σ c σ' evs) (hσ : TypedBy M Γ σ) :
    TypedBy M (Γ.extend (HasTypedVarsImp.typedDefinedVars (P := Expression) c)) σ' := by
  intro y ty v hΓ hv
  -- A variable bound before keeps the type of its value.
  have kept : ∀ prev, σ y = some prev → Γ y = some ty → HasVal.valueOfTy M v ty := by
    intro prev hy hΓy
    obtain ⟨p', hp', ht⟩ := evalCommandE_preserves_typedAt π h ⟨prev, hy, hσ y ty prev hΓy hy⟩
    rw [hv] at hp'
    cases hp'
    exact ht
  cases h with
  | cmd_sem hc =>
    cases hc with
    | eval_init _ hinit hty _ | eval_init_unconstrained hinit hty _ =>
      simp only [HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars, Cmd.typedDefinedVars]
        at hΓ
      rw [VarTyping.extend_singleton] at hΓ
      simp only at hΓ
      split at hΓ <;> rename_i hyx
      · subst hyx
        cases hΓ
        obtain ⟨_, hx, _⟩ := hinit
        rw [hx] at hv
        cases hv
        exact hty
      · obtain ⟨_, _, hother⟩ := hinit
        rw [hother y (Ne.symm hyx)] at hv
        exact kept v hv hΓ
    | eval_set _ hupd _ _ | eval_set_nondet hupd _ _ =>
      cases hy : σ y with
      | some prev => exact kept prev hy hΓ
      | none => rw [UpdateState_preserves_none hupd hy] at hv; cases hv
    | eval_assert | eval_check | eval_assume | eval_cover => exact kept v hv hΓ
  | call_sem _ _ _ _ hexit | call_abstract_sem _ _ _ _ hexit =>
    cases hy : σ y with
    | some prev => exact kept prev hy hΓ
    | none =>
      obtain ⟨_, _, _, hupd, _⟩ := hexit
      rw [UpdateStates_preserves_none hupd hy] at hv
      cases hv

/-- A store typed by a typing is typed by every typing it contains. -/
private theorem typedBy_mono {M : Expression.Factory} {Γ Γ' : VarTyping Expression}
    {σ : SemanticStore Expression} (hsub : ∀ x ty, Γ' x = some ty → Γ x = some ty)
    (hσ : TypedBy M Γ σ) : TypedBy M Γ' σ :=
  fun x ty v hx hv => hσ x ty v (hsub x ty hx) hv

/-! ## What the driver reads and changes -/

/-- The expressions of the graph that the driver reads satisfy `ok`: those of its commands and
    the conditions of its jumps. -/
@[expose] def CFGExprsOk (ok : Expression.Expr → Prop) (cfg : DetCFG) : Prop :=
  ∀ lb ∈ cfg.blocks, (∀ c ∈ lb.2.cmds, CmdExprsOk ok c) ∧
    ∀ c t f md, lb.2.transfer = .condGoto c t f md → ok c

/-- The typing after the commands `cs` from the typing `Γ`: each command gives the variable it
    declares its declared type. -/
@[expose] def typingAfter (Γ : VarTyping Expression) (cs : List Command) : VarTyping Expression :=
  cs.foldl (fun Γ c => Γ.extend (HasTypedVarsImp.typedDefinedVars (P := Expression) c)) Γ

/-- The annotations of the block `blk` labelled `l` agree with the typing `Γ l` at its start:
    each annotated free-variable occurrence in a command is annotated with its variable's type
    in the typing after the commands before it, and in the condition of the jump, in the typing
    after all its commands; that typing contains the typing at the start of each target. -/
@[expose] def BlockTyped (Γ : String → VarTyping Expression) (l : String)
    (blk : BasicBlock String Command Expression) : Prop :=
  (∀ pre c post, blk.cmds = pre ++ c :: post →
    (typingAfter (Γ l) pre).annotates (HasTypedVarsImp.typedReadVars (P := Expression) c)) ∧
  (∀ c t f md, blk.transfer = .condGoto c t f md →
    (typingAfter (Γ l) blk.cmds).annotates (HasFvars.getTypedFvars (P := Expression) c)) ∧
  ∀ t ∈ blk.transfer.targets, ∀ x ty, Γ t x = some ty → typingAfter (Γ l) blk.cmds x = some ty

/-- **The store `σ` types the annotations of the graph**: there is a typing at the start of each
    block such that the store is typed by that of the entry, and the annotations of each block
    agree with its typing (`BlockTyped`). Within a block, a declaration gives its variable its
    declared type from there on (`typingAfter`), so a name may be declared at two types in two
    blocks, as long as no block reads it where both declarations may reach.

    The theorems about graphs hold from entries whose store is typed so. The gate of graphs
    (`CFGInitEnvWF`), unlike that of statement lists (`BlockInitEnvWF.fvarTypesOk`), has no
    typing field, so they take this as a hypothesis on the entry. A typing field
    (`fvarTypesOk`) in `CFGInitEnvWF` would let the gate supply it; that narrows every theorem
    that uses the gate of graphs, so it is a change of its own. -/
@[expose] def CFGTyped (M : Expression.Factory) (σ : SemanticStore Expression) (cfg : DetCFG) :
    Prop :=
  ∃ Γ : String → VarTyping Expression, TypedBy M (Γ cfg.entry) σ ∧
    ∀ lb ∈ cfg.blocks, BlockTyped Γ lb.1 lb.2

/-- A typing extended with definitions it already gives is unchanged. -/
private theorem extend_eq_self {Γ : VarTyping Expression} {defs : List (CoreIdent × Expression.Ty)}
    (h : ∀ xt ∈ defs, Γ xt.1 = some xt.2) : Γ.extend defs = Γ := by
  funext y
  unfold VarTyping.extend
  split
  · rename_i d hd
    have hmem := List.mem_of_find?_eq_some hd
    have hy : d.1 = y := by simpa using List.find?_some hd
    rw [← hy, h d hmem]
  · rfl

/-- **One typing of the whole graph is a typing at each block**: a store typed by a typing that
    every annotation of the graph agrees with, and that gives each declared variable its
    declared type, types the annotations of the graph. -/
theorem CFGTyped.of_uniform {M : Expression.Factory} {σ : SemanticStore Expression}
    {cfg : DetCFG} (Γ : VarTyping Expression) (hσ : TypedBy M Γ σ)
    (h : ∀ lb ∈ cfg.blocks,
      (∀ c ∈ lb.2.cmds, Γ.annotates (HasTypedVarsImp.typedReadVars (P := Expression) c) ∧
        ∀ xt ∈ HasTypedVarsImp.typedDefinedVars (P := Expression) c, Γ xt.1 = some xt.2) ∧
      ∀ c t f md, lb.2.transfer = .condGoto c t f md →
        Γ.annotates (HasFvars.getTypedFvars (P := Expression) c)) :
    CFGTyped M σ cfg := by
  have hafter : ∀ cs : List Command, (∀ c ∈ cs, ∀ xt ∈ HasTypedVarsImp.typedDefinedVars
      (P := Expression) c, Γ xt.1 = some xt.2) → typingAfter Γ cs = Γ := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [typingAfter, List.foldl_cons] at ih ⊢
      rw [extend_eq_self (hcs c (.head _))]
      exact ih fun c' hc' => hcs c' (.tail _ hc')
  refine ⟨fun _ => Γ, hσ, fun lb hlb => ?_⟩
  have hdefs := fun c hc => ((h lb hlb).1 c hc).2
  refine ⟨fun pre c post hcmds => ?_, fun c t f md htr => ?_, fun t _ x ty hx => ?_⟩
  · rw [hafter pre fun c' hc' => hdefs c' (by rw [hcmds]; simp [hc'])]
    exact ((h lb hlb).1 c (by rw [hcmds]; simp)).1
  · rw [hafter _ hdefs]
    exact (h lb hlb).2 c t f md htr
  · rw [hafter _ hdefs]
    exact hx

/-- The graph `cfg'` is `cfg` with the goals of some `assert`s replaced by `true`: the same
    entry, and the same blocks in the same order, with the same jumps, related commands and the
    same metadata (so the same loop invariants). -/
@[expose] def CFGGoalsReplaced (cfg cfg' : DetCFG) : Prop :=
  cfg'.entry = cfg.entry ∧
  List.Rel₂ (fun lb lb' => lb'.1 = lb.1 ∧ lb'.2.transfer = lb.2.transfer ∧
    List.Rel₂ CmdGoalReplaced lb.2.cmds lb'.2.cmds ∧ lb'.2.md = lb.2.md) cfg.blocks cfg'.blocks

/-- The goal `replaceGoal` writes is the original goal or `true`. -/
private theorem replaceGoal_value (env : Env Theories) (fs : Facts) (e : Expression.Expr) (c : Counts) :
    ((replaceGoal env fs e).run c).1 = e ∨ ((replaceGoal env fs e).run c).1 = .true valueLoc := by
  unfold replaceGoal
  repeat' split
  all_goals first | exact .inl rfl | exact .inr rfl

/-- The command the walk writes is the command, or the same `assert` or `check` with the goal
    `true`. -/
private theorem cmdOut_goalReplaced (env : Env Theories) (fs : Facts) (x : Command) :
    CmdGoalReplaced x (cmdOut env fs x).1 := by
  unfold cmdOut stepCmd
  split
  · rename_i l e md
    show CmdGoalReplaced _ (.cmd (.assert l ((replaceGoal env fs e).run {}).1 md))
    rcases replaceGoal_value env fs e {} with h | h <;> rw [h]
    · exact .same
    · exact .assert
  · rename_i l e md
    show CmdGoalReplaced _ (.cmd (.check l ((replaceGoal env fs e).run {}).1 md))
    rcases replaceGoal_value env fs e {} with h | h <;> rw [h]
    · exact .same
    · exact .check
  all_goals first
    | exact .same
    | (unfold defineVar; split <;> exact .same)

/-- Walking commands changes only goals, each to `true`. -/
private theorem walkCmds_goalsReplaced (env : Env Theories) (fs : Facts) (xs : List Command) :
    List.Rel₂ CmdGoalReplaced xs (walkCmds env fs xs).1 := by
  induction xs generalizing fs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (cmdOut_goalReplaced env fs x) (ih _)

/-- A graph that passes the driver's duplicate-label check has distinct labels. -/
private theorem labels_nodup_of_not_dup {cfg : DetCFG} (h : hasDupLabels cfg = false) :
    (cfg.blocks.map (·.1)).Nodup := by
  apply nodup_of_size_ofList
  simpa [hasDupLabels] using h

/-- **The driver changes only goals**: the graph `rewriteCFG` writes is the original with, at
    most, some `assert` goals replaced by `true`; every block, label, jump and other command is
    kept, in order. -/
theorem rewriteCFG_goalsReplaced (env : Env Theories) (fs : Facts) (cfg : DetCFG)
    (c : Counts) : CFGGoalsReplaced cfg ((rewriteCFG env fs cfg).run c).1 := by
  rw [rewriteCFG_run_fst_eq]
  cases hd : hasDupLabels cfg
  · rw [driverOut_eq (reversePostorder_nodup cfg) (labels_nodup_of_not_dup hd)]
    refine ⟨rfl, List.Rel₂.self_map _ _ fun x _ => ⟨rfl, rfl, walkCmds_goalsReplaced .., rfl⟩⟩
  · simp only [driverOut, hd, ↓reduceIte]
    exact ⟨rfl, List.Rel₂.refl (fun _ => ⟨rfl, rfl, List.Rel₂.refl (fun _ => .same) _, rfl⟩) _⟩

/-- The graph the phase writes for the body `cfg` from the facts `fs`: the driver's, with the
    engine off when the expressions of `cfg` are too large (`Env.forExprs`). -/
@[expose] def walkCFG (env : Env Theories) (fs : Facts) (cfg : DetCFG) : DetCFG :=
  ((rewriteCFG (env.forExprs (cfgExprs cfg)) fs cfg).run {}).1

/-- What the driver writes does not depend on the counts it starts from. -/
theorem rewriteCFG_run_fst (env : Env Theories) (fs : Facts) (cfg : DetCFG) (c c' : Counts) :
    ((rewriteCFG env fs cfg).run c).1 = ((rewriteCFG env fs cfg).run c').1 := by
  rw [rewriteCFG_run_fst_eq, rewriteCFG_run_fst_eq]

/-! ## Traces -/

/-- **The runs of the graph `cfg'` from `ρ` correspond to those of `cfg`, both ways**, over
    Core's event semantics for graphs, as `TracesCorrespond` says for statement lists. A graph
    ends only at `finish`. -/
structure CFGTracesCorrespond (π : String → Option Procedure) (cfg cfg' : DetCFG)
    (ρ : Imperative.Env Expression) : Prop where
  fwd : ∀ c tr, StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg cfg.entry ρ) tr c →
    ∃ c' tr', StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg' cfg'.entry ρ) tr' c' ∧
      UpToFailedAssume EvRel tr tr'
  fwdTerminal : ∀ ρ' tr,
    StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg cfg.entry ρ) tr (.terminal ρ') →
    ∃ tr', StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg' cfg'.entry ρ) tr'
      (.terminal ρ') ∧ UpToFailedAssume EvRel tr tr'
  bwd : ∀ c tr, StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg' cfg'.entry ρ) tr c →
    ∃ c' tr', StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg cfg.entry ρ) tr' c' ∧
      UpToFailedAssume (fun e' e => EvRel e e') tr tr'
  bwdTerminal : ∀ ρ' tr,
    StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg' cfg'.entry ρ) tr (.terminal ρ') →
    ∃ tr', StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg cfg.entry ρ) tr'
      (.terminal ρ') ∧ UpToFailedAssume (fun e' e => EvRel e e') tr tr'

/-! ### Facts of the driver -/

/-- The entry facts of a block are well formed when the facts at the entry and on the edges into
    it are. -/
private theorem entryFacts_wf {F : Lambda.Factory CoreLParams} {fs : Facts} {cfg : DetCFG}
    {inc : Std.HashMap String (List Facts)} {l : String} (hfs : fs.WF F)
    (hinc : ∀ f ∈ inc.getD l [], f.WF F) : (entryFacts fs (CFGMaps.of cfg) inc l).WF F := by
  have hj : (joinedFacts fs (CFGMaps.of cfg) inc l).WF F := by
    refine Facts.foldl_join_wf (fun f hf => ?_) (Facts.wf_unreachable F)
    rcases List.mem_append.mp hf with hf | hf
    · split at hf
      · rcases List.mem_singleton.mp hf with rfl; exact hfs
      · cases hf
    · exact hinc f hf
  rw [entryFacts_eq]
  split
  · exact hj
  · split
    · exact Facts.forget_wf hj _
    · exact Facts.wf_empty F

/-- Walking well-formed commands from well-formed facts ends with well-formed facts. -/
private theorem walkCmds_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {F : Facts} {cs : List Command}
    (hF : F.WF env.functions) (hok : ∀ c ∈ cs, CmdExprsOk (WalkExprOk env.functions) c) :
    (walkCmds env F cs).2.WF env.functions := by
  induction cs generalizing F with
  | nil => exact hF
  | cons c cs ih =>
    exact ih (stepCmd_wf hE hF (hok c (.head _)) {}) fun c' hc => hok c' (.tail _ hc)

/-- Walking `xs ++ ys` walks `xs`, then `ys` from the facts after `xs`. -/
private theorem walkCmds_append (env : Env Theories) (F : Facts) (xs ys : List Command) :
    walkCmds env F (xs ++ ys) = ((walkCmds env F xs).1 ++ (walkCmds env (walkCmds env F xs).2 ys).1,
      (walkCmds env (walkCmds env F xs).2 ys).2) := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih => simp [walkCmds, ih]

/-- The facts after `assumeFact` are those of `Facts.assume`, or the dead facts unchanged. -/
private theorem assumeFact_value (env : Env Theories) (F : Facts) (e : Expression.Expr) :
    ((assumeFact env F e).run {}).1 = if F.isDead then F else F.assume env e := by
  unfold assumeFact
  split <;> rfl

/-- The edges out of a conditional jump carry the condition to the first target and its
    negation to the second, or the facts unchanged when both targets are the same. -/
private theorem edgeOut_condGoto (env : Env Theories) (F : Facts) (c : Expression.Expr) (t f : String)
    (md : MetaData Expression) :
    edgeOut env F (.condGoto c t f md) = if t == f then [(t, F)] else
      [(t, ((assumeFact env F c).run {}).1), (f, ((assumeFact env F (mkNot c)).run {}).1)] := by
  cases h : t == f
  · simp only [edgeOut, edgeFacts, h, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_of_fst rfl, run_bind_of_fst (assumeFact_countFree env F (mkNot c) _ {})]
    rfl
  · simp only [edgeOut, edgeFacts, h, ↓reduceIte]
    rfl

/-- A block that finishes has no edge out. -/
private theorem edgeOut_finish (env : Env Theories) (F : Facts) (md : MetaData Expression) :
    edgeOut env F (.finish md) = [] := by
  simp only [edgeOut, edgeFacts]
  rfl

/-- The edges out of a nondeterministic jump carry the facts at the end of the block. -/
private theorem edgeOut_nondetGoto (env : Env Theories) (F : Facts) (t f : String)
    (md : MetaData Expression) :
    edgeOut env F (.nondetGoto t f md) = if t == f then [(t, F)] else [(t, F), (f, F)] := by
  simp only [edgeOut, edgeFacts]
  split <;> rfl

/-- Assuming a well-formed expression keeps the facts well formed. -/
private theorem assumeFact_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {F : Facts} (hF : F.WF env.functions)
    {e : Expression.Expr} (he : env.enabled = true → OpsConsistentR env.functions e) :
    ((assumeFact env F e).run {}).1.WF env.functions := by
  rw [assumeFact_value]
  split
  · exact hF
  · cases hen : env.enabled
    · rw [Facts.assume_disabled hen]; exact hF
    · exact Facts.assume_wf hE hF (he hen)

/-- The facts on the edges out of a block are well formed when those at its end and its jump's
    condition are. -/
private theorem edgeOut_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {F : Facts}
    {tr : TransferCmd String Expression} (hF : F.WF env.functions)
    (hok : ∀ c t f md, tr = .condGoto c t f md → WalkExprOk env.functions c) :
    ∀ p ∈ edgeOut env F tr, p.2.WF env.functions := by
  cases tr with
  | finish md => simp [edgeOut_finish]
  | nondetGoto t f md =>
    rw [edgeOut_nondetGoto]
    split
    · simp only [List.mem_singleton]; rintro p rfl; exact hF
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl) <;> exact hF
  | condGoto c t f md =>
    have hc := (hok c t f md rfl).1
    rw [edgeOut_condGoto]
    split
    · simp only [List.mem_singleton]; rintro p rfl; exact hF
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · exact assumeFact_wf hE hF fun _ => hc
      · exact assumeFact_wf hE hF fun hen => show OpsConsistentR _ (.app _ boolNotOp c) from
          .app (hE.negation hen).2 hc

/-- **The facts on the edge a jump takes hold** where the facts at the end of the block hold. -/
private theorem edgeOut_sound {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {σ : SemanticStore Expression}
    {F : Facts} (hF : F.Holds M σ) (hwf : F.WF env.functions) {c : Expression.Expr}
    {t f : String} {md : MetaData Expression} (hok : WalkExprOk env.functions c)
    (hag : AnnotationsAgree σ c) (b : Bool)
    (hb : Expression.eval M σ c = some (boolVal M b)) :
    ∃ F', ((if b then t else f), F') ∈ edgeOut env F (.condGoto c t f md) ∧ F'.Holds M σ := by
  rw [edgeOut_condGoto]
  have hs := assumeCond_sound hE hF hwf (c := .det c) hok hag b (fun e he => by cases he; exact hb) {}
  split <;> rename_i htf
  · refine ⟨F, ?_, hF⟩
    have : t = f := by simpa using htf
    subst this
    cases b <;> simp
  · cases b
    · exact ⟨_, .tail _ (.head _), hs.1⟩
    · exact ⟨_, .head _, hs.1⟩

/-! ### The graph the driver writes -/

/-- For distinct labels, the driver's block map finds the block a lookup finds. -/
private theorem cfgBlocks_get? {cfg : DetCFG} (hlab : (cfg.blocks.map (·.1)).Nodup) (l : String) :
    (cfgBlocks cfg).get? l = cfg.blocks.lookup l := by
  rw [Std.HashMap.get?_eq_getElem?, cfgBlocks_eq, ofList_getElem?_eq_lookup hlab]

/-- Looking up a key in a list mapped by a function that keeps keys gives the mapped value. -/
private theorem lookup_map_fst {β γ : Type} (xs : List (String × β)) (g : String × β → String × γ)
    (hg : ∀ x, (g x).1 = x.1) (l : String) :
    (xs.map g).lookup l = (xs.lookup l).map fun b => (g (l, b)).2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨m, b⟩ := x
    have hm : g (m, b) = (m, (g (m, b)).2) := Prod.ext (hg _) rfl
    simp only [List.map_cons, List.lookup_cons]
    rw [hm, List.lookup_cons]
    cases h : l == m
    · exact ih
    · have : l = m := by simpa using h
      subst this
      rfl

/-- For distinct labels, the driver's write map gives each block the variables its commands
    modify or declare. -/
private theorem cfgWrites_getD {cfg : DetCFG} (hlab : (cfg.blocks.map (·.1)).Nodup) {l : String}
    {blk : BasicBlock String Command Expression} (h : cfg.blocks.lookup l = some blk) :
    (cfgWrites cfg).getD l [] = blk.cmds.flatMap Command.modifiedOrDefinedVars := by
  rw [Std.HashMap.getD_eq_getD_getElem?, cfgWrites_eq, ofList_getElem?_eq_lookup,
    lookup_map_fst _ _ ?hg, h]
  · rfl
  case hg => intro x; rfl
  · rw [List.map_map]; exact hlab

/-- A command of a block of a loop writes only variables the loop writes. -/
private theorem writes_sub_loopWrites {cfg : DetCFG} (hlab : (cfg.blocks.map (·.1)).Nodup) {h l : String}
    {blk : BasicBlock String Command Expression} (hb : cfg.blocks.lookup l = some blk)
    (hl : l ∈ loopOf (CFGMaps.of cfg) h) {c : Command} (hc : c ∈ blk.cmds) {x : CoreIdent}
    (hx : x ∈ Command.modifiedOrDefinedVars c) : x ∈ loopWrites (CFGMaps.of cfg) h := by
  unfold loopWrites
  refine List.mem_flatMap.mpr ⟨l, Std.HashSet.mem_toList.mpr hl, ?_⟩
  rw [maps_writes, cfgWrites_getD hlab hb]
  exact List.mem_flatMap.mpr ⟨c, hc, hx⟩

/-- Every block reachable from the entry is visited. -/
private theorem mem_rpo {cfg : DetCFG} (hlab : (cfg.blocks.map (·.1)).Nodup) {l : String}
    (hr : ReflTrans (CFGEdge cfg) cfg.entry l) {blk : BasicBlock String Command Expression}
    (hb : cfg.blocks.lookup l = some blk) : l ∈ cfgRpo cfg :=
  reversePostorder_complete hlab hr ⟨blk, hb⟩

/-- A block is reachable for the driver when it is in the reverse post-order. -/
private theorem cfgReachable_mem {cfg : DetCFG} {l : String} : l ∈ cfgReachable cfg ↔ l ∈ cfgRpo cfg := by
  simp [cfgReachable_eq]

/-- The facts the first pass records on the edges are well formed. -/
private theorem incoming_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {fs : Facts} {cfg : DetCFG}
    (hfs : fs.WF env.functions) (hlab : (cfg.blocks.map (·.1)).Nodup)
    (hok : CFGExprsOk (WalkExprOk env.functions) cfg) (k : Nat) :
    ∀ t f, f ∈ (passAfter env fs cfg ((cfgRpo cfg).take k)).1.getD t [] →
      f.WF env.functions := by
  induction k with
  | zero => intro t f hf; simp [passAfter] at hf
  | succ k ih =>
    by_cases hk : k < (cfgRpo cfg).length
    · rw [passAfter_take_succ hk]
      rw [visitOut_eq]
      split <;> rename_i blk hb
      · intro t f hf
        rw [addEdges_mem] at hf
        rcases hf with hf | ⟨hf, -⟩
        · exact ih t f hf
        · rw [cfgBlocks_get? hlab] at hb
          have hmem := lookup_mem hb
          refine edgeOut_wf hE ?_ (hok _ hmem).2 _ hf
          exact walkCmds_wf hE (entryFacts_wf hfs (ih _)) (hok _ hmem).1
      · exact ih
    · have : (cfgRpo cfg).take (k + 1) = (cfgRpo cfg).take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [this]
      exact ih

/-- The facts a block is rewritten under are well formed, when the facts at the entry and the
    graph's expressions are. -/
private theorem entryOf_wf {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {fs : Facts} {cfg : DetCFG}
    (hfs : fs.WF env.functions) (hlab : (cfg.blocks.map (·.1)).Nodup)
    (hok : CFGExprsOk (WalkExprOk env.functions) cfg) (l : String) :
    (entryOf env fs cfg l).WF env.functions :=
  entryFacts_wf hfs (incoming_wf hE hfs hlab hok _ l)

/-! ### The invariant -/

/-- The driver treats `h` as a loop header with loops. -/
@[expose] def IsHdr (cfg : DetCFG) (h : String) : Prop :=
  (laterPreds (CFGMaps.of cfg) h).isEmpty = false ∧ isHeader (CFGMaps.of cfg) h = true

/-- **The loop invariant at `l` in the store `σ`**: for each loop header `h` whose loops have
    `l`, the store agrees, outside the variables the loops write, with one where the join of
    the facts on the edges into `h` holds. -/
@[expose] def LoopInv (env : Env Theories) (fs : Facts) (cfg : DetCFG) (M : Expression.Factory)
    (σ : SemanticStore Expression) (l : String) : Prop :=
  ∀ h ∈ cfgRpo cfg, IsHdr cfg h → l ∈ loopOf (CFGMaps.of cfg) h →
    ∃ σ0, (joinedFacts fs (CFGMaps.of cfg) (stateBefore env fs cfg h).1 h).Holds M σ0 ∧
      ∀ x, x ∉ loopWrites (CFGMaps.of cfg) h → σ x = σ0 x

/-- The entry facts of a visited block hold where the loop invariant holds and, when the block
    has no later predecessor, the join of the facts on its edges. -/
private theorem entryOf_holds {env : Env Theories} {fs : Facts} {cfg : DetCFG} {M : Expression.Factory}
    {σ : SemanticStore Expression} {t : String} (ht : t ∈ cfgRpo cfg)
    (hj : (laterPreds (CFGMaps.of cfg) t).isEmpty = true →
      (joinedFacts fs (CFGMaps.of cfg) (stateBefore env fs cfg t).1 t).Holds M σ)
    (hinv : LoopInv env fs cfg M σ t) : (entryOf env fs cfg t).Holds M σ := by
  unfold entryOf
  rw [entryFacts_eq]
  split <;> rename_i hl
  · exact hj hl
  · split <;> rename_i hh
    · have hl' : (laterPreds (CFGMaps.of cfg) t).isEmpty = false := by simpa using hl
      obtain ⟨σ0, h0, hag⟩ := hinv t ht ⟨hl', hh⟩ (CFG.naturalLoop_closed _ _ _ _).1
      exact Facts.forget_sound h0 _ hag
    · exact Facts.holds_empty M σ

/-! ### Commands of the rewritten graph -/

/-- An `assert` keeps the store and emits one assertion event. -/
private theorem assert_inv {π : String → Option Procedure} {M : Expression.Factory}
    {σ σ' : SemanticStore Expression} {l : String} {e : Expression.Expr}
    {md : MetaData Expression} {evs : List (Event Expression)}
    (h : EvalCommandE π M σ (.cmd (.assert l e md)) σ' evs) :
    σ' = σ ∧ evs = [.assert { factory := M, store := σ, label := l, expr := e, metadata := md }] := by
  cases h with
  | cmd_sem hc => cases hc; exact ⟨rfl, rfl⟩

/-- A `check` keeps the store and emits one check event. -/
private theorem check_inv {π : String → Option Procedure} {M : Expression.Factory}
    {σ σ' : SemanticStore Expression} {l : String} {e : Expression.Expr}
    {md : MetaData Expression} {evs : List (Event Expression)}
    (h : EvalCommandE π M σ (.cmd (.check l e md)) σ' evs) :
    σ' = σ ∧
      evs = [.check { factory := M, store := σ, label := l, expr := e, metadata := md }] := by
  cases h with
  | cmd_sem hc => cases hc; exact ⟨rfl, rfl⟩

/-- The events of a command and of its rewrite: the same, or the same assertion or check with the
    goal `true`. -/
@[expose] def EvsMatch (M : Expression.Factory) (σ : SemanticStore Expression) (c : Command)
    (evs evs' : List (Event Expression)) : Prop :=
  evs' = evs ∨
  (∃ l e md, c = .cmd (.assert l e md) ∧
    evs = [.assert { factory := M, store := σ, label := l, expr := e, metadata := md }] ∧
    evs' = [.assert
      { factory := M, store := σ, label := l, expr := .true valueLoc, metadata := md }]) ∨
  ∃ l e md, c = .cmd (.check l e md) ∧
    evs = [.check { factory := M, store := σ, label := l, expr := e, metadata := md }] ∧
    evs' = [.check { factory := M, store := σ, label := l, expr := .true valueLoc, metadata := md }]

/-- A step of a command is matched by a step of the command with its goal replaced, to the same
    store. -/
private theorem cmd_fwd {π : String → Option Procedure} {M : Expression.Factory}
    {σ σ' : SemanticStore Expression} {c c' : Command} {evs : List (Event Expression)}
    (hr : CmdGoalReplaced c c') (h : EvalCommandE π M σ c σ' evs) :
    ∃ evs', EvalCommandE π M σ c' σ' evs' ∧ EvsMatch M σ c evs evs' := by
  cases hr with
  | same => exact ⟨evs, h, .inl rfl⟩
  | assert =>
    obtain ⟨rfl, rfl⟩ := assert_inv h
    exact ⟨_, .cmd_sem .eval_assert, .inr (.inl ⟨_, _, _, rfl, rfl, rfl⟩)⟩
  | check =>
    obtain ⟨rfl, rfl⟩ := check_inv h
    exact ⟨_, .cmd_sem .eval_check, .inr (.inr ⟨_, _, _, rfl, rfl, rfl⟩)⟩

/-- A step of a command with its goal replaced is matched by a step of the original command, to
    the same store. -/
private theorem cmd_bwd {π : String → Option Procedure} {M : Expression.Factory}
    {σ σ' : SemanticStore Expression} {c c' : Command} {evs' : List (Event Expression)}
    (hr : CmdGoalReplaced c c') (h : EvalCommandE π M σ c' σ' evs') :
    ∃ evs, EvalCommandE π M σ c σ' evs ∧ EvsMatch M σ c evs evs' := by
  cases hr with
  | same => exact ⟨evs', h, .inl rfl⟩
  | assert =>
    obtain ⟨rfl, rfl⟩ := assert_inv h
    exact ⟨_, .cmd_sem .eval_assert, .inr (.inl ⟨_, _, _, rfl, rfl, rfl⟩)⟩
  | check =>
    obtain ⟨rfl, rfl⟩ := check_inv h
    exact ⟨_, .cmd_sem .eval_check, .inr (.inr ⟨_, _, _, rfl, rfl, rfl⟩)⟩

/-- Matching events lists have the same length. -/
private theorem evsMatch_length {M : Expression.Factory} {σ : SemanticStore Expression} {c : Command}
    {evs evs' : List (Event Expression)} (h : EvsMatch M σ c evs evs') :
    evs.length = evs'.length := by
  rcases h with rfl | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ <;> rfl

/-- The assumptions of matching events hold together: those of the original do when those of
    the rewrite do. -/
private theorem evsMatch_assumeOk {M : Expression.Factory} {σ : SemanticStore Expression} {c : Command}
    {evs evs' : List (Event Expression)} (h : EvsMatch M σ c evs evs') (h' : AssumeOk evs') :
    AssumeOk evs := by
  rcases h with rfl | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
  · exact h'
  · intro a ha; simp at ha
  · intro a ha; simp at ha

/-- The events correspond by `EvRel` when the goal of a replaced assertion or check is `true`
    wherever it has a value. -/
private theorem evsMatch_evRel {M : Expression.Factory} {σ : SemanticStore Expression} {c : Command}
    {evs evs' : List (Event Expression)} (h : EvsMatch M σ c evs evs')
    (hg : ∀ l e md, (c = .cmd (.assert l e md) ∨ c = .cmd (.check l e md)) →
      ∀ v, Expression.eval M σ e = some v → v = HasBool.ttVal M) : List.Rel₂ EvRel evs evs' := by
  rcases h with rfl | ⟨l, e, md, rfl, rfl, rfl⟩ | ⟨l, e, md, rfl, rfl, rfl⟩
  · exact List.Rel₂.refl evRel_refl _
  · refine .cons ⟨rfl, rfl, rfl, rfl, fun v hv => ?_⟩ .nil
    rw [hg l e md (.inl rfl) v hv]
    exact eval_true M σ
  · refine .cons ⟨rfl, rfl, rfl, rfl, fun v hv => ?_⟩ .nil
    rw [hg l e md (.inr rfl) v hv]
    exact eval_true M σ

/-! ### Entering a block -/

/-- An element of a list without duplicates is among its first `k` exactly when its index is
    below `k`. -/
private theorem mem_take_iff_idxOf {l : List String} (hnd : l.Nodup) {b : String} (hb : b ∈ l)
    (k : Nat) : b ∈ l.take k ↔ l.idxOf b < k := by
  constructor
  · intro h
    obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_take] at hik
    simp only [List.length_take] at hi
    rw [← hik, hnd.idxOf_getElem]
    omega
  · intro _
    have hlt := List.idxOf_lt_length_of_mem hb
    refine List.mem_iff_getElem.mpr ⟨l.idxOf b, by simp; omega, ?_⟩
    rw [List.getElem_take, List.getElem_idxOf hlt]

/-- The driver's order number of a reachable block is its index in the reverse post-order. -/
private theorem cfgOrder_getD {cfg : DetCFG} (hnd : (cfgRpo cfg).Nodup) {l : String}
    (hl : l ∈ cfgRpo cfg) : (cfgOrder cfg).getD l 0 = (cfgRpo cfg).idxOf l := by
  rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, cfgOrder_get? hnd,
    ite_eq_left hl]
  rfl

/-- **Entering a block from an edge**: where the facts on the edge from `l` to `t` and the loop
    invariant at `l` hold, the entry facts of `t` and the loop invariant at `t` hold. A
    predecessor visited before `t` recorded the edge's facts at `t`; one visited after it, or
    `t` itself, is in the loops of `t`, whose invariant then gives the entry facts. -/
private theorem enter_block {env : Env Theories} {fs : Facts} {cfg : DetCFG} {M : Expression.Factory}
    {σ : SemanticStore Expression} (hlab : (cfg.blocks.map (·.1)).Nodup) {l t : String}
    {blk : BasicBlock String Command Expression} (hl : l ∈ cfgRpo cfg)
    (hb : cfg.blocks.lookup l = some blk) (hedge : CFGEdge cfg l t) {F : Facts}
    (hF : (t, F) ∈ edgeOut env (exitOf env fs cfg l blk) blk.transfer) (hh : F.Holds M σ)
    (hinv : LoopInv env fs cfg M σ l) :
    (t ∈ cfgRpo cfg → (entryOf env fs cfg t).Holds M σ) ∧ LoopInv env fs cfg M σ t := by
  have hnd := reversePostorder_nodup cfg
  have hlr : l ∈ cfgReachable cfg := cfgReachable_mem.mpr hl
  -- A predecessor visited before `t` recorded the facts on the edge.
  have key : t ∈ cfgRpo cfg → (cfgRpo cfg).idxOf l < (cfgRpo cfg).idxOf t →
      (joinedFacts fs (CFGMaps.of cfg) (stateBefore env fs cfg t).1 t).Holds M σ := by
    intro ht hlt
    have hmem : F ∈ (stateBefore env fs cfg t).1.getD t [] := by
      unfold stateBefore
      rw [passAfter_incoming hnd]
      refine ⟨l, (mem_take_iff_idxOf hnd hl _).mpr hlt, blk, ?_, hF, ?_⟩
      · rw [cfgBlocks_get? hlab, hb]
      · rw [cfgOrder_get? hnd, ite_eq_left ht, cfgOrder_getD hnd hl]
        simpa using hlt
    exact Facts.foldl_join_sound (List.mem_append.mpr (.inr hmem)) hh _
  -- A predecessor visited after `t`, or `t` itself, is in the loops of `t`.
  have later : t ∈ cfgRpo cfg → (cfgRpo cfg).idxOf t ≤ (cfgRpo cfg).idxOf l →
      l ∈ laterPreds (CFGMaps.of cfg) t := by
    intro ht hle
    refine List.mem_filter.mpr ⟨predMap_complete hedge, ?_⟩
    rw [maps_order, cfgOrder_get? hnd, ite_eq_left hl, cfgOrder_getD hnd ht]
    simpa using hle
  have hinvt : LoopInv env fs cfg M σ t := by
    intro h hR hH ht'
    by_cases hht : h = t
    · subst hht
      by_cases hlt : (cfgRpo cfg).idxOf l < (cfgRpo cfg).idxOf h
      · exact ⟨σ, key hR hlt, fun _ _ => rfl⟩
      · exact hinv h hR hH
          ((CFG.naturalLoop_closed _ _ _ _).2.1 l (later hR (by omega)) hlr)
    · exact hinv h hR hH ((naturalLoop_edge_closed (cfg := cfg)).2.2 l t hedge ht' (Ne.symm hht) hlr)
  refine ⟨fun ht => entryOf_holds ht (fun hempty => ?_) hinvt, hinvt⟩
  by_cases hlt : (cfgRpo cfg).idxOf l < (cfgRpo cfg).idxOf t
  · exact key ht hlt
  · have hlate := later ht (by omega)
    rw [List.isEmpty_iff] at hempty
    rw [hempty] at hlate
    cases hlate

/-- At the start, the entry facts of the entry and the loop invariant there hold. -/
private theorem enter_entry {env : Env Theories} {fs : Facts} {cfg : DetCFG} {M : Expression.Factory}
    {σ : SemanticStore Expression} (hfs : fs.Holds M σ) :
    (cfg.entry ∈ cfgRpo cfg → (entryOf env fs cfg cfg.entry).Holds M σ) ∧
      LoopInv env fs cfg M σ cfg.entry := by
  have hj : (joinedFacts fs (CFGMaps.of cfg) (stateBefore env fs cfg cfg.entry).1 cfg.entry).Holds M σ :=
    Facts.foldl_join_sound (List.mem_append.mpr (.inl (by simp [maps_entry]))) hfs _
  have hinv : LoopInv env fs cfg M σ cfg.entry := by
    intro h _ hH he
    have hh : h = cfg.entry := by
      have hhdr := hH.2
      simp only [isHeader, maps_entry, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hhdr
      rcases hhdr with h1 | h1
      · exact h1
      · have : (loopOf (CFGMaps.of cfg) h).contains cfg.entry = true := Std.HashSet.contains_iff_mem.mpr he
        rw [this] at h1
        cases h1
    subst hh
    exact ⟨σ, hj, fun _ _ => rfl⟩
  exact ⟨fun ht => entryOf_holds ht (fun _ => hj) hinv, hinv⟩

/-! ### The simulation -/

/-- What the driver's correctness needs of the graph: the engine is sound, the facts it starts
    from are well formed, the labels are distinct, the expressions are well formed, and the
    annotations of each block agree with the typing `Γ` at its start. -/
structure DriverOk (env : Env Theories) (M : Expression.Factory) (fs : Facts) (cfg : DetCFG)
    (Γ : String → VarTyping Expression) : Prop where
  sound : env.Sound M.model.tcInterp M.model.opInterp
  wf : fs.WF env.functions
  lab : (cfg.blocks.map (·.1)).Nodup
  ok : CFGExprsOk (WalkExprOk env.functions) cfg
  typed : ∀ lb ∈ cfg.blocks, BlockTyped Γ lb.1 lb.2

/-- A configuration of a run of `cfg` and one of the graph the driver writes: at the same
    reachable block, or the same point of it, in the same environment, with the commands left
    of the rewritten block those the driver writes for the commands left of the original, from
    the facts after the commands run so far; or both ended in the same environment. -/
@[expose] def SimRel (env : Env Theories) (fs : Facts) (cfg : DetCFG) (M : Expression.Factory) :
    CFGConfig String Command Expression → CFGConfig String Command Expression → Prop
  | .atBlock g l ρ1, .atBlock g' l' ρ1' => g = cfg ∧ g' = driverOut env fs cfg ∧ l' = l ∧
      ρ1' = ρ1 ∧ ρ1.factory = M ∧ ReflTrans (CFGEdge cfg) cfg.entry l
  | .inBlock g l cs tr ρ1, .inBlock g' l' cs' tr' ρ1' => g = cfg ∧ g' = driverOut env fs cfg ∧
      l' = l ∧ ρ1' = ρ1 ∧ tr' = tr ∧ ρ1.factory = M ∧ ReflTrans (CFGEdge cfg) cfg.entry l ∧
      ∃ blk pre, cfg.blocks.lookup l = some blk ∧ tr = blk.transfer ∧ blk.cmds = pre ++ cs ∧
        cs' = (walkCmds env (walkCmds env (entryOf env fs cfg l) pre).2 cs).1
  | .terminal ρ1, .terminal ρ1' => ρ1' = ρ1
  | _, _ => False

/-- **The invariant of a run of `cfg` whose assumptions hold**: the store is typed by the typing
    at the current point (`Γ` at the start of a block, then `typingAfter` the commands run so
    far), the loop invariant holds at the current block, and so do its entry facts when at its
    start, or the facts after the commands run so far. -/
@[expose] def SimSem (env : Env Theories) (fs : Facts) (cfg : DetCFG) (M : Expression.Factory)
    (Γ : String → VarTyping Expression) : CFGConfig String Command Expression → Prop
  | .atBlock _ l ρ1 => TypedBy M (Γ l) ρ1.store ∧
      (l ∈ cfgRpo cfg → (entryOf env fs cfg l).Holds M ρ1.store) ∧
      LoopInv env fs cfg M ρ1.store l
  | .inBlock _ l cs _ ρ1 =>
      (∀ blk pre, cfg.blocks.lookup l = some blk → blk.cmds = pre ++ cs →
        TypedBy M (typingAfter (Γ l) pre) ρ1.store) ∧ LoopInv env fs cfg M ρ1.store l ∧
      ∀ blk pre, cfg.blocks.lookup l = some blk → blk.cmds = pre ++ cs →
        (walkCmds env (entryOf env fs cfg l) pre).2.Holds M ρ1.store
  | .terminal _ => True

/-- For distinct labels, the graph the driver writes has, at each label, the original block
    rewritten. -/
private theorem driverOut_lookup {env : Env Theories} {fs : Facts} {cfg : DetCFG}
    (hlab : (cfg.blocks.map (·.1)).Nodup) (l : String) :
    (driverOut env fs cfg).blocks.lookup l =
      (cfg.blocks.lookup l).map (rewrittenBlock env fs cfg l) := by
  rw [driverOut_eq (reversePostorder_nodup cfg) hlab]
  exact List.lookup_map_snd_map _ _ _

/-- The graph the driver writes has the original entry. -/
private theorem driverOut_entry (env : Env Theories) (fs : Facts) (cfg : DetCFG) :
    (driverOut env fs cfg).entry = cfg.entry := by
  unfold driverOut
  split <;> rfl

/-- A jump, conditional or nondeterministic, gives an edge to each of its labels. -/
private theorem edge_of_goto {cfg : DetCFG} {l : String} {blk : BasicBlock String Command Expression}
    (hb : cfg.blocks.lookup l = some blk) {c : ExprOrNondet Expression} {t f : String}
    {md : MetaData Expression} (htr : blk.transfer = .goto c t f md) (b : Bool) :
    CFGEdge cfg l (if b then t else f) := by
  refine ⟨blk, hb, ?_⟩
  rw [htr, TransferCmd.targets]
  split <;> rename_i h
  · have : t = f := by simpa using h
    subst this; cases b <;> simp
  · cases b <;> simp

/-- **A jump keeps the invariant**: from the end of a block where the store is typed, the loop
    invariant holds and the facts after its commands hold, the jump reaches a block where the
    store is typed by its typing, the loop invariant holds, and its entry facts hold when it is
    visited. -/
private theorem sem_goto {env : Env Theories} {M : Expression.Factory} {fs : Facts} {cfg : DetCFG}
    {Γ : String → VarTyping Expression} (H : DriverOk env M fs cfg Γ) {l : String}
    {ρ1 : Imperative.Env Expression} (hl : ReflTrans (CFGEdge cfg) cfg.entry l)
    {blk : BasicBlock String Command Expression} (hb : cfg.blocks.lookup l = some blk)
    {c : Expression.Expr} {t f : String} {md : MetaData Expression}
    (htr : blk.transfer = .condGoto c t f md) (b : Bool)
    (hc : Expression.eval M ρ1.store c = some (boolVal M b))
    (hs : SimSem env fs cfg M Γ (.inBlock cfg l [] blk.transfer ρ1)) :
    SimSem env fs cfg M Γ (.atBlock cfg (if b then t else f) ρ1) := by
  obtain ⟨hty, hinv, hF⟩ := hs
  have hmem := lookup_mem hb
  have hlr := mem_rpo H.lab hl hb
  have hX := hF blk blk.cmds hb (by simp)
  have hXwf := walkCmds_wf H.sound (entryOf_wf H.sound H.wf H.lab H.ok l) (H.ok _ hmem).1
  have htyX := hty blk blk.cmds hb (by simp)
  have hag : AnnotationsAgree ρ1.store c :=
    annotationsAgree_of_typing htyX ((H.typed _ hmem).2.1 c t f md htr)
  obtain ⟨F, hFm, hFh⟩ := edgeOut_sound H.sound hX hXwf (md := md)
    ((H.ok _ hmem).2 c t f md htr) hag b hc
  rw [← htr] at hFm
  have hedge := edge_of_goto hb htr b
  obtain ⟨blk', hb', ht⟩ := hedge
  rw [hb] at hb'
  cases hb'
  exact ⟨typedBy_mono ((H.typed _ hmem).2.2 _ ht) htyX,
    enter_block H.lab hlr hb (edge_of_goto hb htr b) hFm hFh hinv⟩

/-- **A nondeterministic jump keeps the invariant**, as a conditional jump does (`sem_goto`):
    the facts at the end of the block are those on both of its edges. -/
private theorem sem_nondet {env : Env Theories} {M : Expression.Factory} {fs : Facts}
    {cfg : DetCFG} {Γ : String → VarTyping Expression} (H : DriverOk env M fs cfg Γ) {l : String}
    {ρ1 : Imperative.Env Expression} (hl : ReflTrans (CFGEdge cfg) cfg.entry l)
    {blk : BasicBlock String Command Expression} (hb : cfg.blocks.lookup l = some blk)
    {t f : String} {md : MetaData Expression}
    (htr : blk.transfer = .nondetGoto t f md) (b : Bool)
    (hs : SimSem env fs cfg M Γ (.inBlock cfg l [] blk.transfer ρ1)) :
    SimSem env fs cfg M Γ (.atBlock cfg (if b then t else f) ρ1) := by
  obtain ⟨hty, hinv, hF⟩ := hs
  have hmem := lookup_mem hb
  have hlr := mem_rpo H.lab hl hb
  have hX := hF blk blk.cmds hb (by simp)
  have htyX := hty blk blk.cmds hb (by simp)
  have hFm : ((if b then t else f), (walkCmds env (entryOf env fs cfg l) blk.cmds).2) ∈
      edgeOut env (walkCmds env (entryOf env fs cfg l) blk.cmds).2 blk.transfer := by
    rw [htr, edgeOut_nondetGoto]
    split <;> rename_i h
    · have : t = f := by simpa using h
      subst this; cases b <;> simp
    · cases b <;> simp
  have hedge := edge_of_goto hb htr b
  obtain ⟨blk', hb', ht⟩ := hedge
  rw [hb] at hb'
  cases hb'
  exact ⟨typedBy_mono ((H.typed _ hmem).2.2 _ ht) htyX,
    enter_block H.lab hlr hb (edge_of_goto hb htr b) hFm hX hinv⟩

/-- A walked command is the original, or an `assert` or a `check` with its goal replaced by
    `true`. -/
private theorem cmdOut_cases (env : Env Theories) (F : Facts) (c : Command) :
    (cmdOut env F c).1 = c ∨
      ∃ (mk : String → Expression.Expr → MetaData Expression → Imperative.Cmd Expression)
        (l : String) (e : Expression.Expr) (md : MetaData Expression),
        (mk = .assert ∨ mk = .check) ∧ c = .cmd (mk l e md) ∧
        (cmdOut env F c).1 = .cmd (mk l (.true valueLoc) md) := by
  have h := cmdOut_goalReplaced env F c
  generalize (cmdOut env F c).1 = c' at h ⊢
  cases h with
  | same => exact .inl rfl
  | assert => exact .inr ⟨_, _, _, _, .inl rfl, rfl, rfl⟩
  | check => exact .inr ⟨_, _, _, _, .inr rfl, rfl, rfl⟩

/-- **A goal the driver replaces is `true` wherever it has a value**, in a store where the
    facts it was rewritten under hold. -/
private theorem goal_true {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {F : Facts} (hwf : F.WF env.functions)
    {σ : SemanticStore Expression} (hF : F.Holds M σ) {l : String} {e : Expression.Expr}
    {md : MetaData Expression}
    {mk : String → Expression.Expr → MetaData Expression → Imperative.Cmd Expression}
    (hmk : mk = .assert ∨ mk = .check) (hok : WalkExprOk env.functions e)
    (hag : AnnotationsAgree σ e)
    (hrep : (cmdOut env F (.cmd (mk l e md))).1 = .cmd (mk l (.true valueLoc) md)) :
    ∀ v, Expression.eval M σ e = some v → v = HasBool.ttVal M := by
  intro v hv
  rcases stepCmd_goal hE F hwf (.cmd (mk l e md)) {} with h | ⟨mk', l', e', md', hmk', hc, _, hall⟩
  · have hcmd : (cmdOut env F (.cmd (mk l e md))).1 = .cmd (mk l e md) := h
    rw [hrep] at hcmd
    rcases hmk with rfl | rfl <;> cases hcmd <;> rw [eval_true] at hv <;> cases hv <;> rfl
  · rcases hmk with rfl | rfl <;> rcases hmk' with rfl | rfl <;> cases hc <;>
      exact hall σ hF (termOk_of_eval hok hag hv) v hv

/-- **A command keeps the invariant** when its assumptions hold: after it, the store is typed by
    the typing after the commands run so far, the loop invariant still holds, and so do the
    facts the walk has after the command. -/
private theorem sem_cmd {env : Env Theories} {M : Expression.Factory} {fs : Facts} {cfg : DetCFG}
    {Γ : String → VarTyping Expression} (H : DriverOk env M fs cfg Γ) {π : String → Option Procedure}
    {l : String} {ρ1 : Imperative.Env Expression} {c : Command} {cs : List Command}
    {tr : TransferCmd String Expression} {blk : BasicBlock String Command Expression}
    {pre : List Command} (hb : cfg.blocks.lookup l = some blk)
    (hcmds : blk.cmds = pre ++ c :: cs) {σ' : SemanticStore Expression}
    {evs : List (Event Expression)} (hrun : EvalCommandE π M ρ1.store c σ' evs)
    (hA : AssumeOk evs) (hs : SimSem env fs cfg M Γ (.inBlock cfg l (c :: cs) tr ρ1)) :
    SimSem env fs cfg M Γ (.inBlock cfg l cs tr { ρ1 with store := σ' }) := by
  obtain ⟨hty, hinv, hF⟩ := hs
  have hmem := lookup_mem hb
  have hc : c ∈ blk.cmds := by rw [hcmds]; simp
  have hFh := hF blk pre hb hcmds
  have hFwf := walkCmds_wf H.sound (entryOf_wf H.sound H.wf H.lab H.ok l)
    (cs := pre) fun c' hc' => (H.ok _ hmem).1 c' (by rw [hcmds]; simp [hc'])
  have hty0 := hty blk pre hb hcmds
  have hag := cmdAgree_of_typing hty0 ((H.typed _ hmem).1 pre c cs hcmds)
  refine ⟨fun blk2 pre2 hb2 hcmds2 => ?_, ?_, ?_⟩
  · rw [hb] at hb2
    cases hb2
    have : pre2 = pre ++ [c] := by
      rw [hcmds] at hcmds2
      exact (List.append_cancel_right (by simpa using hcmds2)).symm
    subst this
    simp only [typingAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact typedBy_cmd hrun hty0
  · intro h hR hH hlh
    obtain ⟨σ0, h0, hag0⟩ := hinv h hR hH hlh
    refine ⟨σ0, h0, fun x hx => ?_⟩
    show σ' x = σ0 x
    rw [modifiedOrDefinedVars_frame hrun x fun hxm =>
      hx (writes_sub_loopWrites H.lab hb hlh hc hxm)]
    exact hag0 x hx
  · intro blk2 pre2 hb2 hcmds2
    rw [hb] at hb2
    cases hb2
    have : pre2 = pre ++ [c] := by
      rw [hcmds] at hcmds2
      exact (List.append_cancel_right (by simpa using hcmds2)).symm
    subst this
    rw [walkCmds_append]
    exact stepCmd_post H.sound hFh hFwf ((H.ok _ hmem).1 c hc) hag hrun hA {}

/-! ### Lockstep simulations -/

/-- **A lockstep simulation keeps traces up to the first failed assumption.** Each step of the
    first system from a state related to one of the second is matched by a step of the second
    to related states, with events that correspond by `R` wherever the invariant `Sem` holds of
    the first state; `Sem` holds after a step whose assumptions hold. -/
private theorem lockstep_fwd {A B : Type _} {r : A → List (Event Expression) → A → Prop}
    {r' : B → List (Event Expression) → B → Prop} {R : Event Expression → Event Expression → Prop}
    (Rel : A → B → Prop) (Sem : A → Prop)
    (hstep : ∀ a b evs a', Rel a b → r a evs a' → ∃ evs' b', r' b evs' b' ∧ Rel a' b' ∧
      evs.length = evs'.length ∧ (Sem a → List.Rel₂ R evs evs' ∧ (AssumeOk evs → Sem a')))
    {a a'' : A} {b : B} {tr : List (Event Expression)} (hr : ReflTransTrace r a tr a'')
    (hab : Rel a b) :
    ∃ b'' tr', ReflTransTrace r' b tr' b'' ∧ Rel a'' b'' ∧ (Sem a → UpToFailedAssume R tr tr') := by
  induction hr generalizing b with
  | refl => exact ⟨b, [], .refl _, hab, fun _ n _ => by simp only [List.take_nil]; exact .nil⟩
  | step x evs y rest z hxy _ ih =>
    obtain ⟨evs', b1, hb1, hrel1, _, hsem⟩ := hstep _ _ _ _ hab hxy
    obtain ⟨b'', tr', hr', hrel, hup⟩ := ih hrel1
    refine ⟨b'', evs' ++ tr', .step _ _ _ _ _ hb1 hr', hrel, fun hs => ?_⟩
    obtain ⟨hR, hs'⟩ := hsem hs
    exact upTo_append hR.length_eq (upTo_of_rel₂ hR) fun hA => hup (hs' hA)

/-- The backward counterpart of `lockstep_fwd`: each step of the second system is matched by
    one of the first, and the events of the second correspond to those of the first. -/
private theorem lockstep_bwd {A B : Type _} {r : A → List (Event Expression) → A → Prop}
    {r' : B → List (Event Expression) → B → Prop} {R : Event Expression → Event Expression → Prop}
    (Rel : A → B → Prop) (Sem : A → Prop)
    (hstep : ∀ a b evs' b', Rel a b → r' b evs' b' → ∃ evs a', r a evs a' ∧ Rel a' b' ∧
      evs.length = evs'.length ∧ (Sem a → List.Rel₂ R evs evs' ∧ (AssumeOk evs' → Sem a')))
    {b b'' : B} {a : A} {tr' : List (Event Expression)} (hr : ReflTransTrace r' b tr' b'')
    (hab : Rel a b) :
    ∃ a'' tr, ReflTransTrace r a tr a'' ∧ Rel a'' b'' ∧
      (Sem a → UpToFailedAssume (fun e' e => R e e') tr' tr) := by
  induction hr generalizing a with
  | refl => exact ⟨a, [], .refl _, hab, fun _ n _ => by simp only [List.take_nil]; exact .nil⟩
  | step x evs' y rest z hxy _ ih =>
    obtain ⟨evs, a1, ha1, hrel1, _, hsem⟩ := hstep _ _ _ _ hab hxy
    obtain ⟨a'', tr, hr', hrel, hup⟩ := ih hrel1
    refine ⟨a'', evs ++ tr, .step _ _ _ _ _ ha1 hr', hrel, fun hs => ?_⟩
    obtain ⟨hR, hs'⟩ := hsem hs
    exact upTo_append (List.Rel₂.flip hR).length_eq (upTo_of_rel₂ (List.Rel₂.flip hR)) fun hA => hup (hs' hA)

/-- **Each step of `cfg` is matched by a step of the graph the driver writes.** -/
private theorem step_fwd {env : Env Theories} {M : Expression.Factory} {fs : Facts} {cfg : DetCFG}
    {Γ : String → VarTyping Expression} (H : DriverOk env M fs cfg Γ) (π : String → Option Procedure)
    (a b : CFGConfig String Command Expression) (evs : List (Event Expression))
    (a' : CFGConfig String Command Expression) (hab : SimRel env fs cfg M a b)
    (hs : StepCFGE Expression (EvalCommandE π) a evs a') :
    ∃ evs' b', StepCFGE Expression (EvalCommandE π) b evs' b' ∧ SimRel env fs cfg M a' b' ∧
      evs.length = evs'.length ∧ (SimSem env fs cfg M Γ a →
        List.Rel₂ EvRel evs evs' ∧ (AssumeOk evs → SimSem env fs cfg M Γ a')) := by
  cases hs with
  | @fetch g _ _ _ blk hlk =>
    cases b with
    | atBlock g' l' ρ1' =>
      obtain ⟨rfl, rfl, rfl, rfl, hfac, hr⟩ := hab
      have hl := mem_rpo H.lab hr hlk
      refine ⟨[], _, .fetch (b := rewrittenBlock env fs g l' blk) ?_, ?_, rfl,
        fun hs => ⟨.nil, fun _ => ?_⟩⟩
      · rw [driverOut_lookup H.lab, hlk]; rfl
      · refine ⟨rfl, rfl, rfl, rfl, rfl, hfac, hr, _, [], hlk, rfl, rfl, ?_⟩
        simp only [rewrittenBlock, withCmds, ite_eq_left hl]
        rfl
      · obtain ⟨hty, hE, hinv⟩ := hs
        refine ⟨fun blk2 pre hb2 hc => ?_, hinv, fun blk2 pre hb2 hc => ?_⟩ <;>
        · rw [hlk] at hb2
          cases hb2
          change blk.cmds = pre ++ blk.cmds at hc
          have : pre = [] := by simpa using hc
          subst this
          first | exact hty | exact hE hl
    | _ => cases hab
  | @step_cmd g _ c cs _ f m σ' _ hrun =>
    cases b with
    | inBlock g' l' cs' tr' ρ1' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hfac, hr, blk, pre, hb, htr, hcmds, rfl⟩ := hab
      dsimp only at hfac
      have hmem := lookup_mem hb
      have hc : c ∈ blk.cmds := by rw [hcmds]; exact List.mem_append_right _ (.head _)
      have hrunM := hfac ▸ hrun
      have hrel : SimRel env fs g M (.inBlock g l' cs tr' { store := σ', factory := f })
          (.inBlock (driverOut env fs g) l'
            (walkCmds env (cmdOut env (walkCmds env (entryOf env fs g l') pre).2 c).2 cs).1 tr'
            { store := σ', factory := f }) :=
        ⟨rfl, rfl, rfl, rfl, rfl, hfac, hr, blk, pre ++ [c], hb, htr, by simp [hcmds],
          by rw [walkCmds_append]; rfl⟩
      rcases cmdOut_cases env (walkCmds env (entryOf env fs g l') pre).2 c with hsame |
        ⟨mk, le, e, md, hmk, rfl, hrep⟩
      · refine ⟨evs, _, .step_cmd (by rw [hsame]; exact hrun), hrel, rfl,
          fun hs => ⟨List.Rel₂.refl evRel_refl _, fun hA => sem_cmd H hb hcmds hrunM hA hs⟩⟩
      rcases hmk with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := assert_inv hrun
        refine ⟨[.assert ⟨f, σ', le, .true valueLoc, md⟩], _,
          .step_cmd (by rw [hrep]; exact .cmd_sem .eval_assert), hrel, rfl,
          fun hs => ⟨?_, fun hA => sem_cmd H hb hcmds hrunM hA hs⟩⟩
        have hFwf := walkCmds_wf H.sound (entryOf_wf H.sound H.wf H.lab H.ok l')
          (cs := pre) fun c' hc' => (H.ok _ hmem).1 c' (by rw [hcmds]; simp [hc'])
        have hg := goal_true H.sound hFwf (hs.2.2 blk pre hb hcmds) (.inl rfl)
          ((H.ok _ hmem).1 _ hc)
          (cmdAgree_of_typing (hs.1 blk pre hb hcmds) ((H.typed _ hmem).1 pre _ _ hcmds)) hrep
        rw [hfac]
        exact evsMatch_evRel (.inr (.inl ⟨_, _, _, rfl, rfl, rfl⟩)) fun l e' md' h => by
          rcases h with h | h <;> cases h <;> exact hg
      · obtain ⟨rfl, rfl⟩ := check_inv hrun
        refine ⟨[.check ⟨f, σ', le, .true valueLoc, md⟩], _,
          .step_cmd (by rw [hrep]; exact .cmd_sem .eval_check), hrel, rfl,
          fun hs => ⟨?_, fun hA => sem_cmd H hb hcmds hrunM hA hs⟩⟩
        have hFwf := walkCmds_wf H.sound (entryOf_wf H.sound H.wf H.lab H.ok l')
          (cs := pre) fun c' hc' => (H.ok _ hmem).1 c' (by rw [hcmds]; simp [hc'])
        have hg := goal_true H.sound hFwf (hs.2.2 blk pre hb hcmds) (.inr rfl)
          ((H.ok _ hmem).1 _ hc)
          (cmdAgree_of_typing (hs.1 blk pre hb hcmds) ((H.typed _ hmem).1 pre _ _ hcmds)) hrep
        rw [hfac]
        exact evsMatch_evRel (.inr (.inr ⟨_, _, _, rfl, rfl, rfl⟩)) fun l e' md' h => by
          rcases h with h | h <;> cases h <;> exact hg
    | _ => cases hab
  | goto_true hc =>
    cases b with
    | inBlock g' l' cs' tr' ρ1' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hfac, hr, blk, pre, hb, htr, hcmds, rfl⟩ := hab
      dsimp only at hfac
      refine ⟨[], _, .goto_true (by rw [hfac] at hc ⊢; exact hc), ?_, rfl, fun hs => ⟨.nil, fun _ => ?_⟩⟩
      · exact ⟨rfl, rfl, rfl, rfl, hfac, reflTrans_snoc hr (edge_of_goto hb htr.symm true)⟩
      · have hpre : pre = blk.cmds := by simpa using hcmds.symm
        subst hpre
        rw [hfac] at hc
        exact sem_goto H hr hb htr.symm true hc (by rw [← htr]; exact hs)
    | _ => cases hab
  | goto_false hc =>
    cases b with
    | inBlock g' l' cs' tr' ρ1' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hfac, hr, blk, pre, hb, htr, hcmds, rfl⟩ := hab
      dsimp only at hfac
      refine ⟨[], _, .goto_false (by rw [hfac] at hc ⊢; exact hc), ?_, rfl, fun hs => ⟨.nil, fun _ => ?_⟩⟩
      · exact ⟨rfl, rfl, rfl, rfl, hfac, reflTrans_snoc hr (edge_of_goto hb htr.symm false)⟩
      · have hpre : pre = blk.cmds := by simpa using hcmds.symm
        subst hpre
        rw [hfac] at hc
        exact sem_goto H hr hb htr.symm false hc (by rw [← htr]; exact hs)
    | _ => cases hab
  | nondet_true =>
    cases b with
    | inBlock g' l' cs' tr' ρ1' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hfac, hr, blk, pre, hb, htr, hcmds, rfl⟩ := hab
      refine ⟨[], _, .nondet_true, ?_, rfl, fun hs => ⟨.nil, fun _ => ?_⟩⟩
      · exact ⟨rfl, rfl, rfl, rfl, hfac, reflTrans_snoc hr (edge_of_goto hb htr.symm true)⟩
      · have hpre : pre = blk.cmds := by simpa using hcmds.symm
        subst hpre
        exact sem_nondet H hr hb htr.symm true (by rw [← htr]; exact hs)
    | _ => cases hab
  | nondet_false =>
    cases b with
    | inBlock g' l' cs' tr' ρ1' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hfac, hr, blk, pre, hb, htr, hcmds, rfl⟩ := hab
      refine ⟨[], _, .nondet_false, ?_, rfl, fun hs => ⟨.nil, fun _ => ?_⟩⟩
      · exact ⟨rfl, rfl, rfl, rfl, hfac, reflTrans_snoc hr (edge_of_goto hb htr.symm false)⟩
      · have hpre : pre = blk.cmds := by simpa using hcmds.symm
        subst hpre
        exact sem_nondet H hr hb htr.symm false (by rw [← htr]; exact hs)
    | _ => cases hab
  | finish =>
    cases b with
    | inBlock g' l' cs' tr' ρ1' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -, blk, pre, -, -, -, rfl⟩ := hab
      exact ⟨[], .terminal _, .finish, rfl, rfl, fun _ => ⟨.nil, fun _ => trivial⟩⟩
    | _ => cases hab

/-- Walking commands gives no command only from no command. -/
private theorem walkCmds_eq_nil {env : Env Theories} {F : Facts} {cs : List Command}
    (h : (walkCmds env F cs).1 = []) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [walkCmds] at h

/-- **Each step of the graph the driver writes is matched by a step of `cfg`.** -/
private theorem step_bwd {env : Env Theories} {M : Expression.Factory} {fs : Facts} {cfg : DetCFG}
    {Γ : String → VarTyping Expression} (H : DriverOk env M fs cfg Γ) (π : String → Option Procedure)
    (a b : CFGConfig String Command Expression) (evs' : List (Event Expression))
    (b' : CFGConfig String Command Expression) (hab : SimRel env fs cfg M a b)
    (hs : StepCFGE Expression (EvalCommandE π) b evs' b') :
    ∃ evs a', StepCFGE Expression (EvalCommandE π) a evs a' ∧ SimRel env fs cfg M a' b' ∧
      evs.length = evs'.length ∧ (SimSem env fs cfg M Γ a →
        List.Rel₂ EvRel evs evs' ∧ (AssumeOk evs' → SimSem env fs cfg M Γ a')) := by
  cases hs with
  | @fetch g0 t f m blk' hlk =>
    cases a with
    | atBlock g l ρ1 =>
      obtain ⟨hg, hg', hl, hρ, hfac, hr⟩ := hab
      subst hg hg' hl hρ
      rw [driverOut_lookup H.lab] at hlk
      obtain ⟨blk, hb, rfl⟩ := Option.map_eq_some_iff.mp hlk
      obtain ⟨evs', b'', hstep, hrel, hlen, hsem⟩ :=
        step_fwd H π (.atBlock g t ⟨m, f⟩) (.atBlock (driverOut env fs g) t ⟨m, f⟩) [] _
          ⟨rfl, rfl, rfl, rfl, hfac, hr⟩ (.fetch hb)
      cases hstep with
      | fetch hlk2 =>
        rw [driverOut_lookup H.lab, hb] at hlk2
        cases hlk2
        exact ⟨[], _, .fetch hb, hrel, rfl, fun hs => ⟨.nil, fun _ => (hsem hs).2 fun _ h => by
          simp at h⟩⟩
    | _ => cases hab
  | @step_cmd g0 t c' cs'' tr0 f m σ' evs0 hrun =>
    cases a with
    | inBlock g l cs tr ρ1 =>
      obtain ⟨hg, hg', hl, hρ, htr', hfac, hr, blk, pre, hb, htr, hcmds, hcs⟩ := hab
      subst hg hg' hl hρ htr'
      dsimp only at hfac
      cases cs with
      | nil => cases hcs
      | cons c cs =>
        simp only [walkCmds, List.cons.injEq] at hcs
        obtain ⟨rfl, rfl⟩ := hcs
        have hmem := lookup_mem hb
        have hc : c ∈ blk.cmds := by rw [hcmds]; exact List.mem_append_right _ (.head _)
        have hrel : SimRel env fs g M (.inBlock g t cs tr0 { store := σ', factory := f })
            (.inBlock (driverOut env fs g) t
              (walkCmds env (cmdOut env (walkCmds env (entryOf env fs g t) pre).2 c).2 cs).1 tr0
              { store := σ', factory := f }) :=
          ⟨rfl, rfl, rfl, rfl, rfl, hfac, hr, blk, pre ++ [c], hb, htr, by simp [hcmds],
            by rw [walkCmds_append]; rfl⟩
        rcases cmdOut_cases env (walkCmds env (entryOf env fs g t) pre).2 c with hsame |
          ⟨mk, le, e, md, hmk, rfl, hrep⟩
        · rw [hsame] at hrun
          exact ⟨_, _, .step_cmd hrun, hrel, rfl, fun hs => ⟨List.Rel₂.refl evRel_refl _,
            fun hA => sem_cmd H hb hcmds (hfac ▸ hrun) hA hs⟩⟩
        rcases hmk with rfl | rfl
        · rw [hrep] at hrun
          obtain ⟨rfl, rfl⟩ := assert_inv hrun
          have hrunA : EvalCommandE π f σ' (.cmd (.assert le e md)) σ'
              [.assert ⟨f, σ', le, e, md⟩] := .cmd_sem .eval_assert
          refine ⟨_, _, .step_cmd hrunA, hrel, rfl, fun hs => ⟨?_, fun _ =>
            sem_cmd H hb hcmds (hfac ▸ hrunA) (fun _ h => by simp at h) hs⟩⟩
          have hFwf := walkCmds_wf H.sound (entryOf_wf H.sound H.wf H.lab H.ok t)
            (cs := pre) fun c' hc' => (H.ok _ hmem).1 c' (by rw [hcmds]; simp [hc'])
          have hg := goal_true H.sound hFwf (hs.2.2 blk pre hb hcmds) (.inl rfl)
            ((H.ok _ hmem).1 _ hc)
            (cmdAgree_of_typing (hs.1 blk pre hb hcmds) ((H.typed _ hmem).1 pre _ _ hcmds)) hrep
          rw [hfac]
          exact evsMatch_evRel (.inr (.inl ⟨_, _, _, rfl, rfl, rfl⟩)) fun l e' md' h => by
            rcases h with h | h <;> cases h <;> exact hg
        · rw [hrep] at hrun
          obtain ⟨rfl, rfl⟩ := check_inv hrun
          have hrunA : EvalCommandE π f σ' (.cmd (.check le e md)) σ'
              [.check ⟨f, σ', le, e, md⟩] := .cmd_sem .eval_check
          refine ⟨_, _, .step_cmd hrunA, hrel, rfl, fun hs => ⟨?_, fun _ =>
            sem_cmd H hb hcmds (hfac ▸ hrunA) (fun _ h => by simp at h) hs⟩⟩
          have hFwf := walkCmds_wf H.sound (entryOf_wf H.sound H.wf H.lab H.ok t)
            (cs := pre) fun c' hc' => (H.ok _ hmem).1 c' (by rw [hcmds]; simp [hc'])
          have hg := goal_true H.sound hFwf (hs.2.2 blk pre hb hcmds) (.inr rfl)
            ((H.ok _ hmem).1 _ hc)
            (cmdAgree_of_typing (hs.1 blk pre hb hcmds) ((H.typed _ hmem).1 pre _ _ hcmds)) hrep
          rw [hfac]
          exact evsMatch_evRel (.inr (.inr ⟨_, _, _, rfl, rfl, rfl⟩)) fun l e' md' h => by
            rcases h with h | h <;> cases h <;> exact hg
    | _ => cases hab
  | @goto_true g0 t c tl el md f m hc =>
    cases a with
    | inBlock g l cs tr ρ1 =>
      obtain ⟨hg, hg', hl, hρ, htr', hfac, hr, blk, pre, hb, htr, hcmds, hcs⟩ := hab
      subst hg hg' hl hρ htr'
      cases walkCmds_eq_nil hcs.symm
      obtain ⟨evs', b'', hstep, hrel, hlen, hsem⟩ :=
        step_fwd H π (.inBlock g t [] (.condGoto c tl el md) ⟨m, f⟩)
          (.inBlock (driverOut env fs g) t [] (.condGoto c tl el md) ⟨m, f⟩) [] _
          ⟨rfl, rfl, rfl, rfl, rfl, hfac, hr, blk, pre, hb, htr, hcmds, rfl⟩ (.goto_true hc)
      cases hstep with
      | goto_true _ => exact ⟨[], _, .goto_true hc, hrel, rfl, fun hs => ⟨.nil, fun _ =>
          (hsem hs).2 fun _ h => by simp at h⟩⟩
      | goto_false hc' =>
        unfold CFGBranchCond at hc hc'
        rw [hc] at hc'
        exact absurd (Option.some.inj hc') (HasBool.ttVal_ne_ffVal _)
    | _ => cases hab
  | @goto_false g0 t c tl el md f m hc =>
    cases a with
    | inBlock g l cs tr ρ1 =>
      obtain ⟨hg, hg', hl, hρ, htr', hfac, hr, blk, pre, hb, htr, hcmds, hcs⟩ := hab
      subst hg hg' hl hρ htr'
      cases walkCmds_eq_nil hcs.symm
      obtain ⟨evs', b'', hstep, hrel, _, hsem⟩ :=
        step_fwd H π (.inBlock g t [] (.condGoto c tl el md) ⟨m, f⟩)
          (.inBlock (driverOut env fs g) t [] (.condGoto c tl el md) ⟨m, f⟩) [] _
          ⟨rfl, rfl, rfl, rfl, rfl, hfac, hr, blk, pre, hb, htr, hcmds, rfl⟩ (.goto_false hc)
      cases hstep with
      | goto_false _ => exact ⟨[], _, .goto_false hc, hrel, rfl, fun hs => ⟨.nil, fun _ =>
          (hsem hs).2 fun _ h => by simp at h⟩⟩
      | goto_true hc' =>
        unfold CFGBranchCond at hc hc'
        rw [hc] at hc'
        exact absurd (Option.some.inj hc').symm (HasBool.ttVal_ne_ffVal _)
    | _ => cases hab
  | @nondet_true g0 t tl el md f m =>
    cases a with
    | inBlock g l cs tr ρ1 =>
      obtain ⟨hg, hg', hl, hρ, htr', hfac, hr, blk, pre, hb, htr, hcmds, hcs⟩ := hab
      subst hg hg' hl hρ htr'
      cases walkCmds_eq_nil hcs.symm
      refine ⟨[], _, .nondet_true, ⟨rfl, rfl, rfl, rfl, hfac, reflTrans_snoc hr
        (edge_of_goto hb htr.symm true)⟩, rfl, fun hs => ⟨.nil, fun _ => ?_⟩⟩
      have hpre : pre = blk.cmds := by simpa using hcmds.symm
      subst hpre
      exact sem_nondet H hr hb htr.symm true (by rw [← htr]; exact hs)
    | _ => cases hab
  | @nondet_false g0 t tl el md f m =>
    cases a with
    | inBlock g l cs tr ρ1 =>
      obtain ⟨hg, hg', hl, hρ, htr', hfac, hr, blk, pre, hb, htr, hcmds, hcs⟩ := hab
      subst hg hg' hl hρ htr'
      cases walkCmds_eq_nil hcs.symm
      refine ⟨[], _, .nondet_false, ⟨rfl, rfl, rfl, rfl, hfac, reflTrans_snoc hr
        (edge_of_goto hb htr.symm false)⟩, rfl, fun hs => ⟨.nil, fun _ => ?_⟩⟩
      have hpre : pre = blk.cmds := by simpa using hcmds.symm
      subst hpre
      exact sem_nondet H hr hb htr.symm false (by rw [← htr]; exact hs)
    | _ => cases hab
  | @finish g0 t md f m =>
    cases a with
    | inBlock g l cs tr ρ1 =>
      obtain ⟨hg, hg', hl, hρ, htr', -, -, blk, pre, -, -, -, hcs⟩ := hab
      subst hg hg' hl hρ htr'
      cases walkCmds_eq_nil hcs.symm
      exact ⟨[], .terminal _, .finish, rfl, rfl, fun _ => ⟨.nil, fun _ => trivial⟩⟩
    | _ => cases hab

/-- The driver keeps the traces of a control-flow graph (`rewriteCFG_correspond`), for the
    engine it is run with. -/
private theorem driver_correspond {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (π : String → Option Procedure)
    {ρ : Imperative.Env Expression} (hρ : ρ.factory = M) {fs : Facts}
    (hfs : fs.Holds M ρ.store) (hwf : fs.WF env.functions) {cfg : DetCFG}
    (hok : CFGExprsOk (WalkExprOk env.functions) cfg) (hty : CFGTyped M ρ.store cfg) :
    CFGTracesCorrespond π cfg ((rewriteCFG env fs cfg).run {}).1 ρ := by
  have hw : ((rewriteCFG env fs cfg).run {}).1 = driverOut env fs cfg :=
    rewriteCFG_run_fst_eq env fs cfg {}
  rw [hw]
  cases hd : hasDupLabels cfg
  · have hlab := labels_nodup_of_not_dup hd
    obtain ⟨Γ, hσ, htyp⟩ := hty
    have H : DriverOk env M fs cfg Γ := ⟨hE, hwf, hlab, hok, htyp⟩
    have h0 : SimRel env fs cfg M (.atBlock cfg cfg.entry ρ)
        (.atBlock (driverOut env fs cfg) (driverOut env fs cfg).entry ρ) := by
      rw [driverOut_entry]
      exact ⟨rfl, rfl, rfl, rfl, hρ, .refl _⟩
    have hs0 : SimSem env fs cfg M Γ (.atBlock cfg cfg.entry ρ) :=
      ⟨hσ, (enter_entry hfs).1, (enter_entry hfs).2⟩
    have term : ∀ ρ' c, SimRel env fs cfg M (.terminal ρ') c → c = .terminal ρ' := by
      intro ρ' c h
      cases c <;> simp only [SimRel] at h
      rw [h]
    have term' : ∀ ρ' c, SimRel env fs cfg M c (.terminal ρ') → c = .terminal ρ' := by
      intro ρ' c h
      cases c <;> simp only [SimRel] at h
      rw [h]
    refine ⟨fun c tr hrun => ?_, fun ρ' tr hrun => ?_, fun c tr hrun => ?_,
      fun ρ' tr hrun => ?_⟩
    · obtain ⟨b, tr', hr, -, hup⟩ := lockstep_fwd (SimRel env fs cfg M) (SimSem env fs cfg M Γ) (step_fwd H π) (by unfold StepCFGStarE at hrun; exact hrun) h0
      exact ⟨b, tr', hr, hup hs0⟩
    · obtain ⟨b, tr', hr, hrel, hup⟩ := lockstep_fwd (SimRel env fs cfg M) (SimSem env fs cfg M Γ) (step_fwd H π) (by unfold StepCFGStarE at hrun; exact hrun) h0
      rw [term ρ' b hrel] at hr
      exact ⟨tr', hr, hup hs0⟩
    · obtain ⟨a, tr', hr, -, hup⟩ := lockstep_bwd (SimRel env fs cfg M) (SimSem env fs cfg M Γ) (step_bwd H π) (by unfold StepCFGStarE at hrun; exact hrun) h0
      exact ⟨a, tr', hr, hup hs0⟩
    · obtain ⟨a, tr', hr, hrel, hup⟩ := lockstep_bwd (SimRel env fs cfg M) (SimSem env fs cfg M Γ) (step_bwd H π) (by unfold StepCFGStarE at hrun; exact hrun) h0
      rw [term' ρ' a hrel] at hr
      exact ⟨tr', hr, hup hs0⟩
  · simp only [driverOut, hd, ↓reduceIte]
    have hrefl : ∀ tr : List (Event Expression), UpToFailedAssume EvRel tr tr :=
      fun tr _ _ => List.Rel₂.refl evRel_refl _
    have hrefl' : ∀ tr : List (Event Expression),
        UpToFailedAssume (fun e' e => EvRel e e') tr tr :=
      fun tr _ _ => List.Rel₂.refl (R := fun e' e => EvRel e e') evRel_refl _
    exact ⟨fun c tr h => ⟨c, tr, h, hrefl tr⟩, fun _ tr h => ⟨tr, h, hrefl tr⟩,
      fun c tr h => ⟨c, tr, h, hrefl' tr⟩, fun _ tr h => ⟨tr, h, hrefl' tr⟩⟩

/-- **The driver keeps the traces of a control-flow graph.** Let `env` be sound in the model
    `M` of the environment `ρ` the graph starts from, the facts `fs` hold in `ρ`'s store and be
    well formed, the expressions of `cfg` that the driver reads be well formed (`WalkExprOk`),
    and the store types the annotations of `cfg` (`CFGTyped`). Then the runs of
    `walkCFG env fs cfg` from `ρ` correspond to those of `cfg`, both ways
    (`CFGTracesCorrespond`). -/
theorem rewriteCFG_correspond {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (π : String → Option Procedure)
    {ρ : Imperative.Env Expression} (hρ : ρ.factory = M) {fs : Facts}
    (hfs : fs.Holds M ρ.store) (hwf : fs.WF env.functions) {cfg : DetCFG}
    (hok : CFGExprsOk (WalkExprOk env.functions) cfg) (hty : CFGTyped M ρ.store cfg) :
    CFGTracesCorrespond π cfg (walkCFG env fs cfg) ρ :=
  driver_correspond (hE.forExprs _) π hρ hfs ((Env.forExprs_functions env _).symm ▸ hwf)
    ((Env.forExprs_functions env _).symm ▸ hok) hty

end -- public section

end Core.ContextualRewrite
