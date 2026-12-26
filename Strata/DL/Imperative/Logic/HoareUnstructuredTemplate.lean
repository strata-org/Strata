/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Logic.HoareTemplate
public import Strata.DL.Imperative.CFGSemantics

/-! # A block-local Hoare rule for unstructured programs

Note: like `Strata.DL.Imperative.Logic.HoareTemplate`, this module is a template: it fixes no
command type and no evaluator. `Strata.Languages.Core.Logic.HoareUnstructured` instantiates it
for Core.

A control-flow graph (`CFG String (BasicBlock String CmdT P)`) runs a block's commands one
at a time and then its transfer, which jumps to a successor block, chosen by a guard or
nondeterministically, or finishes
(`StepCFGE`). The rule `cfg_of_blocks` proves the partial-correctness triple
`Strata.Logic.Hoare.TripleWith` of a CFG, over `EventLang.cfgE`, from one obligation per block:
each block `l` gets a precondition `I l`, the entry block's follows from the triple's
precondition, and every run of the block's commands from `I l` (`BlockTriple`) has valid
assertions and, when its trace is reachable, ends where the transfer leads to the
precondition of the successor it jumps to, or to the postcondition when it finishes
(`Imperative.TransferCmd.Post`).

A block obligation reads the runs of the block's commands alone, which `Imperative.CmdsRun`
(`Strata.DL.Imperative.CFGSemantics`) gives: a run that stops after any number of commands, so
that `BlockTriple` checks the assertions of runs that get stuck or are cut short, as the triple
does. `BlockTriple.nil` and `BlockTriple.cons`
build it one command at a time, from a triple about a single command (`CmdTriple`).

The proof follows a run of the CFG world by world: in a world where the assumptions of the run
so far hold, the configuration reached satisfies the precondition of the block it is about to
run, or what remains of a block obligation for the block it is running
(`Imperative.CFGInv`, `Strata.DL.Imperative.CFGSemantics`).
-/

public section

namespace Imperative.Logic.Hoare

open Strata.Logic

variable {P : PureExpr} {CmdT : Type}
variable (EvalCmd : EvalCmdParamE P CmdT (Event P))

/-- **Triple about one command**: from every environment satisfying `Pre`, every run of the
    command `c` has valid assertions, and ends in `Post` when its trace is reachable. -/
@[expose] def CmdTriple (conditionInterp : ConditionInterp P) (Pre : Env P → Prop) (c : CmdT)
    (Post : Env P → Prop) : Prop :=
  ∀ ρ, Pre ρ → ∀ σ' evs, EvalCmd ρ.factory ρ.store c σ' evs →
    Trace.AssertionsValid P conditionInterp evs ∧
      (Trace.Reachable P conditionInterp evs → Post { ρ with store := σ' })

/-- **Triple about a block's commands**: from every environment satisfying `Pre`, every run of
    a prefix of the commands `cs` has valid assertions, and every run of all of them ends in
    `Post` when its trace is reachable. -/
@[expose] def BlockTriple (conditionInterp : ConditionInterp P) (Pre : Env P → Prop)
    (cs : List CmdT) (Post : Env P → Prop) : Prop :=
  ∀ ρ, Pre ρ → ∀ tr σ' rest, CmdsRun EvalCmd ρ.factory ρ.store cs tr σ' rest →
    Trace.AssertionsValid P conditionInterp tr ∧
      (rest = [] → Trace.Reachable P conditionInterp tr → Post { ρ with store := σ' })

variable {EvalCmd}
variable {conditionInterp : ConditionInterp P}

/-- No commands: the precondition gives the postcondition. -/
theorem BlockTriple.nil {Pre Post : Env P → Prop} (h : ∀ ρ, Pre ρ → Post ρ) :
    BlockTriple EvalCmd conditionInterp Pre [] Post := by
  intro ρ hpre tr σ' rest hrun
  cases hrun
  exact ⟨Trace.AssertionsValid.nil, fun _ _ => h ρ hpre⟩

/-- A command, then the rest of the block. -/
theorem BlockTriple.cons {Pre Mid Post : Env P → Prop} {c : CmdT} {cs : List CmdT}
    (h₁ : CmdTriple EvalCmd conditionInterp Pre c Mid)
    (h₂ : BlockTriple EvalCmd conditionInterp Mid cs Post) :
    BlockTriple EvalCmd conditionInterp Pre (c :: cs) Post := by
  intro ρ hpre tr σ' rest hrun
  cases hrun with
  | stop => exact ⟨Trace.AssertionsValid.nil, fun h => nomatch h⟩
  | step hc hrest =>
    obtain ⟨hv₁, hpost₁⟩ := h₁ ρ hpre _ _ hc
    refine ⟨Trace.AssertionsValid.append_of_reachable_left conditionInterp hv₁
      fun hr => (h₂ _ (hpost₁ hr) _ _ _ hrest).1, fun hnil hr => ?_⟩
    exact (h₂ _ (hpost₁ (Trace.Reachable.left_of_append conditionInterp hr)) _ _ _ hrest).2
      hnil (Trace.Reachable.right_of_append conditionInterp hr)

/-! ## The block rule -/

variable [HasBool P] [HasBoolOps P] [HasVal P] [HasFvars P]

variable {cfg : CFG String (BasicBlock String CmdT P)} {I : String → Env P → Prop}
  {Post : Env P → Prop}

/-- **One step keeps the invariant**: the step's assertions hold in the world, and where its
    assumptions hold there, the invariant holds after it. -/
private theorem cfgInv_step
    (hblock : ∀ l b, cfg.blocks.lookup l = some b →
      BlockTriple EvalCmd conditionInterp (I l) b.cmds (TransferCmd.Post I Post b.transfer))
    {world : conditionInterp.World} {c c' : CFGConfig String CmdT P} {evs : Trace P}
    (hinv : CFGInv EvalCmd cfg I Post world c)
    (hstep : StepCFGE P EvalCmd c evs c') :
    Trace.AssertionsHoldIn P conditionInterp world evs ∧
      (Trace.AssumptionsHold P conditionInterp world evs →
        CFGInv EvalCmd cfg I Post world c') := by
  cases hstep with
  | @fetch g t f m b hlk =>
    obtain ⟨rfl, hI⟩ := hinv
    refine ⟨trivial, fun _ => ⟨rfl, fun tr σ' rest hrun => ?_⟩⟩
    obtain ⟨hv, hpost⟩ := hblock t b hlk ⟨m, f⟩ hI tr σ' rest hrun
    exact ⟨(Trace.AssertionsValid_iff_assertionsHoldIn conditionInterp tr).1 hv world,
      fun ha hnil => hpost hnil ⟨world, ha⟩⟩
  | @step_cmd g t c₀ cs tr f m σ₁ evs hc =>
    obtain ⟨rfl, hrest⟩ := hinv
    have h₁ := hrest evs σ₁ cs (by
      rw [← List.append_nil evs]; exact CmdsRun.step hc (CmdsRun.stop σ₁ cs))
    refine ⟨h₁.1, fun ha => ⟨rfl, fun tr' σ' rest hrun => ?_⟩⟩
    have h₂ := hrest _ _ _ (CmdsRun.step hc hrun)
    exact ⟨Trace.AssertionsHoldIn.right_of_append h₂.1 ha, fun ha' hnil =>
      h₂.2 ((Trace.AssumptionsHold_append conditionInterp world _ _).2 ⟨ha, ha'⟩) hnil⟩
  | @goto_true g t e lt lf md f m he =>
    obtain ⟨rfl, hrest⟩ := hinv
    exact ⟨trivial, fun _ => ⟨rfl,
      ((hrest [] m [] (CmdsRun.stop _ _)).2 (fun _ h => nomatch h) rfl).1 he⟩⟩
  | @goto_false g t e lt lf md f m he =>
    obtain ⟨rfl, hrest⟩ := hinv
    exact ⟨trivial, fun _ =>
      ⟨rfl, ((hrest [] m [] (CmdsRun.stop _ _)).2 (fun _ h => nomatch h) rfl).2 he⟩⟩
  | @nondet_true g t lt lf md f m =>
    obtain ⟨rfl, hrest⟩ := hinv
    exact ⟨trivial, fun _ =>
      ⟨rfl, ((hrest [] m [] (CmdsRun.stop _ _)).2 (fun _ h => nomatch h) rfl).1⟩⟩
  | @nondet_false g t lt lf md f m =>
    obtain ⟨rfl, hrest⟩ := hinv
    exact ⟨trivial, fun _ =>
      ⟨rfl, ((hrest [] m [] (CmdsRun.stop _ _)).2 (fun _ h => nomatch h) rfl).2⟩⟩
  | @finish g t md f m =>
    obtain ⟨rfl, hrest⟩ := hinv
    exact ⟨trivial, fun _ => (hrest [] m [] (CmdsRun.stop _ _)).2 (fun _ h => nomatch h) rfl⟩

/-- **Every run keeps the invariant**: its assertions hold in the world, and where its
    assumptions hold there, the invariant holds at its end. -/
private theorem cfgInv_star
    (hblock : ∀ l b, cfg.blocks.lookup l = some b →
      BlockTriple EvalCmd conditionInterp (I l) b.cmds (TransferCmd.Post I Post b.transfer))
    {world : conditionInterp.World} {c c' : CFGConfig String CmdT P} {tr : Trace P}
    (hrun : ReflTransTrace (StepCFGE P EvalCmd) c tr c')
    (hinv : CFGInv EvalCmd cfg I Post world c) :
    Trace.AssertionsHoldIn P conditionInterp world tr ∧
      (Trace.AssumptionsHold P conditionInterp world tr →
        CFGInv EvalCmd cfg I Post world c') := by
  induction hrun with
  | refl => exact ⟨trivial, fun _ => hinv⟩
  | step _ evs _ rest _ hstep _ ih =>
    obtain ⟨h₁, hinv₁⟩ := cfgInv_step hblock hinv hstep
    refine ⟨Trace.AssertionsHoldIn.append h₁ fun ha => (ih (hinv₁ ha)).1, fun ha => ?_⟩
    obtain ⟨ha₁, ha₂⟩ := (Trace.AssumptionsHold_append conditionInterp world evs rest).1 ha
    exact (ih (hinv₁ ha₁)).2 ha₂

/-- **The block rule for CFGs.**  A precondition `I l` for every block `l` of `cfg` such that
    the triple's precondition gives the entry block's at every admitted entry (`hentry`), and
    every block's commands, from its precondition, have valid assertions and lead to what its
    transfer owes (`hblock`, `TransferCmd.Post`), proves the triple of `cfg`. -/
theorem cfg_of_blocks {initEnvWF : InitEnvWFParams P → CFG String (BasicBlock String CmdT P) →
      Env P → Prop} {params : InitEnvWFParams P} {Pre : Env P → Prop}
    (hentry : ∀ ρ, Pre ρ → initEnvWF params cfg ρ → I cfg.entry ρ)
    (hblock : ∀ l b, cfg.blocks.lookup l = some b →
      BlockTriple EvalCmd conditionInterp (I l) b.cmds (TransferCmd.Post I Post b.transfer)) :
    Strata.Logic.Hoare.TripleWith (EventLang.cfgE P CmdT EvalCmd initEnvWF) conditionInterp
      params Pre cfg Post := by
  intro ρ₀ hpre hinit
  have hinv : ∀ world, CFGInv EvalCmd (conditionInterp := conditionInterp) cfg I
      Post world (.atBlock cfg cfg.entry ρ₀) := fun _ => ⟨rfl, hentry ρ₀ hpre hinit⟩
  refine ⟨fun c tr hrun => (Trace.AssertionsValid_iff_assertionsHoldIn conditionInterp tr).2
    fun world => (cfgInv_star hblock hrun (hinv world)).1, fun ρ' tr hrun ⟨world, ha⟩ => ?_⟩
  rcases hrun with hrun | ⟨_, hrun⟩ <;> exact (cfgInv_star hblock hrun (hinv world)).2 ha

end Imperative.Logic.Hoare

end -- public section
