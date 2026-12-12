/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.BasicBlock
public import Strata.DL.Imperative.StmtSemantics
public import Strata.DL.Imperative.Logic.TraceInterp

public section

universe u

---------------------------------------------------------------------

namespace Imperative

/-! ## Small-Step operational semantics for control-flow graphs

This module defines small-step operational semantics for the Imperative
dialect's control-flow graph representation, in a *per-command* style:
each step either fetches a block at a label, runs a single command from
the residual list, or fires the block transfer.
-/

/--
Configuration for small-step CFG semantics. Every configuration carries:

* the CFG program `cfg`, so the step relation need not capture a
  constructor-local program as a parameter; and
* the execution environment `ρ`, so the store and expression factory
  travel together exactly as in structured statement configurations.

Active configurations carry `cfg` because it is needed for future fetches.
Terminal configurations cannot step, so retaining a program there would be
unobservable and would prevent the generic `EventLang.terminalCfg` operation from
constructing exact outcomes.
-/
inductive CFGConfig (l CmdT : Type) (P : PureExpr.{u}) : Type u where
  /-- Configuration immediately before the block at the given label is fetched. -/
  | atBlock : CFG l (BasicBlock l CmdT P) → l → Env P → CFGConfig l CmdT P
  /-- Configuration within a block, retaining its label, residual commands, and transfer. -/
  | inBlock : CFG l (BasicBlock l CmdT P) → l → List CmdT → TransferCmd l P → Env P →
      CFGConfig l CmdT P
  /-- Configuration after CFG execution has completed. -/
  | terminal : Env P → CFGConfig l CmdT P

/-- Project the execution environment from a `CFGConfig`. -/
@[expose] def CFGConfig.getEnv {l CmdT : Type} {P : PureExpr} :
    CFGConfig l CmdT P → Env P
  | .atBlock _ _ ρ => ρ
  | .inBlock _ _ _ _ ρ => ρ
  | .terminal ρ => ρ

/-- Project the running store from a `CFGConfig`. -/
@[expose] def CFGConfig.getStore {l CmdT : Type} {P : PureExpr}
    (c : CFGConfig l CmdT P) : SemanticStore P := c.getEnv.store

/-- The configuration `c` with the factory of its environment replaced by `φ` of it
(`Env.mapFactory`). -/
@[expose] def CFGConfig.mapFactory {l CmdT : Type} {P : PureExpr}
    (φ : P.Factory → P.Factory) : CFGConfig l CmdT P → CFGConfig l CmdT P
  | .atBlock g t ρ => .atBlock g t (ρ.mapFactory φ)
  | .inBlock g t cs tr ρ => .inBlock g t cs tr (ρ.mapFactory φ)
  | .terminal ρ => .terminal (ρ.mapFactory φ)

/-- How the step rules read a block: the commands it runs and the transfer that ends it. A
language whose blocks carry more than a `BasicBlock` (for example the exceptions a block
handles) gives its block type an instance, and the generic rules ignore the rest. -/
class BlockLike (Label Command : outParam Type) (P : outParam PureExpr) (Block : Type) where
  /-- The commands of the block, run in order. -/
  commands : Block → List Command
  /-- The transfer that ends the block. -/
  transfer : Block → TransferCmd Label P

/-- A basic block is read as its fields. -/
instance {Label Command : Type} {P : PureExpr} :
    BlockLike Label Command P (BasicBlock Label Command P) where
  commands b := b.cmds
  transfer b := b.transfer

/-- The operations that make a type of configurations out of the control points of a CFG
run. A step relation over configurations never takes a configuration apart: it only builds
them with these, so a language with more configurations (Cortex's returned and raised states)
shares the rules. An active configuration carries the CFG it runs. The state of a
configuration is a factory and a `Mutable` part that commands change. -/
structure CFGConfigGeneric (Label Command : Type) (P : PureExpr.{u}) (Block : Type)
    (Mutable : Type v) (Config : Type w) where
  /-- Immediately before the block at a label of a CFG is fetched. -/
  atBlock : CFG Label Block → Label → P.Factory → Mutable → Config
  /-- Within a block of a CFG, with its residual commands and its transfer. -/
  inBlock : CFG Label Block → Label → List Command → TransferCmd Label P → P.Factory →
    Mutable → Config
  /-- After the run has finished. -/
  finished : P.Factory → Mutable → Config

/-- The configurations of Core's CFG runs: the environment is the factory and the store. -/
@[expose, reducible] def CFGConfig.toGeneric {l CmdT : Type} {P : PureExpr.{u}} :
    CFGConfigGeneric l CmdT P (BasicBlock l CmdT P) (SemanticStore P) (CFGConfig l CmdT P) where
  atBlock g t f σ := .atBlock g t ⟨σ, f⟩
  inBlock g t cs tr f σ := .inBlock g t cs tr ⟨σ, f⟩
  finished f σ := .terminal ⟨σ, f⟩

/-- The configurations of CFG runs over the state `Env P × G`, an environment and a global
    value: the mutable part of the state is the store and the global value, and a configuration
    is a `CFGConfig` paired with the global value. -/
@[expose, reducible] def CFGConfig.toGenericG {l CmdT : Type} {P : PureExpr} {G : Type} :
    CFGConfigGeneric l CmdT P (BasicBlock l CmdT P) (SemanticStore P × G) (CFGConfig l CmdT P × G)
    where
  atBlock g t f m := (CFGConfig.atBlock g t ⟨m.1, f⟩, m.2)
  inBlock g t cs tr f m := (CFGConfig.inBlock g t cs tr ⟨m.1, f⟩, m.2)
  finished f m := (CFGConfig.terminal ⟨m.1, f⟩, m.2)

/-- One step of a CFG run over an abstract state: fetch a block, run one command, jump on a
guard, jump nondeterministically, or `finish`. `StepCFGE` is this relation at Core's configurations, and a language with
more state or more control (Cortex's heap, exceptions and returns) uses the same rules.

A state is a factory and a `Mutable` part: a command runs from it by `EvalCommand`, producing
a new `Mutable` part and events, and the factory never changes. A guard evaluates to a Boolean
by `EvalBranchCond`. The configurations are built with `smallStep`; the CFG that runs is the one
they carry. -/
inductive StepCFGGeneric {Label Command : Type} [BEq Label] {P : PureExpr.{u}} {Block : Type}
    {Mutable : Type v} {Config : Type x} {EventT : Type w} [BlockLike Label Command P Block]
    (smallStep : CFGConfigGeneric Label Command P Block Mutable Config)
    (EvalBranchCond : P.Factory → Mutable → P.Expr → Bool → Prop)
    (EvalCommand : P.Factory → Mutable → Command → Mutable → List EventT → Prop) :
    Config → List EventT → Config → Prop where
  /-- Fetch the block `t`. -/
  | fetch {cfg t f m b} :
      List.lookup t cfg.blocks = .some b →
      StepCFGGeneric smallStep EvalBranchCond EvalCommand
        (smallStep.atBlock cfg t f m) []
        (smallStep.inBlock cfg t (BlockLike.commands b) (BlockLike.transfer b) f m)
  /-- Run one command from the residual list. -/
  | step_cmd {cfg t c cs tr f m m' evs} :
      EvalCommand f m c m' evs →
      StepCFGGeneric smallStep EvalBranchCond EvalCommand
        (smallStep.inBlock cfg t (c :: cs) tr f m) evs (smallStep.inBlock cfg t cs tr f m')
  /-- Empty residual and a true guard: jump to the true label. -/
  | goto_true {cfg t c lt lf md f m} :
      EvalBranchCond f m c true →
      StepCFGGeneric smallStep EvalBranchCond EvalCommand
        (smallStep.inBlock cfg t [] (.condGoto c lt lf md) f m) []
        (smallStep.atBlock cfg lt f m)
  /-- Empty residual and a false guard: jump to the false label. -/
  | goto_false {cfg t c lt lf md f m} :
      EvalBranchCond f m c false →
      StepCFGGeneric smallStep EvalBranchCond EvalCommand
        (smallStep.inBlock cfg t [] (.condGoto c lt lf md) f m) []
        (smallStep.atBlock cfg lf f m)
  /-- Empty residual and a nondeterministic jump: jump to the first label. -/
  | nondet_true {cfg t lt lf md f m} :
      StepCFGGeneric smallStep EvalBranchCond EvalCommand
        (smallStep.inBlock cfg t [] (.nondetGoto lt lf md) f m) []
        (smallStep.atBlock cfg lt f m)
  /-- Empty residual and a nondeterministic jump: jump to the second label. -/
  | nondet_false {cfg t lt lf md f m} :
      StepCFGGeneric smallStep EvalBranchCond EvalCommand
        (smallStep.inBlock cfg t [] (.nondetGoto lt lf md) f m) []
        (smallStep.atBlock cfg lf f m)
  /-- Empty residual and `finish`. -/
  | finish {cfg t md f m} :
      StepCFGGeneric smallStep EvalBranchCond EvalCommand
        (smallStep.inBlock cfg t [] (.finish md) f m) [] (smallStep.finished f m)

/-- The branch condition for the evaluator `eval`: a guard `c` is the Boolean `b` at the factory
`f` and the store `σ` when `eval` gives the value of that Boolean in `f`. -/
@[expose] def CFGBranchCond {P : PureExpr} [HasBool P]
    (eval : P.Factory → SemanticStore P → P.Expr → Option P.Val) (f : P.Factory)
    (σ : SemanticStore P) (c : P.Expr) (b : Bool) : Prop :=
  eval f σ c = .some (cond b (HasBool.ttVal f) (HasBool.ffVal f))

/-- The branch condition of a CFG step over a state with a global value, `Env P × G`: the guard
`c` is the Boolean `b` at the factory `f` when `P.eval` gives that Boolean on the store `m.1`. -/
@[expose] def CFGBranchCondG {P : PureExpr} [HasBool P] {G : Type} (f : P.Factory)
    (m : SemanticStore P × G) (c : P.Expr) (b : Bool) : Prop :=
  CFGBranchCond P.eval f m.1 c b

/--
Per-command, event-labeled small-step operational semantics for a CFG.

It is `StepCFGGeneric` at Core's configurations: the mutable part of the state is the store, a
command updates only the store and emits the command's events, a guard is true or false when
`P.eval` in the environment gives the Boolean value of the factory, a nondeterministic jump goes
to either of its labels (`nondet_true`, `nondet_false`), and `finish` emits nothing
and ends in `.terminal`. The source configuration supplies both the CFG program and execution
environment, and every rule preserves the program and factory, so `StepCFGE` itself captures
neither a factory nor a CFG program. An unconditional `.jump k` remains the definitional
special case `.condGoto HasBool.tt k k _` and is handled by `goto_true`.
-/
abbrev StepCFGE
    {l CmdT : Type} {EventT : Type _} [BEq l] (P : PureExpr)
    (EvalCmd : EvalCmdParamE P CmdT EventT)
    [HasBool P] [HasBoolOps P] [HasVal P] [HasFvars P] :
    CFGConfig l CmdT P → List EventT → CFGConfig l CmdT P → Prop :=
  StepCFGGeneric CFGConfig.toGeneric (CFGBranchCond P.eval) EvalCmd

/-- Reflexive-transitive event-trace execution of `StepCFGE`. -/
@[expose] def StepCFGStarE
    {l CmdT : Type} {EventT : Type _} [BEq l]
    (P : PureExpr) (EvalCmd : EvalCmdParamE P CmdT EventT)
    [HasBool P] [HasBoolOps P] [HasVal P] [HasFvars P] :
    CFGConfig l CmdT P → List EventT → CFGConfig l CmdT P → Prop :=
  ReflTransTrace (StepCFGE P EvalCmd)

/-- What the transfer `tr` of a block owes in the environment `ρ` reached at the end of its
    commands, given a precondition `I l` for every block `l` and the postcondition `Post`: a
    conditional jump owes the precondition of the block it jumps to, by the value of its
    condition as `StepCFGE` evaluates it, a nondeterministic jump owes the preconditions of
    both blocks it may jump to, and `finish` owes `Post`. -/
@[expose] def TransferCmd.Post {l : Type} {P : PureExpr} [HasBool P]
    (I : l → Env P → Prop) (Post : Env P → Prop) : TransferCmd l P → Env P → Prop
  | .condGoto c lt lf _, ρ =>
    (P.eval ρ.factory ρ.store c = some (HasBool.ttVal ρ.factory) → I lt ρ) ∧
      (P.eval ρ.factory ρ.store c = some (HasBool.ffVal ρ.factory) → I lf ρ)
  | .finish _, ρ => Post ρ
  | .nondetGoto lt lf _, ρ => I lt ρ ∧ I lf ρ

/-- A run of a prefix of the commands `cs` from the store `σ`, under the factory `f`: it emits
    `trace`, ends in `σ'`, and leaves the commands `rest` to run. These are the runs of a block's
    commands that the `step_cmd` steps of `StepCFGE` make, without the CFG and the transfer,
    and they may stop after any number of commands. -/
inductive CmdsRun {P : PureExpr} {CmdT : Type} {EventT : Type _}
    (EvalCmd : EvalCmdParamE P CmdT EventT) (f : P.Factory) :
    SemanticStore P → List CmdT → List EventT → SemanticStore P → List CmdT → Prop where
  /-- Stop before the commands `cs`. -/
  | stop (σ : SemanticStore P) (cs : List CmdT) : CmdsRun EvalCmd f σ cs [] σ cs
  /-- Run the command `c`, then go on with `cs`. -/
  | step {σ σ₁ σ' : SemanticStore P} {c : CmdT} {cs rest : List CmdT} {evs tr : List EventT} :
      EvalCmd f σ c σ₁ evs → CmdsRun EvalCmd f σ₁ cs tr σ' rest →
      CmdsRun EvalCmd f σ (c :: cs) (evs ++ tr) σ' rest

/-- What a run of the CFG `cfg` keeps of a variable `y`: before or inside a block of `cfg`, whose
    commands left do not modify `y`, and at the end, `y` holds `v`. -/
@[expose] def CFGKeeps {l CmdT : Type} {P : PureExpr} [HasVarsImp P CmdT]
    (cfg : CFG l (BasicBlock l CmdT P)) (y : P.Ident) (v : P.Val) : CFGConfig l CmdT P → Prop
  | .atBlock g _ ρ => g = cfg ∧ ρ.store y = some v
  | .inBlock g _ cs _ ρ => g = cfg ∧ (∀ c ∈ cs, y ∉ HasVarsImp.modifiedVars (P := P) c) ∧
      ρ.store y = some v
  | .terminal ρ => ρ.store y = some v

/-- What remains of the runs of the commands `cs` from `ρ` in the world `world`: every run of a
    prefix of `cs` has its assertions hold in `world`, and every run of all of them whose
    assumptions hold in `world` ends in `Q`. -/
@[expose] def RestOK {P : PureExpr} {CmdT : Type} (EvalCmd : EvalCmdParamE P CmdT (Event P))
    {conditionInterp : ConditionInterp P} (world : conditionInterp.World) (ρ : Env P)
    (cs : List CmdT) (Q : Env P → Prop) : Prop :=
  ∀ tr σ' rest, CmdsRun EvalCmd ρ.factory ρ.store cs tr σ' rest →
    Trace.AssertionsHoldIn P conditionInterp world tr ∧
      (Trace.AssumptionsHold P conditionInterp world tr → rest = [] →
        Q { ρ with store := σ' })

/-- An invariant of the runs of the CFG `cfg` in the world `world`, given a precondition `I l`
    for every block `l` and the postcondition `Post`: before a block, its precondition; inside
    one, what remains of the runs of its commands, to what its transfer owes
    (`TransferCmd.Post`); at the end, the postcondition. -/
@[expose] def CFGInv {l CmdT : Type} {P : PureExpr} [HasBool P]
    (EvalCmd : EvalCmdParamE P CmdT (Event P)) {conditionInterp : ConditionInterp P}
    (cfg : CFG l (BasicBlock l CmdT P)) (I : l → Env P → Prop) (Post : Env P → Prop)
    (world : conditionInterp.World) : CFGConfig l CmdT P → Prop
  | .atBlock g t ρ => g = cfg ∧ I t ρ
  | .inBlock g _ cs tr ρ => g = cfg ∧ RestOK EvalCmd world ρ cs (TransferCmd.Post I Post tr)
  | .terminal ρ => Post ρ
