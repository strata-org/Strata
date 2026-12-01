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
  | atBlock : CFG l (DetBlock l CmdT P) → l → Env P → CFGConfig l CmdT P
  /-- Configuration within a block, retaining its label, residual commands, and transfer. -/
  | inBlock : CFG l (DetBlock l CmdT P) → l → List CmdT → DetTransferCmd l P → Env P →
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

/-- One CFG step over an abstract state: fetch a block, run one command, jump on a condition,
or `finish`. `StepCFGE` is this relation at `CFG`, `Env` and `CFGConfig`, and a language with a
richer state or more control (Cortex's heap, handlers and returns) uses the same rules.

A frame `fr : F` holds the CFG (`cfgOf`) and gives the commands of a fetched block
(`blockCmds`); a command runs from a state by `EvalCmd`, its result `r : R` turning the state
into `upd s r`; a jump condition evaluates in a state by `evalCond` against the Booleans of the
state's factory (`facOf`); configurations are built by `atB` and `inB`, and `finish` emits
`finEvs` and ends in `finTo`. -/
inductive StepCFGStateE {l CmdT : Type} [BEq l] (P : PureExpr) [HasBool P]
    {F : Type _} {S : Type _} {R : Type _} {C : Type _} {E : Type _}
    (cfgOf : F → CFG l (DetBlock l CmdT P)) (blockCmds : F → DetBlock l CmdT P → List CmdT)
    (facOf : S → P.Factory) (evalCond : S → P.Expr → Option P.Val)
    (EvalCmd : S → CmdT → R → List E → Prop) (upd : S → R → S)
    (atB : F → l → S → C) (inB : F → l → List CmdT → DetTransferCmd l P → S → C)
    (finEvs : F → S → List E) (finTo : F → S → C) : C → List E → C → Prop where
  /-- Fetch the block `t`. -/
  | fetch {fr t s b} :
      List.lookup t (cfgOf fr).blocks = .some b →
      StepCFGStateE P cfgOf blockCmds facOf evalCond EvalCmd upd atB inB finEvs finTo
        (atB fr t s) [] (inB fr t (blockCmds fr b) b.transfer s)
  /-- Run one command from the residual list. -/
  | step_cmd {fr t c cs tr s r evs} :
      EvalCmd s c r evs →
      StepCFGStateE P cfgOf blockCmds facOf evalCond EvalCmd upd atB inB finEvs finTo
        (inB fr t (c :: cs) tr s) evs (inB fr t cs tr (upd s r))
  /-- Empty residual and a true condition: jump to the true label. -/
  | goto_true {fr t c lt lf md s} :
      evalCond s c = .some (HasBool.ttVal (facOf s)) →
      StepCFGStateE P cfgOf blockCmds facOf evalCond EvalCmd upd atB inB finEvs finTo
        (inB fr t [] (.condGoto c lt lf md) s) [] (atB fr lt s)
  /-- Empty residual and a false condition: jump to the false label. -/
  | goto_false {fr t c lt lf md s} :
      evalCond s c = .some (HasBool.ffVal (facOf s)) →
      StepCFGStateE P cfgOf blockCmds facOf evalCond EvalCmd upd atB inB finEvs finTo
        (inB fr t [] (.condGoto c lt lf md) s) [] (atB fr lf s)
  /-- Empty residual and `finish`. -/
  | finish {fr t md s} :
      StepCFGStateE P cfgOf blockCmds facOf evalCond EvalCmd upd atB inB finEvs finTo
        (inB fr t [] (.finish md) s) (finEvs fr s) (finTo fr s)

/--
Per-command, event-labeled small-step operational semantics for a deterministic
CFG.

It is `StepCFGStateE` with the CFG as the frame and the environment as the state: a fetched
block runs its commands, a command updates only the store and emits the command's events,
conditions evaluate with `P.eval` in the environment, and `finish` emits nothing and ends in
`.terminal`. The source configuration supplies both the CFG program and execution
environment, and every rule preserves the program and factory, so `StepCFGE` itself captures
neither a factory nor a CFG program. An unconditional `.goto k` remains the definitional
special case `.condGoto HasBool.tt k k _` and is handled by `goto_true`.
-/
abbrev StepCFGE
    {l CmdT : Type} {EventT : Type _} [BEq l] (P : PureExpr)
    (EvalCmd : EvalCmdParamE P CmdT EventT)
    [HasBool P] [HasBoolOps P] [HasVal P] [HasFvars P] :
    CFGConfig l CmdT P → List EventT → CFGConfig l CmdT P → Prop :=
  StepCFGStateE P (fun g => g) (fun _ b => b.cmds) Env.factory
    (fun ρ c => P.eval ρ.factory ρ.store c) (fun ρ c σ' evs => EvalCmd ρ.factory ρ.store c σ' evs)
    (fun ρ σ' => { ρ with store := σ' }) CFGConfig.atBlock CFGConfig.inBlock (fun _ _ => [])
    (fun _ ρ => .terminal ρ)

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
    condition as `StepCFGE` evaluates it, and `finish` owes `Post`. -/
@[expose] def DetTransferCmd.Post {l : Type} {P : PureExpr} [HasBool P]
    (I : l → Env P → Prop) (Post : Env P → Prop) : DetTransferCmd l P → Env P → Prop
  | .condGoto c lt lf _, ρ =>
    (P.eval ρ.factory ρ.store c = some (HasBool.ttVal ρ.factory) → I lt ρ) ∧
      (P.eval ρ.factory ρ.store c = some (HasBool.ffVal ρ.factory) → I lf ρ)
  | .finish _, ρ => Post ρ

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
    (cfg : CFG l (DetBlock l CmdT P)) (y : P.Ident) (v : P.Val) : CFGConfig l CmdT P → Prop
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
    (`DetTransferCmd.Post`); at the end, the postcondition. -/
@[expose] def CFGInv {l CmdT : Type} {P : PureExpr} [HasBool P]
    (EvalCmd : EvalCmdParamE P CmdT (Event P)) {conditionInterp : ConditionInterp P}
    (cfg : CFG l (DetBlock l CmdT P)) (I : l → Env P → Prop) (Post : Env P → Prop)
    (world : conditionInterp.World) : CFGConfig l CmdT P → Prop
  | .atBlock g t ρ => g = cfg ∧ I t ρ
  | .inBlock g _ cs tr ρ => g = cfg ∧ RestOK EvalCmd world ρ cs (DetTransferCmd.Post I Post tr)
  | .terminal ρ => Post ρ
