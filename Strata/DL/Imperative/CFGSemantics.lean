/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.BasicBlock
public import Strata.DL.Imperative.StmtSemantics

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
