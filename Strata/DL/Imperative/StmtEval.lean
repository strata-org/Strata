/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Stmt
public import Strata.DL.Imperative.BasicBlock

namespace Imperative

public section

/-! ## Generic small-step evaluator

`RunConfig` mirrors `Config` but is parameterized by a generic state type `S`
instead of `Env P`, so that concrete interpreters (e.g. Core) can thread their
own rich environment through the stepper.
-/

/-- Configuration for the generic stepper, parameterized by state `S`. -/
inductive RunConfig (P : PureExpr) (CmdT : Type) (S : Type) where
  | stmt   : Stmt P CmdT → S → RunConfig P CmdT S
  | stmts  : List (Stmt P CmdT) → S → RunConfig P CmdT S
  | terminal : S → RunConfig P CmdT S
  | exiting  : String → S → RunConfig P CmdT S
  | block  : String → RunConfig P CmdT S → RunConfig P CmdT S
  | seq    : RunConfig P CmdT S → List (Stmt P CmdT) → RunConfig P CmdT S

def RunConfig.state : RunConfig P CmdT S → S
  | .stmt _ s | .stmts _ s | .terminal s | .exiting _ s => s
  | .block _ inner => inner.state
  | .seq inner _ => inner.state

/-- Operations the stepper needs from the state. -/
structure RunOps (P : PureExpr) (CmdT : Type) (S : Type) where
  /-- Evaluate a expression to a value. -/
  evalExpr : S → P.Expr → Option P.Expr
  /-- Execute a command, producing a new state. -/
  evalCmd : S → CmdT → S
  /-- Push a new variable scope (for blocks). -/
  pushScope : S → S := id
  /-- Pop a variable scope (for blocks). -/
  popScope : S → S := id
  /-- Produce a new state with an error -/
  addError : S → String -> S
  /-- Check if the state has an error (to short-circuit execution). -/
  hasError : S → Bool := fun _ => false

def runStep [BEq P.Expr] [HasBool P]
    (ops : RunOps P CmdT S)
    (c : RunConfig P CmdT S) : RunConfig P CmdT S :=
  match c with
  | .terminal _ => c
  | .exiting _ _ => c

  | .stmt (.cmd cmd) ρ => .terminal (ops.evalCmd ρ cmd)

  | .stmt (.block label ss _) ρ => .block label (.stmts ss (ops.pushScope ρ))

  | .stmt (.ite cond tss ess _) ρ =>
    match cond with
    | .nondet => .stmts tss ρ
    | .det e =>
      match ops.evalExpr ρ e with
      | some v =>
        if v == HasBool.tt then .stmts tss ρ
        else .stmts ess ρ
      | none => .terminal (ops.addError ρ "ITE condition did not reduce to bool")

  | .stmt s@(.loop guard _ _ body _) ρ =>
    match guard with
    | .nondet => .terminal ρ
    | .det g =>
      match ops.evalExpr ρ g with
      | some v =>
        if v == HasBool.tt then .stmts (body ++ [s]) ρ
        else .terminal ρ
      | none => .terminal (ops.addError ρ "Loop guard did not reduce to bool")

  | .stmt (.exit label _) ρ => .exiting label ρ

  | .stmts [] ρ => .terminal ρ

  | .stmts (s :: ss) ρ =>
    if ops.hasError ρ then .terminal ρ
    else .seq (.stmt s ρ) ss

  | .seq inner ss =>
    match inner with
    | .terminal ρ' => .stmts ss ρ'
    | .exiting label ρ' => .exiting label ρ'
    | _ => .seq (runStep ops inner) ss

  | .block label inner =>
    match inner with
    | .terminal ρ' => .terminal (ops.popScope ρ')
    | .exiting l ρ' =>
      if l == label then .terminal (ops.popScope ρ')
      else .exiting l (ops.popScope ρ')
    | _ => .block label (runStep ops inner)

def runStmt [BEq P.Expr] [HasBool P]
    (ops : RunOps P CmdT S)
    (fuel : Nat)
    (c : RunConfig P CmdT S) : RunConfig P CmdT S :=
  match c with
  | .terminal _ => c
  | _ =>
    match fuel with
    | 0 => c
    | fuel + 1 => runStmt ops fuel (runStep ops c)

/-- Run the deterministic control-flow graph `blocks` from the block labelled `label`,
    one block per unit of fuel: each command of the block, then its transfer. Running
    out of fuel leaves a configuration that is not terminal, as `runStmt` does. -/
def runCFG [BEq P.Expr] [HasBool P] [BEq Label]
    (ops : RunOps P CmdT S) (blocks : List (Label × DetBlock Label CmdT P))
    (fuel : Nat) (label : Label) (ρ : S) : RunConfig P CmdT S :=
  match fuel with
  | 0 => .stmts [] ρ
  | fuel + 1 =>
    match blocks.lookup label with
    | none => .terminal (ops.addError ρ "jump to a block the graph does not have")
    | some b =>
      let ρ := b.cmds.foldl (fun ρ c => if ops.hasError ρ then ρ else ops.evalCmd ρ c) ρ
      if ops.hasError ρ then .terminal ρ else
      match b.transfer with
      | .finish _ => .terminal ρ
      | .condGoto c lt lf _ =>
        match ops.evalExpr ρ c with
        | some v => runCFG ops blocks fuel (if v == HasBool.tt then lt else lf) ρ
        | none => .terminal (ops.addError ρ "branch condition did not reduce to bool")
      | .nondetGoto _ _ _ => .terminal (ops.addError ρ "nondeterministic jump cannot be run")

end -- public section
end Imperative
