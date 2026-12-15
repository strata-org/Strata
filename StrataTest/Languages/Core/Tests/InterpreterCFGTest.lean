/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.InterpreterCFG
meta import Strata.Languages.Core.InterpreterEval

/-! # `runCoreInterpCFG` tests

A concrete executed run of a multi-block CFG under the faithful-legacy `EvalM`
instance that fetches a block, runs a command, follows a conditional transfer,
and reaches a terminal config; an executed run of a CFG whose block contains a
`.call`, confirming the driver dispatches the call through the procedure table; and runs
of a loop that end out of fuel. -/

meta section

namespace InterpreterCFGTest

open Core Lambda Imperative

private def id (name : String) : CoreIdent := ⟨name, ()⟩
private def int (n : Int) : Expression.Expr := .intConst default n
private def md : MetaData Expression := #[]
private def xVar : Expression.Expr := .read default (id "x") (some .int)

/-- A `CmdExt`-wrapped base command. -/
private def setX (v : Int) : Command := .cmd (.set (id "x") (.det (int v)) md)
private def coverX (label : String) : Command := .cmd (.cover label (.eq default xVar (int 2)) md)

/-- Start store with `x` predefined to `1`. -/
private def store0 : RStore Expression :=
  fun n => if n == id "x" then some (int 1) else none

private def π : String → Option Procedure := fun _ => none

/-! ## A CFG block containing a `.call`

The call-aware command type `Command = CmdExt Expression` lets a `.call` sit in a CFG
block, and the driver dispatches it through the procedure table `π`.  `π` resolves no
procedure, so the run halts at the call with `unsupportedCalleeNotFound`. -/
private def callCfg : CFG String (BasicBlock String Command Expression) :=
  { entry := "b0",
    blocks := [("b0", ⟨[CmdExt.call "callee" none [] md], .finish md, .empty⟩)] }

/-- The start environment: store `store0` at `Core.Factory`. -/
private def env0 : IEnv Expression := { store := .ofStore store0, factory := Core.Factory }

#guard match (((runCoreInterpCFG (m := EvalM) π 100
    (.atBlock callCfg "b0" env0)).run (EvalOpts.legacy 100)).run).run {} with
  | (.error (.stuck (.unsupportedCalleeNotFound "callee")), _) => true
  | _ => false

/-! ## A concrete executed run

The run of `cfg` takes the `true` branch of the conditional transfer, emits the cover
event of `b1`, and halts at `.terminal` with `x = 2`. -/
private def cfg : CFG String (BasicBlock String Command Expression) :=
  { entry := "b0",
    blocks :=
      [("b0", ⟨[setX 2], .condGoto (.eq default xVar (int 2)) "b1" "b2" md, .empty⟩),
       ("b1", ⟨[coverX "reached"], .finish md, .empty⟩),
       ("b2", ⟨[], .finish md, .empty⟩)] }

/-- Final store of a faithful-legacy CFG run that ends in a `.terminal` config; `none` for
    every other outcome, including an assert halt. -/
private def runCFGEvalStore (fuel : Nat)
    (c : ICFGConfig String Command Expression) : Option (RStore Expression) :=
  match (((runCoreInterpCFG (m := EvalM) π fuel c).run
            (EvalOpts.legacy fuel)).run).run {} with
  | (.ok (.terminal ρ), _) => some ρ.store.get
  | _ => none

-- The run reaches the terminal with `x = 2`.
#guard (runCFGEvalStore 100 (.atBlock cfg "b0" env0)).bind (fun s => s (id "x"))
  == some (int 2)

/-- Labels of the `cover` events a faithful-legacy CFG run emits, in emission order. -/
private def runCFGEvalCovers (fuel : Nat) (c : ICFGConfig String Command Expression) :
    List String :=
  ((((runCoreInterpCFG (m := EvalM) π fuel c).run
      (EvalOpts.legacy fuel)).run).run {}).2.traceRev.reverse.filterMap fun
    | .cover a => some a.label
    | _ => none

-- The conditional transfer takes the `true` branch: `b1`'s cover is the only cover emitted.
#guard runCFGEvalCovers 100 (.atBlock cfg "b0" env0) == ["reached"]

/-! ## Runs that run out of fuel

`count` counts `x` up from 1 while `x < 1000000`, longer than the runs' fuel lasts. At every
fuel from 1 to 60 its run ends out of fuel (`replayFuelExhausted`), also where the loop condition
or the increment is reached with less fuel left than evaluating it takes. -/
private def count : CFG String (BasicBlock String Command Expression) :=
  { entry := "b0",
    blocks :=
      [("b0", ⟨[], .condGoto (.app default (.app default intLtOp xVar) (int 1000000)) "b1" "b2"
          md, .empty⟩),
       ("b1", ⟨[.cmd (.set (id "x") (.det (.app default (.app default intAddOp xVar) (int 1))) md)],
          .condGoto (.boolConst default true) "b0" "b0" md, .empty⟩),
       ("b2", ⟨[], .finish md, .empty⟩)] }

-- The fuels from 1 to 60 at which the run of `count` ends other than out of fuel.
/-- info: [] -/
#guard_msgs in
#eval (List.range' 1 60).filter fun fuel =>
  match (((runCoreInterpCFG (m := EvalM) π fuel (.atBlock count "b0" env0)).run
      (EvalOpts.legacy fuel)).run).run {} with
  | (.error (.stuck .replayFuelExhausted), _) => false
  | _ => true

/-! `caller` calls `countS`, a structured procedure that counts `x` up from 1 while
`x < 1000000`. The callee's body runs through the structured driver. At every fuel from 1 to 60
the run of `caller` ends out of fuel, also where the callee's loop condition is reached with less
fuel left than evaluating it takes. -/
private def countS : Procedure :=
  { header := { name := id "countS", typeArgs := [], inputs := [], outputs := [(id "x", .int)] }
    spec := { preconditions := [], postconditions := [] }
    body := .structured [.cmd (setX 1),
      .loop (.det (.app default (.app default intLtOp xVar) (int 1000000))) none []
        [.cmd (.cmd (.set (id "x") (.det (.app default (.app default intAddOp xVar) (int 1))) md))]
        md] false }

private def πS : String → Option Procedure := fun n => if n == "countS" then some countS else none

private def caller : CFG String (BasicBlock String Command Expression) :=
  { entry := "b0",
    blocks := [("b0", ⟨[CmdExt.call "countS" none [.outArg (id "x")] md], .finish md, .empty⟩)] }

-- The fuels from 1 to 60 at which the run of `caller` ends other than out of fuel.
/-- info: [] -/
#guard_msgs in
#eval (List.range' 1 60).filter fun fuel =>
  match (((runCoreInterpCFG (m := EvalM) πS fuel (.atBlock caller "b0" env0)).run
      (EvalOpts.legacy fuel)).run).run {} with
  | (.error (.stuck .replayFuelExhausted), _) => false
  | _ => true

end InterpreterCFGTest
