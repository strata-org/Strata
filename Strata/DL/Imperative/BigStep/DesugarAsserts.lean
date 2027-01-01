/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.BigStep.Sem

/-! # Desugaring an assertion into a check and an assumption

An `assert l e md` emits the check of its condition and then its assumption, in one step
(`EvalCmdE.eval_assert`). `Block.desugarAsserts` rewrites each `assert l e md` of a statement
list, at every depth, into `check l e md` followed by `assume l e md`, which emit the same two
events in two steps. Its properties are in `Strata.DL.Imperative.BigStep.DesugarAssertsProps`.

Key definitions: `Cmd.desugarAssert`, `Stmt.desugarAsserts`, `Block.desugarAsserts`. -/

namespace Imperative

public section

variable {P : PureExpr}

/-- The statements a command desugars into: an `assert` becomes the `check` and then the
    `assume` of its condition, with its label and metadata; every other command is kept. -/
@[expose] def Cmd.desugarAssert : Cmd P → List (Stmt P (CmdExt P))
  | .event .assert l e md => [.cmd (.cmd (.check l e md)), .cmd (.cmd (.assume l e md))]
  | .event .check l e md => [.cmd (.cmd (.check l e md))]
  | .event .assume l e md => [.cmd (.cmd (.assume l e md))]
  | .event .cover l e md => [.cmd (.cmd (.cover l e md))]
  | .init x ty e md => [.cmd (.cmd (.init x ty e md))]
  | .set x e md => [.cmd (.cmd (.set x e md))]

mutual
/-- The statements a statement desugars into: each `assert` of it, at every depth, becomes the
    `check` and then the `assume` of its condition (`Cmd.desugarAssert`). -/
@[expose] def Stmt.desugarAsserts : Stmt P (CmdExt P) → List (Stmt P (CmdExt P))
  | .cmd (.cmd c) => Cmd.desugarAssert c
  | .cmd (.call n tys args md) => [.cmd (.call n tys args md)]
  | .block l ss md => [.block l (Block.desugarAsserts ss) md]
  | .ite c tss ess md => [.ite c (Block.desugarAsserts tss) (Block.desugarAsserts ess) md]
  | .loop g m inv body md => [.loop g m inv (Block.desugarAsserts body) md]
  | .exit l md => [.exit l md]
/-- A statement list with each `assert`, at every depth, desugared into the `check` and then the
    `assume` of its condition (`Stmt.desugarAsserts`). -/
@[expose] def Block.desugarAsserts : List (Stmt P (CmdExt P)) → List (Stmt P (CmdExt P))
  | [] => []
  | s :: ss => Stmt.desugarAsserts s ++ Block.desugarAsserts ss
end

end -- public section

end Imperative
