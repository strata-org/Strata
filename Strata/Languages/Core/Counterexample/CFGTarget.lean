/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Counterexample.CFGLift

/-! # The target of a CFG counterexample

The check a counterexample of a CFG procedure is decided for (`CFGTarget`), in a module of its
own so that the pipeline's phases can name the type of their CFG back-links. How a target is
decided is in `CFGSourceReplay.lean`.

Key definitions: `CFGTarget`, `CFGTarget.isCover`. -/

namespace Core.CFGSourceReplay

open Imperative

@[expose] public section

/-- The target a CFG counterexample is decided for: an assertion or cover of the replayed CFG,
    or a check that is not a command of the procedure, decided by a walk over the run as
    `pointRun` and `loopVCRun` decide such checks on statement runs. -/
inductive CFGTarget where
  /-- An assertion of the replayed CFG, or a cover when `isCover`, by id. An assertion and a
      cover can share an id; they are different targets. -/
  | assert (id : AssertId Expression) (isCover : Bool)
  /-- `expr` is false just before the command with metadata `cmdMd` (`atTransfer`: before the
      branch of the block whose transfer has that metadata). -/
  | point (cmdMd : MetaData Expression) (atTransfer : Bool) (expr : Expression.Expr)
  /-- The invariant `inv` is false on entering the header `h` from outside the loop; `back`
      lists the sources of the loop's back edges. -/
  | loopEntry (h : String) (back : List String) (inv : Expression.Expr)
  /-- The invariant `inv` is false on entering the header `h` along the back edge from
      `src`. -/
  | loopMaintain (h src : String) (inv : Expression.Expr)

/-- Whether the target is a cover. -/
def CFGTarget.isCover : CFGTarget → Bool
  | .assert _ k => k
  | .point .. | .loopEntry .. | .loopMaintain .. => false

end -- public section

end Core.CFGSourceReplay
