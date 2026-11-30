/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic
public import Strata.Languages.Core.Analysis.ProcedureCorrectness

/-! # Monadic semantics of Core

The monadic semantics of Core statements and procedure bodies over the reference runtime of
Core's expressions (`Ref`): `denoteStmt` runs a statement, and `verifyProcedure` runs a procedure
body as its verification does, then checks its non-free postconditions. `denoteCFG` runs a CFG
from its entry block.

Key definitions: `Ref`, `denoteStmt`, `denoteCFG`, `verifyProcedure`, `chkEval`, `Request`.
-/

namespace Core.Monadic

open Imperative hiding CallMode
open Imperative.Monadic Strata.Semantics.Monadic

public section

/-- The reference runtime of Core's expressions. -/
noncomputable abbrev Ref : Imperative.Monadic.Runtime.{1, 1} Expression :=
  Imperative.Monadic.Runtime.ofPure Expression

/-- The monadic run of a Core statement from `ρ₀`, with the program's procedures as callees. -/
@[expose] noncomputable def denoteStmt (p : Program) (mode : CallMode)
    (chk : Event Expression → Bool) (scope : String) (s : Statement)
    (ρ₀ : Imperative.Env Expression) :
    M (MState Expression Ref) PEmpty.{2} (Event Expression) (Outcome Expression Ref) :=
  denote Ref p.findProcByString? mode chk scope (MAnyConfig.ofConfig (.stmt (.stmt s ρ₀)))

/-- The monadic run of a Core CFG from its entry block in `ρ₀`, with the program's procedures as
    callees. -/
@[expose] noncomputable def denoteCFG (p : Program) (mode : CallMode)
    (chk : Event Expression → Bool) (scope : String) (g : Imperative.DetCFG Expression Command)
    (ρ₀ : Imperative.Env Expression) :
    M (MState Expression Ref) PEmpty.{2} (Event Expression) (Outcome Expression Ref) :=
  denote Ref p.findProcByString? mode chk scope (MAnyConfig.ofConfig (.cfg (.atBlock g g.entry ρ₀)))

/-- Run a procedure body as its verification does: the body from `Body.startConfig` (a structured
    body wrapped in `Stmt.block "" ss #[]`, a CFG body from its entry block), then its non-free
    postconditions as checked assertions at the body's final environment (`Body.finalEnv`). -/
@[expose] noncomputable def verifyProcedure (p : Program) (mode : CallMode)
    (chk : Event Expression → Bool) (name : String) (ρ₀ : Imperative.Env Expression) :
    M (MState Expression Ref) PEmpty.{2} (Event Expression) (Outcome Expression Ref) :=
  match p.findProcByString? name with
  | none => M.stuck
  | some proc => do
    let r ← denote Ref p.findProcByString? mode chk name
      (MAnyConfig.ofConfig (proc.body.startConfig ρ₀))
    commit Ref chk (Core.Specification.postconditionAsserts proc (proc.body.finalEnv ρ₀ r.env.toEnv))
    pure r

/-- The check reading of Core's denotational evaluator. -/
@[expose] noncomputable def chkEval : Event Expression → Bool := fun e => open Classical in
  decide (Expression.eval e.condition.factory e.condition.store e.condition.expr =
    some (HasBool.ttVal e.condition.factory))

/-- A request to run a Core statement: the program, the call mode, the check reading, the scope,
    the statement and the start environment. -/
structure Request where
  /-- The program whose procedures are the callees. -/
  prog : Program
  /-- How calls are run. -/
  mode : CallMode
  /-- The check reading. -/
  chk : Event Expression → Bool
  /-- The procedure the statement belongs to. -/
  scope : String
  /-- The statement. -/
  stmt : Statement
  /-- The start environment. -/
  env : Imperative.Env Expression

end -- public section

end Core.Monadic
