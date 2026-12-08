/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Transform.PassiveVCGenCoreProgram

meta section

/-! # Passive VC generation rejects a structured body with a call

`convert` rejects the calls it sees, but the lowering to a CFG drops what follows an `exit`,
so a call there would reach no check. `procObligations` rejects every structured body with a
call; in the pipeline, call elimination has removed them before this phase. -/

namespace Core.PassiveVC.DeadCallTest
open Imperative

/-- `l: { exit l; call f(); }`. -/
def body : Statements :=
  [Stmt.block "l" [Stmt.exit "l" .empty, Stmt.cmd (CmdExt.call "f" none [] .empty)] .empty]

/-- `procedure P()` with the body `body`. -/
def P0 : Procedure :=
  { header := { name := "P", typeArgs := [], inputs := [], outputs := [] }
    spec := { preconditions := [], postconditions := [] }
    body := .structured body false }

#guard Statements.noCalls body == false

#guard match obligationProc .wp [] P0, obligationProc .sp [] P0 with
  | .error e₁, .error e₂ => e₁.startsWith "internal error: procedure 'P' has a procedure call" &&
      e₂.startsWith "internal error: procedure 'P' has a procedure call"
  | _, _ => false

end Core.PassiveVC.DeadCallTest
