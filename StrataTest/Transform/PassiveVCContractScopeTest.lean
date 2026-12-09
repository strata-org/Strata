/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Transform.PassiveVCGenCoreProgram

meta section

/-! # Passive VC generation rejects a contract outside the parameters' scope

The check of a body against its contract declares the parameters and the `old` snapshots at
its entry; the body's scoping says nothing of what the contract reads. A postcondition reading
a body local, of a structured or a CFG body, or two parameters of one name, are rejected with an
internal error: the type checker rejects all of them, so pipeline runs do not reach this
check. -/

namespace Core.PassiveVC.ContractScopeTest
open Imperative

/-- `init y : int := 0`. -/
def body : Statements :=
  [Stmt.cmd (CmdExt.cmd (.init "y" (.forAll [] .int) (.det (.intConst Core.coreLoc 0)) .empty))]

/-- `y == 0`. -/
def post : Expression.Expr :=
  .eq Core.coreLoc (.fvar Core.coreLoc "y" (some .int)) (.intConst Core.coreLoc 0)

/-- `procedure P() ensures y == 0 { init y : int := 0 }`. -/
def readsLocal : Procedure :=
  { header := { name := "P", typeArgs := [], inputs := [], outputs := [] }
    spec := { preconditions := [], postconditions := [("post", { expr := post })] }
    body := .structured body false }

#guard match obligationProc .wp [] readsLocal with
  | .error e => e == "internal error: procedure 'P' has a contract reading 'y', which is not a " ++
      "parameter or an `old` snapshot"
  | .ok _ => false

/-- `procedure Q(x : int, x : int) { init y : int := 0 }`. -/
def twoX : Procedure :=
  { header := { name := "Q", typeArgs := [], inputs := [("x", .int), ("x", .int)], outputs := [] }
    spec := { preconditions := [], postconditions := [] }
    body := .structured body false }

#guard match obligationProc .wp [] twoX with
  | .error e =>
    e == "internal error: procedure 'Q' declares a parameter or `old` snapshot name twice"
  | .ok _ => false

/-- `entry: init y : int := 0; finish`. -/
def cfgBody : DetCFG :=
  { entry := "entry", blocks := [("entry", {
      cmds := [.cmd (.init "y" (.forAll [] .int) (.det (.intConst Core.coreLoc 0)) .empty)],
      transfer := .finish .empty })] }

/-- `procedure R() ensures y == 0` with the CFG body `cfgBody`. -/
def cfgReadsLocal : Procedure :=
  { header := { name := "R", typeArgs := [], inputs := [], outputs := [] }
    spec := { preconditions := [], postconditions := [("post", { expr := post })] }
    body := .cfg cfgBody false }

#guard match obligationProc .sp [] cfgReadsLocal with
  | .error e => e == "internal error: procedure 'R' has a contract reading 'y', which is not a " ++
      "parameter or an `old` snapshot"
  | .ok _ => false

end Core.PassiveVC.ContractScopeTest
