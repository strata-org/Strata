/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Transform.PassiveVCOverapproxSpec
import all Strata.Transform.PassiveVCGenCoreProgram
meta import Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Transform.PassiveVCOverapproxSpec
import all Strata.Languages.Core.Statement
import all Strata.Util.ListMap
import all Strata.Transform.ProcBodyVerify

/-! A structured body declaring a local named as a parameter: `procedure P(x : int)` whose body
is `init x : int := 0; assert x == 0`. The passive VC phase accepts it (the declaration is the
body's first of `x`, so `uniquifyInits` keeps its name), while the checking list
`verifyStmts` declares `x` again in its scope, so it breaks the fourth conjunct of
`StructuredPre` (`Block.NoShadow`). -/

namespace Core.PassiveVC.StructuredShadowTest

open Imperative

/-- The body: `init x : int := 0; assert x == 0`. -/
def body : Statements :=
  [Statement.init "x" (.forAll [] .int) (.det (.intConst Core.coreLoc 0)) .empty,
   Statement.assert "a" (.eq Core.coreLoc (.fvar Core.coreLoc "x" (some .int))
     (.intConst Core.coreLoc 0)) .empty]

/-- `procedure P(x : int)` with the structured body `body`. -/
def shadowP : Procedure :=
  { header := { name := "P", typeArgs := [], inputs := [("x", .int)], outputs := [] }
    spec := { preconditions := [], postconditions := [] }
    body := .structured body false }

/--
info: {
  var x@2 : int;
  var $__vcA_0 : bool := true;
  var $__vcR_1 : bool := $__vcA_0 && x@2 == 0;
  var $__vcF_2 : bool := true && x@2 == 0;
  if * {
    var $__vcW_4 : bool := x@2 == 0 ==> x@2 == 0;
    assume [||]: $__vcF_2;
    assume [||]: $__vcR_1;
    assert [a]: $__vcW_4;
  }
  else {}
}
-/
#guard_msgs in
#eval match obligationProc .wp [] shadowP with
  | .ok p' => match p'.body with
    | .structured ss _ => IO.println (Std.format ss)
    | _ => IO.println "not a structured body"
  | .error e => IO.println e

/--
info: {
  var x@2 : int;
  var $__vcA_0 : bool := true;
  var $__vcR_1 : bool := $__vcA_0 && x@2 == 0;
  var $__vcF_2 : bool := true && x@2 == 0;
  if * {
    assume [||]: $__vcF_2;
    assume [||]: $__vcR_1;
    assert [a]: x@2 == 0;
  }
  else {}
}
-/
#guard_msgs in
#eval match obligationProc .sp [] shadowP with
  | .ok p' => match p'.body with
    | .structured ss _ => IO.println (Std.format ss)
    | _ => IO.println "not a structured body"
  | .error e => IO.println e

/-- The checking list of `shadowP` declares `x` while `x` is in scope. -/
example : ¬ Block.NoShadow [] (verifyStmts shadowP body) := by
  simp [verifyStmts, ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, shadowP, body,
    Procedure.Header.getInoutParams, getInoutParams, Procedure.Header.getOutputOnlyParams,
    Procedure.contractWrapped, Check.assumes, Check.asserts, ListMap.toList, ListMap.keys,
    Block.NoShadow, Stmt.NoShadow, Stmt.scopeDefs, Statement.init, Statement.assert,
    Command.definedVars, CmdExt.definedVars, Cmd.definedVars]

end Core.PassiveVC.StructuredShadowTest
