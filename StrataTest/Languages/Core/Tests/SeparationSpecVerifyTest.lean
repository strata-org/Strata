/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import Strata.Languages.Core

/-! # The SMT verifier refuses `spec separation(h)` contracts

`spec separation(h)` contracts are proved in Lean (`Core.Logic.Separation`). The SMT verifier
does not support them, so `Core.verify` refuses, as unsupported, a program one of whose
procedures to verify (all, or those `proceduresToVerify` names and their callees) has a clause
generated from a `spec separation(h)` block, which carries the metadata
entry `Core.SeparationSpec.separationSpecTag` (`Core.separationSpecProc?`). A caller of such a
procedure is not verified against a contract that nothing proves. The printer prints such a
contract back as its `spec separation(h)` block, so a program printed and parsed again is refused
too.

The refusal keys on where the contract came from, not on the functions it uses. A `Map.sepConj`
written by hand, here in a function's body, reaches the solver, which reads it through its
axiom: the contract that uses it is reported unproved, as in any modular verification.
-/

open Strata

namespace Strata.SeparationSpecVerifyTest

/-- A procedure with a `spec separation(h)` contract, and a caller that asserts `false`. -/
private def sepPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(inout h : Map int (Option int))
spec separation(h) {
  requires true;
  ensures true;
}
{
};
procedure Caller(inout h : Map int (Option int))
spec {
  ensures [bad]: false;
}
{
  call P(inout h);
};
#end

/-- A function whose body uses `Map.sepConj`, a procedure whose ordinary contract reads it, and
    a caller. -/
private def sepFuncPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
function mySep(m : Map int (Option int)) : bool {
  Map.sepConj(m, fun a : Map int (Option int) => false, fun b : Map int (Option int) => true,
    None())
}
procedure P(inout h : Map int (Option int))
spec {
  ensures [e]: mySep(h);
}
{
};
procedure Caller(inout h : Map int (Option int))
{
  call P(inout h);
  assert [wrongFalse]: false;
};
#end

/-- The program `sepPgm` prints to, parsed again: the printer prints `P`'s contract back as its
    `spec separation(h)` block, so the program is still refused. -/
private def sepPrintedPgm : StrataDDM.Program :=
#strata
program Core;

datatype Option (a : Type) {
  None(),
  Some(val : a)
};
procedure P (inout h : Map int (Option int))
spec separation(h) {
  requires [P_requires_0]: true;
  ensures [P_ensures_1]: true;
  } {
};
procedure Caller (inout h : Map int (Option int))
spec {
  ensures [bad]: false;
  } {
  call P(inout h);
};
#end

/-- A program without separation logic. -/
private def plainPgm : StrataDDM.Program :=
#strata
program Core;
procedure Q(x : int, out y : int)
spec {
  ensures [y_eq]: y == x;
}
{
  y := x;
};
#end

/-- What `Core.verify` says of a program: the first sentence of its refusal, or the labels of
    the obligations it did not prove. -/
private def verdict (p : StrataDDM.Program) (procs : Option (List String) := none)
    (givenPipeline : Bool := false) : IO String := do
  let dir ← IO.FS.createTempDir
  let options := { _root_.Core.VerifyOptions.quiet with proceduresToVerify := procs }
  let pipeline ← if givenPipeline then
      pure (some (← IO.ofExcept (Strata.Core.pipelineWithoutContextualRewrite options)))
    else pure none
  let r ← (_root_.Core.verify (HoareUtils.cstToAST p) dir options
    (pipeline := pipeline)).toBaseIO
  IO.FS.removeDirAll dir
  match r with
  | .ok rs => return s!"not proved: {(rs.toList.filter (!·.isSuccess)).map (·.obligation.label)}"
  | .error e => return ((toString e).splitOn ". The SMT").headD ""

/-- info: "❌ Unsupported: procedure 'P' has a `spec separation(h)` contract" -/
#guard_msgs in
#eval verdict sepPgm

-- `P`'s ensures clause `e` is reported unproved: `mySep(h)` is false of every heap. The caller's
-- `wrongFalse` assumes it, as modular verification does, and passes.
/-- info: "not proved: [e]" -/
#guard_msgs in
#eval verdict sepFuncPgm

/-- info: "❌ Unsupported: procedure 'P' has a `spec separation(h)` contract" -/
#guard_msgs in
#eval verdict sepPrintedPgm

/-- info: "not proved: []" -/
#guard_msgs in
#eval verdict plainPgm

/-- A procedure with a `spec separation(h)` contract, one that calls it, and an unrelated
    ordinary procedure `Q`. -/
private def mixedPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(inout h : Map int (Option int))
spec separation(h) {
  requires true;
  ensures true;
}
{
};
procedure Caller(inout h : Map int (Option int))
spec {
  ensures [bad]: false;
}
{
  call P(inout h);
};
procedure Q(x : int, out y : int)
spec {
  ensures [y_eq]: y == x;
}
{
  y := x;
};
#end

-- Verifying only `Q`, which neither has nor calls a separation contract, is not refused.
/-- info: "not proved: []" -/
#guard_msgs in
#eval verdict mixedPgm (some ["Q"])

-- Verifying `Caller` is refused: it calls `P`, whose contract it would assume.
/-- info: "❌ Unsupported: procedure 'P' has a `spec separation(h)` contract" -/
#guard_msgs in
#eval verdict mixedPgm (some ["Caller"])

-- With a pipeline the caller gives, the refusal checks the whole program: such a pipeline may
-- filter by another list than `proceduresToVerify`, or not at all. So the program is refused
-- even for `Q`, which fails closed.
/-- info: "❌ Unsupported: procedure 'P' has a `spec separation(h)` contract" -/
#guard_msgs in
#eval verdict mixedPgm (some ["Q"]) (givenPipeline := true)

end Strata.SeparationSpecVerifyTest
