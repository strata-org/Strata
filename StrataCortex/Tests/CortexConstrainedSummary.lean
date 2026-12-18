/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataLaurel.Tests.Util.TestLaurel
meta import Strata.Languages.Core

/-!
# The property summary of a constrained type

A constrained type may carry a property summary (`ConstrainedDecl.summary`). Each assertion that a
value meets its constraint then carries that summary, as a precondition's does: at a write of a
field of the type, at an argument of a call, and where a procedure returns an output of the
type. An assertion that already has a summary keeps it. The assertion at a return is located at
the return where the return has a location, and at the procedure otherwise, as below, where the
Laurel translation gives the return none.
-/

open StrataTest.Util
open Strata

meta section

/-- Each obligation of the Core program that Cortex lowers `block` to, with the constrained type
    `pos` given the summary "the value is positive": its label, its property summary, and the
    byte offset of its location. -/
private def obligations (block : StrataDDM.SourcedProgram) : IO Unit := do
  let laurel ← translateLaurel block.program
  let some cortex := (Cortex.toCortex {} laurel).1
    | throw (IO.userError "Cortex translation failed")
  let cortex := { cortex with constrained := cortex.constrained.map fun c =>
    if c.name == "pos" then { c with summary := some "the value is positive" } else c }
  let core ← IO.ofExcept (Cortex.toCoreProgram cortex)
  let opts := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
  let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
  for r in rs do
    let md := r.obligation.metadata
    let loc := (Imperative.getFileRange md).map (·.range.start.byteIdx)
    IO.println s!"{r.obligation.label}: {md.getPropertySummary} at {loc}: {r.formatOutcome}"

private def pgm : StrataDDM.SourcedProgram :=
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
composite Cell { var v: pos }
procedure takesPos(p: pos)
  opaque
{
};
procedure writeField(c: Cell, x: int)
  opaque
  modifies *
{
    c#v := x
};
procedure passArg(x: int)
  opaque
{
    takesPos(x)
};
procedure returnValue(x: int) returns (r: pos)
  opaque
{
    r := x
};
procedure summarized(x: int)
  opaque
{
    assert x > 0 summary "own summary"
};
#end

/--
info: constraint_pos_1: (some (the value is positive)) at (some 2119): ❌ fail
constraint_pos_0: (some (the value is positive)) at (some 2172): ❌ fail
constraint_pos_0: (some (the value is positive)) at (some 2197): ❌ fail
assert_4: (some (own summary)) at (some 2303): ❌ fail
-/
#guard_msgs in
#eval obligations pgm

end
