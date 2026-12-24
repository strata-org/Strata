/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open Strata

/-! # `EvalM` stops at a read of a field written nowhere

A Laurel `new` writes no field, and Laurel's initial heap is a map chosen nondeterministically:
under `ChoicePolicy.halt`, `EvalM` gives it the default and marks the keys of the map written
since (`Core.Program.ChoiceCtx.mapDep`). An assertion that reads a field before it is written stops
(`Unwritten`); one that reads it after a write runs (`Written`). In `ByCall`, a called procedure
writes `d#i`, and the run reads `e#i`, written nowhere: the field's destructor applied to the
heap's default is a value Core leaves unspecified, so under `ChoicePolicy.halt` the run stops
when it evaluates it (`Core.Program.callEval`), though the assertion reads only `d#i`; the row
records that the run in pick mode picked a value there. An output read from such a field may hold a picked value (`UseBool`). -/

namespace EvalMHeapFieldTest

private def program := #strata
program Laurel;
composite D {
  var b: bool
  var i: int
}
procedure Unwritten()
  entry
  opaque
  modifies *
{
  var d: D := new D;
  assert d#b
};
procedure Written()
  entry
  opaque
  modifies *
{
  var d: D := new D;
  d#b := true;
  assert d#b
};
procedure setI(d: D)
  opaque
  modifies *
{
  d#i := 3
};
procedure ByCall()
  entry
  opaque
  modifies *
{
  var d: D := new D;
  var e: D := new D;
  setI(d);
  e#i := e#i + 1;
  assert d#i == 3
};
procedure UseBool() returns (r: bool)
  entry
  opaque
  modifies *
{
  var d: D := new D;
  r := d#b
};
#end

/-- Compare the two interpreters on the entry `n` of `program`: whether they agree, whether
    `EvalM`'s observation may rest on a picked value, then the failures, outputs and stop of
    `EvalM`. -/
private def compared (n : String) : IO Unit := do
  let lp ← StrataTest.Util.translateLaurel program
  let some core := (← Laurel.translate { analysisMode := .Execute } lp).1
    | IO.println "no translation"
  let .ok core := Core.typeCheck Core.VerifyOptions.quiet core | IO.println "no type check"
  match ← Core.InterpCompare.compareEntries .execute core
      (Core.Program.Procedure.find? core ⟨n, ()⟩).toList 10000 (precondChecks := false) with
  | .ok [r] =>
    let o := r.evalM
    IO.println s!"agree={r.agree} picked={r.pickedDefault} evalM: {o.failures} {o.outputs} {o.stop}"
  | _ => IO.println "no comparison"

/-- info: agree=false picked=false evalM: [] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation)) -/
#guard_msgs in #eval compared "Unwritten"

/-- info: agree=true picked=false evalM: [] [] none -/
#guard_msgs in #eval compared "Written"

/-- info: agree=false picked=true evalM: [] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation)) -/
#guard_msgs in #eval compared "ByCall"

/-- info: agree=false picked=true evalM: [] [false] none -/
#guard_msgs in #eval compared "UseBool"

end EvalMHeapFieldTest
