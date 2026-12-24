/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open Strata

/-! # `EvalM` stops at a read of a field written nowhere

A Laurel `new` writes no field, and Laurel's initial heap is a map chosen nondeterministically:
under `ChoicePolicy.halt`, `EvalM` gives it the default and marks the keys of the map written
since (`Core.Program.ChoiceCtx.mapDep`); under `ChoicePolicy.pickDefault` it reads the
default, and `Core.Program.mayRestOnPicked` says whether the outcome may rest on it. An assertion
that reads a field before it is written stops (`Unwritten`); one that reads it after a write runs
(`Written`). In `ByCall`, a called procedure writes `d#i`, and the run reads `e#i`, written
nowhere: the field's destructor applied to the heap's default is a value Core leaves unspecified,
so under `ChoicePolicy.halt` the run stops when it evaluates it (`Core.Program.callEval`),
though the assertion reads only `d#i`; under `ChoicePolicy.pickDefault` the outcome is not
marked, since no check reads that value. An output read from such a field may hold a picked value (`UseBool`). -/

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

/-- Run the entry `n` of `program` as `Core.Program.interpretEntriesEval` does: under
    `ChoicePolicy.halt`, the failures it collected and why it stopped; under
    `ChoicePolicy.pickDefault`, whether its outcome may rest on a picked value
    (`EvalInterpretOutcome.picked`). -/
private def runs (n : String) : IO Unit := do
  let lp ← StrataTest.Util.translateLaurel program
  let some core := (← Laurel.translate { analysisMode := .Execute } lp).1
    | IO.println "no translation"
  let .ok core := Core.typeCheck Core.VerifyOptions.quiet core | IO.println "no type check"
  let entry := (Core.Program.Procedure.find? core ⟨n, ()⟩).toList
  match Core.Program.interpretEntriesEval .execute .ignore core entry 10000
      (precondChecks := false),
    Core.Program.interpretEntriesEval .execute .ignore core entry 10000
      (precondChecks := false) (choicePolicy := .pickDefault) with
  | .ok h, .ok p =>
    IO.println s!"halt: {h.diagnostics.size + h.unmapped.size} {h.errors.toList.map (·.2.describe)} \
                  pick: picked={!p.picked.isEmpty}"
  | _, _ => IO.println "no run"

/-- info: halt: 0 [nondeterministic choice unsupported in concrete evaluation] pick: picked=true -/
#guard_msgs in #eval runs "Unwritten"

/-- info: halt: 0 [] pick: picked=false -/
#guard_msgs in #eval runs "Written"

/-- info: halt: 0 [nondeterministic choice unsupported in concrete evaluation] pick: picked=false -/
#guard_msgs in #eval runs "ByCall"

/-- info: halt: 0 [] pick: picked=true -/
#guard_msgs in #eval runs "UseBool"

end EvalMHeapFieldTest
