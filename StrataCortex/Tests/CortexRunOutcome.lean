/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Cli
meta import StrataCortex.Tests.Util.TestCortex

/-!
# How a run on the Cortex interpreter ends, and how it exits

A run of a program's entry procedures passes, fails a check, stops, or ends on an interpreter error. A stop, an
assertion or precondition that is the literal `false` with a summary `<kind>: <detail>`, a heap access that Java
answers with an exception (a dereference of no object, an index out of range, a negative array length, an
element type the array does not have), a read of a field that holds no value, or one of the interpreter's bounds
running out, has no verdict. The worst entry decides how the run ends, an interpreter
error before a failed check and a failed check before a stop. `Cortex.Cli.runExitCode` is the code
`cortexWireInterpretBinary` exits with.
-/

open Strata Cortex.Wire
open Cortex.TestCortex

namespace Cortex.RunOutcomeTest

meta def fails (n : Nat) : Wire.Cmd := .assert "bad" (.eq (.int 1) (.int 2)) none (at_ n)
meta def stops (n : Nat) : Wire.Cmd := .assert "s" (.bool false) (some "no-model: a call the frontend has no model of") (at_ n)
/-- Reads a field of a variable that refers to no object: a stop. -/
meta def dangles (n : Nat) : List Wire.Cmd :=
  [.init "x" (.named "Box") none (at_ n), .init "t" .int none (at_ n), .readField "t" (.var "x") "Box" "v" (at_ n)]
/-- Reads an element of a variable that refers to no object, at an index that does not evaluate: a stop all the
same, as the array is dereferenced first. -/
meta def danglesStuck (n : Nat) : List Wire.Cmd :=
  [.init "a" (.array .int) none (at_ n), .init "t" .int none (at_ n),
   .readElem "t" (.var "a") (.op "Int.Div" [.int 1, .int 0]) .int (at_ n)]
/-- Checks that a null reference is not null, at `n`, and unwraps it, at `unwrap`: an interpreter error after a failed
check. -/
meta def unwrapsNull (n : Nat) (unwrap : FileRange := at_ (n + 1)) (check : FileRange := at_ n) : List Wire.Cmd :=
  [.init "x" (.named "NullableRef") (some (.op "Null" [])) (at_ n),
   .assert "nn" (.op "isNonNull" [.var "x"]) (some Cortex.JavaPrelude.nullCheckSummary) check,
   .init "y" (.named "java.lang.Object") none unwrap, .set "y" (some (.op "NullableRef..value!" [.var "x"])) unwrap]
/-- Reads an element outside an array: a stop. -/
meta def outOfRange (n : Nat) : List Wire.Cmd :=
  [.init "a" (.array .int) none (at_ n), .newArray "a" .int (.int 1) (at_ n),
   .init "t" .int none (at_ n), .readElem "t" (.var "a") (.int 5) .int (at_ n)]
/-- Reads the length of an object that is not an array: an interpreter error. -/
meta def errs (n : Nat) : List Wire.Cmd :=
  [.init "b" (.named "Box") none (at_ n), .new "b" "Box" (at_ n),
   .init "t" .int none (at_ n), .arrayLength "t" (.var "b") (at_ n)]

/-- A procedure without a body whose precondition stops the run at the call. -/
meta def noModel : Wire.Procedure :=
  { name := "noModel", inputs := [], outputs := [{ name := "r", ty := .int }], throws := none, entry := false,
    source := at_ 90, body := none,
    requires := [{ cond := .bool false, summary := some "no-model: noModel" }] }

/-- A procedure without a body whose stop comes first among its preconditions. -/
meta def guarded : Wire.Procedure :=
  { name := "guarded", inputs := [{ name := "x", ty := .int }], outputs := [], throws := none, entry := false,
    source := at_ 91, body := none,
    requires := [{ cond := .bool false, summary := some "no-model: guarded" },
                 { cond := .op "Int.Le" [.int 1, .var "x"], summary := some "x is positive" }] }

/-- An entry procedure at `n` whose block jumps to itself, at `jump`: it runs until its fuel runs out. -/
meta def spins (name : String) (n : Nat) (jump : FileRange := at_ n) : Wire.Procedure :=
  { name, inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ n,
    body := some { entry := "b0", handlers := [],
                   blocks := [{ label := "b0", cmds := [], transfer := .goto "b0" jump }] } }

/-- A procedure at `n` that calls itself, at `n + 1`: it nests calls until the call depth runs out. -/
meta def recurses (n : Nat) : Wire.Procedure := proc "r" (at_ n) [.call [] "r" [] (at_ (n + 1))] (entry := false)

meta def program (procedures : List Wire.Procedure) : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := .int }] },
                   { name := "java.lang.Object", extending := [], fields := [] }], constrained := [],
    procedures, preludes := ["java"] }

meta def describe : RunOutcome → String
  | .passed => "passes"
  | .failed => "fails"
  | .stopped => "stops"
  | .error => "errs"

meta def run (label : String) (procedures : List Wire.Procedure) (fuel : Nat := 1000)
    (globals : List Wire.Global := []) : IO Unit :=
  match Cortex.interpretWire { program procedures with globals } fuel with
  | .error e => IO.println s!"{label}: error: {e}"
  | .ok o =>
    IO.println s!"{label}: {describe o.outcome}, exit {Cortex.Cli.runExitCode o}: \
      {o.diagnostics.toList.map fun m => s!"{m.fileRange.range.start.byteIdx}: {m.message}"}\
      {if o.errors.isEmpty then "" else s!", errors {o.errors.toList}"}"

/--
info: passes: passes, exit 0: []
stops: stops, exit 4: [3: the run stops here: no-model: a call the frontend has no model of]
stops at a call: stops, exit 4: [11: the run stops here: no-model: noModel]
stops at a call after its other preconditions: fails, exit 2: [27: x is positive does not hold, 27: the run stops here: no-model: guarded]
fails, then stops: fails, exit 2: [4: assertion does not hold, 5: the run stops here: no-model: a call the frontend has no model of]
dangles: stops, exit 4: [40: the run stops here: dangling-reference: a reference to no object]
fails, then dangles: fails, exit 2: [41: assertion does not hold, 42: the run stops here: dangling-reference: a reference to no object]
dangles at an index that does not evaluate: stops, exit 4: [45: the run stops here: dangling-reference: a reference to no object]
reads outside an array: stops, exit 4: [46: the run stops here: index-out-of-range: index 5 is out of range for an array of length 1]
fails in one entry, errs in another: errs, exit 3: [13: assertion does not hold, 14: the interpreter fails here: the object is not an array], errors [(b, the object is not an array)]
stops in one entry, errs in another: errs, exit 3: [30: the run stops here: no-model: a call the frontend has no model of, 31: the interpreter fails here: the object is not an array], errors [(b, the object is not an array)]
fails a null check, then errs: fails, exit 2: [50: the reference is not null does not hold, 51: the interpreter fails here: an expression did not evaluate]
fails, then errs: errs, exit 3: [54: the interpreter fails here: the object is not an array], errors [(e, the object is not an array)]
fails, fails a null check, then errs: fails, exit 2: [56: assertion does not hold, 57: the reference is not null does not hold, 58: the interpreter fails here: an expression did not evaluate]
fails a null check, then errs nowhere: fails, exit 2: [60: the reference is not null does not hold]
fails a null check nowhere, then errs: fails, exit 2: [62: the reference is not null does not hold, 63: the interpreter fails here: an expression did not evaluate]
stops nowhere: errs, exit 3: [], errors [(e, no-model: nowhere, at a stop with no source location)]
false without a kind: fails, exit 2: [21: assertion does not hold, 22: unreachable does not hold]
out of fuel: stops, exit 4: [15: the run stops here: resource-limit: out of fuel]
out of fuel where nothing has a location: stops, exit 4: [28: the run stops here: resource-limit: out of fuel]
out of fuel in the prologue: stops, exit 4: [25: the run stops here: resource-limit: out of fuel]
out of call depth: stops, exit 4: [33: the run stops here: resource-limit: the call-depth limit was exceeded]
-/
#guard_msgs in
#eval do
  run "passes" [entry "e" 1 [.assert "ok" (.eq (.int 1) (.int 1)) none (at_ 1)]]
  run "stops" [entry "e" 3 [stops 3, fails 3]]
  run "stops at a call" [noModel,
    entry "e" 10 [.init "y" .int none (at_ 11), .call ["y"] "noModel" [] (at_ 11), fails 11]]
  run "stops at a call after its other preconditions" [guarded, entry "e" 26 [.call [] "guarded" [.int 0] (at_ 27)]]
  run "fails, then stops" [entry "e" 4 [fails 4, stops 5]]
  run "dangles" [entry "e" 40 (dangles 40)]
  run "fails, then dangles" [entry "e" 41 (fails 41 :: dangles 42)]
  run "dangles at an index that does not evaluate" [entry "e" 45 (danglesStuck 45)]
  run "reads outside an array" [entry "e" 46 (outOfRange 46)]
  run "fails in one entry, errs in another" [entry "a" 13 [fails 13], entry "b" 14 (errs 14)]
  run "stops in one entry, errs in another" [entry "a" 30 [stops 30], entry "b" 31 (errs 31)]
  run "fails a null check, then errs" [entry "e" 50 (unwrapsNull 50)]
  run "fails, then errs" [entry "e" 53 (fails 53 :: errs 54)]
  run "fails, fails a null check, then errs" [entry "e" 56 (fails 56 :: unwrapsNull 57)]
  run "fails a null check, then errs nowhere" [entry "e" 60 (unwrapsNull 60 noLoc)]
  run "fails a null check nowhere, then errs" [entry "e" 62 (unwrapsNull 62 (check := noLoc))]
  run "stops nowhere" [entry "e" 12 [.assert "s" (.bool false) (some "no-model: nowhere") noLoc]]
  run "false without a kind" [entry "e" 20
    [.assert "p" (.bool false) none (at_ 21), .assert "u" (.bool false) (some "unreachable") (at_ 22)]]
  run "out of fuel" [spins "e" 15]
  run "out of fuel where nothing has a location" [spins "e" 28 (jump := noLoc)]
  -- A global's initializer, which has no location, runs in a prologue before the entry's first command.
  run "out of fuel in the prologue" [entry "e" 24 [fails 25]] (fuel := 1)
    (globals := [{ name := "g", ty := .int, init := some (.int 0), source := noLoc }])
  run "out of call depth" [recurses 32, entry "e" 34 [.call [] "r" [] (at_ 35)]] (fuel := 2000)

-- A frontend's `assert false` whose summary starts with the kind of a heap stop is a stop, as
-- one with another kind of stop is.
/--
info: index-out-of-range: stops, exit 4: [71: the run stops here: index-out-of-range: x]
negative-array-length: stops, exit 4: [74: the run stops here: negative-array-length: x]
array-type-mismatch: stops, exit 4: [77: the run stops here: array-type-mismatch: x]
-/
#guard_msgs in
#eval do
  run "index-out-of-range" [entry "e" 70
    [.assert "s" (.bool false) (some "index-out-of-range: x") (at_ 71), fails 72]]
  run "negative-array-length" [entry "e" 73
    [.assert "s" (.bool false) (some "negative-array-length: x") (at_ 74), fails 75]]
  run "array-type-mismatch" [entry "e" 76
    [.assert "s" (.bool false) (some "array-type-mismatch: x") (at_ 77), fails 78]]

-- A failed null check with no source location still makes the entry a failed one.
/-- info: ["e"] -/
#guard_msgs in
#eval match Cortex.interpretWire (program [entry "e" 62 (unwrapsNull 62 (check := noLoc))]) 1000 with
  | .ok o => o.failed.toList
  | .error _ => []

/-- An entry that counts `x` up from 1 while `x < 1000000`, longer than the runs' fuel lasts. -/
meta def counts : Wire.Procedure :=
  { name := "e", inputs := [], outputs := [], throws := none, requires := [], entry := true,
    source := at_ 40, body := some { entry := "b0", handlers := [], blocks := [
      blk "b0" [.init "x" .int (some (.int 1)) (at_ 41)] (.goto "b1" (at_ 41)),
      blk "b1" [] (.condGoto (.op "Int.Lt" [.var "x", .int 1000000]) "b2" "b3" (at_ 42)),
      blk "b2" [.set "x" (some (.op "Int.Add" [.var "x", .int 1])) (at_ 43)] (.goto "b1" (at_ 43)),
      blk "b3" [] (.finish (at_ 44))] } }

-- The fuels from 1 to 60 at which the run of `counts` does not stop out of fuel.
/-- info: [] -/
#guard_msgs in
#eval (List.range' 1 60).filter fun fuel =>
  match Cortex.interpretWire (program [counts]) fuel with
  | .ok o =>
    o.diagnostics.toList.map (·.message) != ["the run stops here: resource-limit: out of fuel"]
  | .error _ => true

end Cortex.RunOutcomeTest
