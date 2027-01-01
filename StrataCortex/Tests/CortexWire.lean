/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Pipeline
meta import StrataCortex.Implementation.Cli
meta import StrataCortex.Tests.Util.TestCortex
meta import Strata.Languages.Cortex.CopyAssignedInputsCorrect
meta import StrataDDM.Util.Ion

open Strata Cortex.Wire
open Cortex.TestCortex (at_ blk interpret noLoc proc)

namespace Cortex.WireTest

meta def int32 : Constrained :=
  { name := "int32", base := .int, binder := "$v",
    constraint := .op "Bool.And" [.op "Int.Le" [.int (-2147483648), .var "$v"], .op "Int.Le" [.var "$v", .int 2147483647]],
    witness := some (.int 0) }

meta def i32 : Ty := .named "int32"

meta def program : Wire.Program :=
  { composites := [
      { name := "Throwable", extending := [], fields := [] },
      { name := "Exn", extending := ["Throwable"], fields := [] },
      { name := "Box", extending := [], fields := [{ name := "v", ty := i32 }] }],
    constrained := [int32],
    procedures := [
      { name := "add", inputs := [{ name := "a", ty := i32 }, { name := "b", ty := i32 }],
        outputs := [{ name := "r", ty := i32 }], throws := none, requires := [], entry := false, source := at_ 1,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (.op "Int.Add" [.var "a", .var "b"])) (at_ 2)] (.finish (at_ 3))] } },
      { name := "loop", inputs := [], outputs := [], throws := none, requires := [], entry := false, source := at_ 10,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "i" i32 (some (.int 0)) (at_ 11)] (.goto "head" (at_ 11)),
          blk "head" [] (.condGoto (.op "Int.Lt" [.var "i", .int 10]) "body" "exit" (at_ 12)),
          blk "body" [.set "i" (some (.op "Int.Add" [.var "i", .int 1])) (at_ 13)] (.goto "head" (at_ 13)),
          blk "exit" [.assert "a1" (.op "Int.Ge" [.var "i", .int 0]) none (at_ 14),
                      .assert "a2" (.eq (.var "i") (.int 3)) none (at_ 15)] (.finish (at_ 16))] } },
      { name := "heap", inputs := [], outputs := [], throws := none, requires := [], entry := false, source := at_ 20,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" (.named "Box") none (at_ 21), .new "x" "Box" (at_ 21),
                    .writeField (.var "x") "Box" "v" (.int 7) (at_ 22),
                    .init "t" i32 none (at_ 23),
                    .readField "t" (.var "x") "Box" "v" (at_ 23),
                    .assert "a3" (.eq (.var "t") (.int 7)) none (at_ 24)] (.finish (at_ 25))] } },
      { name := "exc", inputs := [], outputs := [], throws := none, requires := [], entry := false, source := at_ 30,
        body := some { entry := "b0", handlers := [{ covered := ["b0"], catchType := some "Exn", binder := "e", target := "h", source := at_ 31 }], blocks := [
            blk "b0" [.init "e" (.named "Exn") none (at_ 32), .init "x" (.named "Exn") none (at_ 32), .new "x" "Exn" (at_ 32), .throw (.var "x") none (at_ 33)] (.finish (at_ 34)),
            blk "h" [.assert "a4" (.bool true) (some "handler reached") (at_ 35)] (.finish (at_ 36))] } }] }

/-- Translate `p` to Core, whose procedure bodies are CFGs, and type-check the
Core program. Print which step rejected `p`, or that the type check passed. -/
meta def typeCheck (p : Wire.Program) : IO Unit :=
  match Cortex.checkWire p with
  | .error e => IO.println e
  | .ok () => IO.println "Core type checking succeeded."

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck program

meta def entryProgram : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := i32 }] }],
    constrained := [int32],
    procedures := [
      { name := "lib", inputs := [], outputs := [{ name := "r", ty := i32 }], throws := none, requires := [], body := none,
        entry := false, source := at_ 40 },
      { name := "libBox", inputs := [], outputs := [{ name := "b", ty := .named "Box" }], throws := none, requires := [],
        body := none, entry := false, source := at_ 40 },
      { name := "run", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 41,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" i32 (some (.int 2)) (at_ 42),
                    .set "x" (some (.op "Int.Add" [.var "x", .int 1])) (at_ 43),
                    .assert "ok" (.eq (.var "x") (.int 3)) none (at_ 44),
                    .assert "bad" (.eq (.var "x") (.int 4)) none (at_ 45)] (.finish (at_ 46))] } },
      { name := "callsLib", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 50,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" i32 none (at_ 51), .call ["y"] "lib" [] (at_ 52),
                    .assert "libResult" (.eq (.var "y") (.int 0)) none (at_ 53),
                    .init "b" (.named "Box") none (at_ 54), .call ["b"] "libBox" [] (at_ 55),
                    .writeField (.var "b") "Box" "v" (.int 7) (at_ 56),
                    .init "t" i32 none (at_ 57),
                    .readField "t" (.var "b") "Box" "v" (at_ 57),
                    .assert "written" (.eq (.var "t") (.int 7)) none (at_ 58),
                    .assert "afterCalls" (.eq (.var "t") (.int 8)) none (at_ 59)] (.finish (at_ 60))] } }] }

/--
info: 45: assertion does not hold
52: the interpreter fails here: a call to 'lib', which has no body to run
error: 'callsLib': a call to 'lib', which has no body to run
-/
#guard_msgs in
#eval interpret entryProgram

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck entryProgram

/-- `p` with every procedure that takes no input marked as an entry. -/
meta def runParameterless (p : Wire.Program) : Wire.Program :=
  { p with procedures := p.procedures.map fun q => { q with entry := q.inputs.isEmpty } }

/-- `p` with exactly the procedures in `names` marked as entries. -/
meta def runOnly (names : List String) (p : Wire.Program) : Wire.Program :=
  { p with procedures := p.procedures.map fun q => { q with entry := names.contains q.name } }

/--
info: 15: assertion does not hold
-/
#guard_msgs in
#eval interpret (runParameterless program)

meta def inInt32 (e : Wire.Expr) : Wire.Expr :=
  .op "Bool.And" [.op "Int.Le" [.int (-2147483648), e], .op "Int.Le" [e, .int 2147483647]]

meta def helperProgram : Wire.Program :=
  { composites := [{ name := "Throwable", extending := [], fields := [] },
                   { name := "Arith", extending := ["Throwable"], fields := [] }],
    constrained := [int32],
    procedures := [
      { name := "add", inputs := [{ name := "x", ty := i32 }, { name := "y", ty := i32 }],
        outputs := [{ name := "r", ty := i32 }], throws := none, entry := false, source := noLoc,
        requires := [{ cond := inInt32 (.op "Int.Add" [.var "x", .var "y"]), summary := some "no int overflow on '+'" }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (.op "Int.Add" [.var "x", .var "y"])) noLoc] (.finish noLoc)] } },
      { name := "div", inputs := [{ name := "x", ty := i32 }, { name := "y", ty := i32 }],
        outputs := [{ name := "r", ty := i32 }], throws := some "Arith", requires := [], entry := false, source := noLoc,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "e" (.named "Arith") none noLoc] (.condGoto (.eq (.var "y") (.int 0)) "thr" "ok" noLoc),
          blk "thr" [.new "e" "Arith" noLoc, .throw (.var "e") none noLoc] (.finish noLoc),
          blk "ok" [.set "r" (some (.op "Int.DivT" [.var "x", .var "y"])) noLoc] (.finish noLoc)] } },
      { name := "overflows", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 60,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "z" i32 (some (.int 0)) (at_ 61),
                    .call ["z"] "add" [.int 2147483647, .int 1] (at_ 62)] (.finish (at_ 63))] } },
      { name := "fine", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 64,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "z" i32 (some (.int 0)) (at_ 65),
                    .call ["z"] "add" [.int 2, .int 1] (at_ 66),
                    .assert "three" (.eq (.var "z") (.int 3)) none (at_ 67)] (.finish (at_ 68))] } },
      { name := "divByZero", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 70,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "z" i32 (some (.int 0)) (at_ 71),
                    .call ["z"] "div" [.int 1, .int 0] (at_ 72)] (.finish (at_ 73))] } }] }

/--
info: 62: no int overflow on '+' does not hold
72: call does not throw an uncaught 'Arith' does not hold
error: 'overflows': assertion does not hold, at a check with no source location
-/
#guard_msgs in
#eval interpret helperProgram

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck helperProgram

/-- Reads the length of an object that is not an array, at `r`. -/
meta def readsLengthOfObject (r : FileRange) : List Cmd :=
  [.init "o" (.named "Exn") none r, .new "o" "Exn" r,
   .init "t" .int none r, .arrayLength "t" (.var "o") r]

/-- An interpreter error is also reported where it happened: at the command or transfer that raised it (`notArray`),
in a callee too (`viaCallee`), or, when that command has no source location, at the first located call
on the way out (`viaForwarder`). A failed check (`unlocated`) or an uncaught exception (`throwsNowhere`) without a
source location is never dropped, which would end the run with no diagnostic, as a pass: it ends the entry as an
error, once however often it fails. -/
meta def errorsProgram : Wire.Program :=
  { composites := [{ name := "Exn", extending := [], fields := [] }],
    constrained := [],
    procedures := [
      proc "notArray" (at_ 70) (readsLengthOfObject (at_ 73)),
      proc "notArrayAt" (at_ 76) (entry := false) (readsLengthOfObject (at_ 77)),
      proc "viaCallee" (at_ 78) [.call [] "notArrayAt" [] (at_ 79)],
      proc "unlocated" (at_ 75)
        [.assert "u1" (.eq (.int 1) (.int 2)) none noLoc, .assert "u2" (.eq (.int 1) (.int 2)) none noLoc],
      proc "throwsNowhere" (at_ 88)
        [.init "e" (.named "Exn") none (at_ 89), .new "e" "Exn" (at_ 89), .throw (.var "e") none noLoc],
      proc "fwd" noLoc (entry := false) (readsLengthOfObject noLoc),
      proc "viaForwarder" (at_ 91) [.call [] "fwd" [] (at_ 92)]] }

/--
info: 73: the interpreter fails here: the object is not an array
77: the interpreter fails here: the object is not an array
92: the interpreter fails here: the object is not an array
error: 'notArray': the object is not an array
error: 'viaCallee': the object is not an array
error: 'unlocated': assertion does not hold, at a check with no source location
error: 'throwsNowhere': uncaught exception is not thrown does not hold, at a check with no source location
error: 'viaForwarder': the object is not an array
-/
#guard_msgs in
#eval interpret errorsProgram

meta def branchesOnInt : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "branchOnInt", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 86, body := some { entry := "b0", handlers := [],
                                         blocks := [blk "b0" [] (.condGoto (.int 1) "b0" "b0" (at_ 87))] } }] }

/--
info: error: 'branchOnInt': type error: procedure branchOnInt: expression 1 has type int, expected bool: Impossible to unify int with bool.
-/
#guard_msgs in
#eval interpret branchesOnInt

meta def illTypedBeside : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "good", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 90, body := some { entry := "b0", handlers := [],
                                         blocks := [blk "b0" [.assert "a" (.bool false) none (at_ 91)] (.finish (at_ 92))] } },
      { name := "bad", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 93, body := some { entry := "b0", handlers := [],
                                         blocks := [blk "b0" [] (.condGoto (.int 1) "b0" "b0" (at_ 94))] } }] }

/--
info: error: 'good': type error: procedure bad: expression 1 has type int, expected bool: Impossible to unify int with bool.
error: 'bad': type error: procedure bad: expression 1 has type int, expected bool: Impossible to unify int with bool.
exit 3
-/
#guard_msgs in
#eval match Cortex.interpretWire illTypedBeside 1000 with
  | .error e => IO.println s!"error: {e}"
  | .ok o => do
    for (name, reason) in o.errors do
      IO.println s!"error: '{name}': {reason}"
    IO.println s!"exit {Cortex.Cli.runExitCode o}"

/-- A program with a global `g`, a procedure `q` that adds `delta` to `g` and promises `g == old g + 1`,
and `main`, which calls `q`. -/
meta def oldInPostcondition (delta : Int) : Wire.Program :=
  { composites := [], constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 190 }],
    procedures := [
      { name := "q", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 191, modifies := some ["g"],
        ensures := [{ label := "inc", cond := .eq (.var "g") (.op "Int.Add" [.var "old g", .int 1]),
                      summary := none, source := at_ 192 }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "g" (some (.op "Int.Add" [.var "g", .int delta])) (at_ 193)] (.finish (at_ 194))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 195,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.call [] "q" [] (at_ 196)] (.finish (at_ 197))] } }] }

#guard_msgs in
#eval interpret (oldInPostcondition 1)

/-- info: 192: postcondition does not hold -/
#guard_msgs in
#eval interpret (oldInPostcondition 2)

/-- A procedure `inc` with the input `x`, which adds `delta` to it and promises `x == old x + 1`, and `main`,
which calls it on a variable of value 5 and asserts the result. `oldInoutParameter` makes `x` an in-out
parameter, which the wire format, without them, cannot state. -/
meta def oldInoutProgram (delta : Int) : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "inc", inputs := [{ name := "x", ty := .int }], outputs := [],
        throws := none, requires := [], entry := false, source := at_ 200,
        ensures := [{ label := "inc", cond := .eq (.var "x") (.op "Int.Add" [.var "old x", .int 1]),
                      summary := none, source := at_ 201 }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "x" (some (.op "Int.Add" [.var "x", .int delta])) (at_ 202)] (.finish (at_ 203))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 204,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" .int (some (.int 5)) (at_ 205), .call [] "inc" [.var "y"] (at_ 206),
                    .assert "r" (.eq (.var "y") (.int (5 + delta))) none (at_ 207)]
            (.finish (at_ 208))] } }] }

/-- The run of `oldInoutProgram delta` with the input of `inc` also its output, and the call `y := inc(y)`. -/
meta def oldInoutParameter (delta : Int) : IO Unit :=
  match Cortex.wireToCortexForRun (oldInoutProgram delta) with
  | .error e => IO.println s!"invalid: {e}"
  | .ok m =>
    let retarget : Cortex.IRCmd → Cortex.IRCmd
      | .call [] "inc" args md => .call [⟨"y", ()⟩] "inc" args md
      | c => c
    let m := m.mapProcedures fun p =>
      if p.name == "inc" then { p with outputs := p.inputs }
      else { p with body := p.body.map fun b =>
        { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
          (l, { blk with cmds := blk.cmds.map retarget }) } } }
    match Cortex.interpretProgram m 1000 with
    | .error e => IO.println s!"error: {e}"
    | .ok outcome => do
      for d in outcome.diagnostics do
        IO.println s!"{d.fileRange.range.start.byteIdx}: {d.message}"
      for (name, reason) in outcome.errors do
        IO.println s!"error: '{name}': {reason}"

#guard_msgs in
#eval oldInoutParameter 1

/-- info: 201: postcondition does not hold -/
#guard_msgs in
#eval oldInoutParameter 3

/-- A procedure `p` that increments the global `g` twice, with an assert after each that reads `old g`,
which is the value of `g` when `p` started, and `main`, which sets `g` to 10 and calls `p`. -/
meta def oldAfterWrites : Wire.Program :=
  { composites := [], constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 210 }],
    procedures := [
      { name := "p", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 211, modifies := some ["g"],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "g" (some (.op "Int.Add" [.var "g", .int 1])) (at_ 212),
                    .assert "one" (.eq (.var "g") (.op "Int.Add" [.old (.var "g"), .int 1])) none (at_ 213),
                    .set "g" (some (.op "Int.Add" [.var "g", .int 1])) (at_ 214),
                    .assert "two" (.eq (.var "g") (.op "Int.Add" [.old (.var "g"), .int 1])) none (at_ 215)]
            (.finish (at_ 216))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 217,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "g" (some (.int 10)) (at_ 218), .call [] "p" [] (at_ 219)] (.finish (at_ 220))] } }] }

/-- info: 215: assertion does not hold -/
#guard_msgs in
#eval interpret oldAfterWrites

meta def arityCaller (lhs : List String) (args : List Wire.Expr) : Wire.Program :=
  { helperProgram with procedures := helperProgram.procedures.take 1 ++
    [{ name := "caller", inputs := [], outputs := [], throws := none, requires := [], entry := false,
       source := at_ 84,
       body := some { entry := "b0", handlers := [], blocks := [
         blk "b0" [.init "z" i32 (some (.int 0)) (at_ 85), .call lhs "add" args (at_ 86)] (.finish (at_ 87))] } }] }

/--
info: invalid Cortex program: 'caller': call to 'add' passes 1 arguments, but it takes 2
-/
#guard_msgs in
#eval typeCheck (arityCaller ["z"] [.int 1])

/--
info: invalid Cortex program: 'caller': call to 'add' assigns 0 results, but it returns 1
-/
#guard_msgs in
#eval typeCheck (arityCaller [] [.int 1, .int 2])

meta def assignsInput : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "dec", inputs := [{ name := "x", ty := .int }], outputs := [], throws := none, entry := false,
        source := noLoc, requires := [{ cond := .op "Int.Gt" [.var "x", .int 0], summary := some "x is positive" }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "x" (some (.op "Int.Sub" [.var "x", .int 1])) noLoc] (.finish noLoc)] } },
      { name := "caller", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 88,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.call [] "dec" [.int 1] (at_ 89), .call [] "dec" [.int 0] (at_ 90)] (.finish (at_ 91))] } }] }

/--
info: 90: x is positive does not hold
-/
#guard_msgs in
#eval interpret assignsInput

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck assignsInput

/-- A procedure `f(x : int) returns (r : int)` that assigns its input `x` and declares a local
named `$copy$x`, with the prefix that `CopyAssignedInputs` reserves for the local copies of
assigned inputs, and `main`, which calls `f(7)`. -/
meta def reservedCopyName : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "f", inputs := [{ name := "x", ty := .int }], outputs := [{ name := "r", ty := .int }],
        throws := none, requires := [], entry := false, source := at_ 220,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "$copy$x" .int (some (.op "Int.Add" [.var "x", .int 10])) (at_ 221),
                    .set "x" (some (.op "Int.Add" [.var "x", .int 1])) (at_ 222),
                    .set "r" (some (.var "$copy$x")) (at_ 223),
                    .assert "a" (.eq (.var "r") (.op "Int.Add" [.var "x", .int 9])) none (at_ 224)]
            (.finish (at_ 225))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 226,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" .int none (at_ 227), .call ["y"] "f" [.int 7] (at_ 227)]
            (.finish (at_ 228))] } }] }

-- A variable named with the prefix `$copy$` is refused first, by `reservedNamesPass`, before
-- `copyNamesPass`.
/--
info: Cortex lowering failed: ReservedNames: the program names '$copy$x': names starting with '$copy$' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval typeCheck reservedCopyName

/-- A procedure `f(a : int) returns (r : int)` whose body adds a Boolean to an integer, and
`main`, which calls `f(1)`. -/
meta def illTypedAdd : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "f", inputs := [{ name := "a", ty := .int }], outputs := [{ name := "r", ty := .int }],
        throws := none, requires := [], entry := false, source := at_ 230,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (.op "Int.Add" [.bool true, .var "a"])) (at_ 231)]
            (.finish (at_ 232))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 233,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" .int none (at_ 234), .call ["y"] "f" [.int 1] (at_ 234)]
            (.finish (at_ 235))] } }] }

-- The wire reader leaves the operators of an ill-typed program unannotated; the refusal reports
-- the type checker's error, not the missing annotations.
/--
info: Cortex lowering failed: GroundAnnots: the program does not type-check: procedure f: Impossible to unify (arrow int (arrow int int)) with (arrow bool $__ty0).
First mismatch: int with bool.
-/
#guard_msgs in
#eval typeCheck illTypedAdd

/-- A composite named `$Box`, the type to which `LowerDynamic` lowers dynamic values, and `main`,
which declares a local of that type. -/
meta def reservedBoxType : Wire.Program :=
  { composites := [{ name := "$Box", extending := [], fields := [] }], constrained := [],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 230,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "b" (.named "$Box") none (at_ 231)] (.finish (at_ 232))] } }] }

-- A program that names the type `$Box` is refused first, by `reservedNamesPass`, before
-- `boxNamesPass`.
/--
info: Cortex lowering failed: ReservedNames: the program names '$Box': names starting with '$Box' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval typeCheck reservedBoxType

/-- `main` applies an operator named `$Box$int`, with the prefix of the box constructors that
`LowerDynamic` builds. -/
meta def reservedBoxOp : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 233,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.assert "a" (.op "$Box$int" [.int 1]) none (at_ 234)] (.finish (at_ 235))] } }] }

-- A program that names an operator with the prefix `$Box$` is refused first, by
-- `reservedNamesPass`, before `boxNamesPass`.
/--
info: Cortex lowering failed: ReservedNames: the program names '$Box$int': names starting with '$Box' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval typeCheck reservedBoxOp

meta def ae : String := "java.lang.ArithmeticException"

meta def preludeProgram : Wire.Program :=
  { composites := [{ name := ae, extending := [], fields := [] }], constrained := [], preludes := ["java"],
    procedures := [
      { name := "overflow", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 90,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "z" (.bv 32) none (at_ 91),
                    .call ["z"] "java$iadd" [.bv 32 2147483647, .bv 32 1] (at_ 92)] (.finish (at_ 93))] } },
      { name := "divide", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 94,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "z" (.bv 32) none (at_ 95),
                    .call ["z"] "java$idiv" [.bv 32 (-2147483648), .bv 32 (-1)] (at_ 96),
                    .assert "wraps" (.eq (.var "z") (.bv 32 (-2147483648))) none (at_ 97),
                    .call ["z"] "java$i2b" [.bv 32 200] (at_ 98),
                    .call ["z"] "java$idiv" [.bv 32 1, .bv 32 0] (at_ 99)] (.finish (at_ 100))] } }] }

/--
info: 92: no int overflow on '+' does not hold
98: cast from int32 to int8 does not hold
99: call does not throw an uncaught 'java.lang.ArithmeticException' does not hold
-/
#guard_msgs in
#eval interpret preludeProgram

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck preludeProgram

/-! Globals: an entry procedure starts from the initializers, and sees what the procedures it
calls write. -/

meta def i32v (n : Int) : Wire.Expr := .int n

meta def globalsProgram : Wire.Program :=
  { composites := [], constrained := [int32],
    globals := [{ name := "C:x", ty := i32, init := some (i32v 0), source := at_ 60 },
                { name := "C:ready", ty := .bool, init := some (.bool false), source := at_ 61 }],
    procedures := [
      { name := "C:<clinit>", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 62,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "C:x" (some (i32v 5)) (at_ 63)] (.finish (at_ 63))] } },
      { name := "reader", inputs := [], outputs := [{ name := "r", ty := i32 }], throws := none, requires := [],
        entry := false, source := at_ 70,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [] (.condGoto (.var "C:ready") "use" "init" (at_ 71)),
          blk "init" [.set "C:ready" (some (.bool true)) (at_ 72), .call [] "C:<clinit>" [] (at_ 72),
                      .set "C:ready" (some (.bool true)) (at_ 72)] (.goto "use" (at_ 72)),
          blk "use" [.set "r" (some (.var "C:x")) (at_ 73),
                     .assert "arbitrary" (.eq (.var "C:x") (i32v 5)) none (at_ 74)] (.finish (at_ 75))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 80,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.assert "fromInit" (.eq (.var "C:x") (i32v 0)) none (at_ 81)]
            (.condGoto (.var "C:ready") "use" "init" (at_ 82)),
          blk "init" [.set "C:ready" (some (.bool true)) (at_ 83), .call [] "C:<clinit>" [] (at_ 83),
                      .set "C:ready" (some (.bool true)) (at_ 83)] (.goto "use" (at_ 83)),
          blk "use" [.assert "initialized" (.eq (.var "C:x") (i32v 5)) none (at_ 84)] (.finish (at_ 85))] } }] }

-- `main` and `reader` each start from the initializers and run the flag-guarded initializer.
#guard_msgs in
#eval interpret (runOnly ["main", "reader"] globalsProgram)

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck globalsProgram

-- The interpreter starts the entry procedure from the initializers.
/--
info: 84: assertion does not hold
-/
#guard_msgs in
#eval interpret { globalsProgram with
  procedures := globalsProgram.procedures.filter (·.name != "reader") |>.map fun q =>
    if q.name != "main" then q else
    { q with body := q.body.map fun b => { b with blocks := b.blocks.map fun blk =>
        if blk.label != "use" then blk else
        { blk with cmds := [.assert "initialized" (.eq (.var "C:x") (i32v 6)) none (at_ 84)] } } } }

meta def entryLabelledGlobalsEntry : Wire.Program :=
  { globalsProgram with procedures := globalsProgram.procedures.map fun q =>
      if q.name != "main" then q else
      { q with body := q.body.map fun b => { b with entry := "$globalsEntry", blocks := b.blocks.map fun blk =>
          if blk.label == "b0" then { blk with label := "$globalsEntry" } else blk } } }

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck entryLabelledGlobalsEntry

#guard_msgs in
#eval interpret entryLabelledGlobalsEntry

meta def callResultClash : Wire.Program :=
  { composites := [], constrained := [int32],
    globals := [{ name := "g", ty := i32, init := some (i32v 0), source := at_ 90 }],
    procedures := [
      { name := "f", inputs := [], outputs := [{ name := "r", ty := i32 }], throws := none, requires := [], entry := false,
        source := at_ 91,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "g" (some (i32v 5)) (at_ 92), .set "r" (some (i32v 8)) (at_ 92)] (.finish (at_ 92))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 93,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "$callResult" i32 (some (i32v 1)) (at_ 94), .init "$callResult0" i32 (some (i32v 1)) (at_ 94),
                    .call ["g"] "f" [] (at_ 95),
                    .assert "kept" (.eq (.var "$callResult") (i32v 1)) none (at_ 96),
                    .assert "result" (.eq (.var "g") (i32v 8)) none (at_ 97)] (.finish (at_ 98))] } }] }

-- `$callResult`, the prefix of the temporaries of `LowerExceptions` and `LowerGlobals`, is
-- reserved.
/--
info: Cortex lowering failed: ReservedNames: the program names '$callResult': names starting with '$callResult' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval typeCheck callResultClash

#guard_msgs in
#eval interpret callResultClash

-- `dec` has a precondition, which is checked at each call.
meta def requiresProgram : Wire.Program :=
  { composites := [], constrained := [int32],
    procedures := [
      { name := "dec", inputs := [{ name := "x", ty := i32 }], outputs := [{ name := "r", ty := i32 }], throws := none,
        requires := [{ cond := .op "Int.Lt" [i32v 0, .var "x"], summary := some "x is positive" }], entry := false,
        source := at_ 100,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (.op "Int.Add" [.var "x", i32v (-1)])) (at_ 101)] (.finish (at_ 101))] } },
      { name := "good", inputs := [], outputs := [], throws := none, requires := [], entry := false, source := at_ 102,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" i32 none (at_ 103), .call ["y"] "dec" [i32v 3] (at_ 103),
                    .assert "dec3" (.eq (.var "y") (i32v 2)) none (at_ 104)] (.finish (at_ 105))] } },
      { name := "bad", inputs := [], outputs := [], throws := none, requires := [], entry := false, source := at_ 106,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" i32 none (at_ 107), .call ["y"] "dec" [i32v 0] (at_ 107)] (.finish (at_ 108))] } }] }

/--
info: 107: x is positive does not hold
-/
#guard_msgs in
#eval interpret (runParameterless requiresProgram)

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck requiresProgram

-- A precondition may mention a global the body does not use.
meta def requiresGlobal : Wire.Program :=
  { composites := [], constrained := [int32],
    globals := [{ name := "g", ty := i32, init := some (i32v 0), source := at_ 120 }],
    procedures := [
      { name := "f", inputs := [], outputs := [{ name := "r", ty := i32 }], throws := none,
        requires := [{ cond := .op "Int.Lt" [i32v 0, .var "g"], summary := some "g is positive" }], entry := false,
        source := at_ 121,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (i32v 1)) (at_ 122)] (.finish (at_ 122))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 123,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" i32 none (at_ 124), .call ["y"] "f" [] (at_ 124),
                    .set "g" (some (i32v 1)) (at_ 125), .call ["y"] "f" [] (at_ 126)] (.finish (at_ 127))] } }] }

/--
info: 124: g is positive does not hold
-/
#guard_msgs in
#eval interpret requiresGlobal

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck requiresGlobal

-- Lowering matches variables to globals by name, so a parameter or local may not have a global's name.
meta def paramClash : Wire.Program :=
  { composites := [], constrained := [int32],
    globals := [{ name := "g", ty := i32, init := some (i32v 0), source := at_ 110 }],
    procedures := [
      { name := "f", inputs := [{ name := "g", ty := i32 }], outputs := [{ name := "r", ty := i32 }], throws := none,
        requires := [], entry := false, source := at_ 111,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (.var "g")) (at_ 112)] (.finish (at_ 112))] } }] }

/--
info: invalid Cortex program: 'f': parameter 'g' has the name of a global
-/
#guard_msgs in
#eval typeCheck paramClash

/--
info: invalid Cortex program: 'f': local 'g' has the name of a global
-/
#guard_msgs in
#eval typeCheck { paramClash with procedures := paramClash.procedures.map fun q =>
  { q with inputs := [], body := q.body.map fun b => { b with blocks := b.blocks.map fun blk =>
      { blk with cmds := .init "g" i32 (some (i32v 1)) (at_ 112) :: blk.cmds } } } }

-- An initializer may read only the globals declared before it.
meta def orderedInit : Wire.Program :=
  { composites := [], constrained := [int32],
    globals := [{ name := "b", ty := i32, init := some (i32v 2), source := at_ 130 },
                { name := "a", ty := i32, init := some (.op "Int.Add" [.var "b", i32v 1]), source := at_ 131 }],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 132,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.assert "a3" (.eq (.var "a") (i32v 3)) none (at_ 133)] (.finish (at_ 134))] } }] }

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck orderedInit

#guard_msgs in
#eval interpret orderedInit

/--
info: invalid Cortex program: global 'a': initializer refers to 'b', which is not a global declared before it
-/
#guard_msgs in
#eval typeCheck { orderedInit with globals := orderedInit.globals.reverse }

-- A call that throws assigns none of its results.
meta def throwingResult (expected : Int) : Wire.Program :=
  { composites := [{ name := "Throwable", extending := [], fields := [] },
                   { name := "Exn", extending := ["Throwable"], fields := [] }],
    constrained := [int32],
    procedures := [
      { name := "f", inputs := [], outputs := [{ name := "r", ty := i32 }], throws := some "Exn", requires := [],
        entry := false, source := at_ 140,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (i32v 8)) (at_ 141), .init "x" (.named "Exn") none (at_ 142), .new "x" "Exn" (at_ 142),
                    .throw (.var "x") none (at_ 143)] (.finish (at_ 144))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 145,
        body := some { entry := "b0", handlers := [{ covered := ["b0"], catchType := some "Exn", binder := "e", target := "h", source := at_ 146 }], blocks := [
            blk "b0" [.init "e" (.named "Exn") none (at_ 147), .init "y" i32 (some (i32v 1)) (at_ 147),
                      .call ["y"] "f" [] (at_ 148)] (.finish (at_ 149)),
            blk "h" [.assert "kept" (.eq (.var "y") (i32v expected)) none (at_ 150)] (.finish (at_ 151))] } }] }

#guard_msgs in
#eval interpret (throwingResult 1)

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (throwingResult 1)

/--
info: 150: assertion does not hold
-/
#guard_msgs in
#eval interpret (throwingResult 8)

-- An entry procedure's precondition over a global is refused.
/--
info: invalid Cortex program: 'main': the precondition of an entry procedure reads global 'g', which starts at its initializer there
-/
#guard_msgs in
#eval typeCheck { requiresGlobal with procedures := requiresGlobal.procedures.map fun q =>
  if q.name != "main" then q else
  { q with requires := [{ cond := .op "Int.Le" [i32v 0, .var "g"], summary := none }] } }

meta def entryInputPrecondition : Wire.Program :=
  { composites := [], constrained := [int32],
    procedures := [
      { name := "main", inputs := [{ name := "a", ty := i32 }], outputs := [], throws := none,
        requires := [{ cond := .op "Int.Le" [i32v 0, .var "a"], summary := none }], entry := true, source := at_ 190,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.assert "nonneg" (.op "Int.Le" [i32v 0, .var "a"]) none (at_ 191)] (.finish (at_ 192))] } }] }

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck entryInputPrecondition

-- The interpreter has no value for the input of an entry procedure, so it fails there.
/--
info: error: 'main': an assertion could not be evaluated
-/
#guard_msgs in
#eval interpret entryInputPrecondition

-- A value of a constrained type over a composite is a reference: a fresh allocation is not it.
meta def constrainedComposite : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := i32 }] },
                   { name := "Holder", extending := [], fields := [{ name := "b", ty := .named "NB" }] }],
    constrained := [int32, { name := "NB", base := .named "Box", binder := "$v", constraint := .bool true, witness := none }],
    procedures := [
      { name := "mk", inputs := [], outputs := [{ name := "r", ty := .named "NB" }], throws := none, requires := [],
        entry := false, source := at_ 170,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.new "r" "Box" (at_ 170)] (.finish (at_ 170))] } },
      { name := "input", inputs := [{ name := "x", ty := .named "NB" }], outputs := [], throws := none, requires := [],
        entry := false, source := at_ 171,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" (.named "Box") none (at_ 172), .new "y" "Box" (at_ 172),
                    .assert "fresh" (.op "Bool.Not" [.eq (.var "x") (.var "y")]) none (at_ 173)] (.finish (at_ 174))] } },
      { name := "fieldRead", inputs := [], outputs := [], throws := none, requires := [],
        entry := false, source := at_ 175,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "h" (.named "Holder") none (at_ 175), .new "h" "Holder" (at_ 175),
                    .init "t" (.named "NB") none (at_ 176), .readField "t" (.var "h") "Holder" "b" (at_ 176),
                    .init "y" (.named "Box") none (at_ 177), .new "y" "Box" (at_ 177),
                    .assert "fresh" (.op "Bool.Not" [.eq (.var "t") (.var "y")]) none (at_ 178)] (.finish (at_ 179))] } },
      { name := "callOut", inputs := [], outputs := [], throws := none, requires := [],
        entry := false, source := at_ 180,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "t" (.named "NB") none (at_ 181), .call ["t"] "mk" [] (at_ 181),
                    .init "y" (.named "Box") none (at_ 182), .new "y" "Box" (at_ 182),
                    .assert "fresh" (.op "Bool.Not" [.eq (.var "t") (.var "y")]) none (at_ 183)] (.finish (at_ 184))] } }] }

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck constrainedComposite

#guard_msgs in
#eval interpret (runOnly ["fieldRead", "callOut"] constrainedComposite)

-- An entry procedure cannot be called, also one that uses only the heap.
meta def callsEntry : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := i32 }] }],
    constrained := [int32],
    procedures := [
      { name := "a", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 220,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "b" (.named "Box") none (at_ 221), .new "b" "Box" (at_ 221),
                    .writeField (.var "b") "Box" "v" (i32v 1) (at_ 222)] (.finish (at_ 223))] } },
      { name := "b", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 224,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.call [] "a" [] (at_ 225),
                    .assert "unreached" (.bool false) none (at_ 226)] (.finish (at_ 227))] } }] }

/--
info: error: 'a': type error: call of 'a': entry procedures cannot be called
error: 'b': type error: call of 'a': entry procedures cannot be called
-/
#guard_msgs in
#eval interpret callsEntry

/--
info: Cortex lowering failed: EntriesNotCalled: call of 'a': entry procedures cannot be called
-/
#guard_msgs in
#eval typeCheck callsEntry

meta def callsSelected : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "helper", inputs := [], outputs := [], throws := none, requires := [], entry := false, source := at_ 9,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.assert "fails" (.bool false) none (at_ 10)] (.finish (at_ 11))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 12,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.call [] "helper" [] (at_ 13)] (.finish (at_ 14))] } }] }

/--
info: 10: assertion does not hold
-/
#guard_msgs in
#eval match Cortex.Cli.selectWireEntry callsSelected "helper" with
  | .ok p => interpret p
  | .error e => IO.println s!"selectWireEntry: {e}"

meta def selectedRequires (isEntry : Bool) : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "run", inputs := [], outputs := [], throws := none,
        requires := [{ cond := .bool false, summary := none }], entry := isEntry, source := at_ 59,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.assert "fails" (.bool false) none (at_ 60)] (.finish (at_ 61))] } }] }

/--
info: 60: assertion does not hold
-/
#guard_msgs in
#eval interpret (selectedRequires true)

/--
info: 60: assertion does not hold
-/
#guard_msgs in
#eval match Cortex.Cli.selectWireEntry (selectedRequires false) "run" with
  | .ok p => interpret p
  | .error e => IO.println s!"selectWireEntry: {e}"

meta def virtualCallsEntry : Wire.Program :=
  { composites := [{ name := "Base", extending := [], fields := [] },
                   { name := "Box", extending := [], fields := [{ name := "v", ty := i32 }] }],
    constrained := [int32],
    procedures := [
      { name := "Base$get", inputs := [{ name := "this", ty := .named "Base" }], outputs := [{ name := "r", ty := i32 }],
        throws := none, requires := [], entry := true, source := at_ 230,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "b" (.named "Box") none (at_ 231), .new "b" "Box" (at_ 231),
                    .set "r" (some (i32v 1)) (at_ 232)] (.finish (at_ 233))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 234,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "o" (.named "Base") none (at_ 235), .new "o" "Base" (at_ 235),
                    .init "r" i32 none (at_ 236), .virtualCall ["r"] "Base" "get" [.var "o"] (at_ 236),
                    .assert "unreached" (.bool false) none (at_ 237)] (.finish (at_ 238))] } }] }

/--
info: error: 'Base$get': type error: call of 'Base$get': entry procedures cannot be called
error: 'main': type error: call of 'Base$get': entry procedures cannot be called
-/
#guard_msgs in
#eval interpret virtualCallsEntry

/--
info: Cortex lowering failed: EntriesNotCalled: call of 'Base$get': entry procedures cannot be called
-/
#guard_msgs in
#eval typeCheck virtualCallsEntry

/-- A program whose `main` allocates an `A` and calls its method `m`, which has no body, statically or virtually. -/
meta def bodilessCall (virtual : Bool) : Wire.Program :=
  { composites := [{ name := "A", extending := [], fields := [] }],
    constrained := [],
    procedures := [
      { name := "A$m", inputs := [{ name := "this", ty := .named "A" }], outputs := [], throws := none, requires := [],
        entry := false, source := at_ 1000, body := none },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 1001,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "a" (.named "A") none (at_ 1002), .new "a" "A" (at_ 1002),
                    if virtual then .virtualCall [] "A" "m" [.var "a"] (at_ 1003)
                    else .call [] "A$m" [.var "a"] (at_ 1003),
                    .assert "unreached" (.bool false) none (at_ 1004)] (.finish (at_ 1005))] } }] }

/--
info: 1003: the interpreter fails here: a call to 'A$m', which has no body to run
error: 'main': a call to 'A$m', which has no body to run
-/
#guard_msgs in
#eval interpret (bodilessCall false)

/--
info: 1003: the interpreter fails here: a call to 'A$m', which has no body to run
error: 'main': a call to 'A$m', which has no body to run
-/
#guard_msgs in
#eval interpret (bodilessCall true)

/-- A program whose `main` allocates a `B`, a subclass of `A`, into a variable of type `A` and calls `m` virtually: `A$m`
has a body, the override `B$m` has none. -/
meta def bodilessOverride : Wire.Program :=
  { composites := [{ name := "A", extending := [], fields := [] },
                   { name := "B", extending := ["A"], fields := [] }],
    constrained := [],
    procedures := [
      { name := "A$m", inputs := [{ name := "this", ty := .named "A" }], outputs := [], throws := none, requires := [],
        entry := false, source := at_ 1010,
        body := some { entry := "b0", handlers := [], blocks := [blk "b0" [] (.finish (at_ 1011))] } },
      { name := "B$m", inputs := [{ name := "this", ty := .named "B" }], outputs := [], throws := none, requires := [],
        entry := false, source := at_ 1012, body := none },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 1013,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "a" (.named "A") none (at_ 1014), .new "a" "B" (at_ 1014),
                    .virtualCall [] "A" "m" [.var "a"] (at_ 1015),
                    .assert "unreached" (.bool false) none (at_ 1016)] (.finish (at_ 1017))] } }] }

/--
info: 1015: the interpreter fails here: a call to 'B$m', which has no body to run
error: 'main': a call to 'B$m', which has no body to run
-/
#guard_msgs in
#eval interpret bodilessOverride

/-! ## Inferred `throws` clauses

A procedure without `throwsInferred` means exactly its `throws`: `mid` declares none, so the exception of `boom`
that it lets escape is not thrown by `mid`, and the handler of `main` is not reached. -/

meta def unmarkedThrows : Wire.Program :=
  { composites := [{ name := "Exn", extending := [], fields := [] }],
    constrained := [],
    procedures := [
      { name := "boom", inputs := [], outputs := [], throws := some "Exn", requires := [], entry := false,
        source := at_ 900,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" (.named "Exn") none (at_ 901), .new "x" "Exn" (at_ 901),
                    .throw (.var "x") none (at_ 902)] (.finish (at_ 903))] } },
      { name := "mid", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 904,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.call [] "boom" [] (at_ 906)] (.finish (at_ 907))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 908,
        body := some { entry := "b0", handlers := [{ covered := ["b0"], catchType := some "Exn", binder := "e", target := "h", source := at_ 909 }], blocks := [
            blk "b0" [.init "e" (.named "Exn") none (at_ 910), .call [] "mid" [] (at_ 911),
                      .assert "after" (.bool false) none (at_ 912)] (.finish (at_ 913)),
            blk "h" [.assert "inHandler" (.bool false) none (at_ 914)] (.finish (at_ 915))] } }] }

/--
info: 906: call does not throw an uncaught 'Exn' does not hold
912: assertion does not hold
-/
#guard_msgs in
#eval interpret unmarkedThrows

/--
info: 914: assertion does not hold
-/
#guard_msgs in
#eval interpret { unmarkedThrows with procedures := unmarkedThrows.procedures.map fun q =>
  if q.name == "mid" then { q with throwsInferred := true } else q }

/--
info: error: 'main': type error: cannot infer the `throws` type of procedure 'boom': it has no body. Declare the `throws` type instead.
-/
#guard_msgs in
#eval interpret { unmarkedThrows with procedures := unmarkedThrows.procedures.map fun q =>
  if q.name == "boom" then { q with throwsInferred := true, throws := none, body := none } else q }

/-! ## The `external` field

`external` is optional on the wire: a procedure written without it, as by a front end that
predates the field, is not external. -/

/-- A program with one procedure `ext` without a body, with the extra struct fields `extra`. -/
meta def externalIon (extra : Array (String × Ion.Ion String)) : Ion.Ion String :=
  let pos (n : Int) : Ion.Ion String := .struct #[("byteIdx", .int n)]
  .struct #[("composites", .list #[]), ("constrained", .list #[]),
    ("procedures", .list #[.struct (#[
      ("name", .string "ext"), ("inputs", .list #[]), ("outputs", .list #[]), ("throws", .null),
      ("requires", .list #[]), ("body", .null), ("entry", .bool false),
      ("source", .struct #[("file", .struct #[("_0", .string "T.java")]),
        ("range", .struct #[("start", pos 0), ("stop", pos 1)])])] ++ extra)])]

/-- Whether the procedures of the program that `ion` encodes are external. -/
meta def externals (ion : Ion.Ion String) : IO Unit :=
  match readProgram (Ion.internAndSerialize [ion]) with
  | .error e => IO.println s!"error: {e}"
  | .ok p => IO.println s!"{p.procedures.map (·.external)}"

/-- info: [false] -/
#guard_msgs in
#eval externals (externalIon #[])

/-- info: [true] -/
#guard_msgs in
#eval externals (externalIon #[("external", .bool true)])

/-- Whether the procedures of the program that `ion` encodes have an inferred `throws` clause. -/
meta def inferredClauses (ion : Ion.Ion String) : IO Unit :=
  match readProgram (Ion.internAndSerialize [ion]) with
  | .error e => IO.println s!"error: {e}"
  | .ok p => IO.println s!"{p.procedures.map (·.throwsInferred)}"

/-- info: [false] -/
#guard_msgs in
#eval inferredClauses (externalIon #[])

/-- info: [true] -/
#guard_msgs in
#eval inferredClauses (externalIon #[("throwsInferred", .bool true)])

/-! ## Postconditions -/

/-- `dec` assigns its input `x`; its postconditions read `x` at entry, so `below`
holds and `wrong` does not. `caller` calls it. -/
meta def ensuresProgram : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "dec", inputs := [{ name := "x", ty := .int }],
        outputs := [{ name := "r", ty := .int }], throws := none, requires := [], entry := false,
        source := at_ 110,
        ensures := [{ label := "below", cond := .op "Int.Lt" [.var "r", .var "x"], summary := none,
                      source := at_ 114 },
                    { label := "wrong", cond := .eq (.var "r") (.var "x"), summary := none,
                      source := at_ 115 }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "x" (some (.op "Int.Sub" [.var "x", .int 1])) (at_ 111),
                    .set "r" (some (.var "x")) (at_ 112)] (.finish (at_ 113))] } },
      { name := "caller", inputs := [], outputs := [], throws := none, requires := [],
        entry := true, source := at_ 116,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" .int none (at_ 117),
                    .call ["y"] "dec" [.int 5] (at_ 117)] (.finish (at_ 118))] } }] }

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck ensuresProgram

/-- `half` throws when `x` is `0`, with `r` still `0`, and returns `1` otherwise. Its
postconditions hold only on a normal return: `pos` holds, and `two` does not. `caller`
calls it with `1`. -/
meta def throwingEnsuresProgram : Wire.Program :=
  { composites := [{ name := "Throwable", extending := [], fields := [] },
                   { name := "Arith", extending := ["Throwable"], fields := [] }],
    constrained := [],
    procedures := [
      { name := "half", inputs := [{ name := "x", ty := .int }],
        outputs := [{ name := "r", ty := .int }], throws := some "Arith", requires := [],
        entry := false, source := at_ 120,
        ensures := [{ label := "pos", cond := .op "Int.Gt" [.var "r", .int 0], summary := none,
                      source := at_ 121 },
                    { label := "two", cond := .eq (.var "r") (.int 2), summary := none,
                      source := at_ 122 }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "e" (.named "Arith") none noLoc, .set "r" (some (.int 0)) noLoc]
            (.condGoto (.eq (.var "x") (.int 0)) "thr" "ok" noLoc),
          blk "thr" [.new "e" "Arith" noLoc, .throw (.var "e") none noLoc] (.finish noLoc),
          blk "ok" [.set "r" (some (.int 1)) noLoc] (.finish noLoc)] } },
      { name := "caller", inputs := [], outputs := [], throws := none, requires := [],
        entry := true, source := at_ 123,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" .int none (at_ 124),
                    .call ["y"] "half" [.int 1] (at_ 124)] (.finish (at_ 125))] } }] }

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck throwingEnsuresProgram

/-- `dec` returns `x - 1`, which its postcondition `wrong` contradicts, and its
precondition rejects the argument `main` passes. `main` ends with a postcondition that is
false. -/
meta def contractProgram : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "dec", inputs := [{ name := "x", ty := .int }],
        outputs := [{ name := "r", ty := .int }], throws := none, entry := false,
        source := at_ 130,
        requires := [{ cond := .op "Int.Le" [.int 0, .var "x"],
                       summary := some "x is not negative" }],
        ensures := [{ label := "wrong", cond := .eq (.var "r") (.var "x"),
                      summary := some "dec keeps its input", source := at_ 132 }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (.op "Int.Sub" [.var "x", .int 1])) (at_ 133)]
            (.finish (at_ 134))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [],
        entry := true, source := at_ 140,
        ensures := [{ label := "never", cond := .bool false, summary := some "main returns well",
                      source := at_ 141 }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "t" .int (some (.int (-1))) (at_ 142),
                    .init "u" .int none (at_ 143),
                    .call ["u"] "dec" [.var "t"] (at_ 144)] (.finish (at_ 145))] } }] }

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck contractProgram

/-- `lib` has no body and a postcondition over its output. -/
meta def bodilessEnsures : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "lib", inputs := [], outputs := [{ name := "r", ty := .int }], throws := none,
        requires := [], body := none, entry := false, source := at_ 150,
        ensures := [{ label := "positive", cond := .op "Int.Lt" [.int 0, .var "r"],
                      summary := some "lib returns a positive number", source := at_ 151 }] },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [],
        entry := true, source := at_ 152,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" .int none (at_ 153),
                    .call ["y"] "lib" [] (at_ 153)] (.finish (at_ 154))] } }] }

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck bodilessEnsures

/-- `inc` has no body and its postcondition relates its result to its argument. -/
meta def bodilessEnsuresInc : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "inc", inputs := [{ name := "x", ty := .int }],
        outputs := [{ name := "r", ty := .int }], throws := none, requires := [], body := none,
        entry := false, source := at_ 160,
        ensures := [{ label := "successor", summary := some "inc returns x+1",
                      cond := .eq (.var "r") (.op "Int.Add" [.var "x", .int 1]),
                      source := at_ 161 }] },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [],
        entry := true, source := at_ 162,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" .int none (at_ 163),
                    .call ["y"] "inc" [.int 4] (at_ 163)] (.finish (at_ 164))] } }] }

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck bodilessEnsuresInc

/-- The label and outcome of each obligation of the Core program that the wire program `p` with
the functions `fns` lowers to, verified by symbolic execution. The operators that `p` and `fns`
leave bare are annotated on the whole program (`TypeCheck.annotateOps`): the checker refuses `p`
alone when it calls a function of `fns`, and then annotates nothing. -/
meta def verifyWire (p : Wire.Program) (fns : List (Lambda.LFunc Core.CoreLParams) := []) :
    IO Unit := do
  let m ← IO.ofExcept ((wireToCortex p).mapError (s!"invalid Cortex program: {·}"))
  let m := TypeCheck.annotateOps { m with functions := m.functions ++ fns }
  let core ← IO.ofExcept ((toCoreProgram m).mapError
    (s!"Cortex lowering failed: {·}"))
  let opts := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
  let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
  IO.println s!"obligations: {rs.toList.map (·.obligation.label)}"
  for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

-- A procedure without a body is abstract in Core: its postconditions are its contract, assumed
-- at each call and never checked, so `lib`'s `positive` gives no obligation.
/-- info: obligations: [] -/
#guard_msgs in
#eval verifyWire bodilessEnsures

/-- `bodilessEnsuresInc` with `main` asserting `five`, which follows from `inc`'s contract. -/
meta def bodilessIncFive : Wire.Program :=
  { bodilessEnsuresInc with procedures := bodilessEnsuresInc.procedures.map fun q =>
    if q.name != "main" then q else
    { q with body := some { entry := "b0", handlers := [], blocks := [
      blk "b0" [.init "y" .int none (at_ 163), .call ["y"] "inc" [.int 4] (at_ 163),
                .assert "five" (.eq (.var "y") (.int 5)) none (at_ 165)] (.finish (at_ 164))] } } }

-- The call to the bodiless `inc` assumes `successor`, so `five` holds, and `successor` itself
-- gives no obligation.
/--
info: obligations: [five]
five: ✅ pass
-/
#guard_msgs in
#eval verifyWire bodilessIncFive

/-- The outcome of each goal of `verifyWireProgram` on `p`, the verification of
`cortexWireVerifyBinary`, or the step that rejected `p`. -/
meta def verifiedWire (p : Wire.Program) : IO Unit := do
  match ← verifyWireProgram p Core.VerifyOptions.quiet with
  | .ok rs => for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"
  | .error e => IO.println e

-- `bodilessIncFive` verifies: `five` follows from the contract of the bodiless `inc`.
/-- info: five: ✅ pass -/
#guard_msgs in
#eval verifiedWire bodilessIncFive

/-- `bodilessIncFive` with a body for `inc`, which returns `x + 1`, and no postcondition. -/
meta def incWithoutContract : Wire.Program :=
  { bodilessIncFive with procedures := bodilessIncFive.procedures.map fun q =>
    if q.name != "inc" then q else
    { q with ensures := [], body := some { entry := "b0", handlers := [], blocks := [
      blk "b0" [.set "r" (some (.op "Int.Add" [.var "x", .int 1])) (at_ 166)] (.finish (at_ 167))] } } }

-- Each procedure with a body is verified on its own, and a call is known by the callee's
-- contract: `inc` has none, so `five` is not proved, though `inc`'s body returns 5.
/-- info: five: ❓ unknown -/
#guard_msgs in
#eval verifiedWire incWithoutContract

-- A program that the translation to Cortex refuses is reported with the step that refused it.
/--
info: invalid Cortex program: 'main': the postcondition of an entry procedure reads global 'g', which is a local of its body there
-/
#guard_msgs in
#eval verifiedWire { requiresGlobal with procedures := requiresGlobal.procedures.map fun q =>
  if q.name != "main" then q else
  { q with ensures := [{ label := "gPositive", cond := .op "Int.Lt" [i32v 0, .var "g"],
                         summary := none, source := at_ 129 }] } }

-- An entry procedure's postcondition over a global is refused, as its precondition is.
/--
info: invalid Cortex program: 'main': the postcondition of an entry procedure reads global 'g', which is a local of its body there
-/
#guard_msgs in
#eval typeCheck { requiresGlobal with procedures := requiresGlobal.procedures.map fun q =>
  if q.name != "main" then q else
  { q with ensures := [{ label := "gPositive", cond := .op "Int.Lt" [i32v 0, .var "g"],
                         summary := none, source := at_ 129 }] } }

/--
info: invalid Cortex program: 'main': the postcondition of an entry procedure reads the entry value of global 'g', which is a local of its body there
-/
#guard_msgs in
#eval typeCheck { requiresGlobal with procedures := requiresGlobal.procedures.map fun q =>
  if q.name != "main" then q else
  { q with ensures := [{ label := "gKept", cond := .eq (.var "old g") (i32v 0),
                         summary := none, source := at_ 130 }] } }

-- Only an input or a global has an entry value: a postcondition may not read `old` of an output.
meta def oldParam : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "f", inputs := [{ name := "x", ty := .int }],
        outputs := [{ name := "r", ty := .int }], throws := none, requires := [],
        entry := false, source := at_ 170,
        ensures := [{ label := "kept", cond := .eq (.var "x") (.var "old r"), summary := none,
                      source := at_ 171 }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (.var "x")) (at_ 172)] (.finish (at_ 173))] } }] }

/--
info: invalid Cortex program: 'f': the postcondition reads the entry value of 'r', but only an input or a global has one
-/
#guard_msgs in
#eval typeCheck oldParam

/-- `f`'s postcondition reads `v`. A name that is neither a parameter nor a global, such as
a misspelled one or a local of the body, is out of scope there and refused. -/
meta def postScope (v : String) : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "f", inputs := [{ name := "x", ty := .int }],
        outputs := [{ name := "r", ty := .int }], throws := none, requires := [],
        entry := false, source := at_ 180,
        ensures := [{ label := "bound", cond := .op "Int.Le" [.var v, .var "r"], summary := none,
                      source := at_ 181 }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "t" .int (some (.int 0)) (at_ 182), .set "r" (some (.var "x")) (at_ 182)]
            (.finish (at_ 183))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [],
        entry := true, source := at_ 184,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "y" .int none (at_ 185), .call ["y"] "f" [.int 4] (at_ 185)]
            (.finish (at_ 186))] } }] }

/--
info: invalid Cortex program: 'f': the postcondition reads 'typo', which is not a parameter or a global
-/
#guard_msgs in
#eval typeCheck (postScope "typo")

/--
info: invalid Cortex program: 'f': the postcondition reads 't', which is not a parameter or a global
-/
#guard_msgs in
#eval typeCheck (postScope "t")

-- The same postcondition over the input is in scope.
/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (postScope "x")

-- A postcondition's label names it, so two postconditions of one procedure may not share
-- a non-empty one: `dec` of `ensuresProgram` has the distinct labels `below` and `wrong`
-- and is accepted (above), and the same procedure with `below` twice is refused.
/--
info: invalid Cortex program: duplicate postcondition label of 'dec' 'below'
-/
#guard_msgs in
#eval typeCheck { ensuresProgram with procedures := ensuresProgram.procedures.map fun q =>
  if q.name != "dec" then q else
  { q with ensures := q.ensures.map fun post => { post with label := "below" } } }

/-- `ensuresProgram` with the labels of `dec`'s two postconditions replaced by `labels`. -/
meta def relabeled (labels : List String) : Wire.Program :=
  { ensuresProgram with procedures := ensuresProgram.procedures.map fun q =>
    if q.name != "dec" then q else
    { q with ensures := (q.ensures.zip labels).map fun (post, l) => { post with label := l } } }

-- An unlabeled postcondition reaches Core as `ensures_i`, `i` its index, so several of them are
-- accepted and each obligation of `dec` is reported under its own name.
/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (relabeled ["", ""])

/--
info: obligations: [ensures_0, ensures_1]
ensures_0: ✅ pass
ensures_1: ❌ fail
-/
#guard_msgs in
#eval verifyWire (relabeled ["", ""])

-- The uniqueness check reads the labels after that naming: a source label `ensures_0` next to an
-- unlabeled postcondition at index 0 is refused.
/--
info: invalid Cortex program: duplicate postcondition label of 'dec' 'ensures_0'
-/
#guard_msgs in
#eval typeCheck (relabeled ["", "ensures_0"])

-- A body `assert` is reported under its label as a postcondition is, so an `assert` labeled
-- `ensures_0` in `dec` next to an unlabeled postcondition at index 0 is refused.
/--
info: invalid Cortex program: 'dec': postcondition label 'ensures_0' is also the label of an assert
-/
#guard_msgs in
#eval typeCheck { relabeled ["", ""] with procedures := (relabeled ["", ""]).procedures.map fun q =>
  if q.name != "dec" then q else
  { q with body := q.body.map fun b => { b with blocks := b.blocks.map fun blk =>
    { blk with cmds := .assert "ensures_0" (.bool true) none default :: blk.cmds } } } }

-- The lowering to Core refuses a variable declared at two types in a body, here `x` in two
-- branches, first in `reservedNamesPass`, as the interpreter does in its type checker.
meta def twoTypes : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [{ proc "main" (at_ 190) [] with
      body := some { entry := "b0", handlers := [], blocks := [
        blk "b0" [.init "c" .bool none (at_ 191)] (.condGoto (.var "c") "b1" "b2" (at_ 191)),
        blk "b1" [.init "x" .int none (at_ 192),
                  .assert "zero" (.eq (.var "x") (.int 0)) none (at_ 192)] (.finish (at_ 193)),
        blk "b2" [.init "x" .bool none (at_ 194), .assert "set" (.var "x") none (at_ 194)]
          (.finish (at_ 195))] } }] }

/--
info: Cortex lowering failed: ReservedNames: a body declares the variable 'x' at two types
-/
#guard_msgs in
#eval typeCheck twoTypes

/-- The operators of an expression, each with its type annotation. -/
meta partial def annotatedOps :
    LocExpr → List (String × Option Lambda.LMonoTy)
  | .op _ o ty => [(o.name, ty)]
  | .app _ a b | .eq _ a b => annotatedOps a ++ annotatedOps b
  | .ite _ c t e => annotatedOps c ++ annotatedOps t ++ annotatedOps e
  | .abs _ _ _ b => annotatedOps b
  | .quant _ _ _ _ tr b => annotatedOps tr ++ annotatedOps b
  | _ => []

/-- Each operator of the body of the procedure `name` of the program that the route to Core
lowers `p` to, with its type annotation. -/
meta def routeOps (p : Wire.Program) (name : String) : IO Unit := do
  let m ← IO.ofExcept (wireToCortex p)
  let .ordered q ← IO.ofExcept (runPasses loweringPasses (.unordered m))
    | throw (IO.userError "the lowering passes gave an unordered program")
  for d in q.decls do
    if let .procedure pr := d then
      if pr.name == name then
        for (_, blk) in (pr.body.map (·.cfg.blocks)).getD [] do
          let exprs := blk.cmds.flatMap LowerGlobals.cmdExprs ++ blk.transfer.guards
          for (o, ty) in exprs.flatMap annotatedOps do
            let ty := match ty with | some t => toString (Std.format t) | none => "none"
            IO.println s!"{o} : {ty}"

-- The wire format builds every operator without an annotation; on the route to Core each one,
-- also those of the checks of `int32` that `LowerCTE` adds, has its type.
/--
info: Bool.And : (arrow bool (arrow bool bool))
Int.Le : (arrow int (arrow int bool))
Int.Le : (arrow int (arrow int bool))
Int.Lt : (arrow int (arrow int bool))
Int.Add : (arrow int (arrow int int))
Bool.And : (arrow bool (arrow bool bool))
Int.Le : (arrow int (arrow int bool))
Int.Le : (arrow int (arrow int bool))
Int.Ge : (arrow int (arrow int bool))
-/
#guard_msgs in
#eval routeOps program "loop"

/-- Each operator of the postconditions of the procedure `name` of the program that the route
to Core lowers `p` to, with its type annotation. -/
meta def routePostOps (p : Wire.Program) (name : String) : IO Unit := do
  let m ← IO.ofExcept (wireToCortex p)
  let .ordered q ← IO.ofExcept (runPasses loweringPasses (.unordered m))
    | throw (IO.userError "the lowering passes gave an unordered program")
  for d in q.decls do
    if let .procedure pr := d then
      if pr.name == name then
        for post in pr.ensures do
          for (o, ty) in annotatedOps post.cond do
            let ty := match ty with | some t => toString (Std.format t) | none => "none"
            IO.println s!"{post.label}: {o} : {ty}"

-- The checker annotates the postconditions too: the operators of `dec`'s `below` and `wrong`.
/--
info: below: Int.Lt : (arrow int (arrow int bool))
-/
#guard_msgs in
#eval routePostOps ensuresProgram "dec"

/-- The variables and operators of an expression, each with its type annotation. -/
meta partial def annotatedNames :
    LocExpr → List (String × Option Lambda.LMonoTy)
  | .op _ o ty | .read _ (.var o) ty => [(o.name, ty)]
  | .read _ (.field r _) _ => annotatedNames r
  | .read _ (.elem a i) _ => annotatedNames a ++ annotatedNames i
  | .app _ a b | .eq _ a b => annotatedNames a ++ annotatedNames b
  | .ite _ c t e => annotatedNames c ++ annotatedNames t ++ annotatedNames e
  | .abs _ _ _ b => annotatedNames b
  | .quant _ _ _ _ tr b => annotatedNames tr ++ annotatedNames b
  | _ => []

/-- Each variable and operator of the body of the procedure `name` of the program that the
route to Core type-checks, the cleanup and `frontPasses` applied to `p`, after
`typeCheckPass`, with its type annotation. -/
meta def sourceAnnotations (p : Wire.Program) (name : String) : IO Unit := do
  let m ← IO.ofExcept (wireToCortex p)
  let .unordered q ← IO.ofExcept
      (runPasses (Cleanup.pass :: frontPasses ++ [typeCheckPass]) (.unordered m))
    | throw (IO.userError "the type checker gave an ordered program")
  for pr in q.procedures do
    if pr.name == name then
      for (_, blk) in (pr.body.map (·.cfg.blocks)).getD [] do
        let exprs := blk.cmds.flatMap LowerGlobals.cmdExprs ++ blk.transfer.guards
        for (o, ty) in exprs.flatMap annotatedNames do
          let ty := match ty with | some t => toString (Std.format t) | none => "none"
          IO.println s!"{o} : {ty}"

-- Before the composite lowering, the checker types a reference, here the receiver of a field, as
-- `$AnyComposite`, which the relational semantics reads as `Ref`.
/--
info: x : $AnyComposite
x : $AnyComposite
t : int
-/
#guard_msgs in
#eval sourceAnnotations program "heap"

-- `LowerExceptions` has replaced the `throw` of `exc` by the exception variable `$exv` and the
-- type test `$exnTest` of the catch: the exception value and the tested object are typed
-- `$AnyComposite`, the result of the test `bool`.
/--
info: $exv : $AnyComposite
$exv : $AnyComposite
$exnTest : bool
x : $AnyComposite
-/
#guard_msgs in
#eval sourceAnnotations program "exc"

-- A constrained type reads as its base type, so `t` above, and the inputs `a` and `b` of `add`
-- and its operator over them, which are `int32` values, are typed over `int`.
/--
info: Int.Add : (arrow int (arrow int int))
a : int
b : int
-/
#guard_msgs in
#eval sourceAnnotations program "add"

-- `reservedNamesPass` refuses a variable declared at two types in a body, the blocks and
-- commands no run reaches included: here `x` is declared as `bool` only after the `throw` of
-- `b1`, where no run reaches.
meta def deadHandler : Wire.Handler :=
  { covered := ["b1"], catchType := some "Exn", binder := "h", target := "hb", source := at_ 209 }

meta def deadConflict : Wire.Program :=
  { program with procedures := [{ proc "main" (at_ 200) [] with
      body := some { entry := "b0", handlers := [deadHandler], blocks := [
        blk "b0" [.init "c" .bool none (at_ 201)] (.condGoto (.var "c") "b1" "b2" (at_ 201)),
        blk "b1" [.init "h" (.named "Exn") none (at_ 202), .init "e" (.named "Exn") none (at_ 202),
                  .new "e" "Exn" (at_ 202),
                  .throw (.var "e") none (at_ 203), .init "x" .bool none (at_ 204),
                  .assert "dead" (.var "x") none (at_ 204)] (.finish (at_ 205)),
        blk "b2" [.init "x" .int none (at_ 206),
                  .assert "zero" (.eq (.var "x") (.int 0)) none (at_ 206)] (.finish (at_ 207)),
        blk "hb" [] (.finish (at_ 208))] } }] }

/--
info: Cortex lowering failed: ReservedNames: a body declares the variable 'x' at two types
-/
#guard_msgs in
#eval typeCheck deadConflict

/-- A procedure `main` that declares `x : int` and asserts `x == x`. -/
meta def annotatedX : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [proc "main" (at_ 210)
      [.init "x" .int (some (.int 0)) (at_ 211), .assert "a" (.eq (.var "x") (.var "x")) none (at_ 212)]] }

/-- The lowering passes and `ToCore` on `annotatedX` with each occurrence of `x` annotated at the
type `t`, without the cleanup, which would substitute `x`'s value for it. -/
meta def annotatedXAt (t : Lambda.LMonoTy) : IO Unit := do
  let m ← IO.ofExcept (wireToCortex annotatedX)
  let m := ConcretizeRef.mapProgramExprs (mapExpr fun
    | .read md (.var x) none => if x.name == "x" then some (.read md (.var x) (some t)) else none
    | _ => none) m
  match toCoreProgram m (cleanup := false) with
  | .ok _ => IO.println "accepted"
  | .error e => IO.println e

-- The checker drops only the annotation `LaurelResolutionErrorPlaceholder` of a declared
-- variable: an occurrence of `x : int` annotated `bool` is refused, one annotated with the
-- placeholder is typed by the declaration and accepted.
/-- info: TypeCheck: procedure main: variable x is declared with the type int and annotated bool -/
#guard_msgs in
#eval annotatedXAt .bool

/-- info: accepted -/
#guard_msgs in
#eval annotatedXAt (.tcons "LaurelResolutionErrorPlaceholder" [])

-- An annotation with a type variable is not compared with the declaration, which it may be an
-- instance of.
/-- info: accepted -/
#guard_msgs in
#eval annotatedXAt (.ftvar "a")

/-- A type test of an `int` value against the constrained type `int32` over `int`, which the
checker reads at `int`. -/
meta def intTest : Wire.Program :=
  { composites := [], constrained := [int32],
    procedures := [proc "main" (at_ 215)
      [.init "small" .int (some (.int 5)) (at_ 216), .init "ok" .bool none (at_ 217),
       .instanceOf "ok" (.var "small") i32 (at_ 218), .assert "a" (.var "ok") none (at_ 219)]] }

/-- info: Core type checking succeeded. -/
#guard_msgs in
#eval typeCheck intTest

-- A use of a name of the internal reference vocabulary is refused first, by `reservedNamesPass`,
-- before the refusal of `LowerCompositesRef`.
/--
info: Cortex lowering failed: ReservedNames: the program names '$Null': names starting with '$Null' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval typeCheck { annotatedX with procedures := [proc "main" (at_ 213)
  [.assert "a" (.op "$Null" []) none (at_ 214)]] }

/-- The lowering to Core and Core's type check of `annotatedX` with a function
`allRefs(n : int) : bool := ∀ o : t. o == o`. -/
meta def allRefsAt (t : Lambda.LMonoTy) : IO Unit := do
  let m ← IO.ofExcept (wireToCortex annotatedX)
  let body : Core.CoreExpr := .quant Core.coreLoc .all "o" (some t) (.bvar Core.coreLoc 0)
    (.eq Core.coreLoc (.bvar Core.coreLoc 0) (.bvar Core.coreLoc 0))
  let f : Lambda.LFunc Core.CoreLParams :=
    { name := ⟨"allRefs", ()⟩, inputs := [(⟨"n", ()⟩, .int)], output := .bool, body := some body,
      isRecursive := true }
  match toCoreProgram { m with functions := m.functions ++ [f] } with
  | .error e => IO.println e
  | .ok core => match _root_.Core.typeCheck .quiet core with
    | .ok _ => IO.println "Core type checking succeeded."
    | .error e => IO.println s!"Core type checking failed: {e}"

-- The checker types the binder of a quantifier over a reference type in a function body as
-- `$AnyComposite`, and the composite lowering lowers the types of the functions as those of the
-- procedures, so Core receives `$Composite`.
/-- info: Core type checking succeeded. -/
#guard_msgs in
#eval allRefsAt (.tcons "$AnyComposite" [])

-- A quantifier over an array type is refused: its range would not state the allocation of the
-- arrays.
/--
info: QuantifierRanges: a quantifier over '(Array int)' is not supported: its range, the values of that type, cannot be stated exactly
-/
#guard_msgs in
#eval allRefsAt (.tcons "Array" [.int])

/-- info: Core type checking succeeded. -/
#guard_msgs in
#eval allRefsAt .int

/-- Core's type check of the Core program of the route `route`, with Core's heap API on for the
route over the heap API (`Cortex.typeCheckHeapApi`), whose output is a client of it. -/
meta def typeCheckAt (route : HeapRoute) (core : _root_.Core.Program) : Except String Unit :=
  if route matches .heapApi then (Cortex.typeCheckHeapApi core).map fun _ => ()
  else ((_root_.Core.typeCheck .quiet core).map fun _ => ()).mapError toString

/-- The lowering to Core over `route` and Core's type check of `annotatedX` with the class `Box`,
the constrained type `int32` and a function `same(c : t) : bool := c == c`: the signature of
`same` in the Core program, and Core's type check. -/
meta def sameSigAt (t : Lambda.LMonoTy) (route : HeapRoute := .monolithic) : IO Unit := do
  let m ← IO.ofExcept (wireToCortex { annotatedX with
    composites := [{ name := "Box", extending := [], fields := [] }], constrained := [int32] })
  let c : Core.CoreExpr := .read Core.coreLoc ⟨"c", ()⟩ none
  let f : Lambda.LFunc Core.CoreLParams :=
    { name := ⟨"same", ()⟩, inputs := [(⟨"c", ()⟩, t)], output := .bool,
      body := some (.eq Core.coreLoc c c), isRecursive := true }
  match toCoreProgram { m with functions := m.functions ++ [f] } (route := route) with
  | .error e => IO.println e
  | .ok core =>
    let sames := core.decls.flatMap fun
      | .func f _ => [f]
      | .recFuncBlock fs _ => fs
      | _ => []
    for f in sames.filter (·.name.name == "same") do
      let ins := f.inputs.map fun (_, ty) => toString (Std.format ty)
      IO.println s!"same : {" → ".intercalate ins} → {Std.format f.output}"
    match typeCheckAt route core with
    | .ok _ => IO.println "Core type checking succeeded."
    | .error e => IO.println s!"Core type checking failed: {e}"

-- A function whose signature names a constrained type or a class reaches Core at the types that
-- `LowerCTE` gives a procedure's signature: a type rewrite of the program rewrites its functions.
/--
info: same : int → bool
Core type checking succeeded.
-/
#guard_msgs in
#eval sameSigAt (.tcons "int32" [])

/--
info: same : $Composite → bool
Core type checking succeeded.
-/
#guard_msgs in
#eval sameSigAt (.tcons "Box" [])

/--
info: same : int → bool
Core type checking succeeded.
-/
#guard_msgs in
#eval sameSigAt (.tcons "int32" []) (route := .perField)

/--
info: same : $Composite → bool
Core type checking succeeded.
-/
#guard_msgs in
#eval sameSigAt (.tcons "Box" []) (route := .perField)

/--
info: same : int → bool
Core type checking succeeded.
-/
#guard_msgs in
#eval sameSigAt (.tcons "int32" []) (route := .heapApi)

/--
info: same : Ref → bool
Core type checking succeeded.
-/
#guard_msgs in
#eval sameSigAt (.tcons "Box" []) (route := .heapApi)

/-- The lowering to Core over `route` and Core's type check of `annotatedX` with a function
`pos(n : int) : bool := true` whose precondition is `∀ o : $AnyComposite. o == o`. -/
meta def preAt (route : HeapRoute) : IO Unit := do
  let m ← IO.ofExcept (wireToCortex annotatedX)
  let any : Lambda.LMonoTy := .tcons "$AnyComposite" []
  let pre : Core.CoreExpr := .quant Core.coreLoc .all "o" (some any) (.bvar Core.coreLoc 0)
    (.eq Core.coreLoc (.bvar Core.coreLoc 0) (.bvar Core.coreLoc 0))
  let f : Lambda.LFunc Core.CoreLParams :=
    { name := ⟨"pos", ()⟩, inputs := [(⟨"n", ()⟩, .int)], output := .bool,
      body := some (.const Core.valueLoc (.boolConst true)),
      preconditions := [{ expr := pre, md := default }], isRecursive := true }
  match toCoreProgram { m with functions := m.functions ++ [f] } (route := route) with
  | .error e => IO.println e
  | .ok core => match typeCheckAt route core with
    | .ok _ => IO.println "Core type checking succeeded."
    | .error e => IO.println s!"Core type checking failed: {e}"

-- The types in a function's preconditions are rewritten as those of its body, on the route over
-- the heap API (`ExposeRef`) as on the monolithic route. On the route over the heap API, the
-- quantifier over `$AnyComposite` becomes one over `Ref` with no guard, as it should:
-- `$AnyComposite` is not a class, so `quantRange` (`Strata/Languages/Cortex/Semantics.lean`)
-- ranges it over every value of the erased type. Core's heap API admits a `Ref` quantifier
-- with or without a guard.
/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval preAt .heapApi

/-- info: Core type checking succeeded. -/
#guard_msgs in
#eval preAt .monolithic

/-- The lowering to Core over `route` of `annotatedX` with a function `Null() : int := 0`, a
function `pos(n : int) : bool := true` whose precondition is
`Null() == 0`, and a recursive function `down(n : int) : int := n` whose measure is `Null()`:
the Core program's functions named `Null…`, the operators that the precondition and the measure
call, and Core's type check. -/
meta def userNullCallsAt (route : HeapRoute) : IO Unit := do
  let m ← IO.ofExcept (wireToCortex annotatedX)
  let callNull : Core.CoreExpr := .op Core.coreLoc ⟨"Null", ()⟩ none
  let null : Lambda.LFunc Core.CoreLParams :=
    { name := ⟨"Null", ()⟩, inputs := [], output := .int,
      body := some (.const Core.valueLoc (.intConst 0)) }
  let pos : Lambda.LFunc Core.CoreLParams :=
    { name := ⟨"pos", ()⟩, inputs := [(⟨"n", ()⟩, .int)], output := .bool,
      body := some (.const Core.valueLoc (.boolConst true)),
      preconditions := [{ expr := .eq Core.coreLoc callNull (.const Core.valueLoc (.intConst 0)),
                          md := default }] }
  let down : Lambda.LFunc Core.CoreLParams :=
    { name := ⟨"down", ()⟩, inputs := [(⟨"n", ()⟩, .int)], output := .int,
      body := some (.read Core.coreLoc ⟨"n", ()⟩ none), isRecursive := true,
      measure := some callNull }
  match toCoreProgram { m with functions := m.functions ++ [null, pos, down] } (route := route) with
  | .error e => IO.println e
  | .ok core =>
    let fns := core.decls.flatMap fun
      | .func f _ => [f]
      | .recFuncBlock fs _ => fs
      | _ => []
    let calls (n : String) (es : Core.Function → List Core.CoreExpr) :=
      (fns.filter (·.name.name == n)).flatMap fun f => ((es f).map LocExpr.ofCore).flatMap ProgramNames.opsOfExpr
    let nulls := (fns.map (·.name.name)).filter (·.startsWith "Null")
    IO.println s!"functions {nulls}"
    IO.println s!"the precondition of pos calls {calls "pos" (·.preconditions.map (·.expr))}"
    IO.println s!"the measure of down calls {calls "down" (·.measure.toList)}"
    match typeCheckAt route core with
    | .ok _ => IO.println "Core type checking succeeded."
    | .error e => IO.println s!"Core type checking failed: {e}"

-- A function `Null` is no name of the heap API, whose null reference is `Ref.null`: it keeps its
-- name on the route over the heap API, as on the monolithic route.
/--
info: functions [Null]
the precondition of pos calls [Null]
the measure of down calls [Null]
Core type checking succeeded.
-/
#guard_msgs in
#eval userNullCallsAt .heapApi

/--
info: functions [Null]
the precondition of pos calls [Null]
the measure of down calls [Null]
Core type checking succeeded.
-/
#guard_msgs in
#eval userNullCallsAt .monolithic

/-- The cleanup, `Interp.checkProgram` and a run of `main` on a program whose `main` allocates
`b : Box` and asserts `same(b)`, or `true` when `calls` is false, for a function
`same(c : t) : bool := c == c`. -/
meta def interpretSameAt (t : Lambda.LMonoTy) (calls : Bool := true) : IO Unit := do
  let boxSame : Wire.Program :=
    { composites := [{ name := "Box", extending := [], fields := [] }], constrained := [],
      procedures := [proc "main" (at_ 240)
        [.init "b" (.named "Box") none (at_ 241), .new "b" "Box" (at_ 242),
         .assert "a" (if calls then .op "same" [.var "b"] else .bool true) none (at_ 243)]] }
  let m ← IO.ofExcept (wireToCortex boxSame)
  let c : Core.CoreExpr := .read Core.coreLoc ⟨"c", ()⟩ none
  let f : Lambda.LFunc Core.CoreLParams :=
    { name := ⟨"same", ()⟩, inputs := [(⟨"c", ()⟩, t)], output := .bool,
      body := some (.eq Core.coreLoc c c) }
  match Interp.checkProgram (← IO.ofExcept (Cleanup.run { m with functions := m.functions ++ [f] })) with
  | .error (.typeError e) => IO.println s!"type error: {e}"
  | .error _ => IO.println "refused"
  | .ok q =>
    let (_, tr) := Interp.runTraced q 5000 "main"
    IO.println s!"failures {(Interp.failures tr).length}, unevaluated {Interp.unevaluated tr}"

-- The interpreter refuses a function over a reference type that a run evaluates, as the route
-- to Core does not.
/--
info: type error: function same: the interpreter does not run a function over the reference type $AnyComposite
-/
#guard_msgs in
#eval interpretSameAt (.tcons "$AnyComposite" [])

/--
info: type error: function same: the interpreter does not run a function over the reference type Box
-/
#guard_msgs in
#eval interpretSameAt (.tcons "Box" [])

-- A function over a reference type that no run evaluates is accepted.
/-- info: failures 0, unevaluated 0 -/
#guard_msgs in
#eval interpretSameAt (.tcons "$AnyComposite" []) (calls := false)

/-- info: failures 0, unevaluated 0 -/
#guard_msgs in
#eval interpretSameAt (.tcons "Array" [.int]) (calls := false)

/-- The cleanup, `Interp.checkProgram` and a run of `main` on a program whose `main` declares
`y : int32 := 1` and asserts `inc(y) == y`, for a function `inc(v : int32) : int32 := v` that
the interpreter inlines at values, as it does the Laurel front end's function copies. -/
meta def interpretInc : IO Unit := do
  let incProgram : Wire.Program :=
    { composites := [], constrained := [int32],
      procedures := [proc "main" (at_ 250)
        [.init "y" i32 (some (.int 1)) (at_ 251),
         .assert "a" (.eq (.op "inc" [.var "y"]) (.var "y")) none (at_ 252)]] }
  let m ← IO.ofExcept (wireToCortex incProgram)
  let v : Core.CoreExpr := .read Core.coreLoc ⟨"v", ()⟩ none
  let f : Lambda.LFunc Core.CoreLParams :=
    { name := ⟨"inc", ()⟩, inputs := [(⟨"v", ()⟩, .tcons "int32" [])],
      output := .tcons "int32" [], body := some v, attr := #[.inlineIfAllValues] }
  match Interp.checkProgram (← IO.ofExcept (Cleanup.run { m with functions := m.functions ++ [f] })) with
  | .error (.typeError e) => IO.println s!"type error: {e}"
  | .error _ => IO.println "refused"
  | .ok q =>
    let (_, tr) := Interp.runTraced q 5000 "main"
    IO.println s!"failures {(Interp.failures tr).length}, unevaluated {Interp.unevaluated tr}"

/-- info: failures 0, unevaluated 0 -/
#guard_msgs in
#eval interpretInc

/-- A function `inc(v : int32) : int32 := v + 1` that the interpreter inlines at values. -/
meta def incSucc : Lambda.LFunc Core.CoreLParams :=
  let v : Core.CoreExpr := .read Core.coreLoc ⟨"v", ()⟩ none
  { name := ⟨"inc", ()⟩, inputs := [(⟨"v", ()⟩, .tcons "int32" [])], output := .tcons "int32" [],
    body := some (.app Core.coreLoc (.app Core.coreLoc (.op Core.coreLoc ⟨"Int.Add", ()⟩ none) v)
      (.const Core.valueLoc (.intConst 1))),
    attr := #[.inlineIfAllValues] }

/-- A program whose `main` declares `y : int32 := n` and `z : int32 := inc(y)`. -/
meta def incOverflow (n : Int) : Wire.Program :=
  { composites := [], constrained := [int32],
    procedures := [proc "main" (at_ 260)
      [.init "y" i32 (some (.int n)) (at_ 261),
       .init "z" i32 (some (.op "inc" [.var "y"])) (at_ 262)]] }

-- Lowering `inc`'s signature from `int32` to `int` keeps the constraint check of `z`: it fails
-- when `inc(y)` leaves the range of `int32`, and holds when it does not.
/--
info:

Obligation constraint_int32_1: failed!

Result obtained during evaluation.
obligations: [constraint_int32_0, constraint_int32_1]
constraint_int32_0: ✅ pass
constraint_int32_1: ❌ fail
-/
#guard_msgs in
#eval verifyWire (incOverflow 2147483647) [incSucc]

/--
info: obligations: [constraint_int32_0, constraint_int32_1]
constraint_int32_0: ✅ pass
constraint_int32_1: ✅ pass
-/
#guard_msgs in
#eval verifyWire (incOverflow 5) [incSucc]

-- Annotated with `incSucc`, `incOverflow 5` has every operator and binder annotated at a ground
-- type, the range constraint of `int32` included, so GroundAnnots accepts it.
/-- info: true -/
#guard_msgs in
#eval do
  let m ← IO.ofExcept (wireToCortex (incOverflow 5))
  IO.println (TypeCheck.programAnnotsGround
    (TypeCheck.annotateOps { m with functions := m.functions ++ [incSucc] }))

/-- The cleanup, `Interp.checkProgram` and a run of `main` of `incOverflow n` with the function
`incSucc`: the summaries of the failed checks. -/
meta def interpretOverflow (n : Int) : IO Unit := do
  let m ← IO.ofExcept (wireToCortex (incOverflow n))
  let m := { m with functions := m.functions ++ [incSucc] }
  match Interp.checkProgram (← IO.ofExcept (Cleanup.run m)) with
  | .error (.typeError e) => IO.println s!"type error: {e}"
  | .error _ => IO.println "refused"
  | .ok q =>
    let (_, tr) := Interp.runTraced q 5000 "main"
    IO.println s!"failures {(Interp.failures tr).map (·.2)}, unevaluated {Interp.unevaluated tr}"

/-- info: failures [assertion], unevaluated 0 -/
#guard_msgs in
#eval interpretOverflow 2147483647

/-- info: failures [], unevaluated 0 -/
#guard_msgs in
#eval interpretOverflow 5

/-- The cleanup and `Interp.checkProgram` on a program whose `main` asserts `wrap(0)`, for functions
`wrap(n : int) : bool := ∀ o : $AnyComposite. same(o)` and `same(c : $AnyComposite) : bool`. -/
meta def interpretWrap : IO Unit := do
  let callsWrap : Wire.Program :=
    { composites := [], constrained := [],
      procedures := [proc "main" (at_ 244) [.assert "a" (.op "wrap" [.int 0]) none (at_ 244)]] }
  let m ← IO.ofExcept (wireToCortex callsWrap)
  let any : Lambda.LMonoTy := .tcons "$AnyComposite" []
  let same : Lambda.LFunc Core.CoreLParams :=
    { name := ⟨"same", ()⟩, inputs := [(⟨"c", ()⟩, any)], output := .bool, body := none }
  let body : Core.CoreExpr := .quant Core.coreLoc .all "o" (some any) (.bvar Core.coreLoc 0)
    (.app Core.coreLoc (.op Core.coreLoc ⟨"same", ()⟩ none) (.bvar Core.coreLoc 0))
  let wrap : Lambda.LFunc Core.CoreLParams :=
    { name := ⟨"wrap", ()⟩, inputs := [(⟨"n", ()⟩, .int)], output := .bool, body := some body }
  match Interp.checkProgram (← IO.ofExcept (Cleanup.run { m with functions := [same, wrap] })) with
  | .error (.typeError e) => IO.println s!"type error: {e}"
  | .error _ => IO.println "refused"
  | .ok _ => IO.println "accepted"

-- A function that a used function names is used too.
/--
info: type error: function same: the interpreter does not run a function over the reference type $AnyComposite
-/
#guard_msgs in
#eval interpretWrap

/-- `typeCheck` on the route over the heap API. -/
meta def typeCheckHeapApi (p : Wire.Program) : IO Unit :=
  match Cortex.wireToCortex p with
  | .error e => IO.println s!"invalid Cortex program: {e}"
  | .ok m => match Cortex.toCoreProgramHeapApi m with
    | .error e => IO.println s!"Cortex lowering failed: {e}"
    | .ok core => match Cortex.typeCheckHeapApi core with
      | .error e => IO.println s!"Core type checking failed: {e}"
      | .ok _ => IO.println "Core type checking succeeded."

/-- An entry procedure that allocates and calls a procedure with a reference input: on the
route over the heap API, the entry takes `$heap` as an in-out parameter. -/
meta def entryAllocates : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [] }],
    constrained := [],
    procedures := [
      { name := "use", inputs := [{ name := "b", ty := .named "Box" }], outputs := [],
        throws := none, requires := [], entry := false, source := at_ 70,
        body := some { entry := "b0", handlers := [], blocks := [blk "b0" [] (.finish (at_ 71))] } },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 72,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" (.named "Box") none (at_ 73), .new "x" "Box" (at_ 74),
                    .call [] "use" [.var "x"] (at_ 75)] (.finish (at_ 76))] } }] }

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckHeapApi entryAllocates

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckHeapApi entryProgram

/-- `typeCheck` on the default route and on the route over the heap API. -/
meta def typeCheckBoth (p : Wire.Program) : IO Unit := do
  typeCheck p
  typeCheckHeapApi p

/-- A procedure `p` of `modifiesProgram`, with body `cmds` and the clause `m`. -/
meta def modProc (name : String) (inputs : List Param) (m : Option (List String))
    (body : Option (List Cmd)) (n : Nat) : Wire.Procedure :=
  { name, inputs, outputs := [], throws := none, requires := [], entry := false,
    source := at_ n, modifies := m,
    body := body.map fun cmds => { entry := "b0", handlers := [], blocks := [blk "b0" cmds (.finish (at_ n))] } }

/-- Procedures with a `modifies` clause that allocate, write a field, and call a procedure
without a clause: a clause frames globals only, so the heap stays open and none is refused. -/
meta def modifiesProgram : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := .int }] }],
    constrained := [], globals := [{ name := "g", ty := .int, init := none, source := at_ 79 }],
    procedures := [
      modProc "alloc" [] (some []) (some [.init "x" (.named "Box") none (at_ 81), .new "x" "Box" (at_ 82)]) 80,
      modProc "wr" [{ name := "b", ty := .named "Box" }] (some ["g"])
        (some [.writeField (.var "b") "Box" "v" (.int 1) (at_ 84), .set "g" (some (.int 3)) (at_ 85)]) 83,
      modProc "ext" [] none none 86,
      modProc "callsExt" [] (some ["g"]) (some [.call [] "ext" [] (at_ 88)]) 87] }

/--
info: Core type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckBoth modifiesProgram

/-! On every route, the program that `CopyAssignedInputs`, the pass before the last
(`LowerOld.inputsPass`), receives satisfies
`copyNamesFree`, the premise of its correctness theorem, though `LowerGlobals` has made the heap
`$heap` a parameter of `wr` on the monolithic route: `$heap` is no input that `wr` assigns. -/

#guard [Cortex.HeapRoute.monolithic, .perField, .heapApi].all fun r =>
  let ps := Cortex.Cleanup.pass :: Cortex.routeLoweringPasses r
  ps.dropLast.getLast?.map (·.name) == some "CopyAssignedInputs" &&
  match Cortex.wireToCortex modifiesProgram with
  | .ok m => match Cortex.runPasses ps.dropLast.dropLast (.unordered m) with
    | .ok q => Cortex.CopyAssignedInputs.copyNamesFree q.ctx
    | .error _ => false
  | .error _ => false

/-- A procedure named like the field constant `Box.v` of the field `v` of `Box`, called by a
procedure that writes that field: the translation renames the procedure (`renameApiNames`), as
every route refuses the heap API's names (`ExposeRef.apiNamesPass`), so both routes accept the
program. -/
meta def fieldNamedProc : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := .int }] }],
    constrained := [],
    procedures := [
      modProc "Box.v" [] none (some []) 90,
      modProc "user" [{ name := "b", ty := .named "Box" }] none
        (some [.writeField (.var "b") "Box" "v" (.int 1) (at_ 92), .call [] "Box.v" [] (at_ 93)])
        91] }

/--
info: Core type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckBoth fieldNamedProc

/-- The postcondition `Null >= 0`, over a parameter `Null`. -/
meta def nullPost : Wire.Postcondition :=
  { label := "e", cond := .op "Int.Ge" [.var "Null", .int 0], summary := none, source := at_ 97 }

/-- Variables named like names of the route over the heap API: a parameter `Box.v`, like the field
constant of the field `v` of `Box`, and a local `Box$Tag`, like the tag constant of `Box`, besides
a parameter `Null`, which a postcondition reads. The translation renames `Box.v` and `Box$Tag`
(`renameApiNames`), as every route refuses the heap API's names (`ExposeRef.apiNamesPass`), so
both routes accept the program. -/
meta def varNamedProcs : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := .int }] }],
    constrained := [],
    procedures := [
      { modProc "p" [{ name := "Null", ty := .int }, { name := "Box.v", ty := .int }] none
          (some [.init "Box$Tag" .int (some (.var "Null")) (at_ 95),
            .assert "a" (.op "Int.Ge" [.var "Box$Tag", .var "Box.v"]) none (at_ 96)]) 94 with
        ensures := [nullPost] }] }

/--
info: Core type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckBoth varNamedProcs

/-! The renamings of `fieldNamedProc` and `varNamedProcs`, and the checks of `apiRenamingOk`: the
renamed program declares and uses no name of the heap API (`ExposeRef.refuseApiNames`), which the
program before the renaming does, and the new names are pairwise distinct and no name of the
program. -/

#guard (Cortex.TestCortex.wireUnrenamed fieldNamedProc).toOption.map
  Cortex.TestCortex.apiRenamings == some ([("Box.v", "Box.v_1")], true)
#guard (Cortex.TestCortex.wireUnrenamed varNamedProcs).toOption.map
  Cortex.TestCortex.apiRenamings == some ([("Box.v", "Box.v_1"), ("Box$Tag", "Box$Tag_1")], true)
#guard [fieldNamedProc, varNamedProcs].all fun p =>
  match Cortex.TestCortex.wireUnrenamed p with
  | .ok m => (Cortex.ExposeRef.refuseApiNames m matches .error _)
  | .error _ => false


/-- A method `Tag` of a class `C` and of its subclass `D`, called virtually: its implementations
`C$Tag` and `D$Tag` are named like the tag constants of `C` and `D`. The translation renames the
method, the implementations with it (`apiMethodRenaming`), so the virtual call still dispatches to
`D$Tag_1` and the assertion `r >= 8` holds. -/
meta def methodTag : Wire.Program :=
  let impl (c : String) (r : Int) (n : Nat) : Wire.Procedure :=
    { name := s!"{c}$Tag", inputs := [{ name := "this", ty := .named c }],
      outputs := [{ name := "r", ty := .int }], throws := none, requires := [], entry := false,
      source := at_ n,
      body := some { entry := "b0", handlers := [], blocks := [
        blk "b0" [.set "r" (some (.int r)) (at_ n)] (.finish (at_ n))] } }
  { composites := [{ name := "C", extending := [], fields := [] },
                   { name := "D", extending := ["C"], fields := [] }],
    constrained := [],
    procedures := [impl "C" 7 103, impl "D" 8 104,
      proc "main" (at_ 105) [.init "o" (.named "C") none (at_ 106), .new "o" "D" (at_ 106),
        .init "r" .int none (at_ 107), .virtualCall ["r"] "C" "Tag" [.var "o"] (at_ 107),
        .assert "eight" (.op "Int.Ge" [.var "r", .int 8]) none (at_ 108)]] }

/--
info: Core type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckBoth methodTag

#guard_msgs in
#eval interpret methodTag

#guard (Cortex.TestCortex.wireUnrenamed methodTag).toOption.map
  Cortex.TestCortex.apiRenamings ==
    some ([("C$Tag", "C$Tag_1"), ("D$Tag", "D$Tag_1")], true)
#guard (Cortex.wireToCortex methodTag).toOption.map (·.dispatchTargets "C" "Tag_1") ==
  some [("D", "D$Tag_1")]

/-- A class `Foo$Tag`, named like the tag constant of the class `Foo`. The translation renames the
class (`apiTypeRenaming`), so both routes accept the program. -/
meta def fooTag : Wire.Program :=
  { composites := [{ name := "Foo", extending := [], fields := [] },
                   { name := "Foo$Tag", extending := [], fields := [{ name := "v", ty := .int }] }],
    constrained := [],
    procedures := [proc "main" (at_ 109) [.init "o" (.named "Foo$Tag") none (at_ 110),
      .new "o" "Foo$Tag" (at_ 110), .writeField (.var "o") "Foo$Tag" "v" (.int 1) (at_ 111)]] }

/--
info: Core type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckBoth fooTag

#guard (Cortex.TestCortex.wireUnrenamed fooTag).toOption.map
  Cortex.TestCortex.apiRenamings == some ([("Foo$Tag", "Foo$Tag_1")], true)
#guard [methodTag, fooTag].all fun p =>
  match Cortex.TestCortex.wireUnrenamed p with
  | .ok m => (Cortex.ExposeRef.refuseApiNames m matches .error _)
  | .error _ => false

/-- A field named `a.b`, which every route to Core refuses (`HeapExplicit.fieldsDotFree`): the
translation renames it to `a_b` (`renameDottedFields`), so both routes accept the program, and the
interpreter runs it under its own names. -/
meta def dotField : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "a.b", ty := .int }] }],
    constrained := [],
    procedures := [proc "main" (at_ 112) [.init "o" (.named "Box") none (at_ 113),
      .new "o" "Box" (at_ 113), .writeField (.var "o") "Box" "a.b" (.int 1) (at_ 114),
      .init "r" .int none (at_ 115), .readField "r" (.var "o") "Box" "a.b" (at_ 115),
      .assert "one" (.eq (.var "r") (.int 1)) none (at_ 116)]] }

/--
info: Core type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckBoth dotField

#guard_msgs in
#eval interpret dotField

#guard (Cortex.TestCortex.wireUnrenamed dotField).toOption.map
  Cortex.TestCortex.apiRenamings == some ([("a.b", "a_b")], true)

/-- An entry procedure `Heap`, named like the heap API's type, whose assertion fails. The
interpreter runs the program under its own names (`wireToCortexForRun`), so it reports the failed
entry as `Heap`, while the routes to Core rename it. -/
meta def heapEntry : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [proc "Heap" (at_ 117) [.init "x" .int (some (.int 1)) (at_ 118),
      .assert "two" (.eq (.var "x") (.int 2)) none (at_ 119)]] }

#guard (Cortex.interpretWire heapEntry 1000).toOption.map (·.failed) == some #["Heap"]
#guard (Cortex.wireToCortex heapEntry).toOption.map (·.procedures.map (·.name)) ==
  some ["Heap_1"]

/-- A class `Heap`, named like the heap API's type, and a class `Heap$Node` that overrides the
method `get` of `Base`. The translation renames `Heap` to `Heap_1` and keeps `Heap$Node` and its
method `Heap$Node$get`: a procedure `X$m` is renamed with its longest composite `X`. The virtual
call still dispatches to `Heap$Node$get`, and the assertion `r == 2` holds. -/
meta def innerOfHeap : Wire.Program :=
  let impl (c : String) (r : Int) (n : Nat) : Wire.Procedure :=
    { name := s!"{c}$get", inputs := [{ name := "this", ty := .named c }],
      outputs := [{ name := "r", ty := .int }], throws := none, requires := [], entry := false,
      source := at_ n,
      body := some { entry := "b0", handlers := [], blocks := [
        blk "b0" [.set "r" (some (.int r)) (at_ n)] (.finish (at_ n))] } }
  { composites := [{ name := "Base", extending := [], fields := [] },
                   { name := "Heap", extending := ["Base"], fields := [] },
                   { name := "Heap$Node", extending := ["Base"], fields := [] }],
    constrained := [],
    procedures := [impl "Base" 1 120, impl "Heap$Node" 2 121,
      proc "main" (at_ 122) [.init "o" (.named "Base") none (at_ 123),
        .new "o" "Heap$Node" (at_ 123), .init "r" .int none (at_ 124),
        .virtualCall ["r"] "Base" "get" [.var "o"] (at_ 124),
        .assert "two" (.eq (.var "r") (.int 2)) none (at_ 125)]] }

/--
info: Core type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckBoth innerOfHeap

#guard (Cortex.wireToCortex innerOfHeap).toOption.map (fun m =>
    (m.composites.map (·.name), m.procedures.map (·.name), m.dispatchTargets "Base" "get")) ==
  some (["Base", "Heap_1", "Heap$Node"], ["Base$get", "Heap$Node$get", "main"],
    [("Heap$Node", "Heap$Node$get")])
#guard (Cortex.wireToCortexForRun innerOfHeap).toOption.map (·.dispatchTargets "Base" "get") ==
  some [("Heap$Node", "Heap$Node$get")]
#guard (Cortex.TestCortex.wireUnrenamed innerOfHeap).toOption.map
  Cortex.TestCortex.apiRenamings == some ([("Heap", "Heap_1")], true)

/-- Classes `Base`, `outer` and `outer$Node`, which overrides `Base$get`. `Base$get` ensures
`r == 1` and `outer$Node$get` ensures `r == 2`; `main` calls `get` on a new `outer$Node` and
asserts `r_is_1`, which is false, as the override runs. -/
meta def nestedOverride (outer : String) : Wire.Program :=
  let impl (c : String) (r : Int) (n : Nat) : Wire.Procedure :=
    { name := s!"{c}$get", inputs := [{ name := "this", ty := .named c }],
      outputs := [{ name := "r", ty := .int }], throws := none, requires := [], entry := false,
      source := at_ n,
      ensures := [{ label := s!"returns_{r}", cond := .eq (.var "r") (.int r), summary := none,
                    source := at_ n }],
      body := some { entry := "b0", handlers := [], blocks := [
        blk "b0" [.set "r" (some (.int r)) (at_ n)] (.finish (at_ n))] } }
  { composites := [{ name := "Base", extending := [], fields := [] },
                   { name := outer, extending := ["Base"], fields := [] },
                   { name := s!"{outer}$Node", extending := ["Base"], fields := [] }],
    constrained := [],
    procedures := [impl "Base" 1 132, impl s!"{outer}$Node" 2 133,
      proc "main" (at_ 134) [.init "o" (.named "Base") none (at_ 135),
        .new "o" s!"{outer}$Node" (at_ 135), .init "r" .int none (at_ 136),
        .virtualCall ["r"] "Base" "get" [.var "o"] (at_ 136),
        .assert "r_is_1" (.eq (.var "r") (.int 1)) none (at_ 137)]] }

/-- The outcome of the assertion `r_is_1` of `main` on each route to Core. -/
meta def rIs1OnRoutes (p : Wire.Program) : IO Unit := do
  for route in [HeapRoute.monolithic, .perField, .heapApi] do
    match ← verifyWireProgram p Core.VerifyOptions.quiet route with
    | .ok rs =>
      for r in rs do
        if r.obligation.label == "r_is_1" then IO.println s!"{repr route}: {r.formatOutcome}"
    | .error e => IO.println e

-- The false assertion is not verified on any route, with the outer class `Heap` renamed to
-- `Heap_1` as with an outer class `Outer` that keeps its name. When the renaming moved
-- `Heap$Node$get` to `Heap_1$Node$get`, the call ran `Base$get` and every route verified it.
/--
info: Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
-/
#guard_msgs in
#eval rIs1OnRoutes (nestedOverride "Heap")

/--
info: Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
-/
#guard_msgs in
#eval rIs1OnRoutes (nestedOverride "Outer")

/-- Classes `classes` (each with the composites it extends) and constrained types `types` over
`int`. `base$method` ensures `r == 1` and `sub$method` ensures `r == 2`; `main` calls `method`
of `base` on a new `sub` and asserts `r_is_1`, which is false, as the override runs. -/
meta def dispatchProg (classes : List (String × List String)) (types : List String)
    (base sub method : String) : Wire.Program :=
  let impl (c : String) (r : Int) (n : Nat) : Wire.Procedure :=
    { name := s!"{c}${method}", inputs := [{ name := "this", ty := .named c }],
      outputs := [{ name := "r", ty := .int }], throws := none, requires := [], entry := false,
      source := at_ n,
      ensures := [{ label := s!"returns_{r}", cond := .eq (.var "r") (.int r), summary := none,
                    source := at_ n }],
      body := some { entry := "b0", handlers := [], blocks := [
        blk "b0" [.set "r" (some (.int r)) (at_ n)] (.finish (at_ n))] } }
  { composites := classes.map fun (c, ext) => { name := c, extending := ext, fields := [] },
    constrained := types.map fun t =>
      { name := t, base := .int, binder := "x", constraint := .bool true,
        witness := some (.int 0) },
    procedures := [impl base 1 250, impl sub 2 251,
      proc "main" (at_ 252) [.init "o" (.named base) none (at_ 253),
        .new "o" sub (at_ 253), .init "r" .int none (at_ 254),
        .virtualCall ["r"] base method [.var "o"] (at_ 254),
        .assert "r_is_1" (.eq (.var "r") (.int 1)) none (at_ 255)]] }

/-! A procedure name `A$B$c` reads both as the method `B$c` of a composite `A` and as the method
`c` of a composite `A$B`. The renaming gives it the new name of the reading that dispatch uses (a
virtual call names the method and the composite or one of its ancestors), and refuses the program
when two such readings would give it different names. Each program below keeps its dispatch
(`apiRenamingOk`), and its false assertion `r_is_1` is not verified on any route. -/

/-- Shape 1: the class `outer` renamed, which overrides `Node$val` of `Root`, next to a class or a
constrained type `outer$Node`. -/
meta def overrideNextToType (outer : String) (asClass : Bool) : Wire.Program :=
  dispatchProg
    ([("Root", []), (outer, ["Root"])] ++ if asClass then [(s!"{outer}$Node", [])] else [])
    (if asClass then [] else [s!"{outer}$Node"]) "Root" outer "Node$val"

/-- Shape 2: the class `Foo`, kept, which overrides `Tag$get` of `Root`, next to a class `Foo$Tag`,
renamed as it is named like the tag constant of `Foo`. -/
meta def fooOverridesTagGet : Wire.Program :=
  dispatchProg [("Root", []), ("Foo", ["Root"]), ("Foo$Tag", [])] [] "Root" "Foo" "Tag$get"

/-- Shape 3: classes `X` and `X$Y`, `X` overriding the method `Y$Tag` of `Root`: the procedure
`X$Y$Tag` is named like the tag constant of `X$Y`, and the method `Y$Tag` is renamed. -/
meta def overrideNamedLikeTag : Wire.Program :=
  dispatchProg [("Root", []), ("X", ["Root"]), ("X$Y", [])] [] "Root" "X" "Y$Tag"

/-- Shape 5: the class `Ref`, renamed, which overrides `A$B$get` of `Root`, next to a class
`inner`. -/
meta def refOverride (inner : String) : Wire.Program :=
  dispatchProg [("Root", []), ("Ref", ["Root"]), (inner, [])] [] "Root" "Ref" "A$B$get"

/-- Shape 4: the class `Heap`, renamed, which overrides `Box$get` of `Root`, next to a
constrained type `Heap$Box`, which has no methods. -/
meta def heapBoxWire : Wire.Program :=
  dispatchProg [("Root", []), ("Heap", ["Root"])] ["Heap$Box"] "Root" "Heap" "Box$get"

/-- The renamed class `Heap` next to a class `Heap$Leaf` that overrides `val` of `Root`. -/
meta def heapLeaf : Wire.Program :=
  dispatchProg [("Root", []), ("Heap", ["Root"]), ("Heap$Leaf", ["Root"])] []
    "Root" "Heap$Leaf" "val"

/-- The programs of shapes 1 to 5 and `heapLeaf`. -/
meta def readingPrograms : List Wire.Program :=
  [overrideNextToType "Heap" true, overrideNextToType "Heap" false,
   overrideNextToType "Tag" true, overrideNextToType "Tag" false, fooOverridesTagGet,
   overrideNamedLikeTag, refOverride "Ref$A", refOverride "Ref$A$B", heapBoxWire, heapLeaf]

/-- The renamings of `p` and the checks of `apiRenamingOk` (`apiRenamings`), and the procedures
after the renaming. -/
meta def printRenamings (p : Wire.Program) : IO Unit :=
  match Cortex.TestCortex.wireUnrenamed p, Cortex.wireToCortex p with
  | .ok m, .ok r => IO.println s!"{Cortex.TestCortex.apiRenamings m} {r.procedures.map (·.name)}"
  | .error e, _ | _, .error e => IO.println e

-- Each program fails `r_is_1` in the interpreter, which runs it under its own names.
#guard readingPrograms.all fun p =>
  (Cortex.interpretWire p 1000).toOption.map (·.failed) == some #["main"]

/--
info: ([(Heap, Heap_1)], true) [Root$Node$val, Heap_1$Node$val, main]
([(Heap, Heap_1)], true) [Root$Node$val, Heap_1$Node$val, main]
([(Tag, Tag_1)], true) [Root$Node$val, Tag_1$Node$val, main]
([(Tag, Tag_1)], true) [Root$Node$val, Tag_1$Node$val, main]
([(Foo$Tag, Foo$Tag_1)], true) [Root$Tag$get, Foo$Tag$get, main]
([(Root$Y$Tag, Root$Y$Tag_1), (X$Y$Tag, X$Y$Tag_1)], true) [Root$Y$Tag_1, X$Y$Tag_1, main]
([(Ref, Ref_1)], true) [Root$A$B$get, Ref_1$A$B$get, main]
([(Ref, Ref_1)], true) [Root$A$B$get, Ref_1$A$B$get, main]
([(Heap, Heap_1)], true) [Root$Box$get, Heap_1$Box$get, main]
([(Heap, Heap_1)], true) [Root$val, Heap$Leaf$val, main]
-/
#guard_msgs in
#eval readingPrograms.forM printRenamings

/--
info: Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
Cortex.HeapRoute.monolithic: ❓ unknown
Cortex.HeapRoute.perField: ❓ unknown
Cortex.HeapRoute.heapApi: ❓ unknown
-/
#guard_msgs in
#eval readingPrograms.forM rIs1OnRoutes

/-- `heapBoxWire` with `Heap$Box` of each kind: constrained, opaque or a datatype. -/
meta def heapBox (kind : Nat) : Option UnorderedProgram :=
  let p := if kind == 0 then heapBoxWire else
    dispatchProg [("Root", []), ("Heap", ["Root"])] [] "Root" "Heap" "Box$get"
  (Cortex.TestCortex.wireUnrenamed p).toOption.map fun m =>
    if kind == 1 then { m with opaqueTypes := [{ name := "Heap$Box", params := [] }] }
    else if kind == 2 then
      let c : Lambda.LConstr Unit := { name := ⟨"Heap$Box.mk", ()⟩, args := [] }
      { m with datatypes := [{ name := "Heap$Box", typeArgs := [], constrs := [c],
                               constrs_ne := rfl }] }
    else m

#guard [0, 1, 2].all fun k => (heapBox k).map (fun m =>
  (Cortex.TestCortex.apiRenamings m, (Cortex.renameApiNames m).toOption.map fun r =>
    (r.procedures.map (·.name), r.dispatchTargets "Root" "Box$get"))) ==
  some (([("Heap", "Heap_1")], true),
    some (["Root$Box$get", "Heap_1$Box$get", "main"], [("Heap_1", "Heap_1$Box$get")]))

/-- Shape 1 with both readings of `Heap$Node$val` used by dispatch: the class `Heap$Node` extends
`Node`, and `main` also calls `val` of `Node`. The renaming of `Heap` would name the procedure
`Heap_1$Node$val` as the method `Node$val` of `Heap`, and keep `Heap$Node$val` as the method `val`
of `Heap$Node`: the program is refused. -/
meta def twoReadings : Wire.Program :=
  let p := dispatchProg [("Root", []), ("Heap", ["Root"]), ("Node", []), ("Heap$Node", ["Node"])]
    [] "Root" "Heap" "Node$val"
  { p with procedures := p.procedures.map fun q =>
    if q.name != "main" then q else
    { q with body := q.body.map fun b => { b with blocks := b.blocks.map fun blk =>
      { blk with cmds := blk.cmds ++ [.init "n" (.named "Node") none (at_ 256),
        .new "n" "Heap$Node" (at_ 256), .init "s" .int none (at_ 257),
        .virtualCall ["s"] "Node" "val" [.var "n"] (at_ 257)] } } } }

#guard (Cortex.TestCortex.wireUnrenamed twoReadings).toOption.map
  Cortex.TestCortex.apiRenamingError == some (some ("cannot rename the names of the heap API: " ++
    "the procedure 'Heap$Node$val' implements both the method 'Node$val' of 'Heap' and the " ++
    "method 'val' of 'Heap$Node', which need the different new names 'Heap_1$Node$val' and " ++
    "'Heap$Node$val'; rename the procedure or one of the two types"))

/--
info: invalid Cortex program: cannot rename the names of the heap API: the procedure 'Heap$Node$val' implements both the method 'Node$val' of 'Heap' and the method 'val' of 'Heap$Node', which need the different new names 'Heap_1$Node$val' and 'Heap$Node$val'; rename the procedure or one of the two types
invalid Cortex program: cannot rename the names of the heap API: the procedure 'Heap$Node$val' implements both the method 'Node$val' of 'Heap' and the method 'val' of 'Heap$Node', which need the different new names 'Heap_1$Node$val' and 'Heap$Node$val'; rename the procedure or one of the two types
invalid Cortex program: cannot rename the names of the heap API: the procedure 'Heap$Node$val' implements both the method 'Node$val' of 'Heap' and the method 'val' of 'Heap$Node', which need the different new names 'Heap_1$Node$val' and 'Heap$Node$val'; rename the procedure or one of the two types
-/
#guard_msgs in
#eval rIs1OnRoutes twoReadings

/-- The Core program of `p` on the route over the heap API, printed. -/
meta def heapApiCore (p : Wire.Program) : String :=
  match Cortex.wireToCortex p >>= Cortex.toCoreProgramHeapApi with
  | .ok c => toString (Cortex.formatHeapApi c)
  | .error e => e

/-- An array of `int`, tested against its own type and against the class `Object` it extends
(`arrayParents`). On the route over the heap API `ExposeRef` lowers the tests over the program's
array types, before they are dropped (`dropArrayTypesToRef`): each test reads the array's tag. -/
meta def arrayTests : Wire.Program :=
  { composites := [{ name := "Object", extending := [], fields := [] }],
    arrayParents := ["Object"], constrained := [],
    procedures := [proc "main" (at_ 126) [.init "a" (.array .int) none (at_ 127),
      .newArray "a" .int (.int 2) (at_ 127), .init "ok" .bool none (at_ 128),
      .instanceOf "ok" (.var "a") (.array .int) (at_ 128),
      .assert "array" (.var "ok") none (at_ 129),
      .instanceOf "ok" (.var "a") (.named "Object") (at_ 130),
      .assert "object" (.var "ok") none (at_ 131)]] }

/-- info: Core type checking succeeded. -/
#guard_msgs in
#eval typeCheckHeapApi arrayTests

#guard_msgs in
#eval interpret arrayTests

#guard (heapApiCore arrayTests).contains
  "ok := !(a == |Ref.null|) && |Ref.tag|(a) == |Array$Tag$c\\\\i\\\\n\\\\t.)|;"
#guard (heapApiCore arrayTests).contains <| "ok := !(a == |Ref.null|) && (|Ref.tag|(a) == " ++
  "Object$Tag || |Ref.tag|(a) == |Array$Tag$c\\\\i\\\\n\\\\t.)|);"

/-- A parameter `Null` of `p` and a local `Null$user` of `q`. Neither is a name of the heap API,
whose null reference is `Ref.null`, so the route over the heap API, which refuses the heap API's
names (`ExposeRef.apiNamesPass`), accepts both unchanged. -/
meta def nullInTwoProcs : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      modProc "p" [{ name := "Null", ty := .int }] none
        (some [.assert "a" (.op "Int.Ge" [.var "Null", .var "Null"]) none (at_ 246)]) 245,
      modProc "q" [] none
        (some [.init "Null$user" .int none (at_ 248),
          .assume "h" (.eq (.var "Null$user") (.int 1)) (at_ 248),
          .assert "b" (.eq (.var "Null$user") (.int 1)) none (at_ 249)]) 247] }

/--
info: Core type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckBoth nullInTwoProcs

/-- A procedure named like the Core axiom `Heap.allocated_axiom_0` that `ToCore` emits for the
heap API's `Heap.allocated`, called by a procedure that allocates. `ToCore` names the axiom
`Heap.allocated_axiom_0_1` instead, so the two declarations do not collide. -/
meta def axiomNamedProc : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := .int }] }],
    constrained := [],
    procedures := [
      modProc "Heap.allocated_axiom_0" [] none (some []) 98,
      modProc "user" [] none
        (some [.init "b" (.named "Box") none (at_ 100), .new "b" "Box" (at_ 101),
          .call [] "Heap.allocated_axiom_0" [] (at_ 102)]) 99] }

/--
info: Core type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheckBoth axiomNamedProc

/-- The label and outcome of each obligation of the Core program that the wire program `p`
lowers to on the route over the heap API, verified by symbolic execution with the route's options
(`Cortex.heapApiVerifyOptions`), and the assumptions
`allocated` of its global initialization. -/
meta def verifyHeapApi (p : Wire.Program) : IO Unit := do
  let m ← IO.ofExcept ((wireToCortex p).mapError (s!"invalid Cortex program: {·}"))
  let core ← IO.ofExcept ((Cortex.toCoreProgramHeapApi m).mapError
    (s!"Cortex lowering failed: {·}"))
  let opts := Cortex.heapApiVerifyOptions
    { Core.VerifyOptions.quiet with vcgen := .symexec .default }
  let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
  for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

/-- A global `gb` of a class type without an initial value, and an entry that allocates `x`
and asserts that `x` is not `gb`. -/
meta def globalRef (global : Bool) : Wire.Program :=
  let init : List Cmd := if global then [] else [.init "gb" (.named "Box") none (at_ 104)]
  let gb : Global := { name := "gb", ty := .named "Box", init := none, source := at_ 103 }
  { composites := [{ name := "Box", extending := [], fields := [] }],
    constrained := [],
    globals := if global then [gb] else [],
    procedures := [
      modProc "use" [{ name := "b", ty := .named "Box" }] none (some []) 105,
      { modProc "main" [] none (some (init ++ [.init "x" (.named "Box") none (at_ 107),
          .new "x" "Box" (at_ 108),
          .assert "fresh" (.op "Bool.Not" [.eq (.var "x") (.var "gb")]) none (at_ 109),
          .call [] "use" [.var "gb"] (at_ 110)])) 106 with entry := true }] }

-- On the route over the heap API, `gb`, declared without a value, holds an arbitrary object of
-- `Box`, which the constraint of `Box` assumes allocated in the heap: the entry heap for the
-- global, the heap before the `new` for the local. So the fresh `x` is not `gb` in both forms.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
fresh: ✅ pass
Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
fresh: ✅ pass
-/
#guard_msgs in
#eval do verifyHeapApi (globalRef true); verifyHeapApi (globalRef false)

/-- The calls of `op` in the Core program of `p` on each route. -/
meta def opCalls (p : Wire.Program) : IO Unit :=
  match Cortex.wireToCortex p with
  | .error e => IO.println s!"invalid Cortex program: {e}"
  | .ok m => for (route, core) in [("default", Cortex.toCoreProgram m),
      ("heap API", Cortex.toCoreProgramHeapApi m)] do
    match core with
    | .error e => IO.println s!"{route}: lowering failed: {e}"
    | .ok core =>
      let calls := (toString (Std.format core)).splitOn "\n" |>.filter fun l =>
        (l.splitOn "call op(").length > 1
      IO.println s!"{route}: {calls.map fun l => l.trimAscii.toString}"

/-- An abstract procedure that modifies nothing may still write the heap: each route passes it
the heap in and out, so a caller does not keep what it knew of the heap. -/
meta def heapOpenProgram : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := .int }] }],
    constrained := [],
    procedures := [
      modProc "op" [{ name := "b", ty := .named "Box" }] (some []) none 90,
      modProc "caller" [{ name := "c", ty := .named "Box" }] none
        (some [.writeField (.var "c") "Box" "v" (.int 1) (at_ 92),
               .call [] "op" [.var "c"] (at_ 93)]) 91] }

/--
info: default: [call op(c, inout $heap);]
heap API: [call op(c, inout $heap);]
-/
#guard_msgs in
#eval opCalls heapOpenProgram
meta def preludeDatatypes (p : Wire.Program) : List String :=
  match p.toCortexWithPreludes with
  | .ok m => m.datatypes.map (·.name)
  | .error e => [s!"error: {e}"]

/-- info: [] -/
#guard_msgs in
#eval preludeDatatypes preludeProgram

meta def obj : String := "java.lang.Object"

meta def nullable : Ty := .named "NullableRef"

meta def notNull (x : String) (n : Nat) : Cmd :=
  .assert s!"null_check_{n}" (.op "isNonNull" [.var x]) (some "the reference is not null") (at_ n)

meta def nullableProgram : Wire.Program :=
  { composites := [{ name := obj, extending := [], fields := [] },
                   { name := "C", extending := [obj], fields := [{ name := "next", ty := nullable }] }],
    constrained := [], preludes := ["java"],
    procedures := [
      { name := "nulls", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 110,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" nullable (some (.op "Null" [])) (at_ 111),
                    .assert "isNull" (.op "isNull" [.var "x"]) none (at_ 112),
                    .init "t" (.named "C") none (at_ 113), .new "t" "C" (at_ 113),
                    .set "x" (some (.op "NonNull" [.var "t"])) (at_ 114),
                    notNull "x" 115,
                    .init "y" (.named obj) none (at_ 116),
                    .set "y" (some (.op "NullableRef..value!" [.var "x"])) (at_ 116),
                    .assert "same" (.eq (.var "y") (.var "t")) none (at_ 117),
                    .readField "x" (.op "NullableRef..value!" [.var "x"]) "C" "next" (at_ 118),
                    notNull "x" 119] (.finish (at_ 120))] } }] }

/--
info: 119: the reference is not null does not hold
-/
#guard_msgs in
#eval interpret nullableProgram

/-- info: ["NullableRef"] -/
#guard_msgs in
#eval preludeDatatypes nullableProgram

meta def failedCheckProgram : Wire.Program :=
  { composites := [{ name := obj, extending := [], fields := [] }],
    constrained := [], preludes := ["java"],
    procedures := [
      { name := "unwrapNull", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 130,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" nullable (some (.op "Null" [])) (at_ 131),
                    notNull "x" 132,
                    .init "y" (.named obj) none (at_ 133),
                    .set "y" (some (.op "NullableRef..value!" [.var "x"])) (at_ 133)] (.finish (at_ 134))] } }] }

/--
info: 132: the reference is not null does not hold
133: the interpreter fails here: an expression did not evaluate
-/
#guard_msgs in
#eval interpret failedCheckProgram

meta def nullableGlobalProgram : Wire.Program :=
  { composites := [{ name := obj, extending := [], fields := [] }],
    constrained := [], preludes := ["java"],
    globals := [{ name := "A:o", ty := nullable, init := some (.op "Null" []), source := at_ 140 }],
    procedures := [
      { name := "A:<clinit>", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 141,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "A:o" (some (.op "Null" [])) (at_ 142),
                    .assert "isNull" (.op "isNull" [.var "A:o"]) none (at_ 143)] (.finish (at_ 144))] } }] }

#guard_msgs in
#eval interpret nullableGlobalProgram

/-- info: ["NullableRef"] -/
#guard_msgs in
#eval preludeDatatypes nullableGlobalProgram

meta def nullableArrayProgram : Wire.Program :=
  { composites := [{ name := obj, extending := [], fields := [] }],
    constrained := [], preludes := ["java"],
    procedures := [
      { name := "nullableArray", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 150,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "a" (.array nullable) none (at_ 151), .newArray "a" nullable (.int 2) (at_ 151),
                    .init "n" .int none (at_ 152), .arrayLength "n" (.var "a") (at_ 152),
                    .assert "length" (.eq (.var "n") (.int 2)) none (at_ 153)] (.finish (at_ 154))] } }] }

/-- info: ["NullableRef"] -/
#guard_msgs in
#eval preludeDatatypes nullableArrayProgram

#guard_msgs in
#eval interpret nullableArrayProgram

-- On the route over the heap API, a new array of `NullableRef` takes the tag of the arrays of
-- `NullableRef`, the one the vocabulary declares (`LowerCompositesRef.heapApiVocab`).
/-- info: Core type checking succeeded. -/
#guard_msgs in
#eval typeCheckHeapApi nullableArrayProgram

/-- Type-check `p` as a Cortex program, without lowering it to Core. Print which step rejected
`p`, or that the type check passed. -/
meta def cortexTypeCheck (p : Wire.Program) : IO Unit :=
  match Cortex.typeCheckWire p with
  | .error e => IO.println e
  | .ok () => IO.println "Cortex type checking succeeded."

/--
info: Cortex type checking succeeded.
-/
#guard_msgs in
#eval cortexTypeCheck program

/--
info: Cortex type checking failed: procedure branchOnInt: expression 1 has type int, expected bool: Impossible to unify int with bool.
-/
#guard_msgs in
#eval cortexTypeCheck branchesOnInt

/--
info: invalid Cortex program: 'caller': call to 'add' passes 1 arguments, but it takes 2
-/
#guard_msgs in
#eval cortexTypeCheck (arityCaller ["z"] [.int 1])

/-- A program asserting that the string literal `s` is not empty. -/
meta def stringLiteral (s : String) : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "str", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 300,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "s" .string (some (.str s)) (at_ 301),
                    .assert "nonEmpty" (.op "Bool.Not" [.eq (.var "s") (.str "")]) none (at_ 302)]
            (.finish (at_ 303))] } }] }

/-! A `str` is a Core string, an SMT-LIB string: one with a code point at or above
U+30000 is refused, while one below it, U+2FFFF included, is translated. -/

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (stringLiteral ("a" ++ String.singleton (Char.ofNat 0x2FFFF)))

/--
info: invalid Cortex program: the string literal "a𰀀" has a code point at or above U+30000, which Core's strings (SMT-LIB strings) do not hold
-/
#guard_msgs in
#eval typeCheck (stringLiteral ("a" ++ String.singleton (Char.ofNat 0x30000)))

/-- A procedure `noop` of `Box` with the body `body` (`none` for no body) and the clause `m`, and
an entry that allocates `x`, calls `noop x`, allocates `y` and asserts that `x` is not `y`. -/
meta def allocAcrossCall (m : Option (List String)) (body : Option (List Cmd)) : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := .int }] }],
    constrained := [],
    procedures := [
      modProc "noop" [{ name := "b", ty := .named "Box" }] m body 111,
      { modProc "main" [] none (some [.init "x" (.named "Box") none (at_ 113),
          .new "x" "Box" (at_ 114), .call [] "noop" [.var "x"] (at_ 115),
          .init "y" (.named "Box") none (at_ 116), .new "y" "Box" (at_ 117),
          .assert "distinct" (.op "Bool.Not" [.eq (.var "x") (.var "y")]) none (at_ 118)]) 112
        with entry := true }] }

/-- The outcome of each obligation of the Core program of `p` on the default route, verified
by symbolic execution, with the body of `noop` opaque when `isOpaque` holds, each printed after
the case `case`. -/
meta def verifyNoop (case : String) (p : Wire.Program) (isOpaque : Bool) : IO Unit := do
  let m ← IO.ofExcept ((wireToCortex p).mapError (s!"invalid Cortex program: {·}"))
  let m := { m with procedures := m.procedures.map fun pr =>
    if pr.name == "noop" then { pr with body := pr.body.map fun b => { b with isOpaque } }
    else pr }
  let core ← IO.ofExcept ((toCoreProgram m).mapError (s!"Cortex lowering failed: {·}"))
  let opts := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
  let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
  for r in rs do IO.println s!"{case}: {r.obligation.label}: {r.formatOutcome}"

-- A call of an abstract `noop` (opaque, or without a body) havocs the heap and keeps what was
-- allocated before it, as does a call of a transparent one, so `y` is fresh after the call.
/--
info: opaque, no modifies clause: distinct: ✅ pass
transparent, no modifies clause: distinct: ✅ pass
bodiless, no modifies clause: distinct: ✅ pass
opaque, empty modifies clause: distinct: ✅ pass
transparent, empty modifies clause: distinct: ✅ pass
bodiless, empty modifies clause: distinct: ✅ pass
-/
#guard_msgs in
#eval do
  for (m, ms) in [(none, "no modifies clause"), (some [], "empty modifies clause")] do
    verifyNoop s!"opaque, {ms}" (allocAcrossCall m (some [])) true
    verifyNoop s!"transparent, {ms}" (allocAcrossCall m (some [])) false
    verifyNoop s!"bodiless, {ms}" (allocAcrossCall m none) false

-- The route over the heap API turns on cvc5's model-based quantifier instantiation for an
-- executable named `cvc5`, under a path too, and not for z3.
/-- The solver options `heapApiVerifyOptions` gives with the solver `s`. -/
meta def heapApiSolverOptions (s : String) : Array (String × String) :=
  (heapApiVerifyOptions { Core.VerifyOptions.quiet with solver := s }).solverOptions

#guard heapApiSolverOptions "cvc5" == #[("mbqi", "true")]
#guard heapApiSolverOptions "/some/path/cvc5" == #[("mbqi", "true")]
#guard heapApiSolverOptions "z3" == #[]
/-! ## Reserved names and early static checks

Every route to Core first runs `reservedNamesPass`: it refuses a name with a prefix that the
lowering generates, and a program that fails one of the static facts the lowering reads. Each
refusal below has an accepted counterpart. The programs read the variables they declare, so
that the cleanup, which runs first, keeps them. -/

/-- `p` converted to Cortex, edited by `f`, and lowered to Core: the refusal, or that the lowering
succeeded. -/
meta def lowerEdited (p : Wire.Program) (f : UnorderedProgram → UnorderedProgram) : IO Unit :=
  match wireToCortex p with
  | .error e => IO.println s!"invalid Cortex program: {e}"
  | .ok m => match Cortex.toCoreProgram (f m) with
    | .error e => IO.println s!"Cortex lowering failed: {e}"
    | .ok _ => IO.println "Cortex lowering succeeded."

/-- The assertion `x >= x`, which reads `x`. -/
meta def readsVar (x : String) (n : Nat) : Cmd :=
  .assert "r" (.op "Int.Ge" [.var x, .var x]) none (at_ n)

/-- The entry `main(x : int)`, which asserts `x >= x`. -/
meta def inputNamed (x : String) : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "main", inputs := [{ name := x, ty := .int }], outputs := [], throws := none,
        requires := [], entry := true, source := at_ 400,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [readsVar x 401] (.finish (at_ 402))] } }] }

/--
info: Cortex lowering failed: ReservedNames: the program names '$callResult0': names starting with '$callResult' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval typeCheck (inputNamed "$callResult0")

-- The temporaries of the Laurel front end (`$cN`) are not reserved.
/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (inputNamed "$c0")

/-- `main` jumps from the block `l` to the block `$catch$0`, labels of the form the Laurel
front end gives. -/
meta def labelled (l : String) : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 403,
        body := some { entry := l, handlers := [], blocks := [
          blk l [] (.goto "$catch$0" (at_ 404)),
          blk "$catch$0" [.assert "a" (.bool true) none (at_ 405)] (.finish (at_ 406))] } }] }

/--
info: Cortex lowering failed: ReservedNames: the program names '$exnEntry': names starting with '$exn' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval typeCheck (labelled "$exnEntry")

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (labelled "$catch_dispatch$1")

/-- The constrained type `Pos` of the positive integers. -/
meta def posIntTy : Constrained :=
  { name := "Pos", base := .int, binder := "$v", constraint := .op "Int.Gt" [.var "$v", .int 0],
    witness := some (.int 1) }

/-- A procedure `name(ins)` with an empty body. -/
meta def emptyProc (name : String) (ins : List Param) (n : Nat) : Wire.Procedure :=
  { name, inputs := ins, outputs := [], throws := none, requires := [], entry := false,
    source := at_ n,
    body := some { entry := "b0", handlers := [], blocks := [blk "b0" [] (.finish (at_ n))] } }

/-- A composite `A` with the method `A$m(this : A, x : int)`, a subclass `B` overriding it with
`B$m(this : A, x : t)`, and `main`, which calls `a.m(1)` on an `A`. -/
meta def overrideAt (t : Ty) : Wire.Program :=
  { composites := [{ name := "A", extending := [], fields := [] },
                   { name := "B", extending := ["A"], fields := [] }],
    constrained := [posIntTy],
    procedures := [
      emptyProc "A$m" [{ name := "this", ty := .named "A" }, { name := "x", ty := .int }] 410,
      emptyProc "B$m" [{ name := "this", ty := .named "A" }, { name := "x", ty := t }] 412,
      proc "main" (at_ 414) [.init "a" (.named "A") none (at_ 415), .new "a" "A" (at_ 415),
        .virtualCall [] "A" "m" [.var "a", .int 1] (at_ 416)]] }

/--
info: Cortex lowering failed: ReservedNames: the override 'B$m' of 'A$m' differs from the method in the constrained types of its parameters or in its 'throws' clause
-/
#guard_msgs in
#eval typeCheck (overrideAt (.named "Pos"))

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (overrideAt .int)

/-- The composite `A`, the constrained type `Pos`, the procedure `owner$m(this : Pos)`, and
`main`, which calls the method `m` of `owner` on a `Pos`. -/
meta def virtualOwner (owner : String) : Wire.Program :=
  { composites := [{ name := "A", extending := [], fields := [] }], constrained := [posIntTy],
    procedures := [
      emptyProc s!"{owner}$m" [{ name := "this", ty := .named "Pos" }] 420,
      proc "main" (at_ 422) [.init "p" (.named "Pos") (some (.int 1)) (at_ 423),
        .virtualCall [] owner "m" [.var "p"] (at_ 424)]] }

/--
info: Cortex lowering failed: ReservedNames: a virtual call tests its receiver against the type 'Pos', which is also the name of a constrained type
-/
#guard_msgs in
#eval typeCheck (virtualOwner "Pos")

/-- The composite `c` and an entry that declares and reads a local of its type. -/
meta def compositeNamed (c : String) : Wire.Program :=
  { composites := [{ name := c, extending := [], fields := [] }], constrained := [],
    procedures := [proc "main" (at_ 425) [.init "o" (.named c) none (at_ 426),
      .assert "r" (.eq (.var "o") (.var "o")) none (at_ 427)]] }

/--
info: Cortex lowering failed: ReservedNames: the program declares a type named 'bool', the name of the Boolean type
-/
#guard_msgs in
#eval typeCheck (compositeNamed "bool")

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (compositeNamed "boolean")

/-- `f(x : int)` declares and reads the local `y`, and `main` calls `f(1)`. -/
meta def declaresLocal (y : String) : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "f", inputs := [{ name := "x", ty := .int }], outputs := [], throws := none,
        requires := [], entry := false, source := at_ 430,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init y .int none (at_ 431), readsVar y 432] (.finish (at_ 433))] } },
      proc "main" (at_ 434) [.call [] "f" [.int 1] (at_ 435)]] }

/--
info: Cortex lowering failed: ReservedNames: a body declares its procedure's input 'x'
-/
#guard_msgs in
#eval typeCheck (declaresLocal "x")

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (declaresLocal "y")

/-- `main` declares and reads `x : int` in its entry block, which finishes, and `y : t` in the
block `b1`, which no run reaches. -/
meta def deadDecl (y : String) (t : Ty) : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 440,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" .int none (at_ 441), readsVar "x" 442] (.finish (at_ 442)),
          blk "b1" [.init y t none (at_ 443),
                    .assert "d" (.eq (.var y) (.var y)) none (at_ 444)] (.finish (at_ 444))] } }] }

/--
info: Cortex lowering failed: ReservedNames: a body declares the variable 'x' at two types
-/
#guard_msgs in
#eval typeCheck (deadDecl "x" .bool)

/--
info: Cortex lowering failed: ReservedNames: a body declares the variable 'y' only in blocks its entry does not reach
-/
#guard_msgs in
#eval typeCheck (deadDecl "y" .int)

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (deadDecl "x" .int)

/-- A catch-all handler of the entry block of `main`, which binds `e` and goes to `h`. -/
meta def catchAll : Wire.Handler :=
  { covered := ["b0"], catchType := none, binder := "e", target := "h", source := at_ 446 }

/-- `main` throws in its entry block and declares and reads `z` in the target of the handler
that covers it. -/
meta def handlerDecl : Wire.Program :=
  { composites := [{ name := "Exn", extending := [], fields := [] }], constrained := [],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 445,
        body := some { entry := "b0", handlers := [catchAll], blocks := [
          blk "b0" [.init "x" (.named "Exn") none (at_ 447), .new "x" "Exn" (at_ 447),
                    .throw (.var "x") none (at_ 448)] (.finish (at_ 449)),
          blk "h" [.init "z" .int none (at_ 450), readsVar "z" 451] (.finish (at_ 452))] } }] }

-- A handler's target is reached from the blocks it covers. The handler's binder `e`, which the
-- body does not declare, is declared at the body's entry by `LowerExceptions`.
/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck handlerDecl

/-- `p` with the blocks of each body given twice. -/
meta def twoLabels (p : UnorderedProgram) : UnorderedProgram :=
  p.mapProcedures fun q => { q with body := q.body.map fun b =>
    { b with cfg := { b.cfg with blocks := b.cfg.blocks ++ b.cfg.blocks } } }

/--
info: Cortex lowering failed: ReservedNames: a body has two blocks labelled 'b0'
-/
#guard_msgs in
#eval lowerEdited (inputNamed "x") twoLabels

/--
info: Cortex lowering succeeded.
-/
#guard_msgs in
#eval lowerEdited (inputNamed "x") id

/-- The composite `A` with the method `A$m` of inputs `ins`, and `main`, which calls `m` on an
`A` with the arguments `args`. -/
meta def receiverCall (ins : List Param) (args : List Wire.Expr) : Wire.Program :=
  { composites := [{ name := "A", extending := [], fields := [] }], constrained := [],
    procedures := [
      emptyProc "A$m" ins 460,
      proc "main" (at_ 462) [.init "a" (.named "A") none (at_ 463), .new "a" "A" (at_ 463),
        .virtualCall [] "A" "m" args (at_ 464)]] }

/--
info: Cortex lowering failed: ReservedNames: a virtual call of 'A$m' has no receiver
-/
#guard_msgs in
#eval typeCheck (receiverCall [] [])

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (receiverCall [{ name := "this", ty := .named "A" }] [.var "a"])

/-- `f() returns (r : int)`, and `main`, which declares `y`, calls `z := f()` and reads `z`. -/
meta def callTarget (z : String) : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "f", inputs := [], outputs := [{ name := "r", ty := .int }], throws := none,
        requires := [], entry := false, source := at_ 470,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (.int 1)) (at_ 471)] (.finish (at_ 472))] } },
      proc "main" (at_ 473) [.init "y" .int none (at_ 474), .call [z] "f" [] (at_ 475),
        readsVar z 476]] }

/--
info: Cortex lowering failed: ReservedNames: a call writes the variable 'z', which is no global, no parameter and no variable the caller declares
-/
#guard_msgs in
#eval typeCheck (callTarget "z")

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (callTarget "y")

/-- The program with the datatype `D` of one constructor `D.mk(x : t)`. -/
meta def withDatatype (t : Lambda.LMonoTy) (m : UnorderedProgram) : UnorderedProgram :=
  let c : Lambda.LConstr Unit := { name := ⟨"D.mk", ()⟩, args := [(⟨"x", ()⟩, t)] }
  { m with datatypes := [{ name := "D", typeArgs := [], constrs := [c], constrs_ne := rfl }] }

-- `D = mk(D)` has no value built from its constructors.
/--
info: Cortex lowering failed: ReservedNames: the datatype 'D' has no value built from its constructors
-/
#guard_msgs in
#eval lowerEdited (inputNamed "x") (withDatatype (.tcons "D" []))

/--
info: Cortex lowering succeeded.
-/
#guard_msgs in
#eval lowerEdited (inputNamed "x") (withDatatype .int)

/-- The program with the constrained types `Pos = {v : int | true}` and `PosMap = {m : M | true}`
over the base `M`. -/
meta def withMapOf (m : Lambda.LMonoTy) (p : UnorderedProgram) : UnorderedProgram :=
  let tt := Lambda.LExpr.boolConst Core.coreLoc true
  { p with constrained := p.constrained ++ [
      { name := "Pos", base := .forAll [] .int, binder := ⟨"$v", ()⟩, constraint := tt },
      { name := "PosMap", base := .forAll [] m, binder := ⟨"$m", ()⟩, constraint := tt }] }

-- The relation reads `PosMap` as `Map int Pos`, not reading `Pos` as `int`: refused.
/--
info: Cortex lowering failed: ConstrainedTypes: the constrained type 'PosMap' is named like a type the lowering generates, has a chain of bases longer than 32 or cyclic, or has a base whose arguments name a constrained type or an array type
-/
#guard_msgs in
#eval lowerEdited (inputNamed "x") (withMapOf (.tcons "Map" [.int, .tcons "Pos" []]))

/--
info: Cortex lowering succeeded.
-/
#guard_msgs in
#eval lowerEdited (inputNamed "x") (withMapOf (.tcons "Map" [.int, .int]))

/-- The constrained type `Empty = {v : int | false}`, which no value has. -/
meta def emptyTy : Constrained :=
  { name := "Empty", base := .int, binder := "v", constraint := .bool false, witness := none }

/-- The constrained type `Empty`, the abstract `q() returns (r : Empty) throws E`, and
`main() returns (x : Empty)`, which asserts `false` and then calls `x := q()`. -/
meta def emptyResult : Wire.Program :=
  { composites := [{ name := "E", extending := [], fields := [] }], constrained := [emptyTy],
    procedures := [
      { name := "q", inputs := [], outputs := [{ name := "r", ty := .named "Empty" }],
        throws := some "E", requires := [], body := none, entry := false, source := at_ 480 },
      { name := "main", inputs := [], outputs := [{ name := "x", ty := .named "Empty" }],
        throws := none, requires := [], entry := true, source := at_ 481,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.assert "a" (.bool false) none (at_ 482), .call ["x"] "q" [] (at_ 483)]
            (.finish (at_ 484))] } }] }

-- The temporary of `x` that `LowerExceptions` declares at the body's entry has the base type
-- `int` of `Empty`, so its declaration assumes nothing and `a` fails; the call's result is
-- assumed of `Empty` only on the call's normal path, after `a`.
/--
info: obligations: [a, uncaught_exception, constraint_Empty_2, constraint_Empty_0]
a: ❌ fail
uncaught_exception: ❌ fail
constraint_Empty_2: ✅ pass
constraint_Empty_0: ✅ pass
-/
#guard_msgs in
#eval verifyWire emptyResult

-- The Core program of `emptyResult`: `main` declares the temporary `$callResult0` of `x` at
-- `int`, gives it `x`'s value before the call, since `r` is an output-only position of `q`, and
-- assigns it to `x`, which checks `Empty`, on the normal path.
/--
info: program Core;

datatype $TypeTag {
  E$TypeTag()
};
datatype $Field {
  $NoField()
};
datatype $Box {
  $NoBox()
};
datatype $Composite {
  $MkComposite(ref : int, typeTag : $TypeTag)
};
datatype $Heap {
  $MkHeap(data : Map int (Map $Field $Box), nextReference : int)
};
function $tagOfRef (r : int) : $TypeTag;
procedure q (out r : int, out $thrown : bool, out $exc : $Composite, inout $heap : $Heap)
spec {
  free ensures [Heap.safe_$exc]: int.le(0, $Composite..ref!($exc)) && (int.lt($Composite..ref!($exc), $Heap..nextReference!($heap)) && $Composite..typeTag!($exc) == $tagOfRef($Composite..ref!($exc)));
  free ensures [|Heap.grows|]: int.le($Heap..nextReference!(old $heap), $Heap..nextReference!($heap));
  } ;
procedure main (out x : int)
cfg $cteEntry {
  $cteEntry: {
    goto $globalsEntry;
  }
  $globalsEntry: {
    var $heap : $Heap;
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    var $exv : $Composite;
    var $callThrown : bool;
    var $callExc : $Composite;
    var $exnTest : bool;
    var $callResult0 : int;
    goto b0;
  }
  $uncaught$exn0: {
    check [uncaught_exception]: false;
    assume [uncaught_exception]: false;
    check [constraint_Empty_0]: false;
    return;
  }
  $raise$exn1: {
    $exv := $callExc;
    goto $uncaught$exn0;
  }
  b0: {
    check [a]: false;
    $callResult0 := x;
    call q(out $callResult0, out $callThrown, out $callExc, inout $heap);
    assume [constraint_Empty_1]: $callThrown || false;
    branch ($callThrown) goto $raise$exn1 else goto $noThrow$exn2;
  }
  $noThrow$exn2: {
    x := $callResult0;
    check [constraint_Empty_2]: false;
    return;
  }
};
-/
#guard_msgs in
#eval do
  match toCoreProgram (← IO.ofExcept (wireToCortex emptyResult)) with
  | .error e => IO.println e
  | .ok p => IO.println (Core.formatProgram p).pretty

/-- The result of `boxNamesPass` on the program with the one composite `c`. -/
meta def boxNamesOn (c : String) : IO Unit :=
  match boxNamesPass.run
      (.unordered { composites := [{ name := c, extending := [], fields := [] }],
                    procedures := [] }) with
  | .error e => IO.println e
  | .ok _ => IO.println "accepted"

-- `boxNamesPass` refuses a composite whose name has the prefix `$Box.`: its field constants
-- `$Box..f` would read as box destructors. The route refuses the name before, in
-- `reservedNamesPass`, since `$Box` is a reserved prefix.
/--
info: the program names the composite '$Box.x': composite names starting with '$Box$', '$Box.', 'Array$Tag' or 'Array$elems' are reserved, since their tags and field constants would be named like the boxes of dynamic values, the tags of arrays or their element fields
-/
#guard_msgs in
#eval boxNamesOn "$Box.x"

/--
info: accepted
-/
#guard_msgs in
#eval boxNamesOn "Box.x"

/-- A program with the class `cname`, whose one field `s` has type `fty`, and a procedure that
allocates an object of the class without initializers, as Wire's `new` always is. -/
meta def allocsOne (cname : String) (fty : Ty) : Wire.Program :=
  { composites := [{ name := cname, extending := [], fields := [{ name := "s", ty := fty }] }],
    constrained := [],
    procedures := [
      { name := "mk", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 1,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" (.named cname) none (at_ 2), .new "x" cname (at_ 2)]
            (.finish (at_ 3))] } }] }

/-- Whether `p` lowers to Core over `route`. -/
meta def lowersAt (route : HeapRoute) (p : Wire.Program) : IO Unit :=
  match wireToCortex p >>= fun m => toCoreProgram m (route := route) with
  | .ok _ => IO.println "translated to Core"
  | .error e => IO.println e

-- A `new` without initializers of a class with a field of a type that has no default value
-- lowers on every route: the field holds an arbitrary string.
/--
info: translated to Core
translated to Core
translated to Core
-/
#guard_msgs in
#eval do
  for r in [HeapRoute.monolithic, .perField, .heapApi] do lowersAt r (allocsOne "S" .string)

-- A class named `Array$Node` is refused on every route: the prefix `Array$` is reserved for the
-- constrained types of array types, and names are never rewritten.
/--
info: LowerCompositesRef: the prefix `Array$` is reserved for array types: the program declares the type 'Array$Node'
LowerCompositesRef: the prefix `Array$` is reserved for array types: the program declares the type 'Array$Node'
LowerCompositesRef: the prefix `Array$` is reserved for array types: the program declares the type 'Array$Node'
-/
#guard_msgs in
#eval do
  for r in [HeapRoute.monolithic, .perField, .heapApi] do lowersAt r (allocsOne "Array$Node" .int)

/-- A program with the class `Box`, whose field `v` is a `bv32`, and a procedure that allocates a
`Box` and asserts that `v` is `0`, with the preludes `preludes`. -/
meta def boxZero (preludes : List String) : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := .bv 32 }] }],
    constrained := [], preludes,
    procedures := [
      { name := "mk", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 1,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" (.named "Box") none (at_ 2), .new "x" "Box" (at_ 2),
            .init "t" (.bv 32) none (at_ 3), .readField "t" (.var "x") "Box" "v" (at_ 3),
            .assert "zero" (.eq (.var "t") (.bv 32 0)) none (at_ 4)] (.finish (at_ 5))] } }] }

/-- The outcome of each obligation of `p` on the route `route`, by symbolic execution. -/
meta def verifyAt (route : HeapRoute) (p : Wire.Program) : IO Unit := do
  let m ← IO.ofExcept ((wireToCortex p).mapError (s!"invalid Cortex program: {·}"))
  let core ← IO.ofExcept ((if route matches .heapApi then toCoreProgramHeapApi m
    else toCoreProgram m (route := route)).mapError (s!"lowering failed: {·}"))
  let opts := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
  let opts := if route matches .heapApi then heapApiVerifyOptions opts else opts
  let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
  for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

-- A program of a Java front end (the prelude `java`) relies on the JVM's default field values:
-- its `new` initializes `v` to `0`, which every route proves, the heap-API route from the
-- definitions of Core's heap API. Without the prelude, `v` holds an arbitrary value.
/--
info: zero: ✅ pass
zero: ✅ pass
Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
zero: ✅ pass
zero: ❌ fail
-/
#guard_msgs in
#eval do
  for r in [HeapRoute.monolithic, .perField, .heapApi] do verifyAt r (boxZero ["java"])
  verifyAt .monolithic (boxZero [])

-- `verifyWireProgram`, the verification of `cortexWireVerifyBinary`, verifies the Core program of
-- the route over the heap API with Core's heap API on (`wireRouteVerifyOptions`): a program that
-- allocates a `Box` verifies on it.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
zero: ✅ pass
-/
#guard_msgs in
#eval do
  match ← verifyWireProgram (boxZero ["java"]) Core.VerifyOptions.quiet .heapApi with
  | .ok rs => for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"
  | .error e => IO.println e

/-- A program with the class `Cell`, whose field `v` has the type `ty`, the constrained types
`cs`, and a procedure that allocates a `Cell`, with the prelude `java`. -/
meta def cellJava (cs : List Constrained) (ty : Ty) : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [] },
                   { name := "Cell", extending := [], fields := [{ name := "v", ty }] }],
    constrained := cs, preludes := ["java"],
    procedures := [
      { name := "mk", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 1,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" (.named "Cell") none (at_ 2), .new "x" "Cell" (at_ 2)]
            (.finish (at_ 3))] } }] }

/-- The constrained type of the positive integers, whose witness is `1`. -/
meta def posTy : Constrained :=
  { name := "pos", base := .int, binder := "$v", constraint := .op "Int.Lt" [.int 0, .var "$v"],
    witness := some (.int 1) }

/-- The initializers of the `new` of `Cell` in `cellJava cs ty`. -/
meta def cellInits (cs : List Constrained) (ty : Ty) : IO Unit := do
  let m ← IO.ofExcept ((wireToCortex (cellJava cs ty)).mapError (s!"invalid Cortex program: {·}"))
  for p in m.procedures do
    for b in p.body.toList do
      for (_, blk) in b.cfg.blocks do
        for c in blk.cmds do
          if let .new _ _ inits _ := c then IO.println s!"inits: {inits.map (·.1.field)}"

-- A field of a constrained type gets no Java default, which its constraint may exclude: `pos`
-- excludes `0`. It holds an arbitrary value of its type, and the `new` has no obligation of its
-- own on any route; over the heap API, Core checks only its allocator's postconditions
-- (`Heap.new_freshFor`, `Heap.new_mark`).
/--
info: inits: []
-/
#guard_msgs in
#eval cellInits [posTy] (.named "pos")

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
done
-/
#guard_msgs in
#eval do
  for r in [HeapRoute.monolithic, .perField, .heapApi] do verifyAt r (cellJava [posTy] (.named "pos"))
  IO.println "done"

/-- A constrained type over the class `Box`, with no constraint. -/
meta def boxNN : Constrained :=
  { name := "BoxNN", base := .named "Box", binder := "$v", constraint := .bool true, witness := none }

-- A field of a constrained type over a class gets no Java default either: it holds an arbitrary
-- object, and the program lowers on every route.
/--
info: inits: []
-/
#guard_msgs in
#eval cellInits [boxNN] (.named "BoxNN")

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
done
-/
#guard_msgs in
#eval do
  for r in [HeapRoute.monolithic, .perField, .heapApi] do
    verifyAt r (cellJava [boxNN] (.named "BoxNN"))
  IO.println "done"

-- A field of a primitive type keeps its Java default.
/--
info: inits: [v]
-/
#guard_msgs in
#eval cellInits [] (.bv 32)

-- The Java prelude's testers `isNull` and `isNonNull` lower on every route; over the heap API
-- they become comparisons with the null reference. The last check, on `next`, which the `new`
-- sets to the Java default `Null()`, is not proved on any route: it is unknown on every route,
-- over the heap API too, where Core also checks its allocator's postconditions.
/--
info: isNull: ✅ pass
null_check_115: ✅ pass
same: ✅ pass
null_check_119: ❓ unknown
isNull: ✅ pass
null_check_115: ✅ pass
same: ✅ pass
null_check_119: ❓ unknown
Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
isNull: ✅ pass
null_check_115: ✅ pass
same: ✅ pass
null_check_119: ❓ unknown
-/
#guard_msgs in
#eval do
  for r in [HeapRoute.monolithic, .perField, .heapApi] do verifyAt r nullableProgram

/-- `main`, with an `int` input `x`, in a program with no class and no array type: its entry block,
which a catch-all handler covers, asserts that `x` is `1` and then `false`. -/
meta def handlerNoClasses : Wire.Program :=
  { composites := [], constrained := [],
    procedures := [
      { name := "main", inputs := [{ name := "x", ty := .int }], outputs := [], throws := none,
        requires := [], entry := true, source := at_ 460,
        body := some { entry := "b0", handlers := [catchAll], blocks := [
          blk "b0" [.assert "mustFail" (.eq (.var "x") (.int 1)) none (at_ 461),
                    .assert "alsoFalse" (.bool false) none (at_ 462)] (.finish (at_ 463)),
          blk "h" [] (.finish (at_ 464))] } }] }

-- The handler's binder `e` is a value of `$Composite` that no class constrains; the route over the
-- heap API assumes of it only that it is not `Ref.null`, so both assertions fail on every route.
/--
info: mustFail: ❌ fail
alsoFalse: ❌ fail
mustFail: ❌ fail
alsoFalse: ❌ fail
-/
#guard_msgs in
#eval do
  for r in [HeapRoute.monolithic, .heapApi] do verifyAt r handlerNoClasses

/-- `main` reads the length of an empty array into a local of the constrained type `pos`
(`posTy`), which the length violates, and then asserts `false`. -/
meta def lengthIntoPos : Wire.Program :=
  { composites := [], constrained := [posTy],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, requires := [],
        entry := true, source := at_ 470,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "e" (.array (.bv 32)) none (at_ 471),
                    .newArray "e" (.bv 32) (.int 0) (at_ 471),
                    .init "y" (.named "pos") none (at_ 472), .arrayLength "y" (.var "e") (at_ 472),
                    .assert "afterFalse" (.bool false) none (at_ 473)] (.finish (at_ 474))] } }] }

-- The constraint of the target of an array length is asserted, not assumed: on the route over
-- the heap API, the check of `pos` at `y` and the later `afterFalse` do not pass, as the
-- interpreter fails the check. The solver does not refute them after `Heap.new`.
/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
negative-array-length: ✅ pass
constraint_pos_0: ❓ unknown
afterFalse: ❓ unknown
-/
#guard_msgs in
#eval verifyAt .heapApi lengthIntoPos

/-- A field read as an expression of the wire format, a location form: `t := x.v`, then
`t == 7` holds and `t == 8` does not. -/
meta def fieldExprProgram : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := i32 }] }],
    constrained := [int32],
    procedures := [proc "main" (at_ 300)
      [.init "x" (.named "Box") none (at_ 301), .new "x" "Box" (at_ 301),
       .writeField (.var "x") "Box" "v" (.int 7) (at_ 302),
       .init "t" i32 none (at_ 303),
       .set "t" (some (.field (.var "x") "Box" "v")) (at_ 303),
       .assert "seven" (.eq (.var "t") (.int 7)) none (at_ 304),
       .assert "eight" (.eq (.var "t") (.int 8)) none (at_ 305)]] }

/--
info: 305: assertion does not hold
-/
#guard_msgs in
#eval interpret fieldExprProgram

/-- The error of decoding a program whose assignment `t := e` has the right-hand side `e`, or
that it decodes. -/
meta def decodeFieldRhs (e : Wire.Expr) : IO Unit :=
  match wireToCortex
    { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := i32 },
        { name := "next", ty := .named "Box" }] }],
      constrained := [int32],
      procedures := [proc "main" (at_ 400)
        [.init "x" (.named "Box") none (at_ 401), .init "t" i32 none (at_ 402),
         .set "t" (some e) (at_ 403)]] } with
  | .ok _ => IO.println "decoded"
  | .error m => IO.println m

/-- info: decoded -/
#guard_msgs in
#eval decodeFieldRhs (.field (.var "x") "Box" "v")

/--
info: a read of the field Box.next that is not the whole right-hand side of an assignment is not supported; assign it to a variable first
-/
#guard_msgs in
#eval decodeFieldRhs (.field (.field (.var "x") "Box" "next") "Box" "v")

/--
info: a read of the field Box.v that is not the whole right-hand side of an assignment is not supported; assign it to a variable first
-/
#guard_msgs in
#eval decodeFieldRhs (.op "Int.Add" [.field (.var "x") "Box" "v", .int 1])

-- A field read in the condition of an `assert` is a location read.
/-- info: decoded -/
#guard_msgs in
#eval match wireToCortex
    { composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := i32 }] }],
      constrained := [int32],
      procedures := [proc "main" (at_ 410)
        [.init "x" (.named "Box") none (at_ 411),
         .assert "a" (.eq (.field (.var "x") "Box" "v") (.int 7)) none (at_ 412)]] } with
  | .ok _ => IO.println "decoded"
  | .error m => IO.println m

/-! ## `old`, and field and array element reads, in conditions -/

/-- The translation of `e` as a condition, or the error. -/
meta def cond (e : Wire.Expr) : String :=
  match e.toCond with
  | .ok c => Cortex.TestCortex.pp c
  | .error m => s!"error: {m}"

/-- info: ((Int.Add(x)((y)@entry) == z))@entry -/
#guard_msgs in
#eval IO.println (cond (.old (.eq (.op "Int.Add" [.var "x", .old (.var "y")]) (.var "z"))))

-- Binders nest: an `old` inside another one is kept.
/-- info: ((x)@entry)@entry -/
#guard_msgs in
#eval IO.println (cond (.old (.old (.var "x"))))

/-- info: (f((x)@entry))@entry -/
#guard_msgs in
#eval IO.println (cond (.old (.op "f" [.old (.var "x")])))

-- `old g` is `old` of `g`, also inside an `old`.
/-- info: ((g)@entry == (Int.Add((g)@entry)(x))@entry) -/
#guard_msgs in
#eval IO.println (cond (.eq (.var "old g") (.old (.op "Int.Add" [.var "old g", .var "x"]))))

-- Fields and array elements are read in a condition, under `old` and outside it.
/-- info: (a[(k)@entry] == (this.f[k])@entry) -/
#guard_msgs in
#eval IO.println (cond (.eq (.elem (.var "a") (.old (.var "k")))
  (.old (.elem (.field (.var "this") "C" "f") (.var "k")))))

/-- info: (this)@entry.count -/
#guard_msgs in
#eval IO.println (cond (.field (.old (.var "this")) "C" "count"))

/-- A procedure `p` with input `x`, a precondition `pre` and the commands `cmds` in one block
that branches on `br`. -/
meta def procWith (pre : Option Wire.Expr) (cmds : List Cmd) (br : Wire.Expr := .bool true)
    (posts : List Wire.Postcondition := []) : Wire.Program :=
  { composites := [], constrained := [], procedures := [
      { name := "p", inputs := [{ name := "x", ty := .int }], outputs := [], throws := none,
        requires := pre.toList.map ({ cond := ·, summary := none }), entry := false,
        source := at_ 1, ensures := posts,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" cmds (.condGoto br "b1" "b1" (at_ 2)), blk "b1" [] (.finish (at_ 3))] } }] }

/-- The error of the translation of `p` to Cortex, or `accepted`. -/
meta def wireErr (p : Wire.Program) : String :=
  match p.toCortex with
  | .ok _ => "accepted"
  | .error m => m

meta def oldX : Wire.Expr := .eq (.old (.var "x")) (.int 0)

/-- info: accepted -/
#guard_msgs in
#eval IO.println (wireErr (procWith none [.assert "a" oldX none (at_ 4), .assume "b" oldX (at_ 5)]
  (posts := [{ label := "e", cond := oldX, summary := none, source := at_ 6 }])))

/-- info: old is accepted only in the conditions of postconditions, asserts, assumes and loop invariants, not in a precondition -/
#guard_msgs in
#eval IO.println (wireErr (procWith (some oldX) []))

/-- info: old is accepted only in the conditions of postconditions, asserts, assumes and loop invariants, not in an assignment -/
#guard_msgs in
#eval IO.println (wireErr (procWith none [.set "x" (some (.old (.var "x"))) (at_ 4)]))

/-- info: old is accepted only in the conditions of postconditions, asserts, assumes and loop invariants, not in a branch condition -/
#guard_msgs in
#eval IO.println (wireErr (procWith none [] (br := oldX)))

/-- info: old is accepted only in the conditions of postconditions, asserts, assumes and loop invariants, not in an init -/
#guard_msgs in
#eval IO.println (wireErr (procWith none [.init "y" .int (some (.old (.var "x"))) (at_ 4)]))

/-- info: old is accepted only in the conditions of postconditions, asserts, assumes and loop invariants, not in a call argument -/
#guard_msgs in
#eval IO.println (wireErr (procWith none [.call [] "p" [.old (.var "x")] (at_ 4)]))

/-- info: old is accepted only in the conditions of postconditions, asserts, assumes and loop invariants, not in this position -/
#guard_msgs in
#eval IO.println (wireErr (procWith none [.writeField (.old (.var "x")) "C" "f" (.int 0) (at_ 4)]))

/-- info: an array read in an assignment is not supported; read it with readElem first -/
#guard_msgs in
#eval IO.println (wireErr (procWith none [.set "x" (some (.elem (.var "a") (.int 0))) (at_ 4)]))

end Cortex.WireTest
