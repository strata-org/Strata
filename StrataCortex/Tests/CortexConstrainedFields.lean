/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel
meta import StrataCortex.Tests.Util.TestCortex

open StrataTest.Util
open Strata

/-! A field of a constrained type is checked at each write, and a value read into a
    constrained local or global is checked at that assignment. A new object's field of a
    constrained type holds the type's witness, and a field whose type has no default value holds
    none. -/

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
composite Cell { var v: pos var w: int }
var g: pos := 1

procedure writeInRange() entry
  opaque
  modifies *
{
    var c: Cell := new Cell;
    c#v := 5;
    assert c#v == 5
};

procedure readIntoConstrainedLocal() entry
  opaque
  modifies *
{
    var c: Cell := new Cell;
    c#w := 0;
    var y: pos := c#w
//  ^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure globalIntoField() entry
  opaque
  modifies *
{
    var c: Cell := new Cell;
    c#v := g;
    assert c#v == 1
};

procedure fieldIntoGlobal() entry
  opaque
  modifies *
{
    var c: Cell := new Cell;
    c#v := 7;
    g := c#v;
    assert g == 7
};

procedure globalOutOfRange()
//        ^^^^^^^^^^^^^^^^ error: assertion does not hold
  opaque
{
    g := 0
};

procedure calleeLeavesRange() entry
  opaque
{
    globalOutOfRange()
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
composite Cell { var v: pos }

procedure main() entry
  opaque
  modifies *
{
    var c: Cell := new Cell;
//                 ^^^^^^^^ error: assertion does not hold
    c#v := 0
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
var g: pos := 1

procedure main() entry
  opaque
{
    g := 0
//  ^^^^^^ error: assertion does not hold
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Exn { var code: int }
var g: int := 0

procedure thrower()
  throws (e: Exn)
  opaque
  modifies *
{
    g := 5;
    var ex: Exn := new Exn;
    throw ex
};

procedure main() entry
  opaque
  modifies *
{
    try { thrower() } catch err { assert g == 5 };
    try { thrower() } catch err { assert g == 6 }
//                                ^^^^^^^^^^^^^ error: assertion does not hold
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
var g: int := 3
composite A {
  var x: int
  procedure get(self: A) returns (r: int) opaque { r := g };
}

procedure main() entry
  opaque
  modifies *
{
    var a: A := new A;
    var r: int := a#get();
    assert r == 3;
    assert r == 4
//  ^^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-! A new object's field of a constrained type holds the type's witness, on the Cortex interpreter
as on the Laurel interpreter. -/

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := false, skipCortexInterpreter := false } <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
composite Cell { var v: pos var w: int }

procedure main() entry
  opaque
  modifies *
{
    var c: Cell := new Cell;
    assert c#v == 1;
    assert c#w == 0
};
#end

/-! A field read into a local of a constrained type is checked at the read, also when the field
has that same type. `big` has no witness, so a new object's `big` field holds the witness of the
base type `pos`, `1`, which is no `big`: the read at offset 3 fails its check. -/

namespace Cortex.ConstrainedFieldsTest

open Cortex.Wire Cortex.TestCortex

meta def pos : Constrained :=
  { name := "pos", base := .int, binder := "$v", constraint := .op "Int.Le" [.int 1, .var "$v"],
    witness := some (.int 1) }

meta def big : Constrained :=
  { name := "big", base := .named "pos", binder := "$v", constraint := .op "Int.Le" [.int 11, .var "$v"],
    witness := none }

meta def readWitnessOfBase : Wire.Program :=
  { composites := [{ name := "Holder", extending := [], fields := [{ name := "f", ty := .named "big" }] }],
    constrained := [pos, big],
    procedures := [entry "main" 0 [
      .init "h" (.named "Holder") none (at_ 1), .new "h" "Holder" (at_ 1),
      .init "v" (.named "big") none (at_ 3), .readField "v" (.var "h") "Holder" "f" (at_ 3)]] }

/--
info: 3: assertion does not hold
-/
#guard_msgs in
#eval interpret readWitnessOfBase

/-! An allocation into a local of a type constrained over a class is checked at the allocation:
no `Box` is a `NoBox`, so the `new` at offset 2 fails its check. -/

meta def noBox : Constrained :=
  { name := "NoBox", base := .named "Box", binder := "$v", constraint := .bool false,
    witness := none }

meta def newIntoConstrained : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [] }], constrained := [noBox],
    procedures := [entry "main" 0 [
      .init "x" (.named "NoBox") none (at_ 1), .new "x" "Box" (at_ 2)]] }

/--
info: 2: assertion does not hold
-/
#guard_msgs in
#eval interpret newIntoConstrained

/-! The direct interpreter (`interpretProgramDirect`) writes the witnesses of a new object's
constrained fields as `interpretProgram` does: the field `v` of type `pos` holds `1`, which the
read into a `pos` local at offset 2 and the assertion at offset 3 accept on both. -/

meta def readWitness : Wire.Program :=
  { composites := [
      { name := "Cell", extending := [], fields := [{ name := "v", ty := .named "pos" }] }],
    constrained := [pos],
    procedures := [entry "main" 0 [
      .init "c" (.named "Cell") none (at_ 1), .new "c" "Cell" (at_ 1),
      .init "y" (.named "pos") none (at_ 2), .readField "y" (.var "c") "Cell" "v" (at_ 2),
      .assert "witness" (.eq (.var "y") (.int 1)) none (at_ 3)]] }

/-- The diagnostics and errors of a run on the route `route`. -/
meta def describeRun (route : String) : Except String Cortex.InterpretOutcome → String
  | .error e => s!"{route}: error: {e}"
  | .ok o =>
    let ds := o.diagnostics.toList.map fun m => s!"{m.fileRange.range.start.byteIdx}: {m.message}"
    s!"{route}: {ds}, errors {o.errors.toList}"

/--
info: direct: [], errors []
interpreter: [], errors []
-/
#guard_msgs in
#eval do
  let m ← IO.ofExcept (Cortex.wireToCortex readWitness)
  IO.println (describeRun "direct" (Cortex.interpretProgramDirect m 1000))
  IO.println (describeRun "interpreter" (Cortex.interpretProgram m 1000))

/-! A callee that writes the global `g` and then throws keeps its write on both interpreters, as a
raised call copies the globals back (`Sem.CallProc.raised`): the handler's assertion at offset 20
that `g == 5` holds on both. -/

meta def raisedGlobal : Wire.Program :=
  { composites := [{ name := "Exn", extending := [], fields := [] }],
    constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 1 }],
    procedures := [
      { (proc "q" (at_ 10) (entry := false) [.set "g" (some (.int 5)) (at_ 11),
          .init "x" (.named "Exn") none (at_ 12), .new "x" "Exn" (at_ 12),
          .throw (.var "x") none (at_ 13)]) with throws := some "Exn" },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 14,
        body := some {
          entry := "b0"
          handlers := [
            { covered := ["b0"], catchType := some "Exn", binder := "e", target := "caught",
              source := at_ 15 }]
          blocks := [
            blk "b0" [.init "e" (.named "Exn") none (at_ 16), .call [] "q" [] (at_ 17)]
              (.finish (at_ 18)),
            blk "caught" [.assert "g5" (.eq (.var "g") (.int 5)) none (at_ 20)]
              (.finish (at_ 21))] } }] }

/--
info: direct: [], errors []
interpreter: [], errors []
-/
#guard_msgs in
#eval do
  let m ← IO.ofExcept (Cortex.wireToCortex raisedGlobal)
  IO.println (describeRun "direct" (Cortex.interpretProgramDirect m 1000))
  IO.println (describeRun "interpreter" (Cortex.interpretProgram m 1000))

/-! The direct route checks a write of a constrained global: `main` sets the global `g` of type
`pos` to `0`, which fails the check at offset 2 on both interpreters. -/

meta def constrainedGlobal : Wire.Program :=
  { composites := [], constrained := [pos],
    globals := [{ name := "g", ty := .named "pos", init := some (.int 1), source := at_ 1 }],
    procedures := [entry "main" 0 [.set "g" (some (.int 0)) (at_ 2)]] }

/--
info: direct: [2: assertion does not hold], errors []
interpreter: [2: assertion does not hold], errors []
-/
#guard_msgs in
#eval do
  let m ← IO.ofExcept (Cortex.wireToCortex constrainedGlobal)
  IO.println (describeRun "direct" (Cortex.interpretProgramDirect m 1000))
  IO.println (describeRun "interpreter" (Cortex.interpretProgram m 1000))

/-! The direct route refuses a procedure that writes a global outside its `modifies` clause: `q`
declares `modifies` empty and sets `g`, which both interpreters refuse. -/

meta def modifiesViolation : Wire.Program :=
  { composites := [], constrained := [],
    globals := [{ name := "g", ty := .int, init := some (.int 0), source := at_ 1 }],
    procedures := [
      { (proc "q" (at_ 10) (entry := false) [.set "g" (some (.int 5)) (at_ 11)]) with
          modifies := some [] },
      entry "main" 0 [.call [] "q" [] (at_ 2)]] }

/--
info: direct: error: lowering: 'q' writes a global outside its modifies clause
interpreter: error: lowering: LowerGlobals: 'q' writes a global outside its modifies clause
-/
#guard_msgs in
#eval do
  let m ← IO.ofExcept (Cortex.wireToCortex modifiesViolation)
  IO.println (describeRun "direct" (Cortex.interpretProgramDirect m 1000))
  IO.println (describeRun "interpreter" (Cortex.interpretProgram m 1000))

end Cortex.ConstrainedFieldsTest

/-! A field whose type has no default value holds none until something is written to it, and the
object is still allocated: its other fields are read and written. A read of such a field before a
write is tested in `CortexHeapState.lean`. -/

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
datatype Wrap { MkWrap(x: int) }
composite Holder { var p: Wrap var i: int }

procedure otherField() entry
  opaque
  modifies *
{
    var h: Holder := new Holder;
    h#i := 7;
    assert h#i == 7
};
#end
