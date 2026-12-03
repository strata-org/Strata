/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Pipeline
meta import StrataCortex.Tests.Util.TestCortex
meta import StrataDDM.Util.Ion

/-!
# UTF-16 strings in Cortex

The wire type `u16String` is Core's `u16String`, a string of UTF-16 code units, and the literal
`u16str` lists its units. A lone surrogate is a unit like any other, so a Java string, which
need not be well-formed UTF-16, is a `u16String` literal as it is. Wire programs below hold one
in a field, a local, a parameter and a global, run the `U16Str` operations on the Cortex
interpreter, and are read from Ion.
-/

open Strata Cortex.Wire
open Cortex.TestCortex (at_ blk interpret)

namespace Cortex.U16StringTest

meta def u16 : Ty := .u16String

/-- `"a"` then the lone high surrogate `0xD83D`: not well-formed UTF-16, so no Lean `String`
and no `str` literal holds it. -/
meta def aHigh : Wire.Expr := .u16str [0x61, 0xD83D]

meta def isTrue (label : String) (cond : Wire.Expr) (n : Nat) : Cmd := .assert label cond none (at_ n)

meta def len (e : Wire.Expr) : Wire.Expr := .op "U16Str.Length" [e]

/-- `append(s, c)` is `s` followed by the unit `c`. -/
meta def append : Wire.Procedure :=
  { name := "append", inputs := [{ name := "s", ty := u16 }, { name := "c", ty := .int }],
    outputs := [{ name := "r", ty := u16 }], throws := none, requires := [], entry := false,
    source := at_ 0,
    body := some { entry := "b0", handlers := [], blocks := [
      blk "b0" [.set "r" (some (.op "U16Str.Concat" [.var "s", .op "U16Str.FromCode" [.var "c"]])) (at_ 0)]
        (.finish (at_ 0))] } }

/-! `run` writes `aHigh` to the `u16String` field of a new `Text`, which starts empty, and reads
it back. The low surrogate `0xDE00` appended by `append` completes the pair: `"a😀"`, three
units. The global `g` starts at `u16str [0x7A]`, `"z"`. Each assertion from offset 1 to 12
holds; those at 20 and 21 state the opposite of two before them and fail, so the ones before
them are checked. -/

meta def run : Wire.Procedure :=
  { name := "run", inputs := [], outputs := [], throws := none, requires := [], entry := true,
    source := at_ 0,
    body := some { entry := "b0", handlers := [], blocks := [
      blk "b0" [
        .init "t" (.named "Text") none (at_ 1), .new "t" "Text" (at_ 1),
        .init "s" u16 none (at_ 1),
        .readField "s" (.var "t") "Text" "value" (at_ 1),
        isTrue "emptyField" (.eq (.var "s") (.u16str [])) 1,
        .writeField (.var "t") "Text" "value" aHigh (at_ 2),
        .readField "s" (.var "t") "Text" "value" (at_ 2),
        isTrue "field" (.eq (.var "s") aHigh) 2,
        isTrue "length" (.eq (len (.var "s")) (.int 2)) 3,
        isTrue "atLone" (.eq (.op "U16Str.ToCode" [.op "U16Str.At" [.var "s", .int 1]]) (.int 0xD83D)) 4,
        isTrue "atFirst" (.eq (.op "U16Str.At" [.var "s", .int 0]) (.u16str [0x61])) 5,
        .init "p" u16 none (at_ 6),
        .call ["p"] "append" [.var "s", .int 0xDE00] (at_ 6),
        isTrue "pair" (.eq (.var "p") (.u16str [0x61, 0xD83D, 0xDE00])) 6,
        isTrue "pairLength" (.eq (len (.var "p")) (.int 3)) 7,
        isTrue "fromInt" (.eq (.op "U16Str.FromInt" [.int 42]) (.u16str [0x34, 0x32])) 8,
        isTrue "fromIntNegative" (.eq (.op "U16Str.FromInt" [.int (-1)]) (.u16str [])) 9,
        isTrue "fromCodeLow" (.eq (.op "U16Str.FromCode" [.int 0xDC00]) (.u16str [0xDC00])) 10,
        isTrue "global" (.eq (.op "U16Str.Concat" [.var "g", .var "s"]) (.u16str [0x7A, 0x61, 0xD83D])) 11,
        isTrue "notStr" (.op "Bool.Not" [.eq (.var "s") (.u16str [0x61])]) 12,
        isTrue "wrongLength" (.eq (len (.var "s")) (.int 1)) 20,
        isTrue "wrongUnit" (.eq (.op "U16Str.ToCode" [.op "U16Str.At" [.var "s", .int 1]]) (.int 0xD83E)) 21]
        (.finish (at_ 30))] } }

meta def program : Wire.Program :=
  { composites := [{ name := "Text", extending := [], fields := [{ name := "value", ty := u16 }] }],
    constrained := [],
    globals := [{ name := "g", ty := u16, init := some (.u16str [0x7A]), source := at_ 0 }],
    procedures := [append, run] }

/--
info: 20: assertion does not hold
21: assertion does not hold
-/
#guard_msgs in
#eval interpret program

/-- Translate `p` to Core and type-check the Core program. -/
meta def typeCheck (p : Wire.Program) : IO Unit :=
  match Cortex.checkWire p with
  | .error e => IO.println e
  | .ok () => IO.println "Core type checking succeeded."

/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck program

/-! A unit is below `0x10000`: a literal with a larger number is refused. -/

/--
info: error: invalid Cortex program: the u16String literal [97, 65536] has a unit at or above 0x10000, which is not a UTF-16 code unit
-/
#guard_msgs in
#eval interpret { program with
  globals := [{ name := "g", ty := u16, init := some (.u16str [0x61, 0x10000]), source := at_ 0 }] }

/-! ## Ion

The type and the literal as a front end writes them: `(u16String)` and `(u16str [97, 55357])`. -/

/-- A program with one global `g` of type `u16String` that starts at `aHigh`. -/
meta def globalIon : Ion.Ion String :=
  let pos (n : Int) : Ion.Ion String := .struct #[("byteIdx", .int n)]
  .struct #[("composites", .list #[]), ("constrained", .list #[]), ("procedures", .list #[]),
    ("globals", .list #[.struct #[
      ("name", .string "g"), ("ty", .sexp #[.symbol "u16String"]),
      ("init", .sexp #[.symbol "u16str", .list #[.int 0x61, .int 0xD83D]]),
      ("source", .struct #[("file", .struct #[("_0", .string "T.java")]),
        ("range", .struct #[("start", pos 0), ("stop", pos 1)])])]])]

/-- The globals of the program that `ion` encodes, and each string initializer in Cortex: its
carrier and its elements. -/
meta def readGlobals (ion : Ion.Ion String) : IO Unit :=
  match readProgram (Ion.internAndSerialize [ion]) with
  | .error e => IO.println s!"error: {e}"
  | .ok p => do
    for g in p.globals do
      IO.println s!"{g.name} : {repr g.ty} := {repr g.init}"
    match Cortex.wireToCortex p with
    | .error e => IO.println s!"error: {e}"
    | .ok m => for c in m.globalInit do
      if let .init x _ (.det (.const _ (.strConst c v))) _ := c then
        IO.println s!"{x.name} := strConst {repr c} {v.val}"

/--
info: g : Cortex.Wire.Ty.u16String := some (Cortex.Wire.Expr.u16str [97, 55357])
g := strConst Strata.Str.Carrier.units [97, 55357]
-/
#guard_msgs in
#eval readGlobals globalIon

end Cortex.U16StringTest
