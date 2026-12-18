/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Pipeline
meta import StrataCortex.Tests.Util.TestCortex
meta import StrataDDM.Util.Ion

/-!
# Byte strings in Cortex

The wire type `u8String` is Core's `u8String`, a string of bytes, and the literal `u8str` lists
its bytes. Any byte sequence is one, valid UTF-8 or not, so a Go string is a `u8String` literal as
it is. The program below holds one in a field, a local, a parameter and a global, runs on the
Cortex interpreter the `U8Str` operations a Go string needs (length, index, slice, concatenation,
comparison, and the widening to a `u16String` of one unit per byte), and is read from Ion. The
`U8Str` operations themselves are tested against a reference model in `CarrierStringTests`.
-/

open Strata Cortex.Wire
open Cortex.TestCortex (at_ blk interpret)

namespace Cortex.U8StringTest

meta def u8 : Ty := .u8String

/-- `"h\xE9"`: `h` then the byte `0xE9`, which alone is not UTF-8, so no `str` literal holds it. -/
meta def hE9 : Wire.Expr := .u8str [0x68, 0xE9]

meta def isTrue (label : String) (cond : Wire.Expr) (n : Nat) : Cmd := .assert label cond none (at_ n)

/-- `append(s, c)` is `s` followed by the byte `c`. -/
meta def append : Wire.Procedure :=
  { name := "append", inputs := [{ name := "s", ty := u8 }, { name := "c", ty := .int }],
    outputs := [{ name := "r", ty := u8 }], throws := none, requires := [], entry := false,
    source := at_ 0,
    body := some { entry := "b0", handlers := [], blocks := [
      blk "b0" [.set "r" (some (.op "U8Str.Concat" [.var "s", .op "U8Str.FromCode" [.var "c"]])) (at_ 0)]
        (.finish (at_ 0))] } }

/-! `run` writes `hE9` to the `u8String` field of a new `Text`, which starts empty, and reads it
back. Each assertion from offset 1 to 12 holds; the one at 21 states the opposite of `index` and
fails, so `index` is checked. -/

meta def run : Wire.Procedure :=
  { name := "run", inputs := [], outputs := [], throws := none, requires := [], entry := true,
    source := at_ 0,
    body := some { entry := "b0", handlers := [], blocks := [
      blk "b0" [
        .init "t" (.named "Text") none (at_ 1), .new "t" "Text" (at_ 1),
        .init "s" u8 none (at_ 1),
        .readField "s" (.var "t") "Text" "value" (at_ 1),
        isTrue "emptyField" (.eq (.var "s") (.u8str [])) 1,
        .writeField (.var "t") "Text" "value" hE9 (at_ 2),
        .readField "s" (.var "t") "Text" "value" (at_ 2),
        isTrue "field" (.eq (.var "s") hE9) 2,
        isTrue "length" (.eq (.op "U8Str.Length" [.var "s"]) (.int 2)) 3,
        isTrue "index" (.eq (.op "U8Str.ToCode" [.op "U8Str.At" [.var "s", .int 1]]) (.int 0xE9)) 4,
        isTrue "slice" (.eq (.op "U8Str.Substr" [.var "s", .int 1, .int 1]) (.u8str [0xE9])) 5,
        .init "p" u8 none (at_ 6),
        .call ["p"] "append" [.var "s", .int 0xFF] (at_ 6),
        isTrue "append" (.eq (.var "p") (.u8str [0x68, 0xE9, 0xFF])) 6,
        isTrue "less" (.op "U8Str.Lt" [.var "s", .var "p"]) 7,
        isTrue "bytewise" (.op "U8Str.Lt" [.u8str [0x7F], .u8str [0x80]]) 8,
        isTrue "widen" (.eq (.op "U8Str.WidenU16" [.var "s"]) (.u16str [0x68, 0xE9])) 9,
        isTrue "global" (.eq (.op "U8Str.Concat" [.var "g", .var "s"]) (.u8str [0x7A, 0x68, 0xE9])) 12,
        isTrue "wrongByte" (.eq (.op "U8Str.ToCode" [.op "U8Str.At" [.var "s", .int 1]]) (.int 0xE8)) 21]
        (.finish (at_ 30))] } }

meta def program : Wire.Program :=
  { composites := [{ name := "Text", extending := [], fields := [{ name := "value", ty := u8 }] }],
    constrained := [],
    globals := [{ name := "g", ty := u8, init := some (.u8str [0x7A]), source := at_ 0 }],
    procedures := [append, run] }

/--
info: 21: assertion does not hold
-/
#guard_msgs in
#eval interpret program

/-! The program passes Core's type checker. -/

/-- info: Except.ok () -/
#guard_msgs in
#eval Cortex.checkWire program

/-! A byte is below `0x100`: a literal with a larger number is refused. -/

/--
info: error: invalid Cortex program: the u8String literal [104, 256] has a byte at or above 0x100
-/
#guard_msgs in
#eval interpret { program with
  globals := [{ name := "g", ty := u8, init := some (.u8str [0x68, 0x100]), source := at_ 0 }] }

/-! ## Ion

The type and the literal as a front end writes them: `(u8String)` and `(u8str [104, 233])`. -/

/-- A program with one global `g` of type `u8String` that starts at `hE9`. -/
meta def globalIon : Ion.Ion String :=
  let pos (n : Int) : Ion.Ion String := .struct #[("byteIdx", .int n)]
  .struct #[("composites", .list #[]), ("constrained", .list #[]), ("procedures", .list #[]),
    ("globals", .list #[.struct #[
      ("name", .string "g"), ("ty", .sexp #[.symbol "u8String"]),
      ("init", .sexp #[.symbol "u8str", .list #[.int 0x68, .int 0xE9]]),
      ("source", .struct #[("file", .struct #[("_0", .string "t.go")]),
        ("range", .struct #[("start", pos 0), ("stop", pos 1)])])]])]

/-- The globals of the program that `ion` encodes. -/
meta def readGlobals (ion : Ion.Ion String) : IO Unit :=
  match readProgram (Ion.internAndSerialize [ion]) with
  | .error e => IO.println s!"error: {e}"
  | .ok p => for g in p.globals do
    IO.println s!"{g.name} : {repr g.ty} := {repr g.init}"

/--
info: g : Cortex.Wire.Ty.u8String := some (Cortex.Wire.Expr.u8str [104, 233])
-/
#guard_msgs in
#eval readGlobals globalIon

end Cortex.U8StringTest
