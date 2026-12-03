/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.StrOf
public import Strata.DL.Str.Utf16Props
public import Strata.DL.Str.Utf8Props
public import Strata.DL.Str.LeanStringProps

/-! # Conversions between the strings of the carriers

The conversions a program applies to move a string from one carrier to another, on the strings
of `Strata.DL.Str.StrOf`. There are three kinds:

* **inclusions** keep the list and read it in a carrier holding every element of the first:
  `smtToCp` (SMT-LIB's strings are code-point strings), `bytesToUnits`, `unitsToUnits32` and
  `cpToUnits32`;
* **checked restrictions** keep the list and read it in a smaller carrier, which holds it under a
  precondition a program states: `cpToSmt` (`inSmt`), `unitsToBytes` (`latin1`),
  `units32ToUnits` (`fitsUnits`) and `units32ToCp` (`fitsCodePoints`). Outside its precondition
  a restriction gives the empty string;
* **transcoders**: UTF-16 between code points and units (`encodeUtf16`, `decodeUtf16`), and
  UTF-8 between code points and bytes, strict, `surrogatepass` and `surrogateescape`
  (`encodeUtf8`, `encodeUtf8Esc`, `decodeUtf8`, `decodeUtf8Pass`, `decodeUtf8Esc`; see
  `Strata.DL.Str.Utf8`).

A Lean `String` is a code-point string of scalar values: `ofLeanString` and `toLeanString?`.
The properties are in `Strata.DL.Str.ConvertProps`.

These functions are total, but where Core states a precondition (the checked restrictions,
strict UTF-8 encoding of a scalar string, `surrogateescape` encoding of an `escOnly` string,
strict UTF-8 decoding of well-formed bytes), Core's evaluator applies them only to arguments that
satisfy it, and Core's semantics leaves the value on any other argument unspecified. The value
these functions give there (the empty string for a restriction) is a choice of this library, not
part of Core's meaning: an encoding of these Core functions must leave it free. -/

@[expose] public section

namespace Strata.Str

/-- Whether every element is below `0x10000`: the 32-bit unit strings that are UTF-16 unit
    strings. -/
def fitsUnits (s : List Nat) : Bool := Carrier.units.wf s

/-- Whether every element is below `0x110000`: the 32-bit unit strings that are code-point
    strings. -/
def fitsCodePoints (s : List Nat) : Bool := Carrier.codePoints.wf s

namespace StrOf

/-! ## Inclusions -/

/-- An SMT-LIB string, read as a code-point string. -/
def smtToCp (s : StrOf .smt) : StrOf .codePoints := widen (c := .codePoints) rfl s

/-- A byte string, read as a UTF-16 unit string. -/
def bytesToUnits (s : StrOf .bytes) : StrOf .units := widen (c := .units) rfl s

/-- A UTF-16 unit string, read as a 32-bit unit string. -/
def unitsToUnits32 (s : StrOf .units) : StrOf .units32 := widen (c := .units32) rfl s

/-- A code-point string, read as a 32-bit unit string. -/
def cpToUnits32 (s : StrOf .codePoints) : StrOf .units32 := widen (c := .units32) rfl s

/-! ## Checked restrictions -/

/-- The string of carrier `c` with the elements of `s`, when they fit `c`; the empty string
    otherwise. -/
def castD (c : Carrier) {d : Carrier} (s : StrOf d) : StrOf c := (cast? c s).getD (empty c)

/-- A code-point string in SMT-LIB's alphabet (`inSmt`), read as an SMT-LIB string. -/
def cpToSmt (s : StrOf .codePoints) : StrOf .smt := castD .smt s

/-- A UTF-16 unit string of units below `0x100` (`latin1`), read as a byte string. -/
def unitsToBytes (s : StrOf .units) : StrOf .bytes := castD .bytes s

/-- A 32-bit unit string of units below `0x10000` (`fitsUnits`), read as a UTF-16 unit
    string. -/
def units32ToUnits (s : StrOf .units32) : StrOf .units := castD .units s

/-- A 32-bit unit string of units below `0x110000` (`fitsCodePoints`), read as a code-point
    string. -/
def units32ToCp (s : StrOf .units32) : StrOf .codePoints := castD .codePoints s

/-! ## Transcoders -/

/-- The UTF-16 encoding of a code-point string, a lone surrogate written as itself. -/
def encodeUtf16 (s : StrOf .codePoints) : StrOf .units :=
  mk (_root_.Strata.Str.encodeUtf16 s.val) (encodeUtf16_wf s.property)

/-- The UTF-16 decoding of a unit string, a lone surrogate read as itself. -/
def decodeUtf16 (s : StrOf .units) : StrOf .codePoints :=
  mk (_root_.Strata.Str.decodeUtf16 s.val) (decodeUtf16_wf s.property)

/-- The UTF-8 encoding of a code-point string: strict on scalar values, `surrogatepass` on lone
    surrogates. -/
def encodeUtf8 (s : StrOf .codePoints) : StrOf .bytes :=
  mk (_root_.Strata.Str.encodeUtf8 s.val) (encodeUtf8_wf s.property)

/-- The `surrogateescape` UTF-8 encoding of a code-point string. -/
def encodeUtf8Esc (s : StrOf .codePoints) : StrOf .bytes :=
  mk (_root_.Strata.Str.encodeUtf8Esc s.val) (encodeUtf8Esc_wf s.property)

/-- The strict UTF-8 decoding of a byte string. -/
def decodeUtf8 (s : StrOf .bytes) : StrOf .codePoints :=
  mk (_root_.Strata.Str.decodeUtf8 s.val) (decodeUtf8_wf s.val)

/-- The `surrogatepass` UTF-8 decoding of a byte string. -/
def decodeUtf8Pass (s : StrOf .bytes) : StrOf .codePoints :=
  mk (_root_.Strata.Str.decodeUtf8Pass s.val) (decodeUtf8Pass_wf s.val)

/-- The `surrogateescape` UTF-8 decoding of a byte string. -/
def decodeUtf8Esc (s : StrOf .bytes) : StrOf .codePoints :=
  mk (_root_.Strata.Str.decodeUtf8Esc s.val) (decodeUtf8Esc_wf s.property)

/-! ## Lean strings -/

/-- The code-point string of a Lean string. -/
def ofLeanString (s : String) : StrOf .codePoints :=
  mk (_root_.Strata.Str.ofLeanString s) (codePoints_wf_of_scalar (scalar_ofLeanString s))

/-- The Lean string of a code-point string, when every element is a scalar value. -/
def toLeanString? (s : StrOf .codePoints) : Option String :=
  _root_.Strata.Str.toLeanString? s.val

end StrOf

end Strata.Str

end
