/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Util.String
public import Strata.DL.Util.SmtStr

public section

namespace Strata.SMT.StringLit

/-!
# SMT-LIB string literals

SMT-LIB strings contain code points from `0x0` through `0x2FFFF`. Printable ASCII
characters other than `"` and `\` may stand for themselves; every other character is
written as a `\u{...}` escape. Rejecting values outside the alphabet preserves string
identity instead of silently sending a different value to the solver.
-/

/-- The largest code point in the alphabet of SMT-LIB's `String` sort. -/
def maxCodePoint : Nat := 0x2FFFF

namespace Chars

/-- Whether `c` may stand for itself inside an SMT-LIB string literal. -/
def emitAsSelf (c : Char) : Bool :=
  0x20 ≤ c.toNat && c.toNat ≤ 0x7E && c != '"' && c != '\\'

/-- Whether `c` belongs to the SMT-LIB `String` alphabet. -/
def inAlphabet (c : Char) : Bool := c.toNat ≤ maxCodePoint

/-! ### Surrogate stand-ins (internal to the SMT text layer)

    An SMT-LIB string can hold a surrogate (`0xD800`-`0xDFFF`); a Lean `Char` cannot. The
    printer and the reader pass an SMT string through the SMT dialect's `Str`, which is a Lean
    `String`, so a surrogate travels there as a stand-in character: `0xD800 + k` as
    `surrogateBase + k`, in Supplementary Private Use Area-B, above every code point an SMT
    string holds. The escaper prints a stand-in as its surrogate's `\u{…}` escape, and the
    decoder reads such an escape as the stand-in. A raw (unescaped) character at or above
    `0x30000` in solver text is rejected, so a stand-in only ever comes from an escape.

    Stand-ins exist only because `Str` is a Lean `String`; making the dialect's string literal
    an `SmtStr` would remove them (a possible follow-up). Nothing outside this layer should see
    one: error messages and Core's own printing use `SmtStr.toLiteral` or `SmtStr.toString?`,
    never `toCarrier`. -/

/-- The stand-in for `0xD800`. -/
def surrogateBase : Nat := 0x10F800

/-- Whether `c` stands for a surrogate. -/
def isStandIn (c : Char) : Bool := surrogateBase ≤ c.toNat

/-- The character carrying the code point `n` (a surrogate's stand-in when `n` is one). -/
def ofCp (n : Nat) : Char :=
  if 0xD800 ≤ n && n ≤ 0xDFFF then Char.ofNat (n - 0xD800 + surrogateBase) else Char.ofNat n

/-- The code point a carried character stands for. -/
def toCp (c : Char) : Nat :=
  if isStandIn c then c.toNat - surrogateBase + 0xD800 else c.toNat

/-- The shortest lowercase hexadecimal spelling of `n`. -/
def hexDigits (n : Nat) : List Char :=
  let width := (Nat.toDigits 16 n).length
  (_root_.hexDigits width n).map Char.toLower

/-- Escape one character as `\\u{h…}`, giving a stand-in its surrogate's code point. -/
def esc (c : Char) : List Char :=
  '\\' :: 'u' :: '{' :: (hexDigits (toCp c) ++ ['}'])

/-- Escape every character that cannot stand for itself. -/
def escape (cs : List Char) : List Char :=
  cs.flatMap fun c => if emitAsSelf c then [c] else esc c

end Chars

/-- Check that every character can occur in an SMT-LIB string. -/
def validate (s : String) : Except String Unit :=
  match s.toList.find? (fun c => !Chars.inAlphabet c) with
  | some c =>
    .error s!"string literal contains code point U+\
      {String.ofList (Chars.hexDigits c.toNat)}, which is outside the alphabet of \
      SMT-LIB's String sort (0x0-0x2FFFF) and has no literal spelling"
  | none => .ok ()

/-- Whether `s` passes `validate`. -/
def isValid (s : String) : Bool := (validate s).isOk

/-- The body of an SMT-LIB string literal, without its surrounding quotes. -/
def escapeBody (s : String) : Except String String := do
  validate s
  return String.ofList (Chars.escape s.toList)

/-- Render a raw string as a complete SMT-LIB string literal. -/
def toSMTString (s : String) : Except String String :=
  return "\"" ++ (← escapeBody s) ++ "\""

/-- Escape every character that cannot stand for itself and wrap the result in SMT-LIB quotes. -/
def escapeSMTStringLit (s : String) : String :=
  "\"" ++ String.ofList (Chars.escape s.toList) ++ "\""

/-- Replace characters outside the SMT-LIB string alphabet with visible code-point markers. -/
private def makeDiagnosticSafe (s : String) : String :=
  String.ofList <| s.toList.flatMap fun c =>
    if Chars.inAlphabet c then [c]
    else s!"<U+{String.ofList (Chars.hexDigits c.toNat)}>".toList

/-- Render arbitrary diagnostic text without allowing string encoding to hide the original error. -/
def toDiagnosticSMTString (s : String) : String :=
  escapeSMTStringLit (makeDiagnosticSafe s)

/-!
## Reading SMT-LIB string literals

A solver's answer is text we did not write, so the decoder must agree with the
producer about both character values and literal boundaries. SMT-LIB differs
from Lean here: `\n` denotes two characters, `""` denotes one quote, and `\"`
is a backslash followed by the closing quote.

The decoder accepts SMT-LIB's braced and four-digit Unicode escapes, a surrogate included
(as its stand-in, `Chars.surrogateBase`), and rejects malformed escapes, values above
`maxCodePoint`, and unterminated literals. Rejecting ambiguous solver output is safer than
accepting a counterexample containing a different string from the one the solver meant.
-/

/-- The character a `\u` escape denotes (a surrogate's stand-in for a surrogate), or an error
    naming why it has none. -/
private def escapeChar (n : Nat) : Except String Char :=
  if n ≤ maxCodePoint then
    .ok (Chars.ofCp n)
  else
    .error s!"string literal escapes the code point \
      U+{String.ofList (Nat.toDigits 16 n)}, which is outside the alphabet of SMT-LIB's \
      String sort (0x0-0x2FFFF)"

/-- Read a `\u{h…h}` body after consuming `\u{`. -/
private partial def takeBracedHex (input : String) (pos : String.Pos.Raw)
    (acc count : Nat) : Option (Nat × String.Pos.Raw) :=
  if pos = input.rawEndPos then
    none
  else
    let c := pos.get input
    let next := pos.next input
    if c = '}' then
      if count = 0 then none else some (acc, next)
    else
      match hexDigitValue? c with
      | some v =>
        if count ≥ 5 then none else takeBracedHex input next (acc * 16 + v) (count + 1)
      | none => none

private def takeHexDigits (input : String) (pos : String.Pos.Raw) :
    (count : Nat) → Option (Nat × String.Pos.Raw)
  | 0 => some (0, pos)
  | count + 1 =>
    if pos = input.rawEndPos then
      none
    else
      match hexDigitValue? (pos.get input) with
      | none => none
      | some digit =>
        match takeHexDigits input (pos.next input) count with
        | none => none
        | some (suffix, stopPos) => some (digit * 16 ^ count + suffix, stopPos)

/-- Read a `\u` escape after consuming the `\u`. -/
private def decodeUEscape (input : String) (pos : String.Pos.Raw) :
    Except String (Char × String.Pos.Raw) :=
  if pos = input.rawEndPos then
    .error "truncated `\\u` escape at the end of a string literal"
  else if pos.get input = '{' then
    match takeBracedHex input (pos.next input) 0 0 with
    | some (n, stopPos) => (escapeChar n).map (·, stopPos)
    | none =>
      .error "malformed `\\u{…}` in a string literal: expected one to five hex digits \
             and a closing `}`"
  else
    match takeHexDigits input pos 4 with
    | some (n, stopPos) => (escapeChar n).map (·, stopPos)
    | none =>
      .error "malformed `\\u` in a string literal: expected `{` or exactly four hex digits"

private partial def decodeAux (input : String) (pos : String.Pos.Raw)
    (acc : List Char) : Except String (String × String.Pos.Raw) :=
  if pos = input.rawEndPos then
    .error "unterminated string literal: the input ends before the closing `\"`"
  else
    let c := pos.get input
    let next := pos.next input
    if c = '"' then
      if next != input.rawEndPos && next.get input = '"' then
        decodeAux input (next.next input) ('"' :: acc)
      else
        .ok (String.ofList acc.reverse, next)
    else if c = '\\' && next != input.rawEndPos && next.get input = 'u' then
      match decodeUEscape input (next.next input) with
      | .error e => .error e
      | .ok (escaped, stopPos) => decodeAux input stopPos (escaped :: acc)
    else if !Chars.inAlphabet c then
      .error s!"string literal contains the raw code point \
        U+{String.ofList (Chars.hexDigits c.toNat)}, which is outside the alphabet of \
        SMT-LIB's String sort (0x0-0x2FFFF)"
    else
      decodeAux input next (c :: acc)

/--
Decode the SMT-LIB string literal at `startPos`, returning its value and the
position immediately after its closing `"`.
-/
def decodeSMTStringLit (input : String) (startPos : String.Pos.Raw := 0) :
    Except String (String × String.Pos.Raw) :=
  if startPos = input.rawEndPos || startPos.get input != '"' then
    .error "expected a string literal to begin with `\"`"
  else
    decodeAux input (startPos.next input) []

/-- Decode a string expected to contain exactly one complete SMT-LIB literal. -/
def unescapeSMTStringLit (s : String) : Except String String :=
  match decodeSMTStringLit s with
  | .error e => .error e
  | .ok (v, stopPos) =>
    if stopPos = s.rawEndPos then
      .ok v
    else
      .error "unexpected characters after the closing `\"` of a string literal"

/-- A semantic value that cannot be serialized as SMT-LIB text. Keeping the
serialization site structured lets callers classify it without inspecting a
human-readable error message. -/
inductive EncodingError where
  | termSerialization (detail : String)
  | typeSerialization (detail : String)
  /-- A datatype that no SMT-LIB declaration can state, such as one recursing through a
      function type. -/
  | datatypeDeclaration (detail : String)
  deriving Repr, BEq

instance : ToString EncodingError where
  toString
    | .termSerialization detail =>
      s!"SMT text encoding failed: term serialization: {detail}"
    | .typeSerialization detail =>
      s!"SMT text encoding failed: type serialization: {detail}"
    | .datatypeDeclaration detail => detail

/-- The `Str` text carrying an SMT string: each code point as `Chars.ofCp` gives it, read from
    the packed bytes.
    **Only for the SMT dialect's printer** (`SMTDDM.translateFromTerm`): the result may hold
    surrogate stand-ins, so it is not a meaningful Lean string. Elsewhere use
    `SmtStr.toLiteral` or `SmtStr.toString?`. (Not `private`: the printer is another module.) -/
def toCarrier (s : SmtStr) : String :=
  Str.StrOf.foldl (fun acc n => acc.push (Chars.ofCp n)) "" s

/-- The SMT string a `Str` text carries, when every character is in the alphabet or a stand-in.
    **Only for the SMT dialect's reader**, on text the decoder produced; the inverse of
    `toCarrier`. -/
def ofCarrier? (t : String) : Option SmtStr :=
  if t.toList.all fun c => Chars.inAlphabet c || Chars.isStandIn c then
    SmtStr.ofList? (t.toList.map Chars.toCp)
  else none

end Strata.SMT.StringLit
