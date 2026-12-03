/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.Ops

/-! # Predicates on strings

What a language guarantees, checks or ignores about its strings is a predicate on
values, which a front end assumes, asserts or leaves out at each program point.

*Pointwise* predicates say that every element is in a set: `scalar` (no surrogate,
below `0x110000`, which Lean's and Rust's characters are), `inSmt` (below `0x30000`,
SMT-LIB's alphabet), `escOnly` (scalar values and the `U+DC80` to `U+DCFF` that
Python's `surrogateescape` writes back as bytes), `ascii`, `latin1`, and
`noAstralHigh` (no high surrogate of a code point at or above `0x30000`). Every
operation of `Strata.DL.Str.Ops` that builds a string from its arguments keeps each
of them (`all_substr` and its siblings).

*Structural* predicates constrain neighbors: `wfUtf16` (every high surrogate directly
followed by a low one, and every low one directly preceded by a high one),
`noPairing` (no high surrogate directly followed by a low one), the condition under
which a code-point string survives a round trip through UTF-16, `wfUtf8` (the bytes are
well-formed UTF-8: a sequence of the byte sequences of Unicode's Table 3-7, so no overlong
form, no surrogate and nothing above `0x10FFFF`) and `wfUtf8Pass` (the same, the three-byte
sequences of the surrogates allowed). The tests of one UTF-8 sequence that
`wfUtf8With` uses (`utf8Two`, `utf8Three`, `utf8Four`) are also the decoder's
(`Strata.DL.Str.Utf8`).

The four lemmas here are one-line characterizations of the definitions, so they stay
beside them; the properties of `wfUtf8` are in `Strata.DL.Str.Utf8Props`. -/

@[expose] public section

namespace Strata.Str

/-- Whether `u` is a surrogate, `U+D800` to `U+DFFF`. -/
def isSurrogate (u : Nat) : Bool := 0xD800 ≤ u && u ≤ 0xDFFF

/-- Whether `u` is a high surrogate, `U+D800` to `U+DBFF`, the first half of a pair. -/
def isHighSurrogate (u : Nat) : Bool := 0xD800 ≤ u && u ≤ 0xDBFF

/-- Whether `u` is a low surrogate, `U+DC00` to `U+DFFF`, the second half of a pair. -/
def isLowSurrogate (u : Nat) : Bool := 0xDC00 ≤ u && u ≤ 0xDFFF

/-- Whether `u` is a Unicode scalar value: a code point that is not a surrogate. -/
def isScalarValue (u : Nat) : Bool := u < 0x110000 && !isSurrogate u

/-- Every element is a scalar value: the strings Lean's `String` and Rust's `str` hold. -/
def scalar (s : List Nat) : Bool := s.all isScalarValue

/-- Every element is below `0x30000`: the code-point strings SMT-LIB holds. -/
def inSmt (s : List Nat) : Bool := Carrier.smt.wf s

/-- Every element is a scalar value or one of the 128 code points `U+DC80` to `U+DCFF`
    that Python's `surrogateescape` decodes an undecodable byte to. -/
def escOnly (s : List Nat) : Bool :=
  s.all fun u => isScalarValue u || (0xDC80 ≤ u && u ≤ 0xDCFF)

/-- Every element is below `0x80`. -/
def ascii (s : List Nat) : Bool := s.all (· < 0x80)

/-- Every element is below `0x100`. -/
def latin1 (s : List Nat) : Bool := s.all (· < 0x100)

/-- No element is a high surrogate `U+D880` to `U+DBFF`: those are exactly the first
    halves of the UTF-16 pairs of the code points at or above `0x30000`. -/
def noAstralHigh (s : List Nat) : Bool := s.all fun u => !(0xD880 ≤ u && u ≤ 0xDBFF)

/-- No high surrogate is directly followed by a low one. -/
def noPairing : List Nat → Bool
  | a :: b :: rest => !(isHighSurrogate a && isLowSurrogate b) && noPairing (b :: rest)
  | _ => true

/-- Well-formed UTF-16: every high surrogate is directly followed by a low one, and
    every low surrogate directly preceded by a high one. -/
def wfUtf16 : List Nat → Bool
  | [] => true
  | [a] => !isSurrogate a
  | a :: b :: rest =>
    if isHighSurrogate a then isLowSurrogate b && wfUtf16 rest
    else !isLowSurrogate a && wfUtf16 (b :: rest)

/-! ## UTF-8 sequences

A well-formed UTF-8 sequence of two, three or four bytes is a lead byte and continuation bytes
(`0x80` to `0xBF`) whose payload is a code point that needs that many bytes, and, for three
bytes, no surrogate unless the decoder lets surrogates through (`surrogatepass`). This is
Unicode's Table 3-7, stated through the code point the bytes spell rather than through the
ranges of the second byte. -/

/-- Whether `b` is a continuation byte, `0x80` to `0xBF`. -/
def isCont (b : Nat) : Bool := 0x80 ≤ b && b ≤ 0xBF

/-- The code point the two-byte sequence `b0 b1` spells. -/
def utf8Cp2 (b0 b1 : Nat) : Nat := (b0 - 0xC0) * 0x40 + (b1 - 0x80)

/-- The code point the three-byte sequence `b0 b1 b2` spells. -/
def utf8Cp3 (b0 b1 b2 : Nat) : Nat := (b0 - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)

/-- The code point the four-byte sequence `b0 b1 b2 b3` spells. -/
def utf8Cp4 (b0 b1 b2 b3 : Nat) : Nat :=
  (b0 - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80)

/-- Whether `b0 b1` is a well-formed two-byte sequence: `U+0080` to `U+07FF`. -/
def utf8Two (b0 b1 : Nat) : Bool := 0xC2 ≤ b0 && b0 ≤ 0xDF && isCont b1

/-- Whether `b0 b1 b2` is a well-formed three-byte sequence: `U+0800` to `U+FFFF`, and no
    surrogate unless `surrogates` holds. -/
def utf8Three (surrogates : Bool) (b0 b1 b2 : Nat) : Bool :=
  0xE0 ≤ b0 && b0 ≤ 0xEF && isCont b1 && isCont b2 && 0x800 ≤ utf8Cp3 b0 b1 b2 &&
    (surrogates || !isSurrogate (utf8Cp3 b0 b1 b2))

/-- Whether `b0 b1 b2 b3` is a well-formed four-byte sequence: `U+10000` to `U+10FFFF`. -/
def utf8Four (b0 b1 b2 b3 : Nat) : Bool :=
  0xF0 ≤ b0 && b0 ≤ 0xF4 && isCont b1 && isCont b2 && isCont b3 &&
    0x10000 ≤ utf8Cp4 b0 b1 b2 b3 && utf8Cp4 b0 b1 b2 b3 < 0x110000

/-- Well-formed UTF-8: the bytes are a sequence of well-formed sequences of one (`0x00` to
    `0x7F`), two, three or four bytes, read from the left; the three-byte sequences of the
    surrogates count only when `surrogates` holds. -/
def wfUtf8With (surrogates : Bool) : List Nat → Bool
  | [] => true
  | b0 :: rest =>
    if b0 < 0x80 then wfUtf8With surrogates rest
    else match rest with
      | b1 :: rest1 =>
        if utf8Two b0 b1 then wfUtf8With surrogates rest1
        else match rest1 with
          | b2 :: rest2 =>
            if utf8Three surrogates b0 b1 b2 then wfUtf8With surrogates rest2
            else match rest2 with
              | b3 :: rest3 => utf8Four b0 b1 b2 b3 && wfUtf8With surrogates rest3
              | [] => false
          | [] => false
      | [] => false

/-- Well-formed UTF-8 (Unicode's Table 3-7): the bytes strict decoding accepts. -/
def wfUtf8 (bs : List Nat) : Bool := wfUtf8With false bs

/-- Well-formed UTF-8 where the three-byte sequences of the surrogates `U+D800` to `U+DFFF`
    are allowed too: the bytes Python's `surrogatepass` decoding accepts. -/
def wfUtf8Pass (bs : List Nat) : Bool := wfUtf8With true bs

/-- A string is `scalar` exactly when every element is a scalar value. -/
theorem scalar_iff (s : List Nat) : scalar s = true ↔ ∀ u ∈ s, isScalarValue u = true :=
  List.all_eq_true

/-- A string is `inSmt` exactly when every element is below `0x30000`. -/
theorem inSmt_iff (s : List Nat) : inSmt s = true ↔ ∀ u ∈ s, u < 0x30000 := by
  rw [inSmt, Carrier.wf_iff, Carrier.bound]

/-- A scalar value is a valid Lean `Char`, and conversely. -/
theorem isScalarValue_iff_isValidChar (u : Nat) : isScalarValue u = true ↔ u.isValidChar := by
  simp only [isScalarValue, isSurrogate, Nat.isValidChar, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- A string of scalar values is a code-point string. -/
theorem codePoints_wf_of_scalar {s : List Nat} (h : scalar s = true) :
    Carrier.codePoints.wf s = true := by
  rw [scalar_iff] at h
  rw [Carrier.wf_iff, Carrier.bound]
  intro u hu
  have hsv := h u hu
  simp only [isScalarValue, Bool.and_eq_true, decide_eq_true_eq] at hsv
  exact hsv.1

end Strata.Str

end
