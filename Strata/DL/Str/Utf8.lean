/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.Predicates

/-! # UTF-8

`utf8Bytes` writes a code point as one to four bytes (a surrogate as the three bytes of its
value, as Python's `surrogatepass` does), and `encodeUtf8` a code-point string as the
concatenation of its code points' bytes. There are three encoders and three decoders:

* **strict**: `encodeUtf8` on a string of scalar values (`scalar`), and `decodeUtf8` on
  well-formed UTF-8 (`wfUtf8`): Unicode's UTF-8. Outside those preconditions, which a Core
  program states, `encodeUtf8` writes a lone surrogate as `surrogatepass` does and
  `decodeUtf8` reads each byte that starts no well-formed sequence as `U+FFFD`.
* **`surrogatepass`**: `encodeUtf8` itself on any code-point string, and `decodeUtf8Pass` on
  the bytes `wfUtf8Pass` accepts, which also reads the three-byte sequences of the surrogates
  `U+D800` to `U+DFFF`. Outside that precondition, where Python raises, it reads each byte
  that starts no sequence as `U+FFFD`.
* **`surrogateescape`** (PEP 383): `decodeUtf8Esc` reads each byte `b` that starts no
  well-formed sequence as the lone surrogate `U+DC00 + b`, and `encodeUtf8Esc` writes each
  code point `U+DC80` to `U+DCFF` back as the byte it stands for. Every byte string survives
  decoding then encoding (`encodeUtf8Esc_decodeUtf8Esc`).

All three decoders are `decodeUtf8With`, which reads one well-formed sequence at a time
(`utf8Two`, `utf8Three`, `utf8Four` of `Strata.DL.Str.Predicates`) and hands every other byte to
its error handler. The properties are in `Strata.DL.Str.Utf8Props`. -/

@[expose] public section

namespace Strata.Str

/-- The UTF-8 bytes of the code point `c`, below `0x110000`; a surrogate is written as the three
    bytes of its value. -/
def utf8Bytes (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 0x40, 0x80 + c % 0x40]
  else if c < 0x10000 then [0xE0 + c / 0x1000, 0x80 + c / 0x40 % 0x40, 0x80 + c % 0x40]
  else [0xF0 + c / 0x40000, 0x80 + c / 0x1000 % 0x40, 0x80 + c / 0x40 % 0x40, 0x80 + c % 0x40]

/-- Encode a code-point string as UTF-8: strict on a string of scalar values, and Python's
    `surrogatepass` on any other. -/
def encodeUtf8 (cs : List Nat) : List Nat := cs.flatMap utf8Bytes

/-- Whether `c` is one of the code points `U+DC80` to `U+DCFF` that `surrogateescape` decodes an
    undecodable byte to. -/
def isEscape (c : Nat) : Bool := 0xDC80 ≤ c && c ≤ 0xDCFF

/-- The bytes `surrogateescape` encodes the code point `c` to: the byte `c - 0xDC00` for an
    escape, and its UTF-8 bytes otherwise. -/
def utf8EscBytes (c : Nat) : List Nat := if isEscape c then [c - 0xDC00] else utf8Bytes c

/-- Encode a code-point string as UTF-8 with Python's `surrogateescape`: each code point
    `U+DC80` to `U+DCFF` is the byte it stands for, on a string satisfying `escOnly`. -/
def encodeUtf8Esc (cs : List Nat) : List Nat := cs.flatMap utf8EscBytes

/-- Decode UTF-8 from the left: each well-formed sequence (the three-byte sequences of the
    surrogates included when `surrogates` holds) is its code point, and every byte that starts
    none is `bad` of that byte. -/
def decodeUtf8With (surrogates : Bool) (bad : Nat → Nat) (bs : List Nat) : List Nat :=
  match bs with
  | [] => []
  | b0 :: rest =>
    if b0 < 0x80 then b0 :: decodeUtf8With surrogates bad rest
    else match _h1 : rest with
      | b1 :: rest1 =>
        if utf8Two b0 b1 then utf8Cp2 b0 b1 :: decodeUtf8With surrogates bad rest1
        else match _h2 : rest1 with
          | b2 :: rest2 =>
            if utf8Three surrogates b0 b1 b2 then
              utf8Cp3 b0 b1 b2 :: decodeUtf8With surrogates bad rest2
            else match _h3 : rest2 with
              | b3 :: rest3 =>
                if utf8Four b0 b1 b2 b3 then
                  utf8Cp4 b0 b1 b2 b3 :: decodeUtf8With surrogates bad rest3
                else bad b0 :: decodeUtf8With surrogates bad rest
              | [] => bad b0 :: decodeUtf8With surrogates bad rest
          | [] => bad b0 :: decodeUtf8With surrogates bad rest
      | [] => bad b0 :: decodeUtf8With surrogates bad rest
termination_by bs.length
decreasing_by all_goals (subst_vars; simp only [List.length_cons]; omega)

/-- The replacement character `U+FFFD`. -/
def replacementChar : Nat := 0xFFFD

/-- Strict UTF-8 decoding, on well-formed UTF-8 (`wfUtf8`); a byte that starts no well-formed
    sequence decodes to `U+FFFD`. -/
def decodeUtf8 (bs : List Nat) : List Nat := decodeUtf8With false (fun _ => replacementChar) bs

/-- Python's `surrogatepass` UTF-8 decoding, on the bytes `wfUtf8Pass` accepts: the three-byte
    sequences of the surrogates are read too; a byte that starts no sequence decodes to
    `U+FFFD`. -/
def decodeUtf8Pass (bs : List Nat) : List Nat :=
  decodeUtf8With true (fun _ => replacementChar) bs

/-- Python's `surrogateescape` UTF-8 decoding (PEP 383): a byte `b` that starts no well-formed
    sequence decodes to the lone surrogate `U+DC00 + b`. -/
def decodeUtf8Esc (bs : List Nat) : List Nat := decodeUtf8With false (0xDC00 + ·) bs

end Strata.Str

end
