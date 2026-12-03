/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Str

meta section

/-! # Tests for the conversions between carriers

UTF-8 in its three variants, UTF-16, the inclusions and checked restrictions, the validity
predicates, and Lean strings, on edge cases: a lone surrogate, the two lone surrogates
`[0xD83D, 0xDE00]` beside the code point `0x1F600` they pair to in UTF-16, overlong forms, an
encoded surrogate, a truncated sequence, bytes that start no sequence, and the largest code
point. Every expected value is CPython's (`str.encode` and `bytes.decode` with `"strict"`,
`"surrogatepass"` and `"surrogateescape"`, checked with CPython 3.13), except where Python raises
and the Lean function, which is total, gives `U+FFFD` instead (marked "raises in Python"). -/

namespace Strata.Str.ConvertTests

/-- The code points of a Lean string. -/
private def u (s : String) : List Nat := ofLeanString s

/-! ## UTF-8 encoding -/

-- `A`, `é`, `€`, `😀`: one, two, three and four bytes.
#guard encodeUtf8 [0x41, 0xE9, 0x20AC, 0x1F600] =
  [0x41, 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80]
-- The boundaries of each length, and the largest code point.
#guard encodeUtf8 [0x7F, 0x80, 0x7FF, 0x800, 0xFFFF, 0x10000, 0x10FFFF] =
  [0x7F, 0xC2, 0x80, 0xDF, 0xBF, 0xE0, 0xA0, 0x80, 0xEF, 0xBF, 0xBF, 0xF0, 0x90, 0x80, 0x80,
    0xF4, 0x8F, 0xBF, 0xBF]
-- Lone surrogates (`surrogatepass`): three bytes each, so the two lone surrogates of `😀`'s UTF-16
-- pair are six bytes, not `😀`'s four.
#guard encodeUtf8 [0xD83D, 0xDE00] = [0xED, 0xA0, 0xBD, 0xED, 0xB8, 0x80]
#guard encodeUtf8 [0x1F600] = [0xF0, 0x9F, 0x98, 0x80]
-- `surrogateescape` writes `U+DC80` to `U+DCFF` as single bytes, and everything else as UTF-8.
#guard encodeUtf8Esc [0x61, 0xDC80, 0xDCFF, 0xE9] = [0x61, 0x80, 0xFF, 0xC3, 0xA9]
-- The predicates of the preconditions.
#guard scalar [0x61, 0x10FFFF] && !scalar [0xD800] && escOnly [0xDC80, 0x61] && !escOnly [0xDC7F]

/-! ## UTF-8 decoding -/

#guard decodeUtf8 [0x41, 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80] =
  [0x41, 0xE9, 0x20AC, 0x1F600]
#guard wfUtf8 [0x41, 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80]

/-- The decodings of `bs` under the three variants: strict, `surrogatepass`, `surrogateescape`;
    and whether `bs` is well-formed UTF-8. -/
private def decodings (bs : List Nat) : List (List Nat) × Bool :=
  ([decodeUtf8 bs, decodeUtf8Pass bs, decodeUtf8Esc bs], wfUtf8 bs)

-- An encoded surrogate: strict and `surrogateescape` refuse it (strict raises in Python, and
-- each byte escapes), `surrogatepass` reads it.
#guard decodings [0xED, 0xA0, 0x80] =
  ([[0xFFFD, 0xFFFD, 0xFFFD], [0xD800], [0xDCED, 0xDCA0, 0xDC80]], false)
-- The six bytes of the two lone surrogates read back as two lone surrogates under
-- `surrogatepass`, not as `😀`.
#guard (decodings [0xED, 0xA0, 0xBD, 0xED, 0xB8, 0x80]).1[1]! = [0xD83D, 0xDE00]
-- Overlong forms of `/` (`C0 AF`, `E0 80 AF`), a byte that starts no sequence (`F5`), a truncated
-- sequence and a code point above `0x10FFFF` all raise in Python under strict and
-- `surrogatepass`; `surrogateescape` escapes each byte of the sequence, and decoding continues
-- with the next byte.
#guard decodings [0xC0, 0xAF] = ([[0xFFFD, 0xFFFD], [0xFFFD, 0xFFFD], [0xDCC0, 0xDCAF]], false)
#guard decodings [0xE0, 0x80, 0xAF] =
  ([[0xFFFD, 0xFFFD, 0xFFFD], [0xFFFD, 0xFFFD, 0xFFFD], [0xDCE0, 0xDC80, 0xDCAF]], false)
#guard decodings [0xF5, 0x61] = ([[0xFFFD, 0x61], [0xFFFD, 0x61], [0xDCF5, 0x61]], false)
-- A truncated sequence.
#guard decodings [0xE2, 0x82, 0x61] =
  ([[0xFFFD, 0xFFFD, 0x61], [0xFFFD, 0xFFFD, 0x61], [0xDCE2, 0xDC82, 0x61]], false)
-- Above `0x10FFFF` (`F4 90 80 80`).
#guard (decodings [0xF4, 0x90, 0x80, 0x80]).2 = false
#guard (decodings [0xF4, 0x8F, 0xBF, 0xBF]).1[0]! = [0x10FFFF]

/-! ## Round trips -/

-- `surrogateescape` decoding then encoding gives back any bytes (`encodeUtf8Esc_decodeUtf8Esc`).
#guard [[0xED, 0xA0, 0x80], [0xC0, 0xAF], [0xFF, 0xFE, 0x61], [0xE2, 0x82], [0xF0, 0x9F, 0x98, 0x80]].all
  fun bs => encodeUtf8Esc (decodeUtf8Esc bs) == bs
-- Strict and `surrogatepass` encoding then decoding give back their strings
-- (`decodeUtf8_encodeUtf8`, `decodeUtf8Pass_encodeUtf8`).
#guard decodeUtf8 (encodeUtf8 (u ("a é € 😀 " ++ String.singleton (Char.ofNat 0x10FFFF)))) =
  u ("a é € 😀 " ++ String.singleton (Char.ofNat 0x10FFFF))
#guard decodeUtf8Pass (encodeUtf8 [0xD83D, 0xDE00, 0xDFFF, 0x1F600]) = [0xD83D, 0xDE00, 0xDFFF, 0x1F600]
-- `surrogateescape` encoding then decoding does not give back every `escOnly` string: the escapes
-- of `é`'s two bytes encode to them, which decode to `é` (PEP 383).
#guard decodeUtf8Esc (encodeUtf8Esc [0xDCC3, 0xDCA9]) = [0xE9]

/-! ## UTF-16 -/

-- The two lone surrogates and `😀` encode to the same units, which decode to `😀`.
#guard encodeUtf16 [0xD83D, 0xDE00] = [0xD83D, 0xDE00]
#guard encodeUtf16 [0x1F600] = [0xD83D, 0xDE00]
#guard decodeUtf16 [0xD83D, 0xDE00] = [0x1F600]
-- A lone surrogate, high or low, is read and written as itself.
#guard decodeUtf16 [0xDE00, 0xD83D] = [0xDE00, 0xD83D]
#guard wfUtf16 [0xD83D, 0xDE00] && !wfUtf16 [0xDE00, 0xD83D] && noPairing [0xDE00, 0xD83D]
#guard !noPairing [0xD83D, 0xDE00]

/-! ## Inclusions, restrictions and predicates on the strings of the carriers -/

/-- The SMT-LIB string `a😀`. -/
private def smtA : StrOf .smt := StrOf.mk [0x61, 0x1F600] rfl

-- An inclusion keeps the list; restricting gives the string back.
#guard (StrOf.smtToCp smtA).val = u "a😀" && StrOf.cpToSmt (StrOf.smtToCp smtA) = smtA

-- Restrictions under their preconditions keep the list, and give the empty string outside them.
#guard (StrOf.cpToSmt (StrOf.mk [0x61, 0x2FFFF] rfl)).val = [0x61, 0x2FFFF]
#guard (StrOf.cpToSmt (StrOf.mk [0x61, 0x30000] rfl)).val = []
#guard (StrOf.unitsToBytes (StrOf.mk [0xFF] rfl)).val = [0xFF]
#guard (StrOf.units32ToUnits (StrOf.mk [0xFFFF, 0x10000] rfl)).val = []
#guard (StrOf.units32ToCp (StrOf.mk [0x10FFFF] rfl)).val = [0x10FFFF]
#guard inSmt [0x2FFFF] && !inSmt [0x30000] && fitsUnits [0xFFFF] && !fitsCodePoints [0x110000]
#guard ascii [0x7F] && !ascii [0x80] && latin1 [0xFF] && !latin1 [0x100]
#guard noAstralHigh [0xD87F] && !noAstralHigh [0xD880]

/-! ## Lean strings -/

#guard StrOf.toLeanString? (StrOf.ofLeanString "a😀") = some "a😀"
#guard StrOf.toLeanString? (StrOf.mk [0x61, 0xD800] rfl) = none
-- The UTF-8 bytes of a Lean string are Lean's own.
#guard ["", "a", "é€😀" ++ String.singleton (Char.ofNat 0x10FFFF)].all fun s =>
  encodeUtf8 (ofLeanString s) == s.toUTF8.toList.map (·.toNat)

end Strata.Str.ConvertTests

end
