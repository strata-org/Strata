/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.Utf8
public import Strata.DL.Str.CarrierProps

/-! # Properties of UTF-8 encoding and decoding

Key theorems:

* `decodeUtf8With_utf8Bytes`: decoding the bytes of a code point the decoder accepts (below
  `0x110000`, and not a surrogate unless it lets surrogates through), then anything, gives the
  code point, then the decoding of the rest;
* `decodeUtf8_encodeUtf8`: strict encoding then decoding is the identity on scalar strings, and
  `decodeUtf8Pass_encodeUtf8` the same for `surrogatepass` on every code-point string;
* `encodeUtf8_injective`: UTF-8 encoding is injective on scalar strings, and
  `encodeUtf8_injective_pass` on every code-point string (`surrogatepass`);
* `encodeUtf8Esc_decodeUtf8Esc`: `surrogateescape` decoding then encoding is the identity on
  every byte string;
* `wfUtf8_encodeUtf8`: the strict encoding of a scalar string is well-formed UTF-8;
* `encodeUtf8_wf`, `encodeUtf8Esc_wf` and `decodeUtf8With_wf`: the encoders give byte strings,
  and the decoders code-point strings. -/

@[expose] public section

namespace Strata.Str

/-! ## Encoding -/

/-- The empty string encodes to no bytes. -/
@[simp] theorem encodeUtf8_nil : encodeUtf8 [] = [] := rfl

/-- A code point's bytes come first, then the rest's. -/
@[simp] theorem encodeUtf8_cons (c : Nat) (cs : List Nat) :
    encodeUtf8 (c :: cs) = utf8Bytes c ++ encodeUtf8 cs := by
  simp [encodeUtf8]

/-- The `surrogateescape` encoding of a code point comes first, then the rest's. -/
@[simp] theorem encodeUtf8Esc_cons (c : Nat) (cs : List Nat) :
    encodeUtf8Esc (c :: cs) = utf8EscBytes c ++ encodeUtf8Esc cs := by
  simp [encodeUtf8Esc]

/-- The bytes of a code point below `0x110000` are bytes. -/
private theorem utf8Bytes_wf {c : Nat} (h : c < 0x110000) : Carrier.bytes.wf (utf8Bytes c) = true := by
  unfold utf8Bytes
  rw [Carrier.wf_iff, Carrier.bound]
  split
  · simp; omega
  split
  · simp; omega
  split
  · simp; omega
  · simp; omega

/-- The UTF-8 encoding of a code-point string is a byte string. -/
theorem encodeUtf8_wf {cs : List Nat} (h : Carrier.codePoints.wf cs = true) :
    Carrier.bytes.wf (encodeUtf8 cs) = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [Carrier.wf_cons_iff, Carrier.bound] at h
    rw [encodeUtf8_cons, Carrier.wf_append, utf8Bytes_wf h.1, ih h.2, Bool.and_self]

/-- The `surrogateescape` encoding of a code-point string is a byte string. -/
theorem encodeUtf8Esc_wf {cs : List Nat} (h : Carrier.codePoints.wf cs = true) :
    Carrier.bytes.wf (encodeUtf8Esc cs) = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [Carrier.wf_cons_iff, Carrier.bound] at h
    rw [encodeUtf8Esc_cons, Carrier.wf_append, ih h.2, Bool.and_true]
    unfold utf8EscBytes
    split
    · rename_i he
      simp only [isEscape, Bool.and_eq_true, decide_eq_true_eq] at he
      rw [Carrier.wf_iff, Carrier.bound]
      simp; omega
    · exact utf8Bytes_wf h.1

/-! ## Decoding the bytes of one code point -/

/-- The bytes of a code point below `0x80` decode to it. -/
private theorem decode_one {surr : Bool} {bad : Nat → Nat} {c : Nat} (h : c < 0x80)
    (rest : List Nat) :
    decodeUtf8With surr bad (c :: rest) = c :: decodeUtf8With surr bad rest := by
  rw [decodeUtf8With.eq_def]
  simp [h]

/-- The two bytes of a code point from `0x80` to `0x7FF` decode to it. -/
private theorem decode_two {surr : Bool} {bad : Nat → Nat} {c : Nat} (h1 : ¬ c < 0x80)
    (h2 : c < 0x800) (rest : List Nat) :
    decodeUtf8With surr bad ([0xC0 + c / 0x40, 0x80 + c % 0x40] ++ rest) =
      c :: decodeUtf8With surr bad rest := by
  have hlead : ¬ 0xC0 + c / 0x40 < 0x80 := by omega
  have htwo : utf8Two (0xC0 + c / 0x40) (0x80 + c % 0x40) = true := by
    simp only [utf8Two, isCont, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hcp : utf8Cp2 (0xC0 + c / 0x40) (0x80 + c % 0x40) = c := by
    unfold utf8Cp2; omega
  rw [List.cons_append, List.cons_append, List.nil_append, decodeUtf8With.eq_def]
  simp only [hlead, ↓reduceIte, htwo, hcp]

/-- The three bytes of a code point from `0x800` to `0xFFFF` decode to it, when it is not a
    surrogate or the decoder lets surrogates through. -/
private theorem decode_three {surr : Bool} {bad : Nat → Nat} {c : Nat} (h1 : ¬ c < 0x800)
    (h2 : c < 0x10000) (hs : surr = true ∨ isSurrogate c = false) (rest : List Nat) :
    decodeUtf8With surr bad
        ([0xE0 + c / 0x1000, 0x80 + c / 0x40 % 0x40, 0x80 + c % 0x40] ++ rest) =
      c :: decodeUtf8With surr bad rest := by
  have hlead : ¬ 0xE0 + c / 0x1000 < 0x80 := by omega
  have htwo : utf8Two (0xE0 + c / 0x1000) (0x80 + c / 0x40 % 0x40) = false := by
    simp only [utf8Two, isCont, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have hcp : utf8Cp3 (0xE0 + c / 0x1000) (0x80 + c / 0x40 % 0x40) (0x80 + c % 0x40) = c := by
    unfold utf8Cp3; omega
  have hthree :
      utf8Three surr (0xE0 + c / 0x1000) (0x80 + c / 0x40 % 0x40) (0x80 + c % 0x40) = true := by
    simp only [utf8Three, hcp, isCont, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true']
    refine ⟨by omega, ?_⟩
    rcases hs with hs | hs
    · exact .inl hs
    · exact .inr hs
  rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append, decodeUtf8With.eq_def]
  simp only [hlead, ↓reduceIte, htwo, Bool.false_eq_true, hthree, hcp]

/-- The four bytes of a code point from `0x10000` to `0x10FFFF` decode to it. -/
private theorem decode_four {surr : Bool} {bad : Nat → Nat} {c : Nat} (h1 : ¬ c < 0x10000)
    (h2 : c < 0x110000) (rest : List Nat) :
    decodeUtf8With surr bad ([0xF0 + c / 0x40000, 0x80 + c / 0x1000 % 0x40,
        0x80 + c / 0x40 % 0x40, 0x80 + c % 0x40] ++ rest) =
      c :: decodeUtf8With surr bad rest := by
  have hlead : ¬ 0xF0 + c / 0x40000 < 0x80 := by omega
  have htwo : utf8Two (0xF0 + c / 0x40000) (0x80 + c / 0x1000 % 0x40) = false := by
    simp only [utf8Two, isCont, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have hthree : utf8Three surr (0xF0 + c / 0x40000) (0x80 + c / 0x1000 % 0x40)
      (0x80 + c / 0x40 % 0x40) = false := by
    simp only [utf8Three, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have hcp : utf8Cp4 (0xF0 + c / 0x40000) (0x80 + c / 0x1000 % 0x40) (0x80 + c / 0x40 % 0x40)
      (0x80 + c % 0x40) = c := by
    unfold utf8Cp4; omega
  have hfour : utf8Four (0xF0 + c / 0x40000) (0x80 + c / 0x1000 % 0x40) (0x80 + c / 0x40 % 0x40)
      (0x80 + c % 0x40) = true := by
    simp only [utf8Four, hcp, isCont, Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
    decodeUtf8With.eq_def]
  simp only [hlead, ↓reduceIte, htwo, Bool.false_eq_true, hthree, hfour, hcp]

/-- Decoding the bytes of a code point the decoder accepts (below `0x110000`, and not a
    surrogate unless `surr` lets surrogates through), then any bytes, gives the code point, then
    the decoding of those bytes. -/
theorem decodeUtf8With_utf8Bytes {surr : Bool} {bad : Nat → Nat} {c : Nat} (h : c < 0x110000)
    (hs : surr = true ∨ isSurrogate c = false) (rest : List Nat) :
    decodeUtf8With surr bad (utf8Bytes c ++ rest) = c :: decodeUtf8With surr bad rest := by
  unfold utf8Bytes
  split
  · rename_i h1; exact decode_one h1 rest
  split
  · rename_i h1 h2; exact decode_two h1 h2 rest
  split
  · rename_i h1 h2 h3; exact decode_three h2 h3 hs rest
  · rename_i h1 h2 h3; exact decode_four h3 h rest

/-! ## Round trips -/

/-- Decoding the bytes of a string of code points the decoder accepts gives the string back. -/
private theorem decodeUtf8With_encodeUtf8 {surr : Bool} {bad : Nat → Nat} :
    ∀ {cs : List Nat}, (∀ c ∈ cs, c < 0x110000 ∧ (surr = true ∨ isSurrogate c = false)) →
      decodeUtf8With surr bad (encodeUtf8 cs) = cs
  | [], _ => by rw [encodeUtf8_nil, decodeUtf8With.eq_def]
  | c :: cs, h => by
    have hc := h c List.mem_cons_self
    rw [encodeUtf8_cons, decodeUtf8With_utf8Bytes hc.1 hc.2,
      decodeUtf8With_encodeUtf8 (fun d hd => h d (List.mem_cons_of_mem c hd))]

/-- Strict UTF-8 encoding then decoding gives back every string of scalar values. -/
theorem decodeUtf8_encodeUtf8 {cs : List Nat} (h : scalar cs = true) :
    decodeUtf8 (encodeUtf8 cs) = cs := by
  refine decodeUtf8With_encodeUtf8 fun c hc => ?_
  have hsv := (scalar_iff cs).mp h c hc
  simp only [isScalarValue, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsv
  exact ⟨hsv.1, .inr hsv.2⟩

/-- `surrogatepass` UTF-8 encoding then decoding gives back every code-point string, lone
    surrogates included. -/
theorem decodeUtf8Pass_encodeUtf8 {cs : List Nat} (h : Carrier.codePoints.wf cs = true) :
    decodeUtf8Pass (encodeUtf8 cs) = cs := by
  refine decodeUtf8With_encodeUtf8 fun c hc => ?_
  rw [Carrier.wf_iff, Carrier.bound] at h
  exact ⟨h c hc, .inl rfl⟩

/-- UTF-8 encoding is injective on strings of scalar values. -/
theorem encodeUtf8_injective {cs ds : List Nat} (hcs : scalar cs = true) (hds : scalar ds = true)
    (h : encodeUtf8 cs = encodeUtf8 ds) : cs = ds := by
  rw [← decodeUtf8_encodeUtf8 hcs, ← decodeUtf8_encodeUtf8 hds, h]

/-- `surrogatepass` UTF-8 encoding is injective on code-point strings. -/
theorem encodeUtf8_injective_pass {cs ds : List Nat} (hcs : Carrier.codePoints.wf cs = true)
    (hds : Carrier.codePoints.wf ds = true) (h : encodeUtf8 cs = encodeUtf8 ds) : cs = ds := by
  rw [← decodeUtf8Pass_encodeUtf8 hcs, ← decodeUtf8Pass_encodeUtf8 hds, h]

/-! ## `surrogateescape` -/

/-- A code point decoded from a well-formed sequence is no escape: it is below `0x800`, a
    non-surrogate below `0x10000`, or at or above `0x10000`. -/
private theorem isEscape_false {c : Nat} (h : c < 0x800 ∨ isSurrogate c = false ∨ 0x10000 ≤ c) :
    isEscape c = false := by
  simp only [isEscape, isSurrogate, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h ⊢
  omega

/-- The `surrogateescape` bytes of a code point that is no escape are its UTF-8 bytes. -/
private theorem utf8EscBytes_of_not_escape {c : Nat} (h : isEscape c = false) :
    utf8EscBytes c = utf8Bytes c := by
  simp [utf8EscBytes, h]

/-- A byte `b` from `0x80` to `0xFF` escapes to the code point `U+DC00 + b`, which encodes back
    to `b`. -/
private theorem utf8EscBytes_escape {b : Nat} (h1 : ¬ b < 0x80) (h2 : b < 0x100) :
    utf8EscBytes (0xDC00 + b) = [b] := by
  have he : isEscape (0xDC00 + b) = true := by
    simp only [isEscape, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [utf8EscBytes, he, ↓reduceIte, List.cons.injEq, and_true]
  omega

/-- The bytes a well-formed two-byte sequence spells are the sequence. -/
private theorem utf8Bytes_cp2 {b0 b1 : Nat} (h : utf8Two b0 b1 = true) :
    utf8Bytes (utf8Cp2 b0 b1) = [b0, b1] := by
  simp only [utf8Two, isCont, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold utf8Bytes utf8Cp2
  have h1 : ¬ (b0 - 0xC0) * 0x40 + (b1 - 0x80) < 0x80 := by omega
  have h2 : (b0 - 0xC0) * 0x40 + (b1 - 0x80) < 0x800 := by omega
  simp only [h1, ↓reduceIte, h2, List.cons.injEq, and_true]
  omega

/-- The bytes a well-formed three-byte sequence spells are the sequence. -/
private theorem utf8Bytes_cp3 {surr : Bool} {b0 b1 b2 : Nat} (h : utf8Three surr b0 b1 b2 = true) :
    utf8Bytes (utf8Cp3 b0 b1 b2) = [b0, b1, b2] := by
  simp only [utf8Three, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h0'⟩, hc1⟩, hc2⟩, hlo⟩, -⟩ := h
  simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at h0 h0' hc1 hc2 hlo
  unfold utf8Cp3 at hlo
  unfold utf8Bytes utf8Cp3
  have h1 : ¬ (b0 - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80) < 0x80 := by omega
  have h2 : ¬ (b0 - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80) < 0x800 := by omega
  have h3 : (b0 - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80) < 0x10000 := by omega
  simp only [h1, ↓reduceIte, h2, h3, List.cons.injEq, and_true]
  omega

/-- The bytes a well-formed four-byte sequence spells are the sequence. -/
private theorem utf8Bytes_cp4 {b0 b1 b2 b3 : Nat} (h : utf8Four b0 b1 b2 b3 = true) :
    utf8Bytes (utf8Cp4 b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  simp only [utf8Four, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h0'⟩, hc1⟩, hc2⟩, hc3⟩, hlo⟩, hhi⟩ := h
  simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at h0 h0' hc1 hc2 hc3 hlo hhi
  unfold utf8Cp4 at hlo hhi
  unfold utf8Bytes utf8Cp4
  have h1 : ¬ (b0 - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80) <
      0x80 := by omega
  have h2 : ¬ (b0 - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80) <
      0x800 := by omega
  have h3 : ¬ (b0 - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80) <
      0x10000 := by omega
  simp only [h1, ↓reduceIte, h2, h3, List.cons.injEq, and_true]
  omega

/-- `surrogateescape` UTF-8 decoding then encoding gives back every byte string (PEP 383). -/
theorem encodeUtf8Esc_decodeUtf8Esc (bs : List Nat) (h : Carrier.bytes.wf bs = true) :
    encodeUtf8Esc (decodeUtf8Esc bs) = bs := by
  induction bs using decodeUtf8With.induct false with
  | case1 => rw [decodeUtf8Esc, decodeUtf8With.eq_def]; rfl
  | case2 b0 rest hlt ih =>
    rw [Carrier.wf_cons_iff] at h
    rw [decodeUtf8Esc, decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte]
    rw [encodeUtf8Esc_cons, ← decodeUtf8Esc, ih h.2,
      utf8EscBytes_of_not_escape (isEscape_false (.inl (by omega))), utf8Bytes]
    simp [hlt]
  | case3 b0 hlt b1 rest1 htwo ih =>
    rw [Carrier.wf_cons_iff, Carrier.wf_cons_iff] at h
    rw [decodeUtf8Esc, decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte, htwo]
    have hcp : utf8Cp2 b0 b1 < 0x800 := by
      simp only [utf8Two, isCont, Bool.and_eq_true, decide_eq_true_eq] at htwo
      unfold utf8Cp2; omega
    rw [encodeUtf8Esc_cons, ← decodeUtf8Esc, ih h.2.2,
      utf8EscBytes_of_not_escape (isEscape_false (.inl hcp)), utf8Bytes_cp2 htwo]
    rfl
  | case4 b0 hlt b1 htwo b2 rest2 hthree ih =>
    rw [Carrier.wf_cons_iff, Carrier.wf_cons_iff, Carrier.wf_cons_iff] at h
    rw [decodeUtf8Esc, decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte, htwo, Bool.false_eq_true, hthree]
    have hns : isSurrogate (utf8Cp3 b0 b1 b2) = false := by
      simp only [utf8Three, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, false_or,
        Bool.not_eq_true'] at hthree
      exact hthree.2
    rw [encodeUtf8Esc_cons, ← decodeUtf8Esc, ih h.2.2.2,
      utf8EscBytes_of_not_escape (isEscape_false (.inr (.inl hns))), utf8Bytes_cp3 hthree]
    rfl
  | case5 b0 hlt b1 htwo b2 hthree b3 rest3 hfour ih =>
    rw [Carrier.wf_cons_iff, Carrier.wf_cons_iff, Carrier.wf_cons_iff, Carrier.wf_cons_iff] at h
    rw [decodeUtf8Esc, decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte, htwo, Bool.false_eq_true, hthree, hfour]
    have hge : 0x10000 ≤ utf8Cp4 b0 b1 b2 b3 := by
      simp only [utf8Four, Bool.and_eq_true, decide_eq_true_eq] at hfour
      exact hfour.1.2
    rw [encodeUtf8Esc_cons, ← decodeUtf8Esc, ih h.2.2.2.2,
      utf8EscBytes_of_not_escape (isEscape_false (.inr (.inr hge))), utf8Bytes_cp4 hfour]
    rfl
  | case6 b0 hlt b1 htwo b2 hthree b3 rest3 hfour ih =>
    rw [Carrier.wf_cons_iff] at h
    rw [decodeUtf8Esc, decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte, Bool.not_eq_true] at htwo hthree hfour ⊢
    simp only [htwo, hthree, hfour, Bool.false_eq_true, ↓reduceIte]
    rw [encodeUtf8Esc_cons, ← decodeUtf8Esc, ih h.2, utf8EscBytes_escape hlt h.1]
    rfl
  | case7 b0 hlt b1 htwo b2 hthree ih =>
    rw [Carrier.wf_cons_iff] at h
    rw [decodeUtf8Esc, decodeUtf8With.eq_def]
    simp only [Bool.not_eq_true] at htwo hthree
    simp only [hlt, ↓reduceIte, htwo, hthree, Bool.false_eq_true]
    rw [encodeUtf8Esc_cons, ← decodeUtf8Esc, ih h.2, utf8EscBytes_escape hlt h.1]
    rfl
  | case8 b0 hlt b1 htwo ih =>
    rw [Carrier.wf_cons_iff] at h
    rw [decodeUtf8Esc, decodeUtf8With.eq_def]
    simp only [Bool.not_eq_true] at htwo
    simp only [hlt, ↓reduceIte, htwo, Bool.false_eq_true]
    rw [encodeUtf8Esc_cons, ← decodeUtf8Esc, ih h.2, utf8EscBytes_escape hlt h.1]
    rfl
  | case9 b0 hlt ih =>
    rw [Carrier.wf_cons_iff] at h
    rw [decodeUtf8Esc, decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte]
    rw [encodeUtf8Esc_cons, ← decodeUtf8Esc, ih h.2, utf8EscBytes_escape hlt h.1]
    rfl

/-! ## Well-formedness -/

/-- Well-formed UTF-8 continues after the bytes of a scalar value exactly as after nothing. -/
private theorem wfUtf8_utf8Bytes {c : Nat} (h : isScalarValue c = true) (rest : List Nat) :
    wfUtf8With false (utf8Bytes c ++ rest) = wfUtf8With false rest := by
  simp only [isScalarValue, isSurrogate, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  unfold utf8Bytes
  split
  · rename_i h1
    rw [List.cons_append, List.nil_append, wfUtf8With.eq_def]
    simp [h1]
  split
  · rename_i h1 h2
    have hlead : ¬ 0xC0 + c / 0x40 < 0x80 := by omega
    have htwo : utf8Two (0xC0 + c / 0x40) (0x80 + c % 0x40) = true := by
      simp only [utf8Two, isCont, Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [List.cons_append, List.cons_append, List.nil_append, wfUtf8With.eq_def]
    simp only [hlead, ↓reduceIte, htwo]
  split
  · rename_i h1 h2 h3
    have hlead : ¬ 0xE0 + c / 0x1000 < 0x80 := by omega
    have htwo : utf8Two (0xE0 + c / 0x1000) (0x80 + c / 0x40 % 0x40) = false := by
      simp only [utf8Two, isCont, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hcp : utf8Cp3 (0xE0 + c / 0x1000) (0x80 + c / 0x40 % 0x40) (0x80 + c % 0x40) = c := by
      unfold utf8Cp3; omega
    have hthree :
        utf8Three false (0xE0 + c / 0x1000) (0x80 + c / 0x40 % 0x40) (0x80 + c % 0x40) = true := by
      simp only [utf8Three, hcp, isCont, isSurrogate, Bool.and_eq_true, decide_eq_true_eq,
        Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append, wfUtf8With.eq_def]
    simp only [hlead, ↓reduceIte, htwo, Bool.false_eq_true, hthree]
  · rename_i h1 h2 h3
    have hlead : ¬ 0xF0 + c / 0x40000 < 0x80 := by omega
    have htwo : utf8Two (0xF0 + c / 0x40000) (0x80 + c / 0x1000 % 0x40) = false := by
      simp only [utf8Two, isCont, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hthree : utf8Three false (0xF0 + c / 0x40000) (0x80 + c / 0x1000 % 0x40)
        (0x80 + c / 0x40 % 0x40) = false := by
      simp only [utf8Three, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hcp : utf8Cp4 (0xF0 + c / 0x40000) (0x80 + c / 0x1000 % 0x40) (0x80 + c / 0x40 % 0x40)
        (0x80 + c % 0x40) = c := by
      unfold utf8Cp4; omega
    have hfour : utf8Four (0xF0 + c / 0x40000) (0x80 + c / 0x1000 % 0x40)
        (0x80 + c / 0x40 % 0x40) (0x80 + c % 0x40) = true := by
      simp only [utf8Four, hcp, isCont, Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      wfUtf8With.eq_def]
    simp only [hlead, ↓reduceIte, htwo, Bool.false_eq_true, hthree, hfour, Bool.true_and]

/-- The strict encoding of a string of scalar values is well-formed UTF-8. -/
theorem wfUtf8_encodeUtf8 {cs : List Nat} (h : scalar cs = true) :
    wfUtf8 (encodeUtf8 cs) = true := by
  unfold wfUtf8
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [scalar, List.all_cons, Bool.and_eq_true] at h
    rw [encodeUtf8_cons, wfUtf8_utf8Bytes h.1, ih h.2]

/-! ## The decoders give code-point strings -/

/-- Decoding gives code points below `0x110000`, when `bad` maps every byte of `bs` there. -/
theorem decodeUtf8With_wf {surr : Bool} {bad : Nat → Nat} (bs : List Nat)
    (hbad : ∀ b ∈ bs, bad b < 0x110000) :
    Carrier.codePoints.wf (decodeUtf8With surr bad bs) = true := by
  induction bs using decodeUtf8With.induct surr with
  | case1 => rw [decodeUtf8With.eq_def]; rfl
  | case2 b0 rest hlt ih =>
    rw [decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte]
    rw [Carrier.wf_cons_iff, Carrier.bound]
    exact ⟨by omega, ih fun b hb => hbad b (List.mem_cons_of_mem _ hb)⟩
  | case3 b0 hlt b1 rest1 htwo ih =>
    rw [decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte, htwo]
    rw [Carrier.wf_cons_iff, Carrier.bound]
    simp only [utf8Two, isCont, Bool.and_eq_true, decide_eq_true_eq] at htwo
    refine ⟨by unfold utf8Cp2; omega, ih fun b hb => hbad b ?_⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  | case4 b0 hlt b1 htwo b2 rest2 hthree ih =>
    rw [decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte, htwo, Bool.false_eq_true, hthree]
    rw [Carrier.wf_cons_iff, Carrier.bound]
    simp only [utf8Three, Bool.and_eq_true] at hthree
    obtain ⟨⟨⟨⟨⟨h0, h0'⟩, hc1⟩, hc2⟩, -⟩, -⟩ := hthree
    simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at h0 h0' hc1 hc2
    refine ⟨by unfold utf8Cp3; omega, ih fun b hb => hbad b ?_⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  | case5 b0 hlt b1 htwo b2 hthree b3 rest3 hfour ih =>
    rw [decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte, htwo, Bool.false_eq_true, hthree, hfour]
    rw [Carrier.wf_cons_iff, Carrier.bound]
    simp only [utf8Four, Bool.and_eq_true, decide_eq_true_eq] at hfour
    refine ⟨hfour.2, ih fun b hb => hbad b ?_⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hb)))
  | case6 b0 hlt b1 htwo b2 hthree b3 rest3 hfour ih =>
    rw [decodeUtf8With.eq_def]
    simp only [Bool.not_eq_true] at htwo hthree hfour
    simp only [hlt, ↓reduceIte, htwo, hthree, hfour, Bool.false_eq_true]
    rw [Carrier.wf_cons_iff, Carrier.bound]
    exact ⟨hbad b0 List.mem_cons_self, ih fun b hb => hbad b (List.mem_cons_of_mem _ hb)⟩
  | case7 b0 hlt b1 htwo b2 hthree ih =>
    rw [decodeUtf8With.eq_def]
    simp only [Bool.not_eq_true] at htwo hthree
    simp only [hlt, ↓reduceIte, htwo, hthree, Bool.false_eq_true]
    rw [Carrier.wf_cons_iff, Carrier.bound]
    exact ⟨hbad b0 List.mem_cons_self, ih fun b hb => hbad b (List.mem_cons_of_mem _ hb)⟩
  | case8 b0 hlt b1 htwo ih =>
    rw [decodeUtf8With.eq_def]
    simp only [Bool.not_eq_true] at htwo
    simp only [hlt, ↓reduceIte, htwo, Bool.false_eq_true]
    rw [Carrier.wf_cons_iff, Carrier.bound]
    exact ⟨hbad b0 List.mem_cons_self, ih fun b hb => hbad b (List.mem_cons_of_mem _ hb)⟩
  | case9 b0 hlt ih =>
    rw [decodeUtf8With.eq_def]
    simp only [hlt, ↓reduceIte]
    rw [Carrier.wf_cons_iff, Carrier.bound]
    exact ⟨hbad b0 List.mem_cons_self, ih fun b hb => hbad b (List.mem_cons_of_mem _ hb)⟩

/-- Strict decoding gives a code-point string. -/
theorem decodeUtf8_wf (bs : List Nat) : Carrier.codePoints.wf (decodeUtf8 bs) = true :=
  decodeUtf8With_wf bs fun _ _ => by decide

/-- `surrogatepass` decoding gives a code-point string. -/
theorem decodeUtf8Pass_wf (bs : List Nat) : Carrier.codePoints.wf (decodeUtf8Pass bs) = true :=
  decodeUtf8With_wf bs fun _ _ => by decide

/-- `surrogateescape` decoding of a byte string gives a code-point string. -/
theorem decodeUtf8Esc_wf {bs : List Nat} (h : Carrier.bytes.wf bs = true) :
    Carrier.codePoints.wf (decodeUtf8Esc bs) = true := by
  refine decodeUtf8With_wf bs fun b hb => ?_
  rw [Carrier.wf_iff, Carrier.bound] at h
  have := h b hb
  omega

end Strata.Str

end
