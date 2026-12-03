/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.Convert
public import Strata.DL.Str.StrOfProps

/-! # Properties of the conversions between carriers

The conversions of `Strata.DL.Str.Convert` on the strings of the carriers, stated through their
lists (`StrOf.val`). Key theorems:

* the inclusions keep the list (`val_smtToCp`, …) and are injective (`smtToCp_injective`);
* a checked restriction keeps the list under its precondition (`val_castD` in general,
  `val_cpToSmt`, …), undoes the inclusion it restricts (`cpToSmt_smtToCp`, …), and gives back
  the string it restricts when the precondition holds (`smtToCp_cpToSmt`);
* UTF-16: `encodeUtf16_decodeUtf16` (every unit string survives decoding then encoding) and
  `decodeUtf16_encodeUtf16` (a code-point string survives encoding then decoding when no high
  surrogate is directly followed by a low one);
* UTF-8: `decodeUtf8_encodeUtf8` (strict, on scalar strings), `decodeUtf8Pass_encodeUtf8`
  (`surrogatepass`, on every code-point string), `encodeUtf8_injective` (on scalar strings) and
  `encodeUtf8Esc_decodeUtf8Esc` (`surrogateescape`, on every byte string);
* `toLeanString?_ofLeanString`: a Lean string survives the trip through a code-point string. -/

@[expose] public section

namespace Strata.Str.StrOf

/-! ## Inclusions -/

/-- An SMT-LIB string read as a code-point string has the same elements. -/
@[simp] theorem val_smtToCp (s : StrOf .smt) : (smtToCp s).val = s.val := widen_val _ s

/-- A byte string read as a unit string has the same elements. -/
@[simp] theorem val_bytesToUnits (s : StrOf .bytes) : (bytesToUnits s).val = s.val :=
  widen_val _ s

/-- A unit string read as a 32-bit unit string has the same elements. -/
@[simp] theorem val_unitsToUnits32 (s : StrOf .units) : (unitsToUnits32 s).val = s.val :=
  widen_val _ s

/-- A code-point string read as a 32-bit unit string has the same elements. -/
@[simp] theorem val_cpToUnits32 (s : StrOf .codePoints) : (cpToUnits32 s).val = s.val :=
  widen_val _ s

/-- Reading SMT-LIB strings as code-point strings is injective. -/
theorem smtToCp_injective {s t : StrOf .smt} (h : smtToCp s = smtToCp t) : s = t :=
  ext (by rw [← val_smtToCp s, ← val_smtToCp t, h])

/-! ## Checked restrictions -/

/-- Under its precondition, a restriction keeps the elements. -/
theorem val_castD {c d : Carrier} {s : StrOf d} (h : c.wf s.val = true) : (castD c s).val = s.val := by
  unfold castD cast?
  have h' : s.all c.ok = true := by rw [all_eq]; exact h
  simp only [h', ↓reduceDIte, Option.getD_some]
  exact val_recode s _

/-- Under `inSmt`, the SMT-LIB string of a code-point string has the same elements. -/
theorem val_cpToSmt {s : StrOf .codePoints} (h : inSmt s.val = true) : (cpToSmt s).val = s.val :=
  val_castD h

/-- Under `latin1`, the byte string of a unit string has the same elements. -/
theorem val_unitsToBytes {s : StrOf .units} (h : latin1 s.val = true) :
    (unitsToBytes s).val = s.val := by
  refine val_castD ?_
  rw [Carrier.wf_iff, Carrier.bound]
  exact fun u hu => by simpa using List.all_eq_true.mp h u hu

/-- Under `fitsUnits`, the unit string of a 32-bit unit string has the same elements. -/
theorem val_units32ToUnits {s : StrOf .units32} (h : fitsUnits s.val = true) :
    (units32ToUnits s).val = s.val := val_castD h

/-- Under `fitsCodePoints`, the code-point string of a 32-bit unit string has the same
    elements. -/
theorem val_units32ToCp {s : StrOf .units32} (h : fitsCodePoints s.val = true) :
    (units32ToCp s).val = s.val := val_castD h

/-- Restricting a widened SMT-LIB string gives it back. -/
@[simp] theorem cpToSmt_smtToCp (s : StrOf .smt) : cpToSmt (smtToCp s) = s :=
  ext (by rw [val_cpToSmt (by rw [val_smtToCp]; exact s.property), val_smtToCp])

/-- A code-point string in SMT-LIB's alphabet is the widening of its restriction. -/
theorem smtToCp_cpToSmt {s : StrOf .codePoints} (h : inSmt s.val = true) :
    smtToCp (cpToSmt s) = s :=
  ext (by rw [val_smtToCp, val_cpToSmt h])

/-- Restricting a widened byte string gives it back. -/
@[simp] theorem unitsToBytes_bytesToUnits (s : StrOf .bytes) : unitsToBytes (bytesToUnits s) = s :=
  ext ((val_castD (by rw [val_bytesToUnits]; exact s.property)).trans (val_bytesToUnits s))

/-- Restricting a widened unit string gives it back. -/
@[simp] theorem units32ToUnits_unitsToUnits32 (s : StrOf .units) :
    units32ToUnits (unitsToUnits32 s) = s :=
  ext ((val_castD (by rw [val_unitsToUnits32]; exact s.property)).trans (val_unitsToUnits32 s))

/-- Restricting a widened code-point string gives it back. -/
@[simp] theorem units32ToCp_cpToUnits32 (s : StrOf .codePoints) :
    units32ToCp (cpToUnits32 s) = s :=
  ext ((val_castD (by rw [val_cpToUnits32]; exact s.property)).trans (val_cpToUnits32 s))

/-! ## UTF-16 -/

/-- The units of the UTF-16 encoding. -/
@[simp] theorem val_encodeUtf16 (s : StrOf .codePoints) :
    (encodeUtf16 s).val = _root_.Strata.Str.encodeUtf16 s.val := val_mk _ _

/-- The code points of the UTF-16 decoding. -/
@[simp] theorem val_decodeUtf16 (s : StrOf .units) :
    (decodeUtf16 s).val = _root_.Strata.Str.decodeUtf16 s.val := val_mk _ _

/-- Decoding a unit string, then encoding it, gives it back. -/
theorem encodeUtf16_decodeUtf16 (s : StrOf .units) : encodeUtf16 (decodeUtf16 s) = s :=
  ext (by rw [val_encodeUtf16, val_decodeUtf16, Strata.Str.encodeUtf16_decodeUtf16 _ s.property])

/-- Encoding a code-point string in which no high surrogate is directly followed by a low one,
    then decoding it, gives it back. -/
theorem decodeUtf16_encodeUtf16 {s : StrOf .codePoints} (h : noPairing s.val = true) :
    decodeUtf16 (encodeUtf16 s) = s :=
  ext (by rw [val_decodeUtf16, val_encodeUtf16,
    Strata.Str.decodeUtf16_encodeUtf16 _ s.property h])

/-! ## UTF-8 -/

/-- The bytes of the UTF-8 encoding. -/
@[simp] theorem val_encodeUtf8 (s : StrOf .codePoints) :
    (encodeUtf8 s).val = _root_.Strata.Str.encodeUtf8 s.val := val_mk _ _

/-- The bytes of the `surrogateescape` UTF-8 encoding. -/
@[simp] theorem val_encodeUtf8Esc (s : StrOf .codePoints) :
    (encodeUtf8Esc s).val = _root_.Strata.Str.encodeUtf8Esc s.val := val_mk _ _

/-- The code points of the strict UTF-8 decoding. -/
@[simp] theorem val_decodeUtf8 (s : StrOf .bytes) :
    (decodeUtf8 s).val = _root_.Strata.Str.decodeUtf8 s.val := val_mk _ _

/-- The code points of the `surrogatepass` UTF-8 decoding. -/
@[simp] theorem val_decodeUtf8Pass (s : StrOf .bytes) :
    (decodeUtf8Pass s).val = _root_.Strata.Str.decodeUtf8Pass s.val := val_mk _ _

/-- The code points of the `surrogateescape` UTF-8 decoding. -/
@[simp] theorem val_decodeUtf8Esc (s : StrOf .bytes) :
    (decodeUtf8Esc s).val = _root_.Strata.Str.decodeUtf8Esc s.val := val_mk _ _

/-- Strict UTF-8 encoding of a string of scalar values, then decoding, gives it back. -/
theorem decodeUtf8_encodeUtf8 {s : StrOf .codePoints} (h : scalar s.val = true) :
    decodeUtf8 (encodeUtf8 s) = s :=
  ext (by rw [val_decodeUtf8, val_encodeUtf8, Strata.Str.decodeUtf8_encodeUtf8 h])

/-- `surrogatepass` UTF-8 encoding of a code-point string, then decoding, gives it back. -/
theorem decodeUtf8Pass_encodeUtf8 (s : StrOf .codePoints) : decodeUtf8Pass (encodeUtf8 s) = s :=
  ext (by rw [val_decodeUtf8Pass, val_encodeUtf8, Strata.Str.decodeUtf8Pass_encodeUtf8 s.property])

/-- UTF-8 encoding is injective on strings of scalar values. -/
theorem encodeUtf8_injective {s t : StrOf .codePoints} (hs : scalar s.val = true)
    (ht : scalar t.val = true) (h : encodeUtf8 s = encodeUtf8 t) : s = t := by
  rw [← decodeUtf8_encodeUtf8 hs, ← decodeUtf8_encodeUtf8 ht, h]

/-- `surrogateescape` UTF-8 decoding of a byte string, then encoding, gives it back. -/
theorem encodeUtf8Esc_decodeUtf8Esc (s : StrOf .bytes) : encodeUtf8Esc (decodeUtf8Esc s) = s :=
  ext (by rw [val_encodeUtf8Esc, val_decodeUtf8Esc,
    Strata.Str.encodeUtf8Esc_decodeUtf8Esc _ s.property])

/-- The strict UTF-8 encoding of a string of scalar values is well-formed UTF-8. -/
theorem wfUtf8_encodeUtf8 {s : StrOf .codePoints} (h : scalar s.val = true) :
    wfUtf8 (encodeUtf8 s).val = true := by
  rw [val_encodeUtf8]; exact Strata.Str.wfUtf8_encodeUtf8 h

/-! ## Lean strings -/

/-- The code points of a Lean string. -/
@[simp] theorem val_ofLeanString (s : String) :
    (ofLeanString s).val = _root_.Strata.Str.ofLeanString s := val_mk _ _

/-- A Lean string, read as a code-point string and back, is unchanged. -/
theorem toLeanString?_ofLeanString (s : String) : toLeanString? (ofLeanString s) = some s := by
  rw [toLeanString?, val_ofLeanString, Strata.Str.toLeanString?_ofLeanString]

/-- The code-point string of a Lean string holds scalar values only. -/
theorem scalar_ofLeanString (s : String) : scalar (ofLeanString s).val = true := by
  rw [val_ofLeanString]; exact Strata.Str.scalar_ofLeanString s

end Strata.Str.StrOf

end
