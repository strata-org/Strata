/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.StrOf

/-! # Properties of the strings of a carrier

Every function on `StrOf c` computes the function of `Strata.DL.Str.Ops` it is named
after, on the lists the strings stand for: `val_concat`, `val_substr`, `val_charAt`,
`val_replace`, `val_replaceAll`, `val_fromCode`, `val_fromInt` for the functions that build
a string, and `len_eq`, `prefixOf_eq`, `suffixOf_eq`, `contains_eq`, `indexOf_eq`,
`lt_eq`, `le_eq`, `toCode_eq`, `isDigit_eq`, `toInt_eq` for the others; `foldl_eq` and
`all_eq` for the folds. For a function defined on the bytes, each is the theorem of
`Strata.DL.Str.PackedProps` about the packed function; for one defined on the lists, it holds
by definition.

Key theorems besides: `ext_iff` (a string is its list), `ofList?_val`, the round trips
`cast?_widen` and `widen_of_cast?`, `widen_injective`, and the facts that `widen` commutes
with the functions. -/

@[expose] public section

namespace Strata.Str

universe u

namespace StrOf

variable {c : Carrier}

/-! ## Building strings -/

/-- The list of a string is that of its packed string. -/
theorem val_eq (s : StrOf c) : s.val = s.packed.toList := rfl

/-- `mk` of a string's own list gives the string. -/
@[simp] theorem mk_val (s : StrOf c) : mk s.val s.property = s := ext (val_mk _ _)

/-- The empty string holds no element. -/
@[simp] theorem val_empty (c : Carrier) : (empty c).val = [] := PackedStr.toList_empty c

/-- Reading a string's own list back as a string of its carrier gives the string. -/
theorem ofList?_val (s : StrOf c) : ofList? c s.val = some s := by
  simp [ofList?, s.property]

/-- `ofList? c l` gives a string exactly when `l` fits `c`, and that string holds `l`. -/
theorem val_of_ofList? {l : List Nat} {s : StrOf c} (h : ofList? c l = some s) : s.val = l := by
  unfold ofList? at h
  split at h
  · cases h
    exact val_mk _ _
  · cases h

/-- `recode` keeps the list. -/
@[simp] theorem val_recode {d : Carrier} (s : StrOf d) (h : c.wf s.val = true) :
    (recode s h).val = s.val := by
  unfold recode
  split
  · rename_i hw
    exact Packed.decode_of_width_eq hw s.packed.data
  · exact val_mk _ _

/-- Widening leaves the list unchanged. -/
@[simp] theorem widen_val {d : Carrier} (h : c.includes d = true) (s : StrOf d) :
    (widen h s).val = s.val := val_recode _ _

/-! ## The functions are those of `Strata.DL.Str.Ops` -/

/-- `size` is the length of the list. -/
@[simp] theorem size_eq (s : StrOf c) : s.size = s.val.length :=
  (PackedStr.length_toList s.packed).symm

/-- `foldl` is `List.foldl` on the list. -/
@[simp] theorem foldl_eq {β : Type u} (f : β → Nat → β) (init : β) (s : StrOf c) :
    s.foldl f init = s.val.foldl f init := rfl

/-- A string hashes as the list of its elements. -/
theorem hash_eq_hash_val (s : StrOf c) : hash s = hash s.val := foldl_eq _ _ s

/-- Equal strings hash equal, so strings are sound keys of hash maps. -/
instance instLawfulHashable : LawfulHashable (StrOf c) where
  hash_eq s t h := by rw [eq_of_beq h]

/-- `all` is `List.all` on the list. -/
@[simp] theorem all_eq (f : Nat → Bool) (s : StrOf c) : s.all f = s.val.all f := rfl

/-- `len` is `str.len`. -/
@[simp] theorem len_eq (s : StrOf c) : s.len = Str.len s.val := PackedStr.length_eq s.packed

/-- `concat` is `str.++`. -/
@[simp] theorem val_concat (s t : StrOf c) : (s.concat t).val = Str.concat s.val t.val :=
  PackedStr.toList_concat s.packed t.packed

/-- `substr` is `str.substr`. -/
@[simp] theorem val_substr (s : StrOf c) (i n : Int) :
    (s.substr i n).val = Str.substr s.val i n := PackedStr.toList_substr s.packed i n

/-- `charAt` is `str.at`. -/
@[simp] theorem val_charAt (s : StrOf c) (i : Int) : (s.charAt i).val = Str.charAt s.val i :=
  PackedStr.toList_charAt s.packed i

/-- `prefixOf` is `str.prefixof`. -/
@[simp] theorem prefixOf_eq (t s : StrOf c) : t.prefixOf s = Str.prefixOf t.val s.val := rfl

/-- `suffixOf` is `str.suffixof`. -/
@[simp] theorem suffixOf_eq (t s : StrOf c) : t.suffixOf s = Str.suffixOf t.val s.val := rfl

/-- `contains` is `str.contains`. -/
@[simp] theorem contains_eq (s t : StrOf c) : s.contains t = Str.contains s.val t.val := rfl

/-- `indexOf` is `str.indexof`. -/
@[simp] theorem indexOf_eq (s t : StrOf c) (i : Int) :
    s.indexOf t i = Str.indexOf s.val t.val i := rfl

/-- `replace` is `str.replace`. -/
@[simp] theorem val_replace (s t u : StrOf c) :
    (s.replace t u).val = Str.replace s.val t.val u.val := val_mk _ _

/-- `replaceAll` is `str.replace_all`. -/
@[simp] theorem val_replaceAll (s t u : StrOf c) :
    (s.replaceAll t u).val = Str.replaceAll s.val t.val u.val := val_mk _ _

/-- `lt` is `str.<`. -/
@[simp] theorem lt_eq (s t : StrOf c) : s.lt t = Str.lt s.val t.val := rfl

/-- `le` is `str.<=`. -/
@[simp] theorem le_eq (s t : StrOf c) : s.le t = Str.le s.val t.val := rfl

/-- `toCode` is `str.to_code`. -/
@[simp] theorem toCode_eq (s : StrOf c) : s.toCode = Str.toCode s.val :=
  PackedStr.toCode_eq s.packed

/-- `fromCode` is `str.from_code`. -/
@[simp] theorem val_fromCode (c : Carrier) (n : Int) : (fromCode c n).val = Str.fromCode c n :=
  val_mk _ _

/-- `isDigit` is `str.is_digit`. -/
@[simp] theorem isDigit_eq (s : StrOf c) : s.isDigit = Str.isDigit s.val :=
  PackedStr.isDigit_eq s.packed

/-- `toInt` is `str.to_int`. -/
@[simp] theorem toInt_eq (s : StrOf c) : s.toInt = Str.toInt s.val := rfl

/-- `fromInt` is `str.from_int`. -/
@[simp] theorem val_fromInt (c : Carrier) (n : Int) : (fromInt c n).val = Str.fromInt n :=
  val_mk _ _

/-! ## The instances -/

/-- `s < t` is the lexicographic order of the lists. -/
theorem lt_iff_val (s t : StrOf c) : s < t ↔ s.val < t.val := Iff.rfl

/-- `s ≤ t` is `≤` of the lists. -/
theorem le_iff_val (s t : StrOf c) : s ≤ t ↔ s.val ≤ t.val := Iff.rfl

/-- `==` on strings is `==` on their lists. -/
@[simp] theorem beq_eq (s t : StrOf c) : (s == t) = (s.val == t.val) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, StrOf.ext_iff]

/-! ## Widening -/

/-- `widen` loses nothing: two strings that widen to the same string are equal. -/
theorem widen_injective {d : Carrier} (h : c.includes d = true) {s t : StrOf d}
    (heq : widen h s = widen h t) : s = t :=
  ext (by rw [← widen_val h s, ← widen_val h t, heq])

/-- Casting back a widened string gives it back. -/
theorem cast?_widen {d : Carrier} (h : c.includes d = true) (s : StrOf d) :
    cast? d (widen h s) = some s := by
  unfold cast?
  have hall : (widen h s).all d.ok = true := by
    rw [all_eq, widen_val]
    exact s.property
  simp only [hall, ↓reduceDIte]
  exact congrArg some (ext (by simp))

/-- A string that casts to `t` is `t` widened. -/
theorem widen_of_cast? {d : Carrier} (h : c.includes d = true) {s : StrOf c} {t : StrOf d}
    (hc : cast? d s = some t) : widen h t = s := by
  unfold cast? at hc
  split at hc
  · cases hc
    exact ext (by simp)
  · cases hc

/-- `widen` commutes with `concat`, as with every operation: it keeps the list. -/
theorem widen_concat {d : Carrier} (h : c.includes d = true) (s t : StrOf d) :
    widen h (concat s t) = concat (widen h s) (widen h t) := ext (by simp)

/-- `widen` commutes with `substr`. -/
theorem widen_substr {d : Carrier} (h : c.includes d = true) (s : StrOf d) (i n : Int) :
    widen h (substr s i n) = substr (widen h s) i n := ext (by simp)

/-- `widen` commutes with `replace`. -/
theorem widen_replace {d : Carrier} (h : c.includes d = true) (s t u : StrOf d) :
    widen h (replace s t u) = replace (widen h s) (widen h t) (widen h u) := ext (by simp)

/-- `widen` commutes with `replaceAll`. -/
theorem widen_replaceAll {d : Carrier} (h : c.includes d = true) (s t u : StrOf d) :
    widen h (replaceAll s t u) = replaceAll (widen h s) (widen h t) (widen h u) :=
  ext (by simp)

/-- Widening keeps the length. -/
theorem len_widen {d : Carrier} (h : c.includes d = true) (s : StrOf d) :
    len (widen h s) = len s := by simp

/-- Widening both arguments keeps `contains`. -/
theorem contains_widen {d : Carrier} (h : c.includes d = true) (s t : StrOf d) :
    contains (widen h s) (widen h t) = contains s t := by simp

/-- Widening both arguments keeps the order. -/
theorem lt_widen {d : Carrier} (h : c.includes d = true) (s t : StrOf d) :
    lt (widen h s) (widen h t) = lt s t := by simp

end StrOf

end Strata.Str

end
