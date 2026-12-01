/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Str

meta section

/-! # Tests for packed strings

Each packed function is checked against the `List Nat` function it is proved equal to
(`Strata.DL.Str.PackedProps`), on every carrier: the empty string, indices and lengths
below, inside and past the string, empty patterns, lone surrogates, elements next to
each carrier's bound, and elements that use every byte of a multi-byte width. -/

namespace Strata.Str.PackedTests

open PackedStr

/-- The packed string of `l`, when `l` is a string of carrier `c`. -/
private def pk? (c : Carrier) (l : List Nat) : Option (PackedStr c) :=
  if h : c.wf l = true then some (ofList l h) else none

/-- The indices and lengths to try for a string of length `n`: from `-2` to `n + 2`. -/
private def idxs (n : Nat) : List Int := (List.range (n + 5)).map fun (k : Nat) => (k : Int) - 2

/-- Whether every packed function agrees with its list counterpart on `s`, `t` and `u`
    (all strings of carrier `c`), at every index and length of `idxs`. -/
private def agree (c : Carrier) (s t u : List Nat) : Bool :=
  match pk? c s, pk? c t, pk? c u with
  | some ps, some pt, some pu =>
    let is := idxs (max s.length t.length)
    ps.toList == s && pt.toList == t && pu.toList == u &&
    ps.length == len s &&
    (ps.concat pt).toList == concat s t &&
    is.all (fun i => is.all fun n => (ps.substr i n).toList == substr s i n) &&
    is.all (fun i => (ps.charAt i).toList == charAt s i) &&
    pt.prefixOf ps == prefixOf t s && ps.prefixOf pt == prefixOf s t &&
    pt.suffixOf ps == suffixOf t s && ps.suffixOf pt == suffixOf s t &&
    ps.contains pt == contains s t && pt.contains ps == contains t s &&
    is.all (fun i => ps.indexOf pt i == indexOf s t i) &&
    (ps.replace pt pu).toList == replace s t u &&
    (pt.replace ps pu).toList == replace t s u &&
    ps.lt pt == lt s t && pt.lt ps == lt t s &&
    ps.le pt == le s t && pt.le ps == le t s &&
    ps.beq pt == (s == t) && ps.beq ps
  | _, _, _ => false

/-- `agree` on `c` for every pair of strings in `ls`, with every third string of `ls` as
    the replacement. -/
private def agreeAll (c : Carrier) (ls : List (List Nat)) : Bool :=
  ls.all fun s => ls.all fun t => ls.all fun u => agree c s t u

/-- Strings over few elements, so that patterns occur: empty ones, repeats, overlaps. -/
private def small (a b : Nat) : List (List Nat) :=
  [[], [a], [b], [a, b], [b, a], [a, a], [a, b, a], [a, a, b, a, b], [b, b, b, a]]

/-! ## Agreement on every carrier -/

#guard agreeAll .bytes (small 0x00 0xFF)
#guard agreeAll .bytes (small 0x61 0x62)
#guard agreeAll .units (small 0xD800 0xDFFF)
#guard agreeAll .units (small 0xFFFF 0x1234)
#guard agreeAll .units32 (small 0xFFFFFFFF 0x12345678)
#guard agreeAll .units32 (small 0x80000000 0x00FF00FF)
#guard agreeAll .codePoints (small 0x10FFFF 0xD83D)
#guard agreeAll .codePoints (small 0x10000 0xFFFF)
#guard agreeAll .smt (small 0x2FFFF 0xDC00)
#guard agreeAll .smt (small 0x0 0x20000)

-- A pattern whose bytes occur only across an element boundary does not occur: the bytes
-- of `[0x0100, 0x0002]` are `00 01 02 00`, and those of `[0x0201]` are `01 02`.
#guard agree .units [0x0100, 0x0002] [0x0201] [0x7]
#guard agree .smt [0x10000, 0x2] [0x20100] []
#guard ((pk? .units [0x0100, 0x0002]).bind fun s =>
  (pk? .units [0x0201]).map fun t => s.contains t) == some false
-- Elements that differ only in their high byte.
#guard agree .units [0x1234, 0x2234] [0x2234] [0x1234]
#guard agree .units32 [0x12345678, 0x92345678] [0x92345678] []

/-! ## Round trips and bounds -/

-- Elements at each carrier's bound are not strings of it.
#guard (pk? .bytes [0x100]).isNone && (pk? .units [0x10000]).isNone
#guard (pk? .units32 [0x100000000]).isNone && (pk? .codePoints [0x110000]).isNone
#guard (pk? .smt [0x30000]).isNone

-- The largest element of each carrier packs and reads back.
#guard Carrier.all.all fun c => ((pk? c [c.bound - 1, 0, c.bound - 1]).map toList) ==
  some [c.bound - 1, 0, c.bound - 1]

-- Each element takes the carrier's width, little-endian.
#guard ((pk? .bytes [1, 2]).map (·.data.toList)) == some [1, 2]
#guard ((pk? .units [0x1234]).map (·.data.toList)) == some [0x34, 0x12]
#guard ((pk? .smt [0x2FFFF]).map (·.data.toList)) == some [0xFF, 0xFF, 0x02, 0x00]
#guard ((pk? .units32 [0xDEADBEEF]).map (·.data.toList)) == some [0xEF, 0xBE, 0xAD, 0xDE]
#guard ((pk? .codePoints [0x10FFFF]).map (·.size)) == some 1

-- `StrOf` round trip.
#guard (StrOf.ofPacked (StrOf.mk [0x61, 0xD800, 0x2FFFF] rfl : StrOf .smt).packed).val ==
  [0x61, 0xD800, 0x2FFFF]

/-! ## Values -/

/-- The packed SMT-LIB string of a Lean string's code points (all below `0x30000`). -/
private def p (s : String) : PackedStr .smt := ((pk? .smt (ofLeanString s)).getD (empty .smt))

#guard (p "abcabc").indexOf (p "c") 3 == 5
#guard (p "abc").indexOf (p "") 3 == 3
#guard (p "abc").indexOf (p "") 4 == -1
#guard (p "abc").indexOf (p "b") (-1) == -1
#guard ((p "abcabc").replace (p "b") (p "XY")).toList == ofLeanString "aXYcabc"
#guard ((p "abc").replace (p "") (p "Z")).toList == ofLeanString "Zabc"
#guard ((p "abcdef").substr 4 10).toList == ofLeanString "ef"
#guard ((p "abc").charAt 3).toList == []
#guard (p "ab").lt (p "abc") && !(p "b").lt (p "abc") && (p "abc").le (p "abc")

/-! ## The strings of a carrier

`StrOf c` holds a packed string; each of its functions is checked against the list
function on `val`, including those `agree` does not cover (`toCode`, `isDigit`, `toInt`,
the folds, the instances, `widen` and `cast?`). -/

/-- The string of carrier `c` holding `l`, when `l` fits `c`. -/
private def so? (c : Carrier) (l : List Nat) : Option (StrOf c) := StrOf.ofList? c l

/-- Whether every function on `StrOf c` agrees with its list counterpart on `s`, `t`, `u`. -/
private def agreeStrOf (c : Carrier) (s t u : List Nat) : Bool :=
  match so? c s, so? c t, so? c u with
  | some ss, some st, some su =>
    let is := idxs (max s.length t.length)
    ss.val == s && ss.size == s.length && ss.len == len s &&
    (ss.concat st).val == concat s t &&
    is.all (fun i => is.all fun n => (ss.substr i n).val == substr s i n) &&
    is.all (fun i => (ss.charAt i).val == charAt s i) &&
    st.prefixOf ss == prefixOf t s && st.suffixOf ss == suffixOf t s &&
    ss.contains st == contains s t &&
    is.all (fun i => ss.indexOf st i == indexOf s t i) &&
    (ss.replace st su).val == replace s t u &&
    (ss.replaceAll st su).val == replaceAll s t u &&
    ss.lt st == lt s t && ss.le st == le s t &&
    decide (ss < st) == decide (s < t) && decide (ss ≤ st) == decide (s ≤ t) &&
    (ss == st) == (s == t) && decide (ss = st) == decide (s = t) &&
    ss.toCode == toCode s && ss.isDigit == isDigit s && ss.toInt == toInt s &&
    ss.foldl (fun acc x => acc * 7 + x + 1) 3 == s.foldl (fun acc x => acc * 7 + x + 1) 3 &&
    ss.all (· % 2 == 0) == s.all (· % 2 == 0) &&
    toString ss == toString s &&
    hash ss == hash s
  | _, _, _ => false

/-- `agreeStrOf` on `c` for every triple of strings in `ls`. -/
private def agreeStrOfAll (c : Carrier) (ls : List (List Nat)) : Bool :=
  ls.all fun s => ls.all fun t => ls.all fun u => agreeStrOf c s t u

#guard agreeStrOfAll .bytes (small 0x00 0xFF)
#guard agreeStrOfAll .units (small 0xD800 0x31)
#guard agreeStrOfAll .units32 (small 0xFFFFFFFF 0x30)
#guard agreeStrOfAll .codePoints (small 0x10FFFF 0x39)
#guard agreeStrOfAll .smt (small 0x2FFFF 0x35)
#guard agreeStrOfAll .smt (small 0x30 0x39)
-- Digits: `toInt` and `isDigit` on strings of each carrier.
#guard Carrier.all.all fun c =>
  ((so? c (ofLeanString "0042")).map StrOf.toInt) == some 42 &&
  ((so? c (ofLeanString "4a")).map StrOf.toInt) == some (-1) &&
  ((so? c []).map StrOf.toInt) == some (-1) &&
  ((so? c (ofLeanString "7")).map StrOf.isDigit) == some true
-- `widen` keeps the list, the same bytes between carriers of one width, and new bytes
-- otherwise; `cast?` gives back the string, or nothing when an element does not fit.
#guard ((so? .bytes [0x61, 0xFF]).map fun s =>
  (StrOf.widen (c := .smt) (by decide) s).val) == some [0x61, 0xFF]
#guard ((so? .smt [0x61, 0x2FFFF]).map fun s =>
  (StrOf.widen (c := .codePoints) (by decide) s).val) == some [0x61, 0x2FFFF]
#guard ((so? .smt [0x61, 0x2FFFF]).map fun s =>
  (StrOf.widen (c := .units32) (by decide) s).packed.data == s.packed.data) == some true
#guard ((so? .smt [0x61, 0xFF]).bind fun s => (StrOf.cast? .bytes s).map (·.val)) ==
  some [0x61, 0xFF]
#guard ((so? .smt [0x61, 0x100]).map fun s => (StrOf.cast? .bytes s).isNone) == some true
#guard ((so? .units32 [0x61, 0x2FFFF]).bind fun s => (StrOf.cast? .smt s).map (·.val)) ==
  some [0x61, 0x2FFFF]
#guard ((so? .units32 [0x30000]).map fun s => (StrOf.cast? .smt s).isNone) == some true
-- A string prints as its list of elements.
#guard ((so? .units [0x61, 0xD800]).map toString) == some "[97, 55296]"
#guard toString (StrOf.empty .smt) == "[]"

/-! ## The kernel decides on closed strings

Equality, the order, the searches, `replace`, the folds and `toInt` are defined on the
lists, so `by decide` reduces them in the kernel; compiled code runs their packed
counterparts. Elaboration reaches the default `maxRecDepth` on closed strings of about 30
elements or more (the exact length depends on the goal), so the long strings below are
decided with `decide +kernel`. The hash,
`fromInt` and `replaceAll` do not reduce in the kernel on lists either (`mixHash` is a
primitive, `Nat.toDigits` and `replaceAllGo` recurse by well-founded recursion), so they are
not checked here. -/

/-- The SMT-LIB string of `l`, checked by the kernel. -/
private abbrev k (l : List Nat) (h : Carrier.smt.wf l = true := by decide) : StrOf .smt :=
  StrOf.mk l h

example : k [0x61] ≠ k [0x62] := by decide
example : k [0x61, 0xD800] = k [0x61, 0xD800] := by decide
example : k [0x61] < k [0x62] ∧ k [0x61] ≤ k [0x61] := by decide
example : (k [0x61]).concat (k [0x62]) = k [0x61, 0x62] := by decide
example : (k [0x61, 0x62, 0x63]).substr 1 2 = k [0x62, 0x63] := by decide
example : (k [0x61, 0x62, 0x63]).contains (k [0x62, 0x63]) = true := by decide
example : (k [0x61]).prefixOf (k [0x61, 0x62]) = true ∧
    (k [0x62]).suffixOf (k [0x61, 0x62]) = true := by decide
example : (k [0x61, 0x62, 0x63]).indexOf (k [0x63]) 0 = 2 := by decide
example : (k [0x61, 0x62, 0x63]).replace (k [0x62]) (k [0x58]) = k [0x61, 0x58, 0x63] := by
  decide
example : (k [0x31, 0x32]).toInt = 12 ∧ (k [0x31]).toCode = 0x31 ∧ (k [0x31]).isDigit = true := by
  decide
example : (k [0x61, 0x62]).len = 2 ∧ (k [0x61, 0x62]).charAt 1 = k [0x62] := by decide
example : (k [0x61]).foldl (· + ·) 0 = 0x61 ∧ (k [0x61]).all (· < 0x80) = true := by decide
example : (StrOf.cast? .bytes (k [0x61])).map (·.val) = some [0x61] := by decide

/-- 128 elements, past the elaborator's default recursion depth. -/
private abbrev long : List Nat := (List.range 128).map (0x61 + · % 26)

example : (k long).val = long ∧ (k long).len = 128 := by decide +kernel
example : (k long).contains (k [0x61, 0x62]) = true := by decide +kernel

/-- 31 elements, the first length at which the elaborator's default recursion depth fails on
    the `.val` goal below (the exact length depends on the goal). -/
private abbrev l31 : List Nat := List.replicate 31 0x61

example : (k l31).val = l31 := by decide +kernel

/-- error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information -/
#guard_msgs (error) in
example : (k l31).val = l31 := by decide

/-- 30 elements still decide with the default depth. -/
example : (k (List.replicate 30 0x61)).val = List.replicate 30 0x61 := by decide

end Strata.Str.PackedTests

end
