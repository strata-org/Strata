/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.StrOf
public import Strata.DL.Str.Predicates
public import Strata.DL.Str.Convert

/-! # Writing the strings of every carrier as SMT-LIB strings

SMT-LIB's strings hold the code points below `0x30000`. The `stringsToSmt` phase
(`Strata.Transform.StringsToSmt`) writes the strings of the other carriers as SMT-LIB strings,
so that the SMT encoder only meets SMT-LIB's own. This module defines the encodings, the
operations on encoded strings that stand for the operations on the strings they encode, and a
small language of regular expressions with its translation; `Strata.DL.Str.PairEncodingProps`
proves that each encoding is faithful.

* **Range carriers** (`RangeCarrier`): bytes and UTF-16 units are below `0x10000`, so each is an
  SMT-LIB string already. The encoding is the identity; the encoded strings are those whose
  elements are below the carrier's bound (`RangeCarrier.inRange`), and every operation is SMT-LIB's,
  except `str.from_code`, whose domain is the carrier's (`RangeCarrier.fromCodeE`).
* **Pair carriers** (`PairCarrier`): code points and 32-bit units go above `0x30000`, so each
  element `u` is written as two SMT-LIB characters, a high one `hi u = u / base` and a low one
  `lo u = 0x10000 + u % base`, with `base` `0x400` for code points and `0x10000` for 32-bit
  units. The high characters are below `0x10000` and the low ones at or above it, so an encoded
  needle can only occur in an encoded haystack at an even offset, and the order of encoded
  strings is that of the strings they encode. The encoded strings are the sequences of pairs
  (`PairCarrier.pairs`). Length, `str.at`, `str.substr`, `str.indexof`, `str.to_code` and
  `str.from_code` read the encoding (`lenE`, `charAtE`, `substrE`, `indexOfE`, `toCodeE`,
  `fromCodeE`). Concatenation, `str.contains`, `str.prefixof`, `str.suffixof`, `str.replace`,
  `str.<` and `str.<=` are SMT-LIB's on the encodings. No other operation is: `str.to_int` and
  `str.from_int` read and write one character per digit, which the encoding splits in two, so
  they have no encoded form here (the `stringsToSmt` phase reads them through uninterpreted
  functions), and `str.is_digit` and `str.replace_all` are not operations of these carriers.

`Rx` is a regular-expression language over lists of naturals, its meaning at a carrier given by
`Rx.den`. `PairCarrier.tr` and `RangeCarrier.tr` translate a regex over a carrier into one over
SMT-LIB strings that the encodings of its strings match (`den_tr` in the companion file).
`Rx.den` is this module's own meaning of regexes; relating it to `Strata.SMT.Regex.Re.den`, the
meaning `matches?` decides, and to Core's `str.in_re` on a carrier's strings, is not done here,
and is part of the soundness theorem of `stringsToSmt` that will use these lemmas.

`StrOf.toSmtEnc` is the encoding on the strings of a carrier, the packed representation, and
`encList` the same on their lists. -/

@[expose] public section

namespace Strata.Str

/-- The first low character: low characters are `0x10000` and above, high ones below. -/
def loStart : Nat := 0x10000

/-! ## Range carriers -/

/-- The carriers whose strings are SMT-LIB strings already: bytes and UTF-16 units. -/
inductive RangeCarrier where
  /-- Bytes, below `0x100`. -/
  | bytes
  /-- UTF-16 code units, below `0x10000`. -/
  | units
  deriving DecidableEq, Repr

namespace RangeCarrier

/-- The `Carrier` whose strings this range carrier encodes (`Carrier.bytes` or `Carrier.units`). -/
def carrier : RangeCarrier → Carrier
  | .bytes => .bytes
  | .units => .units

/-- The carrier's bound: `0x100` for bytes, `0x10000` for units. -/
def bound (rc : RangeCarrier) : Nat := rc.carrier.bound

/-- Whether an SMT-LIB string encodes a string of the carrier: every element is below its
    bound. -/
def inRange (rc : RangeCarrier) (y : List Nat) : Bool := y.all (· < rc.bound)

/-- `str.from_code` of the carrier, on SMT-LIB strings: SMT-LIB's, restricted to the carrier's
    elements. -/
def fromCodeE (rc : RangeCarrier) (n : Int) : List Nat :=
  if 0 ≤ n ∧ n < rc.bound then fromCode .smt n else []

end RangeCarrier

/-! ## Pair carriers -/

/-- The carriers whose elements are written as two SMT-LIB characters: code points and 32-bit
    units. -/
inductive PairCarrier where
  /-- Code points, below `0x110000`, split by `0x400`. -/
  | codePoints
  /-- 32-bit units, below `0x100000000`, split by `0x10000`. -/
  | units32
  deriving DecidableEq, Repr

namespace PairCarrier

/-- The `Carrier` whose strings this pair carrier encodes (`Carrier.codePoints` or
    `Carrier.units32`). -/
def carrier : PairCarrier → Carrier
  | .codePoints => .codePoints
  | .units32 => .units32

/-- What an element is split by: its high character is the quotient, its low one `0x10000`
    plus the remainder. -/
def base : PairCarrier → Nat
  | .codePoints => 0x400
  | .units32 => 0x10000

/-- The number of high characters: the carrier's bound divided by `base`. -/
def hiCount : PairCarrier → Nat
  | .codePoints => 0x440
  | .units32 => 0x10000

/-- The carrier's bound. -/
def bound (pc : PairCarrier) : Nat := pc.carrier.bound

/-- The high character of `u`. -/
def hi (pc : PairCarrier) (u : Nat) : Nat := u / pc.base

/-- The low character of `u`. -/
def lo (pc : PairCarrier) (u : Nat) : Nat := loStart + u % pc.base

/-- The encoding: each element as its high character followed by its low one. -/
def enc (pc : PairCarrier) : List Nat → List Nat
  | [] => []
  | u :: s => pc.hi u :: pc.lo u :: pc.enc s

/-- The decoding: each pair of characters as the element it encodes. -/
def dec (pc : PairCarrier) : List Nat → List Nat
  | h :: l :: r => (h * pc.base + (l - loStart)) :: pc.dec r
  | _ => []

/-- Whether `h` is a high character. -/
def isHi (pc : PairCarrier) (h : Nat) : Bool := h < pc.hiCount

/-- Whether `l` is a low character. -/
def isLo (pc : PairCarrier) (l : Nat) : Bool := loStart ≤ l && l < loStart + pc.base

/-- Whether an SMT-LIB string is a sequence of pairs, a high character followed by a low one:
    the encoded strings. -/
def pairs (pc : PairCarrier) : List Nat → Bool
  | [] => true
  | [_] => false
  | h :: l :: r => pc.isHi h && pc.isLo l && pc.pairs r

/-! ### The operations that read the encoding -/

/-- `str.len` of the encoded string: half the length of the encoding. -/
def lenE (y : List Nat) : Int := len y / 2

/-- `str.at s i` on the encoding: the pair at `2 * i`. -/
def charAtE (y : List Nat) (i : Int) : List Nat := substr y (2 * i) 2

/-- `str.substr s i n` on the encoding: `2 * n` characters from `2 * i`. -/
def substrE (y : List Nat) (i n : Int) : List Nat := substr y (2 * i) (2 * n)

/-- `str.indexof s t i` on the encodings: SMT-LIB's from `2 * i`, halved, and `-1` when there is
    none. -/
def indexOfE (y t : List Nat) (i : Int) : Int :=
  if indexOf y t (2 * i) < 0 then -1 else indexOf y t (2 * i) / 2

/-- `str.to_code s` on the encoding: the element a single pair encodes, and `-1` when the
    encoding is not one pair. -/
def toCodeE (pc : PairCarrier) (y : List Nat) : Int :=
  if len y = 2 then toCode (charAt y 0) * pc.base + toCode (charAt y 1) - loStart else -1

/-- `str.from_code n` of the carrier, encoded: the pair of `n` when `n` is an element of the
    carrier, and the empty string otherwise. Both characters are built with SMT-LIB's
    `str.from_code`. -/
def fromCodeE (pc : PairCarrier) (n : Int) : List Nat :=
  if 0 ≤ n ∧ n < pc.bound then
    concat (fromCode .smt (n / pc.base)) (fromCode .smt (loStart + n % pc.base))
  else []

end PairCarrier

/-! ## The encoding of each carrier -/

/-- The encoding of the strings of carrier `c` as SMT-LIB strings, on lists: the pair encoding
    for code points and 32-bit units, the identity otherwise. -/
def encList : Carrier → List Nat → List Nat
  | .codePoints => PairCarrier.codePoints.enc
  | .units32 => PairCarrier.units32.enc
  | _ => id

/-- Every element of a pair encoding is below `0x30000`, when every element encoded fits its
    carrier. -/
theorem PairCarrier.enc_wf (pc : PairCarrier) {s : List Nat} (h : pc.carrier.wf s = true) :
    Carrier.smt.wf (pc.enc s) = true := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    rw [Carrier.wf_cons, Bool.and_eq_true] at h
    obtain ⟨hu, hs⟩ := h
    simp only [enc, Carrier.wf_cons, ih hs, Bool.and_true, Bool.and_eq_true, Carrier.ok,
      decide_eq_true_eq]
    simp only [Carrier.ok, decide_eq_true_eq] at hu
    cases pc <;> simp only [carrier, Carrier.bound, hi, lo, base, loStart] at hu ⊢ <;> omega

/-- The encoding of a string of carrier `c` is an SMT-LIB string. -/
theorem encList_wf {c : Carrier} {s : List Nat} (h : c.wf s = true) :
    Carrier.smt.wf (encList c s) = true := by
  cases c with
  | codePoints => exact PairCarrier.enc_wf .codePoints h
  | units32 => exact PairCarrier.enc_wf .units32 h
  | smt => exact h
  | bytes | units =>
    simp only [encList, id]
    exact Carrier.wf_of_includes (d := _) (by decide) h

/-- The encoding of a string of carrier `c` as an SMT-LIB string (`encList` on its list). -/
def StrOf.toSmtEnc {c : Carrier} (s : StrOf c) : StrOf .smt :=
  StrOf.mk (encList c s.val) (encList_wf s.property)

/-! ## Regular expressions

`Rx` is the regular expressions of SMT-LIB over lists of naturals. `Rx.den N r` is the language
of `r` among the strings of the carrier whose bound is `N`: `all`, `allChar`, `range` and the
complement are relative to the elements below `N`. -/

/-- A regular expression. -/
inductive Rx where
  /-- `re.none`: no string. -/
  | none
  /-- `re.all`: every string. -/
  | all
  /-- `re.allchar`: every string of one element. -/
  | allChar
  /-- `str.to_re t`: the string `t`. -/
  | str (t : List Nat)
  /-- `re.range lo hi`: the one-element strings from `lo` to `hi`. -/
  | range (lo hi : Nat)
  /-- `re.++`. -/
  | cat (a b : Rx)
  /-- `re.union`. -/
  | union (a b : Rx)
  /-- `re.inter`. -/
  | inter (a b : Rx)
  /-- `re.*`. -/
  | star (a : Rx)
  /-- `re.+`. -/
  | plus (a : Rx)
  /-- `re.opt`. -/
  | opt (a : Rx)
  /-- `re.comp`. -/
  | comp (a : Rx)
  /-- `re.diff`. -/
  | diff (a b : Rx)
  /-- `(_ re.loop lo hi)`: from `lo` to `hi` repetitions. -/
  | loop (a : Rx) (lo hi : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Rx

/-- The concatenations of strings of `A`: Kleene's star. -/
inductive Star (A : List Nat → Prop) : List Nat → Prop where
  /-- The empty concatenation. -/
  | nil : Star A []
  /-- A string of `A` followed by a concatenation. -/
  | cons {u v : List Nat} : A u → Star A v → Star A (u ++ v)

/-- The concatenations of `k` strings of `A`. -/
def pow (A : List Nat → Prop) : Nat → List Nat → Prop
  | 0, s => s = []
  | k + 1, s => ∃ u v, s = u ++ v ∧ A u ∧ pow A k v

/-- The language of `r` among the strings whose elements are below `N`. -/
def den (N : Nat) : Rx → List Nat → Prop
  | .none, _ => False
  | .all, s => ∀ u ∈ s, u < N
  | .allChar, s => ∃ u, s = [u] ∧ u < N
  | .str t, s => s = t
  | .range lo hi, s => ∃ u, s = [u] ∧ lo ≤ u ∧ u ≤ hi ∧ u < N
  | .cat a b, s => ∃ v w, s = v ++ w ∧ den N a v ∧ den N b w
  | .union a b, s => den N a s ∨ den N b s
  | .inter a b, s => den N a s ∧ den N b s
  | .star a, s => Star (den N a) s
  | .plus a, s => ∃ v w, s = v ++ w ∧ den N a v ∧ Star (den N a) w
  | .opt a, s => s = [] ∨ den N a s
  | .comp a, s => (∀ u ∈ s, u < N) ∧ ¬ den N a s
  | .diff a b, s => den N a s ∧ ¬ den N b s
  | .loop a lo hi, s => ∃ k, lo ≤ k ∧ k ≤ hi ∧ pow (den N a) k s

/-- The union of the one-element ranges `rs`: one element in one of them. -/
def ofRanges : List (Nat × Nat) → Rx
  | [] => .none
  | (a, b) :: rs => .union (.range a b) (ofRanges rs)

end Rx

/-- Whether `u` is in one of the ranges `rs`. -/
def inRanges (rs : List (Nat × Nat)) (u : Nat) : Bool := rs.any fun (a, b) => a ≤ u && u ≤ b

/-- The bound of SMT-LIB's characters, as the bound of `Rx.den` on encoded strings. -/
def smtBound : Nat := Carrier.smt.bound

namespace RangeCarrier

/-- One element of the carrier, as an SMT-LIB regex. -/
def anyElem (rc : RangeCarrier) : Rx := .range 0 (rc.bound - 1)

/-- The translation of a regex over the carrier into one over SMT-LIB strings: what a
    carrier-relative constructor (`all`, `allChar`, `range`, `comp`) means is restricted to the
    carrier's elements; a literal string with an element outside the carrier matches nothing. -/
def tr (rc : RangeCarrier) : Rx → Rx
  | .none => .none
  | .all => .star rc.anyElem
  | .allChar => rc.anyElem
  | .str t => if t.all (· < rc.bound) then .str t else .none
  | .range lo hi => .range lo (min hi (rc.bound - 1))
  | .cat a b => .cat (rc.tr a) (rc.tr b)
  | .union a b => .union (rc.tr a) (rc.tr b)
  | .inter a b => .inter (rc.tr a) (rc.tr b)
  | .star a => .star (rc.tr a)
  | .plus a => .plus (rc.tr a)
  | .opt a => .opt (rc.tr a)
  | .comp a => .inter (.comp (rc.tr a)) (.star rc.anyElem)
  | .diff a b => .diff (rc.tr a) (rc.tr b)
  | .loop a lo hi => .loop (rc.tr a) lo hi

end RangeCarrier

namespace PairCarrier

/-- One encoded element: a high character followed by a low one. -/
def pairRx (pc : PairCarrier) : Rx :=
  .cat (.range 0 (pc.hiCount - 1)) (.range loStart (loStart + pc.base - 1))

/-- The encodings of the elements from `a` to `b`, for `a ≤ b` below the carrier's bound: at
    most three unions of pairs of ranges, split by high character. -/
def splitRange (pc : PairCarrier) (a b : Nat) : Rx :=
  let ha := a / pc.base
  let hb := b / pc.base
  if ha = hb then
    .cat (.range ha ha) (.range (loStart + a % pc.base) (loStart + b % pc.base))
  else
    .union (.cat (.range ha ha) (.range (loStart + a % pc.base) (loStart + pc.base - 1)))
      (.union
        (if ha + 1 < hb then
          .cat (.range (ha + 1) (hb - 1)) (.range loStart (loStart + pc.base - 1))
        else .none)
        (.cat (.range hb hb) (.range loStart (loStart + b % pc.base))))

/-- The encodings of the elements from `lo` to `hi` of the carrier (`splitRange`), none when
    there is none. -/
def rangeTr (pc : PairCarrier) (lo hi : Nat) : Rx :=
  let hi' := min hi (pc.bound - 1)
  if lo ≤ hi' then pc.splitRange lo hi' else .none

/-- The translation of a regex over the carrier into one over SMT-LIB strings matching the
    encodings of its strings: one element is one pair, a range is split by high character, the
    complement is taken among sequences of pairs, and a literal string with an element outside
    the carrier matches nothing. -/
def tr (pc : PairCarrier) : Rx → Rx
  | .none => .none
  | .all => .star pc.pairRx
  | .allChar => pc.pairRx
  | .str t => if t.all (· < pc.bound) then .str (pc.enc t) else .none
  | .range lo hi => pc.rangeTr lo hi
  | .cat a b => .cat (pc.tr a) (pc.tr b)
  | .union a b => .union (pc.tr a) (pc.tr b)
  | .inter a b => .inter (pc.tr a) (pc.tr b)
  | .star a => .star (pc.tr a)
  | .plus a => .plus (pc.tr a)
  | .opt a => .opt (pc.tr a)
  | .comp a => .inter (.comp (pc.tr a)) (.star pc.pairRx)
  | .diff a b => .diff (pc.tr a) (pc.tr b)
  | .loop a lo hi => .loop (pc.tr a) lo hi

end PairCarrier

/-! ## The validity predicates as ranges

Every validity predicate that tests each element on its own is an `inRanges` test, so a regex
`re.*` of a union of ranges, which the regex translations carry to the encodings. -/

/-- The ranges `ascii` admits. -/
def asciiRanges : List (Nat × Nat) := [(0, 0x7F)]
/-- The ranges `latin1` admits. -/
def latin1Ranges : List (Nat × Nat) := [(0, 0xFF)]
/-- The ranges `inSmt` admits. -/
def inSmtRanges : List (Nat × Nat) := [(0, 0x2FFFF)]
/-- The ranges `scalar` admits. -/
def scalarRanges : List (Nat × Nat) := [(0, 0xD7FF), (0xE000, 0x10FFFF)]
/-- The ranges `escOnly` admits. -/
def escOnlyRanges : List (Nat × Nat) := [(0, 0xD7FF), (0xDC80, 0xDCFF), (0xE000, 0x10FFFF)]
/-- The ranges `noAstralHigh` admits. -/
def noAstralHighRanges : List (Nat × Nat) := [(0, 0xD87F), (0xDC00, 0xFFFFFFFF)]
/-- The ranges `fitsUnits` admits. -/
def fitsUnitsRanges : List (Nat × Nat) := [(0, 0xFFFF)]
/-- The ranges `fitsCodePoints` admits. -/
def fitsCodePointsRanges : List (Nat × Nat) := [(0, 0x10FFFF)]

end Strata.Str

end
