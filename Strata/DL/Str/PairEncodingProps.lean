/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.PairEncoding
import Strata.DL.Str.StrOfProps

/-! # The encodings of `Strata.DL.Str.PairEncoding` are faithful

Facts about the encodings, over the lists of naturals the strings stand for (`StrOf.val`), with
`val_toSmtEnc` as the bridge to the packed strings: the lemmas a soundness theorem for the
`stringsToSmt` phase (that a pass on its output implies the source obligation holds) will use.
No such theorem exists yet, and nothing outside this file uses these lemmas. Such a proof also
reads the shape of an encoding off `PairCarrier.pairs_enc` and `PairCarrier.pairs_even` (an
encoding is a sequence of pairs, of even length).

For the pair carriers (`PairCarrier`, code points and 32-bit units), with `enc` the encoding and
"valid" meaning that every element fits the carrier:

* **The image** (`PairCarrier.pairs_iff`): an SMT-LIB string is a sequence of pairs exactly when
  it is the encoding of a valid string, and `den_star_pairRx` says that the regex the phase
  emits for this, `re.*` of one pair, matches exactly the sequences of pairs.
* **Injectivity** (`PairCarrier.enc_inj`), and decoding (`PairCarrier.dec_enc`: `dec` is a left
  inverse of the encoding, which reading a model's encoded strings back needs).
* **The operations** on valid arguments: `enc_concat`, `len_enc`, `enc_charAt`, `enc_substr`,
  `indexOf_enc` (with its `-1`), `contains_enc`, `prefixOf_enc`, `suffixOf_enc`, `enc_replace`,
  `toCode_enc` and `enc_fromCode`. They rest on the synchronization lemma
  `isPrefixOf_drop_enc_even` (an encoded non-empty needle occurs in an encoded haystack only at
  an even offset) and on `findFrom_enc`, which also covers the empty needle.
* **The order** (`lt_enc`, `le_enc`).
* **Regexes** (`PairCarrier.den_tr`): a valid string is in the language of `r` exactly when its
  encoding is in the language of `tr r`, constructor by constructor (`allChar`, range splitting,
  `comp` and `diff` among sequences of pairs, loop counts, `none`).

For the range carriers (`RangeCarrier`, bytes and units) the encoding is the identity:
`RangeCarrier.inRange_iff` is the image, `RangeCarrier.fromCode_eq` the one operation whose
domain differs from SMT-LIB's, and `RangeCarrier.den_tr` the regexes.

`den_star_ofRanges` turns a predicate that tests each element against ranges into a regex, and
`ascii_eq` and its siblings state each validity predicate of `Strata.DL.Str.Predicates` that is
such a test in this form. -/

public section

namespace Strata.Str

/-! ## Elements -/

namespace PairCarrier

variable (pc : PairCarrier)

/-- The high characters are below the low ones. -/
private theorem hiCount_le : pc.hiCount ≤ loStart := by
  cases pc <;> decide

/-- The high character of an element of the carrier is below `hiCount`. -/
private theorem hi_lt {u : Nat} (hu : u < pc.bound) : pc.hi u < pc.hiCount := by
  cases pc <;> simp only [bound, carrier, Carrier.bound, hi, base, hiCount] at hu ⊢ <;> omega

/-- The low character of an element is a low character. -/
private theorem isLo_lo (u : Nat) : pc.isLo (pc.lo u) = true := by
  simp only [isLo, Bool.and_eq_true, decide_eq_true_eq]
  cases pc <;> simp only [lo, base, loStart] <;> omega

/-- The high character of an element of the carrier is a high character. -/
private theorem isHi_hi {u : Nat} (hu : u < pc.bound) : pc.isHi (pc.hi u) = true := by
  simp only [isHi, decide_eq_true_eq]
  exact pc.hi_lt hu

/-- A low character is not a high character. -/
private theorem lo_ne_hi (u v : Nat) (hv : v < pc.bound) : pc.lo u ≠ pc.hi v := by
  have h1 := pc.hi_lt hv
  have h2 := pc.hiCount_le
  simp only [lo]
  omega

/-- An element is determined by its high and low characters. -/
private theorem eq_of_hi_lo {u v : Nat} (h1 : pc.hi u = pc.hi v) (h2 : pc.lo u = pc.lo v) :
    u = v := by
  cases pc <;> simp only [hi, lo, base, loStart] at h1 h2 <;> omega

/-- The order of elements is the order of their pairs. -/
private theorem lt_iff_hi_lo (u v : Nat) :
    u < v ↔ pc.hi u < pc.hi v ∨ (pc.hi u = pc.hi v ∧ pc.lo u < pc.lo v) := by
  cases pc <;> simp only [hi, lo, base, loStart] <;> omega

/-- A high and a low character encode the element `h * base + (l - 0x10000)`. -/
private theorem hi_lo_of_pair {h l : Nat} (hh : pc.isHi h = true) (hl : pc.isLo l = true) :
    pc.hi (h * pc.base + (l - loStart)) = h ∧ pc.lo (h * pc.base + (l - loStart)) = l ∧
      h * pc.base + (l - loStart) < pc.bound := by
  simp only [isHi, isLo, Bool.and_eq_true, decide_eq_true_eq] at hh hl
  cases pc <;>
    simp only [hi, lo, base, loStart, hiCount, bound, carrier, Carrier.bound] at hh hl ⊢ <;>
    omega

/-! ## The encoding -/

/-- The encoding has two characters per element. -/
private theorem length_enc (s : List Nat) : (pc.enc s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons u s ih => simp only [enc, List.length_cons, ih]; omega

/-- The encoding of a concatenation is the concatenation of the encodings. -/
private theorem enc_append (s t : List Nat) : pc.enc (s ++ t) = pc.enc s ++ pc.enc t := by
  induction s with
  | nil => rfl
  | cons u s ih => simp only [List.cons_append, enc, ih]

/-- The first `2 * k` characters of an encoding encode the first `k` elements. -/
private theorem enc_take (s : List Nat) (k : Nat) :
    (pc.enc s).take (2 * k) = pc.enc (s.take k) := by
  induction s generalizing k with
  | nil => simp [enc]
  | cons u s ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      simp only [enc, List.take_succ_cons, ih]

/-- Dropping `2 * k` characters of an encoding drops `k` elements. -/
private theorem enc_drop (s : List Nat) (k : Nat) :
    (pc.enc s).drop (2 * k) = pc.enc (s.drop k) := by
  induction s generalizing k with
  | nil => simp [enc]
  | cons u s ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      simp only [enc, List.drop_succ_cons, ih]

/-- **The encoding is injective.** -/
theorem enc_inj {s t : List Nat} (h : pc.enc s = pc.enc t) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [enc]
  | cons u s ih =>
    cases t with
    | nil => simp [enc] at h
    | cons v t =>
      simp only [enc, List.cons.injEq] at h
      rw [pc.eq_of_hi_lo h.1 h.2.1, ih h.2.2]

/-- Decoding an encoding gives the string back. -/
theorem dec_enc (s : List Nat) : pc.dec (pc.enc s) = s := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    simp only [enc, dec, ih, List.cons.injEq, and_true]
    cases pc <;> simp only [hi, lo, base, loStart] <;> omega

/-- The encoding of a valid string is a sequence of pairs. -/
theorem pairs_enc {s : List Nat} (hs : pc.carrier.wf s = true) : pc.pairs (pc.enc s) = true := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    rw [Carrier.wf_cons, Bool.and_eq_true, Carrier.ok, decide_eq_true_eq] at hs
    simp only [enc, pairs, pc.isHi_hi hs.1, pc.isLo_lo, ih hs.2, Bool.and_self]

/-- **The image of the encoding**: an SMT-LIB string is a sequence of pairs exactly when it
    encodes a string of the carrier. -/
theorem pairs_iff (y : List Nat) :
    pc.pairs y = true ↔ ∃ s, pc.carrier.wf s = true ∧ y = pc.enc s := by
  constructor
  · intro h
    induction y using PairCarrier.pairs.induct with
    | case1 => exact ⟨[], rfl, rfl⟩
    | case2 => simp [pairs] at h
    | case3 h' l r ih =>
      simp only [pairs, Bool.and_eq_true] at h
      obtain ⟨⟨hh, hl⟩, hr⟩ := h
      obtain ⟨s, hs, rfl⟩ := ih hr
      obtain ⟨e1, e2, e3⟩ := pc.hi_lo_of_pair hh hl
      refine ⟨(h' * pc.base + (l - loStart)) :: s, ?_, ?_⟩
      · rw [Carrier.wf_cons, hs, Bool.and_true, Carrier.ok, decide_eq_true_eq]
        exact e3
      · simp only [enc, e1, e2]
  · rintro ⟨s, hs, rfl⟩
    exact pc.pairs_enc hs

/-- A sequence of pairs has an even length. -/
theorem pairs_even {y : List Nat} (h : pc.pairs y = true) : y.length % 2 = 0 := by
  obtain ⟨s, -, rfl⟩ := (pc.pairs_iff y).1 h
  rw [length_enc]
  omega

/-- A split of an encoding at an even position is the encodings of a split of the string. -/
private theorem enc_eq_append {s v w : List Nat} (h : pc.enc s = v ++ w) (hv : v.length % 2 = 0) :
    v = pc.enc (s.take (v.length / 2)) ∧ w = pc.enc (s.drop (v.length / 2)) := by
  have hk : v.length = 2 * (v.length / 2) := by omega
  constructor
  · rw [← enc_take, h, ← hk, List.take_left]
  · rw [← enc_drop, h, ← hk, List.drop_left]

/-- A prefix of a valid string is valid. -/
private theorem wf_take {s : List Nat} (k : Nat) (hs : pc.carrier.wf s = true) :
    pc.carrier.wf (s.take k) = true := all_take _ k hs

/-- A suffix of a valid string is valid. -/
private theorem wf_drop {s : List Nat} (k : Nat) (hs : pc.carrier.wf s = true) :
    pc.carrier.wf (s.drop k) = true := all_drop _ k hs

/-! ## The operations

Each operation of `Strata.DL.Str.Ops` on valid strings, encoded, is the matching operation on the
encodings: SMT-LIB's own, or one of `Strata.DL.Str.PairEncoding`'s that read the encoding. -/

/-- **`str.++`**: the encoding of a concatenation is the concatenation of the encodings. -/
theorem enc_concat (s t : List Nat) : pc.enc (concat s t) = concat (pc.enc s) (pc.enc t) :=
  pc.enc_append s t

/-- **`str.len`**: the length of a string is half the length of its encoding. -/
theorem len_enc (s : List Nat) : len s = lenE (pc.enc s) := by
  simp only [len, lenE, length_enc]
  omega

/-- **`str.substr`**: a substring, encoded, is the substring of the encoding from `2 * i` of
    `2 * n` characters, including the empty result SMT-LIB gives a negative `i` or `n`. -/
theorem enc_substr (s : List Nat) (i n : Int) : pc.enc (substr s i n) = substrE (pc.enc s) i n := by
  unfold substrE substr
  rw [length_enc]
  split <;> split <;> rename_i h1 h2
  · rw [show (2 * i).toNat = 2 * i.toNat by omega, show (2 * n).toNat = 2 * n.toNat by omega,
      enc_drop, enc_take]
  · omega
  · omega
  · rfl

/-- **`str.at`**: the element at `i`, encoded, is the pair at `2 * i` of the encoding. -/
theorem enc_charAt (s : List Nat) (i : Int) : pc.enc (charAt s i) = charAtE (pc.enc s) i :=
  pc.enc_substr s i 1

/-- An encoded needle is a prefix of an encoded string exactly when the needle is a prefix of
    the string. -/
private theorem isPrefixOf_enc (t s : List Nat) :
    (pc.enc t).isPrefixOf (pc.enc s) = t.isPrefixOf s := by
  induction t generalizing s with
  | nil => rfl
  | cons a t ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      simp only [enc, List.isPrefixOf_cons_cons, ih]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨pc.eq_of_hi_lo h1 h2, h3⟩,
        fun ⟨h1, h3⟩ => ⟨h1 ▸ rfl, h1 ▸ rfl, h3⟩⟩

/-- An encoded non-empty needle does not start at a low character. -/
private theorem isPrefixOf_lo {t : List Nat} (ht : pc.carrier.wf t = true) (hne : t ≠ [])
    (u : Nat) (y : List Nat) : (pc.enc t).isPrefixOf (pc.lo u :: y) = false := by
  cases t with
  | nil => exact absurd rfl hne
  | cons v t =>
    rw [Carrier.wf_cons, Bool.and_eq_true, Carrier.ok, decide_eq_true_eq] at ht
    simp only [enc, List.isPrefixOf_cons_cons, beq_iff_eq, Bool.and_eq_false_imp]
    intro h
    exact absurd h.symm (pc.lo_ne_hi u v ht.1)

/-- **Pair synchronization**: an encoded non-empty needle occurs in an encoded haystack only at
    an even offset. -/
theorem isPrefixOf_drop_enc_even {t : List Nat} (ht : pc.carrier.wf t = true) (hne : t ≠ [])
    (s : List Nat) (k : Nat) (h : (pc.enc t).isPrefixOf ((pc.enc s).drop k) = true) :
    k % 2 = 0 := by
  induction s generalizing k with
  | nil =>
    cases t with
    | nil => exact absurd rfl hne
    | cons v t => simp [enc] at h
  | cons u s ih =>
    match k with
    | 0 => rfl
    | 1 =>
      simp only [enc, List.drop_succ_cons, List.drop_zero, pc.isPrefixOf_lo ht hne] at h
      exact absurd h (by decide)
    | k + 2 =>
      simp only [enc, List.drop_succ_cons] at h
      have := ih k h
      omega

/-- `findFrom` on the empty haystack. -/
private theorem findFrom_nil (t : List Nat) (j : Nat) :
    findFrom t [] j = if t.isPrefixOf [] then some j else none := by
  rw [findFrom.eq_def]

/-- `findFrom` on a non-empty haystack. -/
private theorem findFrom_cons (t : List Nat) (u : Nat) (s : List Nat) (j : Nat) :
    findFrom t (u :: s) j = if t.isPrefixOf (u :: s) then some j else findFrom t s (j + 1) := by
  rw [findFrom.eq_def]

/-- **The search of an encoded needle** from an even position of an encoded haystack finds, at
    twice the position, what the search of the needle finds; the empty needle included. -/
theorem findFrom_enc {t : List Nat} (ht : pc.carrier.wf t = true) (s : List Nat) (j : Nat) :
    findFrom (pc.enc t) (pc.enc s) (2 * j) = (findFrom t s j).map (2 * ·) := by
  induction s generalizing j with
  | nil =>
    show findFrom (pc.enc t) [] (2 * j) = _
    rw [findFrom_nil, findFrom_nil, show (pc.enc t).isPrefixOf [] = t.isPrefixOf [] from
      pc.isPrefixOf_enc t []]
    split <;> rfl
  | cons u s ih =>
    show findFrom (pc.enc t) (pc.hi u :: pc.lo u :: pc.enc s) (2 * j) = _
    rw [findFrom_cons, findFrom_cons t u s j,
      show (pc.enc t).isPrefixOf (pc.hi u :: pc.lo u :: pc.enc s) = t.isPrefixOf (u :: s) from
        pc.isPrefixOf_enc t (u :: s)]
    split
    · rfl
    · by_cases hne : t = []
      · subst hne; simp at *
      · rw [findFrom_cons, pc.isPrefixOf_lo ht hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
        exact ih (j + 1)

/-- **`str.indexof`**: the position of a needle, from `i`, is half the position of the encoded
    needle in the encoded haystack from `2 * i`, and `-1` exactly when that is `-1`; a negative
    `i` gives a negative argument, so `-1` stays `-1`. -/
theorem indexOf_enc {t : List Nat} (ht : pc.carrier.wf t = true) (s : List Nat) (i : Int) :
    indexOf s t i = indexOfE (pc.enc s) (pc.enc t) i := by
  simp only [indexOfE, indexOf, length_enc]
  by_cases h : 0 ≤ i ∧ i ≤ s.length
  · have h' : 0 ≤ 2 * i ∧ 2 * i ≤ ((2 * s.length : Nat) : Int) := by omega
    simp only [h, h', and_self, ↓reduceIte]
    rw [show (2 * i).toNat = 2 * i.toNat by omega, enc_drop, pc.findFrom_enc ht]
    cases findFrom t (s.drop i.toNat) i.toNat with
    | none => simp
    | some j => simp only [Option.map_some]; omega
  · have h' : ¬ (0 ≤ 2 * i ∧ 2 * i ≤ ((2 * s.length : Nat) : Int)) := by omega
    simp only [h, h', ↓reduceIte]
    simp

/-- **`str.contains`** is unchanged on the encodings. -/
theorem contains_enc {t : List Nat} (ht : pc.carrier.wf t = true) (s : List Nat) :
    contains (pc.enc s) (pc.enc t) = contains s t := by
  have h := pc.findFrom_enc ht s 0
  simp only [Nat.mul_zero] at h
  simp only [contains, h, Option.isSome_map]

/-- **`str.prefixof`** is unchanged on the encodings. -/
theorem prefixOf_enc (t s : List Nat) : prefixOf (pc.enc t) (pc.enc s) = prefixOf t s :=
  pc.isPrefixOf_enc t s

/-- `str.suffixof t s` holds exactly when `s` ends with `t`. -/
private theorem suffixOf_iff (t s : List Nat) : suffixOf t s = true ↔ ∃ p, s = p ++ t := by
  rw [suffixOf, List.isPrefixOf_iff_prefix, List.reverse_prefix]
  exact ⟨fun ⟨p, hp⟩ => ⟨p, hp.symm⟩, fun ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩

/-- **`str.suffixof`** is unchanged on the encodings. -/
theorem suffixOf_enc (t s : List Nat) : suffixOf (pc.enc t) (pc.enc s) = suffixOf t s := by
  rw [Bool.eq_iff_iff, suffixOf_iff, suffixOf_iff]
  constructor
  · rintro ⟨q, hq⟩
    have hlen := congrArg List.length hq
    simp only [length_enc, List.length_append] at hlen
    have hq2 : q.length % 2 = 0 := by omega
    obtain ⟨-, h2⟩ := pc.enc_eq_append hq hq2
    have ht := pc.enc_inj h2
    exact ⟨s.take (q.length / 2), by rw [ht, List.take_append_drop]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨pc.enc p, pc.enc_append p t⟩

/-- The encoding of the empty string is empty, and only that one. -/
private theorem enc_isEmpty (t : List Nat) : (pc.enc t).isEmpty = t.isEmpty := by
  cases t <;> rfl

/-- **`str.replace`** is unchanged on the encodings. -/
theorem enc_replace {t : List Nat} (ht : pc.carrier.wf t = true) (s u : List Nat) :
    pc.enc (replace s t u) = replace (pc.enc s) (pc.enc t) (pc.enc u) := by
  unfold replace
  rw [enc_isEmpty]
  split
  · exact pc.enc_append u s
  · have h := pc.findFrom_enc ht s 0
    simp only [Nat.mul_zero] at h
    rw [h]
    cases findFrom t s 0 with
    | none => rfl
    | some j =>
      simp only [Option.map_some, length_enc]
      rw [show 2 * j + 2 * t.length = 2 * (j + t.length) by omega, enc_drop, enc_take,
        enc_append, enc_append]

/-- **`str.to_code`**: the element of a one-element string is what its encoding's pair encodes,
    and `-1` otherwise. -/
theorem toCode_enc (s : List Nat) : toCode s = pc.toCodeE (pc.enc s) := by
  match s with
  | [] => rfl
  | [u] =>
    simp only [toCodeE, enc, len, List.length_cons, List.length_nil, charAt, substr]
    simp only [toCode]
    cases pc <;> simp [hi, lo, base, loStart] <;> omega
  | a :: b :: r =>
    have h : len (pc.enc (a :: b :: r)) ≠ 2 := by simp only [len, length_enc]; simp; omega
    simp only [toCodeE, h, ↓reduceIte, toCode]

/-- **`str.from_code`**: the string of one element `n`, encoded, is the pair of `n` built from
    SMT-LIB's `str.from_code`, and the empty string when `n` is not an element of the carrier. -/
theorem enc_fromCode (n : Int) : pc.enc (fromCode pc.carrier n) = pc.fromCodeE n := by
  unfold fromCodeE
  unfold fromCode
  simp only [Carrier.ok_iff]
  by_cases h : 0 ≤ n ∧ n < pc.bound
  · have h1 : 0 ≤ n ∧ n.toNat < pc.carrier.bound := by simp only [bound] at h; omega
    have h2 : 0 ≤ n / pc.base ∧ (n / pc.base).toNat < Carrier.smt.bound := by
      cases pc <;> simp only [bound, carrier, base, Carrier.bound] at h ⊢ <;> omega
    have h3 : 0 ≤ loStart + n % pc.base ∧ (loStart + n % pc.base).toNat < Carrier.smt.bound := by
      cases pc <;> simp only [bound, carrier, base, Carrier.bound, loStart] at h ⊢ <;> omega
    simp only [h, h1, h2, h3, and_self, ↓reduceIte, enc, concat, List.cons_append,
      List.nil_append, List.cons.injEq, and_true]
    cases pc <;> simp only [bound, carrier, base, Carrier.bound, loStart, hi, lo] at h ⊢ <;> omega
  · have h1 : ¬ (0 ≤ n ∧ n.toNat < pc.carrier.bound) := by simp only [bound] at h; omega
    simp only [h, h1, ↓reduceIte]
    rfl

/-! ## The order -/

/-- **`str.<`**: the order of encodings is the order of the strings. -/
theorem lt_enc (s t : List Nat) : lt (pc.enc s) (pc.enc t) = lt s t := by
  unfold lt
  induction s generalizing t with
  | nil => cases t <;> rfl
  | cons a s ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [enc, lexLt, ih]
      have h1 := pc.lt_iff_hi_lo a b
      have h2 : a = b ↔ pc.hi a = pc.hi b ∧ pc.lo a = pc.lo b :=
        ⟨fun h => by subst h; simp, fun h => pc.eq_of_hi_lo h.1 h.2⟩
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro (h | ⟨h, h' | ⟨h', hx⟩⟩)
        · exact Or.inl (h1.2 (Or.inl h))
        · exact Or.inl (h1.2 (Or.inr ⟨h, h'⟩))
        · exact Or.inr ⟨h2.2 ⟨h, h'⟩, hx⟩
      · rintro (h | ⟨rfl, hx⟩)
        · rcases h1.1 h with h | ⟨h, h'⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, Or.inl h'⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨rfl, hx⟩⟩

/-- **`str.<=`**: the order of encodings is the order of the strings. -/
theorem le_enc (s t : List Nat) : le (pc.enc s) (pc.enc t) = le s t := by
  unfold le
  rw [← lt, ← lt, lt_enc]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨pc.enc_inj, fun h => h ▸ rfl⟩

end PairCarrier

/-! ## Regular expressions -/

namespace Rx

/-- The star of a language of one-element strings holds the strings each of whose elements it
    holds, as a one-element string. -/
private theorem star_single {A : List Nat → Prop} (hA : ∀ v, A v → ∃ c, v = [c]) (s : List Nat) :
    Star A s ↔ ∀ c ∈ s, A [c] := by
  constructor
  · intro h
    induction h with
    | nil => simp
    | @cons u v hu _ ih =>
      obtain ⟨c, rfl⟩ := hA u hu
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hu
      · exact ih x hx
  · intro h
    induction s with
    | nil => exact .nil
    | cons c s ih =>
      exact Star.cons (u := [c]) (h c (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- A union of ranges holds the one-element strings of an element in one of them. -/
private theorem den_ofRanges (N : Nat) (rs : List (Nat × Nat)) (v : List Nat) :
    den N (ofRanges rs) v ↔ ∃ c, v = [c] ∧ inRanges rs c = true ∧ c < N := by
  induction rs with
  | nil => simp [ofRanges, den, inRanges]
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    simp only [ofRanges, den, ih, inRanges, List.any_cons, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (⟨c, rfl, h1, h2, h3⟩ | ⟨c, rfl, h1, h3⟩)
      · exact ⟨c, rfl, Or.inl ⟨h1, h2⟩, h3⟩
      · exact ⟨c, rfl, Or.inr h1, h3⟩
    · rintro ⟨c, rfl, (⟨h1, h2⟩ | h1), h3⟩
      · exact Or.inl ⟨c, rfl, h1, h2, h3⟩
      · exact Or.inr ⟨c, rfl, h1, h3⟩

/-- **A predicate testing each element against ranges is a regex**: `re.*` of the union of the
    ranges holds exactly the strings each of whose elements is in one of them. -/
theorem den_star_ofRanges (N : Nat) (rs : List (Nat × Nat)) (s : List Nat) :
    den N (.star (ofRanges rs)) s ↔ ∀ c ∈ s, inRanges rs c = true ∧ c < N := by
  show Star _ s ↔ _
  rw [star_single (fun v hv => by
    obtain ⟨c, rfl, -⟩ := (den_ofRanges N rs v).1 hv
    exact ⟨c, rfl⟩)]
  simp only [den_ofRanges, List.cons.injEq, and_true, exists_eq_left']

/-- Two one-element ranges in a row hold the two-element strings of an element of each. -/
private theorem den_cat_range (M a1 b1 a2 b2 : Nat) (y : List Nat) :
    den M (.cat (.range a1 b1) (.range a2 b2)) y ↔
      ∃ x1 x2, y = [x1, x2] ∧ a1 ≤ x1 ∧ x1 ≤ b1 ∧ x1 < M ∧ a2 ≤ x2 ∧ x2 ≤ b2 ∧ x2 < M := by
  simp only [den]
  constructor
  · rintro ⟨v, w, rfl, ⟨x1, rfl, h1, h2, h3⟩, ⟨x2, rfl, h4, h5, h6⟩⟩
    exact ⟨x1, x2, rfl, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨x1, x2, rfl, h1, h2, h3, h4, h5, h6⟩
    exact ⟨[x1], [x2], rfl, ⟨x1, rfl, h1, h2, h3⟩, ⟨x2, rfl, h4, h5, h6⟩⟩

/-- A string is in the language of `re.union a b` exactly when it is in that of `a` or of `b`. -/
private theorem den_union (M : Nat) (a b : Rx) (s : List Nat) :
    den M (.union a b) s ↔ den M a s ∨ den M b s :=
  Iff.rfl

/-- The language of `re.none` is empty. -/
private theorem den_none (M : Nat) (s : List Nat) : den M .none s ↔ False := Iff.rfl

/-- Two one-element ranges in a row, on a two-element string. -/
private theorem den_cat_range_pair (M a1 b1 a2 b2 x1 x2 : Nat) :
    den M (.cat (.range a1 b1) (.range a2 b2)) [x1, x2] ↔
      a1 ≤ x1 ∧ x1 ≤ b1 ∧ x1 < M ∧ a2 ≤ x2 ∧ x2 ≤ b2 ∧ x2 < M := by
  rw [den_cat_range]
  constructor
  · rintro ⟨y1, y2, he, h⟩
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  · intro h
    exact ⟨x1, x2, rfl, h⟩

/-- `pow` of a concatenation. -/
private theorem pow_succ (A : List Nat → Prop) (k : Nat) (s : List Nat) :
    pow A (k + 1) s ↔ ∃ u v, s = u ++ v ∧ A u ∧ pow A k v := Iff.rfl

end Rx

open Rx

namespace PairCarrier

variable (pc : PairCarrier)

/-- A concatenation of sequences of pairs is a sequence of pairs. -/
private theorem pairs_append {v w : List Nat} (hv : pc.pairs v = true) (hw : pc.pairs w = true) :
    pc.pairs (v ++ w) = true := by
  obtain ⟨s, hs, rfl⟩ := (pc.pairs_iff v).1 hv
  obtain ⟨t, ht, rfl⟩ := (pc.pairs_iff w).1 hw
  rw [← enc_append]
  exact pc.pairs_enc (by rw [Carrier.wf_append, hs, ht]; rfl)

/-- Valid strings, as `Rx.den` reads the carrier's elements. -/
private theorem wf_iff_lt (s : List Nat) : pc.carrier.wf s = true ↔ ∀ u ∈ s, u < pc.bound := by
  rw [Carrier.wf_iff]; rfl

/-- One pair holds the encodings of the one-element strings. -/
private theorem den_pairRx (y : List Nat) :
    den smtBound pc.pairRx y ↔ ∃ u, u < pc.bound ∧ y = [pc.hi u, pc.lo u] := by
  rw [pairRx, den_cat_range]
  constructor
  · rintro ⟨x1, x2, rfl, -, h2, -, h4, h5, -⟩
    have hh : pc.isHi x1 = true := by
      simp only [isHi, decide_eq_true_eq]; have := pc.hiCount_le; cases pc <;>
        simp only [hiCount] at h2 ⊢ <;> omega
    have hl : pc.isLo x2 = true := by
      simp only [isLo, Bool.and_eq_true, decide_eq_true_eq]; cases pc <;>
        simp only [base, loStart] at h4 h5 ⊢ <;> omega
    obtain ⟨e1, e2, e3⟩ := pc.hi_lo_of_pair hh hl
    exact ⟨_, e3, by rw [e1, e2]⟩
  · rintro ⟨u, hu, rfl⟩
    have := pc.hi_lt hu
    cases pc <;>
      simp only [hi, lo, base, loStart, hiCount, smtBound, Carrier.bound] at this ⊢ <;>
      exact ⟨_, _, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **The regex of the image**: `re.*` of one pair holds exactly the sequences of pairs. -/
theorem den_star_pairRx (y : List Nat) : den smtBound (.star pc.pairRx) y ↔ pc.pairs y = true := by
  show Star _ y ↔ _
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons hu _ ih =>
      obtain ⟨u, hlt, rfl⟩ := (pc.den_pairRx _).1 hu
      exact pc.pairs_append (pc.pairs_enc (s := [u]) (by
        rw [Carrier.wf_cons, Carrier.wf_nil, Bool.and_true, Carrier.ok_iff]; exact hlt)) ih
  · intro h
    obtain ⟨s, hs, rfl⟩ := (pc.pairs_iff y).1 h
    clear h
    induction s with
    | nil => exact .nil
    | cons u s ih =>
      rw [Carrier.wf_cons, Bool.and_eq_true, Carrier.ok_iff] at hs
      exact Star.cons (u := [pc.hi u, pc.lo u]) ((pc.den_pairRx _).2 ⟨u, hs.1, rfl⟩) (ih hs.2)

/-- A string a split range holds is two characters. -/
private theorem pair_of_cat_range {M a1 b1 a2 b2 : Nat} {y : List Nat}
    (h : den M (.cat (.range a1 b1) (.range a2 b2)) y) : ∃ x1 x2, y = [x1, x2] := by
  obtain ⟨x1, x2, rfl, -⟩ := (den_cat_range M a1 b1 a2 b2 y).1 h
  exact ⟨x1, x2, rfl⟩

/-- Every string the range translation holds is two characters. -/
private theorem rangeTr_shape {lo hi : Nat} {y : List Nat}
    (h : den smtBound (pc.rangeTr lo hi) y) : ∃ x1 x2, y = [x1, x2] := by
  unfold rangeTr splitRange at h
  simp only [] at h
  split at h
  · split at h
    · exact pair_of_cat_range h
    · simp only [den] at h
      rcases h with h | h | h
      · exact pair_of_cat_range h
      · split at h
        · exact pair_of_cat_range h
        · exact h.elim
      · exact pair_of_cat_range h
  · exact h.elim

/-- The pairs the range translation holds: those encoding an element from `lo` to `hi` of the
    carrier, written through the characters. -/
private theorem den_rangeTr_pair (a b x1 x2 : Nat) :
    den smtBound (pc.rangeTr a b) [x1, x2] ↔
      x1 < pc.hiCount ∧ loStart ≤ x2 ∧ x2 < loStart + pc.base ∧
        a ≤ x1 * pc.base + (x2 - loStart) ∧ x1 * pc.base + (x2 - loStart) ≤ b := by
  unfold rangeTr splitRange
  simp only []
  generalize hm : min b (pc.bound - 1) = m
  have hm1 : m ≤ b := hm ▸ Nat.min_le_left _ _
  have hm2 : m ≤ pc.bound - 1 := hm ▸ Nat.min_le_right _ _
  have hm3 : m = b ∨ m = pc.bound - 1 := by rw [← hm]; omega
  have hB := pc.hiCount_le
  by_cases h1 : a ≤ m
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a / pc.base = m / pc.base
    · simp only [h2, ↓reduceIte, den_cat_range_pair]
      cases pc <;> simp only [base, hiCount, bound, carrier, Carrier.bound, loStart, smtBound]
        at h1 h2 hm1 hm2 hm3 hB ⊢ <;> omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : a / pc.base + 1 < m / pc.base
      · simp only [h3, ↓reduceIte, den_union, den_cat_range_pair]
        cases pc <;> simp only [base, hiCount, bound, carrier, Carrier.bound, loStart, smtBound]
          at h1 h2 h3 hm1 hm2 hm3 hB ⊢ <;> omega
      · simp only [h3, ↓reduceIte, den_union, den_none, den_cat_range_pair, false_or]
        cases pc <;> simp only [base, hiCount, bound, carrier, Carrier.bound, loStart, smtBound]
          at h1 h2 h3 hm1 hm2 hm3 hB ⊢ <;> omega
  · simp only [h1, ↓reduceIte, den_none, false_iff]
    cases pc <;> simp only [base, hiCount, bound, carrier, Carrier.bound, loStart]
      at h1 hm1 hm2 hm3 hB ⊢ <;> omega

/-- **Range splitting**: the range translation holds exactly the encodings of the elements of
    the carrier from `a` to `b`. -/
private theorem den_rangeTr (a b u : Nat) (hu : u < pc.bound) :
    den smtBound (pc.rangeTr a b) [pc.hi u, pc.lo u] ↔ a ≤ u ∧ u ≤ b := by
  rw [den_rangeTr_pair]
  have := pc.hi_lt hu
  cases pc <;>
    simp only [PairCarrier.hi, PairCarrier.lo, base, loStart, hiCount, bound, carrier,
      Carrier.bound] at hu this ⊢ <;> omega

/-- Every string the translation of a regex holds is a sequence of pairs. -/
private theorem pairs_of_den_tr : ∀ (r : Rx) (y : List Nat), den smtBound (pc.tr r) y → pc.pairs y = true
  | .none, _, h => h.elim
  | .all, y, h => (pc.den_star_pairRx y).1 h
  | .allChar, y, h => by
    obtain ⟨u, hu, rfl⟩ := (pc.den_pairRx y).1 h
    exact pc.pairs_enc (s := [u]) (by
      rw [Carrier.wf_cons, Carrier.wf_nil, Bool.and_true, Carrier.ok_iff]; exact hu)
  | .str t, y, h => by
    simp only [tr] at h
    split at h
    · rename_i ht
      simp only [den] at h
      subst h
      exact pc.pairs_enc ht
    · exact h.elim
  | .range lo hi, y, h => by
    obtain ⟨x1, x2, rfl⟩ := pc.rangeTr_shape h
    have h' := (pc.den_rangeTr_pair lo hi x1 x2).1 h
    simp only [pairs, isHi, isLo, Bool.and_eq_true, decide_eq_true_eq, and_true]
    exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
  | .cat a b, y, h => by
    obtain ⟨v, w, rfl, hv, hw⟩ := h
    exact pc.pairs_append (pairs_of_den_tr a v hv) (pairs_of_den_tr b w hw)
  | .union a b, y, h => h.elim (pairs_of_den_tr a y) (pairs_of_den_tr b y)
  | .inter a _, y, h => pairs_of_den_tr a y h.1
  | .star a, y, h => by
    show pc.pairs y = true
    change Star _ y at h
    induction h with
    | nil => rfl
    | cons hu _ ih => exact pc.pairs_append (pairs_of_den_tr a _ hu) ih
  | .plus a, y, h => by
    obtain ⟨v, w, rfl, hv, hw⟩ := h
    refine pc.pairs_append (pairs_of_den_tr a v hv) ?_
    induction hw with
    | nil => rfl
    | cons hu _ ih => exact pc.pairs_append (pairs_of_den_tr a _ hu) ih
  | .opt a, y, h => h.elim (fun h => h ▸ rfl) (pairs_of_den_tr a y)
  | .comp _, y, h => (pc.den_star_pairRx y).1 h.2
  | .diff a _, y, h => pairs_of_den_tr a y h.1
  | .loop a _ _, y, h => by
    obtain ⟨k, -, -, hk⟩ := h
    induction k generalizing y with
    | zero => exact (show y = [] from hk) ▸ rfl
    | succ k ih =>
      obtain ⟨v, w, rfl, hv, hw⟩ := hk
      exact pc.pairs_append (pairs_of_den_tr a v hv) (ih w hw)

/-- Concatenation translates: for source languages `A`, `A'` read on valid strings as `B`, `B'`
    read on their encodings, where `B` holds only sequences of pairs, the concatenations of
    `A` and `A'` are read as those of `B` and `B'`. -/
private theorem cat_tr {A A' B B' : List Nat → Prop}
    (hA : ∀ s, pc.carrier.wf s = true → (A s ↔ B (pc.enc s)))
    (hA' : ∀ s, pc.carrier.wf s = true → (A' s ↔ B' (pc.enc s)))
    (hB : ∀ y, B y → pc.pairs y = true) {s : List Nat} (hs : pc.carrier.wf s = true) :
    (∃ v w, s = v ++ w ∧ A v ∧ A' w) ↔ (∃ v w, pc.enc s = v ++ w ∧ B v ∧ B' w) := by
  constructor
  · rintro ⟨v, w, rfl, hv, hw⟩
    rw [Carrier.wf_append, Bool.and_eq_true] at hs
    exact ⟨pc.enc v, pc.enc w, pc.enc_append v w, (hA v hs.1).1 hv, (hA' w hs.2).1 hw⟩
  · rintro ⟨v, w, he, hv, hw⟩
    obtain ⟨e1, e2⟩ := pc.enc_eq_append he (pc.pairs_even (hB v hv))
    have h1 := pc.wf_take (v.length / 2) hs
    have h2 := pc.wf_drop (v.length / 2) hs
    refine ⟨_, _, (List.take_append_drop (v.length / 2) s).symm, (hA _ h1).2 (e1 ▸ hv),
      (hA' _ h2).2 (e2 ▸ hw)⟩

/-- Star translates: for a source language `A` read on valid strings as `B` read on their
    encodings, where `B` holds only sequences of pairs, the star of `A` is read as the star of
    `B`. -/
private theorem star_tr {A B : List Nat → Prop}
    (hA : ∀ s, pc.carrier.wf s = true → (A s ↔ B (pc.enc s)))
    (hB : ∀ y, B y → pc.pairs y = true) {s : List Nat} (hs : pc.carrier.wf s = true) :
    Star A s ↔ Star B (pc.enc s) := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | @cons u v hu _ ih =>
      rw [Carrier.wf_append, Bool.and_eq_true] at hs
      rw [enc_append]
      exact .cons ((hA u hs.1).1 hu) (ih hs.2)
  · intro h
    suffices ∀ y, Star B y → ∀ s, pc.carrier.wf s = true → y = pc.enc s → Star A s from
      this _ h s hs rfl
    intro y hy
    induction hy with
    | nil =>
      intro s _ he
      cases s with
      | nil => exact .nil
      | cons _ _ => simp [enc] at he
    | @cons u v hu _ ih =>
      intro s hs he
      obtain ⟨e1, e2⟩ := pc.enc_eq_append he.symm (pc.pairs_even (hB u hu))
      have h1 := pc.wf_take (u.length / 2) hs
      have h2 := pc.wf_drop (u.length / 2) hs
      rw [← List.take_append_drop (u.length / 2) s]
      exact .cons ((hA _ h1).2 (e1 ▸ hu)) (ih _ h2 e2)

/-- A string of the star of a language of sequences of pairs is a sequence of pairs. -/
private theorem pairs_of_star {B : List Nat → Prop} (hB : ∀ y, B y → pc.pairs y = true)
    {y : List Nat} (h : Star B y) : pc.pairs y = true := by
  induction h with
  | nil => rfl
  | cons hu _ ih => exact pc.pairs_append (hB _ hu) ih

/-- `pow` translates: for a source language `A` read on valid strings as `B` read on their
    encodings, where `B` holds only sequences of pairs, `A` repeated `k` times is read as `B`
    repeated `k` times. -/
private theorem pow_tr {A B : List Nat → Prop}
    (hA : ∀ s, pc.carrier.wf s = true → (A s ↔ B (pc.enc s)))
    (hB : ∀ y, B y → pc.pairs y = true) (k : Nat) :
    ∀ s, pc.carrier.wf s = true → (pow A k s ↔ pow B k (pc.enc s)) := by
  induction k with
  | zero =>
    intro s _
    simp only [pow]
    exact ⟨fun h => by subst h; rfl, fun h => by cases s <;> simp_all [enc]⟩
  | succ k ih =>
    intro s hs
    rw [pow_succ, pow_succ]
    exact pc.cat_tr hA ih hB hs

/-- **Regexes translate**: a valid string is in the language of `r` over the carrier exactly
    when its encoding is in the language of `tr r` over SMT-LIB strings, constructor by
    constructor: one element is one pair, a range is split by high character (`den_rangeTr`), a
    complement or a difference is taken among sequences of pairs, a loop keeps its counts, and
    `none` stays `none`. -/
theorem den_tr : ∀ (r : Rx) (s : List Nat), pc.carrier.wf s = true →
    (den pc.bound r s ↔ den smtBound (pc.tr r) (pc.enc s))
  | .none, _, _ => Iff.rfl
  | .all, s, hs => by
    show den pc.bound .all s ↔ den smtBound (.star pc.pairRx) (pc.enc s)
    rw [den_star_pairRx]
    exact ⟨fun _ => pc.pairs_enc hs, fun _ => (pc.wf_iff_lt s).1 hs⟩
  | .allChar, s, hs => by
    rw [tr, den_pairRx]
    simp only [den]
    constructor
    · rintro ⟨u, rfl, hu⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨u, pc.enc_inj (s := s) (t := [u]) he, hu⟩
  | .str t, s, hs => by
    simp only [tr]
    split
    · simp only [den]
      exact ⟨fun h => h ▸ rfl, pc.enc_inj⟩
    · rename_i ht
      simp only [den, iff_false]
      rintro rfl
      exact ht hs
  | .range lo hi, s, hs => by
    simp only [tr, den]
    constructor
    · rintro ⟨u, rfl, h1, h2, h3⟩
      exact (pc.den_rangeTr lo hi u h3).2 ⟨h1, h2⟩
    · intro h
      obtain ⟨x1, x2, he⟩ := pc.rangeTr_shape h
      match s, hs, he with
      | [u], hs, he =>
        have hu : u < pc.bound := by
          rw [Carrier.wf_cons, Carrier.wf_nil, Bool.and_true, Carrier.ok_iff] at hs; exact hs
        exact ⟨u, rfl, ((pc.den_rangeTr lo hi u hu).1 h).1, ((pc.den_rangeTr lo hi u hu).1 h).2,
          hu⟩
      | [], _, he => simp [enc] at he
      | _ :: _ :: _, _, he => simp [enc] at he
  | .cat a b, s, hs =>
    pc.cat_tr (den_tr a) (den_tr b) (pc.pairs_of_den_tr a) hs
  | .union a b, s, hs => or_congr (den_tr a s hs) (den_tr b s hs)
  | .inter a b, s, hs => and_congr (den_tr a s hs) (den_tr b s hs)
  | .star a, s, hs => pc.star_tr (den_tr a) (pc.pairs_of_den_tr a) hs
  | .plus a, s, hs =>
    pc.cat_tr (den_tr a) (fun s hs => pc.star_tr (den_tr a) (pc.pairs_of_den_tr a) hs)
      (pc.pairs_of_den_tr a) hs
  | .opt a, s, hs => by
    show s = [] ∨ _ ↔ pc.enc s = [] ∨ _
    rw [den_tr a s hs]
    have : s = [] ↔ pc.enc s = [] := ⟨fun h => by subst h; rfl, fun h => by cases s <;> simp_all [enc]⟩
    rw [this]
  | .comp a, s, hs => by
    show (_ ∧ ¬ _) ↔ ((_ ∧ ¬ _) ∧ _)
    rw [den_tr a s hs, den_star_pairRx]
    have h1 := (pc.wf_iff_lt s).1 hs
    have h2 : ∀ u ∈ pc.enc s, u < smtBound := by
      have := pc.enc_wf hs
      rw [Carrier.wf_iff] at this
      exact this
    exact ⟨fun ⟨_, h⟩ => ⟨⟨h2, h⟩, pc.pairs_enc hs⟩, fun ⟨⟨_, h⟩, _⟩ => ⟨h1, h⟩⟩
  | .diff a b, s, hs => and_congr (den_tr a s hs) (not_congr (den_tr b s hs))
  | .loop a lo hi, s, hs => by
    show (∃ k, _ ∧ _ ∧ _) ↔ (∃ k, _ ∧ _ ∧ _)
    exact exists_congr fun k => and_congr Iff.rfl (and_congr Iff.rfl
      (pc.pow_tr (den_tr a) (pc.pairs_of_den_tr a) k s hs))

end PairCarrier

/-! ## Range carriers -/

namespace RangeCarrier

variable (rc : RangeCarrier)

/-- **The image of the identity encoding**: an SMT-LIB string encodes a string of the carrier
    exactly when every element is below the carrier's bound. -/
theorem inRange_iff (y : List Nat) :
    rc.inRange y = true ↔ ∃ s, rc.carrier.wf s = true ∧ y = s :=
  ⟨fun h => ⟨y, h, rfl⟩, fun ⟨_, hs, he⟩ => he ▸ hs⟩

/-- **`str.from_code`** of the carrier is SMT-LIB's restricted to the carrier's elements; every
    other operation of the carrier is SMT-LIB's, on the same lists. -/
theorem fromCode_eq (n : Int) : fromCode rc.carrier n = rc.fromCodeE n := by
  unfold fromCodeE fromCode
  simp only [Carrier.ok_iff]
  by_cases h : 0 ≤ n ∧ n < rc.bound
  · have h1 : 0 ≤ n ∧ n.toNat < rc.carrier.bound := by simp only [bound] at h; omega
    have h2 : 0 ≤ n ∧ n.toNat < Carrier.smt.bound := by
      cases rc <;> simp only [bound, carrier, Carrier.bound] at h ⊢ <;> omega
    simp only [h, h1, h2, and_self, ↓reduceIte]
  · have h1 : ¬ (0 ≤ n ∧ n.toNat < rc.carrier.bound) := by simp only [bound] at h; omega
    simp only [h, h1, ↓reduceIte]

/-- The carrier's elements, as `Rx.den` reads them. -/
private theorem wf_iff_lt (s : List Nat) : rc.carrier.wf s = true ↔ ∀ u ∈ s, u < rc.bound := by
  rw [Carrier.wf_iff]; rfl

/-- The carrier's bound is below SMT-LIB's. -/
private theorem bound_le : rc.bound ≤ smtBound := by
  cases rc <;> decide

/-- One element of the carrier holds the one-element strings of the carrier. -/
private theorem den_anyElem (y : List Nat) :
    den smtBound rc.anyElem y ↔ ∃ u, y = [u] ∧ u < rc.bound := by
  have hbd := rc.bound_le
  have h0 : 0 < rc.bound := by cases rc <;> decide
  simp only [anyElem, den]
  exact ⟨fun ⟨u, h1, _, h3, _⟩ => ⟨u, h1, by omega⟩,
    fun ⟨u, h1, h2⟩ => ⟨u, h1, Nat.zero_le _, by omega, by omega⟩⟩

/-- **The regex of the image**: `re.*` of one element of the carrier holds exactly the strings
    whose elements are below the carrier's bound. -/
private theorem den_star_anyElem (y : List Nat) :
    den smtBound (.star rc.anyElem) y ↔ rc.inRange y = true := by
  show Star _ y ↔ _
  rw [star_single (fun v hv => by
    obtain ⟨u, rfl, -⟩ := (rc.den_anyElem v).1 hv
    exact ⟨u, rfl⟩)]
  simp only [den_anyElem, List.cons.injEq, and_true, exists_eq_left', inRange, List.all_eq_true,
    decide_eq_true_eq]

/-- Every string the translation of a regex holds encodes a string of the carrier. -/
private theorem inRange_of_den_tr : ∀ (r : Rx) (y : List Nat), den smtBound (rc.tr r) y →
    rc.inRange y = true
  | .none, _, h => h.elim
  | .all, y, h => (rc.den_star_anyElem y).1 h
  | .allChar, y, h => by
    obtain ⟨u, rfl, hu⟩ := (rc.den_anyElem y).1 h
    simp [inRange, hu]
  | .str t, y, h => by
    simp only [tr] at h
    split at h
    · simp only [den] at h; subst h; assumption
    · exact h.elim
  | .range lo hi, y, h => by
    obtain ⟨u, rfl, -, h2, -⟩ := h
    have h0 : 0 < rc.bound := by cases rc <;> decide
    simp only [inRange, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
    omega
  | .cat a b, y, h => by
    obtain ⟨v, w, rfl, hv, hw⟩ := h
    simp only [inRange, List.all_append, Bool.and_eq_true]
    exact ⟨inRange_of_den_tr a v hv, inRange_of_den_tr b w hw⟩
  | .union a b, y, h => h.elim (inRange_of_den_tr a y) (inRange_of_den_tr b y)
  | .inter a _, y, h => inRange_of_den_tr a y h.1
  | .star a, y, h => by
    change Star _ y at h
    induction h with
    | nil => rfl
    | @cons u v hu _ ih =>
      simp only [inRange, List.all_append, Bool.and_eq_true] at ih ⊢
      exact ⟨inRange_of_den_tr a u hu, ih⟩
  | .plus a, y, h => by
    obtain ⟨v, w, rfl, hv, hw⟩ := h
    simp only [inRange, List.all_append, Bool.and_eq_true]
    refine ⟨inRange_of_den_tr a v hv, ?_⟩
    induction hw with
    | nil => rfl
    | @cons u v hu _ ih =>
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨inRange_of_den_tr a u hu, ih⟩
  | .opt a, y, h => h.elim (fun h => h ▸ rfl) (inRange_of_den_tr a y)
  | .comp _, y, h => (rc.den_star_anyElem y).1 h.2
  | .diff a _, y, h => inRange_of_den_tr a y h.1
  | .loop a _ _, y, h => by
    obtain ⟨k, -, -, hk⟩ := h
    induction k generalizing y with
    | zero => exact (show y = [] from hk) ▸ rfl
    | succ k ih =>
      obtain ⟨v, w, rfl, hv, hw⟩ := hk
      simp only [inRange, List.all_append, Bool.and_eq_true]
      exact ⟨inRange_of_den_tr a v hv, ih w hw⟩

/-- Star translates, for languages that agree on the strings of the carrier. -/
private theorem star_tr {A B : List Nat → Prop}
    (hA : ∀ s, rc.carrier.wf s = true → (A s ↔ B s)) {s : List Nat}
    (hs : rc.carrier.wf s = true) : Star A s ↔ Star B s := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | @cons u v hu _ ih =>
      rw [Carrier.wf_append, Bool.and_eq_true] at hs
      exact .cons ((hA u hs.1).1 hu) (ih hs.2)
  · intro h
    induction h with
    | nil => exact .nil
    | @cons u v hu _ ih =>
      rw [Carrier.wf_append, Bool.and_eq_true] at hs
      exact .cons ((hA u hs.1).2 hu) (ih hs.2)

/-- Concatenation translates, for languages that agree on the strings of the carrier. -/
private theorem cat_tr {A A' B B' : List Nat → Prop}
    (hA : ∀ s, rc.carrier.wf s = true → (A s ↔ B s))
    (hA' : ∀ s, rc.carrier.wf s = true → (A' s ↔ B' s)) {s : List Nat}
    (hs : rc.carrier.wf s = true) :
    (∃ v w, s = v ++ w ∧ A v ∧ A' w) ↔ (∃ v w, s = v ++ w ∧ B v ∧ B' w) := by
  constructor
  · rintro ⟨v, w, rfl, hv, hw⟩
    rw [Carrier.wf_append, Bool.and_eq_true] at hs
    exact ⟨v, w, rfl, (hA v hs.1).1 hv, (hA' w hs.2).1 hw⟩
  · rintro ⟨v, w, rfl, hv, hw⟩
    rw [Carrier.wf_append, Bool.and_eq_true] at hs
    exact ⟨v, w, rfl, (hA v hs.1).2 hv, (hA' w hs.2).2 hw⟩

/-- `pow` translates, for languages that agree on the strings of the carrier. -/
private theorem pow_tr {A B : List Nat → Prop}
    (hA : ∀ s, rc.carrier.wf s = true → (A s ↔ B s)) (k : Nat) :
    ∀ s, rc.carrier.wf s = true → (pow A k s ↔ pow B k s) := by
  induction k with
  | zero => intro s _; exact Iff.rfl
  | succ k ih =>
    intro s hs
    rw [pow_succ, pow_succ]
    exact rc.cat_tr hA ih hs

/-- **Regexes translate**: a string of the carrier is in the language of `r` over the carrier
    exactly when it is in the language of `tr r` over SMT-LIB strings: one element, a range and
    a complement are restricted to the carrier's elements. -/
theorem den_tr : ∀ (r : Rx) (s : List Nat), rc.carrier.wf s = true →
    (den rc.bound r s ↔ den smtBound (rc.tr r) s)
  | .none, _, _ => Iff.rfl
  | .all, s, hs => by
    show den rc.bound .all s ↔ den smtBound (.star rc.anyElem) s
    rw [den_star_anyElem]
    exact ⟨fun _ => hs, fun _ => (rc.wf_iff_lt s).1 hs⟩
  | .allChar, s, _ => by
    show den rc.bound .allChar s ↔ den smtBound rc.anyElem s
    rw [den_anyElem]
    rfl
  | .str t, s, hs => by
    simp only [tr]
    split
    · exact Iff.rfl
    · rename_i ht
      simp only [den, iff_false]
      rintro rfl
      exact ht hs
  | .range lo hi, s, hs => by
    simp only [tr, den]
    have hbd := rc.bound_le
    constructor
    · rintro ⟨u, rfl, h1, h2, h3⟩; exact ⟨u, rfl, h1, by omega, by omega⟩
    · rintro ⟨u, rfl, h1, h2, -⟩
      have hu := (rc.wf_iff_lt [u]).1 hs u (by simp)
      exact ⟨u, rfl, h1, by omega, hu⟩
  | .cat a b, s, hs => rc.cat_tr (den_tr a) (den_tr b) hs
  | .union a b, s, hs => or_congr (den_tr a s hs) (den_tr b s hs)
  | .inter a b, s, hs => and_congr (den_tr a s hs) (den_tr b s hs)
  | .star a, s, hs => rc.star_tr (den_tr a) hs
  | .plus a, s, hs => rc.cat_tr (den_tr a) (fun s hs => rc.star_tr (den_tr a) hs) hs
  | .opt a, s, hs => or_congr Iff.rfl (den_tr a s hs)
  | .comp a, s, hs => by
    show (_ ∧ ¬ _) ↔ ((_ ∧ ¬ _) ∧ _)
    rw [den_tr a s hs, den_star_anyElem]
    have h1 := (rc.wf_iff_lt s).1 hs
    have h2 : ∀ u ∈ s, u < smtBound := fun u hu => Nat.lt_of_lt_of_le (h1 u hu) rc.bound_le
    exact ⟨fun ⟨_, h⟩ => ⟨⟨h2, h⟩, hs⟩, fun ⟨⟨_, h⟩, _⟩ => ⟨h1, h⟩⟩
  | .diff a b, s, hs => and_congr (den_tr a s hs) (not_congr (den_tr b s hs))
  | .loop a lo hi, s, hs => by
    show (∃ k, _ ∧ _ ∧ _) ↔ (∃ k, _ ∧ _ ∧ _)
    exact exists_congr fun k => and_congr Iff.rfl (and_congr Iff.rfl
      (rc.pow_tr (den_tr a) k s hs))

end RangeCarrier

/-! ## The validity predicates as ranges -/

/-- `ascii` tests each element against `asciiRanges`. -/
theorem ascii_eq (s : List Nat) : ascii s = s.all (inRanges asciiRanges) := by
  unfold ascii; congr 1; funext u
  rw [Bool.eq_iff_iff]; simp only [inRanges, asciiRanges]; simp; omega

/-- `latin1` tests each element against `latin1Ranges`. -/
theorem latin1_eq (s : List Nat) : latin1 s = s.all (inRanges latin1Ranges) := by
  unfold latin1; congr 1; funext u
  rw [Bool.eq_iff_iff]; simp only [inRanges, latin1Ranges]; simp; omega

/-- `inSmt` tests each element against `inSmtRanges`. -/
theorem inSmt_eq (s : List Nat) : inSmt s = s.all (inRanges inSmtRanges) := by
  unfold inSmt Carrier.wf; congr 1; funext u
  rw [Bool.eq_iff_iff, Carrier.ok_iff]; simp only [inRanges, inSmtRanges, Carrier.bound]; simp
  omega

/-- `scalar` tests each element against `scalarRanges`. -/
theorem scalar_eq (s : List Nat) : scalar s = s.all (inRanges scalarRanges) := by
  unfold scalar; congr 1; funext u
  rw [Bool.eq_iff_iff]; simp only [inRanges, scalarRanges, isScalarValue, isSurrogate]; simp
  omega

/-- `escOnly` tests each element against `escOnlyRanges`. -/
theorem escOnly_eq (s : List Nat) : escOnly s = s.all (inRanges escOnlyRanges) := by
  unfold escOnly; congr 1; funext u
  rw [Bool.eq_iff_iff]; simp only [inRanges, escOnlyRanges, isScalarValue, isSurrogate]; simp
  omega

/-- `fitsUnits` tests each element against `fitsUnitsRanges`. -/
theorem fitsUnits_eq (s : List Nat) : fitsUnits s = s.all (inRanges fitsUnitsRanges) := by
  unfold fitsUnits Carrier.wf; congr 1; funext u
  rw [Bool.eq_iff_iff, Carrier.ok_iff]; simp only [inRanges, fitsUnitsRanges, Carrier.bound]; simp
  omega

/-- `fitsCodePoints` tests each element against `fitsCodePointsRanges`. -/
theorem fitsCodePoints_eq (s : List Nat) :
    fitsCodePoints s = s.all (inRanges fitsCodePointsRanges) := by
  unfold fitsCodePoints Carrier.wf; congr 1; funext u
  rw [Bool.eq_iff_iff, Carrier.ok_iff]; simp only [inRanges, fitsCodePointsRanges, Carrier.bound]
  simp; omega

/-- `noAstralHigh` tests each element below `0x100000000` against `noAstralHighRanges`. -/
theorem noAstralHigh_eq {s : List Nat} (hs : ∀ u ∈ s, u < 0x100000000) :
    noAstralHigh s = s.all (inRanges noAstralHighRanges) := by
  unfold noAstralHigh
  induction s with
  | nil => rfl
  | cons u s ih =>
    simp only [List.all_cons]
    rw [ih (fun v hv => hs v (by simp [hv]))]
    have hu := hs u (by simp)
    congr 1
    rw [Bool.eq_iff_iff]; simp only [inRanges, noAstralHighRanges]; simp; omega

/-! ## The strings of a carrier -/

/-- **The bridge to packed strings**: the list of a string's encoding is the encoding of its
    list. -/
theorem StrOf.val_toSmtEnc {c : Carrier} (s : StrOf c) :
    s.toSmtEnc.val = encList c s.val := StrOf.val_mk _ _

/-- The encoding of the strings of a carrier, on lists, is injective. -/
private theorem encList_inj (c : Carrier) {s t : List Nat} (h : encList c s = encList c t) : s = t := by
  cases c with
  | codePoints => exact PairCarrier.enc_inj .codePoints h
  | units32 => exact PairCarrier.enc_inj .units32 h
  | smt | bytes | units => exact h

/-- The encoding of the strings of a carrier is injective. -/
theorem StrOf.toSmtEnc_inj {c : Carrier} {s t : StrOf c} (h : s.toSmtEnc = t.toSmtEnc) :
    s = t := by
  apply StrOf.ext
  apply encList_inj c
  rw [← StrOf.val_toSmtEnc, ← StrOf.val_toSmtEnc, h]

end Strata.Str

end
