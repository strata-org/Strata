/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.Ops

/-! # Packed strings

The functions of `Strata.DL.Str.Ops` are defined on `List Nat`, which is what proofs
reason about, but a list spends a heap cell on every element. A `PackedStr c` holds the
same string as one `ByteArray`: each element takes a fixed number of bytes, its
carrier's `Carrier.width` (one for `bytes`, two for `units`, four for `units32`,
`codePoints` and `smt`), little-endian.

`PackedStr.toList` reads a packed string back as the list it stands for, and
`PackedStr.ofList` packs a list. The functions below (`length`, `concat`, `substr`,
`charAt`, `prefixOf`, `suffixOf`, `contains`, `indexOf`, `replace`, `lt`, `le`, `beq`,
`toCode`, `isDigit`, `toInt`, and the folds `foldl` and `all`) copy byte ranges
(`concat`, `substr`, `replace`) or loop over indices (the searches, the order, equality
and the folds); none goes through a list or allocates per element.
`Strata.DL.Str.PackedProps` proves each equal to its `List Nat` counterpart, and the round
trips `toList_ofList` and `ofList_toList`.

The searches compare bytes, not decoded elements (`matchBytes`), and the order compares
elements as `UInt32`s (`readU32`). Each has two loops: one on `Nat` indices with checked
reads (`findGo`, `matchAt`, `ltGo`), which the proofs reason about, and one on machine
indices with unchecked reads (`findU`, `matchU`, `ltU`), which `find`, `matchAtU` and `lt`
run when the byte arrays are shorter than `USize.size`, always the case at run time.
`PackedProps` proves the two loops equal.

A string of carrier `c`, `StrOf c` (`Strata.DL.Str.StrOf`), is a packed string, and the
functions on it, which Core's evaluators call, run these in compiled code (directly, or
through the `@[csimp]` theorems of `Strata.DL.Str.StrOf`).

The lemmas about bytes, reading and appending stay here, rather than in
`PackedProps`, because the functions that build a packed string carry proofs made from
them; so does `decode_eq_decodeTR`, the `@[csimp]` lemma that has compiled code decode
with one pass and no list of indices. -/

@[expose] public section

namespace Strata.Str

universe u

namespace Carrier

/-- The number of bytes a packed string of carrier `c` spends on each element. -/
def width : Carrier → Nat
  | .bytes => 1
  | .units => 2
  | .units32 => 4
  | .codePoints => 4
  | .smt => 4

/-- `width` as a machine number, for the loops that index with machine numbers. -/
def widthU : Carrier → USize
  | .bytes => 1
  | .units => 2
  | .units32 => 4
  | .codePoints => 4
  | .smt => 4

/-- `widthU` is `width`. -/
theorem toNat_widthU (c : Carrier) : c.widthU.toNat = c.width := by
  cases c <;> simp [widthU, width]

/-- Every element takes at least one byte. -/
theorem width_pos (c : Carrier) : 0 < c.width := by
  cases c <;> decide

/-- `c.width` bytes hold every element of carrier `c`. -/
private theorem bound_le_width (c : Carrier) : c.bound ≤ 0x100 ^ c.width := by
  cases c <;> decide

end Carrier

namespace Packed

/-- `ByteArray.get!`, which compiles to an inline bounds check, is `a[j]!`. -/
theorem get!_eq_getElem! (a : ByteArray) (j : Nat) : a.get! j = a[j]! := by
  rcases a with ⟨bs⟩
  by_cases h : j < bs.size
  · rw [getElem!_pos (ByteArray.mk bs) j h]
    show bs[j]! = bs[j]
    rw [getElem!_pos bs j h]
  · rw [getElem!_neg (ByteArray.mk bs) j h]
    show bs[j]! = default
    rw [getElem!_neg bs j h]

/-- The byte at index `j` of `a`, as a number, and `0` past the end. -/
@[inline] def byte (a : ByteArray) (j : Nat) : Nat := (a.get! j).toNat

/-- The element at index `i` of `a` as a `UInt32`: `readUnit c a i` computed with machine
    arithmetic (`PackedProps.toNat_readU32`). -/
@[inline] def readU32 (c : Carrier) (a : ByteArray) (i : Nat) : UInt32 :=
  match c with
  | .bytes => (a.get! i).toUInt32
  | .units => (a.get! (2 * i)).toUInt32 + (a.get! (2 * i + 1)).toUInt32 * 0x100
  | .units32 | .codePoints | .smt =>
    (a.get! (4 * i)).toUInt32 + (a.get! (4 * i + 1)).toUInt32 * 0x100 +
      (a.get! (4 * i + 2)).toUInt32 * 0x10000 + (a.get! (4 * i + 3)).toUInt32 * 0x1000000

/-- The element at index `i` of `a`, read as `c.width` little-endian bytes starting at
    byte `c.width * i`. -/
@[inline] def readUnit (c : Carrier) (a : ByteArray) (i : Nat) : Nat :=
  match c with
  | .bytes => byte a i
  | .units => byte a (2 * i) + byte a (2 * i + 1) * 0x100
  | .units32 | .codePoints | .smt =>
    byte a (4 * i) + byte a (4 * i + 1) * 0x100 + byte a (4 * i + 2) * 0x10000 +
      byte a (4 * i + 3) * 0x1000000

/-- `a` with the element `u` appended as `c.width` little-endian bytes. -/
@[inline] def pushUnit (c : Carrier) (a : ByteArray) (u : Nat) : ByteArray :=
  match c with
  | .bytes => a.push u.toUInt8
  | .units => (a.push u.toUInt8).push (u / 0x100).toUInt8
  | .units32 | .codePoints | .smt =>
    (((a.push u.toUInt8).push (u / 0x100).toUInt8).push (u / 0x10000).toUInt8).push
      (u / 0x1000000).toUInt8

/-- The elements the bytes `a` hold, read with carrier `c`'s width; trailing bytes that do
    not fill an element are ignored. -/
def decode (c : Carrier) (a : ByteArray) : List Nat :=
  (List.range (a.size / c.width)).map (readUnit c a)

/-- The bytes of the elements `l`, each written with carrier `c`'s width. -/
def encode (c : Carrier) (l : List Nat) : ByteArray :=
  l.foldl (pushUnit c) (ByteArray.emptyWithCapacity (c.width * l.length))

/-! ## Bytes -/

/-- A byte is below `0x100`. -/
theorem byte_lt (a : ByteArray) (j : Nat) : byte a j < 0x100 := (a.get! j).toNat_lt

/-- A byte is the element of the array, as a number. -/
theorem byte_eq (a : ByteArray) (j : Nat) : byte a j = a[j]!.toNat := by
  rw [byte, get!_eq_getElem!]

/-- Past the end there are no bytes: reading one gives `0`. -/
private theorem byte_of_le {a : ByteArray} {j : Nat} (h : a.size ≤ j) : byte a j = 0 := by
  simp only [byte_eq, getElem!_neg a j (by omega)]
  rfl

/-- The bytes of `a.push x`: those of `a`, then `x`. -/
private theorem byte_push (a : ByteArray) (x : UInt8) (j : Nat) :
    byte (a.push x) j = if j = a.size then x.toNat else byte a j := by
  simp only [byte_eq, ByteArray.getElem!_push]
  split <;> rfl

/-- The bytes of `a ++ b`: those of `a`, then those of `b`. -/
private theorem byte_append (a b : ByteArray) (j : Nat) :
    byte (a ++ b) j = if j < a.size then byte a j else byte b (j - a.size) := by
  simp only [byte_eq]
  split
  · rename_i h
    rw [getElem!_pos (a ++ b) j (by simp; omega), getElem!_pos a j h,
      ByteArray.getElem_append_left h]
  · rename_i h
    by_cases hb : j - a.size < b.size
    · rw [getElem!_pos (a ++ b) j (by simp; omega), getElem!_pos b (j - a.size) hb,
        ByteArray.getElem_append_right (by omega)]
    · rw [getElem!_neg (a ++ b) j (by simp; omega), getElem!_neg b (j - a.size) hb]

/-- The bytes of `a.extract s e` are those of `a` from `s` on, up to `e`. -/
private theorem byte_extract (a : ByteArray) (s e j : Nat) (h : s + j < min e a.size) :
    byte (a.extract s e) j = byte a (s + j) := by
  simp only [byte_eq]
  have hj : j < (a.extract s e).size := by simp; omega
  rw [getElem!_pos _ j hj, getElem!_pos a (s + j) (by omega)]
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_extract, Array.getElem_extract]

/-- Appending an element leaves the bytes already there. -/
private theorem byte_pushUnit_lt (c : Carrier) {a : ByteArray} {j : Nat} (u : Nat)
    (h : j < a.size) :
    byte (pushUnit c a u) j = byte a j := by
  cases c <;> simp only [pushUnit, byte_push, ByteArray.size_push] <;>
    repeat rw [ite_eq_right (by omega)]

/-- The `k`-th new byte of `pushUnit c a u` is the `k`-th little-endian byte of `u`. -/
private theorem byte_pushUnit_digit (c : Carrier) (a : ByteArray) (u : Nat) {k : Nat}
    (hk : k < c.width) : byte (pushUnit c a u) (a.size + k) = u / 0x100 ^ k % 0x100 := by
  cases c <;> simp only [Carrier.width] at hk <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    first
    | omega
    | simp [pushUnit, byte_push, ByteArray.size_push, Nat.add_assoc]

/-! ## Positions

Byte `k` of element `i` is byte `c.width * i + k`. These facts about such positions are
proved one carrier at a time, where the width is a number `omega` can use. -/

/-- Byte `k < c.width` of element `i` is inside a byte array of more than `i` elements. -/
theorem unit_byte_lt (c : Carrier) {n i k : Nat} (hi : i < n / c.width) (hk : k < c.width) :
    c.width * i + k < n := by
  cases c <;> simp only [Carrier.width] at * <;> omega

/-- Byte `k < c.width` of element `i` is past a byte array of a whole number of elements,
    at most `i`, and is byte `k` of element `i - n / c.width` of what follows. -/
private theorem unit_byte_ge (c : Carrier) {n i k : Nat} (hn : n % c.width = 0)
    (hi : n / c.width ≤ i) (hk : k < c.width) :
    ¬ c.width * i + k < n ∧ c.width * i + k - n = c.width * (i - n / c.width) + k := by
  cases c <;> simp only [Carrier.width] at * <;> omega

/-- Byte `r` of element `k` of the elements from `i` to `j` of a byte array is inside both
    the slice and the array. -/
private theorem unit_byte_slice (c : Carrier) {n i j k r : Nat} (hj : j ≤ n / c.width)
    (hk : k < j - i) (hr : r < c.width) :
    c.width * i + (c.width * k + r) < min (c.width * j) n := by
  cases c <;> simp only [Carrier.width] at * <;> omega

/-! ## Reading elements -/

/-- An element is below `0x100 ^ c.width`. -/
private theorem readUnit_lt (c : Carrier) (a : ByteArray) (i : Nat) :
    readUnit c a i < 0x100 ^ c.width := by
  have h0 := byte_lt a
  cases c <;> simp only [readUnit, Carrier.width] <;>
    first
    | (have hw1 := h0 i; omega)
    | (have hw2 := h0 (2 * i); have hw3 := h0 (2 * i + 1); omega)
    | (have hw4 := h0 (4 * i); have hw5 := h0 (4 * i + 1); have hw6 := h0 (4 * i + 2);
       have hw7 := h0 (4 * i + 3); omega)

/-- An element depends only on its own bytes: two byte arrays whose bytes for element `i`
    and element `j` agree read the same element there. -/
theorem readUnit_congr (c : Carrier) {a b : ByteArray} {i j : Nat}
    (h : ∀ k, k < c.width → byte a (c.width * i + k) = byte b (c.width * j + k)) :
    readUnit c a i = readUnit c b j := by
  cases c <;> simp only [Carrier.width] at h <;> simp only [readUnit] <;>
    first
    | (have hw8 := h 0 (by omega); simp only [Nat.one_mul, Nat.add_zero] at hw8;
       omega)
    | (have h0 := h 0 (by omega); have h1 := h 1 (by omega)
       simp only [Nat.add_zero] at h0
       omega)
    | (have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
       have h3 := h 3 (by omega)
       simp only [Nat.add_zero] at h0
       omega)

/-- An element whose bytes are the `c.width` little-endian bytes of `u` is `u`, when `u`
    fits in that many bytes. -/
private theorem readUnit_of_digits (c : Carrier) {b : ByteArray} {i u : Nat}
    (hu : u < 0x100 ^ c.width)
    (h : ∀ k, k < c.width → byte b (c.width * i + k) = u / 0x100 ^ k % 0x100) :
    readUnit c b i = u := by
  cases c <;> simp only [Carrier.width] at hu h <;> simp only [readUnit] <;>
    first
    | (have h0 := h 0 (by omega)
       simp only [Nat.one_mul, Nat.add_zero, Nat.pow_zero, Nat.div_one] at h0
       omega)
    | (have h0 := h 0 (by omega); have h1 := h 1 (by omega)
       simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at h0 h1
       omega)
    | (have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
       have h3 := h 3 (by omega)
       simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one, Nat.reducePow]
         at h0 h1 h2 h3
       omega)

/-! ## Decoding -/

/-- A byte array holds as many elements as whole groups of `c.width` bytes. -/
@[simp] theorem length_decode (c : Carrier) (a : ByteArray) :
    (decode c a).length = a.size / c.width := by
  simp [decode]

/-- The empty byte array holds no element. -/
@[simp] theorem decode_empty (c : Carrier) (n : Nat) :
    decode c (ByteArray.emptyWithCapacity n) = [] := by
  show (List.range (0 / c.width)).map _ = []
  rw [Nat.zero_div]
  rfl

/-- The element at `i` of `decode c a` is `readUnit c a i`. -/
@[simp] theorem getElem_decode (c : Carrier) (a : ByteArray) (i : Nat)
    (h : i < (decode c a).length) : (decode c a)[i] = readUnit c a i := by
  simp [decode]

/-- Appending an element adds `c.width` bytes. -/
private theorem size_pushUnit (c : Carrier) (a : ByteArray) (u : Nat) :
    (pushUnit c a u).size = a.size + c.width := by
  cases c <;> simp [pushUnit, Carrier.width]

/-- Decoding the bytes of `a` with `u` appended: `a`'s elements, then `u`, when `a`'s size
    is a whole number of elements and `u` fits in `c.width` bytes. -/
private theorem decode_pushUnit (c : Carrier) {a : ByteArray} (ha : a.size % c.width = 0) {u : Nat}
    (hu : u < 0x100 ^ c.width) : decode c (pushUnit c a u) = decode c a ++ [u] := by
  apply List.ext_getElem
  · simp only [length_decode, size_pushUnit, List.length_append, List.length_singleton]
    exact Nat.add_div_right _ c.width_pos
  · intro i h1 h2
    simp only [length_decode, size_pushUnit, List.length_append, List.length_singleton]
      at h1 h2
    rw [getElem_decode]
    by_cases hi : i < a.size / c.width
    · rw [List.getElem_append_left (by simpa using hi), getElem_decode]
      exact readUnit_congr c fun k hk => byte_pushUnit_lt c u (unit_byte_lt c hi hk)
    · have hi' : i = a.size / c.width := by omega
      rw [List.getElem_append_right (by simp only [length_decode]; omega)]
      simp only [length_decode, hi', Nat.sub_self, List.getElem_cons_zero]
      apply readUnit_of_digits c hu
      intro k hk
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)]
      exact byte_pushUnit_digit c a u hk

/-- Writing elements one after another: decoding gives the elements already there, then
    the new ones. -/
private theorem decode_foldl_pushUnit (c : Carrier) (l : List Nat)
    (hl : ∀ u ∈ l, u < 0x100 ^ c.width) (a : ByteArray) (ha : a.size % c.width = 0) :
    decode c (l.foldl (pushUnit c) a) = decode c a ++ l ∧
      (l.foldl (pushUnit c) a).size % c.width = 0 := by
  induction l generalizing a with
  | nil => simp [ha]
  | cons u l ih =>
    have hu := hl u (by simp)
    have ha' : (pushUnit c a u).size % c.width = 0 := by
      rw [size_pushUnit, Nat.add_mod_right, ha]
    obtain ⟨h1, h2⟩ := ih (fun v hv => hl v (by simp [hv])) (pushUnit c a u) ha'
    refine ⟨?_, h2⟩
    rw [List.foldl_cons, h1, decode_pushUnit c ha hu, List.append_assoc]
    rfl

/-- `encode` writes a list of elements that fit in `c.width` bytes: decoding gives it
    back, and the bytes are a whole number of elements. -/
theorem decode_encode (c : Carrier) {l : List Nat} (hl : ∀ u ∈ l, u < 0x100 ^ c.width) :
    decode c (encode c l) = l ∧ (encode c l).size % c.width = 0 := by
  have h := decode_foldl_pushUnit c l hl (ByteArray.emptyWithCapacity (c.width * l.length))
    (Nat.zero_mod _)
  rw [decode_empty] at h
  exact h

/-- `decode` as compiled code computes it: the list is built from its last element back,
    one cell per element, with no intermediate list of indices. -/
def decodeTR (c : Carrier) (a : ByteArray) : List Nat := go (a.size / c.width) []
where
  /-- The elements below `i`, followed by `acc`. -/
  go : Nat → List Nat → List Nat
    | 0, acc => acc
    | i + 1, acc => go i ((readU32 c a i).toNat :: acc)

/-- `readU32` computes `readUnit`. -/
theorem toNat_readU32 (c : Carrier) (a : ByteArray) (i : Nat) :
    (readU32 c a i).toNat = readUnit c a i := by
  have h0 := byte_lt a
  cases c <;> simp only [readU32, readUnit, byte, UInt32.toNat_add, UInt32.toNat_mul,
    UInt8.toNat_toUInt32, UInt32.reduceToNat] at h0 ⊢ <;>
    first
    | omega
    | (have hw9 := h0 (2 * i); have hw10 := h0 (2 * i + 1); omega)
    | (have hw11 := h0 (4 * i); have hw12 := h0 (4 * i + 1); have hw13 := h0 (4 * i + 2)
       have hw14 := h0 (4 * i + 3); omega)

/-- `decodeTR.go i acc` is the elements below `i`, then `acc`. -/
private theorem decodeTR_go (c : Carrier) (a : ByteArray) :
    ∀ (i : Nat) (acc : List Nat), decodeTR.go c a i acc = (List.range i).map (readUnit c a) ++ acc
  | 0, acc => rfl
  | i + 1, acc => by
    rw [decodeTR.go, decodeTR_go c a i, List.range_succ, List.map_append, List.append_assoc,
      toNat_readU32]
    rfl

/-- Compiled code decodes with `decodeTR`. -/
@[csimp] theorem decode_eq_decodeTR : @decode = @decodeTR := by
  funext c a
  rw [decodeTR, decodeTR_go, List.append_nil]
  rfl

/-- Decoding `a ++ b`, when `a`'s size is a whole number of elements: `a`'s elements, then
    `b`'s. -/
theorem decode_append (c : Carrier) {a : ByteArray} (ha : a.size % c.width = 0)
    (b : ByteArray) : decode c (a ++ b) = decode c a ++ decode c b := by
  apply List.ext_getElem
  · simp only [length_decode, List.length_append, ByteArray.size_append]
    cases c <;> simp only [Carrier.width] at * <;> omega
  · intro i h1 h2
    simp only [length_decode, List.length_append, ByteArray.size_append] at h1 h2
    rw [getElem_decode]
    by_cases hi : i < a.size / c.width
    · rw [List.getElem_append_left (by simpa using hi), getElem_decode]
      exact readUnit_congr c fun k hk => by rw [byte_append, ite_eq_left (unit_byte_lt c hi hk)]
    · rw [List.getElem_append_right (by simp only [length_decode]; omega), getElem_decode]
      apply readUnit_congr c
      intro k hk
      obtain ⟨hlt, heq⟩ := unit_byte_ge (n := a.size) (i := i) c ha (by omega) hk
      simp only [length_decode]
      rw [byte_append, ite_eq_right hlt, heq]

/-- Decoding the bytes of elements `i` to `j` (exclusive) of `a`: the elements `i` to `j`
    of `a`, for `j` at most the number of elements. -/
theorem decode_extract (c : Carrier) {a : ByteArray} {i j : Nat}
    (hj : j ≤ a.size / c.width) :
    decode c (a.extract (c.width * i) (c.width * j)) = ((decode c a).drop i).take (j - i) := by
  apply List.ext_getElem
  · simp only [length_decode, ByteArray.size_extract, List.length_take, List.length_drop]
    cases c <;> simp only [Carrier.width] at * <;> omega
  · intro k h1 h2
    simp only [length_decode, ByteArray.size_extract, List.length_take, List.length_drop] at h1 h2
    simp only [getElem_decode, List.getElem_take, List.getElem_drop]
    apply readUnit_congr c
    intro r hr
    have hk : k < j - i := by omega
    rw [byte_extract _ _ _ _ (unit_byte_slice c hj hk hr), Nat.mul_add, Nat.add_assoc]

-- Public: a definition with an exposed body uses it.
/-- The bytes of elements `i` to `j` (exclusive) are `j - i` whole elements. -/
theorem size_extract_mod (c : Carrier) {a : ByteArray} {i j : Nat}
    (hj : j ≤ a.size / c.width) :
    (a.extract (c.width * i) (c.width * j)).size % c.width = 0 := by
  simp only [ByteArray.size_extract]
  cases c <;> simp only [Carrier.width] at * <;> omega

/-- Carriers of the same width read the same elements from the same bytes. -/
theorem decode_of_width_eq {c d : Carrier} (h : c.width = d.width) (a : ByteArray) :
    decode c a = decode d a := by
  cases c <;> cases d <;> simp only [Carrier.width] at h <;> first | omega | rfl

/-! ## Machine indices

The loops of `PackedStr`'s searches and order run on machine numbers (`USize`) and read
bytes without a bounds check (`ByteArray.uget`), when the byte arrays are shorter than
`USize.size`, which every byte array the runtime can hold is; the functions check it
once. -/

/-- Adding machine numbers whose sum is below `USize.size` adds them. -/
theorem usize_toNat_add {a b : USize} (h : a.toNat + b.toNat < USize.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt h

-- Public: a definition with an exposed body uses it.
/-- Byte `j + k`, `k` below the width `w`, of an element at byte `j`, is in the array. -/
theorem off_lt {a : ByteArray} {j : USize} {w : Nat} (k : USize) (hk : k.toNat < w)
    (hj : j.toNat + w ≤ a.size) (ha : a.size < USize.size) : (j + k).toNat < a.size := by
  rw [usize_toNat_add (by omega)]
  omega

-- Public: a definition with an exposed body uses it.
/-- The first byte of an element at byte `j` is in the array. -/
theorem off0_lt {a : ByteArray} {j : USize} {w : Nat} (hw : 0 < w)
    (hj : j.toNat + w ≤ a.size) : j.toNat < a.size := by
  omega

/-- The element of carrier `c` at byte `j` of `a`, as a `UInt32`, read without bounds
    checks. -/
@[inline] def readU32At (c : Carrier) (a : ByteArray) (j : USize)
    (hj : j.toNat + c.width ≤ a.size) (ha : a.size < USize.size) : UInt32 :=
  match c, hj with
  | .bytes, hj => (a.uget j (off0_lt (by decide) hj)).toUInt32
  | .units, hj =>
    (a.uget j (off0_lt (by decide) hj)).toUInt32 +
      (a.uget (j + 1) (off_lt 1 (by simp [Carrier.width]) hj ha)).toUInt32 * 0x100
  | .units32, hj | .codePoints, hj | .smt, hj =>
    (a.uget j (off0_lt (by decide) hj)).toUInt32 +
      (a.uget (j + 1) (off_lt 1 (by simp [Carrier.width]) hj ha)).toUInt32 * 0x100 +
      (a.uget (j + 2) (off_lt 2 (by simp [Carrier.width]) hj ha)).toUInt32 * 0x10000 +
      (a.uget (j + 3) (off_lt 3 (by simp [Carrier.width]) hj ha)).toUInt32 * 0x1000000

/-- `matchBytes` on machine indices: whether the bytes of `t` from `k` up to `n` equal
    those of `s` from `off + k` on. -/
def matchU (t s : ByteArray) (n off k : USize) (hn : n.toNat ≤ t.size)
    (hoff : off.toNat + n.toNat ≤ s.size) (hs : s.size < USize.size) : Bool :=
  if hk : k < n then
    if t.uget k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hn) =
        s.uget (off + k) (by
          have hw15 := USize.lt_iff_toNat_lt.mp hk
          rw [usize_toNat_add (by omega)]
          omega) then
      matchU t s n off (k + 1) hn hoff hs
    else false
  else true
termination_by n.toNat - k.toNat
decreasing_by
  have hk' := USize.lt_iff_toNat_lt.mp hk
  have hn' := n.toNat_lt_size
  rw [usize_toNat_add (by simp; omega)]
  simp
  omega

end Packed

/-! ## Packed strings -/

/-- A string of carrier `c` packed in a byte array: `c.width` little-endian bytes per
    element. -/
structure PackedStr (c : Carrier) where
  /-- The bytes. -/
  data : ByteArray
  /-- The bytes are a whole number of elements. -/
  aligned : data.size % c.width = 0
  /-- Every element the bytes hold is one of carrier `c`. -/
  wf : c.wf (Packed.decode c data) = true

namespace PackedStr

variable {c : Carrier}

/-- The number of elements. -/
@[inline] def size (p : PackedStr c) : Nat := p.data.size / c.width

/-- The string a packed string stands for: its elements, in order. -/
def toList (p : PackedStr c) : List Nat := Packed.decode c p.data

/-- The element at index `i`, and `0` past the end. -/
@[inline] def read (p : PackedStr c) (i : Nat) : Nat := Packed.readUnit c p.data i

/-- The element at index `i`. -/
@[inline] def get (p : PackedStr c) (i : Nat) (_ : i < p.size) : Nat := p.read i

/-- The elements of a string of carrier `c` fit in `c.width` bytes. -/
theorem lt_width_of_wf {l : List Nat} (h : c.wf l = true) : ∀ u ∈ l, u < 0x100 ^ c.width :=
  fun u hu => Nat.lt_of_lt_of_le ((Carrier.wf_iff c l).mp h u hu) c.bound_le_width

/-- The packed string of a string of carrier `c`. -/
def ofList (l : List Nat) (h : c.wf l = true) : PackedStr c :=
  ⟨Packed.encode c l, (Packed.decode_encode c (lt_width_of_wf h)).2, by
    rw [(Packed.decode_encode c (lt_width_of_wf h)).1]
    exact h⟩

/-- The empty string. -/
def empty (c : Carrier) : PackedStr c :=
  ⟨ByteArray.emptyWithCapacity 0, Nat.zero_mod _, by rw [Packed.decode_empty]; rfl⟩

/-- `str.len`. -/
@[inline] def length (p : PackedStr c) : Int := p.size

/-- `str.++`: the bytes of `p`, then those of `q`. -/
def concat (p q : PackedStr c) : PackedStr c :=
  ⟨p.data ++ q.data, by
    rw [ByteArray.size_append, Nat.add_mod, p.aligned, q.aligned]
    exact Nat.zero_mod _, by
    rw [Packed.decode_append c p.aligned]
    exact all_concat c.ok p.wf q.wf⟩

/-- The (at most) `n` elements from index `i` on. -/
def slice (p : PackedStr c) (i n : Nat) : PackedStr c :=
  ⟨p.data.extract (c.width * min i (min (i + n) p.size)) (c.width * min (i + n) p.size),
    Packed.size_extract_mod c (j := min (i + n) p.size) (Nat.min_le_right _ _), by
    rw [Packed.decode_extract c (a := p.data) (j := min (i + n) p.size) (Nat.min_le_right _ _)]
    exact all_take c.ok _ (all_drop c.ok _ p.wf)⟩

/-- `str.substr`: the longest substring of length at most `n` from index `i` on, and the
    empty string unless `0 ≤ i < length` and `0 < n`. -/
def substr (p : PackedStr c) (i n : Int) : PackedStr c :=
  if 0 ≤ i ∧ i < p.size ∧ 0 < n then p.slice i.toNat n.toNat else empty c

/-- `str.at`: the element at index `i` as a string of length one, and the empty string
    outside `p`. -/
def charAt (p : PackedStr c) (i : Int) : PackedStr c := p.substr i 1

/-- Whether the bytes of `t` from index `k` up to `n` equal those of `s` from `off + k`
    on. -/
def matchBytes (t s : ByteArray) (n off k : Nat) : Bool :=
  if k < n then
    if t.get! k = s.get! (off + k) then matchBytes t s n off (k + 1) else false
  else true
termination_by n - k

/-- Whether `t` occurs in `s` at element index `j`, given that it fits there: the bytes
    are compared, which compares the elements. -/
@[inline] def matchAt (t s : PackedStr c) (j : Nat) : Bool :=
  matchBytes t.data s.data t.data.size (c.width * j) 0

/-- The least index `k ≥ j` at which `t` (of length `tn`) occurs in `s` (of length `sn`). -/
def findGo (t s : PackedStr c) (tn sn j : Nat) : Option Nat :=
  if j + tn ≤ sn then
    if matchAt t s j then some j else findGo t s tn sn (j + 1)
  else none
termination_by sn + 1 - j

/-- The byte array of a packed string fits machine indices: its size as a `USize` is its
    size. -/
theorem toNat_usize {a : ByteArray} (h : a.size < USize.size) : a.usize.toNat = a.size := by
  simp [Nat.mod_eq_of_lt h]

/-- A number below `USize.size` is its own machine number. -/
theorem toNat_toUSize {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := by
  simp [Nat.mod_eq_of_lt h]

/-- A non-empty packed string has at least `c.width` bytes. -/
theorem width_le_of_pos (t : PackedStr c) (h : 0 < t.data.size) : c.width ≤ t.data.size :=
  Nat.le_of_dvd h (Nat.dvd_of_mod_eq_zero t.aligned)

/-- `findGo` on machine byte offsets: the least element index `k ≥ j / c.width` at which the
    non-empty `t` occurs in `s`, `j` being a byte offset of `s` (`tb` and `sb` are the
    sizes in bytes). -/
def findU (t s : PackedStr c) (tb sb j : USize) (htb : tb.toNat = t.data.size)
    (hsb : sb.toNat = s.data.size) (hs : s.data.size < USize.size) (ht0 : 0 < t.data.size)
    (hjw : j.toNat % c.width = 0) (hj : j.toNat ≤ s.data.size) : Option Nat :=
  if h : tb ≤ sb - j then
    have h' : j.toNat + tb.toNat ≤ s.data.size := by
      rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr
        (by omega))] at h
      omega
    if Packed.matchU t.data s.data tb j 0 (by omega) h' hs then some (j.toNat / c.width)
    else
      have hwle := width_le_of_pos t ht0
      have hn : (j + c.widthU).toNat = j.toNat + c.width := by
        rw [Packed.usize_toNat_add (by rw [Carrier.toNat_widthU]; omega), Carrier.toNat_widthU]
      findU t s tb sb (j + c.widthU) htb hsb hs ht0
        (by rw [hn, Nat.add_mod_right]; exact hjw) (by omega)
  else none
termination_by s.data.size + 1 - j.toNat
decreasing_by
  have hw16 := c.width_pos
  omega

/-- The least index `k ≥ j` at which `t` occurs in `s`: `findGo`, run on machine indices
    when `t` is not empty and the byte arrays fit them. -/
def find (t s : PackedStr c) (j : Nat) : Option Nat :=
  if ht : 0 < t.data.size ∧ t.data.size < USize.size ∧ s.data.size < USize.size ∧
      c.width * j ≤ s.data.size then
    findU t s t.data.usize s.data.usize (c.width * j).toUSize (toNat_usize ht.2.1)
      (toNat_usize ht.2.2.1) ht.2.2.1 ht.1
      (by rw [toNat_toUSize (by omega)]; exact Nat.mul_mod_right _ _)
      (by rw [toNat_toUSize (by omega)]; exact ht.2.2.2)
  else findGo t s t.size s.size j

/-- `matchAt t s j`, run on machine indices when `t` fits in `s` at `j` and the byte arrays
    fit machine indices. -/
def matchAtU (t s : PackedStr c) (j : Nat) : Bool :=
  if h : s.data.size < USize.size ∧ c.width * j + t.data.size ≤ s.data.size then
    Packed.matchU t.data s.data t.data.usize (c.width * j).toUSize 0
      (by rw [toNat_usize (by omega)]; exact Nat.le_refl _)
      (by rw [toNat_usize (by omega), toNat_toUSize (by omega)]; exact h.2) h.1
  else matchAt t s j

/-- `str.prefixof t s`: whether `t` is a prefix of `s`. -/
def prefixOf (t s : PackedStr c) : Bool := t.size ≤ s.size && matchAtU t s 0

/-- `str.suffixof t s`: whether `t` is a suffix of `s`. -/
def suffixOf (t s : PackedStr c) : Bool := t.size ≤ s.size && matchAtU t s (s.size - t.size)

/-- `str.contains s t`: whether `t` occurs in `s`. -/
def contains (s t : PackedStr c) : Bool := (find t s 0).isSome

/-- `str.indexof s t i`: the first index at or after `i` at which `t` occurs in `s`, and
    `-1` when there is none or `i` is outside `0` to `length s`. -/
def indexOf (s t : PackedStr c) (i : Int) : Int :=
  if 0 ≤ i ∧ i ≤ s.size then
    match find t s i.toNat with
    | some j => j
    | none => -1
  else -1

/-- `str.replace s t u`: `s` with its first occurrence of `t` replaced by `u`; `u ++ s`
    when `t` is empty, and `s` when `t` does not occur. -/
def replace (s t u : PackedStr c) : PackedStr c :=
  if t.size = 0 then u.concat s
  else
    match find t s 0 with
    | some j => ((s.slice 0 j).concat u).concat (s.slice (j + t.size) s.size)
    | none => s

/-- Whether the elements of `s` from index `k` on (`sn` in all) come before those of `t`
    (`tn` in all) in the lexicographic order. -/
def ltGo (s t : PackedStr c) (sn tn k : Nat) : Bool :=
  if k < sn then
    if k < tn then
      if Packed.readU32 c s.data k < Packed.readU32 c t.data k then true
      else if Packed.readU32 c s.data k = Packed.readU32 c t.data k then ltGo s t sn tn (k + 1)
      else false
    else false
  else decide (k < tn)
termination_by sn - k

/-- A byte offset of a whole number of elements, before the end of a byte array of a whole
    number of elements, has a whole element after it. -/
theorem add_width_le {n j w : Nat} (hn : n % w = 0) (hj : j % w = 0) (h : j < n) :
    j + w ≤ n := by
  obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hj
  obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
  have hab : a < b := Nat.lt_of_mul_lt_mul_left h
  have hw17 := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hab)
  rw [Nat.mul_succ] at hw17
  exact hw17

/-- `ltGo` on machine byte offsets: whether the elements of `s` from byte `j` on come
    before those of `t` from byte `j` on (`sb` and `tb` are the sizes in bytes). -/
def ltU (s t : PackedStr c) (sb tb j : USize) (hsb : sb.toNat = s.data.size)
    (htb : tb.toNat = t.data.size) (hs : s.data.size < USize.size)
    (ht : t.data.size < USize.size) (hjw : j.toNat % c.width = 0) : Bool :=
  if hj : j < sb then
    if hj' : j < tb then
      have h1 : j.toNat + c.width ≤ s.data.size :=
        add_width_le s.aligned hjw (by rw [USize.lt_iff_toNat_lt] at hj; omega)
      have h2 : j.toNat + c.width ≤ t.data.size :=
        add_width_le t.aligned hjw (by rw [USize.lt_iff_toNat_lt] at hj'; omega)
      if Packed.readU32At c s.data j h1 hs < Packed.readU32At c t.data j h2 ht then true
      else if Packed.readU32At c s.data j h1 hs = Packed.readU32At c t.data j h2 ht then
        have hn : (j + c.widthU).toNat = j.toNat + c.width := by
          rw [Packed.usize_toNat_add (by rw [Carrier.toNat_widthU]; omega), Carrier.toNat_widthU]
        ltU s t sb tb (j + c.widthU) hsb htb hs ht (by rw [hn, Nat.add_mod_right]; exact hjw)
      else false
    else false
  else decide (j < tb)
termination_by s.data.size - j.toNat
decreasing_by
  have hw18 := c.width_pos
  omega

/-- `str.<`: the lexicographic order, run on machine indices when the byte arrays fit
    them. -/
def lt (s t : PackedStr c) : Bool :=
  if h : s.data.size < USize.size ∧ t.data.size < USize.size then
    ltU s t s.data.usize t.data.usize 0 (toNat_usize h.1) (toNat_usize h.2) h.1 h.2 (by simp)
  else ltGo s t s.size t.size 0

/-- Equality: the same number of elements, and the bytes of `s` a prefix of those of `t`,
    compared one byte at a time on machine indices. -/
def beq (s t : PackedStr c) : Bool := s.size == t.size && s.prefixOf t

/-- `str.<=`. -/
def le (s t : PackedStr c) : Bool := s.beq t || s.lt t

/-! ## Folds over the elements

Each loop reads the elements in order, as `UInt32`s (`readU32`), and stops at the
`n`-th, `n` being the number of elements, computed once. -/

/-- The elements from index `i` up to `n`, folded into `acc` with `f`. -/
@[specialize] def foldlGo {β : Type u} (f : β → Nat → β) (p : PackedStr c) (n i : Nat)
    (acc : β) : β :=
  if i < n then foldlGo f p n (i + 1) (f acc (Packed.readU32 c p.data i).toNat) else acc
termination_by n - i

/-- The elements, folded from the first into `init` with `f`: `List.foldl` on the list. -/
@[inline] def foldl {β : Type u} (f : β → Nat → β) (init : β) (p : PackedStr c) : β :=
  foldlGo f p p.size 0 init

/-- Whether every element from index `i` up to `n` satisfies `f`. -/
@[specialize] def allGo (f : Nat → Bool) (p : PackedStr c) (n i : Nat) : Bool :=
  if i < n then f (Packed.readU32 c p.data i).toNat && allGo f p n (i + 1) else true
termination_by n - i

/-- Whether every element satisfies `f`: `List.all` on the list. -/
@[inline] def all (f : Nat → Bool) (p : PackedStr c) : Bool := allGo f p p.size 0

/-- `str.to_code`: the element of a string of length one, and `-1` otherwise. -/
def toCode (p : PackedStr c) : Int := if p.size = 1 then (p.read 0 : Int) else -1

/-- `str.is_digit`: whether `p` is one decimal digit. -/
def isDigit (p : PackedStr c) : Bool := p.size == 1 && isDigitUnit (p.read 0)

/-- `str.to_int`: the number the decimal digits `p` spell, and `-1` when `p` is empty or
    holds anything else. -/
def toInt (p : PackedStr c) : Int :=
  if p.size == 0 || !p.all isDigitUnit then -1
  else Int.ofNat (p.foldl (fun acc u => acc * 10 + (u - 0x30)) 0)

end PackedStr

end Strata.Str

end
