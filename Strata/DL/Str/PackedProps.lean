/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.Packed

/-! # Properties of packed strings

Every function on `PackedStr c` computes the function of `Strata.DL.Str.Ops` it is named
after, on the lists the packed strings stand for.

Key theorems: the round trips `PackedStr.toList_ofList` and `PackedStr.ofList_toList`,
`PackedStr.ext` (a packed string is determined by its list), and one theorem per
function: `toList_concat`, `toList_substr`, `toList_charAt`, `length_eq`, `prefixOf_eq`,
`suffixOf_eq`, `contains_eq`, `indexOf_eq`, `toList_replace`, `lt_eq`, `le_eq`, `beq_eq`,
`toCode_eq`, `isDigit_eq`, `toInt_eq`, `foldl_eq`, `all_eq`.
The searches rest on `matchAt_iff` (comparing bytes compares elements) and `findGo_eq`
(the index loop finds what `findFrom` finds), and the order on `ltGo_eq`; `find_eq`,
`matchAtU_eq` and `ltU_eq` show the loops on machine indices compute the same.
`Strata.DL.Str.StrOfProps` carries these to the strings of a carrier. -/

@[expose] public section

namespace Strata.Str

universe u

namespace Packed

/-- Byte `k` of an element is its `k`-th little-endian byte. -/
private theorem readUnit_digit (c : Carrier) (a : ByteArray) (i : Nat) {k : Nat}
    (hk : k < c.width) :
    readUnit c a i / 0x100 ^ k % 0x100 = byte a (c.width * i + k) := by
  have h0 := byte_lt a
  cases c <;> simp only [Carrier.width] at hk <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [readUnit, Carrier.width, Nat.add_zero, Nat.one_mul, Nat.pow_zero, Nat.div_one,
      Nat.pow_one, Nat.reducePow] <;>
    first
    | omega
    | (have hw1 := h0 i; omega)
    | (have hw2 := h0 (2 * i); have hw3 := h0 (2 * i + 1); omega)
    | (have hw4 := h0 (4 * i); have hw5 := h0 (4 * i + 1); have hw6 := h0 (4 * i + 2)
       have hw7 := h0 (4 * i + 3); omega)

/-- An unchecked read is the checked one. -/
private theorem uget_eq_get! (a : ByteArray) (i : USize) (h : i.toNat < a.size) :
    a.uget i h = a.get! i.toNat := by
  rw [get!_eq_getElem!, getElem!_pos a _ h]
  rfl

/-- `matchU` is `matchBytes` on the numbers of its machine indices. -/
private theorem matchU_eq (t s : ByteArray) (n off k : USize) (hn : n.toNat ≤ t.size)
    (hoff : off.toNat + n.toNat ≤ s.size) (hs : s.size < USize.size) :
    matchU t s n off k hn hoff hs = PackedStr.matchBytes t s n.toNat off.toNat k.toNat := by
  rw [matchU, PackedStr.matchBytes]
  by_cases hk : k < n
  · have hk' := USize.lt_iff_toNat_lt.mp hk
    have hnk := n.toNat_lt_size
    rw [dite_eq_left hk, ite_eq_left hk', uget_eq_get!, uget_eq_get!,
      usize_toNat_add (by omega)]
    by_cases he : t.get! k.toNat = s.get! (off.toNat + k.toNat)
    · rw [ite_eq_left he, ite_eq_left he, matchU_eq t s n off (k + 1) hn hoff hs,
        usize_toNat_add (by simp; omega)]
      simp
    · rw [ite_eq_right he, ite_eq_right he]
  · have hk' : ¬ k.toNat < n.toNat := fun h => hk (USize.lt_iff_toNat_lt.mpr h)
    rw [dite_eq_right hk, ite_eq_right hk']
termination_by n.toNat - k.toNat
decreasing_by
  have _hw8 := n.toNat_lt_size
  rw [usize_toNat_add (by simp; omega)]
  simp
  omega

/-- `readU32At` at a byte offset of a whole number of elements is `readU32` at that
    element. -/
private theorem readU32At_eq (c : Carrier) (a : ByteArray) (j : USize)
    (hj : j.toNat + c.width ≤ a.size)
    (ha : a.size < USize.size) (hjw : j.toNat % c.width = 0) :
    readU32At c a j hj ha = readU32 c a (j.toNat / c.width) := by
  obtain ⟨i, hi⟩ : ∃ i, j.toNat = c.width * i :=
    ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hjw)).symm⟩
  have hdiv : j.toNat / c.width = i := by rw [hi, Nat.mul_div_cancel_left _ c.width_pos]
  rw [hdiv]
  cases c <;> simp only [Carrier.width] at hj hi <;>
    simp only [readU32At, readU32, uget_eq_get!] <;>
    (try simp (disch := (simp; omega)) only [usize_toNat_add]) <;> simp [hi]

end Packed

namespace PackedStr

variable {c : Carrier}

/-! ## The list a packed string stands for -/

/-- A packed string has `size` elements. -/
@[simp] theorem length_toList (p : PackedStr c) : p.toList.length = p.size :=
  Packed.length_decode c p.data

/-- The element at `i` of the list is `read p i`. -/
@[simp] theorem getElem_toList (p : PackedStr c) (i : Nat) (h : i < p.toList.length) :
    p.toList[i] = p.read i :=
  Packed.getElem_decode c p.data i h

/-- `get` reads the element of the list. -/
private theorem get_eq_getElem (p : PackedStr c) (i : Nat) (h : i < p.size) :
    p.get i h = p.toList[i]'(by simpa using h) := by
  simp [get]

/-- Packing a list and reading it back gives the list. -/
@[simp] theorem toList_ofList (l : List Nat) (h : c.wf l = true) : (ofList l h).toList = l :=
  (Packed.decode_encode c (lt_width_of_wf h)).1

/-- The bytes of a packed string are `c.width` bytes per element. -/
private theorem size_data (p : PackedStr c) : p.data.size = c.width * p.size :=
  (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero p.aligned)).symm

/-
Proof:
  1. p.size = q.size
     by the lengths of the lists.
  2. p.data.size = q.data.size
     by 1, both being `c.width` times the number of elements.
  3. For every byte index j, with i = j / c.width and k = j % c.width,
     byte j of p is byte k of element i of p, which is element i's k-th little-endian
     byte (`readUnit_digit`), and element i is the same in both lists.
  4. done
     by 2, 3 and `ByteArray.ext_getElem`.
-/
/-- Two packed strings that stand for the same list have the same bytes. -/
private theorem data_eq_of_toList_eq {p q : PackedStr c} (h : p.toList = q.toList) :
    p.data = q.data := by
  have hsize : p.size = q.size := by rw [← length_toList, h, length_toList]
  have hw := c.width_pos
  apply ByteArray.ext_getElem (by rw [size_data, size_data, hsize])
  intro j hj hj'
  have hjw : j = c.width * (j / c.width) + j % c.width := (Nat.div_add_mod j c.width).symm
  have hk : j % c.width < c.width := Nat.mod_lt _ hw
  have hi : j / c.width < p.size := by
    rw [size_data] at hj
    exact (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hj)
  have hread : p.read (j / c.width) = q.read (j / c.width) := by
    rw [← getElem_toList p _ (by simpa using hi), ← getElem_toList q _ (by simp [← hsize, hi])]
    simp only [h]
  have hp := Packed.readUnit_digit c p.data (j / c.width) hk
  have hq := Packed.readUnit_digit c q.data (j / c.width) hk
  rw [← hjw] at hp hq
  have hb : Packed.byte p.data j = Packed.byte q.data j := by
    rw [← hp, ← hq]
    exact congrArg (· / 0x100 ^ (j % c.width) % 0x100) hread
  simp only [Packed.byte_eq, getElem!_pos p.data j hj, getElem!_pos q.data j hj'] at hb
  exact UInt8.toNat_inj.mp hb

/-- A packed string is determined by the list it stands for. -/
theorem ext {p q : PackedStr c} (h : p.toList = q.toList) : p = q := by
  have hd := data_eq_of_toList_eq h
  cases p
  cases q
  cases hd
  rfl

/-- Reading a packed string's list and packing it gives the packed string. -/
@[simp] theorem ofList_toList (p : PackedStr c) : ofList p.toList p.wf = p :=
  ext (toList_ofList _ _)

/-! ## Building strings -/

/-- The empty packed string stands for the empty list. -/
@[simp] theorem toList_empty (c : Carrier) : (empty c).toList = [] :=
  Packed.decode_empty c 0

/-- `length` is `str.len`. -/
theorem length_eq (p : PackedStr c) : p.length = Str.len p.toList := by
  simp [length, Str.len]

/-- `concat` is `str.++`. -/
@[simp] theorem toList_concat (p q : PackedStr c) :
    (p.concat q).toList = Str.concat p.toList q.toList :=
  Packed.decode_append c p.aligned q.data

/-- `slice p i n` is the (at most) `n` elements from `i` on. -/
private theorem toList_slice (p : PackedStr c) (i n : Nat) :
    (p.slice i n).toList = (p.toList.drop i).take n := by
  have h : (p.slice i n).toList = (p.toList.drop (min i (min (i + n) p.size))).take
      (min (i + n) p.size - min i (min (i + n) p.size)) :=
    Packed.decode_extract c (Nat.min_le_right _ _)
  rw [h]
  by_cases hi : i ≤ p.size
  · rw [show min i (min (i + n) p.size) = i by omega]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, length_toList]
      omega
    · intro k _ _
      simp only [List.getElem_take, List.getElem_drop]
  · rw [show min i (min (i + n) p.size) = p.size by omega,
      List.drop_eq_nil_of_le (as := p.toList) (i := p.size) (by simp),
      List.drop_eq_nil_of_le (as := p.toList) (i := i) (by simp; omega)]
    simp

/-- `substr` is `str.substr`. -/
@[simp] theorem toList_substr (p : PackedStr c) (i n : Int) :
    (p.substr i n).toList = Str.substr p.toList i n := by
  unfold substr Str.substr
  simp only [length_toList]
  split
  · exact toList_slice p _ _
  · exact toList_empty c

/-- `charAt` is `str.at`. -/
@[simp] theorem toList_charAt (p : PackedStr c) (i : Int) :
    (p.charAt i).toList = Str.charAt p.toList i :=
  toList_substr p i 1

/-! ## Matching -/

/-- `matchBytes t s n off k` checks that the bytes of `t` from `k` up to `n` are those of
    `s` from `off + k` on. -/
private theorem matchBytes_iff (t s : ByteArray) (n off k : Nat) :
    matchBytes t s n off k = true ↔
      ∀ i, k ≤ i → i < n → Packed.byte t i = Packed.byte s (off + i) := by
  rw [matchBytes]
  by_cases hk : k < n
  · rw [ite_eq_left hk]
    by_cases he : t.get! k = s.get! (off + k)
    · rw [ite_eq_left he, matchBytes_iff t s n off (k + 1)]
      constructor
      · intro h i hi hin
        rcases Nat.eq_or_lt_of_le hi with rfl | hi'
        · exact congrArg UInt8.toNat he
        · exact h i hi' hin
      · intro h i hi hin
        exact h i (by omega) hin
    · rw [ite_eq_right he]
      simp only [Bool.false_eq_true, false_iff]
      intro h
      exact he (UInt8.toNat_inj.mp (h k (Nat.le_refl k) hk))
  · rw [ite_eq_right hk]
    simp only [true_iff]
    intro i hi hin
    omega
termination_by n - k

/-
Theorem: the bytes of t equal those of s from byte c.width * j on exactly when every
element i of t equals element j + i of s.

Proof:
  (→) 1. Element i of t is read from bytes c.width * i + k, k < c.width, and element j + i
         of s from bytes c.width * (j + i) + k = c.width * j + (c.width * i + k).
      2. done
         by 1 and readUnit_congr.
  (←) 1. Byte b of t, b < c.width * size t, is byte k = b % c.width of element
         i = b / c.width < size t: its k-th little-endian byte (readUnit_digit).
      2. Byte c.width * j + b of s is byte k of element j + i, its k-th byte.
      3. done
         by 1, 2 and element i of t being element j + i of s.
-/
/-- `matchAt t s j` checks that `t` occurs in `s` at element index `j`. -/
theorem matchAt_iff (t s : PackedStr c) (j : Nat) :
    matchAt t s j = true ↔ ∀ i, i < t.size → t.read i = s.read (j + i) := by
  unfold matchAt
  rw [matchBytes_iff]
  have hw := c.width_pos
  constructor
  · intro h i hi
    apply Packed.readUnit_congr c
    intro k hk
    have hb : c.width * i + k < t.data.size := Packed.unit_byte_lt c (n := t.data.size) hi hk
    rw [h _ (Nat.zero_le _) hb, Nat.mul_add, Nat.add_assoc]
  · intro h b _ hb
    have hk : b % c.width < c.width := Nat.mod_lt _ hw
    have hi : b / c.width < t.size :=
      (Nat.div_lt_iff_lt_mul hw).mpr (by rw [size_data, Nat.mul_comm] at hb; exact hb)
    have e1 := Packed.readUnit_digit c t.data (b / c.width) hk
    have e2 := Packed.readUnit_digit c s.data (j + b / c.width) hk
    have hb' : c.width * (b / c.width) + b % c.width = b := Nat.div_add_mod b c.width
    rw [hb'] at e1
    rw [Nat.mul_add, Nat.add_assoc, hb'] at e2
    rw [← e1, ← e2]
    exact congrArg (· / 0x100 ^ (b % c.width) % 0x100) (h _ hi)

/-- `t` is a prefix of the elements of `s` from `j ≤ size s` on exactly when it fits there
    and `matchAt` finds it there. -/
private theorem isPrefixOf_drop (t s : PackedStr c) {j : Nat} (hj : j ≤ s.size) :
    t.toList.isPrefixOf (s.toList.drop j) =
      (decide (j + t.size ≤ s.size) && matchAt t s j) := by
  rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.prefix_iff_getElem, Bool.and_eq_true,
    decide_eq_true_eq, matchAt_iff]
  simp only [List.length_drop, length_toList, List.getElem_drop, getElem_toList]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨by omega, fun i hi => h i hi⟩
  · rintro ⟨hl, h⟩
    exact ⟨by omega, fun i hi => h i hi⟩

/-- `matchAtU` is `matchAt`. -/
theorem matchAtU_eq (t s : PackedStr c) (j : Nat) : matchAtU t s j = matchAt t s j := by
  unfold matchAtU
  split
  · rename_i h
    rw [Packed.matchU_eq, toNat_usize (a := t.data) (by omega),
      toNat_toUSize (n := c.width * j) (by omega), USize.toNat_zero]
    rfl
  · rfl

/-- `prefixOf` is `str.prefixof`. -/
theorem prefixOf_eq (t s : PackedStr c) : t.prefixOf s = Str.prefixOf t.toList s.toList := by
  unfold Str.prefixOf prefixOf
  rw [matchAtU_eq, ← List.drop_zero (l := s.toList), isPrefixOf_drop t s (Nat.zero_le _),
    Nat.zero_add]

/-- `suffixOf` is `str.suffixof`. -/
theorem suffixOf_eq (t s : PackedStr c) : t.suffixOf s = Str.suffixOf t.toList s.toList := by
  unfold suffixOf Str.suffixOf
  rw [matchAtU_eq, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, matchAt_iff,
    List.isPrefixOf_iff_prefix, List.reverse_prefix, List.suffix_iff_getElem]
  simp only [length_toList, getElem_toList]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i hi => ?_⟩
    rw [h i hi]
    congr 1
    omega
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i hi => ?_⟩
    rw [← h i hi]
    congr 1
    omega

/-! ## Searching -/

/-- A pattern longer than the string does not occur in it. -/
private theorem findFrom_of_length_lt (t : List Nat) :
    ∀ (m : List Nat) (j : Nat), m.length < t.length → findFrom t m j = none
  | [], j, h => by
    rw [findFrom]
    have : t.isPrefixOf [] = false := by
      cases t with
      | nil => simp at h
      | cons _ _ => rfl
    simp [this]
  | x :: m, j, h => by
    rw [findFrom]
    have : t.isPrefixOf (x :: m) = false := by
      rw [Bool.eq_false_iff]
      intro hp
      rw [List.isPrefixOf_iff_prefix] at hp
      have hw9 := hp.length_le
      omega
    simp only [this, Bool.false_eq_true, ite_false]
    exact findFrom_of_length_lt t m (j + 1) (by simp at h; omega)

/-
Theorem: for j ≤ size s, findFrom t (drop j s) j = findGo t s (size t) (size s) j.

Proof: by induction on size s + 1 - j, following findGo.

  Case j + size t ≤ size s:
    1. t is a prefix of drop j s exactly when matchAt t s j
       by isPrefixOf_drop.
    2. If it is, both are some j.
    3. If it is not, size t > 0 (the empty pattern always matches), so j < size s and
       drop j s = s[j] :: drop (j + 1) s; findFrom moves to drop (j + 1) s at j + 1,
       as findGo moves to j + 1, and the two agree by induction.
  Case j + size t > size s:
    4. drop j s is shorter than t, so findFrom gives none (findFrom_of_length_lt), as
       findGo does.
-/
/-- The index loop `findGo` finds what `findFrom` finds. -/
theorem findGo_eq (t s : PackedStr c) (j : Nat) (hj : j ≤ s.size) :
    findGo t s t.size s.size j = findFrom t.toList (s.toList.drop j) j := by
  rw [findGo]
  by_cases h : j + t.size ≤ s.size
  · rw [ite_eq_left h]
    have hp := isPrefixOf_drop t s hj
    rw [findFrom.eq_def]
    by_cases hm : matchAt t s j = true
    · rw [hm] at hp ⊢
      simp [hp, h]
    · have hm' : matchAt t s j = false := by simpa using hm
      rw [hm'] at hp ⊢
      have htpos : 0 < t.size := by
        apply Nat.pos_of_ne_zero
        intro h0
        apply hm
        rw [matchAt_iff]
        intro i hi
        omega
      have hjs : j < s.toList.length := by simp; omega
      simp only [Bool.and_false] at hp
      rw [List.drop_eq_getElem_cons hjs] at hp ⊢
      simp only [hp, Bool.false_eq_true, ite_false]
      exact findGo_eq t s (j + 1) (by omega)
  · rw [ite_eq_right h, findFrom_of_length_lt]
    simp only [List.length_drop, length_toList]
    omega
termination_by s.size + 1 - j

/-- Byte sizes and offsets of whole numbers of elements compare as their numbers of
    elements do. -/
private theorem le_sub_iff_div {a b j w : Nat} (hw : 0 < w) (ha : a % w = 0) (hb : b % w = 0)
    (hj : j % w = 0) (hjb : j ≤ b) : a ≤ b - j ↔ j / w + a / w ≤ b / w := by
  obtain ⟨x, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  obtain ⟨y, rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨z, rfl⟩ := Nat.dvd_of_mod_eq_zero hj
  have hw10 := Nat.le_of_mul_le_mul_left hjb hw
  rw [Nat.mul_div_cancel_left _ hw, Nat.mul_div_cancel_left _ hw, Nat.mul_div_cancel_left _ hw,
    ← Nat.mul_sub, Nat.mul_le_mul_left_iff hw]
  omega

/-
Theorem: findU t s tb sb j _ = findGo t s (size t) (size s) (j / c.width).

Proof: by induction on size s + 1 - j, following findU. Write w = c.width; j, the byte
sizes tb and sb are multiples of w.
  1. tb ≤ sb - j exactly when j / w + size t ≤ size s
     by le_sub_iff_div.
  2. matchU at byte j is matchBytes at byte j = w * (j / w), which is matchAt at element
     j / w
     by matchU_eq.
  3. When the bytes do not match, findU moves to byte j + w and findGo to element
     j / w + 1 = (j + w) / w; they agree by induction.
  4. done
     by 1, 2, 3.
-/
/-- `findU` is `findGo` at the element its byte offset starts. -/
private theorem findU_eq (t s : PackedStr c) (tb sb j : USize) (htb : tb.toNat = t.data.size)
    (hsb : sb.toNat = s.data.size) (hs : s.data.size < USize.size) (ht0 : 0 < t.data.size)
    (hjw : j.toNat % c.width = 0) (hj : j.toNat ≤ s.data.size) :
    findU t s tb sb j htb hsb hs ht0 hjw hj = findGo t s t.size s.size (j.toNat / c.width) := by
  have hw := c.width_pos
  have hiff : tb ≤ sb - j ↔ j.toNat / c.width + t.size ≤ s.size := by
    rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)),
      htb, hsb]
    exact le_sub_iff_div hw t.aligned s.aligned hjw hj
  rw [findU, findGo]
  by_cases h : tb ≤ sb - j
  · have h' := h
    rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr
      (by omega))] at h'
    rw [dite_eq_left h, ite_eq_left (hiff.mp h)]
    dsimp only
    have hm : Packed.matchU t.data s.data tb j 0 (by omega) (by
        rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr
          (by omega))] at h
        omega) hs = matchAt t s (j.toNat / c.width) := by
      rw [Packed.matchU_eq, htb]
      unfold matchAt
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hjw)]
      rfl
    rw [hm]
    by_cases hma : matchAt t s (j.toNat / c.width) = true
    · rw [ite_eq_left hma, ite_eq_left hma]
    · have hw11 := width_le_of_pos t ht0
      have hn : (j + c.widthU).toNat = j.toNat + c.width := by
        rw [Packed.usize_toNat_add (by rw [Carrier.toNat_widthU]; omega), Carrier.toNat_widthU]
      rw [ite_eq_right hma, ite_eq_right hma, findU_eq, hn, Nat.add_div_right _ hw]
  · rw [dite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
termination_by s.data.size + 1 - j.toNat
decreasing_by
  have hw12 := c.width_pos
  rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr
    (by omega))] at h
  have _hw13 := width_le_of_pos t ht0
  rw [Packed.usize_toNat_add (by rw [Carrier.toNat_widthU]; omega), Carrier.toNat_widthU]
  omega

/-- `find` is `findGo`. -/
theorem find_eq (t s : PackedStr c) (j : Nat) : find t s j = findGo t s t.size s.size j := by
  unfold find
  split
  · rename_i ht
    rw [findU_eq, toNat_toUSize (by omega), Nat.mul_div_cancel_left _ c.width_pos]
  · rfl

/-- `contains` is `str.contains`. -/
theorem contains_eq (s t : PackedStr c) : s.contains t = Str.contains s.toList t.toList := by
  unfold contains Str.contains
  rw [find_eq, findGo_eq t s 0 (Nat.zero_le _), List.drop_zero]

/-- `indexOf` is `str.indexof`. -/
theorem indexOf_eq (s t : PackedStr c) (i : Int) :
    s.indexOf t i = Str.indexOf s.toList t.toList i := by
  unfold indexOf Str.indexOf
  simp only [length_toList]
  split
  · rename_i h
    rw [find_eq, findGo_eq t s i.toNat (by omega)]
    generalize findFrom t.toList _ _ = r
    cases r <;> rfl
  · rfl

/-- `replace` is `str.replace`. -/
@[simp] theorem toList_replace (s t u : PackedStr c) :
    (s.replace t u).toList = Str.replace s.toList t.toList u.toList := by
  unfold replace Str.replace
  have he : t.toList.isEmpty = decide (t.size = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← List.length_eq_zero_iff,
      length_toList]
  rw [he, find_eq, findGo_eq t s 0 (Nat.zero_le _), List.drop_zero]
  by_cases h0 : t.size = 0
  · simp [h0, Str.concat]
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    rcases findFrom t.toList s.toList 0 with _ | j
    · rfl
    · simp only [toList_concat, toList_slice, Str.concat, List.drop_zero, length_toList]
      rw [List.take_of_length_le (l := s.toList.drop _) (by simp)]

/-! ## Order and equality -/

/-- Comparing elements as `UInt32`s compares them. -/
private theorem readU32_lt_iff (s t : PackedStr c) (k : Nat) :
    Packed.readU32 c s.data k < Packed.readU32 c t.data k ↔ s.read k < t.read k := by
  rw [UInt32.lt_iff_toNat_lt, Packed.toNat_readU32, Packed.toNat_readU32]
  rfl

/-- Elements are equal exactly when they are as `UInt32`s. -/
private theorem readU32_eq_iff (s t : PackedStr c) (k : Nat) :
    Packed.readU32 c s.data k = Packed.readU32 c t.data k ↔ s.read k = t.read k := by
  rw [← UInt32.toNat_inj, Packed.toNat_readU32, Packed.toNat_readU32]
  rfl

/-- The index loop `ltGo` is the lexicographic order on the elements from `k` on. -/
theorem ltGo_eq (s t : PackedStr c) (k : Nat) :
    ltGo s t s.size t.size k = lexLt (s.toList.drop k) (t.toList.drop k) := by
  rw [ltGo]
  simp only [readU32_lt_iff, readU32_eq_iff]
  by_cases hs : k < s.size
  · rw [ite_eq_left hs, List.drop_eq_getElem_cons (by simpa using hs)]
    by_cases ht : k < t.size
    · rw [ite_eq_left ht, List.drop_eq_getElem_cons (l := t.toList) (by simpa using ht),
        lexLt.eq_4, ← ltGo_eq s t (k + 1)]
      simp only [getElem_toList]
      by_cases hlt : s.read k < t.read k
      · simp [hlt]
      · by_cases heq : s.read k = t.read k
        · simp [heq]
        · simp [hlt, heq]
    · rw [ite_eq_right ht, List.drop_eq_nil_of_le (as := t.toList) (by simp; omega), lexLt.eq_3]
  · rw [ite_eq_right hs, List.drop_eq_nil_of_le (as := s.toList) (by simp; omega)]
    by_cases ht : k < t.size
    · rw [List.drop_eq_getElem_cons (l := t.toList) (by simpa using ht), lexLt.eq_2]
      simp [ht]
    · rw [List.drop_eq_nil_of_le (as := t.toList) (by simp; omega), lexLt.eq_1]
      simp [ht]
termination_by s.size - k

/-- `ltU` is `ltGo` at the element its byte offset starts. -/
theorem ltU_eq (s t : PackedStr c) (sb tb j : USize) (hsb : sb.toNat = s.data.size)
    (htb : tb.toNat = t.data.size) (hs : s.data.size < USize.size)
    (ht : t.data.size < USize.size) (hjw : j.toNat % c.width = 0) :
    ltU s t sb tb j hsb htb hs ht hjw = ltGo s t s.size t.size (j.toNat / c.width) := by
  have hw := c.width_pos
  have hlt : ∀ (p : PackedStr c), j.toNat < p.data.size ↔ j.toNat / c.width < p.size := by
    intro p
    obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero hjw
    rw [size_data p, hz, Nat.mul_div_cancel_left _ hw]
    exact Nat.mul_lt_mul_left hw
  rw [ltU, ltGo]
  by_cases hj : j < sb
  · have hj1 := (hlt s).mp (by rw [USize.lt_iff_toNat_lt] at hj; omega)
    rw [dite_eq_left hj, ite_eq_left hj1]
    by_cases hj' : j < tb
    · have hj2 := (hlt t).mp (by rw [USize.lt_iff_toNat_lt] at hj'; omega)
      rw [dite_eq_left hj', ite_eq_left hj2]
      dsimp only
      rw [Packed.readU32At_eq _ _ _ _ _ hjw,
        Packed.readU32At_eq _ _ _ _ _ hjw]
      by_cases hl : Packed.readU32 c s.data (j.toNat / c.width) <
          Packed.readU32 c t.data (j.toNat / c.width)
      · rw [ite_eq_left hl, ite_eq_left hl]
      · rw [ite_eq_right hl, ite_eq_right hl]
        by_cases he : Packed.readU32 c s.data (j.toNat / c.width) =
            Packed.readU32 c t.data (j.toNat / c.width)
        · have hn : (j + c.widthU).toNat = j.toNat + c.width := by
            have hw14 := add_width_le s.aligned hjw (by rw [USize.lt_iff_toNat_lt] at hj; omega)
            rw [Packed.usize_toNat_add (by rw [Carrier.toNat_widthU]; omega),
              Carrier.toNat_widthU]
          rw [ite_eq_left he, ite_eq_left he, ltU_eq, hn, Nat.add_div_right _ hw]
        · rw [ite_eq_right he, ite_eq_right he]
    · have hj2 : ¬ j.toNat / c.width < t.size := fun h =>
        hj' (by rw [USize.lt_iff_toNat_lt]; have hw15 := (hlt t).mpr h; omega)
      rw [dite_eq_right hj', ite_eq_right hj2]
  · have hj1 : ¬ j.toNat / c.width < s.size := fun h =>
      hj (by rw [USize.lt_iff_toNat_lt]; have hw16 := (hlt s).mpr h; omega)
    rw [dite_eq_right hj, ite_eq_right hj1]
    simp only [decide_eq_decide, USize.lt_iff_toNat_lt, htb]
    exact hlt t
termination_by s.data.size - j.toNat
decreasing_by
  have hw17 := c.width_pos
  have hw18 := add_width_le s.aligned hjw (by rw [USize.lt_iff_toNat_lt] at hj; omega)
  rw [Packed.usize_toNat_add (by rw [Carrier.toNat_widthU]; omega), Carrier.toNat_widthU]
  omega

/-- `lt` is `str.<`. -/
theorem lt_eq (s t : PackedStr c) : s.lt t = Str.lt s.toList t.toList := by
  unfold lt Str.lt
  split
  · rw [ltU_eq]
    simp only [USize.toNat_zero, Nat.zero_div]
    rw [ltGo_eq, List.drop_zero, List.drop_zero]
  · rw [ltGo_eq, List.drop_zero, List.drop_zero]

/-- `beq` is equality of the lists. -/
theorem beq_eq (s t : PackedStr c) : s.beq t = (s.toList == t.toList) := by
  unfold beq
  rw [prefixOf_eq, Str.prefixOf, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix]
  rw [← length_toList, ← length_toList]
  constructor
  · rintro ⟨hl, hp⟩
    exact hp.eq_of_length hl
  · intro h
    rw [h]
    exact ⟨rfl, List.prefix_refl _⟩

/-- `le` is `str.<=`. -/
theorem le_eq (s t : PackedStr c) : s.le t = Str.le s.toList t.toList := by
  unfold le Str.le
  rw [beq_eq, lt_eq]
  rfl

/-! ## Folds -/

/-- `foldlGo f p p.size i acc` folds the elements from `i` on into `acc`. -/
private theorem foldlGo_eq {β : Type u} (f : β → Nat → β) (p : PackedStr c) (i : Nat) (acc : β) :
    foldlGo f p p.size i acc = (p.toList.drop i).foldl f acc := by
  rw [foldlGo]
  split
  · rename_i h
    rw [foldlGo_eq f p (i + 1),
      List.drop_eq_getElem_cons (i := i) (l := p.toList) (by simpa using h), List.foldl_cons,
      getElem_toList, Packed.toNat_readU32]
    rfl
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
termination_by p.size - i

/-- `foldl` is `List.foldl` on the list. -/
theorem foldl_eq {β : Type u} (f : β → Nat → β) (init : β) (p : PackedStr c) :
    p.foldl f init = p.toList.foldl f init := by
  rw [foldl, foldlGo_eq, List.drop_zero]

/-- `allGo f p p.size i` checks the elements from `i` on. -/
private theorem allGo_eq (f : Nat → Bool) (p : PackedStr c) (i : Nat) :
    allGo f p p.size i = (p.toList.drop i).all f := by
  rw [allGo]
  split
  · rename_i h
    rw [allGo_eq f p (i + 1),
      List.drop_eq_getElem_cons (i := i) (l := p.toList) (by simpa using h), List.all_cons,
      getElem_toList, Packed.toNat_readU32]
    rfl
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
termination_by p.size - i

/-- `all` is `List.all` on the list. -/
theorem all_eq (f : Nat → Bool) (p : PackedStr c) : p.all f = p.toList.all f := by
  rw [all, allGo_eq, List.drop_zero]

/-- A packed string of one element stands for the list of that element. -/
private theorem toList_of_size_one {p : PackedStr c} (h : p.size = 1) : p.toList = [p.read 0] := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 _
    simp only [length_toList, h] at h1
    obtain rfl : i = 0 := by omega
    rw [getElem_toList]
    rfl

/-- A list of one element is not the list of a packed string of another size. -/
private theorem toList_ne_singleton {p : PackedStr c} (h : ¬ p.size = 1) (u : Nat) :
    p.toList ≠ [u] := fun he => h (by rw [← length_toList, he]; rfl)

/-- `toCode` is `str.to_code`. -/
theorem toCode_eq (p : PackedStr c) : p.toCode = Str.toCode p.toList := by
  unfold toCode
  split
  · rename_i h
    rw [toList_of_size_one h]
    rfl
  · rename_i h
    unfold Str.toCode
    split
    · rename_i u he
      exact absurd he (toList_ne_singleton h u)
    · rfl

/-- `isDigit` is `str.is_digit`. -/
theorem isDigit_eq (p : PackedStr c) : p.isDigit = Str.isDigit p.toList := by
  unfold isDigit
  by_cases h : p.size = 1
  · rw [toList_of_size_one h, h]
    rfl
  · rw [show (p.size == 1) = false from by simpa using h, Bool.false_and]
    unfold Str.isDigit
    split
    · rename_i u he
      exact absurd he (toList_ne_singleton h u)
    · rfl

/-- `toInt` is `str.to_int`. -/
theorem toInt_eq (p : PackedStr c) : p.toInt = Str.toInt p.toList := by
  unfold toInt Str.toInt
  rw [all_eq, foldl_eq]
  congr 2
  rw [← length_toList]
  cases p.toList <;> rfl

end PackedStr

end Strata.Str

end
