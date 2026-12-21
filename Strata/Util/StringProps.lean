/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Util.String
import all Strata.Util.String
import Strata.Util.ListUtilsProps
import all Init.Data.Repr

/-!
# Properties of the `String` / `Nat` utilities

## Key theorems

* `Nat.toString_injective` — decimal `toString` on `Nat` is injective
* `listCharToNat?_roundtrip` — parsing the decimal digits of `n` recovers `n`
* `isPrefixOf_append_self` — a list is a prefix of itself appended with any suffix
* `String.startsWith_append_self`, `String.startsWith_append_of_startsWith` — appending keeps
  the prefixes a string starts with; `String.length_le_of_startsWith` — a prefix is no longer
  than the string; `String.startsWith_eq_isPrefixOf` — `startsWith` on character lists;
  `String.startsWith_false_of_prefix` — a string that does not start with `q` does not start
  with any string that starts with `q`
* `hexVal_hexDigit` — reading back a hex digit recovers the value it names
* `isHexDigit_hexDigit` — every character `hexDigit` produces is a hex digit
* `char_toNat_lt` — every code point is below `0x110000`
* `hexDigit_isAlphanum` — a hex digit is alphanumeric
* `length_hexDigits`, `hexDigits_all_isHexDigit`, `mem_hexDigits` — the shape of a
  fixed-width hex body
* `hexValue_append_digit`, `hexValue_hexDigits` — reading a hex body back
-/

public section

theorem digitLoop_eq_toDigitsCore : ∀ (fuel n : Nat) (ds : List Char),
    digitLoop fuel n ds = Nat.toDigitsCore 10 fuel n ds
  | 0, _, ds => by
    simp only [digitLoop]
    rw [Nat.toDigitsCore.eq_def]
  | fuel + 1, n, ds => by
    simp only [digitLoop]
    rw [Nat.toDigitsCore.eq_def]
    dsimp only []
    split
    · rfl
    · rw [digitLoop_eq_toDigitsCore]


theorem digitLoop_acc (fuel n : Nat) (ds : List Char) :
    digitLoop fuel n ds = digitLoop fuel n [] ++ ds := by
  induction fuel generalizing n ds with
  | zero => simp [digitLoop]
  | succ fuel ih =>
    simp only [digitLoop]; split
    · simp
    · rw [ih, ih (ds := [(n % 10).digitChar])]; simp [List.append_assoc]


theorem digitLoop_extra (fuel₁ fuel₂ n : Nat) (ds : List Char)
    (h₁ : fuel₁ > n) (h₂ : fuel₂ > n) :
    digitLoop fuel₁ n ds = digitLoop fuel₂ n ds := by
  induction n using Nat.strongRecOn generalizing fuel₁ fuel₂ ds with
  | _ n ih =>
    cases fuel₁ with
    | zero => omega
    | succ f₁ => cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        simp only [digitLoop]; split
        · rfl
        · exact ih (n / 10) (by omega) f₁ f₂ _ (by omega) (by omega)


theorem digitChar_val {n : Nat} (h : n < 10) :
    n.digitChar.toNat - '0'.toNat = n := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


theorem readBack_digitLoop (n : Nat) :
    List.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
      (digitLoop (n + 1) n []) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    simp only [digitLoop]
    split
    · simp only [List.foldl]
      rw [digitChar_val (Nat.mod_lt n (by omega))]
      omega
    · rw [digitLoop_acc, List.foldl_append, List.foldl]
      rw [digitChar_val (Nat.mod_lt n (by omega))]
      rw [digitLoop_extra _ (n / 10 + 1) (n / 10) [] (by omega) (by omega)]
      rw [ih (n / 10) (by omega)]
      simp [List.foldl]
      omega


theorem toDigits_injective : Function.Injective (Nat.toDigits 10) := by
  intro a b h
  have ha := readBack_digitLoop a
  have hb := readBack_digitLoop b
  rw [Nat.toDigits.eq_def, Nat.toDigits.eq_def] at h
  rw [← digitLoop_eq_toDigitsCore, ← digitLoop_eq_toDigitsCore] at h
  rw [← h] at hb
  omega


/-- `toString` on `Nat` is injective (decimal representation is unique). -/
theorem Nat.toString_injective : Function.Injective (toString : Nat → String) := by
  intro a b h
  simp only [toString] at h
  rw [Nat.repr.eq_def, Nat.repr.eq_def] at h
  exact toDigits_injective (String.ofList_injective h)


/-! ### List-based prefix lemma -/

/-- A list is a prefix of itself appended with any suffix. -/
theorem isPrefixOf_append_self (pfx sfx : List Char) :
    pfx.isPrefixOf (pfx ++ sfx) = true := by
  rw [List.isPrefixOf_iff_prefix]
  exact List.prefix_append pfx sfx


/-! ### String prefixes -/

/-- A string starts with itself followed by anything. -/
theorem String.startsWith_append_self (s t : String) : (s ++ t).startsWith s = true := by
  rw [String.startsWith_string_iff, String.toList_append]
  exact List.prefix_append _ _

/-- Appending to a string keeps every prefix it starts with. -/
theorem String.startsWith_append_of_startsWith {s p : String} (t : String)
    (h : s.startsWith p = true) : (s ++ t).startsWith p = true := by
  rw [String.startsWith_string_iff] at h ⊢
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- A string is at least as long as every prefix it starts with. -/
theorem String.length_le_of_startsWith {s p : String} (h : s.startsWith p = true) :
    p.length ≤ s.length := by
  rw [String.startsWith_string_iff] at h
  have := h.length_le
  simpa [String.length] using this

/-- A string that does not start with `q` starts with no string that starts with `q`. -/
theorem String.startsWith_false_of_prefix {q p s : String} (hq : p.startsWith q = true)
    (h : s.startsWith q = false) : s.startsWith p = false := by
  rw [Bool.eq_false_iff] at h ⊢
  rw [String.startsWith_string_iff] at hq
  exact fun h' =>
    h ((String.startsWith_string_iff).2 (hq.trans ((String.startsWith_string_iff).1 h')))

/-! ### `listCharToNat?` roundtrip -/

theorem digitChar_is_digit (n : Nat) (h : n < 10) :
    '0' ≤ n.digitChar ∧ n.digitChar ≤ '9' := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
    omega
  -- Decide call can be safely replaced with `cbv` in `4.35.0`
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


theorem listCharToNatAux_digits (acc : Nat) (cs : List Char)
    (h_digits : ∀ c, c ∈ cs → '0' ≤ c ∧ c ≤ '9') :
    listCharToNatAux acc cs = some (cs.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) acc) := by
  induction cs generalizing acc with
  | nil => simp [listCharToNatAux]
  | cons c cs ih =>
    simp only [listCharToNatAux, List.foldl_cons]
    have hc := h_digits c (List.mem_cons_self ..)
    simp only [↓Char.isValue, hc, and_self, ↓reduceIte, Char.reduceToNat]
    exact ih _ (fun c' hc' => h_digits c' (List.mem_cons_of_mem c hc'))


theorem digitLoop_all_digits (fuel n : Nat) (ds : List Char)
    (h_ds : ∀ c, c ∈ ds → '0' ≤ c ∧ c ≤ '9') :
    ∀ c, c ∈ digitLoop fuel n ds → '0' ≤ c ∧ c ≤ '9' := by
  induction fuel generalizing n ds with
  | zero => simp only [digitLoop, ↓Char.isValue]; exact h_ds
  | succ fuel ih =>
    simp only [digitLoop]
    split
    · intro c hc; simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact digitChar_is_digit (n % 10) (Nat.mod_lt n (by omega))
      · exact h_ds c hc
    · exact ih _ _ (fun c hc => by
        simp only [List.mem_cons] at hc; rcases hc with rfl | hc
        · exact digitChar_is_digit (n % 10) (Nat.mod_lt n (by omega))
        · exact h_ds c hc)


theorem digitLoop_ne_nil (n : Nat) : digitLoop (n + 1) n [] ≠ [] := by
  simp only [digitLoop]
  split
  · simp
  · rw [digitLoop_acc]; simp


theorem toString_toList_eq (n : Nat) :
    (toString n).toList = digitLoop (n + 1) n [] := by
  simp only [toString, Nat.repr.eq_def, Nat.toDigits.eq_def, String.toList_ofList]
  exact (digitLoop_eq_toDigitsCore (n + 1) n []).symm


/-- Parsing the decimal representation of `n` back as a `Nat` recovers `n`. -/
theorem listCharToNat?_roundtrip (n : Nat) :
    listCharToNat? (toString n).toList = some n := by
  rw [toString_toList_eq]
  have h_ne := digitLoop_ne_nil n
  have h_digits := digitLoop_all_digits (n + 1) n [] (by simp)
  match h : digitLoop (n + 1) n [] with
  | [] => exact absurd h h_ne
  | c :: cs =>
    simp only [listCharToNat?]
    rw [listCharToNatAux_digits 0 (c :: cs)
      (fun c' hc' => by rw [← h] at hc'; exact h_digits c' hc')]
    congr 1
    have : List.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0 (c :: cs) =
           List.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0 (digitLoop (n + 1) n []) := by
      rw [h]
    rw [this]
    exact readBack_digitLoop n

/-- Every list of strings misses some string. -/
theorem String.exists_notMem_strings (l : List String) : ∃ s : String, s ∉ l := by
  have hlength : ∀ {s}, s ∈ l → s.length ≤ (String.join l).length := by
    intro s hs
    rw [String.length_join]
    induction l with
    | nil => exact absurd hs List.not_mem_nil
    | cons hd tl ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hs with hhd | htl
      · subst hhd
        omega
      · have hle := ih htl
        omega
  refine ⟨(String.join l).push 'x', fun hmem => ?_⟩
  have hle := hlength hmem
  rw [String.length_push] at hle
  omega

/-- For every `n` and list `avoid`, there are `n` distinct strings outside `avoid`. -/
theorem String.exists_freshStrings (n : Nat) (avoid : List String) :
    ∃ fs : List String, fs.length = n ∧ fs.Nodup ∧ ∀ f ∈ fs, f ∉ avoid := by
  induction n with
  | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
  | succ k ih =>
    obtain ⟨fs, hlen, hnd, havoid⟩ := ih
    obtain ⟨s, hs⟩ := String.exists_notMem_strings (avoid ++ fs)
    refine ⟨s :: fs, by simp [hlen], ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun hc => hs (List.mem_append_right _ hc), hnd⟩
    · intro f hf
      rcases List.mem_cons.mp hf with heq | hmem
      · exact heq ▸ (fun hc => hs (List.mem_append_left _ hc))
      · exact havoid f hmem

/-! ### Hex digits -/

/-- `hexVal` inverts `hexDigit` on its range. -/
theorem hexVal_hexDigit (n : Nat) (h : n < 16) : hexVal (hexDigit n) = n := by
  match n, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | _ + 16, h => omega

/-- Everything `hexDigit` produces is recognized by `isHexDigit`, so a decoder that
    guards on it never rejects a digit an encoder emitted. -/
theorem isHexDigit_hexDigit (n : Nat) : isHexDigit (hexDigit n) = true := by
  unfold hexDigit
  split <;> decide

/-- Every character's code point is below `0x110000`, the bound Unicode sets, which
    is what makes six hex digits enough to name any character. -/
theorem char_toNat_lt (c : Char) : c.toNat < 0x110000 := by
  have h : c.val.toNat < 0xd800 ∨ (0xdfff < c.val.toNat ∧ c.val.toNat < 0x110000) := c.valid
  show c.val.toNat < 0x110000
  rcases h with h | ⟨_, h⟩ <;> omega

/-- A hex digit is alphanumeric. -/
theorem hexDigit_isAlphanum (n : Nat) : (hexDigit n).isAlphanum = true := by
  unfold hexDigit
  split <;> decide

/-- `hexDigits` emits exactly `w` digits, which is what lets a decoder read a
    fixed-width body without a terminator. -/
theorem length_hexDigits (w n : Nat) : (hexDigits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [hexDigits, ih]

/-- Every digit `hexDigits` emits is one `isHexDigit` accepts, so a decoder that
    guards on it never rejects a body an encoder wrote. -/
theorem hexDigits_all_isHexDigit (w n : Nat) :
    (hexDigits w n).all isHexDigit = true := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [hexDigits, ih, isHexDigit_hexDigit]

/-- Every character of a hex body is one of the digits `hexDigit` produces, which
    is how a per-digit fact lifts to the whole body. -/
theorem mem_hexDigits (w n : Nat) {c : Char} (h : c ∈ hexDigits w n) :
    ∃ k, k < 16 ∧ c = hexDigit k := by
  induction w generalizing n with
  | zero => simp [hexDigits] at h
  | succ w ih =>
    simp only [hexDigits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact ih _ h
    · exact ⟨n % 16, by omega, h⟩

/-- Extending a hex body by one digit multiplies the value read so far by sixteen
    and adds the new digit, which is what makes `hexValue` read a body
    most-significant digit first. -/
theorem hexValue_append_digit (l : List Char) (d : Char) :
    hexValue (l ++ [d]) = hexValue l * 16 + hexVal d := by
  simp [hexValue, List.foldl_append]

/-- `hexValue` inverts `hexDigits` on a value `w` digits can name. -/
theorem hexValue_hexDigits (w n : Nat) (h : n < 16 ^ w) :
    hexValue (hexDigits w n) = n := by
  induction w generalizing n with
  | zero =>
    have h0 : n = 0 := by simp at h; omega
    subst h0
    rfl
  | succ w ih =>
    have hpow : 16 ^ (w + 1) = 16 ^ w * 16 := by rw [Nat.pow_succ]
    have hlt : n / 16 < 16 ^ w := by omega
    have hd : hexVal (hexDigit (n % 16)) = n % 16 := hexVal_hexDigit _ (by omega)
    show hexValue (hexDigits w (n / 16) ++ [hexDigit (n % 16)]) = n
    rw [hexValue_append_digit, ih _ hlt, hd]
    omega

/-- Appending decimal indices to a common string is injective in the index. -/
theorem String.append_toString_inj (pfx : String) (i j : Nat)
    (h : pfx ++ toString i = pfx ++ toString j) : i = j := by
  have hlist : (pfx ++ toString i).toList = (pfx ++ toString j).toList := by rw [h]
  rw [String.toList_append, String.toList_append] at hlist
  exact Nat.toString_injective (String.toList_injective (List.append_cancel_left hlist))

/-- Appending the indices below `k` to a common prefix produces distinct strings. -/
theorem String.nodup_map_append_toString (pfx : String) (k : Nat) :
    (List.map (fun i : Nat => pfx ++ toString i) (List.range k)).Nodup := by
  exact List.nodup_map_of_injective _ _ (String.append_toString_inj pfx) List.nodup_range

/-- A string starts with `p` exactly when `p`'s characters are a prefix of its characters. -/
theorem String.startsWith_eq_isPrefixOf (s p : String) :
    s.startsWith p = p.toList.isPrefixOf s.toList := by
  rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, String.startsWith_string_iff]

/-- `p.toList` is a prefix of `(p ++ s).toList`. -/
theorem String.toList_isPrefixOf_toList_append (p s : String) :
    p.toList.isPrefixOf (p ++ s).toList = true := by
  rw [String.toList_append]
  exact isPrefixOf_append_self p.toList s.toList

end
