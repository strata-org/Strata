/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
import all Init.Data.String.Legacy
import all Init.Data.String.Basic

/-! # Splitting a string on a one-byte character

The legacy `String.splitOn` walks byte positions, and the core library states nothing about
it; `simp`, `rfl` and `decide` cannot evaluate it on a literal either. For a separator that
is a single one-byte character, splitting a string is splitting its list of characters
(`String.splitOn_singleton_toList`), which `List.splitOn` lemmas and `simp` handle.

## Key results

- `String.splitOn_singleton_toList` — `(s.splitOn (String.singleton c)).map String.toList =
  s.toList.splitOn c`, for a one-byte `c`.
- `String.splitOn_singleton` — the same, as an equation for `s.splitOn (String.singleton c)`.
-/

public section

namespace String

/-- The byte length of a list of characters. -/
private def bl (l : List Char) : Nat := (l.map Char.utf8Size).sum

/-- Byte length adds over appending. -/
private theorem bl_append (a b : List Char) : bl (a ++ b) = bl a + bl b := by simp [bl]
/-- The byte length of a list with a first character adds that character's size. -/
private theorem bl_cons (c : Char) (a : List Char) : bl (c :: a) = c.utf8Size + bl a := by
  simp [bl]
/-- The empty list has byte length zero. -/
private theorem bl_nil : bl [] = 0 := rfl

/-- A string's UTF-8 byte size is the byte length of its characters. -/
private theorem utf8ByteSize_eq_bl (s : String) : s.utf8ByteSize = bl s.toList := by
  conv => lhs; rw [← String.ofList_toList (s := s)]
  generalize s.toList = l
  induction l with
  | nil => simp [bl]
  | cons c l ih => simp [bl_cons, ih]

/-- The character at byte `bl A` of `A ++ x :: R` is `x`. -/
private theorem getAux_mid (A : List Char) (x : Char) (R : List Char) (k : Nat) :
    Pos.Raw.utf8GetAux (A ++ x :: R) ⟨k⟩ ⟨k + bl A⟩ = x := by
  induction A generalizing k with
  | nil => simp [Pos.Raw.utf8GetAux, bl]
  | cons y A ih =>
    have hy := y.utf8Size_pos
    simp only [List.cons_append, Pos.Raw.utf8GetAux, bl_cons]
    split
    · rename_i h; have := congrArg Pos.Raw.byteIdx h; simp at this; omega
    · have hih := ih (k + y.utf8Size)
      rw [show k + (y.utf8Size + bl A) = k + y.utf8Size + bl A by omega]
      exact hih

/-- `extract.go₂` from byte `k` to byte `k + bl M` of `M ++ R` reads `M`. -/
private theorem go₂_mid (M R : List Char) (k : Nat) :
    Pos.Raw.extract.go₂ (M ++ R) ⟨k⟩ ⟨k + bl M⟩ = M := by
  induction M generalizing k with
  | nil => cases R <;> simp [Pos.Raw.extract.go₂, bl]
  | cons y M ih =>
    have hy := y.utf8Size_pos
    simp only [List.cons_append, Pos.Raw.extract.go₂, bl_cons]
    split
    · rename_i h; have := congrArg Pos.Raw.byteIdx h; simp at this; omega
    · have hih := ih (k + y.utf8Size)
      rw [show k + (y.utf8Size + bl M) = k + y.utf8Size + bl M by omega]
      exact congrArg (y :: ·) hih

/-- `extract.go₁` skips `B` to start reading at byte `k + bl B`. -/
private theorem go₁_skip (L : List Char) (hL : L ≠ []) (e : Pos.Raw) :
    ∀ (B : List Char) (k : Nat),
      Pos.Raw.extract.go₁ (B ++ L) ⟨k⟩ ⟨k + bl B⟩ e = Pos.Raw.extract.go₂ L ⟨k + bl B⟩ e
  | [], k => by
    obtain ⟨y, L', rfl⟩ := List.exists_cons_of_ne_nil hL
    simp [Pos.Raw.extract.go₁, bl]
  | y :: B, k => by
    have hy := y.utf8Size_pos
    simp only [List.cons_append, Pos.Raw.extract.go₁, bl_cons]
    split
    · rename_i h; have := congrArg Pos.Raw.byteIdx h; simp at this; omega
    · have hskip := go₁_skip L hL e B (k + y.utf8Size)
      rw [show k + (y.utf8Size + bl B) = k + y.utf8Size + bl B by omega]
      exact hskip

/-- The bytes from `bl B` to `bl B + bl M` of a string whose characters are `B ++ M ++ R` are
    `M`. -/
private theorem extract_mid {s : String} {B M R : List Char} (hs : s.toList = B ++ M ++ R) :
    Pos.Raw.extract s ⟨bl B⟩ ⟨bl B + bl M⟩ = String.ofList M := by
  cases M with
  | nil => simp [Pos.Raw.extract, bl]
  | cons y M =>
    have hy := y.utf8Size_pos
    unfold Pos.Raw.extract
    dsimp only
    split
    · rename_i h; simp [bl_cons] at h; omega
    rw [hs, List.append_assoc]
    have h1 := go₁_skip ((y :: M) ++ R) (by simp) ⟨bl B + bl (y :: M)⟩ B 0
    simp only [Nat.zero_add] at h1
    rw [show (0 : Pos.Raw) = ⟨0⟩ from rfl, h1]
    exact congrArg String.ofList (go₂_mid (y :: M) R (bl B))

/-- The split walk, at byte `bl B + bl M` of a string whose characters are `B ++ M ++ R`, with
    the current piece `M` started at byte `bl B` and the pieces `r` found: what remains is
    `R` split, its first piece prefixed by `M`. -/
private theorem splitOnAux_singleton {c : Char} (hc : c.utf8Size = 1) {s : String} :
    ∀ (R M B : List Char) (r : List String), s.toList = B ++ M ++ R →
      (splitOnAux s (String.singleton c) ⟨bl B⟩ ⟨bl B + bl M⟩ 0 r).map String.toList =
        (r.map String.toList).reverse ++ R.splitOnPPrepend (· == c) M.reverse := by
  have hsep : (String.singleton c).toList = [c] := by simp
  have hg0 : Pos.Raw.get (String.singleton c) 0 = c := by
    unfold Pos.Raw.get; rw [hsep]; simp [Pos.Raw.utf8GetAux]
  have hn0 : Pos.Raw.next (String.singleton c) 0 = ⟨1⟩ := by
    simp only [Pos.Raw.next, hg0]
    show (⟨0 + c.utf8Size⟩ : Pos.Raw) = ⟨1⟩
    rw [Nat.zero_add, hc]
  have he1 : Pos.Raw.atEnd (String.singleton c) ⟨1⟩ = true := by
    simp [Pos.Raw.atEnd, utf8ByteSize_eq_bl, hsep, bl, hc]
  intro R
  induction R with
  | nil =>
    intro M B r hs
    have hsz : s.utf8ByteSize = bl B + bl M := by
      rw [utf8ByteSize_eq_bl, hs, bl_append, bl_append, bl_nil]; omega
    rw [splitOnAux]
    have hend : Pos.Raw.atEnd s ⟨bl B + bl M⟩ = true := by simp [Pos.Raw.atEnd, hsz]
    simp only [hend, ↓reduceIte, List.reverse_cons, List.map_append, List.map_reverse,
      List.map_cons, List.map_nil, extract_mid hs, String.toList_ofList,
      List.splitOnPPrepend_nil, List.reverse_reverse]
  | cons x R ih =>
    intro M B r hs
    have hx := x.utf8Size_pos
    have hsz : s.utf8ByteSize = bl B + bl M + x.utf8Size + bl R := by
      rw [utf8ByteSize_eq_bl, hs, bl_append, bl_append, bl_cons]; omega
    have hne : Pos.Raw.atEnd s ⟨bl B + bl M⟩ = false := by simp [Pos.Raw.atEnd, hsz]; omega
    have hg : Pos.Raw.get s ⟨bl B + bl M⟩ = x := by
      unfold Pos.Raw.get
      rw [hs, List.append_assoc]
      have := getAux_mid (B ++ M) x R 0
      simp only [Nat.zero_add, bl_append, List.append_assoc] at this
      exact this
    have hn : Pos.Raw.next s ⟨bl B + bl M⟩ = ⟨bl B + bl M + x.utf8Size⟩ := by
      simp only [Pos.Raw.next, hg]; rfl
    rw [splitOnAux]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hg, hg0]
    by_cases hxc : x = c
    · subst hxc
      have hu : (⟨bl B + bl M + x.utf8Size⟩ : Pos.Raw).unoffsetBy ⟨1⟩ = ⟨bl B + bl M⟩ := by
        simp [Pos.Raw.unoffsetBy, hc]
      simp only [beq_self_eq_true, ↓reduceIte, hn, hn0, he1, hu,
        extract_mid (R := x :: R) hs]
      have h := ih [] (B ++ M ++ [x]) (String.ofList M :: r) (by rw [hs]; simp)
      have e : bl (B ++ M ++ [x]) = bl B + bl M + x.utf8Size := by
        simp only [bl_append, bl_cons, bl_nil]; omega
      rw [e, bl_nil, Nat.add_zero] at h
      rw [h, List.splitOnPPrepend_cons_pos (by simp)]
      simp
    · have hb : (x == c) = false := beq_eq_false_iff_ne.mpr hxc
      have hu : (⟨bl B + bl M⟩ : Pos.Raw).unoffsetBy 0 = ⟨bl B + bl M⟩ := by
        simp [Pos.Raw.unoffsetBy]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hu, hn]
      have h := ih (M ++ [x]) B r (by rw [hs]; simp)
      have e : bl B + bl (M ++ [x]) = bl B + bl M + x.utf8Size := by
        simp only [bl_append, bl_cons, bl_nil]; omega
      rw [e] at h
      rw [h, List.splitOnPPrepend_cons_neg (by simpa using hxc)]
      simp

/-- **Splitting a string on a one-byte character is splitting its characters.** -/
theorem splitOn_singleton_toList (s : String) {c : Char} (hc : c.utf8Size = 1) :
    (s.splitOn (String.singleton c)).map String.toList = s.toList.splitOn c := by
  unfold String.splitOn
  have hne : (String.singleton c == "") = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg String.toList h; simp at this
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have h := splitOnAux_singleton hc (s := s) s.toList [] [] [] (by simp)
  simp only [bl_nil, Nat.add_zero, List.map_nil, List.reverse_nil, List.nil_append] at h
  rw [List.splitOn_eq_splitOnP, List.splitOnP_eq_splitOnPPrepend]
  exact h

/-- **Splitting a string on a one-byte character**, as an equation: the pieces are those of
    its list of characters. -/
theorem splitOn_singleton (s : String) {c : Char} (hc : c.utf8Size = 1) :
    s.splitOn (String.singleton c) = (s.toList.splitOn c).map String.ofList := by
  rw [← splitOn_singleton_toList s hc, List.map_map]
  conv => lhs; rw [← List.map_id (s.splitOn (String.singleton c))]
  apply List.map_congr_left
  intro t _
  simp

end String

end -- public section
