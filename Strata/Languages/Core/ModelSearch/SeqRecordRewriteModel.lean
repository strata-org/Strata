/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Strata.Languages.Core.FactoryInterp

/-!
# Lists as records: a model of the model-search encoding

The model search (`Core.SeqRecordRewrite`) asks an undecided check again with every sequence a
record `$__mkSeq(len, elems)` and each sequence operation defined on records. The rewritten
query is meant to have a model whenever the original obligation has a counterexample: put each
list in as its canonical record (its length, its elements in range, a fixed junk array `J`
elsewhere). This file proves the facts that model rests on. Each rewritten operation gives the
canonical record (or value) of the result of Core's list operation (`FactoryInterp`: `seqGetD`,
`seqUpdate`, `seqTake`, `seqDrop`), with `oob` and the default of `drop` chosen as Core's default
value; and the facts the rewrite adds (`opAxioms`, the length facts of `wf`) hold.
`SeqRecordRewriteProps` shows that the Core terms of those facts denote `true` when the helpers
are the functions defined here.

The file covers the definitions the rewrite implements (`opTerm`, `opAxioms`, `helperDecls`,
`wf`), modelled in Lean, not the Lean code of the rewrite. Its limits:
- A quantifier over sequences ranges over all records in the rewritten query. The rewrite
  restricts it to records that satisfy `wf`, which the canonical records do (`canon_wfSeq`);
  this file does not show that the restricted quantifier means what the original one does.
- An equality of sequences that holds compares records: two records agree only when they have
  the same length and the same elements everywhere, junk included; canonical records agree
  exactly when their lists do (`canon_eq_iff`). An equality that can fail compares them in range
  (`extEq`), which, for records with lengths that are not negative, holds exactly when their
  lists agree (`extEq_iff`); elements that are sequences are compared as records.

## Key results

- `canon_wfSeq`, `canon_len_nonneg`: canonical records satisfy the facts of `wf`.
- `toList_canon`, `canon_eq_iff`: a canonical record gives back its list, and canonical records
  are equal exactly when their lists are.
- `extEq_iff`, `extEq_canon`: records compared in range (`extEq`) are equal exactly when the lists
  they stand for are.
- `length_canon`, `empty_canon`, `build_canon`, `literal_canon`, `select_canon`,
  `select_canon_default`, `update_canon`, `contains_canon`, `contains_canon_map`,
  `append_canon`, `take_canon`, `drop_canon`: each rewritten operation, on canonical records,
  gives the canonical record (or value) of Core's list operation.
- `append_axioms`, `take_axioms`, `drop_axioms`: the functions `append`, `take` and `drop`
  defined here satisfy the facts of `opAxioms`, for all records (`AppendLen`, `AppendElems`,
  `TakeLen`, `TakeElems`, `DropLen`, `DropElems`).
-/

public section

namespace Core.SeqRecordRewriteModel

open Core.FactoryInterpModel (seqGetD seqUpdate seqTake seqDrop)

universe u

/-- A sequence as a record of an integer length and an element map indexed by integers. -/
structure SeqRec (α : Type u) where
  len : Int
  elems : Int → α

variable {α : Type u} (J : Int → α)

/-- The canonical record of a list: its elements in range, what the junk array `J` holds
    elsewhere. -/
@[expose] def canon (l : List α) : SeqRec α :=
  ⟨l.length, fun i => if h : 0 ≤ i ∧ i < l.length then l[i.toNat]'(by omega) else J i⟩

/-- The list a record stands for: its elements at positions `0` to `len - 1`. -/
@[expose] def toList (r : SeqRec α) : List α :=
  (List.range r.len.toNat).map fun (k : Nat) => r.elems k

/-- The map `f` with position `i` set to `v`, as the map `update`. -/
@[expose] def store (f : Int → α) (i : Int) (v : α) : Int → α :=
  fun j => if j = i then v else f j

/-! ## The rewritten operations (`opTerm`) -/

/-- Rewritten `Sequence.length`: `len(s)`. -/
@[expose] def length (r : SeqRec α) : Int := r.len

/-- Rewritten `Sequence.empty`: `mk(0, junk)`. -/
@[expose] def empty : SeqRec α := ⟨0, J⟩

/-- Rewritten `Sequence.build`: `mk(len(s) + 1, elems(s)[len(s) := v])`. -/
@[expose] def build (r : SeqRec α) (v : α) : SeqRec α := ⟨r.len + 1, store r.elems r.len v⟩

/-- Rewritten `Sequence.select` and `select!`: `elems(s)[i]` in range, else `oob(s, i)`. -/
@[expose] def select (oob : SeqRec α → Int → α) (r : SeqRec α) (i : Int) : α :=
  if 0 ≤ i ∧ i < r.len then r.elems i else oob r i

/-- Rewritten `Sequence.update` and `update!`: in range, `mk(len(s), elems(s)[i := v])`, else
    `s`. -/
@[expose] def update (r : SeqRec α) (i : Int) (v : α) : SeqRec α :=
  if 0 ≤ i ∧ i < r.len then ⟨r.len, store r.elems i v⟩ else r

/-- Rewritten `Sequence.contains`: some position in range holds `v`. -/
@[expose] def contains (r : SeqRec α) (v : α) : Prop :=
  ∃ j, (0 ≤ j ∧ j < r.len) ∧ r.elems j = v

/-- Rewritten sequence equality where it can fail (`SeqRecordRewrite.extEq`): the same length
    and the same elements in range. -/
@[expose] def extEq (r q : SeqRec α) : Prop :=
  r.len = q.len ∧ ∀ i, 0 ≤ i ∧ i < r.len → r.elems i = q.elems i

/-! ## A model of the uninterpreted functions `append`, `take!`, `drop!` -/

/-- A model of the helper `Append`: the lengths add up, and the elements are those of `a`, then
    those of `b`, then junk. -/
@[expose] def append (a b : SeqRec α) : SeqRec α :=
  ⟨a.len + b.len, fun i =>
    if 0 ≤ i ∧ i < a.len then a.elems i
    else if a.len ≤ i ∧ i < a.len + b.len then b.elems (i - a.len)
    else J i⟩

/-- A model of the helper `Take`: the canonical record of Core's `take` on the record's list
    (`seqTake`). -/
@[expose] def take (r : SeqRec α) (n : Int) : SeqRec α :=
  canon J (seqTake (toList r) n)

/-- A model of the helper `Drop`: the canonical record of Core's `drop` on the record's list
    (`seqDrop`), with the default value `d`. -/
@[expose] def drop (d : α) (r : SeqRec α) (n : Int) : SeqRec α :=
  canon J (seqDrop d (toList r) n)

/-! ## The facts of `opAxioms`, for given functions `app`, `tk`, `dr` -/

/-- `AppendLen`: `len(append(s, t)) = len(s) + len(t)` for all records. -/
@[expose] def AppendLen (app : SeqRec α → SeqRec α → SeqRec α) : Prop :=
  ∀ s t, (app s t).len = s.len + t.len

/-- `AppendElems`: the element of `append(s, t)` at `i` is that of `s` at `i` below `len(s)`, of
    `t` at `i - len(s)` below the sum, else `junk[i]`, for all records. -/
@[expose] def AppendElems (app : SeqRec α → SeqRec α → SeqRec α) : Prop :=
  ∀ s t i, (app s t).elems i =
    if 0 ≤ i ∧ i < s.len then s.elems i
    else if s.len ≤ i ∧ i < s.len + t.len then t.elems (i - s.len)
    else J i

/-- `TakeLen`: `take!(s, n)` has a length that is not negative, equal to `n` when
    `0 <= n <= len(s)`. -/
@[expose] def TakeLen (tk : SeqRec α → Int → SeqRec α) : Prop :=
  ∀ s n, 0 ≤ (tk s n).len ∧ (0 ≤ n ∧ n ≤ s.len → (tk s n).len = n)

/-- `TakeElems`: when `0 <= n <= len(s)`, the element of `take!(s, n)` at `i` is that of `s`
    below `n`, else `junk[i]`. -/
@[expose] def TakeElems (tk : SeqRec α → Int → SeqRec α) : Prop :=
  ∀ s n i, 0 ≤ n ∧ n ≤ s.len →
    (tk s n).elems i = if 0 ≤ i ∧ i < n then s.elems i else J i

/-- `DropLen`: `drop!(s, n)` has a length that is not negative, equal to `len(s) - n` when
    `0 <= n <= len(s)`. -/
@[expose] def DropLen (dr : SeqRec α → Int → SeqRec α) : Prop :=
  ∀ s n, 0 ≤ (dr s n).len ∧ (0 ≤ n ∧ n ≤ s.len → (dr s n).len = s.len - n)

/-- `DropElems`: when `0 <= n <= len(s)`, the element of `drop!(s, n)` at `i` is that of `s` at
    `i + n` below `len(s) - n`, else `junk[i]`. -/
@[expose] def DropElems (dr : SeqRec α → Int → SeqRec α) : Prop :=
  ∀ s n i, 0 ≤ n ∧ n ≤ s.len →
    (dr s n).elems i = if 0 ≤ i ∧ i < s.len - n then s.elems (i + n) else J i

/-! ## The facts of `wf` -/

/-- `wf` of a sequence whose elements satisfy `P`: its length is not negative, and each element
    in range satisfies `P`. -/
@[expose] def WfSeq (P : α → Prop) (r : SeqRec α) : Prop :=
  0 ≤ r.len ∧ ∀ j, (0 ≤ j ∧ j < r.len) → P (r.elems j)

/-! ## Basic facts about `canon` and `toList` -/

/-- Two records with the same length and the same elements are equal. -/
private theorem SeqRec.ext' {r s : SeqRec α} (h1 : r.len = s.len)
    (h2 : ∀ i, r.elems i = s.elems i) : r = s := by
  cases r; cases s
  simp only at h1 h2
  subst h1
  simp only [SeqRec.mk.injEq, true_and]
  exact funext h2

/-- The length of the canonical record of `l` is `l.length`. -/
@[simp] private theorem canon_len (l : List α) : (canon J l).len = l.length := rfl

/-- In range, the canonical record of `l` holds the element of `l`. -/
private theorem canon_elems_pos {l : List α} {i : Int} (h0 : 0 ≤ i) (h1 : i < l.length) :
    (canon J l).elems i = l[i.toNat]'(by omega) := by
  simp only [canon, dite_eq_left (And.intro h0 h1)]

/-- Out of range, the canonical record of `l` holds what the junk array `J` holds. -/
private theorem canon_elems_neg {l : List α} {i : Int} (h : ¬ (0 ≤ i ∧ i < l.length)) :
    (canon J l).elems i = J i := by
  simp only [canon, dite_eq_right h]

/-- A record equals the canonical record of `l` when it has the length of `l`, holds the
    elements of `l` in range, and holds what the junk array `J` holds elsewhere. -/
private theorem eq_canon {r : SeqRec α} {l : List α} (hlen : r.len = l.length)
    (hin : ∀ (i : Int) (h0 : 0 ≤ i) (h1 : i < l.length), r.elems i = l[i.toNat]'(by omega))
    (hout : ∀ i : Int, ¬ (0 ≤ i ∧ i < l.length) → r.elems i = J i) : r = canon J l := by
  refine SeqRec.ext' hlen fun i => ?_
  by_cases h : 0 ≤ i ∧ i < l.length
  · rw [hin i h.1 h.2, canon_elems_pos J h.1 h.2]
  · rw [hout i h, canon_elems_neg J h]

/-- The list of a record has `len.toNat` elements. -/
@[simp] private theorem length_toList (r : SeqRec α) : (toList r).length = r.len.toNat := by
  simp [toList]

/-- The `k`-th element of the list of a record is the record's element at `k`. -/
@[simp] private theorem getElem_toList (r : SeqRec α) (k : Nat) (h : k < (toList r).length) :
    (toList r)[k] = r.elems k := by
  simp [toList]

/-! ## Canonical records and lists -/

/-- The canonical record of a list has a length that is not negative. -/
theorem canon_len_nonneg (l : List α) : 0 ≤ (canon J l).len := by simp

/-- The canonical record of a list satisfies `wf` when every element of the list satisfies the
    element fact `P`. -/
theorem canon_wfSeq {P : α → Prop} {l : List α} (h : ∀ x ∈ l, P x) : WfSeq P (canon J l) := by
  refine ⟨canon_len_nonneg J l, fun j ⟨h0, h1⟩ => ?_⟩
  rw [canon_elems_pos J h0 h1]
  exact h _ (List.getElem_mem _)

/-- Reading the canonical record of a list back gives the list. -/
theorem toList_canon (l : List α) : toList (canon J l) = l := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    rw [getElem_toList, canon_elems_pos J (by omega) (by simp at h1; omega)]
    simp

/-- Two lists with the same canonical record are equal. -/
private theorem canon_injective {l m : List α} (h : canon J l = canon J m) : l = m := by
  rw [← toList_canon J l, h, toList_canon]

/-- Canonical records are equal exactly when their lists are equal. -/
theorem canon_eq_iff (l m : List α) : canon J l = canon J m ↔ l = m :=
  ⟨canon_injective J, fun h => h ▸ rfl⟩

/-- Records of lengths that are not negative satisfy `extEq` exactly when they stand for the same
    list. -/
theorem extEq_iff {r q : SeqRec α} (hr : 0 ≤ r.len) (hq : 0 ≤ q.len) :
    extEq r q ↔ toList r = toList q := by
  unfold extEq toList
  constructor
  · rintro ⟨hl, he⟩
    rw [hl]
    refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.mp hk
    exact he k ⟨by omega, by omega⟩
  · intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_range] at hlen
    have hl : r.len = q.len := by omega
    refine ⟨hl, fun i ⟨h0, h1⟩ => ?_⟩
    have hk : i.toNat < r.len.toNat := by omega
    have hget := congrArg (fun l => l[i.toNat]?) h
    simp only [List.getElem?_map, List.getElem?_range hk,
      List.getElem?_range (show i.toNat < q.len.toNat by omega), Option.map_some,
      Option.some.injEq] at hget
    rwa [Int.toNat_of_nonneg h0] at hget

/-- Canonical records satisfy `extEq` exactly when their lists are equal. -/
theorem extEq_canon (l m : List α) : extEq (canon J l) (canon J m) ↔ l = m := by
  rw [extEq_iff (canon_len_nonneg J l) (canon_len_nonneg J m), toList_canon, toList_canon]

/-! ## The rewritten operations on canonical records -/

/-- Rewritten `length` gives the length of the list. -/
theorem length_canon (l : List α) : length (canon J l) = l.length := rfl

/-- Rewritten `empty` is the canonical record of the empty list. -/
theorem empty_canon : empty J = canon J ([] : List α) :=
  eq_canon J rfl (fun _ _ h => by simp at h; omega) (fun _ _ => rfl)

/-- Rewritten `build` gives the canonical record of `l ++ [v]`. -/
theorem build_canon (l : List α) (v : α) : build (canon J l) v = canon J (l ++ [v]) := by
  refine eq_canon J (by simp [build]) (fun i h0 h1 => ?_) (fun i h => ?_)
  · simp only [List.length_append, List.length_singleton] at h1
    simp only [build, store]
    split
    · rename_i hi
      simp only [canon_len] at hi
      subst hi
      simp
    · rename_i hi
      simp only [canon_len] at hi
      rw [canon_elems_pos J h0 (by omega), List.getElem_append_left (by omega)]
  · simp only [List.length_append, List.length_singleton] at h
    simp only [build, store]
    split
    · rename_i hi
      simp only [canon_len] at hi
      omega
    · exact canon_elems_neg J (by omega)

/-- `build` applied to the elements `xs` in turn, from the canonical record of `l`, gives the
    canonical record of `l ++ xs`. -/
private theorem foldl_build_canon (xs l : List α) :
    xs.foldl build (canon J l) = canon J (l ++ xs) := by
  induction xs generalizing l with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, build_canon, ih, List.append_assoc,
      List.singleton_append]

/-- A rewritten sequence literal, `build` applied from `empty` to its elements in turn, is the
    canonical record of the list of its elements. -/
theorem literal_canon (xs : List α) : xs.foldl build (empty J) = canon J xs := by
  rw [empty_canon, foldl_build_canon, List.nil_append]

/-- Rewritten `select` gives the element of the list at a position in range, whatever `oob`
    is. -/
theorem select_canon (oob : SeqRec α → Int → α) {l : List α} {i : Int} (h0 : 0 ≤ i)
    (h1 : i < l.length) : select oob (canon J l) i = l[i.toNat]'(by omega) := by
  rw [select, ite_eq_left (show 0 ≤ i ∧ i < (canon J l).len from ⟨h0, h1⟩)]
  exact canon_elems_pos J h0 h1

/-- With `oob` the constant `d`, rewritten `select` is Core's `select` on lists (`seqGetD`) with
    default `d`, at every position. -/
theorem select_canon_default (d : α) (l : List α) (i : Int) :
    select (fun _ _ => d) (canon J l) i = seqGetD d l i := by
  unfold seqGetD
  by_cases h : 0 ≤ i ∧ i < l.length
  · rw [select_canon J _ h.1 h.2, dite_eq_left ⟨h.1, by omega⟩]
  · rw [select, ite_eq_right (show ¬(0 ≤ i ∧ i < (canon J l).len) from h), dite_eq_right (by omega)]

/-- Rewritten `update` gives the canonical record of Core's `update` on lists (`seqUpdate`). -/
theorem update_canon (l : List α) (i : Int) (v : α) :
    update (canon J l) i v = canon J (seqUpdate l i v) := by
  simp only [update, seqUpdate]
  split
  · rename_i hi
    simp only [canon_len] at hi
    rw [ite_eq_left hi.1]
    refine eq_canon J (by simp) (fun j h0 h1 => ?_) (fun j h => ?_)
    · simp only [List.length_set] at h1
      simp only [store]
      split
      · rename_i hj
        subst hj
        simp
      · rename_i hj
        rw [canon_elems_pos J h0 h1, List.getElem_set_ne (by omega)]
    · simp only [List.length_set] at h
      simp only [store]
      rw [ite_eq_right (by omega), canon_elems_neg J h]
  · rename_i hi
    simp only [canon_len] at hi
    by_cases h0 : 0 ≤ i
    · rw [ite_eq_left h0, List.set_eq_of_length_le (by omega)]
    · rw [ite_eq_right h0]

/-- Rewritten `contains` holds exactly when `v` is an element of the list. -/
theorem contains_canon (l : List α) (v : α) : contains (canon J l) v ↔ v ∈ l := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, ⟨h0, h1⟩, h⟩
    rw [canon_elems_pos J h0 h1] at h
    exact ⟨i.toNat, by simp at h1; omega, h⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨k, ⟨by omega, by simp; omega⟩, ?_⟩
    rw [canon_elems_pos J (by omega) (by simp; omega)]
    simpa using h

/-- With elements put in by an injective `f` (as canonical records of nested lists are),
    rewritten `contains` holds exactly when `v` is an element of the list. -/
theorem contains_canon_map {β : Type u} {f : β → α} (hf : ∀ x y, f x = f y → x = y)
    (l : List β) (v : β) : contains (canon J (l.map f)) (f v) ↔ v ∈ l := by
  rw [contains_canon, List.mem_map]
  exact ⟨fun ⟨x, hx, h⟩ => hf x v h ▸ hx, fun h => ⟨v, h, rfl⟩⟩

/-- `append` gives the canonical record of `l ++ m`. -/
theorem append_canon (l m : List α) :
    append J (canon J l) (canon J m) = canon J (l ++ m) := by
  refine eq_canon J (by simp [append]) (fun i h0 h1 => ?_) (fun i h => ?_)
  · simp only [List.length_append] at h1
    simp only [append]
    split
    · rename_i hl
      simp only [canon_len] at hl
      rw [canon_elems_pos J h0 hl.2, List.getElem_append_left (by omega)]
    · rename_i hl
      simp only [canon_len] at hl
      split
      · rename_i hm
        simp only [canon_len] at hm
        simp only [canon_len]
        rw [canon_elems_pos J (by omega) (by omega), List.getElem_append_right (by omega)]
        congr 1; omega
      · rename_i hm
        simp only [canon_len] at hm
        omega
  · simp only [List.length_append] at h
    simp only [append]
    split
    · rename_i hl
      simp only [canon_len] at hl
      omega
    · split
      · rename_i hm
        simp only [canon_len] at hm
        omega
      · rfl

/-- `take` gives the canonical record of Core's `take` on lists (`seqTake`), for every `n`. -/
theorem take_canon (l : List α) (n : Int) :
    take J (canon J l) n = canon J (seqTake l n) := by
  rw [take, toList_canon]

/-- `drop` with default `d` gives the canonical record of Core's `drop` on lists (`seqDrop`) with
    default `d`, for every `n`. -/
theorem drop_canon (d : α) (l : List α) (n : Int) :
    drop J d (canon J l) n = canon J (seqDrop d l n) := by
  rw [drop, toList_canon]

/-! ## `append`, `take`, `drop` satisfy `opAxioms` -/

/-- `append` satisfies `AppendLen` and `AppendElems`, for all records: its length is the sum of
    the lengths, and its elements are those of `s`, then those of `t`, then junk. -/
theorem append_axioms : AppendLen (append J) ∧ AppendElems J (append J) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `take` satisfies `TakeLen` and `TakeElems`, for all records: its length is never negative,
    and when `0 <= n <= len(s)` it is `n` and its elements are those of `s` below `n`, then
    junk. -/
theorem take_axioms : TakeLen (take J) ∧ TakeElems J (take J) := by
  refine ⟨fun s n => ⟨by simp [take, seqTake], fun ⟨h0, h1⟩ => ?_⟩, fun s n i ⟨h0, h1⟩ => ?_⟩
  · simp only [take, seqTake, canon_len, List.length_take, length_toList]
    omega
  · by_cases hi : 0 ≤ i ∧ i < n
    · rw [ite_eq_left hi, take, seqTake, canon_elems_pos J hi.1 (by simp; omega),
        List.getElem_take, getElem_toList]
      congr 1; omega
    · rw [ite_eq_right hi, take, seqTake, canon_elems_neg J (by simp; omega)]

/-- `drop` satisfies `DropLen` and `DropElems`, for all records and every default `d`: its
    length is never negative, and when `0 <= n <= len(s)` it is `len(s) - n` and its elements
    are those of `s` from `n` on, then junk. -/
theorem drop_axioms (d : α) : DropLen (drop J d) ∧ DropElems J (drop J d) := by
  refine ⟨fun s n => ⟨by simp [drop, seqDrop], fun ⟨h0, h1⟩ => ?_⟩, fun s n i ⟨h0, h1⟩ => ?_⟩
  · simp only [drop, seqDrop, ite_eq_left h0, canon_len, List.length_drop, length_toList]
    omega
  · by_cases hi : 0 ≤ i ∧ i < s.len - n
    · rw [ite_eq_left hi, drop, seqDrop, ite_eq_left h0, canon_elems_pos J hi.1 (by simp; omega),
        List.getElem_drop, getElem_toList]
      congr 1; omega
    · rw [ite_eq_right hi, drop, seqDrop, ite_eq_left h0, canon_elems_neg J (by simp; omega)]

end Core.SeqRecordRewriteModel

end -- public section
