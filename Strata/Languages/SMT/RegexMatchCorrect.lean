/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.SMT.RegexMatchLang
import all Strata.Languages.SMT.RegexMatch
import Strata.Languages.SMT.RegexMatchProps
import all Strata.Languages.SMT.RegexMatchLang
import all Strata.DL.Util.SmtStr

/-! # The SMT-LIB regex matcher is correct

`matches? r s = some b` gives `b = true` exactly when `s` is in the language of `r`
(`matches?_sound`). The proof reads languages on code-point lists (`Re.L`), where
`Re.den r s` is `Re.L r s.cps` (`den_iff_L`); there the derivative by `c` has the language
of the words that `c` starts in `r`'s language (`L_derivNullable`), and `nullable` says
whether the empty word is in it (`nullable_iff`). The smart constructors keep the language
(`L_mkCat`, `L_mkUnion`, `L_mkInter`).
-/

public section

namespace Strata.SMT.Regex.Re

/-! ## Languages of code-point lists -/

/-- `k` repetitions of a language of lists. -/
@[expose] def lpow (A : List Nat → Prop) : Nat → List Nat → Prop
  | 0 => fun l => l = []
  | k + 1 => fun l => ∃ u v, l = u ++ v ∧ A u ∧ lpow A k v

/-- The language of `r` on code-point lists. -/
@[expose] def L : Re → List Nat → Prop
  | .none => fun _ => False
  | .all => fun _ => True
  | .allChar => fun l => ∃ c, l = [c]
  | .str t => fun l => l = t
  | .range lo hi => fun l => ∃ c, l = [c] ∧ lo ≤ c ∧ c ≤ hi
  | .cat a b => fun l => ∃ u v, l = u ++ v ∧ L a u ∧ L b v
  | .union a b => fun l => L a l ∨ L b l
  | .inter a b => fun l => L a l ∧ L b l
  | .star a => fun l => ∃ k, lpow (L a) k l
  | .comp a => fun l => ¬ L a l
  | .loop a lo hi => fun l => ∃ k, lo ≤ k ∧ k ≤ hi ∧ lpow (L a) k l

/-! ## `den` is `L` on the code points -/

/-- If `u ++ v` is in the alphabet, so is `u`. -/
private theorem wf_left {u v : List Nat} (h : (u ++ v).all (· < SmtStr.bound) = true) :
    u.all (· < SmtStr.bound) = true := by
  simp only [List.all_append, Bool.and_eq_true] at h; exact h.1

/-- If `u ++ v` is in the alphabet, so is `v`. -/
private theorem wf_right {u v : List Nat} (h : (u ++ v).all (· < SmtStr.bound) = true) :
    v.all (· < SmtStr.bound) = true := by
  simp only [List.all_append, Bool.and_eq_true] at h; exact h.2

/-- `Lang.pow` is `lpow` on the code points, for a language read on them. -/
private theorem pow_iff {A : Lang} {B : List Nat → Prop} (hAB : ∀ s : SmtStr, A s ↔ B s.cps) :
    ∀ (k : Nat) (s : SmtStr), Lang.pow A k s ↔ lpow B k s.cps
  | 0, s => by simp only [Lang.pow, Lang.str, lpow]
  | k + 1, s => by
    simp only [Lang.pow, Lang.cat, lpow]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      exact ⟨u.cps, v.cps, SmtStr.append_cps u v, (hAB u).mp hu, (pow_iff hAB k v).mp hv⟩
    · rintro ⟨u, v, he, hu, hv⟩
      have hw := s.wf
      rw [he] at hw
      refine ⟨SmtStr.ofCps u (wf_left hw), SmtStr.ofCps v (wf_right hw),
        SmtStr.ext (by simp [he]), (hAB _).mpr (by rwa [SmtStr.cps_ofCps]),
        (pow_iff hAB k (SmtStr.ofCps v (wf_right hw))).mpr (by rwa [SmtStr.cps_ofCps])⟩

/-- `Lang.Star A` is the union of the powers of `A`. -/
private theorem star_iff_pow {A : Lang} (s : SmtStr) : Lang.Star A s ↔ ∃ k, Lang.pow A k s := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0, rfl⟩
    | cons hu _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, _, rfl, hu, hk⟩
  · rintro ⟨k, hk⟩
    induction k generalizing s with
    | zero =>
      have : s = SmtStr.empty := SmtStr.ext (by rw [hk, SmtStr.cps_empty])
      subst this; exact .nil
    | succ k ih =>
      obtain ⟨u, v, rfl, hu, hv⟩ := hk
      exact .cons hu (ih v hv)

/-- **The language of `r` is `L r` read on the code points.** -/
theorem den_iff_L : ∀ (r : Re) (s : SmtStr), r.den s ↔ L r s.cps
  | .none, _ | .all, _ => Iff.rfl
  | .allChar, s => by
    simp only [den, Lang.allChar, L, SmtStr.length_eq]
    constructor
    · intro h
      match hs : s.cps, h with
      | [c], _ => exact ⟨c, rfl⟩
    · rintro ⟨c, hc⟩; rw [hc]; rfl
  | .str t, _ | .range lo hi, _ => Iff.rfl
  | .cat a b, s => by
    simp only [den, Lang.cat, L]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      exact ⟨u.cps, v.cps, SmtStr.append_cps u v, (den_iff_L a u).mp hu, (den_iff_L b v).mp hv⟩
    · rintro ⟨u, v, he, hu, hv⟩
      have hw := s.wf
      rw [he] at hw
      exact ⟨SmtStr.ofCps u (wf_left hw), SmtStr.ofCps v (wf_right hw),
        SmtStr.ext (by simp [he]), (den_iff_L a _).mpr (by rwa [SmtStr.cps_ofCps]),
        (den_iff_L b (SmtStr.ofCps v (wf_right hw))).mpr (by rwa [SmtStr.cps_ofCps])⟩
  | .union a b, s => by
    simp only [den, Lang.union, L]; rw [den_iff_L a s, den_iff_L b s]
  | .inter a b, s => by
    simp only [den, Lang.inter, L]; rw [den_iff_L a s, den_iff_L b s]
  | .star a, s => by
    simp only [den, Lang.star, L]
    rw [star_iff_pow]
    exact exists_congr fun k => pow_iff (den_iff_L a) k s
  | .comp a, s => by
    simp only [den, Lang.comp, L]; rw [den_iff_L a s]
  | .loop a lo hi, s => by
    simp only [den, Lang.loop, L]
    exact exists_congr fun k => and_congr Iff.rfl (and_congr Iff.rfl (pow_iff (den_iff_L a) k s))

/-! ## The empty word -/

/-- With the empty word in `A`, `k` repetitions of it hold the empty word. -/
private theorem lpow_nil {A : List Nat → Prop} (hA : A []) : ∀ k, lpow A k []
  | 0 => rfl
  | k + 1 => ⟨[], [], rfl, hA, lpow_nil hA k⟩

/-- Only the empty word repeats to the empty word. -/
private theorem lpow_nil_inv {A : List Nat → Prop} : ∀ {k}, lpow A k [] → k = 0 ∨ A []
  | 0, _ => .inl rfl
  | _ + 1, ⟨u, v, he, hu, _⟩ => by
    have : u = [] := (List.append_eq_nil_iff.mp he.symm).1
    subst this; exact .inr hu

/-- **`nullable` decides the empty word.** -/
theorem nullable_iff : ∀ r : Re, r.nullable = true ↔ L r []
  | .none => by simp [nullable, L]
  | .all => by simp [nullable, L]
  | .allChar => by simp [nullable, L]
  | .str t => by simp only [nullable, L, List.isEmpty_iff]; exact eq_comm
  | .range lo hi => by simp [nullable, L]
  | .cat a b => by
    simp only [nullable, L, Bool.and_eq_true]
    rw [nullable_iff a, nullable_iff b]
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨[], [], rfl, ha, hb⟩
    · rintro ⟨u, v, he, hu, hv⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
      exact ⟨hu, hv⟩
  | .union a b => by simp only [nullable, L, Bool.or_eq_true]; rw [nullable_iff a, nullable_iff b]
  | .inter a b => by
    simp only [nullable, L, Bool.and_eq_true]; rw [nullable_iff a, nullable_iff b]
  | .star a => by simp only [nullable, L, true_iff]; exact ⟨0, rfl⟩
  | .comp a => by simp only [nullable, L, Bool.not_eq_true']; rw [← nullable_iff a]; simp
  | .loop a lo hi => by
    simp only [nullable, L, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    rw [nullable_iff a]
    constructor
    · rintro ⟨hle, h0 | ha⟩
      · subst h0; exact ⟨0, Nat.le_refl _, hle, rfl⟩
      · exact ⟨lo, Nat.le_refl _, hle, lpow_nil ha lo⟩
    · rintro ⟨k, hlo, hhi, hk⟩
      refine ⟨Nat.le_trans hlo hhi, ?_⟩
      rcases lpow_nil_inv hk with rfl | ha
      · exact .inl (Nat.le_zero.mp hlo)
      · exact .inr ha

/-! ## The smart constructors keep the language -/

/-- `mkCat` has the language of `cat`. -/
theorem L_mkCat (a b : Re) (l : List Nat) : L (mkCat a b) l ↔ L (.cat a b) l := by
  unfold mkCat
  split
  · simp [L]
  · simp [L]
  · rename_i b' _
    simp only [L]
    constructor
    · intro h; exact ⟨[], l, rfl, rfl, h⟩
    · rintro ⟨u, v, rfl, rfl, hv⟩; exact hv
  · simp only [L]
    constructor
    · intro h; exact ⟨l, [], (List.append_nil l).symm, h, rfl⟩
    · rintro ⟨u, v, rfl, hu, rfl⟩; simpa using hu
  · rfl

/-- `mkInter` has the language of `inter`. -/
theorem L_mkInter (a b : Re) (l : List Nat) : L (mkInter a b) l ↔ L (.inter a b) l := by
  unfold mkInter
  split
  · simp [L]
  · simp [L]
  · rfl

/-- A word is in `r`'s language exactly when it is in the language of one of `r`'s
    alternatives (`alts`). -/
private theorem L_alts : ∀ (r : Re) (l : List Nat), L r l ↔ ∃ x ∈ r.alts, L x l
  | .union a b, l => by
    simp only [alts, List.mem_append, L]
    rw [L_alts a l, L_alts b l]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
      · exact ⟨x, .inl hx, h⟩
      · exact ⟨x, .inr hx, h⟩
    · rintro ⟨x, hx | hx, h⟩
      · exact .inl ⟨x, hx, h⟩
      · exact .inr ⟨x, hx, h⟩
  | .none, l | .all, l | .allChar, l | .str _, l | .range .., l | .cat .., l | .inter .., l
  | .star _, l | .comp _, l | .loop .., l => by simp [alts]

/-- The language of `ofAlts rs` is the union of the languages of `rs`. -/
private theorem L_ofAlts : ∀ (rs : List Re) (l : List Nat), L (ofAlts rs) l ↔ ∃ x ∈ rs, L x l
  | [], l => by simp [ofAlts, L]
  | [a], l => by simp [ofAlts]
  | a :: b :: rs, l => by
    simp only [ofAlts, L]
    rw [L_ofAlts (b :: rs) l]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- Dropping adjacent duplicates keeps exactly the same members. -/
private theorem mem_dedupAdjacent : ∀ (rs : List Re) (x : Re), x ∈ dedupAdjacent rs ↔ x ∈ rs
  | a :: b :: rest, x => by
    unfold dedupAdjacent
    split
    · rename_i h
      subst h
      rw [mem_dedupAdjacent (a :: rest) x]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl h
        · exact .inl h
        · exact .inr h
    · rw [List.mem_cons, mem_dedupAdjacent (b :: rest) x]
      simp only [List.mem_cons]
  | [], x | [_], x => by unfold dedupAdjacent; rfl

/-- `mkUnion` has the language of `union`: sorting, removing repeats and `none`, and the `all`
    cut keep the alternatives' union. -/
theorem L_mkUnion (a b : Re) (l : List Nat) : L (mkUnion a b) l ↔ L (.union a b) l := by
  unfold mkUnion
  split
  · rfl
  · dsimp only
    have hu : L (.union a b) l ↔ ∃ x ∈ (a.alts ++ b.alts).filter (· != .none), L x l := by
      simp only [L]
      rw [L_alts a l, L_alts b l]
      constructor
      · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩) <;>
        refine ⟨x, List.mem_filter.mpr
          ⟨List.mem_append.mpr (by first | exact .inl hx | exact .inr hx), ?_⟩, h⟩ <;>
        (cases x <;> first | rfl | simp [L] at h)
      · rintro ⟨x, hx, h⟩
        obtain ⟨hx, -⟩ := List.mem_filter.mp hx
        rcases List.mem_append.mp hx with hx | hx
        · exact .inl ⟨x, hx, h⟩
        · exact .inr ⟨x, hx, h⟩
    rw [hu]
    split
    · rename_i hall
      simp only [L, true_iff]
      exact ⟨.all, List.contains_iff_mem.mp hall, trivial⟩
    · rw [L_ofAlts]
      constructor
      · rintro ⟨x, hx, h⟩
        rw [mem_dedupAdjacent, (List.mergeSort_perm _ _).mem_iff] at hx
        exact ⟨x, hx, h⟩
      · rintro ⟨x, hx, h⟩
        refine ⟨x, ?_, h⟩
        rw [mem_dedupAdjacent, (List.mergeSort_perm _ _).mem_iff]
        exact hx

/-! ## The derivative -/

/-- With the empty word in `A`, fewer repetitions are contained in more. -/
private theorem lpow_mono {A : List Nat → Prop} (hA : A []) :
    ∀ {j k : Nat} {l : List Nat}, j ≤ k → lpow A j l → lpow A k l
  | j, 0, l, hjk, h => by rw [Nat.le_zero.mp hjk] at h; exact h
  | 0, k + 1, l, _, h => ⟨[], l, rfl, hA, lpow_mono hA (Nat.zero_le k) h⟩
  | j + 1, k + 1, l, hjk, ⟨u, v, he, hu, hv⟩ =>
    ⟨u, v, he, hu, lpow_mono hA (Nat.le_of_succ_le_succ hjk) hv⟩

/-- A word `c :: l` among `k` repetitions of `A` is a word `c :: u` of `A` followed by at most
    `k - 1` repetitions, when `A` holds the empty word (and exactly `k - 1` otherwise). -/
private theorem lpow_cons {A : List Nat → Prop} {c : Nat} :
    ∀ {k : Nat} {l : List Nat}, lpow A k (c :: l) →
      ∃ j u v, j + 1 ≤ k ∧ l = u ++ v ∧ A (c :: u) ∧ lpow A j v ∧ (¬ A [] → j + 1 = k)
  | 0, _, h => by cases h
  | k + 1, l, ⟨u, v, he, hu, hv⟩ => by
    cases u with
    | nil =>
      simp only [List.nil_append] at he
      subst he
      obtain ⟨j, u', v', hj, rfl, h1, h2, -⟩ := lpow_cons hv
      exact ⟨j, u', v', Nat.le_succ_of_le hj, rfl, h1, h2, fun hn => absurd hu hn⟩
    | cons d u =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨k, u, v, Nat.le_refl _, rfl, hu, hv, fun _ => rfl⟩

/-- **The derivative by `c` has the language of the words `c` starts in `r`'s.** -/
theorem L_derivNullable (c : Nat) : ∀ (r : Re) (l : List Nat),
    L (r.derivNullable c).1 l ↔ L r (c :: l)
  | .none, l => by simp [derivNullable, L]
  | .all, l => by simp [derivNullable, L]
  | .allChar, l => by simp [derivNullable, L]
  | .str [], l => by simp [derivNullable, L]
  | .str (d :: s), l => by
    simp only [derivNullable, L, List.cons.injEq]
    split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp [L]
    · rename_i h; simp only [beq_iff_eq] at h; simp only [L]
      exact iff_of_false (fun he => by cases he) (fun ⟨he, _⟩ => h he)
  | .range lo hi, l => by
    simp only [derivNullable]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [L, List.cons.injEq]
      constructor
      · rintro rfl; exact ⟨c, ⟨rfl, rfl⟩, h⟩
      · rintro ⟨_, ⟨rfl, rfl⟩, _⟩; rfl
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [L, List.cons.injEq, false_iff]
      rintro ⟨_, ⟨rfl, rfl⟩, h1, h2⟩; exact h ⟨h1, h2⟩
  | .cat a b, l => by
    simp only [derivNullable, derivNullable_snd]
    have ha := L_derivNullable c a
    have hb := L_derivNullable c b
    have hleft : L (mkCat (a.derivNullable c).1 b) l ↔
        ∃ u v, l = u ++ v ∧ L a (c :: u) ∧ L b v := by
      rw [L_mkCat]; simp only [L]
      exact exists_congr fun u => exists_congr fun v => and_congr Iff.rfl (and_congr (ha u) Iff.rfl)
    have hcat : L (.cat a b) (c :: l) ↔ (∃ u v, l = u ++ v ∧ L a (c :: u) ∧ L b v) ∨
        (L a [] ∧ L b (c :: l)) := by
      simp only [L]
      constructor
      · rintro ⟨u, v, he, hu, hv⟩
        cases u with
        | nil => simp only [List.nil_append] at he; subst he; exact .inr ⟨hu, hv⟩
        | cons d u =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .inl ⟨u, v, rfl, hu, hv⟩
      · rintro (⟨u, v, rfl, hu, hv⟩ | ⟨hu, hv⟩)
        · exact ⟨c :: u, v, rfl, hu, hv⟩
        · exact ⟨[], c :: l, rfl, hu, hv⟩
    rw [hcat]
    split
    · rename_i hn
      rw [L_mkUnion]; simp only [L]
      rw [hleft, hb l, ← nullable_iff a, hn]
      simp
    · rename_i hn
      rw [hleft, ← nullable_iff a]
      simp [hn]
  | .union a b, l => by
    simp only [derivNullable]
    rw [L_mkUnion]; simp only [L]
    rw [L_derivNullable c a l, L_derivNullable c b l]
  | .inter a b, l => by
    simp only [derivNullable]
    rw [L_mkInter]; simp only [L]
    rw [L_derivNullable c a l, L_derivNullable c b l]
  | .star a, l => by
    simp only [derivNullable]
    rw [L_mkCat]; simp only [L]
    have ha := L_derivNullable c a
    constructor
    · rintro ⟨u, v, rfl, hu, k, hk⟩
      exact ⟨k + 1, c :: u, v, rfl, (ha u).mp hu, hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨j, u, v, -, rfl, hu, hv, -⟩ := lpow_cons hk
      exact ⟨u, v, rfl, (ha u).mpr hu, j, hv⟩
  | .comp a, l => by
    simp only [derivNullable, L]
    rw [L_derivNullable c a l]
  | .loop a lo hi, l => by
    simp only [derivNullable]
    have ha := L_derivNullable c a
    split
    · rename_i h
      simp only [L, false_iff]
      rintro ⟨k, hlo, hhi, hk⟩
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with h | h
      · subst h; rw [Nat.le_zero.mp hhi] at hk; cases hk
      · omega
    · rename_i h
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt] at h
      rw [L_mkCat]; simp only [L]
      constructor
      · rintro ⟨u, v, rfl, hu, k, hlo, hhi, hk⟩
        exact ⟨k + 1, by omega, by omega, c :: u, v, rfl, (ha u).mp hu, hk⟩
      · rintro ⟨k, hlo, hhi, hk⟩
        obtain ⟨j, u, v, hj, rfl, hu, hv, hex⟩ := lpow_cons hk
        by_cases hn : L a []
        · exact ⟨u, v, rfl, (ha u).mpr hu, max j (lo - 1), by omega, by omega,
            lpow_mono hn (Nat.le_max_left _ _) hv⟩
        · have := hex hn
          exact ⟨u, v, rfl, (ha u).mpr hu, j, by omega, by omega, hv⟩

/-! ## The matcher -/

/-- The fold of `matches?` from `some r`: when it returns `some r'`, `r'` is the derivative of
    `r` by the code points in turn. -/
private theorem fold_some (step : Option Re → Nat → Option Re)
    (hstep : ∀ r c r', step (some r) c = some r' → r' = (r.derivNullable c).1)
    (hnone : ∀ c, step Option.none c = Option.none) :
    ∀ (cs : List Nat) (r r' : Re), cs.foldl step (some r) = some r' →
      ∀ l, L r' l ↔ L r (cs ++ l)
  | [], r, r', h, l => by cases h; rfl
  | c :: cs, r, r', h, l => by
    simp only [List.foldl_cons] at h
    cases hs : step (some r) c with
    | none =>
      rw [hs] at h
      have hn : ∀ ds : List Nat, ds.foldl step Option.none = Option.none := fun ds => by
        induction ds with
        | nil => rfl
        | cons d ds ih => simp only [List.foldl_cons, hnone]; exact ih
      rw [hn] at h; cases h
    | some r1 =>
      rw [hs] at h
      rw [fold_some step hstep hnone cs r1 r' h l, hstep r c r1 hs, L_derivNullable]
      rfl

/-- **The matcher is sound**: an answer is whether `s` is in the language of `r`. -/
theorem matches?_sound {r : Re} {s : SmtStr} {b : Bool} (h : matches? r s = some b) :
    b = true ↔ r.den s := by
  unfold matches? at h
  simp only [Str.StrOf.foldl_eq] at h
  split at h
  · cases h
  · rw [den_iff_L]
    obtain ⟨r', hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfold := fold_some _ (fun r c r' hs => by
        simp only [Option.bind_some] at hs
        split at hs
        · exact (Option.some.inj hs).symm
        · cases hs) (fun _ => rfl) s.cps r r' hf []
    rw [List.append_nil] at hfold
    rw [nullable_iff, hfold]

end Strata.SMT.Regex.Re

end
