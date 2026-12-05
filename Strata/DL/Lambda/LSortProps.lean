/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LSort
import all Strata.DL.Lambda.LSort
import all Strata.DL.Lambda.LTy

/-! ## Properties of sorts

Induction on sorts (`LSort.ind`); `LSort_eqb` decides equality (`LSort_eqb_eq`,
`LSort_eqb_refl`), which gives the `DecidableEq LSort` instance; the type naming a sort has no
free type variables (`LSort.toMonoTy_freeVars`); and `LMonoTy.toSort?` inverts
`LSort.toMonoTy` (`LMonoTy.toSort?_toMonoTy`, with `LMonoTy.toSortList?_toMonoTy` on lists); and a
datatype sort is not canonical (`LSort.litCanonical_of_isDataSort`), and the type naming it is a
type constructor other than the built-in ones (`LSort.isDataSort_toMonoTy`).
-/

namespace Lambda

/-- Induction on sorts with the hypothesis on the arguments of a constructor stated by list
    membership. -/
public theorem LSort.ind (P : LSort → Prop)
    (htcons : ∀ name args, (∀ x, x ∈ args → P x) → P (.tcons name args))
    (hbitvec : ∀ n, P (.bitvec n)) : ∀ s, P s
  | .tcons name args => htcons name args (fun x _ => ind P htcons hbitvec x)
  | .bitvec n => hbitvec n

/-- Lists of sorts that `LSort_eqb` relates elementwise, when it decides equality of each
    element of the first list, are equal. -/
private theorem LSort_eqb_list_eq
    (ih : ∀ x ∈ a1, ∀ s2, LSort_eqb x s2 = true → x = s2)
    (heq : LSort_eqb.LSort_eqb_list a1 a2 = true) : a1 = a2 := by
  induction a1 generalizing a2 with
  | nil => cases a2 <;> simp_all [LSort_eqb.LSort_eqb_list]
  | cons h t iht =>
    cases a2 with
    | nil => simp [LSort_eqb.LSort_eqb_list] at heq
    | cons h2 t2 =>
      simp only [LSort_eqb.LSort_eqb_list, Bool.and_eq_true] at heq
      obtain ⟨hh, ht⟩ := heq
      congr 1
      · exact ih h (List.mem_cons_self ..) h2 hh
      · exact iht (fun x hx => ih x (List.mem_cons_of_mem _ hx)) ht

/-- `LSort_eqb` holds only of equal sorts. -/
public theorem LSort_eqb_eq {s1 s2} (heq: LSort_eqb s1 s2 = true) :
  s1 = s2 := by
  induction s1 using LSort.ind generalizing s2 with
  | htcons n1 a1 ih =>
    cases s2 with
    | bitvec => simp [LSort_eqb] at heq
    | tcons n2 a2 =>
      simp only [LSort_eqb, Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨hn, ha⟩ := heq
      subst_vars; congr 1
      exact LSort_eqb_list_eq ih ha
  | hbitvec n1 =>
    cases s2 with
    | tcons => simp [LSort_eqb] at heq
    | bitvec => simp only [LSort_eqb, beq_iff_eq] at heq; exact congrArg _ heq

/-- `LSort_eqb` holds of every sort and itself. -/
public theorem LSort_eqb_refl : ∀ a : LSort, LSort_eqb a a = true := by
  intro a; induction a using LSort.ind with
  | htcons n args ih =>
    simp only [LSort_eqb, BEq.rfl, Bool.true_and]
    induction args with
    | nil => simp [LSort_eqb.LSort_eqb_list]
    | cons x xs ihxs =>
      simp only [LSort_eqb.LSort_eqb_list, Bool.and_eq_true]
      exact ⟨ih x (List.mem_cons_self ..), ihxs (fun z hz => ih z (List.mem_cons_of_mem _ hz))⟩
  | hbitvec => simp [LSort_eqb]

/-- Decidable equality of sorts, by `LSort_eqb`. Equality tests on sorts (`==`) use it, through
    `instBEqOfDecidableEq`. -/
public instance : DecidableEq LSort := fun a b =>
  if h : LSort_eqb a b then isTrue (LSort_eqb_eq h)
  else isFalse (fun heq => h (heq ▸ LSort_eqb_refl a))

/-- The monomorphic type naming a sort has no free type variables. -/
public theorem LSort.toMonoTy_freeVars (s : LSort) : s.toMonoTy.freeVars = [] := by
  induction s using LSort.ind with
  | htcons name args ih =>
    simp only [LSort.toMonoTy, LMonoTy.freeVars]
    induction args with
    | nil => rfl
    | cons a as iha =>
      simp only [LSort.toMonoTy.map, LMonoTys.freeVars_of_cons, List.append_eq_nil_iff]
      exact ⟨ih a List.mem_cons_self, iha fun x hx => ih x (List.mem_cons_of_mem _ hx)⟩
  | hbitvec n => rfl

mutual
/-- `toSort?` inverts `LSort.toMonoTy`. -/
public theorem LMonoTy.toSort?_toMonoTy : ∀ {t : LMonoTy} {s : LSort},
    t.toSort? = some s → s.toMonoTy = t
  | .ftvar _, _, h => by simp [LMonoTy.toSort?] at h
  | .bitvec n, s, h => by
    simp only [LMonoTy.toSort?, Option.some.injEq] at h; subst h; rfl
  | .tcons name args, s, h => by
    simp only [LMonoTy.toSort?] at h
    obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LSort.toMonoTy, LMonoTy.tcons.injEq, true_and]
    exact LMonoTy.toSortList?_toMonoTy hss
/-- `toSort?.toSortList?` inverts `LSort.toMonoTy.map`. -/
public theorem LMonoTy.toSortList?_toMonoTy : ∀ {ts : List LMonoTy} {ss : List LSort},
    LMonoTy.toSort?.toSortList? ts = some ss → LSort.toMonoTy.map ss = ts
  | [], ss, h => by
    simp only [LMonoTy.toSort?.toSortList?, Option.some.injEq] at h; subst h; rfl
  | t :: ts, ss, h => by
    simp only [LMonoTy.toSort?.toSortList?] at h
    split at h
    · rename_i s ss' hs hss
      simp only [Option.some.injEq] at h; subst h
      simp only [LSort.toMonoTy.map, List.cons.injEq]
      exact ⟨LMonoTy.toSort?_toMonoTy hs, LMonoTy.toSortList?_toMonoTy hss⟩
    · cases h
end

mutual
/-- `toSort?` reads back the type naming a sort. -/
public theorem LSort.toMonoTy_toSort? : ∀ s : LSort, s.toMonoTy.toSort? = some s
  | .tcons name args => by
    simp only [LSort.toMonoTy, LMonoTy.toSort?, LSort.toMonoTy_toSortList? args, Option.map_some]
  | .bitvec _ => rfl
/-- `LSort.toMonoTy_toSort?` on lists. -/
public theorem LSort.toMonoTy_toSortList? : ∀ ss : List LSort,
    LMonoTy.toSort?.toSortList? (LSort.toMonoTy.map ss) = some ss
  | [] => rfl
  | s :: ss => by
    simp only [LSort.toMonoTy.map, LMonoTy.toSort?.toSortList?, LSort.toMonoTy_toSort? s,
      LSort.toMonoTy_toSortList? ss]
end

/-- A datatype sort (`LSort.isDataSort`) is not canonical (`LSort.litCanonical`). -/
public theorem LSort.litCanonical_of_isDataSort {s : LSort} (h : s.isDataSort = true) :
    s.litCanonical = false := by
  rcases s with ⟨n, _ | ⟨a, _ | _⟩⟩ | _ <;>
    simp_all [LSort.isDataSort, LSort.litCanonical] <;> grind

/-- The type naming a datatype sort (`LSort.isDataSort`) is a type constructor other than the
    built-in ones. -/
public theorem LSort.isDataSort_toMonoTy {s : LSort} (h : s.isDataSort = true) {n : String}
    {args : List LMonoTy} (he : s.toMonoTy = .tcons n args) :
    n ∉ ["bool", "int", "real", "string", "cpString", "u16String", "u8String", "u32String",
      "arrow", "Map", "Sequence"] := by
  cases s with
  | tcons n' _ =>
    simp only [LSort.toMonoTy, LMonoTy.tcons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    simpa [LSort.isDataSort] using h
  | bitvec => simp [LSort.toMonoTy] at he

public section

/-! ### Substituting sorts for opaque types -/

section
variable (σ : OpaqueTypeSubst)
variable {σ}

/-- A substitution that avoids built-in types maps no built-in name. -/
theorem OpaqueTypeSubst.AvoidsBuiltins.eq_none (h : σ.AvoidsBuiltins) {n : String}
    (hn : (LSort.tcons n []).isDataSort = false) : σ n = none := by
  cases hs : σ n with
  | none => rfl
  | some s => rw [h n s hs] at hn; cases hn

mutual
/-- Substitution commutes with reading a sort as a type. -/
theorem LSort.toMonoTy_substOpaque :
    ∀ s : LSort, (s.substOpaque σ).toMonoTy = s.toMonoTy.substOpaque σ
  | .tcons n [] => by
    cases h : σ n <;> simp [LSort.substOpaque, LMonoTy.substOpaque, LSort.toMonoTy,
      LSort.toMonoTy.map, h]
  | .tcons n (a :: as) => by
    simp only [LSort.substOpaque, LSort.toMonoTy, LSort.toMonoTy.map, LMonoTy.substOpaque]
    rw [LSort.toMonoTy_substOpaque_map (a :: as)]
    rfl
  | .bitvec n => rfl
/-- `LSort.toMonoTy_substOpaque` on lists. -/
theorem LSort.toMonoTy_substOpaque_map : ∀ ss : List LSort,
    LSort.toMonoTy.map (LSort.substOpaque.map σ ss) =
      LMonoTy.substOpaque.map σ (LSort.toMonoTy.map ss)
  | [] => rfl
  | s :: ss => by
    simp only [LSort.substOpaque.map, LSort.toMonoTy.map, LMonoTy.substOpaque.map,
      LSort.toMonoTy_substOpaque s, LSort.toMonoTy_substOpaque_map ss]
end

mutual
/-- Reading a substituted type as a sort gives the substituted sort. -/
theorem LMonoTy.toSort?_substOpaque :
    ∀ t : LMonoTy, (t.substOpaque σ).toSort? = t.toSort?.map (LSort.substOpaque σ)
  | .ftvar _ => rfl
  | .bitvec _ => rfl
  | .tcons n [] => by
    cases h : σ n with
    | none => simp [LMonoTy.substOpaque, h, LMonoTy.toSort?, LMonoTy.toSort?.toSortList?,
        LSort.substOpaque]
    | some s => simp [LMonoTy.substOpaque, h, LMonoTy.toSort?, LMonoTy.toSort?.toSortList?,
        LSort.substOpaque, LSort.toMonoTy_toSort?]
  | .tcons n (a :: as) => by
    simp only [LMonoTy.substOpaque, LMonoTy.toSort?]
    rw [LMonoTy.toSortList?_substOpaque (a :: as)]
    cases h : LMonoTy.toSort?.toSortList? (a :: as) with
    | none => rfl
    | some ss =>
      cases ss with
      | nil => have := LMonoTy.toSortList?_toMonoTy h; simp [LSort.toMonoTy.map] at this
      | cons s ss => rfl
/-- `LMonoTy.toSort?_substOpaque` on lists. -/
theorem LMonoTy.toSortList?_substOpaque : ∀ ts : List LMonoTy,
    LMonoTy.toSort?.toSortList? (LMonoTy.substOpaque.map σ ts) =
      (LMonoTy.toSort?.toSortList? ts).map (LSort.substOpaque.map σ)
  | [] => rfl
  | t :: ts => by
    simp only [LMonoTy.substOpaque.map, LMonoTy.toSort?.toSortList?, LMonoTy.toSort?_substOpaque t,
      LMonoTy.toSortList?_substOpaque ts]
    cases t.toSort? <;> cases LMonoTy.toSort?.toSortList? ts <;> rfl
end

/-- Substitution distributes over the arrow type of a signature. -/
theorem LMonoTy.mkArrow'_substOpaque (ret : LMonoTy) :
    ∀ ins : List LMonoTy, (LMonoTy.mkArrow' ret ins).substOpaque σ =
      LMonoTy.mkArrow' (ret.substOpaque σ) (ins.map (LMonoTy.substOpaque σ))
  | [] => rfl
  | t :: ts => by
    simp only [LMonoTy.mkArrow', LMonoTy.arrow, List.map_cons, LMonoTy.substOpaque,
      LMonoTy.substOpaque.map, LMonoTy.mkArrow'_substOpaque ret ts]

/-- `LMonoTy.substOpaque.map` is `List.map`. -/
theorem LMonoTy.substOpaque_map_eq :
    ∀ ts : List LMonoTy, LMonoTy.substOpaque.map σ ts = ts.map (LMonoTy.substOpaque σ)
  | [] => rfl
  | t :: ts => by simp [LMonoTy.substOpaque.map, LMonoTy.substOpaque_map_eq ts]

/-- A type constructor with arguments that `substOpaque σ` leaves alone has arguments it leaves
    alone. -/
theorem LMonoTy.substOpaque_args_fixed {n : String} {a : LMonoTy} {as : List LMonoTy}
    (h : (LMonoTy.tcons n (a :: as)).substOpaque σ = .tcons n (a :: as)) :
    ∀ t ∈ a :: as, t.substOpaque σ = t := by
  simp only [LMonoTy.substOpaque, LMonoTy.tcons.injEq, true_and] at h
  rw [LMonoTy.substOpaque_map_eq] at h
  intro t ht
  exact List.map_eq_map_iff.mp (h.trans (List.map_id _).symm) t ht

end

section
variable (σ : OpaqueTypeSubst)
variable {σ}
variable {p : String → Bool}

/-- A substitution that maps no name satisfying `p` maps each such name to nothing. -/
theorem OpaqueTypeSubst.none_of_allTyNames (hp : ∀ n s, σ n = some s → p n = false) {n : String}
    (h : p n = true) : σ n = none := by
  cases hs : σ n with
  | none => rfl
  | some s => rw [hp n s hs] at h; cases h

mutual
/-- `σ` leaves alone a type all of whose type constructor names satisfy `p`, when it maps no
    name satisfying `p`. -/
theorem LMonoTy.substOpaque_eq_self_of_allTyNames
    (hp : ∀ n s, σ n = some s → p n = false) :
    ∀ τ : LMonoTy, τ.allTyNames p = true → τ.substOpaque σ = τ
  | .ftvar _, _ => rfl
  | .bitvec _, _ => rfl
  | .tcons n [], h => by
    simp only [LMonoTy.allTyNames, LMonoTy.allTyNames.map, Bool.and_true] at h
    simp [LMonoTy.substOpaque, OpaqueTypeSubst.none_of_allTyNames hp h]
  | .tcons n (a :: as), h => by
    simp only [LMonoTy.allTyNames, Bool.and_eq_true] at h
    simp only [LMonoTy.substOpaque, LMonoTy.tcons.injEq, true_and]
    exact LMonoTy.substOpaque_map_eq_self_of_allTyNames hp (a :: as) h.2
/-- `LMonoTy.substOpaque_eq_self_of_allTyNames` on lists. -/
theorem LMonoTy.substOpaque_map_eq_self_of_allTyNames
    (hp : ∀ n s, σ n = some s → p n = false) :
    ∀ ts : List LMonoTy, LMonoTy.allTyNames.map p ts = true → LMonoTy.substOpaque.map σ ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [LMonoTy.allTyNames.map, Bool.and_eq_true] at h
    simp only [LMonoTy.substOpaque.map, List.cons.injEq]
    exact ⟨LMonoTy.substOpaque_eq_self_of_allTyNames hp t h.1,
      LMonoTy.substOpaque_map_eq_self_of_allTyNames hp ts h.2⟩
end

mutual
/-- `σ` leaves alone a sort all of whose type constructor names satisfy `p`, when it maps no
    name satisfying `p`. -/
theorem LSort.substOpaque_eq_self_of_allTyNames
    (hp : ∀ n s, σ n = some s → p n = false) :
    ∀ s : LSort, s.allTyNames p = true → s.substOpaque σ = s
  | .bitvec _, _ => rfl
  | .tcons n [], h => by
    simp only [LSort.allTyNames, LSort.allTyNames.map, Bool.and_true] at h
    simp [LSort.substOpaque, OpaqueTypeSubst.none_of_allTyNames hp h]
  | .tcons n (a :: as), h => by
    simp only [LSort.allTyNames, Bool.and_eq_true] at h
    simp only [LSort.substOpaque, LSort.tcons.injEq, true_and]
    exact LSort.substOpaque_map_eq_self_of_allTyNames hp (a :: as) h.2
/-- `LSort.substOpaque_eq_self_of_allTyNames` on lists. -/
theorem LSort.substOpaque_map_eq_self_of_allTyNames
    (hp : ∀ n s, σ n = some s → p n = false) :
    ∀ ss : List LSort, LSort.allTyNames.map p ss = true → LSort.substOpaque.map σ ss = ss
  | [], _ => rfl
  | t :: ts, h => by
    simp only [LSort.allTyNames.map, Bool.and_eq_true] at h
    simp only [LSort.substOpaque.map, List.cons.injEq]
    exact ⟨LSort.substOpaque_eq_self_of_allTyNames hp t h.1,
      LSort.substOpaque_map_eq_self_of_allTyNames hp ts h.2⟩
end

end

end -- public section

end Lambda
