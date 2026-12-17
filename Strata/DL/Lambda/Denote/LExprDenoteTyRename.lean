/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import Strata.DL.Lambda.LExprWFProps

/-!
## Renaming a type constructor and denotation

A *signature renaming* reads a sort `a` (the type constructor `a` without arguments) as the sort
`b`, and each operator name `n` as `on n`. This file proves that denotation commutes with it:
an expression denotes under the interpretation of `a` and of the operators pulled back along the
renaming (`pullTc`, a pulled-back operator interpretation) what its renaming (`LExpr.renSig`)
denotes under the original interpretation.

- `LSort.renCon`, `LMonoTy.renCon`, `LConst.renCon`, `LExpr.renSig`: the renaming of sorts,
  types, constants and expressions.
- `pullTc`: the interpretation of type constructors pulled back along the renaming of sorts.
- `sortDenote_pullTc`: a sort denotes under `pullTc` what its renaming denotes.
-/

namespace Lambda

public section

/-! ### Renaming sorts and types -/

/-- The sort `s` with the sort `a` read as `b`: every type constructor `a` without arguments
becomes `b`. -/
@[expose] def LSort.renCon (a b : String) : LSort → LSort
  | .tcons n args => .tcons (if args = [] ∧ n = a then b else n) (map args)
  | .bitvec n => .bitvec n
where
  map : List LSort → List LSort
  | [] => []
  | s :: ss => renCon a b s :: map ss

/-- The type `t` with the type `a` read as `b`: every type constructor `a` without arguments
becomes `b`. -/
@[expose] def LMonoTy.renCon (a b : String) : LMonoTy → LMonoTy
  | .tcons n args => .tcons (if args = [] ∧ n = a then b else n) (map args)
  | .bitvec n => .bitvec n
  | .ftvar x => .ftvar x
where
  map : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => renCon a b t :: map ts

/-- The renaming of a list of sorts is the list of the renamings. -/
theorem LSort.renCon.map_eq (a b : String) (ss : List LSort) :
    LSort.renCon.map a b ss = ss.map (LSort.renCon a b) := by
  induction ss <;> simp_all [LSort.renCon.map]

/-- The renaming of a list of types is the list of the renamings. -/
theorem LMonoTy.renCon.map_eq (a b : String) (ts : List LMonoTy) :
    LMonoTy.renCon.map a b ts = ts.map (LMonoTy.renCon a b) := by
  induction ts <;> simp_all [LMonoTy.renCon.map]

/-- The type constructor names that `SortDenote` reads as Lean types, and that are no datatype
sorts (`LSort.isDataSort`). -/
@[expose] def reservedSortNames : List String :=
  ["bool", "int", "real", "string", "cpString", "u16String", "u8String", "u32String", "arrow",
    "Map", "Sequence"]

/-- The interpretation of type constructors `tc` pulled back along the renaming of the sort `a`
to `b`: a type constructor applied to sorts denotes what its renaming denotes under `tc`. -/
@[expose] def pullTc (a b : String) (tc : TyConstrInterp) : TyConstrInterp :=
  fun n args => SortDenote tc ((LSort.tcons n args).renCon a b)

/-- **A sort denotes under the pulled-back interpretation what its renaming denotes.** The sort
`a` must not be one that `SortDenote` reads as a Lean type. -/
theorem sortDenote_pullTc {a b : String} (ha : a ∉ reservedSortNames) (tc : TyConstrInterp) :
    ∀ s, SortDenote (pullTc a b tc) s = SortDenote tc (s.renCon a b) := by
  intro s
  induction s using LSort.ind with
  | hbitvec n => rfl
  | htcons n args ih =>
    simp only [reservedSortNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [SortDenote.eq_def]
    split
    all_goals rename_i heq; cases heq
    case h_13 => rfl
    all_goals simp only [LSort.renCon, LSort.renCon.map, List.cons_ne_nil, false_and,
      ite_false, true_and]
    case h_10 | h_11 =>
      rw [ih _ (.head _), ih _ (.tail _ (.head _))]
      rfl
    case h_12 =>
      rw [ih _ (.head _)]
      rfl
    all_goals split <;> first | rfl | grind

/-- `t` mentions the type `b`: the type constructor `b` without arguments. -/
@[expose] def LMonoTy.hasCon (b : String) : LMonoTy → Bool
  | .tcons n args => (args.isEmpty && n == b) || list args
  | .bitvec _ | .ftvar _ => false
where
  list : List LMonoTy → Bool
  | [] => false
  | t :: ts => hasCon b t || list ts

/-- `hasCon` of a list is whether some type of the list mentions `b`. -/
theorem LMonoTy.hasCon.list_eq (b : String) (ts : List LMonoTy) :
    LMonoTy.hasCon.list b ts = ts.any (LMonoTy.hasCon b) := by
  induction ts <;> simp_all [LMonoTy.hasCon.list]

/-- A type renamed mentions `b` when the renaming of `a` gave it `b`, or it did already. -/
theorem LMonoTy.renCon_tcons (a b n : String) (args : List LMonoTy) :
    (LMonoTy.tcons n args).renCon a b =
      .tcons (if args = [] ∧ n = a then b else n) (args.map (LMonoTy.renCon a b)) := by
  simp [LMonoTy.renCon, LMonoTy.renCon.map_eq]

/-- Two lists whose images are equal are equal, when the map is injective on their elements. -/
private theorem list_eq_of_map_eq {α β : Type} {f : α → β} {p : α → Prop} :
    ∀ {l l' : List α}, (∀ x ∈ l, ∀ y, p x → p y → f x = f y → x = y) → (∀ x ∈ l, p x) →
      (∀ y ∈ l', p y) → l.map f = l'.map f → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, y :: ys, hi, hp, hp', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hi x (.head _) y (hp x (.head _)) (hp' y (.head _)) h.1,
      list_eq_of_map_eq (fun x hx => hi x (.tail _ hx)) (fun x hx => hp x (.tail _ hx))
        (fun y hy => hp' y (.tail _ hy)) h.2]

/-- **The renaming is injective on the types that do not mention `b`.** -/
theorem LMonoTy.renCon_inj {a b : String} :
    ∀ {x y : LMonoTy}, x.hasCon b = false → y.hasCon b = false →
      x.renCon a b = y.renCon a b → x = y := by
  intro x
  induction x with
  | ftvar => intro y _ _ h; cases y <;> simp_all [LMonoTy.renCon]
  | bitvec => intro y _ _ h; cases y <;> simp_all [LMonoTy.renCon]
  | tcons n args ih =>
    intro y hx hy h
    cases y with
    | ftvar | bitvec => simp [LMonoTy.renCon] at h
    | tcons m args' =>
      rw [LMonoTy.renCon_tcons, LMonoTy.renCon_tcons] at h
      simp only [LMonoTy.tcons.injEq] at h
      obtain ⟨hn, hargs⟩ := h
      simp only [LMonoTy.hasCon, LMonoTy.hasCon.list_eq, Bool.or_eq_false_iff,
        List.any_eq_false, Bool.not_eq_true] at hx hy
      have hl : args = args' :=
        list_eq_of_map_eq (fun t ht y h1 h2 h3 => ih t ht h1 h2 h3) hx.2 hy.2 hargs
      subst hl
      simp only [LMonoTy.tcons.injEq, and_true]
      by_cases he : args = [] <;> by_cases hna : n = a <;> by_cases hma : m = a <;> simp_all

/-- Substituting type variables commutes with the renaming, the valuation renamed. -/
theorem LMonoTy.substTyVars_renCon (a b : String) (vt : TyVarVal) :
    ∀ t : LMonoTy, (t.renCon a b).substTyVars (fun x => (vt x).renCon a b) =
      (t.substTyVars vt).renCon a b := by
  intro t
  induction t with
  | ftvar => rfl
  | bitvec => rfl
  | tcons n args ih =>
    have hm : ∀ l : List LMonoTy, (∀ t ∈ l, (t.renCon a b).substTyVars (fun x => (vt x).renCon a b) =
        (t.substTyVars vt).renCon a b) →
        LMonoTy.substTyVars.map (fun x => (vt x).renCon a b) (l.map (LMonoTy.renCon a b)) =
          (LMonoTy.substTyVars.map vt l).map (LSort.renCon a b) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons t ts iht =>
        simp only [List.map_cons, LMonoTy.substTyVars.map, List.cons.injEq]
        exact ⟨hl t (.head _), iht fun t ht => hl t (.tail _ ht)⟩
    have hlen : ∀ l : List LMonoTy, LMonoTy.substTyVars.map vt l = [] ↔ l = [] := by
      intro l; cases l <;> simp [LMonoTy.substTyVars.map]
    rw [LMonoTy.renCon_tcons]
    simp only [LMonoTy.substTyVars, LSort.renCon, LSort.renCon.map_eq, hm args ih, hlen]

/-- The type of a renamed sort is the renamed type of the sort. -/
theorem LSort.toMonoTy_renCon (a b : String) :
    ∀ s : LSort, (s.renCon a b).toMonoTy = s.toMonoTy.renCon a b := by
  intro s
  induction s using LSort.ind with
  | hbitvec => rfl
  | htcons n args ih =>
    have hm : ∀ l : List LSort, (∀ s ∈ l, (s.renCon a b).toMonoTy = s.toMonoTy.renCon a b) →
        LSort.toMonoTy.map (l.map (LSort.renCon a b)) =
          (LSort.toMonoTy.map l).map (LMonoTy.renCon a b) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons s ss ihs =>
        simp only [List.map_cons, LSort.toMonoTy.map, List.cons.injEq]
        exact ⟨hl s (.head _), ihs fun s hs => hl s (.tail _ hs)⟩
    have hlen : ∀ l : List LSort, LSort.toMonoTy.map l = [] ↔ l = [] := by
      intro l; cases l <;> simp [LSort.toMonoTy.map]
    simp only [LSort.renCon, LSort.renCon.map_eq, LSort.toMonoTy, hm args ih,
      LMonoTy.renCon_tcons, hlen]

/-- `s` mentions the sort `b`: the type constructor `b` without arguments. -/
@[expose] def LSort.hasCon (b : String) (s : LSort) : Bool := s.toMonoTy.hasCon b

/-- **The renaming is injective on the sorts that do not mention `b`.** -/
theorem LSort.renCon_inj {a b : String} {s t : LSort} (hs : s.hasCon b = false)
    (ht : t.hasCon b = false) (h : s.renCon a b = t.renCon a b) : s = t := by
  apply LSort.toMonoTy_injective
  refine LMonoTy.renCon_inj (a := a) hs ht ?_
  rw [← LSort.toMonoTy_renCon, ← LSort.toMonoTy_renCon, h]

/-- The renaming of a sort of iterated arrows is the sort of the renamed arrows. -/
theorem LSort.renCon_mkArrow (a b : String) (ret : LSort) :
    ∀ ss : List LSort, (LSort.mkArrow ret ss).renCon a b =
      LSort.mkArrow (ret.renCon a b) (ss.map (LSort.renCon a b))
  | [] => rfl
  | s :: ss => by
    simp only [LSort.mkArrow, List.map_cons, LSort.renCon, LSort.renCon.map, List.cons_ne_nil,
      false_and, ite_false, LSort.renCon_mkArrow a b ret ss]

/-- The renaming of an arrow type is the arrow of the renamed types. -/
theorem LMonoTy.renCon_arrow (a b : String) (s t : LMonoTy) :
    (LMonoTy.arrow s t).renCon a b = .arrow (s.renCon a b) (t.renCon a b) := by
  simp [LMonoTy.arrow, LMonoTy.renCon_tcons]

/-! ### Heterogeneous equality -/

/-- `some` of heterogeneously equal values. -/
theorem heq_some {α β : Type} (hαβ : α = β) {x : α} {y : β} (h : HEq x y) :
    HEq (some x) (some y) := by
  subst hαβ; cases h; rfl

/-- `none` at equal types. -/
theorem heq_none {α β : Type} (hαβ : α = β) : HEq (none : Option α) (none : Option β) := by
  subst hαβ; rfl

/-- The values of heterogeneously equal options are heterogeneously equal. -/
theorem heq_get {α β : Type} (hαβ : α = β) {o : Option α} {o' : Option β} (h : HEq o o')
    (p : o.isSome) (p' : o'.isSome) : HEq (o.get p) (o'.get p') := by
  subst hαβ; cases h; rfl

/-- Applications of heterogeneously equal functions to heterogeneously equal arguments. -/
theorem heq_app {α α' β β' : Type} (hα : α = α') (hβ : β = β') {f : α → β} {g : α' → β'}
    (hf : HEq f g) {x : α} {y : α'} (hx : HEq x y) : HEq (f x) (g y) := by
  subst hα hβ; cases hf; cases hx; rfl

/-- Functions that send heterogeneously equal arguments to heterogeneously equal results. -/
theorem heq_fun {α α' β β' : Type} (hα : α = α') (hβ : β = β') {f : α → β} {g : α' → β'}
    (h : ∀ x y, HEq x y → HEq (f x) (g y)) : HEq f g := by
  subst hα hβ
  exact heq_of_eq (funext fun x => eq_of_heq (h x x .rfl))

/-! ### Renaming constants -/

mutual
/-- The constant `c` with the sort `a` read as `b` in every sort it states, and the operator of
each datatype value `n` read as `on n`. -/
@[expose] def LConst.renCon (a b : String) (on : String → String) : LConst → LConst
  | .intConst i => .intConst i
  | .strConst c x => .strConst c x
  | .rationalConst r => .rationalConst r
  | .bitvecConst n x => .bitvecConst n x
  | .boolConst x => .boolConst x
  | .mapConst k v d ⟨es⟩ =>
    .mapConst (k.renCon a b) (v.renCon a b) (LConst.renCon a b on d) ⟨LConst.renConEntries a b on es⟩
  | .sequenceConst s ⟨es⟩ => .sequenceConst (s.renCon a b) ⟨LConst.renConElems a b on es⟩
  | .dataConst n as s ⟨es⟩ =>
    .dataConst (on n) (as.map (LSort.renCon a b)) (s.renCon a b) ⟨LConst.renConElems a b on es⟩
/-- `LConst.renCon` on the keys and values of map entries. -/
@[expose] def LConst.renConEntries (a b : String) (on : String → String) :
    List (LConst × LConst) → List (LConst × LConst)
  | [] => []
  | (x, y) :: rest => (LConst.renCon a b on x, LConst.renCon a b on y) :: LConst.renConEntries a b on rest
/-- `LConst.renCon` on the elements of a list. -/
@[expose] def LConst.renConElems (a b : String) (on : String → String) : List LConst → List LConst
  | [] => []
  | x :: rest => LConst.renCon a b on x :: LConst.renConElems a b on rest
end

mutual
/-- A sort that the constant `c` states mentions `b`. -/
@[expose] def LConst.hasCon (b : String) : LConst → Bool
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => false
  | .mapConst k v d ⟨es⟩ => k.hasCon b || v.hasCon b || LConst.hasCon b d || LConst.hasConEntries b es
  | .sequenceConst s ⟨es⟩ => s.hasCon b || LConst.hasConElems b es
  | .dataConst _ as s ⟨es⟩ => as.any (LSort.hasCon b) || s.hasCon b || LConst.hasConElems b es
/-- `LConst.hasCon` of some key or value of map entries. -/
@[expose] def LConst.hasConEntries (b : String) : List (LConst × LConst) → Bool
  | [] => false
  | (x, y) :: rest => LConst.hasCon b x || LConst.hasCon b y || LConst.hasConEntries b rest
/-- `LConst.hasCon` of some element of a list. -/
@[expose] def LConst.hasConElems (b : String) : List LConst → Bool
  | [] => false
  | x :: rest => LConst.hasCon b x || LConst.hasConElems b rest
end

variable {a b : String}

/-- A type constructor with a reserved name keeps its name. -/
theorem LSort.renCon_reserved (hab : a ∉ reservedSortNames) {n : String}
    (hn : n ∈ reservedSortNames) (args : List LSort) :
    (LSort.tcons n args).renCon a b = .tcons n (args.map (LSort.renCon a b)) := by
  have hna : n ≠ a := fun h => hab (h ▸ hn)
  simp [LSort.renCon, LSort.renCon.map_eq, hna]

/-- A sort is a datatype sort exactly when its renaming is. -/
theorem LSort.isDataSort_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (s : LSort) : (s.renCon a b).isDataSort = s.isDataSort := by
  cases s with
  | bitvec => rfl
  | tcons n args =>
    simp only [LSort.renCon, LSort.isDataSort]
    split
    · rename_i h
      obtain ⟨-, hn⟩ := h
      rw [hn]
      have h1 : reservedSortNames.contains a = false := by simpa using hab.1
      have h2 : reservedSortNames.contains b = false := by simpa using hab.2
      simp only [reservedSortNames] at h1 h2
      rw [h1, h2]
    · rfl

/-- The renaming of a sort mentions `b` only if the sort mentions `b` or `a`... -/
theorem LSort.hasCon_reserved (hab : b ∉ reservedSortNames) {n : String}
    (hn : n ∈ reservedSortNames) : (LSort.tcons n []).hasCon b = false := by
  have hnb : n ≠ b := fun h => hab (h ▸ hn)
  simp [LSort.hasCon, LSort.toMonoTy, LSort.toMonoTy.map, LMonoTy.hasCon, LMonoTy.hasCon.list, hnb]

/-- The sort of the strings of a carrier has a reserved name. -/
theorem strTyName_reserved (c : Strata.Str.Carrier) : strTyName c ∈ reservedSortNames := by
  cases c <;> decide

/-- The sort a renamed constant states is the renaming of the sort the constant states. -/
theorem LConst.sort_renCon (hab : a ∉ reservedSortNames) (on : String → String) :
    ∀ c : LConst, (c.renCon a b on).sort = c.sort.renCon a b
  | .intConst _ => (LSort.renCon_reserved hab (by decide) []).symm
  | .boolConst _ => (LSort.renCon_reserved hab (by decide) []).symm
  | .rationalConst _ => (LSort.renCon_reserved hab (by decide) []).symm
  | .strConst c _ => (LSort.renCon_reserved hab (strTyName_reserved c) []).symm
  | .bitvecConst _ _ => rfl
  | .mapConst _ _ _ ⟨_⟩ => by
    simp only [LConst.renCon, LConst.sort]
    exact (LSort.renCon_reserved (b := b) (n := "Map") hab (by decide) [_, _]).symm
  | .sequenceConst _ ⟨_⟩ => by
    simp only [LConst.renCon, LConst.sort]
    exact (LSort.renCon_reserved (b := b) (n := "Sequence") hab (by decide) [_]).symm
  | .dataConst _ _ _ ⟨_⟩ => rfl

/-- The sort a constant that mentions no `b` states mentions no `b`. -/
theorem LConst.sort_hasCon (hab : b ∉ reservedSortNames) :
    ∀ c : LConst, c.hasCon b = false → c.sort.hasCon b = false
  | .intConst _, _ | .boolConst _, _ | .rationalConst _, _ =>
    LSort.hasCon_reserved hab (by decide)
  | .strConst c _, _ => LSort.hasCon_reserved hab (strTyName_reserved c)
  | .bitvecConst _ _, _ => rfl
  | .mapConst k v _ ⟨_⟩, h => by
    simp only [LConst.hasCon, Bool.or_eq_false_iff] at h
    have hk := h.1.1.1; have hv := h.1.1.2
    simp only [LSort.hasCon] at hk hv
    simp [LConst.sort, LSort.hasCon, LSort.toMonoTy, LSort.toMonoTy.map, LMonoTy.hasCon,
      LMonoTy.hasCon.list, hk, hv]
  | .sequenceConst s ⟨_⟩, h => by
    simp only [LConst.hasCon, Bool.or_eq_false_iff] at h
    have hs := h.1
    simp only [LSort.hasCon] at hs
    simp [LConst.sort, LSort.hasCon, LSort.toMonoTy, LSort.toMonoTy.map, LMonoTy.hasCon,
      LMonoTy.hasCon.list, hs]
  | .dataConst _ _ s ⟨_⟩, h => by
    simp only [LConst.hasCon, Bool.or_eq_false_iff] at h
    exact h.1.2

/-- Two sorts that do not mention `b` are equal exactly when their renamings are. -/
theorem LSort.decide_renCon_eq {s t : LSort} (hs : s.hasCon b = false) (ht : t.hasCon b = false) :
    decide (s.renCon a b = t.renCon a b) = decide (s = t) :=
  decide_eq_decide.2 ⟨LSort.renCon_inj hs ht, fun h => h ▸ rfl⟩

mutual
/-- A renamed constant that mentions no `b` is well typed exactly when the constant is. -/
theorem LConst.wt_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) : ∀ c : LConst, c.hasCon b = false → (c.renCon a b on).wt = c.wt
  | .intConst _, _ | .boolConst _, _ | .rationalConst _, _ | .strConst _ _, _
  | .bitvecConst _ _, _ => rfl
  | .mapConst k v d ⟨es⟩, h => by
    simp only [LConst.hasCon, Bool.or_eq_false_iff] at h
    obtain ⟨⟨⟨hk, hv⟩, hd⟩, hes⟩ := h
    simp only [LConst.renCon, LConst.wt]
    rw [LConst.wt_renCon hab on d hd, LConst.wtEntries_renCon hab on k v es hk hv hes,
      LConst.sort_renCon hab.1, LSort.decide_renCon_eq (LConst.sort_hasCon hab.2 d hd) hv]
  | .sequenceConst s ⟨es⟩, h => by
    simp only [LConst.hasCon, Bool.or_eq_false_iff] at h
    simp only [LConst.renCon, LConst.wt]
    exact LConst.wtElems_renCon hab on s es h.1 h.2
  | .dataConst n as s ⟨es⟩, h => by
    simp only [LConst.hasCon, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
    simp only [LConst.renCon, LConst.wt]
    rw [LSort.isDataSort_renCon hab, LConst.wtArgs_renCon hab on as es h.1.1 h.2]
/-- `LConst.wt_renCon` for the entries of a map literal. -/
theorem LConst.wtEntries_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (k v : LSort) :
    ∀ es : List (LConst × LConst), k.hasCon b = false → v.hasCon b = false →
      LConst.hasConEntries b es = false →
      LConst.wtEntries (k.renCon a b) (v.renCon a b) (LConst.renConEntries a b on es) =
        LConst.wtEntries k v es
  | [], _, _, _ => rfl
  | (x, y) :: rest, hk, hv, h => by
    simp only [LConst.hasConEntries, Bool.or_eq_false_iff] at h
    obtain ⟨⟨hx, hy⟩, hr⟩ := h
    simp only [LConst.renConEntries, LConst.wtEntries]
    rw [LConst.wt_renCon hab on x hx, LConst.wt_renCon hab on y hy, LConst.sort_renCon hab.1,
      LConst.sort_renCon hab.1, LSort.decide_renCon_eq (LConst.sort_hasCon hab.2 x hx) hk,
      LSort.decide_renCon_eq (LConst.sort_hasCon hab.2 y hy) hv,
      LConst.wtEntries_renCon hab on k v rest hk hv hr]
/-- `LConst.wt_renCon` for the elements of a sequence literal. -/
theorem LConst.wtElems_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (s : LSort) :
    ∀ es : List LConst, s.hasCon b = false → LConst.hasConElems b es = false →
      LConst.wtElems (s.renCon a b) (LConst.renConElems a b on es) = LConst.wtElems s es
  | [], _, _ => rfl
  | x :: rest, hs, h => by
    simp only [LConst.hasConElems, Bool.or_eq_false_iff] at h
    simp only [LConst.renConElems, LConst.wtElems]
    rw [LConst.wt_renCon hab on x h.1, LConst.sort_renCon hab.1,
      LSort.decide_renCon_eq (LConst.sort_hasCon hab.2 x h.1) hs,
      LConst.wtElems_renCon hab on s rest hs h.2]
/-- `LConst.wt_renCon` for the arguments of a datatype value. -/
theorem LConst.wtArgs_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) :
    ∀ (ss : List LSort) (es : List LConst), (∀ s ∈ ss, s.hasCon b = false) →
      LConst.hasConElems b es = false →
      LConst.wtArgs (ss.map (LSort.renCon a b)) (LConst.renConElems a b on es) =
        LConst.wtArgs ss es
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ | _ :: _, [], _, _ => by
    simp [LConst.renConElems, LConst.wtArgs]
  | s :: ss, x :: rest, hs, h => by
    simp only [LConst.hasConElems, Bool.or_eq_false_iff] at h
    simp only [List.map_cons, LConst.renConElems, LConst.wtArgs]
    rw [LConst.wt_renCon hab on x h.1, LConst.sort_renCon hab.1,
      LSort.decide_renCon_eq (LConst.sort_hasCon hab.2 x h.1) (hs s (.head _)),
      LConst.wtArgs_renCon hab on ss rest (fun s hs' => hs s (.tail _ hs')) h.2]
end

/-- The type of a renamed constant that mentions no `b` is the renamed type of the constant. -/
theorem LConst.ty_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (c : LConst) (h : c.hasCon b = false) :
    (c.renCon a b on).ty = c.ty.renCon a b := by
  have hw := LConst.wt_renCon hab on c h
  cases hc : c.wt
  · have hna : "bool" ≠ a := fun h => hab.1 (h ▸ by decide)
    rw [LConst.ty_of_not_wt (hw.trans hc), LConst.ty_of_not_wt hc]
    simp [LMonoTy.bool, LMonoTy.renCon_tcons, hna]
  · rw [LConst.ty_of_wt (hw.trans hc), LConst.ty_of_wt hc, LConst.sort_renCon hab.1,
      LSort.toMonoTy_renCon]

/-! ### Denotations of renamed constants -/

/-- Heterogeneously equal options are both `none`, or both `some` of heterogeneously equal
values. -/
theorem heq_option_cases {α β : Type} (hαβ : α = β) {o : Option α} {o' : Option β}
    (h : HEq o o') : (o = none ∧ o' = none) ∨ ∃ x x', o = some x ∧ o' = some x' ∧ HEq x x' := by
  subst hαβ; cases h; cases o <;> simp

/-- The map with default `dv` sending each key of `kvs` to the value of its first entry, over
plain types: `SortDenote.mapOf` is this map. -/
private noncomputable def mapOfT {α β : Type} (dv : β) (kvs : List (α × β)) : α → β :=
  open Classical in
  fun x => match kvs.find? (fun p => decide (p.1 = x)) with
    | some p => p.2
    | none => dv

/-- `SortDenote.mapOf` is `mapOfT`. -/
private theorem mapOf_eq {tc : TyConstrInterp} {k v : LSort} (dv : SortDenote tc v)
    (kvs : List (SortDenote tc k × SortDenote tc v)) :
    (SortDenote.mapOf dv kvs : SortDenote tc k → SortDenote tc v) = mapOfT dv kvs := by
  funext x
  simp only [SortDenote.mapOf, mapOfT]
  split <;> split <;> simp_all

/-- `mapOfT` of heterogeneously equal arguments. -/
private theorem heq_mapOfT {α β α' β' : Type} (hα : α = α') (hβ : β = β') {dv : β} {dv' : β'}
    (hd : HEq dv dv') {kvs : List (α × β)} {kvs' : List (α' × β')} (hk : HEq kvs kvs') :
    HEq (mapOfT dv kvs) (mapOfT dv' kvs') := by
  subst hα hβ; cases hd; cases hk; rfl

/-- The pulled-back interpretation of the operators, as a relation: each operator `n` at each
sort `s` denotes what `on n` denotes at the renaming of `s`. -/
@[expose] def OpRen (a b : String) (on : String → String) {tc : TyConstrInterp}
    (op : OpInterp tc) (op' : OpInterp (pullTc a b tc)) : Prop :=
  ∀ n s, HEq (op' n s) (op (on n) (s.renCon a b))

/-- Lists of values of the renamed sorts and of the sorts, under the pulled-back
interpretation, pointwise heterogeneously equal. -/
inductive HListRen (a b : String) (tc : TyConstrInterp) :
    (ss : List LSort) → HList (SortDenote tc) (ss.map (LSort.renCon a b)) →
      HList (SortDenote (pullTc a b tc)) ss → Prop where
  | nil : HListRen a b tc [] .nil .nil
  | cons {s ss x x' xs xs'} : HEq x x' → HListRen a b tc ss xs xs' →
      HListRen a b tc (s :: ss) (.cons x xs) (.cons x' xs')

variable {tc : TyConstrInterp} {op : OpInterp tc} {op' : OpInterp (pullTc a b tc)}

/-- Applying heterogeneously equal functions of iterated arrow sorts to related arguments. -/
theorem heq_applyArgs (hab : a ∉ reservedSortNames) {ret : LSort} :
    ∀ {ss : List LSort} {xs xs'} (_ : HListRen a b tc ss xs xs')
      {f : SortDenote tc (LSort.mkArrow (ret.renCon a b) (ss.map (LSort.renCon a b)))}
      {f' : SortDenote (pullTc a b tc) (LSort.mkArrow ret ss)}, HEq f f' →
      HEq (SortDenote.applyArgs tc f xs) (SortDenote.applyArgs (pullTc a b tc) f' xs')
  | [], _, _, .nil, _, _, h => h
  | s :: ss, _, _, .cons hx hxs, f, f', h => by
    simp only [SortDenote.applyArgs]
    refine heq_applyArgs hab hxs (heq_app ?_ ?_ h hx)
    · exact (sortDenote_pullTc hab tc s).symm
    · rw [sortDenote_pullTc hab tc, LSort.renCon_mkArrow]

/-- `::` of heterogeneously equal heads and tails. -/
theorem heq_cons {α β : Type} (h : α = β) {x : α} {y : β} {l : List α} {l' : List β}
    (hx : HEq x y) (hl : HEq l l') : HEq (x :: l) (y :: l') := by
  subst h; cases hx; cases hl; rfl

/-- Pairs of heterogeneously equal components. -/
theorem heq_pair {α β α' β' : Type} (hα : α = α') (hβ : β = β') {x : α} {y : β} {x' : α'}
    {y' : β'} (hx : HEq x x') (hy : HEq y y') : HEq (x, y) (x', y') := by
  subst hα hβ; cases hx; cases hy; rfl

/-- The value of a constant at a fixed sort `P` that the renaming keeps: both sides have one
exactly when the sort is `P`. -/
private theorem constVal_dite {P : LSort} (hP : P.renCon a b = P) (hPb : P.hasCon b = false)
    (hab : a ∉ reservedSortNames) {s : LSort} (hs : s.hasCon b = false)
    {f : P = s.renCon a b → SortDenote tc (s.renCon a b)}
    {g : P = s → SortDenote (pullTc a b tc) s} (hfg : ∀ h h', HEq (f h) (g h')) :
    HEq (if h : P = s.renCon a b then some (f h) else none)
      (if h : P = s then some (g h) else none) := by
  by_cases h : P = s
  · have h' : P = s.renCon a b := h ▸ hP.symm
    rw [dite_eq_left h', dite_eq_left h]
    exact heq_some (sortDenote_pullTc hab tc s).symm (hfg h' h)
  · have h' : ¬ P = s.renCon a b := fun e => h (LSort.renCon_inj hPb hs (hP.trans e))
    rw [dite_eq_right h', dite_eq_right h]
    exact heq_none (sortDenote_pullTc hab tc s).symm

/-- A value transported along an equation of sorts is heterogeneously equal to itself. -/
theorem rec_heq {α : Type} {a a' : α} {motive : α → Type} (x : motive a) (h : a = a') :
    HEq (@Eq.rec α a (fun x _ => motive x) x a' h) x := by
  subst h; rfl

/-- `[]` at equal types. -/
theorem heq_nil {α β : Type} (h : α = β) : HEq ([] : List α) ([] : List β) := by
  subst h; rfl

/-- A value of a string sort under two interpretations. -/
private theorem heq_ofStrOf (c : Strata.Str.Carrier) (x : Strata.Str.StrOf c) :
    HEq (SortDenote.ofStrOf tc c x) (SortDenote.ofStrOf (pullTc a b tc) c x) := by
  cases c <;> rfl

/-- The sorts that the renaming keeps, with a reserved name and no argument, do not mention
`b`. -/
private theorem prim_facts (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames) {n : String}
    (hn : n ∈ reservedSortNames) :
    (LSort.tcons n []).renCon a b = .tcons n [] ∧ (LSort.tcons n []).hasCon b = false :=
  ⟨LSort.renCon_reserved hab.1 hn [], LSort.hasCon_reserved hab.2 hn⟩

mutual
/-- **The value of a renamed constant at a renamed sort is the value of the constant at the sort,
under the pulled-back interpretation**, when neither mentions `b`. -/
theorem constVal_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (hop : OpRen a b on op op') :
    ∀ (s : LSort) (c : LConst), s.hasCon b = false → c.hasCon b = false →
      HEq (constVal tc op (s.renCon a b) (c.renCon a b on)) (constVal (pullTc a b tc) op' s c)
  | s, .boolConst _, hs, _ => by
    obtain ⟨hP, hPb⟩ := prim_facts hab (n := "bool") (by decide)
    simp only [LConst.renCon, constVal]
    exact constVal_dite hP hPb hab.1 hs fun h h' => by
      generalize LSort.renCon a b s = t at h ⊢; subst h h'; rfl
  | s, .intConst _, hs, _ => by
    obtain ⟨hP, hPb⟩ := prim_facts hab (n := "int") (by decide)
    simp only [LConst.renCon, constVal]
    exact constVal_dite hP hPb hab.1 hs fun h h' => by
      generalize LSort.renCon a b s = t at h ⊢; subst h h'; rfl
  | s, .rationalConst _, hs, _ => by
    obtain ⟨hP, hPb⟩ := prim_facts hab (n := "real") (by decide)
    simp only [LConst.renCon, constVal]
    exact constVal_dite hP hPb hab.1 hs fun h h' => by
      generalize LSort.renCon a b s = t at h ⊢; subst h h'; rfl
  | s, .strConst c x, hs, _ => by
    obtain ⟨hP, hPb⟩ := prim_facts hab (strTyName_reserved c)
    simp only [LConst.renCon, constVal]
    exact constVal_dite hP hPb hab.1 hs fun h h' => by
      generalize LSort.renCon a b s = t at h ⊢; subst h h'; exact heq_ofStrOf c x
  | s, .bitvecConst n _, hs, _ => by
    simp only [LConst.renCon, constVal]
    exact constVal_dite (P := .bitvec n) rfl rfl hab.1 hs fun h h' => by
      generalize LSort.renCon a b s = t at h ⊢; subst h h'; rfl
  | s, .mapConst k v d ⟨es⟩, hs, h => by
    have hT : ∀ s, SortDenote tc (s.renCon a b) = SortDenote (pullTc a b tc) s := fun s =>
      (sortDenote_pullTc hab.1 tc s).symm
    simp only [LConst.hasCon, Bool.or_eq_false_iff] at h
    obtain ⟨⟨⟨hk, hv⟩, hd⟩, hes⟩ := h
    have hP : (LSort.map k v).renCon a b = .map (k.renCon a b) (v.renCon a b) :=
      LSort.renCon_reserved (n := "Map") hab.1 (by decide) [k, v]
    have hPb : (LSort.map k v).hasCon b = false := by
      simp only [LSort.hasCon] at hk hv ⊢
      simp [LSort.toMonoTy, LSort.toMonoTy.map, LMonoTy.hasCon, LMonoTy.hasCon.list, hk, hv]
    simp only [LConst.renCon, constVal]
    by_cases he : LSort.map k v = s
    · subst he
      rw [dite_eq_left hP.symm, dite_eq_left rfl]
      rcases heq_option_cases (by simp only [hT]) (constVal_renCon hab on hop v d hv hd) with
        ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
      · simp only [h1, h2]
        exact heq_none (by simp only [hT])
      · rcases heq_option_cases (by simp only [hT])
          (constValEntries_renCon hab on hop k v es hk hv hes) with ⟨h3, h4⟩ | ⟨y, y', h3, h4, hy⟩
        · simp only [h1, h2, h3, h4]
          exact heq_none (by simp only [hT])
        · simp only [h1, h2, h3, h4]
          refine heq_some (by simp only [hT]) ?_
          rw [mapOf_eq, mapOf_eq]
          exact heq_mapOfT (hT k) (hT v) hx hy
    · have h' : ¬ LSort.map (k.renCon a b) (v.renCon a b) = s.renCon a b := fun e =>
        he (LSort.renCon_inj hPb hs (hP.trans e))
      rw [dite_eq_right h', dite_eq_right he]
      exact heq_none (by simp only [hT])
  | s, .sequenceConst e ⟨es⟩, hs, h => by
    have hT : ∀ s, SortDenote tc (s.renCon a b) = SortDenote (pullTc a b tc) s := fun s =>
      (sortDenote_pullTc hab.1 tc s).symm
    simp only [LConst.hasCon, Bool.or_eq_false_iff] at h
    have hP : (LSort.seq e).renCon a b = .seq (e.renCon a b) :=
      LSort.renCon_reserved (n := "Sequence") hab.1 (by decide) [e]
    have hPb : (LSort.seq e).hasCon b = false := by
      have he := h.1
      simp only [LSort.hasCon] at he ⊢
      simp [LSort.toMonoTy, LSort.toMonoTy.map, LMonoTy.hasCon, LMonoTy.hasCon.list, he]
    simp only [LConst.renCon, constVal]
    by_cases he : LSort.seq e = s
    · subst he
      rw [dite_eq_left hP.symm, dite_eq_left rfl]
      rcases heq_option_cases (by simp only [hT]) (constValElems_renCon hab on hop e es h.1 h.2) with
        ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
      · simp only [h1, h2, Option.map_none]
        exact heq_none (by simp only [hT])
      · simp only [h1, h2, Option.map_some]
        exact heq_some (by simp only [hT]) hx
    · have h' : ¬ LSort.seq (e.renCon a b) = s.renCon a b := fun e' =>
        he (LSort.renCon_inj hPb hs (hP.trans e'))
      rw [dite_eq_right h', dite_eq_right he]
      exact heq_none (by simp only [hT])
  | s, .dataConst n as srt ⟨es⟩, hs, h => by
    have hT : ∀ s, SortDenote tc (s.renCon a b) = SortDenote (pullTc a b tc) s := fun s =>
      (sortDenote_pullTc hab.1 tc s).symm
    simp only [LConst.hasCon, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
    obtain ⟨⟨has, hsrt⟩, hes⟩ := h
    simp only [LConst.renCon, constVal]
    by_cases he : srt = s ∧ srt.isDataSort = true
    · obtain ⟨rfl, hd⟩ := he
      have h' : srt.renCon a b = srt.renCon a b ∧ (srt.renCon a b).isDataSort = true :=
        ⟨rfl, (LSort.isDataSort_renCon hab srt).trans hd⟩
      rw [dite_eq_left h', dite_eq_left ⟨rfl, hd⟩]
      rcases constValArgs_renCon hab on hop as es has hes with ⟨h1, h2⟩ | ⟨xs, xs', h1, h2, hx⟩
      · simp only [h1, h2, Option.map_none]
        exact heq_none (by simp only [hT])
      · simp only [h1, h2, Option.map_some]
        refine heq_some (by simp only [hT]) (heq_applyArgs hab.1 hx ?_)
        have := hop n (LSort.mkArrow srt as)
        rw [LSort.renCon_mkArrow] at this
        exact this.symm
    · have h' : ¬ (srt.renCon a b = s.renCon a b ∧ (srt.renCon a b).isDataSort = true) :=
        fun ⟨e1, e2⟩ => he ⟨LSort.renCon_inj hsrt hs e1, (LSort.isDataSort_renCon hab srt).symm.trans e2⟩
      rw [dite_eq_right h', dite_eq_right he]
      exact heq_none (by simp only [hT])
/-- `constVal_renCon` for the entries of a map literal. -/
theorem constValEntries_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (hop : OpRen a b on op op') (k v : LSort) :
    ∀ es : List (LConst × LConst), k.hasCon b = false → v.hasCon b = false →
      LConst.hasConEntries b es = false →
      HEq (constValEntries tc op (k.renCon a b) (v.renCon a b) (LConst.renConEntries a b on es))
        (constValEntries (pullTc a b tc) op' k v es)
  | [], _, _, _ => by
    have hT : ∀ s, SortDenote tc (s.renCon a b) = SortDenote (pullTc a b tc) s := fun s =>
      (sortDenote_pullTc hab.1 tc s).symm
    simp only [LConst.renConEntries, constValEntries]
    exact heq_some (by simp only [hT]) (heq_nil (by simp only [hT]))
  | (x, y) :: r, hk, hv, h => by
    have hT : ∀ s, SortDenote tc (s.renCon a b) = SortDenote (pullTc a b tc) s := fun s =>
      (sortDenote_pullTc hab.1 tc s).symm
    simp only [LConst.hasConEntries, Bool.or_eq_false_iff] at h
    obtain ⟨⟨hx, hy⟩, hr⟩ := h
    simp only [LConst.renConEntries, constValEntries]
    rcases heq_option_cases (by simp only [hT]) (constVal_renCon hab on hop k x hk hx) with
      ⟨h1, h2⟩ | ⟨x₁, x₁', h1, h2, h12⟩
    · simp only [h1, h2]; exact heq_none (by simp only [hT])
    rcases heq_option_cases (by simp only [hT]) (constVal_renCon hab on hop v y hv hy) with
      ⟨h3, h4⟩ | ⟨y₁, y₁', h3, h4, h34⟩
    · simp only [h1, h2, h3, h4]; exact heq_none (by simp only [hT])
    rcases heq_option_cases (by simp only [hT]) (constValEntries_renCon hab on hop k v r hk hv hr) with
      ⟨h5, h6⟩ | ⟨r₁, r₁', h5, h6, h56⟩
    · simp only [h1, h2, h3, h4, h5, h6]; exact heq_none (by simp only [hT])
    simp only [h1, h2, h3, h4, h5, h6]
    exact heq_some (by simp only [hT]) (heq_cons (by simp only [hT]) (heq_pair (hT k) (hT v) h12 h34) h56)
/-- `constVal_renCon` for the elements of a sequence literal. -/
theorem constValElems_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (hop : OpRen a b on op op') (s : LSort) :
    ∀ es : List LConst, s.hasCon b = false → LConst.hasConElems b es = false →
      HEq (constValElems tc op (s.renCon a b) (LConst.renConElems a b on es))
        (constValElems (pullTc a b tc) op' s es)
  | [], _, _ => by
    have hT : ∀ s, SortDenote tc (s.renCon a b) = SortDenote (pullTc a b tc) s := fun s =>
      (sortDenote_pullTc hab.1 tc s).symm
    simp only [LConst.renConElems, constValElems]
    exact heq_some (by simp only [hT]) (heq_nil (hT s))
  | x :: r, hs, h => by
    have hT : ∀ s, SortDenote tc (s.renCon a b) = SortDenote (pullTc a b tc) s := fun s =>
      (sortDenote_pullTc hab.1 tc s).symm
    simp only [LConst.hasConElems, Bool.or_eq_false_iff] at h
    simp only [LConst.renConElems, constValElems]
    rcases heq_option_cases (by simp only [hT]) (constVal_renCon hab on hop s x hs h.1) with
      ⟨h1, h2⟩ | ⟨x₁, x₁', h1, h2, h12⟩
    · simp only [h1, h2]; exact heq_none (by simp only [hT])
    rcases heq_option_cases (by simp only [hT]) (constValElems_renCon hab on hop s r hs h.2) with
      ⟨h3, h4⟩ | ⟨r₁, r₁', h3, h4, h34⟩
    · simp only [h1, h2, h3, h4]; exact heq_none (by simp only [hT])
    simp only [h1, h2, h3, h4]
    exact heq_some (by simp only [hT]) (heq_cons (hT s) h12 h34)
/-- `constVal_renCon` for the arguments of a datatype value. -/
theorem constValArgs_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (hop : OpRen a b on op op') :
    ∀ (ss : List LSort) (es : List LConst), (∀ s ∈ ss, s.hasCon b = false) →
      LConst.hasConElems b es = false →
      (constValArgs tc op (ss.map (LSort.renCon a b)) (LConst.renConElems a b on es) = none ∧
        constValArgs (pullTc a b tc) op' ss es = none) ∨
      ∃ xs xs', constValArgs tc op (ss.map (LSort.renCon a b)) (LConst.renConElems a b on es) =
        some xs ∧ constValArgs (pullTc a b tc) op' ss es = some xs' ∧ HListRen a b tc ss xs xs'
  | [], [], _, _ => .inr ⟨.nil, .nil, rfl, rfl, .nil⟩
  | [], _ :: _, _, _ | _ :: _, [], _, _ => .inl ⟨by simp [LConst.renConElems, constValArgs],
    by simp [constValArgs]⟩
  | s :: ss, x :: r, hs, h => by
    have hT : ∀ s, SortDenote tc (s.renCon a b) = SortDenote (pullTc a b tc) s := fun s =>
      (sortDenote_pullTc hab.1 tc s).symm
    simp only [LConst.hasConElems, Bool.or_eq_false_iff] at h
    show (constValArgs tc op (s.renCon a b :: ss.map (LSort.renCon a b))
        (x.renCon a b on :: LConst.renConElems a b on r) = none ∧
        constValArgs (pullTc a b tc) op' (s :: ss) (x :: r) = none) ∨
      ∃ xs xs', constValArgs tc op (s.renCon a b :: ss.map (LSort.renCon a b))
        (x.renCon a b on :: LConst.renConElems a b on r) = some xs ∧
        constValArgs (pullTc a b tc) op' (s :: ss) (x :: r) = some xs' ∧
        HListRen a b tc (s :: ss) xs xs'
    simp only [constValArgs]
    rcases heq_option_cases (by simp only [hT])
      (constVal_renCon hab on hop s x (hs s (.head _)) h.1) with
      ⟨h1, h2⟩ | ⟨x₁, x₁', h1, h2, h12⟩
    · left; simp [h1, h2]
    rcases constValArgs_renCon hab on hop ss r (fun s h' => hs s (.tail _ h')) h.2 with
      ⟨h3, h4⟩ | ⟨r₁, r₁', h3, h4, h34⟩
    · left; simp [h1, h2, h3, h4]
    right
    exact ⟨_, _, by simp [h1, h3], by simp [h2, h4], .cons h12 h34⟩
end

/-- The value of a well-typed collection literal or datatype value, renamed, is its value under
the pulled-back interpretation. -/
private theorem denoteCollection_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (hop : OpRen a b on op op') (vt vt' : TyVarVal) (c : LConst)
    (hc : c.hasCon b = false) (hw : c.wt = true) :
    HEq (denoteCollection tc op vt (c.renCon a b on))
      (denoteCollection (pullTc a b tc) op' vt' c) := by
  have hw' : (c.renCon a b on).wt = true := (LConst.wt_renCon hab on c hc).trans hw
  unfold denoteCollection
  rw [dite_eq_left hw', dite_eq_left hw]
  refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
  have h := constVal_renCon (op := op) (op' := op') hab on hop c.sort c
    (LConst.sort_hasCon hab.2 c hc) hc
  rw [← LConst.sort_renCon hab.1 on c] at h
  exact heq_get (by rw [LConst.sort_renCon hab.1, sortDenote_pullTc hab.1]) h _ _

/-- **The denotation of a renamed well-typed constant is its denotation under the pulled-back
interpretation**, when it mentions no `b`. -/
theorem denoteConst_renCon (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (hop : OpRen a b on op op') (vt vt' : TyVarVal) (c : LConst)
    (hc : c.hasCon b = false) (hw : c.wt = true) :
    HEq (denoteConst tc op vt (c.renCon a b on)) (denoteConst (pullTc a b tc) op' vt' c) := by
  cases c with
  | intConst | boolConst | rationalConst | bitvecConst => rfl
  | strConst c x => exact heq_ofStrOf c x
  | mapConst k v d es =>
    rcases es with ⟨es⟩
    exact denoteCollection_renCon hab on hop vt vt' _ hc hw
  | sequenceConst e es =>
    rcases es with ⟨es⟩
    exact denoteCollection_renCon hab on hop vt vt' _ hc hw
  | dataConst n as s es =>
    rcases es with ⟨es⟩
    exact denoteCollection_renCon hab on hop vt vt' _ hc hw

/-! ### Renaming expressions -/

variable {T : LExprParams}

/-- The expression `e` with the sort `a` read as `b` in its annotations and its constants, and
each operator `o` read as `on o`. -/
@[expose] def LExpr.renSig (a b : String) (on : String → String) : LExprM T → LExprM T
  | .const m c => .const m (c.renCon a b on)
  | .op m o ty => .op m ⟨on o.name, o.metadata⟩ (ty.map (LMonoTy.renCon a b))
  | .bvar m i => .bvar m i
  | .read m x ty => .read m x (ty.map (LMonoTy.renCon a b))
  | .abs m n ty e => .abs m n (ty.map (LMonoTy.renCon a b)) (LExpr.renSig a b on e)
  | .quant m k n ty tr e =>
    .quant m k n (ty.map (LMonoTy.renCon a b)) (LExpr.renSig a b on tr) (LExpr.renSig a b on e)
  | .app m f x => .app m (LExpr.renSig a b on f) (LExpr.renSig a b on x)
  | .ite m c t e => .ite m (LExpr.renSig a b on c) (LExpr.renSig a b on t) (LExpr.renSig a b on e)
  | .eq m x y => .eq m (LExpr.renSig a b on x) (LExpr.renSig a b on y)

/-- An annotation or a constant of `e` mentions the sort `b`. -/
@[expose] def LExpr.hasCon (b : String) : LExprM T → Bool
  | .const _ c => c.hasCon b
  | .op _ _ ty | .read _ _ ty => ty.any (LMonoTy.hasCon b)
  | .bvar _ _ => false
  | .abs _ _ ty e => ty.any (LMonoTy.hasCon b) || LExpr.hasCon b e
  | .quant _ _ _ ty tr e => ty.any (LMonoTy.hasCon b) || LExpr.hasCon b tr || LExpr.hasCon b e
  | .app _ f x | .eq _ f x => LExpr.hasCon b f || LExpr.hasCon b x
  | .ite _ c t e => LExpr.hasCon b c || LExpr.hasCon b t || LExpr.hasCon b e

/-- The renaming keeps `bool`. -/
theorem LMonoTy.renCon_bool (hab : a ∉ reservedSortNames) : LMonoTy.bool.renCon a b = .bool := by
  have hna : "bool" ≠ a := fun h => hab (h ▸ by decide)
  simp [LMonoTy.bool, LMonoTy.renCon_tcons, hna]

/-- `bool` does not mention `b`. -/
theorem LMonoTy.hasCon_bool (hab : b ∉ reservedSortNames) : LMonoTy.bool.hasCon b = false := by
  have hnb : "bool" ≠ b := fun h => hab (h ▸ by decide)
  simp [LMonoTy.hasCon, LMonoTy.hasCon.list, hnb]

/-- The type of a well-typed constant that mentions no `b` mentions no `b`. -/
theorem LConst.ty_hasCon (hab : b ∉ reservedSortNames) {c : LConst} (h : c.hasCon b = false) :
    c.ty.hasCon b = false := by
  cases hw : c.wt
  · rw [LConst.ty_of_not_wt hw]; exact LMonoTy.hasCon_bool hab
  · rw [LConst.ty_of_wt hw]; exact LConst.sort_hasCon hab c h

/-- **Renaming keeps typing**, the types renamed, for expressions that mention no `b`. -/
theorem LExpr.hasTypeA_renSig (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) {Δ : List LMonoTy} {e : LExprM T} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ e τ) (he : e.hasCon b = false) :
    LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b)) (e.renSig a b on) (τ.renCon a b) := by
  induction h with
  | const hw =>
    simp only [LExpr.hasCon] at he
    rw [← LConst.ty_renCon hab on _ he]
    exact .const ((LConst.wt_renCon hab on _ he).trans hw)
  | op => exact .op
  | read => exact .read (fun c hc => by simp at hc)
  | bvar hl => exact .bvar (by simp [hl])
  | abs _ ih =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    rw [LMonoTy.renCon_arrow]
    exact .abs (ih he.2)
  | quant _ _ ih1 ih2 =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    rw [LMonoTy.renCon_bool hab.1]
    exact .quant (ih1 he.1.2) (LMonoTy.renCon_bool hab.1 ▸ ih2 he.2)
  | app _ _ ih1 ih2 =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    exact .app (LMonoTy.renCon_arrow a b _ _ ▸ ih1 he.1) (ih2 he.2)
  | ite _ _ _ ih1 ih2 ih3 =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    exact .ite (LMonoTy.renCon_bool hab.1 ▸ ih1 he.1.1) (ih2 he.1.2) (ih3 he.2)
  | eq _ _ ih1 ih2 =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    rw [LMonoTy.renCon_bool hab.1]
    exact .eq (ih1 he.1) (ih2 he.2)

/-- The type of an expression that mentions no `b`, in a context that mentions no `b`, mentions
no `b`. -/
theorem LExpr.HasTypeA.hasCon (hab : b ∉ reservedSortNames) {Δ : List LMonoTy}
    {e : LExprM T} {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ) (he : e.hasCon b = false)
    (hΔ : ∀ t ∈ Δ, t.hasCon b = false) : τ.hasCon b = false := by
  induction h with
  | const => exact LConst.ty_hasCon hab he
  | op | read => simpa [LExpr.hasCon] using he
  | bvar hl => exact hΔ _ (List.mem_of_getElem? hl)
  | abs _ ih =>
    simp only [LExpr.hasCon, Option.any_some, Bool.or_eq_false_iff] at he
    have := ih he.2 (by simpa using ⟨he.1, hΔ⟩)
    simp [LMonoTy.hasCon, LMonoTy.hasCon.list, he.1, this]
  | quant | eq => exact LMonoTy.hasCon_bool hab
  | app _ _ ih1 _ =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    have := ih1 he.1 hΔ
    simp only [LMonoTy.hasCon, LMonoTy.hasCon.list, Bool.or_eq_false_iff] at this
    exact this.2.2.1
  | ite _ _ _ _ ih2 _ =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    exact ih2 he.1.2 hΔ

/-- A type whose renaming is an arrow is an arrow. -/
theorem LMonoTy.renCon_eq_arrow {t x y : LMonoTy}
    (h : t.renCon a b = .arrow x y) :
    ∃ x' y', t = .arrow x' y' ∧ x = x'.renCon a b ∧ y = y'.renCon a b := by
  cases t with
  | ftvar | bitvec => simp [LMonoTy.renCon, LMonoTy.arrow] at h
  | tcons n args =>
    rw [LMonoTy.renCon_tcons] at h
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq] at h
    obtain ⟨hn, hargs⟩ := h
    rcases args with _ | ⟨x', _ | ⟨y', _ | ⟨_, _⟩⟩⟩ <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, reduceCtorEq, and_false, List.cons_ne_nil] at hargs
    simp only [List.cons_ne_nil, false_and, ite_false] at hn
    subst hn
    exact ⟨x', y', rfl, hargs.1.symm, hargs.2.symm⟩

/-- **Renaming reflects typing** for expressions and contexts that mention no `b`: a type of the
renamed expression is the renaming of a type of the expression. -/
theorem LExpr.hasTypeA_of_renSig (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) :
    ∀ (e : LExprM T) {Δ : List LMonoTy} {τ₀ : LMonoTy},
      LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b)) (e.renSig a b on) τ₀ →
      e.hasCon b = false → (∀ t ∈ Δ, t.hasCon b = false) →
      ∃ τ, LExpr.HasTypeA Δ e τ ∧ τ₀ = τ.renCon a b
  | .const m c, Δ, τ₀, h, he, _ => by
    simp only [LExpr.hasCon] at he
    cases h with
    | const hw =>
      exact ⟨c.ty, .const ((LConst.wt_renCon hab on c he).symm.trans hw),
        LConst.ty_renCon hab on c he⟩
  | .op m o ty, Δ, τ₀, h, _, _ => by
    cases ty with
    | none => cases h
    | some ty => cases h; exact ⟨ty, .op, rfl⟩
  | .read m x ty, Δ, τ₀, h, _, _ => by
    cases ty with
    | none => cases h
    | some ty => cases h; exact ⟨ty, .read (fun c hc => by simp at hc), rfl⟩
  | .bvar m i, Δ, τ₀, h, _, _ => by
    cases h with
    | bvar hl =>
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hl
      obtain ⟨t, ht, rfl⟩ := hl
      exact ⟨t, .bvar ht, rfl⟩
  | .abs m n ty body, Δ, τ₀, h, he, hΔ => by
    cases ty with
    | none => cases h
    | some aty =>
      simp only [LExpr.hasCon, Option.any_some, Bool.or_eq_false_iff] at he
      cases h with
      | abs hb =>
        obtain ⟨rty, hr, rfl⟩ := LExpr.hasTypeA_of_renSig hab on body (Δ := aty :: Δ) hb he.2
          (by simpa using ⟨he.1, hΔ⟩)
        exact ⟨.arrow aty rty, .abs hr, (LMonoTy.renCon_arrow a b _ _).symm⟩
  | .quant m k n ty tr body, Δ, τ₀, h, he, hΔ => by
    cases ty with
    | none => cases h
    | some qty =>
      simp only [LExpr.hasCon, Option.any_some, Bool.or_eq_false_iff] at he
      have hΔ' : ∀ t ∈ qty :: Δ, t.hasCon b = false := by simpa using ⟨he.1.1, hΔ⟩
      cases h with
      | quant htr hbody =>
        obtain ⟨_, htr', -⟩ := LExpr.hasTypeA_of_renSig hab on tr (Δ := qty :: Δ) htr he.1.2 hΔ'
        obtain ⟨τb, hb', hτb⟩ := LExpr.hasTypeA_of_renSig hab on body (Δ := qty :: Δ) hbody he.2 hΔ'
        have : τb = .bool := LMonoTy.renCon_inj (hb'.hasCon hab.2 he.2 hΔ')
          (LMonoTy.hasCon_bool hab.2) (hτb.symm.trans (LMonoTy.renCon_bool hab.1).symm)
        subst this
        exact ⟨.bool, .quant htr' hb', (LMonoTy.renCon_bool hab.1).symm⟩
  | .app m f x, Δ, τ₀, h, he, hΔ => by
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    cases h with
    | app hf hx =>
      obtain ⟨τf, hf', hτf⟩ := LExpr.hasTypeA_of_renSig hab on f hf he.1 hΔ
      obtain ⟨τx, hx', rfl⟩ := LExpr.hasTypeA_of_renSig hab on x hx he.2 hΔ
      obtain ⟨x', y', rfl, hx'', rfl⟩ := LMonoTy.renCon_eq_arrow hτf.symm
      have hfc := hf'.hasCon hab.2 he.1 hΔ
      simp only [LMonoTy.hasCon, LMonoTy.hasCon.list, Bool.or_eq_false_iff] at hfc
      have : τx = x' := LMonoTy.renCon_inj (hx'.hasCon hab.2 he.2 hΔ) hfc.2.1 hx''
      subst this
      exact ⟨y', .app hf' hx', rfl⟩
  | .ite m c t f, Δ, τ₀, h, he, hΔ => by
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    cases h with
    | ite hc ht hf =>
      obtain ⟨τc, hc', hτc⟩ := LExpr.hasTypeA_of_renSig hab on c hc he.1.1 hΔ
      obtain ⟨τt, ht', rfl⟩ := LExpr.hasTypeA_of_renSig hab on t ht he.1.2 hΔ
      obtain ⟨τf, hf', hτf⟩ := LExpr.hasTypeA_of_renSig hab on f hf he.2 hΔ
      have h1 : τc = .bool := LMonoTy.renCon_inj (hc'.hasCon hab.2 he.1.1 hΔ)
        (LMonoTy.hasCon_bool hab.2) (hτc.symm.trans (LMonoTy.renCon_bool hab.1).symm)
      have h2 : τf = τt := LMonoTy.renCon_inj (hf'.hasCon hab.2 he.2 hΔ)
        (ht'.hasCon hab.2 he.1.2 hΔ) hτf.symm
      subst h1 h2
      exact ⟨τf, .ite hc' ht' hf', rfl⟩
  | .eq m x y, Δ, τ₀, h, he, hΔ => by
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    cases h with
    | eq hx hy =>
      obtain ⟨τx, hx', hτx⟩ := LExpr.hasTypeA_of_renSig hab on x hx he.1 hΔ
      obtain ⟨τy, hy', hτy⟩ := LExpr.hasTypeA_of_renSig hab on y hy he.2 hΔ
      have : τy = τx := LMonoTy.renCon_inj (hy'.hasCon hab.2 he.2 hΔ)
        (hx'.hasCon hab.2 he.1 hΔ) (hτy.symm.trans hτx)
      subst this
      exact ⟨.bool, .eq hx' hy', (LMonoTy.renCon_bool hab.1).symm⟩

/-! ### Denotations of renamed expressions -/

/-- Denotations of an expression at equal types are heterogeneously equal. -/
theorem denote_heq_type {fv : FreeVarVal T tc} {vt : TyVarVal} {Δ : List LMonoTy}
    {bv : BVarVal tc vt Δ} {e : LExprM T} {τ₁ τ₂ : LMonoTy} (hτ : τ₁ = τ₂)
    (h₁ : LExpr.HasTypeA Δ e τ₁) (h₂ : LExpr.HasTypeA Δ e τ₂) :
    HEq (LExpr.denote tc op fv vt bv e τ₁ h₁) (LExpr.denote tc op fv vt bv e τ₂ h₂) := by
  subst hτ; rfl

/-- A type, renamed, denotes under the renamed valuation what it denotes under the pulled-back
interpretation. -/
theorem tyDenote_renCon (hab : a ∉ reservedSortNames) (vt' : TyVarVal) (τ : LMonoTy) :
    TyDenote tc (fun x => (vt' x).renCon a b) (τ.renCon a b) = TyDenote (pullTc a b tc) vt' τ := by
  simp only [TyDenote]
  rw [LMonoTy.substTyVars_renCon, sortDenote_pullTc hab]

/-- Bound-variable valuations related at each index, extended by related values. -/
private theorem bv_cons {vt' : TyVarVal} {Δ : List LMonoTy}
    {bv : BVarVal tc (fun x => (vt' x).renCon a b) (Δ.map (LMonoTy.renCon a b))}
    {bv' : BVarVal (pullTc a b tc) vt' Δ}
    (hbv : ∀ i t (h₁ : Δ[i]? = some t) (h₂ : (Δ.map (LMonoTy.renCon a b))[i]? = some (t.renCon a b)),
      HEq (bv.get i h₂) (bv'.get i h₁))
    {t : LMonoTy} {x : TyDenote tc (fun x => (vt' x).renCon a b) (t.renCon a b)}
    {x' : TyDenote (pullTc a b tc) vt' t} (hx : HEq x x') :
    ∀ i u (h₁ : (t :: Δ)[i]? = some u)
      (h₂ : ((t :: Δ).map (LMonoTy.renCon a b))[i]? = some (u.renCon a b)),
      HEq ((HList.cons (f := TyDenote tc (fun x => (vt' x).renCon a b)) x bv).get i h₂)
        ((HList.cons (f := TyDenote (pullTc a b tc) vt') x' bv').get i h₁)
  | 0, u, h₁, h₂ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁
    subst h₁
    simp only [HList.get]
    exact hx
  | i + 1, u, h₁, h₂ => by
    simp only [HList.get]
    exact hbv i u h₁ h₂

/-- **The denotation of a renamed expression is the denotation of the expression under the
pulled-back interpretation**, for an expression that mentions no `b`: the type-variable
valuation renamed, bound variables related at each index, and the free-variable valuations
related at the free variables of the expression. -/
private theorem denote_renSig_aux (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (hop : OpRen a b on op op') {fv : FreeVarVal T tc}
    {fv' : FreeVarVal T (pullTc a b tc)} {vt' : TyVarVal} {Δ : List LMonoTy}
    {bv' : BVarVal (pullTc a b tc) vt' Δ} {e : LExprM T} {τ : LMonoTy}
    {h : LExpr.HasTypeA Δ e τ} {v' : TyDenote (pullTc a b tc) vt' τ}
    (hd : Denotes (pullTc a b tc) op' fv' vt' bv' e τ h v') :
    ∀ (bv : BVarVal tc (fun x => (vt' x).renCon a b) (Δ.map (LMonoTy.renCon a b))),
      (∀ i t (h₁ : Δ[i]? = some t)
        (h₂ : (Δ.map (LMonoTy.renCon a b))[i]? = some (t.renCon a b)),
        HEq (bv.get i h₂) (bv'.get i h₁)) →
      e.hasCon b = false →
      (∀ x ty, (x, some ty) ∈ e.freeVars →
        HEq (fv x ((ty.renCon a b).substTyVars fun x => (vt' x).renCon a b))
          (fv' x (ty.substTyVars vt'))) →
      ∀ hg : LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b)) (e.renSig a b on) (τ.renCon a b),
      HEq (LExpr.denote tc op fv (fun x => (vt' x).renCon a b) bv (e.renSig a b on) (τ.renCon a b) hg)
        v' := by
  have hT : ∀ τ, TyDenote tc (fun x => (vt' x).renCon a b) (τ.renCon a b) =
      TyDenote (pullTc a b tc) vt' τ := tyDenote_renCon hab.1 vt'
  have hB : TyDenote tc (fun x => (vt' x).renCon a b) (LMonoTy.bool) = Bool := rfl
  induction hd with
  | const bv' =>
    rename_i Δ m c h₀
    intro bv _ he _ hg
    simp only [LExpr.hasCon] at he
    have hw := HasTypeA.const_wt h₀
    refine (denote_heq_type (LConst.ty_renCon hab on c he).symm hg
      (.const ((LConst.wt_renCon hab on c he).trans hw))).trans ?_
    show HEq (LExpr.denote tc op fv _ bv (.const m (c.renCon a b on)) _ _) _
    rw [denote_const]
    exact denoteConst_renCon hab on hop _ vt' c he hw
  | op bv' =>
    rename_i Δ m o ty h₀
    intro bv _ _ _ hg
    have := hop o.name (ty.substTyVars vt')
    rw [← LMonoTy.substTyVars_renCon] at this
    show HEq (LExpr.denote tc op fv _ bv
      (.op m ⟨on o.name, o.metadata⟩ (some (ty.renCon a b))) _ hg) _
    rw [denote_op tc op fv _ bv hg]
    exact this.symm
  | read bv' =>
    rename_i Δ m x ty h₀ _ _ _ _ _
    intro bv _ _ hfv hg
    show HEq (LExpr.denote tc op fv _ bv (.read m x (some (ty.renCon a b))) _ hg) _
    rw [denote_fvar tc op fv _ bv hg]
    exact hfv x ty (by simp)
  | bvar bv' =>
    rename_i Δ m i τ hl h₀
    intro bv hbv _ _ hg
    show HEq (LExpr.denote tc op fv _ bv (.bvar m i) _ hg) _
    rw [denote_bvar tc op fv _ bv hg]
    exact hbv i τ hl _
  | abs bv' hf ih =>
    rename_i Δ m name aty rty body h_body h₀ f
    intro bv hbv he hfv hg
    simp only [LExpr.hasCon, Option.any_some, Bool.or_eq_false_iff] at he
    have hb' : LExpr.HasTypeA (aty.renCon a b :: Δ.map (LMonoTy.renCon a b)) (body.renSig a b on)
        (rty.renCon a b) := LExpr.hasTypeA_renSig hab on h_body he.2
    have habs : LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b))
        (.abs m name (some (aty.renCon a b)) (body.renSig a b on))
        (.arrow (aty.renCon a b) (rty.renCon a b)) := .abs hb'
    refine (denote_heq_type (LMonoTy.renCon_arrow a b aty rty) hg habs).trans ?_
    show HEq (LExpr.denote tc op fv _ bv
      (.abs m name (some (aty.renCon a b)) (body.renSig a b on)) _ habs) _
    rw [denote_abs bv hb' habs]
    refine heq_fun (hT aty) (hT rty) fun x x' hx => ?_
    exact ih x' (.cons x bv) (bv_cons hbv hx) he.2 (fun y ty hy => hfv y ty (by simpa using hy)) hb'
  | app bv' hfn harg ihf iha =>
    rename_i Δ m fn arg aty τ h_fn h_arg h₀ vf va
    intro bv hbv he hfv hg
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    have hf' := LExpr.hasTypeA_renSig hab on h_fn he.1
    rw [LMonoTy.renCon_arrow] at hf'
    have ha' := LExpr.hasTypeA_renSig hab on h_arg he.2
    show HEq (LExpr.denote tc op fv _ bv (.app m (fn.renSig a b on) (arg.renSig a b on)) _ hg) _
    rw [denote_app bv hf' ha' hg]
    refine heq_app (hT aty) (hT τ) ?_ (iha bv hbv he.2
      (fun y ty hy => hfv y ty (by simp [hy])) ha')
    refine (denote_heq_type (LMonoTy.renCon_arrow a b aty τ).symm hf'
      (LExpr.hasTypeA_renSig hab on h_fn he.1)).trans ?_
    exact ihf bv hbv he.1 (fun y ty hy => hfv y ty (by simp [hy])) _
  | ite_true bv' hc ht ihc iht =>
    rename_i Δ m c t e τ h_c h_t h₀ v
    intro bv hbv he hfv hg
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    have h_e := (HasTypeA.ite_inv h₀).2.2
    have hc' := LExpr.hasTypeA_renSig hab on h_c he.1.1
    rw [LMonoTy.renCon_bool hab.1] at hc'
    have ht' := LExpr.hasTypeA_renSig hab on h_t he.1.2
    have he' := LExpr.hasTypeA_renSig hab on h_e he.2
    show HEq (LExpr.denote tc op fv _ bv
      (.ite m (c.renSig a b on) (t.renSig a b on) (e.renSig a b on)) _ hg) _
    rw [denote_ite bv hc' ht' he' hg]
    have h1 := (denote_heq_type (LMonoTy.renCon_bool hab.1).symm hc'
      (LExpr.hasTypeA_renSig hab on h_c he.1.1)).trans
      (ihc bv hbv he.1.1 (fun y ty hy => hfv y ty (by simp [hy])) _)
    rw [eq_of_heq h1]
    exact iht bv hbv he.1.2 (fun y ty hy => hfv y ty (by simp [hy])) ht'
  | ite_false bv' hc he ihc ihe =>
    rename_i Δ m c t e τ h_c h_e h₀ v
    intro bv hbv hn hfv hg
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at hn
    have h_t := (HasTypeA.ite_inv h₀).2.1
    have hc' := LExpr.hasTypeA_renSig hab on h_c hn.1.1
    rw [LMonoTy.renCon_bool hab.1] at hc'
    have ht' := LExpr.hasTypeA_renSig hab on h_t hn.1.2
    have he' := LExpr.hasTypeA_renSig hab on h_e hn.2
    show HEq (LExpr.denote tc op fv _ bv
      (.ite m (c.renSig a b on) (t.renSig a b on) (e.renSig a b on)) _ hg) _
    rw [denote_ite bv hc' ht' he' hg]
    have h1 := (denote_heq_type (LMonoTy.renCon_bool hab.1).symm hc'
      (LExpr.hasTypeA_renSig hab on h_c hn.1.1)).trans
      (ihc bv hbv hn.1.1 (fun y ty hy => hfv y ty (by simp [hy])) _)
    rw [eq_of_heq h1]
    exact ihe bv hbv hn.2 (fun y ty hy => hfv y ty (by simp [hy])) he'
  | eq_true bv' h1 h2 ih1 ih2 =>
    rename_i Δ m e1 e2 τ' h_1 h_2 h₀ v
    intro bv hbv he hfv hg
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    have h1' := LExpr.hasTypeA_renSig hab on h_1 he.1
    have h2' := LExpr.hasTypeA_renSig hab on h_2 he.2
    have hq : LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b))
        (.eq m (e1.renSig a b on) (e2.renSig a b on)) .bool := .eq h1' h2'
    refine (denote_heq_type (LMonoTy.renCon_bool hab.1) hg hq).trans ?_
    show HEq (LExpr.denote tc op fv _ bv (.eq m (e1.renSig a b on) (e2.renSig a b on)) _ hq) _
    rw [denote_eq_true bv h1' h2' hq (eq_of_heq ((ih1 bv hbv he.1
      (fun y ty hy => hfv y ty (by simp [hy])) h1').trans
      (ih2 bv hbv he.2 (fun y ty hy => hfv y ty (by simp [hy])) h2').symm))]
    rfl
  | eq_false bv' h1 h2 hne ih1 ih2 =>
    rename_i Δ m e1 e2 τ' h_1 h_2 h₀ v1 v2
    intro bv hbv he hfv hg
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    have h1' := LExpr.hasTypeA_renSig hab on h_1 he.1
    have h2' := LExpr.hasTypeA_renSig hab on h_2 he.2
    have hq : LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b))
        (.eq m (e1.renSig a b on) (e2.renSig a b on)) .bool := .eq h1' h2'
    refine (denote_heq_type (LMonoTy.renCon_bool hab.1) hg hq).trans ?_
    show HEq (LExpr.denote tc op fv _ bv (.eq m (e1.renSig a b on) (e2.renSig a b on)) _ hq) _
    rw [denote_eq_false bv h1' h2' hq fun e => hne (eq_of_heq ((ih1 bv hbv he.1
      (fun y ty hy => hfv y ty (by simp [hy])) h1').symm.trans
      ((heq_of_eq e).trans (ih2 bv hbv he.2
        (fun y ty hy => hfv y ty (by simp [hy])) h2'))))]
    rfl
  | quant_all_true bv' hall ih =>
    rename_i Δ m name qty tr body h_body h₀
    intro bv hbv he hfv hg
    simp only [LExpr.hasCon, Option.any_some, Bool.or_eq_false_iff] at he
    have hb' := LExpr.hasTypeA_renSig hab on h_body he.2
    rw [LMonoTy.renCon_bool hab.1] at hb'
    have hq : LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b))
        (.quant m .all name (some (qty.renCon a b)) (tr.renSig a b on) (body.renSig a b on)) .bool := by
      obtain ⟨_, _, htr, _⟩ := HasTypeA.quant_inv h₀
      exact .quant (LExpr.hasTypeA_renSig hab on htr he.1.2) hb'
    refine (denote_heq_type (LMonoTy.renCon_bool hab.1) hg hq).trans ?_
    show HEq (LExpr.denote tc op fv _ bv
      (.quant m .all name (some (qty.renCon a b)) (tr.renSig a b on) (body.renSig a b on)) _ hq) _
    have hall' : ∀ x, LExpr.denote tc op fv _ (.cons x bv) (body.renSig a b on) .bool hb' =
        true := fun x =>
      eq_of_heq ((denote_heq_type (LMonoTy.renCon_bool hab.1).symm hb'
        (LExpr.hasTypeA_renSig hab on h_body he.2)).trans
        (ih _ (.cons x bv) (bv_cons hbv (cast_heq (hT qty) x).symm) he.2
          (fun y ty hy => hfv y ty (by simp [hy])) _))
    rw [denote_quant_all_true bv hb' hq hall']
    rfl
  | quant_all_false bv' w hw ih =>
    rename_i Δ m name qty tr body h_body h₀
    intro bv hbv he hfv hg
    simp only [LExpr.hasCon, Option.any_some, Bool.or_eq_false_iff] at he
    have hb' := LExpr.hasTypeA_renSig hab on h_body he.2
    rw [LMonoTy.renCon_bool hab.1] at hb'
    have hq : LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b))
        (.quant m .all name (some (qty.renCon a b)) (tr.renSig a b on) (body.renSig a b on)) .bool := by
      obtain ⟨_, _, htr, _⟩ := HasTypeA.quant_inv h₀
      exact .quant (LExpr.hasTypeA_renSig hab on htr he.1.2) hb'
    refine (denote_heq_type (LMonoTy.renCon_bool hab.1) hg hq).trans ?_
    show HEq (LExpr.denote tc op fv _ bv
      (.quant m .all name (some (qty.renCon a b)) (tr.renSig a b on) (body.renSig a b on)) _ hq) _
    have hx := cast_heq (hT qty).symm w
    rw [denote_quant_all_false bv hb' hq _ (eq_of_heq ((denote_heq_type
      (LMonoTy.renCon_bool hab.1).symm hb' (LExpr.hasTypeA_renSig hab on h_body he.2)).trans
      (ih (.cons _ bv) (bv_cons hbv hx) he.2
        (fun y ty hy => hfv y ty (by simp [hy])) _)))]
    rfl
  | quant_exist_true bv' w hw ih =>
    rename_i Δ m name qty tr body h_body h₀
    intro bv hbv he hfv hg
    simp only [LExpr.hasCon, Option.any_some, Bool.or_eq_false_iff] at he
    have hb' := LExpr.hasTypeA_renSig hab on h_body he.2
    rw [LMonoTy.renCon_bool hab.1] at hb'
    have hq : LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b))
        (.quant m .exist name (some (qty.renCon a b)) (tr.renSig a b on) (body.renSig a b on)) .bool := by
      obtain ⟨_, _, htr, _⟩ := HasTypeA.quant_inv h₀
      exact .quant (LExpr.hasTypeA_renSig hab on htr he.1.2) hb'
    refine (denote_heq_type (LMonoTy.renCon_bool hab.1) hg hq).trans ?_
    show HEq (LExpr.denote tc op fv _ bv
      (.quant m .exist name (some (qty.renCon a b)) (tr.renSig a b on) (body.renSig a b on)) _ hq) _
    have hx := cast_heq (hT qty).symm w
    rw [denote_quant_exist_true bv hb' hq _ (eq_of_heq ((denote_heq_type
      (LMonoTy.renCon_bool hab.1).symm hb' (LExpr.hasTypeA_renSig hab on h_body he.2)).trans
      (ih (.cons _ bv) (bv_cons hbv hx) he.2
        (fun y ty hy => hfv y ty (by simp [hy])) _)))]
    rfl
  | quant_exist_false bv' hall ih =>
    rename_i Δ m name qty tr body h_body h₀
    intro bv hbv he hfv hg
    simp only [LExpr.hasCon, Option.any_some, Bool.or_eq_false_iff] at he
    have hb' := LExpr.hasTypeA_renSig hab on h_body he.2
    rw [LMonoTy.renCon_bool hab.1] at hb'
    have hq : LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b))
        (.quant m .exist name (some (qty.renCon a b)) (tr.renSig a b on) (body.renSig a b on)) .bool := by
      obtain ⟨_, _, htr, _⟩ := HasTypeA.quant_inv h₀
      exact .quant (LExpr.hasTypeA_renSig hab on htr he.1.2) hb'
    refine (denote_heq_type (LMonoTy.renCon_bool hab.1) hg hq).trans ?_
    show HEq (LExpr.denote tc op fv _ bv
      (.quant m .exist name (some (qty.renCon a b)) (tr.renSig a b on) (body.renSig a b on)) _ hq) _
    have hall' : ∀ x, LExpr.denote tc op fv _ (.cons x bv) (body.renSig a b on) .bool hb' =
        false := fun x =>
      eq_of_heq ((denote_heq_type (LMonoTy.renCon_bool hab.1).symm hb'
        (LExpr.hasTypeA_renSig hab on h_body he.2)).trans
        (ih _ (.cons x bv) (bv_cons hbv (cast_heq (hT qty) x).symm) he.2
          (fun y ty hy => hfv y ty (by simp [hy])) _))
    rw [denote_quant_exist_false bv hb' hq hall']
    rfl

/-- **The denotation of a renamed expression is the denotation of the expression under the
pulled-back interpretation**, for an expression that mentions no `b`: the type-variable valuation
renamed, bound variables related at each index, and the free-variable valuations related at the
free variables of the expression. -/
theorem denote_renSig (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames)
    (on : String → String) (hop : OpRen a b on op op') {fv : FreeVarVal T tc}
    {fv' : FreeVarVal T (pullTc a b tc)} {vt' : TyVarVal} {Δ : List LMonoTy}
    {bv' : BVarVal (pullTc a b tc) vt' Δ}
    {bv : BVarVal tc (fun x => (vt' x).renCon a b) (Δ.map (LMonoTy.renCon a b))}
    (hbv : ∀ i t (h₁ : Δ[i]? = some t)
      (h₂ : (Δ.map (LMonoTy.renCon a b))[i]? = some (t.renCon a b)),
      HEq (bv.get i h₂) (bv'.get i h₁))
    {e : LExprM T} (he : e.hasCon b = false)
    (hfv : ∀ x ty, (x, some ty) ∈ e.freeVars →
      HEq (fv x ((ty.renCon a b).substTyVars fun x => (vt' x).renCon a b))
        (fv' x (ty.substTyVars vt')))
    {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ)
    (hg : LExpr.HasTypeA (Δ.map (LMonoTy.renCon a b)) (e.renSig a b on) (τ.renCon a b)) :
    HEq (LExpr.denote tc op fv (fun x => (vt' x).renCon a b) bv (e.renSig a b on) (τ.renCon a b) hg)
      (LExpr.denote (pullTc a b tc) op' fv' vt' bv' e τ h) :=
  denote_renSig_aux hab on hop (denote_Denotes _ _ _ _ _ _ _ h) bv hbv he hfv hg

/-! ### Evaluation of renamed expressions -/

/-- The free variables of a renamed expression are the expression's, their annotations
renamed. -/
theorem LExpr.freeVars_renSig (on : String → String) (e : LExprM T) :
    (e.renSig a b on).freeVars = e.freeVars.map fun p => (p.1, p.2.map (LMonoTy.renCon a b)) := by
  induction e <;> simp_all [LExpr.renSig]

/-- Annotating a renamed expression with renamed annotations is renaming the annotated
expression. -/
theorem LExpr.annotateFvars_renSig (on : String → String)
    (ann : Identifier T.IDMeta → Option LMonoTy) (e : LExprM T) :
    (e.renSig a b on).annotateFvars (fun x => (ann x).map (LMonoTy.renCon a b)) =
      (e.annotateFvars ann).renSig a b on := by
  induction e with
  | read m x ty =>
    simp only [LExpr.renSig, LExpr.annotateFvars, LocShape.toVar?_identifier,
      LocShape.mapChildren_identifier]
    cases ann x <;> rfl
  | _ => simp_all [LExpr.renSig]

/-- An annotated expression mentions `b` only where the expression or the annotations do. -/
theorem LExpr.hasCon_annotateFvars {ann : Identifier T.IDMeta → Option LMonoTy}
    (hann : ∀ x t, ann x = some t → t.hasCon b = false) :
    ∀ e : LExprM T, e.hasCon b = false → (e.annotateFvars ann).hasCon b = false := by
  intro e he
  induction e with
  | read m x ty =>
    simp only [LExpr.annotateFvars, LExpr.hasCon] at he ⊢
    cases h : ann x with
    | none => simpa [h] using he
    | some t => simpa [h] using hann x t h
  | _ => simp_all [LExpr.hasCon]

/-- A type constructor applied to types is ground exactly when the types are. -/
theorem LMonoTy.isGround_tcons {n : String} {args : List LMonoTy} :
    (LMonoTy.tcons n args).IsGround ↔ ∀ t ∈ args, t.IsGround := by
  have key : ∀ as : List LMonoTy,
      LSort.toMonoTy.map (LMonoTy.substTyVars.map refTyVarVal as) = as ↔
        ∀ t ∈ as, t.IsGround := by
    intro as
    induction as with
    | nil => simp [LSort.toMonoTy.map, LMonoTy.substTyVars.map]
    | cons t ts ih =>
      simp only [LMonoTy.substTyVars.map, LSort.toMonoTy.map, List.cons.injEq, ih,
        List.mem_cons, forall_eq_or_imp]
  simp only [LMonoTy.IsGround, LMonoTy.substTyVars, LSort.toMonoTy, LMonoTy.tcons.injEq,
    true_and]
  exact key args

/-- A type is ground exactly when its renaming is. -/
theorem LMonoTy.isGround_renCon : ∀ τ : LMonoTy, (τ.renCon a b).IsGround ↔ τ.IsGround
  | .ftvar _ => Iff.rfl
  | .bitvec _ => Iff.rfl
  | .tcons n args => by
    rw [LMonoTy.renCon_tcons, LMonoTy.isGround_tcons, LMonoTy.isGround_tcons]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun t _ => LMonoTy.isGround_renCon t

/-- Values related by the renaming: a value under the interpretation `tc`, and one under the
interpretation pulled back from it, whose sort mentions no `b` and renames to the first's sort,
with the same element. -/
structure ValRen (a b : String) (tc : TyConstrInterp) (v v' : SemValue) : Prop where
  /-- The first value is one of `tc`. -/
  tc_eq : v.tc = tc
  /-- The second value is one of the interpretation pulled back from `tc`. -/
  tc_eq' : v'.tc = pullTc a b tc
  /-- The second value's sort mentions no `b`. -/
  hasCon : v'.sort.hasCon b = false
  /-- The first value's sort is the renaming of the second's. -/
  sort : v.sort = v'.sort.renCon a b
  /-- The two values have the same element. -/
  val : HEq v.val v'.val

/-- Denotations of equal expressions are heterogeneously equal. -/
theorem denote_heq_expr {fv : FreeVarVal T tc} {vt : TyVarVal} {e₁ e₂ : LExprM T}
    {τ : LMonoTy} (he : e₁ = e₂) (h₁ : LExpr.HasTypeA [] e₁ τ) (h₂ : LExpr.HasTypeA [] e₂ τ) :
    HEq (LExpr.denote tc op fv vt .nil e₁ τ h₁) (LExpr.denote tc op fv vt .nil e₂ τ h₂) := by
  subst he; rfl

/-- The interpretation of the factory `M'` is the one of `M` pulled back along the signature
renaming: its type constructors, its operators, and its type-variable valuation renamed. -/
structure ModelRen [DecidableEq T.IDMeta] (a b : String) (on : String → String)
    (M M' : ModeledFactory T) : Prop where
  /-- The type constructors are pulled back. -/
  tc : M'.model.tcInterp = pullTc a b M.model.tcInterp
  /-- Each operator at each sort denotes what its renaming denotes at the renamed sort. -/
  op : ∀ n s, HEq (M'.model.opInterp n s) (M.model.opInterp (on n) (s.renCon a b))
  /-- The type-variable valuation is renamed. -/
  tyVar : ∀ x, M.tyVarVal x = (M'.tyVarVal x).renCon a b

/-- Two options related by `Option.Rel` are both `none`, or both `some` of related values. -/
theorem option_rel_cases {α β : Type _} {r : α → β → Prop} {o : Option α} {o' : Option β}
    (h : Option.Rel r o o') : (o = none ∧ o' = none) ∨ ∃ v v', o = some v ∧ o' = some v' ∧ r v v' := by
  cases h <;> simp_all

/-- The element of a value related by the renaming, read at the renamed sort. -/
private theorem fvarVal_heq_ren {tc : TyConstrInterp} [TyConstrInterp.AllInhabited tc]
    [TyConstrInterp.AllInhabited (pullTc a b tc)] {σ σ' : ValStore T} {x : Identifier T.IDMeta}
    {v v' : SemValue} (hv : σ x = some v) (hv' : σ' x = some v') (hr : ValRen a b tc v v') :
    HEq (σ.fvarVal tc x (v'.sort.renCon a b)) (σ'.fvarVal (pullTc a b tc) x v'.sort) := by
  obtain ⟨tc₁, s₁, x₁⟩ := v
  obtain ⟨tc₂, s₂, x₂⟩ := v'
  obtain ⟨h1, h2, -, h3, h4⟩ := hr
  simp only at h1 h2 h3 h4
  subst h1 h2 h3
  rw [ValStore.fvarVal_of_eq hv, ValStore.fvarVal_of_eq hv']
  exact h4

/-- **Evaluation of a renamed expression is evaluation of the expression under the pulled-back
interpretation**, in stores related value by value (`ValRen`), for an expression that mentions
no `b`: both have no value, or both have related values. -/
theorem denoteEval_renSig [DecidableEq T.IDMeta]
    (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames) (on : String → String)
    {M M' : ModeledFactory T} (hM : ModelRen a b on M M') {σ σ' : ValStore T}
    (hσ : ∀ x, Option.Rel (ValRen a b M.model.tcInterp) (σ x) (σ' x)) {e : LExprM T}
    (he : e.hasCon b = false) :
    Option.Rel (ValRen a b M.model.tcInterp) ((e.renSig a b on).denoteEval M σ)
      (e.denoteEval M' σ') := by
  have hσ' : ∀ x, (σ x = none ∧ σ' x = none) ∨
      ∃ v v', σ x = some v ∧ σ' x = some v' ∧ ValRen a b M.model.tcInterp v v' :=
    fun x => option_rel_cases (hσ x)
  have hann : σ.ann = fun x => (σ'.ann x).map (LMonoTy.renCon a b) := by
    funext x
    simp only [ValStore.ann]
    rcases hσ' x with ⟨h1, h2⟩ | ⟨v, v', h1, h2, hv⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]; simp only [Option.map_some, hv.sort, LSort.toMonoTy_renCon]
  have hvars : LExpr.LExpr.getVars (e.renSig a b on) = LExpr.LExpr.getVars e := by
    simp [getVars_eq_freeVars_idents, LExpr.freeVars_renSig]
  have hdef : σ.Defines M.model.tcInterp (e.renSig a b on) ↔ σ'.Defines M'.model.tcInterp e := by
    simp only [ValStore.Defines, hvars, hM.tc]
    refine forall₂_congr fun x _ => ⟨fun ⟨v, hv, _⟩ => ?_, fun ⟨v', hv', _⟩ => ?_⟩
    · rcases hσ' x with ⟨h1, -⟩ | ⟨v₁, v', h1, h2, hr⟩
      · rw [h1] at hv; cases hv
      · exact ⟨v', h2, hr.tc_eq'⟩
    · rcases hσ' x with ⟨-, h2⟩ | ⟨v, v₁, h1, h2, hr⟩
      · rw [h2] at hv'; cases hv'
      · exact ⟨v, h1, hr.tc_eq⟩
  have hannc : ∀ x t, σ'.ann x = some t → t.hasCon b = false := by
    intro x t ht
    simp only [ValStore.ann, Option.map_eq_some_iff] at ht
    obtain ⟨v', hv', rfl⟩ := ht
    rcases hσ' x with ⟨-, h2⟩ | ⟨v, v₁, -, h2, hr⟩
    · rw [h2] at hv'; cases hv'
    · rw [h2] at hv'; cases hv'; exact hr.hasCon
  have he' := LExpr.hasCon_annotateFvars hannc e he
  have hcomm : (e.renSig a b on).annotateFvars σ.ann = (e.annotateFvars σ'.ann).renSig a b on := by
    rw [hann]; exact LExpr.annotateFvars_renSig on σ'.ann e
  cases h' : e.denoteEval M' σ' with
  | none =>
    cases h : (e.renSig a b on).denoteEval M σ
    · exact .none
    · exfalso
      obtain ⟨hd, τ₀, hτ₀, hg, -⟩ := LExpr.denoteEval_eq_some_iff.1 h
      rw [hcomm] at hτ₀
      obtain ⟨τ', hτ', rfl⟩ := LExpr.hasTypeA_of_renSig hab on _ (Δ := []) hτ₀ he' nofun
      have := LExpr.denoteEval_eq_some_iff (M := M') (σ := σ') (e := e).2
        ⟨hdef.1 hd, τ', hτ', (LMonoTy.isGround_renCon τ').1 hg, rfl⟩
      rw [h'] at this
      cases this
  | some v' =>
    obtain ⟨hd', τ', hτ', hg', rfl⟩ := LExpr.denoteEval_eq_some_iff.1 h'
    have hτ := LExpr.hasTypeA_renSig hab on hτ' he'
    rw [← hcomm] at hτ
    rw [LExpr.denoteEval_eq_some_iff (M := M) (σ := σ) (e := e.renSig a b on) |>.2
      ⟨hdef.2 hd', τ'.renCon a b, hτ, (LMonoTy.isGround_renCon τ').2 hg', rfl⟩]
    have hτc := LExpr.HasTypeA.hasCon hab.2 hτ' he' nofun
    refine .some ⟨rfl, hM.tc, ?_, ?_, ?_⟩
    · simp only [LExpr.denoteEvalResult, LSort.hasCon]
      rw [← LMonoTy.IsGround.substTyVars_eq hg' refTyVarVal, hg']
      exact hτc
    · simp only [LExpr.denoteEvalResult]
      rw [show M.tyVarVal = fun x => (M'.tyVarVal x).renCon a b from funext hM.tyVar]
      exact LMonoTy.substTyVars_renCon a b M'.tyVarVal τ'
    · obtain ⟨F, ⟨tc, op, inh, i1, i2, i3⟩, vt⟩ := M
      obtain ⟨F', ⟨tc', op', inh', i1', i2', i3'⟩, vt'⟩ := M'
      obtain ⟨htc, hop, hvt⟩ := hM
      simp only at htc hop hvt hσ hσ' hdef hd' hτ hτ' ⊢
      subst htc
      obtain rfl : vt = fun x => (vt' x).renCon a b := funext hvt
      simp only [LExpr.denoteEvalResult]
      refine (denote_heq_expr hcomm hτ (LExpr.hasTypeA_renSig hab on hτ' he')).trans ?_
      refine denote_renSig hab on hop (bv := .nil) (bv' := .nil) nofun he' (fun x ty hx => ?_) hτ' _
      obtain ⟨⟨ty₀, hx₀⟩, hann'⟩ := LExpr.mem_freeVars_annotateFvars hx
      obtain ⟨v₁', hv₁', -⟩ := hd' x (by
        rw [getVars_eq_freeVars_idents]; exact List.mem_map.2 ⟨_, hx₀, rfl⟩)
      rcases hσ' x with ⟨-, h2⟩ | ⟨v₁, v₂, h1, h2, hr⟩
      · rw [h2] at hv₁'; cases hv₁'
      have hty : ty = v₂.sort.toMonoTy := Option.some.inj (hann' v₂.sort.toMonoTy (by simp [ValStore.ann, h2]))
      subst hty
      rw [LMonoTy.substTyVars_renCon, LSort.toMonoTy_substTyVars]
      exact fvarVal_heq_ren h1 h2 hr

/-! ### Renaming back -/

/-- Renaming `a` to `b` and back gives the type back, when it does not mention `b`. -/
theorem LMonoTy.renCon_renCon : ∀ t : LMonoTy, t.hasCon b = false →
    (t.renCon a b).renCon b a = t
  | .ftvar _, _ | .bitvec _, _ => rfl
  | .tcons n args, h => by
    simp only [LMonoTy.hasCon, LMonoTy.hasCon.list_eq, Bool.or_eq_false_iff, List.any_eq_false,
      Bool.not_eq_true] at h
    rw [LMonoTy.renCon_tcons, LMonoTy.renCon_tcons, List.map_map]
    have hargs : args.map (LMonoTy.renCon b a ∘ LMonoTy.renCon a b) = args := by
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun t ht => LMonoTy.renCon_renCon t (h.2 t ht)
    rw [hargs]
    by_cases he : args = [] <;> by_cases hna : n = a <;> simp_all

/-- Renaming `a` to a different `b` gives a type that does not mention `a`. -/
theorem LMonoTy.hasCon_renCon (hab : a ≠ b) : ∀ t : LMonoTy, (t.renCon a b).hasCon a = false
  | .ftvar _ | .bitvec _ => rfl
  | .tcons n args => by
    rw [LMonoTy.renCon_tcons]
    simp only [LMonoTy.hasCon, LMonoTy.hasCon.list_eq, Bool.or_eq_false_iff, List.any_eq_false,
      Bool.not_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨?_, fun t _ => LMonoTy.hasCon_renCon hab t⟩
    by_cases he : args = [] <;> by_cases hna : n = a <;> simp_all [Ne.symm hab]

/-- Renaming `a` to `b` and back gives the sort back, when it does not mention `b`. -/
theorem LSort.renCon_renCon {s : LSort} (h : s.hasCon b = false) : (s.renCon a b).renCon b a = s := by
  apply LSort.toMonoTy_injective
  rw [LSort.toMonoTy_renCon, LSort.toMonoTy_renCon]
  exact LMonoTy.renCon_renCon _ h

/-- Renaming `a` to a different `b` gives a sort that does not mention `a`. -/
theorem LSort.hasCon_renCon (hab : a ≠ b) (s : LSort) : (s.renCon a b).hasCon a = false := by
  simp only [LSort.hasCon, LSort.toMonoTy_renCon]
  exact LMonoTy.hasCon_renCon hab _

mutual
/-- The names of the operators of the datatype values of a constant. -/
@[expose] def LConst.dataNames : LConst → List String
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => []
  | .mapConst _ _ d ⟨es⟩ => LConst.dataNames d ++ LConst.dataNamesEntries es
  | .sequenceConst _ ⟨es⟩ => LConst.dataNamesElems es
  | .dataConst n _ _ ⟨es⟩ => n :: LConst.dataNamesElems es
/-- `LConst.dataNames` of the keys and values of map entries. -/
@[expose] def LConst.dataNamesEntries : List (LConst × LConst) → List String
  | [] => []
  | (x, y) :: rest => LConst.dataNames x ++ LConst.dataNames y ++ LConst.dataNamesEntries rest
/-- `LConst.dataNames` of the elements of a list. -/
@[expose] def LConst.dataNamesElems : List LConst → List String
  | [] => []
  | x :: rest => LConst.dataNames x ++ LConst.dataNamesElems rest
end

mutual
/-- Renaming `a` to `b` and back gives the constant back, when it mentions no `b` and the
names of its datatype values are kept by `on`. -/
theorem LConst.renCon_renCon (on : String → String) :
    ∀ c : LConst, c.hasCon b = false → (∀ n ∈ c.dataNames, on n = n) →
      (c.renCon a b id).renCon b a on = c
  | .intConst _, _, _ | .strConst _ _, _, _ | .rationalConst _, _, _ | .bitvecConst _ _, _, _
  | .boolConst _, _, _ => rfl
  | .mapConst k v d ⟨es⟩, h, hn => by
    simp only [LConst.hasCon, Bool.or_eq_false_iff] at h
    simp only [LConst.dataNames, List.mem_append] at hn
    simp only [LConst.renCon, LSort.renCon_renCon h.1.1.1, LSort.renCon_renCon h.1.1.2,
      LConst.renCon_renCon on d h.1.2 fun n h' => hn n (.inl h'),
      LConst.renConEntries_renCon on es h.2 fun n h' => hn n (.inr h')]
  | .sequenceConst s ⟨es⟩, h, hn => by
    simp only [LConst.hasCon, Bool.or_eq_false_iff] at h
    simp only [LConst.dataNames] at hn
    simp only [LConst.renCon, LSort.renCon_renCon h.1, LConst.renConElems_renCon on es h.2 hn]
  | .dataConst n as s ⟨es⟩, h, hn => by
    simp only [LConst.hasCon, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
    simp only [LConst.dataNames, List.mem_cons, forall_eq_or_imp] at hn
    simp only [LConst.renCon, List.map_map, id, hn.1, LSort.renCon_renCon h.1.2,
      LConst.renConElems_renCon on es h.2 hn.2]
    congr 1
    conv => rhs; rw [← List.map_id as]
    exact List.map_congr_left fun s hs => LSort.renCon_renCon (h.1.1 s hs)
/-- `LConst.renCon_renCon` for map entries. -/
theorem LConst.renConEntries_renCon (on : String → String) :
    ∀ es : List (LConst × LConst), LConst.hasConEntries b es = false →
      (∀ n ∈ LConst.dataNamesEntries es, on n = n) →
      LConst.renConEntries b a on (LConst.renConEntries a b id es) = es
  | [], _, _ => rfl
  | (x, y) :: rest, h, hn => by
    simp only [LConst.hasConEntries, Bool.or_eq_false_iff] at h
    simp only [LConst.dataNamesEntries, List.mem_append] at hn
    simp only [LConst.renConEntries, LConst.renCon_renCon on x h.1.1 fun n h' => hn n (.inl (.inl h')),
      LConst.renCon_renCon on y h.1.2 fun n h' => hn n (.inl (.inr h')),
      LConst.renConEntries_renCon on rest h.2 fun n h' => hn n (.inr h')]
/-- `LConst.renCon_renCon` for lists of constants. -/
theorem LConst.renConElems_renCon (on : String → String) :
    ∀ es : List LConst, LConst.hasConElems b es = false →
      (∀ n ∈ LConst.dataNamesElems es, on n = n) →
      LConst.renConElems b a on (LConst.renConElems a b id es) = es
  | [], _, _ => rfl
  | x :: rest, h, hn => by
    simp only [LConst.hasConElems, Bool.or_eq_false_iff] at h
    simp only [LConst.dataNamesElems, List.mem_append] at hn
    simp only [LConst.renConElems, LConst.renCon_renCon on x h.1 fun n h' => hn n (.inl h'),
      LConst.renConElems_renCon on rest h.2 fun n h' => hn n (.inr h')]
end

mutual
/-- Renaming `a` to a different `b` gives a constant that mentions no `a`. -/
theorem LConst.hasCon_renCon (hab : a ≠ b) (on : String → String) :
    ∀ c : LConst, (c.renCon a b on).hasCon a = false
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => rfl
  | .mapConst k v d ⟨es⟩ => by
    simp only [LConst.renCon, LConst.hasCon, LSort.hasCon_renCon hab,
      LConst.hasCon_renCon hab on d, LConst.hasConEntries_renCon hab on es, Bool.or_false]
  | .sequenceConst s ⟨es⟩ => by
    simp only [LConst.renCon, LConst.hasCon, LSort.hasCon_renCon hab,
      LConst.hasConElems_renCon hab on es, Bool.or_false]
  | .dataConst n as s ⟨es⟩ => by
    simp only [LConst.renCon, LConst.hasCon, LSort.hasCon_renCon hab,
      LConst.hasConElems_renCon hab on es, Bool.or_false, List.any_map]
    simp [Function.comp_def, LSort.hasCon_renCon hab]
/-- `LConst.hasCon_renCon` for map entries. -/
theorem LConst.hasConEntries_renCon (hab : a ≠ b) (on : String → String) :
    ∀ es : List (LConst × LConst), LConst.hasConEntries a (LConst.renConEntries a b on es) = false
  | [] => rfl
  | (x, y) :: rest => by
    simp only [LConst.renConEntries, LConst.hasConEntries, LConst.hasCon_renCon hab on x,
      LConst.hasCon_renCon hab on y, LConst.hasConEntries_renCon hab on rest, Bool.or_false]
/-- `LConst.hasCon_renCon` for lists of constants. -/
theorem LConst.hasConElems_renCon (hab : a ≠ b) (on : String → String) :
    ∀ es : List LConst, LConst.hasConElems a (LConst.renConElems a b on es) = false
  | [] => rfl
  | x :: rest => by
    simp only [LConst.renConElems, LConst.hasConElems, LConst.hasCon_renCon hab on x,
      LConst.hasConElems_renCon hab on rest, Bool.or_false]
end

/-- The names of the operators of `e`, those of the datatype values of its constants included. -/
@[expose] def LExpr.opNames : LExprM T → List String
  | .const _ c => c.dataNames
  | .op _ o _ => [o.name]
  | .bvar _ _ | .read _ _ _ => []
  | .abs _ _ _ e => LExpr.opNames e
  | .quant _ _ _ _ tr e => LExpr.opNames tr ++ LExpr.opNames e
  | .app _ f x | .eq _ f x => LExpr.opNames f ++ LExpr.opNames x
  | .ite _ c t e => LExpr.opNames c ++ LExpr.opNames t ++ LExpr.opNames e

/-- Renaming `a` to `b`, keeping the operators, and back gives the expression back, when it
mentions no `b` and `on` keeps the names of its operators. -/
theorem LExpr.renSig_renSig (on : String → String) :
    ∀ e : LExprM T, e.hasCon b = false → (∀ n ∈ e.opNames, on n = n) →
      (e.renSig a b id).renSig b a on = e := by
  intro e he hn
  induction e with
  | const m c =>
    simp only [LExpr.hasCon] at he
    simp only [LExpr.renSig, LConst.renCon_renCon on c he hn]
  | op m o ty =>
    simp only [LExpr.opNames, List.mem_singleton, forall_eq] at hn
    simp only [LExpr.hasCon] at he
    cases ty with
    | none => simp [LExpr.renSig, hn]
    | some t =>
      simp only [Option.any_some] at he
      simp [LExpr.renSig, hn, LMonoTy.renCon_renCon t he]
  | read m x ty =>
    cases ty with
    | none => rfl
    | some t =>
      simp only [LExpr.hasCon, Option.any_some] at he
      simp [LExpr.renSig, LMonoTy.renCon_renCon t he]
  | bvar => rfl
  | abs m n ty e ih =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    simp only [LExpr.opNames] at hn
    cases ty with
    | none => simp [LExpr.renSig, ih he.2 hn]
    | some t =>
      simp only [Option.any_some] at he
      simp [LExpr.renSig, ih he.2 hn, LMonoTy.renCon_renCon t he.1]
  | quant m k n ty tr e ih1 ih2 =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    simp only [LExpr.opNames, List.mem_append] at hn
    have h1 := ih1 he.1.2 fun n h => hn n (.inl h)
    have h2 := ih2 he.2 fun n h => hn n (.inr h)
    cases ty with
    | none => simp [LExpr.renSig, h1, h2]
    | some t =>
      have := he.1.1
      simp only [Option.any_some] at this
      simp [LExpr.renSig, h1, h2, LMonoTy.renCon_renCon t this]
  | app m f x ih1 ih2 | eq m f x ih1 ih2 =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    simp only [LExpr.opNames, List.mem_append] at hn
    simp [LExpr.renSig, ih1 he.1 fun n h => hn n (.inl h), ih2 he.2 fun n h => hn n (.inr h)]
  | ite m c t e ih1 ih2 ih3 =>
    simp only [LExpr.hasCon, Bool.or_eq_false_iff] at he
    simp only [LExpr.opNames, List.mem_append] at hn
    simp [LExpr.renSig, ih1 he.1.1 fun n h => hn n (.inl (.inl h)),
      ih2 he.1.2 fun n h => hn n (.inl (.inr h)), ih3 he.2 fun n h => hn n (.inr h)]

/-- Renaming `a` to a different `b` gives an expression that mentions no `a`. -/
theorem LExpr.hasCon_renSig (hab : a ≠ b) (on : String → String) :
    ∀ e : LExprM T, (e.renSig a b on).hasCon a = false := by
  intro e
  induction e with
  | const => exact LConst.hasCon_renCon hab on _
  | op _ _ ty | read _ _ ty =>
    cases ty <;> simp [LExpr.renSig, LExpr.hasCon, LMonoTy.hasCon_renCon hab]
  | bvar => rfl
  | abs _ _ ty _ ih =>
    cases ty <;> simp [LExpr.renSig, LExpr.hasCon, LMonoTy.hasCon_renCon hab, ih]
  | quant _ _ _ ty _ _ ih1 ih2 =>
    cases ty <;> simp [LExpr.renSig, LExpr.hasCon, LMonoTy.hasCon_renCon hab, ih1, ih2]
  | app _ _ _ ih1 ih2 | eq _ _ _ ih1 ih2 => simp [LExpr.renSig, LExpr.hasCon, ih1, ih2]
  | ite _ _ _ _ ih1 ih2 ih3 => simp [LExpr.renSig, LExpr.hasCon, ih1, ih2, ih3]


/-! ### Renaming a sort to itself -/

/-- Renaming the sort `a` to itself keeps a type. -/
theorem LMonoTy.renCon_self : ∀ t : LMonoTy, t.renCon a a = t
  | .ftvar _ | .bitvec _ => rfl
  | .tcons n args => by
    rw [LMonoTy.renCon_tcons]
    have hargs : args.map (LMonoTy.renCon a a) = args := by
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun t _ => LMonoTy.renCon_self t
    rw [hargs]
    by_cases he : args = [] <;> by_cases hna : n = a <;> simp_all

/-- Renaming the sort `a` to itself is the identity on types. -/
theorem LMonoTy.renCon_self' : LMonoTy.renCon a a = id := funext LMonoTy.renCon_self

/-- Renaming the sort `a` to itself keeps a sort. -/
theorem LSort.renCon_self (s : LSort) : s.renCon a a = s :=
  LSort.toMonoTy_injective (by rw [LSort.toMonoTy_renCon, LMonoTy.renCon_self])

/-- Renaming the sort `a` to itself is the identity on sorts. -/
theorem LSort.renCon_self' : LSort.renCon a a = id := funext LSort.renCon_self

mutual
/-- Renaming the sort `a` to itself and keeping the operators keeps a constant. -/
theorem LConst.renCon_self : ∀ c : LConst, c.renCon a a id = c
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => rfl
  | .mapConst k v d ⟨es⟩ => by
    simp only [LConst.renCon, LSort.renCon_self, LConst.renCon_self d,
      LConst.renConEntries_self es]
  | .sequenceConst s ⟨es⟩ => by
    simp only [LConst.renCon, LSort.renCon_self, LConst.renConElems_self es]
  | .dataConst n as s ⟨es⟩ => by
    simp only [LConst.renCon, LSort.renCon_self, LSort.renCon_self', List.map_id, id,
      LConst.renConElems_self es]
/-- `LConst.renCon_self` for map entries. -/
theorem LConst.renConEntries_self :
    ∀ es : List (LConst × LConst), LConst.renConEntries a a id es = es
  | [] => rfl
  | (x, y) :: rest => by
    simp only [LConst.renConEntries, LConst.renCon_self x, LConst.renCon_self y,
      LConst.renConEntries_self rest]
/-- `LConst.renCon_self` for lists of constants. -/
theorem LConst.renConElems_self : ∀ es : List LConst, LConst.renConElems a a id es = es
  | [] => rfl
  | x :: rest => by
    simp only [LConst.renConElems, LConst.renCon_self x, LConst.renConElems_self rest]
end

/-- Renaming the sort `a` to itself and keeping the operators keeps an expression. -/
theorem LExpr.renSig_self (e : LExprM T) : e.renSig a a id = e := by
  induction e <;> simp_all [LExpr.renSig, LMonoTy.renCon_self', LConst.renCon_self]

/-- The type of a sort reads back as the sort. -/
theorem LSort.toSort?_toMonoTy : ∀ s : LSort, s.toMonoTy.toSort? = some s := by
  intro s
  induction s using LSort.ind with
  | hbitvec => rfl
  | htcons n args ih =>
    have hl : ∀ l : List LSort, (∀ s ∈ l, s.toMonoTy.toSort? = some s) →
        LMonoTy.toSort?.toSortList? (LSort.toMonoTy.map l) = some l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons s ss ihs =>
        simp only [LSort.toMonoTy.map, LMonoTy.toSort?.toSortList?, hl s (.head _),
          ihs fun s hs => hl s (.tail _ hs)]
    simp only [LSort.toMonoTy, LMonoTy.toSort?, hl args ih, Option.map_some]

end

end Lambda
