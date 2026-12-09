/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Util.HList
import all Strata.Util.HList

/-!
# Properties of heterogeneous lists (`HList`)

## Key theorems

* `HList.get_cons_zero`, `HList.get_cons_succ` — `get` reduces on `cons`
* `HList.cast_cast` — `cast` composes
* `HList.get_cast` — `get` commutes with `cast`
* `HList.get_append_left`, `HList.get_append_cons_self`, `HList.get_append_right`
  — `get` on an appended `HList`
* `HList.All.imp` — `HList.All` is monotone in its predicate
* `HList.ArgsHEq.get`, `.trans`, `.symm`, `.eq_of`, `.cast_left` — lists of two families
  related position by position; `HList.All.cast` — `HList.All` along a cast
-/

public section

@[simp] theorem HList.get_cons_zero {α : Type} {f : α → Type} {a : α} {as : List α}
    (x : f a) (xs : HList f as) (h : (a :: as)[0]? = some a)
    : HList.get (.cons x xs) 0 h = x := by
  simp [HList.get]

@[simp] theorem HList.get_cons_succ {α : Type} {f : α → Type} {a b : α} {as : List α}
    (x : f a) (xs : HList f as) (n : Nat) (h : (a :: as)[n + 1]? = some b)
    : HList.get (.cons x xs) (n + 1) h = xs.get n (by simpa using h) := by
  simp [HList.get]

@[simp] theorem HList.cast_cast {α : Type} {f : α → Type} {xs ys zs : List α}
    (h₁ : xs = ys) (h₂ : ys = zs) (hlist : HList f xs)
    : HList.cast h₂ (HList.cast h₁ hlist) = HList.cast (h₁.trans h₂) hlist := by
  subst h₁; subst h₂; rfl

/-- `HList.get` commutes with `HList.cast`. -/
theorem HList.get_cast_gen {α : Type} {f : α → Type} {xs ys : List α} {a b : α}
    (h : xs = ys) (hl : HList f xs) (i : Nat) (hx : xs[i]? = some a) (hy : ys[i]? = some b)
    (hab : a = b)
    : (HList.cast h hl).get i hy = hab ▸ hl.get i hx := by
  subst h; subst hab; rfl

theorem HList.get_cast {α : Type} {f : α → Type} {xs ys : List α} {a : α}
    (h : xs = ys) (hl : HList f xs) (i : Nat) (hx : xs[i]? = some a) (hy : ys[i]? = some a)
    : (HList.cast h hl).get i hy = hl.get i hx := by
  exact get_cast_gen h hl i hx hy rfl

/-- Get from an appended HList at index < |xs| returns the same as get from xs. -/
theorem HList.get_append_left {f : α → Type} {xs ys : List α} {a : α}
    (hxs : HList f xs) (hys : HList f ys)
    (i : Nat) (h : (xs ++ ys)[i]? = some a) (h' : xs[i]? = some a)
    : HList.get (HList.append hxs hys) i h = HList.get hxs i h' := by
  induction hxs generalizing i with
  | nil => simp at h'
  | cons x xs ih =>
    cases i with
    | zero => simp [HList.append, HList.get] at *
    | succ n => simp only [List.cons_append, append, List.append_eq, get_cons_succ, get] at *; simp only [List.cons_append, List.getElem?_cons_succ] at h h'; exact ih n h h'

/-- Get from (xs ++ cons v ys) at index |xs| returns v. -/
theorem HList.get_append_cons_self {f : α → Type} {xs : List α} {a : α} {ys : List α}
    (hxs : HList f xs) (v : f a) (hys : HList f ys)
    (h : (xs ++ a :: ys)[xs.length]? = some a)
    : HList.get (HList.append hxs (.cons v hys)) xs.length h = v := by
  induction hxs with
  | nil => simp [HList.append]
  | cons x xs' ih => simp only [List.length_append, List.length_cons, Nat.lt_add_right_iff_pos, Nat.zero_lt_succ, getElem?_pos,
    Std.le_refl, List.getElem_append_right, Nat.sub_self, List.getElem_cons_zero, List.cons_append, append,
    List.append_eq, get_cons_succ] at *; exact ih trivial

/-- Get from an appended HList at index ≥ |xs| returns the same as get from ys. -/
theorem HList.get_append_right {f : α → Type} {xs ys : List α} {a : α}
    (hxs : HList f xs) (hys : HList f ys)
    (i : Nat) (h : (xs ++ ys)[i]? = some a) (h' : ys[i - xs.length]? = some a)
    (h_ge : i ≥ xs.length)
    : HList.get (HList.append hxs hys) i h = HList.get hys (i - xs.length) h' := by
  induction hxs generalizing i with
  | nil => simp [HList.append]
  | cons x xs' ih =>
    cases i with
    | zero => simp at h_ge
    | succ n =>
      simp only [List.cons_append, append, List.append_eq, get_cons_succ, List.length_cons, Nat.reduceSubDiff]
      exact ih n (by simpa using h) (by simpa using h') (by grind)

/-- If every component satisfies `P`, and `P` implies `Q` componentwise, then
every component satisfies `Q`. -/
theorem HList.All.imp {α : Type} {f : α → Type} {P Q : (a : α) → f a → Prop}
    (hPQ : ∀ a (x : f a), P a x → Q a x) :
    ∀ {as : List α} {xs : HList f as}, HList.All P xs → HList.All Q xs
  | _, .nil, _ => trivial
  | _, .cons x xs, hall => by
    simp only [HList.All] at hall ⊢
    exact ⟨hPQ _ x hall.1, HList.All.imp hPQ hall.2⟩

/-- The elements at one position of related lists are related. -/
theorem HList.ArgsHEq.get {α β : Type} {F : α → Type} {G : β → Type} :
    ∀ {ss : List α} {ss' : List β} {xs : HList F ss} {ys : HList G ss'}, HList.ArgsHEq xs ys →
      ∀ (i : Nat) {a : α} {b : β} (h : ss[i]? = some a) (h' : ss'[i]? = some b),
      HEq (xs.get i h) (ys.get i h')
  | [], [], .nil, .nil, _, _, _, _, h, _ => by cases h
  | _ :: _, _ :: _, .cons x xs, .cons y ys, hr, 0, _, _, h, h' => by
    obtain ⟨hxy, -⟩ : HEq x y ∧ HList.ArgsHEq xs ys := hr
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h h'
    subst h h'
    exact hxy
  | _ :: _, _ :: _, .cons x xs, .cons y ys, hr, i + 1, _, _, h, h' => by
    obtain ⟨-, hrest⟩ : HEq x y ∧ HList.ArgsHEq xs ys := hr
    simp only [List.getElem?_cons_succ] at h h'
    exact HList.ArgsHEq.get hrest i h h'
  | [], _ :: _, .nil, .cons _ _, hr, _, _, _, _, _
  | _ :: _, [], .cons _ _, .nil, hr, _, _, _, _, _ => hr.elim

/-- Lists related position by position are related through a related middle list. -/
theorem HList.ArgsHEq.trans {α β γ : Type} {F : α → Type} {G : β → Type} {H : γ → Type} :
    ∀ {as : List α} {bs : List β} {cs : List γ} {xs : HList F as} {ys : HList G bs}
      {zs : HList H cs}, HList.ArgsHEq xs ys → HList.ArgsHEq ys zs → HList.ArgsHEq xs zs
  | [], [], [], .nil, .nil, .nil, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, .cons x xs, .cons y ys, .cons z zs, h1, h2 => by
    obtain ⟨hxy, h1⟩ : HEq x y ∧ HList.ArgsHEq xs ys := h1
    obtain ⟨hyz, h2⟩ : HEq y z ∧ HList.ArgsHEq ys zs := h2
    exact ⟨hxy.trans hyz, HList.ArgsHEq.trans h1 h2⟩
  | [], [], _ :: _, .nil, .nil, .cons _ _, _, h2 => h2.elim
  | [], _ :: _, _, .nil, .cons _ _, _, h1, _ => h1.elim
  | _ :: _, [], _, .cons _ _, .nil, _, h1, _ => h1.elim
  | _ :: _, _ :: _, [], .cons _ _, .cons _ _, .nil, _, h2 => h2.elim

/-- Lists related to one list are equal. -/
theorem HList.ArgsHEq.eq_of {α β : Type} {F : α → Type} {G : β → Type} :
    ∀ {as : List α} {bs : List β} {xs ys : HList F as} {zs : HList G bs},
      HList.ArgsHEq xs zs → HList.ArgsHEq ys zs → xs = ys
  | [], [], .nil, .nil, .nil, _, _ => rfl
  | _ :: _, _ :: _, .cons x xs, .cons y ys, .cons z zs, h1, h2 => by
    obtain ⟨hxz, h1⟩ : HEq x z ∧ HList.ArgsHEq xs zs := h1
    obtain ⟨hyz, h2⟩ : HEq y z ∧ HList.ArgsHEq ys zs := h2
    rw [eq_of_heq (hxz.trans hyz.symm), HList.ArgsHEq.eq_of h1 h2]
  | [], _ :: _, .nil, .nil, .cons _ _, h1, _ => h1.elim
  | _ :: _, [], .cons _ _, .cons _ _, .nil, h1, _ => h1.elim

/-- `HList.ArgsHEq` read the other way. -/
theorem HList.ArgsHEq.symm {α β : Type} {F : α → Type} {G : β → Type} :
    ∀ {as : List α} {bs : List β} {xs : HList F as} {ys : HList G bs},
      HList.ArgsHEq xs ys → HList.ArgsHEq ys xs
  | [], [], .nil, .nil, _ => trivial
  | _ :: _, _ :: _, .cons _ _, .cons _ _, h => ⟨h.1.symm, HList.ArgsHEq.symm h.2⟩
  | [], _ :: _, .nil, .cons _ _, h | _ :: _, [], .cons _ _, .nil, h => h.elim

/-- A list cast along an equation of its sorts is related to it. -/
theorem HList.ArgsHEq.cast_left {α : Type} {F : α → Type} {as bs : List α} (h : as = bs)
    (xs : HList F as) : HList.ArgsHEq (h ▸ xs) xs := by
  subst h
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨HEq.rfl, ih⟩

/-- `HList.All` holds of a list cast along an equation of its sorts. -/
theorem HList.All.cast {α : Type} {F : α → Type} {P : (a : α) → F a → Prop}
    {as bs : List α} (h : as = bs) {xs : HList F as} (hall : HList.All P xs) :
    HList.All P (h ▸ xs) := by
  subst h; exact hall
