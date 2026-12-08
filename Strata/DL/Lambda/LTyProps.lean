/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.LTy

/-!
## Properties of Lambda Mono- and Poly-Types

Theorems about the type definitions in `Strata.DL.Lambda.LTy` (`LMonoTy` / `LTy`
and their `mkArrow'`, `destructArrow`, `isArrow`, `size`, and `freeVars`
operations). Definitions, instances, the `@[induction_eliminator]`, and
`@[simp]` normalization lemmas remain in `LTy`.

### Arrow types (`mkArrow'` / `destructArrow` / `isArrow`)
`mkArrow'` is injective in its return type and argument list
(`mkArrow'_injective`), an arrow chain equal to a longer one ends in the longer one's
tail (`mkArrow'_eq_drop`), its result type after its inputs is its return type
(`arrowResult_mkArrow'`), `destructArrow` never returns the empty list
(`destructArrow_non_empty`), and `isArrow` reflects back into the `arrow`
constructor (`isArrow_some`).

### Type size
`LMonoTy.size` is strictly positive (`size_gt_zero`), and an element's size is
bounded by the size of a list containing it (`size_lt_of_mem`) — the facts used
for well-founded recursion over types.

### Free type variables (`LMonoTys.freeVars`)
The free variables of a list of monotypes relate elementwise to the list's free
variables: subset containment (`freeVars_subset`, `freeVars_mem_subset`) and the
existence of a witnessing element (`freeVars_exists`). The list-free tests agree with them:
`LMonoTy.anyFreeVar p` is `(freeVars mty).any p` (`anyFreeVar_eq`), and `LTy.hasFreeVar x`
decides `x ∈ LTy.freeVars` (`hasFreeVar_iff`).
-/

namespace Lambda
open Std (ToFormat Format format)

/-! ### Arrow types: `mkArrow'` / `destructArrow` / `isArrow` -/

theorem LMonoTy.mkArrow'_injective {ret₁ ret₂ : LMonoTy} {ins₁ ins₂ : List LMonoTy}
    (h_len : ins₁.length = ins₂.length)
    (h : LMonoTy.mkArrow' ret₁ ins₁ = LMonoTy.mkArrow' ret₂ ins₂)
    : ret₁ = ret₂ ∧ ins₁ = ins₂ := by
  induction ins₁ generalizing ins₂ with
  | nil =>
    cases ins₂ with
    | nil => simp only [mkArrow'] at h; exact ⟨h, rfl⟩
    | cons => simp at h_len
  | cons x xs ih =>
    cases ins₂ with
    | nil => simp at h_len
    | cons y ys =>
      simp only [mkArrow', arrow, tcons.injEq, List.cons.injEq, and_true, true_and, List.length_cons,
    Nat.add_right_cancel_iff] at h h_len
      have ⟨h_ret, h_tl⟩ := ih h_len h.2
      exact ⟨h_ret, by rw [h.1, h_tl]⟩

/-- Two arrow chains into the same type, when that type is not a function type, have the same
    input types. -/
theorem LMonoTy.mkArrow'_injective_of_not_arrow {ret : LMonoTy}
    (hret : ∀ a b, ret ≠ LMonoTy.arrow a b) :
    ∀ {ins₁ ins₂ : List LMonoTy}, LMonoTy.mkArrow' ret ins₁ = LMonoTy.mkArrow' ret ins₂ →
      ins₁ = ins₂
  | [], [], _ => rfl
  | [], y :: ys, h => (hret y (mkArrow' ret ys) (by simpa using h)).elim
  | x :: xs, [], h => (hret x (mkArrow' ret xs) (by simpa using h.symm)).elim
  | _ :: _, _ :: _, h => by
    simp only [mkArrow'_cons, arrow, tcons.injEq, List.cons.injEq, and_true, true_and] at h
    rw [h.1, mkArrow'_injective_of_not_arrow hret h.2]

/-- An arrow chain `mkArrow' a xs` equal to an arrow chain `mkArrow' b ys` with at least as many
    inputs has as result type `a` the rest of the longer chain: the arrow chain from the inputs
    of `ys` after its first `xs.length` ones into `b`. -/
public theorem LMonoTy.mkArrow'_eq_drop {a b : LMonoTy} :
    ∀ {xs ys : List LMonoTy}, LMonoTy.mkArrow' a xs = LMonoTy.mkArrow' b ys →
      xs.length ≤ ys.length → a = LMonoTy.mkArrow' b (ys.drop xs.length)
  | [], _, h, _ => h
  | _ :: _, [], _, hl => by simp at hl
  | _ :: _, _ :: _, h, hl => by
    simp only [LMonoTy.mkArrow'_cons, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq] at h
    obtain ⟨-, -, heq, -⟩ := h
    simpa using mkArrow'_eq_drop heq (by simpa using hl)

/-- The result type of `mkArrow' out ins` after `ins.length` arguments is `out`. -/
public theorem LMonoTy.arrowResult_mkArrow' (out : LMonoTy) :
    ∀ (ins : List LMonoTy), LMonoTy.arrowResult ins.length (LMonoTy.mkArrow' out ins) = out
  | [] => by cases out <;> simp [LMonoTy.arrowResult, LMonoTy.mkArrow']
  | _ :: ins => by
    simp only [List.length_cons, LMonoTy.mkArrow', LMonoTy.arrow, LMonoTy.arrowResult]
    exact LMonoTy.arrowResult_mkArrow' out ins

/-- An iterated arrow has a property that arrows build when its result type and every argument
    type have it. -/
theorem LMonoTy.mkArrow'_of_arrow (P : LMonoTy → Prop)
    (h_arrow : ∀ a b, P a → P b → P (LMonoTy.arrow a b)) (out : LMonoTy) (ms : LMonoTys)
    (hout : P out) (hms : ∀ t ∈ ms, P t) : P (LMonoTy.mkArrow' out ms) := by
  induction ms with
  | nil => exact hout
  | cons t rest ih =>
    rw [LMonoTy.mkArrow'_cons]
    exact h_arrow _ _ (hms t List.mem_cons_self)
      (ih (fun s hs => hms s (List.mem_cons_of_mem t hs)))

theorem LMonoTy.destructArrow_non_empty (mty : LMonoTy) :
  (mty.destructArrow) ≠ [] := by
  unfold destructArrow; split <;> simp_all

theorem LMonoTy.isArrow_some {t t1 t2 : LMonoTy} :
    t.isArrow = some (t1, t2) → t = .arrow t1 t2 := by
  simp [LMonoTy.arrow, isArrow]
  cases t <;> grind

/-- `LMonoTy.destructArrow` returns its input alone unless the input is an `arrow` application. -/
theorem destructArrow_eq_self_or_arrow (mty : LMonoTy) :
    LMonoTy.destructArrow mty = [mty] ∨
      ∃ t1 trest, mty = LMonoTy.tcons "arrow" (t1 :: trest) := by
  unfold LMonoTy.destructArrow
  split
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inl rfl

/-! ### Type size -/

theorem LMonoTy.size_gt_zero :
  0 < LMonoTy.size ty := by
  cases ty <;> simp only [LMonoTy.size] <;> omega

theorem LMonoTy.size_lt_of_mem {ty: LMonoTy} {tys: LMonoTys} (h: ty ∈ tys):
  ty.size <= tys.size := by
  induction tys <;> simp only[LMonoTys.size]<;> grind

/-! ### Free type variables: `LMonoTys.freeVars` -/

/-- If `v ∈ LMonoTys.freeVars tys` and every element's free vars are in `S`,
then `v ∈ S`. -/
theorem LMonoTys.freeVars_subset
    {tys : List LMonoTy} {S : List TyIdentifier}
    (h : ∀ ty, ty ∈ tys → LMonoTy.freeVars ty ⊆ S)
    {v : TyIdentifier}
    (hv : v ∈ LMonoTys.freeVars tys)
    : v ∈ S := by
  induction tys with
  | nil => simp [LMonoTys.freeVars] at hv
  | cons ty rest ih =>
    simp only [LMonoTys.freeVars_of_cons, List.mem_append] at hv
    cases hv with
    | inl hmem => exact h ty (.head _) hmem
    | inr hmem => exact ih (fun t ht => h t (.tail _ ht)) hmem

/-- Each element's free vars are a subset of the whole list's free vars. -/
theorem LMonoTys.freeVars_mem_subset
    {ty : LMonoTy} {tys : List LMonoTy}
    (ht : ty ∈ tys)
    : LMonoTy.freeVars ty ⊆ LMonoTys.freeVars tys := by
  induction tys with
  | nil => contradiction
  | cons x rest ih =>
    simp only [LMonoTys.freeVars_of_cons]
    grind

/-- If `v ∈ LMonoTys.freeVars tys`, then some element of `tys` contains `v`. -/
theorem LMonoTys.freeVars_exists
    {v : TyIdentifier} {tys : List LMonoTy}
    (hv : v ∈ LMonoTys.freeVars tys)
    : ∃ ty, ty ∈ tys ∧ v ∈ LMonoTy.freeVars ty := by
  induction tys with
  | nil => simp [LMonoTys.freeVars] at hv
  | cons ty rest ih =>
    simp only [LMonoTys.freeVars_of_cons, List.mem_append] at hv
    cases hv with
    | inl h => exact ⟨ty, .head _, h⟩
    | inr h => obtain ⟨t, ht, htv⟩ := ih h; exact ⟨t, .tail _ ht, htv⟩

mutual
/-- `LMonoTy.anyFreeVar p` tests `p` on the free type variables of a monotype. -/
public theorem LMonoTy.anyFreeVar_eq (p : TyIdentifier → Bool) (mty : LMonoTy) :
    LMonoTy.anyFreeVar p mty = (LMonoTy.freeVars mty).any p := by
  match mty with
  | .ftvar _ => simp [LMonoTy.anyFreeVar, LMonoTy.freeVars]
  | .bitvec _ => simp [LMonoTy.anyFreeVar, LMonoTy.freeVars]
  | .tcons _ ltys =>
    rw [LMonoTy.anyFreeVar, LMonoTy.freeVars]
    exact LMonoTys.anyFreeVar_eq p ltys

/-- `LMonoTys.anyFreeVar p` tests `p` on the free type variables of a list of monotypes. -/
private theorem LMonoTys.anyFreeVar_eq (p : TyIdentifier → Bool) (mtys : LMonoTys) :
    LMonoTys.anyFreeVar p mtys = (LMonoTys.freeVars mtys).any p := by
  match mtys with
  | [] => simp [LMonoTys.anyFreeVar, LMonoTys.freeVars]
  | ty :: rest =>
    rw [LMonoTys.anyFreeVar, LMonoTys.freeVars_of_cons, List.any_append,
      LMonoTy.anyFreeVar_eq p ty, LMonoTys.anyFreeVar_eq p rest]
end

/-- `LTy.hasFreeVar x` decides membership in the free type variables of a scheme. -/
public theorem LTy.hasFreeVar_iff (x : TyIdentifier) (ty : LTy) :
    LTy.hasFreeVar x ty = true ↔ x ∈ LTy.freeVars ty := by
  cases ty with
  | forAll xs lty =>
    simp [LTy.hasFreeVar, LTy.freeVars, LMonoTy.anyFreeVar_eq, List.removeAll]

/-- A list of type variables, read as types, has exactly those variables free. -/
theorem freeVars_map_ftvar (l : List TyIdentifier) :
    LMonoTys.freeVars (l.map LMonoTy.ftvar) = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, LMonoTys.freeVars, LMonoTy.freeVars, ih, List.cons_append,
      List.nil_append]

/-- A scheme quantifying nothing has exactly its body's free variables. -/
theorem LTy.freeVars_forAll_nil (t : LMonoTy) :
    LTy.freeVars (.forAll [] t) = LMonoTy.freeVars t := by
  simp [LTy.freeVars, List.removeAll]

/-- A scheme quantifying nothing is monomorphic. -/
public theorem LTy.isMonoType_forAll_nil (t : LMonoTy) : (LTy.forAll [] t).isMonoType = true := by
  simp [LTy.isMonoType, LTy.boundVars]

/-- A monomorphic scheme quantifies nothing. -/
theorem LTy.eq_forAll_nil_of_isMonoType {t : LTy} (h : t.isMonoType = true) :
    ∃ m, t = .forAll [] m := by
  cases t with
  | forAll vs m =>
    have hvs : vs = [] := List.isEmpty_iff.mp h
    exact ⟨m, by rw [hvs]⟩

/-- Mapping the body of a monomorphic scheme preserves its empty binder list. -/
theorem mapLTyTys_of_isMonoType (f : LMonoTy → LMonoTy) (t : LTy) (h : LTy.isMonoType t) :
    mapLTyTys f t = LTy.forAll [] (f (LTy.toMonoType t h)) := by
  cases t with
  | forAll vs mm =>
    have hvs : vs = [] := List.isEmpty_iff.mp h
    subst hvs
    rfl

/-- Reading monotypes off a list of schemes with no bound variables, whose bodies are `g` of the
    elements of `l`, gives `g` of the elements of `l`. -/
theorem mapM_toMonoType?_map_forAll {α : Type _} (g : α → LMonoTy) (l : List α) :
    (l.map fun a => LTy.forAll [] (g a)).mapM LTy.toMonoType? = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.mapM_cons, LTy.toMonoType?, ih]
    rfl

/-- Reading monotypes off a list of schemes gives one monotype per scheme, each read off from
    some scheme of the list. -/
theorem mapM_toMonoType?_spec {l : List LTy} {ms : List LMonoTy}
    (h : l.mapM LTy.toMonoType? = some ms) :
    ms.length = l.length ∧ ∀ m ∈ ms, ∃ t ∈ l, t.toMonoType? = some m := by
  induction l generalizing ms with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun m hm => absurd hm List.not_mem_nil⟩
  | cons t rest ih =>
    obtain ⟨vs, m0⟩ := t
    cases vs with
    | cons v vs =>
      simp only [List.mapM_cons, LTy.toMonoType?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_none, reduceCtorEq] at h
    | nil =>
      cases hr : rest.mapM LTy.toMonoType? with
      | none =>
        simp only [List.mapM_cons, LTy.toMonoType?, hr, Option.pure_def, Option.bind_eq_bind,
          Option.bind_none, Option.bind_fun_none, reduceCtorEq] at h
      | some ms' =>
        simp only [List.mapM_cons, LTy.toMonoType?, hr] at h
        have hms : m0 :: ms' = ms := Option.some.inj h
        subst hms
        obtain ⟨hlen, hmem⟩ := ih hr
        refine ⟨by simp only [List.length_cons, hlen], fun m hm => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm'
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨t, ht, htm⟩ := hmem m hm'
          exact ⟨t, List.mem_cons_of_mem _ ht, htm⟩

/-! ### Free variables of arrow types -/

/-- A function type has exactly the type variables of its argument and result. -/
theorem freeVars_arrow (t1 t2 : LMonoTy) :
    LMonoTy.freeVars (LMonoTy.arrow t1 t2)
      = LMonoTy.freeVars t1 ++ LMonoTy.freeVars t2 := by
  simp only [LMonoTy.freeVars, LMonoTys.freeVars, List.append_nil]

/-- Every free variable of an iterated arrow result is free in the whole arrow. -/
theorem mem_freeVars_mkArrow'_output (τ : LMonoTy) (v : TyIdentifier) :
    ∀ ms : LMonoTys, v ∈ LMonoTy.freeVars τ → v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' τ ms) := by
  intro ms
  induction ms with
  | nil => intro hv; simpa using hv
  | cons m rest ih =>
    intro hv
    rw [LMonoTy.mkArrow'_cons]
    simp only [LMonoTy.freeVars, LMonoTys.freeVars_of_cons, List.mem_append]
    exact Or.inr (Or.inl (ih hv))

/-- Every free variable of an iterated arrow input is free in the whole arrow. -/
theorem mem_freeVars_mkArrow'_input (τ : LMonoTy) (v : TyIdentifier) :
    ∀ (ms : LMonoTys) (ty : LMonoTy), ty ∈ ms → v ∈ LMonoTy.freeVars ty →
      v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' τ ms) := by
  intro ms
  induction ms with
  | nil => intro ty hty _; simp at hty
  | cons m rest ih =>
    intro ty hty hv
    rw [LMonoTy.mkArrow'_cons]
    simp only [LMonoTy.freeVars, LMonoTys.freeVars_of_cons, List.mem_append]
    rcases List.mem_cons.mp hty with rfl | hty'
    · exact Or.inl hv
    · exact Or.inr (Or.inl (ih ty hty' hv))

/-- A free variable of an iterated arrow occurs in its result or one of its inputs. -/
theorem freeVars_mkArrow'_cases (τ : LMonoTy) (v : TyIdentifier) :
    ∀ ms : LMonoTys, v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' τ ms) →
      v ∈ LMonoTy.freeVars τ ∨ ∃ ty ∈ ms, v ∈ LMonoTy.freeVars ty := by
  intro ms
  induction ms with
  | nil => intro hv; exact Or.inl (by simpa using hv)
  | cons m rest ih =>
    intro hv
    rw [LMonoTy.mkArrow'_cons] at hv
    simp only [LMonoTy.freeVars, LMonoTys.freeVars_of_cons, List.mem_append] at hv
    rcases hv with hm | hrest
    · exact Or.inr ⟨m, List.mem_cons_self .., hm⟩
    · rcases hrest with harr | hnil
      · rcases ih harr with hout | ⟨ty, hty, hvty⟩
        · exact Or.inl hout
        · exact Or.inr ⟨ty, List.mem_cons_of_mem m hty, hvty⟩
      · exact absurd hnil (by simp [LMonoTys.freeVars])

/-- An iterated function type keeps its type variables within any set containing those of
    its result and of each argument. -/
theorem freeVars_mkArrow'_subset (τ : LMonoTy) (ms : LMonoTys) (S : List TyIdentifier)
    (hout : ∀ v ∈ LMonoTy.freeVars τ, v ∈ S)
    (hms : ∀ t ∈ ms, ∀ v ∈ LMonoTy.freeVars t, v ∈ S) :
    ∀ v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' τ ms), v ∈ S := by
  intro v hv
  rcases freeVars_mkArrow'_cases τ v ms hv with h | ⟨t, ht, hvt⟩
  · exact hout v h
  · exact hms t ht v hvt

/-- A type scheme that quantifies no type variables is the monotype of its body. -/
public theorem LTy.toMonoType?_forAll_nil (T : LMonoTy) :
    (LTy.forAll [] T).toMonoType? = some T := by
  simp [LTy.toMonoType?]

public section

/-! ### Substituting sorts for opaque types -/

section
variable (σ : OpaqueTypeSubst)
variable {σ}
variable {p : String → Bool}

/-- `LMonoTy.allTyNames` is monotone in the name predicate. -/
theorem LMonoTy.allTyNames_mono {p q : String → Bool} (h : ∀ n, p n = true → q n = true) :
    ∀ t : LMonoTy, t.allTyNames p = true → t.allTyNames q = true
  | .ftvar _, _ => rfl
  | .bitvec _, _ => rfl
  | .tcons n args, ht => by
    simp only [LMonoTy.allTyNames, Bool.and_eq_true] at ht ⊢
    exact ⟨h n ht.1, go args ht.2⟩
where go : ∀ ts : List LMonoTy, LMonoTy.allTyNames.map p ts = true →
    LMonoTy.allTyNames.map q ts = true
  | [], _ => rfl
  | t :: ts, h' => by
    simp only [LMonoTy.allTyNames.map, Bool.and_eq_true] at h' ⊢
    exact ⟨allTyNames_mono h t h'.1, go ts h'.2⟩

end

end -- public section

end Lambda
