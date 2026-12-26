/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import all Strata.DL.Lambda.LTyProps

public import Strata.DL.Lambda.LExprType
import all Strata.DL.Lambda.LExprWF

/-! ## Type Checking for Annotated Lambda Expressions

`LExpr.typeCheck`, defined in `Strata.DL.Lambda.LExprType`, returns `some τ` when
the expression is well-typed with type `τ`, and `none` otherwise. `HasTypeA` is
the corresponding inductive typing relation, and the two are proved equivalent.
-/

namespace Lambda

open LExpr

public section

/-- Declarative typing rules for annotated expressions.

The first argument (`List LMonoTy`) is the typing context for bound variables,
ordered by De Bruijn indices: the head of the list is the type of the most
recently bound variable (index 0), the next element is the type of the
variable at index 1, and so on. -/
inductive LExpr.HasTypeA {T : LExprParams} {L I : Type} [LocShape T.mono L I]
    [LawfulLocShape T.mono L I] : List LMonoTy → LExpr T.mono L → LMonoTy → Prop where
  /-- A constant has its type if it is well typed (`LConst.wt`, which only
  constrains the elements of collection literals). -/
  | const : c.wt = true → HasTypeA Δ (.const m c) c.ty
  | op    : HasTypeA Δ (.op m o (some ty)) ty
  | read  : (∀ c ∈ LocShape.children (T := T.mono) (I := I) l, (typeCheck Δ c).isSome = true) →
            HasTypeA Δ (.read m l (some ty)) ty
  | bvar  : Δ[i]? = some t → HasTypeA Δ (.bvar m i) t
  | abs   : HasTypeA (aty :: Δ) body rty →
            HasTypeA Δ (.abs m name (some aty) body) (.arrow aty rty)
  | quant : HasTypeA (qty :: Δ) tr τ_tr →
            HasTypeA (qty :: Δ) body .bool →
            HasTypeA Δ (.quant m k name (some qty) tr body) .bool
  | app   : HasTypeA Δ fn (.arrow aty rty) →
            HasTypeA Δ arg aty →
            HasTypeA Δ (.app m fn arg) rty
  | ite   : HasTypeA Δ c .bool →
            HasTypeA Δ t τ →
            HasTypeA Δ e τ →
            HasTypeA Δ (.ite m c t e) τ
  | eq    : HasTypeA Δ e1 τ →
            HasTypeA Δ e2 τ →
            HasTypeA Δ (.eq m e1 e2) .bool

section Generic

variable {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]

theorem LExpr.HasTypeA_to_typeCheck {Δ : List LMonoTy}
    {e : LExpr T.mono L} {τ : LMonoTy}
    (h : HasTypeA Δ e τ) : typeCheck (I := I) Δ e = some τ := by
  induction h with
  | const hw => simp [hw]
  | op => simp
  | read hc => rw [typeCheck_read_some]; simp [List.all_eq_true.2 hc]
  | bvar hlookup => simp [hlookup]
  | abs _ ih => simp [ih, bind, Option.bind, LMonoTy.arrow]
  | quant _ _ ihtr ihbody =>
    simp [ihtr, ihbody, bind, Option.bind, guard]
  | app _ _ ihfn iharg =>
    simp [ihfn, iharg, bind, Option.bind, guard]
  | ite _ _ _ ihc iht ihe =>
    simp [ihc, iht, ihe, bind, Option.bind, guard]
  | eq _ _ ih1 ih2 =>
    simp [ih1, ih2, bind, Option.bind, guard]

theorem LExpr.typeCheck_to_HasTypeA {Δ : List LMonoTy}
    {e : LExpr T.mono L} {τ : LMonoTy}
    (h : typeCheck (I := I) Δ e = some τ) : HasTypeA Δ e τ := by
  induction e generalizing Δ τ with
  | const _ c =>
    simp only [typeCheck_const, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hw, rfl⟩ := h
    exact .const hw
  | op _ _ ty =>
    cases ty with
    | some t => simp only [typeCheck_op_some, Option.some.injEq] at h; subst h; exact .op
    | none => simp at h
  | read _ _ ty =>
    cases ty with
    | some t =>
      simp only [typeCheck_read_some, List.all_eq_true, Option.ite_none_right_eq_some,
          Option.some.injEq] at h
      obtain ⟨hc, rfl⟩ := h
      exact .read hc
    | none => simp at h
  | bvar _ i => simp only [typeCheck_bvar] at h; exact .bvar h
  | abs _ _ ty body ih =>
    cases ty with
    | some aty =>
      simp only [typeCheck_abs_some, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rty, heq, rfl⟩ := h
      exact .abs (ih heq)
    | none => simp at h
  | quant _ _ _ ty tr body ihtr ihbody =>
    cases ty with
    | some qty =>
      simp only [typeCheck_quant_some, bind, guard, beq_iff_eq, Option.pure_def,
        Option.bind_eq_some_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
        Option.some.injEq, exists_const, exists_and_right] at h
      obtain ⟨⟨τ_tr, htr⟩, bty, hbody, rfl, rfl⟩ := h
      exact .quant (ihtr htr) (ihbody hbody)
    | none => simp at h
  | app _ fn arg ihfn iharg =>
    simp only [typeCheck_app_eqn, bind, guard, beq_iff_eq, Option.pure_def,
      Option.bind_eq_some_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
      Option.some.injEq, exists_const, Prod.exists, exists_eq_right_right, exists_eq_right] at h
    obtain ⟨fty, hfn, aty', harg, harr⟩ := h
    have := LMonoTy.isArrow_some harr
    subst this
    exact .app (ihfn hfn) (iharg harg)
  | ite _ c t e ihc iht ihe =>
    simp only [typeCheck_ite_eqn, bind, guard, beq_iff_eq, Option.pure_def,
      Option.bind_eq_some_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
      Option.some.injEq, exists_const] at h
    obtain ⟨cty, hc, tty, ht, ety, he, rfl, rfl, rfl⟩ := h
    exact .ite (ihc hc) (iht ht) (ihe he)
  | eq _ e1 e2 ih1 ih2 =>
    simp only [typeCheck_eq_eqn, bind, guard, beq_iff_eq, Option.pure_def,
      Option.bind_eq_some_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
      Option.some.injEq, exists_const] at h
    obtain ⟨ty1, h1, ty2, h2, rfl, rfl⟩ := h
    exact .eq (ih1 h1) (ih2 h2)

theorem LExpr.HasTypeA_iff_typeCheck (Δ : List LMonoTy)
    (e : LExpr T.mono L) (τ : LMonoTy) :
    HasTypeA Δ e τ ↔ typeCheck (I := I) Δ e = some τ :=
  ⟨HasTypeA_to_typeCheck, typeCheck_to_HasTypeA⟩

theorem HasTypeA_unique {Δ : List LMonoTy} {e : LExpr T.mono L} {τ₁ τ₂ : LMonoTy}
    (h₁ : LExpr.HasTypeA Δ e τ₁) (h₂ : LExpr.HasTypeA Δ e τ₂) : τ₁ = τ₂ := by
  have := LExpr.HasTypeA_to_typeCheck (I := I) h₁
  have := LExpr.HasTypeA_to_typeCheck (I := I) h₂
  simp_all

end Generic

/-! ### HasTypeA implies lcAt -/

/-- Well-typed expressions have all bound variables within the context. -/
theorem HasTypeA_lcAt {T : LExprParams} {e : LExprM T} {Δ : List LMonoTy} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ e τ) : LExpr.lcAt Δ.length e = true := by
  induction h with
  | const => simp [LExpr.lcAt]
  | op => simp [LExpr.lcAt]
  | read => simp [LExpr.lcAt]
  | bvar hlookup => simp [LExpr.lcAt]; grind
  | abs _ ih => simp [LExpr.lcAt, ih] at *
  | quant _ _ ih_tr ih_body => simp [LExpr.lcAt, ih_tr, ih_body] at *
  | app _ _ ih_fn ih_arg => simp [LExpr.lcAt, ih_fn, ih_arg]
  | ite _ _ _ ih_c ih_t ih_e => simp [LExpr.lcAt, ih_c, ih_t, ih_e]
  | eq _ _ ih1 ih2 => simp [LExpr.lcAt, ih1, ih2]

/-- Well-typed in the empty context implies locally closed. -/
theorem HasTypeA_nil_lcAt {T : LExprParams} {e : LExprM T} {τ : LMonoTy}
    (h : LExpr.HasTypeA [] e τ) : LExpr.lcAt 0 e = true :=
  HasTypeA_lcAt h

/-! ### typeCheck context irrelevance for lcAt expressions -/

/-- typeCheck depends only on the first k context entries for lcAt k expressions. -/
theorem typeCheck_of_lcAt_aux {T : LExprParams}
    {e : LExprM T} {k : Nat} {Δ Δ' : List LMonoTy}
    (hlc : LExpr.lcAt k e = true)
    (hagree : ∀ i, i < k → Δ[i]? = Δ'[i]?)
    : LExpr.typeCheck Δ e = LExpr.typeCheck Δ' e := by
  induction e generalizing k Δ Δ' with
  | const => simp
  | op m o ty => cases ty <;> simp
  | read m name ty => cases ty <;> simp
  | bvar m i =>
    simp only [typeCheck_bvar]
    simp only [lcAt, decide_eq_true_eq] at hlc
    exact hagree i hlc
  | app m fn arg ih_fn ih_arg =>
    simp only [lcAt, Bool.and_eq_true] at hlc
    simp only [typeCheck_app_eqn]
    rw [ih_fn hlc.1 hagree, ih_arg hlc.2 hagree]
  | ite m c t e ih_c ih_t ih_e =>
    simp only [lcAt, Bool.and_eq_true] at hlc
    simp only [typeCheck_ite_eqn]
    rw [ih_c hlc.1.1 hagree, ih_t hlc.1.2 hagree, ih_e hlc.2 hagree]
  | eq m e1 e2 ih1 ih2 =>
    simp only [lcAt, Bool.and_eq_true] at hlc
    simp only [typeCheck_eq_eqn]
    rw [ih1 hlc.1 hagree, ih2 hlc.2 hagree]
  | abs m name ty body ih =>
    cases ty with
    | none => simp
    | some aty' =>
      simp only [lcAt] at hlc
      simp only [typeCheck_abs_some]
      rw [@ih _ (aty' :: Δ) (aty' :: Δ') hlc]
      grind
  | quant m qk name qty tr body ih_tr ih_body =>
    cases qty with
    | none => simp
    | some qty' =>
      simp only [lcAt, Bool.and_eq_true] at hlc
      simp only [typeCheck_quant_some]
      have hagree' : ∀ i, i < k + 1 → (qty' :: Δ)[i]? = (qty' :: Δ')[i]? := fun i hi => by
        cases i with
        | zero => rfl
        | succ j => simp only [List.getElem?_cons_succ]; exact hagree j (by omega)
      rw [ih_tr hlc.1 hagree', ih_body hlc.2 hagree']

/-- typeCheck is independent of context for closed terms (lcAt 0). -/
theorem typeCheck_of_lcAt {T : LExprParams}
    {e : LExprM T} {Δ' : List LMonoTy}
    (hlc : LExpr.lcAt 0 e = true)
    : LExpr.typeCheck Δ' e = LExpr.typeCheck [] e :=
  typeCheck_of_lcAt_aux hlc (by omega)

/-- Weakening: a locally closed expression well-typed in `[]` is well-typed in any `Δ`. -/
theorem HasTypeA_weaken {T : LExprParams}
    {e : LExprM T} {τ : LMonoTy} {Δ : List LMonoTy}
    (h : LExpr.HasTypeA [] e τ) (hlc : LExpr.lcAt 0 e = true)
    : LExpr.HasTypeA Δ e τ := by
  rw [LExpr.HasTypeA_iff_typeCheck] at h ⊢
  rw [typeCheck_of_lcAt hlc]; exact h

/-- Substitution preserves typeCheck results. -/
theorem substK_typeCheck {T : LExprParams}
    {e : LExprM T} {s : T.mono.base.Metadata → LExprM T}
    {aty : LMonoTy} {Δ₁ : List LMonoTy}
    (h_s : ∀ m, LExpr.HasTypeA [] (s m) aty)
    : LExpr.typeCheck Δ₁ (LExpr.substK Δ₁.length s e) =
      LExpr.typeCheck (Δ₁ ++ [aty]) e := by
  induction e generalizing Δ₁ with
  | const => simp
  | op m o ty => cases ty <;> simp
  | read m name ty => cases ty <;> simp
  | bvar m i =>
    simp only [LExpr.substK, typeCheck_bvar]
    by_cases h : i == Δ₁.length
    · have hi : i = Δ₁.length := by grind
      subst hi; simp only [BEq.rfl, ↓reduceIte, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.lt_add_one, getElem?_pos, Std.le_refl, List.getElem_append_right, Nat.sub_self, List.getElem_cons_zero]
      rw [typeCheck_of_lcAt (HasTypeA_nil_lcAt (h_s m)),
          LExpr.HasTypeA_to_typeCheck (h_s m)]
    · simp [h]
      have hi : i ≠ Δ₁.length := by grind
      by_cases hlt : i < Δ₁.length
      · grind
      · have hge : i ≥ Δ₁.length + 1 := by omega
        simp [List.getElem?_append_right (by omega : Δ₁.length ≤ i)]
        grind
  | abs m name ty body ih =>
    cases ty with
    | none => simp
    | some aty' =>
      simp only [LExpr.substK, typeCheck_abs_some]
      have h_len : (aty' :: Δ₁).length = Δ₁.length + 1 := by grind
      rw [show LExpr.typeCheck (aty' :: Δ₁) (LExpr.substK (Δ₁.length + 1) s body)
            = LExpr.typeCheck (aty' :: (Δ₁ ++ [aty])) body from by rw [← h_len, ih]; simp [List.cons_append]]
  | app m fn arg ih_fn ih_arg =>
    simp only [LExpr.substK, typeCheck_app_eqn]
    rw [ih_fn, ih_arg]
  | ite m c t e ih_c ih_t ih_e =>
    simp only [LExpr.substK, typeCheck_ite_eqn]
    rw [ih_c, ih_t, ih_e]
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.substK, typeCheck_eq_eqn]
    rw [ih1, ih2]
  | quant m qk name qty tr body ih_tr ih_body =>
    cases qty with
    | none => simp
    | some qty' =>
      simp only [LExpr.substK, typeCheck_quant_some]
      have h_len : (qty' :: Δ₁).length = Δ₁.length + 1 := by grind
      rw [show LExpr.typeCheck (qty' :: Δ₁) (LExpr.substK (Δ₁.length + 1) s tr)
            = LExpr.typeCheck (qty' :: (Δ₁ ++ [aty])) tr from by rw [← h_len, ih_tr]; simp [List.cons_append],
          show LExpr.typeCheck (qty' :: Δ₁) (LExpr.substK (Δ₁.length + 1) s body)
            = LExpr.typeCheck (qty' :: (Δ₁ ++ [aty])) body from by rw [← h_len, ih_body]; simp [List.cons_append]]

/-- `varOpen 0` preserves typing: if `body` types in `[aty]`, then
`varOpen 0 (x, some aty) body` types in `[]`. -/
theorem varOpen_HasTypeA {T : LExprParams}
    {body : LExprM T} {x : Identifier T.IDMeta}
    {aty τ : LMonoTy}
    (h : LExpr.HasTypeA [aty] body τ)
    : LExpr.HasTypeA [] (LExpr.varOpen 0 (x, some aty) body) τ := by
  unfold LExpr.varOpen
  apply LExpr.typeCheck_to_HasTypeA
  have h_eq := @substK_typeCheck T body (fun m => .read m x (some aty)) aty []
    (fun m => LExpr.typeCheck_to_HasTypeA (by simp))
  simp only [List.length_nil, List.nil_append] at h_eq
  exact h_eq.trans (LExpr.HasTypeA_to_typeCheck h)

/-! ### Inversion lemmas for `HasTypeA`

These extract subexpression types and typing proofs from a `HasTypeA` proof,
using the computable `typeCheck` function. -/

/-- From `HasTypeA Δ (.const m c) τ`, conclude `τ = c.ty`. -/
theorem HasTypeA.const_inv {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m c τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.const m c) τ) : τ = c.ty := by
  cases h; rfl

/-- From `HasTypeA Δ (.const m c) τ`, conclude that `c` is well typed. -/
theorem HasTypeA.const_wt {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m c τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.const m c) τ) : c.wt = true := by
  cases h; assumption

/-- An operator is annotated typeable only when it carries an annotation, which
    is its type. -/
theorem HasTypeA.op_inv_opt {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m o}
    {oty : Option LMonoTy} {τ : LMonoTy}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.op m o oty) τ) : oty = some τ := by
  cases h; rfl

/-- From `HasTypeA Δ (.op m o (some ty)) τ`, conclude `τ = ty`. -/
theorem HasTypeA.op_inv {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m o ty τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.op m o (some ty)) τ) : τ = ty :=
  (Option.some.inj (HasTypeA.op_inv_opt h)).symm

/-- A free variable is annotated typeable only when it carries an annotation,
    which is its type. -/
theorem HasTypeA.fvar_inv_opt {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m x}
    {oty : Option LMonoTy} {τ : LMonoTy}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.read m x oty) τ) : oty = some τ := by
  cases h; rfl

/-- From `HasTypeA Δ (.read m x (some ty)) τ`, conclude `τ = ty`. -/
theorem HasTypeA.fvar_inv {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m x ty τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.read m x (some ty)) τ) : τ = ty :=
  (Option.some.inj (HasTypeA.fvar_inv_opt h)).symm

/-- From `HasTypeA Δ (.read m l (some ty)) τ`, every child of the location type-checks. -/
theorem HasTypeA.read_children {T : LExprParams} {L I : Type} [LocShape T.mono L I]
    [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m l ty τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.read m l (some ty)) τ) :
    ∀ c ∈ LocShape.children (T := T.mono) (I := I) l, (LExpr.typeCheck Δ c).isSome = true := by
  cases h; assumption

/-- From `HasTypeA Δ (.bvar m i) τ`, conclude `Δ[i]? = some τ`. -/
theorem HasTypeA.bvar_inv {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m i τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.bvar m i) τ) : Δ[i]? = some τ := by
  cases h; assumption

/-- From `HasTypeA Δ (.abs m name (some aty) body) τ`, extract the return type
and body typing proof. -/
@[expose]
def HasTypeA.abs_inv {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m name aty body τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.abs m name (some aty) body) τ)
    : Σ' rty, (τ = LMonoTy.arrow aty rty) ∧ LExpr.HasTypeA (aty :: Δ) body rty :=
  let tc := LExpr.typeCheck (aty :: Δ) body
  match h_tc : tc with
  | some rty =>
    ⟨rty,
     by have h' := LExpr.HasTypeA_to_typeCheck h
        unfold tc at *
        simp [h_tc, Option.bind] at h'
        exact h'.symm,
     LExpr.typeCheck_to_HasTypeA h_tc⟩
  | none =>
    absurd (LExpr.HasTypeA_to_typeCheck h)
      (by unfold tc at *
          simp [h_tc, Option.bind])

/-- An abstraction is annotated typeable only when its binder is annotated, and
    then its type is the arrow from the annotation to the body's type in the
    extended context. -/
theorem HasTypeA.abs_inv_opt {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m name}
    {oty : Option LMonoTy} {body : LExpr T.mono L} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ (.abs m name oty body) τ) :
    ∃ aty rty, oty = some aty ∧ τ = .arrow aty rty ∧
      LExpr.HasTypeA (aty :: Δ) body rty := by
  cases oty with
  | none => cases h
  | some aty =>
    obtain ⟨rty, hτ, hbody⟩ := HasTypeA.abs_inv h
    exact ⟨aty, rty, rfl, hτ, hbody⟩

/-- From `HasTypeA Δ (.app m fn arg) τ`, extract the domain type and
sub-proofs. -/
@[expose]
def HasTypeA.app_inv {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m fn arg τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.app m fn arg) τ)
    : Σ' aty, LExpr.HasTypeA Δ fn (LMonoTy.arrow aty τ) ∧ LExpr.HasTypeA Δ arg aty :=
  let tcFn := LExpr.typeCheck Δ fn
  let tcArg := LExpr.typeCheck Δ arg
  match h_fn : tcFn, h_arg : tcArg with
  | some fty, some aty =>
    match h_arr : fty.isArrow with
    | some (dom, cod) =>
      if h_eq : dom == aty then
        ⟨aty,
         by have h' := LExpr.HasTypeA_to_typeCheck h
            unfold tcFn tcArg at *
            have h_eq' : dom = aty := by grind
            simp only [typeCheck, h_fn, h_arg, guard, beq_iff_eq, Option.pure_def, Option.bind_eq_bind, Option.bind,
    h_arr, h_eq', ↓reduceIte, Option.some.injEq] at h'
            subst h'
            have h_arrow := LMonoTy.isArrow_some h_arr; subst h_arrow
            subst_vars
            exact LExpr.typeCheck_to_HasTypeA h_fn,
         LExpr.typeCheck_to_HasTypeA h_arg⟩
      else absurd (LExpr.HasTypeA_to_typeCheck h)
        (by unfold tcFn tcArg at *
            have h_eq' : ¬ dom = aty := by grind
            simp [h_fn, h_arg, h_arr, h_eq', Option.bind, guard])
    | none => absurd (LExpr.HasTypeA_to_typeCheck h)
        (by unfold tcFn tcArg at *
            simp [h_fn, h_arg, h_arr, Option.bind])
  | some _, none => absurd (LExpr.HasTypeA_to_typeCheck h)
      (by unfold tcFn tcArg at *
          simp [h_fn, h_arg, Option.bind])
  | none, _ => absurd (LExpr.HasTypeA_to_typeCheck h)
      (by unfold tcFn tcArg at *
          simp [h_fn, Option.bind])

/-- From `HasTypeA Δ (.ite m c t e) τ`, extract sub-proofs for condition,
then-branch, and else-branch. -/
theorem HasTypeA.ite_inv {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m c t e τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.ite m c t e) τ)
    : LExpr.HasTypeA Δ c .bool ∧ LExpr.HasTypeA Δ t τ ∧ LExpr.HasTypeA Δ e τ := by
  have r := LExpr.HasTypeA_to_typeCheck h
  simp only [typeCheck, guard, beq_iff_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not, Option.some.injEq, exists_const] at r
  have ⟨cty, ⟨(h_c : typeCheck Δ c = some cty), r⟩⟩ := r
  have ⟨tty, ⟨(h_t : typeCheck Δ t = some tty), r⟩⟩ := r
  have ⟨ety, ⟨(h_e : typeCheck Δ e = some ety), r⟩⟩ := r
  have ⟨(hcb : cty = .bool), r⟩ := r
  have ⟨(hte : tty = ety), (hτ : tty = τ)⟩ := r
  exact ⟨hcb ▸ LExpr.typeCheck_to_HasTypeA h_c,
    hτ ▸ LExpr.typeCheck_to_HasTypeA h_t,
    (Eq.trans (hte.symm) hτ) ▸ LExpr.typeCheck_to_HasTypeA h_e⟩

/-- From `HasTypeA Δ (.eq m e1 e2) τ`, extract the common type and
sub-proofs. -/
@[expose]
def HasTypeA.eq_inv {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m e1 e2 τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.eq m e1 e2) τ)
    : Σ' ty, (τ = .bool) ∧ LExpr.HasTypeA Δ e1 ty ∧ LExpr.HasTypeA Δ e2 ty :=
  let tc1 := LExpr.typeCheck Δ e1
  let tc2 := LExpr.typeCheck Δ e2
  match h_1 : tc1, h_2 : tc2 with
  | some ty1, some ty2 =>
    if h_eq : ty1 == ty2 then
      have heq : ty1 = ty2 := by grind
      ⟨ty1,
       by have h' := LExpr.HasTypeA_to_typeCheck h
          unfold tc1 tc2 at *
          simp [h_1, h_2, Option.bind, guard, heq] at h'
          exact h'.symm,
       LExpr.typeCheck_to_HasTypeA h_1,
       heq ▸ LExpr.typeCheck_to_HasTypeA h_2⟩
    else absurd (LExpr.HasTypeA_to_typeCheck h)
      (by unfold tc1 tc2 at *
          have h_ne : ¬ ty1 = ty2 := by grind
          simp [h_1, h_2, Option.bind, guard, h_ne])
  | some _, none => absurd (LExpr.HasTypeA_to_typeCheck h)
      (by unfold tc1 tc2 at *
          simp [h_1, h_2, Option.bind])
  | none, _ => absurd (LExpr.HasTypeA_to_typeCheck h)
      (by unfold tc1 tc2 at *
          simp [h_1, Option.bind])

/-- From `HasTypeA Δ (.quant m k name (some qty) tr body) τ`, extract the
trigger type and sub-proofs. -/
@[expose]
def HasTypeA.quant_inv {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m k name qty tr body τ}
    (h : @LExpr.HasTypeA T L I _ _ Δ (.quant m k name (some qty) tr body) τ)
    : Σ' τ_tr, (τ = .bool) ∧ LExpr.HasTypeA (qty :: Δ) tr τ_tr ∧
               LExpr.HasTypeA (qty :: Δ) body .bool :=
  let tcTr := LExpr.typeCheck (qty :: Δ) tr
  let tcBody := LExpr.typeCheck (qty :: Δ) body
  match h_tr : tcTr, h_body : tcBody with
  | some τ_tr, some bty =>
    if h_bb : bty == .bool then
      have hbb : bty = .bool := by grind
      ⟨τ_tr,
       by have h' := LExpr.HasTypeA_to_typeCheck h
          unfold tcTr tcBody at *
          simp [h_tr, h_body, Option.bind, guard, hbb] at h'
          exact h'.symm,
       LExpr.typeCheck_to_HasTypeA h_tr,
       hbb ▸ LExpr.typeCheck_to_HasTypeA h_body⟩
    else absurd (LExpr.HasTypeA_to_typeCheck h)
      (by unfold tcTr tcBody at *
          have h_nb : ¬ bty = .bool := by grind
          simp [h_tr, h_body, Option.bind, guard, h_nb])
  | some _, none => absurd (LExpr.HasTypeA_to_typeCheck h)
      (by unfold tcTr tcBody at *
          simp [h_tr, h_body, Option.bind])
  | none, _ => absurd (LExpr.HasTypeA_to_typeCheck h)
      (by unfold tcTr tcBody at *
          simp [h_tr, Option.bind])

/-- A quantifier is annotated typeable only when its binder is annotated, and
    then its type is `bool`, its body has type `bool` in the extended context,
    and its trigger is typeable there. -/
theorem HasTypeA.quant_inv_opt {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {Δ : List LMonoTy} {m k name}
    {oty : Option LMonoTy} {tr body : LExpr T.mono L} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ (.quant m k name oty tr body) τ) :
    ∃ qty τ_tr, oty = some qty ∧ τ = .bool ∧
      LExpr.HasTypeA (qty :: Δ) tr τ_tr ∧
      LExpr.HasTypeA (qty :: Δ) body .bool := by
  cases oty with
  | none => cases h
  | some qty =>
    obtain ⟨τ_tr, hτ, htr, hbody⟩ := HasTypeA.quant_inv h
    exact ⟨qty, τ_tr, rfl, hτ, htr, hbody⟩

/-- Weakening: extending the bound-variable context on the right preserves typing. -/
theorem HasTypeA_append_right {T : LExprParams} {e : LExprM T} {τ : LMonoTy} {Δ : List LMonoTy}
    (h : HasTypeA Δ e τ) (Δ' : List LMonoTy) :
    HasTypeA (Δ ++ Δ') e τ := by
  rw [HasTypeA_iff_typeCheck] at h ⊢
  have h_lc := HasTypeA_lcAt (typeCheck_to_HasTypeA h)
  have h_eq := typeCheck_of_lcAt_aux (Δ := Δ ++ Δ') (Δ' := Δ) h_lc (fun i hi => by
    simp [List.getElem?_append_left (show i < Δ.length from hi)])
  rw [h_eq]; exact h

end -- public section

end Lambda
