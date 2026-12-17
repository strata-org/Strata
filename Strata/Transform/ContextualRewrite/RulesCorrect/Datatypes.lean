/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.Spec
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.Transform.ContextualRewrite.Rules
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.LTyUnifyProps
import all Strata.DL.Lambda.LTyProps
import all Strata.Util.ListMapProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.TypeFactoryProps
import all Strata.DL.Lambda.TypeFactoryWFProps
import all Strata.DL.Lambda.DatatypeFactoryWFProps
import all Strata.DL.Lambda.Denote.LExprDenoteConstrs
import Strata.Transform.ContextualRewrite.RulesCorrect.Connectives

/-! # The datatype rules are sound

What is proved:

* `datatypeRules_sound`: each rule of the datatype theory (`datatypeRules`) gives sound steps in
  every model where the theory's operators have their meaning (`DatatypeEnv.Model`) and so do
  the operators the rules build (`Builders`). The tester and selector rules read the model
  condition (`testerCtorRule_sound`, `selectorCtorRule_sound`, `testerOtherRule_sound`,
  `testerExhaustRule_sound`); equations between constructor applications use the disjointness
  and injectivity of constructors, at one type valuation, as constructors giving a common type
  have the same output type (`eqCtorDiffRule_sound`, `eqCtorSameRule_sound`); the `ite` rules
  hold in every model (`pushIteDatatypeRule_sound`, `pushIteEqRule_sound`).

That the model condition holds in every model of a function table is proved in
`ContextualRewrite.RulesCorrect.DatatypeTables`. -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

/-- The model condition the datatype rules are sound for. -/
@[expose] def DatatypeRuleModel (F : Lambda.Factory CoreLParams) (dt : DatatypeEnv)
    (tc : TyConstrInterp) (op : OpInterp tc) : Prop :=
  DatatypeEnv.Model F dt tc op ∧ Builders F tc op

/-! ## Values of terms -/

section Values

variable {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal CoreLParams tc}
  {vt : TyVarVal} {Δ : List LMonoTy}

/-- An equation is `true` exactly when its sides have the same value. -/
private theorem den_eq_iff (bv : BVarVal tc vt Δ) {m : ExprSourceLoc} {a b : Expression.Expr}
    {T : LMonoTy} (ha : LExpr.HasTypeA Δ a T) (hb : LExpr.HasTypeA Δ b T)
    (h : LExpr.HasTypeA Δ (.eq m a b) .bool) :
    (LExpr.denote tc op fv vt bv (.eq m a b) .bool h : Bool) = true ↔
      LExpr.denote tc op fv vt bv a T ha = LExpr.denote tc op fv vt bv b T hb :=
  ⟨denote_eq_true_implies_eq bv ha hb h, denote_eq_true bv ha hb h⟩

/-- Equations between sides of the same values have the same value. -/
private theorem den_eq_congr (bv : BVarVal tc vt Δ) {m m' : ExprSourceLoc}
    {a a' b b' : Expression.Expr} {T : LMonoTy} (ha : LExpr.HasTypeA Δ a T)
    (ha' : LExpr.HasTypeA Δ a' T) (hb : LExpr.HasTypeA Δ b T) (hb' : LExpr.HasTypeA Δ b' T)
    (h : LExpr.HasTypeA Δ (.eq m a b) .bool) (h' : LExpr.HasTypeA Δ (.eq m' a' b') .bool)
    (h1 : LExpr.denote tc op fv vt bv a T ha = LExpr.denote tc op fv vt bv a' T ha')
    (h2 : LExpr.denote tc op fv vt bv b T hb = LExpr.denote tc op fv vt bv b' T hb') :
    (LExpr.denote tc op fv vt bv (.eq m a b) .bool h : Bool) =
      LExpr.denote tc op fv vt bv (.eq m' a' b') .bool h' := by
  have e1 := den_eq_iff (op := op) (fv := fv) bv ha hb h
  have e2 := den_eq_iff (op := op) (fv := fv) bv ha' hb' h'
  rw [h1, h2] at e1
  exact Bool.eq_iff_iff.mpr (e1.trans e2.symm)


/-- A pointwise relation relates the elements at each index. -/
private theorem rel₂_get {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Rel₂ R xs ys → ∀ {i : Nat} {x : α} {y : β},
      xs[i]? = some x → ys[i]? = some y → R x y
  | [], [], .nil, i, x, y, hx, _ => by simp at hx
  | _ :: _, _ :: _, .cons h _, 0, x, y, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
    subst hx hy; exact h
  | _ :: _, _ :: _, .cons _ hs, i + 1, x, y, hx, hy => by
    simp only [List.getElem?_cons_succ] at hx hy
    exact rel₂_get hs hx hy

/-- Related lists have the same elements at an index where one has one. -/
private theorem rel₂_get_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Rel₂ R xs ys → ∀ {i : Nat} {x : α},
      xs[i]? = some x → ∃ y, ys[i]? = some y
  | [], [], .nil, i, x, hx => by simp at hx
  | _ :: _, y :: _, .cons _ _, 0, x, hx => ⟨y, rfl⟩
  | _ :: _, _ :: _, .cons _ hs, i + 1, x, hx => by
    simp only [List.getElem?_cons_succ] at hx ⊢
    exact rel₂_get_right hs hx

/-- The element of a list of values at an index is the value of the term there. -/
private theorem denoteArgs_get (bv : BVarVal tc vt Δ) :
    ∀ {ts : List Expression.Expr} {tys : List LMonoTy} (h : List.Rel₂ (LExpr.HasTypeA Δ) ts tys)
      {i : Nat} {x : Expression.Expr} {ty : LMonoTy}, (ts[i]? = some x) → (tys[i]? = some ty) →
      ∀ (hi : (tys.map (LMonoTy.substTyVars vt))[i]? = some (ty.substTyVars vt))
        (he : LExpr.HasTypeA Δ x ty),
      (denoteArgs tc op fv vt bv ts tys h).get i hi = LExpr.denote tc op fv vt bv x ty he
  | [], [], .nil, i, x, ty, hes, _, _, _ => by simp at hes
  | _ :: _, _ :: _, .cons _ _, 0, x, ty, hes, htys, hi, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hes htys
    subst hes htys; rfl
  | _ :: _, _ :: _, .cons _ hs, i + 1, x, ty, hes, htys, hi, he => by
    simp only [List.getElem?_cons_succ] at hes htys
    exact denoteArgs_get bv hs hes htys _ he

/-- An element of a cast list is the element of the list. -/
private theorem hlist_get_cast {f : LSort → Type} {xs ys : List LSort} (h : xs = ys)
    (l : HList f xs) {i : Nat} {a : LSort} (hi : xs[i]? = some a) :
    (HList.cast h l).get i (h ▸ hi) = l.get i hi := by
  subst h; rfl

/-- Two nonempty heterogeneous lists are equal exactly when their heads and tails are. -/
private theorem hcons_iff {α : Type} {f : α → Type} {a : α} {as : List α} {x y : f a}
    {xs ys : HList f as} : HList.cons x xs = HList.cons y ys ↔ x = y ∧ xs = ys :=
  ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- The equations between the arguments of two lists of arguments of the same types are
    Boolean. -/
private theorem zipEqs_ty (m : ExprSourceLoc) :
    ∀ {xs ys : List Expression.Expr} {tys : List LMonoTy},
      List.Rel₂ (LExpr.HasTypeA Δ) xs tys → List.Rel₂ (LExpr.HasTypeA Δ) ys tys →
      ∀ q ∈ (xs.zip ys).map (fun (x, y) => (LExpr.eq m x y : Expression.Expr)),
        LExpr.HasTypeA Δ q .bool
  | [], [], [], .nil, .nil => by simp
  | x :: xs, y :: ys, ty :: tys, .cons hx hxs, .cons hy hys => by
    rw [List.zip_cons_cons, List.map_cons]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .eq hx hy
    · exact zipEqs_ty m hxs hys q hq
  | [], _ :: _, _, .nil, h => nomatch h
  | _ :: _, [], _, .cons _ _, h => nomatch h

/-- The equations between the arguments of two lists of arguments of the same types are
    Boolean, and all `true` exactly when the lists have the same values. -/
private theorem zipEqs_ok (bv : BVarVal tc vt Δ) (m : ExprSourceLoc) :
    ∀ {xs ys : List Expression.Expr} {tys : List LMonoTy}
      (hxs : List.Rel₂ (LExpr.HasTypeA Δ) xs tys) (hys : List.Rel₂ (LExpr.HasTypeA Δ) ys tys),
      (∀ q ∈ (xs.zip ys).map (fun (x, y) => (LExpr.eq m x y : Expression.Expr)),
        LExpr.HasTypeA Δ q .bool) ∧
      (denoteArgs tc op fv vt bv xs tys hxs = denoteArgs tc op fv vt bv ys tys hys ↔
        ∀ q ∈ (xs.zip ys).map (fun (x, y) => (LExpr.eq m x y : Expression.Expr)),
          ∀ hq : LExpr.HasTypeA Δ q .bool, (LExpr.denote tc op fv vt bv q .bool hq : Bool) = true)
  | [], [], [], .nil, .nil => by simp [denoteArgs]
  | x :: xs, y :: ys, ty :: tys, .cons hx hxs, .cons hy hys => by
    obtain ⟨ih1, ih2⟩ := zipEqs_ok bv m hxs hys
    rw [List.zip_cons_cons, List.map_cons]
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .eq hx hy
      · exact ih1 q hq
    · rw [List.forall_mem_cons]
      show HList.cons _ _ = HList.cons _ _ ↔ _
      rw [hcons_iff, ih2]
      exact and_congr_left' ⟨fun h hq => (den_eq_iff bv hx hy hq).mpr h,
        fun h => (den_eq_iff bv hx hy (.eq hx hy)).mp (h _)⟩
  | [], _ :: _, _, .nil, h => nomatch h
  | _ :: _, [], _, .cons _ _, h => nomatch h
end Values

/-- The type valuation that substitutes `S` and then values the result as `vt`. -/
private def substVal (vt : TyVarVal) (S : Subst) : TyVarVal :=
  fun x => match S.find? x with | some t => LMonoTy.substTyVars vt t | none => vt x

/-- Valuing a type after the substitution `S` is valuing it under `substVal vt S`. -/
private theorem substTyVars_substVal (vt : TyVarVal) (S : Subst) (ty : LMonoTy) :
    LMonoTy.substTyVars vt (LMonoTy.subst S ty) = LMonoTy.substTyVars (substVal vt S) ty :=
  substTyVars_subst vt S ty

/-! ## The connectives the rules build -/

section Connectives

variable {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp} {op : OpInterp tc}
  {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}

/-- The operands of a typed `∨` are Boolean. -/
private theorem ty_mkOr_inv {a b : Expression.Expr} (h : LExpr.HasTypeA Δ (mkOr a b) .bool) :
    LExpr.HasTypeA Δ a .bool ∧ LExpr.HasTypeA Δ b .bool := by
  unfold mkOr at h; rw [boolOrOp_eq] at h
  cases h with | app hf hb => cases hf with | app ho ha => cases ho; exact ⟨ha, hb⟩

/-- The operands of a typed `∧` are Boolean. -/
private theorem ty_mkAnd_inv {a b : Expression.Expr} (h : LExpr.HasTypeA Δ (mkAnd a b) .bool) :
    LExpr.HasTypeA Δ a .bool ∧ LExpr.HasTypeA Δ b .bool := by
  unfold mkAnd at h; rw [boolAndOp_eq] at h
  cases h with | app hf hb => cases hf with | app ho ha => cases ho; exact ⟨ha, hb⟩

/-- The operand of a typed `¬` is Boolean. -/
private theorem ty_mkNot_inv {a : Expression.Expr} (h : LExpr.HasTypeA Δ (mkNot a) .bool) :
    LExpr.HasTypeA Δ a .bool := by
  unfold mkNot at h; rw [boolNotOp_eq] at h
  cases h with | app ho ha => cases ho; exact ha

/-- A free variable of `mkOr a b` is one of `a` or of `b`. -/
private theorem fvars_mkOr {a b : Expression.Expr} :
    ∀ p ∈ LExpr.freeVars (mkOr a b), p ∈ LExpr.freeVars a ∨ p ∈ LExpr.freeVars b := by
  intro p hp
  simp only [mkOr, boolOrOp_eq, LExpr.freeVars, List.nil_append, List.mem_append] at hp
  exact hp

/-- A free variable of `mkAnd a b` is one of `a` or of `b`. -/
private theorem fvars_mkAnd {a b : Expression.Expr} :
    ∀ p ∈ LExpr.freeVars (mkAnd a b), p ∈ LExpr.freeVars a ∨ p ∈ LExpr.freeVars b := by
  intro p hp
  simp only [mkAnd, boolAndOp_eq, LExpr.freeVars, List.nil_append, List.mem_append] at hp
  exact hp

/-- A free variable of `mkNot a` is one of `a`. -/
private theorem fvars_mkNot {a : Expression.Expr} :
    ∀ p ∈ LExpr.freeVars (mkNot a), p ∈ LExpr.freeVars a := by
  intro p hp
  simpa only [mkNot, boolNotOp_eq, LExpr.freeVars, List.nil_append] using hp

/-- A property that a binary connective's applications have exactly when both operands do
    holds of a fold of it exactly when it holds of every operand. -/
private theorem fold_props (mk : Expression.Expr → Expression.Expr → Expression.Expr)
    (P : Expression.Expr → Prop) (hP : ∀ a b, P (mk a b) ↔ P a ∧ P b) :
    ∀ (ps : List Expression.Expr) (p : Expression.Expr), P (ps.foldl mk p) ↔ P p ∧ ∀ q ∈ ps, P q
  | [], p => by simp
  | q :: ps, p => by
    rw [List.foldl_cons, fold_props mk P hP ps, hP]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- A fold of `∨` is `true` only where an operand is. -/
private theorem den_foldOr (hB : Builders F tc op) (bv : BVarVal tc vt Δ) :
    ∀ (ps : List Expression.Expr) (p : Expression.Expr)
      (h : LExpr.HasTypeA Δ (ps.foldl mkOr p) .bool),
      (LExpr.denote tc op fv vt bv (ps.foldl mkOr p) .bool h : Bool) = true →
      ∃ q ∈ p :: ps, ∃ hq : LExpr.HasTypeA Δ q .bool,
        (LExpr.denote tc op fv vt bv q .bool hq : Bool) = true
  | [], p, h, hv => ⟨p, List.mem_cons_self, h, hv⟩
  | q :: ps, p, h, hv => by
    obtain ⟨r, hr, hrt, hrv⟩ := den_foldOr hB bv ps (mkOr p q) h hv
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨hp, hq⟩ := ty_mkOr_inv hrt
      rw [mkOr_den hB bv hp hq] at hrv
      rcases Bool.or_eq_true_iff.mp hrv with hv | hv
      · exact ⟨p, List.mem_cons_self, hp, hv⟩
      · exact ⟨q, by simp, hq, hv⟩
    · exact ⟨r, by simp [hr], hrt, hrv⟩

/-- A fold of `∧` is `true` exactly where every operand is. -/
private theorem den_foldAnd (hB : Builders F tc op) (bv : BVarVal tc vt Δ) :
    ∀ (ps : List Expression.Expr) (p : Expression.Expr)
      (h : LExpr.HasTypeA Δ (ps.foldl mkAnd p) .bool),
      (LExpr.denote tc op fv vt bv (ps.foldl mkAnd p) .bool h : Bool) = true ↔
      ∀ q ∈ p :: ps, ∀ hq : LExpr.HasTypeA Δ q .bool,
        (LExpr.denote tc op fv vt bv q .bool hq : Bool) = true
  | [], p, h => by
    simp only [List.foldl_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ⟨fun hv _ => hv, fun hv => hv h⟩
  | q :: ps, p, h => by
    refine (den_foldAnd hB bv ps (mkAnd p q) h).trans ?_
    have ht := ((fold_props mkAnd (fun x => LExpr.HasTypeA Δ x .bool)
      (fun _ _ => ⟨ty_mkAnd_inv, fun ⟨ha, hb⟩ => mkAnd_ty ha hb⟩) ps _).mp h).1
    obtain ⟨hp, hq⟩ := ty_mkAnd_inv ht
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [show (∀ hr : LExpr.HasTypeA Δ (mkAnd p q) .bool,
        (LExpr.denote tc op fv vt bv (mkAnd p q) .bool hr : Bool) = true) ↔
        (LExpr.denote tc op fv vt bv p .bool hp : Bool) = true ∧
          (LExpr.denote tc op fv vt bv q .bool hq : Bool) = true from
      ⟨fun hv => by
          have h1 := hv ht
          rw [mkAnd_den hB bv hp hq ht] at h1
          exact Bool.and_eq_true_iff.mp h1,
        fun hv hr => by rw [mkAnd_den hB bv hp hq hr]; exact Bool.and_eq_true_iff.mpr hv⟩]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun _ => h1, fun _ => h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1 hp, h2 hq⟩, h3⟩

end Connectives

/-! ## Constructor applications -/

section CtorApp

variable {F : Lambda.Factory CoreLParams}

/-- `x` is a part of `e`: it keeps the operators consistent and mentions only free variables
    of `e`. -/
private def PartOf (F : Lambda.Factory CoreLParams) (x e : Expression.Expr) : Prop :=
  (OpsConsistentR F e → OpsConsistentR F x) ∧ ∀ p ∈ LExpr.freeVars x, p ∈ LExpr.freeVars e

/-- Each argument `spine?` collects is collected before or is a part of the term. -/
private theorem spine_part : ∀ {e : Expression.Expr} {acc all} {op : Expression.Expr},
    spine? e acc = some (op, all) → ∀ x ∈ all, x ∈ acc ∨ PartOf F x.2 e
  | .app m f a, acc, all, op, hs, x, hx => by
    simp only [spine?] at hs
    rcases spine_part hs x hx with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨fun ho => ho.app_inv.2, fun p hp => by
          simp only [LExpr.freeVars, List.mem_append]; exact Or.inr hp⟩
      · exact Or.inl h
    · exact Or.inr ⟨fun ho => h.1 ho.app_inv.1, fun p hp => by
        simp only [LExpr.freeVars, List.mem_append]; exact Or.inl (h.2 p hp)⟩
  | .op .., acc, all, op, hs, x, hx => by
    simp only [spine?, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    exact Or.inl hx
  | .const .., _, _, _, hs, _, _ | .bvar .., _, _, _, hs, _, _
  | .read .., _, _, _, hs, _, _ | .abs .., _, _, _, hs, _, _
  | .quant .., _, _, _, hs, _, _ | .ite .., _, _, _, hs, _, _
  | .eq .., _, _, _, hs, _, _ => by simp [spine?] at hs

/-- The operator `spine?` reads keeps the operators consistent. -/
private theorem spine_op_ops : ∀ {e : Expression.Expr} {acc all} {op : Expression.Expr},
    spine? e acc = some (op, all) → OpsConsistentR F e → OpsConsistentR F op
  | .app m f a, acc, all, op, hs, ho => by
    simp only [spine?] at hs
    exact spine_op_ops hs ho.app_inv.1
  | .op .., acc, all, op, hs, ho => by
    simp only [spine?, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    exact ho
  | .const .., _, _, _, hs, _ | .bvar .., _, _, _, hs, _
  | .read .., _, _, _, hs, _ | .abs .., _, _, _, hs, _
  | .quant .., _, _, _, hs, _ | .ite .., _, _, _, hs, _
  | .eq .., _, _, _, hs, _ => by simp [spine?] at hs

/-- Applying a cast function to a first argument and the rest. -/
private theorem applyArgs_peel {tc : TyConstrInterp} {ret s1 r : LSort} {ss : List LSort}
    (f : SortDenote tc (.tcons "arrow" [s1, r])) (h_small : r = LSort.mkArrow ret ss)
    (h_full : LSort.tcons "arrow" [s1, r] = LSort.mkArrow ret (s1 :: ss))
    (x : SortDenote tc s1) (rest : HList (SortDenote tc) ss) :
    SortDenote.applyArgs tc (cast (congrArg (SortDenote tc) h_full) f) (.cons x rest) =
      SortDenote.applyArgs tc (cast (congrArg (SortDenote tc) h_small) (f x)) rest := by
  subst h_small; rfl

/-- The value of a term `spine?` reads as an operator applied to arguments, given the values
    of the arguments already collected: the operator's value applied to all of them. -/
private theorem spine_den {Δ : List LMonoTy} :
    ∀ {e : Expression.Expr} {acc all : List (ExprSourceLoc × Expression.Expr)}
      {op : Expression.Expr}, spine? e acc = some (op, all) →
    ∀ {τ : LMonoTy} {accTys : List LMonoTy} (he : LExpr.HasTypeA Δ e (.mkArrow' τ accTys))
      (hacc : List.Rel₂ (LExpr.HasTypeA Δ) (acc.map (·.2)) accTys),
    ∃ allTys, ∃ (hall : List.Rel₂ (LExpr.HasTypeA Δ) (all.map (·.2)) allTys)
      (hop : LExpr.HasTypeA Δ op (.mkArrow' τ allTys)),
      ∀ (tc : TyConstrInterp) (oi : OpInterp tc) (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)
        (ρ : BVarVal tc vt Δ),
        SortDenote.applyArgs tc (cast (congrArg (SortDenote tc) (substTyVars_mkArrow' vt τ accTys))
            (LExpr.denote tc oi fv vt ρ e _ he)) (denoteArgs tc oi fv vt ρ _ _ hacc) =
          SortDenote.applyArgs tc
            (cast (congrArg (SortDenote tc) (substTyVars_mkArrow' vt τ allTys))
              (LExpr.denote tc oi fv vt ρ op _ hop)) (denoteArgs tc oi fv vt ρ _ _ hall)
  | .app m f a, acc, all, op, hs, τ, accTys, he, hacc => by
    simp only [spine?] at hs
    cases he with
    | app hf ha =>
      rename_i A
      have hacc' : List.Rel₂ (LExpr.HasTypeA Δ) (((m, a) :: acc).map (·.2)) (A :: accTys) :=
        .cons ha hacc
      obtain ⟨allTys, hall, hop, heq⟩ := spine_den hs (τ := τ) (accTys := A :: accTys) hf hacc'
      refine ⟨allTys, hall, hop, fun tc oi fv vt ρ => ?_⟩
      rw [← heq tc oi fv vt ρ, denote_app ρ hf ha]
      exact (applyArgs_peel _ (substTyVars_mkArrow' vt τ accTys)
        (substTyVars_mkArrow' vt τ (A :: accTys)) _ _).symm
  | .op .., acc, all, op, hs, τ, accTys, he, hacc => by
    simp only [spine?, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨accTys, hacc, he, fun _ _ _ _ _ => rfl⟩
  | .const .., _, _, _, hs, _, _, _, _ | .bvar .., _, _, _, hs, _, _, _, _
  | .read .., _, _, _, hs, _, _, _, _ | .abs .., _, _, _, hs, _, _, _, _
  | .quant .., _, _, _, hs, _, _, _, _ | .ite .., _, _, _, hs, _, _, _, _
  | .eq .., _, _, _, hs, _, _, _, _ => by simp [spine?] at hs

/-- A term `ctorApp?` reads as a constructor application is its constructor applied to its
    arguments, with as many arguments as the constructor's arity. -/
private theorem ctorApp_spine {dt : DatatypeEnv} {e : Expression.Expr} {n : String}
    {args : List Expression.Expr} (h : dt.ctorApp? e = some (n, args)) :
    ∃ mo oty all, spine? e [] = some (.op mo ⟨n, ()⟩ oty, all) ∧ args = all.map (·.2) ∧
      dt.ctors.get? n = some args.length := by
  unfold DatatypeEnv.ctorApp? at h
  split at h
  · rename_i mo o oty
    split at h
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨mo, oty, [], by simp [spine?], rfl, by simpa using hk⟩
    · cases h
  · split at h
    · rename_i mo o oty all hs
      split at h
      · rename_i hk
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨mo, oty, all, hs, rfl, by simpa using hk⟩
      · cases h
    · cases h
  · cases h

/-- The arguments `ctorApp?` reads are parts of the term. -/
private theorem ctorApp_part {dt : DatatypeEnv} {e : Expression.Expr} {n : String}
    {args : List Expression.Expr} (h : dt.ctorApp? e = some (n, args)) :
    ∀ x ∈ args, PartOf F x e := by
  obtain ⟨mo, oty, all, hs, rfl, -⟩ := ctorApp_spine h
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rcases spine_part hs y hy with h | h
  · cases h
  · exact h

end CtorApp

/-! ## Constructor applications in a model of the datatype theory -/

section CtorModel

variable {F : Lambda.Factory CoreLParams} {dt : DatatypeEnv}

/-- **The value of a constructor application**: its constructor's value, at the type of the
    application and its arguments, applied to the values of the arguments. -/
private theorem ctorApp_den {e : Expression.Expr} {n : String} {args : List Expression.Expr}
    (hca : dt.ctorApp? e = some (n, args)) {Δ : List LMonoTy} {τ : LMonoTy}
    (he : LExpr.HasTypeA Δ e τ) :
    ∃ mo argTys, ∃ hargs : List.Rel₂ (LExpr.HasTypeA Δ) args argTys,
      (OpsConsistentR F e → OpsConsistentR F (.op mo ⟨n, ()⟩ (some (.mkArrow' τ argTys)))) ∧
      ∀ (tc : TyConstrInterp) (oi : OpInterp tc) (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)
        (ρ : BVarVal tc vt Δ),
        LExpr.denote tc oi fv vt ρ e τ he =
          SortDenote.applyArgs tc
            (cast (congrArg (SortDenote tc) (substTyVars_mkArrow' vt τ argTys))
              (oi n ((LMonoTy.mkArrow' τ argTys).substTyVars vt)))
            (denoteArgs tc oi fv vt ρ args argTys hargs) := by
  obtain ⟨mo, oty, all, hs, rfl, -⟩ := ctorApp_spine hca
  obtain ⟨allTys, hall, hop, heq⟩ := spine_den hs (τ := τ) (accTys := []) he .nil
  cases hop
  refine ⟨mo, allTys, hall, fun ho => spine_op_ops hs ho, fun tc oi fv vt ρ => ?_⟩
  have h' := heq tc oi fv vt ρ
  rw [denote_op] at h'
  exact h'

/-- **The constructor of a constructor application**: a constructor function of the table with
    the application's name, whose signature, at some instance, gives the type of the
    application and of its arguments. -/
private theorem ctorApp_fn {tc : TyConstrInterp} {op : OpInterp tc}
    (hm : DatatypeEnv.Model F dt tc op) {e : Expression.Expr} {n : String}
    {args : List Expression.Expr} (hca : dt.ctorApp? e = some (n, args)) {mo : ExprSourceLoc}
    {τ : LMonoTy} {argTys : List LMonoTy} (hlen : argTys.length = args.length)
    (hops : OpsConsistentR F (.op mo ⟨n, ()⟩ (some (.mkArrow' τ argTys)))) :
    ∃ f S, F[n]? = some f ∧ f.isConstr = true ∧ τ = f.output.subst S ∧
      argTys = (f.inputs.map Prod.snd).map (LMonoTy.subst S) := by
  obtain ⟨-, -, -, -, -, hk⟩ := ctorApp_spine hca
  obtain ⟨f, hF, hconstr, hin, -⟩ := hm.ctor n _ hk
  obtain ⟨S, hS⟩ := OpsConsistentR.op_inv_of_declared hF hops
  rw [subst_mkArrow'] at hS
  have hl : argTys.length = ((f.inputs.map Prod.snd).map (LMonoTy.subst S)).length := by
    simp only [List.length_map]; rw [hlen, ← hin]
    exact (List.length_map (f := Prod.snd) (as := (f.inputs : List _))).symm
  obtain ⟨h1, h2⟩ := LMonoTy.mkArrow'_injective hl hS
  exact ⟨f, S, hF, hconstr, h1, h2⟩

/-- Applying a function given at one sort to arguments, as the same function at an equal
    sort. -/
private theorem applyArgs_transport {tc : TyConstrInterp} (G : (s : LSort) → SortDenote tc s)
    {S0 R R' : LSort} {L L' : List LSort} (hS : S0 = LSort.mkArrow R L) (hR : R = R')
    (hL : L = L') (d : HList (SortDenote tc) L) :
    SortDenote.applyArgs tc (cast (congrArg (SortDenote tc) hS) (G S0)) d =
      cast (congrArg (SortDenote tc) hR.symm)
        (SortDenote.applyArgs tc (G (LSort.mkArrow R' L')) (HList.cast hL d)) := by
  subst hS hR hL; rfl

/-- **The value of a constructor application**, as the constructor function applied at the
    instance `S` of its signature. -/
private theorem ctor_val {tc : TyConstrInterp} (oi : OpInterp tc) (vt : TyVarVal)
    {f : LFunc CoreLParams} {S : Subst} {τ : LMonoTy} {argTys : List LMonoTy}
    (hτ : τ = f.output.subst S) (hargs : argTys = (f.inputs.map Prod.snd).map (LMonoTy.subst S))
    (d : HList (SortDenote tc) (argTys.map (LMonoTy.substTyVars vt))) :
    ∃ (hR : τ.substTyVars vt = f.output.substTyVars (substVal vt S))
      (hL : argTys.map (LMonoTy.substTyVars vt) =
        f.inputs.values.map (LMonoTy.substTyVars (substVal vt S))),
      SortDenote.applyArgs tc
          (cast (congrArg (SortDenote tc) (substTyVars_mkArrow' vt τ argTys))
            (oi f.name.name ((LMonoTy.mkArrow' τ argTys).substTyVars vt))) d =
        cast (congrArg (SortDenote tc) hR.symm)
          (constrApp tc oi f (substVal vt S) (HList.cast hL d)) := by
  have hR : τ.substTyVars vt = f.output.substTyVars (substVal vt S) := by
    rw [hτ]; exact substTyVars_substVal vt S f.output
  have hL : argTys.map (LMonoTy.substTyVars vt) =
      f.inputs.values.map (LMonoTy.substTyVars (substVal vt S)) := by
    rw [hargs, ListMap.values_eq_map_snd, List.map_map]
    congr 1; funext ty; exact substTyVars_substVal vt S ty
  exact ⟨hR, hL, applyArgs_transport (oi f.name.name) (substTyVars_mkArrow' vt τ argTys) hR hL d⟩

/-- **A constructor application denotes its constructor function applied to its
    arguments**: the constructor function of the table with the application's name, at an
    instance `S` of its signature giving the type of the application and of its arguments,
    applied at the type valuation `substVal vt S` to the values of the arguments; and so at
    every such instance. -/
private theorem ctorApp_constr {tc : TyConstrInterp} {op : OpInterp tc}
    (hm : DatatypeEnv.Model F dt tc op) {e : Expression.Expr} {n : String}
    {args : List Expression.Expr} (hca : dt.ctorApp? e = some (n, args)) {Δ : List LMonoTy}
    {τ : LMonoTy} (he : LExpr.HasTypeA Δ e τ) (hops : OpsConsistentR F e) :
    ∃ argTys, ∃ hargs : List.Rel₂ (LExpr.HasTypeA Δ) args argTys, ∃ f S,
      F[n]? = some f ∧ f.isConstr = true ∧ τ = f.output.subst S ∧
      argTys = (f.inputs.map Prod.snd).map (LMonoTy.subst S) ∧
      ∀ S', τ = f.output.subst S' → argTys = (f.inputs.map Prod.snd).map (LMonoTy.subst S') →
      ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (ρ : BVarVal tc vt Δ),
        ∃ (hR : τ.substTyVars vt = f.output.substTyVars (substVal vt S'))
          (hL : argTys.map (LMonoTy.substTyVars vt) =
            f.inputs.values.map (LMonoTy.substTyVars (substVal vt S'))),
          LExpr.denote tc op fv vt ρ e τ he =
            cast (congrArg (SortDenote tc) hR.symm)
              (constrApp tc op f (substVal vt S')
                (HList.cast hL (denoteArgs tc op fv vt ρ args argTys hargs))) := by
  obtain ⟨mo, argTys, hargs, hopc, hden⟩ := ctorApp_den (F := F) hca he
  obtain ⟨f, S, hF, hconstr, hτ, hargTys⟩ := ctorApp_fn hm hca hargs.length_eq.symm (hopc hops)
  refine ⟨argTys, hargs, f, S, hF, hconstr, hτ, hargTys, fun S' hτ' hargTys' fv vt ρ => ?_⟩
  have hname := FactoryG.getElem?_name hF
  obtain ⟨hR, hL, heq⟩ :=
    ctor_val op vt hτ' hargTys' (denoteArgs tc op fv vt ρ args argTys hargs)
  rw [hname] at heq
  exact ⟨hR, hL, (hden tc op fv vt ρ).trans heq⟩

/-- Applications of one constructor the theory knows at the same type have arguments of the
    same types: its inputs mention only type variables of its output. -/
private theorem ctor_argTys {tc : TyConstrInterp} {op : OpInterp tc}
    (hm : DatatypeEnv.Model F dt tc op) {n : String} {k : Nat} (hk : dt.ctors.get? n = some k)
    {f : LFunc CoreLParams} (hF : F[n]? = some f) {S₁ S₂ : Subst}
    (h : f.output.subst S₁ = f.output.subst S₂) :
    (f.inputs.map Prod.snd).map (LMonoTy.subst S₁) =
      (f.inputs.map Prod.snd).map (LMonoTy.subst S₂) := by
  obtain ⟨f', hF', -, -, hvars⟩ := hm.ctor n k hk
  rw [hF] at hF'; cases hF'
  apply agree_on_freeVars_implies_subst_eq_list
  intro v hv
  obtain ⟨a, ha, hva⟩ := LMonoTys.freeVars_exists hv
  rw [← ListMap.values_eq_map_snd] at ha
  exact subst_eq_implies_agree_on_freeVars h v (hvars a ha v hva)


/-- Casting a list is injective. -/
private theorem hlist_cast_inj {f : LSort → Type} {xs ys : List LSort} (h : xs = ys)
    {l l' : HList f xs} (hl : HList.cast h l = HList.cast h l') : l = l' := by
  subst h; exact hl

/-- `h ▸ x` is `x`, up to the type. -/
private theorem rec_heq {tc : TyConstrInterp} {O₁ O₂ : LSort} (h : O₁ = O₂)
    (x : SortDenote tc O₁) : HEq (h ▸ x : SortDenote tc O₂) x := by
  subst h; rfl

/-- **Applications of one constructor at the same type** have arguments of the same types,
    and are equal exactly when their arguments are. -/
private theorem ctor_same {tc : TyConstrInterp} {op : OpInterp tc}
    (hm : DatatypeEnv.Model F dt tc op) {a b : Expression.Expr} {n : String}
    {as bs : List Expression.Expr} (ha : dt.ctorApp? a = some (n, as))
    (hb : dt.ctorApp? b = some (n, bs)) (hoa : OpsConsistentR F a) (hob : OpsConsistentR F b)
    {Δ : List LMonoTy} {τ : LMonoTy} (hta : LExpr.HasTypeA Δ a τ) (htb : LExpr.HasTypeA Δ b τ) :
    ∃ argTys, ∃ (has : List.Rel₂ (LExpr.HasTypeA Δ) as argTys)
      (hbs : List.Rel₂ (LExpr.HasTypeA Δ) bs argTys),
      ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (ρ : BVarVal tc vt Δ),
        LExpr.denote tc op fv vt ρ a τ hta = LExpr.denote tc op fv vt ρ b τ htb ↔
          denoteArgs tc op fv vt ρ as argTys has = denoteArgs tc op fv vt ρ bs argTys hbs := by
  obtain ⟨tysA, has, f, S, hF, hconstr, hτ, htysA, hvalA⟩ := ctorApp_constr hm ha hta hoa
  obtain ⟨tysB, hbs, f', S', hF', -, hτ', htysB, hvalB⟩ := ctorApp_constr hm hb htb hob
  rw [hF] at hF'; cases hF'
  obtain ⟨-, -, -, -, -, hk⟩ := ctorApp_spine ha
  have htys : tysB = tysA :=
    htysB.trans ((ctor_argTys hm hk hF (hτ.symm.trans hτ')).symm.trans htysA.symm)
  subst htys
  refine ⟨tysB, has, hbs, fun fv vt ρ => ?_⟩
  obtain ⟨_, hL, hdA⟩ := hvalA S hτ htysA fv vt ρ
  obtain ⟨_, _, hdB⟩ := hvalB S hτ htysA fv vt ρ
  rw [hdA, hdB]
  constructor
  · intro h
    have h1 := cast_injective _ h
    have h2 := hm.constr.constr_injective f (FactoryG.getElem?_is_some_implies_mem hF) hconstr
      (substVal vt S) _ _ h1
    exact hlist_cast_inj hL h2
  · intro h; rw [h]

/-- **Applications of different constructors at the same type** are different. -/
private theorem ctor_ne {tc : TyConstrInterp} {op : OpInterp tc}
    (hm : DatatypeEnv.Model F dt tc op) {a b : Expression.Expr} {na nb : String}
    {as bs : List Expression.Expr} (ha : dt.ctorApp? a = some (na, as))
    (hb : dt.ctorApp? b = some (nb, bs)) (hne : na ≠ nb) (hoa : OpsConsistentR F a)
    (hob : OpsConsistentR F b) {Δ : List LMonoTy} {τ : LMonoTy} (hta : LExpr.HasTypeA Δ a τ)
    (htb : LExpr.HasTypeA Δ b τ) (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)
    (ρ : BVarVal tc vt Δ) :
    LExpr.denote tc op fv vt ρ a τ hta ≠ LExpr.denote tc op fv vt ρ b τ htb := by
  obtain ⟨tysA, has, f, S, hF, hconstr, hτ, htysA, hvalA⟩ := ctorApp_constr hm ha hta hoa
  obtain ⟨tysB, hbs, f', S', hF', hconstr', hτ', htysB, hvalB⟩ := ctorApp_constr hm hb htb hob
  obtain ⟨-, -, -, -, -, hka⟩ := ctorApp_spine ha
  obtain ⟨-, -, -, -, -, hkb⟩ := ctorApp_spine hb
  have hout := hm.ctorOutput na nb _ _ f f' hka hkb hF hF' S S' (hτ.symm.trans hτ')
  have hτS : τ = f'.output.subst S := hout ▸ hτ
  have htysB' : tysB = (f'.inputs.map Prod.snd).map (LMonoTy.subst S) :=
    htysB.trans (ctor_argTys hm hkb hF' (hτS.symm.trans hτ')).symm
  obtain ⟨_, hL, hdA⟩ := hvalA S hτ htysA fv vt ρ
  obtain ⟨_, hL', hdB⟩ := hvalB S hτS htysB' fv vt ρ
  rw [hdA, hdB]
  intro h
  have hO : f.output.substTyVars (substVal vt S) = f'.output.substTyVars (substVal vt S) := by
    rw [hout]
  have hna := FactoryG.getElem?_name hF
  have hnb := FactoryG.getElem?_name hF'
  refine hm.constr.constr_disjoint f f' (FactoryG.getElem?_is_some_implies_mem hF)
    (FactoryG.getElem?_is_some_implies_mem hF') hconstr hconstr' (by rw [hna, hnb]; exact hne)
    (substVal vt S) hO (HList.cast hL (denoteArgs tc op fv vt ρ as tysA has))
    (HList.cast hL' (denoteArgs tc op fv vt ρ bs tysB hbs)) (eq_of_heq ?_)
  exact (rec_heq hO _).trans ((cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _)))
end CtorModel

/-- A tester applied to a term is Boolean, its operator annotated `A → bool` for the type `A`
    of the term. -/
private theorem tester_ty {tc : TyConstrInterp} {op : OpInterp tc}
    (hm : DatatypeEnv.Model F dt tc op) {info : CtorInfo} {t : String}
    (ht : dt.testers.get? t = some info) {Δ : List LMonoTy} {τ : LMonoTy} {m mo : ExprSourceLoc}
    {oty : Option LMonoTy} {a : Expression.Expr}
    (hop : OpsConsistentR F (.op mo ⟨t, ()⟩ oty))
    (h : LExpr.HasTypeA Δ (.app m (.op mo ⟨t, ()⟩ oty) a : Expression.Expr) τ) :
    ∃ A, oty = some (.arrow A .bool) ∧ τ = .bool ∧ LExpr.HasTypeA Δ a A := by
  cases h with
  | app hf ha =>
    rename_i A
    cases hf
    obtain ⟨A', hA'⟩ := hm.testerShape t info ht mo _ hop
    simp only [Option.some.injEq, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      true_and, and_true] at hA'
    obtain ⟨rfl, rfl⟩ := hA'
    exact ⟨_, rfl, rfl, ha⟩

/-- A tester applied to a term is the tester's operation on the term's value. -/
private theorem den_tester {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy} (bv : BVarVal tc vt Δ)
    {m mo : ExprSourceLoc} {s : String} {A : LMonoTy} {a : Expression.Expr}
    (ha : LExpr.HasTypeA Δ a A)
    (h : LExpr.HasTypeA Δ (.app m (.op mo ⟨s, ()⟩ (some (.arrow A .bool))) a : Expression.Expr)
      .bool) :
    (LExpr.denote tc op fv vt bv (.app m (.op mo ⟨s, ()⟩ (some (.arrow A .bool))) a) .bool h :
      Bool) =
      (op s (arrowS (A.substTyVars vt) .bool) : SortDenote tc (A.substTyVars vt) → Bool)
        (LExpr.denote tc op fv vt bv a A ha) := by
  rw [den_app1 bv ha h]; rfl

/-- The siblings of a tester applied to its argument, with its annotation: operators
    consistent, typed, and mentioning the argument's variables. -/
private theorem probes_ok {tc : TyConstrInterp} {op : OpInterp tc}
    (hm : DatatypeEnv.Model F dt tc op) {info : CtorInfo} {t : String}
    (ht : dt.testers.get? t = some info) {m mo : ExprSourceLoc} {oty : Option LMonoTy}
    {a : Expression.Expr} (s : String) (hs : s ∈ info.siblings) :
    (OpsConsistentR F (.app m (.op mo ⟨t, ()⟩ oty) a) →
      OpsConsistentR F (siblingProbe m mo oty s a)) ∧
    LExpr.freeVars (siblingProbe m mo oty s a) = LExpr.freeVars a ∧
    ∀ Δ A, oty = some (.arrow A .bool) → LExpr.HasTypeA Δ a A →
      LExpr.HasTypeA Δ (siblingProbe m mo oty s a) .bool := by
  refine ⟨fun ho => .app (hm.siblingOps t info ht s hs mo oty ho.app_inv.1) ho.app_inv.2,
    by simp [siblingProbe], fun Δ A hA ha => ?_⟩
  subst hA; exact .app .op ha

/-- **A tester applied to a constructor application** is whether the constructor is the
    tester's. -/
private theorem tester_ctorApp {tc : TyConstrInterp} {op : OpInterp tc}
    (hm : DatatypeEnv.Model F dt tc op) {info : CtorInfo} {t : String}
    (ht : dt.testers.get? t = some info) {Δ : List LMonoTy} {m mo : ExprSourceLoc}
    {A : LMonoTy} {a : Expression.Expr} {c : String} {cargs : List Expression.Expr}
    (hca : dt.ctorApp? a = some (c, cargs)) (ha : LExpr.HasTypeA Δ a A)
    (hop : OpsConsistentR F (.op mo ⟨t, ()⟩ (some (.arrow A .bool))))
    (hoa : OpsConsistentR F a)
    (h : LExpr.HasTypeA Δ (.app m (.op mo ⟨t, ()⟩ (some (.arrow A .bool))) a : Expression.Expr)
      .bool)
    (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (bv : BVarVal tc vt Δ) :
    (LExpr.denote tc op fv vt bv (.app m (.op mo ⟨t, ()⟩ (some (.arrow A .bool))) a) .bool h :
      Bool) = (c == info.ctor) := by
  obtain ⟨argTys, hargs, f, S, hF, hconstr, hτ, hargTys, hval⟩ := ctorApp_constr hm hca ha hoa
  obtain ⟨hR, hL, hden⟩ := hval S hτ hargTys fv vt bv
  obtain ⟨-, -, -, -, -, hk⟩ := ctorApp_spine hca
  have hname := FactoryG.getElem?_name hF
  have hmod := (hm.testers t info ht).ctor mo A hop f (FactoryG.getElem?_is_some_implies_mem hF)
    hconstr ⟨_, hname ▸ hk⟩ vt (substVal vt S) hR.symm (HList.cast hL
      (denoteArgs tc op fv vt bv cargs argTys hargs))
  rw [den_app1 bv ha h, hden]
  refine hmod.trans ?_
  rw [hname]
  exact (by cases hb : c == info.ctor <;> simp_all : decide (c = info.ctor) = (c == info.ctor))

/-- `isC(C(…)) → true`, `isC(D(…)) → false` keep values. -/
theorem testerCtorRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (DatatypeRuleModel F) testerCtorRule := by
  intro dt tc op hM e rhs _ h
  have hm := hM.1
  simp only [testerCtorRule] at h
  split at h
  · rename_i m mo o oty a
    obtain ⟨t, u⟩ := o; cases u
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨info, hinfo, ⟨c, cargs⟩, hca, rfl, rfl⟩ := h
    refine ⟨fun _ => ⟨(.const rfl), by simp⟩, by simp [boolLit, LExpr.boolConst],
      by simp, fun ho Δ τ he => ?_, fun ho Δ τ he hr fv vt bv _ => ?_⟩
    · obtain ⟨A, rfl, rfl, -⟩ := tester_ty hm hinfo ho.app_inv.1 he
      exact ⟨ty_boolLit, by simp⟩
    · obtain ⟨A, rfl, rfl, ha⟩ := tester_ty hm hinfo ho.app_inv.1 he
      rw [den_boolLit bv hr]
      exact (tester_ctorApp hm hinfo hca ha ho.app_inv.1 ho.app_inv.2 he fv vt bv).symm
  · simp at h

/-- `sel_i(C(a₁, …, aₙ)) → aᵢ` keeps values. -/
theorem selectorCtorRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (DatatypeRuleModel F) selectorCtorRule := by
  intro dt tc op hM e rhs _ h
  have hm := hM.1
  simp only [selectorCtorRule] at h
  split at h
  · rename_i m mo o oty a
    obtain ⟨sel, u⟩ := o; cases u
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ctor, idx⟩, hsel, ⟨c, args⟩, hca, h⟩ := h
    split at h
    · rename_i hc
      have hc : c = ctor := beq_iff_eq.mp hc
      subst hc
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨x, hx, rfl, rfl⟩ := h
      have hpart := ctorApp_part (F := F) hca x (List.mem_of_getElem? hx)
      -- The typing and value of the selector at the constructor application.
      have key : ∀ (ho : OpsConsistentR F (.app m (.op mo ⟨sel, ()⟩ oty) a)) Δ τ
          (he : LExpr.HasTypeA Δ (.app m (.op mo ⟨sel, ()⟩ oty) a) τ),
          ∃ hx' : LExpr.HasTypeA Δ x τ, ∀ (fv : FreeVarVal CoreLParams tc) vt (bv : BVarVal tc vt Δ),
            LExpr.denote tc op fv vt bv x τ hx' =
              LExpr.denote tc op fv vt bv (.app m (.op mo ⟨sel, ()⟩ oty) a) τ he := by
        intro ho Δ τ he
        cases he with
        | app hf ha =>
          rename_i A
          cases hf
          obtain ⟨hop, hoa⟩ := ho.app_inv
          obtain ⟨argTys, hargs, f, S, hF, hconstr, hτ, hargTys, hval⟩ :=
            ctorApp_constr hm hca ha hoa
          obtain ⟨-, -, -, -, -, hk⟩ := ctorApp_spine hca
          obtain ⟨hsig, hsem⟩ := hm.selectorCtor sel c idx hsel mo A τ hop f hF hconstr ⟨_, hk⟩
          have hτi := hsig S hτ
          have htyi : argTys[idx]? = some τ := by
            rw [hargTys, List.getElem?_map]; exact hτi
          have hx' : LExpr.HasTypeA Δ x τ := rel₂_get hargs hx htyi
          refine ⟨hx', fun fv vt bv => ?_⟩
          obtain ⟨hR, hL, hden⟩ := hval S hτ hargTys fv vt bv
          have hi' : (argTys.map (LMonoTy.substTyVars vt))[idx]? = some (τ.substTyVars vt) := by
            rw [List.getElem?_map, htyi]; rfl
          have hi : (f.inputs.values.map (LMonoTy.substTyVars (substVal vt S)))[idx]? =
              some (τ.substTyVars vt) := hL ▸ hi'
          rw [den_app1 bv ha, hden]
          refine Eq.symm ((hsem vt (substVal vt S) hR.symm hi _).trans ?_)
          rw [hlist_get_cast hL _ hi', denoteArgs_get bv hargs hx htyi hi' hx']
      refine ⟨fun ho => ⟨hpart.1 ho.app_inv.2, by simp⟩, fun p hp => by
          simp only [LExpr.freeVars, List.mem_append]; exact Or.inr (hpart.2 p hp), by simp,
        fun ho Δ τ he => ?_,
        fun ho Δ τ he hr fv vt bv _ => ?_⟩
      · exact ⟨(key ho Δ τ he).1, by simp⟩
      · obtain ⟨_, hval⟩ := key ho Δ τ he
        exact hval fv vt bv
    · simp at h
  · simp at h

/-- `isD(t) → false if isC₁(t) ∨ … ∨ isCₖ(t)` keeps values where the hypothesis holds. -/
theorem testerOtherRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (DatatypeRuleModel F) testerOtherRule := by
  intro dt tc op hM e rhs _ h
  obtain ⟨hm, hB⟩ := hM
  simp only [testerOtherRule] at h
  split at h
  · rename_i m mo o oty a
    obtain ⟨t, u⟩ := o; cases u
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨info, hinfo, h⟩ := h
    split at h
    · simp at h
    · rename_i s ss hsib
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hmem : ∀ q ∈ s :: ss, q ∈ info.siblings := fun q hq => hsib ▸ hq
      let probe := siblingProbe m mo oty
      have hfold : ∀ P : Expression.Expr → Prop, (∀ a b, P (mkOr a b) ↔ P a ∧ P b) →
          (∀ q ∈ s :: ss, P (probe q a)) → P (ss.foldl (fun acc s' => mkOr acc (probe s' a))
            (probe s a)) := by
        intro P hP hq
        have hfp := fold_props mkOr P hP (ss.map (probe · a)) (probe s a)
        rw [List.foldl_map] at hfp
        refine hfp.mpr ⟨hq s List.mem_cons_self, ?_⟩
        intro q hq'
        obtain ⟨q', hq'', rfl⟩ := List.mem_map.mp hq'
        exact hq q' (List.mem_cons_of_mem _ hq'')
      have htyped : ∀ Δ τ, LExpr.HasTypeA Δ (.app m (.op mo ⟨t, ()⟩ oty) a) τ →
          OpsConsistentR F (.app m (.op mo ⟨t, ()⟩ oty) a) →
          τ = .bool ∧ LExpr.HasTypeA Δ (ss.foldl (fun acc s' => mkOr acc (probe s' a))
            (probe s a)) .bool := by
        intro Δ τ he ho
        obtain ⟨A, hA, rfl, ha⟩ := tester_ty hm hinfo ho.app_inv.1 he
        exact ⟨rfl, hfold (fun x => LExpr.HasTypeA Δ x .bool)
          (fun _ _ => ⟨ty_mkOr_inv, fun ⟨ha, hb⟩ => mkOr_ty ha hb⟩)
          (fun q hq => (probes_ok hm hinfo q (hmem q hq)).2.2 Δ A hA ha)⟩
      refine ⟨fun ho => ⟨(.const rfl), ?_⟩, by simp [boolLit, LExpr.boolConst],
        ?_, fun ho Δ τ he => ?_, fun ho Δ τ he hr fv vt bv hh => ?_⟩
      · intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        exact hfold (OpsConsistentR F)
          (fun _ _ => ⟨fun h => ⟨h.app_inv.1.app_inv.2, h.app_inv.2⟩,
            fun ⟨ha, hb⟩ => mkOr_ops hB ha hb⟩)
          (fun q hq => (probes_ok hm hinfo q (hmem q hq)).1 ho)
      · intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        refine hfold (fun x => ∀ p ∈ LExpr.freeVars x, p ∈ LExpr.freeVars
          (.app m (.op mo ⟨t, ()⟩ oty) a))
          (fun _ _ => by simp only [mkOr_fv, List.mem_append]; grind) ?_
        intro q hq p hp
        rw [(probes_ok hm hinfo (m := m) (mo := mo) (oty := oty) (a := a) q (hmem q hq)).2.1]
          at hp
        simp only [LExpr.freeVars, List.mem_append]; exact Or.inr hp
      · obtain ⟨rfl, hty⟩ := htyped Δ τ he ho
        exact ⟨ty_boolLit, by simpa using hty⟩
      · obtain ⟨A, rfl, rfl, ha⟩ := tester_ty hm hinfo ho.app_inv.1 he
        have hty := (htyped Δ _ he ho).2
        have heq := List.foldl_map (f := (probe · a)) (g := mkOr) (l := ss) (init := probe s a)
        have key : ∀ E (hE : LExpr.HasTypeA Δ E .bool), E = ss.foldl
            (fun acc s' => mkOr acc (probe s' a)) (probe s a) →
            (LExpr.denote tc op fv vt bv E .bool hE : Bool) = true := by
          intro E hE hEq; subst hEq; exact hh _ (List.mem_singleton.mpr rfl) hE
        obtain ⟨q, hq, hqt, hqv⟩ := den_foldOr hB bv (ss.map (probe · a)) (probe s a)
          (heq ▸ hty) (key _ _ heq)
        have hq' : ∃ s', s' ∈ s :: ss ∧ q = probe s' a := by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨s, List.mem_cons_self, rfl⟩
          · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
            exact ⟨s', List.mem_cons_of_mem _ hs', rfl⟩
        obtain ⟨s', hs', rfl⟩ := hq'
        have hqv' : (op s' (arrowS (A.substTyVars vt) .bool) :
            SortDenote tc (A.substTyVars vt) → Bool) (LExpr.denote tc op fv vt bv a A ha) = true :=
          (den_tester (op := op) (fv := fv) bv ha hqt).symm.trans hqv
        have hsibs := ((hm.testers t info hinfo).siblings mo A ho.app_inv.1 vt
          (LExpr.denote tc op fv vt bv a A ha)).1
        rw [den_boolLit bv hr, den_tester (op := op) (fv := fv) bv ha he]
        cases hT : (op t (arrowS (A.substTyVars vt) .bool) :
            SortDenote tc (A.substTyVars vt) → Bool) (LExpr.denote tc op fv vt bv a A ha)
        · rfl
        · have := hsibs hT s' (hmem s' hs')
          simp only at this
          rw [this] at hqv'; cases hqv'
  · simp at h

/-- `isC(t) → true if ¬isD₁(t) ∧ … ∧ ¬isDₖ(t)` keeps values where the hypotheses hold. -/
theorem testerExhaustRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (DatatypeRuleModel F) testerExhaustRule := by
  intro dt tc op hM e rhs hs h
  obtain ⟨hm, hB⟩ := hM
  simp only [testerExhaustRule] at h
  split at h
  · rename_i m mo o oty a
    obtain ⟨t, u⟩ := o; cases u
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨info, hinfo, h⟩ := h
    split at h
    · simp at h
    · rename_i hcomplete
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hcomplete
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hmem : ∀ x ∈ info.siblings.map fun s => mkNot (siblingProbe m mo oty s a),
          ∃ s ∈ info.siblings, x = mkNot (siblingProbe m mo oty s a) := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact ⟨s, hs, rfl⟩
      refine ⟨fun ho => ⟨(.const rfl), ?_⟩, by simp [boolLit, LExpr.boolConst],
        ?_, fun ho Δ τ he => ?_, fun ho Δ τ he hr fv vt bv hh => ?_⟩
      · intro x hx
        obtain ⟨s, hs, rfl⟩ := hmem x hx
        exact mkNot_ops hB ((probes_ok hm hinfo s hs).1 ho)
      · intro x hx p hp
        obtain ⟨s, hs, rfl⟩ := hmem x hx
        rw [mkNot_fv, (probes_ok hm hinfo (m := m) (mo := mo) (oty := oty) (a := a) s hs).2.1]
          at hp
        simp only [LExpr.freeVars, List.mem_append]; exact Or.inr hp
      · obtain ⟨A, hA, rfl, ha⟩ := tester_ty hm hinfo ho.app_inv.1 he
        refine ⟨ty_boolLit, fun x hx => ?_⟩
        obtain ⟨s, hs, rfl⟩ := hmem x hx
        exact mkNot_ty ((probes_ok hm hinfo s hs).2.2 Δ A hA ha)
      · obtain ⟨A, rfl, rfl, ha⟩ := tester_ty hm hinfo ho.app_inv.1 he
        have hsibs := ((hm.testers t info hinfo).siblings mo A ho.app_inv.1 vt
          (LExpr.denote tc op fv vt bv a A ha)).2 hcomplete
        rw [den_boolLit bv hr, den_tester (op := op) (fv := fv) bv ha he]
        refine (hsibs fun s hs => ?_).symm
        have hpt := (probes_ok hm hinfo (m := m) (mo := mo) (a := a) s hs).2.2 Δ A rfl ha
        have hnt := mkNot_ty hpt
        have hv := hh _ (List.mem_map.mpr ⟨s, hs, rfl⟩) hnt
        rw [mkNot_den hB bv hpt hnt] at hv
        have hv' := (den_tester (op := op) (fv := fv) bv ha hpt).symm.trans
          (Bool.not_eq_true' _ |>.mp hv)
        exact hv'
  · simp at h

/-- `C(…) == D(…) → false` for different constructors keeps values. -/
theorem eqCtorDiffRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (DatatypeRuleModel F) eqCtorDiffRule := by
  intro dt tc op hM e rhs _ h
  have hm := hM.1
  simp only [eqCtorDiffRule] at h
  split at h
  · rename_i m a b
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ca, as⟩, hca, ⟨cb, bs⟩, hcb, h⟩ := h
    split at h
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hne : ca ≠ cb := by simpa using hne
      refine ⟨fun _ => ⟨(.const rfl), by simp⟩, by simp [boolLit, LExpr.boolConst],
        by simp, fun _ Δ τ he => ?_, fun ho Δ τ he hr fv vt bv _ => ?_⟩
      · cases he; exact ⟨ty_boolLit, by simp⟩
      · cases he with
        | eq hta htb =>
          obtain ⟨hoa, hob⟩ := ho.eq_inv
          rw [den_boolLit bv hr, denote_eq_false bv hta htb _
            (ctor_ne hm hca hcb hne hoa hob hta htb fv vt bv)]
    · simp at h
  · simp at h

/-- `C(a₁, …, aₙ) == C(b₁, …, bₙ) → a₁ == b₁ ∧ … ∧ aₙ == bₙ` keeps values. -/
theorem eqCtorSameRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (DatatypeRuleModel F) eqCtorSameRule := by
  intro dt tc op hM e rhs _ h
  obtain ⟨hm, hB⟩ := hM
  simp only [eqCtorSameRule] at h
  split at h
  · rename_i m a b
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ca, as⟩, hca, ⟨cb, bs⟩, hcb, h⟩ := h
    split at h
    · simp at h
    · rename_i hne
      have hc : ca = cb := by simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or,
        Decidable.not_not] at hne; exact hne.1
      subst hc
      -- The equations between the arguments: their parts, their typing and their value.
      let qs := (as.zip bs).map fun (x, y) => (LExpr.eq m x y : Expression.Expr)
      have hqpart : ∀ q ∈ qs, (OpsConsistentR F (.eq m a b) → OpsConsistentR F q) ∧
          ∀ p ∈ LExpr.freeVars q, p ∈ LExpr.freeVars (.eq m a b : Expression.Expr) := by
        intro q hq
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hq
        have hx := ctorApp_part (F := F) hca x (List.of_mem_zip hxy).1
        have hy := ctorApp_part (F := F) hcb y (List.of_mem_zip hxy).2
        refine ⟨fun ho => .eq (hx.1 ho.eq_inv.1) (hy.1 ho.eq_inv.2), fun p hp => ?_⟩
        simp only [LExpr.freeVars, List.mem_append] at hp ⊢
        rcases hp with hp | hp
        · exact Or.inl (hx.2 p hp)
        · exact Or.inr (hy.2 p hp)
      have hty : ∀ Δ, LExpr.HasTypeA Δ (.eq m a b) .bool → OpsConsistentR F (.eq m a b) →
          ∀ q ∈ qs, LExpr.HasTypeA Δ q .bool := by
        intro Δ he ho
        cases he with
        | eq hta htb =>
          obtain ⟨argTys, has, hbs, -⟩ := ctor_same hm hca hcb ho.eq_inv.1 ho.eq_inv.2 hta htb
          exact zipEqs_ty m has hbs
      have hval : ∀ Δ (he : LExpr.HasTypeA Δ (.eq m a b) .bool), OpsConsistentR F (.eq m a b) →
          ∀ (fv : FreeVarVal CoreLParams tc) vt (bv : BVarVal tc vt Δ),
            ((LExpr.denote tc op fv vt bv (.eq m a b) .bool he : Bool) = true ↔
              ∀ q ∈ qs, ∀ hq : LExpr.HasTypeA Δ q .bool,
                (LExpr.denote tc op fv vt bv q .bool hq : Bool) = true) := by
        intro Δ he ho fv vt bv
        cases he with
        | eq hta htb =>
          obtain ⟨argTys, has, hbs, hiff⟩ := ctor_same hm hca hcb ho.eq_inv.1 ho.eq_inv.2 hta htb
          rw [den_eq_iff bv hta htb, hiff fv vt bv]
          exact (zipEqs_ok bv m has hbs).2
      have heqty : ∀ Δ τ, LExpr.HasTypeA Δ (.eq m a b) τ → τ = .bool := by
        intro Δ τ he; cases he; rfl
      split at h
      · rename_i hnil
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun _ => ⟨.const rfl, by simp⟩, by simp [boolLit, LExpr.boolConst],
          by simp, fun _ Δ τ he => ?_, fun ho Δ τ he hr fv vt bv _ => ?_⟩
        · cases heqty Δ τ he; exact ⟨ty_boolLit, by simp⟩
        · cases heqty Δ τ he
          rw [den_boolLit bv hr]
          refine ((hval Δ he ho fv vt bv).mpr ?_).symm
          intro q hq; exact absurd (hnil ▸ hq : q ∈ ([] : List Expression.Expr)) (by simp)
      · rename_i q qs' hcons
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hqs : qs = q :: qs' := hcons
        have hmem : ∀ x ∈ q :: qs', x ∈ qs := fun x hx => hqs ▸ hx
        have hfold : ∀ P : Expression.Expr → Prop, (∀ a b, P (mkAnd a b) ↔ P a ∧ P b) →
            (∀ x ∈ qs, P x) → P (qs'.foldl mkAnd q) := fun P hP hx =>
          (fold_props mkAnd P hP qs' q).mpr ⟨hx q (hmem q List.mem_cons_self),
            fun x hx' => hx x (hmem x (List.mem_cons_of_mem _ hx'))⟩
        refine ⟨fun ho => ⟨hfold (OpsConsistentR F)
            (fun _ _ => ⟨fun h => ⟨h.app_inv.1.app_inv.2, h.app_inv.2⟩,
              fun ⟨ha, hb⟩ => mkAnd_ops hB ha hb⟩) (fun x hx => (hqpart x hx).1 ho), by simp⟩,
          hfold _ (fun _ _ => by simp only [mkAnd_fv, List.mem_append]; grind)
            (fun x hx => (hqpart x hx).2), by simp, fun ho Δ τ he => ?_,
          fun ho Δ τ he hr fv vt bv _ => ?_⟩
        · cases heqty Δ τ he
          exact ⟨hfold (fun x => LExpr.HasTypeA Δ x .bool)
            (fun _ _ => ⟨ty_mkAnd_inv, fun ⟨ha, hb⟩ => mkAnd_ty ha hb⟩) (hty Δ he ho), by simp⟩
        · cases heqty Δ τ he
          apply Bool.eq_iff_iff.mpr
          refine (den_foldAnd hB bv qs' q hr).trans ?_
          refine Iff.trans ?_ (hval Δ he ho fv vt bv).symm
          constructor
          · intro h x hx; exact h x (hqs ▸ hx)
          · intro h x hx; exact h x (hmem x hx)
  · simp at h

/-- `f(ite g a b) → ite g (f a) (f b)` keeps values. -/
theorem pushIteDatatypeRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (DatatypeRuleModel F) pushIteDatatypeRule := by
  intro _ tc op _ e rhs _ h
  simp only [pushIteDatatypeRule] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun ho => ?_, ?_, by simp, fun _ Δ τ he => ?_, fun _ Δ τ he hr fv vt bv _ => ?_⟩
    · obtain ⟨hf, hi⟩ := ho.app_inv
      obtain ⟨hg, ha, hb⟩ := hi.ite_inv
      exact ⟨.ite hg (.app hf ha) (.app hf hb), by simp⟩
    · intro p hp
      simp only [LExpr.freeVars, List.mem_append] at hp ⊢
      grind
    · cases he with
      | app hf hi => cases hi with
        | ite hg ha hb => exact ⟨.ite hg (.app hf ha) (.app hf hb), by simp⟩
    · cases he with
      | app hf hi => cases hi with
        | ite hg ha hb =>
          rw [denote_ite bv hg (.app hf ha) (.app hf hb) hr, denote_app bv hf (.ite hg ha hb),
            denote_ite bv hg ha hb, denote_app bv hf ha, denote_app bv hf hb]
          cases (LExpr.denote tc op fv vt bv _ .bool hg : Bool) <;> rfl
  · simp at h

/-- `ite g a b == y → ite g (a == y) (b == y)`, on either side, keeps values. -/
theorem pushIteEqRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (DatatypeRuleModel F) pushIteEqRule := by
  intro _ tc op _ e rhs _ h
  simp only [pushIteEqRule] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun ho => ?_, ?_, by simp, fun _ Δ τ he => ?_, fun _ Δ τ he hr fv vt bv _ => ?_⟩
    · obtain ⟨hi, hy⟩ := ho.eq_inv
      obtain ⟨hg, ha, hb⟩ := hi.ite_inv
      exact ⟨.ite hg (.eq ha hy) (.eq hb hy), by simp⟩
    · intro p hp
      simp only [LExpr.freeVars, List.mem_append] at hp ⊢
      grind
    · cases he with
      | eq hi hy => cases hi with
        | ite hg ha hb => exact ⟨.ite hg (.eq ha hy) (.eq hb hy), by simp⟩
    · cases he with
      | eq hi hy => cases hi with
        | ite hg ha hb =>
          rw [denote_ite bv hg (.eq ha hy) (.eq hb hy) hr]
          cases hG : (LExpr.denote tc op fv vt bv _ .bool hg : Bool)
          · refine den_eq_congr bv hb (.ite hg ha hb) hy hy (.eq hb hy)
              (.eq (.ite hg ha hb) hy) ?_ rfl
            rw [denote_ite bv hg ha hb, hG]; rfl
          · refine den_eq_congr bv ha (.ite hg ha hb) hy hy (.eq ha hy)
              (.eq (.ite hg ha hb) hy) ?_ rfl
            rw [denote_ite bv hg ha hb, hG]; rfl
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun ho => ?_, ?_, by simp, fun _ Δ τ he => ?_, fun _ Δ τ he hr fv vt bv _ => ?_⟩
    · obtain ⟨hx, hi⟩ := ho.eq_inv
      obtain ⟨hg, ha, hb⟩ := hi.ite_inv
      exact ⟨.ite hg (.eq hx ha) (.eq hx hb), by simp⟩
    · intro p hp
      simp only [LExpr.freeVars, List.mem_append] at hp ⊢
      grind
    · cases he with
      | eq hx hi => cases hi with
        | ite hg ha hb => exact ⟨.ite hg (.eq hx ha) (.eq hx hb), by simp⟩
    · cases he with
      | eq hx hi => cases hi with
        | ite hg ha hb =>
          rw [denote_ite bv hg (.eq hx ha) (.eq hx hb) hr]
          cases hG : (LExpr.denote tc op fv vt bv _ .bool hg : Bool)
          · refine den_eq_congr bv hx hx hb (.ite hg ha hb) (.eq hx hb)
              (.eq hx (.ite hg ha hb)) rfl ?_
            rw [denote_ite bv hg ha hb, hG]; rfl
          · refine den_eq_congr bv hx hx ha (.ite hg ha hb) (.eq hx ha)
              (.eq hx (.ite hg ha hb)) rfl ?_
            rw [denote_ite bv hg ha hb, hG]; rfl
  · simp at h

/-- **The datatype rules are sound** wherever the datatype operators and the operators the rules
    build have their meaning. -/
theorem datatypeRules_sound (F : Lambda.Factory CoreLParams) :
    ∀ r ∈ datatypeRules, CondRule.Sound F (DatatypeRuleModel F) r := by
  intro r hr
  simp only [datatypeRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact testerCtorRule_sound F
  · exact selectorCtorRule_sound F
  · exact testerOtherRule_sound F
  · exact testerExhaustRule_sound F
  · exact eqCtorDiffRule_sound F
  · exact eqCtorSameRule_sound F
  · exact pushIteDatatypeRule_sound F
  · exact pushIteEqRule_sound F

end -- public section

end Core.ContextualRewrite
