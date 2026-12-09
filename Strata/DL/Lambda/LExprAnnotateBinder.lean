/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExprWF
public import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.LExprEvalFuelProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.Util.ListMap

/-! # Re-annotating free variables across opening and closing a binder

A rewrite under a binder opens it onto a fresh variable `x` and binds `x` again afterwards.
Re-annotating the free variables by `A` commutes with both steps, provided the annotation used
inside agrees with `A` except at `x`, where it gives the binder's type.

Key theorems: `annotateFvars_varOpen`, `annotateFvars_close`.
-/

namespace Lambda

public section

namespace LExpr

variable {T : LExprParams}

/-- Re-annotating free variables commutes with substituting for a bound variable. -/
private theorem annotateFvars_substK_gen (A : Identifier T.IDMeta → Option LMonoTy) (k : Nat)
    (s : T.Metadata → LExprM T) (e : LExprM T) :
    (LExpr.substK k s e).annotateFvars A =
      LExpr.substK k (fun m => (s m).annotateFvars A) (e.annotateFvars A) := by
  induction e generalizing k with
  | bvar m i => by_cases h : i = k <;> simp [h]
  | _ => simp_all

/-- **Opening onto a fresh variable commutes with re-annotation**: when `x` is not free in
    `body` and `A'` agrees with `A` except at `x`, where it gives the binder's type, the opened
    body re-annotated by `A'` is the re-annotated body opened. -/
theorem annotateFvars_varOpen [DecidableEq T.IDMeta] {A A' : Identifier T.IDMeta → Option LMonoTy}
    {x : Identifier T.IDMeta}
    {aty : LMonoTy} (hx : A' x = some aty) (hA : ∀ y, y ≠ x → A' y = A y) {body : LExprM T}
    (hfresh : x ∉ LExpr.LExpr.getVars body) (k : Nat) :
    (LExpr.varOpen k (x, some aty) body).annotateFvars A' =
      LExpr.varOpen k (x, some aty) (body.annotateFvars A) := by
  unfold LExpr.varOpen
  rw [annotateFvars_substK_gen]
  congr 1
  · funext m; simp [hx]
  · exact LExpr.annotateFvars_congr body fun y t hy =>
      hA y (fun h => hfresh (h ▸ LExpr.mem_getVars_of_mem_freeVars hy))

/-- `go` on a map binding only `x`, after re-annotating by `A'`, is the re-annotation by `A` of
    `go`, when `A'` agrees with `A` except at `x` and the replacement has no free variable. -/
private theorem annotateFvars_close_go {A A' : Identifier T.IDMeta → Option LMonoTy}
    [DecidableEq T.IDMeta] {x : Identifier T.IDMeta} (hA : ∀ y, y ≠ x → A' y = A y)
    {v : LExprM T} (hv : LExpr.LExpr.getVars v = []) (r : LExprM T) (d : Nat) :
    (LExpr.substFvarsLifting.go [(x, v)] r d).annotateFvars A =
      LExpr.substFvarsLifting.go [(x, v)] (r.annotateFvars A') d := by
  suffices H : ∀ sm : Map T.Identifier (LExprM T), sm = [(x, v)] →
      (LExpr.substFvarsLifting.go sm r d).annotateFvars A =
        LExpr.substFvarsLifting.go sm (r.annotateFvars A') d from H _ rfl
  intro sm hsm
  induction r generalizing d with
  | read m y ty =>
    simp only [LExpr.substFvarsLifting.go, LocShape.toVar?_identifier,
      LExpr.annotateFvars_read_identifier]
    subst hsm
    by_cases hy : x = y
    · subst hy
      have hc : ∀ (B : Identifier T.IDMeta → Option LMonoTy) (e : LExprM T),
          LExpr.LExpr.getVars e = [] → e.annotateFvars B = e := fun B e he => by
        induction e <;> simp_all
      simp only [Map.find?, ↓reduceIte]
      refine hc A _ ?_
      rw [Lambda.getVars_replaceMetadata1, Lambda.getVars_liftBVars, hv]
    · simp [Map.find?, hy, hA y (Ne.symm hy)]
  | const | op | bvar => simp
  | abs _ _ _ _ ih => simp [ih]
  | app _ _ _ ih1 ih2 | eq _ _ _ ih1 ih2 | quant _ _ _ _ _ _ ih1 ih2 =>
    simp [ih1, ih2]
  | ite _ _ _ _ ih1 ih2 ih3 => simp [ih1, ih2, ih3]

/-- **Closing a binder commutes with re-annotation**: binding `x` again in a body re-annotated
    by `A'` gives the re-annotation by `A` of the closed body, when `A'` agrees with `A` except
    at `x`. -/
theorem annotateFvars_close [DecidableEq T.IDMeta] {A A' : Identifier T.IDMeta → Option LMonoTy}
    {x : Identifier T.IDMeta} (hA : ∀ y, y ≠ x → A' y = A y) (m : T.Metadata) (r : LExprM T) :
    (LExpr.substFvarsLifting r [(x, .bvar m 0)]).annotateFvars A =
      LExpr.substFvarsLifting (r.annotateFvars A') [(x, .bvar m 0)] := by
  simp only [LExpr.substFvarsLifting, Map.isEmpty, Bool.false_eq_true, ↓reduceIte]
  exact annotateFvars_close_go hA (by simp) r 0

/-- The free variables of a closed body are those of the body other than `x`. -/
theorem getVars_close [DecidableEq T.IDMeta] {x y : Identifier T.IDMeta} {m : T.Metadata}
    {r : LExprM T} (h : y ∈ LExpr.LExpr.getVars (LExpr.substFvarsLifting r [(x, .bvar m 0)])) :
    y ∈ LExpr.LExpr.getVars r ∧ y ≠ x := by
  rcases Lambda.getVars_substFvarsLifting_mem _ r y h with ⟨hy, hn⟩ | ⟨k, v, hk, hv⟩
  · refine ⟨hy, fun hyx => ?_⟩
    subst hyx; simp [Map.find?] at hn
  · simp only [Map.find?] at hk
    split at hk
    · cases hk; simp at hv
    · cases hk

/-- The free variables of an opened body are those of the body and the variable opened onto. -/
theorem getVars_varOpen {x y : Identifier T.IDMeta} {ty : Option LMonoTy} {k : Nat}
    {body : LExprM T} (h : y ∈ LExpr.LExpr.getVars (LExpr.varOpen k (x, ty) body)) :
    y ∈ LExpr.LExpr.getVars body ∨ y = x := by
  rcases getVars_substK_mem k _ body y h with h | ⟨_, hm⟩
  · exact .inl h
  · exact .inr (by simpa using hm)

/-- A free variable of a re-annotated expression is one of the expression's, carrying the
    annotation the map gives it, where the map gives one. -/
theorem mem_getVars_of_mem_freeVars_annotateFvars [DecidableEq T.IDMeta]
    {A : Identifier T.IDMeta → Option LMonoTy} {e : LExprM T} {y : Identifier T.IDMeta}
    {t : Option LMonoTy} (h : (y, t) ∈ LExpr.freeVars (e.annotateFvars A)) :
    y ∈ LExpr.LExpr.getVars e ∧ ∀ a, A y = some a → t = some a := by
  obtain ⟨⟨ty', hy⟩, ht⟩ := LExpr.mem_freeVars_annotateFvars h
  exact ⟨LExpr.mem_getVars_of_mem_freeVars hy, ht⟩

/-- A free variable of an expression is a free variable of its re-annotation, at the
    annotation the map gives it. -/
theorem mem_freeVars_annotateFvars_of {A : Identifier T.IDMeta → Option LMonoTy}
    {e : LExprM T} {y : Identifier T.IDMeta} {a : LMonoTy} (hy : y ∈ LExpr.LExpr.getVars e)
    (ha : A y = some a) : (y, some a) ∈ LExpr.freeVars (e.annotateFvars A) := by
  induction e with
  | read m x ty =>
    simp only [LExpr.LExpr.getVars, LocShape.vars_identifier, LocShape.children_identifier,
      List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    subst hy
    simp [ha]
  | const | op | bvar => simp at hy
  | abs _ _ _ _ ih => simpa using ih (by simpa using hy)
  | app _ _ _ ih1 ih2 | eq _ _ _ ih1 ih2 | quant _ _ _ _ _ _ ih1 ih2 =>
    simp only [LExpr.LExpr.getVars, List.mem_append] at hy
    simp only [LExpr.annotateFvars, LExpr.freeVars, List.mem_append]
    exact hy.imp ih1 ih2
  | ite _ _ _ _ ih1 ih2 ih3 =>
    simp only [LExpr.LExpr.getVars, List.mem_append] at hy
    simp only [LExpr.annotateFvars, LExpr.freeVars, List.mem_append]
    exact hy.imp (Or.imp ih1 ih2) ih3

end LExpr

end -- public section

end Lambda
