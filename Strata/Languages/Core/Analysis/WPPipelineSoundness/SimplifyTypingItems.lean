/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.DL.Lambda.LConstData
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LConstData
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.LState

/-! # The annotation items of an expression

The parts of `TypeSpec.ExprWellTyped` beyond the typing itself, `TypeSpec.AnnotsKnown` and
`TypeSpec.ScopesAnnotAgree`, ask something of each binder annotation, operator annotation, free
variable, operator and constant of an expression. `items` lists all of them in one list, so a
rewrite that only moves them around, such as a substitution, is handled once for all five kinds
(`items_substK`, `items_substFvarsLifting`, `items_applyTypeSubst`, …). `ItemsOK C ts e` asks
each item to be what `ExprWellTyped C ts e _` asks of it, and also asks every annotation to be
ground (`itemsOK_iff`).

Key definitions: `Item`, `items`, `ItemOK`, `ItemsOK`.
Key theorems: `itemsOK_iff`, `items_substK`, `items_substFvarsLifting`,
`items_substFvarsFromEnv`, `items_applyTypeSubst`, `items_of_eraseMetadata_eq`. -/

public section

namespace Core.SimplifyTyping

open Lambda

/-- A part of an expression that its annotations and scoping speak of: a binder annotation, an
    operator annotation, a free variable with its annotation, an operator, or a constant. -/
inductive Item where
  | binder (t : LMonoTy)
  | opAnn (o : CoreIdent) (t : LMonoTy)
  | fvar (x : CoreIdent) (ty : Option LMonoTy)
  | opName (o : CoreIdent)
  | const (c : LConst)

/-- The items of an expression, in syntax order. -/
@[expose] def items : Expression.Expr → List Item
  | .const _ c => [.const c]
  | .op _ o ty => .opName o :: ty.toList.map (.opAnn o)
  | .bvar _ _ => []
  | .read _ x ty => [.fvar x ty]
  | .abs _ _ ty b => ty.toList.map .binder ++ items b
  | .quant _ _ _ ty tr b => ty.toList.map .binder ++ items tr ++ items b
  | .app _ f a => items f ++ items a
  | .ite _ c t f => items c ++ items t ++ items f
  | .eq _ a b => items a ++ items b

/-- What `ExprWellTyped C ts` asks of an item, with every annotation ground: a binder annotation
    is a registered instance; an operator annotation is a registered instance of the type scheme
    of its function in `C`; an annotated free variable is declared in `ts` at its annotation; an
    operator names a function of `C`; a constant's datatype values name constructors of `C`. -/
@[expose] def ItemOK (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes) : Item → Prop
  | .binder t => t.knownInstance C.knownTypes = true ∧ t.freeVars = []
  | .opAnn o t => t.knownInstance C.knownTypes = true ∧ t.freeVars = [] ∧
      ∃ f xs body, C.functions[o.name]? = some f ∧ f.type = .ok (.forAll xs body) ∧
        ∃ τ, t = LMonoTy.subst τ body
  | .fvar x ty => ∀ ann, ty = some ann → ts.find? x = some (.forAll [] ann) ∧ ann.freeVars = []
  | .opName o => (C.functions[o.name]?).isSome
  | .const c => c.ctorsIn C.functions = true

/-- Every item of `e` is `ItemOK`. -/
@[expose] def ItemsOK (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes)
    (e : Expression.Expr) : Prop :=
  ∀ i ∈ items e, ItemOK C ts i

/-! ## Items and the five collections -/

/-- A binder annotation of `e` is a binder item. -/
theorem mem_binderAnnotations_iff (e : Expression.Expr) (t : LMonoTy) :
    t ∈ LExpr.binderAnnotations e ↔ Item.binder t ∈ items e := by
  induction e <;> simp_all [items]

/-- An operator annotation of `e` is an operator-annotation item. -/
theorem mem_opAnnots_iff (e : Expression.Expr) (o : CoreIdent) (t : LMonoTy) :
    (o, t) ∈ LExpr.opAnnots e ↔ Item.opAnn o t ∈ items e := by
  induction e <;> simp_all [items]

/-- A free variable of `e`, with its annotation, is a free-variable item. -/
theorem mem_freeVars_iff (e : Expression.Expr) (x : CoreIdent) (ty : Option LMonoTy) :
    (x, ty) ∈ LExpr.freeVars e ↔ Item.fvar x ty ∈ items e := by
  induction e <;> simp_all [items]

/-- An operator of `e` is an operator item. -/
theorem mem_getOps_iff (e : Expression.Expr) (o : CoreIdent) :
    o ∈ LExpr.getOps e ↔ Item.opName o ∈ items e := by
  induction e <;> simp_all [items]

/-- A constant of `e` is a constant item. -/
theorem mem_getConsts_iff (e : Expression.Expr) (c : LConst) :
    c ∈ LExpr.getConsts e ↔ Item.const c ∈ items e := by
  induction e <;> simp_all [items]

/-- An annotation of `e` is the type of a binder, operator-annotation or annotated free-variable
    item. -/
theorem mem_exprAnnotTys_iff (e : Expression.Expr) (t : LMonoTy) :
    t ∈ exprAnnotTys e ↔ Item.binder t ∈ items e ∨ (∃ o, Item.opAnn o t ∈ items e) ∨
      ∃ x, Item.fvar x (some t) ∈ items e := by
  induction e with
  | const | bvar => simp [items]
  | op _ o ty => cases ty <;> simp [items]
  | read _ x ty => cases ty <;> simp [items]
  | abs _ _ ty b ih => cases ty <;> simp [items, ih] <;> grind
  | quant _ _ _ ty tr b ih1 ih2 => cases ty <;> simp [items, ih1, ih2] <;> grind
  | app _ f a ih1 ih2 => simp only [items, exprAnnotTys, List.mem_append, ih1, ih2]; grind
  | eq _ f a ih1 ih2 => simp only [items, exprAnnotTys, List.mem_append, ih1, ih2]; grind
  | ite _ c t f ih1 ih2 ih3 =>
    simp only [items, exprAnnotTys, List.mem_append, ih1, ih2, ih3]; grind

/-- **The items of `e` are `ItemOK` exactly when its annotations are registered and agree with
    the scopes `ts` and the functions of `C` and every annotation is ground.** -/
theorem itemsOK_iff (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes) (e : Expression.Expr) :
    ItemsOK C ts e ↔ TypeSpec.AnnotsKnown C e ∧ TypeSpec.ScopesAnnotAgree C ts e ∧
      annotTyVars e = [] := by
  constructor
  · intro h
    refine ⟨⟨fun t ht => (h _ ((mem_binderAnnotations_iff e t).1 ht)).1,
      fun o t ht => (h _ ((mem_opAnnots_iff e o t).1 ht)).1⟩,
      ⟨fun x ann hx => (h _ ((mem_freeVars_iff e x _).1 hx) ann rfl).1,
       fun o t ht => (h _ ((mem_opAnnots_iff e o t).1 ht)).2.2,
       fun o ho => h _ ((mem_getOps_iff e o).1 ho),
       fun c hc => h _ ((mem_getConsts_iff e c).1 hc)⟩, ?_⟩
    simp only [annotTyVars, List.flatMap_eq_nil_iff]
    intro t ht
    rcases (mem_exprAnnotTys_iff e t).1 ht with hb | ⟨o, ho⟩ | ⟨x, hx⟩
    · exact (h _ hb).2
    · exact (h _ ho).2.1
    · exact (h _ hx t rfl).2
  · rintro ⟨hk, ha, hg⟩ i hi
    have hgr : ∀ t ∈ exprAnnotTys e, t.freeVars = [] := by
      simpa only [annotTyVars, List.flatMap_eq_nil_iff] using hg
    cases i with
    | binder t => exact ⟨hk.binder t ((mem_binderAnnotations_iff e t).2 hi),
        hgr t ((mem_exprAnnotTys_iff e t).2 (.inl hi))⟩
    | opAnn o t => exact ⟨hk.op o t ((mem_opAnnots_iff e o t).2 hi),
        hgr t ((mem_exprAnnotTys_iff e t).2 (.inr (.inl ⟨o, hi⟩))),
        ha.opsInstantiate o t ((mem_opAnnots_iff e o t).2 hi)⟩
    | fvar x ty =>
      rintro ann rfl
      exact ⟨ha.fvarsDeclared x ann ((mem_freeVars_iff e x _).2 hi),
        hgr ann ((mem_exprAnnotTys_iff e ann).2 (.inr (.inr ⟨x, hi⟩)))⟩
    | opName o => exact ha.opsKnown o ((mem_getOps_iff e o).2 hi)
    | const c => exact ha.ctorsKnown c ((mem_getConsts_iff e c).2 hi)

/-! ## Items of rewritten expressions -/

/-- Replacing the top metadata keeps the items. -/
theorem items_replaceMetadata1 (r : ExpressionMetadata) (e : Expression.Expr) :
    items (LExpr.replaceMetadata1 r e) = items e := by
  cases e <;> rfl

/-- Lifting bound variables keeps the items. -/
theorem items_liftBVars (n : Nat) (e : Expression.Expr) (c : Nat) :
    items (LExpr.liftBVars n e c) = items e := by
  induction e generalizing c with
  | bvar _ i => simp only [LExpr.liftBVars]; split <;> rfl
  | _ => simp_all [LExpr.liftBVars, items]

/-- An item of `e` with a bound variable replaced is an item of `e` or of what replaces it. -/
theorem items_substK (k : Nat) (s : ExpressionMetadata → Expression.Expr) (e : Expression.Expr) :
    ∀ i ∈ items (LExpr.substK k s e), i ∈ items e ∨ ∃ m, i ∈ items (s m) := by
  induction e generalizing k with
  | bvar m j =>
    intro i hi
    simp only [LExpr.substK] at hi
    split at hi
    · exact .inr ⟨m, hi⟩
    · exact .inl hi
  | const | op | read =>
    intro i hi
    simp only [LExpr.substK_const, LExpr.substK_op, LExpr.substK_read,
      LocShape.mapChildren_identifier] at hi
    exact .inl hi
  | abs _ _ ty b ih =>
    intro i hi
    simp only [LExpr.substK, items, List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · exact .inl (.inl hi)
    · exact (ih _ i hi).imp .inr id
  | quant _ _ _ ty tr b ih1 ih2 =>
    intro i hi
    simp only [LExpr.substK, items, List.mem_append] at hi ⊢
    rcases hi with (hi | hi) | hi
    · exact .inl (.inl (.inl hi))
    · exact (ih1 _ i hi).imp (fun h => .inl (.inr h)) id
    · exact (ih2 _ i hi).imp .inr id
  | app _ f a ih1 ih2 | eq _ f a ih1 ih2 =>
    intro i hi
    simp only [LExpr.substK, items, List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · exact (ih1 _ i hi).imp .inl id
    · exact (ih2 _ i hi).imp .inr id
  | ite _ c t f ih1 ih2 ih3 =>
    intro i hi
    simp only [LExpr.substK, items, List.mem_append] at hi ⊢
    rcases hi with (hi | hi) | hi
    · exact (ih1 _ i hi).imp (fun h => .inl (.inl h)) id
    · exact (ih2 _ i hi).imp (fun h => .inl (.inr h)) id
    · exact (ih3 _ i hi).imp .inr id

/-- An item of `e` with its free variables replaced from `sm`, lifted under binders, is an item
    of `e` other than a replaced free variable, or an item of a replacement. -/
theorem items_substFvarsLifting (e : Expression.Expr) (sm : Map CoreIdent Expression.Expr) :
    ∀ i ∈ items (LExpr.substFvarsLifting e sm),
      (i ∈ items e ∧ ∀ x ty, i = .fvar x ty → Map.find? sm x = none) ∨
        ∃ x v, Map.find? sm x = some v ∧ i ∈ items v := by
  unfold LExpr.substFvarsLifting
  split
  · rename_i hs
    intro i hi
    refine .inl ⟨hi, fun x ty _ => ?_⟩
    cases sm with
    | nil => rfl
    | cons _ _ => simp [Map.isEmpty] at hs
  · suffices h : ∀ d, ∀ i ∈ items (LExpr.substFvarsLifting.go sm e d),
        (i ∈ items e ∧ ∀ x ty, i = .fvar x ty → Map.find? sm x = none) ∨
          ∃ x v, Map.find? sm x = some v ∧ i ∈ items v from h 0
    induction e with
    | read m x ty =>
      intro d i hi
      simp only [LExpr.substFvarsLifting.go, LocShape.toVar?_identifier] at hi
      split at hi
      · rename_i v hv
        rw [items_replaceMetadata1, items_liftBVars] at hi
        exact .inr ⟨x, v, hv, hi⟩
      · rename_i hv
        refine .inl ⟨hi, fun y ty' hy => ?_⟩
        simp only [items, List.mem_singleton] at hi
        rw [hi] at hy; cases hy; exact hv
    | const | op | bvar =>
      intro d i hi
      simp only [LExpr.substFvarsLifting.go] at hi
      refine .inl ⟨hi, fun y ty' hy => ?_⟩
      subst hy; simp [items] at hi
    | abs _ _ ty b ih =>
      intro d i hi
      simp only [LExpr.substFvarsLifting.go, items, List.mem_append] at hi ⊢
      rcases hi with hi | hi
      · exact .inl ⟨.inl hi, fun y ty' hy => by subst hy; simp at hi⟩
      · exact (ih _ i hi).imp (fun h => ⟨.inr h.1, h.2⟩) id
    | quant _ _ _ ty tr b ih1 ih2 =>
      intro d i hi
      simp only [LExpr.substFvarsLifting.go, items, List.mem_append] at hi ⊢
      rcases hi with (hi | hi) | hi
      · exact .inl ⟨.inl (.inl hi), fun y ty' hy => by subst hy; simp at hi⟩
      · exact (ih1 _ i hi).imp (fun h => ⟨.inl (.inr h.1), h.2⟩) id
      · exact (ih2 _ i hi).imp (fun h => ⟨.inr h.1, h.2⟩) id
    | app _ f a ih1 ih2 | eq _ f a ih1 ih2 =>
      intro d i hi
      simp only [LExpr.substFvarsLifting.go, items, List.mem_append] at hi ⊢
      rcases hi with hi | hi
      · exact (ih1 _ i hi).imp (fun h => ⟨.inl h.1, h.2⟩) id
      · exact (ih2 _ i hi).imp (fun h => ⟨.inr h.1, h.2⟩) id
    | ite _ c t f ih1 ih2 ih3 =>
      intro d i hi
      simp only [LExpr.substFvarsLifting.go, items, List.mem_append] at hi ⊢
      rcases hi with (hi | hi) | hi
      · exact (ih1 _ i hi).imp (fun h => ⟨.inl (.inl h.1), h.2⟩) id
      · exact (ih2 _ i hi).imp (fun h => ⟨.inl (.inr h.1), h.2⟩) id
      · exact (ih3 _ i hi).imp (fun h => ⟨.inr h.1, h.2⟩) id

/-- An item of `e` with free variables replaced from `env` is an item of `e` or of a value of
    `env`. -/
theorem items_substFvarsFromEnv (env : Lambda.Env CoreLParams) (e : Expression.Expr) :
    ∀ i ∈ items (LExpr.substFvarsFromEnv env e),
      i ∈ items e ∨ ∃ x v, env x = some v ∧ i ∈ items v := by
  induction e with
  | read m x ty =>
    intro i hi
    rw [LExpr.substFvarsFromEnv_read_identifier] at hi
    split at hi
    · rename_i v hv
      rw [items_replaceMetadata1] at hi
      exact .inr ⟨x, v, hv, hi⟩
    · exact .inl hi
  | const | op | bvar =>
    intro i hi
    simp only [LExpr.substFvarsFromEnv_const, LExpr.substFvarsFromEnv_op,
      LExpr.substFvarsFromEnv_bvar] at hi
    exact .inl hi
  | abs _ _ ty b ih =>
    intro i hi
    simp only [LExpr.substFvarsFromEnv, items, List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · exact .inl (.inl hi)
    · exact (ih i hi).imp .inr id
  | quant _ _ _ ty tr b ih1 ih2 =>
    intro i hi
    simp only [LExpr.substFvarsFromEnv, items, List.mem_append] at hi ⊢
    rcases hi with (hi | hi) | hi
    · exact .inl (.inl (.inl hi))
    · exact (ih1 i hi).imp (fun h => .inl (.inr h)) id
    · exact (ih2 i hi).imp .inr id
  | app _ f a ih1 ih2 | eq _ f a ih1 ih2 =>
    intro i hi
    simp only [LExpr.substFvarsFromEnv, items, List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · exact (ih1 i hi).imp .inl id
    · exact (ih2 i hi).imp .inr id
  | ite _ c t f ih1 ih2 ih3 =>
    intro i hi
    simp only [LExpr.substFvarsFromEnv, items, List.mem_append] at hi ⊢
    rcases hi with (hi | hi) | hi
    · exact (ih1 i hi).imp (fun h => .inl (.inl h)) id
    · exact (ih2 i hi).imp (fun h => .inl (.inr h)) id
    · exact (ih3 i hi).imp .inr id

/-- An item with the type substitution `S` applied to its annotation. -/
@[expose] def Item.substTy (S : Subst) : Item → Item
  | .binder t => .binder (LMonoTy.subst S t)
  | .opAnn o t => .opAnn o (LMonoTy.subst S t)
  | .fvar x ty => .fvar x (ty.map (LMonoTy.subst S))
  | i => i

/-- Applying a type substitution applies it to the annotation of every item. -/
theorem items_applyTypeSubst (S : Subst) (e : Expression.Expr) :
    items (e.applyTypeSubst S) = (items e).map (Item.substTy S) := by
  rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType]
  induction e with
  | op _ o ty => cases ty <;> simp [items, Item.substTy]
  | read _ x ty => cases ty <;> simp [items, Item.substTy]
  | abs _ _ ty b ih => cases ty <;> simp_all [items, Item.substTy]
  | quant _ _ _ ty tr b ih1 ih2 =>
    cases ty <;> simp_all [items, Item.substTy]
  | _ => simp_all [items, Item.substTy]

/-- The items of an application of `f` to `args` are those of `f` and of the arguments. -/
theorem items_mkApp (m : ExpressionMetadata) (f : Expression.Expr) (args : List Expression.Expr) :
    items (LExpr.mkApp m f args) = items f ++ args.flatMap items := by
  induction args generalizing f with
  | nil => simp [LExpr.mkApp]
  | cons a rest ih => simp [LExpr.mkApp, ih, items]

/-- The items of an iterated abstraction are its binder annotations and the body's items. -/
theorem items_absMulti (m : ExpressionMetadata) (tys : List LMonoTy) (b : Expression.Expr) :
    items (LExpr.absMulti m tys b) = tys.map .binder ++ items b := by
  induction tys with
  | nil => rfl
  | cons t rest ih => simp [LExpr.absMulti, ih, items] at *

/-- Two expressions equal up to metadata have the same items. -/
theorem items_of_eraseMetadata_eq :
    ∀ {e e' : Expression.Expr}, e.eraseMetadata = e'.eraseMetadata → items e = items e' := by
  intro e
  induction e with
  | const | op | bvar | read =>
    intro e' h
    cases e' <;> simp_all [LExpr.eraseMetadata, LExpr.replaceMetadata, items]
  | abs _ _ _ b ih =>
    intro e' h
    cases e' <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.abs.injEq] at h
    simp only [items, h.2.2.1, ih h.2.2.2]
  | quant _ _ _ _ tr b ih1 ih2 =>
    intro e' h
    cases e' <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.quant.injEq] at h
    simp only [items, h.2.2.2.1, ih1 h.2.2.2.2.1, ih2 h.2.2.2.2.2]
  | app _ f a ih1 ih2 =>
    intro e' h
    cases e' <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.app.injEq] at h
    simp only [items, ih1 h.2.1, ih2 h.2.2]
  | eq _ f a ih1 ih2 =>
    intro e' h
    cases e' <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.eq.injEq] at h
    simp only [items, ih1 h.2.1, ih2 h.2.2]
  | ite _ c t f ih1 ih2 ih3 =>
    intro e' h
    cases e' <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.ite.injEq] at h
    simp only [items, ih1 h.2.1, ih2 h.2.2.1, ih3 h.2.2.2]

end Core.SimplifyTyping

end
