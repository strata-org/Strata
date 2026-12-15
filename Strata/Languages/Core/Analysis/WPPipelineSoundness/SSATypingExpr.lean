/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingItems
public import Strata.Transform.Passive.CoreProgram
public import Strata.Transform.SSA.SSA
import all Strata.Transform.Passive.CoreLang
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.Languages.Core.Expressions
import all Strata.DL.Lambda.LTy
import all Strata.DL.Imperative.PureExpr

/-! # The expressions the SSA phase writes have their items in the output scopes

The SSA phase writes each expression of its input with every name replaced by its current value
(`Imperative.WP.renM`, `Imperative.WP.renM'`), folds conditionals and evaluates operator
applications on constants (`Imperative.WP.foldE`, `Imperative.WP.oblCond`). Each item of the
result (`SimplifyTyping.items`) is an item of the input other than a free variable, an item of a
current value, or a constant the evaluation folds to. When each name the input scopes declare has
a current value whose items are `ItemOK` in the output scopes (`SRel`), and every constructor of
the factory the phase evaluates under is a constructor of the context at its signature, every
item of the result is `ItemOK` in the output scopes.

Key definitions: `SValOK`, `SRel`.
Key theorems: `items_substFvarsBy`, `itemsOK_foldE`, `itemsOK_oblCond`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda TypeSpec SimplifyTyping Imperative.WP

/-- The value `v` the SSA phase holds for a name of type `T` agrees with the output scopes `ots`:
    a variable annotated with `T` that `ots` declares at `T`, or a value expression of declared
    type `T` whose items are `ItemOK` in `ots`, defined by a name `ots` declares at `T`. -/
@[expose] def SValOK (C : LContext CoreLParams) (ots : TypeScopes) (T : LMonoTy) :
    SVal Expression → Prop
  | .name y ty => ty = some (.forAll [] T) ∧ ots.find? y = some (.forAll [] T)
  | .lit e ty m => ty = .forAll [] T ∧ ItemsOK C ots e ∧
      ∃ y, m = some y ∧ ots.find? y = some (.forAll [] T)

/-- **The SSA state agrees with the scopes**: every name the input scopes `ts` declare is
    declared at a well-kinded ground monotype `T` and has a current value in `ρ` that agrees with
    the output scopes `ots` at `T` (`SValOK`). -/
@[expose] def SRel (C : LContext CoreLParams) (ts ots : TypeScopes)
    (ρ : Std.HashMap CoreIdent (SVal Expression)) : Prop :=
  ∀ x τ, ts.find? x = some τ → ∃ T, τ = .forAll [] T ∧ C.WellKindedTy T ∧ T.freeVars = [] ∧
    ∃ v, ρ[x]? = some v ∧ SValOK C ots T v

/-- An item other than a free variable asks nothing of the scopes. -/
theorem ItemOK.scopes {C : LContext CoreLParams} {ts ts' : TypeScopes} {i : Item}
    (h : ItemOK C ts i) (hi : ∀ x ty, i ≠ .fvar x ty) : ItemOK C ts' i := by
  cases i with
  | fvar x ty => exact absurd rfl (hi x ty)
  | _ => exact h

/-- An item stays `ItemOK` in scopes that extend its scopes. -/
theorem ItemOK.mono {C : LContext CoreLParams} {ts ts' : TypeScopes} {i : Item}
    (h : ItemOK C ts i) (hext : ScopeExtends ts ts') : ItemOK C ts' i := by
  cases i with
  | fvar x ty => exact fun ann ha => (h ann ha).imp_left (hext _ _)
  | _ => exact h

/-- Every item of an expression stays `ItemOK` in scopes that extend its scopes. -/
theorem ItemsOK.mono {C : LContext CoreLParams} {ts ts' : TypeScopes} {e : Expression.Expr}
    (h : ItemsOK C ts e) (hext : ScopeExtends ts ts') : ItemsOK C ts' e :=
  fun i hi => ItemOK.mono (h i hi) hext

/-- A value stays in agreement with scopes that extend its scopes. -/
theorem SValOK.mono {C : LContext CoreLParams} {ts ts' : TypeScopes} {T : LMonoTy}
    {v : SVal Expression} (h : SValOK C ts T v) (hext : ScopeExtends ts ts') :
    SValOK C ts' T v := by
  cases v with
  | name y ty => exact ⟨h.1, hext _ _ h.2⟩
  | lit e ty m =>
    obtain ⟨h1, h2, y, hy, h3⟩ := h
    exact ⟨h1, ItemsOK.mono h2 hext, y, hy, hext _ _ h3⟩

/-- Every free variable of an expression with an annotated type is annotated. -/
theorem HasTypeA.fvars_annotated {Δ : List LMonoTy} {e : Expression.Expr} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ e τ) : ∀ x ty, Item.fvar x ty ∈ items e → ty.isSome := by
  induction h with
  | read => intro x ty hx; simp only [items, List.mem_singleton, Item.fvar.injEq] at hx; simp [hx]
  | const | op | bvar => intro x ty hx; simp [items] at hx
  | abs _ ih => intro x ty hx; simp only [items, List.mem_append] at hx; grind
  | quant _ _ ih1 ih2 => intro x ty hx; simp only [items, List.mem_append] at hx; grind
  | app _ _ ih1 ih2 | eq _ _ ih1 ih2 =>
    intro x ty hx; simp only [items, List.mem_append] at hx; grind
  | ite _ _ _ ih1 ih2 ih3 => intro x ty hx; simp only [items, List.mem_append] at hx; grind

/-- **An item of `e` with free variables replaced by `look` is an item of `e` other than a
    replaced free variable, or an item of a replacement.** -/
theorem items_substFvarsBy (e : Expression.Expr) (look : CoreIdent → Option Expression.Expr) :
    ∀ i ∈ items (LExpr.substFvarsBy e look),
      (i ∈ items e ∧ ∀ x ty, i = .fvar x ty → look x = none) ∨
        ∃ x ty v, Item.fvar x ty ∈ items e ∧ look x = some v ∧ i ∈ items v := by
  induction e with
  | read m x ty =>
    intro i hi
    simp only [LExpr.substFvarsBy_read, LocShape.toVar?_identifier] at hi
    split at hi
    · rename_i v hv
      rw [items_replaceMetadata1] at hi
      exact .inr ⟨x, ty, v, List.mem_singleton_self _, hv, hi⟩
    · rename_i hv
      refine .inl ⟨hi, fun y ty' hy => ?_⟩
      simp only [items, List.mem_singleton] at hi
      rw [hi] at hy; cases hy; exact hv
  | const =>
    intro i hi
    rw [LExpr.substFvarsBy_const] at hi
    refine .inl ⟨hi, fun y ty' hy => ?_⟩
    subst hy; simp [items] at hi
  | op =>
    intro i hi
    rw [LExpr.substFvarsBy_op] at hi
    refine .inl ⟨hi, fun y ty' hy => ?_⟩
    subst hy; simp [items] at hi
  | bvar =>
    intro i hi
    rw [LExpr.substFvarsBy_bvar] at hi
    refine .inl ⟨hi, fun y ty' hy => ?_⟩
    subst hy; simp [items] at hi
  | abs _ _ ty b ih =>
    intro i hi
    simp only [LExpr.substFvarsBy, items, List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · exact .inl ⟨.inl hi, fun y ty' hy => by subst hy; simp at hi⟩
    · exact (ih i hi).imp (fun h => ⟨.inr h.1, h.2⟩)
        fun ⟨x, t, v, h1, h2⟩ => ⟨x, t, v, .inr h1, h2⟩
  | quant _ _ _ ty tr b ih1 ih2 =>
    intro i hi
    simp only [LExpr.substFvarsBy, items, List.mem_append] at hi ⊢
    rcases hi with (hi | hi) | hi
    · exact .inl ⟨.inl (.inl hi), fun y ty' hy => by subst hy; simp at hi⟩
    · exact (ih1 i hi).imp (fun h => ⟨.inl (.inr h.1), h.2⟩)
        fun ⟨x, t, v, h1, h2⟩ => ⟨x, t, v, .inl (.inr h1), h2⟩
    · exact (ih2 i hi).imp (fun h => ⟨.inr h.1, h.2⟩)
        fun ⟨x, t, v, h1, h2⟩ => ⟨x, t, v, .inr h1, h2⟩
  | app _ f a ih1 ih2 | eq _ f a ih1 ih2 =>
    intro i hi
    simp only [LExpr.substFvarsBy, items, List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · exact (ih1 i hi).imp (fun h => ⟨.inl h.1, h.2⟩)
        fun ⟨x, t, v, h1, h2⟩ => ⟨x, t, v, .inl h1, h2⟩
    · exact (ih2 i hi).imp (fun h => ⟨.inr h.1, h.2⟩)
        fun ⟨x, t, v, h1, h2⟩ => ⟨x, t, v, .inr h1, h2⟩
  | ite _ c t f ih1 ih2 ih3 =>
    intro i hi
    simp only [LExpr.substFvarsBy, items, List.mem_append] at hi ⊢
    rcases hi with (hi | hi) | hi
    · exact (ih1 i hi).imp (fun h => ⟨.inl (.inl h.1), h.2⟩)
        fun ⟨x, t, v, h1, h2⟩ => ⟨x, t, v, .inl (.inl h1), h2⟩
    · exact (ih2 i hi).imp (fun h => ⟨.inl (.inr h.1), h.2⟩)
        fun ⟨x, t, v, h1, h2⟩ => ⟨x, t, v, .inl (.inr h1), h2⟩
    · exact (ih3 i hi).imp (fun h => ⟨.inr h.1, h.2⟩)
        fun ⟨x, t, v, h1, h2⟩ => ⟨x, t, v, .inr h1, h2⟩

/-- A variable reference annotated with the scheme `forAll [] T` has the single item of the
    variable annotated with `T`. -/
private theorem items_mkVar (y : CoreIdent) (T : LMonoTy) :
    items (Imperative.HasFvar.mkVar (P := Expression) y (some (.forAll [] T))) =
      [.fvar y (some T)] := rfl

/-- A variable reference annotated with `forAll [] T` is `ItemOK` in scopes declaring it at `T`,
    for a ground `T`. -/
private theorem itemsOK_mkVar {C : LContext CoreLParams} {ts : TypeScopes} {y : CoreIdent}
    {T : LMonoTy} (hy : ts.find? y = some (.forAll [] T)) (hT : T.freeVars = []) :
    ItemsOK C ts (Imperative.HasFvar.mkVar (P := Expression) y (some (.forAll [] T))) := by
  intro i hi
  rw [items_mkVar, List.mem_singleton] at hi
  subst hi
  intro ann ha
  cases ha
  exact ⟨hy, hT⟩

/-- **Replacing each name by its current value keeps the items `ItemOK`**, in the output scopes,
    for an expression whose items are `ItemOK` in the input scopes and whose free variables are
    annotated. -/
private theorem itemsOK_renM {C : LContext CoreLParams} {ts ots : TypeScopes}
    {ρ : Std.HashMap CoreIdent (SVal Expression)} (hR : SRel C ts ots ρ) {e : Expression.Expr}
    (he : ItemsOK C ts e) (hann : ∀ x ty, Item.fvar x ty ∈ items e → ty.isSome) :
    ItemsOK C ots (renM ρ e) := by
  intro i hi
  rcases items_substFvarsBy e _ i hi with ⟨hi, hn⟩ | ⟨x, ty, v, hx, hl, hv⟩
  · cases i with
    | fvar x ty =>
      obtain ⟨ann, rfl⟩ := Option.isSome_iff_exists.1 (hann x ty hi)
      obtain ⟨T, -, -, -, w, hw, -⟩ := hR x _ (he _ hi ann rfl).1
      have := hn x _ rfl
      rw [hw] at this
      cases this
    | _ => exact ItemOK.scopes (he _ hi) nofun
  · obtain ⟨ann, rfl⟩ := Option.isSome_iff_exists.1 (hann x ty hx)
    obtain ⟨hfx, hgr⟩ := he _ hx ann rfl
    obtain ⟨T, hT, -, -, w, hw, hok⟩ := hR x _ hfx
    cases hT
    rw [hw, Option.map_some, Option.some.injEq] at hl
    subst hl
    cases w with
    | name y yty =>
      obtain ⟨rfl, hy⟩ := hok
      exact itemsOK_mkVar hy hgr _ hv
    | lit e' ty' m =>
      obtain ⟨rfl, hok, y, rfl, hy⟩ := hok
      simp only [substVal] at hv
      split at hv
      · exact itemsOK_mkVar hy hgr _ hv
      · exact hok _ hv

/-- **Replacing each renamed name by the variable obligations read keeps the items `ItemOK`**, in
    the output scopes, for an expression whose items are `ItemOK` in the input scopes and whose
    free variables are annotated. -/
private theorem itemsOK_renM' {C : LContext CoreLParams} {ts ots : TypeScopes}
    {ρ : Std.HashMap CoreIdent (SVal Expression)} (hR : SRel C ts ots ρ) {e : Expression.Expr}
    (he : ItemsOK C ts e) (hann : ∀ x ty, Item.fvar x ty ∈ items e → ty.isSome) :
    ItemsOK C ots (renM' ρ e) := by
  intro i hi
  rcases items_substFvarsBy e _ i hi with ⟨hi, hn⟩ | ⟨x, ty, v, hx, hl, hv⟩
  · cases i with
    | fvar x ty =>
      obtain ⟨ann, rfl⟩ := Option.isSome_iff_exists.1 (hann x ty hi)
      obtain ⟨hfx, hgr⟩ := he _ hi ann rfl
      obtain ⟨T, hT, -, -, w, hw, hok⟩ := hR x _ hfx
      cases hT
      have hnone := hn x _ rfl
      refine fun ann' ha => ?_
      cases ha
      refine ⟨?_, hgr⟩
      cases w with
      | name y yty =>
        simp only [oblVar, hw] at hnone
        split at hnone
        · rename_i hyx
          exact (eq_of_beq hyx) ▸ hok.2
        · cases hnone
      | lit e' ty' m =>
        obtain ⟨-, -, y, rfl, -⟩ := hok
        simp [oblVar, hw] at hnone
    | _ => exact ItemOK.scopes (he _ hi) nofun
  · obtain ⟨ann, rfl⟩ := Option.isSome_iff_exists.1 (hann x ty hx)
    obtain ⟨hfx, hgr⟩ := he _ hx ann rfl
    obtain ⟨T, hT, -, -, w, hw, hok⟩ := hR x _ hfx
    cases hT
    obtain ⟨⟨y, yty⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 hl
    cases w with
    | name z zty =>
      simp only [oblVar, hw] at hy
      split at hy
      · cases hy
      · cases hy
        obtain ⟨rfl, hz⟩ := hok
        exact itemsOK_mkVar hz hgr _ hv
    | lit e' ty' m =>
      obtain ⟨rfl, -, z, rfl, hz⟩ := hok
      simp only [oblVar, hw, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact itemsOK_mkVar hz hgr _ hv

/-- A constant `constFold` folds an expression to is a Boolean literal or a constant of the
    expression. -/
theorem constFold_item : ∀ {e : Expression.Expr} {c : LConst}, Core.WP.constFold e = some c →
    (∃ b, c = .boolConst b) ∨ Item.const c ∈ items e
  | .const _ c, d, h => by
    simp only [Core.WP.constFold] at h
    split at h
    · cases h; exact .inr (List.mem_singleton_self _)
    · cases h
  | .eq _ a b, c, h => by
    simp only [Core.WP.constFold, Core.WP.constFoldEq] at h
    (repeat' split at h) <;> try cases h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨_, rfl⟩
  | .app _ f a, c, h => by
    simp only [Core.WP.constFold, Core.WP.constFoldApp] at h
    (repeat' split at h) <;> cases h
    exact .inl ⟨_, rfl⟩
  | .op .., _, h | .read .., _, h | .bvar .., _, h | .abs .., _, h | .quant .., _, h
  | .ite .., _, h => by simp [Core.WP.constFold] at h

/-- A constant `concreteFold` folds to names only constructors of the factory. -/
theorem concreteFold_ctorsIn {fac : Lambda.Factory CoreLParams} {e : Expression.Expr}
    {c : LConst} (h : Core.WP.concreteFold fac e = some c) : c.ctorsIn fac = Bool.true := by
  unfold Core.WP.concreteFold at h
  (repeat' split at h) <;> cases h
  exact ‹c.wt = Bool.true ∧ c.ctorsIn fac = Bool.true ∧ _›.2.1

/-- **Evaluating an operator application on constants keeps the items `ItemOK`**, when every
    constructor of the factory `fac` is one of the context at its signature. -/
private theorem itemsOK_evalOp {fac : Lambda.Factory CoreLParams} {C : LContext CoreLParams}
    {ts : TypeScopes}
    (hctor : ∀ n as s, fac.isGroundConstr n as s = Bool.true →
      C.functions.isGroundConstr n as s = Bool.true)
    {r : Expression.Expr} (hr : ItemsOK C ts r) :
    ItemsOK C ts ((WPOps.evalOp? (P := Expression) fac r).getD r) := by
  change ItemsOK C ts (((Core.WP.opFold fac r).map (.const Core.valueLoc)).getD r)
  cases ho : Core.WP.opFold fac r with
  | none => exact hr
  | some c =>
    intro i hi
    simp only [Option.map_some, Option.getD_some, items, List.mem_singleton] at hi
    subst hi
    change c.ctorsIn C.functions = Bool.true
    simp only [Core.WP.opFold] at ho
    split at ho
    · cases ho
      rcases constFold_item ‹_› with ⟨b, rfl⟩ | hc
      · rfl
      · exact hr _ hc
    · exact LConst.ctorsIn_mono hctor c (concreteFold_ctorsIn ho)

/-- The items of the parts of a conditional are items of it. -/
private theorem items_of_iteView {e c t f : Expression.Expr}
    (h : WPOps.iteView? (P := Expression) e = some (c, t, f)) :
    ∀ i, i ∈ items c ∨ i ∈ items t ∨ i ∈ items f → i ∈ items e := by
  change Core.WP.iteView? e = some (c, t, f) at h
  cases e <;> simp only [Core.WP.iteView?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  intro i hi
  simp only [items, List.mem_append]
  rcases hi with hi | hi | hi <;> simp [hi]

/-- **Folding keeps the items `ItemOK`**, in the output scopes, for an expression whose items are
    `ItemOK` in the input scopes and whose free variables are annotated, when every constructor of
    the factory `fac` is one of the context at its signature. -/
theorem itemsOK_foldE {fac : Lambda.Factory CoreLParams} {C : LContext CoreLParams}
    {ts ots : TypeScopes} {ρ : Std.HashMap CoreIdent (SVal Expression)}
    (hctor : ∀ n as s, fac.isGroundConstr n as s = Bool.true →
      C.functions.isGroundConstr n as s = Bool.true)
    (hR : SRel C ts ots ρ) (e : Expression.Expr) :
    ItemsOK C ts e → (∀ x ty, Item.fvar x ty ∈ items e → ty.isSome) →
      ItemsOK C ots (foldE fac ρ e) := by
  have parts : ∀ {e c t f : Expression.Expr}, WPOps.iteView? (P := Expression) e = some (c, t, f) →
      ItemsOK C ts e → (∀ x ty, Item.fvar x ty ∈ items e → ty.isSome) →
      (ItemsOK C ts c ∧ ∀ x ty, Item.fvar x ty ∈ items c → ty.isSome) ∧
      (ItemsOK C ts t ∧ ∀ x ty, Item.fvar x ty ∈ items t → ty.isSome) ∧
      (ItemsOK C ts f ∧ ∀ x ty, Item.fvar x ty ∈ items f → ty.isSome) := fun hv he hann => by
    have hp := items_of_iteView hv
    exact ⟨⟨fun i hi => he i (hp i (.inl hi)), fun x ty hi => hann x ty (hp _ (.inl hi))⟩,
      ⟨fun i hi => he i (hp i (.inr (.inl hi))), fun x ty hi => hann x ty (hp _ (.inr (.inl hi)))⟩,
      ⟨fun i hi => he i (hp i (.inr (.inr hi))), fun x ty hi => hann x ty (hp _ (.inr (.inr hi)))⟩⟩
  fun_induction foldE fac ρ e
  case case1 e c t f hv c' hb ih2 ih1 | case2 e c t f hv c' hb ih2 ih1 =>
    intro he hann
    obtain ⟨-, ⟨ht, at'⟩, hf, af⟩ := parts hv he hann
    first | exact ih1 ht at' | exact ih1 hf af
  case case3 e c t f hv c' hb t' f' hs ih3 ih2 ih1 =>
    intro he hann
    obtain ⟨-, ⟨ht, at'⟩, -⟩ := parts hv he hann
    exact ih2 ht at'
  case case4 e c t f hv c' hb t' f' hs ih3 ih2 ih1 =>
    intro he hann
    obtain ⟨⟨hc, ac⟩, ⟨ht, at'⟩, hf, af⟩ := parts hv he hann
    intro i hi
    change i ∈ items (.ite _ _ _ _) at hi
    simp only [items, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact ih3 hc ac i hi
    · exact ih2 ht at' i hi
    · exact ih1 hf af i hi
  case case5 e _ =>
    intro he hann
    exact itemsOK_evalOp hctor (itemsOK_renM hR he hann)

/-- **The condition of an obligation keeps the items `ItemOK`**, in the output scopes, for a
    condition whose items are `ItemOK` in the input scopes and whose free variables are
    annotated, when every constructor of the factory `fac` is one of the context at its
    signature. -/
theorem itemsOK_oblCond {fac : Lambda.Factory CoreLParams} {C : LContext CoreLParams}
    {ts ots : TypeScopes} {ρ : Std.HashMap CoreIdent (SVal Expression)}
    (hctor : ∀ n as s, fac.isGroundConstr n as s = Bool.true →
      C.functions.isGroundConstr n as s = Bool.true)
    (hR : SRel C ts ots ρ) (b : Bool) {e : Expression.Expr} (he : ItemsOK C ts e)
    (hann : ∀ x ty, Item.fvar x ty ∈ items e → ty.isSome) :
    ItemsOK C ots (oblCond fac b ρ e) := by
  unfold oblCond
  dsimp only
  split
  · exact itemsOK_evalOp hctor (itemsOK_renM hR he hann)
  · exact itemsOK_renM' hR he hann

end Core.Specification.Analysis.WPPipeline

end -- public section
