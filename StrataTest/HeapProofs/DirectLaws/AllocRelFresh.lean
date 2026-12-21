/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.IntBoolFactory
import Strata.Languages.Core.Identifiers
import all StrataTest.HeapProofs.DirectLaws.Pins
import all StrataTest.HeapProofs.DirectLaws.AllocRelPins

/-! # Relational allocation laws: freshness (L1–L3)

The three freshness laws of `Heap.new`'s relational allocator contract:

  L1 `Heap.fresh_unallocated_rel`:
    `∀ h : Heap, t : Tag, r : Ref ::
       { $__heap.Alloc.freshFor(Heap..alloc!(h), t, r) }
       $__heap.Alloc.freshFor(Heap..alloc!(h), t, r) ==> !Heap.allocated(h, r)`
  L2 `Heap.fresh_not_null_rel`: `... ==> r != Ref.null`
  L3 `Heap.fresh_tag_rel`: `... ==> Ref.tag(r) == t`

STATEMENT FORM: the five documented allocation laws name the functional
witnesses `$__heap.fresh`/`$__heap.allocate`, which the concrete (relational)
lowering does not define — translating them verbatim fails the type checker, so
no theorem can state them against this lowering. These laws are instead the
relational transcription against `Heap.new`'s checked contract
(`freshFor`/`mark`), with the trigger
`{ $__heap.Alloc.freshFor(Heap..alloc!(h), t, r) }` on each: the three
freshness laws here, `Heap.allocate_exactly` in `AllocRelMark.lean`, and
`Heap.allocate_frame` in `AllocRelFrame.lean`. The texts here are
the transcribed axioms verbatim as translator and type checker produce them —
triggers included, outer quantifiers carrying the no-trigger placeholder
`bvar 0`.

Each law is proved `Valid` for every factory carrying the checked allocator
entries (facts bundle below); layer 2 discharges the bundle for the runtime
factory of any checked program hosting the heap prelude. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The shared law scaffold -/

/-- The freshness-hypothesis application
    `$__heap.Alloc.freshFor(Heap..alloc!(h), t, r)` at de Bruijn depth 3
    (`h ↦ bvar 2`, `t ↦ bvar 1`, `r ↦ bvar 0`), as the checker annotates it. -/
def ffApp (md : CoreExprMetadata) : LExprM CoreLParams :=
  .app md
    (.app md
      (.app md
        (.op md ⟨"$__heap.Alloc.freshFor", ()⟩
          (some (.arrow allocTy (.arrow tagTyP (.arrow refTy .bool)))))
        (.app md (.op md ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
          (.bvar md 2)))
      (.bvar md 1))
    (.bvar md 0)

/-- `ffApp` is a boolean formula in the triple-binder context. -/
theorem ffApp_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [refTy, tagTyP, heapTy] (ffApp md) .bool :=
  .app (.app (.app .op (.app .op (.bvar rfl))) (.bvar rfl)) (.bvar rfl)

/-- The common shape of the five relational allocation laws:
    `∀ h : Heap. ∀ t : Tag. ∀ r : Ref. { ffApp } ffApp ==> concl`,
    with the inner trigger built from `Triggers.addGroup`,
    `TriggerGroup.addTrigger` (at `bool`), `TriggerGroup.empty` and
    `Triggers.empty`, and the outer quantifiers carrying the no-trigger
    placeholder `bvar 0` — exactly as the type checker produces it. -/
def allocRelLaw (md : CoreExprMetadata) (concl : LExprM CoreLParams) :
    LExprM CoreLParams :=
  .quant md .all "h" (some heapTy) (.bvar md 0)
    (.quant md .all "t" (some tagTyP) (.bvar md 0)
      (.quant md .all "r" (some refTy)
        (.app md
          (.app md
            (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
            (.app md
              (.app md
                (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                  (some (.arrow .bool (.arrow tgTy tgTy))))
                (ffApp md))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        (.app md
          (.app md
            (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (ffApp md))
          concl)))

/-- Typing of `allocRelLaw` from the conclusion's typing. -/
theorem allocRelLaw_ty (md : CoreExprMetadata) {concl : LExprM CoreLParams}
    (t_concl : LExpr.HasTypeA [refTy, tagTyP, heapTy] concl .bool) :
    LExpr.HasTypeA [] (allocRelLaw md concl) .bool :=
  .quant (.bvar rfl)
    (.quant (.bvar rfl)
      (.quant
        (.app (.app .op (.app (.app .op (ffApp_ty md)) .op)) .op)
        (.app (.app .op (ffApp_ty md)) t_concl)))

/-- Validity of an `allocRelLaw` instance reduces to: the conclusion denotes
    `true` whenever the freshness hypothesis does, at every binder valuation. -/
theorem allocRelLaw_valid {F : Lambda.Factory CoreLParams}
    (himp_get : F["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func)
    (md : CoreExprMetadata) {concl : LExprM CoreLParams}
    (t_concl : LExpr.HasTypeA [refTy, tagTyP, heapTy] concl .bool)
    (hmain : ∀ (I : Interp F) (vt : TyVarVal) (fvarVal : FreeVarVal CoreLParams I.tcInterp)
      (hv : TyDenote I.tcInterp vt heapTy) (tv : TyDenote I.tcInterp vt tagTyP)
      (rv : TyDenote I.tcInterp vt refTy),
      LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
          (.cons tv (.cons hv .nil)))
        (ffApp md) .bool (ffApp_ty md) = true →
      LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
          (.cons tv (.cons hv .nil)))
        concl .bool t_concl = true) :
    Valid F (allocRelLaw md concl) (allocRelLaw_ty md t_concl) := by
  intro I vt fvarVal
  have h_imp := interp_boolImplies I himp_get md vt
  have t_imp1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (ffApp md)) (.arrow .bool .bool) := .app .op (ffApp_ty md)
  have t_bodyq : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.app md (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (ffApp md))
        concl) .bool := .app t_imp1 t_concl
  have t_trigger : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.app md
          (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
          (.app md
            (.app md
              (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                (some (.arrow .bool (.arrow tgTy tgTy))))
              (ffApp md))
            (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
        (.op md ⟨"Triggers.empty", ()⟩ (some trsTy))) trsTy :=
    .app (.app .op (.app (.app .op (ffApp_ty md)) .op)) .op
  have t_quant_r : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [tagTyP, heapTy]
      (.quant md .all "r" (some refTy)
        (.app md
          (.app md
            (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
            (.app md
              (.app md
                (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                  (some (.arrow .bool (.arrow tgTy tgTy))))
                (ffApp md))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        (.app md
          (.app md
            (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (ffApp md))
          concl)) .bool := .quant t_trigger t_bodyq
  unfold allocRelLaw
  apply denote_quant_all_true .nil (.quant (.bvar rfl) t_quant_r)
  intro hv
  apply denote_quant_all_true (.cons hv .nil) t_quant_r
  intro tv
  apply denote_quant_all_true (.cons tv (.cons hv .nil)) t_bodyq
  intro rv
  rw [denote_app _ t_imp1 t_concl, denote_app _ .op (ffApp_ty md), denote_op]
  show I.opInterp "Bool.Implies" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
      (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
          (.cons tv (.cons hv .nil)))
        (ffApp md) .bool (ffApp_ty md))
      (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
          (.cons tv (.cons hv .nil)))
        concl .bool t_concl) = true
  refine (h_imp _ _).trans ?_
  rcases Bool.eq_false_or_eq_true (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp
      I.opInterp fvarVal vt
      (.cons rv (.cons tv (.cons hv .nil))) (ffApp md) .bool (ffApp_ty md)) with hffv | hffv
  · exact (congrArg
      (fun x => (!x || LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          fvarVal vt
        (.cons rv (.cons tv (.cons hv .nil))) concl .bool t_concl))
      hffv).trans
      ((congrArg (fun y => (!true || y)) (hmain I vt fvarVal hv tv rv hffv)).trans rfl)
  · exact (congrArg
      (fun x => (!x || LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          fvarVal vt
        (.cons rv (.cons tv (.cons hv .nil))) concl .bool t_concl))
      hffv).trans rfl

/-- The freshness hypothesis denotes the checked conjunction over the heap's
    allocation view (connectives opaque; discharged by `ffApp_components`). -/
theorem denote_ffApp {F : Lambda.Factory CoreLParams} (I : Interp F)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁ n₂₂
      n₂₃ : CoreExprMetadata}
    (hff_get : F["$__heap.Alloc.freshFor"]? = some (freshForFn n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀
      n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁ n₂₂ n₂₃))
    (md : CoreExprMetadata) (vt : TyVarVal) (fvarVal : FreeVarVal CoreLParams I.tcInterp)
    (hv : TyDenote I.tcInterp vt heapTy) (tv : TyDenote I.tcInterp vt tagTyP)
    (rv : TyDenote I.tcInterp vt refTy) :
    LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
        (.cons tv (.cons hv .nil)))
      (ffApp md) .bool (ffApp_ty md)
      = I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
            (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
              (cdec (rv = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy))))
            (cdec (I.opInterp "Ref.tag" (LMonoTy.substTyVars vt (.arrow refTy tagTyP)) rv
              = tv)))
          (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
            (I.opInterp "$__heap.Alloc.allocated"
              (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
              (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv)
              rv)) := by
  have t_al : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP, heapTy]
      (.app md (.op md ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy))) (.bvar md 2))
      allocTy := .app .op (.bvar rfl)
  have t_ff1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.op md ⟨"$__heap.Alloc.freshFor", ()⟩
          (some (.arrow allocTy (.arrow tagTyP (.arrow refTy .bool)))))
        (.app md (.op md ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy))) (.bvar md 2)))
      (.arrow tagTyP (.arrow refTy .bool)) := .app .op t_al
  have t_ff2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.app md
          (.op md ⟨"$__heap.Alloc.freshFor", ()⟩
            (some (.arrow allocTy (.arrow tagTyP (.arrow refTy .bool)))))
          (.app md (.op md ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy))) (.bvar md 2)))
        (.bvar md 1)) (.arrow refTy .bool) := .app t_ff1 (.bvar rfl)
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
      (.cons tv (.cons hv .nil)))
      _ .bool (t_ff2.app (.bvar rfl)) = _
  rw [denote_app _ t_ff2 (.bvar rfl), denote_app _ t_ff1 (.bvar rfl),
      denote_app _ .op t_al, denote_app _ .op (.bvar rfl),
      denote_op, denote_op, denote_bvar, denote_bvar, denote_bvar]
  show I.opInterp "$__heap.Alloc.freshFor"
      (LMonoTy.substTyVars vt (.arrow allocTy (.arrow tagTyP (.arrow refTy .bool))))
      (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) tv rv = _
  exact interp_freshFor I hff_get vt
    (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) tv rv

/-- Component extraction from a true freshness conjunction: the null test is
    `false`, the tag test `true`, and the allocation bit `false`. Pure term-level
    reasoning on the opaque connectives (no rewriting into opaque spines). -/
theorem ffApp_components {F : Lambda.Factory CoreLParams} (I : Interp F)
    (hand_get : F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (hnot_get : F["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (md : CoreExprMetadata) (vt : TyVarVal) {c₁ c₂ c₃ : Bool}
    (h : I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
        (I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) c₁) c₂)
        (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) c₃)
      = true) :
    c₁ = false ∧ c₂ = true ∧ c₃ = false := by
  have h_and := interp_boolAnd I hand_get md vt
  have h_not := interp_boolNot I hnot_get md vt
  have h1 : (I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
        (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) c₁) c₂
      && I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) c₃) = true :=
    (h_and _ _).symm.trans h
  obtain ⟨hX, hY⟩ := (Bool.and_eq_true _ _).mp h1
  have h2 : (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) c₁ && c₂)
      = true := (h_and _ _).symm.trans hX
  obtain ⟨hN1, hc2⟩ := (Bool.and_eq_true _ _).mp h2
  have hc1 : (!c₁) = true := (h_not c₁).symm.trans hN1
  have hc3 : (!c₃) = true := (h_not c₃).symm.trans hY
  refine ⟨?_, hc2, ?_⟩
  · cases c₁
    · rfl
    · exact absurd hc1 (by decide)
  · cases c₃
    · rfl
    · exact absurd hc3 (by decide)

/-! ## The factory facts the three freshness laws need -/

/-- The factory entries L1–L3 depend on: the checked `$__heap.Alloc.freshFor`
    literal, the generated `Heap.allocated` wrapper (L1 only), and the built-in
    boolean connectives — expression metadata existentially quantified where the
    generator synthesizes it. -/
structure AllocRelFreshFacts (F : Lambda.Factory CoreLParams) : Prop where
  /-- `$__heap.Alloc.freshFor` is the checked allocator contract, for some
      metadata. -/
  freshFor_get : ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁
      n₂₂ n₂₃,
    F["$__heap.Alloc.freshFor"]? = some (freshForFn n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃
      n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁ n₂₂ n₂₃)
  /-- `Heap.allocated` is the generated wrapper
      `Heap.allocated(h, r) := $__heap.Alloc.allocated(Heap..alloc!(h), r)`. -/
  heapAllocated_get : ∃ u₁ u₂ u₃ u₄ u₅ u₆ u₇,
    F["Heap.allocated"]? = some (wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated"
      "Heap..alloc!" ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool u₁ u₂ u₃ u₄ u₅ u₆ u₇)
  /-- `Bool.Implies` is Core's built-in entry. -/
  boolImplies_get : F["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func
  /-- `Bool.And` is Core's built-in entry. -/
  boolAnd_get : F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func
  /-- `Bool.Not` is Core's built-in entry. -/
  boolNot_get : F["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func

/-! ## L1: `Heap.fresh_unallocated_rel` -/

/-- L1's conclusion `!Heap.allocated(h, r)` at depth 3. -/
def conclFreshUnallocated (md : CoreExprMetadata) : LExprM CoreLParams :=
  .app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
    (.app md
      (.app md
        (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
        (.bvar md 2))
      (.bvar md 0))

/-- L1's conclusion typing. -/
theorem conclFreshUnallocated_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [refTy, tagTyP, heapTy] (conclFreshUnallocated md) .bool :=
  .app .op (.app (.app .op (.bvar rfl)) (.bvar rfl))

/-- The law `Heap.fresh_unallocated_rel`, exactly as translated and checked:
    `∀ h t r :: { freshFor(Heap..alloc!(h), t, r) }
       freshFor(Heap..alloc!(h), t, r) ==> !Heap.allocated(h, r)`. -/
def lawFreshUnallocatedRel (md : CoreExprMetadata) : LExprM CoreLParams :=
  allocRelLaw md (conclFreshUnallocated md)

/-- `lawFreshUnallocatedRel` is a well-typed boolean formula. -/
theorem lawFreshUnallocatedRel_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawFreshUnallocatedRel md) .bool :=
  allocRelLaw_ty md (conclFreshUnallocated_ty md)

/-- L1 holds in every consistent interpretation of any factory with the checked
    allocator entries: a reference fresh for the heap's allocation view is not
    allocated in the heap. -/
theorem freshUnallocatedRel_valid {F : Lambda.Factory CoreLParams}
    (hF : AllocRelFreshFacts F) (md : CoreExprMetadata) :
    Valid F (lawFreshUnallocatedRel md) (lawFreshUnallocatedRel_ty md) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, hff_get⟩ := hF.freshFor_get
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇, hha_get⟩ := hF.heapAllocated_get
  apply allocRelLaw_valid hF.boolImplies_get md (conclFreshUnallocated_ty md)
  intro I vt fvarVal hv tv rv hffv
  rw [denote_ffApp I hff_get md vt fvarVal hv tv rv] at hffv
  obtain ⟨_hc1, _hc2, hc3⟩ := ffApp_components I hF.boolAnd_get hF.boolNot_get md vt hffv
  have hne_rh : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"h", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have h_ha := interp_wrapFn2 I hne_rh hha_get vt
  have h_not := interp_boolNot I hF.boolNot_get md vt
  have t_ha1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
        (.bvar md 2)) (.arrow refTy .bool) := .app .op (.bvar rfl)
  have t_ha2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.app md
          (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
          (.bvar md 2))
        (.bvar md 0)) .bool := .app t_ha1 (.bvar rfl)
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
      (.cons tv (.cons hv .nil)))
      _ .bool (LExpr.HasTypeA.app .op t_ha2) = true
  rw [denote_app _ .op t_ha2, denote_op, denote_app _ t_ha1 (.bvar rfl),
      denote_app _ .op (.bvar rfl), denote_op, denote_bvar, denote_bvar]
  show I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
      (I.opInterp "Heap.allocated"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy .bool))) hv rv) = true
  rw [h_ha hv rv, hc3]
  exact h_not false

/-! ## L2: `Heap.fresh_not_null_rel` -/

/-- L2's conclusion `!(r == Ref.null)` at depth 3. -/
def conclFreshNotNull (md : CoreExprMetadata) : LExprM CoreLParams :=
  .app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
    (.eq md (.bvar md 0) (.op md ⟨"Ref.null", ()⟩ (some refTy)))

/-- L2's conclusion typing. -/
theorem conclFreshNotNull_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [refTy, tagTyP, heapTy] (conclFreshNotNull md) .bool :=
  .app .op (.eq (.bvar rfl) .op)

/-- The law `Heap.fresh_not_null_rel`, exactly as translated and checked:
    `∀ h t r :: { freshFor(Heap..alloc!(h), t, r) }
       freshFor(Heap..alloc!(h), t, r) ==> !(r == Ref.null)`. -/
def lawFreshNotNullRel (md : CoreExprMetadata) : LExprM CoreLParams :=
  allocRelLaw md (conclFreshNotNull md)

/-- `lawFreshNotNullRel` is a well-typed boolean formula. -/
theorem lawFreshNotNullRel_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawFreshNotNullRel md) .bool :=
  allocRelLaw_ty md (conclFreshNotNull_ty md)

/-- L2 holds in every consistent interpretation of any factory with the checked
    allocator entries: a fresh reference is not `Ref.null`. -/
theorem freshNotNullRel_valid {F : Lambda.Factory CoreLParams}
    (hF : AllocRelFreshFacts F) (md : CoreExprMetadata) :
    Valid F (lawFreshNotNullRel md) (lawFreshNotNullRel_ty md) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, hff_get⟩ := hF.freshFor_get
  apply allocRelLaw_valid hF.boolImplies_get md (conclFreshNotNull_ty md)
  intro I vt fvarVal hv tv rv hffv
  rw [denote_ffApp I hff_get md vt fvarVal hv tv rv] at hffv
  obtain ⟨hc1, _hc2, _hc3⟩ := ffApp_components I hF.boolAnd_get hF.boolNot_get md vt hffv
  have h_not := interp_boolNot I hF.boolNot_get md vt
  have t_eq : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP, heapTy]
      (.eq md (.bvar md 0) (.op md ⟨"Ref.null", ()⟩ (some refTy))) .bool := .eq (.bvar rfl) .op
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
      (.cons tv (.cons hv .nil)))
      _ .bool (LExpr.HasTypeA.app .op t_eq) = true
  rw [denote_app _ .op t_eq, denote_op,
      denote_eq_cdec _ (.bvar rfl) .op t_eq, denote_bvar, denote_op]
  show I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
      (cdec (rv = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy))) = true
  rw [hc1]
  exact h_not false

/-! ## L3: `Heap.fresh_tag_rel` -/

/-- L3's conclusion `Ref.tag(r) == t` at depth 3. -/
def conclFreshTag (md : CoreExprMetadata) : LExprM CoreLParams :=
  .eq md
    (.app md (.op md ⟨"Ref.tag", ()⟩ (some (.arrow refTy tagTyP))) (.bvar md 0))
    (.bvar md 1)

/-- L3's conclusion typing. -/
theorem conclFreshTag_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [refTy, tagTyP, heapTy] (conclFreshTag md) .bool :=
  .eq (.app .op (.bvar rfl)) (.bvar rfl)

/-- The law `Heap.fresh_tag_rel`, exactly as translated and checked:
    `∀ h t r :: { freshFor(Heap..alloc!(h), t, r) }
       freshFor(Heap..alloc!(h), t, r) ==> Ref.tag(r) == t`. -/
def lawFreshTagRel (md : CoreExprMetadata) : LExprM CoreLParams :=
  allocRelLaw md (conclFreshTag md)

/-- `lawFreshTagRel` is a well-typed boolean formula. -/
theorem lawFreshTagRel_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawFreshTagRel md) .bool :=
  allocRelLaw_ty md (conclFreshTag_ty md)

/-- L3 holds in every consistent interpretation of any factory with the checked
    allocator entries: a fresh reference carries the requested tag. -/
theorem freshTagRel_valid {F : Lambda.Factory CoreLParams}
    (hF : AllocRelFreshFacts F) (md : CoreExprMetadata) :
    Valid F (lawFreshTagRel md) (lawFreshTagRel_ty md) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, hff_get⟩ := hF.freshFor_get
  apply allocRelLaw_valid hF.boolImplies_get md (conclFreshTag_ty md)
  intro I vt fvarVal hv tv rv hffv
  rw [denote_ffApp I hff_get md vt fvarVal hv tv rv] at hffv
  obtain ⟨_hc1, hc2, _hc3⟩ := ffApp_components I hF.boolAnd_get hF.boolNot_get md vt hffv
  have t_tag : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md (.op md ⟨"Ref.tag", ()⟩ (some (.arrow refTy tagTyP))) (.bvar md 0))
      tagTyP := .app .op (.bvar rfl)
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
      (.cons tv (.cons hv .nil)))
      _ .bool (LExpr.HasTypeA.eq t_tag (.bvar rfl)) = true
  rw [denote_eq_cdec _ t_tag (.bvar rfl) (LExpr.HasTypeA.eq t_tag (.bvar rfl)),
      denote_app _ .op (.bvar rfl), denote_op, denote_bvar, denote_bvar]
  show cdec (I.opInterp "Ref.tag" (LMonoTy.substTyVars vt (.arrow refTy tagTyP)) rv = tv)
      = true
  exact hc2

/- Axiom audits: the proofs use only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). Names are module-mangled because `Valid`
is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelFresh.0.Core.Heap.Proofs.DirectLaws.freshUnallocatedRel_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshUnallocatedRel_valid

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelFresh.0.Core.Heap.Proofs.DirectLaws.freshNotNullRel_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshNotNullRel_valid

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelFresh.0.Core.Heap.Proofs.DirectLaws.freshTagRel_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshTagRel_valid

end Core.Heap.Proofs.DirectLaws
