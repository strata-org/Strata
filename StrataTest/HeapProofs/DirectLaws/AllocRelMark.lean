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
import all StrataTest.HeapProofs.DirectLaws.AllocRelFresh

/-! # Relational allocation laws: marking (L4–L5)

The two marking laws of `Heap.new`'s relational allocator contract:

  L4 `Heap.new_allocates_rel`:
    `∀ h : Heap, t : Tag, r : Ref ::
       { $__heap.Alloc.freshFor(Heap..alloc!(h), t, r) }
       $__heap.Alloc.freshFor(Heap..alloc!(h), t, r)
         ==> Heap.allocated($__heap.markHeap(h, r), r)`
  L5 `Heap.allocate_exactly_rel`:
    `... ==> Heap.allocatesExactly(h, $__heap.markHeap(h, r), r)`

Statement form as in `AllocRelFresh` (relational transcription against
`Heap.new`'s checked contract; texts verbatim through translator and type
checker). L5 transcribes the documented law `Heap.allocate_exactly`; L4 has no
documented counterpart — it states the key consequence of the contract's
marking postcondition (`Heap.new_mark`): the new reference is allocated
after marking. The marked heap is written
`$__heap.markHeap(h, r)` — the generated procedure-body form
`MkHeap(mark(alloc!(h), r), rows!(h))` — so the laws quantify only over the
pre-heap and the chosen reference.

The proofs walk the checked bodies: `markHeap` exposes the `MkHeap` spine, the
generated unsafe destructor `Heap..alloc!` retracts it, `mark` writes the
allocation table, `$__heap.Alloc.allocated` reads it, the `$__heapAlloc..members!`
destructor retracts `MkAlloc`, and Core's `update` axioms decide the reads
(written key for L4; both key cases for L5's exactness quantifier). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The checked `$__heap.Alloc.allocatesExactly`, as a literal -/

/-- The body of the checked `$__heap.Alloc.allocatesExactly(a, b, r)`:
    `(!(r == Ref.null) && !allocated(a, r)) &&
       ∀ p : Ref :: allocated(b, p) == (allocated(a, p) || p == r)`. -/
def allocExactlyBody (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀
    w₂₁ w₂₂ w₂₃ w₂₄ w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀ w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇ : CoreExprMetadata) :
    LExprM CoreLParams :=
  .app w₁
    (.app w₂ (.op w₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
      (.app w₄
        (.app w₅ (.op w₆ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app w₇ (.op w₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.eq w₉ (.read w₁₀ ⟨"r", ()⟩ (some refTy)) (.op w₁₁ ⟨"Ref.null", ()⟩ (some refTy)))))
        (.app w₁₂ (.op w₁₃ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app w₁₄
            (.app w₁₅ (.op w₁₆ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool))))
              (.read w₁₇ ⟨"a", ()⟩ (some allocTy)))
            (.read w₁₈ ⟨"r", ()⟩ (some refTy))))))
    (.quant w₁₉ .all "p" (some refTy) (.bvar w₂₀ 0)
      (.eq w₂₁
        (.app w₂₂
          (.app w₂₃ (.op w₂₄ ⟨"$__heap.Alloc.allocated", ()⟩
            (some (.arrow allocTy (.arrow refTy .bool))))
            (.read w₂₅ ⟨"b", ()⟩ (some allocTy)))
          (.bvar w₂₆ 0))
        (.app w₂₇
          (.app w₂₈ (.op w₂₉ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₃₀
              (.app w₃₁ (.op w₃₂ ⟨"$__heap.Alloc.allocated", ()⟩
                (some (.arrow allocTy (.arrow refTy .bool))))
                (.read w₃₃ ⟨"a", ()⟩ (some allocTy)))
              (.bvar w₃₄ 0)))
          (.eq w₃₅ (.bvar w₃₆ 0) (.read w₃₇ ⟨"r", ()⟩ (some refTy))))))

/-- The checked `$__heap.Alloc.allocatesExactly` factory entry. -/
def allocExactlyFn (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀
    w₂₁ w₂₂ w₂₃ w₂₄ w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀ w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇ : CoreExprMetadata) :
    LFunc CoreLParams :=
  LFuncG.mk ⟨"$__heap.Alloc.allocatesExactly", ()⟩ [] false false
    [(⟨"a", ()⟩, allocTy), (⟨"b", ()⟩, allocTy), (⟨"r", ()⟩, refTy)] .bool
    (some (allocExactlyBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉
      w₂₀ w₂₁ w₂₂ w₂₃ w₂₄ w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀ w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇))

/-- `$__heap.Alloc.allocatesExactly` denotes `true` when its checked body does:
    the reference is non-null and unallocated in the pre-table, and the
    post-table reads exactly as the pre-table plus the reference. -/
theorem interp_allocExactly_true {F : Lambda.Factory CoreLParams} (I : Interp F)
    {w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀ w₂₁ w₂₂ w₂₃ w₂₄
      w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀ w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇ : CoreExprMetadata}
    (hget : F["$__heap.Alloc.allocatesExactly"]? = some (allocExactlyFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈
      w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀ w₂₁ w₂₂ w₂₃ w₂₄ w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀
      w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇))
    (hand_get : F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (hnot_get : F["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (hor_get : F["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func)
    (md : CoreExprMetadata) (vt : TyVarVal) :
    ∀ (a b : SortDenote I.tcInterp (LMonoTy.substTyVars vt allocTy))
      (r : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy)),
      cdec (r = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)) = false →
      I.opInterp "$__heap.Alloc.allocated"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a r = false →
      (∀ p : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy),
        I.opInterp "$__heap.Alloc.allocated"
          (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) b p
          = (I.opInterp "$__heap.Alloc.allocated"
              (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a p
             || cdec (p = r))) →
      I.opInterp "$__heap.Alloc.allocatesExactly"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow allocTy (.arrow refTy .bool)))) a b r
        = true := by
  intro a b r hc1 hc3 hval
  have fvarVal := defaultFVar I
  have h_and := interp_boolAnd I hand_get md vt
  have h_not := interp_boolNot I hnot_get md vt
  have h_or := interp_boolOr I hor_get md vt
  have hne_ba : (⟨"b", ()⟩ : CoreIdent) ≠ ⟨"a", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hne_ra : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"a", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hne_rb : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"b", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  -- Typings of the first conjunct (Δ = []).
  have t_fvr10 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read w₁₀ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_null : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.op w₁₁ ⟨"Ref.null", ()⟩ (some refTy)) refTy := .op
  have t_eqnull : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.eq w₉ (.read w₁₀ ⟨"r", ()⟩ (some refTy)) (.op w₁₁ ⟨"Ref.null", ()⟩ (some refTy)))
      .bool := .eq t_fvr10 t_null
  have t_P : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₇ (.op w₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.eq w₉ (.read w₁₀ ⟨"r", ()⟩ (some refTy)) (.op w₁₁ ⟨"Ref.null", ()⟩ (some refTy))))
      .bool := .app .op t_eqnull
  have t_fva17 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read w₁₇ ⟨"a", ()⟩ (some allocTy)) allocTy := .read (fun _ hc => by simp at hc)
  have t_fvr18 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read w₁₈ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_ar1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₁₅ (.op w₁₆ ⟨"$__heap.Alloc.allocated", ()⟩
        (some (.arrow allocTy (.arrow refTy .bool))))
        (.read w₁₇ ⟨"a", ()⟩ (some allocTy))) (.arrow refTy .bool) := .app .op t_fva17
  have t_ar : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₁₄
        (.app w₁₅ (.op w₁₆ ⟨"$__heap.Alloc.allocated", ()⟩
          (some (.arrow allocTy (.arrow refTy .bool))))
          (.read w₁₇ ⟨"a", ()⟩ (some allocTy)))
        (.read w₁₈ ⟨"r", ()⟩ (some refTy))) .bool := .app t_ar1 t_fvr18
  have t_Q : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₁₂ (.op w₁₃ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app w₁₄
          (.app w₁₅ (.op w₁₆ ⟨"$__heap.Alloc.allocated", ()⟩
            (some (.arrow allocTy (.arrow refTy .bool))))
            (.read w₁₇ ⟨"a", ()⟩ (some allocTy)))
          (.read w₁₈ ⟨"r", ()⟩ (some refTy)))) .bool := .app .op t_ar
  have t_and2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₅ (.op w₆ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app w₇ (.op w₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.eq w₉ (.read w₁₀ ⟨"r", ()⟩ (some refTy)) (.op w₁₁ ⟨"Ref.null", ()⟩ (some refTy)))))
      (.arrow .bool .bool) := .app .op t_P
  have t_X : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₄
        (.app w₅ (.op w₆ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app w₇ (.op w₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.eq w₉ (.read w₁₀ ⟨"r", ()⟩ (some refTy)) (.op w₁₁ ⟨"Ref.null", ()⟩ (some refTy)))))
        (.app w₁₂ (.op w₁₃ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app w₁₄
            (.app w₁₅ (.op w₁₆ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool))))
              (.read w₁₇ ⟨"a", ()⟩ (some allocTy)))
            (.read w₁₈ ⟨"r", ()⟩ (some refTy))))) .bool := .app t_and2 t_Q
  -- Typings of the exactness quantifier (Δ = [refTy]).
  have t_fvb25 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.read w₂₅ ⟨"b", ()⟩ (some allocTy)) allocTy := .read (fun _ hc => by simp at hc)
  have t_bp1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.app w₂₃ (.op w₂₄ ⟨"$__heap.Alloc.allocated", ()⟩
        (some (.arrow allocTy (.arrow refTy .bool))))
        (.read w₂₅ ⟨"b", ()⟩ (some allocTy))) (.arrow refTy .bool) := .app .op t_fvb25
  have t_bp : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.app w₂₂
        (.app w₂₃ (.op w₂₄ ⟨"$__heap.Alloc.allocated", ()⟩
          (some (.arrow allocTy (.arrow refTy .bool))))
          (.read w₂₅ ⟨"b", ()⟩ (some allocTy)))
        (.bvar w₂₆ 0)) .bool := .app t_bp1 (.bvar rfl)
  have t_fva33 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.read w₃₃ ⟨"a", ()⟩ (some allocTy)) allocTy := .read (fun _ hc => by simp at hc)
  have t_ap1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.app w₃₁ (.op w₃₂ ⟨"$__heap.Alloc.allocated", ()⟩
        (some (.arrow allocTy (.arrow refTy .bool))))
        (.read w₃₃ ⟨"a", ()⟩ (some allocTy))) (.arrow refTy .bool) := .app .op t_fva33
  have t_ap : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.app w₃₀
        (.app w₃₁ (.op w₃₂ ⟨"$__heap.Alloc.allocated", ()⟩
          (some (.arrow allocTy (.arrow refTy .bool))))
          (.read w₃₃ ⟨"a", ()⟩ (some allocTy)))
        (.bvar w₃₄ 0)) .bool := .app t_ap1 (.bvar rfl)
  have t_fvr37 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.read w₃₇ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_eqpr : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.eq w₃₅ (.bvar w₃₆ 0) (.read w₃₇ ⟨"r", ()⟩ (some refTy))) .bool :=
    .eq (.bvar rfl) t_fvr37
  have t_or1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.app w₂₈ (.op w₂₉ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app w₃₀
          (.app w₃₁ (.op w₃₂ ⟨"$__heap.Alloc.allocated", ()⟩
            (some (.arrow allocTy (.arrow refTy .bool))))
            (.read w₃₃ ⟨"a", ()⟩ (some allocTy)))
          (.bvar w₃₄ 0))) (.arrow .bool .bool) := .app .op t_ap
  have t_rhsq : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.app w₂₇
        (.app w₂₈ (.op w₂₉ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app w₃₀
            (.app w₃₁ (.op w₃₂ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool))))
              (.read w₃₃ ⟨"a", ()⟩ (some allocTy)))
            (.bvar w₃₄ 0)))
        (.eq w₃₅ (.bvar w₃₆ 0) (.read w₃₇ ⟨"r", ()⟩ (some refTy)))) .bool :=
    .app t_or1 t_eqpr
  have t_eqq : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.eq w₂₁
        (.app w₂₂
          (.app w₂₃ (.op w₂₄ ⟨"$__heap.Alloc.allocated", ()⟩
            (some (.arrow allocTy (.arrow refTy .bool))))
            (.read w₂₅ ⟨"b", ()⟩ (some allocTy)))
          (.bvar w₂₆ 0))
        (.app w₂₇
          (.app w₂₈ (.op w₂₉ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₃₀
              (.app w₃₁ (.op w₃₂ ⟨"$__heap.Alloc.allocated", ()⟩
                (some (.arrow allocTy (.arrow refTy .bool))))
                (.read w₃₃ ⟨"a", ()⟩ (some allocTy)))
              (.bvar w₃₄ 0)))
          (.eq w₃₅ (.bvar w₃₆ 0) (.read w₃₇ ⟨"r", ()⟩ (some refTy))))) .bool :=
    .eq t_bp t_rhsq
  have t_quant : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.quant w₁₉ .all "p" (some refTy) (.bvar w₂₀ 0)
        (.eq w₂₁
          (.app w₂₂
            (.app w₂₃ (.op w₂₄ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool))))
              (.read w₂₅ ⟨"b", ()⟩ (some allocTy)))
            (.bvar w₂₆ 0))
          (.app w₂₇
            (.app w₂₈ (.op w₂₉ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
              (.app w₃₀
                (.app w₃₁ (.op w₃₂ ⟨"$__heap.Alloc.allocated", ()⟩
                  (some (.arrow allocTy (.arrow refTy .bool))))
                  (.read w₃₃ ⟨"a", ()⟩ (some allocTy)))
                (.bvar w₃₄ 0)))
            (.eq w₃₅ (.bvar w₃₆ 0) (.read w₃₇ ⟨"r", ()⟩ (some refTy)))))) .bool :=
    .quant (.bvar rfl) t_eqq
  have t_and1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₂ (.op w₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app w₄
          (.app w₅ (.op w₆ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₇ (.op w₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
              (.eq w₉ (.read w₁₀ ⟨"r", ()⟩ (some refTy)) (.op w₁₁ ⟨"Ref.null", ()⟩ (some refTy)))))
          (.app w₁₂ (.op w₁₃ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.app w₁₄
              (.app w₁₅ (.op w₁₆ ⟨"$__heap.Alloc.allocated", ()⟩
                (some (.arrow allocTy (.arrow refTy .bool))))
                (.read w₁₇ ⟨"a", ()⟩ (some allocTy)))
              (.read w₁₈ ⟨"r", ()⟩ (some refTy))))))
      (.arrow .bool .bool) := .app .op t_X
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (allocExactlyBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀
        w₂₁ w₂₂ w₂₃ w₂₄ w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀ w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇) .bool :=
    .app t_and1 t_quant
  -- Body consistency at (a, b, r).
  have hmem : "$__heap.Alloc.allocatesExactly" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have helem : F["$__heap.Alloc.allocatesExactly"]'hmem = allocExactlyFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈
      w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀ w₂₁ w₂₂ w₂₃ w₂₄ w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀
      w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇ :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.1 "$__heap.Alloc.allocatesExactly" hmem _
    (by rw [helem]; rfl)
  rw [helem] at h_ic
  unfold LFuncG.InterpConsistentBody at h_ic
  have h := h_ic vt fvarVal t_body (.cons a (.cons b (.cons r .nil)))
  have h' : I.opInterp "$__heap.Alloc.allocatesExactly"
      (LMonoTy.substTyVars vt (.arrow allocTy (.arrow allocTy (.arrow refTy .bool)))) a b r
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
             (⟨"b", ()⟩, LMonoTy.substTyVars vt allocTy),
             (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
            (.cons a (.cons b (.cons r .nil))))
          vt .nil
          (allocExactlyBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉
            w₂₀ w₂₁ w₂₂ w₂₃ w₂₄ w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀ w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇)
          .bool t_body := h
  -- Argument reads.
  have hAr : (fvarVal.withArgs
      [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"b", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons a (.cons b (.cons r .nil)))) ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy) = a :=
    IdentInterp.withArgs_cons_self fvarVal ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy)
      [(⟨"b", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)] a (.cons b (.cons r .nil))
  have hBr : (fvarVal.withArgs
      [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"b", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons a (.cons b (.cons r .nil)))) ⟨"b", ()⟩ (LMonoTy.substTyVars vt allocTy) = b := by
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ba]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"b", ()⟩ (LMonoTy.substTyVars vt allocTy)
      [(⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)] b (.cons r .nil)
  have hRr : (fvarVal.withArgs
      [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"b", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons a (.cons b (.cons r .nil)))) ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy) = r := by
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ra,
        IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_rb]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy)
      [] r .nil
  -- The first conjunct denotes true.
  have hXv : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
         (⟨"b", ()⟩, LMonoTy.substTyVars vt allocTy),
         (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
        (.cons a (.cons b (.cons r .nil))))
      vt .nil
      (.app w₄
        (.app w₅ (.op w₆ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app w₇ (.op w₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.eq w₉ (.read w₁₀ ⟨"r", ()⟩ (some refTy)) (.op w₁₁ ⟨"Ref.null", ()⟩ (some refTy)))))
        (.app w₁₂ (.op w₁₃ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app w₁₄
            (.app w₁₅ (.op w₁₆ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool))))
              (.read w₁₇ ⟨"a", ()⟩ (some allocTy)))
            (.read w₁₈ ⟨"r", ()⟩ (some refTy))))) .bool t_X = true := by
    have hX0 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs
          [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
           (⟨"b", ()⟩, LMonoTy.substTyVars vt allocTy),
           (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
          (.cons a (.cons b (.cons r .nil))))
        vt .nil _ .bool t_X
        = I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
            (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
              (cdec (r = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy))))
            (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
              (I.opInterp "$__heap.Alloc.allocated"
                (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a r)) := by
      rw [denote_app .nil t_and2 t_Q, denote_app .nil .op t_P, denote_op,
          denote_app .nil .op t_eqnull, denote_op,
          denote_eq_cdec .nil t_fvr10 t_null t_eqnull, denote_fvar, denote_op, hRr,
          denote_app .nil .op t_ar, denote_op,
          denote_app .nil t_ar1 t_fvr18, denote_app .nil .op t_fva17, denote_op,
          denote_fvar, denote_fvar, hAr, hRr]
    have e1 : I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
        (cdec (r = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy))) = true :=
      (congrArg (fun x => I.opInterp "Bool.Not"
        (LMonoTy.substTyVars vt (.arrow .bool .bool)) x) hc1).trans (h_not false)
    have e2 : I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
        (I.opInterp "$__heap.Alloc.allocated"
          (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a r) = true :=
      (congrArg (fun x => I.opInterp "Bool.Not"
        (LMonoTy.substTyVars vt (.arrow .bool .bool)) x) hc3).trans (h_not false)
    exact hX0.trans ((congrArg
      (fun x => I.opInterp "Bool.And"
        (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) x
        (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
          (I.opInterp "$__heap.Alloc.allocated"
            (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a r))) e1).trans
      ((congrArg (fun x => I.opInterp "Bool.And"
        (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) true x) e2).trans
        (h_and true true)))
  -- The exactness quantifier denotes true.
  have hQv : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
         (⟨"b", ()⟩, LMonoTy.substTyVars vt allocTy),
         (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
        (.cons a (.cons b (.cons r .nil))))
      vt .nil
      (.quant w₁₉ .all "p" (some refTy) (.bvar w₂₀ 0)
        (.eq w₂₁
          (.app w₂₂
            (.app w₂₃ (.op w₂₄ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool))))
              (.read w₂₅ ⟨"b", ()⟩ (some allocTy)))
            (.bvar w₂₆ 0))
          (.app w₂₇
            (.app w₂₈ (.op w₂₉ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
              (.app w₃₀
                (.app w₃₁ (.op w₃₂ ⟨"$__heap.Alloc.allocated", ()⟩
                  (some (.arrow allocTy (.arrow refTy .bool))))
                  (.read w₃₃ ⟨"a", ()⟩ (some allocTy)))
                (.bvar w₃₄ 0)))
            (.eq w₃₅ (.bvar w₃₆ 0) (.read w₃₇ ⟨"r", ()⟩ (some refTy)))))) .bool t_quant
      = true := by
    apply denote_quant_all_true .nil t_eqq
    intro pv
    apply denote_eq_true _ t_bp t_rhsq t_eqq
    have hl : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs
          [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
           (⟨"b", ()⟩, LMonoTy.substTyVars vt allocTy),
           (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
          (.cons a (.cons b (.cons r .nil))))
        vt (.cons pv .nil) _ .bool t_bp
        = I.opInterp "$__heap.Alloc.allocated"
            (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) b pv := by
      rw [denote_app _ t_bp1 (.bvar rfl), denote_app _ .op t_fvb25, denote_op,
          denote_bvar, denote_fvar, hBr]
      rfl
    have hr : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs
          [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
           (⟨"b", ()⟩, LMonoTy.substTyVars vt allocTy),
           (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
          (.cons a (.cons b (.cons r .nil))))
        vt (.cons pv .nil) _ .bool t_rhsq
        = I.opInterp "Bool.Or" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
            (I.opInterp "$__heap.Alloc.allocated"
              (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a pv)
            (cdec (pv = r)) := by
      rw [denote_app _ t_or1 t_eqpr, denote_app _ .op t_ap, denote_op,
          denote_app _ t_ap1 (.bvar rfl), denote_app _ .op t_fva33, denote_op,
          denote_eq_cdec _ (.bvar rfl) t_fvr37 t_eqpr,
          denote_bvar, denote_bvar, denote_fvar, denote_fvar, hAr, hRr]
      rfl
    rw [hl, hr]
    exact (hval pv).trans ((h_or (I.opInterp "$__heap.Alloc.allocated"
      (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a pv)
      (cdec (pv = r))).symm)
  rw [h']
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp _ vt .nil _ .bool
      (t_and1.app t_quant) = true
  rw [denote_app .nil t_and1 t_quant, denote_app .nil .op t_X, denote_op, hXv, hQv]
  exact h_and true true

/-! ## The factory facts the two marking laws need -/

/-- The factory entries L4–L5 depend on: the checked allocator contract and
    writer, the full checked table read, the two generated unsafe destructors
    with their projection evaluators, the heap-level wrappers, Core's `update`
    entry (whose axioms decide the table reads), and the built-in connectives. -/
structure AllocRelMarkFacts (F : Lambda.Factory CoreLParams) : Prop where
  /-- `$__heap.Alloc.freshFor` is the checked allocator contract. -/
  freshFor_get : ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁
      n₂₂ n₂₃,
    F["$__heap.Alloc.freshFor"]? = some (freshForFn n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃
      n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁ n₂₂ n₂₃)
  /-- `$__heap.Alloc.mark` is the checked table writer. -/
  mark_get : ∃ m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁,
    F["$__heap.Alloc.mark"]? = some (markFn m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁)
  /-- `$__heap.Alloc.allocated` is the full checked table read. -/
  allocatedFull_get : ∃ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅,
    F["$__heap.Alloc.allocated"]?
      = some (allocatedFullFn z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅)
  /-- `$__heap.Alloc.allocatesExactly` is the checked exactness relation. -/
  allocExactly_get : ∃ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀
      w₂₁ w₂₂ w₂₃ w₂₄ w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀ w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇,
    F["$__heap.Alloc.allocatesExactly"]? = some (allocExactlyFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀
      w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀ w₂₁ w₂₂ w₂₃ w₂₄ w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀ w₃₁ w₃₂
      w₃₃ w₃₄ w₃₅ w₃₆ w₃₇)
  /-- `$__heap.markHeap` is the checked heap writer. -/
  markHeap_get : ∃ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃,
    F["$__heap.markHeap"]? = some (markHeapFn k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃)
  /-- `Heap.allocated` is the generated wrapper over the allocation view. -/
  heapAllocated_get : ∃ u₁ u₂ u₃ u₄ u₅ u₆ u₇,
    F["Heap.allocated"]? = some (wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated"
      "Heap..alloc!" ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool u₁ u₂ u₃ u₄ u₅ u₆ u₇)
  /-- `Heap.allocatesExactly` is the generated 3-ary wrapper over the allocation
      views. -/
  heapAllocatesExactly_get : ∃ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁,
    F["Heap.allocatesExactly"]? = some (wrap3Fn "Heap.allocatesExactly"
      "$__heap.Alloc.allocatesExactly" "Heap..alloc!" ⟨"h0", ()⟩ ⟨"h1", ()⟩ ⟨"r", ()⟩
      heapTy refTy allocTy .bool u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁)
  /-- `$__heapAlloc..members!` is the generated unsafe destructor whose evaluator
      projects `$__heap.MkAlloc` spines. -/
  members_get : ∃ (xname : CoreIdent) (battr : Array Strata.DL.Util.FuncAttr)
      (ce : ConcreteEval CoreLParams),
    F["$__heapAlloc..members!"]?
      = some (dtorFnShape "$__heapAlloc..members!" xname allocTy mapRBTy battr ce) ∧
    ∀ (md : CoreExprMetadata) (oty : Option LMonoTy) (m₁ m₂ : CoreExprMetadata)
      (ann : Option LMonoTy) (arg : LExprM CoreLParams),
      ce md oty [.app m₁ (.op m₂ ⟨"$__heap.MkAlloc", ()⟩ ann) arg] = some arg
  /-- `Heap..alloc!` is the generated unsafe destructor whose evaluator projects
      the first argument of `$__heap.MkHeap` spines. -/
  heapAllocDtor_get : ∃ (xname : CoreIdent) (battr : Array Strata.DL.Util.FuncAttr)
      (ce : ConcreteEval CoreLParams),
    F["Heap..alloc!"]? = some (dtorFnShape "Heap..alloc!" xname heapTy allocTy battr ce) ∧
    ∀ (md : CoreExprMetadata) (oty : Option LMonoTy) (m₁ m₂ m₃ : CoreExprMetadata)
      (ann : Option LMonoTy) (arg₁ arg₂ : LExprM CoreLParams),
      ce md oty [.app m₁ (.app m₂ (.op m₃ ⟨"$__heap.MkHeap", ()⟩ ann) arg₁) arg₂] = some arg₁
  /-- `update` is Core's built-in Map write entry (with its two axioms). -/
  update_get : F["update"]? = some mapUpdateFunc.func
  /-- `Bool.Implies` is Core's built-in entry. -/
  boolImplies_get : F["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func
  /-- `Bool.And` is Core's built-in entry. -/
  boolAnd_get : F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func
  /-- `Bool.Not` is Core's built-in entry. -/
  boolNot_get : F["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func
  /-- `Bool.Or` is Core's built-in entry. -/
  boolOr_get : F["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func

/-! ## L4: `Heap.new_allocates_rel` -/

/-- L4's conclusion `Heap.allocated($__heap.markHeap(h, r), r)` at depth 3. -/
def conclNewAllocates (md : CoreExprMetadata) : LExprM CoreLParams :=
  .app md
    (.app md
      (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
      (.app md
        (.app md
          (.op md ⟨"$__heap.markHeap", ()⟩ (some (.arrow heapTy (.arrow refTy heapTy))))
          (.bvar md 2))
        (.bvar md 0)))
    (.bvar md 0)

/-- L4's conclusion typing. -/
theorem conclNewAllocates_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [refTy, tagTyP, heapTy] (conclNewAllocates md) .bool :=
  .app (.app .op (.app (.app .op (.bvar rfl)) (.bvar rfl))) (.bvar rfl)

/-- The law `Heap.new_allocates_rel`, exactly as translated and checked:
    `∀ h t r :: { freshFor(Heap..alloc!(h), t, r) }
       freshFor(Heap..alloc!(h), t, r) ==> Heap.allocated($__heap.markHeap(h, r), r)`. -/
def lawNewAllocatesRel (md : CoreExprMetadata) : LExprM CoreLParams :=
  allocRelLaw md (conclNewAllocates md)

/-- `lawNewAllocatesRel` is a well-typed boolean formula. -/
theorem lawNewAllocatesRel_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawNewAllocatesRel md) .bool :=
  allocRelLaw_ty md (conclNewAllocates_ty md)

/-- L4 holds in every consistent interpretation of any factory with the checked
    allocator entries: marking a fresh reference makes it allocated. -/
theorem newAllocatesRel_valid {F : Lambda.Factory CoreLParams}
    (hF : AllocRelMarkFacts F) (md : CoreExprMetadata) :
    Valid F (lawNewAllocatesRel md) (lawNewAllocatesRel_ty md) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, hff_get⟩ := hF.freshFor_get
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀, m₁₁, hmk_get⟩ := hF.mark_get
  obtain ⟨z₁, z₂, z₃, z₄, z₅, z₆, z₇, z₈, z₉, z₁₀, z₁₁, z₁₂, z₁₃, z₁₄, z₁₅, haf_get⟩ :=
    hF.allocatedFull_get
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, k₁₂, k₁₃, hmh_get⟩ := hF.markHeap_get
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇, hha_get⟩ := hF.heapAllocated_get
  obtain ⟨xm, bam, cem, hmem_get, hmem_ceval⟩ := hF.members_get
  obtain ⟨xd, bad, ced, hhd_get, hhd_ceval⟩ := hF.heapAllocDtor_get
  apply allocRelLaw_valid hF.boolImplies_get md (conclNewAllocates_ty md)
  intro I vt fvarVal hv tv rv hffv
  rw [denote_ffApp I hff_get md vt fvarVal hv tv rv] at hffv
  obtain ⟨hc1, _hc2, hc3⟩ := ffApp_components I hF.boolAnd_get hF.boolNot_get md vt hffv
  have hne_rh : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"h", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have h_ha := interp_wrapFn2 I hne_rh hha_get vt
  have h_mh := interp_markHeap I hmh_get vt
  have h_mk := interp_mark I hmk_get vt
  have h_af := interp_allocatedFull I haf_get vt
  have h_d1 := interp_dtor1_selector I hmem_get hmem_ceval md vt
  have h_d2 := interp_dtor2_selector0 (σ₂ := rowMapTy) I hhd_get hhd_ceval md vt
  have h_and := interp_boolAnd I hF.boolAnd_get md vt
  have h_not := interp_boolNot I hF.boolNot_get md vt
  have hsel : I.opInterp "select"
      (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy .bool)))
      (I.opInterp "update"
        (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
        (I.opInterp "$__heapAlloc..members!"
          (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
          (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
        rv true)
      rv = true :=
    interp_update_select_same I hF.update_get vt refTy .bool
      (I.opInterp "$__heapAlloc..members!"
        (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
        (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
      rv true
  -- Evaluate the conclusion.
  have t_mh1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.op md ⟨"$__heap.markHeap", ()⟩ (some (.arrow heapTy (.arrow refTy heapTy))))
        (.bvar md 2)) (.arrow refTy heapTy) := .app .op (.bvar rfl)
  have t_mh2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.app md
          (.op md ⟨"$__heap.markHeap", ()⟩ (some (.arrow heapTy (.arrow refTy heapTy))))
          (.bvar md 2))
        (.bvar md 0)) heapTy := .app t_mh1 (.bvar rfl)
  have t_c1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP, heapTy]
      (.app md
        (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
        (.app md
          (.app md
            (.op md ⟨"$__heap.markHeap", ()⟩ (some (.arrow heapTy (.arrow refTy heapTy))))
            (.bvar md 2))
          (.bvar md 0))) (.arrow refTy .bool) := .app .op t_mh2
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
      (.cons tv (.cons hv .nil)))
      _ .bool (t_c1.app (.bvar rfl)) = true
  rw [denote_app _ t_c1 (.bvar rfl), denote_app _ .op t_mh2, denote_op,
      denote_app _ t_mh1 (.bvar rfl), denote_app _ .op (.bvar rfl), denote_op,
      denote_bvar, denote_bvar]
  show I.opInterp "Heap.allocated"
      (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy .bool)))
      (I.opInterp "$__heap.markHeap"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy heapTy))) hv rv) rv = true
  rw [h_ha (I.opInterp "$__heap.markHeap"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy heapTy))) hv rv) rv,
      h_mh hv rv,
      h_d2 (I.opInterp "$__heap.Alloc.mark"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy allocTy)))
        (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) rv)
        (I.opInterp "Heap..rows!" (LMonoTy.substTyVars vt (.arrow heapTy rowMapTy)) hv),
      h_mk (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) rv,
      h_af (I.opInterp "$__heap.MkAlloc" (LMonoTy.substTyVars vt (.arrow mapRBTy allocTy))
        (I.opInterp "update"
          (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
          (I.opInterp "$__heapAlloc..members!"
            (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
            (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
          rv true)) rv,
      h_d1 (I.opInterp "update"
        (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
        (I.opInterp "$__heapAlloc..members!"
          (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
          (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
        rv true),
      hsel, hc1, h_not false]
  exact h_and (!false) true

/-! ## L5: `Heap.allocate_exactly_rel` -/

/-- L5's conclusion `Heap.allocatesExactly(h, $__heap.markHeap(h, r), r)` at
    depth 3. -/
def conclAllocateExactly (md : CoreExprMetadata) : LExprM CoreLParams :=
  .app md
    (.app md
      (.app md
        (.op md ⟨"Heap.allocatesExactly", ()⟩
          (some (.arrow heapTy (.arrow heapTy (.arrow refTy .bool)))))
        (.bvar md 2))
      (.app md
        (.app md
          (.op md ⟨"$__heap.markHeap", ()⟩ (some (.arrow heapTy (.arrow refTy heapTy))))
          (.bvar md 2))
        (.bvar md 0)))
    (.bvar md 0)

/-- L5's conclusion typing. -/
theorem conclAllocateExactly_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [refTy, tagTyP, heapTy] (conclAllocateExactly md) .bool :=
  .app (.app (.app .op (.bvar rfl)) (.app (.app .op (.bvar rfl)) (.bvar rfl))) (.bvar rfl)

/-- The law `Heap.allocate_exactly_rel`, exactly as translated and checked:
    `∀ h t r :: { freshFor(Heap..alloc!(h), t, r) }
       freshFor(Heap..alloc!(h), t, r)
         ==> Heap.allocatesExactly(h, $__heap.markHeap(h, r), r)`. -/
def lawAllocateExactlyRel (md : CoreExprMetadata) : LExprM CoreLParams :=
  allocRelLaw md (conclAllocateExactly md)

/-- `lawAllocateExactlyRel` is a well-typed boolean formula. -/
theorem lawAllocateExactlyRel_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawAllocateExactlyRel md) .bool :=
  allocRelLaw_ty md (conclAllocateExactly_ty md)

/-- L5 holds in every consistent interpretation of any factory with the checked
    allocator entries: marking a fresh reference allocates exactly it. -/
theorem allocateExactlyRel_valid {F : Lambda.Factory CoreLParams}
    (hF : AllocRelMarkFacts F) (md : CoreExprMetadata) :
    Valid F (lawAllocateExactlyRel md) (lawAllocateExactlyRel_ty md) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, hff_get⟩ := hF.freshFor_get
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀, m₁₁, hmk_get⟩ := hF.mark_get
  obtain ⟨z₁, z₂, z₃, z₄, z₅, z₆, z₇, z₈, z₉, z₁₀, z₁₁, z₁₂, z₁₃, z₁₄, z₁₅, haf_get⟩ :=
    hF.allocatedFull_get
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀, w₁₁, w₁₂, w₁₃, w₁₄, w₁₅, w₁₆, w₁₇, w₁₈, w₁₉,
    w₂₀, w₂₁, w₂₂, w₂₃, w₂₄, w₂₅, w₂₆, w₂₇, w₂₈, w₂₉, w₃₀, w₃₁, w₃₂, w₃₃, w₃₄, w₃₅, w₃₆, w₃₇,
    hae_get⟩ := hF.allocExactly_get
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, k₁₂, k₁₃, hmh_get⟩ := hF.markHeap_get
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈, u₉, u₁₀, u₁₁, hwex_get⟩ :=
    hF.heapAllocatesExactly_get
  obtain ⟨xm, bam, cem, hmem_get, hmem_ceval⟩ := hF.members_get
  obtain ⟨xd, bad, ced, hhd_get, hhd_ceval⟩ := hF.heapAllocDtor_get
  apply allocRelLaw_valid hF.boolImplies_get md (conclAllocateExactly_ty md)
  intro I vt fvarVal hv tv rv hffv
  rw [denote_ffApp I hff_get md vt fvarVal hv tv rv] at hffv
  obtain ⟨hc1, _hc2, hc3⟩ := ffApp_components I hF.boolAnd_get hF.boolNot_get md vt hffv
  have hne_h1h0 : (⟨"h1", ()⟩ : CoreIdent) ≠ ⟨"h0", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hne_rh0 : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"h0", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hne_rh1 : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"h1", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have h_w3 := interp_wrap3 I hne_h1h0 hne_rh0 hne_rh1 hwex_get vt
  have h_mh := interp_markHeap I hmh_get vt
  have h_mk := interp_mark I hmk_get vt
  have h_af := interp_allocatedFull I haf_get vt
  have h_d1 := interp_dtor1_selector I hmem_get hmem_ceval md vt
  have h_d2 := interp_dtor2_selector0 (σ₂ := rowMapTy) I hhd_get hhd_ceval md vt
  have h_and := interp_boolAnd I hF.boolAnd_get md vt
  have h_not := interp_boolNot I hF.boolNot_get md vt
  -- The post-view and its table read.
  have hval : ∀ p : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy),
      I.opInterp "$__heap.Alloc.allocated"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
        (I.opInterp "$__heap.MkAlloc" (LMonoTy.substTyVars vt (.arrow mapRBTy allocTy))
          (I.opInterp "update"
            (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
            (I.opInterp "$__heapAlloc..members!"
              (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
              (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
            rv true))
        p
        = (I.opInterp "$__heap.Alloc.allocated"
            (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
            (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) p
           || cdec (p = rv)) := by
    intro pv
    have hmB : I.opInterp "$__heapAlloc..members!"
        (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
        (I.opInterp "$__heap.MkAlloc" (LMonoTy.substTyVars vt (.arrow mapRBTy allocTy))
          (I.opInterp "update"
            (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
            (I.opInterp "$__heapAlloc..members!"
              (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
              (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
            rv true))
        = I.opInterp "update"
            (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
            (I.opInterp "$__heapAlloc..members!"
              (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
              (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
            rv true :=
      h_d1 (I.opInterp "update"
        (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
        (I.opInterp "$__heapAlloc..members!"
          (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
          (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
        rv true)
    rcases (Bool.eq_false_or_eq_true (cdec (pv = rv))).symm with hpd | hpd
    · -- Another key: the write preserves the read.
      have hne : pv ≠ rv := fun he => by
        rw [cdec_true he] at hpd
        exact Bool.noConfusion hpd
      have hselo : I.opInterp "select"
          (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy .bool)))
          (I.opInterp "update"
            (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
            (I.opInterp "$__heapAlloc..members!"
              (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
              (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
            rv true)
          pv
          = I.opInterp "select"
              (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy .bool)))
              (I.opInterp "$__heapAlloc..members!"
                (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
                (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy))
                  hv))
              pv :=
        interp_update_select_other I hF.update_get vt refTy .bool
          (I.opInterp "$__heapAlloc..members!"
            (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
            (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
          rv pv true hne
      refine (h_af _ pv).trans ?_
      refine (congrArg (fun x => I.opInterp "Bool.And"
        (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
        (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
          (cdec (pv = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy))))
        (I.opInterp "select"
          (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy .bool))) x pv)) hmB).trans ?_
      refine (congrArg (fun x => I.opInterp "Bool.And"
        (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
        (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
          (cdec (pv = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)))) x) hselo).trans ?_
      refine ((h_af _ pv).symm).trans ?_
      exact (Bool.or_false _).symm.trans (congrArg
        (fun x => (I.opInterp "$__heap.Alloc.allocated"
          (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
          (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv)
          pv || x)) hpd.symm)
    · -- The written key: both sides are true.
      have hpr : pv = rv := of_cdec_true hpd
      subst hpr
      have hsel : I.opInterp "select"
          (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy .bool)))
          (I.opInterp "update"
            (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
            (I.opInterp "$__heapAlloc..members!"
              (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
              (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
            pv true)
          pv = true :=
        interp_update_select_same I hF.update_get vt refTy .bool
          (I.opInterp "$__heapAlloc..members!"
            (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
            (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
          pv true
      have hLHS : I.opInterp "$__heap.Alloc.allocated"
          (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
          (I.opInterp "$__heap.MkAlloc" (LMonoTy.substTyVars vt (.arrow mapRBTy allocTy))
            (I.opInterp "update"
              (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
              (I.opInterp "$__heapAlloc..members!"
                (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
                (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy))
                  hv))
              pv true))
          pv = true := by
        refine (h_af _ pv).trans ?_
        refine (congrArg (fun x => I.opInterp "Bool.And"
          (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
            (cdec (pv = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy))))
          (I.opInterp "select"
            (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy .bool))) x pv)) hmB).trans ?_
        refine (congrArg (fun x => I.opInterp "Bool.And"
          (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
            (cdec (pv = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)))) x) hsel).trans ?_
        refine (congrArg (fun x => I.opInterp "Bool.And"
          (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) x) true)
          hc1).trans ?_
        refine (congrArg (fun x => I.opInterp "Bool.And"
          (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) x true)
          (h_not false)).trans ?_
        exact h_and true true
      have hRHS : (I.opInterp "$__heap.Alloc.allocated"
          (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
          (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) pv
          || cdec (pv = pv)) = true := by
        rw [cdec_true rfl]
        exact Bool.or_true _
      exact hLHS.trans hRHS.symm
  -- Evaluate the conclusion.
  have t_mh1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.op md ⟨"$__heap.markHeap", ()⟩ (some (.arrow heapTy (.arrow refTy heapTy))))
        (.bvar md 2)) (.arrow refTy heapTy) := .app .op (.bvar rfl)
  have t_mh2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.app md
          (.op md ⟨"$__heap.markHeap", ()⟩ (some (.arrow heapTy (.arrow refTy heapTy))))
          (.bvar md 2))
        (.bvar md 0)) heapTy := .app t_mh1 (.bvar rfl)
  have t_w1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP, heapTy]
      (.app md
        (.op md ⟨"Heap.allocatesExactly", ()⟩
          (some (.arrow heapTy (.arrow heapTy (.arrow refTy .bool)))))
        (.bvar md 2)) (.arrow heapTy (.arrow refTy .bool)) := .app .op (.bvar rfl)
  have t_w2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP, heapTy]
      (.app md
        (.app md
          (.op md ⟨"Heap.allocatesExactly", ()⟩
            (some (.arrow heapTy (.arrow heapTy (.arrow refTy .bool)))))
          (.bvar md 2))
        (.app md
          (.app md
            (.op md ⟨"$__heap.markHeap", ()⟩ (some (.arrow heapTy (.arrow refTy heapTy))))
            (.bvar md 2))
          (.bvar md 0))) (.arrow refTy .bool) := .app t_w1 t_mh2
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
      (.cons tv (.cons hv .nil)))
      _ .bool (t_w2.app (.bvar rfl)) = true
  rw [denote_app _ t_w2 (.bvar rfl), denote_app _ t_w1 t_mh2,
      denote_app _ .op (.bvar rfl), denote_op,
      denote_app _ t_mh1 (.bvar rfl), denote_app _ .op (.bvar rfl), denote_op,
      denote_bvar, denote_bvar]
  show I.opInterp "Heap.allocatesExactly"
      (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow refTy .bool)))) hv
      (I.opInterp "$__heap.markHeap"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy heapTy))) hv rv) rv = true
  rw [h_w3 hv (I.opInterp "$__heap.markHeap"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy heapTy))) hv rv) rv,
      h_mh hv rv,
      h_d2 (I.opInterp "$__heap.Alloc.mark"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy allocTy)))
        (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) rv)
        (I.opInterp "Heap..rows!" (LMonoTy.substTyVars vt (.arrow heapTy rowMapTy)) hv),
      h_mk (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) rv]
  exact interp_allocExactly_true I hae_get hF.boolAnd_get hF.boolNot_get hF.boolOr_get md vt
    (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv)
    (I.opInterp "$__heap.MkAlloc" (LMonoTy.substTyVars vt (.arrow mapRBTy allocTy))
      (I.opInterp "update"
        (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
        (I.opInterp "$__heapAlloc..members!"
          (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy))
          (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv))
        rv true))
    rv hc1 hc3 hval

/- Axiom audits: the proofs use only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). Names are module-mangled because `Valid`
is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelMark.0.Core.Heap.Proofs.DirectLaws.newAllocatesRel_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newAllocatesRel_valid

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelMark.0.Core.Heap.Proofs.DirectLaws.allocateExactlyRel_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allocateExactlyRel_valid

end Core.Heap.Proofs.DirectLaws
