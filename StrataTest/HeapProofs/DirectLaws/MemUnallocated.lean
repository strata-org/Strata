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

/-! # Direct heap laws: `Locs.mem_unallocated`

The documented heap law

  `forall h : Heap, o : Ref, k : FieldId ::
     Locs.mem(Locs.unallocated(h), o, k) == !Heap.allocated(h, o)`

proved against the denotational semantics for any factory with the generated
heap entries (Map-tables prelude). `LocsMemUnallocatedFacts F` pins the entries
the law depends on: `Locs.mem` and the `Locs..bits!` destructor (shared with
`Locs.mem_none`), the wrapper `Locs.unallocated(h) := $__heap.Alloc.unallocated(Heap..alloc!(h))`,
the wrapper `Heap.allocated(h,r) := $__heap.Alloc.allocated(Heap..alloc!(h),r)`,
and the generated
`$__heap.Alloc.unallocated(a) := $__heap.mkFootprint(λ o k. !$__heap.Alloc.allocated(a, o))`.

The proof needs no interpretation facts about `Bool.Not`, `Bool.And`, the Map
evaluators or the `$__heapAlloc` destructor: both law sides funnel through the
same `$__heap.Alloc.allocated(Heap..alloc!(h), o)` and `Bool.Not` applications,
so after the body pins and the `Locs..bits!` selector law the two denotations
are syntactically equal.

STATEMENT CONVENTION (every law module in `DirectLaws` follows it):
the theorem subject is the requested axiom's text verbatim through translator and
type checker — triggers included, no stripping, no paraphrase; the checker pins
the trigger-collection operator `TriggerGroup.addTrigger` at the `bool` instance. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The generated `$__heap.Alloc.unallocated`, as a literal -/

/-- The body of the generated `$__heap.Alloc.unallocated`:
    `$__heap.mkFootprint(λ o. λ k. !$__heap.Alloc.allocated(a, o))`. -/
def allocUnallocBody (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ : CoreExprMetadata) :
    LExprM CoreLParams :=
  .app w₁
    (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
    (.abs w₃ "o" (some refTy)
      (.abs w₄ "k" (some fieldIdTy)
        (.app w₅
          (.op w₆ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app w₇
            (.app w₈
              (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩
                (some (.arrow allocTy (.arrow refTy .bool))))
              (.read w₁₀ ⟨"a", ()⟩ (some allocTy)))
            (.bvar w₁₁ 1)))))

/-- The generated `$__heap.Alloc.unallocated` factory entry. -/
def allocUnallocFn (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ : CoreExprMetadata) :
    LFunc CoreLParams :=
  LFuncG.mk ⟨"$__heap.Alloc.unallocated", ()⟩ [] false false [(⟨"a", ()⟩, allocTy)] locsTy
    (some (allocUnallocBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁))

/-! ## The factory facts the law needs -/

/-- The factory entries `Locs.mem_unallocated` depends on, each as the literal
    generated definition with every piece of expression metadata existentially
    quantified. -/
structure LocsMemUnallocatedFacts (F : Factory CoreLParams) : Prop where
  /-- `Locs.mem` is the generated membership function, for some metadata. -/
  mem_get : ∃ m₁ m₂ m₃ m₄ m₅ m₆ m₇,
    F["Locs.mem"]? = some (memFn m₁ m₂ m₃ m₄ m₅ m₆ m₇)
  /-- `Locs..bits!` is a destructor for `$__heap.mkFootprint` (see
      `LocsMemNoneFacts.bits_get`). -/
  bits_get : ∃ (xname : CoreIdent) (battr : Array Strata.DL.Util.FuncAttr)
      (ce : ConcreteEval CoreLParams),
    F["Locs..bits!"]? = some (bitsFnShape xname battr ce) ∧
    ∀ (md : CoreExprMetadata) (oty : Option LMonoTy) (m₁ m₂ : CoreExprMetadata)
      (ann : Option LMonoTy) (arg : LExprM CoreLParams),
      ce md oty [.app m₁ (.op m₂ ⟨"$__heap.mkFootprint", ()⟩ ann) arg] = some arg
  /-- `Locs.unallocated` is the generated wrapper
      `Locs.unallocated(h) := $__heap.Alloc.unallocated(Heap..alloc!(h))`. -/
  locsUnalloc_get : ∃ u₁ u₂ u₃ u₄ u₅,
    F["Locs.unallocated"]? = some (wrapFn1 "Locs.unallocated" "$__heap.Alloc.unallocated"
      "Heap..alloc!" ⟨"h", ()⟩ heapTy allocTy locsTy u₁ u₂ u₃ u₄ u₅)
  /-- `Heap.allocated` is the generated wrapper
      `Heap.allocated(h, r) := $__heap.Alloc.allocated(Heap..alloc!(h), r)`. -/
  heapAllocated_get : ∃ u₁ u₂ u₃ u₄ u₅ u₆ u₇,
    F["Heap.allocated"]? = some (wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated"
      "Heap..alloc!" ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool u₁ u₂ u₃ u₄ u₅ u₆ u₇)
  /-- `$__heap.Alloc.unallocated` is the generated footprint of unallocated
      locations, for some metadata. -/
  allocUnalloc_get : ∃ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁,
    F["$__heap.Alloc.unallocated"]? =
      some (allocUnallocFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁)

/-! ## The law -/

/-- The documented law `Locs.mem_unallocated`, exactly as the heap API's `#strata`
    block translates and the type checker annotates it:
    `∀ h : Heap. ∀ o : Ref. ∀ k : FieldId.
       { Locs.mem(Locs.unallocated(h), o, k) }
       Locs.mem(Locs.unallocated(h), o, k) == !Heap.allocated(h, o)`,
    with the inner quantifier's trigger built from `Triggers.addGroup`,
    `TriggerGroup.addTrigger` (at `bool`), `TriggerGroup.empty` and `Triggers.empty`,
    and the outer quantifiers carrying the no-trigger placeholder `bvar 0`.
    Expression metadata is a parameter: the semantics never reads it. -/
def lawMemUnallocated (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "h" (some heapTy) (.bvar md 0)
    (.quant md .all "o" (some refTy) (.bvar md 0)
      (.quant md .all "k" (some fieldIdTy)
        -- trigger: Triggers.addGroup (TriggerGroup.addTrigger
        --   (Locs.mem (Locs.unallocated h) o k) TriggerGroup.empty) Triggers.empty
        (.app md
          (.app md
            (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
            (.app md
              (.app md
                (.op md ⟨"TriggerGroup.addTrigger", ()⟩ (some (.arrow .bool (.arrow tgTy tgTy))))
                (.app md
                  (.app md
                    (.app md
                      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                      (.app md
                        (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy)))
                        (.bvar md 2)))
                    (.bvar md 1))
                  (.bvar md 0)))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        -- body: Locs.mem(Locs.unallocated(h), o, k) == !Heap.allocated(h, o)
        (.eq md
          (.app md
            (.app md
              (.app md
                (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                (.app md
                  (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy)))
                  (.bvar md 2)))
              (.bvar md 1))
            (.bvar md 0))
          (.app md
            (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.app md
              (.app md
                (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
                (.bvar md 2))
              (.bvar md 1))))))

/-- `lawMemUnallocated` is a well-typed boolean formula. -/
theorem lawMemUnallocated_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawMemUnallocated md) .bool :=
  .quant (.bvar rfl)
    (.quant (.bvar rfl)
      (.quant
        (.app
          (.app .op
            (.app
              (.app .op
                (.app (.app (.app .op (.app .op (.bvar rfl))) (.bvar rfl)) (.bvar rfl)))
              .op))
          .op)
        (.eq
          (.app (.app (.app .op (.app .op (.bvar rfl))) (.bvar rfl)) (.bvar rfl))
          (.app .op (.app (.app .op (.bvar rfl)) (.bvar rfl))))))

/-! ## The law is valid -/

/-- `Locs.mem_unallocated` holds in every consistent interpretation of any factory
    with the generated heap entries: membership in the unallocated footprint is
    exactly non-allocation. -/
theorem locsMemUnallocated_valid {F : Factory CoreLParams}
    (hF : LocsMemUnallocatedFacts F) (md : CoreExprMetadata) :
    Valid F (lawMemUnallocated md) (lawMemUnallocated_ty md) := by
  intro I vt fvarVal
  -- Destructure the factory facts.
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, hmem_get⟩ := hF.mem_get
  obtain ⟨xname, battr, ce, hbits_get, hceval⟩ := hF.bits_get
  obtain ⟨u₁, u₂, u₃, u₄, u₅, hlu_get⟩ := hF.locsUnalloc_get
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇, hha_get⟩ := hF.heapAllocated_get
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀, w₁₁, hau_get⟩ := hF.allocUnalloc_get
  -- Shared pins.
  have h_mem_eq := interp_mem I hmem_get vt
  have h_sel_eq := interp_bits_selector I hbits_get hceval md vt
  have h_lu := interp_wrapFn1 I hlu_get vt
  have hne_rh : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"h", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have h_ha := interp_wrapFn2 I hne_rh hha_get vt
  -- Pin the `$__heap.Alloc.unallocated` body: it denotes the footprint of
  -- non-allocated locations.
  have t_fva : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.read w₁₀ ⟨"a", ()⟩ (some allocTy)) allocTy := .read (fun _ hc => by simp at hc)
  have t_alop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩ (some (.arrow allocTy (.arrow refTy .bool))))
      (.arrow allocTy (.arrow refTy .bool)) := .op
  have t_a1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₈ (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩
        (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₀ ⟨"a", ()⟩ (some allocTy)))
      (.arrow refTy .bool) := .app t_alop t_fva
  have t_a2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₇ (.app w₈ (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩
        (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₀ ⟨"a", ()⟩ (some allocTy)))
        (.bvar w₁₁ 1)) .bool := .app t_a1 (.bvar rfl)
  have t_not : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₅ (.op w₆ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app w₇ (.app w₈ (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩
          (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₀ ⟨"a", ()⟩ (some allocTy)))
          (.bvar w₁₁ 1))) .bool := .app .op t_a2
  have t_absk : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.op w₆ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app w₇ (.app w₈ (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩
            (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₀ ⟨"a", ()⟩ (some allocTy)))
            (.bvar w₁₁ 1)))) (.arrow fieldIdTy .bool) := .abs t_not
  have t_abso : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.op w₆ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app w₇ (.app w₈ (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩
            (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₀ ⟨"a", ()⟩ (some allocTy)))
            (.bvar w₁₁ 1))))) (.arrow refTy (.arrow fieldIdTy .bool)) := .abs t_absk
  have t_auBody : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.app w₅ (.op w₆ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.app w₇ (.app w₈ (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₀ ⟨"a", ()⟩ (some allocTy)))
              (.bvar w₁₁ 1)))))) locsTy := .app .op t_abso
  have hau_mem : "$__heap.Alloc.unallocated" ∈ F := FactoryG.getElem?_some_implies_mem hau_get
  have hau_elem : F["$__heap.Alloc.unallocated"]'hau_mem
      = allocUnallocFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ :=
    FactoryG.getElem?_some_getElem hau_get
  have h_au_ic := I.interpConsistent.1 "$__heap.Alloc.unallocated" hau_mem
    (allocUnallocBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁) (by rw [hau_elem]; rfl)
  rw [hau_elem] at h_au_ic
  unfold LFuncG.InterpConsistentBody at h_au_ic
  have h_au : ∀ a : SortDenote I.tcInterp (LMonoTy.substTyVars vt allocTy),
      I.opInterp "$__heap.Alloc.unallocated" (LMonoTy.substTyVars vt (.arrow allocTy locsTy)) a
        = I.opInterp "$__heap.mkFootprint" (LMonoTy.substTyVars vt (.arrow bitsTy locsTy))
            (fun ov _kv => I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
              (I.opInterp "$__heap.Alloc.allocated"
                (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a ov)) := by
    intro a
    have h := h_au_ic vt fvarVal t_auBody (.cons a .nil)
    have h' : I.opInterp "$__heap.Alloc.unallocated"
        (LMonoTy.substTyVars vt (.arrow allocTy locsTy)) a
        = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy)] (.cons a .nil))
            vt .nil
            (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
              (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
                (.app w₅ (.op w₆ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
                  (.app w₇ (.app w₈ (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩
                    (some (.arrow allocTy (.arrow refTy .bool))))
                    (.read w₁₀ ⟨"a", ()⟩ (some allocTy)))
                    (.bvar w₁₁ 1))))))
            locsTy t_auBody := h
    rw [h', denote_app .nil .op t_abso, denote_op]
    have habs : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy)] (.cons a .nil))
        vt .nil
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.app w₅ (.op w₆ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.app w₇ (.app w₈ (.op w₉ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₀ ⟨"a", ()⟩ (some allocTy)))
              (.bvar w₁₁ 1)))))
        (.arrow refTy (.arrow fieldIdTy .bool)) t_abso
        = (fun ov _kv => I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
            (I.opInterp "$__heap.Alloc.allocated"
              (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a ov)) := by
      rw [denote_abs .nil t_absk t_abso]
      funext ov
      rw [denote_abs (.cons ov .nil) t_not t_absk]
      funext kv
      rw [denote_app _ .op t_a2, denote_app _ t_a1 (.bvar rfl), denote_app _ t_alop t_fva,
          denote_op, denote_op, denote_bvar, denote_fvar]
      show I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
          (I.opInterp "$__heap.Alloc.allocated"
            (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
            ((fvarVal.withArgs [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy)] (.cons a .nil))
              ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy)) ov)
          = I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
              (I.opInterp "$__heap.Alloc.allocated"
                (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a ov)
      rw [IdentInterp.withArgs_cons_self fvarVal ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy)
        [] a .nil]
    rw [habs]
  -- Typing of the law components in the triple-binder context.
  have t_luop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      heapTy]
      (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy)))
      (.arrow heapTy locsTy) := .op
  have t_lu_call : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy,
      refTy, heapTy]
      (.app md (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy))) (.bvar md 2))
      locsTy := .app t_luop (.bvar rfl)
  have t_memop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      heapTy]
      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.arrow locsTy bitsTy) := .op
  have t_m1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      heapTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy))) (.bvar md 2)))
      bitsTy := .app t_memop t_lu_call
  have t_m2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      heapTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy))) (.bvar md 2)))
        (.bvar md 1)) (.arrow fieldIdTy .bool) := .app t_m1 (.bvar rfl)
  have t_lhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      heapTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy))) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool := .app t_m2 (.bvar rfl)
  have t_haop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      heapTy]
      (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
      (.arrow heapTy (.arrow refTy .bool)) := .op
  have t_h1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      heapTy]
      (.app md (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
        (.bvar md 2)) (.arrow refTy .bool) := .app t_haop (.bvar rfl)
  have t_h2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      heapTy]
      (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
        (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 2)) (.bvar md 1))
      .bool := .app t_h1 (.bvar rfl)
  have t_rhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      heapTy]
      (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
          (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 2)) (.bvar md 1)))
      .bool := .app .op t_h2
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      heapTy]
      (.eq md
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.app md (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy))) (.bvar md 2)))
          (.bvar md 1)) (.bvar md 0))
        (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
            (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 2)) (.bvar md 1))))
      .bool := .eq t_lhs t_rhs
  have t_trigger : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy,
      refTy, heapTy]
      (.app md
        (.app md
          (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
          (.app md
            (.app md
              (.op md ⟨"TriggerGroup.addTrigger", ()⟩ (some (.arrow .bool (.arrow tgTy tgTy))))
              (.app md
                (.app md
                  (.app md
                    (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                    (.app md
                      (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy)))
                      (.bvar md 2)))
                  (.bvar md 1))
                (.bvar md 0)))
            (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
        (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
      trsTy :=
    .app
      (.app .op
        (.app
          (.app .op
            (.app (.app (.app .op (.app .op (.bvar rfl))) (.bvar rfl)) (.bvar rfl)))
          .op))
      .op
  have t_inner_k : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, heapTy]
      (.quant md .all "k" (some fieldIdTy)
        (.app md
          (.app md
            (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
            (.app md
              (.app md
                (.op md ⟨"TriggerGroup.addTrigger", ()⟩ (some (.arrow .bool (.arrow tgTy tgTy))))
                (.app md
                  (.app md
                    (.app md
                      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                      (.app md
                        (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy)))
                        (.bvar md 2)))
                    (.bvar md 1))
                  (.bvar md 0)))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        (.eq md
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.app md (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy)))
              (.bvar md 2)))
            (.bvar md 1)) (.bvar md 0))
          (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
              (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 2)) (.bvar md 1)))))
      .bool := .quant t_trigger t_body
  -- Unfold the law and evaluate.
  unfold lawMemUnallocated
  apply denote_quant_all_true .nil (.quant (.bvar rfl) t_inner_k)
  intro hv
  apply denote_quant_all_true (.cons hv .nil) t_inner_k
  intro ov
  apply denote_quant_all_true (.cons ov (.cons hv .nil)) t_body
  intro kv
  -- Both sides denote !$__heap.Alloc.allocated(Heap..alloc!(h), o).
  have h_lhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons hv .nil)))
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.op md ⟨"Locs.unallocated", ()⟩ (some (.arrow heapTy locsTy))) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool t_lhs
      = I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
          (I.opInterp "$__heap.Alloc.allocated"
            (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
            (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv)
            ov) := by
    rw [denote_app _ t_m2 (.bvar rfl), denote_app _ t_m1 (.bvar rfl),
        denote_app _ t_memop t_lu_call, denote_app _ t_luop (.bvar rfl),
        denote_op, denote_op, denote_bvar, denote_bvar, denote_bvar]
    show I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
        (I.opInterp "Locs.unallocated" (LMonoTy.substTyVars vt (.arrow heapTy locsTy)) hv)
        ov kv = _
    rw [h_mem_eq, h_lu hv,
        h_au (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv)]
    exact h_sel_eq _ ov kv
  have h_rhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons hv .nil)))
      (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
          (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 2)) (.bvar md 1)))
      .bool t_rhs
      = I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
          (I.opInterp "$__heap.Alloc.allocated"
            (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
            (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv)
            ov) := by
    rw [denote_app _ .op t_h2, denote_app _ t_h1 (.bvar rfl), denote_app _ t_haop (.bvar rfl),
        denote_op, denote_op, denote_bvar, denote_bvar]
    show I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
        (I.opInterp "Heap.allocated"
          (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy .bool))) hv ov) = _
    rw [h_ha hv ov]
  exact denote_eq_true _ t_lhs t_rhs t_body (h_lhs_val.trans h_rhs_val.symm)

/- Axiom audit: the proof uses only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The name is module-mangled because `Valid`
is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemUnallocated.0.Core.Heap.Proofs.DirectLaws.locsMemUnallocated_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemUnallocated_valid

end Core.Heap.Proofs.DirectLaws
