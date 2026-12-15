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

/-! # Direct heap laws: `Locs.mem_unallocatedAt`

The documented heap law

  `forall h : Heap, j : FieldId, o : Ref, k : FieldId ::
     Locs.mem(Locs.unallocatedAt(h, j), o, k) == (!Heap.allocated(h, o) && k == j)`

proved against the denotational semantics for any factory with the generated
heap entries (Map-tables prelude). `LocsMemUnallocatedAtFacts F` pins `Locs.mem`
and `Locs..bits!` (shared with the other membership laws), the wrappers
`Locs.unallocatedAt(h,k) := $__heap.Alloc.unallocatedAt(Heap..alloc!(h),k)` and
`Heap.allocated(h,r) := $__heap.Alloc.allocated(Heap..alloc!(h),r)`, and the
generated `$__heap.Alloc.unallocatedAt(a,j) :=
$__heap.mkFootprint(λ o k. !$__heap.Alloc.allocated(a, o) && k == j)`.

As in `Locs.mem_unallocated`, no interpretation facts about `Bool.Not`,
`Bool.And` or the Map evaluators are needed: both law sides funnel through the
same `Bool.And`/`Bool.Not`/`$__heap.Alloc.allocated` applications. The one new
ingredient is that the generated body's `k == j` and the law's `k == j` are
*different* equality expressions (a bound/free-variable pair vs. two bound
variables) with the same operand values; their denotations are identified by a
classical case split through `denote_eq_true`/`denote_eq_false`.

STATEMENT CONVENTION (every law module in `DirectLaws` follows it):
the theorem subject is the requested axiom's text verbatim through translator and
type checker — triggers included, no stripping, no paraphrase; the checker pins
the trigger-collection operator `TriggerGroup.addTrigger` at the `bool` instance. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The generated `$__heap.Alloc.unallocatedAt`, as a literal -/

/-- The body of the generated `$__heap.Alloc.unallocatedAt`:
    `$__heap.mkFootprint(λ o. λ k. !$__heap.Alloc.allocated(a, o) && k == j)`. -/
def allocUnallocAtBody
    (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ : CoreExprMetadata) :
    LExprM CoreLParams :=
  .app w₁
    (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
    (.abs w₃ "o" (some refTy)
      (.abs w₄ "k" (some fieldIdTy)
        (.app w₅
          (.app w₆
            (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₈
              (.op w₉ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
              (.app w₁₀
                (.app w₁₁
                  (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
                    (some (.arrow allocTy (.arrow refTy .bool))))
                  (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
                (.bvar w₁₄ 1))))
          (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy))))))

/-- The generated `$__heap.Alloc.unallocatedAt` factory entry. -/
def allocUnallocAtFn
    (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ : CoreExprMetadata) :
    LFunc CoreLParams :=
  LFuncG.mk ⟨"$__heap.Alloc.unallocatedAt", ()⟩ [] false false
    [(⟨"a", ()⟩, allocTy), (⟨"j", ()⟩, fieldIdTy)] locsTy
    (some (allocUnallocAtBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇))

/-! ## The factory facts the law needs -/

/-- The factory entries `Locs.mem_unallocatedAt` depends on, each as the literal
    generated definition with every piece of expression metadata existentially
    quantified. -/
structure LocsMemUnallocatedAtFacts (F : Factory CoreLParams) : Prop where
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
  /-- `Locs.unallocatedAt` is the generated wrapper
      `Locs.unallocatedAt(h, k) := $__heap.Alloc.unallocatedAt(Heap..alloc!(h), k)`. -/
  locsUnallocAt_get : ∃ u₁ u₂ u₃ u₄ u₅ u₆ u₇,
    F["Locs.unallocatedAt"]? = some (wrapFn2 "Locs.unallocatedAt"
      "$__heap.Alloc.unallocatedAt" "Heap..alloc!" ⟨"h", ()⟩ ⟨"k", ()⟩
      heapTy fieldIdTy allocTy locsTy u₁ u₂ u₃ u₄ u₅ u₆ u₇)
  /-- `Heap.allocated` is the generated wrapper
      `Heap.allocated(h, r) := $__heap.Alloc.allocated(Heap..alloc!(h), r)`. -/
  heapAllocated_get : ∃ u₁ u₂ u₃ u₄ u₅ u₆ u₇,
    F["Heap.allocated"]? = some (wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated"
      "Heap..alloc!" ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool u₁ u₂ u₃ u₄ u₅ u₆ u₇)
  /-- `$__heap.Alloc.unallocatedAt` is the generated footprint of locations
      unallocated at a field, for some metadata. -/
  allocUnallocAt_get : ∃ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇,
    F["$__heap.Alloc.unallocatedAt"]? =
      some (allocUnallocAtFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇)

/-! ## The law -/

/-- The documented law `Locs.mem_unallocatedAt`, exactly as the heap API's
    `#strata` block translates and the type checker annotates it:
    `∀ h : Heap. ∀ j : FieldId. ∀ o : Ref. ∀ k : FieldId.
       { Locs.mem(Locs.unallocatedAt(h, j), o, k) }
       Locs.mem(Locs.unallocatedAt(h, j), o, k) == (!Heap.allocated(h, o) && k == j)`,
    with the inner quantifier's trigger built from `Triggers.addGroup`,
    `TriggerGroup.addTrigger` (at `bool`), `TriggerGroup.empty` and `Triggers.empty`,
    and the outer quantifiers carrying the no-trigger placeholder `bvar 0`.
    Expression metadata is a parameter: the semantics never reads it. -/
def lawMemUnallocatedAt (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "h" (some heapTy) (.bvar md 0)
    (.quant md .all "j" (some fieldIdTy) (.bvar md 0)
      (.quant md .all "o" (some refTy) (.bvar md 0)
        (.quant md .all "k" (some fieldIdTy)
          -- trigger: Triggers.addGroup (TriggerGroup.addTrigger
          --   (Locs.mem (Locs.unallocatedAt h j) o k) TriggerGroup.empty) Triggers.empty
          (.app md
            (.app md
              (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
              (.app md
                (.app md
                  (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                    (some (.arrow .bool (.arrow tgTy tgTy))))
                  (.app md
                    (.app md
                      (.app md
                        (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                        (.app md
                          (.app md
                            (.op md ⟨"Locs.unallocatedAt", ()⟩
                              (some (.arrow heapTy (.arrow fieldIdTy locsTy))))
                            (.bvar md 3))
                          (.bvar md 2)))
                      (.bvar md 1))
                    (.bvar md 0)))
                (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
            (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
          -- body: Locs.mem(Locs.unallocatedAt(h, j), o, k)
          --         == (!Heap.allocated(h, o) && k == j)
          (.eq md
            (.app md
              (.app md
                (.app md
                  (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                  (.app md
                    (.app md
                      (.op md ⟨"Locs.unallocatedAt", ()⟩
                        (some (.arrow heapTy (.arrow fieldIdTy locsTy))))
                      (.bvar md 3))
                    (.bvar md 2)))
                (.bvar md 1))
              (.bvar md 0))
            (.app md
              (.app md
                (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
                (.app md
                  (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
                  (.app md
                    (.app md
                      (.op md ⟨"Heap.allocated", ()⟩
                        (some (.arrow heapTy (.arrow refTy .bool))))
                      (.bvar md 3))
                    (.bvar md 1))))
              (.eq md (.bvar md 0) (.bvar md 2)))))))

/-- `lawMemUnallocatedAt` is a well-typed boolean formula. -/
theorem lawMemUnallocatedAt_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawMemUnallocatedAt md) .bool :=
  .quant (.bvar rfl)
    (.quant (.bvar rfl)
      (.quant (.bvar rfl)
        (.quant
          (.app
            (.app .op
              (.app
                (.app .op
                  (.app
                    (.app (.app .op (.app (.app .op (.bvar rfl)) (.bvar rfl)))
                      (.bvar rfl))
                    (.bvar rfl)))
                .op))
            .op)
          (.eq
            (.app
              (.app (.app .op (.app (.app .op (.bvar rfl)) (.bvar rfl))) (.bvar rfl))
              (.bvar rfl))
            (.app (.app .op (.app .op (.app (.app .op (.bvar rfl)) (.bvar rfl))))
              (.eq (.bvar rfl) (.bvar rfl)))))))

/-! ## The law is valid -/

/-- `Locs.mem_unallocatedAt` holds in every consistent interpretation of any factory
    with the generated heap entries: membership in the per-field unallocated
    footprint is non-allocation at exactly that field. -/
theorem locsMemUnallocatedAt_valid {F : Factory CoreLParams}
    (hF : LocsMemUnallocatedAtFacts F) (md : CoreExprMetadata) :
    Valid F (lawMemUnallocatedAt md) (lawMemUnallocatedAt_ty md) := by
  intro I vt fvarVal
  -- Destructure the factory facts.
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, hmem_get⟩ := hF.mem_get
  obtain ⟨xname, battr, ce, hbits_get, hceval⟩ := hF.bits_get
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇, hluAt_get⟩ := hF.locsUnallocAt_get
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇, hha_get⟩ := hF.heapAllocated_get
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀, w₁₁, w₁₂, w₁₃, w₁₄, w₁₅, w₁₆, w₁₇,
    hau_get⟩ := hF.allocUnallocAt_get
  -- Shared pins.
  have h_mem_eq := interp_mem I hmem_get vt
  have h_sel_eq := interp_bits_selector I hbits_get hceval md vt
  have hne_kh : (⟨"k", ()⟩ : CoreIdent) ≠ ⟨"h", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have h_luAt := interp_wrapFn2 I hne_kh hluAt_get vt
  have hne_rh : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"h", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have h_ha := interp_wrapFn2 I hne_rh hha_get vt
  have hne_ja : (⟨"j", ()⟩ : CoreIdent) ≠ ⟨"a", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  -- Pin the `$__heap.Alloc.unallocatedAt` body. The generated `k == j` is kept as
  -- its (unreduced) denotation; it is identified with the law's `k == j` below.
  have t_fva : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.read w₁₃ ⟨"a", ()⟩ (some allocTy)) allocTy := .read (fun _ hc => by simp at hc)
  have t_fvj : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)) fieldIdTy := .read (fun _ hc => by simp at hc)
  have t_k1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.bvar w₁₆ 0) fieldIdTy := .bvar rfl
  have t_eqw : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy))) .bool := .eq t_k1 t_fvj
  have t_alop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩ (some (.arrow allocTy (.arrow refTy .bool))))
      (.arrow allocTy (.arrow refTy .bool)) := .op
  have t_a1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
        (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
      (.arrow refTy .bool) := .app t_alop t_fva
  have t_a2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
        (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
        (.bvar w₁₄ 1)) .bool := .app t_a1 (.bvar rfl)
  have t_not : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₈ (.op w₉ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
          (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
          (.bvar w₁₄ 1))) .bool := .app .op t_a2
  have t_and1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app w₈ (.op w₉ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
            (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
            (.bvar w₁₄ 1)))) (.arrow .bool .bool) := .app .op t_not
  have t_andfull : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app w₈ (.op w₉ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
            (some (.arrow allocTy (.arrow refTy .bool)))) (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
            (.bvar w₁₄ 1))))
        (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)))) .bool :=
    .app t_and1 t_eqw
  have t_absk : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app w₈ (.op w₉ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool))))
              (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
              (.bvar w₁₄ 1))))
          (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)))))
      (.arrow fieldIdTy .bool) := .abs t_andfull
  have t_abso : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app w₈ (.op w₉ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
              (some (.arrow allocTy (.arrow refTy .bool))))
              (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
              (.bvar w₁₄ 1))))
          (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy))))))
      (.arrow refTy (.arrow fieldIdTy .bool)) := .abs t_absk
  have t_auBody : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₈ (.op w₉ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
              (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
                (some (.arrow allocTy (.arrow refTy .bool))))
                (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
                (.bvar w₁₄ 1))))
            (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)))))))
      locsTy := .app .op t_abso
  have hau_mem : "$__heap.Alloc.unallocatedAt" ∈ F := FactoryG.getElem?_some_implies_mem hau_get
  have hau_elem : F["$__heap.Alloc.unallocatedAt"]'hau_mem
      = allocUnallocAtFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ :=
    FactoryG.getElem?_some_getElem hau_get
  have h_au_ic := I.interpConsistent.1 "$__heap.Alloc.unallocatedAt" hau_mem
    (allocUnallocAtBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇)
    (by rw [hau_elem]; rfl)
  rw [hau_elem] at h_au_ic
  unfold LFuncG.InterpConsistentBody at h_au_ic
  have h_auAt : ∀ (a : SortDenote I.tcInterp (LMonoTy.substTyVars vt allocTy))
      (j : SortDenote I.tcInterp (LMonoTy.substTyVars vt fieldIdTy)),
      I.opInterp "$__heap.Alloc.unallocatedAt"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow fieldIdTy locsTy))) a j
        = I.opInterp "$__heap.mkFootprint" (LMonoTy.substTyVars vt (.arrow bitsTy locsTy))
            (fun ov kv =>
              I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
                (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
                  (I.opInterp "$__heap.Alloc.allocated"
                    (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a ov))
                (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
                  (fvarVal.withArgs
                    [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
                     (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
                    (.cons a (.cons j .nil)))
                  vt (.cons kv (.cons ov .nil))
                  (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)))
                  .bool t_eqw)) := by
    intro a j
    have h := h_au_ic vt fvarVal t_auBody (.cons a (.cons j .nil))
    have h' : I.opInterp "$__heap.Alloc.unallocatedAt"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow fieldIdTy locsTy))) a j
        = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
               (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
              (.cons a (.cons j .nil)))
            vt .nil
            (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
              (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
                (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩
                  (some (.arrow .bool (.arrow .bool .bool))))
                  (.app w₈ (.op w₉ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
                    (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
                      (some (.arrow allocTy (.arrow refTy .bool))))
                      (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
                      (.bvar w₁₄ 1))))
                  (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)))))))
            locsTy t_auBody := h
    rw [h', denote_app .nil .op t_abso, denote_op]
    have habs : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs
          [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
           (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
          (.cons a (.cons j .nil)))
        vt .nil
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₈ (.op w₉ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
              (.app w₁₀ (.app w₁₁ (.op w₁₂ ⟨"$__heap.Alloc.allocated", ()⟩
                (some (.arrow allocTy (.arrow refTy .bool))))
                (.read w₁₃ ⟨"a", ()⟩ (some allocTy)))
                (.bvar w₁₄ 1))))
            (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy))))))
        (.arrow refTy (.arrow fieldIdTy .bool)) t_abso
        = (fun ov kv =>
            I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
              (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
                (I.opInterp "$__heap.Alloc.allocated"
                  (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a ov))
              (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
                (fvarVal.withArgs
                  [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
                   (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
                  (.cons a (.cons j .nil)))
                vt (.cons kv (.cons ov .nil))
                (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)))
                .bool t_eqw)) := by
      rw [denote_abs .nil t_absk t_abso]
      funext ov
      rw [denote_abs (.cons ov .nil) t_andfull t_absk]
      funext kv
      rw [denote_app _ t_and1 t_eqw, denote_app _ .op t_not, denote_app _ .op t_a2,
          denote_app _ t_a1 (.bvar rfl), denote_app _ t_alop t_fva,
          denote_op, denote_op, denote_op, denote_bvar, denote_fvar]
      show I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
            (I.opInterp "$__heap.Alloc.allocated"
              (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
              ((fvarVal.withArgs
                [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
                 (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
                (.cons a (.cons j .nil))) ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy)) ov))
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
               (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
              (.cons a (.cons j .nil)))
            vt (.cons kv (.cons ov .nil))
            (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)))
            .bool t_eqw) = _
      rw [IdentInterp.withArgs_cons_self fvarVal ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy)
        [(⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)] a (.cons j .nil)]
    rw [habs]
  -- Typing of the law components in the quadruple-binder context.
  have t_luAtop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.op md ⟨"Locs.unallocatedAt", ()⟩ (some (.arrow heapTy (.arrow fieldIdTy locsTy))))
      (.arrow heapTy (.arrow fieldIdTy locsTy)) := .op
  have t_lu1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.app md (.op md ⟨"Locs.unallocatedAt", ()⟩
        (some (.arrow heapTy (.arrow fieldIdTy locsTy)))) (.bvar md 3))
      (.arrow fieldIdTy locsTy) := .app t_luAtop (.bvar rfl)
  have t_lu2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.app md (.app md (.op md ⟨"Locs.unallocatedAt", ()⟩
        (some (.arrow heapTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2))
      locsTy := .app t_lu1 (.bvar rfl)
  have t_memop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.arrow locsTy bitsTy) := .op
  have t_m1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.unallocatedAt", ()⟩
          (some (.arrow heapTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
      bitsTy := .app t_memop t_lu2
  have t_m2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.unallocatedAt", ()⟩
          (some (.arrow heapTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.arrow fieldIdTy .bool) := .app t_m1 (.bvar rfl)
  have t_lhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.unallocatedAt", ()⟩
          (some (.arrow heapTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool := .app t_m2 (.bvar rfl)
  have t_haop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
      (.arrow heapTy (.arrow refTy .bool)) := .op
  have t_h1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.app md (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
        (.bvar md 3)) (.arrow refTy .bool) := .app t_haop (.bvar rfl)
  have t_h2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
        (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1))
      .bool := .app t_h1 (.bvar rfl)
  have t_notL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
          (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1)))
      .bool := .app .op t_h2
  have t_k2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.bvar md 0) fieldIdTy := .bvar rfl
  have t_j2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.bvar md 2) fieldIdTy := .bvar rfl
  have t_eqL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.eq md (.bvar md 0) (.bvar md 2)) .bool := .eq t_k2 t_j2
  have t_and1L : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
            (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1))))
      (.arrow .bool .bool) := .app .op t_notL
  have t_rhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.app md (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
            (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1))))
        (.eq md (.bvar md 0) (.bvar md 2))) .bool := .app t_and1L t_eqL
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, heapTy]
      (.eq md
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.app md (.app md (.op md ⟨"Locs.unallocatedAt", ()⟩
            (some (.arrow heapTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
          (.bvar md 1)) (.bvar md 0))
        (.app md (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
              (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1))))
          (.eq md (.bvar md 0) (.bvar md 2)))) .bool := .eq t_lhs t_rhs
  have t_trigger : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy,
      refTy, fieldIdTy, heapTy]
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
                      (.app md
                        (.op md ⟨"Locs.unallocatedAt", ()⟩
                          (some (.arrow heapTy (.arrow fieldIdTy locsTy))))
                        (.bvar md 3))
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
            (.app (.app (.app .op (.app (.app .op (.bvar rfl)) (.bvar rfl))) (.bvar rfl))
              (.bvar rfl)))
          .op))
      .op
  have t_inner_k : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy,
      fieldIdTy, heapTy]
      (.quant md .all "k" (some fieldIdTy)
        (.app md
          (.app md
            (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
            (.app md
              (.app md
                (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                  (some (.arrow .bool (.arrow tgTy tgTy))))
                (.app md
                  (.app md
                    (.app md
                      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                      (.app md
                        (.app md
                          (.op md ⟨"Locs.unallocatedAt", ()⟩
                            (some (.arrow heapTy (.arrow fieldIdTy locsTy))))
                          (.bvar md 3))
                        (.bvar md 2)))
                    (.bvar md 1))
                  (.bvar md 0)))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        (.eq md
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.app md (.app md (.op md ⟨"Locs.unallocatedAt", ()⟩
              (some (.arrow heapTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
            (.bvar md 1)) (.bvar md 0))
          (.app md (.app md (.op md ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
              (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
                (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1))))
            (.eq md (.bvar md 0) (.bvar md 2)))))
      .bool := .quant t_trigger t_body
  -- Unfold the law and evaluate.
  unfold lawMemUnallocatedAt
  apply denote_quant_all_true .nil (.quant (.bvar rfl) (.quant (.bvar rfl) t_inner_k))
  intro hv
  apply denote_quant_all_true (.cons hv .nil) (.quant (.bvar rfl) t_inner_k)
  intro jv
  apply denote_quant_all_true (.cons jv (.cons hv .nil)) t_inner_k
  intro ov
  apply denote_quant_all_true (.cons ov (.cons jv (.cons hv .nil))) t_body
  intro kv
  -- The left side denotes the generated footprint predicate at (o, k).
  have h_lhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons hv .nil))))
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.unallocatedAt", ()⟩
          (some (.arrow heapTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool t_lhs
      = I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
            (I.opInterp "$__heap.Alloc.allocated"
              (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
              (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv)
              ov))
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
               (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
              (.cons (I.opInterp "Heap..alloc!"
                (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) (.cons jv .nil)))
            vt (.cons kv (.cons ov .nil))
            (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)))
            .bool t_eqw) := by
    rw [denote_app _ t_m2 (.bvar rfl), denote_app _ t_m1 (.bvar rfl),
        denote_app _ t_memop t_lu2, denote_app _ t_lu1 (.bvar rfl),
        denote_app _ t_luAtop (.bvar rfl),
        denote_op, denote_op, denote_bvar, denote_bvar, denote_bvar, denote_bvar]
    show I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
        (I.opInterp "Locs.unallocatedAt"
          (LMonoTy.substTyVars vt (.arrow heapTy (.arrow fieldIdTy locsTy))) hv jv)
        ov kv = _
    rw [h_mem_eq, h_luAt hv jv,
        h_auAt (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv)
          jv]
    exact h_sel_eq _ ov kv
  -- The right side denotes the same conjunction, with the law's `k == j`.
  have h_rhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons hv .nil))))
      (.app md (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
            (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1))))
        (.eq md (.bvar md 0) (.bvar md 2))) .bool t_rhs
      = I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
            (I.opInterp "$__heap.Alloc.allocated"
              (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool)))
              (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv)
              ov))
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
            (.cons kv (.cons ov (.cons jv (.cons hv .nil))))
            (.eq md (.bvar md 0) (.bvar md 2)) .bool t_eqL) := by
    rw [denote_app _ t_and1L t_eqL, denote_app _ .op t_notL, denote_app _ .op t_h2,
        denote_app _ t_h1 (.bvar rfl), denote_app _ t_haop (.bvar rfl),
        denote_op, denote_op, denote_op, denote_bvar, denote_bvar]
    show I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
        (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
          (I.opInterp "Heap.allocated"
            (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy .bool))) hv ov))
        (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
          (.cons kv (.cons ov (.cons jv (.cons hv .nil))))
          (.eq md (.bvar md 0) (.bvar md 2)) .bool t_eqL) = _
    rw [h_ha hv ov]
  -- The two `k == j` expressions have the same operand values, hence the same
  -- denotation (classical case split).
  have hkv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons (I.opInterp "Heap..alloc!"
          (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil)) (.bvar w₁₆ 0) fieldIdTy t_k1 = kv := by
    rw [denote_bvar]; rfl
  have hjv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons (I.opInterp "Heap..alloc!"
          (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil))
      (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy)) fieldIdTy t_fvj = jv := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons (I.opInterp "Heap..alloc!"
          (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) (.cons jv .nil)))
        ⟨"j", ()⟩ (LMonoTy.substTyVars vt fieldIdTy) = jv
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ja]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"j", ()⟩
      (LMonoTy.substTyVars vt fieldIdTy) [] jv .nil
  have hkv2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons hv .nil))))
      (.bvar md 0) fieldIdTy t_k2 = kv := by
    rw [denote_bvar]; rfl
  have hjv2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons hv .nil))))
      (.bvar md 2) fieldIdTy t_j2 = jv := by
    rw [denote_bvar]; rfl
  have hE : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons (I.opInterp "Heap..alloc!"
          (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) hv) (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil))
      (.eq w₁₅ (.bvar w₁₆ 0) (.read w₁₇ ⟨"j", ()⟩ (some fieldIdTy))) .bool t_eqw
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
          (.cons kv (.cons ov (.cons jv (.cons hv .nil))))
          (.eq md (.bvar md 0) (.bvar md 2)) .bool t_eqL := by
    rcases Classical.em (kv = jv) with hkj | hkj
    · rw [denote_eq_true _ t_k1 t_fvj t_eqw (by rw [hkv1, hjv1]; exact hkj),
          denote_eq_true _ t_k2 t_j2 t_eqL (by rw [hkv2, hjv2]; exact hkj)]
    · rw [denote_eq_false _ t_k1 t_fvj t_eqw (by rw [hkv1, hjv1]; exact hkj),
          denote_eq_false _ t_k2 t_j2 t_eqL (by rw [hkv2, hjv2]; exact hkj)]
  exact denote_eq_true _ t_lhs t_rhs t_body (by rw [h_lhs_val, h_rhs_val, hE])

/- Axiom audit: the proof uses only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The name is module-mangled because `Valid`
is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemUnallocatedAt.0.Core.Heap.Proofs.DirectLaws.locsMemUnallocatedAt_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemUnallocatedAt_valid

end Core.Heap.Proofs.DirectLaws
