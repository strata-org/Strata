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

/-! # Direct heap laws: `Heap.null_unallocated`

The documented heap law

  `forall h : Heap :: !Heap.allocated(h, Ref.null)`

proved against the denotational semantics for any factory with the generated heap
entries (Map-tables prelude). `HeapNullUnallocatedFacts F` pins `Bool.Not` and
`Bool.And` (Core's built-ins), the wrapper
`Heap.allocated(h,r) := $__heap.Alloc.allocated(Heap..alloc!(h),r)`, and the
generated `$__heap.Alloc.allocated(a,r) := !(r == Ref.null) && select(...)(r)`.

The allocation-table read — the `select` over the `Map Ref bool` members table —
is kept *opaque*: the facts quantify over the second conjunct of the generated
body, requiring only that it is a well-typed boolean expression. At `r = Ref.null`
the first conjunct `!(r == Ref.null)` denotes `false`, and `Bool.And` at a `false`
first operand absorbs whatever the table read denotes, so no fact about the Map
evaluators (or any table representation) is needed. This keeps the law proof
independent of the table layout (monolithic or per-field) and of `select`'s
exact post-checker annotation.

STATEMENT CONVENTION (every law module in `DirectLaws` follows it):
the theorem subject is the requested axiom's text verbatim through translator and
type checker — triggers included, no stripping, no paraphrase; the checker pins
the trigger-collection operator `TriggerGroup.addTrigger` at the `bool` instance. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The generated `$__heap.Alloc.allocated`, as a literal with an opaque table read -/

/-- The body of the generated `$__heap.Alloc.allocated`:
    `!(r == Ref.null) && selExpr`, where `selExpr` is the (opaque) allocation-table
    read `select($__heapAlloc..members!(a), r)`. -/
def allocAllocatedBody (selExpr : LExprM CoreLParams)
    (z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : CoreExprMetadata) : LExprM CoreLParams :=
  .app z₁
    (.app z₂
      (.op z₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
      (.app z₄
        (.op z₅ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)))))
    selExpr

/-- The generated `$__heap.Alloc.allocated` factory entry. -/
def allocAllocatedFn (selExpr : LExprM CoreLParams)
    (z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : CoreExprMetadata) : LFunc CoreLParams :=
  LFuncG.mk ⟨"$__heap.Alloc.allocated", ()⟩ [] false false
    [(⟨"a", ()⟩, allocTy), (⟨"r", ()⟩, refTy)] .bool
    (some (allocAllocatedBody selExpr z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈))

/-! ## The factory facts the law needs -/

/-- The factory entries `Heap.null_unallocated` depends on. -/
structure HeapNullUnallocatedFacts (F : Factory CoreLParams) : Prop where
  /-- `Bool.Not` is Core's built-in negation. -/
  not_get : F["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func
  /-- `Bool.And` is Core's built-in conjunction. -/
  and_get : F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func
  /-- `Heap.allocated` is the generated wrapper
      `Heap.allocated(h, r) := $__heap.Alloc.allocated(Heap..alloc!(h), r)`. -/
  heapAllocated_get : ∃ u₁ u₂ u₃ u₄ u₅ u₆ u₇,
    F["Heap.allocated"]? = some (wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated"
      "Heap..alloc!" ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool u₁ u₂ u₃ u₄ u₅ u₆ u₇)
  /-- `$__heap.Alloc.allocated` is the generated null-guarded table read, for some
      metadata and some well-typed boolean table-read expression. -/
  allocAllocated_get : ∃ (selExpr : LExprM CoreLParams)
      (z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : CoreExprMetadata),
    F["$__heap.Alloc.allocated"]? = some (allocAllocatedFn selExpr z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈) ∧
    LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] selExpr .bool

/-! ## The law -/

/-- The documented law `Heap.null_unallocated`, exactly as the heap API's `#strata`
    block translates and the type checker annotates it:
    `∀ h : Heap. { Heap.allocated(h, Ref.null) } !Heap.allocated(h, Ref.null)`,
    with the trigger built from `Triggers.addGroup`, `TriggerGroup.addTrigger`
    (at `bool`), `TriggerGroup.empty` and `Triggers.empty`. Expression metadata is
    a parameter: the semantics never reads it. -/
def lawNullUnallocated (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "h" (some heapTy)
    -- trigger: Triggers.addGroup (TriggerGroup.addTrigger (Heap.allocated h Ref.null)
    --            TriggerGroup.empty) Triggers.empty
    (.app md
      (.app md
        (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
        (.app md
          (.app md
            (.op md ⟨"TriggerGroup.addTrigger", ()⟩ (some (.arrow .bool (.arrow tgTy tgTy))))
            (.app md
              (.app md
                (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
                (.bvar md 0))
              (.op md ⟨"Ref.null", ()⟩ (some refTy))))
          (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
      (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
    -- body: !Heap.allocated(h, Ref.null)
    (.app md
      (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
      (.app md
        (.app md
          (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
          (.bvar md 0))
        (.op md ⟨"Ref.null", ()⟩ (some refTy))))

/-- `lawNullUnallocated` is a well-typed boolean formula. -/
theorem lawNullUnallocated_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawNullUnallocated md) .bool :=
  .quant
    (.app
      (.app .op (.app (.app .op (.app (.app .op (.bvar rfl)) .op)) .op))
      .op)
    (.app .op (.app (.app .op (.bvar rfl)) .op))

/-! ## The law is valid -/

/-- `Heap.null_unallocated` holds in every consistent interpretation of any factory
    with the generated heap entries: the null reference is never allocated, whatever
    the allocation table reads as. -/
theorem heapNullUnallocated_valid {F : Factory CoreLParams}
    (hF : HeapNullUnallocatedFacts F) (md : CoreExprMetadata) :
    Valid F (lawNullUnallocated md) (lawNullUnallocated_ty md) := by
  intro I vt fvarVal
  -- Destructure the factory facts.
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇, hha_get⟩ := hF.heapAllocated_get
  obtain ⟨selExpr, z₁, z₂, z₃, z₄, z₅, z₆, z₇, z₈, haa_get, t_sel⟩ := hF.allocAllocated_get
  -- Shared pins.
  have h_not_eq := interp_boolNot I hF.not_get md vt
  have h_and_eq := interp_boolAnd I hF.and_get md vt
  have hne_rh : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"h", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have h_ha := interp_wrapFn2 I hne_rh hha_get vt
  have hne_ra : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"a", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  -- Pin the `$__heap.Alloc.allocated` body at `r = Ref.null`: the null guard forces
  -- `false`, absorbing the opaque table read.
  have t_fvr : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read z₇ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_nullz : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)) refTy := .op
  have t_eqz : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)))
      .bool := .eq t_fvr t_nullz
  have t_notz : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app z₄ (.op z₅ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy))))
      .bool := .app .op t_eqz
  have t_and1z : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app z₂ (.op z₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app z₄ (.op z₅ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)))))
      (.arrow .bool .bool) := .app .op t_notz
  have t_aaBody : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app z₁
        (.app z₂ (.op z₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app z₄ (.op z₅ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)))))
        selExpr) .bool := .app t_and1z t_sel
  have haa_mem : "$__heap.Alloc.allocated" ∈ F := FactoryG.getElem?_some_implies_mem haa_get
  have haa_elem : F["$__heap.Alloc.allocated"]'haa_mem
      = allocAllocatedFn selExpr z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ :=
    FactoryG.getElem?_some_getElem haa_get
  have h_aa_ic := I.interpConsistent.1 "$__heap.Alloc.allocated" haa_mem
    (allocAllocatedBody selExpr z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈) (by rw [haa_elem]; rfl)
  rw [haa_elem] at h_aa_ic
  unfold LFuncG.InterpConsistentBody at h_aa_ic
  have h_aa : ∀ (A : SortDenote I.tcInterp (LMonoTy.substTyVars vt allocTy)),
      I.opInterp "$__heap.Alloc.allocated"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) A
        (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)) = false := by
    intro A
    have h := h_aa_ic vt fvarVal t_aaBody
      (.cons A (.cons (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)) .nil))
    have h' : I.opInterp "$__heap.Alloc.allocated"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) A
        (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy))
        = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
               (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
              (.cons A (.cons (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)) .nil)))
            vt .nil
            (.app z₁
              (.app z₂ (.op z₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
                (.app z₄ (.op z₅ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
                  (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy))
                    (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)))))
              selExpr) .bool t_aaBody := h
    have hRread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs
          [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
           (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
          (.cons A (.cons (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)) .nil)))
        vt .nil (.read z₇ ⟨"r", ()⟩ (some refTy)) refTy t_fvr
        = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy) := by
      rw [denote_fvar]
      show (fvarVal.withArgs
          [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
           (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
          (.cons A (.cons (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)) .nil)))
          ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy)
          = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)
      rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ra]
      exact IdentInterp.withArgs_cons_self fvarVal ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy)
        [] (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)) .nil
    have h_eq_true : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs
          [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
           (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
          (.cons A (.cons (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)) .nil)))
        vt .nil
        (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)))
        .bool t_eqz = true := by
      apply denote_eq_true _ t_fvr t_nullz t_eqz
      rw [hRread, denote_op]
    rw [h', denote_app _ t_and1z t_sel, denote_app _ .op t_notz, denote_app _ .op t_eqz,
        denote_op, denote_op, h_eq_true]
    show I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
        (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) true)
        (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
             (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
            (.cons A (.cons (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)) .nil)))
          vt .nil selExpr .bool t_sel) = false
    rw [h_not_eq true]
    exact h_and_eq _ _
  -- Typing of the law components in the single-binder context.
  have t_haop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [heapTy]
      (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
      (.arrow heapTy (.arrow refTy .bool)) := .op
  have t_nullL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [heapTy]
      (.op md ⟨"Ref.null", ()⟩ (some refTy)) refTy := .op
  have t_h1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [heapTy]
      (.app md (.op md ⟨"Heap.allocated", ()⟩ (some (.arrow heapTy (.arrow refTy .bool))))
        (.bvar md 0)) (.arrow refTy .bool) := .app t_haop (.bvar rfl)
  have t_h2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [heapTy]
      (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
        (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 0))
        (.op md ⟨"Ref.null", ()⟩ (some refTy))) .bool := .app t_h1 t_nullL
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [heapTy]
      (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
          (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 0))
          (.op md ⟨"Ref.null", ()⟩ (some refTy)))) .bool := .app .op t_h2
  -- Unfold the law and evaluate.
  unfold lawNullUnallocated
  apply denote_quant_all_true .nil t_body
  intro hv
  have h_call : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons hv .nil)
      (.app md (.app md (.op md ⟨"Heap.allocated", ()⟩
        (some (.arrow heapTy (.arrow refTy .bool)))) (.bvar md 0))
        (.op md ⟨"Ref.null", ()⟩ (some refTy))) .bool t_h2 = false := by
    rw [denote_app _ t_h1 t_nullL, denote_app _ t_haop (.bvar rfl),
        denote_op, denote_op, denote_bvar]
    show I.opInterp "Heap.allocated"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy .bool))) hv
        (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy)) = false
    rw [h_ha hv (I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy))]
    exact h_aa _
  rw [denote_app _ .op t_h2, denote_op, h_call]
  show I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) false = true
  exact h_not_eq false

/- Axiom audit: the proof uses only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The name is module-mangled because `Valid`
is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.NullUnallocated.0.Core.Heap.Proofs.DirectLaws.heapNullUnallocated_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapNullUnallocated_valid

end Core.Heap.Proofs.DirectLaws
