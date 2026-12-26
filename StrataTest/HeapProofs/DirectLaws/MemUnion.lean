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

/-! # Direct heap laws: `Locs.mem_union`

The documented heap law

  `forall A : Locs, B : Locs, o : Ref, k : FieldId ::
     Locs.mem(Locs.union(A, B), o, k) == (Locs.mem(A, o, k) || Locs.mem(B, o, k))`

proved against the denotational semantics for any factory with the generated
`Locs` entries. `LocsMemUnionFacts F` pins `Locs.mem` and `Locs..bits!` (shared
with the other membership laws) and the generated
`Locs.union(A, B) := $__heap.mkFootprint(λ o k. Locs.mem(A,o,k) || Locs.mem(B,o,k))`.

No `Bool.Or` interpretation fact — and no classical case split — is needed: both
law sides funnel through the same `Bool.Or` and `Locs.mem` applications, so after
unfolding the generated body the two sides are the same interpretation value.

STATEMENT CONVENTION (every law module in `DirectLaws` follows it):
the theorem subject is the requested axiom's text verbatim through translator and
type checker — triggers included, no stripping, no paraphrase; the checker pins
the trigger-collection operator `TriggerGroup.addTrigger` at the `bool` instance. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The generated `Locs.union`, as a literal -/

/-- The body of the generated `Locs.union`:
    `$__heap.mkFootprint(λ o. λ k. Locs.mem(A, o, k) || Locs.mem(B, o, k))`. -/
def locsUnionBody
    (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀ w₂₁ :
      CoreExprMetadata) :
    LExprM CoreLParams :=
  .app w₁
    (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
    (.abs w₃ "o" (some refTy)
      (.abs w₄ "k" (some fieldIdTy)
        (.app w₅
          (.app w₆
            (.op w₇ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₈
              (.app w₉
                (.app w₁₀
                  (.op w₁₁ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                  (.read w₁₂ ⟨"A", ()⟩ (some locsTy)))
                (.bvar w₁₃ 1))
              (.bvar w₁₄ 0)))
          (.app w₁₅
            (.app w₁₆
              (.app w₁₇
                (.op w₁₈ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                (.read w₁₉ ⟨"B", ()⟩ (some locsTy)))
              (.bvar w₂₀ 1))
            (.bvar w₂₁ 0)))))

/-- The generated `Locs.union` factory entry. -/
def locsUnionFn
    (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀ w₂₁ :
      CoreExprMetadata) :
    LFunc CoreLParams :=
  LFuncG.mk ⟨"Locs.union", ()⟩ [] false false
    [(⟨"A", ()⟩, locsTy), (⟨"B", ()⟩, locsTy)] locsTy
    (some (locsUnionBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈
      w₁₉ w₂₀ w₂₁))

/-! ## The factory facts the law needs -/

/-- The factory entries `Locs.mem_union` depends on, each as the literal generated
    definition with every piece of expression metadata existentially
    quantified. -/
structure LocsMemUnionFacts (F : Factory CoreLParams) : Prop where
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
  /-- `Locs.union` is the generated footprint union, for some metadata. -/
  union_get : ∃ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀ w₂₁,
    F["Locs.union"]? = some (locsUnionFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄
      w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀ w₂₁)

/-! ## The law -/

/-- The documented law `Locs.mem_union`, exactly as the heap API's `#strata` block
    translates and the type checker annotates it:
    `∀ A : Locs. ∀ B : Locs. ∀ o : Ref. ∀ k : FieldId.
       { Locs.mem(Locs.union(A, B), o, k) }
       Locs.mem(Locs.union(A, B), o, k) == (Locs.mem(A, o, k) || Locs.mem(B, o, k))`,
    with the inner quantifier's trigger built from `Triggers.addGroup`,
    `TriggerGroup.addTrigger` (at `bool`), `TriggerGroup.empty` and `Triggers.empty`,
    and the outer quantifiers carrying the no-trigger placeholder `bvar 0`.
    Expression metadata is a parameter: the semantics never reads it. -/
def lawMemUnion (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "A" (some locsTy) (.bvar md 0)
    (.quant md .all "B" (some locsTy) (.bvar md 0)
      (.quant md .all "o" (some refTy) (.bvar md 0)
        (.quant md .all "k" (some fieldIdTy)
          -- trigger: Triggers.addGroup (TriggerGroup.addTrigger
          --   (Locs.mem (Locs.union A B) o k) TriggerGroup.empty) Triggers.empty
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
                            (.op md ⟨"Locs.union", ()⟩
                              (some (.arrow locsTy (.arrow locsTy locsTy))))
                            (.bvar md 3))
                          (.bvar md 2)))
                      (.bvar md 1))
                    (.bvar md 0)))
                (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
            (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
          -- body: Locs.mem(Locs.union(A, B), o, k)
          --         == (Locs.mem(A, o, k) || Locs.mem(B, o, k))
          (.eq md
            (.app md
              (.app md
                (.app md
                  (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                  (.app md
                    (.app md
                      (.op md ⟨"Locs.union", ()⟩
                        (some (.arrow locsTy (.arrow locsTy locsTy))))
                      (.bvar md 3))
                    (.bvar md 2)))
                (.bvar md 1))
              (.bvar md 0))
            (.app md
              (.app md
                (.op md ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
                (.app md
                  (.app md
                    (.app md
                      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                      (.bvar md 3))
                    (.bvar md 1))
                  (.bvar md 0)))
              (.app md
                (.app md
                  (.app md
                    (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                    (.bvar md 2))
                  (.bvar md 1))
                (.bvar md 0)))))))

/-- `lawMemUnion` is a well-typed boolean formula. -/
theorem lawMemUnion_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawMemUnion md) .bool :=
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
            (.app
              (.app .op (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
              (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))))))

/-! ## The law is valid -/

/-- `Locs.mem_union` holds in every consistent interpretation of any factory with
    the generated `Locs` entries: membership in the union is the disjunction of
    the memberships. -/
theorem locsMemUnion_valid {F : Factory CoreLParams}
    (hF : LocsMemUnionFacts F) (md : CoreExprMetadata) :
    Valid F (lawMemUnion md) (lawMemUnion_ty md) := by
  intro I vt fvarVal
  -- Destructure the factory facts.
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, hmem_get⟩ := hF.mem_get
  obtain ⟨xname, battr, ce, hbits_get, hceval⟩ := hF.bits_get
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀, w₁₁, w₁₂, w₁₃, w₁₄, w₁₅, w₁₆, w₁₇, w₁₈,
    w₁₉, w₂₀, w₂₁, hun_get⟩ := hF.union_get
  -- Shared pins.
  have h_mem_eq := interp_mem I hmem_get vt
  have h_sel_eq := interp_bits_selector I hbits_get hceval md vt
  have hne_BA : (⟨"B", ()⟩ : CoreIdent) ≠ ⟨"A", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  -- Pin the `Locs.union` body: it denotes the pointwise disjunction of the two
  -- membership interpretations.
  have t_fvA : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.read w₁₂ ⟨"A", ()⟩ (some locsTy)) locsTy := .read (fun _ hc => by simp at hc)
  have t_fvB : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.read w₁₉ ⟨"B", ()⟩ (some locsTy)) locsTy := .read (fun _ hc => by simp at hc)
  have t_mAop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.op w₁₁ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
      (.arrow locsTy bitsTy) := .op
  have t_mA1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read w₁₂ ⟨"A", ()⟩ (some locsTy))) bitsTy := .app t_mAop t_fvA
  have t_mA2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₉ (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read w₁₂ ⟨"A", ()⟩ (some locsTy))) (.bvar w₁₃ 1))
      (.arrow fieldIdTy .bool) := .app t_mA1 (.bvar rfl)
  have t_mA3 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₈ (.app w₉ (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read w₁₂ ⟨"A", ()⟩ (some locsTy))) (.bvar w₁₃ 1)) (.bvar w₁₄ 0))
      .bool := .app t_mA2 (.bvar rfl)
  have t_mBop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.op w₁₈ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
      (.arrow locsTy bitsTy) := .op
  have t_mB1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₁₇ (.op w₁₈ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read w₁₉ ⟨"B", ()⟩ (some locsTy))) bitsTy := .app t_mBop t_fvB
  have t_mB2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₁₆ (.app w₁₇ (.op w₁₈ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read w₁₉ ⟨"B", ()⟩ (some locsTy))) (.bvar w₂₀ 1))
      (.arrow fieldIdTy .bool) := .app t_mB1 (.bvar rfl)
  have t_mB3 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₁₅ (.app w₁₆ (.app w₁₇ (.op w₁₈ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read w₁₉ ⟨"B", ()⟩ (some locsTy))) (.bvar w₂₀ 1)) (.bvar w₂₁ 0))
      .bool := .app t_mB2 (.bvar rfl)
  have t_or1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₆ (.op w₇ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app w₈ (.app w₉ (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.read w₁₂ ⟨"A", ()⟩ (some locsTy))) (.bvar w₁₃ 1)) (.bvar w₁₄ 0)))
      (.arrow .bool .bool) := .app .op t_mA3
  have t_orfull : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app w₈ (.app w₉ (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.read w₁₂ ⟨"A", ()⟩ (some locsTy))) (.bvar w₁₃ 1)) (.bvar w₁₄ 0)))
        (.app w₁₅ (.app w₁₆ (.app w₁₇ (.op w₁₈ ⟨"Locs.mem", ()⟩
          (some (.arrow locsTy bitsTy)))
          (.read w₁₉ ⟨"B", ()⟩ (some locsTy))) (.bvar w₂₀ 1)) (.bvar w₂₁ 0)))
      .bool := .app t_or1 t_mB3
  have t_absk : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app w₈ (.app w₉ (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩
            (some (.arrow locsTy bitsTy)))
            (.read w₁₂ ⟨"A", ()⟩ (some locsTy))) (.bvar w₁₃ 1)) (.bvar w₁₄ 0)))
          (.app w₁₅ (.app w₁₆ (.app w₁₇ (.op w₁₈ ⟨"Locs.mem", ()⟩
            (some (.arrow locsTy bitsTy)))
            (.read w₁₉ ⟨"B", ()⟩ (some locsTy))) (.bvar w₂₀ 1)) (.bvar w₂₁ 0))))
      (.arrow fieldIdTy .bool) := .abs t_orfull
  have t_abso : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app w₈ (.app w₉ (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩
            (some (.arrow locsTy bitsTy)))
            (.read w₁₂ ⟨"A", ()⟩ (some locsTy))) (.bvar w₁₃ 1)) (.bvar w₁₄ 0)))
          (.app w₁₅ (.app w₁₆ (.app w₁₇ (.op w₁₈ ⟨"Locs.mem", ()⟩
            (some (.arrow locsTy bitsTy)))
            (.read w₁₉ ⟨"B", ()⟩ (some locsTy))) (.bvar w₂₀ 1)) (.bvar w₂₁ 0)))))
      (.arrow refTy (.arrow fieldIdTy .bool)) := .abs t_absk
  have t_unBody : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.Or", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₈ (.app w₉ (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy)))
              (.read w₁₂ ⟨"A", ()⟩ (some locsTy))) (.bvar w₁₃ 1)) (.bvar w₁₄ 0)))
            (.app w₁₅ (.app w₁₆ (.app w₁₇ (.op w₁₈ ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy)))
              (.read w₁₉ ⟨"B", ()⟩ (some locsTy))) (.bvar w₂₀ 1)) (.bvar w₂₁ 0))))))
      locsTy := .app .op t_abso
  have hun_mem : "Locs.union" ∈ F := FactoryG.getElem?_some_implies_mem hun_get
  have hun_elem : F["Locs.union"]'hun_mem
      = locsUnionFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈
          w₁₉ w₂₀ w₂₁ :=
    FactoryG.getElem?_some_getElem hun_get
  have h_un_ic := I.interpConsistent.1 "Locs.union" hun_mem
    (locsUnionBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈
      w₁₉ w₂₀ w₂₁)
    (by rw [hun_elem]; rfl)
  rw [hun_elem] at h_un_ic
  unfold LFuncG.InterpConsistentBody at h_un_ic
  have h_union : ∀ (A B : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy)),
      I.opInterp "Locs.union"
        (LMonoTy.substTyVars vt (.arrow locsTy (.arrow locsTy locsTy))) A B
        = I.opInterp "$__heap.mkFootprint" (LMonoTy.substTyVars vt (.arrow bitsTy locsTy))
            (fun ov kv =>
              I.opInterp "Bool.Or" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
                (I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) A ov kv)
                (I.opInterp "Locs.mem"
                  (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) B ov kv)) := by
    intro A B
    have h := h_un_ic vt fvarVal t_unBody (.cons A (.cons B .nil))
    have h' : I.opInterp "Locs.union"
        (LMonoTy.substTyVars vt (.arrow locsTy (.arrow locsTy locsTy))) A B
        = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
               (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
              (.cons A (.cons B .nil)))
            vt .nil
            (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
              (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
                (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.Or", ()⟩
                  (some (.arrow .bool (.arrow .bool .bool))))
                  (.app w₈ (.app w₉ (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩
                    (some (.arrow locsTy bitsTy)))
                    (.read w₁₂ ⟨"A", ()⟩ (some locsTy))) (.bvar w₁₃ 1)) (.bvar w₁₄ 0)))
                  (.app w₁₅ (.app w₁₆ (.app w₁₇ (.op w₁₈ ⟨"Locs.mem", ()⟩
                    (some (.arrow locsTy bitsTy)))
                    (.read w₁₉ ⟨"B", ()⟩ (some locsTy))) (.bvar w₂₀ 1)) (.bvar w₂₁ 0))))))
            locsTy t_unBody := h
    rw [h', denote_app .nil .op t_abso, denote_op]
    have habs : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs
          [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
           (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
          (.cons A (.cons B .nil)))
        vt .nil
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.Or", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₈ (.app w₉ (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy)))
              (.read w₁₂ ⟨"A", ()⟩ (some locsTy))) (.bvar w₁₃ 1)) (.bvar w₁₄ 0)))
            (.app w₁₅ (.app w₁₆ (.app w₁₇ (.op w₁₈ ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy)))
              (.read w₁₉ ⟨"B", ()⟩ (some locsTy))) (.bvar w₂₀ 1)) (.bvar w₂₁ 0)))))
        (.arrow refTy (.arrow fieldIdTy .bool)) t_abso
        = (fun ov kv =>
            I.opInterp "Bool.Or" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
              (I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) A ov kv)
              (I.opInterp "Locs.mem"
                (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) B ov kv)) := by
      rw [denote_abs .nil t_absk t_abso]
      funext ov
      rw [denote_abs (.cons ov .nil) t_orfull t_absk]
      funext kv
      rw [denote_app _ t_or1 t_mB3, denote_app _ .op t_mA3,
          denote_app _ t_mA2 (.bvar rfl), denote_app _ t_mA1 (.bvar rfl),
          denote_app _ t_mAop t_fvA,
          denote_app _ t_mB2 (.bvar rfl), denote_app _ t_mB1 (.bvar rfl),
          denote_app _ t_mBop t_fvB,
          denote_op, denote_op, denote_op,
          denote_bvar, denote_bvar, denote_bvar, denote_bvar,
          denote_fvar, denote_fvar]
      show I.opInterp "Bool.Or" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
            ((fvarVal.withArgs
              [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
               (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
              (.cons A (.cons B .nil))) ⟨"A", ()⟩ (LMonoTy.substTyVars vt locsTy)) ov kv)
          (I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
            ((fvarVal.withArgs
              [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
               (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
              (.cons A (.cons B .nil))) ⟨"B", ()⟩ (LMonoTy.substTyVars vt locsTy)) ov kv)
          = _
      rw [IdentInterp.withArgs_cons_self fvarVal ⟨"A", ()⟩ (LMonoTy.substTyVars vt locsTy)
            [(⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)] A (.cons B .nil),
          IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_BA,
          IdentInterp.withArgs_cons_self fvarVal ⟨"B", ()⟩ (LMonoTy.substTyVars vt locsTy)
            [] B .nil]
    rw [habs]
  -- Typing of the law components in the quadruple-binder context.
  have t_unop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.op md ⟨"Locs.union", ()⟩ (some (.arrow locsTy (.arrow locsTy locsTy))))
      (.arrow locsTy (.arrow locsTy locsTy)) := .op
  have t_un1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.op md ⟨"Locs.union", ()⟩
        (some (.arrow locsTy (.arrow locsTy locsTy)))) (.bvar md 3))
      (.arrow locsTy locsTy) := .app t_unop (.bvar rfl)
  have t_un2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.op md ⟨"Locs.union", ()⟩
        (some (.arrow locsTy (.arrow locsTy locsTy)))) (.bvar md 3)) (.bvar md 2))
      locsTy := .app t_un1 (.bvar rfl)
  have t_memop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.arrow locsTy bitsTy) := .op
  have t_m1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.union", ()⟩
          (some (.arrow locsTy (.arrow locsTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
      bitsTy := .app t_memop t_un2
  have t_m2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.union", ()⟩
          (some (.arrow locsTy (.arrow locsTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.arrow fieldIdTy .bool) := .app t_m1 (.bvar rfl)
  have t_lhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.union", ()⟩
          (some (.arrow locsTy (.arrow locsTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool := .app t_m2 (.bvar rfl)
  have t_mAL1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.bvar md 3))
      bitsTy := .app t_memop (.bvar rfl)
  have t_mAL2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.bvar md 3)) (.bvar md 1)) (.arrow fieldIdTy .bool) := .app t_mAL1 (.bvar rfl)
  have t_mAL3 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.bvar md 3)) (.bvar md 1)) (.bvar md 0)) .bool := .app t_mAL2 (.bvar rfl)
  have t_mBL1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.bvar md 2))
      bitsTy := .app t_memop (.bvar rfl)
  have t_mBL2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.bvar md 2)) (.bvar md 1)) (.arrow fieldIdTy .bool) := .app t_mBL1 (.bvar rfl)
  have t_mBL3 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.bvar md 2)) (.bvar md 1)) (.bvar md 0)) .bool := .app t_mBL2 (.bvar rfl)
  have t_or1L : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.op md ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.bvar md 3)) (.bvar md 1)) (.bvar md 0)))
      (.arrow .bool .bool) := .app .op t_mAL3
  have t_rhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.op md ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.bvar md 3)) (.bvar md 1)) (.bvar md 0)))
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.bvar md 2)) (.bvar md 1)) (.bvar md 0))) .bool := .app t_or1L t_mBL3
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.eq md
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.app md (.app md (.op md ⟨"Locs.union", ()⟩
            (some (.arrow locsTy (.arrow locsTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
          (.bvar md 1)) (.bvar md 0))
        (.app md (.app md (.op md ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.bvar md 3)) (.bvar md 1)) (.bvar md 0)))
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.bvar md 2)) (.bvar md 1)) (.bvar md 0)))) .bool := .eq t_lhs t_rhs
  have t_trigger : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy,
      refTy, locsTy, locsTy]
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
                        (.op md ⟨"Locs.union", ()⟩
                          (some (.arrow locsTy (.arrow locsTy locsTy))))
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
  have t_inner_k : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, locsTy,
      locsTy]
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
                          (.op md ⟨"Locs.union", ()⟩
                            (some (.arrow locsTy (.arrow locsTy locsTy))))
                          (.bvar md 3))
                        (.bvar md 2)))
                    (.bvar md 1))
                  (.bvar md 0)))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        (.eq md
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.app md (.app md (.op md ⟨"Locs.union", ()⟩
              (some (.arrow locsTy (.arrow locsTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
            (.bvar md 1)) (.bvar md 0))
          (.app md (.app md (.op md ⟨"Bool.Or", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0)))
            (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1)) (.bvar md 0)))))
      .bool := .quant t_trigger t_body
  -- Unfold the law and evaluate.
  unfold lawMemUnion
  apply denote_quant_all_true .nil (.quant (.bvar rfl) (.quant (.bvar rfl) t_inner_k))
  intro Av
  apply denote_quant_all_true (.cons Av .nil) (.quant (.bvar rfl) t_inner_k)
  intro Bv
  apply denote_quant_all_true (.cons Bv (.cons Av .nil)) t_inner_k
  intro ov
  apply denote_quant_all_true (.cons ov (.cons Bv (.cons Av .nil))) t_body
  intro kv
  -- The left side denotes the generated footprint predicate at (o, k).
  have h_lhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons Bv (.cons Av .nil))))
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.union", ()⟩
          (some (.arrow locsTy (.arrow locsTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool t_lhs
      = I.opInterp "Bool.Or" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) Av ov kv)
          (I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) Bv ov kv)
      := by
    rw [denote_app _ t_m2 (.bvar rfl), denote_app _ t_m1 (.bvar rfl),
        denote_app _ t_memop t_un2, denote_app _ t_un1 (.bvar rfl),
        denote_app _ t_unop (.bvar rfl),
        denote_op, denote_op, denote_bvar, denote_bvar, denote_bvar, denote_bvar]
    show I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
        (I.opInterp "Locs.union"
          (LMonoTy.substTyVars vt (.arrow locsTy (.arrow locsTy locsTy))) Av Bv)
        ov kv = _
    rw [h_mem_eq, h_union Av Bv]
    exact h_sel_eq _ ov kv
  -- The right side denotes the same disjunction.
  have h_rhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons Bv (.cons Av .nil))))
      (.app md (.app md (.op md ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.bvar md 3)) (.bvar md 1)) (.bvar md 0)))
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.bvar md 2)) (.bvar md 1)) (.bvar md 0))) .bool t_rhs
      = I.opInterp "Bool.Or" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) Av ov kv)
          (I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) Bv ov kv)
      := by
    rw [denote_app _ t_or1L t_mBL3, denote_app _ .op t_mAL3,
        denote_app _ t_mAL2 (.bvar rfl), denote_app _ t_mAL1 (.bvar rfl),
        denote_app _ t_memop (.bvar rfl),
        denote_app _ t_mBL2 (.bvar rfl), denote_app _ t_mBL1 (.bvar rfl),
        denote_app _ t_memop (.bvar rfl)]
    rw [denote_op, denote_op]; simp only [denote_bvar]; rfl
  exact denote_eq_true _ t_lhs t_rhs t_body (by rw [h_lhs_val, h_rhs_val])

/- Axiom audit: the proof uses only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The name is module-mangled because `Valid`
is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemUnion.0.Core.Heap.Proofs.DirectLaws.locsMemUnion_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemUnion_valid

end Core.Heap.Proofs.DirectLaws
