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

/-! # Direct heap laws: `Locs.mem_at`

The documented heap law

  `forall p : Ref, j : FieldId, o : Ref, k : FieldId ::
     Locs.mem(Locs.at(p, j), o, k) == (o == p && k == j)`

proved against the denotational semantics for any factory with the generated
`Locs` entries. `LocsMemAtFacts F` pins `Locs.mem` and `Locs..bits!` (shared
with the other membership laws) and the generated
`Locs.at(p, j) := $__heap.mkFootprint(λ o k. o == p && k == j)`.

No `Bool.And` interpretation fact is needed: both law sides funnel through the
same `Bool.And` application. The generated body's `o == p` / `k == j` and the
law's are *different* equality expressions (bound/free pairs vs. two bound
variables) with the same operand values; their denotations are identified by
classical case splits through `denote_eq_true`/`denote_eq_false`.

STATEMENT CONVENTION (every law module in `DirectLaws` follows it):
the theorem subject is the requested axiom's text verbatim through translator and
type checker — triggers included, no stripping, no paraphrase; the checker pins
the trigger-collection operator `TriggerGroup.addTrigger` at the `bool` instance. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The generated `Locs.at`, as a literal -/

/-- The body of the generated `Locs.at`:
    `$__heap.mkFootprint(λ o. λ k. o == p && k == j)`. -/
def locsAtBody (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ : CoreExprMetadata) :
    LExprM CoreLParams :=
  .app w₁
    (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
    (.abs w₃ "o" (some refTy)
      (.abs w₄ "k" (some fieldIdTy)
        (.app w₅
          (.app w₆
            (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy))))
          (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy))))))

/-- The generated `Locs.at` factory entry. -/
def locsAtFn (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ : CoreExprMetadata) :
    LFunc CoreLParams :=
  LFuncG.mk ⟨"Locs.at", ()⟩ [] false false
    [(⟨"p", ()⟩, refTy), (⟨"j", ()⟩, fieldIdTy)] locsTy
    (some (locsAtBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃))

/-! ## The factory facts the law needs -/

/-- The factory entries `Locs.mem_at` depends on, each as the literal generated
    definition with every piece of expression metadata existentially
    quantified. -/
structure LocsMemAtFacts (F : Factory CoreLParams) : Prop where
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
  /-- `Locs.at` is the generated single-location footprint, for some metadata. -/
  at_get : ∃ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃,
    F["Locs.at"]? = some (locsAtFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃)

/-! ## The law -/

/-- The documented law `Locs.mem_at`, exactly as the heap API's `#strata` block
    translates and the type checker annotates it:
    `∀ p : Ref. ∀ j : FieldId. ∀ o : Ref. ∀ k : FieldId.
       { Locs.mem(Locs.at(p, j), o, k) }
       Locs.mem(Locs.at(p, j), o, k) == (o == p && k == j)`,
    with the inner quantifier's trigger built from `Triggers.addGroup`,
    `TriggerGroup.addTrigger` (at `bool`), `TriggerGroup.empty` and `Triggers.empty`,
    and the outer quantifiers carrying the no-trigger placeholder `bvar 0`.
    Expression metadata is a parameter: the semantics never reads it. -/
def lawMemAt (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "p" (some refTy) (.bvar md 0)
    (.quant md .all "j" (some fieldIdTy) (.bvar md 0)
      (.quant md .all "o" (some refTy) (.bvar md 0)
        (.quant md .all "k" (some fieldIdTy)
          -- trigger: Triggers.addGroup (TriggerGroup.addTrigger
          --   (Locs.mem (Locs.at p j) o k) TriggerGroup.empty) Triggers.empty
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
                            (.op md ⟨"Locs.at", ()⟩
                              (some (.arrow refTy (.arrow fieldIdTy locsTy))))
                            (.bvar md 3))
                          (.bvar md 2)))
                      (.bvar md 1))
                    (.bvar md 0)))
                (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
            (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
          -- body: Locs.mem(Locs.at(p, j), o, k) == (o == p && k == j)
          (.eq md
            (.app md
              (.app md
                (.app md
                  (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                  (.app md
                    (.app md
                      (.op md ⟨"Locs.at", ()⟩
                        (some (.arrow refTy (.arrow fieldIdTy locsTy))))
                      (.bvar md 3))
                    (.bvar md 2)))
                (.bvar md 1))
              (.bvar md 0))
            (.app md
              (.app md
                (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
                (.eq md (.bvar md 1) (.bvar md 3)))
              (.eq md (.bvar md 0) (.bvar md 2)))))))

/-- `lawMemAt` is a well-typed boolean formula. -/
theorem lawMemAt_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawMemAt md) .bool :=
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
            (.app (.app .op (.eq (.bvar rfl) (.bvar rfl)))
              (.eq (.bvar rfl) (.bvar rfl)))))))

/-! ## The law is valid -/

/-- `Locs.mem_at` holds in every consistent interpretation of any factory with
    the generated `Locs` entries: membership in the single-location footprint is
    identity of both coordinates. -/
theorem locsMemAt_valid {F : Factory CoreLParams}
    (hF : LocsMemAtFacts F) (md : CoreExprMetadata) :
    Valid F (lawMemAt md) (lawMemAt_ty md) := by
  intro I vt fvarVal
  -- Destructure the factory facts.
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, hmem_get⟩ := hF.mem_get
  obtain ⟨xname, battr, ce, hbits_get, hceval⟩ := hF.bits_get
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀, w₁₁, w₁₂, w₁₃, hat_get⟩ := hF.at_get
  -- Shared pins.
  have h_mem_eq := interp_mem I hmem_get vt
  have h_sel_eq := interp_bits_selector I hbits_get hceval md vt
  have hne_jp : (⟨"j", ()⟩ : CoreIdent) ≠ ⟨"p", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  -- Pin the `Locs.at` body. The generated equations are kept as their
  -- (unreduced) denotations; they are identified with the law's below.
  have t_fvp : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.read w₁₀ ⟨"p", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_fvj : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy)) fieldIdTy := .read (fun _ hc => by simp at hc)
  have t_o1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.bvar w₉ 1) refTy := .bvar rfl
  have t_k1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.bvar w₁₂ 0) fieldIdTy := .bvar rfl
  have t_eqw1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy))) .bool := .eq t_o1 t_fvp
  have t_eqw2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy))) .bool := .eq t_k1 t_fvj
  have t_and1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy))))
      (.arrow .bool .bool) := .app .op t_eqw1
  have t_andfull : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy))))
        (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy)))) .bool :=
    .app t_and1 t_eqw2
  have t_absk : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy))))
          (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy)))))
      (.arrow fieldIdTy .bool) := .abs t_andfull
  have t_abso : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy))))
          (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy))))))
      (.arrow refTy (.arrow fieldIdTy .bool)) := .abs t_absk
  have t_atBody : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy))))
            (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy)))))))
      locsTy := .app .op t_abso
  have hat_mem : "Locs.at" ∈ F := FactoryG.getElem?_some_implies_mem hat_get
  have hat_elem : F["Locs.at"]'hat_mem = locsAtFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ :=
    FactoryG.getElem?_some_getElem hat_get
  have h_at_ic := I.interpConsistent.1 "Locs.at" hat_mem
    (locsAtBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃)
    (by rw [hat_elem]; rfl)
  rw [hat_elem] at h_at_ic
  unfold LFuncG.InterpConsistentBody at h_at_ic
  have h_at : ∀ (p : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy))
      (j : SortDenote I.tcInterp (LMonoTy.substTyVars vt fieldIdTy)),
      I.opInterp "Locs.at"
        (LMonoTy.substTyVars vt (.arrow refTy (.arrow fieldIdTy locsTy))) p j
        = I.opInterp "$__heap.mkFootprint" (LMonoTy.substTyVars vt (.arrow bitsTy locsTy))
            (fun ov kv =>
              I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
                (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
                  (fvarVal.withArgs
                    [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
                     (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
                    (.cons p (.cons j .nil)))
                  vt (.cons kv (.cons ov .nil))
                  (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy)))
                  .bool t_eqw1)
                (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
                  (fvarVal.withArgs
                    [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
                     (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
                    (.cons p (.cons j .nil)))
                  vt (.cons kv (.cons ov .nil))
                  (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy)))
                  .bool t_eqw2)) := by
    intro p j
    have h := h_at_ic vt fvarVal t_atBody (.cons p (.cons j .nil))
    have h' : I.opInterp "Locs.at"
        (LMonoTy.substTyVars vt (.arrow refTy (.arrow fieldIdTy locsTy))) p j
        = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
               (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
              (.cons p (.cons j .nil)))
            vt .nil
            (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
              (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
                (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩
                  (some (.arrow .bool (.arrow .bool .bool))))
                  (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy))))
                  (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy)))))))
            locsTy t_atBody := h
    rw [h', denote_app .nil .op t_abso, denote_op]
    have habs : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs
          [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
           (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
          (.cons p (.cons j .nil)))
        vt .nil
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy))))
            (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy))))))
        (.arrow refTy (.arrow fieldIdTy .bool)) t_abso
        = (fun ov kv =>
            I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
              (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
                (fvarVal.withArgs
                  [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
                   (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
                  (.cons p (.cons j .nil)))
                vt (.cons kv (.cons ov .nil))
                (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy)))
                .bool t_eqw1)
              (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
                (fvarVal.withArgs
                  [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
                   (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
                  (.cons p (.cons j .nil)))
                vt (.cons kv (.cons ov .nil))
                (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy)))
                .bool t_eqw2)) := by
      rw [denote_abs .nil t_absk t_abso]
      funext ov
      rw [denote_abs (.cons ov .nil) t_andfull t_absk]
      funext kv
      rw [denote_app _ t_and1 t_eqw2, denote_app _ .op t_eqw1, denote_op]
    rw [habs]
  -- Typing of the law components in the quadruple-binder context.
  have t_atop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.op md ⟨"Locs.at", ()⟩ (some (.arrow refTy (.arrow fieldIdTy locsTy))))
      (.arrow refTy (.arrow fieldIdTy locsTy)) := .op
  have t_at1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.app md (.op md ⟨"Locs.at", ()⟩
        (some (.arrow refTy (.arrow fieldIdTy locsTy)))) (.bvar md 3))
      (.arrow fieldIdTy locsTy) := .app t_atop (.bvar rfl)
  have t_at2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.app md (.app md (.op md ⟨"Locs.at", ()⟩
        (some (.arrow refTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2))
      locsTy := .app t_at1 (.bvar rfl)
  have t_memop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.arrow locsTy bitsTy) := .op
  have t_m1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.at", ()⟩
          (some (.arrow refTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
      bitsTy := .app t_memop t_at2
  have t_m2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.at", ()⟩
          (some (.arrow refTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.arrow fieldIdTy .bool) := .app t_m1 (.bvar rfl)
  have t_lhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.at", ()⟩
          (some (.arrow refTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool := .app t_m2 (.bvar rfl)
  have t_oL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.bvar md 1) refTy := .bvar rfl
  have t_pL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.bvar md 3) refTy := .bvar rfl
  have t_kL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.bvar md 0) fieldIdTy := .bvar rfl
  have t_jL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.bvar md 2) fieldIdTy := .bvar rfl
  have t_eqL1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.eq md (.bvar md 1) (.bvar md 3)) .bool := .eq t_oL t_pL
  have t_eqL2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.eq md (.bvar md 0) (.bvar md 2)) .bool := .eq t_kL t_jL
  have t_and1L : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.eq md (.bvar md 1) (.bvar md 3))) (.arrow .bool .bool) := .app .op t_eqL1
  have t_rhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.app md (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.eq md (.bvar md 1) (.bvar md 3))) (.eq md (.bvar md 0) (.bvar md 2)))
      .bool := .app t_and1L t_eqL2
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, refTy]
      (.eq md
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.app md (.app md (.op md ⟨"Locs.at", ()⟩
            (some (.arrow refTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
          (.bvar md 1)) (.bvar md 0))
        (.app md (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.eq md (.bvar md 1) (.bvar md 3))) (.eq md (.bvar md 0) (.bvar md 2))))
      .bool := .eq t_lhs t_rhs
  have t_trigger : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy,
      refTy, fieldIdTy, refTy]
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
                        (.op md ⟨"Locs.at", ()⟩
                          (some (.arrow refTy (.arrow fieldIdTy locsTy))))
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
      fieldIdTy, refTy]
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
                          (.op md ⟨"Locs.at", ()⟩
                            (some (.arrow refTy (.arrow fieldIdTy locsTy))))
                          (.bvar md 3))
                        (.bvar md 2)))
                    (.bvar md 1))
                  (.bvar md 0)))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        (.eq md
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.app md (.app md (.op md ⟨"Locs.at", ()⟩
              (some (.arrow refTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
            (.bvar md 1)) (.bvar md 0))
          (.app md (.app md (.op md ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.eq md (.bvar md 1) (.bvar md 3))) (.eq md (.bvar md 0) (.bvar md 2)))))
      .bool := .quant t_trigger t_body
  -- Unfold the law and evaluate.
  unfold lawMemAt
  apply denote_quant_all_true .nil (.quant (.bvar rfl) (.quant (.bvar rfl) t_inner_k))
  intro pv
  apply denote_quant_all_true (.cons pv .nil) (.quant (.bvar rfl) t_inner_k)
  intro jv
  apply denote_quant_all_true (.cons jv (.cons pv .nil)) t_inner_k
  intro ov
  apply denote_quant_all_true (.cons ov (.cons jv (.cons pv .nil))) t_body
  intro kv
  -- The left side denotes the generated footprint predicate at (o, k).
  have h_lhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons pv .nil))))
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.at", ()⟩
          (some (.arrow refTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool t_lhs
      = I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
               (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
              (.cons pv (.cons jv .nil)))
            vt (.cons kv (.cons ov .nil))
            (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy)))
            .bool t_eqw1)
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
               (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
              (.cons pv (.cons jv .nil)))
            vt (.cons kv (.cons ov .nil))
            (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy)))
            .bool t_eqw2) := by
    rw [denote_app _ t_m2 (.bvar rfl), denote_app _ t_m1 (.bvar rfl),
        denote_app _ t_memop t_at2, denote_app _ t_at1 (.bvar rfl),
        denote_app _ t_atop (.bvar rfl),
        denote_op, denote_op, denote_bvar, denote_bvar, denote_bvar, denote_bvar]
    show I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
        (I.opInterp "Locs.at"
          (LMonoTy.substTyVars vt (.arrow refTy (.arrow fieldIdTy locsTy))) pv jv)
        ov kv = _
    rw [h_mem_eq, h_at pv jv]
    exact h_sel_eq _ ov kv
  -- The right side denotes the same conjunction, with the law's equations.
  have h_rhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons pv .nil))))
      (.app md (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.eq md (.bvar md 1) (.bvar md 3))) (.eq md (.bvar md 0) (.bvar md 2)))
      .bool t_rhs
      = I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
            (.cons kv (.cons ov (.cons jv (.cons pv .nil))))
            (.eq md (.bvar md 1) (.bvar md 3)) .bool t_eqL1)
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
            (.cons kv (.cons ov (.cons jv (.cons pv .nil))))
            (.eq md (.bvar md 0) (.bvar md 2)) .bool t_eqL2) := by
    rw [denote_app _ t_and1L t_eqL2, denote_app _ .op t_eqL1, denote_op]
  -- The equation pairs have the same operand values (classical case splits).
  have hov1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons pv (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil)) (.bvar w₉ 1) refTy t_o1 = ov := by
    rw [denote_bvar]; rfl
  have hpv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons pv (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil))
      (.read w₁₀ ⟨"p", ()⟩ (some refTy)) refTy t_fvp = pv := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons pv (.cons jv .nil))) ⟨"p", ()⟩ (LMonoTy.substTyVars vt refTy) = pv
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"p", ()⟩ (LMonoTy.substTyVars vt refTy)
      [(⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)] pv (.cons jv .nil)
  have hkv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons pv (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil)) (.bvar w₁₂ 0) fieldIdTy t_k1 = kv := by
    rw [denote_bvar]; rfl
  have hjv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons pv (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil))
      (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy)) fieldIdTy t_fvj = jv := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons pv (.cons jv .nil))) ⟨"j", ()⟩ (LMonoTy.substTyVars vt fieldIdTy) = jv
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_jp]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"j", ()⟩
      (LMonoTy.substTyVars vt fieldIdTy) [] jv .nil
  have hov2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons pv .nil))))
      (.bvar md 1) refTy t_oL = ov := by
    rw [denote_bvar]; rfl
  have hpv2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons pv .nil))))
      (.bvar md 3) refTy t_pL = pv := by
    rw [denote_bvar]; rfl
  have hkv2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons pv .nil))))
      (.bvar md 0) fieldIdTy t_kL = kv := by
    rw [denote_bvar]; rfl
  have hjv2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons pv .nil))))
      (.bvar md 2) fieldIdTy t_jL = jv := by
    rw [denote_bvar]; rfl
  have hE1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons pv (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil))
      (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ (some refTy))) .bool t_eqw1
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
          (.cons kv (.cons ov (.cons jv (.cons pv .nil))))
          (.eq md (.bvar md 1) (.bvar md 3)) .bool t_eqL1 := by
    rcases Classical.em (ov = pv) with hop | hop
    · rw [denote_eq_true _ t_o1 t_fvp t_eqw1 (by rw [hov1, hpv1]; exact hop),
          denote_eq_true _ t_oL t_pL t_eqL1 (by rw [hov2, hpv2]; exact hop)]
    · rw [denote_eq_false _ t_o1 t_fvp t_eqw1 (by rw [hov1, hpv1]; exact hop),
          denote_eq_false _ t_oL t_pL t_eqL1 (by rw [hov2, hpv2]; exact hop)]
  have hE2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons pv (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil))
      (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ (some fieldIdTy))) .bool t_eqw2
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
          (.cons kv (.cons ov (.cons jv (.cons pv .nil))))
          (.eq md (.bvar md 0) (.bvar md 2)) .bool t_eqL2 := by
    rcases Classical.em (kv = jv) with hkj | hkj
    · rw [denote_eq_true _ t_k1 t_fvj t_eqw2 (by rw [hkv1, hjv1]; exact hkj),
          denote_eq_true _ t_kL t_jL t_eqL2 (by rw [hkv2, hjv2]; exact hkj)]
    · rw [denote_eq_false _ t_k1 t_fvj t_eqw2 (by rw [hkv1, hjv1]; exact hkj),
          denote_eq_false _ t_kL t_jL t_eqL2 (by rw [hkv2, hjv2]; exact hkj)]
  exact denote_eq_true _ t_lhs t_rhs t_body (by rw [h_lhs_val, h_rhs_val, hE1, hE2])

/- Axiom audit: the proof uses only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The name is module-mangled because `Valid`
is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemAt.0.Core.Heap.Proofs.DirectLaws.locsMemAt_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemAt_valid

end Core.Heap.Proofs.DirectLaws
