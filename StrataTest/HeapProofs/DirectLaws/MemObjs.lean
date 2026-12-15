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

/-! # Direct heap laws: `Locs.mem_objs`

The documented heap law

  `forall s : Map Ref bool, j : FieldId, o : Ref, k : FieldId ::
     Locs.mem(Locs.objs(s, j), o, k) == (s[o] && k == j)`

proved against the denotational semantics for any factory with the generated
`Locs` entries. `LocsMemObjsFacts F` pins `Locs.mem` and `Locs..bits!` (shared
with the other membership laws) and the generated
`Locs.objs(s, j) := $__heap.mkFootprint(λ o k. s[o] && k == j)`.

No `Bool.And` or Map-theory facts are needed: both law sides funnel through the
same `Bool.And` and `select` applications (the table read cancels, so no Map
machinery is pinned). The generated body's `k == j` and the law's are
*different* equality expressions with the same operand values; their
denotations are identified by a classical case split.

STATEMENT CONVENTION (every law module in `DirectLaws` follows it):
the theorem subject is the requested axiom's text verbatim through translator and
type checker — triggers included, no stripping, no paraphrase; the checker pins
the trigger-collection operator `TriggerGroup.addTrigger` at the `bool` instance. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-- The membership-table type `Map Ref bool` of the `Locs.objs` argument. -/
abbrev mapRefBoolTy : LMonoTy := .tcons "Map" [refTy, .bool]

/-! ## The generated `Locs.objs`, as a literal -/

/-- The body of the generated `Locs.objs`:
    `$__heap.mkFootprint(λ o. λ k. select(s, o) && k == j)`. -/
def locsObjsBody
    (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ : CoreExprMetadata) :
    LExprM CoreLParams :=
  .app w₁
    (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
    (.abs w₃ "o" (some refTy)
      (.abs w₄ "k" (some fieldIdTy)
        (.app w₅
          (.app w₆
            (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₈
              (.app w₉
                (.op w₁₀ ⟨"select", ()⟩ (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
                (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy)))
              (.bvar w₁₂ 1)))
          (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy))))))

/-- The generated `Locs.objs` factory entry. -/
def locsObjsFn
    (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ : CoreExprMetadata) :
    LFunc CoreLParams :=
  LFuncG.mk ⟨"Locs.objs", ()⟩ [] false false
    [(⟨"s", ()⟩, mapRefBoolTy), (⟨"j", ()⟩, fieldIdTy)] locsTy
    (some (locsObjsBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅))

/-! ## The factory facts the law needs -/

/-- The factory entries `Locs.mem_objs` depends on, each as the literal generated
    definition with every piece of expression metadata existentially
    quantified. -/
structure LocsMemObjsFacts (F : Factory CoreLParams) : Prop where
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
  /-- `Locs.objs` is the generated per-field object-set footprint, for some
      metadata. -/
  objs_get : ∃ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅,
    F["Locs.objs"]? = some (locsObjsFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅)

/-! ## The law -/

/-- The documented law `Locs.mem_objs`, exactly as the heap API's `#strata` block
    translates and the type checker annotates it:
    `∀ s : Map Ref bool. ∀ j : FieldId. ∀ o : Ref. ∀ k : FieldId.
       { Locs.mem(Locs.objs(s, j), o, k) }
       Locs.mem(Locs.objs(s, j), o, k) == (s[o] && k == j)`,
    with the inner quantifier's trigger built from `Triggers.addGroup`,
    `TriggerGroup.addTrigger` (at `bool`), `TriggerGroup.empty` and `Triggers.empty`,
    and the outer quantifiers carrying the no-trigger placeholder `bvar 0`.
    Expression metadata is a parameter: the semantics never reads it. -/
def lawMemObjs (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "s" (some mapRefBoolTy) (.bvar md 0)
    (.quant md .all "j" (some fieldIdTy) (.bvar md 0)
      (.quant md .all "o" (some refTy) (.bvar md 0)
        (.quant md .all "k" (some fieldIdTy)
          -- trigger: Triggers.addGroup (TriggerGroup.addTrigger
          --   (Locs.mem (Locs.objs s j) o k) TriggerGroup.empty) Triggers.empty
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
                            (.op md ⟨"Locs.objs", ()⟩
                              (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy))))
                            (.bvar md 3))
                          (.bvar md 2)))
                      (.bvar md 1))
                    (.bvar md 0)))
                (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
            (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
          -- body: Locs.mem(Locs.objs(s, j), o, k) == (s[o] && k == j)
          (.eq md
            (.app md
              (.app md
                (.app md
                  (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                  (.app md
                    (.app md
                      (.op md ⟨"Locs.objs", ()⟩
                        (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy))))
                      (.bvar md 3))
                    (.bvar md 2)))
                (.bvar md 1))
              (.bvar md 0))
            (.app md
              (.app md
                (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
                (.app md
                  (.app md
                    (.op md ⟨"select", ()⟩
                      (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
                    (.bvar md 3))
                  (.bvar md 1)))
              (.eq md (.bvar md 0) (.bvar md 2)))))))

/-- `lawMemObjs` is a well-typed boolean formula. -/
theorem lawMemObjs_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawMemObjs md) .bool :=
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
            (.app (.app .op (.app (.app .op (.bvar rfl)) (.bvar rfl)))
              (.eq (.bvar rfl) (.bvar rfl)))))))

/-! ## The law is valid -/

/-- `Locs.mem_objs` holds in every consistent interpretation of any factory with
    the generated `Locs` entries: membership in the object-set footprint is the
    table read at exactly that field. -/
theorem locsMemObjs_valid {F : Factory CoreLParams}
    (hF : LocsMemObjsFacts F) (md : CoreExprMetadata) :
    Valid F (lawMemObjs md) (lawMemObjs_ty md) := by
  intro I vt fvarVal
  -- Destructure the factory facts.
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, hmem_get⟩ := hF.mem_get
  obtain ⟨xname, battr, ce, hbits_get, hceval⟩ := hF.bits_get
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀, w₁₁, w₁₂, w₁₃, w₁₄, w₁₅, hos_get⟩ :=
    hF.objs_get
  -- Shared pins.
  have h_mem_eq := interp_mem I hmem_get vt
  have h_sel_eq := interp_bits_selector I hbits_get hceval md vt
  have hne_js : (⟨"j", ()⟩ : CoreIdent) ≠ ⟨"s", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  -- Pin the `Locs.objs` body. The table read reduces to the same `select`
  -- application the law uses; the generated `k == j` is kept as its (unreduced)
  -- denotation and identified with the law's below.
  have t_fvs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy)) mapRefBoolTy := .read (fun _ hc => by simp at hc)
  have t_fvj : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy)) fieldIdTy := .read (fun _ hc => by simp at hc)
  have t_k1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.bvar w₁₄ 0) fieldIdTy := .bvar rfl
  have t_eqw : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy))) .bool := .eq t_k1 t_fvj
  have t_selop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.op w₁₀ ⟨"select", ()⟩ (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
      (.arrow mapRefBoolTy (.arrow refTy .bool)) := .op
  have t_sel1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₉ (.op w₁₀ ⟨"select", ()⟩ (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
        (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy)))
      (.arrow refTy .bool) := .app t_selop t_fvs
  have t_sel2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₈ (.app w₉ (.op w₁₀ ⟨"select", ()⟩
        (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
        (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy))) (.bvar w₁₂ 1))
      .bool := .app t_sel1 (.bvar rfl)
  have t_and1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app w₈ (.app w₉ (.op w₁₀ ⟨"select", ()⟩
          (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
          (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy))) (.bvar w₁₂ 1)))
      (.arrow .bool .bool) := .app .op t_sel2
  have t_andfull : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app w₈ (.app w₉ (.op w₁₀ ⟨"select", ()⟩
          (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
          (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy))) (.bvar w₁₂ 1)))
        (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy)))) .bool :=
    .app t_and1 t_eqw
  have t_absk : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app w₈ (.app w₉ (.op w₁₀ ⟨"select", ()⟩
            (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
            (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy))) (.bvar w₁₂ 1)))
          (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy)))))
      (.arrow fieldIdTy .bool) := .abs t_andfull
  have t_abso : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
        (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app w₈ (.app w₉ (.op w₁₀ ⟨"select", ()⟩
            (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
            (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy))) (.bvar w₁₂ 1)))
          (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy))))))
      (.arrow refTy (.arrow fieldIdTy .bool)) := .abs t_absk
  have t_osBody : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₈ (.app w₉ (.op w₁₀ ⟨"select", ()⟩
              (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
              (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy))) (.bvar w₁₂ 1)))
            (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy)))))))
      locsTy := .app .op t_abso
  have hos_mem : "Locs.objs" ∈ F := FactoryG.getElem?_some_implies_mem hos_get
  have hos_elem : F["Locs.objs"]'hos_mem
      = locsObjsFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ :=
    FactoryG.getElem?_some_getElem hos_get
  have h_os_ic := I.interpConsistent.1 "Locs.objs" hos_mem
    (locsObjsBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅)
    (by rw [hos_elem]; rfl)
  rw [hos_elem] at h_os_ic
  unfold LFuncG.InterpConsistentBody at h_os_ic
  have h_objs : ∀ (s : SortDenote I.tcInterp (LMonoTy.substTyVars vt mapRefBoolTy))
      (j : SortDenote I.tcInterp (LMonoTy.substTyVars vt fieldIdTy)),
      I.opInterp "Locs.objs"
        (LMonoTy.substTyVars vt (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy))) s j
        = I.opInterp "$__heap.mkFootprint" (LMonoTy.substTyVars vt (.arrow bitsTy locsTy))
            (fun ov kv =>
              I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
                (I.opInterp "select"
                  (LMonoTy.substTyVars vt (.arrow mapRefBoolTy (.arrow refTy .bool))) s ov)
                (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
                  (fvarVal.withArgs
                    [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
                     (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
                    (.cons s (.cons j .nil)))
                  vt (.cons kv (.cons ov .nil))
                  (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy)))
                  .bool t_eqw)) := by
    intro s j
    have h := h_os_ic vt fvarVal t_osBody (.cons s (.cons j .nil))
    have h' : I.opInterp "Locs.objs"
        (LMonoTy.substTyVars vt (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy))) s j
        = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
               (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
              (.cons s (.cons j .nil)))
            vt .nil
            (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
              (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
                (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩
                  (some (.arrow .bool (.arrow .bool .bool))))
                  (.app w₈ (.app w₉ (.op w₁₀ ⟨"select", ()⟩
                    (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
                    (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy))) (.bvar w₁₂ 1)))
                  (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy)))))))
            locsTy t_osBody := h
    rw [h', denote_app .nil .op t_abso, denote_op]
    have habs : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs
          [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
           (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
          (.cons s (.cons j .nil)))
        vt .nil
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.app w₅ (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.app w₈ (.app w₉ (.op w₁₀ ⟨"select", ()⟩
              (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
              (.read w₁₁ ⟨"s", ()⟩ (some mapRefBoolTy))) (.bvar w₁₂ 1)))
            (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy))))))
        (.arrow refTy (.arrow fieldIdTy .bool)) t_abso
        = (fun ov kv =>
            I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
              (I.opInterp "select"
                (LMonoTy.substTyVars vt (.arrow mapRefBoolTy (.arrow refTy .bool))) s ov)
              (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
                (fvarVal.withArgs
                  [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
                   (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
                  (.cons s (.cons j .nil)))
                vt (.cons kv (.cons ov .nil))
                (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy)))
                .bool t_eqw)) := by
      rw [denote_abs .nil t_absk t_abso]
      funext ov
      rw [denote_abs (.cons ov .nil) t_andfull t_absk]
      funext kv
      rw [denote_app _ t_and1 t_eqw, denote_app _ .op t_sel2,
          denote_app _ t_sel1 (.bvar rfl), denote_app _ t_selop t_fvs,
          denote_op, denote_op, denote_bvar, denote_fvar]
      show I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "select"
            (LMonoTy.substTyVars vt (.arrow mapRefBoolTy (.arrow refTy .bool)))
            ((fvarVal.withArgs
              [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
               (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
              (.cons s (.cons j .nil))) ⟨"s", ()⟩ (LMonoTy.substTyVars vt mapRefBoolTy)) ov)
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
               (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
              (.cons s (.cons j .nil)))
            vt (.cons kv (.cons ov .nil))
            (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy)))
            .bool t_eqw) = _
      rw [IdentInterp.withArgs_cons_self fvarVal ⟨"s", ()⟩
        (LMonoTy.substTyVars vt mapRefBoolTy)
        [(⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)] s (.cons j .nil)]
    rw [habs]
  -- Typing of the law components in the quadruple-binder context.
  have t_osop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.op md ⟨"Locs.objs", ()⟩ (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy))))
      (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy)) := .op
  have t_os1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.app md (.op md ⟨"Locs.objs", ()⟩
        (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy)))) (.bvar md 3))
      (.arrow fieldIdTy locsTy) := .app t_osop (.bvar rfl)
  have t_os2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.app md (.app md (.op md ⟨"Locs.objs", ()⟩
        (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2))
      locsTy := .app t_os1 (.bvar rfl)
  have t_memop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.arrow locsTy bitsTy) := .op
  have t_m1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.objs", ()⟩
          (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
      bitsTy := .app t_memop t_os2
  have t_m2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.objs", ()⟩
          (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.arrow fieldIdTy .bool) := .app t_m1 (.bvar rfl)
  have t_lhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.objs", ()⟩
          (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool := .app t_m2 (.bvar rfl)
  have t_sLop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.op md ⟨"select", ()⟩ (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
      (.arrow mapRefBoolTy (.arrow refTy .bool)) := .op
  have t_sL1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.app md (.op md ⟨"select", ()⟩ (some (.arrow mapRefBoolTy (.arrow refTy .bool))))
        (.bvar md 3)) (.arrow refTy .bool) := .app t_sLop (.bvar rfl)
  have t_sL2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.app md (.app md (.op md ⟨"select", ()⟩
        (some (.arrow mapRefBoolTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1))
      .bool := .app t_sL1 (.bvar rfl)
  have t_kL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.bvar md 0) fieldIdTy := .bvar rfl
  have t_jL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.bvar md 2) fieldIdTy := .bvar rfl
  have t_eqL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.eq md (.bvar md 0) (.bvar md 2)) .bool := .eq t_kL t_jL
  have t_and1L : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app md (.app md (.op md ⟨"select", ()⟩
          (some (.arrow mapRefBoolTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1)))
      (.arrow .bool .bool) := .app .op t_sL2
  have t_rhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.app md (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app md (.app md (.op md ⟨"select", ()⟩
          (some (.arrow mapRefBoolTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1)))
        (.eq md (.bvar md 0) (.bvar md 2))) .bool := .app t_and1L t_eqL
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      fieldIdTy, mapRefBoolTy]
      (.eq md
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.app md (.app md (.op md ⟨"Locs.objs", ()⟩
            (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy)))) (.bvar md 3))
            (.bvar md 2)))
          (.bvar md 1)) (.bvar md 0))
        (.app md (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app md (.app md (.op md ⟨"select", ()⟩
            (some (.arrow mapRefBoolTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1)))
          (.eq md (.bvar md 0) (.bvar md 2)))) .bool := .eq t_lhs t_rhs
  have t_trigger : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy,
      refTy, fieldIdTy, mapRefBoolTy]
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
                        (.op md ⟨"Locs.objs", ()⟩
                          (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy))))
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
      fieldIdTy, mapRefBoolTy]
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
                          (.op md ⟨"Locs.objs", ()⟩
                            (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy))))
                          (.bvar md 3))
                        (.bvar md 2)))
                    (.bvar md 1))
                  (.bvar md 0)))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        (.eq md
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.app md (.app md (.op md ⟨"Locs.objs", ()⟩
              (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy)))) (.bvar md 3))
              (.bvar md 2)))
            (.bvar md 1)) (.bvar md 0))
          (.app md (.app md (.op md ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool))))
            (.app md (.app md (.op md ⟨"select", ()⟩
              (some (.arrow mapRefBoolTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1)))
            (.eq md (.bvar md 0) (.bvar md 2)))))
      .bool := .quant t_trigger t_body
  -- Unfold the law and evaluate.
  unfold lawMemObjs
  apply denote_quant_all_true .nil (.quant (.bvar rfl) (.quant (.bvar rfl) t_inner_k))
  intro sv
  apply denote_quant_all_true (.cons sv .nil) (.quant (.bvar rfl) t_inner_k)
  intro jv
  apply denote_quant_all_true (.cons jv (.cons sv .nil)) t_inner_k
  intro ov
  apply denote_quant_all_true (.cons ov (.cons jv (.cons sv .nil))) t_body
  intro kv
  -- The left side denotes the generated footprint predicate at (o, k).
  have h_lhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons sv .nil))))
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.app md (.op md ⟨"Locs.objs", ()⟩
          (some (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy)))) (.bvar md 3)) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool t_lhs
      = I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "select"
            (LMonoTy.substTyVars vt (.arrow mapRefBoolTy (.arrow refTy .bool))) sv ov)
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
               (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
              (.cons sv (.cons jv .nil)))
            vt (.cons kv (.cons ov .nil))
            (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy)))
            .bool t_eqw) := by
    rw [denote_app _ t_m2 (.bvar rfl), denote_app _ t_m1 (.bvar rfl),
        denote_app _ t_memop t_os2, denote_app _ t_os1 (.bvar rfl),
        denote_app _ t_osop (.bvar rfl),
        denote_op, denote_op, denote_bvar, denote_bvar, denote_bvar, denote_bvar]
    show I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
        (I.opInterp "Locs.objs"
          (LMonoTy.substTyVars vt (.arrow mapRefBoolTy (.arrow fieldIdTy locsTy))) sv jv)
        ov kv = _
    rw [h_mem_eq, h_objs sv jv]
    exact h_sel_eq _ ov kv
  -- The right side denotes the same conjunction, with the law's `k == j`.
  have h_rhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons sv .nil))))
      (.app md (.app md (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app md (.app md (.op md ⟨"select", ()⟩
          (some (.arrow mapRefBoolTy (.arrow refTy .bool)))) (.bvar md 3)) (.bvar md 1)))
        (.eq md (.bvar md 0) (.bvar md 2))) .bool t_rhs
      = I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
          (I.opInterp "select"
            (LMonoTy.substTyVars vt (.arrow mapRefBoolTy (.arrow refTy .bool))) sv ov)
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
            (.cons kv (.cons ov (.cons jv (.cons sv .nil))))
            (.eq md (.bvar md 0) (.bvar md 2)) .bool t_eqL) := by
    rw [denote_app _ t_and1L t_eqL, denote_app _ .op t_sL2,
        denote_app _ t_sL1 (.bvar rfl), denote_app _ t_sLop (.bvar rfl),
        denote_op, denote_op, denote_bvar, denote_bvar]
    rfl
  -- The two `k == j` expressions have the same operand values (classical case
  -- split).
  have hkv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons sv (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil)) (.bvar w₁₄ 0) fieldIdTy t_k1 = kv := by
    rw [denote_bvar]; rfl
  have hjv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons sv (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil))
      (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy)) fieldIdTy t_fvj = jv := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons sv (.cons jv .nil))) ⟨"j", ()⟩ (LMonoTy.substTyVars vt fieldIdTy) = jv
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_js]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"j", ()⟩
      (LMonoTy.substTyVars vt fieldIdTy) [] jv .nil
  have hkv2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons sv .nil))))
      (.bvar md 0) fieldIdTy t_kL = kv := by
    rw [denote_bvar]; rfl
  have hjv2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons jv (.cons sv .nil))))
      (.bvar md 2) fieldIdTy t_jL = jv := by
    rw [denote_bvar]; rfl
  have hE : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"s", ()⟩, LMonoTy.substTyVars vt mapRefBoolTy),
         (⟨"j", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons sv (.cons jv .nil)))
      vt (.cons kv (.cons ov .nil))
      (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ (some fieldIdTy))) .bool t_eqw
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
          (.cons kv (.cons ov (.cons jv (.cons sv .nil))))
          (.eq md (.bvar md 0) (.bvar md 2)) .bool t_eqL := by
    rcases Classical.em (kv = jv) with hkj | hkj
    · rw [denote_eq_true _ t_k1 t_fvj t_eqw (by rw [hkv1, hjv1]; exact hkj),
          denote_eq_true _ t_kL t_jL t_eqL (by rw [hkv2, hjv2]; exact hkj)]
    · rw [denote_eq_false _ t_k1 t_fvj t_eqw (by rw [hkv1, hjv1]; exact hkj),
          denote_eq_false _ t_kL t_jL t_eqL (by rw [hkv2, hjv2]; exact hkj)]
  exact denote_eq_true _ t_lhs t_rhs t_body (by rw [h_lhs_val, h_rhs_val, hE])

/- Axiom audit: the proof uses only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The name is module-mangled because `Valid`
is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemObjs.0.Core.Heap.Proofs.DirectLaws.locsMemObjs_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemObjs_valid

end Core.Heap.Proofs.DirectLaws
