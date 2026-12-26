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

/-! # Direct heap laws: `Locs.mem_object`

The documented heap law

  `forall p : Ref, o : Ref, k : FieldId ::
     Locs.mem(Locs.object(p), o, k) == (o == p)`

proved against the denotational semantics for any factory with the generated
`Locs` entries. `LocsMemObjectFacts F` pins `Locs.mem` and `Locs..bits!`
(shared with the other membership laws) and the generated
`Locs.object(p) := $__heap.mkFootprint(λ o k. o == p)`.

No operator interpretation facts are needed: the one law-side operator pair,
the `o == p` equations, are *different* equality expressions (a bound/free
pair in the body vs. two bound variables in the law) with the same operand
values; their denotations are identified by a classical case split through
`denote_eq_true`/`denote_eq_false`.

STATEMENT CONVENTION (every law module in `DirectLaws` follows it):
the theorem subject is the requested axiom's text verbatim through translator and
type checker — triggers included, no stripping, no paraphrase; the checker pins
the trigger-collection operator `TriggerGroup.addTrigger` at the `bool` instance. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The generated `Locs.object`, as a literal -/

/-- The body of the generated `Locs.object`:
    `$__heap.mkFootprint(λ o. λ k. o == p)`. -/
def locsObjectBody (w₁ w₂ w₃ w₄ w₅ w₆ w₇ : CoreExprMetadata) : LExprM CoreLParams :=
  .app w₁
    (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
    (.abs w₃ "o" (some refTy)
      (.abs w₄ "k" (some fieldIdTy)
        (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy)))))

/-- The generated `Locs.object` factory entry. -/
def locsObjectFn (w₁ w₂ w₃ w₄ w₅ w₆ w₇ : CoreExprMetadata) : LFunc CoreLParams :=
  LFuncG.mk ⟨"Locs.object", ()⟩ [] false false [(⟨"p", ()⟩, refTy)] locsTy
    (some (locsObjectBody w₁ w₂ w₃ w₄ w₅ w₆ w₇))

/-! ## The factory facts the law needs -/

/-- The factory entries `Locs.mem_object` depends on, each as the literal
    generated definition with every piece of expression metadata existentially
    quantified. -/
structure LocsMemObjectFacts (F : Factory CoreLParams) : Prop where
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
  /-- `Locs.object` is the generated whole-object footprint, for some metadata. -/
  object_get : ∃ w₁ w₂ w₃ w₄ w₅ w₆ w₇,
    F["Locs.object"]? = some (locsObjectFn w₁ w₂ w₃ w₄ w₅ w₆ w₇)

/-! ## The law -/

/-- The documented law `Locs.mem_object`, exactly as the heap API's `#strata`
    block translates and the type checker annotates it:
    `∀ p : Ref. ∀ o : Ref. ∀ k : FieldId.
       { Locs.mem(Locs.object(p), o, k) }
       Locs.mem(Locs.object(p), o, k) == (o == p)`,
    with the inner quantifier's trigger built from `Triggers.addGroup`,
    `TriggerGroup.addTrigger` (at `bool`), `TriggerGroup.empty` and `Triggers.empty`,
    and the outer quantifiers carrying the no-trigger placeholder `bvar 0`.
    Expression metadata is a parameter: the semantics never reads it. -/
def lawMemObject (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "p" (some refTy) (.bvar md 0)
    (.quant md .all "o" (some refTy) (.bvar md 0)
      (.quant md .all "k" (some fieldIdTy)
        -- trigger: Triggers.addGroup (TriggerGroup.addTrigger
        --   (Locs.mem (Locs.object p) o k) TriggerGroup.empty) Triggers.empty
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
                        (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy)))
                        (.bvar md 2)))
                    (.bvar md 1))
                  (.bvar md 0)))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        -- body: Locs.mem(Locs.object(p), o, k) == (o == p)
        (.eq md
          (.app md
            (.app md
              (.app md
                (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                (.app md
                  (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy)))
                  (.bvar md 2)))
              (.bvar md 1))
            (.bvar md 0))
          (.eq md (.bvar md 1) (.bvar md 2)))))

/-- `lawMemObject` is a well-typed boolean formula. -/
theorem lawMemObject_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawMemObject md) .bool :=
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
          (.eq (.bvar rfl) (.bvar rfl)))))

/-! ## The law is valid -/

/-- `Locs.mem_object` holds in every consistent interpretation of any factory
    with the generated `Locs` entries: membership in the whole-object footprint
    is identity of the object. -/
theorem locsMemObject_valid {F : Factory CoreLParams}
    (hF : LocsMemObjectFacts F) (md : CoreExprMetadata) :
    Valid F (lawMemObject md) (lawMemObject_ty md) := by
  intro I vt fvarVal
  -- Destructure the factory facts.
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, hmem_get⟩ := hF.mem_get
  obtain ⟨xname, battr, ce, hbits_get, hceval⟩ := hF.bits_get
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, hob_get⟩ := hF.object_get
  -- Shared pins.
  have h_mem_eq := interp_mem I hmem_get vt
  have h_sel_eq := interp_bits_selector I hbits_get hceval md vt
  -- Pin the `Locs.object` body. The generated `o == p` is kept as its
  -- (unreduced) denotation; it is identified with the law's `o == p` below.
  have t_fvp : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.read w₇ ⟨"p", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_o1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.bvar w₆ 1) refTy := .bvar rfl
  have t_eqw : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy))) .bool := .eq t_o1 t_fvp
  have t_absk : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.abs w₄ "k" (some fieldIdTy)
        (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy))))
      (.arrow fieldIdTy .bool) := .abs t_eqw
  have t_abso : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
        (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy)))))
      (.arrow refTy (.arrow fieldIdTy .bool)) := .abs t_absk
  have t_obBody : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy))))))
      locsTy := .app .op t_abso
  have hob_mem : "Locs.object" ∈ F := FactoryG.getElem?_some_implies_mem hob_get
  have hob_elem : F["Locs.object"]'hob_mem = locsObjectFn w₁ w₂ w₃ w₄ w₅ w₆ w₇ :=
    FactoryG.getElem?_some_getElem hob_get
  have h_ob_ic := I.interpConsistent.1 "Locs.object" hob_mem
    (locsObjectBody w₁ w₂ w₃ w₄ w₅ w₆ w₇)
    (by rw [hob_elem]; rfl)
  rw [hob_elem] at h_ob_ic
  unfold LFuncG.InterpConsistentBody at h_ob_ic
  have h_obj : ∀ (p : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy)),
      I.opInterp "Locs.object" (LMonoTy.substTyVars vt (.arrow refTy locsTy)) p
        = I.opInterp "$__heap.mkFootprint" (LMonoTy.substTyVars vt (.arrow bitsTy locsTy))
            (fun ov kv =>
              LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
                (fvarVal.withArgs [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy)] (.cons p .nil))
                vt (.cons kv (.cons ov .nil))
                (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy)))
                .bool t_eqw) := by
    intro p
    have h := h_ob_ic vt fvarVal t_obBody (.cons p .nil)
    have h' : I.opInterp "Locs.object" (LMonoTy.substTyVars vt (.arrow refTy locsTy)) p
        = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy)] (.cons p .nil))
            vt .nil
            (.app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
              (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
                (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy))))))
            locsTy t_obBody := h
    rw [h', denote_app .nil .op t_abso, denote_op]
    have habs : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy)] (.cons p .nil))
        vt .nil
        (.abs w₃ "o" (some refTy) (.abs w₄ "k" (some fieldIdTy)
          (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy)))))
        (.arrow refTy (.arrow fieldIdTy .bool)) t_abso
        = (fun ov kv =>
            LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
              (fvarVal.withArgs [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy)] (.cons p .nil))
              vt (.cons kv (.cons ov .nil))
              (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy)))
              .bool t_eqw) := by
      rw [denote_abs .nil t_absk t_abso]
      funext ov
      rw [denote_abs (.cons ov .nil) t_eqw t_absk]
    rw [habs]
  -- Typing of the law components in the triple-binder context.
  have t_obop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      refTy]
      (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy)))
      (.arrow refTy locsTy) := .op
  have t_ob1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      refTy]
      (.app md (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy))) (.bvar md 2))
      locsTy := .app t_obop (.bvar rfl)
  have t_memop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      refTy]
      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.arrow locsTy bitsTy) := .op
  have t_m1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      refTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy))) (.bvar md 2)))
      bitsTy := .app t_memop t_ob1
  have t_m2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      refTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy))) (.bvar md 2)))
        (.bvar md 1)) (.arrow fieldIdTy .bool) := .app t_m1 (.bvar rfl)
  have t_lhs : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      refTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy))) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool := .app t_m2 (.bvar rfl)
  have t_o2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      refTy]
      (.bvar md 1) refTy := .bvar rfl
  have t_p2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      refTy]
      (.bvar md 2) refTy := .bvar rfl
  have t_eqL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      refTy]
      (.eq md (.bvar md 1) (.bvar md 2)) .bool := .eq t_o2 t_p2
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      refTy]
      (.eq md
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.app md (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy))) (.bvar md 2)))
          (.bvar md 1)) (.bvar md 0))
        (.eq md (.bvar md 1) (.bvar md 2))) .bool := .eq t_lhs t_eqL
  have t_trigger : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy,
      refTy, refTy]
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
                      (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy)))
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
  have t_inner_k : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, refTy]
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
                        (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy)))
                        (.bvar md 2)))
                    (.bvar md 1))
                  (.bvar md 0)))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        (.eq md
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.app md (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy))) (.bvar md 2)))
            (.bvar md 1)) (.bvar md 0))
          (.eq md (.bvar md 1) (.bvar md 2))))
      .bool := .quant t_trigger t_body
  -- Unfold the law and evaluate.
  unfold lawMemObject
  apply denote_quant_all_true .nil (.quant (.bvar rfl) t_inner_k)
  intro pv
  apply denote_quant_all_true (.cons pv .nil) t_inner_k
  intro ov
  apply denote_quant_all_true (.cons ov (.cons pv .nil)) t_body
  intro kv
  -- The left side denotes the generated footprint predicate at (o, k).
  have h_lhs_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons pv .nil)))
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.app md (.op md ⟨"Locs.object", ()⟩ (some (.arrow refTy locsTy))) (.bvar md 2)))
        (.bvar md 1)) (.bvar md 0)) .bool t_lhs
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy)] (.cons pv .nil))
          vt (.cons kv (.cons ov .nil))
          (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy)))
          .bool t_eqw := by
    rw [denote_app _ t_m2 (.bvar rfl), denote_app _ t_m1 (.bvar rfl),
        denote_app _ t_memop t_ob1, denote_app _ t_obop (.bvar rfl),
        denote_op, denote_op, denote_bvar, denote_bvar, denote_bvar]
    show I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
        (I.opInterp "Locs.object" (LMonoTy.substTyVars vt (.arrow refTy locsTy)) pv)
        ov kv = _
    rw [h_mem_eq, h_obj pv]
    exact h_sel_eq _ ov kv
  -- The two `o == p` expressions have the same operand values, hence the same
  -- denotation (classical case split).
  have hov1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy)] (.cons pv .nil))
      vt (.cons kv (.cons ov .nil)) (.bvar w₆ 1) refTy t_o1 = ov := by
    rw [denote_bvar]; rfl
  have hpv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy)] (.cons pv .nil))
      vt (.cons kv (.cons ov .nil))
      (.read w₇ ⟨"p", ()⟩ (some refTy)) refTy t_fvp = pv := by
    rw [denote_fvar]
    show (fvarVal.withArgs [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy)] (.cons pv .nil))
        ⟨"p", ()⟩ (LMonoTy.substTyVars vt refTy) = pv
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"p", ()⟩ (LMonoTy.substTyVars vt refTy)
      [] pv .nil
  have hov2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons pv .nil)))
      (.bvar md 1) refTy t_o2 = ov := by
    rw [denote_bvar]; rfl
  have hpv2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons kv (.cons ov (.cons pv .nil)))
      (.bvar md 2) refTy t_p2 = pv := by
    rw [denote_bvar]; rfl
  have hE : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs [(⟨"p", ()⟩, LMonoTy.substTyVars vt refTy)] (.cons pv .nil))
      vt (.cons kv (.cons ov .nil))
      (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ (some refTy))) .bool t_eqw
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
          (.cons kv (.cons ov (.cons pv .nil)))
          (.eq md (.bvar md 1) (.bvar md 2)) .bool t_eqL := by
    rcases Classical.em (ov = pv) with hop | hop
    · rw [denote_eq_true _ t_o1 t_fvp t_eqw (by rw [hov1, hpv1]; exact hop),
          denote_eq_true _ t_o2 t_p2 t_eqL (by rw [hov2, hpv2]; exact hop)]
    · rw [denote_eq_false _ t_o1 t_fvp t_eqw (by rw [hov1, hpv1]; exact hop),
          denote_eq_false _ t_o2 t_p2 t_eqL (by rw [hov2, hpv2]; exact hop)]
  exact denote_eq_true _ t_lhs t_eqL t_body (by rw [h_lhs_val, hE])

/- Axiom audit: the proof uses only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The name is module-mangled because `Valid`
is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemObject.0.Core.Heap.Proofs.DirectLaws.locsMemObject_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemObject_valid

end Core.Heap.Proofs.DirectLaws
