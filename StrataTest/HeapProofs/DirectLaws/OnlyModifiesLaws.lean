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
import all StrataTest.HeapProofs.DirectLaws.OnlyModifies

/-! # Direct heap laws: the three `Heap.onlyModifies` laws

The documented framing laws

  `axiom [Heap.onlyModifies_refl] (h : Heap, L : Locs)
     { Heap.onlyModifies(h, h, L) }: Heap.onlyModifies(h, h, L);`

  `axiom [Heap.onlyModifies_trans] (h0, h1, h2 : Heap, L, M : Locs)
     { Heap.onlyModifies(h1, h2, M), Heap.onlyModifies(h0, h2, L) }
     { Heap.onlyModifies(h0, h1, L), Heap.onlyModifies(h1, h2, M) }:
     (Heap.onlyModifies(h0, h1, L) && Heap.onlyModifies(h1, h2, M)
        && Locs.subset(M, L)) ==> Heap.onlyModifies(h0, h2, L);`

  `axiom [Heap.onlyModifies_sym] (h0, h1 : Heap, L : Locs)
     { Heap.onlyModifies(h0, h1, L) }:
     Heap.onlyModifies(h0, h1, L) ==> Heap.onlyModifies(h1, h0, L);`

proved against the denotational semantics for any factory with the generated
`Heap.onlyModifies` and `Locs.subset` entries (`HeapOnlyModifiesFacts`), through
the semantic framing characterization `interp_om_iff`: reflexivity is the left
(rows-equality) disjunct at the same heap; symmetry is the symmetry of the
framing condition; transitivity chains the pointwise agreements through
`interp_subset_elim`.

STATEMENT CONVENTION (every law module in `DirectLaws` follows it):
the theorem subject is the requested axiom's text verbatim through translator
and type checker — triggers included, no stripping, no paraphrase; the checker
pins the trigger-collection operator `TriggerGroup.addTrigger` at the `bool`
instance. Only the innermost quantifier
carries the trigger (outer binders hold the placeholder `bvar 0`), and the
transitivity law's two source groups land left-folded with the SECOND source
group outermost. Expression metadata is a single parameter: the semantics never
reads it. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The laws, as the checker annotates them -/

/-- `Heap.onlyModifies(bvar i, bvar j, bvar k)`, with the operator annotated at
    its full arrow type. -/
abbrev lawOMApp (md : CoreExprMetadata) (i j k : Nat) : LExprM CoreLParams :=
  .app md
    (.app md
      (.app md
        (.op md ⟨"Heap.onlyModifies", ()⟩
          (some (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool)))))
        (.bvar md i))
      (.bvar md j))
    (.bvar md k)

/-- A one-trigger group chain at the `bool` instance (the checker's pin for law
    triggers). -/
abbrev lawTrigE (md : CoreExprMetadata) (t : LExprM CoreLParams) :
    LExprM CoreLParams :=
  omTrigE md md .bool t

/-- The documented law `Heap.onlyModifies_refl`, exactly as the heap API's law
    text translates and the type checker annotates it. -/
def lawOMRefl (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "h" (some heapTy) (.bvar md 0)
    (.quant md .all "L" (some locsTy)
      (lawTrigE md (lawOMApp md 1 1 0))
      (lawOMApp md 1 1 0))

/-- The documented law `Heap.onlyModifies_sym`, exactly as the heap API's law
    text translates and the type checker annotates it. -/
def lawOMSym (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "h0" (some heapTy) (.bvar md 0)
    (.quant md .all "h1" (some heapTy) (.bvar md 0)
      (.quant md .all "L" (some locsTy)
        (lawTrigE md (lawOMApp md 2 1 0))
        (.app md
          (.app md
            (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (lawOMApp md 2 1 0))
          (lawOMApp md 1 2 0))))

/-- The documented law `Heap.onlyModifies_trans`, exactly as the heap API's law
    text translates and the type checker annotates it. Binders (outermost
    first): `h0, h1, h2 : Heap`, `L, M : Locs`; the innermost quantifier carries
    both source trigger groups, left-folded with the second source group
    (`{oM(h0,h1,L), oM(h1,h2,M)}`) outermost. -/
def lawOMTrans (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "h0" (some heapTy) (.bvar md 0)
    (.quant md .all "h1" (some heapTy) (.bvar md 0)
      (.quant md .all "h2" (some heapTy) (.bvar md 0)
        (.quant md .all "L" (some locsTy) (.bvar md 0)
          (.quant md .all "M" (some locsTy)
            -- Triggers.addGroup G₂ (Triggers.addGroup G₁ Triggers.empty) with
            -- G₂ = {oM(h1,h2,M), oM(h0,h1,L)} (second source group) and
            -- G₁ = {oM(h0,h2,L), oM(h1,h2,M)} (first source group).
            (.app md
              (.app md
                (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
                (.app md
                  (.app md
                    (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                      (some (.arrow .bool (.arrow tgTy tgTy))))
                    (lawOMApp md 3 2 0))
                  (.app md
                    (.app md
                      (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                        (some (.arrow .bool (.arrow tgTy tgTy))))
                      (lawOMApp md 4 3 1))
                    (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy)))))
              (.app md
                (.app md
                  (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
                  (.app md
                    (.app md
                      (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                        (some (.arrow .bool (.arrow tgTy tgTy))))
                      (lawOMApp md 4 2 1))
                    (.app md
                      (.app md
                        (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                          (some (.arrow .bool (.arrow tgTy tgTy))))
                        (lawOMApp md 3 2 0))
                      (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy)))))
                (.op md ⟨"Triggers.empty", ()⟩ (some trsTy))))
            -- (oM(h0,h1,L) && oM(h1,h2,M) && Locs.subset(M,L)) ==> oM(h0,h2,L)
            (.app md
              (.app md
                (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
                (.app md
                  (.app md
                    (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
                    (.app md
                      (.app md
                        (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
                        (lawOMApp md 4 3 1))
                      (lawOMApp md 3 2 0)))
                  (.app md
                    (.app md
                      (.op md ⟨"Locs.subset", ()⟩ (some (.arrow locsTy (.arrow locsTy .bool))))
                      (.bvar md 0))
                    (.bvar md 1))))
              (lawOMApp md 4 2 1))))))

/-! ## Typing -/

/-- `lawOMRefl` is a well-typed boolean formula. -/
theorem lawOMRefl_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawOMRefl md) .bool :=
  .quant (.bvar rfl)
    (.quant
      (.app (.app .op (.app (.app .op
        (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl))) .op)) .op)
      (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))

/-- `lawOMSym` is a well-typed boolean formula. -/
theorem lawOMSym_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawOMSym md) .bool :=
  .quant (.bvar rfl)
    (.quant (.bvar rfl)
      (.quant
        (.app (.app .op (.app (.app .op
          (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl))) .op)) .op)
        (.app
          (.app .op (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
          (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))))

/-- `lawOMTrans` is a well-typed boolean formula. -/
theorem lawOMTrans_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawOMTrans md) .bool :=
  .quant (.bvar rfl)
    (.quant (.bvar rfl)
      (.quant (.bvar rfl)
        (.quant (.bvar rfl)
          (.quant
            (.app
              (.app .op
                (.app
                  (.app .op (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
                  (.app
                    (.app .op (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
                    .op)))
              (.app
                (.app .op
                  (.app
                    (.app .op (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
                    (.app
                      (.app .op (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
                      .op)))
                .op))
            (.app
              (.app .op
                (.app
                  (.app .op
                    (.app
                      (.app .op (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
                      (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))
                  (.app (.app .op (.bvar rfl)) (.bvar rfl))))
              (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))))))

/-! ## The laws are valid -/

/-- `Heap.onlyModifies_refl` holds in every consistent interpretation of any
    factory with the generated entries: the rows tables of the same heap are
    equal, so the left disjunct of the framing condition closes it. -/
theorem heapOMRefl_valid {F : Factory CoreLParams}
    (hF : HeapOnlyModifiesFacts F) (md : CoreExprMetadata) :
    Valid F (lawOMRefl md) (lawOMRefl_ty md) := by
  intro I vt fvarVal
  obtain ⟨m, mo, otherIdTy, restTy, tr, descs, hom, htrs, htrRes⟩ := hF.om_get
  have hIff := interp_om_iff I hom htrs htrRes hF.or_get hF.and_get vt
  have t_om : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, heapTy]
      (lawOMApp md 1 1 0) .bool :=
    .app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)
  have t_inner : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [heapTy]
      (.quant md .all "L" (some locsTy) (lawTrigE md (lawOMApp md 1 1 0))
        (lawOMApp md 1 1 0)) .bool := by
    refine .quant (τ_tr := trsTy) ?_ t_om
    exact .app (.app .op (.app (.app .op t_om) .op)) .op
  unfold lawOMRefl
  apply denote_quant_all_true .nil t_inner
  intro hv
  apply denote_quant_all_true (.cons hv .nil) t_om
  intro Lv
  have hbv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Lv (.cons hv .nil))
      ((.bvar md 1 : LExprM CoreLParams)) heapTy (.bvar rfl) = hv := by
    rw [denote_bvar]
    rfl
  have hbv0 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Lv (.cons hv .nil))
      ((.bvar md 0 : LExprM CoreLParams)) locsTy (.bvar rfl) = Lv := by
    rw [denote_bvar]
    rfl
  have hval : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Lv (.cons hv .nil))
      (lawOMApp md 1 1 0) .bool t_om
      = I.opInterp "Heap.onlyModifies"
          (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
          hv hv Lv := by
    rw [denote_app _ (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
        denote_app _ (.app .op (.bvar rfl)) (.bvar rfl),
        denote_app _ .op (.bvar rfl),
        denote_op, hbv1, hbv0]
  rw [hval]
  exact (hIff hv hv Lv).mpr (Or.inl rfl)

/-- `Heap.onlyModifies_sym` holds in every consistent interpretation of any
    factory with the generated entries: the framing condition is symmetric. -/
theorem heapOMSym_valid {F : Factory CoreLParams}
    (hF : HeapOnlyModifiesFacts F) (md : CoreExprMetadata) :
    Valid F (lawOMSym md) (lawOMSym_ty md) := by
  intro I vt fvarVal
  obtain ⟨m, mo, otherIdTy, restTy, tr, descs, hom, htrs, htrRes⟩ := hF.om_get
  have hIff := interp_om_iff I hom htrs htrRes hF.or_get hF.and_get vt
  have hImp := interp_boolImplies I hF.implies_get md vt
  have t_om1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, heapTy,
      heapTy]
      (lawOMApp md 2 1 0) .bool :=
    .app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)
  have t_om2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, heapTy,
      heapTy]
      (lawOMApp md 1 2 0) .bool :=
    .app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, heapTy,
      heapTy]
      (.app md
        (.app md
          (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (lawOMApp md 2 1 0))
        (lawOMApp md 1 2 0)) .bool :=
    .app (.app .op t_om1) t_om2
  have t_l2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [heapTy, heapTy]
      (.quant md .all "L" (some locsTy) (lawTrigE md (lawOMApp md 2 1 0))
        (.app md
          (.app md
            (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (lawOMApp md 2 1 0))
          (lawOMApp md 1 2 0))) .bool := by
    refine .quant (τ_tr := trsTy) ?_ t_body
    exact .app (.app .op (.app (.app .op t_om1) .op)) .op
  have t_l1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [heapTy]
      (.quant md .all "h1" (some heapTy) (.bvar md 0)
        (.quant md .all "L" (some locsTy) (lawTrigE md (lawOMApp md 2 1 0))
          (.app md
            (.app md
              (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
              (lawOMApp md 2 1 0))
            (lawOMApp md 1 2 0)))) .bool := .quant (.bvar rfl) t_l2
  unfold lawOMSym
  apply denote_quant_all_true .nil t_l1
  intro h0v
  apply denote_quant_all_true (.cons h0v .nil) t_l2
  intro h1v
  apply denote_quant_all_true (.cons h1v (.cons h0v .nil)) t_body
  intro Lv
  have hbv2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Lv (.cons h1v (.cons h0v .nil)))
      ((.bvar md 2 : LExprM CoreLParams)) heapTy (.bvar rfl) = h0v := by
    rw [denote_bvar]
    rfl
  have hbv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Lv (.cons h1v (.cons h0v .nil)))
      ((.bvar md 1 : LExprM CoreLParams)) heapTy (.bvar rfl) = h1v := by
    rw [denote_bvar]
    rfl
  have hbv0 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Lv (.cons h1v (.cons h0v .nil)))
      ((.bvar md 0 : LExprM CoreLParams)) locsTy (.bvar rfl) = Lv := by
    rw [denote_bvar]
    rfl
  have hom1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Lv (.cons h1v (.cons h0v .nil))) (lawOMApp md 2 1 0) .bool t_om1
      = I.opInterp "Heap.onlyModifies"
          (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
          h0v h1v Lv := by
    rw [denote_app _ (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
        denote_app _ (.app .op (.bvar rfl)) (.bvar rfl),
        denote_app _ .op (.bvar rfl),
        denote_op, hbv2, hbv1, hbv0]
  have hom2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Lv (.cons h1v (.cons h0v .nil))) (lawOMApp md 1 2 0) .bool t_om2
      = I.opInterp "Heap.onlyModifies"
          (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
          h1v h0v Lv := by
    rw [denote_app _ (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
        denote_app _ (.app .op (.bvar rfl)) (.bvar rfl),
        denote_app _ .op (.bvar rfl),
        denote_op, hbv1, hbv2, hbv0]
  have hval : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Lv (.cons h1v (.cons h0v .nil)))
      (.app md
        (.app md
          (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (lawOMApp md 2 1 0))
        (lawOMApp md 1 2 0)) .bool t_body
      = (!(I.opInterp "Heap.onlyModifies"
            (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
            h0v h1v Lv)
         || I.opInterp "Heap.onlyModifies"
              (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
              h1v h0v Lv) := by
    rw [denote_app _ (.app .op t_om1) t_om2, denote_app _ .op t_om1, denote_op, hom1, hom2]
    exact hImp _ _
  rw [hval]
  obtain hx | hx := Bool.eq_false_or_eq_true
    (I.opInterp "Heap.onlyModifies"
      (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
      h0v h1v Lv)
  · have hsem := OMSem_symm ((hIff h0v h1v Lv).mp hx)
    rw [hx, (hIff h1v h0v Lv).mpr hsem]
    rfl
  · rw [hx]
    rfl

/-- `Heap.onlyModifies_trans` holds in every consistent interpretation of any
    factory with the generated entries: the pointwise agreements chain through
    the mask inclusion `Locs.subset(M, L)` (`interp_subset_elim`). -/
theorem heapOMTrans_valid {F : Factory CoreLParams}
    (hF : HeapOnlyModifiesFacts F) (md : CoreExprMetadata) :
    Valid F (lawOMTrans md) (lawOMTrans_ty md) := by
  intro I vt fvarVal
  obtain ⟨m, mo, otherIdTy, restTy, tr, descs, hom, htrs, htrRes⟩ := hF.om_get
  obtain ⟨ms, mos, trS, hsub, htrS⟩ := hF.subset_get
  have hIff := interp_om_iff I hom htrs htrRes hF.or_get hF.and_get vt
  have hImp := interp_boolImplies I hF.implies_get md vt
  have hAnd := interp_boolAnd I hF.and_get md vt
  have t_om431 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy,
      heapTy, heapTy, heapTy]
      (lawOMApp md 4 3 1) .bool :=
    .app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)
  have t_om320 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy,
      heapTy, heapTy, heapTy]
      (lawOMApp md 3 2 0) .bool :=
    .app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)
  have t_om421 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy,
      heapTy, heapTy, heapTy]
      (lawOMApp md 4 2 1) .bool :=
    .app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl)
  have t_sub : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy,
      heapTy, heapTy, heapTy]
      (.app md
        (.app md
          (.op md ⟨"Locs.subset", ()⟩ (some (.arrow locsTy (.arrow locsTy .bool))))
          (.bvar md 0))
        (.bvar md 1)) .bool :=
    .app (.app .op (.bvar rfl)) (.bvar rfl)
  have t_and1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy,
      heapTy, heapTy, heapTy]
      (.app md
        (.app md
          (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (lawOMApp md 4 3 1))
        (lawOMApp md 3 2 0)) .bool :=
    .app (.app .op t_om431) t_om320
  have t_ante : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy,
      heapTy, heapTy, heapTy]
      (.app md
        (.app md
          (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app md
            (.app md
              (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
              (lawOMApp md 4 3 1))
            (lawOMApp md 3 2 0)))
        (.app md
          (.app md
            (.op md ⟨"Locs.subset", ()⟩ (some (.arrow locsTy (.arrow locsTy .bool))))
            (.bvar md 0))
          (.bvar md 1))) .bool :=
    .app (.app .op t_and1) t_sub
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy,
      heapTy, heapTy, heapTy]
      (.app md
        (.app md
          (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app md
            (.app md
              (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
              (.app md
                (.app md
                  (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
                  (lawOMApp md 4 3 1))
                (lawOMApp md 3 2 0)))
            (.app md
              (.app md
                (.op md ⟨"Locs.subset", ()⟩ (some (.arrow locsTy (.arrow locsTy .bool))))
                (.bvar md 0))
              (.bvar md 1))))
        (lawOMApp md 4 2 1)) .bool :=
    .app (.app .op t_ante) t_om421
  have t_trig : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy,
      heapTy, heapTy, heapTy]
      (.app md
        (.app md
          (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
          (.app md
            (.app md
              (.op md ⟨"TriggerGroup.addTrigger", ()⟩ (some (.arrow .bool (.arrow tgTy tgTy))))
              (lawOMApp md 3 2 0))
            (.app md
              (.app md
                (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                  (some (.arrow .bool (.arrow tgTy tgTy))))
                (lawOMApp md 4 3 1))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy)))))
        (.app md
          (.app md
            (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
            (.app md
              (.app md
                (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                  (some (.arrow .bool (.arrow tgTy tgTy))))
                (lawOMApp md 4 2 1))
              (.app md
                (.app md
                  (.op md ⟨"TriggerGroup.addTrigger", ()⟩
                    (some (.arrow .bool (.arrow tgTy tgTy))))
                  (lawOMApp md 3 2 0))
                (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy)))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))) trsTy :=
    .app
      (.app .op (.app (.app .op t_om320) (.app (.app .op t_om431) .op)))
      (.app (.app .op (.app (.app .op t_om421) (.app (.app .op t_om320) .op))) .op)
  have t_tr3 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, heapTy,
      heapTy, heapTy]
      ((.bvar md 0 : LExprM CoreLParams)) locsTy := .bvar rfl
  have t_tr2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [heapTy, heapTy,
      heapTy]
      ((.bvar md 0 : LExprM CoreLParams)) heapTy := .bvar rfl
  have t_tr1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [heapTy, heapTy]
      ((.bvar md 0 : LExprM CoreLParams)) heapTy := .bvar rfl
  have t_l4 := LExpr.HasTypeA.quant (m := md) (k := .all) (name := "M") t_trig t_body
  have t_l3 := LExpr.HasTypeA.quant (m := md) (k := .all) (name := "L") t_tr3 t_l4
  have t_l2 := LExpr.HasTypeA.quant (m := md) (k := .all) (name := "h2") t_tr2 t_l3
  have t_l1 := LExpr.HasTypeA.quant (m := md) (k := .all) (name := "h1") t_tr1 t_l2
  unfold lawOMTrans
  apply denote_quant_all_true .nil t_l1
  intro h0v
  apply denote_quant_all_true (.cons h0v .nil) t_l2
  intro h1v
  apply denote_quant_all_true (.cons h1v (.cons h0v .nil)) t_l3
  intro h2v
  apply denote_quant_all_true (.cons h2v (.cons h1v (.cons h0v .nil))) t_l4
  intro Lv
  apply denote_quant_all_true (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))) t_body
  intro Mv
  have hbv4 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      ((.bvar md 4 : LExprM CoreLParams)) heapTy (.bvar rfl) = h0v := by
    rw [denote_bvar]
    rfl
  have hbv3 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      ((.bvar md 3 : LExprM CoreLParams)) heapTy (.bvar rfl) = h1v := by
    rw [denote_bvar]
    rfl
  have hbv2 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      ((.bvar md 2 : LExprM CoreLParams)) heapTy (.bvar rfl) = h2v := by
    rw [denote_bvar]
    rfl
  have hbv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      ((.bvar md 1 : LExprM CoreLParams)) locsTy (.bvar rfl) = Lv := by
    rw [denote_bvar]
    rfl
  have hbv0 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      ((.bvar md 0 : LExprM CoreLParams)) locsTy (.bvar rfl) = Mv := by
    rw [denote_bvar]
    rfl
  have hom01 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      (lawOMApp md 4 3 1) .bool t_om431
      = I.opInterp "Heap.onlyModifies"
          (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
          h0v h1v Lv := by
    rw [denote_app _ (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
        denote_app _ (.app .op (.bvar rfl)) (.bvar rfl),
        denote_app _ .op (.bvar rfl),
        denote_op, hbv4, hbv3, hbv1]
  have hom12 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      (lawOMApp md 3 2 0) .bool t_om320
      = I.opInterp "Heap.onlyModifies"
          (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
          h1v h2v Mv := by
    rw [denote_app _ (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
        denote_app _ (.app .op (.bvar rfl)) (.bvar rfl),
        denote_app _ .op (.bvar rfl),
        denote_op, hbv3, hbv2, hbv0]
  have hom02 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      (lawOMApp md 4 2 1) .bool t_om421
      = I.opInterp "Heap.onlyModifies"
          (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
          h0v h2v Lv := by
    rw [denote_app _ (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
        denote_app _ (.app .op (.bvar rfl)) (.bvar rfl),
        denote_app _ .op (.bvar rfl),
        denote_op, hbv4, hbv2, hbv1]
  have hsubv : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      (.app md
        (.app md
          (.op md ⟨"Locs.subset", ()⟩ (some (.arrow locsTy (.arrow locsTy .bool))))
          (.bvar md 0))
        (.bvar md 1)) .bool t_sub
      = I.opInterp "Locs.subset"
          (LMonoTy.substTyVars vt (.arrow locsTy (.arrow locsTy .bool))) Mv Lv := by
    rw [denote_app _ (.app .op (.bvar rfl)) (.bvar rfl),
        denote_app _ .op (.bvar rfl),
        denote_op, hbv0, hbv1]
  have hand1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      (.app md
        (.app md
          (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (lawOMApp md 4 3 1))
        (lawOMApp md 3 2 0)) .bool t_and1
      = (I.opInterp "Heap.onlyModifies"
           (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
           h0v h1v Lv
         && I.opInterp "Heap.onlyModifies"
              (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
              h1v h2v Mv) := by
    rw [denote_app _ (.app .op t_om431) t_om320, denote_app _ .op t_om431, denote_op,
        hom01, hom12]
    exact hAnd _ _
  have hante : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      (.app md
        (.app md
          (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app md
            (.app md
              (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
              (lawOMApp md 4 3 1))
            (lawOMApp md 3 2 0)))
        (.app md
          (.app md
            (.op md ⟨"Locs.subset", ()⟩ (some (.arrow locsTy (.arrow locsTy .bool))))
            (.bvar md 0))
          (.bvar md 1))) .bool t_ante
      = ((I.opInterp "Heap.onlyModifies"
            (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
            h0v h1v Lv
          && I.opInterp "Heap.onlyModifies"
               (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
               h1v h2v Mv)
         && I.opInterp "Locs.subset"
              (LMonoTy.substTyVars vt (.arrow locsTy (.arrow locsTy .bool))) Mv Lv) := by
    rw [denote_app _ (.app .op t_and1) t_sub, denote_app _ .op t_and1, denote_op,
        hand1, hsubv]
    exact hAnd _ _
  have hval : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Mv (.cons Lv (.cons h2v (.cons h1v (.cons h0v .nil)))))
      (.app md
        (.app md
          (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app md
            (.app md
              (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
              (.app md
                (.app md
                  (.op md ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
                  (lawOMApp md 4 3 1))
                (lawOMApp md 3 2 0)))
            (.app md
              (.app md
                (.op md ⟨"Locs.subset", ()⟩ (some (.arrow locsTy (.arrow locsTy .bool))))
                (.bvar md 0))
              (.bvar md 1))))
        (lawOMApp md 4 2 1)) .bool t_body
      = (!((I.opInterp "Heap.onlyModifies"
              (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
              h0v h1v Lv
            && I.opInterp "Heap.onlyModifies"
                 (LMonoTy.substTyVars vt
                   (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
                 h1v h2v Mv)
           && I.opInterp "Locs.subset"
                (LMonoTy.substTyVars vt (.arrow locsTy (.arrow locsTy .bool))) Mv Lv)
         || I.opInterp "Heap.onlyModifies"
              (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
              h0v h2v Lv) := by
    rw [denote_app _ (.app .op t_ante) t_om421, denote_app _ .op t_ante, denote_op,
        hante, hom02]
    exact hImp _ _
  rw [hval]
  obtain hA | hA := Bool.eq_false_or_eq_true
    ((I.opInterp "Heap.onlyModifies"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
        h0v h1v Lv
      && I.opInterp "Heap.onlyModifies"
           (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
           h1v h2v Mv)
     && I.opInterp "Locs.subset"
          (LMonoTy.substTyVars vt (.arrow locsTy (.arrow locsTy .bool))) Mv Lv)
  · obtain ⟨h12both, hsubt⟩ := (Bool.and_eq_true _ _).mp hA
    obtain ⟨h01, h12⟩ := (Bool.and_eq_true _ _).mp h12both
    have hmono := interp_subset_elim I hsub hF.implies_get htrS vt Mv Lv hsubt
    have hsem := OMSem_trans hmono ((hIff h0v h1v Lv).mp h01) ((hIff h1v h2v Mv).mp h12)
    rw [hA, (hIff h0v h2v Lv).mpr hsem]
    rfl
  · rw [hA]
    rfl

/- Axiom audits: the three law proofs use only the three standard axioms — no
`sorryAx`, no `Lean.ofReduceBool` (`native_decide`). Names are module-mangled
because `Valid` is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesLaws.0.Core.Heap.Proofs.DirectLaws.heapOMRefl_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapOMRefl_valid

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesLaws.0.Core.Heap.Proofs.DirectLaws.heapOMSym_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapOMSym_valid

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesLaws.0.Core.Heap.Proofs.DirectLaws.heapOMTrans_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapOMTrans_valid

end Core.Heap.Proofs.DirectLaws
