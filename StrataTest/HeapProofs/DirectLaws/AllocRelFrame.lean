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
import all Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.Languages.Core.Typing.Soundness.Program
import all StrataTest.HeapProofs.DirectLaws.Pins
import all StrataTest.HeapProofs.DirectLaws.AllocRelPins
import all StrataTest.HeapProofs.DirectLaws.AllocRelFresh
import all StrataTest.HeapProofs.DirectLaws.AllocRelMark
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedWalk
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAllocTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAfterHeap
import all StrataTest.HeapProofs.DirectLaws.AllocRelCheckedTargets
import all StrataTest.HeapProofs.DirectLaws.AllocRelLookups
import all StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked
import all StrataTest.HeapProofs.DirectLaws.OnlyModifies
import all StrataTest.HeapProofs.DirectLaws.OnlyModifiesChecked

/-! # Relational allocation laws: framing (L6)

The framing law of `Heap.new`'s relational allocator contract:

  L6 `Heap.allocate_frame_rel`:
    `∀ h : Heap, t : Tag, r : Ref ::
       { $__heap.Alloc.freshFor(Heap..alloc!(h), t, r) }
       $__heap.Alloc.freshFor(Heap..alloc!(h), t, r)
         ==> Heap.onlyModifies(h, $__heap.markHeap(h, r), Locs.none())`

the relational transcription of the documented law `Heap.allocate_frame`
(`Heap.onlyModifies(h, $__heap.allocate(h, t), Locs.none())`). Statement form as
in `AllocRelFresh` (transcription against `Heap.new`'s checked contract; text
verbatim through translator and type checker).

The proof needs no mask reasoning: `markHeap` exposes the `MkHeap` spine with
the pre-heap's own `Heap..rows!(h)` as the row table, the generated unsafe
destructor `Heap..rows!` retracts it, and the generated `Heap.onlyModifies`
(by `interp_om_iff`) holds outright on equal row tables — its first disjunct.
The freshness hypothesis is carried for the transcription's shape and trigger;
the conclusion holds for every marked reference.

Both layers live here: validity for any factory carrying the `Heap.onlyModifies`
entry, the checked writer and the rows destructor (`AllocRelFrameFacts`), and
the discharge of those facts for the runtime factory of the checked program
(composing `heapOnlyModifiesFacts_checked`, `allocRelMarkFacts_checked` and the
`Heap..rows!` lookup below). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The second-component retraction of a two-argument constructor -/

/-- The second-component retraction forced by a two-argument constructor's
    unsafe destructor: `d(c(x, y)) = y` (the index-1 mirror of
    `interp_dtor2_selector0`). -/
theorem interp_dtor2_selector1 {F : Lambda.Factory CoreLParams} (I : Interp F)
    {fname cname : String} {xname : CoreIdent} {xty σ₁ σ₂ : LMonoTy}
    {battr : Array Strata.DL.Util.FuncAttr} {ce : ConcreteEval CoreLParams}
    (hget : F[fname]? = some (dtorFnShape fname xname xty σ₂ battr ce))
    (hceval : ∀ (md : CoreExprMetadata) (oty : Option LMonoTy)
      (m₁ m₂ m₃ : CoreExprMetadata) (ann : Option LMonoTy)
      (arg₁ arg₂ : LExprM CoreLParams),
      ce md oty [.app m₁ (.app m₂ (.op m₃ ⟨cname, ()⟩ ann) arg₁) arg₂] = some arg₂)
    (md : CoreExprMetadata) (vt : TyVarVal) :
    ∀ (x : SortDenote I.tcInterp (LMonoTy.substTyVars vt σ₁))
      (y : SortDenote I.tcInterp (LMonoTy.substTyVars vt σ₂)),
      I.opInterp fname (LMonoTy.substTyVars vt (.arrow xty σ₂))
        (I.opInterp cname (LMonoTy.substTyVars vt (.arrow σ₁ (.arrow σ₂ xty))) x y)
        = y := by
  intro x y
  have fvarVal := defaultFVar I
  have hne_yx : (⟨"y", ()⟩ : CoreIdent) ≠ ⟨"x", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hmem : fname ∈ F := FactoryG.getElem?_some_implies_mem hget
  have helem : F[fname]'hmem = dtorFnShape fname xname xty σ₂ battr ce :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.2 fname hmem ce (by rw [helem]; rfl)
  rw [helem] at h_ic
  unfold LFuncG.InterpConsistentEval at h_ic
  have t_x : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read md ⟨"x", ()⟩ (some σ₁)) σ₁ := .read (fun _ hc => by simp at hc)
  have t_y : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read md ⟨"y", ()⟩ (some σ₂)) σ₂ := .read (fun _ hc => by simp at hc)
  have t_c1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app md (.op md ⟨cname, ()⟩ (some (.arrow σ₁ (.arrow σ₂ xty))))
        (.read md ⟨"x", ()⟩ (some σ₁))) (.arrow σ₂ xty) := .app .op t_x
  have t_ctor : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app md (.app md (.op md ⟨cname, ()⟩ (some (.arrow σ₁ (.arrow σ₂ xty))))
        (.read md ⟨"x", ()⟩ (some σ₁))) (.read md ⟨"y", ()⟩ (some σ₂))) xty :=
    .app t_c1 t_y
  have h := h_ic vt
    (fvarVal.withArgs
      [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
      (.cons x (.cons y .nil)))
    md Subst.empty
    [.app md (.app md (.op md ⟨cname, ()⟩ (some (.arrow σ₁ (.arrow σ₂ xty))))
      (.read md ⟨"x", ()⟩ (some σ₁))) (.read md ⟨"y", ()⟩ (some σ₂))]
    (.read md ⟨"y", ()⟩ (some σ₂))
    (hceval md _ md md md (some (.arrow σ₁ (.arrow σ₂ xty)))
      (.read md ⟨"x", ()⟩ (some σ₁)) (.read md ⟨"y", ()⟩ (some σ₂)))
    (by intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        simp [LExpr.CtorsIn, LExpr.getConsts])
    (by simp [LExpr.CtorsIn, LExpr.getConsts])
    (.cons t_ctor .nil) t_y
  have hxread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
        (.cons x (.cons y .nil)))
      vt .nil (.read md ⟨"x", ()⟩ (some σ₁)) σ₁ t_x = x := by
    rw [denote_fvar]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"x", ()⟩ (LMonoTy.substTyVars vt σ₁)
      [(⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)] x (.cons y .nil)
  have hyread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
        (.cons x (.cons y .nil)))
      vt .nil (.read md ⟨"y", ()⟩ (some σ₂)) σ₂ t_y = y := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
        (.cons x (.cons y .nil))) ⟨"y", ()⟩ (LMonoTy.substTyVars vt σ₂) = y
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_yx]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"y", ()⟩ (LMonoTy.substTyVars vt σ₂)
      [] y .nil
  have hctor_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
        (.cons x (.cons y .nil)))
      vt .nil
      (.app md (.app md (.op md ⟨cname, ()⟩ (some (.arrow σ₁ (.arrow σ₂ xty))))
        (.read md ⟨"x", ()⟩ (some σ₁))) (.read md ⟨"y", ()⟩ (some σ₂))) xty t_ctor
      = I.opInterp cname (LMonoTy.substTyVars vt (.arrow σ₁ (.arrow σ₂ xty))) x y := by
    rw [denote_app .nil t_c1 t_y, denote_app .nil .op t_x, denote_op, hxread, hyread]
  have h' : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
        (.cons x (.cons y .nil)))
      vt .nil (.read md ⟨"y", ()⟩ (some σ₂)) σ₂ t_y
      = I.opInterp fname (LMonoTy.substTyVars vt (.arrow xty σ₂))
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁),
               (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
              (.cons x (.cons y .nil)))
            vt .nil
            (.app md (.app md (.op md ⟨cname, ()⟩ (some (.arrow σ₁ (.arrow σ₂ xty))))
              (.read md ⟨"x", ()⟩ (some σ₁))) (.read md ⟨"y", ()⟩ (some σ₂)))
            xty t_ctor) := h
  rw [hyread, hctor_val] at h'
  exact h'.symm

/-! ## The factory facts the framing law needs -/

/-- The factory entries L6 depends on: the generated `Heap.onlyModifies` with
    the built-in connectives (`HeapOnlyModifiesFacts`), the checked allocator
    contract and writer (`AllocRelMarkFacts`, whose `markHeap_get` and
    `boolImplies_get` the proof reads), and the generated unsafe destructor
    `Heap..rows!` with its projection evaluator. -/
structure AllocRelFrameFacts (F : Lambda.Factory CoreLParams) : Prop where
  /-- The generated framing predicate and connectives. -/
  om : HeapOnlyModifiesFacts F
  /-- The checked allocator contract and writer. -/
  mark : AllocRelMarkFacts F
  /-- `Heap..rows!` is the generated unsafe destructor whose evaluator projects
      the second argument of `$__heap.MkHeap` spines. -/
  rows_get : ∃ (xname : CoreIdent) (battr : Array Strata.DL.Util.FuncAttr)
      (ce : ConcreteEval CoreLParams),
    F["Heap..rows!"]? = some (dtorFnShape "Heap..rows!" xname heapTy rowMapTy battr ce) ∧
    ∀ (md : CoreExprMetadata) (oty : Option LMonoTy) (m₁ m₂ m₃ : CoreExprMetadata)
      (ann : Option LMonoTy) (arg₁ arg₂ : LExprM CoreLParams),
      ce md oty [.app m₁ (.app m₂ (.op m₃ ⟨"$__heap.MkHeap", ()⟩ ann) arg₁) arg₂] = some arg₂

/-! ## L6: `Heap.allocate_frame_rel` -/

/-- L6's conclusion `Heap.onlyModifies(h, $__heap.markHeap(h, r), Locs.none())`
    at depth 3. -/
def conclAllocFrame (md : CoreExprMetadata) : LExprM CoreLParams :=
  .app md
    (.app md
      (.app md
        (.op md ⟨"Heap.onlyModifies", ()⟩
          (some (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool)))))
        (.bvar md 2))
      (.app md
        (.app md
          (.op md ⟨"$__heap.markHeap", ()⟩ (some (.arrow heapTy (.arrow refTy heapTy))))
          (.bvar md 2))
        (.bvar md 0)))
    (.op md ⟨"Locs.none", ()⟩ (some locsTy))

/-- L6's conclusion typing. -/
theorem conclAllocFrame_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [refTy, tagTyP, heapTy] (conclAllocFrame md) .bool :=
  .app (.app (.app .op (.bvar rfl)) (.app (.app .op (.bvar rfl)) (.bvar rfl))) .op

/-- The law `Heap.allocate_frame_rel`, exactly as translated and checked:
    `∀ h t r :: { freshFor(Heap..alloc!(h), t, r) }
       freshFor(Heap..alloc!(h), t, r)
         ==> Heap.onlyModifies(h, $__heap.markHeap(h, r), Locs.none())`. -/
def lawAllocFrameRel (md : CoreExprMetadata) : LExprM CoreLParams :=
  allocRelLaw md (conclAllocFrame md)

/-- `lawAllocFrameRel` is a well-typed boolean formula. -/
theorem lawAllocFrameRel_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawAllocFrameRel md) .bool :=
  allocRelLaw_ty md (conclAllocFrame_ty md)

/-- L6 holds in every consistent interpretation of any factory with the checked
    entries: marking a reference touches no field table, so the marked heap
    modifies nothing — `Heap.onlyModifies` holds at the empty footprint through
    its rows-equality disjunct. -/
theorem allocFrameRel_valid {F : Lambda.Factory CoreLParams}
    (hF : AllocRelFrameFacts F) (md : CoreExprMetadata) :
    Valid F (lawAllocFrameRel md) (lawAllocFrameRel_ty md) := by
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, k₁₂, k₁₃, hmh_get⟩ :=
    hF.mark.markHeap_get
  obtain ⟨xr, bar, cer, hrows_get, hrows_ceval⟩ := hF.rows_get
  obtain ⟨m', mo', oid, rst, tr, descs, hom_get, htrs, htrRes⟩ := hF.om.om_get
  apply allocRelLaw_valid hF.mark.boolImplies_get md (conclAllocFrame_ty md)
  intro I vt fvarVal hv tv rv _hffv
  have h_mh := interp_markHeap I hmh_get vt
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
  have t_om1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.op md ⟨"Heap.onlyModifies", ()⟩
          (some (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool)))))
        (.bvar md 2)) (.arrow heapTy (.arrow locsTy .bool)) := .app .op (.bvar rfl)
  have t_om2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, tagTyP,
      heapTy]
      (.app md
        (.app md
          (.op md ⟨"Heap.onlyModifies", ()⟩
            (some (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool)))))
          (.bvar md 2))
        (.app md
          (.app md
            (.op md ⟨"$__heap.markHeap", ()⟩ (some (.arrow heapTy (.arrow refTy heapTy))))
            (.bvar md 2))
          (.bvar md 0))) (.arrow locsTy .bool) := .app t_om1 t_mh2
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt (.cons rv
      (.cons tv (.cons hv .nil)))
      _ .bool (t_om2.app .op) = true
  rw [denote_app _ t_om2 .op, denote_op,
      denote_app _ t_om1 t_mh2, denote_app _ .op (.bvar rfl), denote_op,
      denote_app _ t_mh1 (.bvar rfl), denote_app _ .op (.bvar rfl), denote_op,
      denote_bvar, denote_bvar]
  show I.opInterp "Heap.onlyModifies"
      (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool))))
      hv
      (I.opInterp "$__heap.markHeap"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy heapTy))) hv rv)
      (I.opInterp "Locs.none" (LMonoTy.substTyVars vt locsTy)) = true
  refine (interp_om_iff I hom_get htrs htrRes hF.om.or_get hF.om.and_get vt hv
      (I.opInterp "$__heap.markHeap"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy heapTy))) hv rv)
      (I.opInterp "Locs.none" (LMonoTy.substTyVars vt locsTy))).mpr (Or.inl ?_)
  -- The marked heap carries the pre-heap's own row table.
  show rowsI I vt hv = rowsI I vt
      (I.opInterp "$__heap.markHeap"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy heapTy))) hv rv)
  unfold rowsI
  rw [h_mh hv rv]
  exact (interp_dtor2_selector1 I hrows_get hrows_ceval md vt _ _).symm

/-! ## Layer 2: the checked discharge -/

open Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis

/-- The `Heap..rows!` entry is the pinned `dtorFnShape` (the index-1 sibling of
    `heapAllocDtor_shape`). -/
theorem heapRowsDtor_shape :
    heapRowsDtor
      = dtorFnShape "Heap..rows!" ⟨"$__tvar0", ()⟩ heapTy rowMapTy
          #[.evalIfConstr 0]
          (fun _ _ => destructorConcreteEval (T := CoreLParams) heapDt heapCtor 1) := by
  rfl

/-- The rows selector projects the SECOND argument out of any syntactic
    two-argument `$__heap.MkHeap` application. -/
theorem heap_rows_selector (md : CoreExprMetadata) (oty : Option LMonoTy)
    (m₁ m₂ m₃ : CoreExprMetadata) (ann : Option LMonoTy)
    (arg₁ arg₂ : LExprM CoreLParams) :
    (fun (_ : CoreExprMetadata) (_ : Option LMonoTy) =>
        destructorConcreteEval (T := CoreLParams) heapDt heapCtor 1) md oty
      [.app m₁ (.app m₂ (.op m₃ ⟨"$__heap.MkHeap", ()⟩ ann) arg₁) arg₂] = some arg₂ := by
  rfl

/-- `Heap..rows!` of the checked program's runtime factory is the generated
    unsafe destructor: first occurrence binds at the storage `Heap` record (the
    rows sibling of `heapAllocDtor_lookup_checked`). -/
theorem heapRowsDtor_lookup_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    (runtimeFactoryOf Core.Factory P'.decls)["Heap..rows!"]? = some heapRowsDtor := by
  have hq' : q.decls = (supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields ++ supportDeclsAfterHeap.take 5)))
      ++ Decl.func markHeapWritten .empty ::
        ((if b then supportDeclsAfterHeap.drop 6 else []) ++ clientTail) := by
    rw [hq, afterHeap_split5 b]
    simp [List.append_assoc]
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hborne : TyconNamesBorne P' :=
    tycon_names_borne (info := info) (fields := fields) hpreRel hP'
      (fun d hd => List.mem_append_left _ hd)
      (fun d hd => List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_mem_take hd))))
  have hsplitStorage : supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields ++ supportDeclsAfterHeap.take 5))
      = (supportDeclsBeforeHeap info ++ (types ++ (storageDecls fields).take 2))
        ++ heapDataDecl :: ((storageDecls fields).drop 3 ++ supportDeclsAfterHeap.take 5) := by
    have h := congrArg
      (fun l => supportDeclsBeforeHeap info ++ (types ++ (l ++ supportDeclsAfterHeap.take 5)))
      (storage_split fields)
    simpa [List.append_assoc] using h
  rw [hsplitStorage] at hpreRel
  obtain ⟨pre₂', dx', post₂', hpre'eq, hrelA, hdx, hpost₂⟩ := DeclsAnnotRel_split hpreRel
  subst hpre'eq
  obtain ⟨Ca, Cb, hpre₂WT, hdxWT, hpost₂WT⟩ := DeclsWellTyped_split hpreWT
  have hP'' : P'.decls = pre₂' ++ (dx' :: (post₂' ++ Decl.func f' md' :: post')) := by
    rw [hP']
    simp [List.append_assoc]
  have hfresh := aliases_fresh_of_borne hP'' hpre₂WT hnodup hborne
  obtain rfl : dx' = heapDataDecl := heapData_of_rel hdx hfresh
  have hadd := DeclWellTyped_data_inv hdxWT
  obtain ⟨-, ds2, fgen, fs2, ks2, -, hfgen, -, -, -⟩ :=
    Lambda.LContext.addMutualBlock_ok_eq _ _ _ hadd
  have hrows_fgen := genBlockFactory_heap_rows hfgen
  have hrowsfresh : "Heap..rows!" ∉ Ca.functions :=
    addMutualBlock_name_fresh hadd hfgen hrows_fgen
  have hP'2 : P'.decls = pre₂' ++ heapDataDecl ::
      (post₂' ++ Decl.func f' md' :: post') := by
    rw [hP']
    simp [List.append_assoc]
  rw [hP'2]
  have hdfe : declFactoryEntries heapDataDecl = fgen.toArray.toList := by
    simp only [heapDataDecl, declFactoryEntries, hfgen]
  exact runtimeFactoryOf_first Core.Factory pre₂' _
    heapDataDecl heapRowsDtor (heapGenList.take 6) (heapGenList.drop 7)
    (by
      rw [hdfe, genBlockFactory_heap_toList hfgen]
      rfl)
    (coreFactory_not_mem (by
      show ("Heap..rows!" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      intro hmemb
      rw [List.map_append] at hmemb
      rcases List.mem_append.mp hmemb with h1 | h2
      · exact DeclsWellTyped_entry_names hpre₂WT hrowsfresh h1
      · exact absurd h2 (by decide))

/-- The framing-law facts (`AllocRelFrameFacts`), discharged for the checked
    runtime factory: the two component bundles by their own discharges, the rows
    destructor by the lookup above. -/
theorem allocRelFrameFacts_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    AllocRelFrameFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  refine ⟨heapOnlyModifiesFacts_checked hck hana hq,
    allocRelMarkFacts_checked hck hana hq, ?_⟩
  refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
    fun _ _ => destructorConcreteEval (T := CoreLParams) heapDt heapCtor 1, ?_, ?_⟩
  · rw [heapRowsDtor_lookup_checked hck hana hq, heapRowsDtor_shape]
  · intro md oty m₁ m₂ m₃ ann arg₁ arg₂
    exact heap_rows_selector md oty m₁ m₂ m₃ ann arg₁ arg₂

/-- Layer-2 L6: the relational framing law — its translated, type-checked text
    verbatim, triggers included — denotes `true` under every consistent
    interpretation of the checked program's runtime factory, for every typed
    program with the elaborated layout.

    Carries `q.CFGAnalysesCorrect`; see
    `allocFrameRel_valid_checked_of_no_cfg` for structured-body clients. -/
theorem allocFrameRel_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawAllocFrameRel md)
      (lawAllocFrameRel_ty md) :=
  allocFrameRel_valid (allocRelFrameFacts_checked hck hana hq) md

/-- The corollary for structured-body clients. -/
theorem allocFrameRel_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawAllocFrameRel md)
      (lawAllocFrameRel_ty md) :=
  allocFrameRel_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/- Axiom audit: the proofs use only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The names are module-mangled because
`Valid` is not `public` upstream (see the NOTE in `MemNone.lean`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelFrame.0.Core.Heap.Proofs.DirectLaws.allocFrameRel_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allocFrameRel_valid

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelFrame.0.Core.Heap.Proofs.DirectLaws.allocFrameRel_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allocFrameRel_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelFrame.0.Core.Heap.Proofs.DirectLaws.allocFrameRel_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allocFrameRel_valid_checked_of_no_cfg

end Core.Heap.Proofs.DirectLaws
