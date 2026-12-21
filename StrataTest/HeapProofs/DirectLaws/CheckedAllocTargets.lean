/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Core.ConcreteHeapSupport
import all Strata.Languages.Core.HeapApi
import all Strata.Languages.Core.HeapSignatures
import all Strata.Languages.Core.TypeDecl
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.ProgramType
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.Languages.Core.Typing.Soundness.ProgramAnnotRel
import Strata.Util.HMapsProps
import all Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.InstWellFormedSemanticsEval
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.TypeFactoryProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.IntBoolFactory
import all StrataTest.HeapProofs.DirectLaws.Pins
import all StrataTest.HeapProofs.DirectLaws.MemUnallocated
import all StrataTest.HeapProofs.DirectLaws.MemUnallocatedAt
import all StrataTest.HeapProofs.DirectLaws.NullUnallocated
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedRigidity
import all StrataTest.HeapProofs.DirectLaws.CheckedWalk
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets

/-! # Direct heap laws: the allocation-side support-block targets

The allocation-side support-block law targets: `$__heap.Alloc.allocated` (position 6),
`$__heap.Alloc.unallocated` (position 22) and `$__heap.Alloc.unallocatedAt`
(position 23). Each written literal is verified against the shipped block by a
positional `rfl` split — including the `Bool.Not`/`Bool.And` operator nodes,
which the prelude writes through `boolNotOp`/`boolAndOp` (`opExpr`), so they
carry DEFAULT metadata and their monomorphic type annotation, unlike every other
node (synthesized heap location, unannotated).

The checked entries are pinned exactly as for `Locs.none`: erasure plus
signature rigidity force everything but the body annotations, and each body
annotation collapses at a monomorphic ground scheme the walk's context provides —
`$__heap.mkFootprint` from the `Locs` datatype step (`checked_prefix_mkFootprint`)
and `Bool.Not`/`Bool.And` from Core's built-in factory, which `initTyContext`
carries into the walk (`DeclsWellTyped_getElem?_preserved`). `Heap.allocated`'s
table read stays existential (`allocatedBody_annots_forced` returns the selector
subterm with its typing), so no Map machinery is pinned. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis
open Strata.Util (HMap HMaps)

/-! ## The written targets -/

/-- The shipped `$__heap.Alloc.allocated`, as `supportDeclsBase` writes it:
    `function $__heap.Alloc.allocated(a : $__heapAlloc, r : Ref) : bool :=
       !(r == Ref.null) && select($__heapAlloc..members!(a), r)`.
    The `Bool.And`/`Bool.Not` nodes are `boolAndOp`/`boolNotOp` (`opExpr`):
    default metadata, annotated at their monomorphic types. -/
def allocatedWritten : Function :=
  { name := ⟨"$__heap.Alloc.allocated", ()⟩, typeArgs := [],
    inputs := [(⟨"a", ()⟩, allocTy), (⟨"r", ()⟩, refTy)], output := .bool,
    body := some (.app heapLoc
      (.app heapLoc
        (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩
          (some (.arrow .bool (.arrow .bool .bool))))
        (.app heapLoc
          (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.eq heapLoc (.read heapLoc ⟨"r", ()⟩ none) (.op heapLoc ⟨"Ref.null", ()⟩ none))))
      (.app heapLoc
        (.app heapLoc (.op heapLoc ⟨"select", ()⟩ none)
          (.app heapLoc (.op heapLoc ⟨"$__heapAlloc..members!", ()⟩ none)
            (.read heapLoc ⟨"a", ()⟩ none)))
        (.read heapLoc ⟨"r", ()⟩ none))) }

/-- `$__heap.Alloc.allocated` sits at position 6 of the support block. -/
theorem supportDeclsBeforeHeap_allocated_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 6 ++ Decl.func allocatedWritten .empty ::
        (supportDeclsBeforeHeap info).drop 7 := by
  rfl

/-- The shipped `$__heap.Alloc.unallocated`:
    `function $__heap.Alloc.unallocated(a : $__heapAlloc) : Locs :=
       $__heap.mkFootprint(λ o : Ref. λ k : FieldId. !($__heap.Alloc.allocated(a)(o)))`. -/
def unallocWritten : Function :=
  { name := ⟨"$__heap.Alloc.unallocated", ()⟩, typeArgs := [],
    inputs := [(⟨"a", ()⟩, allocTy)], output := locsTy,
    body := some (.app heapLoc (.op heapLoc ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs heapLoc "o" (some refTy)
        (.abs heapLoc "k" (some fieldIdTy)
          (.app heapLoc
            (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.app heapLoc
              (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
                (.read heapLoc ⟨"a", ()⟩ none))
              (.bvar heapLoc 1)))))) }

/-- `$__heap.Alloc.unallocated` sits at position 22 of the support block. -/
theorem supportDeclsBeforeHeap_unalloc_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 22 ++ Decl.func unallocWritten .empty ::
        (supportDeclsBeforeHeap info).drop 23 := by
  rfl

/-- The shipped `$__heap.Alloc.unallocatedAt`:
    `function $__heap.Alloc.unallocatedAt(a : $__heapAlloc, j : FieldId) : Locs :=
       $__heap.mkFootprint(λ o. λ k. !allocated(a)(o) && k == j)`. -/
def unallocAtWritten : Function :=
  { name := ⟨"$__heap.Alloc.unallocatedAt", ()⟩, typeArgs := [],
    inputs := [(⟨"a", ()⟩, allocTy), (⟨"j", ()⟩, fieldIdTy)], output := locsTy,
    body := some (.app heapLoc (.op heapLoc ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs heapLoc "o" (some refTy)
        (.abs heapLoc "k" (some fieldIdTy)
          (.app heapLoc
            (.app heapLoc
              (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩
                (some (.arrow .bool (.arrow .bool .bool))))
              (.app heapLoc
                (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩
                  (some (.arrow .bool .bool)))
                (.app heapLoc
                  (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
                    (.read heapLoc ⟨"a", ()⟩ none))
                  (.bvar heapLoc 1))))
            (.eq heapLoc (.bvar heapLoc 0) (.read heapLoc ⟨"j", ()⟩ none)))))) }

/-- `$__heap.Alloc.unallocatedAt` sits at position 23 (last) of the support block. -/
theorem supportDeclsBeforeHeap_unallocAt_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 23 ++ Decl.func unallocAtWritten .empty ::
        (supportDeclsBeforeHeap info).drop 24 := by
  rfl

/-- The prefix before position 22 sub-splits at the `Locs` datatype. -/
theorem take22_locs_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 22 =
      (supportDeclsBeforeHeap info).take 14 ++ Decl.type (.data locsBlock) .empty ::
        ((supportDeclsBeforeHeap info).take 22).drop 15 := by
  rfl

/-- The prefix before position 23 sub-splits at the `Locs` datatype. -/
theorem take23_locs_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 23 =
      (supportDeclsBeforeHeap info).take 14 ++ Decl.type (.data locsBlock) .empty ::
        ((supportDeclsBeforeHeap info).take 23).drop 15 := by
  rfl

/-! ## Collapsing scheme instances at the walk's context -/

/-- The generic scheme-instance collapse: an operator annotation agreed with a
    context binding the operator to a function with a monomorphic ground scheme
    IS the scheme body. -/
private theorem op_annot_collapse {C : LContext CoreLParams} {ts₂ : TypeScopes}
    {b : LExprM CoreLParams} (hsc : ScopesAnnotAgree C ts₂ b)
    {nm : String} {g : LFunc CoreLParams}
    (hget : C.functions[nm]? = some g) (sty : LMonoTy)
    (htyg : g.type = .ok (.forAll [] sty)) (hgr : LMonoTy.freeVars sty = []) :
    ∀ ty, (⟨nm, ()⟩, ty) ∈ LExpr.opAnnots b → ty = sty := by
  intro ty hty'
  obtain ⟨f, xs, body, hf, htyf, τ, hsub⟩ := hsc.opsInstantiate _ ty hty'
  have hf2 : C.functions[nm]? = some f := hf
  obtain rfl : f = g := (Option.some.inj (hget.symm.trans hf2)).symm
  rw [htyg] at htyf
  injection htyf with hforall
  injection hforall with hxs hbody
  rw [← hbody] at hsub
  exact subst_ground_eq hgr hsub

/-- The `Locs` constructor entry of the walk's context, at any point after the
    `Locs` datatype block of the support prefix: split the related written
    prefix at the block, reconstruct it, read the generated entry off the
    `addMutualBlock` step, and transport it down the rest of the walk. -/
theorem checked_prefix_mkFootprint {P' : Program} {info : HeapInfo}
    {ds mid pre' : List Decl} {C₁ : LContext CoreLParams}
    (hsplit : ds = (supportDeclsBeforeHeap info).take 14
        ++ Decl.type (.data locsBlock) .empty :: mid)
    (hrel : DeclsAnnotRel [] ds pre')
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁) :
    C₁.functions["$__heap.mkFootprint"]?
      = some (constrFunc (T := CoreLParams) locsCtor locsDt) := by
  rw [hsplit] at hrel
  obtain ⟨pre₂', dx', post₂', rfl, hrel14, hdx, hpost₂⟩ := DeclsAnnotRel_split hrel
  have hnosyn14 : ∀ d ∈ (supportDeclsBeforeHeap info).take 14, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have hal14 : aliasesAfterDecls pre₂' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hrel14 hnosyn14)
  rw [hal14] at hdx
  obtain rfl : dx' = Decl.type (.data locsBlock) .empty := locsData_of_rel hdx
  obtain ⟨Ca, Cb, hpre₂WT, hdxWT, hpost₂WT⟩ := DeclsWellTyped_split hWT
  have hadd := DeclWellTyped_data_inv hdxWT
  obtain ⟨-, ds2, fgen, fs2, ks2, -, hfgen, -, -, -⟩ :=
    Lambda.LContext.addMutualBlock_ok_eq _ _ _ hadd
  exact DeclsWellTyped_getElem?_preserved hpost₂WT
    (addMutualBlock_getElem?_new hadd hfgen (genBlockFactory_locs_ctor hfgen))

/-- Core's built-in `Bool.Not` binding survives any typed walk from
    `initTyContext`. -/
theorem checked_prefix_boolNot {P' : Program} {pre' : List Decl}
    {C₁ : LContext CoreLParams}
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁) :
    C₁.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func :=
  DeclsWellTyped_getElem?_preserved hWT coreFactory_boolNot

/-- Core's built-in `Bool.And` binding survives any typed walk from
    `initTyContext`. -/
theorem checked_prefix_boolAnd {P' : Program} {pre' : List Decl}
    {C₁ : LContext CoreLParams}
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁) :
    C₁.functions["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func :=
  DeclsWellTyped_getElem?_preserved hWT coreFactory_boolAnd

/-! ## The checked `$__heap.Alloc.allocated` entry is the pin -/

/-- A checked function related to the written `$__heap.Alloc.allocated` and well
    typed over the default scopes, in a context binding Core's `Bool.Not` and
    `Bool.And`, is the pinned entry for SOME well-typed boolean selector
    subterm: the guard's annotations collapse at the built-ins' monomorphic
    schemes and the table read stays existential. -/
theorem allocatedFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases allocatedWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hnotC : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (handC : C.functions["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func) :
    ∃ selExpr, f'.toLFunc = allocAllocatedFn selExpr heapLoc heapLoc
        (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
        heapLoc heapLoc heapLoc
      ∧ LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] selExpr .bool := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ allocatedWritten.output :: allocatedWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : allocatedWritten.output :: allocatedWritten.inputs.values
        = [.bool, allocTy, refTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl
    · exact ⟨rfl, hafB⟩
    · exact ⟨rfl, hafA⟩
    · exact ⟨rfl, hafR⟩
  obtain ⟨hname, hta, hconstr, hrec, hinputs, hout, hattr, hlem, hbody, hax, hpre, hmeas⟩ :=
    funcAnnotRel_forced hrel rfl hsig
  have hax' : f'.axioms = [] := by
    have h : f'.axioms.map LExpr.eraseTypes = [] := hax
    exact List.map_eq_nil_iff.mp h
  have hpre' : f'.preconditions = [] := by
    have h : f'.preconditions.map (fun p => { p with expr := p.expr.eraseTypes }) = [] := hpre
    exact List.map_eq_nil_iff.mp h
  have hmeas' : f'.measure = none := by
    have h : f'.measure.map LExpr.eraseTypes = none := hmeas
    exact Option.map_eq_none_iff.mp h
  obtain ⟨b, hb, hberase⟩ : ∃ b, f'.body = some b ∧
      b.eraseTypes = .app heapLoc
        (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩ none)
          (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ none)
            (.eq heapLoc (.read heapLoc ⟨"r", ()⟩ none) (.op heapLoc ⟨"Ref.null", ()⟩ none))))
        (.app heapLoc
          (.app heapLoc (.op heapLoc ⟨"select", ()⟩ none)
            (.app heapLoc (.op heapLoc ⟨"$__heapAlloc..members!", ()⟩ none)
              (.read heapLoc ⟨"a", ()⟩ none)))
          (.read heapLoc ⟨"r", ()⟩ none)) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [allocatedWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, allocatedWritten, Option.some.injEq] at hbody
      refine ⟨b, rfl, ?_⟩
      rw [hbody]
      repeat (first
        | rw [er_app (T := CoreLParams) (m := heapLoc)]
        | rw [er_op (T := CoreLParams) (m := heapLoc)]
        | rw [er_op (T := CoreLParams) (m := (default : CoreExprMetadata))]
        | rw [er_read (T := CoreLParams) (m := heapLoc)]
        | rw [er_bvar (T := CoreLParams) (m := heapLoc)]
        | rw [er_abs (T := CoreLParams) (m := heapLoc)]
        | rw [er_quant (T := CoreLParams) (m := heapLoc)]
        | rw [er_ite (T := CoreLParams) (m := heapLoc)]
        | rw [er_eq (T := CoreLParams) (m := heapLoc)]
        | rw [er_const (T := CoreLParams) (m := heapLoc)])
  have hexpr := hwt.bodyTyped b hb
  rw [hout] at hexpr
  obtain ⟨hty, -, hsc⟩ := hexpr
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope allocatedWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have hr : (funcScopes ts₀ f').find? ⟨"r", ()⟩ = some (.forAll [] refTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hnot := op_annot_collapse hsc hnotC (.arrow .bool .bool) rfl rfl
  have hand := op_annot_collapse hsc handC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  obtain ⟨sel, hforced, hselty, hselerase⟩ :=
    allocatedBody_annots_forced hr hberase hty hnot hand hsc.fvarsDeclared
  have hbody' : f'.body = some (allocAllocatedBody sel heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc) := by
    rw [hb, hforced]
    rfl
  refine ⟨sel, ?_, hselty⟩
  have hf' : f' = (allocAllocatedFn sel heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc).toFunc := by
    apply func_ext
    · exact hname
    · exact hta
    · exact hconstr
    · exact hrec
    · exact hinputs
    · exact hout
    · exact hbody'
    · exact hattr
    · exact hax'
    · exact hpre'
    · exact hmeas'
    · exact hlem
  rw [hf']
  rfl

/-! ## The checked `$__heap.Alloc.unallocated` entry is the pin -/

/-- A checked function related to the written `$__heap.Alloc.unallocated` and
    well typed over the default scopes, in a context binding the `Locs`
    constructor and Core's `Bool.Not`, is the pinned entry. -/
theorem unallocFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases unallocWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hctor : C.functions["$__heap.mkFootprint"]?
      = some (constrFunc (T := CoreLParams) locsCtor locsDt))
    (hnotC : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func) :
    f'.toLFunc = allocUnallocFn heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ unallocWritten.output :: unallocWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : unallocWritten.output :: unallocWritten.inputs.values
        = [locsTy, allocTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl
    · exact ⟨rfl, hafL⟩
    · exact ⟨rfl, hafA⟩
  obtain ⟨hname, hta, hconstr, hrec, hinputs, hout, hattr, hlem, hbody, hax, hpre, hmeas⟩ :=
    funcAnnotRel_forced hrel rfl hsig
  have hax' : f'.axioms = [] := by
    have h : f'.axioms.map LExpr.eraseTypes = [] := hax
    exact List.map_eq_nil_iff.mp h
  have hpre' : f'.preconditions = [] := by
    have h : f'.preconditions.map (fun p => { p with expr := p.expr.eraseTypes }) = [] := hpre
    exact List.map_eq_nil_iff.mp h
  have hmeas' : f'.measure = none := by
    have h : f'.measure.map LExpr.eraseTypes = none := hmeas
    exact Option.map_eq_none_iff.mp h
  obtain ⟨b, hb, hberase⟩ : ∃ b, f'.body = some b ∧
      b.eraseTypes = .app heapLoc (.op heapLoc ⟨"$__heap.mkFootprint", ()⟩ none)
        (.abs heapLoc "o" none (.abs heapLoc "k" none
          (.app heapLoc
            (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ none)
            (.app heapLoc
              (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
                (.read heapLoc ⟨"a", ()⟩ none))
              (.bvar heapLoc 1))))) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [unallocWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, unallocWritten, Option.some.injEq] at hbody
      refine ⟨b, rfl, ?_⟩
      rw [hbody]
      repeat (first
        | rw [er_app (T := CoreLParams) (m := heapLoc)]
        | rw [er_op (T := CoreLParams) (m := heapLoc)]
        | rw [er_op (T := CoreLParams) (m := (default : CoreExprMetadata))]
        | rw [er_read (T := CoreLParams) (m := heapLoc)]
        | rw [er_bvar (T := CoreLParams) (m := heapLoc)]
        | rw [er_abs (T := CoreLParams) (m := heapLoc)]
        | rw [er_quant (T := CoreLParams) (m := heapLoc)]
        | rw [er_ite (T := CoreLParams) (m := heapLoc)]
        | rw [er_eq (T := CoreLParams) (m := heapLoc)]
        | rw [er_const (T := CoreLParams) (m := heapLoc)])
  have hexpr := hwt.bodyTyped b hb
  rw [hout] at hexpr
  obtain ⟨hty, -, hsc⟩ := hexpr
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope unallocWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have ha : (funcScopes ts₀ f').find? ⟨"a", ()⟩ = some (.forAll [] allocTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hfp := op_annot_collapse hsc hctor (.arrow bitsTy locsTy) rfl rfl
  have hnot := op_annot_collapse hsc hnotC (.arrow .bool .bool) rfl rfl
  have hforced := unallocBody_annots_forced ha hberase hty hfp hnot hsc.fvarsDeclared
  have hbody' : f'.body = some (allocUnallocBody heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc) := by
    rw [hb, hforced]
    rfl
  have hf' : f' = (allocUnallocFn heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc := by
    apply func_ext
    · exact hname
    · exact hta
    · exact hconstr
    · exact hrec
    · exact hinputs
    · exact hout
    · exact hbody'
    · exact hattr
    · exact hax'
    · exact hpre'
    · exact hmeas'
    · exact hlem
  rw [hf']
  rfl

/-! ## The checked `$__heap.Alloc.unallocatedAt` entry is the pin -/

/-- A checked function related to the written `$__heap.Alloc.unallocatedAt` and
    well typed over the default scopes, in a context binding the `Locs`
    constructor and Core's `Bool.Not` and `Bool.And`, is the pinned entry. -/
theorem unallocAtFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases unallocAtWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hctor : C.functions["$__heap.mkFootprint"]?
      = some (constrFunc (T := CoreLParams) locsCtor locsDt))
    (hnotC : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (handC : C.functions["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func) :
    f'.toLFunc = allocUnallocAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ unallocAtWritten.output :: unallocAtWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : unallocAtWritten.output :: unallocAtWritten.inputs.values
        = [locsTy, allocTy, fieldIdTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl
    · exact ⟨rfl, hafL⟩
    · exact ⟨rfl, hafA⟩
    · exact ⟨rfl, hafF⟩
  obtain ⟨hname, hta, hconstr, hrec, hinputs, hout, hattr, hlem, hbody, hax, hpre, hmeas⟩ :=
    funcAnnotRel_forced hrel rfl hsig
  have hax' : f'.axioms = [] := by
    have h : f'.axioms.map LExpr.eraseTypes = [] := hax
    exact List.map_eq_nil_iff.mp h
  have hpre' : f'.preconditions = [] := by
    have h : f'.preconditions.map (fun p => { p with expr := p.expr.eraseTypes }) = [] := hpre
    exact List.map_eq_nil_iff.mp h
  have hmeas' : f'.measure = none := by
    have h : f'.measure.map LExpr.eraseTypes = none := hmeas
    exact Option.map_eq_none_iff.mp h
  obtain ⟨b, hb, hberase⟩ : ∃ b, f'.body = some b ∧
      b.eraseTypes = .app heapLoc (.op heapLoc ⟨"$__heap.mkFootprint", ()⟩ none)
        (.abs heapLoc "o" none (.abs heapLoc "k" none
          (.app heapLoc
            (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩ none)
              (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ none)
                (.app heapLoc
                  (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
                    (.read heapLoc ⟨"a", ()⟩ none))
                  (.bvar heapLoc 1))))
            (.eq heapLoc (.bvar heapLoc 0) (.read heapLoc ⟨"j", ()⟩ none))))) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [unallocAtWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, unallocAtWritten, Option.some.injEq] at hbody
      refine ⟨b, rfl, ?_⟩
      rw [hbody]
      repeat (first
        | rw [er_app (T := CoreLParams) (m := heapLoc)]
        | rw [er_op (T := CoreLParams) (m := heapLoc)]
        | rw [er_op (T := CoreLParams) (m := (default : CoreExprMetadata))]
        | rw [er_read (T := CoreLParams) (m := heapLoc)]
        | rw [er_bvar (T := CoreLParams) (m := heapLoc)]
        | rw [er_abs (T := CoreLParams) (m := heapLoc)]
        | rw [er_quant (T := CoreLParams) (m := heapLoc)]
        | rw [er_ite (T := CoreLParams) (m := heapLoc)]
        | rw [er_eq (T := CoreLParams) (m := heapLoc)]
        | rw [er_const (T := CoreLParams) (m := heapLoc)])
  have hexpr := hwt.bodyTyped b hb
  rw [hout] at hexpr
  obtain ⟨hty, -, hsc⟩ := hexpr
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope unallocAtWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have ha : (funcScopes ts₀ f').find? ⟨"a", ()⟩ = some (.forAll [] allocTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hfp := op_annot_collapse hsc hctor (.arrow bitsTy locsTy) rfl rfl
  have hnot := op_annot_collapse hsc hnotC (.arrow .bool .bool) rfl rfl
  have hand := op_annot_collapse hsc handC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have hforced := unallocAtBody_annots_forced ha hberase hty hfp hnot hand hsc.fvarsDeclared
  have hbody' : f'.body = some (allocUnallocAtBody heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
    rw [hb, hforced]
    rfl
  have hf' : f' = (allocUnallocAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc := by
    apply func_ext
    · exact hname
    · exact hta
    · exact hconstr
    · exact hrec
    · exact hinputs
    · exact hout
    · exact hbody'
    · exact hattr
    · exact hax'
    · exact hpre'
    · exact hmeas'
    · exact hlem
  rw [hf']
  rfl

/-! ## The checked runtime-factory entries -/

/-- `$__heap.Alloc.allocated` of the checked program's runtime factory is the
    pinned null-guarded table read, for some well-typed boolean selector. -/
theorem allocated_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    ∃ selExpr,
      (runtimeFactoryOf Core.Factory P'.decls)["$__heap.Alloc.allocated"]?
        = some (allocAllocatedFn selExpr heapLoc heapLoc (default : CoreExprMetadata)
            heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc)
      ∧ LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] selExpr .bool := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 6
      ++ Decl.func allocatedWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 7 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_allocated_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 6, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  obtain ⟨sel, hentry, hselty⟩ := allocatedFn_of_rel hfrel (by intro a ha; simp at ha) hfwt
    (checked_prefix_boolNot hpreWT) (checked_prefix_boolAnd hpreWT)
  have hf' : f' = (allocAllocatedFn sel heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  refine ⟨sel, ?_, hselty⟩
  rw [hP', hf']
  have hnotin : "$__heap.Alloc.allocated" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (allocAllocatedFn sel heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc).toFunc md')
    (allocAllocatedFn sel heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("$__heap.Alloc.allocated" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `$__heap.Alloc.unallocated` of the checked program's runtime factory is the
    pinned unallocated-locations footprint. -/
theorem unalloc_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["$__heap.Alloc.unallocated"]?
      = some (allocUnallocFn heapLoc heapLoc heapLoc heapLoc heapLoc
          (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 22
      ++ Decl.func unallocWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 23 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_unalloc_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 22, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  have hctor := checked_prefix_mkFootprint (take22_locs_split info) hpreRel hpreWT
  have hentry : f'.toLFunc = allocUnallocFn heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc :=
    unallocFn_of_rel hfrel (by intro a ha; simp at ha) hfwt hctor
      (checked_prefix_boolNot hpreWT)
  have hf' : f' = (allocUnallocFn heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "$__heap.Alloc.unallocated" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (allocUnallocFn heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
    (allocUnallocFn heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("$__heap.Alloc.unallocated" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `$__heap.Alloc.unallocatedAt` of the checked program's runtime factory is the
    pinned per-field unallocated footprint. -/
theorem unallocAt_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["$__heap.Alloc.unallocatedAt"]?
      = some (allocUnallocAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
          heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 23
      ++ Decl.func unallocAtWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 24 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_unallocAt_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 23, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  have hctor := checked_prefix_mkFootprint (take23_locs_split info) hpreRel hpreWT
  have hentry : f'.toLFunc = allocUnallocAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc :=
    unallocAtFn_of_rel hfrel (by intro a ha; simp at ha) hfwt hctor
      (checked_prefix_boolNot hpreWT) (checked_prefix_boolAnd hpreWT)
  have hf' : f' = (allocUnallocAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "$__heap.Alloc.unallocatedAt" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (allocUnallocAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
    (allocUnallocAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("$__heap.Alloc.unallocatedAt" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

end Core.Heap.Proofs.DirectLaws
