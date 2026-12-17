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
import all StrataTest.HeapProofs.DirectLaws.MemAt
import all StrataTest.HeapProofs.DirectLaws.MemObject
import all StrataTest.HeapProofs.DirectLaws.MemObjs
import all StrataTest.HeapProofs.DirectLaws.MemUnion
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedRigidity
import all StrataTest.HeapProofs.DirectLaws.CheckedWalk
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAllocTargets

/-! # Direct heap laws: the `Locs` operation targets

The support-block law targets of the four `Locs`-operation membership laws:
`Locs.at` (position 17), `Locs.object` (18), `Locs.objs` (19) and
`Locs.union` (20). Each written literal is verified against the shipped block
by a positional `rfl` split — the `Bool.And`/`Bool.Or` operator nodes come from
`boolAndOp`/`boolOrOp` (`opExpr`), so they carry DEFAULT metadata and their
monomorphic type annotation, unlike every other node (synthesized heap
location, unannotated).

The checked entries are pinned exactly as for the allocation-side targets:
erasure plus signature rigidity force everything but the body annotations; the
`$__heap.mkFootprint` and `Bool.And`/`Bool.Or` annotations collapse at their
monomorphic ground schemes, and every other annotation — including the
polymorphic `select` and the inner `Locs.mem` calls of `Locs.union` — is
forced structurally by the application spine, the forced binder types and the
formals' scope entries. No Map machinery and no `select` context fact is
pinned: the spine alone determines the instantiation. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis
open Strata.Util (HMap HMaps)

/-! ## The written targets -/

/-- The shipped `Locs.at`:
    `function Locs.at(p : Ref, j : FieldId) : Locs :=
       $__heap.mkFootprint(λ o k. o == p && k == j)`. -/
def atWritten : Function :=
  { name := ⟨"Locs.at", ()⟩, typeArgs := [],
    inputs := [(⟨"p", ()⟩, refTy), (⟨"j", ()⟩, fieldIdTy)], output := locsTy,
    body := some (.app heapLoc (.op heapLoc ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs heapLoc "o" (some refTy)
        (.abs heapLoc "k" (some fieldIdTy)
          (.app heapLoc
            (.app heapLoc
              (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩
                (some (.arrow .bool (.arrow .bool .bool))))
              (.eq heapLoc (.bvar heapLoc 1) (.read heapLoc ⟨"p", ()⟩ none)))
            (.eq heapLoc (.bvar heapLoc 0) (.read heapLoc ⟨"j", ()⟩ none)))))) }

/-- `Locs.at` sits at position 17 of the support block. -/
theorem supportDeclsBeforeHeap_at_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 17 ++ Decl.func atWritten .empty ::
        (supportDeclsBeforeHeap info).drop 18 := by
  rfl

/-- The shipped `Locs.object`:
    `function Locs.object(p : Ref) : Locs := $__heap.mkFootprint(λ o k. o == p)`. -/
def objectWritten : Function :=
  { name := ⟨"Locs.object", ()⟩, typeArgs := [],
    inputs := [(⟨"p", ()⟩, refTy)], output := locsTy,
    body := some (.app heapLoc (.op heapLoc ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs heapLoc "o" (some refTy)
        (.abs heapLoc "k" (some fieldIdTy)
          (.eq heapLoc (.bvar heapLoc 1) (.read heapLoc ⟨"p", ()⟩ none))))) }

/-- `Locs.object` sits at position 18 of the support block. -/
theorem supportDeclsBeforeHeap_object_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 18 ++ Decl.func objectWritten .empty ::
        (supportDeclsBeforeHeap info).drop 19 := by
  rfl

/-- The shipped `Locs.objs`:
    `function Locs.objs(s : Map Ref bool, j : FieldId) : Locs :=
       $__heap.mkFootprint(λ o k. select(s, o) && k == j)`. -/
def objsWritten : Function :=
  { name := ⟨"Locs.objs", ()⟩, typeArgs := [],
    inputs := [(⟨"s", ()⟩, mapRefBoolTy), (⟨"j", ()⟩, fieldIdTy)], output := locsTy,
    body := some (.app heapLoc (.op heapLoc ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs heapLoc "o" (some refTy)
        (.abs heapLoc "k" (some fieldIdTy)
          (.app heapLoc
            (.app heapLoc
              (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩
                (some (.arrow .bool (.arrow .bool .bool))))
              (.app heapLoc
                (.app heapLoc (.op heapLoc ⟨"select", ()⟩ none)
                  (.read heapLoc ⟨"s", ()⟩ none))
                (.bvar heapLoc 1)))
            (.eq heapLoc (.bvar heapLoc 0) (.read heapLoc ⟨"j", ()⟩ none)))))) }

/-- `Locs.objs` sits at position 19 of the support block. -/
theorem supportDeclsBeforeHeap_objs_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 19 ++ Decl.func objsWritten .empty ::
        (supportDeclsBeforeHeap info).drop 20 := by
  rfl

/-- The shipped `Locs.union`:
    `function Locs.union(A : Locs, B : Locs) : Locs :=
       $__heap.mkFootprint(λ o k. Locs.mem(A,o,k) || Locs.mem(B,o,k))`. -/
def unionWritten : Function :=
  { name := ⟨"Locs.union", ()⟩, typeArgs := [],
    inputs := [(⟨"A", ()⟩, locsTy), (⟨"B", ()⟩, locsTy)], output := locsTy,
    body := some (.app heapLoc (.op heapLoc ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs heapLoc "o" (some refTy)
        (.abs heapLoc "k" (some fieldIdTy)
          (.app heapLoc
            (.app heapLoc
              (.op (default : CoreExprMetadata) ⟨"Bool.Or", ()⟩
                (some (.arrow .bool (.arrow .bool .bool))))
              (.app heapLoc
                (.app heapLoc
                  (.app heapLoc (.op heapLoc ⟨"Locs.mem", ()⟩ none)
                    (.read heapLoc ⟨"A", ()⟩ none))
                  (.bvar heapLoc 1))
                (.bvar heapLoc 0)))
            (.app heapLoc
              (.app heapLoc
                (.app heapLoc (.op heapLoc ⟨"Locs.mem", ()⟩ none)
                  (.read heapLoc ⟨"B", ()⟩ none))
                (.bvar heapLoc 1))
              (.bvar heapLoc 0)))))) }

/-- `Locs.union` sits at position 20 of the support block. -/
theorem supportDeclsBeforeHeap_union_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 20 ++ Decl.func unionWritten .empty ::
        (supportDeclsBeforeHeap info).drop 21 := by
  rfl

/-- The prefix before position 17 sub-splits at the `Locs` datatype. -/
theorem take17_locs_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 17 =
      (supportDeclsBeforeHeap info).take 14 ++ Decl.type (.data locsBlock) .empty ::
        ((supportDeclsBeforeHeap info).take 17).drop 15 := by
  rfl

/-- The prefix before position 18 sub-splits at the `Locs` datatype. -/
theorem take18_locs_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 18 =
      (supportDeclsBeforeHeap info).take 14 ++ Decl.type (.data locsBlock) .empty ::
        ((supportDeclsBeforeHeap info).take 18).drop 15 := by
  rfl

/-- The prefix before position 19 sub-splits at the `Locs` datatype. -/
theorem take19_locs_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 19 =
      (supportDeclsBeforeHeap info).take 14 ++ Decl.type (.data locsBlock) .empty ::
        ((supportDeclsBeforeHeap info).take 19).drop 15 := by
  rfl

/-- The prefix before position 20 sub-splits at the `Locs` datatype. -/
theorem take20_locs_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 20 =
      (supportDeclsBeforeHeap info).take 14 ++ Decl.type (.data locsBlock) .empty ::
        ((supportDeclsBeforeHeap info).take 20).drop 15 := by
  rfl

/-- Core's built-in `Bool.Or` binding survives any typed walk from
    `initTyContext`. -/
theorem checked_prefix_boolOr {P' : Program} {pre' : List Decl}
    {C₁ : LContext CoreLParams}
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁) :
    C₁.functions["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func :=
  DeclsWellTyped_getElem?_preserved hWT coreFactory_boolOr

/-- The `Locs.objs` membership-table type is alias-free when no alias bears a
    heap tycon name or the builtin `Map`. -/
private theorem aliasFree_mapRefBool {aliases : List TypeAlias}
    (h : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hmap : ∀ a ∈ aliases, a.name ≠ "Map") :
    LMonoTy.aliasFree aliases mapRefBoolTy := by
  have hne : ∀ n ∈ heapSigTyconNames, ∀ a ∈ aliases, a.name ≠ n :=
    fun n hn a ha he => (h a ha) (he ▸ hn)
  simp only [LMonoTy.aliasFree, LMonoTys.aliasFree, and_true]
  exact ⟨alias_find?_none hmap,
    alias_find?_none (hne _ (by simp [heapSigTyconNames])),
    alias_find?_none (hne _ (by simp [heapSigTyconNames]))⟩

/-! ## Body-annotation forcing

As in `CheckedRigidity`: each lemma shows that any expression with the written
body's erasure that the checked typing relation accepts IS the pinned annotated
literal. The constructor and boolean-operator joints come from their collapsed
monomorphic scheme instances; everything else — bound variables from the forced
binders, free variables from the equations or the scope, and the polymorphic
`select`/`Locs.mem` operators from the spine — is forced structurally. -/

/-- Annotation forcing for the `Locs.at` body
    `$__heap.mkFootprint(λ o k. o == p && k == j)`. Both formals' annotations
    are forced by the equations with the bound variables: no scope lookup. -/
theorem atBody_annots_forced
    {b : LExprM CoreLParams}
    {w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ : CoreExprMetadata}
    (herase : b.eraseTypes = .app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs w₃ "o" none (.abs w₄ "k" none
        (.app w₅
          (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ none)
            (.eq w₈ (.bvar w₉ 1) (.read w₁₀ ⟨"p", ()⟩ none)))
          (.eq w₁₁ (.bvar w₁₂ 0) (.read w₁₃ ⟨"j", ()⟩ none))))))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b locsTy)
    (hfp : ∀ ty, (⟨"$__heap.mkFootprint", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow bitsTy locsTy)
    (hand : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool)) :
    b = locsAtBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ := by
  obtain ⟨bf, ba, rfl, hbf, hba⟩ := eraseTypes_eq_app herase
  obtain ⟨a₂, rfl⟩ := eraseTypes_eq_op hbf
  obtain ⟨a₃, b₃, rfl, hb₃⟩ := eraseTypes_eq_abs hba
  obtain ⟨a₄, b₄, rfl, hb₄⟩ := eraseTypes_eq_abs hb₃
  obtain ⟨bAndApp, bEq2, rfl, hAndApp, hEq2⟩ := eraseTypes_eq_app hb₄
  obtain ⟨bAndOpApp, bEq1, rfl, hAndOpApp, hEq1⟩ := eraseTypes_eq_app hAndApp
  obtain ⟨a₇, rfl⟩ := eraseTypes_eq_op hAndOpApp
  obtain ⟨e₁, e₂, rfl, he₁, he₂⟩ := eraseTypes_eq_eq hEq1
  obtain rfl := eraseTypes_eq_bvar he₁
  obtain ⟨a₁₀, rfl⟩ := eraseTypes_eq_fvar he₂
  obtain ⟨e₃, e₄, rfl, he₃, he₄⟩ := eraseTypes_eq_eq hEq2
  obtain rfl := eraseTypes_eq_bvar he₃
  obtain ⟨a₁₃, rfl⟩ := eraseTypes_eq_fvar he₄
  obtain ⟨aty₁, hopfp, hargabs⟩ := HasTypeA.app_inv hty
  obtain rfl := HasTypeA.op_inv_opt hopfp
  have hfp' := hfp (.arrow aty₁ locsTy) (by simp [LExpr.opAnnots])
  obtain rfl : aty₁ = bitsTy := by
    have h := hfp'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₃, rty₃, rfl, hty₃, hb₃ty⟩ := HasTypeA.abs_inv_opt hargabs
  obtain ⟨rfl, rfl⟩ : refTy = aty₃ ∧ (LMonoTy.arrow fieldIdTy .bool) = rty₃ := by
    have h := hty₃
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  obtain ⟨aty₄, rty₄, rfl, hty₄, hb₄ty⟩ := HasTypeA.abs_inv_opt hb₃ty
  obtain ⟨rfl, rfl⟩ : fieldIdTy = aty₄ ∧ (LMonoTy.bool) = rty₄ := by
    have h := hty₄
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨atyEq2, hfnAnd, heq2v⟩ := HasTypeA.app_inv hb₄ty
  obtain ⟨atyEq1, hopAnd, heq1v⟩ := HasTypeA.app_inv hfnAnd
  obtain rfl := HasTypeA.op_inv_opt hopAnd
  have hand' := hand (.arrow atyEq1 (.arrow atyEq2 .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyEq1 = LMonoTy.bool ∧ atyEq2 = LMonoTy.bool := by
    have h := hand'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨tyE1, -, hbv1, hfvp⟩ := HasTypeA.eq_inv heq1v
  have hbv1' := HasTypeA.bvar_inv hbv1
  obtain rfl : tyE1 = refTy := by
    have h := hbv1'
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain rfl := HasTypeA.fvar_inv_opt hfvp
  obtain ⟨tyE2, -, hbv0, hfvj⟩ := HasTypeA.eq_inv heq2v
  have hbv0' := HasTypeA.bvar_inv hbv0
  obtain rfl : tyE2 = fieldIdTy := by
    have h := hbv0'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain rfl := HasTypeA.fvar_inv_opt hfvj
  rfl

/-- Annotation forcing for the `Locs.object` body
    `$__heap.mkFootprint(λ o k. o == p)`. -/
theorem objectBody_annots_forced
    {b : LExprM CoreLParams}
    {w₁ w₂ w₃ w₄ w₅ w₆ w₇ : CoreExprMetadata}
    (herase : b.eraseTypes = .app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs w₃ "o" none (.abs w₄ "k" none
        (.eq w₅ (.bvar w₆ 1) (.read w₇ ⟨"p", ()⟩ none)))))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b locsTy)
    (hfp : ∀ ty, (⟨"$__heap.mkFootprint", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow bitsTy locsTy) :
    b = locsObjectBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ := by
  obtain ⟨bf, ba, rfl, hbf, hba⟩ := eraseTypes_eq_app herase
  obtain ⟨a₂, rfl⟩ := eraseTypes_eq_op hbf
  obtain ⟨a₃, b₃, rfl, hb₃⟩ := eraseTypes_eq_abs hba
  obtain ⟨a₄, b₄, rfl, hb₄⟩ := eraseTypes_eq_abs hb₃
  obtain ⟨e₁, e₂, rfl, he₁, he₂⟩ := eraseTypes_eq_eq hb₄
  obtain rfl := eraseTypes_eq_bvar he₁
  obtain ⟨a₇, rfl⟩ := eraseTypes_eq_fvar he₂
  obtain ⟨aty₁, hopfp, hargabs⟩ := HasTypeA.app_inv hty
  obtain rfl := HasTypeA.op_inv_opt hopfp
  have hfp' := hfp (.arrow aty₁ locsTy) (by simp [LExpr.opAnnots])
  obtain rfl : aty₁ = bitsTy := by
    have h := hfp'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₃, rty₃, rfl, hty₃, hb₃ty⟩ := HasTypeA.abs_inv_opt hargabs
  obtain ⟨rfl, rfl⟩ : refTy = aty₃ ∧ (LMonoTy.arrow fieldIdTy .bool) = rty₃ := by
    have h := hty₃
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  obtain ⟨aty₄, rty₄, rfl, hty₄, hb₄ty⟩ := HasTypeA.abs_inv_opt hb₃ty
  obtain ⟨rfl, rfl⟩ : fieldIdTy = aty₄ ∧ (LMonoTy.bool) = rty₄ := by
    have h := hty₄
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨tyE, -, hbv1, hfvp⟩ := HasTypeA.eq_inv hb₄ty
  have hbv1' := HasTypeA.bvar_inv hbv1
  obtain rfl : tyE = refTy := by
    have h := hbv1'
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain rfl := HasTypeA.fvar_inv_opt hfvp
  rfl

/-- Annotation forcing for the `Locs.objs` body
    `$__heap.mkFootprint(λ o k. select(s, o) && k == j)`. The polymorphic
    `select` instantiation is forced by the spine: its result is pinned by the
    `Bool.And` collapse, its second argument by the bound variable, and its
    first argument by the formal's scope entry. -/
theorem objsBody_annots_forced {ts : TypeScopes}
    (hs : ts.find? ⟨"s", ()⟩ = some (.forAll [] mapRefBoolTy))
    {b : LExprM CoreLParams}
    {w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ : CoreExprMetadata}
    (herase : b.eraseTypes = .app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs w₃ "o" none (.abs w₄ "k" none
        (.app w₅
          (.app w₆ (.op w₇ ⟨"Bool.And", ()⟩ none)
            (.app w₈ (.app w₉ (.op w₁₀ ⟨"select", ()⟩ none)
              (.read w₁₁ ⟨"s", ()⟩ none)) (.bvar w₁₂ 1)))
          (.eq w₁₃ (.bvar w₁₄ 0) (.read w₁₅ ⟨"j", ()⟩ none))))))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b locsTy)
    (hfp : ∀ ty, (⟨"$__heap.mkFootprint", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow bitsTy locsTy)
    (hand : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = locsObjsBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ := by
  obtain ⟨bf, ba, rfl, hbf, hba⟩ := eraseTypes_eq_app herase
  obtain ⟨a₂, rfl⟩ := eraseTypes_eq_op hbf
  obtain ⟨a₃, b₃, rfl, hb₃⟩ := eraseTypes_eq_abs hba
  obtain ⟨a₄, b₄, rfl, hb₄⟩ := eraseTypes_eq_abs hb₃
  obtain ⟨bAndApp, bEq, rfl, hAndApp, hEq⟩ := eraseTypes_eq_app hb₄
  obtain ⟨bAndOpApp, bSel, rfl, hAndOpApp, hSel⟩ := eraseTypes_eq_app hAndApp
  obtain ⟨a₇, rfl⟩ := eraseTypes_eq_op hAndOpApp
  obtain ⟨bSel1, bBv, rfl, hSel1, hBv⟩ := eraseTypes_eq_app hSel
  obtain ⟨bSelOp, bFs, rfl, hSelOp, hFs⟩ := eraseTypes_eq_app hSel1
  obtain ⟨a₁₀, rfl⟩ := eraseTypes_eq_op hSelOp
  obtain ⟨a₁₁, rfl⟩ := eraseTypes_eq_fvar hFs
  obtain rfl := eraseTypes_eq_bvar hBv
  obtain ⟨e₁, e₂, rfl, he₁, he₂⟩ := eraseTypes_eq_eq hEq
  obtain rfl := eraseTypes_eq_bvar he₁
  obtain ⟨a₁₅, rfl⟩ := eraseTypes_eq_fvar he₂
  obtain ⟨aty₁, hopfp, hargabs⟩ := HasTypeA.app_inv hty
  obtain rfl := HasTypeA.op_inv_opt hopfp
  have hfp' := hfp (.arrow aty₁ locsTy) (by simp [LExpr.opAnnots])
  obtain rfl : aty₁ = bitsTy := by
    have h := hfp'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₃, rty₃, rfl, hty₃, hb₃ty⟩ := HasTypeA.abs_inv_opt hargabs
  obtain ⟨rfl, rfl⟩ : refTy = aty₃ ∧ (LMonoTy.arrow fieldIdTy .bool) = rty₃ := by
    have h := hty₃
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  obtain ⟨aty₄, rty₄, rfl, hty₄, hb₄ty⟩ := HasTypeA.abs_inv_opt hb₃ty
  obtain ⟨rfl, rfl⟩ : fieldIdTy = aty₄ ∧ (LMonoTy.bool) = rty₄ := by
    have h := hty₄
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨atyEq, hfnAnd, heqv⟩ := HasTypeA.app_inv hb₄ty
  obtain ⟨atySel, hopAnd, hselv⟩ := HasTypeA.app_inv hfnAnd
  obtain rfl := HasTypeA.op_inv_opt hopAnd
  have hand' := hand (.arrow atySel (.arrow atyEq .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atySel = LMonoTy.bool ∧ atyEq = LMonoTy.bool := by
    have h := hand'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨atyO, hfnsel, hbv⟩ := HasTypeA.app_inv hselv
  have hbv' := HasTypeA.bvar_inv hbv
  obtain rfl : atyO = refTy := by
    have h := hbv'
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain ⟨atyS, hopsel, hfvs⟩ := HasTypeA.app_inv hfnsel
  obtain rfl := HasTypeA.op_inv_opt hopsel
  obtain rfl := HasTypeA.fvar_inv_opt hfvs
  have hsl := hfv ⟨"s", ()⟩ atyS (by simp [LExpr.freeVars])
  rw [hs] at hsl
  obtain rfl : atyS = mapRefBoolTy := by simpa using hsl.symm
  obtain ⟨tyE, -, hbv0, hfvj⟩ := HasTypeA.eq_inv heqv
  have hbv0' := HasTypeA.bvar_inv hbv0
  obtain rfl : tyE = fieldIdTy := by
    have h := hbv0'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain rfl := HasTypeA.fvar_inv_opt hfvj
  rfl

/-- Annotation forcing for the `Locs.union` body
    `$__heap.mkFootprint(λ o k. Locs.mem(A,o,k) || Locs.mem(B,o,k))`. The two
    `Locs.mem` instantiations are forced by the spine: their results by the
    `Bool.Or` collapse, their index arguments by the bound variables, and their
    footprint arguments by the formals' scope entries. -/
theorem unionBody_annots_forced {ts : TypeScopes}
    (hA : ts.find? ⟨"A", ()⟩ = some (.forAll [] locsTy))
    (hB : ts.find? ⟨"B", ()⟩ = some (.forAll [] locsTy))
    {b : LExprM CoreLParams}
    {w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀ w₂₁ :
      CoreExprMetadata}
    (herase : b.eraseTypes = .app w₁ (.op w₂ ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs w₃ "o" none (.abs w₄ "k" none
        (.app w₅
          (.app w₆ (.op w₇ ⟨"Bool.Or", ()⟩ none)
            (.app w₈ (.app w₉ (.app w₁₀ (.op w₁₁ ⟨"Locs.mem", ()⟩ none)
              (.read w₁₂ ⟨"A", ()⟩ none)) (.bvar w₁₃ 1)) (.bvar w₁₄ 0)))
          (.app w₁₅ (.app w₁₆ (.app w₁₇ (.op w₁₈ ⟨"Locs.mem", ()⟩ none)
            (.read w₁₉ ⟨"B", ()⟩ none)) (.bvar w₂₀ 1)) (.bvar w₂₁ 0))))))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b locsTy)
    (hfp : ∀ ty, (⟨"$__heap.mkFootprint", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow bitsTy locsTy)
    (hor : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = locsUnionBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈
      w₁₉ w₂₀ w₂₁ := by
  obtain ⟨bf, ba, rfl, hbf, hba⟩ := eraseTypes_eq_app herase
  obtain ⟨a₂, rfl⟩ := eraseTypes_eq_op hbf
  obtain ⟨a₃, b₃, rfl, hb₃⟩ := eraseTypes_eq_abs hba
  obtain ⟨a₄, b₄, rfl, hb₄⟩ := eraseTypes_eq_abs hb₃
  obtain ⟨bOrApp, bMB, rfl, hOrApp, hMB⟩ := eraseTypes_eq_app hb₄
  obtain ⟨bOrOpApp, bMA, rfl, hOrOpApp, hMA⟩ := eraseTypes_eq_app hOrApp
  obtain ⟨a₇, rfl⟩ := eraseTypes_eq_op hOrOpApp
  obtain ⟨bMA2, bBvA0, rfl, hMA2, hBvA0⟩ := eraseTypes_eq_app hMA
  obtain ⟨bMA1, bBvA1, rfl, hMA1, hBvA1⟩ := eraseTypes_eq_app hMA2
  obtain ⟨bMAop, bFA, rfl, hMAop, hFA⟩ := eraseTypes_eq_app hMA1
  obtain ⟨a₁₁, rfl⟩ := eraseTypes_eq_op hMAop
  obtain ⟨a₁₂, rfl⟩ := eraseTypes_eq_fvar hFA
  obtain rfl := eraseTypes_eq_bvar hBvA1
  obtain rfl := eraseTypes_eq_bvar hBvA0
  obtain ⟨bMB2, bBvB0, rfl, hMB2, hBvB0⟩ := eraseTypes_eq_app hMB
  obtain ⟨bMB1, bBvB1, rfl, hMB1, hBvB1⟩ := eraseTypes_eq_app hMB2
  obtain ⟨bMBop, bFB, rfl, hMBop, hFB⟩ := eraseTypes_eq_app hMB1
  obtain ⟨a₁₈, rfl⟩ := eraseTypes_eq_op hMBop
  obtain ⟨a₁₉, rfl⟩ := eraseTypes_eq_fvar hFB
  obtain rfl := eraseTypes_eq_bvar hBvB1
  obtain rfl := eraseTypes_eq_bvar hBvB0
  obtain ⟨aty₁, hopfp, hargabs⟩ := HasTypeA.app_inv hty
  obtain rfl := HasTypeA.op_inv_opt hopfp
  have hfp' := hfp (.arrow aty₁ locsTy) (by simp [LExpr.opAnnots])
  obtain rfl : aty₁ = bitsTy := by
    have h := hfp'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨aty₃, rty₃, rfl, hty₃, hb₃ty⟩ := HasTypeA.abs_inv_opt hargabs
  obtain ⟨rfl, rfl⟩ : refTy = aty₃ ∧ (LMonoTy.arrow fieldIdTy .bool) = rty₃ := by
    have h := hty₃
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  obtain ⟨aty₄, rty₄, rfl, hty₄, hb₄ty⟩ := HasTypeA.abs_inv_opt hb₃ty
  obtain ⟨rfl, rfl⟩ : fieldIdTy = aty₄ ∧ (LMonoTy.bool) = rty₄ := by
    have h := hty₄
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨atyMB, hfnOr, hmbv⟩ := HasTypeA.app_inv hb₄ty
  obtain ⟨atyMA, hopOr, hmav⟩ := HasTypeA.app_inv hfnOr
  obtain rfl := HasTypeA.op_inv_opt hopOr
  have hor' := hor (.arrow atyMA (.arrow atyMB .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyMA = LMonoTy.bool ∧ atyMB = LMonoTy.bool := by
    have h := hor'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the `Locs.mem(A, o, k)` spine
  obtain ⟨atyKA, hfnA2, hbvA0⟩ := HasTypeA.app_inv hmav
  have hbvA0' := HasTypeA.bvar_inv hbvA0
  obtain rfl : atyKA = fieldIdTy := by
    have h := hbvA0'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain ⟨atyOA, hfnA1, hbvA1⟩ := HasTypeA.app_inv hfnA2
  have hbvA1' := HasTypeA.bvar_inv hbvA1
  obtain rfl : atyOA = refTy := by
    have h := hbvA1'
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain ⟨atyA, hopA, hfvA⟩ := HasTypeA.app_inv hfnA1
  obtain rfl := HasTypeA.op_inv_opt hopA
  obtain rfl := HasTypeA.fvar_inv_opt hfvA
  have hAl := hfv ⟨"A", ()⟩ atyA (by simp [LExpr.freeVars])
  rw [hA] at hAl
  obtain rfl : atyA = locsTy := by simpa using hAl.symm
  -- the `Locs.mem(B, o, k)` spine
  obtain ⟨atyKB, hfnB2, hbvB0⟩ := HasTypeA.app_inv hmbv
  have hbvB0' := HasTypeA.bvar_inv hbvB0
  obtain rfl : atyKB = fieldIdTy := by
    have h := hbvB0'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain ⟨atyOB, hfnB1, hbvB1⟩ := HasTypeA.app_inv hfnB2
  have hbvB1' := HasTypeA.bvar_inv hbvB1
  obtain rfl : atyOB = refTy := by
    have h := hbvB1'
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h.symm
  obtain ⟨atyB, hopB, hfvB⟩ := HasTypeA.app_inv hfnB1
  obtain rfl := HasTypeA.op_inv_opt hopB
  obtain rfl := HasTypeA.fvar_inv_opt hfvB
  have hBl := hfv ⟨"B", ()⟩ atyB (by simp [LExpr.freeVars])
  rw [hB] at hBl
  obtain rfl : atyB = locsTy := by simpa using hBl.symm
  rfl

/-! ## The checked entries are the pins -/

/-- A checked function related to the written `Locs.at` and well typed over the
    default scopes, in a context binding the `Locs` constructor and Core's
    `Bool.And`, is the pinned entry. -/
theorem atFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases atWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hctor : C.functions["$__heap.mkFootprint"]?
      = some (constrFunc (T := CoreLParams) locsCtor locsDt))
    (handC : C.functions["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func) :
    f'.toLFunc = locsAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ atWritten.output :: atWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : atWritten.output :: atWritten.inputs.values = [locsTy, refTy, fieldIdTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl
    · exact ⟨rfl, hafL⟩
    · exact ⟨rfl, hafR⟩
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
              (.eq heapLoc (.bvar heapLoc 1) (.read heapLoc ⟨"p", ()⟩ none)))
            (.eq heapLoc (.bvar heapLoc 0) (.read heapLoc ⟨"j", ()⟩ none))))) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [atWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, atWritten, Option.some.injEq] at hbody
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
  have hfp := op_annot_collapse hsc hctor (.arrow bitsTy locsTy) rfl rfl
  have hand := op_annot_collapse hsc handC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have hforced := atBody_annots_forced hberase hty hfp hand
  have hbody' : f'.body = some (locsAtBody heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
    rw [hb, hforced]
  have hf' : f' = (locsAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc := by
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

/-- A checked function related to the written `Locs.object` and well typed over
    the default scopes, in a context binding the `Locs` constructor, is the
    pinned entry. -/
theorem objectFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases objectWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hctor : C.functions["$__heap.mkFootprint"]?
      = some (constrFunc (T := CoreLParams) locsCtor locsDt)) :
    f'.toLFunc = locsObjectFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ objectWritten.output :: objectWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : objectWritten.output :: objectWritten.inputs.values = [locsTy, refTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl
    · exact ⟨rfl, hafL⟩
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
      b.eraseTypes = .app heapLoc (.op heapLoc ⟨"$__heap.mkFootprint", ()⟩ none)
        (.abs heapLoc "o" none (.abs heapLoc "k" none
          (.eq heapLoc (.bvar heapLoc 1) (.read heapLoc ⟨"p", ()⟩ none)))) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [objectWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, objectWritten, Option.some.injEq] at hbody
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
  have hfp := op_annot_collapse hsc hctor (.arrow bitsTy locsTy) rfl rfl
  have hforced := objectBody_annots_forced hberase hty hfp
  have hbody' : f'.body = some (locsObjectBody heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc) := by
    rw [hb, hforced]
  have hf' : f' = (locsObjectFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc).toFunc := by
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

/-- A checked function related to the written `Locs.objs` and well typed over
    the default scopes, in a context binding the `Locs` constructor and Core's
    `Bool.And`, is the pinned entry. The freshness hypothesis extends to the
    builtin `Map` for the membership-table signature type. -/
theorem objsFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases objsWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hfreshMap : ∀ a ∈ aliases, a.name ≠ "Map")
    (hwt : FuncWellTyped C ts₀ f')
    (hctor : C.functions["$__heap.mkFootprint"]?
      = some (constrFunc (T := CoreLParams) locsCtor locsDt))
    (handC : C.functions["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func) :
    f'.toLFunc = locsObjsFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hafM := aliasFree_mapRefBool hfresh hfreshMap
  have hsig : ∀ ty ∈ objsWritten.output :: objsWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : objsWritten.output :: objsWritten.inputs.values
        = [locsTy, mapRefBoolTy, fieldIdTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl
    · exact ⟨rfl, hafL⟩
    · exact ⟨rfl, hafM⟩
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
              (.app heapLoc (.app heapLoc (.op heapLoc ⟨"select", ()⟩ none)
                (.read heapLoc ⟨"s", ()⟩ none)) (.bvar heapLoc 1)))
            (.eq heapLoc (.bvar heapLoc 0) (.read heapLoc ⟨"j", ()⟩ none))))) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [objsWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, objsWritten, Option.some.injEq] at hbody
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
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope objsWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have hs : (funcScopes ts₀ f').find? ⟨"s", ()⟩ = some (.forAll [] mapRefBoolTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hfp := op_annot_collapse hsc hctor (.arrow bitsTy locsTy) rfl rfl
  have hand := op_annot_collapse hsc handC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have hforced := objsBody_annots_forced hs hberase hty hfp hand hsc.fvarsDeclared
  have hbody' : f'.body = some (locsObjsBody heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc) := by
    rw [hb, hforced]
  have hf' : f' = (locsObjsFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc).toFunc := by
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

/-- A checked function related to the written `Locs.union` and well typed over
    the default scopes, in a context binding the `Locs` constructor and Core's
    `Bool.Or`, is the pinned entry. -/
theorem unionFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases unionWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hctor : C.functions["$__heap.mkFootprint"]?
      = some (constrFunc (T := CoreLParams) locsCtor locsDt))
    (horC : C.functions["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func) :
    f'.toLFunc = locsUnionFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ unionWritten.output :: unionWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : unionWritten.output :: unionWritten.inputs.values
        = [locsTy, locsTy, locsTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl
    · exact ⟨rfl, hafL⟩
    · exact ⟨rfl, hafL⟩
    · exact ⟨rfl, hafL⟩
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
            (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Or", ()⟩ none)
              (.app heapLoc (.app heapLoc (.app heapLoc (.op heapLoc ⟨"Locs.mem", ()⟩ none)
                (.read heapLoc ⟨"A", ()⟩ none)) (.bvar heapLoc 1)) (.bvar heapLoc 0)))
            (.app heapLoc (.app heapLoc (.app heapLoc (.op heapLoc ⟨"Locs.mem", ()⟩ none)
              (.read heapLoc ⟨"B", ()⟩ none)) (.bvar heapLoc 1)) (.bvar heapLoc 0))))) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [unionWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, unionWritten, Option.some.injEq] at hbody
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
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope unionWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have hAs : (funcScopes ts₀ f').find? ⟨"A", ()⟩ = some (.forAll [] locsTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hBs : (funcScopes ts₀ f').find? ⟨"B", ()⟩ = some (.forAll [] locsTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hfp := op_annot_collapse hsc hctor (.arrow bitsTy locsTy) rfl rfl
  have hor := op_annot_collapse hsc horC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have hforced := unionBody_annots_forced hAs hBs hberase hty hfp hor hsc.fvarsDeclared
  have hbody' : f'.body = some (locsUnionBody heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
    rw [hb, hforced]
  have hf' : f' = (locsUnionFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc := by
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

/-- `Locs.at` of the checked program's runtime factory is the pinned
    single-location footprint. -/
theorem at_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["Locs.at"]?
      = some (locsAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 17
      ++ Decl.func atWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 18 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_at_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 17, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  have hctor := checked_prefix_mkFootprint (take17_locs_split info) hpreRel hpreWT
  have hentry : f'.toLFunc = locsAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc :=
    atFn_of_rel hfrel (by intro a ha; simp at ha) hfwt hctor
      (checked_prefix_boolAnd hpreWT)
  have hf' : f' = (locsAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "Locs.at" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (locsAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
    (locsAtFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Locs.at" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `Locs.object` of the checked program's runtime factory is the pinned
    whole-object footprint. -/
theorem object_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["Locs.object"]?
      = some (locsObjectFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 18
      ++ Decl.func objectWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 19 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_object_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 18, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  have hctor := checked_prefix_mkFootprint (take18_locs_split info) hpreRel hpreWT
  have hentry : f'.toLFunc
      = locsObjectFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc :=
    objectFn_of_rel hfrel (by intro a ha; simp at ha) hfwt hctor
  have hf' : f'
      = (locsObjectFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "Locs.object" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (locsObjectFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc).toFunc md')
    (locsObjectFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Locs.object" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `Locs.objs` of the checked program's runtime factory is the pinned
    object-set footprint. -/
theorem objs_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["Locs.objs"]?
      = some (locsObjsFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 19
      ++ Decl.func objsWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 20 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_objs_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 19, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  have hctor := checked_prefix_mkFootprint (take19_locs_split info) hpreRel hpreWT
  have hentry : f'.toLFunc = locsObjsFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc :=
    objsFn_of_rel hfrel (by intro a ha; simp at ha) (by intro a ha; simp at ha) hfwt hctor
      (checked_prefix_boolAnd hpreWT)
  have hf' : f' = (locsObjsFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "Locs.objs" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (locsObjsFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc).toFunc md')
    (locsObjsFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Locs.objs" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `Locs.union` of the checked program's runtime factory is the pinned
    footprint union. -/
theorem union_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["Locs.union"]?
      = some (locsUnionFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 20
      ++ Decl.func unionWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 21 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_union_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 20, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  have hctor := checked_prefix_mkFootprint (take20_locs_split info) hpreRel hpreWT
  have hentry : f'.toLFunc = locsUnionFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc :=
    unionFn_of_rel hfrel (by intro a ha; simp at ha) hfwt hctor
      (checked_prefix_boolOr hpreWT)
  have hf' : f' = (locsUnionFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "Locs.union" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (locsUnionFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
    (locsUnionFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Locs.union" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

end Core.Heap.Proofs.DirectLaws
