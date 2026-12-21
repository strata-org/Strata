/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Typing.Soundness.FunctionAnnotRel
import all Strata.Languages.Core.Function
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LExprType
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LExprAliasFree
import Strata.DL.Lambda.LTyUnifyProps
import Strata.Util.ListMapProps
import all StrataTest.HeapProofs.DirectLaws.Pins
import all StrataTest.HeapProofs.DirectLaws.CheckedRigidity
import all StrataTest.HeapProofs.DirectLaws.AllocRelPins
import all StrataTest.HeapProofs.DirectLaws.AllocRelMark

/-! # Relational allocation laws: annotation rigidity of the checked bodies

Forcing lemmas for the six factory entries the relational allocation laws pin:
the allocator contract (`$__heap.Alloc.freshFor`), the table writer
(`$__heap.Alloc.mark`), the full table read (`$__heap.Alloc.allocated`, pinned
INCLUDING the `select`/`$__heapAlloc..members!` subterm that `CheckedRigidity`'s
`allocatedBody_annots_forced` leaves existential), the exactness relation
(`$__heap.Alloc.allocatesExactly`, the one quantified body among the pins), the
heap writer (`$__heap.markHeap`), and the generated 3-ary wrapper shape
(`Heap.allocatesExactly`).

Method as in `CheckedRigidity`: each lemma shows that ANY expression with the
written body's erasure that `HasTypeA` accepts at the declared output type —
with free variables declared at the formals' types and the relevant operator
annotations collapsed at their monomorphic ground schemes — IS the pinned
annotated literal. The polymorphic built-ins `update` and `select` need no
scheme collapse: their annotations are forced structurally, because every
argument and the result type are forced by neighbors (the generated
constructors'/destructors' ground schemes, the formals' scopes, and the boolean
connectives). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Core Core.TypeSpec

/-- Quant-node erasure inversion (the one node `CheckedRigidity` never met):
    an expression whose erasure is a quantifier is a quantifier with a free
    binder-annotation slot and erased trigger/body. -/
private theorem eraseTypes_eq_quant {b : LExprM CoreLParams} {m} {k} {n} {a0}
    {tr body : LExprM CoreLParams}
    (h : b.eraseTypes = .quant m k n a0 tr body) :
    ∃ oty tr' body', b = .quant m k n oty tr' body' ∧ tr'.eraseTypes = tr
      ∧ body'.eraseTypes = body := by
  cases b <;>
    first
    | rw [er_const] at h | rw [er_op] at h | rw [er_read] at h
    | rw [er_bvar] at h | rw [er_abs] at h | rw [er_quant] at h
    | rw [er_app] at h | rw [er_ite] at h | rw [er_eq] at h
  all_goals simp only [LExpr.quant.injEq, reduceCtorEq] at h
  next oty tr' body' =>
    obtain ⟨rfl, rfl, rfl, -, htr, hbody⟩ := h
    exact ⟨oty, tr', body', rfl, htr, hbody⟩

/-! ## `$__heap.Alloc.freshFor` -/

/-- Annotation forcing for the `$__heap.Alloc.freshFor` body
    `(!(r == Ref.null) && Ref.tag(r) == t) && !allocated(a, r)`: the connectives'
    collapsed schemes and the formals' scopes force every slot (`Ref.tag`,
    `Ref.null` and `allocated` are forced by their spines). -/
theorem freshForBody_annots_forced {ts : TypeScopes}
    (ha : ts.find? ⟨"a", ()⟩ = some (.forAll [] allocTy))
    (ht : ts.find? ⟨"t", ()⟩ = some (.forAll [] tagTyP))
    (hr : ts.find? ⟨"r", ()⟩ = some (.forAll [] refTy))
    {b : LExprM CoreLParams}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁ n₂₂
      n₂₃ : CoreExprMetadata}
    (herase : b.eraseTypes = .app n₁
      (.app n₂ (.op n₃ ⟨"Bool.And", ()⟩ none)
        (.app n₄
          (.app n₅ (.op n₆ ⟨"Bool.And", ()⟩ none)
            (.app n₇ (.op n₈ ⟨"Bool.Not", ()⟩ none)
              (.eq n₉ (.read n₁₀ ⟨"r", ()⟩ none) (.op n₁₁ ⟨"Ref.null", ()⟩ none))))
          (.eq n₁₂
            (.app n₁₃ (.op n₁₄ ⟨"Ref.tag", ()⟩ none) (.read n₁₅ ⟨"r", ()⟩ none))
            (.read n₁₆ ⟨"t", ()⟩ none))))
      (.app n₁₇ (.op n₁₈ ⟨"Bool.Not", ()⟩ none)
        (.app n₁₉
          (.app n₂₀ (.op n₂₁ ⟨"$__heap.Alloc.allocated", ()⟩ none)
            (.read n₂₂ ⟨"a", ()⟩ none))
          (.read n₂₃ ⟨"r", ()⟩ none))))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b .bool)
    (hnot : ∀ ty, (⟨"Bool.Not", ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow .bool .bool)
    (hand : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = freshForBody n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀
      n₂₁ n₂₂ n₂₃ := by
  obtain ⟨bL, bNA, rfl, hbL, hbNA⟩ := eraseTypes_eq_app herase
  obtain ⟨bAnd1, bInner, rfl, hbAnd1, hbInner⟩ := eraseTypes_eq_app hbL
  obtain ⟨a₃, rfl⟩ := eraseTypes_eq_op hbAnd1
  obtain ⟨bX, bTag, rfl, hbX, hbTag⟩ := eraseTypes_eq_app hbInner
  obtain ⟨bAnd2, bNotNull, rfl, hbAnd2, hbNotNull⟩ := eraseTypes_eq_app hbX
  obtain ⟨a₆, rfl⟩ := eraseTypes_eq_op hbAnd2
  obtain ⟨bNot1, bEqN, rfl, hbNot1, hbEqN⟩ := eraseTypes_eq_app hbNotNull
  obtain ⟨a₈, rfl⟩ := eraseTypes_eq_op hbNot1
  obtain ⟨e₁, e₂, rfl, he₁, he₂⟩ := eraseTypes_eq_eq hbEqN
  obtain ⟨a₁₀, rfl⟩ := eraseTypes_eq_fvar he₁
  obtain ⟨a₁₁, rfl⟩ := eraseTypes_eq_op he₂
  obtain ⟨e₃, e₄, rfl, he₃, he₄⟩ := eraseTypes_eq_eq hbTag
  obtain ⟨bTagF, bTagR, rfl, hbTagF, hbTagR⟩ := eraseTypes_eq_app he₃
  obtain ⟨a₁₄, rfl⟩ := eraseTypes_eq_op hbTagF
  obtain ⟨a₁₅, rfl⟩ := eraseTypes_eq_fvar hbTagR
  obtain ⟨a₁₆, rfl⟩ := eraseTypes_eq_fvar he₄
  obtain ⟨bNot2, bAl, rfl, hbNot2, hbAl⟩ := eraseTypes_eq_app hbNA
  obtain ⟨a₁₈, rfl⟩ := eraseTypes_eq_op hbNot2
  obtain ⟨bAlF, bAlR, rfl, hbAlF, hbAlR⟩ := eraseTypes_eq_app hbAl
  obtain ⟨bAlOp, bAlA, rfl, hbAlOp, hbAlA⟩ := eraseTypes_eq_app hbAlF
  obtain ⟨a₂₁, rfl⟩ := eraseTypes_eq_op hbAlOp
  obtain ⟨a₂₂, rfl⟩ := eraseTypes_eq_fvar hbAlA
  obtain ⟨a₂₃, rfl⟩ := eraseTypes_eq_fvar hbAlR
  -- the outer conjunction
  obtain ⟨atyNA, hfnAnd1, hNA⟩ := HasTypeA.app_inv hty
  obtain ⟨atyX, hopAnd1, hX⟩ := HasTypeA.app_inv hfnAnd1
  obtain rfl := HasTypeA.op_inv_opt hopAnd1
  have hand1 := hand (.arrow atyX (.arrow atyNA .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyX = LMonoTy.bool ∧ atyNA = LMonoTy.bool := by
    have h := hand1
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the inner conjunction
  obtain ⟨atyTag, hfnAnd2, hTag⟩ := HasTypeA.app_inv hX
  obtain ⟨atyNN, hopAnd2, hNN⟩ := HasTypeA.app_inv hfnAnd2
  obtain rfl := HasTypeA.op_inv_opt hopAnd2
  have hand2 := hand (.arrow atyNN (.arrow atyTag .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyNN = LMonoTy.bool ∧ atyTag = LMonoTy.bool := by
    have h := hand2
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the null guard
  obtain ⟨atyEqN, hopNot1, hEqN⟩ := HasTypeA.app_inv hNN
  obtain rfl := HasTypeA.op_inv_opt hopNot1
  have hnot1 := hnot (.arrow atyEqN .bool) (by simp [LExpr.opAnnots])
  obtain rfl : atyEqN = LMonoTy.bool := by
    have h := hnot1
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨tyE, -, hfvr1, hopNull⟩ := HasTypeA.eq_inv hEqN
  obtain rfl := HasTypeA.fvar_inv_opt hfvr1
  have hrl := hfv ⟨"r", ()⟩ tyE (by simp [LExpr.freeVars])
  rw [hr] at hrl
  obtain rfl : tyE = refTy := by simpa using hrl.symm
  obtain rfl := HasTypeA.op_inv_opt hopNull
  -- the tag equation
  obtain ⟨tyT, -, hTagApp, hfvt⟩ := HasTypeA.eq_inv hTag
  obtain ⟨atyR2, hopTag, hfvr2⟩ := HasTypeA.app_inv hTagApp
  obtain rfl := HasTypeA.op_inv_opt hopTag
  obtain rfl := HasTypeA.fvar_inv_opt hfvr2
  obtain rfl := HasTypeA.fvar_inv_opt hfvt
  have hrl2 := hfv ⟨"r", ()⟩ atyR2 (by simp [LExpr.freeVars])
  rw [hr] at hrl2
  obtain rfl : atyR2 = refTy := by simpa using hrl2.symm
  have htl := hfv ⟨"t", ()⟩ tyT (by simp [LExpr.freeVars])
  rw [ht] at htl
  obtain rfl : tyT = tagTyP := by simpa using htl.symm
  -- the non-allocation clause
  obtain ⟨atyAl, hopNot2, hAl⟩ := HasTypeA.app_inv hNA
  obtain rfl := HasTypeA.op_inv_opt hopNot2
  have hnot2 := hnot (.arrow atyAl .bool) (by simp [LExpr.opAnnots])
  obtain rfl : atyAl = LMonoTy.bool := by
    have h := hnot2
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨atyR3, hAlF, hfvr3⟩ := HasTypeA.app_inv hAl
  obtain ⟨atyA, hopAl, hfva⟩ := HasTypeA.app_inv hAlF
  obtain rfl := HasTypeA.op_inv_opt hopAl
  obtain rfl := HasTypeA.fvar_inv_opt hfva
  obtain rfl := HasTypeA.fvar_inv_opt hfvr3
  have hal := hfv ⟨"a", ()⟩ atyA (by simp [LExpr.freeVars])
  rw [ha] at hal
  obtain rfl : atyA = allocTy := by simpa using hal.symm
  have hrl3 := hfv ⟨"r", ()⟩ atyR3 (by simp [LExpr.freeVars])
  rw [hr] at hrl3
  obtain rfl : atyR3 = refTy := by simpa using hrl3.symm
  rfl

/-! ## `$__heap.Alloc.mark` -/

/-- Annotation forcing for the `$__heap.Alloc.mark` body
    `$__heap.MkAlloc(update($__heapAlloc..members!(a), r, true))`: the generated
    constructor's and destructor's collapsed ground schemes force the
    polymorphic `update`'s annotation structurally (its map argument from the
    destructor, its result from the constructor, its key from the formal, its
    value from the boolean literal). -/
theorem markBody_annots_forced {ts : TypeScopes}
    (_ha : ts.find? ⟨"a", ()⟩ = some (.forAll [] allocTy))
    (hr : ts.find? ⟨"r", ()⟩ = some (.forAll [] refTy))
    {b : LExprM CoreLParams}
    {m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁ : CoreExprMetadata}
    (herase : b.eraseTypes = .app m₁ (.op m₂ ⟨"$__heap.MkAlloc", ()⟩ none)
      (.app m₃
        (.app m₄
          (.app m₅ (.op m₆ ⟨"update", ()⟩ none)
            (.app m₇ (.op m₈ ⟨"$__heapAlloc..members!", ()⟩ none)
              (.read m₉ ⟨"a", ()⟩ none)))
          (.read m₁₀ ⟨"r", ()⟩ none))
        (.const m₁₁ (.boolConst true))))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b allocTy)
    (hmk : ∀ ty, (⟨"$__heap.MkAlloc", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow mapRBTy allocTy)
    (hmem : ∀ ty, (⟨"$__heapAlloc..members!", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow allocTy mapRBTy)
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = markBody m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁ := by
  obtain ⟨bMk, bU, rfl, hbMk, hbU⟩ := eraseTypes_eq_app herase
  obtain ⟨a₂, rfl⟩ := eraseTypes_eq_op hbMk
  obtain ⟨bU2, bT, rfl, hbU2, hbT⟩ := eraseTypes_eq_app hbU
  obtain ⟨bU1, bR, rfl, hbU1, hbR⟩ := eraseTypes_eq_app hbU2
  obtain ⟨bUop, bM, rfl, hbUop, hbM⟩ := eraseTypes_eq_app hbU1
  obtain ⟨a₆, rfl⟩ := eraseTypes_eq_op hbUop
  obtain ⟨bMop, bA, rfl, hbMop, hbA⟩ := eraseTypes_eq_app hbM
  obtain ⟨a₈, rfl⟩ := eraseTypes_eq_op hbMop
  obtain ⟨a₉, rfl⟩ := eraseTypes_eq_fvar hbA
  obtain ⟨a₁₀, rfl⟩ := eraseTypes_eq_fvar hbR
  obtain rfl := eraseTypes_eq_const hbT
  -- the constructor
  obtain ⟨atyU, hopMk, hU⟩ := HasTypeA.app_inv hty
  obtain rfl := HasTypeA.op_inv_opt hopMk
  have hmk' := hmk (.arrow atyU allocTy) (by simp [LExpr.opAnnots])
  obtain rfl : atyU = mapRBTy := by
    have h := hmk'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the update spine
  obtain ⟨atyT, hU2, hTv⟩ := HasTypeA.app_inv hU
  obtain ⟨atyR, hU1, hRv⟩ := HasTypeA.app_inv hU2
  obtain ⟨atyM, hopU, hMv⟩ := HasTypeA.app_inv hU1
  obtain rfl := HasTypeA.op_inv_opt hopU
  -- the destructor spine
  obtain ⟨atyA, hopMem, hAv⟩ := HasTypeA.app_inv hMv
  obtain rfl := HasTypeA.op_inv_opt hopMem
  have hmem' := hmem (.arrow atyA atyM) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyA = allocTy ∧ atyM = mapRBTy := by
    have h := hmem'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain rfl := HasTypeA.fvar_inv_opt hAv
  obtain rfl := HasTypeA.fvar_inv_opt hRv
  have hrl := hfv ⟨"r", ()⟩ atyR (by simp [LExpr.freeVars])
  rw [hr] at hrl
  obtain rfl : atyR = refTy := by simpa using hrl.symm
  -- the written boolean literal
  obtain rfl : atyT = LMonoTy.bool := HasTypeA.const_inv hTv
  rfl

/-! ## `$__heap.Alloc.allocated`, fully pinned -/

/-- Annotation forcing for the FULL `$__heap.Alloc.allocated` body
    `!(r == Ref.null) && select($__heapAlloc..members!(a), r)`: extends
    `CheckedRigidity`'s `allocatedBody_annots_forced` (which leaves the table
    read existential) by pinning the `select` spine through the destructor's
    collapsed ground scheme. -/
theorem allocatedFullBody_annots_forced {ts : TypeScopes}
    (_ha : ts.find? ⟨"a", ()⟩ = some (.forAll [] allocTy))
    (hr : ts.find? ⟨"r", ()⟩ = some (.forAll [] refTy))
    {b : LExprM CoreLParams}
    {z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅ : CoreExprMetadata}
    (herase : b.eraseTypes = .app z₁
      (.app z₂ (.op z₃ ⟨"Bool.And", ()⟩ none)
        (.app z₄ (.op z₅ ⟨"Bool.Not", ()⟩ none)
          (.eq z₆ (.read z₇ ⟨"r", ()⟩ none) (.op z₈ ⟨"Ref.null", ()⟩ none))))
      (.app z₉
        (.app z₁₀ (.op z₁₁ ⟨"select", ()⟩ none)
          (.app z₁₂ (.op z₁₃ ⟨"$__heapAlloc..members!", ()⟩ none)
            (.read z₁₄ ⟨"a", ()⟩ none)))
        (.read z₁₅ ⟨"r", ()⟩ none)))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b .bool)
    (hnot : ∀ ty, (⟨"Bool.Not", ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow .bool .bool)
    (hand : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hmem : ∀ ty, (⟨"$__heapAlloc..members!", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow allocTy mapRBTy)
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = allocatedFullBody z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅ := by
  obtain ⟨bL, bSel, rfl, hbL, hbSel⟩ := eraseTypes_eq_app herase
  obtain ⟨bAnd, bNN, rfl, hbAnd, hbNN⟩ := eraseTypes_eq_app hbL
  obtain ⟨a₃, rfl⟩ := eraseTypes_eq_op hbAnd
  obtain ⟨bNot, bEq, rfl, hbNot, hbEq⟩ := eraseTypes_eq_app hbNN
  obtain ⟨a₅, rfl⟩ := eraseTypes_eq_op hbNot
  obtain ⟨e₁, e₂, rfl, he₁, he₂⟩ := eraseTypes_eq_eq hbEq
  obtain ⟨a₇, rfl⟩ := eraseTypes_eq_fvar he₁
  obtain ⟨a₈, rfl⟩ := eraseTypes_eq_op he₂
  obtain ⟨bSel2, bR2, rfl, hbSel2, hbR2⟩ := eraseTypes_eq_app hbSel
  obtain ⟨bSelOp, bM, rfl, hbSelOp, hbM⟩ := eraseTypes_eq_app hbSel2
  obtain ⟨a₁₁, rfl⟩ := eraseTypes_eq_op hbSelOp
  obtain ⟨bMop, bA, rfl, hbMop, hbA⟩ := eraseTypes_eq_app hbM
  obtain ⟨a₁₃, rfl⟩ := eraseTypes_eq_op hbMop
  obtain ⟨a₁₄, rfl⟩ := eraseTypes_eq_fvar hbA
  obtain ⟨a₁₅, rfl⟩ := eraseTypes_eq_fvar hbR2
  -- the conjunction and the null guard
  obtain ⟨atySel, hfnAnd, hSel⟩ := HasTypeA.app_inv hty
  obtain ⟨atyNN, hopAnd, hNN⟩ := HasTypeA.app_inv hfnAnd
  obtain rfl := HasTypeA.op_inv_opt hopAnd
  have hand' := hand (.arrow atyNN (.arrow atySel .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyNN = LMonoTy.bool ∧ atySel = LMonoTy.bool := by
    have h := hand'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨atyEq, hopNot, hEq⟩ := HasTypeA.app_inv hNN
  obtain rfl := HasTypeA.op_inv_opt hopNot
  have hnot' := hnot (.arrow atyEq .bool) (by simp [LExpr.opAnnots])
  obtain rfl : atyEq = LMonoTy.bool := by
    have h := hnot'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨tyE, -, hfvr1, hopNull⟩ := HasTypeA.eq_inv hEq
  obtain rfl := HasTypeA.fvar_inv_opt hfvr1
  have hrl := hfv ⟨"r", ()⟩ tyE (by simp [LExpr.freeVars])
  rw [hr] at hrl
  obtain rfl : tyE = refTy := by simpa using hrl.symm
  obtain rfl := HasTypeA.op_inv_opt hopNull
  -- the table read
  obtain ⟨atyR2, hSel2, hfvr2⟩ := HasTypeA.app_inv hSel
  obtain ⟨atyM, hopSel, hMv⟩ := HasTypeA.app_inv hSel2
  obtain rfl := HasTypeA.op_inv_opt hopSel
  obtain ⟨atyA, hopMem, hAv⟩ := HasTypeA.app_inv hMv
  obtain rfl := HasTypeA.op_inv_opt hopMem
  have hmem' := hmem (.arrow atyA atyM) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyA = allocTy ∧ atyM = mapRBTy := by
    have h := hmem'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain rfl := HasTypeA.fvar_inv_opt hAv
  obtain rfl := HasTypeA.fvar_inv_opt hfvr2
  have hrl2 := hfv ⟨"r", ()⟩ atyR2 (by simp [LExpr.freeVars])
  rw [hr] at hrl2
  obtain rfl : atyR2 = refTy := by simpa using hrl2.symm
  rfl

/-! ## `$__heap.Alloc.allocatesExactly` -/

/-- Annotation forcing for the `$__heap.Alloc.allocatesExactly` body
    `(!(r == Ref.null) && !allocated(a, r)) &&
       ∀ p : Ref :: allocated(b, p) == (allocated(a, p) || p == r)` — the one
    quantified body among the pinned entries. The quantifier's binder annotation
    is recovered by `HasTypeA.quant_inv_opt`, and its type is forced to `Ref` by
    `allocated`'s collapsed ground scheme at the bound occurrence. -/
theorem allocExactlyBody_annots_forced {ts : TypeScopes}
    (_ha : ts.find? ⟨"a", ()⟩ = some (.forAll [] allocTy))
    (_hb : ts.find? ⟨"b", ()⟩ = some (.forAll [] allocTy))
    (hr : ts.find? ⟨"r", ()⟩ = some (.forAll [] refTy))
    {b : LExprM CoreLParams}
    {w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉ w₂₀ w₂₁ w₂₂ w₂₃ w₂₄
      w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀ w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇ : CoreExprMetadata}
    (herase : b.eraseTypes = .app w₁
      (.app w₂ (.op w₃ ⟨"Bool.And", ()⟩ none)
        (.app w₄
          (.app w₅ (.op w₆ ⟨"Bool.And", ()⟩ none)
            (.app w₇ (.op w₈ ⟨"Bool.Not", ()⟩ none)
              (.eq w₉ (.read w₁₀ ⟨"r", ()⟩ none) (.op w₁₁ ⟨"Ref.null", ()⟩ none))))
          (.app w₁₂ (.op w₁₃ ⟨"Bool.Not", ()⟩ none)
            (.app w₁₄
              (.app w₁₅ (.op w₁₆ ⟨"$__heap.Alloc.allocated", ()⟩ none)
                (.read w₁₇ ⟨"a", ()⟩ none))
              (.read w₁₈ ⟨"r", ()⟩ none)))))
      (.quant w₁₉ .all "p" none (.bvar w₂₀ 0)
        (.eq w₂₁
          (.app w₂₂
            (.app w₂₃ (.op w₂₄ ⟨"$__heap.Alloc.allocated", ()⟩ none)
              (.read w₂₅ ⟨"b", ()⟩ none))
            (.bvar w₂₆ 0))
          (.app w₂₇
            (.app w₂₈ (.op w₂₉ ⟨"Bool.Or", ()⟩ none)
              (.app w₃₀
                (.app w₃₁ (.op w₃₂ ⟨"$__heap.Alloc.allocated", ()⟩ none)
                  (.read w₃₃ ⟨"a", ()⟩ none))
                (.bvar w₃₄ 0)))
            (.eq w₃₅ (.bvar w₃₆ 0) (.read w₃₇ ⟨"r", ()⟩ none))))))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b .bool)
    (hnot : ∀ ty, (⟨"Bool.Not", ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow .bool .bool)
    (hand : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hor : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hallocated : ∀ ty, (⟨"$__heap.Alloc.allocated", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow allocTy (.arrow refTy .bool))
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = allocExactlyBody w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w₁₃ w₁₄ w₁₅ w₁₆ w₁₇ w₁₈ w₁₉
      w₂₀ w₂₁ w₂₂ w₂₃ w₂₄ w₂₅ w₂₆ w₂₇ w₂₈ w₂₉ w₃₀ w₃₁ w₃₂ w₃₃ w₃₄ w₃₅ w₃₆ w₃₇ := by
  obtain ⟨bL, bQ, rfl, hbL, hbQ⟩ := eraseTypes_eq_app herase
  obtain ⟨bAnd1, bInner, rfl, hbAnd1, hbInner⟩ := eraseTypes_eq_app hbL
  obtain ⟨a₃, rfl⟩ := eraseTypes_eq_op hbAnd1
  obtain ⟨bX, bNA, rfl, hbX, hbNA⟩ := eraseTypes_eq_app hbInner
  obtain ⟨bAnd2, bNotNull, rfl, hbAnd2, hbNotNull⟩ := eraseTypes_eq_app hbX
  obtain ⟨a₆, rfl⟩ := eraseTypes_eq_op hbAnd2
  obtain ⟨bNot1, bEqN, rfl, hbNot1, hbEqN⟩ := eraseTypes_eq_app hbNotNull
  obtain ⟨a₈, rfl⟩ := eraseTypes_eq_op hbNot1
  obtain ⟨e₁, e₂, rfl, he₁, he₂⟩ := eraseTypes_eq_eq hbEqN
  obtain ⟨a₁₀, rfl⟩ := eraseTypes_eq_fvar he₁
  obtain ⟨a₁₁, rfl⟩ := eraseTypes_eq_op he₂
  obtain ⟨bNot2, bAl, rfl, hbNot2, hbAl⟩ := eraseTypes_eq_app hbNA
  obtain ⟨a₁₃, rfl⟩ := eraseTypes_eq_op hbNot2
  obtain ⟨bAlF, bAlR, rfl, hbAlF, hbAlR⟩ := eraseTypes_eq_app hbAl
  obtain ⟨bAlOp, bAlA, rfl, hbAlOp, hbAlA⟩ := eraseTypes_eq_app hbAlF
  obtain ⟨a₁₆, rfl⟩ := eraseTypes_eq_op hbAlOp
  obtain ⟨a₁₇, rfl⟩ := eraseTypes_eq_fvar hbAlA
  obtain ⟨a₁₈, rfl⟩ := eraseTypes_eq_fvar hbAlR
  obtain ⟨oty, tr', body', rfl, htr', hbody'⟩ := eraseTypes_eq_quant hbQ
  obtain rfl := eraseTypes_eq_bvar htr'
  obtain ⟨eq₁, eq₂, rfl, heq₁, heq₂⟩ := eraseTypes_eq_eq hbody'
  obtain ⟨bBp, bP1, rfl, hbBp, hbP1⟩ := eraseTypes_eq_app heq₁
  obtain ⟨bBop, bB, rfl, hbBop, hbB⟩ := eraseTypes_eq_app hbBp
  obtain ⟨a₂₄, rfl⟩ := eraseTypes_eq_op hbBop
  obtain ⟨a₂₅, rfl⟩ := eraseTypes_eq_fvar hbB
  obtain rfl := eraseTypes_eq_bvar hbP1
  obtain ⟨bOrF, bEqP, rfl, hbOrF, hbEqP⟩ := eraseTypes_eq_app heq₂
  obtain ⟨bOrOp, bAp, rfl, hbOrOp, hbAp⟩ := eraseTypes_eq_app hbOrF
  obtain ⟨a₂₉, rfl⟩ := eraseTypes_eq_op hbOrOp
  obtain ⟨bApF, bP2, rfl, hbApF, hbP2⟩ := eraseTypes_eq_app hbAp
  obtain ⟨bApOp, bA2, rfl, hbApOp, hbA2⟩ := eraseTypes_eq_app hbApF
  obtain ⟨a₃₂, rfl⟩ := eraseTypes_eq_op hbApOp
  obtain ⟨a₃₃, rfl⟩ := eraseTypes_eq_fvar hbA2
  obtain rfl := eraseTypes_eq_bvar hbP2
  obtain ⟨e₅, e₆, rfl, he₅, he₆⟩ := eraseTypes_eq_eq hbEqP
  obtain rfl := eraseTypes_eq_bvar he₅
  obtain ⟨a₃₇, rfl⟩ := eraseTypes_eq_fvar he₆
  -- the outer conjunction
  obtain ⟨atyQ, hfnAnd1, hQ⟩ := HasTypeA.app_inv hty
  obtain ⟨atyX, hopAnd1, hX⟩ := HasTypeA.app_inv hfnAnd1
  obtain rfl := HasTypeA.op_inv_opt hopAnd1
  have hand1 := hand (.arrow atyX (.arrow atyQ .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyX = LMonoTy.bool ∧ atyQ = LMonoTy.bool := by
    have h := hand1
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the inner conjunction
  obtain ⟨atyNA, hfnAnd2, hNA⟩ := HasTypeA.app_inv hX
  obtain ⟨atyNN, hopAnd2, hNN⟩ := HasTypeA.app_inv hfnAnd2
  obtain rfl := HasTypeA.op_inv_opt hopAnd2
  have hand2 := hand (.arrow atyNN (.arrow atyNA .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyNN = LMonoTy.bool ∧ atyNA = LMonoTy.bool := by
    have h := hand2
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the null guard
  obtain ⟨atyEqN, hopNot1, hEqN⟩ := HasTypeA.app_inv hNN
  obtain rfl := HasTypeA.op_inv_opt hopNot1
  have hnot1 := hnot (.arrow atyEqN .bool) (by simp [LExpr.opAnnots])
  obtain rfl : atyEqN = LMonoTy.bool := by
    have h := hnot1
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨tyE, -, hfvr1, hopNull⟩ := HasTypeA.eq_inv hEqN
  obtain rfl := HasTypeA.fvar_inv_opt hfvr1
  have hrl := hfv ⟨"r", ()⟩ tyE (by simp [LExpr.freeVars])
  rw [hr] at hrl
  obtain rfl : tyE = refTy := by simpa using hrl.symm
  obtain rfl := HasTypeA.op_inv_opt hopNull
  -- the non-allocation clause
  obtain ⟨atyAl, hopNot2, hAl⟩ := HasTypeA.app_inv hNA
  obtain rfl := HasTypeA.op_inv_opt hopNot2
  have hnot2 := hnot (.arrow atyAl .bool) (by simp [LExpr.opAnnots])
  obtain rfl : atyAl = LMonoTy.bool := by
    have h := hnot2
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨atyR3, hAlF, hfvr3⟩ := HasTypeA.app_inv hAl
  obtain ⟨atyA, hopAl, hfva⟩ := HasTypeA.app_inv hAlF
  obtain rfl := HasTypeA.op_inv_opt hopAl
  obtain rfl := HasTypeA.fvar_inv_opt hfva
  obtain rfl := HasTypeA.fvar_inv_opt hfvr3
  have hal1 := hallocated (.arrow atyA (.arrow atyR3 .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyA = allocTy ∧ atyR3 = refTy := by
    have h := hal1
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the exactness quantifier
  obtain ⟨qty, τ_tr, rfl, -, -, hbodyq⟩ := HasTypeA.quant_inv_opt hQ
  obtain ⟨tyQ, -, hBp, hOr⟩ := HasTypeA.eq_inv hbodyq
  obtain ⟨atyP1, hBf, hP1⟩ := HasTypeA.app_inv hBp
  obtain ⟨atyB, hopB, hfvb⟩ := HasTypeA.app_inv hBf
  obtain rfl := HasTypeA.op_inv_opt hopB
  obtain rfl := HasTypeA.fvar_inv_opt hfvb
  have hP1' : (qty :: ([] : List LMonoTy))[(0 : Nat)]? = some atyP1 := HasTypeA.bvar_inv hP1
  obtain rfl : qty = atyP1 := by simpa using hP1'
  have hal2 := hallocated (.arrow atyB (.arrow qty tyQ)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl, rfl⟩ : atyB = allocTy ∧ qty = refTy ∧ tyQ = LMonoTy.bool := by
    have h := hal2
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  -- the disjunction
  obtain ⟨atyEqP, hOrF, hEqP⟩ := HasTypeA.app_inv hOr
  obtain ⟨atyAp, hopOr, hAp⟩ := HasTypeA.app_inv hOrF
  obtain rfl := HasTypeA.op_inv_opt hopOr
  have hor' := hor (.arrow atyAp (.arrow atyEqP .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyAp = LMonoTy.bool ∧ atyEqP = LMonoTy.bool := by
    have h := hor'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain ⟨atyP2, hApF, hP2⟩ := HasTypeA.app_inv hAp
  obtain ⟨atyA2, hopA2, hfva2⟩ := HasTypeA.app_inv hApF
  obtain rfl := HasTypeA.op_inv_opt hopA2
  obtain rfl := HasTypeA.fvar_inv_opt hfva2
  have hal3 := hallocated (.arrow atyA2 (.arrow atyP2 .bool)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyA2 = allocTy ∧ atyP2 = refTy := by
    have h := hal3
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the written-key equation
  obtain ⟨tyE3, -, hP3, hfvr4⟩ := HasTypeA.eq_inv hEqP
  have hP3' : (refTy :: ([] : List LMonoTy))[(0 : Nat)]? = some tyE3 := HasTypeA.bvar_inv hP3
  obtain rfl : tyE3 = refTy := by simpa using hP3'.symm
  obtain rfl := HasTypeA.fvar_inv_opt hfvr4
  rfl

/-! ## `$__heap.markHeap` -/

/-- Annotation forcing for the `$__heap.markHeap` body
    `$__heap.MkHeap($__heap.Alloc.mark(Heap..alloc!(h), r), Heap..rows!(h))`:
    the heap constructor's and the unsafe destructor's collapsed ground schemes
    force `mark`'s and `rows!`'s annotations structurally. -/
theorem markHeapBody_annots_forced {ts : TypeScopes}
    (hh : ts.find? ⟨"h", ()⟩ = some (.forAll [] heapTy))
    (hr : ts.find? ⟨"r", ()⟩ = some (.forAll [] refTy))
    {b : LExprM CoreLParams}
    {k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃ : CoreExprMetadata}
    (herase : b.eraseTypes = .app k₁
      (.app k₂ (.op k₃ ⟨"$__heap.MkHeap", ()⟩ none)
        (.app k₄
          (.app k₅ (.op k₆ ⟨"$__heap.Alloc.mark", ()⟩ none)
            (.app k₇ (.op k₈ ⟨"Heap..alloc!", ()⟩ none)
              (.read k₉ ⟨"h", ()⟩ none)))
          (.read k₁₀ ⟨"r", ()⟩ none)))
      (.app k₁₁ (.op k₁₂ ⟨"Heap..rows!", ()⟩ none)
        (.read k₁₃ ⟨"h", ()⟩ none)))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b heapTy)
    (hmkh : ∀ ty, (⟨"$__heap.MkHeap", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow allocTy (.arrow rowMapTy heapTy))
    (hald : ∀ ty, (⟨"Heap..alloc!", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow heapTy allocTy)
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = markHeapBody k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃ := by
  obtain ⟨bMk2, bRows, rfl, hbMk2, hbRows⟩ := eraseTypes_eq_app herase
  obtain ⟨bMkOp, bMark, rfl, hbMkOp, hbMark⟩ := eraseTypes_eq_app hbMk2
  obtain ⟨a₃, rfl⟩ := eraseTypes_eq_op hbMkOp
  obtain ⟨bMark1, bR, rfl, hbMark1, hbR⟩ := eraseTypes_eq_app hbMark
  obtain ⟨bMarkOp, bAlc, rfl, hbMarkOp, hbAlc⟩ := eraseTypes_eq_app hbMark1
  obtain ⟨a₆, rfl⟩ := eraseTypes_eq_op hbMarkOp
  obtain ⟨bAlcOp, bH1, rfl, hbAlcOp, hbH1⟩ := eraseTypes_eq_app hbAlc
  obtain ⟨a₈, rfl⟩ := eraseTypes_eq_op hbAlcOp
  obtain ⟨a₉, rfl⟩ := eraseTypes_eq_fvar hbH1
  obtain ⟨a₁₀, rfl⟩ := eraseTypes_eq_fvar hbR
  obtain ⟨bRowsOp, bH2, rfl, hbRowsOp, hbH2⟩ := eraseTypes_eq_app hbRows
  obtain ⟨a₁₂, rfl⟩ := eraseTypes_eq_op hbRowsOp
  obtain ⟨a₁₃, rfl⟩ := eraseTypes_eq_fvar hbH2
  -- the constructor
  obtain ⟨atyRows, hMkF, hRows⟩ := HasTypeA.app_inv hty
  obtain ⟨atyMark, hopMk, hMark⟩ := HasTypeA.app_inv hMkF
  obtain rfl := HasTypeA.op_inv_opt hopMk
  have hmkh' := hmkh (.arrow atyMark (.arrow atyRows heapTy)) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyMark = allocTy ∧ atyRows = rowMapTy := by
    have h := hmkh'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the mark spine
  obtain ⟨atyR, hMarkF, hRv⟩ := HasTypeA.app_inv hMark
  obtain ⟨atyAl, hopMark, hAlc⟩ := HasTypeA.app_inv hMarkF
  obtain rfl := HasTypeA.op_inv_opt hopMark
  obtain ⟨atyH1, hopAlc, hH1v⟩ := HasTypeA.app_inv hAlc
  obtain rfl := HasTypeA.op_inv_opt hopAlc
  have hald' := hald (.arrow atyH1 atyAl) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : atyH1 = heapTy ∧ atyAl = allocTy := by
    have h := hald'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  obtain rfl := HasTypeA.fvar_inv_opt hH1v
  obtain rfl := HasTypeA.fvar_inv_opt hRv
  have hrl := hfv ⟨"r", ()⟩ atyR (by simp [LExpr.freeVars])
  rw [hr] at hrl
  obtain rfl : atyR = refTy := by simpa using hrl.symm
  -- the rows spine
  obtain ⟨atyH2, hopRows, hH2v⟩ := HasTypeA.app_inv hRows
  obtain rfl := HasTypeA.op_inv_opt hopRows
  obtain rfl := HasTypeA.fvar_inv_opt hH2v
  have hhl := hfv ⟨"h", ()⟩ atyH2 (by simp [LExpr.freeVars])
  rw [hh] at hhl
  obtain rfl : atyH2 = heapTy := by simpa using hhl.symm
  rfl

/-! ## The generated 3-ary wrapper shape -/

/-- Annotation forcing for a generated 3-ary wrapper body `g(s(x), s(y), z)`
    (the `wrap3Fn` shape): the collapsed selector scheme forces both inner
    joints, the spine the rest, and the third formal's scope entry its own
    annotation. -/
theorem wrap3Body_annots_forced {ts : TypeScopes} {gname sname : String}
    {xname yname zname : CoreIdent} {xty zty σ τ : LMonoTy}
    (hz : ts.find? zname = some (.forAll [] zty))
    {b : LExprM CoreLParams}
    {u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ : CoreExprMetadata}
    (herase : b.eraseTypes = .app u₁
      (.app u₂
        (.app u₃ (.op u₄ ⟨gname, ()⟩ none)
          (.app u₅ (.op u₆ ⟨sname, ()⟩ none) (.read u₇ xname none)))
        (.app u₈ (.op u₉ ⟨sname, ()⟩ none) (.read u₁₀ yname none)))
      (.read u₁₁ zname none))
    (hty : LExpr.HasTypeA (T := CoreLParams) [] b τ)
    (hs : ∀ ty, (⟨sname, ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow xty σ)
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars b → ts.find? x = some (.forAll [] ann)) :
    b = .app u₁
      (.app u₂
        (.app u₃ (.op u₄ ⟨gname, ()⟩ (some (.arrow σ (.arrow σ (.arrow zty τ)))))
          (.app u₅ (.op u₆ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₇ xname (some xty))))
        (.app u₈ (.op u₉ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₁₀ yname (some xty))))
      (.read u₁₁ zname (some zty)) := by
  obtain ⟨bf, bz, rfl, hbf, hbz⟩ := eraseTypes_eq_app herase
  obtain ⟨bgf2, bys, rfl, hbgf2, hbys⟩ := eraseTypes_eq_app hbf
  obtain ⟨bgf1, bxs, rfl, hbgf1, hbxs⟩ := eraseTypes_eq_app hbgf2
  obtain ⟨ag, rfl⟩ := eraseTypes_eq_op hbgf1
  obtain ⟨bsx, bx, rfl, hbsx, hbx⟩ := eraseTypes_eq_app hbxs
  obtain ⟨asx, rfl⟩ := eraseTypes_eq_op hbsx
  obtain ⟨ax, rfl⟩ := eraseTypes_eq_fvar hbx
  obtain ⟨bsy, byv, rfl, hbsy, hby⟩ := eraseTypes_eq_app hbys
  obtain ⟨asy, rfl⟩ := eraseTypes_eq_op hbsy
  obtain ⟨ay, rfl⟩ := eraseTypes_eq_fvar hby
  obtain ⟨az, rfl⟩ := eraseTypes_eq_fvar hbz
  obtain ⟨aty_z, hfn2, hzv⟩ := HasTypeA.app_inv hty
  obtain ⟨aty_sy, hfn1, hys⟩ := HasTypeA.app_inv hfn2
  obtain ⟨aty_sx, hgop, hxs⟩ := HasTypeA.app_inv hfn1
  obtain rfl := HasTypeA.op_inv_opt hgop
  obtain ⟨aty_x, hsxop, hxv⟩ := HasTypeA.app_inv hxs
  obtain rfl := HasTypeA.op_inv_opt hsxop
  obtain rfl := HasTypeA.fvar_inv_opt hxv
  obtain ⟨aty_y, hsyop, hyv⟩ := HasTypeA.app_inv hys
  obtain rfl := HasTypeA.op_inv_opt hsyop
  obtain rfl := HasTypeA.fvar_inv_opt hyv
  obtain rfl := HasTypeA.fvar_inv_opt hzv
  have hsx' := hs (.arrow aty_x aty_sx) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : xty = aty_x ∧ σ = aty_sx := by
    have h := hsx'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have hsy' := hs (.arrow aty_y aty_sy) (by simp [LExpr.opAnnots])
  obtain ⟨rfl, rfl⟩ : xty = aty_y ∧ σ = aty_sy := by
    have h := hsy'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have hzl := hfv zname aty_z (by simp [LExpr.freeVars])
  rw [hz] at hzl
  obtain rfl : aty_z = zty := by simpa using hzl.symm
  rfl

end Core.Heap.Proofs.DirectLaws
