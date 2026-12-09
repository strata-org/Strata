/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.Languages.Core.Typing.Soundness.Program
import all StrataTest.HeapProofs.DirectLaws.Pins
import all StrataTest.HeapProofs.DirectLaws.AllocRelPins
import all StrataTest.HeapProofs.DirectLaws.AllocRelFresh
import all StrataTest.HeapProofs.DirectLaws.AllocRelMark
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.ExtensionalChecked
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAllocTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAfterHeap
import all StrataTest.HeapProofs.DirectLaws.AllocRelCheckedTargets
import all StrataTest.HeapProofs.DirectLaws.AllocRelLookups

/-! # Relational allocation laws, layer 2: the checked discharge

Layer 1 (`AllocRelFresh`, `AllocRelMark`) proves the five relational allocation
laws valid for any factory satisfying their facts structures. This module
discharges those facts for the runtime factory of the CHECKED program, for any
successful default-parameter `Core.typeCheck` run on a program with the
elaborated layout: the shipped support block, the client's hoisted schema types
(arbitrary), the storage block, the filtered after-heap block (the `Heap.new`
call-sites test an arbitrary Boolean `b` — instantiating
`b := p.callSites.any (·.procName == heapNewProc.header.name.name)` recovers
`elaborate_hosted_shape`'s layout verbatim), and the client tail (arbitrary).

Each main theorem carries the hypothesis `q.CFGAnalysesCorrect` (the
control-flow-graph analyses the checker runs are assumed correct). The
`_of_no_cfg` corollaries discharge it for structured-body clients
(`Program.CFGAnalysesCorrect.of_no_cfg`). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis

/-! ## The facts, discharged for the checked runtime factory -/

/-- The freshness-law facts (`AllocRelFreshFacts`), discharged for the checked
    program's runtime factory. -/
theorem allocRelFreshFacts_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    AllocRelFreshFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  have hq₂ : q.decls = supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields
        ++ ((supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
          ++ clientTail))) := by
    rw [hq]
    simp [List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨heapLoc, heapLoc, (default : CoreExprMetadata), heapLoc, heapLoc,
      (default : CoreExprMetadata), heapLoc, (default : CoreExprMetadata), heapLoc, heapLoc,
      heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      (default : CoreExprMetadata), heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      freshFor_lookup_checked hck hana hq₂⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapAllocated_lookup_checked hck hana hq⟩
  · exact runtimeFactoryOf_boolImplies _
  · exact runtimeFactoryOf_boolAnd _
  · exact runtimeFactoryOf_boolNot _

/-- The marking-law facts (`AllocRelMarkFacts`), discharged for the checked
    program's runtime factory. -/
theorem allocRelMarkFacts_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    AllocRelMarkFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  have hq₂ : q.decls = supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields
        ++ ((supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
          ++ clientTail))) := by
    rw [hq]
    simp [List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨heapLoc, heapLoc, (default : CoreExprMetadata), heapLoc, heapLoc,
      (default : CoreExprMetadata), heapLoc, (default : CoreExprMetadata), heapLoc, heapLoc,
      heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      (default : CoreExprMetadata), heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      freshFor_lookup_checked hck hana hq₂⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapLoc, heapLoc, mark_lookup_checked hck hana hq₂⟩
  · exact ⟨heapLoc, heapLoc, (default : CoreExprMetadata), heapLoc,
      (default : CoreExprMetadata), heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapLoc, heapLoc, heapLoc, heapLoc,
      allocatedFull_lookup_checked hck hana hq₂⟩
  · exact ⟨heapLoc, heapLoc, (default : CoreExprMetadata), heapLoc, heapLoc,
      (default : CoreExprMetadata), heapLoc, (default : CoreExprMetadata), heapLoc, heapLoc,
      heapLoc, heapLoc, (default : CoreExprMetadata), heapLoc, heapLoc, heapLoc, heapLoc,
      heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapLoc, heapLoc, (default : CoreExprMetadata), heapLoc, heapLoc, heapLoc, heapLoc,
      heapLoc, heapLoc, heapLoc, heapLoc,
      allocExactly_lookup_checked hck hana hq₂⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapLoc, heapLoc, heapLoc, heapLoc, markHeap_lookup_checked hck hana hq⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapAllocated_lookup_checked hck hana hq⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapLoc, heapLoc, heapAllocEx_lookup_checked hck hana hq⟩
  · refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
      fun _ _ => destructorConcreteEval (T := CoreLParams) allocDt allocCtor 0, ?_, ?_⟩
    · rw [members_lookup_checked hck hana hq₂, allocMembersDtor_shape]
    · intro md oty m₁ m₂ ann arg
      exact alloc_members_selector md oty m₁ m₂ ann arg
  · refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
      fun _ _ => destructorConcreteEval (T := CoreLParams) heapDt heapCtor 0, ?_, ?_⟩
    · rw [heapAllocDtor_lookup_checked hck hana hq, heapAllocDtor_shape]
    · intro md oty m₁ m₂ m₃ ann arg₁ arg₂
      exact heap_alloc_selector md oty m₁ m₂ m₃ ann arg₁ arg₂
  · exact runtimeFactoryOf_update _
  · exact runtimeFactoryOf_boolImplies _
  · exact runtimeFactoryOf_boolAnd _
  · exact runtimeFactoryOf_boolNot _
  · exact runtimeFactoryOf_boolOr _

/-! ## L1: `Heap.fresh_unallocated_rel` -/

/-- Layer-2 L1: the relational freshness law — its translated, type-checked text
    verbatim, triggers included — denotes `true` under every consistent
    interpretation of the checked program's runtime factory, for every typed
    program with the elaborated layout.

    Carries `q.CFGAnalysesCorrect`; see
    `freshUnallocatedRel_valid_checked_of_no_cfg` for structured-body clients. -/
theorem freshUnallocatedRel_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawFreshUnallocatedRel md)
      (lawFreshUnallocatedRel_ty md) :=
  freshUnallocatedRel_valid (allocRelFreshFacts_checked hck hana hq) md

/-- The corollary for structured-body clients. -/
theorem freshUnallocatedRel_valid_checked_of_no_cfg {options : VerifyOptions}
    {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawFreshUnallocatedRel md)
      (lawFreshUnallocatedRel_ty md) :=
  freshUnallocatedRel_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-! ## L2: `Heap.fresh_not_null_rel` -/

/-- Layer-2 L2. Carries `q.CFGAnalysesCorrect`; see
    `freshNotNullRel_valid_checked_of_no_cfg`. -/
theorem freshNotNullRel_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawFreshNotNullRel md)
      (lawFreshNotNullRel_ty md) :=
  freshNotNullRel_valid (allocRelFreshFacts_checked hck hana hq) md

/-- The corollary for structured-body clients. -/
theorem freshNotNullRel_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawFreshNotNullRel md)
      (lawFreshNotNullRel_ty md) :=
  freshNotNullRel_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-! ## L3: `Heap.fresh_tag_rel` -/

/-- Layer-2 L3. Carries `q.CFGAnalysesCorrect`; see
    `freshTagRel_valid_checked_of_no_cfg`. -/
theorem freshTagRel_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawFreshTagRel md)
      (lawFreshTagRel_ty md) :=
  freshTagRel_valid (allocRelFreshFacts_checked hck hana hq) md

/-- The corollary for structured-body clients. -/
theorem freshTagRel_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawFreshTagRel md)
      (lawFreshTagRel_ty md) :=
  freshTagRel_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-! ## L4: `Heap.new_allocates_rel` -/

/-- Layer-2 L4. Carries `q.CFGAnalysesCorrect`; see
    `newAllocatesRel_valid_checked_of_no_cfg`. -/
theorem newAllocatesRel_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawNewAllocatesRel md)
      (lawNewAllocatesRel_ty md) :=
  newAllocatesRel_valid (allocRelMarkFacts_checked hck hana hq) md

/-- The corollary for structured-body clients. -/
theorem newAllocatesRel_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawNewAllocatesRel md)
      (lawNewAllocatesRel_ty md) :=
  newAllocatesRel_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-! ## L5: `Heap.allocate_exactly_rel` -/

/-- Layer-2 L5. Carries `q.CFGAnalysesCorrect`; see
    `allocateExactlyRel_valid_checked_of_no_cfg`. -/
theorem allocateExactlyRel_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawAllocateExactlyRel md)
      (lawAllocateExactlyRel_ty md) :=
  allocateExactlyRel_valid (allocRelMarkFacts_checked hck hana hq) md

/-- The corollary for structured-body clients. -/
theorem allocateExactlyRel_valid_checked_of_no_cfg {options : VerifyOptions}
    {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawAllocateExactlyRel md)
      (lawAllocateExactlyRel_ty md) :=
  allocateExactlyRel_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/- Axiom audit: the proofs use only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The names are module-mangled because
`Valid` is not `public` upstream (see the NOTE in `MemNone.lean`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked.0.Core.Heap.Proofs.DirectLaws.freshUnallocatedRel_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshUnallocatedRel_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked.0.Core.Heap.Proofs.DirectLaws.freshUnallocatedRel_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshUnallocatedRel_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked.0.Core.Heap.Proofs.DirectLaws.freshNotNullRel_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshNotNullRel_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked.0.Core.Heap.Proofs.DirectLaws.freshNotNullRel_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshNotNullRel_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked.0.Core.Heap.Proofs.DirectLaws.freshTagRel_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshTagRel_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked.0.Core.Heap.Proofs.DirectLaws.freshTagRel_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshTagRel_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked.0.Core.Heap.Proofs.DirectLaws.newAllocatesRel_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newAllocatesRel_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked.0.Core.Heap.Proofs.DirectLaws.newAllocatesRel_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newAllocatesRel_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked.0.Core.Heap.Proofs.DirectLaws.allocateExactlyRel_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allocateExactlyRel_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocRelLawsChecked.0.Core.Heap.Proofs.DirectLaws.allocateExactlyRel_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allocateExactlyRel_valid_checked_of_no_cfg

end Core.Heap.Proofs.DirectLaws
