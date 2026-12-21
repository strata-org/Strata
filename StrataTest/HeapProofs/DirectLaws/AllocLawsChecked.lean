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
import all StrataTest.HeapProofs.DirectLaws.MemUnallocated
import all StrataTest.HeapProofs.DirectLaws.MemUnallocatedAt
import all StrataTest.HeapProofs.DirectLaws.NullUnallocated
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAllocTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAfterHeap

/-! # Direct heap laws, layer 2: the three allocation-observation laws

Layer 1 proves `Locs.mem_unallocated`, `Locs.mem_unallocatedAt` and
`Heap.null_unallocated` valid for any factory satisfying their facts
structures. This module discharges those facts for the runtime factory of the
CHECKED program, for any successful default-parameter `Core.typeCheck` run on a
program with the elaborated layout: the shipped support block, the client's
hoisted schema types (arbitrary), the storage block, the filtered after-heap
block (the `Heap.new` call-sites test an arbitrary Boolean `b` — instantiating
`b := p.callSites.any (·.procName == heapNewProc.header.name.name)` recovers
`elaborate_hosted_shape`'s layout verbatim), and the client tail (arbitrary).

The support-block entries come from the `CheckedTargets` and
`CheckedAllocTargets` lookups at the same layout (the tail re-associated), the
wrappers from `CheckedAfterHeap`, and `Bool.Not`/`Bool.And` survive from Core's
built-ins unconditionally.

Each main theorem carries the hypothesis `q.CFGAnalysesCorrect` (the
control-flow-graph analyses the checker runs are assumed correct). The
`_of_no_cfg` corollaries discharge it for structured-body clients
(`Program.CFGAnalysesCorrect.of_no_cfg`). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis

/-! ## `Locs.mem_unallocated` -/

/-- The five factory facts of `Locs.mem_unallocated`, discharged for the checked
    program's runtime factory. -/
theorem locsMemUnallocatedFacts_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    LocsMemUnallocatedFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  have hq₂ : q.decls = supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields
        ++ ((supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
          ++ clientTail))) := by
    rw [hq]
    simp [List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      mem_lookup_checked hck hana hq₂⟩
  · refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
      fun _ _ => destructorConcreteEval (T := CoreLParams) locsDt locsCtor 0, ?_, ?_⟩
    · rw [bits_lookup_checked hck hana hq₂, locs_bits_shape]
    · intro md oty m₁ m₂ ann arg
      exact locs_bits_selector md oty m₁ m₂ ann arg
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      locsUnalloc_lookup_checked hck hana hq⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapAllocated_lookup_checked hck hana hq⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, (default : CoreExprMetadata),
      heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      unalloc_lookup_checked hck hana hq₂⟩

/-- Layer-2 `Locs.mem_unallocated`: the documented law — its requested axiom
    text verbatim through translator and type checker, triggers included —
    denotes `true` under every consistent interpretation of the checked
    program's runtime factory, for every typed program with the elaborated
    layout.

    Carries `q.CFGAnalysesCorrect`; see
    `locsMemUnallocated_valid_checked_of_no_cfg` for structured-body
    clients. -/
theorem locsMemUnallocated_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemUnallocated md)
      (lawMemUnallocated_ty md) :=
  locsMemUnallocated_valid (locsMemUnallocatedFacts_checked hck hana hq) md

/-- The corollary for structured-body clients: a program with no CFG bodies
    meets the analysis hypothesis outright. -/
theorem locsMemUnallocated_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemUnallocated md)
      (lawMemUnallocated_ty md) :=
  locsMemUnallocated_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-! ## `Locs.mem_unallocatedAt` -/

/-- The five factory facts of `Locs.mem_unallocatedAt`, discharged for the
    checked program's runtime factory. -/
theorem locsMemUnallocatedAtFacts_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    LocsMemUnallocatedAtFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  have hq₂ : q.decls = supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields
        ++ ((supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
          ++ clientTail))) := by
    rw [hq]
    simp [List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      mem_lookup_checked hck hana hq₂⟩
  · refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
      fun _ _ => destructorConcreteEval (T := CoreLParams) locsDt locsCtor 0, ?_, ?_⟩
    · rw [bits_lookup_checked hck hana hq₂, locs_bits_shape]
    · intro md oty m₁ m₂ ann arg
      exact locs_bits_selector md oty m₁ m₂ ann arg
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      locsUnallocAt_lookup_checked hck hana hq⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapAllocated_lookup_checked hck hana hq⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      (default : CoreExprMetadata), heapLoc, (default : CoreExprMetadata),
      heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      unallocAt_lookup_checked hck hana hq₂⟩

/-- Layer-2 `Locs.mem_unallocatedAt`: the documented law — its requested axiom
    text verbatim through translator and type checker, triggers included —
    denotes `true` under every consistent interpretation of the checked
    program's runtime factory, for every typed program with the elaborated
    layout.

    Carries `q.CFGAnalysesCorrect`; see
    `locsMemUnallocatedAt_valid_checked_of_no_cfg` for structured-body
    clients. -/
theorem locsMemUnallocatedAt_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemUnallocatedAt md)
      (lawMemUnallocatedAt_ty md) :=
  locsMemUnallocatedAt_valid (locsMemUnallocatedAtFacts_checked hck hana hq) md

/-- The corollary for structured-body clients. -/
theorem locsMemUnallocatedAt_valid_checked_of_no_cfg {options : VerifyOptions}
    {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemUnallocatedAt md)
      (lawMemUnallocatedAt_ty md) :=
  locsMemUnallocatedAt_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-! ## `Heap.null_unallocated` -/

/-- The four factory facts of `Heap.null_unallocated`, discharged for the
    checked program's runtime factory. -/
theorem heapNullUnallocatedFacts_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    HeapNullUnallocatedFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  have hq₂ : q.decls = supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields
        ++ ((supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
          ++ clientTail))) := by
    rw [hq]
    simp [List.append_assoc]
  refine ⟨runtimeFactoryOf_boolNot P'.decls, runtimeFactoryOf_boolAnd P'.decls, ?_, ?_⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapAllocated_lookup_checked hck hana hq⟩
  · obtain ⟨sel, hget, hty⟩ := allocated_lookup_checked hck hana hq₂
    exact ⟨sel, heapLoc, heapLoc, (default : CoreExprMetadata), heapLoc,
      (default : CoreExprMetadata), heapLoc, heapLoc, heapLoc, hget, hty⟩

/-- Layer-2 `Heap.null_unallocated`: the documented law — its requested axiom
    text verbatim through translator and type checker, triggers included —
    denotes `true` under every consistent interpretation of the checked
    program's runtime factory, for every typed program with the elaborated
    layout.

    Carries `q.CFGAnalysesCorrect`; see
    `heapNullUnallocated_valid_checked_of_no_cfg` for structured-body
    clients. -/
theorem heapNullUnallocated_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawNullUnallocated md)
      (lawNullUnallocated_ty md) :=
  heapNullUnallocated_valid (heapNullUnallocatedFacts_checked hck hana hq) md

/-- The corollary for structured-body clients. -/
theorem heapNullUnallocated_valid_checked_of_no_cfg {options : VerifyOptions}
    {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawNullUnallocated md)
      (lawNullUnallocated_ty md) :=
  heapNullUnallocated_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/- Axiom audit: the proofs use only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The names are module-mangled because
`Valid` is not `public` upstream (see the NOTE in `MemNone.lean`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemUnallocated_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemUnallocated_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemUnallocated_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemUnallocated_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemUnallocatedAt_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemUnallocatedAt_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemUnallocatedAt_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemUnallocatedAt_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocLawsChecked.0.Core.Heap.Proofs.DirectLaws.heapNullUnallocated_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapNullUnallocated_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.AllocLawsChecked.0.Core.Heap.Proofs.DirectLaws.heapNullUnallocated_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapNullUnallocated_valid_checked_of_no_cfg

end Core.Heap.Proofs.DirectLaws
