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
import all StrataTest.HeapProofs.DirectLaws.MemAt
import all StrataTest.HeapProofs.DirectLaws.MemObject
import all StrataTest.HeapProofs.DirectLaws.MemObjs
import all StrataTest.HeapProofs.DirectLaws.MemUnion
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedLocsOps

/-! # Direct heap laws, layer 2: the four membership laws for the checked program

Layer 1 (`MemAt.lean`, `MemObject.lean`, `MemObjs.lean`, `MemUnion.lean`)
proves the documented laws `Locs.mem_at`, `Locs.mem_object`, `Locs.mem_objs`
and `Locs.mem_union` valid for any factory satisfying their facts bundles.
This module discharges those facts for the runtime factory of the CHECKED
program: for any successful `Core.typeCheck` run on a program whose written
declarations start with the shipped support block (`supportDeclsBeforeHeap`),
the lookups hold (`Locs.mem`, `Locs..bits!` and the four footprint builders
are bound by their generating declarations, first occurrence binds), so each
law denotes true under every consistent interpretation of
`runtimeFactoryOf Core.Factory P'.decls`.

The main theorems carry the hypothesis `q.CFGAnalysesCorrect` (the
control-flow-graph analyses the checker runs are assumed correct). The
`_of_no_cfg` corollaries discharge it for structured-body clients
(`Program.CFGAnalysesCorrect.of_no_cfg`). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis

/-! ## `Locs.mem_at` -/

/-- The factory facts of `Locs.mem_at`, discharged for the checked program's
    runtime factory. -/
theorem locsMemAtFacts_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    LocsMemAtFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      mem_lookup_checked hck hana hq⟩
  · refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
      fun _ _ => destructorConcreteEval (T := CoreLParams) locsDt locsCtor 0, ?_, ?_⟩
    · rw [bits_lookup_checked hck hana hq, locs_bits_shape]
    · intro md oty m₁ m₂ ann arg
      exact locs_bits_selector md oty m₁ m₂ ann arg
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      (default : CoreExprMetadata), heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      at_lookup_checked hck hana hq⟩

/-- Layer-2 `Locs.mem_at`: the documented law — its requested axiom text
    verbatim through translator and type checker, triggers included — denotes
    `true` under every consistent interpretation of the checked program's
    runtime factory, for every typed program whose written declarations start
    with the shipped support block.

    Carries `q.CFGAnalysesCorrect`;
    see `locsMemAt_valid_checked_of_no_cfg` for structured-body clients. -/
theorem locsMemAt_valid_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemAt md) (lawMemAt_ty md) :=
  locsMemAt_valid (locsMemAtFacts_checked hck hana hq) md

/-- The corollary for structured-body clients: a program with no CFG bodies
    meets the analysis hypothesis outright. -/
theorem locsMemAt_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemAt md) (lawMemAt_ty md) :=
  locsMemAt_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-! ## `Locs.mem_object` -/

/-- The factory facts of `Locs.mem_object`, discharged for the checked
    program's runtime factory. -/
theorem locsMemObjectFacts_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    LocsMemObjectFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      mem_lookup_checked hck hana hq⟩
  · refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
      fun _ _ => destructorConcreteEval (T := CoreLParams) locsDt locsCtor 0, ?_, ?_⟩
    · rw [bits_lookup_checked hck hana hq, locs_bits_shape]
    · intro md oty m₁ m₂ ann arg
      exact locs_bits_selector md oty m₁ m₂ ann arg
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      object_lookup_checked hck hana hq⟩

/-- Layer-2 `Locs.mem_object`: the documented law — its requested axiom text
    verbatim through translator and type checker, triggers included — denotes
    `true` under every consistent interpretation of the checked program's
    runtime factory, for every typed program whose written declarations start
    with the shipped support block.

    Carries `q.CFGAnalysesCorrect`;
    see `locsMemObject_valid_checked_of_no_cfg` for structured-body clients. -/
theorem locsMemObject_valid_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemObject md) (lawMemObject_ty md) :=
  locsMemObject_valid (locsMemObjectFacts_checked hck hana hq) md

/-- The corollary for structured-body clients: a program with no CFG bodies
    meets the analysis hypothesis outright. -/
theorem locsMemObject_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemObject md) (lawMemObject_ty md) :=
  locsMemObject_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-! ## `Locs.mem_objs` -/

/-- The factory facts of `Locs.mem_objs`, discharged for the checked program's
    runtime factory. -/
theorem locsMemObjsFacts_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    LocsMemObjsFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      mem_lookup_checked hck hana hq⟩
  · refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
      fun _ _ => destructorConcreteEval (T := CoreLParams) locsDt locsCtor 0, ?_, ?_⟩
    · rw [bits_lookup_checked hck hana hq, locs_bits_shape]
    · intro md oty m₁ m₂ ann arg
      exact locs_bits_selector md oty m₁ m₂ ann arg
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      (default : CoreExprMetadata), heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapLoc, heapLoc, objs_lookup_checked hck hana hq⟩

/-- Layer-2 `Locs.mem_objs`: the documented law — its requested axiom text
    verbatim through translator and type checker, triggers included — denotes
    `true` under every consistent interpretation of the checked program's
    runtime factory, for every typed program whose written declarations start
    with the shipped support block.

    Carries `q.CFGAnalysesCorrect`;
    see `locsMemObjs_valid_checked_of_no_cfg` for structured-body clients. -/
theorem locsMemObjs_valid_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemObjs md) (lawMemObjs_ty md) :=
  locsMemObjs_valid (locsMemObjsFacts_checked hck hana hq) md

/-- The corollary for structured-body clients: a program with no CFG bodies
    meets the analysis hypothesis outright. -/
theorem locsMemObjs_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemObjs md) (lawMemObjs_ty md) :=
  locsMemObjs_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-! ## `Locs.mem_union` -/

/-- The factory facts of `Locs.mem_union`, discharged for the checked program's
    runtime factory. -/
theorem locsMemUnionFacts_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    LocsMemUnionFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      mem_lookup_checked hck hana hq⟩
  · refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
      fun _ _ => destructorConcreteEval (T := CoreLParams) locsDt locsCtor 0, ?_, ?_⟩
    · rw [bits_lookup_checked hck hana hq, locs_bits_shape]
    · intro md oty m₁ m₂ ann arg
      exact locs_bits_selector md oty m₁ m₂ ann arg
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      (default : CoreExprMetadata), heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      union_lookup_checked hck hana hq⟩

/-- Layer-2 `Locs.mem_union`: the documented law — its requested axiom text
    verbatim through translator and type checker, triggers included — denotes
    `true` under every consistent interpretation of the checked program's
    runtime factory, for every typed program whose written declarations start
    with the shipped support block.

    Carries `q.CFGAnalysesCorrect`;
    see `locsMemUnion_valid_checked_of_no_cfg` for structured-body clients. -/
theorem locsMemUnion_valid_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemUnion md) (lawMemUnion_ty md) :=
  locsMemUnion_valid (locsMemUnionFacts_checked hck hana hq) md

/-- The corollary for structured-body clients: a program with no CFG bodies
    meets the analysis hypothesis outright. -/
theorem locsMemUnion_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemUnion md) (lawMemUnion_ty md) :=
  locsMemUnion_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/- Axiom audit: the proofs use only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The names are module-mangled because
`Valid` is not `public` upstream (see the NOTE in `MemNone.lean`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemAt_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemAt_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemAt_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemAt_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemObject_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemObject_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemObject_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemObject_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemObjs_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemObjs_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemObjs_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemObjs_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemUnion_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemUnion_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemLawsChecked.0.Core.Heap.Proofs.DirectLaws.locsMemUnion_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemUnion_valid_checked_of_no_cfg

end Core.Heap.Proofs.DirectLaws
