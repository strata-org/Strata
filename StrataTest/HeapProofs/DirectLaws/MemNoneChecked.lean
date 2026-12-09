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
import all StrataTest.HeapProofs.DirectLaws.MemNone
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets

/-! # Direct heap laws, layer 2: `Locs.mem_none` for the checked program

Layer 1 (`MemNone.lean`) proves the documented law `Locs.mem_none` valid for any
factory satisfying `LocsMemNoneFacts` — the four pinned entries. This module
discharges those facts for the runtime factory of the CHECKED program: for any
successful `Core.typeCheck` run on a program whose written declarations start
with the shipped support block (`supportDeclsBeforeHeap`), the four lookups hold
(`Bool.Not` survives from Core's built-ins; `Locs.mem`, `Locs.none` and
`Locs..bits!` are bound by their generating declarations, first occurrence
binds), so the law denotes true under every consistent interpretation of
`runtimeFactoryOf Core.Factory P'.decls`.

The main theorem carries the hypothesis `q.CFGAnalysesCorrect` (the
control-flow-graph analyses the checker runs are assumed correct).
`locsMemNone_valid_checked_of_no_cfg` discharges
it for structured-body clients: a program with no CFG bodies meets it
outright (`Program.CFGAnalysesCorrect.of_no_cfg`). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis

/-- The four factory facts of `Locs.mem_none`, discharged for the checked
    program's runtime factory. -/
theorem locsMemNoneFacts_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    LocsMemNoneFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  refine ⟨runtimeFactoryOf_boolNot P'.decls, ?_, ?_, ?_⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      mem_lookup_checked hck hana hq⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      none_lookup_checked hck hana hq⟩
  · refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
      fun _ _ => destructorConcreteEval (T := CoreLParams) locsDt locsCtor 0, ?_, ?_⟩
    · rw [bits_lookup_checked hck hana hq, locs_bits_shape]
    · intro md oty m₁ m₂ ann arg
      exact locs_bits_selector md oty m₁ m₂ ann arg

/-- Layer-2 `Locs.mem_none`: the documented law — its requested axiom text
    verbatim through translator and type checker, triggers included —
    denotes `true` under every consistent interpretation of the checked
    program's runtime factory, for every typed program whose written
    declarations start with the shipped support block.

    Carries `q.CFGAnalysesCorrect`;
    see `locsMemNone_valid_checked_of_no_cfg` for structured-body clients. -/
theorem locsMemNone_valid_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemNone md) (lawMemNone_ty md) :=
  locsMemNone_valid (locsMemNoneFacts_checked hck hana hq) md

/-- The corollary for structured-body clients: a program with no CFG bodies
    meets the analysis hypothesis outright
    (`Program.CFGAnalysesCorrect.of_no_cfg`), so the law holds for its checked
    form with no analysis assumption. -/
theorem locsMemNone_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawMemNone md) (lawMemNone_ty md) :=
  locsMemNone_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/- Axiom audit: the proofs use only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The names are module-mangled because
`Valid` is not `public` upstream (see the NOTE in `MemNone.lean`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemNoneChecked.0.Core.Heap.Proofs.DirectLaws.locsMemNone_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemNone_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemNoneChecked.0.Core.Heap.Proofs.DirectLaws.locsMemNone_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemNone_valid_checked_of_no_cfg

end Core.Heap.Proofs.DirectLaws
