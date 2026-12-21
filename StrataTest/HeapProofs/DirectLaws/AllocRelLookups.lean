/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Core.ConcreteHeapSupport
import all Strata.Languages.Core.ConcreteHeap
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
import all StrataTest.HeapProofs.DirectLaws.AllocRelPins
import all StrataTest.HeapProofs.DirectLaws.AllocRelMark
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedRigidity
import all StrataTest.HeapProofs.DirectLaws.CheckedWalk
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAllocTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAfterHeap
import all StrataTest.HeapProofs.DirectLaws.CheckedLocsOps
import all StrataTest.HeapProofs.DirectLaws.AllocRelRigidity
import all StrataTest.HeapProofs.DirectLaws.AllocRelCheckedTargets

/-! # Relational allocation laws: the runtime-factory lookups

Each lemma here fixes the elaborated layout of a type-checked client program
and reads one allocator entry off the checked program's runtime factory: the
four support-block targets (`$__heap.Alloc.freshFor`, `$__heap.Alloc.mark`, the
fully pinned `$__heap.Alloc.allocated`, `$__heap.Alloc.allocatesExactly`), the
two after-heap targets (`$__heap.markHeap`, `Heap.allocatesExactly`), the two
generated unsafe destructors (`$__heapAlloc..members!`, `Heap..alloc!`), and
Core's built-ins `Bool.Or` and `update`. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis
open Strata.Util (HMap HMaps)

/-! ## Core built-ins survive every runtime factory -/

/-- Core's built-in `Bool.Or` survives into every runtime factory over
    `Core.Factory`. -/
theorem runtimeFactoryOf_boolOr (ds : List Decl) :
    (runtimeFactoryOf Core.Factory ds)["Bool.Or"]?
      = some (Lambda.boolOrFunc (T := CoreLParams)).func :=
  foldl_addToRuntimeFactory_preserved ds coreFactory_boolOr

/-- Core's built-in `update` (with its two Map axioms) survives into every
    runtime factory over `Core.Factory`. -/
theorem runtimeFactoryOf_update (ds : List Decl) :
    (runtimeFactoryOf Core.Factory ds)["update"]? = some mapUpdateFunc.func :=
  foldl_addToRuntimeFactory_preserved ds coreFactory_update

/-! ## The support-block targets -/

/-- `$__heap.Alloc.freshFor` of the checked program's runtime factory is the
    pinned annotated entry. -/
theorem freshFor_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["$__heap.Alloc.freshFor"]?
      = some (freshForFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc
          (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
          heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc (default : CoreExprMetadata)
          heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 8
      ++ Decl.func freshForWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 9 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_freshFor_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 8, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  have hentry := freshForFn_of_rel hfrel (by intro a ha; simp at ha)
    (by intro a ha; simp at ha) hfwt (checked_prefix_boolNot hpreWT)
    (checked_prefix_boolAnd hpreWT)
  have hf' : f' = (freshForFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "$__heap.Alloc.freshFor" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (freshForFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
    (freshForFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("$__heap.Alloc.freshFor" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `$__heap.Alloc.mark` of the checked program's runtime factory is the pinned
    annotated entry. -/
theorem mark_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["$__heap.Alloc.mark"]?
      = some (markFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 7
      ++ Decl.func markWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 8 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_mark_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 7, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  obtain ⟨hmemC, hmkC⟩ := checked_prefix_allocBlock (take7_alloc_split info) hpreRel hpreWT
  have hentry := markFn_of_rel hfrel (by intro a ha; simp at ha) hfwt hmkC hmemC
  have hf' : f' = (markFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "$__heap.Alloc.mark" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (markFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc).toFunc md')
    (markFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("$__heap.Alloc.mark" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `$__heap.Alloc.allocated` of the checked program's runtime factory is the
    FULLY pinned annotated entry (table read included). -/
theorem allocatedFull_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["$__heap.Alloc.allocated"]?
      = some (allocatedFullFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc
          (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          heapLoc heapLoc heapLoc heapLoc) := by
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
  obtain ⟨hmemC, -⟩ := checked_prefix_allocBlock (take6_alloc_split info) hpreRel hpreWT
  have hentry := allocatedFullFn_of_rel hfrel (by intro a ha; simp at ha) hfwt
    (checked_prefix_boolNot hpreWT) (checked_prefix_boolAnd hpreWT) hmemC
  have hf' : f' = (allocatedFullFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "$__heap.Alloc.allocated" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (allocatedFullFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc).toFunc md')
    (allocatedFullFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("$__heap.Alloc.allocated" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `$__heap.Alloc.allocatesExactly` of the checked program's runtime factory is
    the pinned annotated entry. -/
theorem allocExactly_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["$__heap.Alloc.allocatesExactly"]?
      = some (allocExactlyFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc
          (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
          heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc
          heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc
          heapLoc heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 10
      ++ Decl.func allocExactlyWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 11 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_allocExactly_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 10, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  obtain ⟨sel, hallocC, -⟩ :=
    checked_prefix_allocatedEntry (take10_allocated_split info) hpreRel hpreWT
  have hentry := allocExactlyFn_of_rel hfrel (by intro a ha; simp at ha) hfwt
    (checked_prefix_boolNot hpreWT) (checked_prefix_boolAnd hpreWT)
    (checked_prefix_boolOr hpreWT) hallocC
  have hf' : f' = (allocExactlyFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      heapLoc (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc
      heapLoc heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "$__heap.Alloc.allocatesExactly" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (allocExactlyFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc).toFunc md')
    (allocExactlyFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("$__heap.Alloc.allocatesExactly" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-! ## The after-heap targets -/

/-- `$__heap.markHeap` of the checked program's runtime factory is the pinned
    annotated entry. -/
theorem markHeap_lookup_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    (runtimeFactoryOf Core.Factory P'.decls)["$__heap.markHeap"]?
      = some (markHeapFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          heapLoc heapLoc heapLoc heapLoc heapLoc) := by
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
  have hfresh := aliases_fresh_of_borne hP' hpreWT hnodup hborne
  have hfresh7 : ∀ a ∈ aliasesAfterDecls pre' [], a.name ∉ heapSigTyconNames :=
    fun a ha hbad => hfresh a ha (List.mem_append_left _ hbad)
  have hsplitStorage : supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields ++ supportDeclsAfterHeap.take 5))
      = (supportDeclsBeforeHeap info ++ (types ++ (storageDecls fields).take 2))
        ++ heapDataDecl :: ((storageDecls fields).drop 3 ++ supportDeclsAfterHeap.take 5) := by
    have h := congrArg
      (fun l => supportDeclsBeforeHeap info ++ (types ++ (l ++ supportDeclsAfterHeap.take 5)))
      (storage_split fields)
    simpa [List.append_assoc] using h
  have haldC := checked_prefix_heapAlloc hsplitStorage hpreRel hpreWT hP' hnodup hborne
  have hmkhC := checked_prefix_MkHeap hsplitStorage hpreRel hpreWT hP' hnodup hborne
  have hentry := markHeapFn_of_rel hfrel hfresh7 hfwt hmkhC haldC
  have hf' : f' = (markHeapFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "$__heap.markHeap" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (markHeapFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
    (markHeapFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("$__heap.markHeap" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `Heap.allocatesExactly` of the checked program's runtime factory is the
    pinned 3-ary wrapper. -/
theorem heapAllocEx_lookup_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    (runtimeFactoryOf Core.Factory P'.decls)["Heap.allocatesExactly"]?
      = some (wrap3Fn "Heap.allocatesExactly" "$__heap.Alloc.allocatesExactly" "Heap..alloc!"
          ⟨"h0", ()⟩ ⟨"h1", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
          heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
          heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields ++ supportDeclsAfterHeap.take 2)))
      ++ Decl.func heapAllocExWritten .empty ::
        ((((supportDeclsAfterHeap.take 6).drop 3
          ++ (if b then supportDeclsAfterHeap.drop 6 else []))) ++ clientTail) := by
    rw [hq, afterHeap_split2 b]
    simp [List.append_assoc]
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hborne : TyconNamesBorne P' :=
    tycon_names_borne (info := info) (fields := fields) hpreRel hP'
      (fun d hd => List.mem_append_left _ hd)
      (fun d hd => List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_mem_take hd))))
  have hfresh := aliases_fresh_of_borne hP' hpreWT hnodup hborne
  have hfresh7 : ∀ a ∈ aliasesAfterDecls pre' [], a.name ∉ heapSigTyconNames :=
    fun a ha hbad => hfresh a ha (List.mem_append_left _ hbad)
  have hsplitStorage : supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields ++ supportDeclsAfterHeap.take 2))
      = (supportDeclsBeforeHeap info ++ (types ++ (storageDecls fields).take 2))
        ++ heapDataDecl :: ((storageDecls fields).drop 3 ++ supportDeclsAfterHeap.take 2) := by
    have h := congrArg
      (fun l => supportDeclsBeforeHeap info ++ (types ++ (l ++ supportDeclsAfterHeap.take 2)))
      (storage_split fields)
    simpa [List.append_assoc] using h
  have haldC := checked_prefix_heapAlloc hsplitStorage hpreRel hpreWT hP' hnodup hborne
  have hentry := heapAllocExFn_of_rel hfrel hfresh7 hfwt haldC
  have hf' : f' = (wrap3Fn "Heap.allocatesExactly" "$__heap.Alloc.allocatesExactly"
      "Heap..alloc!" ⟨"h0", ()⟩ ⟨"h1", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "Heap.allocatesExactly" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (wrap3Fn "Heap.allocatesExactly" "$__heap.Alloc.allocatesExactly"
      "Heap..alloc!" ⟨"h0", ()⟩ ⟨"h1", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc).toFunc md')
    (wrap3Fn "Heap.allocatesExactly" "$__heap.Alloc.allocatesExactly" "Heap..alloc!"
      ⟨"h0", ()⟩ ⟨"h1", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Heap.allocatesExactly" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-! ## The generated unsafe destructors -/

/-- `$__heapAlloc..members!` of the checked program's runtime factory is the
    generated unsafe destructor: first occurrence binds at the `$__heapAlloc`
    datatype block. -/
theorem members_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["$__heapAlloc..members!"]?
      = some allocMembersDtor := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 7
      ++ Decl.func markWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 8 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_mark_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  rw [take7_alloc_split info] at hpreRel
  obtain ⟨pre₂', dx', post₂', hpre'eq, hrel5, hdx, hpost₂⟩ := DeclsAnnotRel_split hpreRel
  subst hpre'eq
  have hnosyn5 : ∀ d ∈ (supportDeclsBeforeHeap info).take 5, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have hal5 : aliasesAfterDecls pre₂' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hrel5 hnosyn5)
  rw [hal5] at hdx
  obtain rfl : dx' = allocDataDecl := allocData_of_rel hdx
  obtain ⟨Ca, Cb, hpre₂WT, hdxWT, hpost₂WT⟩ := DeclsWellTyped_split hpreWT
  have hadd := DeclWellTyped_data_inv hdxWT
  obtain ⟨-, ds2, fgen, fs2, ks2, -, hfgen, -, -, -⟩ :=
    Lambda.LContext.addMutualBlock_ok_eq _ _ _ hadd
  have hmembers_fgen := genBlockFactory_alloc_members hfgen
  have hmemfresh : "$__heapAlloc..members!" ∉ Ca.functions :=
    addMutualBlock_name_fresh hadd hfgen hmembers_fgen
  have hP'2 : P'.decls = pre₂' ++ allocDataDecl ::
      (post₂' ++ Decl.func f' md' :: post') := by
    rw [hP']
    simp [List.append_assoc]
  rw [hP'2]
  have hdfe : declFactoryEntries allocDataDecl = fgen.toArray.toList := by
    simp only [allocDataDecl, declFactoryEntries, hfgen]
  exact runtimeFactoryOf_first Core.Factory pre₂' _
    allocDataDecl allocMembersDtor (allocGenList.take 4) []
    (by
      rw [hdfe, genBlockFactory_alloc_toList hfgen]
      rfl)
    (coreFactory_not_mem (by
      show ("$__heapAlloc..members!" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      intro hmemb
      rw [List.map_append] at hmemb
      rcases List.mem_append.mp hmemb with h1 | h2
      · exact DeclsWellTyped_entry_names hpre₂WT hmemfresh h1
      · exact absurd h2 (by decide))

/-- `Heap..alloc!` of the checked program's runtime factory is the generated
    unsafe destructor: first occurrence binds at the storage `Heap` record. -/
theorem heapAllocDtor_lookup_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    (runtimeFactoryOf Core.Factory P'.decls)["Heap..alloc!"]? = some heapAllocDtor := by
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
  have halloc_fgen := genBlockFactory_heap_alloc hfgen
  have hallocfresh : "Heap..alloc!" ∉ Ca.functions :=
    addMutualBlock_name_fresh hadd hfgen halloc_fgen
  have hP'2 : P'.decls = pre₂' ++ heapDataDecl ::
      (post₂' ++ Decl.func f' md' :: post') := by
    rw [hP']
    simp [List.append_assoc]
  rw [hP'2]
  have hdfe : declFactoryEntries heapDataDecl = fgen.toArray.toList := by
    simp only [heapDataDecl, declFactoryEntries, hfgen]
  exact runtimeFactoryOf_first Core.Factory pre₂' _
    heapDataDecl heapAllocDtor (heapGenList.take 5) (heapGenList.drop 6)
    (by
      rw [hdfe, genBlockFactory_heap_toList hfgen]
      rfl)
    (coreFactory_not_mem (by
      show ("Heap..alloc!" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      intro hmemb
      rw [List.map_append] at hmemb
      rcases List.mem_append.mp hmemb with h1 | h2
      · exact DeclsWellTyped_entry_names hpre₂WT hallocfresh h1
      · exact absurd h2 (by decide))

end Core.Heap.Proofs.DirectLaws
