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

/-! # Relational allocation laws: the checked targets

The written literals of the six factory entries the relational allocation laws
pin, their positions in the elaborated layout, the `$__heapAlloc` datatype
block's generated entries, the walk-context bindings the forcing lemmas
collapse at, and the `*Fn_of_rel` pins ("the checker accepted the written
literal, so the checked entry is the annotated pin"). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis
open Strata.Util (HMap HMaps)

/-! ## The written support-block targets -/

/-- The shipped `$__heap.Alloc.mark`:
    `function $__heap.Alloc.mark(a : $__heapAlloc, r : Ref) : $__heapAlloc :=
       $__heap.MkAlloc(update($__heapAlloc..members!(a), r, true))`. -/
def markWritten : Function :=
  { name := ⟨"$__heap.Alloc.mark", ()⟩, typeArgs := [],
    inputs := [(⟨"a", ()⟩, allocTy), (⟨"r", ()⟩, refTy)], output := allocTy,
    body := some (.app heapLoc (.op heapLoc ⟨"$__heap.MkAlloc", ()⟩ none)
      (.app heapLoc
        (.app heapLoc
          (.app heapLoc (.op heapLoc ⟨"update", ()⟩ none)
            (.app heapLoc (.op heapLoc ⟨"$__heapAlloc..members!", ()⟩ none)
              (.read heapLoc ⟨"a", ()⟩ none)))
          (.read heapLoc ⟨"r", ()⟩ none))
        (.const heapLoc (.boolConst true)))) }

/-- `$__heap.Alloc.mark` sits at position 7 of the support block. -/
theorem supportDeclsBeforeHeap_mark_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 7 ++ Decl.func markWritten .empty ::
        (supportDeclsBeforeHeap info).drop 8 := by
  rfl

/-- The shipped `$__heap.Alloc.freshFor`:
    `function $__heap.Alloc.freshFor(a : $__heapAlloc, t : Tag, r : Ref) : bool :=
       (!(r == Ref.null) && Ref.tag(r) == t) && !$__heap.Alloc.allocated(a, r)`. -/
def freshForWritten : Function :=
  { name := ⟨"$__heap.Alloc.freshFor", ()⟩, typeArgs := [],
    inputs := [(⟨"a", ()⟩, allocTy), (⟨"t", ()⟩, tagTyP), (⟨"r", ()⟩, refTy)],
    output := .bool,
    body := some (.app heapLoc
      (.app heapLoc
        (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩
          (some (.arrow .bool (.arrow .bool .bool))))
        (.app heapLoc
          (.app heapLoc
            (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩
              (some (.arrow .bool (.arrow .bool .bool))))
            (.app heapLoc
              (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
              (.eq heapLoc (.read heapLoc ⟨"r", ()⟩ none) (.op heapLoc ⟨"Ref.null", ()⟩ none))))
          (.eq heapLoc
            (.app heapLoc (.op heapLoc ⟨"Ref.tag", ()⟩ none) (.read heapLoc ⟨"r", ()⟩ none))
            (.read heapLoc ⟨"t", ()⟩ none))))
      (.app heapLoc
        (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app heapLoc
          (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
            (.read heapLoc ⟨"a", ()⟩ none))
          (.read heapLoc ⟨"r", ()⟩ none)))) }

/-- `$__heap.Alloc.freshFor` sits at position 8 of the support block. -/
theorem supportDeclsBeforeHeap_freshFor_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 8 ++ Decl.func freshForWritten .empty ::
        (supportDeclsBeforeHeap info).drop 9 := by
  rfl

/-- The shipped `$__heap.Alloc.allocatesExactly`:
    `function $__heap.Alloc.allocatesExactly(a, b : $__heapAlloc, r : Ref) : bool :=
       (!(r == Ref.null) && !allocated(a, r)) &&
       ∀ p : Ref :: allocated(b, p) == (allocated(a, p) || p == r)`. -/
def allocExactlyWritten : Function :=
  { name := ⟨"$__heap.Alloc.allocatesExactly", ()⟩, typeArgs := [],
    inputs := [(⟨"a", ()⟩, allocTy), (⟨"b", ()⟩, allocTy), (⟨"r", ()⟩, refTy)],
    output := .bool,
    body := some (.app heapLoc
      (.app heapLoc
        (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩
          (some (.arrow .bool (.arrow .bool .bool))))
        (.app heapLoc
          (.app heapLoc
            (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩
              (some (.arrow .bool (.arrow .bool .bool))))
            (.app heapLoc
              (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
              (.eq heapLoc (.read heapLoc ⟨"r", ()⟩ none) (.op heapLoc ⟨"Ref.null", ()⟩ none))))
          (.app heapLoc
            (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.app heapLoc
              (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
                (.read heapLoc ⟨"a", ()⟩ none))
              (.read heapLoc ⟨"r", ()⟩ none)))))
      (.quant heapLoc .all "p" (some refTy) (.bvar heapLoc 0)
        (.eq heapLoc
          (.app heapLoc
            (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
              (.read heapLoc ⟨"b", ()⟩ none))
            (.bvar heapLoc 0))
          (.app heapLoc
            (.app heapLoc
              (.op (default : CoreExprMetadata) ⟨"Bool.Or", ()⟩
                (some (.arrow .bool (.arrow .bool .bool))))
              (.app heapLoc
                (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
                  (.read heapLoc ⟨"a", ()⟩ none))
                (.bvar heapLoc 0)))
            (.eq heapLoc (.bvar heapLoc 0) (.read heapLoc ⟨"r", ()⟩ none)))))) }

/-- `$__heap.Alloc.allocatesExactly` sits at position 10 of the support block. -/
theorem supportDeclsBeforeHeap_allocExactly_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 10 ++ Decl.func allocExactlyWritten .empty ::
        (supportDeclsBeforeHeap info).drop 11 := by
  rfl

/-! ## The written after-heap targets -/

/-- The shipped `Heap.allocatesExactly` wrapper:
    `Heap.allocatesExactly(h0, h1 : Heap, r : Ref) : bool :=
       $__heap.Alloc.allocatesExactly(Heap..alloc!(h0), Heap..alloc!(h1), r)`. -/
def heapAllocExWritten : Function :=
  { name := ⟨"Heap.allocatesExactly", ()⟩, typeArgs := [],
    inputs := [(⟨"h0", ()⟩, heapTy), (⟨"h1", ()⟩, heapTy), (⟨"r", ()⟩, refTy)],
    output := .bool,
    body := some (.app heapLoc
      (.app heapLoc
        (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocatesExactly", ()⟩ none)
          (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none)
            (.read heapLoc ⟨"h0", ()⟩ none)))
        (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none)
          (.read heapLoc ⟨"h1", ()⟩ none)))
      (.read heapLoc ⟨"r", ()⟩ none)) }

/-- The filtered after-heap block splits at `Heap.allocatesExactly` (index 2). -/
theorem afterHeap_split2 (b : Bool) :
    (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      = supportDeclsAfterHeap.take 2
        ++ Decl.func heapAllocExWritten .empty ::
          ((supportDeclsAfterHeap.take 6).drop 3
            ++ (if b then supportDeclsAfterHeap.drop 6 else [])) := by
  cases b <;> rfl

/-- The shipped `$__heap.markHeap`:
    `$__heap.markHeap(h : Heap, r : Ref) : Heap :=
       $__heap.MkHeap($__heap.Alloc.mark(Heap..alloc!(h), r), Heap..rows!(h))`. -/
def markHeapWritten : Function :=
  { name := ⟨"$__heap.markHeap", ()⟩, typeArgs := [],
    inputs := [(⟨"h", ()⟩, heapTy), (⟨"r", ()⟩, refTy)], output := heapTy,
    body := some (.app heapLoc
      (.app heapLoc (.op heapLoc ⟨"$__heap.MkHeap", ()⟩ none)
        (.app heapLoc
          (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.mark", ()⟩ none)
            (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none)
              (.read heapLoc ⟨"h", ()⟩ none)))
          (.read heapLoc ⟨"r", ()⟩ none)))
      (.app heapLoc (.op heapLoc ⟨"Heap..rows!", ()⟩ none)
        (.read heapLoc ⟨"h", ()⟩ none))) }

/-- The filtered after-heap block splits at `$__heap.markHeap` (index 5). -/
theorem afterHeap_split5 (b : Bool) :
    (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      = supportDeclsAfterHeap.take 5
        ++ Decl.func markHeapWritten .empty ::
          (if b then supportDeclsAfterHeap.drop 6 else []) := by
  cases b <;> rfl

/-! ## The `$__heapAlloc` datatype block (support position 5) -/

/-- The single constructor of the shipped `$__heapAlloc` datatype:
    `$__heap.MkAlloc(members : Map[Ref, bool])`. -/
def allocCtor : LConstr Unit :=
  { name := ⟨"$__heap.MkAlloc", ()⟩,
    args := [(⟨"members", ()⟩, mapRBTy)],
    testerName := "$__heapAlloc..is$__heap.MkAlloc" }

/-- The shipped `$__heapAlloc` datatype. -/
def allocDt : LDatatype Unit :=
  { name := "$__heapAlloc", typeArgs := [], constrs := [allocCtor], constrs_ne := by simp }

/-- The `$__heapAlloc` mutual block (a single datatype). -/
def allocBlock : MutualDatatype Unit := [allocDt]

/-- The `$__heapAlloc` declaration. -/
def allocDataDecl : Decl := .type (.data allocBlock) .empty

/-- `$__heapAlloc` sits at position 5 of the support block. -/
theorem supportDeclsBeforeHeap_alloc_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 5 ++ allocDataDecl ::
        (supportDeclsBeforeHeap info).drop 6 := by
  rfl

/-- The prefix before position 6 sub-splits at the `$__heapAlloc` datatype. -/
theorem take6_alloc_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 6 =
      (supportDeclsBeforeHeap info).take 5 ++ allocDataDecl ::
        ((supportDeclsBeforeHeap info).take 6).drop 6 := by
  rfl

/-- The prefix before position 7 sub-splits at the `$__heapAlloc` datatype. -/
theorem take7_alloc_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 7 =
      (supportDeclsBeforeHeap info).take 5 ++ allocDataDecl ::
        ((supportDeclsBeforeHeap info).take 7).drop 6 := by
  rfl

/-- The prefix before position 10 sub-splits at the `$__heapAlloc` datatype. -/
theorem take10_alloc_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 10 =
      (supportDeclsBeforeHeap info).take 5 ++ allocDataDecl ::
        ((supportDeclsBeforeHeap info).take 10).drop 6 := by
  rfl

/-- The prefix before position 10 sub-splits at the `$__heap.Alloc.allocated`
    entry (position 6). -/
theorem take10_allocated_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 10 =
      (supportDeclsBeforeHeap info).take 6 ++ Decl.func allocatedWritten .empty ::
        ((supportDeclsBeforeHeap info).take 10).drop 7 := by
  rfl

/-- The entry list `genBlockFactory` pushes for the `$__heapAlloc` block, in
    generation order (eliminator, constructor, tester, one safe and one unsafe
    destructor). -/
def allocGenList : List (LFunc CoreLParams) :=
  elimFuncs (T := CoreLParams) allocBlock default
    ++ allocBlock.flatMap (fun d => d.constrs.map (fun c => constrFunc (T := CoreLParams) c d))
    ++ allocBlock.flatMap (fun d => d.constrs.map
        (fun c => testerFunc (T := CoreLParams) allocBlock d c default))
    ++ allocBlock.flatMap (fun d => d.constrs.flatMap
        (fun c => destructorFuncs (T := CoreLParams) d c))
    ++ allocBlock.flatMap (fun d => d.constrs.flatMap
        (fun c => unsafeDestructorFuncs (T := CoreLParams) d c))

/-- `genBlockFactory` on the `$__heapAlloc` block is `tryAddAll` of the
    generated entry list (definitional). -/
theorem genBlockFactory_allocBlock_eq {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) allocBlock = .ok fgen) :
    (Lambda.FactoryG.default (T := CoreLParams)).tryAddAll allocGenList.toArray = .ok fgen := h

/-- The generated factory of the `$__heapAlloc` block holds exactly the
    generated entry list, in order. -/
theorem genBlockFactory_alloc_toList {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) allocBlock = .ok fgen) :
    fgen.toArray.toList = allocGenList := by
  have h' := genBlockFactory_allocBlock_eq h
  unfold Lambda.FactoryG.tryAddAll at h'
  rw [← Array.foldlM_toList] at h'
  have h2 := Lambda.FactoryG.toList_toArray_foldlM_tryPush _ _ _ h'
  simpa using h2

/-- The generated unsafe destructor `$__heapAlloc..members!`, projecting the
    table out of the allocation record (argument index 0). -/
def allocMembersDtor : LFunc CoreLParams :=
  Lambda.mkDestructorFunc (T := CoreLParams) allocDt allocCtor 0 ⟨"members", ()⟩ mapRBTy false

/-- The generated factory binds `$__heapAlloc..members!` to the unsafe
    destructor entry. -/
theorem genBlockFactory_alloc_members {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) allocBlock = .ok fgen) :
    fgen["$__heapAlloc..members!"]? = some allocMembersDtor := by
  rw [tryAddAll_getElem? (genBlockFactory_allocBlock_eq h), default_getElem?_none,
    Option.none_or]
  rfl

/-- The generated factory binds `$__heap.MkAlloc` to the constructor entry. -/
theorem genBlockFactory_alloc_ctor {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) allocBlock = .ok fgen) :
    fgen["$__heap.MkAlloc"]? = some (constrFunc (T := CoreLParams) allocCtor allocDt) := by
  rw [tryAddAll_getElem? (genBlockFactory_allocBlock_eq h), default_getElem?_none,
    Option.none_or]
  rfl

/-- The members destructor is the pinned `dtorFnShape`, at the generated argument
    name, the `evalIfConstr` attribute, and the generated projection evaluator. -/
theorem allocMembersDtor_shape :
    allocMembersDtor
      = dtorFnShape "$__heapAlloc..members!" ⟨"$__tvar0", ()⟩ allocTy mapRBTy
          #[.evalIfConstr 0]
          (fun _ _ => destructorConcreteEval (T := CoreLParams) allocDt allocCtor 0) := by
  rfl

/-- The members destructor's scheme is monomorphic and ground. -/
theorem allocMembersDtor_type :
    allocMembersDtor.type = .ok (.forAll [] (.arrow allocTy mapRBTy)) := by
  rfl

/-- The members evaluator projects the constructor argument out of any syntactic
    one-argument `$__heap.MkAlloc` application. -/
theorem alloc_members_selector (md : CoreExprMetadata) (oty : Option LMonoTy)
    (m₁ m₂ : CoreExprMetadata) (ann : Option LMonoTy) (arg : LExprM CoreLParams) :
    (fun (_ : CoreExprMetadata) (_ : Option LMonoTy) =>
        destructorConcreteEval (T := CoreLParams) allocDt allocCtor 0) md oty
      [.app m₁ (.op m₂ ⟨"$__heap.MkAlloc", ()⟩ ann) arg] = some arg := by
  rfl

/-- The `$__heapAlloc` constructor's scheme is monomorphic and ground. -/
theorem allocCtorFn_type :
    (constrFunc (T := CoreLParams) allocCtor allocDt).type
      = .ok (.forAll [] (.arrow mapRBTy allocTy)) := by
  rfl

/-! ## The Heap block's constructor and second destructor -/

/-- The generated factory binds `$__heap.MkHeap` to the constructor entry. -/
theorem genBlockFactory_heap_ctor {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) heapBlock = .ok fgen) :
    fgen["$__heap.MkHeap"]? = some (constrFunc (T := CoreLParams) heapCtor heapDt) := by
  rw [tryAddAll_getElem? (genBlockFactory_heap_eq h), default_getElem?_none, Option.none_or]
  rfl

/-- The generated factory of the `Heap` block holds exactly the generated entry
    list, in order. -/
theorem genBlockFactory_heap_toList {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) heapBlock = .ok fgen) :
    fgen.toArray.toList = heapGenList := by
  have h' := genBlockFactory_heap_eq h
  unfold Lambda.FactoryG.tryAddAll at h'
  rw [← Array.foldlM_toList] at h'
  have h2 := Lambda.FactoryG.toList_toArray_foldlM_tryPush _ _ _ h'
  simpa using h2

/-- The `Heap` constructor's scheme is monomorphic and ground. -/
theorem heapCtorFn_type :
    (constrFunc (T := CoreLParams) heapCtor heapDt).type
      = .ok (.forAll [] (.arrow allocTy (.arrow rowMapTy heapTy))) := by
  rfl

/-- The `Heap..alloc!` entry is the pinned `dtorFnShape`. -/
theorem heapAllocDtor_shape :
    heapAllocDtor
      = dtorFnShape "Heap..alloc!" ⟨"$__tvar0", ()⟩ heapTy allocTy
          #[.evalIfConstr 0]
          (fun _ _ => destructorConcreteEval (T := CoreLParams) heapDt heapCtor 0) := by
  rfl

/-- The alloc selector projects the FIRST argument out of any syntactic
    two-argument `$__heap.MkHeap` application. -/
theorem heap_alloc_selector (md : CoreExprMetadata) (oty : Option LMonoTy)
    (m₁ m₂ m₃ : CoreExprMetadata) (ann : Option LMonoTy)
    (arg₁ arg₂ : LExprM CoreLParams) :
    (fun (_ : CoreExprMetadata) (_ : Option LMonoTy) =>
        destructorConcreteEval (T := CoreLParams) heapDt heapCtor 0) md oty
      [.app m₁ (.app m₂ (.op m₃ ⟨"$__heap.MkHeap", ()⟩ ann) arg₁) arg₂] = some arg₁ := by
  rfl

/-! ## Reconstructing the checked `$__heapAlloc` block -/

/-- A checked declaration related to the written `$__heapAlloc` block at no
    aliases is the written block itself, metadata included. -/
theorem allocData_of_rel {d' : Decl}
    (h : DeclAnnotRel [] allocDataDecl d') :
    d' = allocDataDecl := by
  obtain ⟨herase, hm⟩ := h
  cases d' with
  | type t' md' =>
    cases t' with
    | con tc => exact hm.elim
    | syn ts => exact hm.elim
    | data ds' =>
      have herase' : Decl.type (TypeDecl.eraseAnnots (.data ds')) md'
          = Decl.type (TypeDecl.eraseAnnots (.data allocBlock)) .empty := herase
      injection herase' with h1 hmd
      subst hmd
      have h1' : TypeDecl.data (ds'.map LDatatype.eraseAnnots)
          = TypeDecl.data (allocBlock.map LDatatype.eraseAnnots) := h1
      injection h1' with h1''
      cases ds' with
      | nil =>
        rw [show allocBlock.map LDatatype.eraseAnnots = [LDatatype.eraseAnnots allocDt]
          from rfl] at h1''
        exact absurd h1'' (by simp)
      | cons d₁ rest =>
        rw [List.map_cons,
          show allocBlock.map LDatatype.eraseAnnots = [LDatatype.eraseAnnots allocDt]
            from rfl] at h1''
        obtain ⟨hdd, hrest⟩ := List.cons.injEq .. |>.mp h1''
        obtain rfl : rest = [] := List.map_eq_nil_iff.mp hrest
        obtain ⟨nm₁, ta₁, cs₁, ne₁⟩ := d₁
        have hnm : nm₁ = allocDt.name := by
          have h := congrArg (fun (x : LDatatype Unit) => x.name) hdd
          exact h
        have hta : ta₁ = allocDt.typeArgs := by
          have h := congrArg (fun (x : LDatatype Unit) => x.typeArgs) hdd
          exact h
        have hcs : cs₁.map (fun c => { c with
              args := c.args.map (fun (p : CoreIdent × LMonoTy) => (p.1, LMonoTy.erased)) })
            = [{ name := ⟨"$__heap.MkAlloc", ()⟩,
                 args := [(⟨"members", ()⟩, LMonoTy.erased)],
                 testerName := "$__heapAlloc..is$__heap.MkAlloc" }] := by
          have h := congrArg (fun (x : LDatatype Unit) => x.constrs) hdd
          exact h
        cases cs₁ with
        | nil => simp at hcs
        | cons c₁ crest =>
          rw [List.map_cons] at hcs
          obtain ⟨hce, hcrest⟩ := List.cons.injEq .. |>.mp hcs
          obtain rfl : crest = [] := List.map_eq_nil_iff.mp hcrest
          obtain ⟨cn₁, ca₁, ct₁⟩ := c₁
          have hcn : cn₁ = ⟨"$__heap.MkAlloc", ()⟩ := by
            have h := congrArg (fun (x : LConstr Unit) => x.name) hce
            exact h
          have hct : ct₁ = "$__heapAlloc..is$__heap.MkAlloc" := by
            have h := congrArg (fun (x : LConstr Unit) => x.testerName) hce
            exact h
          have hca : ca₁.map (fun (p : CoreIdent × LMonoTy) => (p.1, LMonoTy.erased))
              = [(⟨"members", ()⟩, LMonoTy.erased)] := by
            have h := congrArg (fun (x : LConstr Unit) => x.args) hce
            exact h
          cases ca₁ with
          | nil => simp at hca
          | cons p prest =>
            obtain ⟨pn, pt⟩ := p
            rw [List.map_cons] at hca
            obtain ⟨hpe, hprest⟩ := List.cons.injEq .. |>.mp hca
            obtain rfl : prest = [] := List.map_eq_nil_iff.mp hprest
            have hpn : pn = ⟨"members", ()⟩ := by
              have h := congrArg Prod.fst hpe
              exact h
            have hafMRB : LMonoTy.aliasFree [] mapRBTy :=
              aliasFree_mapRefBool (aliases := []) (by intro a ha; simp at ha)
                (by intro a ha; simp at ha)
            have hres : resolveTy [] mapRBTy = mapRBTy := resolveTy_eq_self hafMRB
            have hm' : [pt] = (TypeDecl.constrTys allocBlock).map (resolveTy []) := hm
            rw [show (TypeDecl.constrTys allocBlock).map (resolveTy [])
                = [resolveTy [] mapRBTy] from rfl,
              hres] at hm'
            have hpt : pt = mapRBTy := (List.cons.injEq .. |>.mp hm').1
            have hctor : (⟨cn₁, [(pn, pt)], ct₁⟩ : LConstr Unit) = allocCtor := by
              apply lconstr_ext
              · exact hcn
              · rw [hpn, hpt]; rfl
              · exact hct
            have hdt : (⟨nm₁, ta₁, [⟨cn₁, [(pn, pt)], ct₁⟩], ne₁⟩ : LDatatype Unit)
                = allocDt := by
              apply ldatatype_ext
              · exact hnm
              · exact hta
              · rw [hctor]; rfl
            show _ = Decl.type (.data allocBlock) .empty
            rw [show (allocBlock : List (LDatatype Unit)) = [allocDt] from rfl, ← hdt]
  | ax a md₂ => exact hm.elim
  | «lemma» l md₂ => exact hm.elim
  | distinct n es md₂ => exact hm.elim
  | proc p md₂ => exact hm.elim
  | func f md₂ => exact hm.elim
  | recFuncBlock fs md₂ => exact hm.elim

/-! ## Walk-context bindings -/

/-- The `$__heapAlloc` constructor and members-destructor entries of the walk's
    context, at any point after the datatype block of the support prefix. -/
theorem checked_prefix_allocBlock {P' : Program} {info : HeapInfo}
    {ds mid pre' : List Decl} {C₁ : LContext CoreLParams}
    (hsplit : ds = (supportDeclsBeforeHeap info).take 5 ++ allocDataDecl :: mid)
    (hrel : DeclsAnnotRel [] ds pre')
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁) :
    C₁.functions["$__heapAlloc..members!"]? = some allocMembersDtor ∧
    C₁.functions["$__heap.MkAlloc"]?
      = some (constrFunc (T := CoreLParams) allocCtor allocDt) := by
  rw [hsplit] at hrel
  obtain ⟨pre₂', dx', post₂', rfl, hrel5, hdx, hpost₂⟩ := DeclsAnnotRel_split hrel
  have hnosyn5 : ∀ d ∈ (supportDeclsBeforeHeap info).take 5, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have hal5 : aliasesAfterDecls pre₂' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hrel5 hnosyn5)
  rw [hal5] at hdx
  obtain rfl : dx' = allocDataDecl := allocData_of_rel hdx
  obtain ⟨Ca, Cb, hpre₂WT, hdxWT, hpost₂WT⟩ := DeclsWellTyped_split hWT
  have hadd := DeclWellTyped_data_inv hdxWT
  obtain ⟨-, ds2, fgen, fs2, ks2, -, hfgen, -, -, -⟩ :=
    Lambda.LContext.addMutualBlock_ok_eq _ _ _ hadd
  exact ⟨DeclsWellTyped_getElem?_preserved hpost₂WT
      (addMutualBlock_getElem?_new hadd hfgen (genBlockFactory_alloc_members hfgen)),
    DeclsWellTyped_getElem?_preserved hpost₂WT
      (addMutualBlock_getElem?_new hadd hfgen (genBlockFactory_alloc_ctor hfgen))⟩

/-- The `$__heap.MkHeap` constructor binding at any point of the walk after the
    storage Heap record. -/
theorem checked_prefix_MkHeap {P' : Program} {ds dsA mid pre' rest : List Decl}
    {C₁ : LContext CoreLParams}
    (hsplit : ds = dsA ++ heapDataDecl :: mid)
    (hrel : DeclsAnnotRel [] ds pre')
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁)
    (hP' : P'.decls = pre' ++ rest)
    (hnodup : ∀ k, (programNamesOfKind P' k).Nodup)
    (hborne : TyconNamesBorne P') :
    C₁.functions["$__heap.MkHeap"]?
      = some (constrFunc (T := CoreLParams) heapCtor heapDt) := by
  rw [hsplit] at hrel
  obtain ⟨pre₂', dx', post₂', hpre'eq, hrelA, hdx, hpost₂⟩ := DeclsAnnotRel_split hrel
  subst hpre'eq
  obtain ⟨Ca, Cb, hpre₂WT, hdxWT, hpost₂WT⟩ := DeclsWellTyped_split hWT
  have hP'' : P'.decls = pre₂' ++ (dx' :: post₂' ++ rest) := by
    rw [hP']
    simp [List.append_assoc]
  have hfresh := aliases_fresh_of_borne hP'' hpre₂WT hnodup hborne
  obtain rfl : dx' = heapDataDecl := heapData_of_rel hdx hfresh
  have hadd := DeclWellTyped_data_inv hdxWT
  obtain ⟨-, ds2, fgen, fs2, ks2, -, hfgen, -, -, -⟩ :=
    Lambda.LContext.addMutualBlock_ok_eq _ _ _ hadd
  exact DeclsWellTyped_getElem?_preserved hpost₂WT
    (addMutualBlock_getElem?_new hadd hfgen (genBlockFactory_heap_ctor hfgen))

/-- The `$__heap.Alloc.allocated` binding of the walk's context, at any point
    after position 6 of the support prefix: the pinned entry for SOME well-typed
    boolean selector; its scheme is ground either way. -/
theorem checked_prefix_allocatedEntry {P' : Program} {info : HeapInfo}
    {ds mid pre' : List Decl} {C₁ : LContext CoreLParams}
    (hsplit : ds = (supportDeclsBeforeHeap info).take 6
      ++ Decl.func allocatedWritten .empty :: mid)
    (hrel : DeclsAnnotRel [] ds pre')
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁) :
    ∃ sel, C₁.functions["$__heap.Alloc.allocated"]?
        = some (allocAllocatedFn sel heapLoc heapLoc (default : CoreExprMetadata)
            heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc)
      ∧ LExpr.HasTypeA (T := CoreLParams) [] sel .bool := by
  rw [hsplit] at hrel
  obtain ⟨pre₂', dx', post₂', rfl, hrel6, hdx, hpost₂⟩ := DeclsAnnotRel_split hrel
  have hnosyn6 : ∀ d ∈ (supportDeclsBeforeHeap info).take 6, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have hal6 : aliasesAfterDecls pre₂' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hrel6 hnosyn6)
  rw [hal6] at hdx
  obtain ⟨f₂', md₂', rfl, hfrel₂⟩ := DeclAnnotRel_func_inv hdx
  obtain ⟨Ca, Cb, hpre₂WT, hdxWT, hpost₂WT⟩ := DeclsWellTyped_split hWT
  obtain ⟨-, -, hfwt₂, hext₂⟩ := DeclWellTyped_func_inv hdxWT
  obtain ⟨sel, hentry₂, hselty⟩ := allocatedFn_of_rel hfrel₂ (by intro a ha; simp at ha)
    hfwt₂ (checked_prefix_boolNot hpre₂WT) (checked_prefix_boolAnd hpre₂WT)
  obtain ⟨g, hg, hgeq⟩ := hext₂.contains_new f₂'.toLFunc (List.mem_singleton.mpr rfl)
  subst hgeq
  have hname : f₂'.toLFunc.name.name = "$__heap.Alloc.allocated" := by
    rw [hentry₂]
    rfl
  rw [hname, hentry₂] at hg
  exact ⟨sel, DeclsWellTyped_getElem?_preserved hpost₂WT hg, hselty⟩

/-- The pinned `$__heap.Alloc.allocated` entry's scheme is monomorphic and
    ground, whatever the selector. -/
theorem allocAllocatedFn_type (sel : LExprM CoreLParams)
    (z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : CoreExprMetadata) :
    (allocAllocatedFn sel z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈).type
      = .ok (.forAll [] (.arrow allocTy (.arrow refTy .bool))) := by
  rfl

/-! ## The checked entries are the pins -/

/-- The checked `$__heap.Alloc.freshFor` is the pinned annotated literal. -/
theorem freshForFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases freshForWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hTagFresh : ∀ a ∈ aliases, a.name ≠ "Tag")
    (hwt : FuncWellTyped C ts₀ f')
    (hnotC : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (handC : C.functions["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func) :
    f'.toLFunc = freshForFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hafT : LMonoTy.aliasFree aliases tagTyP := by
    simp only [LMonoTy.aliasFree, LMonoTys.aliasFree, and_true]
    exact alias_find?_none hTagFresh
  have hsig : ∀ ty ∈ freshForWritten.output :: freshForWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : freshForWritten.output :: freshForWritten.inputs.values
        = [.bool, allocTy, tagTyP, refTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl | rfl
    · exact ⟨rfl, hafB⟩
    · exact ⟨rfl, hafA⟩
    · exact ⟨rfl, hafT⟩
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
          (.app heapLoc
            (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩ none)
              (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ none)
                (.eq heapLoc (.read heapLoc ⟨"r", ()⟩ none)
                  (.op heapLoc ⟨"Ref.null", ()⟩ none))))
            (.eq heapLoc
              (.app heapLoc (.op heapLoc ⟨"Ref.tag", ()⟩ none)
                (.read heapLoc ⟨"r", ()⟩ none))
              (.read heapLoc ⟨"t", ()⟩ none))))
        (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ none)
          (.app heapLoc
            (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
              (.read heapLoc ⟨"a", ()⟩ none))
            (.read heapLoc ⟨"r", ()⟩ none))) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [freshForWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, freshForWritten, Option.some.injEq] at hbody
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
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope freshForWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have hsa : (funcScopes ts₀ f').find? ⟨"a", ()⟩ = some (.forAll [] allocTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hst : (funcScopes ts₀ f').find? ⟨"t", ()⟩ = some (.forAll [] tagTyP) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hsr : (funcScopes ts₀ f').find? ⟨"r", ()⟩ = some (.forAll [] refTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hnot := op_annot_collapse hsc hnotC (.arrow .bool .bool) rfl rfl
  have hand := op_annot_collapse hsc handC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have hforced := freshForBody_annots_forced hsa hst hsr hberase hty hnot hand
    hsc.fvarsDeclared
  have hbody' : f'.body = some (freshForBody heapLoc heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc) := by
    rw [hb, hforced]
  have hf' : f' = (freshForFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc (default : CoreExprMetadata)
      heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc := by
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

/-- The checked `$__heap.Alloc.mark` is the pinned annotated literal. -/
theorem markFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases markWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hmkC : C.functions["$__heap.MkAlloc"]?
      = some (constrFunc (T := CoreLParams) allocCtor allocDt))
    (hmemC : C.functions["$__heapAlloc..members!"]? = some allocMembersDtor) :
    f'.toLFunc = markFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ markWritten.output :: markWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : markWritten.output :: markWritten.inputs.values
        = [allocTy, allocTy, refTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl
    · exact ⟨rfl, hafA⟩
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
      b.eraseTypes = .app heapLoc (.op heapLoc ⟨"$__heap.MkAlloc", ()⟩ none)
        (.app heapLoc
          (.app heapLoc
            (.app heapLoc (.op heapLoc ⟨"update", ()⟩ none)
              (.app heapLoc (.op heapLoc ⟨"$__heapAlloc..members!", ()⟩ none)
                (.read heapLoc ⟨"a", ()⟩ none)))
            (.read heapLoc ⟨"r", ()⟩ none))
          (.const heapLoc (.boolConst true))) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [markWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, markWritten, Option.some.injEq] at hbody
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
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope markWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have hsa : (funcScopes ts₀ f').find? ⟨"a", ()⟩ = some (.forAll [] allocTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hsr : (funcScopes ts₀ f').find? ⟨"r", ()⟩ = some (.forAll [] refTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hmk := op_annot_collapse hsc hmkC (.arrow mapRBTy allocTy) allocCtorFn_type rfl
  have hmem := op_annot_collapse hsc hmemC (.arrow allocTy mapRBTy) allocMembersDtor_type rfl
  have hforced := markBody_annots_forced hsa hsr hberase hty hmk hmem hsc.fvarsDeclared
  have hbody' : f'.body = some (markBody heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc) := by
    rw [hb, hforced]
  have hf' : f' = (markFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc).toFunc := by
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

/-- The checked `$__heap.Alloc.allocated` is the FULLY pinned annotated literal
    (table read included). -/
theorem allocatedFullFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases allocatedWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hnotC : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (handC : C.functions["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (hmemC : C.functions["$__heapAlloc..members!"]? = some allocMembersDtor) :
    f'.toLFunc = allocatedFullFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc := by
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
  have hsa : (funcScopes ts₀ f').find? ⟨"a", ()⟩ = some (.forAll [] allocTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hsr : (funcScopes ts₀ f').find? ⟨"r", ()⟩ = some (.forAll [] refTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hnot := op_annot_collapse hsc hnotC (.arrow .bool .bool) rfl rfl
  have hand := op_annot_collapse hsc handC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have hmem := op_annot_collapse hsc hmemC (.arrow allocTy mapRBTy) allocMembersDtor_type rfl
  have hforced := allocatedFullBody_annots_forced hsa hsr hberase hty hnot hand hmem
    hsc.fvarsDeclared
  have hbody' : f'.body = some (allocatedFullBody heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
    rw [hb, hforced]
  have hf' : f' = (allocatedFullFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc).toFunc := by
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

/-- The checked `$__heap.Alloc.allocatesExactly` is the pinned annotated
    literal. -/
theorem allocExactlyFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases allocExactlyWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hnotC : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (handC : C.functions["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (horC : C.functions["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func)
    {sel : LExprM CoreLParams} {y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ : CoreExprMetadata}
    (hallocC : C.functions["$__heap.Alloc.allocated"]?
      = some (allocAllocatedFn sel y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈)) :
    f'.toLFunc = allocExactlyFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc heapLoc
      heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ allocExactlyWritten.output :: allocExactlyWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : allocExactlyWritten.output :: allocExactlyWritten.inputs.values
        = [.bool, allocTy, allocTy, refTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl | rfl
    · exact ⟨rfl, hafB⟩
    · exact ⟨rfl, hafA⟩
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
          (.app heapLoc
            (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩ none)
              (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ none)
                (.eq heapLoc (.read heapLoc ⟨"r", ()⟩ none)
                  (.op heapLoc ⟨"Ref.null", ()⟩ none))))
            (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ none)
              (.app heapLoc
                (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
                  (.read heapLoc ⟨"a", ()⟩ none))
                (.read heapLoc ⟨"r", ()⟩ none)))))
        (.quant heapLoc .all "p" none (.bvar heapLoc 0)
          (.eq heapLoc
            (.app heapLoc
              (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
                (.read heapLoc ⟨"b", ()⟩ none))
              (.bvar heapLoc 0))
            (.app heapLoc
              (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Or", ()⟩ none)
                (.app heapLoc
                  (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
                    (.read heapLoc ⟨"a", ()⟩ none))
                  (.bvar heapLoc 0)))
              (.eq heapLoc (.bvar heapLoc 0) (.read heapLoc ⟨"r", ()⟩ none))))) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [allocExactlyWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, allocExactlyWritten, Option.some.injEq] at hbody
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
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope allocExactlyWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have hsa : (funcScopes ts₀ f').find? ⟨"a", ()⟩ = some (.forAll [] allocTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hsb : (funcScopes ts₀ f').find? ⟨"b", ()⟩ = some (.forAll [] allocTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hsr : (funcScopes ts₀ f').find? ⟨"r", ()⟩ = some (.forAll [] refTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hnot := op_annot_collapse hsc hnotC (.arrow .bool .bool) rfl rfl
  have hand := op_annot_collapse hsc handC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have hor := op_annot_collapse hsc horC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have halloc := op_annot_collapse hsc hallocC (.arrow allocTy (.arrow refTy .bool))
    (allocAllocatedFn_type sel y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈) rfl
  have hforced := allocExactlyBody_annots_forced hsa hsb hsr hberase hty hnot hand hor halloc
    hsc.fvarsDeclared
  have hbody' : f'.body = some (allocExactlyBody heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc) := by
    rw [hb, hforced]
  have hf' : f' = (allocExactlyFn heapLoc heapLoc (default : CoreExprMetadata) heapLoc
      heapLoc (default : CoreExprMetadata) heapLoc (default : CoreExprMetadata) heapLoc
      heapLoc heapLoc heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc (default : CoreExprMetadata) heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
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

/-- The checked `$__heap.markHeap` is the pinned annotated literal. -/
theorem markHeapFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases markHeapWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hmkhC : C.functions["$__heap.MkHeap"]?
      = some (constrFunc (T := CoreLParams) heapCtor heapDt))
    (haldC : C.functions["Heap..alloc!"]? = some heapAllocDtor) :
    f'.toLFunc = markHeapFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ markHeapWritten.output :: markHeapWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : markHeapWritten.output :: markHeapWritten.inputs.values
        = [heapTy, heapTy, refTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl
    · exact ⟨rfl, hafH⟩
    · exact ⟨rfl, hafH⟩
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
        (.app heapLoc (.op heapLoc ⟨"$__heap.MkHeap", ()⟩ none)
          (.app heapLoc
            (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.mark", ()⟩ none)
              (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none)
                (.read heapLoc ⟨"h", ()⟩ none)))
            (.read heapLoc ⟨"r", ()⟩ none)))
        (.app heapLoc (.op heapLoc ⟨"Heap..rows!", ()⟩ none)
          (.read heapLoc ⟨"h", ()⟩ none)) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [markHeapWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, markHeapWritten, Option.some.injEq] at hbody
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
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope markHeapWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have hsh : (funcScopes ts₀ f').find? ⟨"h", ()⟩ = some (.forAll [] heapTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hsr : (funcScopes ts₀ f').find? ⟨"r", ()⟩ = some (.forAll [] refTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hmkh := op_annot_collapse hsc hmkhC (.arrow allocTy (.arrow rowMapTy heapTy))
    heapCtorFn_type rfl
  have hald := op_annot_collapse hsc haldC (.arrow heapTy allocTy) heapAllocDtor_type rfl
  have hforced := markHeapBody_annots_forced hsh hsr hberase hty hmkh hald hsc.fvarsDeclared
  have hbody' : f'.body = some (markHeapBody heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
    rw [hb, hforced]
  have hf' : f' = (markHeapFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc := by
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

/-- The checked `Heap.allocatesExactly` is the pinned 3-ary wrapper. -/
theorem heapAllocExFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases heapAllocExWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hsel : C.functions["Heap..alloc!"]? = some heapAllocDtor) :
    f'.toLFunc = wrap3Fn "Heap.allocatesExactly" "$__heap.Alloc.allocatesExactly"
      "Heap..alloc!" ⟨"h0", ()⟩ ⟨"h1", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ heapAllocExWritten.output :: heapAllocExWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : heapAllocExWritten.output :: heapAllocExWritten.inputs.values
        = [.bool, heapTy, heapTy, refTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl | rfl
    · exact ⟨rfl, hafB⟩
    · exact ⟨rfl, hafH⟩
    · exact ⟨rfl, hafH⟩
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
        (.app heapLoc
          (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocatesExactly", ()⟩ none)
            (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none)
              (.read heapLoc ⟨"h0", ()⟩ none)))
          (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none)
            (.read heapLoc ⟨"h1", ()⟩ none)))
        (.read heapLoc ⟨"r", ()⟩ none) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [heapAllocExWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, heapAllocExWritten, Option.some.injEq] at hbody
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
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope heapAllocExWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have hsr : (funcScopes ts₀ f').find? ⟨"r", ()⟩ = some (.forAll [] refTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hs := op_annot_collapse hsc hsel (.arrow heapTy allocTy) heapAllocDtor_type rfl
  have hforced := wrap3Body_annots_forced hsr hberase hty hs hsc.fvarsDeclared
  have hbody' : f'.body = some (.app heapLoc
      (.app heapLoc
        (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocatesExactly", ()⟩
          (some (.arrow allocTy (.arrow allocTy (.arrow refTy .bool)))))
          (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
            (.read heapLoc ⟨"h0", ()⟩ (some heapTy))))
        (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
          (.read heapLoc ⟨"h1", ()⟩ (some heapTy))))
      (.read heapLoc ⟨"r", ()⟩ (some refTy))) := by
    rw [hb, hforced]
    rfl
  have hf' : f' = (wrap3Fn "Heap.allocatesExactly" "$__heap.Alloc.allocatesExactly"
      "Heap..alloc!" ⟨"h0", ()⟩ ⟨"h1", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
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

end Core.Heap.Proofs.DirectLaws
