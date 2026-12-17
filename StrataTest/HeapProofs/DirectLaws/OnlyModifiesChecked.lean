/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Core.ConcreteHeapSupport
import all Strata.Languages.Core.ConcreteHeap
import all Strata.Languages.Core.DDMTransform.Translate
import all StrataDDM.AST.Datatype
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
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.Languages.Core.InstWellFormedSemanticsEval
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.TypeFactoryProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.IntBoolFactory
import all StrataTest.HeapProofs.DirectLaws.Pins
import all StrataTest.HeapProofs.DirectLaws.OnlyModifies
import all StrataTest.HeapProofs.DirectLaws.OnlyModifiesLaws
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedRigidity
import all StrataTest.HeapProofs.DirectLaws.CheckedWalk
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAllocTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedLocsOps
import all StrataTest.HeapProofs.DirectLaws.CheckedAfterHeap
import all StrataTest.HeapProofs.DirectLaws.ExtensionalChecked

/-! # Direct heap laws: the `Heap.onlyModifies` trio, layer 2

Discharge `HeapOnlyModifiesFacts` for the runtime factory of the checked
program: the generated `Heap.onlyModifies` (the LAST element of the written
storage block) and the generated `Locs.subset` (support position 21) are the
layer-1 literals, so the three framing laws hold under every consistent
interpretation of the verifier's factory.

Three mechanisms are specific to these positions.

**Quantifier rigidity.** The generated bodies are quantified. Erasure forces a
quantifier's structure and metadata but neither its binder type nor its trigger
annotations (`eraseTypes_eq_quant`); the binder type is recovered from the
typing derivation (`HasTypeA.quant_inv_opt`) and then pinned by the body's
collapsed operator spines, while the trigger stays an existential with its
typing witness — exactly the shape of the layer-1 facts bundle.

**The `select` scheme instance.** The generated bodies read tables through the
polymorphic built-in `select`. Its annotations cannot collapse to a ground
scheme; instead every occurrence is an instance `Map k v → k → v` of its scheme
(`select_annot_instance`), which ties the key/value sorts of each read to its
table argument. For the named conjuncts the table is `Heap..rows!`'s output
(collapsed at the storage Heap record's destructor scheme), which grounds the
instance at `Map Ref $__heapRow`; for the residual conjunct the table is the
row's residual slot, whose sorts the checked program may rename through client
aliases — they stay existential, as the layer-1 bundle expects.

**The schema fold.** The generated body conjoins one forced conjunct per
declared field plus the residual, as a left `Bool.And` fold. The forcing walks
the fold by reverse induction on the written conjunct list, producing the
descriptor list with its trigger witnesses pointwise. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis
open Strata.Util (HMap HMaps)

/-! ## Quantifier erasure inversion -/

/-- Erasure inversion at a quantifier: the binder annotation is erased, so it
    stays existential; the trigger and body erase pointwise. -/
private theorem eraseTypes_eq_quant {b : LExprM CoreLParams} {m} {k} {n}
    {tr body : LExprM CoreLParams}
    (h : b.eraseTypes = .quant m k n none tr body) :
    ∃ oty tr' body', b = .quant m k n oty tr' body' ∧ tr'.eraseTypes = tr ∧
      body'.eraseTypes = body := by
  cases b <;>
    first
    | rw [er_const] at h | rw [er_op] at h | rw [er_read] at h
    | rw [er_bvar] at h | rw [er_abs] at h | rw [er_quant] at h
    | rw [er_app] at h | rw [er_ite] at h | rw [er_eq] at h
  all_goals simp only [LExpr.quant.injEq, reduceCtorEq] at h
  next oty tr' body' =>
    obtain ⟨rfl, rfl, rfl, -, htr, hbody⟩ := h
    exact ⟨oty, tr', body', rfl, htr, hbody⟩

/-! ## The written targets -/

/-- The `Locs.mem(x, o, k)` application of the written `Locs.subset` body, at
    de Bruijn depth 2 (`o ↦ bvar 1`, `k ↦ bvar 0`). -/
def subsetMemW (x : String) : Expression.Expr :=
  .app heapLoc
    (.app heapLoc
      (.app heapLoc (.op heapLoc ⟨"Locs.mem", ()⟩ none) (.read heapLoc ⟨x, ()⟩ none))
      (.bvar heapLoc 1))
    (.bvar heapLoc 0)

/-- The shipped `Locs.subset` (support position 21):
    `function Locs.subset(A : Locs, B : Locs) : bool :=
       ∀ o : Ref. ∀ k : FieldId {Locs.mem(A,o,k)}.
         Bool.Implies(Locs.mem(A,o,k), Locs.mem(B,o,k))`,
    operators unannotated except the factory-built `Bool.Implies` and trigger
    ops, ordinary metadata the synthesized heap location. -/
def subsetWritten : Function :=
  { name := ⟨"Locs.subset", ()⟩, typeArgs := [],
    inputs := [(⟨"A", ()⟩, locsTy), (⟨"B", ()⟩, locsTy)], output := .bool,
    body := some (.quant heapLoc .all "o" (some refTy) (.bvar heapLoc 0)
      (.quant heapLoc .all "k" (some fieldIdTy) (mkTriggerExpr [[subsetMemW "A"]])
        (.app heapLoc
          (.app heapLoc
            (.op (default : CoreExprMetadata) ⟨"Bool.Implies", ()⟩
              (some (.arrow .bool (.arrow .bool .bool))))
            (subsetMemW "A"))
          (subsetMemW "B")))) }

/-- `Locs.subset` sits at position 21 of the support block. -/
theorem supportDeclsBeforeHeap_subset_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 21 ++ Decl.func subsetWritten .empty ::
        (supportDeclsBeforeHeap info).drop 22 := by
  rfl

/-- The prefix before position 21 sub-splits at `Locs.mem` (position 15). -/
theorem take21_mem_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 21 =
      (supportDeclsBeforeHeap info).take 15 ++ Decl.func memWritten .empty ::
        ((supportDeclsBeforeHeap info).take 21).drop 16 := by
  rfl

/-- The written named conjunct of the field at slot index `i`. -/
def omConjW (i : Nat) (f : FieldInfo) : Expression.Expr :=
  LExpr.allTr heapLoc "o" (some refTy)
    (mkTriggerExpr
      [[Core.Heap.Concrete.slot (slotName i)
          (rowAt (varE "after") (LExpr.bvar heapLoc 0))]])
    (anyOf
      [mkCall "Locs.mem" [varE "mask", LExpr.bvar heapLoc 0, fieldKey f],
       .eq heapLoc
         (Core.Heap.Concrete.slot (slotName i)
           (rowAt (varE "before") (LExpr.bvar heapLoc 0)))
         (Core.Heap.Concrete.slot (slotName i)
           (rowAt (varE "after") (LExpr.bvar heapLoc 0)))])

/-- The written residual conjunct. -/
def omResidualW : Expression.Expr :=
  LExpr.all heapLoc "o" (some refTy) <|
    LExpr.allTr heapLoc "k" (some residualFieldIdTy)
      (mkTriggerExpr
        [[mkCall "select"
            [Core.Heap.Concrete.slot residualSlot
              (rowAt (varE "after") (LExpr.bvar heapLoc 1)),
             LExpr.bvar heapLoc 0]]])
      (anyOf
        [mkCall "Locs.mem"
           [varE "mask", LExpr.bvar heapLoc 1,
            residualFieldId (LExpr.bvar heapLoc 0)],
         .eq heapLoc
           (mkCall "select"
             [Core.Heap.Concrete.slot residualSlot
               (rowAt (varE "before") (LExpr.bvar heapLoc 1)),
              LExpr.bvar heapLoc 0])
           (mkCall "select"
             [Core.Heap.Concrete.slot residualSlot
               (rowAt (varE "after") (LExpr.bvar heapLoc 1)),
              LExpr.bvar heapLoc 0])])

/-- The written `Heap.onlyModifies` body, exactly as the generator's
    `onlyModifies` builds it (its `let`s inlined). -/
def omWrittenBody (fields : List FieldInfo) : Expression.Expr :=
  anyOf
    [.eq heapLoc (Core.Heap.Concrete.rows (varE "before")) (Core.Heap.Concrete.rows (varE "after")),
     allOf (fields.mapIdx omConjW ++ [omResidualW])]

/-- The written `Heap.onlyModifies` function (the generator's `defined`). -/
def omWrittenFn (fields : List FieldInfo) : Function :=
  { name := ⟨Op.onlyModifies.name, ()⟩, typeArgs := [],
    inputs := [(⟨"before", ()⟩, heapTy), (⟨"after", ()⟩, heapTy), (⟨"mask", ()⟩, locsTy)],
    output := .bool,
    body := some (omWrittenBody fields), attr := #[.inline] }

/-- The generator's framing declaration is the written literal. -/
theorem onlyModifies_eq (fields : List FieldInfo) :
    Core.Heap.Concrete.onlyModifies fields = Decl.func (omWrittenFn fields) .empty := by
  rfl

/-- The storage block is its leading types-and-accessors prefix followed by the
    framing predicate (its LAST element). -/
theorem storage_om_split (fields : List FieldInfo) :
    storageDecls fields
      = (storageTypes fields ++ (fields.mapIdx (fieldAccessors fields)).flatten)
          ++ [Decl.func (omWrittenFn fields) .empty] := by
  rw [← onlyModifies_eq]
  show storageTypes fields ++ ((fields.mapIdx (fieldAccessors fields)).flatten
      ++ [Core.Heap.Concrete.onlyModifies fields]) = _
  rw [List.append_assoc]

/-! ## Context facts at the walk -/

/-- Core's built-in `Bool.Implies` binding survives any typed walk from
    `initTyContext`. -/
theorem checked_prefix_boolImplies {P' : Program} {pre' : List Decl}
    {C₁ : LContext CoreLParams}
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁) :
    C₁.functions["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func :=
  DeclsWellTyped_getElem?_preserved hWT coreFactory_boolImplies

/-- The pinned `Locs.mem` entry's scheme is monomorphic and ground. -/
theorem memFn_type :
    (memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).type
      = .ok (.forAll [] (.arrow locsTy bitsTy)) := by
  rfl

/-- The `Locs.mem` entry of the walk's context, at any point after the support
    block's `Locs.mem` (position 15): split the related prefix there, pin the
    checked entry, and transport it down the rest of the walk. -/
theorem checked_prefix_locsMem {P' : Program} {ds mid pre' : List Decl}
    {C₁ : LContext CoreLParams} {info : HeapInfo}
    (hsplit : ds = (supportDeclsBeforeHeap info).take 15
        ++ Decl.func memWritten .empty :: mid)
    (hrel : DeclsAnnotRel [] ds pre')
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁) :
    C₁.functions["Locs.mem"]?
      = some (memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  rw [hsplit] at hrel
  obtain ⟨pre₂', dx', post₂', rfl, hrel15, hdx, hpost₂⟩ := DeclsAnnotRel_split hrel
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 15, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre₂' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hrel15 hnosyn)
  rw [haliases] at hdx
  obtain ⟨f₀, md₀, rfl, hfrel₀⟩ := DeclAnnotRel_func_inv hdx
  obtain ⟨Ca, Cb, hpreWTa, hdWT, hpostWTb⟩ := DeclsWellTyped_split hWT
  obtain ⟨-, -, hfwt₀, hext₀⟩ := DeclWellTyped_func_inv hdWT
  have hentry : f₀.toLFunc = memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc :=
    memFn_of_rel hfrel₀ (by intro a ha; simp at ha) hfwt₀
  obtain ⟨g, hg, rfl⟩ := hext₀.contains_new _ (List.mem_singleton_self _)
  rw [hentry] at hg
  exact DeclsWellTyped_getElem?_preserved hpostWTb hg

/-- The generated unsafe destructor `Heap..rows!`, projecting the rows table out
    of the Heap record (argument index 1). -/
def heapRowsDtor : LFunc CoreLParams :=
  Lambda.mkDestructorFunc (T := CoreLParams) heapDt heapCtor 1 ⟨"rows", ()⟩
    (.tcons "Map" [refTy, .tcons "$__heapRow" []]) false

/-- The generated factory binds `Heap..rows!` to the unsafe destructor entry. -/
theorem genBlockFactory_heap_rows {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) heapBlock = .ok fgen) :
    fgen["Heap..rows!"]? = some heapRowsDtor := by
  rw [tryAddAll_getElem? (genBlockFactory_heap_eq h), default_getElem?_none, Option.none_or]
  rfl

/-- The destructor's scheme is monomorphic and ground:
    `Heap → Map Ref $__heapRow`. -/
theorem heapRowsDtor_type :
    heapRowsDtor.type = .ok (.forAll [] (.arrow heapTy mapRefRowTy)) := by
  rfl

/-- The `Heap..rows!` entry of the walk's context, at any point after the
    storage Heap record (`checked_prefix_heapAlloc` with the sibling
    destructor). -/
theorem checked_prefix_heapRows {P' : Program} {ds dsA mid pre' rest : List Decl}
    {C₁ : LContext CoreLParams}
    (hsplit : ds = dsA ++ heapDataDecl :: mid)
    (hrel : DeclsAnnotRel [] ds pre')
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁)
    (hP' : P'.decls = pre' ++ rest)
    (hnodup : ∀ k, (programNamesOfKind P' k).Nodup)
    (hborne : TyconNamesBorne P') :
    C₁.functions["Heap..rows!"]? = some heapRowsDtor := by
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
    (addMutualBlock_getElem?_new hadd hfgen (genBlockFactory_heap_rows hfgen))

/-- `select` resolves in the concrete `Core.Factory` to the polymorphic map
    selection function. -/
theorem coreFactory_select :
    (Core.Factory)["select"]? = some (Core.mapSelectFunc).func :=
  coreFactory_get?_of_mem (wf := Core.mapSelectFunc) (by
    refine Array.mem_map.mpr ⟨Core.mapSelectFunc, ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- Core's built-in `select` binding survives any typed walk from
    `initTyContext`. -/
theorem checked_prefix_select {P' : Program} {pre' : List Decl}
    {C₁ : LContext CoreLParams}
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁) :
    C₁.functions["select"]? = some (Core.mapSelectFunc).func :=
  DeclsWellTyped_getElem?_preserved hWT coreFactory_select

/-- `select`'s scheme: `∀ k v. Map k v → k → v`. -/
theorem mapSelectFunc_type :
    (Core.mapSelectFunc).func.type
      = .ok (.forAll ["k", "v"]
          (.arrow (.tcons "Map" [.ftvar "k", .ftvar "v"])
            (.arrow (.ftvar "k") (.ftvar "v")))) := by
  rfl

/-- Every `select` annotation of a scope-consistent body is an instance
    `Map k v → k → v` of its scheme: the key sort of the read is the key sort of
    the table, and the result sort its value sort. -/
theorem select_annot_instance {C : LContext CoreLParams} {ts₂ : TypeScopes}
    {b : LExprM CoreLParams} (hsc : ScopesAnnotAgree C ts₂ b)
    (hget : C.functions["select"]? = some (Core.mapSelectFunc).func) :
    ∀ ty, (⟨"select", ()⟩, ty) ∈ LExpr.opAnnots b →
      ∃ kv vv, ty = .arrow (.tcons "Map" [kv, vv]) (.arrow kv vv) := by
  intro ty hty'
  obtain ⟨f, xs, body, hf, htyf, τ, hsub⟩ := hsc.opsInstantiate _ ty hty'
  have hf2 : C.functions["select"]? = some f := hf
  obtain rfl : f = (Core.mapSelectFunc).func := (Option.some.inj (hget.symm.trans hf2)).symm
  rw [mapSelectFunc_type] at htyf
  injection htyf with hforall
  injection hforall with hxs hbody
  rw [← hbody] at hsub
  refine ⟨LMonoTy.subst τ (.ftvar "k"), LMonoTy.subst τ (.ftvar "v"), ?_⟩
  rw [hsub]
  simp only [LMonoTy.arrow, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, List.map]

/-- Core's built-in `Bool.Or` survives into every runtime factory over
    `Core.Factory`: this discharges `HeapOnlyModifiesFacts.or_get` for every
    prefix. -/
theorem runtimeFactoryOf_boolOr (ds : List Decl) :
    (runtimeFactoryOf Core.Factory ds)["Bool.Or"]?
      = some (Lambda.boolOrFunc (T := CoreLParams)).func :=
  foldl_addToRuntimeFactory_preserved ds coreFactory_boolOr

/-! ## Forcing the generated `Locs.subset` -/

/-- Rigidity of the checked `Locs.subset` body: erasure forces the structure,
    the typing derivation recovers the binder types, and the `Locs.mem` scheme
    collapse grounds them at `Ref` and `FieldId`. The inner trigger survives as
    an existential with its typing witness. -/
private theorem subsetBody_annots_forced {b tE : LExprM CoreLParams}
    (herase : b.eraseTypes = .quant heapLoc .all "o" none (.bvar heapLoc 0)
      (.quant heapLoc .all "k" none tE
        (.app heapLoc
          (.app heapLoc
            (.op (default : CoreExprMetadata) ⟨"Bool.Implies", ()⟩ none)
            (subsetMemW "A"))
          (subsetMemW "B"))))
    (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] b .bool)
    (himp : ∀ ty, (⟨"Bool.Implies", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hmem : ∀ ty, (⟨"Locs.mem", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow locsTy bitsTy) :
    ∃ tr, b = subsetBodyE heapLoc (default : CoreExprMetadata) tr ∧
      ∃ τ, LExpr.HasTypeA [fieldIdTy, refTy] tr τ := by
  obtain ⟨oty₁, tr₁, body₁, rfl, htr₁e, hb₁e⟩ := eraseTypes_eq_quant herase
  obtain rfl := eraseTypes_eq_bvar htr₁e
  obtain ⟨oty₂, tr₂, body₂, rfl, htr₂e, hb₂e⟩ := eraseTypes_eq_quant hb₁e
  obtain ⟨bImpA, bSubB, rfl, hImpA, hSubB⟩ := eraseTypes_eq_app hb₂e
  obtain ⟨bImpOp, bSubA, rfl, hImpOp, hSubA⟩ := eraseTypes_eq_app hImpA
  obtain ⟨aImp, rfl⟩ := eraseTypes_eq_op hImpOp
  -- the `Locs.mem(A, bvar 1, bvar 0)` spine
  obtain ⟨bA2, bAv0, rfl, hA2, hAv0⟩ := eraseTypes_eq_app hSubA
  obtain ⟨bA1, bAv1, rfl, hA1, hAv1⟩ := eraseTypes_eq_app hA2
  obtain ⟨bAop, bAf, rfl, hAop, hAf⟩ := eraseTypes_eq_app hA1
  obtain ⟨aAm, rfl⟩ := eraseTypes_eq_op hAop
  obtain ⟨aAf, rfl⟩ := eraseTypes_eq_fvar hAf
  obtain rfl := eraseTypes_eq_bvar hAv1
  obtain rfl := eraseTypes_eq_bvar hAv0
  -- the `Locs.mem(B, bvar 1, bvar 0)` spine
  obtain ⟨bB2, bBv0, rfl, hB2, hBv0⟩ := eraseTypes_eq_app hSubB
  obtain ⟨bB1, bBv1, rfl, hB1, hBv1⟩ := eraseTypes_eq_app hB2
  obtain ⟨bBop, bBf, rfl, hBop, hBf⟩ := eraseTypes_eq_app hB1
  obtain ⟨aBm, rfl⟩ := eraseTypes_eq_op hBop
  obtain ⟨aBf, rfl⟩ := eraseTypes_eq_fvar hBf
  obtain rfl := eraseTypes_eq_bvar hBv1
  obtain rfl := eraseTypes_eq_bvar hBv0
  -- binder types from the typing derivation
  obtain ⟨qty₁, τtr₁, rfl, -, -, hb₁ty⟩ := HasTypeA.quant_inv_opt hty
  obtain ⟨qty₂, τtr₂, rfl, -, htrty, hb₂ty⟩ := HasTypeA.quant_inv_opt hb₁ty
  -- the `Bool.Implies` node
  obtain ⟨atyB, hImpAty, hBty⟩ := HasTypeA.app_inv hb₂ty
  obtain ⟨atyA, hopImp, hAty⟩ := HasTypeA.app_inv hImpAty
  obtain rfl := HasTypeA.op_inv_opt hopImp
  have himp' := himp (.arrow atyA (.arrow atyB .bool)) (by simp)
  obtain ⟨rfl, rfl⟩ : atyA = LMonoTy.bool ∧ atyB = LMonoTy.bool := by
    have h := himp'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the A spine: the `Locs.mem` collapse grounds the binders
  obtain ⟨atyK, hA2ty, hbv0ty⟩ := HasTypeA.app_inv hAty
  obtain ⟨atyO, hA1ty, hbv1ty⟩ := HasTypeA.app_inv hA2ty
  obtain ⟨atyL, hopMemA, hfvAty⟩ := HasTypeA.app_inv hA1ty
  obtain rfl := HasTypeA.op_inv_opt hopMemA
  obtain rfl := HasTypeA.fvar_inv_opt hfvAty
  have hmemA := hmem (.arrow atyL (.arrow atyO (.arrow atyK .bool))) (by simp)
  obtain ⟨rfl, rfl, rfl⟩ : atyL = locsTy ∧ atyO = refTy ∧ atyK = fieldIdTy := by
    have h := hmemA
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  obtain rfl : qty₂ = fieldIdTy := by
    have h := HasTypeA.bvar_inv hbv0ty
    simpa using h
  obtain rfl : qty₁ = refTy := by
    have h := HasTypeA.bvar_inv hbv1ty
    simpa using h
  -- the B spine
  obtain ⟨atyKB, hB2ty, hbvB0ty⟩ := HasTypeA.app_inv hBty
  obtain rfl : atyKB = fieldIdTy := by
    have h := HasTypeA.bvar_inv hbvB0ty
    simpa using h.symm
  obtain ⟨atyOB, hB1ty, hbvB1ty⟩ := HasTypeA.app_inv hB2ty
  obtain rfl : atyOB = refTy := by
    have h := HasTypeA.bvar_inv hbvB1ty
    simpa using h.symm
  obtain ⟨atyLB, hopMemB, hfvBty⟩ := HasTypeA.app_inv hB1ty
  obtain rfl := HasTypeA.op_inv_opt hopMemB
  obtain rfl := HasTypeA.fvar_inv_opt hfvBty
  have hmemB := hmem (.arrow atyLB (.arrow refTy (.arrow fieldIdTy .bool)))
    (by simp)
  obtain rfl : atyLB = locsTy := by
    have h := hmemB
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  exact ⟨tr₂, rfl, τtr₂, htrty⟩

/-- A checked function related to the written `Locs.subset` and well typed over
    the default scopes, in a context binding the pinned `Locs.mem` and Core's
    `Bool.Implies`, is the generated inclusion predicate for some well-typed
    trigger. -/
theorem subsetFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases subsetWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hmemC : C.functions["Locs.mem"]?
      = some (memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc))
    (himpC : C.functions["Bool.Implies"]?
      = some (Lambda.boolImpliesFunc (T := CoreLParams)).func) :
    ∃ tr, f'.toLFunc = subsetFn heapLoc (default : CoreExprMetadata) tr ∧
      ∃ τ, LExpr.HasTypeA [fieldIdTy, refTy] tr τ := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ subsetWritten.output :: subsetWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : subsetWritten.output :: subsetWritten.inputs.values
        = [.bool, locsTy, locsTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl
    · exact ⟨rfl, hafB⟩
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
      b.eraseTypes = .quant heapLoc .all "o" none (.bvar heapLoc 0)
        (.quant heapLoc .all "k" none
          (mkTriggerExpr [[subsetMemW "A"]]).eraseTypes
          (.app heapLoc
            (.app heapLoc
              (.op (default : CoreExprMetadata) ⟨"Bool.Implies", ()⟩ none)
              (subsetMemW "A"))
            (subsetMemW "B"))) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [subsetWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, subsetWritten, Option.some.injEq] at hbody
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
        | rw [er_const (T := CoreLParams) (m := heapLoc)]
        | rw [subsetMemW])
  have hexpr := hwt.bodyTyped b hb
  rw [hout] at hexpr
  obtain ⟨hty, -, hsc⟩ := hexpr
  have himp := op_annot_collapse hsc himpC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have hmem := op_annot_collapse hsc hmemC (.arrow locsTy bitsTy) rfl rfl
  obtain ⟨tr, hforced, htrty⟩ := subsetBody_annots_forced hberase hty himp hmem
  refine ⟨tr, ?_, htrty⟩
  have hbody' : f'.body = some (subsetBodyE heapLoc (default : CoreExprMetadata) tr) := by
    rw [hb, hforced]
  have hf' : f' = (subsetFn heapLoc (default : CoreExprMetadata) tr).toFunc := by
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

/-- `Locs.subset` of the checked program's runtime factory is the generated
    inclusion predicate, for some well-typed trigger. -/
theorem subset_lookup_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    ∃ tr, (runtimeFactoryOf Core.Factory P'.decls)["Locs.subset"]?
        = some (subsetFn heapLoc (default : CoreExprMetadata) tr) ∧
      ∃ τ, LExpr.HasTypeA [fieldIdTy, refTy] tr τ := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 21
      ++ Decl.func subsetWritten .empty ::
        ((supportDeclsBeforeHeap info).drop 22 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_subset_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 21, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  have hmemC := checked_prefix_locsMem (take21_mem_split info) hpreRel hpreWT
  obtain ⟨tr, hentry, htrty⟩ := subsetFn_of_rel hfrel (by intro a ha; simp at ha) hfwt hmemC
    (checked_prefix_boolImplies hpreWT)
  refine ⟨tr, ?_, htrty⟩
  have hf' : f' = (subsetFn heapLoc (default : CoreExprMetadata) tr).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "Locs.subset" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (subsetFn heapLoc (default : CoreExprMetadata) tr).toFunc md')
    (subsetFn heapLoc (default : CoreExprMetadata) tr) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Locs.subset" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-! ## Erased shapes of the written `Heap.onlyModifies` conjuncts

The written conjuncts erase to these shapes, with the trigger slot and the
generated names (field-identity constructor, slot destructor) as parameters:
the forcing lemmas never read them, and the layer-1 descriptors carry them
existentially. -/

/-- Erased `Heap..rows!(h)`. -/
abbrev rowsWE (h : String) : LExprM CoreLParams :=
  .app heapLoc (.op heapLoc ⟨"Heap..rows!", ()⟩ none) (.read heapLoc ⟨h, ()⟩ none)

/-- Erased `rows(h)[bvar i]`. -/
abbrev rowAtWE (h : String) (i : Nat) : LExprM CoreLParams :=
  .app heapLoc (.app heapLoc (.op heapLoc ⟨"select", ()⟩ none) (rowsWE h)) (.bvar heapLoc i)

/-- Erased `slot(rows(h)[bvar 0])`. -/
abbrev cellWE (slotOp h : String) : LExprM CoreLParams :=
  .app heapLoc (.op heapLoc ⟨slotOp, ()⟩ none) (rowAtWE h 0)

/-- The erased shape of a written named conjunct. -/
abbrev conjWE (key slotOp : String) (tE : LExprM CoreLParams) : LExprM CoreLParams :=
  .quant heapLoc .all "o" none tE
    (.app heapLoc
      (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Or", ()⟩ none)
        (.app heapLoc
          (.app heapLoc
            (.app heapLoc (.op heapLoc ⟨"Locs.mem", ()⟩ none) (.read heapLoc ⟨"mask", ()⟩ none))
            (.bvar heapLoc 0))
          (.op heapLoc ⟨key, ()⟩ none)))
      (.eq heapLoc (cellWE slotOp "before") (cellWE slotOp "after")))

/-- Erased residual slot read `other(h)[bvar 1][bvar 0]`. -/
abbrev otherWE (h : String) : LExprM CoreLParams :=
  .app heapLoc
    (.app heapLoc (.op heapLoc ⟨"select", ()⟩ none)
      (.app heapLoc (.op heapLoc ⟨"$__heapRow..other!", ()⟩ none) (rowAtWE h 1)))
    (.bvar heapLoc 0)

/-- The erased shape of the written residual conjunct. -/
abbrev residWE (tE : LExprM CoreLParams) : LExprM CoreLParams :=
  .quant heapLoc .all "o" none (.bvar heapLoc 0)
    (.quant heapLoc .all "k" none tE
      (.app heapLoc
        (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Or", ()⟩ none)
          (.app heapLoc
            (.app heapLoc
              (.app heapLoc (.op heapLoc ⟨"Locs.mem", ()⟩ none)
                (.read heapLoc ⟨"mask", ()⟩ none))
              (.bvar heapLoc 1))
            (.app heapLoc (.op heapLoc ⟨"$__heap.otherFieldId", ()⟩ none) (.bvar heapLoc 0))))
        (.eq heapLoc (otherWE "before") (otherWE "after"))))

/-- The erased `Bool.And` node of the generator's `allOf` fold. -/
abbrev andWE (a c : LExprM CoreLParams) : LExprM CoreLParams :=
  .app heapLoc (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.And", ()⟩ none) a) c

unseal LExpr.eraseTypes in
/-- A written named conjunct erases to the `conjWE` shape. -/
private theorem omConjW_shape (i : Nat) (f : FieldInfo) :
    ∃ key slotOp tE, (omConjW i f).eraseTypes = conjWE key slotOp tE :=
  ⟨_, _, _, rfl⟩

unseal LExpr.eraseTypes in
/-- The written residual conjunct erases to the `residWE` shape. -/
private theorem omResidualW_shape : ∃ tE, omResidualW.eraseTypes = residWE tE :=
  ⟨_, rfl⟩

unseal LExpr.eraseTypes in
/-- Erasure pushes through the generator's `Bool.And` fold. -/
private theorem foldl_andW_erase (es : List Expression.Expr) (e : Expression.Expr) :
    LExpr.eraseTypes (es.foldl (fun a b => LExpr.mkApp heapLoc Core.boolAndOp [a, b]) e)
      = (es.map LExpr.eraseTypes).foldl andWE e.eraseTypes := by
  induction es generalizing e with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    simp only [LExpr.mkApp, erg_app]
    rfl

/-- `mapIdx` membership through a pointwise shape fact. -/
private theorem mem_mapIdx_shape {α β : Type _} {l : List α} {f : Nat → α → β}
    {P : β → Prop} (hf : ∀ i a, P (f i a)) {x : β} (hx : x ∈ l.mapIdx f) : P x := by
  induction l generalizing f with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.mapIdx_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hf 0 a
    · exact ih (fun i a => hf (i + 1) a) hmem

/-! ## Forcing the conjuncts of the generated body -/

/-- Rigidity of a checked named conjunct: erasure forces the structure, the
    `Locs.mem` collapse grounds the binder at `Ref` and the key at `FieldId`,
    and the rows/select collapses ground the slot destructor's input at the row
    sort; the slot payload sort and the trigger survive existentially, exactly
    as the layer-1 descriptor carries them. -/
private theorem omConj_annots_forced {key slotOp : String}
    {b tE : LExprM CoreLParams}
    (herase : b.eraseTypes = conjWE key slotOp tE)
    (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] b .bool)
    (hor : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hmem : ∀ ty, (⟨"Locs.mem", ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow locsTy bitsTy)
    (hrows : ∀ ty, (⟨"Heap..rows!", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow heapTy mapRefRowTy)
    (hsel : ∀ ty, (⟨"select", ()⟩, ty) ∈ LExpr.opAnnots b →
      ∃ kv vv, ty = .arrow (.tcons "Map" [kv, vv]) (.arrow kv vv)) :
    ∃ d : OMDesc, b = omConjE heapLoc (default : CoreExprMetadata) d ∧
      ∃ τ, LExpr.HasTypeA [refTy] d.trigger τ := by
  obtain ⟨oty₁, tr, body₁, rfl, htre, hb₁e⟩ := eraseTypes_eq_quant herase
  -- the `Bool.Or` node
  obtain ⟨bOrL, bEq, rfl, hOrL, hEq⟩ := eraseTypes_eq_app hb₁e
  obtain ⟨bOrOp, bMem, rfl, hOrOp, hMem⟩ := eraseTypes_eq_app hOrL
  obtain ⟨aOr, rfl⟩ := eraseTypes_eq_op hOrOp
  -- the `Locs.mem(mask, bvar 0, key)` spine
  obtain ⟨bM2, bKey, rfl, hM2, hKey⟩ := eraseTypes_eq_app hMem
  obtain ⟨bM1, bBv0, rfl, hM1, hBv0⟩ := eraseTypes_eq_app hM2
  obtain ⟨bMop, bMask, rfl, hMop, hMask⟩ := eraseTypes_eq_app hM1
  obtain ⟨aMem, rfl⟩ := eraseTypes_eq_op hMop
  obtain ⟨aMask, rfl⟩ := eraseTypes_eq_fvar hMask
  obtain rfl := eraseTypes_eq_bvar hBv0
  obtain ⟨aKey, rfl⟩ := eraseTypes_eq_op hKey
  -- the slot equation, before cell
  obtain ⟨cB, cA, rfl, hcB, hcA⟩ := eraseTypes_eq_eq hEq
  obtain ⟨bSlB, bRowB, rfl, hSlB, hRowB⟩ := eraseTypes_eq_app hcB
  obtain ⟨aSlB, rfl⟩ := eraseTypes_eq_op hSlB
  obtain ⟨bSelB, bBvB, rfl, hSelB, hBvB⟩ := eraseTypes_eq_app hRowB
  obtain ⟨bSelOpB, bRowsB, rfl, hSelOpB, hRowsB⟩ := eraseTypes_eq_app hSelB
  obtain ⟨aSelB, rfl⟩ := eraseTypes_eq_op hSelOpB
  obtain ⟨bRowsOpB, bHB, rfl, hRowsOpB, hHB⟩ := eraseTypes_eq_app hRowsB
  obtain ⟨aRowsB, rfl⟩ := eraseTypes_eq_op hRowsOpB
  obtain ⟨aHB, rfl⟩ := eraseTypes_eq_fvar hHB
  obtain rfl := eraseTypes_eq_bvar hBvB
  -- after cell
  obtain ⟨bSlA, bRowA, rfl, hSlA, hRowA⟩ := eraseTypes_eq_app hcA
  obtain ⟨aSlA, rfl⟩ := eraseTypes_eq_op hSlA
  obtain ⟨bSelA, bBvA, rfl, hSelA, hBvA⟩ := eraseTypes_eq_app hRowA
  obtain ⟨bSelOpA, bRowsA, rfl, hSelOpA, hRowsA⟩ := eraseTypes_eq_app hSelA
  obtain ⟨aSelA, rfl⟩ := eraseTypes_eq_op hSelOpA
  obtain ⟨bRowsOpA, bHA, rfl, hRowsOpA, hHA⟩ := eraseTypes_eq_app hRowsA
  obtain ⟨aRowsA, rfl⟩ := eraseTypes_eq_op hRowsOpA
  obtain ⟨aHA, rfl⟩ := eraseTypes_eq_fvar hHA
  obtain rfl := eraseTypes_eq_bvar hBvA
  -- binder type from the typing derivation
  obtain ⟨qty, τtr, rfl, -, htrty, hbty⟩ := HasTypeA.quant_inv_opt hty
  -- the `Bool.Or` collapse
  obtain ⟨atyEq, hOrLty, hEqTy⟩ := HasTypeA.app_inv hbty
  obtain ⟨atyMem, hOrOpTy, hMemTy⟩ := HasTypeA.app_inv hOrLty
  obtain rfl := HasTypeA.op_inv_opt hOrOpTy
  have hor' := hor (.arrow atyMem (.arrow atyEq .bool)) (by simp)
  obtain ⟨rfl, rfl⟩ : atyMem = LMonoTy.bool ∧ atyEq = LMonoTy.bool := by
    have h := hor'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the `Locs.mem` collapse grounds the binder and the key
  obtain ⟨atyK, hM2ty, hKeyTy⟩ := HasTypeA.app_inv hMemTy
  obtain ⟨atyO, hM1ty, hBv0Ty⟩ := HasTypeA.app_inv hM2ty
  obtain ⟨atyL, hMopTy, hMaskTy⟩ := HasTypeA.app_inv hM1ty
  obtain rfl := HasTypeA.op_inv_opt hMopTy
  obtain rfl := HasTypeA.fvar_inv_opt hMaskTy
  have hmem' := hmem (.arrow atyL (.arrow atyO (.arrow atyK .bool))) (by simp)
  obtain ⟨rfl, rfl, rfl⟩ : atyL = locsTy ∧ atyO = refTy ∧ atyK = fieldIdTy := by
    have h := hmem'
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  obtain rfl : qty = refTy := by
    have h := HasTypeA.bvar_inv hBv0Ty
    simpa using h
  obtain rfl := HasTypeA.op_inv_opt hKeyTy
  -- the slot equation: both cells at a common payload sort
  obtain ⟨σ, -, hcBty, hcAty⟩ := HasTypeA.eq_inv hEqTy
  -- before cell: rows/select collapses ground the destructor input
  obtain ⟨atyRowB, hSlOpBty, hRowBty⟩ := HasTypeA.app_inv hcBty
  obtain rfl := HasTypeA.op_inv_opt hSlOpBty
  obtain ⟨atyIdxB, hSelBty, hBvBty⟩ := HasTypeA.app_inv hRowBty
  obtain rfl : atyIdxB = refTy := by
    have h := HasTypeA.bvar_inv hBvBty
    simpa using h.symm
  obtain ⟨atyMapB, hSelOpBty2, hRowsBty⟩ := HasTypeA.app_inv hSelBty
  obtain rfl := HasTypeA.op_inv_opt hSelOpBty2
  obtain ⟨atyHB, hRowsOpBty, hHBty⟩ := HasTypeA.app_inv hRowsBty
  obtain rfl := HasTypeA.op_inv_opt hRowsOpBty
  obtain rfl := HasTypeA.fvar_inv_opt hHBty
  have hrowsB := hrows (.arrow atyHB atyMapB) (by simp)
  obtain ⟨rfl, rfl⟩ : atyHB = heapTy ∧ atyMapB = mapRefRowTy := by
    have h := hrowsB
    simp only [mapRefRowTy, rowTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at h
    exact h
  obtain ⟨kvB, vvB, hkvB⟩ :=
    hsel (.arrow mapRefRowTy (.arrow refTy atyRowB)) (by simp)
  obtain rfl : atyRowB = rowTy := by
    have h := hkvB
    simp only [mapRefRowTy, rowTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at h
    obtain ⟨⟨hkv, hvv⟩, -, hrow⟩ := h
    rw [hrow, ← hvv]
  -- after cell
  obtain ⟨atyRowA, hSlOpAty, hRowAty⟩ := HasTypeA.app_inv hcAty
  obtain rfl := HasTypeA.op_inv_opt hSlOpAty
  obtain ⟨atyIdxA, hSelAty, hBvAty⟩ := HasTypeA.app_inv hRowAty
  obtain rfl : atyIdxA = refTy := by
    have h := HasTypeA.bvar_inv hBvAty
    simpa using h.symm
  obtain ⟨atyMapA, hSelOpAty2, hRowsAty⟩ := HasTypeA.app_inv hSelAty
  obtain rfl := HasTypeA.op_inv_opt hSelOpAty2
  obtain ⟨atyHA, hRowsOpAty, hHAty⟩ := HasTypeA.app_inv hRowsAty
  obtain rfl := HasTypeA.op_inv_opt hRowsOpAty
  obtain rfl := HasTypeA.fvar_inv_opt hHAty
  have hrowsA := hrows (.arrow atyHA atyMapA) (by simp)
  obtain ⟨rfl, rfl⟩ : atyHA = heapTy ∧ atyMapA = mapRefRowTy := by
    have h := hrowsA
    simp only [mapRefRowTy, rowTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at h
    exact h
  obtain ⟨kvA, vvA, hkvA⟩ :=
    hsel (.arrow mapRefRowTy (.arrow refTy atyRowA)) (by simp)
  obtain rfl : atyRowA = rowTy := by
    have h := hkvA
    simp only [mapRefRowTy, rowTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at h
    obtain ⟨⟨hkv, hvv⟩, -, hrow⟩ := h
    rw [hrow, ← hvv]
  exact ⟨⟨key, slotOp, σ, tr⟩, rfl, τtr, htrty⟩

/-- Rigidity of the checked residual conjunct: the structure is forced, the
    `Locs.mem` collapse grounds the outer binder at `Ref`, the rows/select
    collapses ground the residual destructor's input at the row sort, and the
    residual key/value sorts and the inner trigger survive existentially. -/
private theorem omResidual_annots_forced {b tE : LExprM CoreLParams}
    (herase : b.eraseTypes = residWE tE)
    (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] b .bool)
    (hor : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hmem : ∀ ty, (⟨"Locs.mem", ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow locsTy bitsTy)
    (hrows : ∀ ty, (⟨"Heap..rows!", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow heapTy mapRefRowTy)
    (hsel : ∀ ty, (⟨"select", ()⟩, ty) ∈ LExpr.opAnnots b →
      ∃ kv vv, ty = .arrow (.tcons "Map" [kv, vv]) (.arrow kv vv)) :
    ∃ (otherIdTy restTy : LMonoTy) (tr : LExprM CoreLParams),
      b = omResidualE heapLoc (default : CoreExprMetadata) otherIdTy restTy tr ∧
      ∃ τ, LExpr.HasTypeA [otherIdTy, refTy] tr τ := by
  obtain ⟨oty₁, tr₁, body₁, rfl, htr₁e, hb₁e⟩ := eraseTypes_eq_quant herase
  obtain rfl := eraseTypes_eq_bvar htr₁e
  obtain ⟨oty₂, tr, body₂, rfl, htre, hb₂e⟩ := eraseTypes_eq_quant hb₁e
  -- the `Bool.Or` node
  obtain ⟨bOrL, bEq, rfl, hOrL, hEq⟩ := eraseTypes_eq_app hb₂e
  obtain ⟨bOrOp, bMem, rfl, hOrOp, hMem⟩ := eraseTypes_eq_app hOrL
  obtain ⟨aOr, rfl⟩ := eraseTypes_eq_op hOrOp
  -- the `Locs.mem(mask, bvar 1, otherFieldId(bvar 0))` spine
  obtain ⟨bM2, bKeyApp, rfl, hM2, hKeyApp⟩ := eraseTypes_eq_app hMem
  obtain ⟨bM1, bBv1, rfl, hM1, hBv1⟩ := eraseTypes_eq_app hM2
  obtain ⟨bMop, bMask, rfl, hMop, hMask⟩ := eraseTypes_eq_app hM1
  obtain ⟨aMem, rfl⟩ := eraseTypes_eq_op hMop
  obtain ⟨aMask, rfl⟩ := eraseTypes_eq_fvar hMask
  obtain rfl := eraseTypes_eq_bvar hBv1
  obtain ⟨bOfdOp, bBv0, rfl, hOfdOp, hBv0⟩ := eraseTypes_eq_app hKeyApp
  obtain ⟨aOfd, rfl⟩ := eraseTypes_eq_op hOfdOp
  obtain rfl := eraseTypes_eq_bvar hBv0
  -- the residual-slot equation, before side
  obtain ⟨sB, sA, rfl, hsB, hsA⟩ := eraseTypes_eq_eq hEq
  obtain ⟨bSelAppB, bBvB0, rfl, hSelAppB, hBvB0⟩ := eraseTypes_eq_app hsB
  obtain rfl := eraseTypes_eq_bvar hBvB0
  obtain ⟨bSelOpB, bOtherB, rfl, hSelOpB, hOtherB⟩ := eraseTypes_eq_app hSelAppB
  obtain ⟨aSelB, rfl⟩ := eraseTypes_eq_op hSelOpB
  obtain ⟨bOthOpB, bRowAtB, rfl, hOthOpB, hRowAtB⟩ := eraseTypes_eq_app hOtherB
  obtain ⟨aOthB, rfl⟩ := eraseTypes_eq_op hOthOpB
  obtain ⟨bSelApp2B, bBvB1, rfl, hSelApp2B, hBvB1⟩ := eraseTypes_eq_app hRowAtB
  obtain rfl := eraseTypes_eq_bvar hBvB1
  obtain ⟨bSelOp2B, bRowsB, rfl, hSelOp2B, hRowsB⟩ := eraseTypes_eq_app hSelApp2B
  obtain ⟨aSel2B, rfl⟩ := eraseTypes_eq_op hSelOp2B
  obtain ⟨bRowsOpB, bHB, rfl, hRowsOpB, hHB⟩ := eraseTypes_eq_app hRowsB
  obtain ⟨aRowsB, rfl⟩ := eraseTypes_eq_op hRowsOpB
  obtain ⟨aHB, rfl⟩ := eraseTypes_eq_fvar hHB
  -- after side
  obtain ⟨bSelAppA, bBvA0, rfl, hSelAppA, hBvA0⟩ := eraseTypes_eq_app hsA
  obtain rfl := eraseTypes_eq_bvar hBvA0
  obtain ⟨bSelOpA, bOtherA, rfl, hSelOpA, hOtherA⟩ := eraseTypes_eq_app hSelAppA
  obtain ⟨aSelA, rfl⟩ := eraseTypes_eq_op hSelOpA
  obtain ⟨bOthOpA, bRowAtA, rfl, hOthOpA, hRowAtA⟩ := eraseTypes_eq_app hOtherA
  obtain ⟨aOthA, rfl⟩ := eraseTypes_eq_op hOthOpA
  obtain ⟨bSelApp2A, bBvA1, rfl, hSelApp2A, hBvA1⟩ := eraseTypes_eq_app hRowAtA
  obtain rfl := eraseTypes_eq_bvar hBvA1
  obtain ⟨bSelOp2A, bRowsA, rfl, hSelOp2A, hRowsA⟩ := eraseTypes_eq_app hSelApp2A
  obtain ⟨aSel2A, rfl⟩ := eraseTypes_eq_op hSelOp2A
  obtain ⟨bRowsOpA, bHA, rfl, hRowsOpA, hHA⟩ := eraseTypes_eq_app hRowsA
  obtain ⟨aRowsA, rfl⟩ := eraseTypes_eq_op hRowsOpA
  obtain ⟨aHA, rfl⟩ := eraseTypes_eq_fvar hHA
  -- binder types from the typing derivation
  obtain ⟨qo, τt1, rfl, -, -, hb₁ty⟩ := HasTypeA.quant_inv_opt hty
  obtain ⟨qk, τtr, rfl, -, htrty, hb₂ty⟩ := HasTypeA.quant_inv_opt hb₁ty
  -- the `Bool.Or` collapse
  obtain ⟨atyEq, hOrLty, hEqTy⟩ := HasTypeA.app_inv hb₂ty
  obtain ⟨atyMem, hOrOpTy, hMemTy⟩ := HasTypeA.app_inv hOrLty
  obtain rfl := HasTypeA.op_inv_opt hOrOpTy
  have hor' := hor (.arrow atyMem (.arrow atyEq .bool)) (by simp)
  obtain ⟨rfl, rfl⟩ : atyMem = LMonoTy.bool ∧ atyEq = LMonoTy.bool := by
    have h := hor'
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    exact h
  -- the `Locs.mem` collapse grounds the outer binder
  obtain ⟨atyK, hM2ty, hKeyTy⟩ := HasTypeA.app_inv hMemTy
  obtain ⟨atyO, hM1ty, hBv1Ty⟩ := HasTypeA.app_inv hM2ty
  obtain ⟨atyL, hMopTy, hMaskTy⟩ := HasTypeA.app_inv hM1ty
  obtain rfl := HasTypeA.op_inv_opt hMopTy
  obtain rfl := HasTypeA.fvar_inv_opt hMaskTy
  have hmem' := hmem (.arrow atyL (.arrow atyO (.arrow atyK .bool))) (by simp)
  obtain ⟨rfl, rfl, rfl⟩ : atyL = locsTy ∧ atyO = refTy ∧ atyK = fieldIdTy := by
    have h := hmem'
    simp only [bitsTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at h
    exact h
  obtain rfl : qo = refTy := by
    have h := HasTypeA.bvar_inv hBv1Ty
    simpa using h
  -- the residual field-identity op: input at the inner binder
  obtain ⟨atyArg, hOfdTy, hBv0Ty⟩ := HasTypeA.app_inv hKeyTy
  obtain rfl := HasTypeA.op_inv_opt hOfdTy
  obtain rfl : qk = atyArg := by
    have h := HasTypeA.bvar_inv hBv0Ty
    simpa using h
  -- the residual-slot equation: both sides at a common payload sort
  obtain ⟨σ, -, hsBty, hsAty⟩ := HasTypeA.eq_inv hEqTy
  -- before side: the select instance ties the key to the inner binder
  obtain ⟨atyKeyB, hSelAppBty, hBvB0ty⟩ := HasTypeA.app_inv hsBty
  obtain rfl : qk = atyKeyB := by
    have h := HasTypeA.bvar_inv hBvB0ty
    simpa using h
  obtain ⟨atyMapB, hSelOpBty, hOtherBty⟩ := HasTypeA.app_inv hSelAppBty
  obtain rfl := HasTypeA.op_inv_opt hSelOpBty
  obtain ⟨kvB, vvB, hkvB⟩ :=
    hsel (.arrow atyMapB (.arrow qk σ)) (by simp)
  obtain rfl : atyMapB = .tcons "Map" [qk, σ] := by
    have h := hkvB
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    obtain ⟨hmap, hk, hv⟩ := h
    rw [hmap, hk, hv]
  -- the residual destructor: input at the row sort
  obtain ⟨atyRowB, hOthOpBty, hRowAtBty⟩ := HasTypeA.app_inv hOtherBty
  obtain rfl := HasTypeA.op_inv_opt hOthOpBty
  obtain ⟨atyIdxB, hSel2Bty, hBvB1ty⟩ := HasTypeA.app_inv hRowAtBty
  obtain rfl : atyIdxB = refTy := by
    have h := HasTypeA.bvar_inv hBvB1ty
    simpa using h.symm
  obtain ⟨atyMap2B, hSelOp2Bty, hRowsBty⟩ := HasTypeA.app_inv hSel2Bty
  obtain rfl := HasTypeA.op_inv_opt hSelOp2Bty
  obtain ⟨atyHB, hRowsOpBty, hHBty⟩ := HasTypeA.app_inv hRowsBty
  obtain rfl := HasTypeA.op_inv_opt hRowsOpBty
  obtain rfl := HasTypeA.fvar_inv_opt hHBty
  have hrowsB := hrows (.arrow atyHB atyMap2B) (by simp)
  obtain ⟨rfl, rfl⟩ : atyHB = heapTy ∧ atyMap2B = mapRefRowTy := by
    have h := hrowsB
    simp only [mapRefRowTy, rowTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at h
    exact h
  obtain ⟨kv2B, vv2B, hkv2B⟩ :=
    hsel (.arrow mapRefRowTy (.arrow refTy atyRowB)) (by simp)
  obtain rfl : atyRowB = rowTy := by
    have h := hkv2B
    simp only [mapRefRowTy, rowTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at h
    obtain ⟨⟨hkv, hvv⟩, -, hrow⟩ := h
    rw [hrow, ← hvv]
  -- after side
  obtain ⟨atyKeyA, hSelAppAty, hBvA0ty⟩ := HasTypeA.app_inv hsAty
  obtain rfl : qk = atyKeyA := by
    have h := HasTypeA.bvar_inv hBvA0ty
    simpa using h
  obtain ⟨atyMapA, hSelOpAty, hOtherAty⟩ := HasTypeA.app_inv hSelAppAty
  obtain rfl := HasTypeA.op_inv_opt hSelOpAty
  obtain ⟨kvA, vvA, hkvA⟩ :=
    hsel (.arrow atyMapA (.arrow qk σ)) (by simp)
  obtain rfl : atyMapA = .tcons "Map" [qk, σ] := by
    have h := hkvA
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
    obtain ⟨hmap, hk, hv⟩ := h
    rw [hmap, hk, hv]
  obtain ⟨atyRowA, hOthOpAty, hRowAtAty⟩ := HasTypeA.app_inv hOtherAty
  obtain rfl := HasTypeA.op_inv_opt hOthOpAty
  obtain ⟨atyIdxA, hSel2Aty, hBvA1ty⟩ := HasTypeA.app_inv hRowAtAty
  obtain rfl : atyIdxA = refTy := by
    have h := HasTypeA.bvar_inv hBvA1ty
    simpa using h.symm
  obtain ⟨atyMap2A, hSelOp2Aty, hRowsAty⟩ := HasTypeA.app_inv hSel2Aty
  obtain rfl := HasTypeA.op_inv_opt hSelOp2Aty
  obtain ⟨atyHA, hRowsOpAty, hHAty⟩ := HasTypeA.app_inv hRowsAty
  obtain rfl := HasTypeA.op_inv_opt hRowsOpAty
  obtain rfl := HasTypeA.fvar_inv_opt hHAty
  have hrowsA := hrows (.arrow atyHA atyMap2A) (by simp)
  obtain ⟨rfl, rfl⟩ : atyHA = heapTy ∧ atyMap2A = mapRefRowTy := by
    have h := hrowsA
    simp only [mapRefRowTy, rowTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at h
    exact h
  obtain ⟨kv2A, vv2A, hkv2A⟩ :=
    hsel (.arrow mapRefRowTy (.arrow refTy atyRowA)) (by simp)
  obtain rfl : atyRowA = rowTy := by
    have h := hkv2A
    simp only [mapRefRowTy, rowTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at h
    obtain ⟨⟨hkv, hvv⟩, -, hrow⟩ := h
    rw [hrow, ← hvv]
  exact ⟨qk, σ, tr, rfl, τtr, htrty⟩

/-! ## Forcing the generated body -/

/-- Reverse (snoc) induction on lists; the generator's `allOf` is a left fold,
    so the checked tree peels from the right. -/
private theorem reverse_induction {α : Type _} {motive : List α → Prop}
    (nil : motive [])
    (snoc : ∀ (l : List α) (a : α), motive l → motive (l ++ [a])) :
    ∀ l, motive l := by
  intro l
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a as ih =>
    rw [List.reverse_cons]
    exact snoc as.reverse a ih

unseal LExpr.eraseTypes in
/-- The erasure of the written body with no declared fields. -/
private theorem omWrittenBody_erase_nil :
    (omWrittenBody []).eraseTypes
      = .app heapLoc
          (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Or", ()⟩ none)
            (.eq heapLoc (rowsWE "before") (rowsWE "after")))
          omResidualW.eraseTypes := by
  rfl

unseal LExpr.eraseTypes in
/-- The erasure of the written body with at least one declared field: the
    `Bool.And` fold over the erased named conjuncts, capped by the erased
    residual. -/
private theorem omWrittenBody_erase_cons (f0 : FieldInfo) (fs : List FieldInfo) :
    (omWrittenBody (f0 :: fs)).eraseTypes
      = .app heapLoc
          (.app heapLoc (.op (default : CoreExprMetadata) ⟨"Bool.Or", ()⟩ none)
            (.eq heapLoc (rowsWE "before") (rowsWE "after")))
          (andWE
            (((fs.mapIdx fun i f => omConjW (i + 1) f).map LExpr.eraseTypes).foldl andWE
              (omConjW 0 f0).eraseTypes)
            omResidualW.eraseTypes) := by
  have h1 : omWrittenBody (f0 :: fs)
      = anyOf
          [.eq heapLoc (Core.Heap.Concrete.rows (varE "before"))
             (Core.Heap.Concrete.rows (varE "after")),
           ((fs.mapIdx fun i f => omConjW (i + 1) f) ++ [omResidualW]).foldl
             (fun a b => LExpr.mkApp heapLoc Core.boolAndOp [a, b]) (omConjW 0 f0)] := by
    unfold omWrittenBody
    rw [List.mapIdx_cons]
    rfl
  rw [h1]
  have h2 : LExpr.eraseTypes
      (((fs.mapIdx fun i f => omConjW (i + 1) f) ++ [omResidualW]).foldl
        (fun a b => LExpr.mkApp heapLoc Core.boolAndOp [a, b]) (omConjW 0 f0))
      = andWE
          (((fs.mapIdx fun i f => omConjW (i + 1) f).map LExpr.eraseTypes).foldl andWE
            (omConjW 0 f0).eraseTypes)
          omResidualW.eraseTypes := by
    rw [foldl_andW_erase]
    simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  have h3 : ∀ x y : Expression.Expr, LExpr.mkApp heapLoc Core.boolOrOp [x, y]
      = .app heapLoc (.app heapLoc Core.boolOrOp x) y := fun _ _ => rfl
  simp only [anyOf, List.foldl_cons, List.foldl_nil, h3, erg_app, h2]
  rfl

/-- Rigidity of the checked `Bool.And` fold over the named conjuncts: it is the
    layer-1 fold over some descriptor list, with the triggers typed. -/
private theorem omConjFoldl_forced
    (ws : List (LExprM CoreLParams))
    (hws : ∀ c ∈ ws, ∃ key slotOp tE, c = conjWE key slotOp tE)
    {e0 : LExprM CoreLParams}
    (he0 : ∃ key slotOp tE, e0 = conjWE key slotOp tE)
    {b : LExprM CoreLParams}
    (herase : b.eraseTypes = ws.foldl andWE e0)
    (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] b .bool)
    (hand : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hor : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hmem : ∀ ty, (⟨"Locs.mem", ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow locsTy bitsTy)
    (hrows : ∀ ty, (⟨"Heap..rows!", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow heapTy mapRefRowTy)
    (hsel : ∀ ty, (⟨"select", ()⟩, ty) ∈ LExpr.opAnnots b →
      ∃ kv vv, ty = .arrow (.tcons "Map" [kv, vv]) (.arrow kv vv)) :
    ∃ (d : OMDesc) (ds : List OMDesc),
      b = (ds.map (omConjE heapLoc (default : CoreExprMetadata))).foldl
        (andE heapLoc (default : CoreExprMetadata))
        (omConjE heapLoc (default : CoreExprMetadata) d) ∧
      ∀ x ∈ d :: ds, ∃ τ, LExpr.HasTypeA [refTy] x.trigger τ := by
  induction ws using reverse_induction generalizing b with
  | nil =>
    obtain ⟨key, slotOp, tE, rfl⟩ := he0
    obtain ⟨d, rfl, hw⟩ := omConj_annots_forced herase hty hor hmem hrows hsel
    refine ⟨d, [], rfl, ?_⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact hw
  | snoc ws w ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at herase
    obtain ⟨bL, bw, rfl, hLe, hwe⟩ := eraseTypes_eq_app herase
    obtain ⟨bAndOp, bL1, rfl, hAndOpE, hL1e⟩ := eraseTypes_eq_app hLe
    obtain ⟨aAnd, rfl⟩ := eraseTypes_eq_op hAndOpE
    obtain ⟨atyW, hL2ty, hwty⟩ := HasTypeA.app_inv hty
    obtain ⟨atyL, hAndOpTy, hL1ty⟩ := HasTypeA.app_inv hL2ty
    obtain rfl := HasTypeA.op_inv_opt hAndOpTy
    have hand' := hand (.arrow atyL (.arrow atyW .bool)) (by simp)
    obtain ⟨rfl, rfl⟩ : atyL = LMonoTy.bool ∧ atyW = LMonoTy.bool := by
      have h := hand'
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
      exact h
    -- the collapses scope down to the two subterms
    have handL : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots bL1 →
        ty = .arrow .bool (.arrow .bool .bool) := fun ty h =>
      hand ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inl (Or.inr h))
    have horL : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots bL1 →
        ty = .arrow .bool (.arrow .bool .bool) := fun ty h =>
      hor ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inl (Or.inr h))
    have hmemL : ∀ ty, (⟨"Locs.mem", ()⟩, ty) ∈ LExpr.opAnnots bL1 →
        ty = .arrow locsTy bitsTy := fun ty h =>
      hmem ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inl (Or.inr h))
    have hrowsL : ∀ ty, (⟨"Heap..rows!", ()⟩, ty) ∈ LExpr.opAnnots bL1 →
        ty = .arrow heapTy mapRefRowTy := fun ty h =>
      hrows ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inl (Or.inr h))
    have hselL : ∀ ty, (⟨"select", ()⟩, ty) ∈ LExpr.opAnnots bL1 →
        ∃ kv vv, ty = .arrow (.tcons "Map" [kv, vv]) (.arrow kv vv) := fun ty h =>
      hsel ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inl (Or.inr h))
    have horW : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots bw →
        ty = .arrow .bool (.arrow .bool .bool) := fun ty h =>
      hor ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr h)
    have hmemW : ∀ ty, (⟨"Locs.mem", ()⟩, ty) ∈ LExpr.opAnnots bw →
        ty = .arrow locsTy bitsTy := fun ty h =>
      hmem ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr h)
    have hrowsW : ∀ ty, (⟨"Heap..rows!", ()⟩, ty) ∈ LExpr.opAnnots bw →
        ty = .arrow heapTy mapRefRowTy := fun ty h =>
      hrows ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr h)
    have hselW : ∀ ty, (⟨"select", ()⟩, ty) ∈ LExpr.opAnnots bw →
        ∃ kv vv, ty = .arrow (.tcons "Map" [kv, vv]) (.arrow kv vv) := fun ty h =>
      hsel ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr h)
    -- force the new conjunct and recurse on the fold
    obtain ⟨key, slotOp, tE, rfl⟩ : ∃ key slotOp tE, w = conjWE key slotOp tE :=
      hws w (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨dw, rfl, hww⟩ := omConj_annots_forced hwe hwty horW hmemW hrowsW hselW
    obtain ⟨d, ds, heq, hwits⟩ :=
      ih (fun c hc => hws c (List.mem_append_left _ hc)) hL1e hL1ty handL horL hmemL
        hrowsL hselL
    subst heq
    refine ⟨d, ds ++ [dw], ?_, ?_⟩
    · rw [List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
        List.foldl_nil]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hwits _ (List.mem_cons_self ..)
      · rcases List.mem_append.mp hx' with h1 | h2
        · exact hwits x (List.mem_cons_of_mem _ h1)
        · rw [List.mem_singleton.mp h2]
          exact hww

/-- Rigidity of the checked `Heap.onlyModifies` body: it is the layer-1
    generated body for some residual sorts, some trigger and some descriptor
    list, with all triggers typed. -/
private theorem omBody_annots_forced (fields : List FieldInfo)
    {b : LExprM CoreLParams}
    (herase : b.eraseTypes = (omWrittenBody fields).eraseTypes)
    (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] b .bool)
    (hand : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hor : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow .bool (.arrow .bool .bool))
    (hmem : ∀ ty, (⟨"Locs.mem", ()⟩, ty) ∈ LExpr.opAnnots b → ty = .arrow locsTy bitsTy)
    (hrows : ∀ ty, (⟨"Heap..rows!", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow heapTy mapRefRowTy)
    (hsel : ∀ ty, (⟨"select", ()⟩, ty) ∈ LExpr.opAnnots b →
      ∃ kv vv, ty = .arrow (.tcons "Map" [kv, vv]) (.arrow kv vv)) :
    ∃ (otherIdTy restTy : LMonoTy) (tr : LExprM CoreLParams) (descs : List OMDesc),
      b = omBodyE heapLoc (default : CoreExprMetadata) otherIdTy restTy tr descs ∧
      (∀ d ∈ descs, ∃ τ, LExpr.HasTypeA [refTy] d.trigger τ) ∧
      (∃ τ, LExpr.HasTypeA [otherIdTy, refTy] tr τ) := by
  cases fields with
  | nil =>
    rw [omWrittenBody_erase_nil] at herase
    obtain ⟨tE, hresE⟩ := omResidualW_shape
    rw [hresE] at herase
    -- the top `Bool.Or` node and the rows equation
    obtain ⟨bOrL, bRes, rfl, hOrL, hRes⟩ := eraseTypes_eq_app herase
    obtain ⟨bOrOp, bEq, rfl, hOrOp, hEq⟩ := eraseTypes_eq_app hOrL
    obtain ⟨aOr, rfl⟩ := eraseTypes_eq_op hOrOp
    obtain ⟨rB, rA, rfl, hrB, hrA⟩ := eraseTypes_eq_eq hEq
    obtain ⟨bRowsOpB, bHB, rfl, hRowsOpB, hHB⟩ := eraseTypes_eq_app hrB
    obtain ⟨aRowsB, rfl⟩ := eraseTypes_eq_op hRowsOpB
    obtain ⟨aHB, rfl⟩ := eraseTypes_eq_fvar hHB
    obtain ⟨bRowsOpA, bHA, rfl, hRowsOpA, hHA⟩ := eraseTypes_eq_app hrA
    obtain ⟨aRowsA, rfl⟩ := eraseTypes_eq_op hRowsOpA
    obtain ⟨aHA, rfl⟩ := eraseTypes_eq_fvar hHA
    obtain ⟨atyRes, hOrLty, hResTy⟩ := HasTypeA.app_inv hty
    obtain ⟨atyEq, hOrOpTy, hEqTy⟩ := HasTypeA.app_inv hOrLty
    obtain rfl := HasTypeA.op_inv_opt hOrOpTy
    have hor' := hor (.arrow atyEq (.arrow atyRes .bool)) (by simp)
    obtain ⟨rfl, rfl⟩ : atyEq = LMonoTy.bool ∧ atyRes = LMonoTy.bool := by
      have h := hor'
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
      exact h
    obtain ⟨ρ, -, hrBty, hrAty⟩ := HasTypeA.eq_inv hEqTy
    obtain ⟨atyHB, hRowsOpBty, hHBty⟩ := HasTypeA.app_inv hrBty
    obtain rfl := HasTypeA.op_inv_opt hRowsOpBty
    obtain rfl := HasTypeA.fvar_inv_opt hHBty
    have hrowsB := hrows (.arrow atyHB ρ) (by simp)
    obtain ⟨rfl, rfl⟩ : atyHB = heapTy ∧ ρ = mapRefRowTy := by
      have h := hrowsB
      simp only [mapRefRowTy, rowTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
        and_true, true_and] at h
      exact h
    obtain ⟨atyHA, hRowsOpAty, hHAty⟩ := HasTypeA.app_inv hrAty
    obtain rfl := HasTypeA.op_inv_opt hRowsOpAty
    obtain rfl := HasTypeA.fvar_inv_opt hHAty
    have hrowsA := hrows (.arrow atyHA mapRefRowTy) (by simp)
    obtain rfl : atyHA = heapTy := by
      have h := hrowsA
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
      exact h
    -- the residual
    have horR : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots bRes →
        ty = .arrow .bool (.arrow .bool .bool) := fun ty h =>
      hor ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr h)
    have hmemR : ∀ ty, (⟨"Locs.mem", ()⟩, ty) ∈ LExpr.opAnnots bRes →
        ty = .arrow locsTy bitsTy := fun ty h =>
      hmem ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr h)
    have hrowsR : ∀ ty, (⟨"Heap..rows!", ()⟩, ty) ∈ LExpr.opAnnots bRes →
        ty = .arrow heapTy mapRefRowTy := fun ty h =>
      hrows ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr h)
    have hselR : ∀ ty, (⟨"select", ()⟩, ty) ∈ LExpr.opAnnots bRes →
        ∃ kv vv, ty = .arrow (.tcons "Map" [kv, vv]) (.arrow kv vv) := fun ty h =>
      hsel ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr h)
    obtain ⟨oid, rst, tr, rfl, hw⟩ :=
      omResidual_annots_forced hRes hResTy horR hmemR hrowsR hselR
    exact ⟨oid, rst, tr, [], rfl, by simp, hw⟩
  | cons f0 fs =>
    rw [omWrittenBody_erase_cons] at herase
    obtain ⟨tE, hresE⟩ := omResidualW_shape
    rw [hresE] at herase
    -- the top `Bool.Or` node and the rows equation
    obtain ⟨bOrL, bAll, rfl, hOrL, hAll⟩ := eraseTypes_eq_app herase
    obtain ⟨bOrOp, bEq, rfl, hOrOp, hEq⟩ := eraseTypes_eq_app hOrL
    obtain ⟨aOr, rfl⟩ := eraseTypes_eq_op hOrOp
    obtain ⟨rB, rA, rfl, hrB, hrA⟩ := eraseTypes_eq_eq hEq
    obtain ⟨bRowsOpB, bHB, rfl, hRowsOpB, hHB⟩ := eraseTypes_eq_app hrB
    obtain ⟨aRowsB, rfl⟩ := eraseTypes_eq_op hRowsOpB
    obtain ⟨aHB, rfl⟩ := eraseTypes_eq_fvar hHB
    obtain ⟨bRowsOpA, bHA, rfl, hRowsOpA, hHA⟩ := eraseTypes_eq_app hrA
    obtain ⟨aRowsA, rfl⟩ := eraseTypes_eq_op hRowsOpA
    obtain ⟨aHA, rfl⟩ := eraseTypes_eq_fvar hHA
    obtain ⟨atyAll, hOrLty, hAllTy⟩ := HasTypeA.app_inv hty
    obtain ⟨atyEq, hOrOpTy, hEqTy⟩ := HasTypeA.app_inv hOrLty
    obtain rfl := HasTypeA.op_inv_opt hOrOpTy
    have hor' := hor (.arrow atyEq (.arrow atyAll .bool)) (by simp)
    obtain ⟨rfl, rfl⟩ : atyEq = LMonoTy.bool ∧ atyAll = LMonoTy.bool := by
      have h := hor'
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
      exact h
    obtain ⟨ρ, -, hrBty, hrAty⟩ := HasTypeA.eq_inv hEqTy
    obtain ⟨atyHB, hRowsOpBty, hHBty⟩ := HasTypeA.app_inv hrBty
    obtain rfl := HasTypeA.op_inv_opt hRowsOpBty
    obtain rfl := HasTypeA.fvar_inv_opt hHBty
    have hrowsB := hrows (.arrow atyHB ρ) (by simp)
    obtain ⟨rfl, rfl⟩ : atyHB = heapTy ∧ ρ = mapRefRowTy := by
      have h := hrowsB
      simp only [mapRefRowTy, rowTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
        and_true, true_and] at h
      exact h
    obtain ⟨atyHA, hRowsOpAty, hHAty⟩ := HasTypeA.app_inv hrAty
    obtain rfl := HasTypeA.op_inv_opt hRowsOpAty
    obtain rfl := HasTypeA.fvar_inv_opt hHAty
    have hrowsA := hrows (.arrow atyHA mapRefRowTy) (by simp)
    obtain rfl : atyHA = heapTy := by
      have h := hrowsA
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
      exact h
    -- the `Bool.And` cap: fold on the left, residual on the right
    obtain ⟨bAndL, bRes, rfl, hAndL, hRes⟩ := eraseTypes_eq_app hAll
    obtain ⟨bAndOp, bFold, rfl, hAndOp, hFold⟩ := eraseTypes_eq_app hAndL
    obtain ⟨aAnd, rfl⟩ := eraseTypes_eq_op hAndOp
    obtain ⟨atyRes, hAndLty, hResTy⟩ := HasTypeA.app_inv hAllTy
    obtain ⟨atyFold, hAndOpTy, hFoldTy⟩ := HasTypeA.app_inv hAndLty
    obtain rfl := HasTypeA.op_inv_opt hAndOpTy
    have hand' := hand (.arrow atyFold (.arrow atyRes .bool)) (by simp)
    obtain ⟨rfl, rfl⟩ : atyFold = LMonoTy.bool ∧ atyRes = LMonoTy.bool := by
      have h := hand'
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at h
      exact h
    -- the collapses scope down to the fold and the residual
    have handF : ∀ ty, (⟨"Bool.And", ()⟩, ty) ∈ LExpr.opAnnots bFold →
        ty = .arrow .bool (.arrow .bool .bool) := fun ty h =>
      hand ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr (Or.inl (Or.inr h)))
    have horF : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots bFold →
        ty = .arrow .bool (.arrow .bool .bool) := fun ty h =>
      hor ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr (Or.inl (Or.inr h)))
    have hmemF : ∀ ty, (⟨"Locs.mem", ()⟩, ty) ∈ LExpr.opAnnots bFold →
        ty = .arrow locsTy bitsTy := fun ty h =>
      hmem ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr (Or.inl (Or.inr h)))
    have hrowsF : ∀ ty, (⟨"Heap..rows!", ()⟩, ty) ∈ LExpr.opAnnots bFold →
        ty = .arrow heapTy mapRefRowTy := fun ty h =>
      hrows ty (by
        simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr (Or.inl (Or.inr h)))
    have hselF : ∀ ty, (⟨"select", ()⟩, ty) ∈ LExpr.opAnnots bFold →
        ∃ kv vv, ty = .arrow (.tcons "Map" [kv, vv]) (.arrow kv vv) := fun ty h =>
      hsel ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr (Or.inl (Or.inr h)))
    have horR : ∀ ty, (⟨"Bool.Or", ()⟩, ty) ∈ LExpr.opAnnots bRes →
        ty = .arrow .bool (.arrow .bool .bool) := fun ty h =>
      hor ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr (Or.inr h))
    have hmemR : ∀ ty, (⟨"Locs.mem", ()⟩, ty) ∈ LExpr.opAnnots bRes →
        ty = .arrow locsTy bitsTy := fun ty h =>
      hmem ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr (Or.inr h))
    have hrowsR : ∀ ty, (⟨"Heap..rows!", ()⟩, ty) ∈ LExpr.opAnnots bRes →
        ty = .arrow heapTy mapRefRowTy := fun ty h =>
      hrows ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr (Or.inr h))
    have hselR : ∀ ty, (⟨"select", ()⟩, ty) ∈ LExpr.opAnnots bRes →
        ∃ kv vv, ty = .arrow (.tcons "Map" [kv, vv]) (.arrow kv vv) := fun ty h =>
      hsel ty (by simp only [LExpr.opAnnots_app, List.mem_append]; exact Or.inr (Or.inr h))
    -- force the two parts
    obtain ⟨oid, rst, tr, rfl, hwres⟩ :=
      omResidual_annots_forced hRes hResTy horR hmemR hrowsR hselR
    obtain ⟨d0, ds, heq, hwits⟩ :=
      omConjFoldl_forced _
        (fun c hc => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
          exact mem_mapIdx_shape
            (P := fun a : Expression.Expr => ∃ key slotOp tE, a.eraseTypes = conjWE key slotOp tE)
            (fun i f => omConjW_shape (i + 1) f) ha)
        (omConjW_shape 0 f0) hFold hFoldTy handF horF hmemF hrowsF hselF
    subst heq
    refine ⟨oid, rst, tr, d0 :: ds, ?_, hwits, hwres⟩
    show _ = omBodyE heapLoc (default : CoreExprMetadata) oid rst tr (d0 :: ds)
    have hassemble : omBodyE heapLoc (default : CoreExprMetadata) oid rst tr (d0 :: ds)
        = orE heapLoc (default : CoreExprMetadata)
            (.eq heapLoc (omRowsE heapLoc "before") (omRowsE heapLoc "after"))
            (andE heapLoc (default : CoreExprMetadata)
              ((ds.map (omConjE heapLoc (default : CoreExprMetadata))).foldl
                (andE heapLoc (default : CoreExprMetadata))
                (omConjE heapLoc (default : CoreExprMetadata) d0))
              (omResidualE heapLoc (default : CoreExprMetadata) oid rst tr)) := by
      simp only [omBodyE, allOfE, List.map_cons, List.cons_append, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    rw [hassemble]

/-! ## The checked `Heap.onlyModifies` entry -/

/-- A checked function related to the written `Heap.onlyModifies` and well typed
    over the default scopes, in a context binding the pinned `Locs.mem`, the
    generated `Heap..rows!` destructor and Core's `Bool.And`/`Bool.Or`/`select`,
    is the generated framing predicate for some descriptors, some residual sorts
    and some well-typed triggers. -/
theorem omFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function} {fields : List FieldInfo}
    (hrel : FuncAnnotRel aliases (omWrittenFn fields) f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hmemC : C.functions["Locs.mem"]?
      = some (memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc))
    (hrowsC : C.functions["Heap..rows!"]? = some heapRowsDtor)
    (handC : C.functions["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (horC : C.functions["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func)
    (hselC : C.functions["select"]? = some (Core.mapSelectFunc).func) :
    ∃ (otherIdTy restTy : LMonoTy) (tr : LExprM CoreLParams) (descs : List OMDesc),
      f'.toLFunc = omFn heapLoc (default : CoreExprMetadata) otherIdTy restTy tr descs ∧
      (∀ d ∈ descs, ∃ τ, LExpr.HasTypeA [refTy] d.trigger τ) ∧
      (∃ τ, LExpr.HasTypeA [otherIdTy, refTy] tr τ) := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ (omWrittenFn fields).output :: (omWrittenFn fields).inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : (omWrittenFn fields).output :: (omWrittenFn fields).inputs.values
        = [.bool, heapTy, heapTy, locsTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl | rfl
    · exact ⟨rfl, hafB⟩
    · exact ⟨rfl, hafH⟩
    · exact ⟨rfl, hafH⟩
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
      b.eraseTypes = (omWrittenBody fields).eraseTypes := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [omWrittenFn] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, omWrittenFn, Option.some.injEq] at hbody
      exact ⟨b, rfl, hbody⟩
  have hexpr := hwt.bodyTyped b hb
  rw [hout] at hexpr
  obtain ⟨hty, -, hsc⟩ := hexpr
  have hand := op_annot_collapse hsc handC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have hor := op_annot_collapse hsc horC (.arrow .bool (.arrow .bool .bool)) rfl rfl
  have hmem := op_annot_collapse hsc hmemC (.arrow locsTy bitsTy) rfl rfl
  have hrows := op_annot_collapse hsc hrowsC (.arrow heapTy mapRefRowTy) rfl rfl
  have hsel := select_annot_instance hsc hselC
  obtain ⟨oid, rst, tr, descs, hforced, hwits, hwres⟩ :=
    omBody_annots_forced fields hberase hty hand hor hmem hrows hsel
  refine ⟨oid, rst, tr, descs, ?_, hwits, hwres⟩
  have hbody' : f'.body
      = some (omBodyE heapLoc (default : CoreExprMetadata) oid rst tr descs) := by
    rw [hb, hforced]
  have hf' : f' = (omFn heapLoc (default : CoreExprMetadata) oid rst tr descs).toFunc := by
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

/-- `Heap.onlyModifies` of the checked program's runtime factory is the
    generated framing predicate, for some descriptors, some residual sorts and
    some well-typed triggers. -/
theorem om_lookup_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    ∃ (otherIdTy restTy : LMonoTy) (tr : LExprM CoreLParams) (descs : List OMDesc),
      (runtimeFactoryOf Core.Factory P'.decls)["Heap.onlyModifies"]?
        = some (omFn heapLoc (default : CoreExprMetadata) otherIdTy restTy tr descs) ∧
      (∀ d ∈ descs, ∃ τ, LExpr.HasTypeA [refTy] d.trigger τ) ∧
      (∃ τ, LExpr.HasTypeA [otherIdTy, refTy] tr τ) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info ++ (types ++ (storageTypes fields
      ++ (fields.mapIdx (fieldAccessors fields)).flatten)))
      ++ Decl.func (omWrittenFn fields) .empty ::
        ((supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
          ++ clientTail) := by
    rw [hq, storage_om_split]
    simp [List.append_assoc]
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have htake3 : (storageDecls fields).take 3 = storageTypes fields := rfl
  have hborne : TyconNamesBorne P' :=
    tycon_names_borne (info := info) (fields := fields) hpreRel hP'
      (fun d hd => List.mem_append_left _ hd)
      (fun d hd => List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ (htake3 ▸ hd))))
  have hfresh := aliases_fresh_of_borne hP' hpreWT hnodup hborne
  have hfresh7 : ∀ a ∈ aliasesAfterDecls pre' [], a.name ∉ heapSigTyconNames :=
    fun a ha hbad => hfresh a ha (List.mem_append_left _ hbad)
  -- the context entries the body collapses need
  have hsplitMem : supportDeclsBeforeHeap info ++ (types ++ (storageTypes fields
      ++ (fields.mapIdx (fieldAccessors fields)).flatten))
      = (supportDeclsBeforeHeap info).take 15 ++ Decl.func memWritten .empty ::
          ((supportDeclsBeforeHeap info).drop 16 ++ (types ++ (storageTypes fields
            ++ (fields.mapIdx (fieldAccessors fields)).flatten))) := by
    have h := congrArg
      (· ++ (types ++ (storageTypes fields ++ (fields.mapIdx (fieldAccessors fields)).flatten)))
      (supportDeclsBeforeHeap_mem_split info)
    simpa [List.append_assoc] using h
  have hmemC := checked_prefix_locsMem hsplitMem hpreRel hpreWT
  have hsplitStorage : supportDeclsBeforeHeap info ++ (types ++ (storageTypes fields
      ++ (fields.mapIdx (fieldAccessors fields)).flatten))
      = (supportDeclsBeforeHeap info ++ (types ++ (storageTypes fields).take 2))
        ++ heapDataDecl :: (fields.mapIdx (fieldAccessors fields)).flatten := by
    have h : storageTypes fields ++ (fields.mapIdx (fieldAccessors fields)).flatten
        = (storageTypes fields).take 2
          ++ heapDataDecl :: (fields.mapIdx (fieldAccessors fields)).flatten := by
      rw [← record_heap_eq]
      rfl
    rw [h]
    simp [List.append_assoc]
  have hrowsC := checked_prefix_heapRows hsplitStorage hpreRel hpreWT hP' hnodup hborne
  obtain ⟨oid, rst, tr, descs, hentry, hwits, hwres⟩ :=
    omFn_of_rel hfrel hfresh7 hfwt hmemC hrowsC (checked_prefix_boolAnd hpreWT)
      (checked_prefix_boolOr hpreWT) (checked_prefix_select hpreWT)
  refine ⟨oid, rst, tr, descs, ?_, hwits, hwres⟩
  have hf' : f'
      = (omFn heapLoc (default : CoreExprMetadata) oid rst tr descs).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "Heap.onlyModifies" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (omFn heapLoc (default : CoreExprMetadata) oid rst tr descs).toFunc md')
    (omFn heapLoc (default : CoreExprMetadata) oid rst tr descs) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Heap.onlyModifies" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-! ## The laws for the checked program -/

/-- The factory facts of the `Heap.onlyModifies` trio, discharged for the
    checked program's runtime factory: the framing predicate from the storage
    block's last declaration, the inclusion predicate from support position 21,
    and Core's boolean built-ins, which no later declaration disturbs. -/
theorem heapOnlyModifiesFacts_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    HeapOnlyModifiesFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  have hqsub : q.decls = supportDeclsBeforeHeap info ++ (types ++ (storageDecls fields
      ++ ((supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
        ++ clientTail))) := by
    rw [hq]
    simp [List.append_assoc]
  refine ⟨?_, ?_, runtimeFactoryOf_boolOr P'.decls, runtimeFactoryOf_boolAnd P'.decls,
    runtimeFactoryOf_boolImplies P'.decls⟩
  · obtain ⟨oid, rst, tr, descs, hlook, hwits, hwres⟩ := om_lookup_checked hck hana hq
    exact ⟨heapLoc, default, oid, rst, tr, descs, hlook, hwits, hwres⟩
  · obtain ⟨tr, hlook, hw⟩ := subset_lookup_checked hck hana hqsub
    exact ⟨heapLoc, default, tr, hlook, hw⟩

/-- Layer-2 `Heap.onlyModifies_refl`: the documented law — its requested axiom
    text verbatim — denotes `true` under every consistent interpretation of the
    checked program's runtime factory, for every typed program whose written
    declarations are the heap translation's output around the client's own
    (`hq`, the translator's shape).

    Carries `q.CFGAnalysesCorrect`; see
    `heapOMRefl_valid_checked_of_no_cfg` for structured-body clients. -/
theorem heapOMRefl_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawOMRefl md) (lawOMRefl_ty md) :=
  heapOMRefl_valid (heapOnlyModifiesFacts_checked hck hana hq) md

/-- Layer-2 `Heap.onlyModifies_sym`; see `heapOMRefl_valid_checked`. -/
theorem heapOMSym_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawOMSym md) (lawOMSym_ty md) :=
  heapOMSym_valid (heapOnlyModifiesFacts_checked hck hana hq) md

/-- Layer-2 `Heap.onlyModifies_trans`; see `heapOMRefl_valid_checked`. -/
theorem heapOMTrans_valid_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawOMTrans md) (lawOMTrans_ty md) :=
  heapOMTrans_valid (heapOnlyModifiesFacts_checked hck hana hq) md

/-- The corollary for structured-body clients: a program with no CFG bodies
    meets the analysis hypothesis outright. -/
theorem heapOMRefl_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawOMRefl md) (lawOMRefl_ty md) :=
  heapOMRefl_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-- See `heapOMRefl_valid_checked_of_no_cfg`. -/
theorem heapOMSym_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawOMSym md) (lawOMSym_ty md) :=
  heapOMSym_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-- See `heapOMRefl_valid_checked_of_no_cfg`. -/
theorem heapOMTrans_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawOMTrans md) (lawOMTrans_ty md) :=
  heapOMTrans_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq md

/-! ## Discharging `hnoctor` for the translator's output

The extensionality law (`locsExtensional_valid_checked`) carries the client
hypothesis `hnoctor`: no declaration after the support block flags a function
as a constructor. When the written program is the heap translation's output,
the generated segments discharge their own share — the storage block and the
after-heap support are written with the flag clear — leaving only the client's
own type declarations and tail. -/

/-- The storage block declares no constructor-flagged function: the type
    declarations carry no `Function` values, and the schema accessors and the
    framing predicate are written with the flag clear. -/
theorem storageDecls_no_constr (fields : List FieldInfo) :
    ∀ d ∈ storageDecls fields, ∀ f ∈ d.functions, f.isConstr = Bool.false := by
  intro d hd f hf
  have hd' : d ∈ storageTypes fields ∨ d ∈ (fields.mapIdx (fieldAccessors fields)).flatten
      ∨ d = Decl.func (omWrittenFn fields) .empty := by
    rw [storage_om_split] at hd
    rcases List.mem_append.mp hd with h | h
    · rcases List.mem_append.mp h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (List.mem_singleton.mp h))
  rcases hd' with h | h | rfl
  · simp only [storageTypes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · simp [Decl.functions] at hf
    · simp [Decl.functions, record] at hf
    · simp [Decl.functions, record] at hf
  · obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp h
    have hacc : ∀ d' ∈ l, ∀ g ∈ Decl.functions d', g.isConstr = Bool.false := by
      refine mem_mapIdx_shape
        (P := fun l : List Decl => ∀ d' ∈ l, ∀ g ∈ Decl.functions d', g.isConstr = Bool.false)
        (fun i a => ?_) hl
      intro d' hd' g hg
      simp only [fieldAccessors, List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl <;>
        · simp only [defined, Decl.functions, List.mem_cons, List.not_mem_nil, or_false] at hg
          subst hg
          rfl
    exact hacc d hdl f hf
  · simp only [Decl.functions, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    rfl

/-- The translation's own output declares no constructor-flagged function, so
    `hnoctor` reduces to the client's own segments. -/
theorem hnoctor_of_translated {types clientTail : List Decl} {fields : List FieldInfo}
    {b : Bool}
    (htypes : ∀ d ∈ types, ∀ f ∈ d.functions, f.isConstr = Bool.false)
    (hclient : ∀ d ∈ clientTail, ∀ f ∈ d.functions, f.isConstr = Bool.false) :
    ∀ d ∈ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail,
      ∀ f ∈ d.functions, f.isConstr = Bool.false := by
  have hafter : ∀ d ∈ supportDeclsAfterHeap, ∀ f ∈ d.functions,
      f.isConstr = Bool.false := by
    have hall : (supportDeclsAfterHeap.all
        fun d => d.functions.all fun f => !f.isConstr) = Bool.true := by rfl
    intro d hd f hf
    have hd' := List.all_eq_true.mp hall d hd
    have hf' := List.all_eq_true.mp hd' f hf
    simpa using hf'
  intro d hd
  rcases List.mem_append.mp hd with h1 | hclientm
  · rcases List.mem_append.mp h1 with h2 | hfil
    · rcases List.mem_append.mp h2 with hty | hsto
      · exact htypes d hty
      · exact storageDecls_no_constr fields d hsto
    · exact hafter d (List.mem_filter.mp hfil).1
  · exact hclient d hclientm

/-- Layer-2 `Locs.extensional` for the translator's full output shape: the
    generated segments discharge their share of `hnoctor`, leaving only the
    client's own type declarations and tail. -/
theorem locsExtensional_valid_checked_translated {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (htypes : ∀ d ∈ types, ∀ f ∈ d.functions, f.isConstr = Bool.false)
    (hclient : ∀ d ∈ clientTail, ∀ f ∈ d.functions, f.isConstr = Bool.false)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawExtensional md)
      (lawExtensional_ty md) := by
  have hq' : q.decls = supportDeclsBeforeHeap info
      ++ (types ++ storageDecls fields
        ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
        ++ clientTail) := by
    rw [hq]
    simp [List.append_assoc]
  exact locsExtensional_valid_checked hck hana hq'
    (hnoctor_of_translated htypes hclient) md

/-- The corollary for structured-body clients: a program with no CFG bodies
    meets the analysis hypothesis outright. -/
theorem locsExtensional_valid_checked_translated_of_no_cfg {options : VerifyOptions}
    {q P' : Program} {types clientTail : List Decl} {fields : List FieldInfo}
    {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail)
    (htypes : ∀ d ∈ types, ∀ f ∈ d.functions, f.isConstr = Bool.false)
    (hclient : ∀ d ∈ clientTail, ∀ f ∈ d.functions, f.isConstr = Bool.false)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawExtensional md)
      (lawExtensional_ty md) :=
  locsExtensional_valid_checked_translated hck
    (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq htypes hclient md

/- Axiom audit: the proofs use only the three standard axioms — no `sorryAx`,
no `Lean.ofReduceBool` (`native_decide`). The names are module-mangled because
`Valid` is not `public` upstream (see the NOTE in `MemNone.lean`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesChecked.0.Core.Heap.Proofs.DirectLaws.heapOMRefl_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapOMRefl_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesChecked.0.Core.Heap.Proofs.DirectLaws.heapOMSym_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapOMSym_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesChecked.0.Core.Heap.Proofs.DirectLaws.heapOMTrans_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapOMTrans_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesChecked.0.Core.Heap.Proofs.DirectLaws.heapOMRefl_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapOMRefl_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesChecked.0.Core.Heap.Proofs.DirectLaws.heapOMSym_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapOMSym_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesChecked.0.Core.Heap.Proofs.DirectLaws.heapOMTrans_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heapOMTrans_valid_checked_of_no_cfg

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesChecked.0.Core.Heap.Proofs.DirectLaws.locsExtensional_valid_checked_translated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsExtensional_valid_checked_translated

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifiesChecked.0.Core.Heap.Proofs.DirectLaws.locsExtensional_valid_checked_translated_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsExtensional_valid_checked_translated_of_no_cfg

end Core.Heap.Proofs.DirectLaws
