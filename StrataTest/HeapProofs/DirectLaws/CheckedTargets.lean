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
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.Languages.Core.Typing.Soundness.ProgramAnnotRel
import Strata.Util.HMapsProps
import all Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.TypeFactoryProps
import all Strata.DL.Lambda.FactoryProps
import all StrataTest.HeapProofs.DirectLaws.Pins
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedRigidity
import all StrataTest.HeapProofs.DirectLaws.CheckedWalk

/-! # Direct heap laws: the written targets and their checked entries

This module names the written (unannotated) law-target declarations of the
shipped heap prelude verbatim, locates them inside `supportDeclsBeforeHeap`,
and combines the rigidity inventory of `CheckedRigidity.lean`: for a checked
function `FuncAnnotRel`-related to a written target and `FuncWellTyped`, the
checked factory entry IS the layer-1 pin.

Because every declaration of `supportDeclsBeforeHeap` is a type constructor,
datatype or function — never a type synonym — the checked prefix before these
targets declares no aliases, so the alias-freshness hypothesis of the signature
rigidity holds vacuously there (`aliasesAfterDecls_nil_of_no_syn`). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis
open Strata.Util (HMap HMaps)

/-! ## The written `Locs.mem` -/

/-- The shipped `Locs.mem`, as `supportDeclsBase` writes it:
    `function Locs.mem(L : Locs, o : Ref, k : FieldId) : bool := Locs..bits!(L)(o)(k)`,
    unannotated, all metadata the synthesized heap location. -/
def memWritten : Function :=
  { name := ⟨"Locs.mem", ()⟩, typeArgs := [],
    inputs := [(⟨"L", ()⟩, locsTy), (⟨"o", ()⟩, refTy), (⟨"k", ()⟩, fieldIdTy)],
    output := .bool,
    body := some (.app heapLoc
      (.app heapLoc
        (.app heapLoc (.op heapLoc ⟨"Locs..bits!", ()⟩ none) (.read heapLoc ⟨"L", ()⟩ none))
        (.read heapLoc ⟨"o", ()⟩ none))
      (.read heapLoc ⟨"k", ()⟩ none)) }

/-- `Locs.mem` sits in the support block before the heap, after the schema's
    field-id datatype and the `Locs` datatype. -/
theorem supportDeclsBeforeHeap_mem_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 15 ++ Decl.func memWritten .empty ::
        (supportDeclsBeforeHeap info).drop 16 := by
  rfl

/-! ## No synonyms in the support block -/

/-- Whether a declaration is a type synonym. -/
private def isSynDecl : Decl → Bool
  | .type (.syn _) _ => Bool.true
  | _ => Bool.false

/-- A declaration whose synonym test is `false` is not a synonym declaration. -/
private theorem ne_syn_of_isSynDecl_false {d : Decl} (h : isSynDecl d = Bool.false) :
    ∀ ts md, d ≠ .type (.syn ts) md := by
  intro ts md he
  rw [he] at h
  simp [isSynDecl] at h

/-- No declaration of the support block before the heap is a type synonym. -/
theorem supportDeclsBeforeHeap_no_syn (info : HeapInfo) :
    ∀ d ∈ supportDeclsBeforeHeap info, ∀ ts md, d ≠ .type (.syn ts) md := by
  have hall : ((supportDeclsBeforeHeap info).all fun d => !isSynDecl d) = Bool.true := by rfl
  intro d hd ts md
  have hd' := List.all_eq_true.mp hall d hd
  simp only [Bool.not_eq_true'] at hd'
  exact ne_syn_of_isSynDecl_false hd' ts md

/-- Erasure keeps synonym-ness, so a checked declaration related to a written
    non-synonym is not a synonym. -/
theorem DeclAnnotRel_not_syn {aliases : List TypeAlias} {d d' : Decl}
    (h : DeclAnnotRel aliases d d') (hw : ∀ ts md, d ≠ .type (.syn ts) md) :
    ∀ ts md, d' ≠ .type (.syn ts) md := by
  obtain ⟨herase, -⟩ := h
  intro ts md he
  rw [he] at herase
  cases d with
  | type t md₂ =>
    cases t with
    | syn ts₂ => exact absurd rfl (hw ts₂ md₂)
    | data ds => simp [Decl.eraseAnnots, TypeDecl.eraseAnnots] at herase
    | con tc => simp [Decl.eraseAnnots, TypeDecl.eraseAnnots] at herase
  | ax a md₂ => simp [Decl.eraseAnnots] at herase
  | «lemma» l md₂ => simp [Decl.eraseAnnots] at herase
  | distinct n es md₂ => simp [Decl.eraseAnnots] at herase
  | proc p md₂ => simp [Decl.eraseAnnots] at herase
  | func f md₂ => simp [Decl.eraseAnnots] at herase
  | recFuncBlock fs md₂ => simp [Decl.eraseAnnots] at herase

/-- Pointwise transport of synonym-freeness along `DeclsAnnotRel`. -/
theorem DeclsAnnotRel_no_syn {aliases : List TypeAlias} {ds ds' : List Decl}
    (h : DeclsAnnotRel aliases ds ds')
    (hw : ∀ d ∈ ds, ∀ ts md, d ≠ .type (.syn ts) md) :
    ∀ d' ∈ ds', ∀ ts md, d' ≠ .type (.syn ts) md := by
  induction h with
  | nil => intro d' hd'; simp at hd'
  | cons hd hds ih =>
    rename_i dw dc dws dcs
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hmem
    · exact DeclAnnotRel_not_syn hd (hw _ (by simp))
    · exact ih (fun x hx => hw x (by simp [hx])) d' hmem

/-- A declaration list without synonyms accumulates no aliases. -/
theorem aliasesAfterDecls_nil_of_no_syn {pre : List Decl} {al : List TypeAlias}
    (h : ∀ d ∈ pre, ∀ ts md, d ≠ .type (.syn ts) md) :
    aliasesAfterDecls pre al = al := by
  induction pre generalizing al with
  | nil => rfl
  | cons d ds ih =>
    have hd : Decl.aliasesAfter al d = al := by
      cases d with
      | type t md =>
        cases t with
        | syn ts => exact absurd rfl (h _ (by simp) ts md)
        | data ds₂ => rfl
        | con tc => rfl
      | ax a md => rfl
      | «lemma» l md => rfl
      | distinct n es md => rfl
      | proc p md => rfl
      | func f md => rfl
      | recFuncBlock fs md => rfl
    show aliasesAfterDecls ds (Decl.aliasesAfter al d) = al
    rw [hd]
    exact ih (fun x hx => h x (by simp [hx]))

/-! ## The checked `Locs.mem` entry is the pin -/

/-- A checked function related to the written `Locs.mem` and well typed over the
    default scopes is the pinned annotated `Locs.mem` entry. -/
theorem memFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams} {f' : Function}
    (hrel : FuncAnnotRel aliases memWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f') :
    f'.toLFunc = memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ memWritten.output :: memWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : memWritten.output :: memWritten.inputs.values
        = [.bool, locsTy, refTy, fieldIdTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl | rfl
    · exact ⟨rfl, hafB⟩
    · exact ⟨rfl, hafL⟩
    · exact ⟨rfl, hafR⟩
    · exact ⟨rfl, hafF⟩
  obtain ⟨hname, hta, hconstr, hrec, hinputs, hout, hattr, hlem, hbody, hax, hpre, hmeas⟩ :=
    funcAnnotRel_forced hrel rfl hsig
  -- expression slots other than the body are empty
  have hax' : f'.axioms = [] := by
    have h : f'.axioms.map LExpr.eraseTypes = [] := hax
    exact List.map_eq_nil_iff.mp h
  have hpre' : f'.preconditions = [] := by
    have h : f'.preconditions.map (fun p => { p with expr := p.expr.eraseTypes }) = [] := hpre
    exact List.map_eq_nil_iff.mp h
  have hmeas' : f'.measure = none := by
    have h : f'.measure.map LExpr.eraseTypes = none := hmeas
    exact Option.map_eq_none_iff.mp h
  -- the body exists and erases to the written one
  obtain ⟨b, hb, hberase⟩ : ∃ b, f'.body = some b ∧
      b.eraseTypes = (memBody heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
        heapLoc).eraseTypes := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [memWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, memWritten, Option.map_some, Option.some.injEq] at hbody
      refine ⟨b, rfl, ?_⟩
      rw [hbody, memBody]
      repeat (first
        | rw [er_app (T := CoreLParams) (m := heapLoc)]
        | rw [er_op (T := CoreLParams) (m := heapLoc)]
        | rw [er_read (T := CoreLParams) (m := heapLoc)])
  -- the body is typed over the formals' scope
  have hexpr := hwt.bodyTyped b hb
  rw [hout] at hexpr
  obtain ⟨hty, -, hsc⟩ := hexpr
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope memWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  -- formal lookups
  have hfL : (funcScopes ts₀ f').find? ⟨"L", ()⟩ = some (.forAll [] locsTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hfo : (funcScopes ts₀ f').find? ⟨"o", ()⟩ = some (.forAll [] refTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hfk : (funcScopes ts₀ f').find? ⟨"k", ()⟩ = some (.forAll [] fieldIdTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  -- force the body
  have hforced : b = memBody heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc :=
    memBody_annots_forced hfL hfo hfk hberase hty hsc.fvarsDeclared
  -- assemble the entry
  have hbody' : f'.body = some (memBody heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc
      heapLoc) := by rw [hb, hforced]
  have hf' : f' = (memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc := by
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

/-- The checked program of an elaborated hosted client binds `Locs.mem` at its
    written position to exactly the pinned annotated entry: given a successful
    default-parameter `Core.typeCheck` run on a program whose declarations start
    with the support block, the checked declaration list splits at the `Locs.mem`
    position into the pin (as a function declaration), with the walk facts and
    the per-kind name distinctness alongside for the factory-lookup stage. -/
theorem checked_mem_entry {options : VerifyOptions} {q P' : Program} {rest : List Decl}
    {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    ∃ pre' md' post' C₁ C₂ Cfin,
      P'.decls = pre' ++
        Decl.func (memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md'
          :: post' ∧
      DeclsAnnotRel [] ((supportDeclsBeforeHeap info).take 15) pre' ∧
      DeclsWellTyped P' initTyContext ts₀ pre' C₁ ∧
      "Locs.mem" ∉ C₁.functions ∧
      FactoryExtendedBy (fun a g => g = a) C₁ C₂
        [memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc] ∧
      DeclsWellTyped P' C₂ ts₀ post' Cfin ∧
      (∀ k, (programNamesOfKind P' k).Nodup) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 15 ++ Decl.func memWritten .empty ::
      ((supportDeclsBeforeHeap info).drop 16 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_mem_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hnosyn : ∀ d ∈ (supportDeclsBeforeHeap info).take 15, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn)
  rw [haliases] at hfrel
  have hentry : f'.toLFunc = memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc :=
    memFn_of_rel hfrel (by intro a ha; simp at ha) hfwt
  have hf' : f' = (memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc := by
    have h := congrArg LFuncG.toFunc hentry
    exact h
  rw [hentry] at hext
  rw [hf'] at hP'
  have hnotin : "Locs.mem" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact ⟨pre', md', post', C₁, C₂, Cfin, hP', hpreRel, hpreWT, hnotin, hext, hpostWT, hnodup⟩

/-- `Locs.mem` of the checked program's runtime factory is the pinned annotated
    entry: for a successful default-parameter `Core.typeCheck` run on a program
    whose declarations start with the support block, looking up `"Locs.mem"` in
    `runtimeFactoryOf Core.Factory P'.decls` yields exactly `memFn` at the
    synthesized heap location. -/
theorem mem_lookup_checked {options : VerifyOptions} {q P' : Program} {rest : List Decl}
    {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["Locs.mem"]?
      = some (memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  obtain ⟨pre', md', post', C₁, C₂, Cfin, hP', hpreRel, hpreWT, hnotin, hext, hpostWT,
    hnodup⟩ := checked_mem_entry hck hana hq
  rw [hP']
  have h := runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
    (memFn heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Locs.mem" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)
  exact h

/-! ## The written `Locs` datatype block -/

/-- The single constructor of the shipped `Locs` datatype:
    `$__heap.mkFootprint(bits : Ref → FieldId → bool)`. -/
def locsCtor : LConstr Unit :=
  { name := ⟨"$__heap.mkFootprint", ()⟩,
    args := [(⟨"bits", ()⟩, bitsTy)],
    testerName := "Locs..is$__heap.mkFootprint" }

/-- The shipped `Locs` datatype, as `supportDeclsBase` writes it. -/
def locsDt : LDatatype Unit :=
  { name := "Locs", typeArgs := [], constrs := [locsCtor], constrs_ne := by simp }

/-- The shipped `Locs` mutual block (a single datatype). -/
def locsBlock : MutualDatatype Unit := [locsDt]

/-- The prefix before `Locs.none` sub-splits at the `Locs` datatype (position 14)
    followed by `Locs.mem` (position 15). -/
theorem take16_locs_split (info : HeapInfo) :
    (supportDeclsBeforeHeap info).take 16 =
      (supportDeclsBeforeHeap info).take 14 ++ Decl.type (.data locsBlock) .empty ::
        [Decl.func memWritten .empty] := by
  rfl

/-! ## The written `Locs.none` -/

/-- The shipped `Locs.none`, as `supportDeclsBase` writes it:
    `function Locs.none() : Locs := $__heap.mkFootprint(λ o : Ref. λ k : FieldId. false)`,
    binder domains written out, operators unannotated, all metadata the
    synthesized heap location. -/
def noneWritten : Function :=
  { name := ⟨"Locs.none", ()⟩, typeArgs := [], inputs := [], output := locsTy,
    body := some (.app heapLoc
      (.op heapLoc ⟨"$__heap.mkFootprint", ()⟩ none)
      (.abs heapLoc "o" (some refTy)
        (.abs heapLoc "k" (some fieldIdTy) (.const heapLoc (.boolConst false))))) }

/-- `Locs.none` sits in the support block right after `Locs.mem`. -/
theorem supportDeclsBeforeHeap_none_split (info : HeapInfo) :
    supportDeclsBeforeHeap info =
      (supportDeclsBeforeHeap info).take 16 ++ Decl.func noneWritten .empty ::
        (supportDeclsBeforeHeap info).drop 17 := by
  rfl

/-! ## The generated `Locs` factory entries, computed

`genBlockFactory` on the written block reduces to a `tryAddAll` of the five
generated entries (eliminator, constructor, tester, safe and unsafe destructor);
the lookups below read the constructor and the unsafe destructor off that list. -/

/-- The entry list `genBlockFactory` pushes for the `Locs` block, in generation
    order. -/
def locsGenList : List (LFunc CoreLParams) :=
  elimFuncs (T := CoreLParams) locsBlock default
    ++ locsBlock.flatMap (fun d => d.constrs.map (fun c => constrFunc (T := CoreLParams) c d))
    ++ locsBlock.flatMap (fun d => d.constrs.map
        (fun c => testerFunc (T := CoreLParams) locsBlock d c default))
    ++ locsBlock.flatMap (fun d => d.constrs.flatMap
        (fun c => destructorFuncs (T := CoreLParams) d c))
    ++ locsBlock.flatMap (fun d => d.constrs.flatMap
        (fun c => unsafeDestructorFuncs (T := CoreLParams) d c))

/-- `genBlockFactory` on the `Locs` block is `tryAddAll` of the generated entry
    list (the block is nonempty, so the guard falls through; definitional). -/
theorem genBlockFactory_locs_eq {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) locsBlock = .ok fgen) :
    (Lambda.FactoryG.default (T := CoreLParams)).tryAddAll locsGenList.toArray = .ok fgen := h

/-- The generated factory of the `Locs` block holds exactly the generated entry
    list, in order. -/
theorem genBlockFactory_locs_toList {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) locsBlock = .ok fgen) :
    fgen.toArray.toList = locsGenList := by
  have h' := genBlockFactory_locs_eq h
  unfold Lambda.FactoryG.tryAddAll at h'
  rw [← Array.foldlM_toList] at h'
  have h2 := Lambda.FactoryG.toList_toArray_foldlM_tryPush _ _ _ h'
  simpa using h2

/-- The generated factory binds the constructor name to the constructor entry. -/
theorem genBlockFactory_locs_ctor {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) locsBlock = .ok fgen) :
    fgen["$__heap.mkFootprint"]? = some (constrFunc (T := CoreLParams) locsCtor locsDt) := by
  rw [tryAddAll_getElem? (genBlockFactory_locs_eq h), default_getElem?_none, Option.none_or]
  rfl

/-- The generated factory binds `Locs..bits!` to the unsafe destructor entry. -/
theorem genBlockFactory_locs_bits {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) locsBlock = .ok fgen) :
    fgen["Locs..bits!"]?
      = some (Lambda.mkDestructorFunc (T := CoreLParams) locsDt locsCtor 0 ⟨"bits", ()⟩
          bitsTy false) := by
  rw [tryAddAll_getElem? (genBlockFactory_locs_eq h), default_getElem?_none, Option.none_or]
  rfl

/-- The generated unsafe destructor is the pinned `bitsFnShape`, at the generated
    argument name, the `evalIfConstr` attribute, and the generated projection
    evaluator. -/
theorem locs_bits_shape :
    Lambda.mkDestructorFunc (T := CoreLParams) locsDt locsCtor 0 ⟨"bits", ()⟩ bitsTy false
      = bitsFnShape ⟨"$__tvar0", ()⟩ #[.evalIfConstr 0]
          (fun _ _ => destructorConcreteEval (T := CoreLParams) locsDt locsCtor 0) := by
  rfl

/-- The generated evaluator projects the constructor argument out of any
    syntactic `$__heap.mkFootprint` application, whatever the metadata and
    annotation (structural computation on the call spine). -/
theorem locs_bits_selector (md : CoreExprMetadata) (oty : Option LMonoTy)
    (m₁ m₂ : CoreExprMetadata) (ann : Option LMonoTy) (arg : LExprM CoreLParams) :
    (fun (_ : CoreExprMetadata) (_ : Option LMonoTy) =>
        destructorConcreteEval (T := CoreLParams) locsDt locsCtor 0) md oty
      [.app m₁ (.op m₂ ⟨"$__heap.mkFootprint", ()⟩ ann) arg] = some arg := by
  rfl

/-! ## Reconstructing the checked `Locs` block

Erasure keeps datatype names, type parameters, constructor names, tester names
and argument names, and the constructor-argument-type relation alias-resolves
each written type — the identity at no aliases on the alias-free `bitsTy`. So
the checked block IS the written block. -/

/-- Extensionality for `LConstr`: componentwise (no proof fields). -/
private theorem lconstr_ext {c e : LConstr Unit} (h1 : c.name = e.name)
    (h2 : c.args = e.args) (h3 : c.testerName = e.testerName) : c = e := by
  cases c; cases e; simp_all

/-- Extensionality for `LDatatype`: componentwise (the nonemptiness proof is
    proof-irrelevant). -/
private theorem ldatatype_ext {d e : LDatatype Unit} (h1 : d.name = e.name)
    (h2 : d.typeArgs = e.typeArgs) (h3 : d.constrs = e.constrs) : d = e := by
  cases d; cases e; simp_all

/-- A checked declaration related to the written `Locs` block at no aliases is
    the written block itself, metadata included (erasure keeps declaration
    metadata). -/
theorem locsData_of_rel {d' : Decl}
    (h : DeclAnnotRel [] (Decl.type (.data locsBlock) .empty) d') :
    d' = Decl.type (.data locsBlock) .empty := by
  obtain ⟨herase, hm⟩ := h
  cases d' with
  | type t' md' =>
    cases t' with
    | con tc => exact hm.elim
    | syn ts => exact hm.elim
    | data ds' =>
      -- the erasure equation, split into the block part and the metadata part
      have herase' : Decl.type (TypeDecl.eraseAnnots (.data ds')) md'
          = Decl.type (TypeDecl.eraseAnnots (.data locsBlock)) .empty := herase
      injection herase' with h1 hmd
      subst hmd
      have h1' : TypeDecl.data (ds'.map LDatatype.eraseAnnots)
          = TypeDecl.data (locsBlock.map LDatatype.eraseAnnots) := h1
      injection h1' with h1''
      -- the checked block is a singleton whose erasure is the written one's
      cases ds' with
      | nil =>
        rw [show locsBlock.map LDatatype.eraseAnnots = [LDatatype.eraseAnnots locsDt] from rfl]
          at h1''
        exact absurd h1'' (by simp)
      | cons d₁ rest =>
        rw [List.map_cons,
          show locsBlock.map LDatatype.eraseAnnots = [LDatatype.eraseAnnots locsDt] from rfl]
          at h1''
        have h1c := List.cons.injEq .. |>.mp h1''
        obtain ⟨hdd, hrest⟩ := h1c
        obtain rfl : rest = [] := List.map_eq_nil_iff.mp hrest
        -- reconstruct the single datatype
        obtain ⟨nm₁, ta₁, cs₁, ne₁⟩ := d₁
        have hnm : nm₁ = locsDt.name := by
          have h := congrArg (fun (x : LDatatype Unit) => x.name) hdd
          exact h
        have hta : ta₁ = locsDt.typeArgs := by
          have h := congrArg (fun (x : LDatatype Unit) => x.typeArgs) hdd
          exact h
        have hcs : cs₁.map (fun c => { c with
              args := c.args.map (fun (p : CoreIdent × LMonoTy) => (p.1, LMonoTy.erased)) })
            = [{ name := ⟨"$__heap.mkFootprint", ()⟩,
                 args := [(⟨"bits", ()⟩, LMonoTy.erased)],
                 testerName := "Locs..is$__heap.mkFootprint" }] := by
          have h := congrArg (fun (x : LDatatype Unit) => x.constrs) hdd
          exact h
        cases cs₁ with
        | nil => simp at hcs
        | cons c₁ crest =>
          rw [List.map_cons] at hcs
          have hcc := List.cons.injEq .. |>.mp hcs
          obtain ⟨hce, hcrest⟩ := hcc
          obtain rfl : crest = [] := List.map_eq_nil_iff.mp hcrest
          obtain ⟨cn₁, ca₁, ct₁⟩ := c₁
          have hcn : cn₁ = ⟨"$__heap.mkFootprint", ()⟩ := by
            have h := congrArg (fun (x : LConstr Unit) => x.name) hce
            exact h
          have hct : ct₁ = "Locs..is$__heap.mkFootprint" := by
            have h := congrArg (fun (x : LConstr Unit) => x.testerName) hce
            exact h
          have hca : ca₁.map (fun (p : CoreIdent × LMonoTy) => (p.1, LMonoTy.erased))
              = [(⟨"bits", ()⟩, LMonoTy.erased)] := by
            have h := congrArg (fun (x : LConstr Unit) => x.args) hce
            exact h
          cases ca₁ with
          | nil => simp at hca
          | cons p prest =>
            obtain ⟨pn, pt⟩ := p
            rw [List.map_cons] at hca
            have hpp := List.cons.injEq .. |>.mp hca
            obtain ⟨hpe, hprest⟩ := hpp
            obtain rfl : prest = [] := List.map_eq_nil_iff.mp hprest
            have hpn : pn = ⟨"bits", ()⟩ := by
              have h := congrArg Prod.fst hpe
              exact h
            -- the constructor argument type, forced by alias resolution at []
            obtain ⟨-, -, -, -, -, -, hafBits⟩ :=
              aliasFree_heapTycons (aliases := []) (by intro a ha; simp at ha)
            have hm' : [pt] = (TypeDecl.constrTys locsBlock).map (resolveTy []) := hm
            rw [show (TypeDecl.constrTys locsBlock).map (resolveTy [])
                = [resolveTy [] bitsTy] from rfl,
              resolveTy_eq_self hafBits] at hm'
            have hpt : pt = bitsTy := (List.cons.injEq .. |>.mp hm').1
            -- assemble
            have hctor : (⟨cn₁, [(pn, pt)], ct₁⟩ : LConstr Unit) = locsCtor := by
              apply lconstr_ext
              · exact hcn
              · rw [hpn, hpt]; rfl
              · exact hct
            have hdt : (⟨nm₁, ta₁, [⟨cn₁, [(pn, pt)], ct₁⟩], ne₁⟩ : LDatatype Unit)
                = locsDt := by
              apply ldatatype_ext
              · exact hnm
              · exact hta
              · rw [hctor]; rfl
            rw [show (locsBlock : List (LDatatype Unit)) = [locsDt] from rfl, ← hdt]
  | ax a md₂ => exact hm.elim
  | «lemma» l md₂ => exact hm.elim
  | distinct n es md₂ => exact hm.elim
  | proc p md₂ => exact hm.elim
  | func f md₂ => exact hm.elim
  | recFuncBlock fs md₂ => exact hm.elim

/-! ## The checked `Locs.none` entry is the pin -/

/-- A checked function related to the written `Locs.none` and well typed over the
    default scopes, in a context binding `$__heap.mkFootprint` to its generated
    constructor entry, is the pinned annotated `Locs.none` entry. The
    constructor's monomorphic ground scheme collapses the body's one scheme
    instance, which forces every annotation of the body. -/
theorem noneFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams} {f' : Function}
    (hrel : FuncAnnotRel aliases noneWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hctor : C.functions["$__heap.mkFootprint"]?
      = some (constrFunc (T := CoreLParams) locsCtor locsDt)) :
    f'.toLFunc = noneFn heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ noneWritten.output :: noneWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : noneWritten.output :: noneWritten.inputs.values = [locsTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl
    exact ⟨rfl, hafL⟩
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
  -- the body exists and erases to the written one
  obtain ⟨b, hb, hberase⟩ : ∃ b, f'.body = some b ∧
      b.eraseTypes = (noneBody heapLoc heapLoc heapLoc heapLoc heapLoc).eraseTypes := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [noneWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, noneWritten, Option.map_some, Option.some.injEq] at hbody
      refine ⟨b, rfl, ?_⟩
      rw [hbody, noneBody]
      repeat (first
        | rw [er_app (T := CoreLParams) (m := heapLoc)]
        | rw [er_op (T := CoreLParams) (m := heapLoc)]
        | rw [er_abs (T := CoreLParams) (m := heapLoc)]
        | rw [er_const (T := CoreLParams) (m := heapLoc)])
  -- the body is typed; the constructor's scheme instance collapses
  have hexpr := hwt.bodyTyped b hb
  rw [hout] at hexpr
  obtain ⟨hty, -, hsc⟩ := hexpr
  have hfp : ∀ ty, (⟨"$__heap.mkFootprint", ()⟩, ty) ∈ LExpr.opAnnots b →
      ty = .arrow bitsTy locsTy := by
    intro ty hty'
    obtain ⟨f, xs, body, hf, htyf, τ, hsub⟩ := hsc.opsInstantiate _ ty hty'
    have hf2 : C.functions["$__heap.mkFootprint"]? = some f := hf
    obtain rfl : f = constrFunc (T := CoreLParams) locsCtor locsDt :=
      (Option.some.inj (hctor.symm.trans hf2)).symm
    have htyc : (constrFunc (T := CoreLParams) locsCtor locsDt).type
        = .ok (.forAll [] (.arrow bitsTy locsTy)) := rfl
    rw [htyc] at htyf
    injection htyf with hforall
    injection hforall with hxs hbody2
    rw [← hbody2] at hsub
    exact subst_ground_eq rfl hsub
  have hforced : b = noneBody heapLoc heapLoc heapLoc heapLoc heapLoc :=
    noneBody_annots_forced hberase hty hfp
  have hbody' : f'.body = some (noneBody heapLoc heapLoc heapLoc heapLoc heapLoc) := by
    rw [hb, hforced]
  have hf' : f' = (noneFn heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc := by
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

/-! ## The checked `Locs.none` and `Locs..bits!` runtime-factory entries -/

/-- The checked program of an elaborated hosted client binds `Locs.none` to the
    pinned generated entry and `Locs..bits!` to the generated unsafe destructor:
    the walk crosses the `Locs` datatype block (whose checked form is the written
    one), reads the constructor entry off the context to collapse the `Locs.none`
    body's scheme instance, and reads both runtime-factory bindings off their
    generating declarations (first occurrence binds). -/
theorem checked_locs_entries {options : VerifyOptions} {q P' : Program} {rest : List Decl}
    {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["Locs.none"]?
        = some (noneFn heapLoc heapLoc heapLoc heapLoc heapLoc) ∧
    (runtimeFactoryOf Core.Factory P'.decls)["Locs..bits!"]?
        = some (Lambda.mkDestructorFunc (T := CoreLParams) locsDt locsCtor 0 ⟨"bits", ()⟩
            bitsTy false) := by
  -- split the written program at the `Locs.none` target
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 16 ++ Decl.func noneWritten .empty ::
      ((supportDeclsBeforeHeap info).drop 17 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_none_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  -- no synonyms in the support prefix: no aliases anywhere on the walk
  have hnosyn16 : ∀ d ∈ (supportDeclsBeforeHeap info).take 16, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have haliases : aliasesAfterDecls pre' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hpreRel hnosyn16)
  rw [haliases] at hfrel
  -- sub-split the checked prefix at the `Locs` datatype block
  rw [take16_locs_split info] at hpreRel
  obtain ⟨pre₂', dx', post₂', hpre'eq, hrel14, hdx, hpost₂⟩ := DeclsAnnotRel_split hpreRel
  subst hpre'eq
  have hnosyn14 : ∀ d ∈ (supportDeclsBeforeHeap info).take 14, ∀ ts md,
      d ≠ .type (.syn ts) md :=
    fun d hd => supportDeclsBeforeHeap_no_syn info d (List.mem_of_mem_take hd)
  have hal14 : aliasesAfterDecls pre₂' [] = [] :=
    aliasesAfterDecls_nil_of_no_syn (DeclsAnnotRel_no_syn hrel14 hnosyn14)
  rw [hal14] at hdx
  obtain rfl : dx' = Decl.type (.data locsBlock) .empty := locsData_of_rel hdx
  -- walk the checked prefix through the datatype block
  obtain ⟨Ca, Cb, hpre₂WT, hdxWT, hpost₂WT⟩ := DeclsWellTyped_split hpreWT
  have hadd := DeclWellTyped_data_inv hdxWT
  obtain ⟨-, ds2, fgen, fs2, ks2, -, hfgen, -, -, -⟩ :=
    Lambda.LContext.addMutualBlock_ok_eq _ _ _ hadd
  have hctor_fgen := genBlockFactory_locs_ctor hfgen
  have hbits_fgen := genBlockFactory_locs_bits hfgen
  have hCb : Cb.functions["$__heap.mkFootprint"]?
      = some (constrFunc (T := CoreLParams) locsCtor locsDt) :=
    addMutualBlock_getElem?_new hadd hfgen hctor_fgen
  have hC₁ctor : C₁.functions["$__heap.mkFootprint"]?
      = some (constrFunc (T := CoreLParams) locsCtor locsDt) :=
    DeclsWellTyped_getElem?_preserved hpost₂WT hCb
  -- the checked `Locs.none` is the pin
  have hentry : f'.toLFunc = noneFn heapLoc heapLoc heapLoc heapLoc heapLoc :=
    noneFn_of_rel hfrel (by intro a ha; simp at ha) hfwt hC₁ctor
  have hf' : f' = (noneFn heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  constructor
  · -- the `Locs.none` lookup: first occurrence binds at the target declaration
    rw [hP', hf']
    have hnotin : "Locs.none" ∉ C₁.functions := by
      rw [hf'] at hmem
      exact hmem
    exact runtimeFactoryOf_first Core.Factory _ post'
      (Decl.func (noneFn heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
      (noneFn heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
      rfl
      (coreFactory_not_mem (by
        show ("Locs.none" : String) ∈ generatedHeapNames
        simp [generatedHeapNames]))
      (by
        simp only [List.append_nil]
        exact DeclsWellTyped_entry_names hpreWT hnotin)
  · -- the `Locs..bits!` lookup: first occurrence binds at the datatype block
    have hP'2 : P'.decls = pre₂' ++ Decl.type (.data locsBlock) .empty ::
        (post₂' ++
          Decl.func (noneFn heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md' :: post') := by
      rw [hP', hf']
      simp [List.append_assoc]
    rw [hP'2]
    have hdfe : declFactoryEntries (Decl.type (.data locsBlock) .empty)
        = fgen.toArray.toList := by
      simp only [declFactoryEntries, hfgen]
    have hbitsfresh : "Locs..bits!" ∉ Ca.functions :=
      addMutualBlock_name_fresh hadd hfgen hbits_fgen
    exact runtimeFactoryOf_first Core.Factory pre₂' _
      (Decl.type (.data locsBlock) .empty)
      (Lambda.mkDestructorFunc (T := CoreLParams) locsDt locsCtor 0 ⟨"bits", ()⟩ bitsTy false)
      (locsGenList.take 4) []
      (by
        rw [hdfe, genBlockFactory_locs_toList hfgen]
        rfl)
      (coreFactory_not_mem (by
        show ("Locs..bits!" : String) ∈ generatedHeapNames
        simp [generatedHeapNames]))
      (by
        intro hmemb
        rw [List.map_append] at hmemb
        rcases List.mem_append.mp hmemb with h1 | h2
        · exact DeclsWellTyped_entry_names hpre₂WT hbitsfresh h1
        · exact absurd h2 (by decide))

/-- `Locs.none` of the checked program's runtime factory is the pinned annotated
    entry. -/
theorem none_lookup_checked {options : VerifyOptions} {q P' : Program} {rest : List Decl}
    {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["Locs.none"]?
      = some (noneFn heapLoc heapLoc heapLoc heapLoc heapLoc) :=
  (checked_locs_entries hck hana hq).1

/-- `Locs..bits!` of the checked program's runtime factory is the generated
    unsafe destructor. -/
theorem bits_lookup_checked {options : VerifyOptions} {q P' : Program} {rest : List Decl}
    {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest) :
    (runtimeFactoryOf Core.Factory P'.decls)["Locs..bits!"]?
      = some (Lambda.mkDestructorFunc (T := CoreLParams) locsDt locsCtor 0 ⟨"bits", ()⟩
          bitsTy false) :=
  (checked_locs_entries hck hana hq).2

end Core.Heap.Proofs.DirectLaws
