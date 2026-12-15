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
import all Strata.Languages.Core.InstWellFormedSemanticsEval
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.TypeFactoryProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.IntBoolFactory
import all StrataTest.HeapProofs.DirectLaws.Pins
import all StrataTest.HeapProofs.DirectLaws.MemUnallocated
import all StrataTest.HeapProofs.DirectLaws.MemUnallocatedAt
import all StrataTest.HeapProofs.DirectLaws.NullUnallocated
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedRigidity
import all StrataTest.HeapProofs.DirectLaws.CheckedWalk
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets
import all StrataTest.HeapProofs.DirectLaws.CheckedAllocTargets

/-! # Direct heap laws: the after-heap wrapper targets

The three wrapper targets the layer-2 laws read: `Heap.allocated`,
`Locs.unallocated` and `Locs.unallocatedAt`, written in `supportDeclsAfterHeap`
(indices 0, 3 and 4) and placed in the elaborated program after the client's
hoisted schema types and the storage block. Three mechanisms are specific to
these positions.

**Filter positions.** The elaborator ships
`supportDeclsAfterHeap.filter (callSites-test || not-Heap.new)`. `Heap.new` is
the block's only procedure and its LAST element, so for every non-procedure
element the keep-test is `b || true = true` and the filtered list is the take-6
prefix followed by a conditional `[Heap.new]` — the prefix before each wrapper
is unconditional (`afterHeap_split0/3/4`, by `cases b <;> rfl`).

**Alias freshness.** The wrappers sit after the client's schema types, which may
contain type synonyms, so the checked-walk aliases need not be `[]`. Every
alias originates from a checked synonym declaration (`aliasesAfterDecls_origin`),
and no synonym can bear a heap tycon name: for `bool`/`arrow`/`Map` the walk's
`type_syn` step forbids names already known, known types only grow along the
walk, and the builtins are known from `initTyContext`
(`DeclsWellTyped_no_syn_known`); for the six generated type names a synonym
would duplicate the generated datatype's name among the checked program's
type-kind names, against the checker's per-kind `Nodup`
(`no_alias_named` + `TyconNamesBorne`).

**The `Heap..alloc!` collapse.** The wrapper bodies' one non-forced annotation
instantiates the scheme of `Heap..alloc!` — the generated unsafe destructor of
the storage block's `Heap` record, a schema-INDEPENDENT single-constructor
datatype (`record "Heap" [...]`, `storage_split`). The datatype
machinery reads the destructor's entry off the `addMutualBlock` step
(`checked_prefix_heapAlloc`); its monomorphic ground scheme
`.arrow heapTy allocTy` collapses the annotation (`op_annot_collapse`), and
`wrapBody1/2_annots_forced` force the rest of the body. The one place the
generator's `Array` operations block definitional reduction (`Array.map` inside
`record`/`buildLConstrs`) is crossed once by `record_heap_eq`, through simp's
to-`List` lemmas. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis
open Strata.Util (HMap HMaps)

/-! ## The written wrappers, as literals -/

/-- The shipped `Heap.allocated`, as `supportDeclsAfterHeap` writes it:
    `Heap.allocated(h : Heap, r : Ref) : bool := $__heap.Alloc.allocated(Heap..alloc!(h), r)`,
    operators unannotated, all metadata the synthesized heap location. -/
def heapAllocatedWritten : Function :=
  { name := ⟨"Heap.allocated", ()⟩, typeArgs := [],
    inputs := [(⟨"h", ()⟩, heapTy), (⟨"r", ()⟩, refTy)], output := .bool,
    body := some (.app heapLoc
      (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
        (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none) (.read heapLoc ⟨"h", ()⟩ none)))
      (.read heapLoc ⟨"r", ()⟩ none)) }

/-- The shipped `Locs.unallocated`:
    `Locs.unallocated(h : Heap) : Locs := $__heap.Alloc.unallocated(Heap..alloc!(h))`. -/
def locsUnallocWritten : Function :=
  { name := ⟨"Locs.unallocated", ()⟩, typeArgs := [],
    inputs := [(⟨"h", ()⟩, heapTy)], output := locsTy,
    body := some (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.unallocated", ()⟩ none)
      (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none) (.read heapLoc ⟨"h", ()⟩ none))) }

/-- The shipped `Locs.unallocatedAt`:
    `Locs.unallocatedAt(h : Heap, k : FieldId) : Locs
       := $__heap.Alloc.unallocatedAt(Heap..alloc!(h), k)`. -/
def locsUnallocAtWritten : Function :=
  { name := ⟨"Locs.unallocatedAt", ()⟩, typeArgs := [],
    inputs := [(⟨"h", ()⟩, heapTy), (⟨"k", ()⟩, fieldIdTy)], output := locsTy,
    body := some (.app heapLoc
      (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.unallocatedAt", ()⟩ none)
        (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none) (.read heapLoc ⟨"h", ()⟩ none)))
      (.read heapLoc ⟨"k", ()⟩ none)) }

/-! ## The filtered after-heap block splits at each wrapper

`Heap.new` is the block's only procedure and its last element; every other
element's keep-test reduces to `b || true`. With the Boolean decided, both
sides compute. -/

/-- The filtered block splits at `Heap.allocated` (index 0). -/
theorem afterHeap_split0 (b : Bool) :
    (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      = Decl.func heapAllocatedWritten .empty ::
          ((supportDeclsAfterHeap.take 6).drop 1
            ++ (if b then supportDeclsAfterHeap.drop 6 else [])) := by
  cases b <;> rfl

/-- The filtered block splits at `Locs.unallocated` (index 3), with
    `Locs.unallocatedAt` (index 4) spelled out right after it. -/
theorem afterHeap_split3 (b : Bool) :
    (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      = supportDeclsAfterHeap.take 3
        ++ Decl.func locsUnallocWritten .empty ::
          (Decl.func locsUnallocAtWritten .empty ::
            ((supportDeclsAfterHeap.take 6).drop 5
              ++ (if b then supportDeclsAfterHeap.drop 6 else []))) := by
  cases b <;> rfl

/-- The filtered block splits at `Locs.unallocatedAt` (index 4). -/
theorem afterHeap_split4 (b : Bool) :
    (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      = supportDeclsAfterHeap.take 4
        ++ Decl.func locsUnallocAtWritten .empty ::
          ((supportDeclsAfterHeap.take 6).drop 5
            ++ (if b then supportDeclsAfterHeap.drop 6 else [])) := by
  cases b <;> rfl

/-! ## The storage block's Heap record -/

/-- The storage `Heap` record's constructor, as `storageTypes` generates it:
    allocation state plus the row table. Schema-independent. -/
def heapCtor : LConstr Unit :=
  { name := ⟨"$__heap.MkHeap", ()⟩,
    args := [(⟨"alloc", ()⟩, allocTy),
             (⟨"rows", ()⟩, .tcons "Map" [refTy, .tcons "$__heapRow" []])],
    testerName := "Heap..is$__heap.MkHeap" }

/-- The storage `Heap` datatype. -/
def heapDt : LDatatype Unit :=
  { name := "Heap", typeArgs := [], constrs := [heapCtor], constrs_ne := by simp }

/-- The storage `Heap` mutual block (a single datatype). -/
def heapBlock : MutualDatatype Unit := [heapDt]

/-- The storage `Heap` declaration. -/
def heapDataDecl : Decl := .type (.data heapBlock) .empty

/-- The `record` helper applied to the Heap slots is the literal Heap record:
    the one bridge through the generator's `Array` operations (`Array.map` does
    not reduce definitionally), crossed once by simp's to-`List` lemmas. -/
theorem record_heap_eq :
    Core.Heap.Concrete.record "Heap" "$__heap.MkHeap"
      [("alloc", allocTy), ("rows", LMonoTy.tcons "Map" [refTy, .tcons "$__heapRow" []])]
      = heapDataDecl := by
  unfold Core.Heap.Concrete.record Strata.buildLConstrs
  simp only [List.map_toArray, List.map_cons, List.map_nil, List.head!]
  rfl

/-- The storage block splits at the Heap record (index 2 — after the residual
    sort and the schema-parametric row record, before the schema-parametric
    accessors). -/
theorem storage_split (fields : List FieldInfo) :
    storageDecls fields
      = (storageDecls fields).take 2 ++ heapDataDecl :: (storageDecls fields).drop 3 := by
  rw [← record_heap_eq]
  rfl

/-! ## The generated Heap factory entries -/

/-- The entry list `genBlockFactory` pushes for the `Heap` block, in generation
    order (eliminator, constructor, tester, two safe and two unsafe
    destructors). -/
def heapGenList : List (LFunc CoreLParams) :=
  elimFuncs (T := CoreLParams) heapBlock default
    ++ heapBlock.flatMap (fun d => d.constrs.map (fun c => constrFunc (T := CoreLParams) c d))
    ++ heapBlock.flatMap (fun d => d.constrs.map
        (fun c => testerFunc (T := CoreLParams) heapBlock d c default))
    ++ heapBlock.flatMap (fun d => d.constrs.flatMap
        (fun c => destructorFuncs (T := CoreLParams) d c))
    ++ heapBlock.flatMap (fun d => d.constrs.flatMap
        (fun c => unsafeDestructorFuncs (T := CoreLParams) d c))

/-- `genBlockFactory` on the `Heap` block is `tryAddAll` of the generated entry
    list (definitional). -/
theorem genBlockFactory_heap_eq {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) heapBlock = .ok fgen) :
    (Lambda.FactoryG.default (T := CoreLParams)).tryAddAll heapGenList.toArray = .ok fgen := h

/-- The generated unsafe destructor `Heap..alloc!`, projecting the allocation
    state out of the Heap record (argument index 0). -/
def heapAllocDtor : LFunc CoreLParams :=
  Lambda.mkDestructorFunc (T := CoreLParams) heapDt heapCtor 0 ⟨"alloc", ()⟩ allocTy false

/-- The generated factory binds `Heap..alloc!` to the unsafe destructor entry. -/
theorem genBlockFactory_heap_alloc {fgen : Lambda.Factory CoreLParams}
    (h : genBlockFactory (T := CoreLParams) heapBlock = .ok fgen) :
    fgen["Heap..alloc!"]? = some heapAllocDtor := by
  rw [tryAddAll_getElem? (genBlockFactory_heap_eq h), default_getElem?_none, Option.none_or]
  rfl

/-- The destructor's scheme is monomorphic and ground: `Heap → $__heapAlloc`. -/
theorem heapAllocDtor_type :
    heapAllocDtor.type = .ok (.forAll [] (.arrow heapTy allocTy)) := by
  rfl

/-! ## Alias freshness, mechanism 1: alias origin and name transport -/

/-- Every alias accumulated over a declaration list, beyond the initial ones,
    originates from a type-synonym declaration of the list bearing its name. -/
theorem aliasesAfterDecls_origin {ds : List Decl} {al : List TypeAlias} {a : TypeAlias}
    (ha : a ∈ aliasesAfterDecls ds al) :
    a ∈ al ∨ ∃ ts md, Decl.type (.syn ts) md ∈ ds ∧ a.name = ts.name := by
  induction ds generalizing al with
  | nil => exact .inl ha
  | cons d ds ih =>
    have ha' : a ∈ aliasesAfterDecls ds (d.aliasesAfter al) := ha
    rcases ih ha' with h1 | h2
    · cases d with
      | type t md =>
        cases t with
        | syn ts =>
          rcases List.mem_cons.mp h1 with rfl | h3
          · exact .inr ⟨ts, md, by simp, rfl⟩
          · exact .inl h3
        | con tc => exact .inl h1
        | data dds => exact .inl h1
      | ax a2 md => exact .inl h1
      | «lemma» l md => exact .inl h1
      | distinct n2 es md => exact .inl h1
      | proc p md => exact .inl h1
      | func f md => exact .inl h1
      | recFuncBlock fs md => exact .inl h1
    · obtain ⟨ts, md, hmem, hname⟩ := h2
      exact .inr ⟨ts, md, List.mem_cons_of_mem _ hmem, hname⟩

/-- A synonym declaration's one declared name. -/
theorem names_syn (ts : TypeSynonym) (md : MetaData Core.Expression) :
    Decl.names (.type (.syn ts) md) = [⟨ts.name, ()⟩] := by rfl

/-- Erasure keeps every name a type declaration declares. -/
theorem typeDecl_names_eraseAnnots (t : TypeDecl) :
    (TypeDecl.eraseAnnots t).names = t.names := by
  cases t with
  | con tc => rfl
  | syn ts => rfl
  | data ds =>
    show (ds.map LDatatype.eraseAnnots).map _ = ds.map _
    rw [List.map_map]
    apply List.map_congr_left
    intro d _
    rfl

/-- A member of the written list has a related checked member (at the aliases
    the relation accumulates up to its position). -/
theorem DeclsAnnotRel_mem {al : List TypeAlias} {ds ds' : List Decl}
    (h : DeclsAnnotRel al ds ds') {w : Decl} (hw : w ∈ ds) :
    ∃ al' x, x ∈ ds' ∧ DeclAnnotRel al' w x := by
  induction h with
  | nil => simp at hw
  | cons hd hds ih =>
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact ⟨_, _, by simp, hd⟩
    · obtain ⟨al', x, hx, hrel⟩ := ih hmem
      exact ⟨al', x, List.mem_cons_of_mem _ hx, hrel⟩

/-! ## Alias freshness, mechanism 2: known types only grow along the walk -/

/-- Adding an identifier keeps every present name present. -/
theorem addWithError_contains_mono {IDMeta : Type} {m m' : Lambda.Identifiers IDMeta}
    {x : Lambda.Identifier IDMeta} {f : Strata.Pipeline.Message}
    (h : Lambda.Identifiers.addWithError m x f = .ok m') {n : String}
    (hn : Std.HashMap.contains m n = Bool.true) : Std.HashMap.contains m' n = Bool.true := by
  have hpair : m.containsThenInsertIfNew x.name x.metadata
      = (Std.HashMap.contains m x.name, Std.HashMap.insertIfNew m x.name x.metadata) := by
    refine Prod.ext ?_ ?_
    · exact Std.HashMap.containsThenInsertIfNew_fst
    · exact Std.HashMap.containsThenInsertIfNew_snd
  unfold Lambda.Identifiers.addWithError at h
  simp only [hpair] at h
  cases hc : Std.HashMap.contains m x.name with
  | true => simp [hc] at h
  | false =>
    simp only [hc, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
    subst h
    rw [Std.HashMap.contains_insertIfNew]
    simp [hn]

/-- Registering a datatype block's known types keeps every present name
    present. -/
theorem knownTypes_foldlM_add_mono (block : List (LDatatype Unit))
    {ks ks' : Lambda.KnownTypes}
    (h : block.foldlM (fun ks (d : LDatatype Unit) => ks.add d.toKnownType) ks = .ok ks')
    {n : String} (hn : Std.HashMap.contains ks n = Bool.true) :
    Std.HashMap.contains ks' n = Bool.true := by
  induction block generalizing ks with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hn
  | cons d ds ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hadd : ks.add d.toKnownType with
    | error e => rw [hadd] at h; exact absurd h (by simp)
    | ok ks₂ =>
      rw [hadd] at h
      unfold Lambda.Identifiers.add at hadd
      exact ih h (addWithError_contains_mono hadd hn)

/-- Registering one known type keeps every present name present. -/
theorem addKnownTypeWithError_knownTypes_mono {C C' : LContext CoreLParams}
    {k : KnownType} {f : Strata.Pipeline.Message}
    (h : C.addKnownTypeWithError k f = .ok C') {n : String}
    (hn : C.knownTypes.containsName n = Bool.true) :
    C'.knownTypes.containsName n = Bool.true := by
  unfold LContext.addKnownTypeWithError at h
  simp only [bind, Except.bind] at h
  cases hadd : C.knownTypes.addWithError k f with
  | error e => rw [hadd] at h; exact absurd h (by simp)
  | ok ks₂ =>
    rw [hadd] at h
    simp only [Except.ok.injEq] at h
    subst h
    show Std.HashMap.contains ks₂ n = Bool.true
    unfold Lambda.KnownTypes.addWithError at hadd
    exact addWithError_contains_mono hadd hn

/-- A typed declaration step keeps every known type name known. -/
theorem DeclWellTyped_knownTypes_mono {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (h : DeclWellTyped P C ts d C') {n : String}
    (hn : C.knownTypes.containsName n = Bool.true) :
    C'.knownTypes.containsName n = Bool.true := by
  cases h with
  | type_con _ _ _ _ hadd => exact addKnownTypeWithError_knownTypes_mono hadd hn
  | type_syn _ _ _ _ _ _ => exact hn
  | type_data _ _ _ _ hadd =>
    obtain ⟨-, ds2, fgen, fs2, ks2, -, -, -, hks, rfl⟩ :=
      Lambda.LContext.addMutualBlock_ok_eq _ _ _ hadd
    show Std.HashMap.contains ks2 n = Bool.true
    exact knownTypes_foldlM_add_mono _ hks hn
  | ax _ _ _ _ _ => exact hn
  | «lemma» _ _ _ _ _ _ => exact hn
  | distinct _ _ _ _ _ _ => exact hn
  | proc _ _ _ _ => exact hn
  | func _ _ _ _ hrec hmem hwt hext => rw [hext.knownTypes_eq]; exact hn
  | recFuncBlock _ _ _ _ _ _ _ hne hmem hnoinline hstubs hfull hextStub hext hwts hrec' =>
    rw [hext.knownTypes_eq]; exact hn

/-- No synonym of a typed declaration list bears a name already known at the
    list's start: the synonym's own step forbids it, and known types only
    grow. -/
theorem DeclsWellTyped_no_syn_known {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} (h : DeclsWellTyped P C ts ds C') :
    ∀ {ts' : TypeSynonym} {md : MetaData Core.Expression},
      Decl.type (.syn ts') md ∈ ds →
      ∀ {n : String}, C.knownTypes.containsName n = Bool.true → ts'.name ≠ n := by
  induction h with
  | nil _ _ =>
    intro ts' md hmem
    simp at hmem
  | cons Cx Cmid _ _ _ _ h1 h2 ih =>
    intro ts' md hmem n hn
    rcases List.mem_cons.mp hmem with heq | hmem'
    · rw [← heq] at h1
      have hknown : ¬ Cx.knownTypes.containsName ts'.name = Bool.true := by
        cases h1
        assumption
      intro he
      rw [he] at hknown
      exact hknown hn
    · exact ih hmem' (DeclWellTyped_knownTypes_mono h1 hn)

/-- The builtin known-type names the heap signatures use, read off
    `initTyContext`'s registered list. -/
theorem initTyContext_known_builtin (n : String)
    (h : (((Core.KnownLTys.map (fun ty => ty.toKnownType!)).map
        (fun x => (x.name, x.arity))).map Prod.fst).contains n = Bool.true) :
    initTyContext.knownTypes.containsName n = Bool.true := by
  show Std.HashMap.contains
    (Lambda.makeKnownTypes (Core.KnownLTys.map (fun ty => ty.toKnownType!))) n = Bool.true
  unfold Lambda.makeKnownTypes
  rw [Std.HashMap.contains_ofList]
  exact h

/-- `bool` is a builtin known type name. -/
theorem initTyContext_known_bool : initTyContext.knownTypes.containsName "bool" = Bool.true :=
  initTyContext_known_builtin "bool" (by decide)

/-- `arrow` is a builtin known type name. -/
theorem initTyContext_known_arrow :
    initTyContext.knownTypes.containsName "arrow" = Bool.true :=
  initTyContext_known_builtin "arrow" (by decide)

/-- `Map` is a builtin known type name. -/
theorem initTyContext_known_Map : initTyContext.knownTypes.containsName "Map" = Bool.true :=
  initTyContext_known_builtin "Map" (by decide)

/-! ## Alias freshness, mechanism 3: per-kind name distinctness -/

/-- An element of a duplicate-free flattening is produced by only one list
    element. -/
theorem mem_flatMap_unique {α β : Type} {l : List α} {f : α → List β}
    (h : (l.flatMap f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y)
    {b : β} (hbx : b ∈ f x) (hby : b ∈ f y) : False := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  rw [List.flatMap_append, List.flatMap_cons] at h
  have hy' : y ∈ s ++ t := by
    rcases List.mem_append.mp hy with h1 | h2
    · exact List.mem_append_left _ h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact absurd rfl hxy
      · exact List.mem_append_right _ h3
  rcases List.mem_append.mp hy' with hys | hyt
  · have hnd := (List.nodup_append.mp h).2.2
    exact hnd b (List.mem_flatMap.mpr ⟨y, hys, hby⟩) b (List.mem_append_left _ hbx) rfl
  · have hnd := List.nodup_append.mp (List.nodup_append.mp h).2.1
    exact hnd.2.2 b hbx b (List.mem_flatMap.mpr ⟨y, hyt, hby⟩) rfl

/-- Whether a declaration is a datatype block. -/
def isDataDecl : Decl → Bool
  | .type (.data _) _ => Bool.true
  | _ => Bool.false

/-- A `true` datatype test exposes the block. -/
theorem isDataDecl_eq {d : Decl} (h : isDataDecl d = Bool.true) :
    ∃ blk md, d = Decl.type (.data blk) md := by
  cases d with
  | type t md =>
    cases t with
    | con tc => simp [isDataDecl] at h
    | syn ts => simp [isDataDecl] at h
    | data blk => exact ⟨blk, md, rfl⟩
  | ax a md => simp [isDataDecl] at h
  | «lemma» l md => simp [isDataDecl] at h
  | distinct n es md => simp [isDataDecl] at h
  | proc p md => simp [isDataDecl] at h
  | func f md => simp [isDataDecl] at h
  | recFuncBlock fs md => simp [isDataDecl] at h

/-- The six generated type names whose bearers block synonyms of that name. -/
def tyconBorneNames : List String :=
  ["Locs", "Ref", "FieldId", "Heap", "$__heapAlloc", "$__heapRow"]

/-- Each listed name is borne by a checked datatype declaration of the checked
    program. -/
def TyconNamesBorne (P' : Program) : Prop :=
  ∀ n ∈ tyconBorneNames,
    ∃ x, x ∈ P'.decls ∧ (∃ blk mdx, x = Decl.type (.data blk) mdx) ∧
      (⟨n, ()⟩ : Expression.Ident) ∈ x.names

/-- A positional read of a written datatype declaration bearing a name. -/
theorem written_borne_at {l : List Decl} {i : Nat} {n : String}
    (h : (l[i]?).map (fun d => (Decl.names d, declNameKind d, isDataDecl d))
      = some ([⟨n, ()⟩], .type, Bool.true)) :
    ∃ w, w ∈ l ∧ (∃ blk md, w = Decl.type (.data blk) md) ∧
      (⟨n, ()⟩ : Expression.Ident) ∈ w.names := by
  cases hget : l[i]? with
  | none => rw [hget] at h; simp at h
  | some w =>
    rw [hget] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hnames, hkind, hdata⟩ := h
    refine ⟨w, List.mem_of_getElem? hget, isDataDecl_eq hdata, ?_⟩
    rw [hnames]
    exact List.mem_singleton.mpr rfl

/-- A checked declaration related to a written datatype bearer bears the same
    names and is a datatype. -/
theorem checked_borne_of_written {pre pre' : List Decl}
    (hrel : DeclsAnnotRel [] pre pre') {w : Decl} (hw : w ∈ pre)
    (hwdata : ∃ blk md, w = Decl.type (.data blk) md)
    {n : String} (hwname : (⟨n, ()⟩ : Expression.Ident) ∈ w.names) :
    ∃ x, x ∈ pre' ∧ (∃ blk mdx, x = Decl.type (.data blk) mdx) ∧
      (⟨n, ()⟩ : Expression.Ident) ∈ x.names := by
  obtain ⟨blk, md, rfl⟩ := hwdata
  obtain ⟨al', x, hx, hrelx⟩ := DeclsAnnotRel_mem hrel hw
  obtain ⟨herase, hm⟩ := hrelx
  cases x with
  | type t' mdx =>
    cases t' with
    | con tc => exact hm.elim
    | syn ts => exact hm.elim
    | data ds' =>
      refine ⟨_, hx, ⟨ds', mdx, rfl⟩, ?_⟩
      have h2 : Decl.type (TypeDecl.eraseAnnots (.data ds')) mdx
          = Decl.type (TypeDecl.eraseAnnots (.data blk)) md := herase
      injection h2 with h3 hmd
      have h4 : (TypeDecl.eraseAnnots (.data ds')).names
          = (TypeDecl.eraseAnnots (.data blk)).names := by rw [h3]
      rw [typeDecl_names_eraseAnnots, typeDecl_names_eraseAnnots] at h4
      show (⟨n, ()⟩ : Expression.Ident) ∈ TypeDecl.names (.data ds')
      rw [h4]
      exact hwname
  | ax a mdx => exact hm.elim
  | «lemma» l mdx => exact hm.elim
  | distinct n2 es mdx => exact hm.elim
  | proc p mdx => exact hm.elim
  | func f mdx => exact hm.elim
  | recFuncBlock fs mdx => exact hm.elim

/-- The written support block bears `Ref` (index 2). -/
theorem supportDecls_ref_at (info : HeapInfo) :
    ((supportDeclsBeforeHeap info)[2]?).map
      (fun d => (Decl.names d, declNameKind d, isDataDecl d))
      = some ([⟨"Ref", ()⟩], .type, Bool.true) := by rfl

/-- The written support block bears `$__heapAlloc` (index 5). -/
theorem supportDecls_alloc_at (info : HeapInfo) :
    ((supportDeclsBeforeHeap info)[5]?).map
      (fun d => (Decl.names d, declNameKind d, isDataDecl d))
      = some ([⟨"$__heapAlloc", ()⟩], .type, Bool.true) := by rfl

/-- The written support block bears `FieldId` (index 13, the schema's field-id
    datatype — its constructors are schema-parametric, its name is not). -/
theorem supportDecls_fieldId_at (info : HeapInfo) :
    ((supportDeclsBeforeHeap info)[13]?).map
      (fun d => (Decl.names d, declNameKind d, isDataDecl d))
      = some ([⟨"FieldId", ()⟩], .type, Bool.true) := by rfl

/-- The written support block bears `Locs` (index 14). -/
theorem supportDecls_locs_at (info : HeapInfo) :
    ((supportDeclsBeforeHeap info)[14]?).map
      (fun d => (Decl.names d, declNameKind d, isDataDecl d))
      = some ([⟨"Locs", ()⟩], .type, Bool.true) := by rfl

/-- The written storage block bears `$__heapRow` (index 1, the schema-parametric
    row record — its name is not parametric). -/
theorem storageDecls_row_at (fields : List FieldInfo) :
    ((storageDecls fields)[1]?).map
      (fun d => (Decl.names d, declNameKind d, isDataDecl d))
      = some ([⟨"$__heapRow", ()⟩], .type, Bool.true) := by rfl

/-- The written storage block bears `Heap` (index 2). -/
theorem storageDecls_heap_at (fields : List FieldInfo) :
    ((storageDecls fields)[2]?).map
      (fun d => (Decl.names d, declNameKind d, isDataDecl d))
      = some ([⟨"Heap", ()⟩], .type, Bool.true) := by
  rw [show (storageDecls fields)[2]? = some heapDataDecl from by
    rw [storage_split fields]
    rfl]
  rfl

/-- The written storage block's leading three declarations bear `$__heapRow`
    at index 1 (as `storageDecls_row_at`, stable under `take 3`). -/
theorem storageTake3_row_at (fields : List FieldInfo) :
    ((((storageDecls fields).take 3))[1]?).map
      (fun d => (Decl.names d, declNameKind d, isDataDecl d))
      = some ([⟨"$__heapRow", ()⟩], .type, Bool.true) := by rfl

/-- The written storage block's leading three declarations bear `Heap` at
    index 2 (as `storageDecls_heap_at`, stable under `take 3`). -/
theorem storageTake3_heap_at (fields : List FieldInfo) :
    ((((storageDecls fields).take 3))[2]?).map
      (fun d => (Decl.names d, declNameKind d, isDataDecl d))
      = some ([⟨"Heap", ()⟩], .type, Bool.true) := by
  rw [show ((storageDecls fields).take 3)[2]? = some heapDataDecl from by
    rw [← record_heap_eq]
    rfl]
  rfl

/-- The six generated type names are borne by checked datatype declarations of
    any checked program whose written prefix contains the support block and the
    storage block's leading type declarations (its `take 3`; the row and Heap
    records sit at indices 1 and 2, so the schema accessors and the framing
    predicate after them are not needed). -/
theorem tycon_names_borne {P' : Program} {pre pre' rest' : List Decl}
    {info : HeapInfo} {fields : List FieldInfo}
    (hrel : DeclsAnnotRel [] pre pre')
    (hP' : P'.decls = pre' ++ rest')
    (hsup : ∀ d ∈ supportDeclsBeforeHeap info, d ∈ pre)
    (hsto : ∀ d ∈ (storageDecls fields).take 3, d ∈ pre) :
    TyconNamesBorne P' := by
  have lift : ∀ {n : String},
      (∃ w, w ∈ pre ∧ (∃ blk md, w = Decl.type (.data blk) md) ∧
        (⟨n, ()⟩ : Expression.Ident) ∈ w.names) →
      ∃ x, x ∈ P'.decls ∧ (∃ blk mdx, x = Decl.type (.data blk) mdx) ∧
        (⟨n, ()⟩ : Expression.Ident) ∈ x.names := by
    intro n ⟨w, hw, hwdata, hwname⟩
    obtain ⟨x, hx, hxdata, hxname⟩ := checked_borne_of_written hrel hw hwdata hwname
    exact ⟨x, by rw [hP']; exact List.mem_append_left _ hx, hxdata, hxname⟩
  have fromSup : ∀ {n : String} {i : Nat},
      (((supportDeclsBeforeHeap info)[i]?).map
        (fun d => (Decl.names d, declNameKind d, isDataDecl d))
        = some ([⟨n, ()⟩], .type, Bool.true)) →
      ∃ x, x ∈ P'.decls ∧ (∃ blk mdx, x = Decl.type (.data blk) mdx) ∧
        (⟨n, ()⟩ : Expression.Ident) ∈ x.names := by
    intro n i h
    obtain ⟨w, hw, hwdata, hwname⟩ := written_borne_at h
    exact lift ⟨w, hsup w hw, hwdata, hwname⟩
  have fromSto : ∀ {n : String} {i : Nat},
      ((((storageDecls fields).take 3)[i]?).map
        (fun d => (Decl.names d, declNameKind d, isDataDecl d))
        = some ([⟨n, ()⟩], .type, Bool.true)) →
      ∃ x, x ∈ P'.decls ∧ (∃ blk mdx, x = Decl.type (.data blk) mdx) ∧
        (⟨n, ()⟩ : Expression.Ident) ∈ x.names := by
    intro n i h
    obtain ⟨w, hw, hwdata, hwname⟩ := written_borne_at h
    exact lift ⟨w, hsto w hw, hwdata, hwname⟩
  intro n hn
  simp only [tyconBorneNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fromSup (supportDecls_locs_at info)
  · exact fromSup (supportDecls_ref_at info)
  · exact fromSup (supportDecls_fieldId_at info)
  · exact fromSto (storageTake3_heap_at fields)
  · exact fromSup (supportDecls_alloc_at info)
  · exact fromSto (storageTake3_row_at fields)

/-! ## The alias freshness theorem -/

/-- The tycon names the wrapper reconstructions resolve through: the heap
    signature names plus the two storage-only names of the Heap record's
    constructor arguments. -/
def heapStorageTyconNames : List String := heapSigTyconNames ++ ["Map", "$__heapRow"]

/-- No alias accumulated over a checked prefix bears a builtin-known or borne
    name: the alias's originating synonym would either violate its own step's
    known-types check or duplicate a type-kind name. -/
theorem no_alias_named {P' : Program} {l₁ l₂ : List Decl} {C₁ : LContext CoreLParams}
    (hP' : P'.decls = l₁ ++ l₂)
    (hWT : DeclsWellTyped P' initTyContext ts₀ l₁ C₁)
    (hnodup : (programNamesOfKind P' .type).Nodup)
    {a : TypeAlias} (ha : a ∈ aliasesAfterDecls l₁ [])
    (hcase : initTyContext.knownTypes.containsName a.name = Bool.true ∨
      ∃ x, x ∈ P'.decls ∧ (∃ blk mdx, x = Decl.type (.data blk) mdx) ∧
        (⟨a.name, ()⟩ : Expression.Ident) ∈ x.names) :
    False := by
  rcases aliasesAfterDecls_origin ha with h0 | ⟨ts', md', hsynmem, hname⟩
  · simp at h0
  rcases hcase with hknown | ⟨x, hxmem, ⟨blk, mdx, rfl⟩, hxname⟩
  · rw [hname] at hknown
    exact (DeclsWellTyped_no_syn_known hWT hsynmem hknown) rfl
  · have hymem : Decl.type (.syn ts') md' ∈ P'.decls := by
      rw [hP']
      exact List.mem_append_left _ hsynmem
    have hxf : Decl.type (.data blk) mdx
        ∈ P'.decls.filter (fun d => declNameKind d == .type) :=
      List.mem_filter.mpr ⟨hxmem, by rfl⟩
    have hyf : Decl.type (.syn ts') md'
        ∈ P'.decls.filter (fun d => declNameKind d == .type) :=
      List.mem_filter.mpr ⟨hymem, by rfl⟩
    have hyn : (⟨a.name, ()⟩ : Expression.Ident) ∈ (Decl.type (.syn ts') md').names := by
      rw [names_syn, hname]
      exact List.mem_singleton.mpr rfl
    have hne : Decl.type (.data blk) mdx ≠ Decl.type (.syn ts') md' := by
      intro he
      simp at he
    exact mem_flatMap_unique hnodup hxf hyf hne hxname hyn

/-- No alias accumulated over a checked prefix of the checked program bears a
    heap or storage tycon name. -/
theorem aliases_fresh_of_borne {P' : Program} {l₁ l₂ : List Decl} {C₁ : LContext CoreLParams}
    (hP' : P'.decls = l₁ ++ l₂)
    (hWT : DeclsWellTyped P' initTyContext ts₀ l₁ C₁)
    (hnodup : ∀ k, (programNamesOfKind P' k).Nodup)
    (hborne : TyconNamesBorne P') :
    ∀ a ∈ aliasesAfterDecls l₁ [], a.name ∉ heapStorageTyconNames := by
  intro a ha hbad
  simp only [heapStorageTyconNames, heapSigTyconNames, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hbad
  have hcase : initTyContext.knownTypes.containsName a.name = Bool.true ∨
      ∃ x, x ∈ P'.decls ∧ (∃ blk mdx, x = Decl.type (.data blk) mdx) ∧
        (⟨a.name, ()⟩ : Expression.Ident) ∈ x.names := by
    rcases hbad with he | he | he | he | he | he | he | he | he
    · exact .inr (by rw [he]; exact hborne "Locs" (by decide))
    · exact .inr (by rw [he]; exact hborne "Ref" (by decide))
    · exact .inr (by rw [he]; exact hborne "FieldId" (by decide))
    · exact .inr (by rw [he]; exact hborne "Heap" (by decide))
    · exact .inr (by rw [he]; exact hborne "$__heapAlloc" (by decide))
    · exact .inl (by rw [he]; exact initTyContext_known_bool)
    · exact .inl (by rw [he]; exact initTyContext_known_arrow)
    · exact .inl (by rw [he]; exact initTyContext_known_Map)
    · exact .inr (by rw [he]; exact hborne "$__heapRow" (by decide))
  exact no_alias_named hP' hWT (hnodup .type) ha hcase

/-! ## Reconstructing the checked Heap record -/

/-- The row-table type of the Heap record's second argument is alias-free when
    no alias bears a storage tycon name. -/
private theorem aliasFree_mapRow {aliases : List TypeAlias}
    (h : ∀ a ∈ aliases, a.name ∉ heapStorageTyconNames) :
    LMonoTy.aliasFree aliases (.tcons "Map" [refTy, .tcons "$__heapRow" []]) := by
  have hne : ∀ n ∈ heapStorageTyconNames, ∀ a ∈ aliases, a.name ≠ n :=
    fun n hn a ha he => (h a ha) (he ▸ hn)
  simp only [LMonoTy.aliasFree, LMonoTys.aliasFree, and_true]
  repeat' apply And.intro
  all_goals exact alias_find?_none (hne _ (by simp [heapStorageTyconNames, heapSigTyconNames]))

/-- A checked declaration related to the written Heap record at aliases fresh
    for the storage tycon names is the written record itself. -/
theorem heapData_of_rel {aliases : List TypeAlias} {d' : Decl}
    (h : DeclAnnotRel aliases heapDataDecl d')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapStorageTyconNames) :
    d' = heapDataDecl := by
  have hfresh7 : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames :=
    fun a ha hbad => hfresh a ha (List.mem_append_left _ hbad)
  obtain ⟨herase, hm⟩ := h
  cases d' with
  | type t' md' =>
    cases t' with
    | con tc => exact hm.elim
    | syn ts => exact hm.elim
    | data ds' =>
      have herase' : Decl.type (TypeDecl.eraseAnnots (.data ds')) md'
          = Decl.type (TypeDecl.eraseAnnots (.data heapBlock)) .empty := herase
      injection herase' with h1 hmd
      subst hmd
      have h1' : TypeDecl.data (ds'.map LDatatype.eraseAnnots)
          = TypeDecl.data (heapBlock.map LDatatype.eraseAnnots) := h1
      injection h1' with h1''
      cases ds' with
      | nil =>
        rw [show heapBlock.map LDatatype.eraseAnnots = [LDatatype.eraseAnnots heapDt]
          from rfl] at h1''
        exact absurd h1'' (by simp)
      | cons d₁ rest =>
        rw [List.map_cons,
          show heapBlock.map LDatatype.eraseAnnots = [LDatatype.eraseAnnots heapDt]
            from rfl] at h1''
        obtain ⟨hdd, hrest⟩ := List.cons.injEq .. |>.mp h1''
        obtain rfl : rest = [] := List.map_eq_nil_iff.mp hrest
        obtain ⟨nm₁, ta₁, cs₁, ne₁⟩ := d₁
        have hnm : nm₁ = heapDt.name := by
          have h := congrArg (fun (x : LDatatype Unit) => x.name) hdd
          exact h
        have hta : ta₁ = heapDt.typeArgs := by
          have h := congrArg (fun (x : LDatatype Unit) => x.typeArgs) hdd
          exact h
        have hcs : cs₁.map (fun c => { c with
              args := c.args.map (fun (p : CoreIdent × LMonoTy) => (p.1, LMonoTy.erased)) })
            = [{ name := ⟨"$__heap.MkHeap", ()⟩,
                 args := [(⟨"alloc", ()⟩, LMonoTy.erased), (⟨"rows", ()⟩, LMonoTy.erased)],
                 testerName := "Heap..is$__heap.MkHeap" }] := by
          have h := congrArg (fun (x : LDatatype Unit) => x.constrs) hdd
          exact h
        cases cs₁ with
        | nil => simp at hcs
        | cons c₁ crest =>
          rw [List.map_cons] at hcs
          obtain ⟨hce, hcrest⟩ := List.cons.injEq .. |>.mp hcs
          obtain rfl : crest = [] := List.map_eq_nil_iff.mp hcrest
          obtain ⟨cn₁, ca₁, ct₁⟩ := c₁
          have hcn : cn₁ = ⟨"$__heap.MkHeap", ()⟩ := by
            have h := congrArg (fun (x : LConstr Unit) => x.name) hce
            exact h
          have hct : ct₁ = "Heap..is$__heap.MkHeap" := by
            have h := congrArg (fun (x : LConstr Unit) => x.testerName) hce
            exact h
          have hca : ca₁.map (fun (p : CoreIdent × LMonoTy) => (p.1, LMonoTy.erased))
              = [(⟨"alloc", ()⟩, LMonoTy.erased), (⟨"rows", ()⟩, LMonoTy.erased)] := by
            have h := congrArg (fun (x : LConstr Unit) => x.args) hce
            exact h
          cases ca₁ with
          | nil => simp at hca
          | cons p prest =>
            obtain ⟨pn, pt⟩ := p
            rw [List.map_cons] at hca
            obtain ⟨hpe, hprest⟩ := List.cons.injEq .. |>.mp hca
            cases prest with
            | nil => simp at hprest
            | cons p₂ prest₂ =>
              obtain ⟨pn₂, pt₂⟩ := p₂
              rw [List.map_cons] at hprest
              obtain ⟨hpe₂, hprest₂⟩ := List.cons.injEq .. |>.mp hprest
              obtain rfl : prest₂ = [] := List.map_eq_nil_iff.mp hprest₂
              have hpn : pn = ⟨"alloc", ()⟩ := by
                have h := congrArg Prod.fst hpe
                exact h
              have hpn₂ : pn₂ = ⟨"rows", ()⟩ := by
                have h := congrArg Prod.fst hpe₂
                exact h
              obtain ⟨-, -, -, -, hafA, -, -⟩ := aliasFree_heapTycons hfresh7
              have hafMR := aliasFree_mapRow hfresh
              have hm' : [pt, pt₂] = (TypeDecl.constrTys heapBlock).map (resolveTy aliases) := hm
              rw [show (TypeDecl.constrTys heapBlock).map (resolveTy aliases)
                  = [resolveTy aliases allocTy,
                     resolveTy aliases (.tcons "Map" [refTy, .tcons "$__heapRow" []])] from rfl,
                resolveTy_eq_self hafA, resolveTy_eq_self hafMR] at hm'
              obtain ⟨hpt, hm''⟩ := List.cons.injEq .. |>.mp hm'
              obtain ⟨hpt₂, -⟩ := List.cons.injEq .. |>.mp hm''
              have hctor : (⟨cn₁, [(pn, pt), (pn₂, pt₂)], ct₁⟩ : LConstr Unit) = heapCtor := by
                apply lconstr_ext
                · exact hcn
                · rw [hpn, hpt, hpn₂, hpt₂]; rfl
                · exact hct
              have hdt : (⟨nm₁, ta₁, [⟨cn₁, [(pn, pt), (pn₂, pt₂)], ct₁⟩], ne₁⟩
                  : LDatatype Unit) = heapDt := by
                apply ldatatype_ext
                · exact hnm
                · exact hta
                · rw [hctor]; rfl
              rw [hdt]
              rfl
  | ax a md₂ => exact hm.elim
  | «lemma» l md₂ => exact hm.elim
  | distinct n es md₂ => exact hm.elim
  | proc p md₂ => exact hm.elim
  | func f md₂ => exact hm.elim
  | recFuncBlock fs md₂ => exact hm.elim

/-! ## The `Heap..alloc!` entry of the walk's context -/

/-- The unsafe allocation destructor's binding at any point of the walk after
    the storage Heap record: split the related written prefix at the record,
    reconstruct it under the alias-freshness theorem, read the generated entry
    off the `addMutualBlock` step, and transport it down the rest of the
    walk. -/
theorem checked_prefix_heapAlloc {P' : Program} {ds dsA mid pre' rest : List Decl}
    {C₁ : LContext CoreLParams}
    (hsplit : ds = dsA ++ heapDataDecl :: mid)
    (hrel : DeclsAnnotRel [] ds pre')
    (hWT : DeclsWellTyped P' initTyContext ts₀ pre' C₁)
    (hP' : P'.decls = pre' ++ rest)
    (hnodup : ∀ k, (programNamesOfKind P' k).Nodup)
    (hborne : TyconNamesBorne P') :
    C₁.functions["Heap..alloc!"]? = some heapAllocDtor := by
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
    (addMutualBlock_getElem?_new hadd hfgen (genBlockFactory_heap_alloc hfgen))

/-! ## The checked wrappers are the pins -/

/-- A checked function related to the written `Locs.unallocated` and well typed
    over the default scopes, in a context binding `Heap..alloc!` to its
    generated destructor, is the pinned wrapper: the destructor's monomorphic
    ground scheme collapses the body's one scheme instance, which forces every
    annotation of the body. -/
theorem locsUnallocFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases locsUnallocWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hsel : C.functions["Heap..alloc!"]? = some heapAllocDtor) :
    f'.toLFunc = wrapFn1 "Locs.unallocated" "$__heap.Alloc.unallocated" "Heap..alloc!"
      ⟨"h", ()⟩ heapTy allocTy locsTy heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ locsUnallocWritten.output :: locsUnallocWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : locsUnallocWritten.output :: locsUnallocWritten.inputs.values
        = [locsTy, heapTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl
    · exact ⟨rfl, hafL⟩
    · exact ⟨rfl, hafH⟩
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
      b.eraseTypes = .app heapLoc (.op heapLoc ⟨"$__heap.Alloc.unallocated", ()⟩ none)
        (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none)
          (.read heapLoc ⟨"h", ()⟩ none)) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [locsUnallocWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, locsUnallocWritten, Option.some.injEq] at hbody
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
  have hs := op_annot_collapse hsc hsel (.arrow heapTy allocTy) rfl rfl
  have hforced := wrapBody1_annots_forced hberase hty hs
  have hbody' : f'.body = some (.app heapLoc
      (.op heapLoc ⟨"$__heap.Alloc.unallocated", ()⟩ (some (.arrow allocTy locsTy)))
      (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
        (.read heapLoc ⟨"h", ()⟩ (some heapTy)))) := by
    rw [hb, hforced]
    rfl
  have hf' : f' = (wrapFn1 "Locs.unallocated" "$__heap.Alloc.unallocated" "Heap..alloc!"
      ⟨"h", ()⟩ heapTy allocTy locsTy heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc := by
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

/-- A checked function related to a written 2-ary wrapper `w(x, y) := g(s(x), y)`
    and well typed over the default scopes, in a context binding `Heap..alloc!`,
    is the pinned `wrapFn2` — generic in the outer function and the second
    formal, instantiated below for `Heap.allocated` and `Locs.unallocatedAt`. -/
theorem heapAllocatedFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases heapAllocatedWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hsel : C.functions["Heap..alloc!"]? = some heapAllocDtor) :
    f'.toLFunc = wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated" "Heap..alloc!"
      ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ heapAllocatedWritten.output :: heapAllocatedWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : heapAllocatedWritten.output :: heapAllocatedWritten.inputs.values
        = [.bool, heapTy, refTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl
    · exact ⟨rfl, hafB⟩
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
        (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩ none)
          (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none)
            (.read heapLoc ⟨"h", ()⟩ none)))
        (.read heapLoc ⟨"r", ()⟩ none) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [heapAllocatedWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, heapAllocatedWritten, Option.some.injEq] at hbody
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
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope heapAllocatedWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have hr : (funcScopes ts₀ f').find? ⟨"r", ()⟩ = some (.forAll [] refTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hs := op_annot_collapse hsc hsel (.arrow heapTy allocTy) rfl rfl
  have hforced := wrapBody2_annots_forced hr hberase hty hs hsc.fvarsDeclared
  have hbody' : f'.body = some (.app heapLoc
      (.app heapLoc
        (.op heapLoc ⟨"$__heap.Alloc.allocated", ()⟩
          (some (.arrow allocTy (.arrow refTy .bool))))
        (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
          (.read heapLoc ⟨"h", ()⟩ (some heapTy))))
      (.read heapLoc ⟨"r", ()⟩ (some refTy))) := by
    rw [hb, hforced]
    rfl
  have hf' : f' = (wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated" "Heap..alloc!"
      ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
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

/-- The `Locs.unallocatedAt` instance of the 2-ary wrapper pin. -/
theorem locsUnallocAtFn_of_rel {aliases : List TypeAlias} {C : LContext CoreLParams}
    {f' : Function}
    (hrel : FuncAnnotRel aliases locsUnallocAtWritten f')
    (hfresh : ∀ a ∈ aliases, a.name ∉ heapSigTyconNames)
    (hwt : FuncWellTyped C ts₀ f')
    (hsel : C.functions["Heap..alloc!"]? = some heapAllocDtor) :
    f'.toLFunc = wrapFn2 "Locs.unallocatedAt" "$__heap.Alloc.unallocatedAt" "Heap..alloc!"
      ⟨"h", ()⟩ ⟨"k", ()⟩ heapTy fieldIdTy allocTy locsTy
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc := by
  obtain ⟨hafL, hafR, hafF, hafH, hafA, hafB, hafBits⟩ := aliasFree_heapTycons hfresh
  have hsig : ∀ ty ∈ locsUnallocAtWritten.output :: locsUnallocAtWritten.inputs.values,
      LMonoTy.freeVars ty = [] ∧ LMonoTy.aliasFree aliases ty := by
    have hv : locsUnallocAtWritten.output :: locsUnallocAtWritten.inputs.values
        = [locsTy, heapTy, fieldIdTy] := rfl
    rw [hv]
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl
    · exact ⟨rfl, hafL⟩
    · exact ⟨rfl, hafH⟩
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
      b.eraseTypes = .app heapLoc
        (.app heapLoc (.op heapLoc ⟨"$__heap.Alloc.unallocatedAt", ()⟩ none)
          (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ none)
            (.read heapLoc ⟨"h", ()⟩ none)))
        (.read heapLoc ⟨"k", ()⟩ none) := by
    cases hfb : f'.body with
    | none => rw [hfb] at hbody; simp [locsUnallocAtWritten] at hbody
    | some b =>
      rw [hfb] at hbody
      simp only [Option.map_some, locsUnallocAtWritten, Option.some.injEq] at hbody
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
  have hscopes : funcScopes ts₀ f' = ts₀.push (formalsScope locsUnallocAtWritten.inputs) := by
    unfold funcScopes
    rw [hinputs]
  have hk : (funcScopes ts₀ f').find? ⟨"k", ()⟩ = some (.forAll [] fieldIdTy) := by
    rw [hscopes]
    exact HMaps.find?_push_of_some _ _ _ _ (by rw [HMap.find?_ofList_findSome?]; rfl)
  have hs := op_annot_collapse hsc hsel (.arrow heapTy allocTy) rfl rfl
  have hforced := wrapBody2_annots_forced hk hberase hty hs hsc.fvarsDeclared
  have hbody' : f'.body = some (.app heapLoc
      (.app heapLoc
        (.op heapLoc ⟨"$__heap.Alloc.unallocatedAt", ()⟩
          (some (.arrow allocTy (.arrow fieldIdTy locsTy))))
        (.app heapLoc (.op heapLoc ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
          (.read heapLoc ⟨"h", ()⟩ (some heapTy))))
      (.read heapLoc ⟨"k", ()⟩ (some fieldIdTy))) := by
    rw [hb, hforced]
    rfl
  have hf' : f' = (wrapFn2 "Locs.unallocatedAt" "$__heap.Alloc.unallocatedAt" "Heap..alloc!"
      ⟨"h", ()⟩ ⟨"k", ()⟩ heapTy fieldIdTy allocTy locsTy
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

/-! ## The wrapper lookups of the checked runtime factory

Each lookup fixes the elaborated layout: support block, the client's hoisted
schema types (arbitrary), the storage block, the filtered after-heap block
(with the `Heap.new` call-sites test an arbitrary Boolean `b` — instantiating
`b := p.callSites.any (·.procName == heapNewProc.header.name.name)` recovers
`elaborate_hosted_shape`'s layout verbatim), and the client tail (arbitrary). -/

/-- `Heap.allocated` of the checked program's runtime factory is the pinned
    wrapper. -/
theorem heapAllocated_lookup_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    (runtimeFactoryOf Core.Factory P'.decls)["Heap.allocated"]?
      = some (wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated" "Heap..alloc!"
          ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
          heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info ++ (types ++ storageDecls fields))
      ++ Decl.func heapAllocatedWritten .empty ::
        (((supportDeclsAfterHeap.take 6).drop 1
          ++ (if b then supportDeclsAfterHeap.drop 6 else [])) ++ clientTail) := by
    rw [hq, afterHeap_split0 b]
    simp [List.append_assoc]
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
  have hborne : TyconNamesBorne P' :=
    tycon_names_borne (info := info) (fields := fields) hpreRel hP'
      (fun d hd => List.mem_append_left _ hd)
      (fun d hd => List.mem_append_right _
        (List.mem_append_right _ (List.mem_of_mem_take hd)))
  have hfresh := aliases_fresh_of_borne hP' hpreWT hnodup hborne
  have hfresh7 : ∀ a ∈ aliasesAfterDecls pre' [], a.name ∉ heapSigTyconNames :=
    fun a ha hbad => hfresh a ha (List.mem_append_left _ hbad)
  have hsplitStorage : supportDeclsBeforeHeap info ++ (types ++ storageDecls fields)
      = (supportDeclsBeforeHeap info ++ (types ++ (storageDecls fields).take 2))
        ++ heapDataDecl :: (storageDecls fields).drop 3 := by
    have h := congrArg (fun l => supportDeclsBeforeHeap info ++ (types ++ l))
      (storage_split fields)
    simpa [List.append_assoc] using h
  have hallocEntry := checked_prefix_heapAlloc hsplitStorage hpreRel hpreWT hP' hnodup hborne
  have hentry := heapAllocatedFn_of_rel hfrel hfresh7 hfwt hallocEntry
  have hf' : f' = (wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated" "Heap..alloc!"
      ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "Heap.allocated" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated" "Heap..alloc!"
      ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
    (wrapFn2 "Heap.allocated" "$__heap.Alloc.allocated" "Heap..alloc!"
      ⟨"h", ()⟩ ⟨"r", ()⟩ heapTy refTy allocTy .bool
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Heap.allocated" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `Locs.unallocated` of the checked program's runtime factory is the pinned
    wrapper. -/
theorem locsUnalloc_lookup_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    (runtimeFactoryOf Core.Factory P'.decls)["Locs.unallocated"]?
      = some (wrapFn1 "Locs.unallocated" "$__heap.Alloc.unallocated" "Heap..alloc!"
          ⟨"h", ()⟩ heapTy allocTy locsTy heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields ++ supportDeclsAfterHeap.take 3)))
      ++ Decl.func locsUnallocWritten .empty ::
        ((Decl.func locsUnallocAtWritten .empty ::
          ((supportDeclsAfterHeap.take 6).drop 5
            ++ (if b then supportDeclsAfterHeap.drop 6 else []))) ++ clientTail) := by
    rw [hq, afterHeap_split3 b]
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
      ++ (types ++ (storageDecls fields ++ supportDeclsAfterHeap.take 3))
      = (supportDeclsBeforeHeap info ++ (types ++ (storageDecls fields).take 2))
        ++ heapDataDecl :: ((storageDecls fields).drop 3 ++ supportDeclsAfterHeap.take 3) := by
    have h := congrArg
      (fun l => supportDeclsBeforeHeap info ++ (types ++ (l ++ supportDeclsAfterHeap.take 3)))
      (storage_split fields)
    simpa [List.append_assoc] using h
  have hallocEntry := checked_prefix_heapAlloc hsplitStorage hpreRel hpreWT hP' hnodup hborne
  have hentry := locsUnallocFn_of_rel hfrel hfresh7 hfwt hallocEntry
  have hf' : f' = (wrapFn1 "Locs.unallocated" "$__heap.Alloc.unallocated" "Heap..alloc!"
      ⟨"h", ()⟩ heapTy allocTy locsTy heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "Locs.unallocated" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (wrapFn1 "Locs.unallocated" "$__heap.Alloc.unallocated" "Heap..alloc!"
      ⟨"h", ()⟩ heapTy allocTy locsTy heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
    (wrapFn1 "Locs.unallocated" "$__heap.Alloc.unallocated" "Heap..alloc!"
      ⟨"h", ()⟩ heapTy allocTy locsTy heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Locs.unallocated" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

/-- `Locs.unallocatedAt` of the checked program's runtime factory is the pinned
    wrapper. -/
theorem locsUnallocAt_lookup_checked {options : VerifyOptions} {q P' : Program}
    {types clientTail : List Decl} {fields : List FieldInfo} {info : HeapInfo} {b : Bool}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ types ++ storageDecls fields
      ++ (supportDeclsAfterHeap.filter fun d => b || !(d.getProc?.any isHeapNew))
      ++ clientTail) :
    (runtimeFactoryOf Core.Factory P'.decls)["Locs.unallocatedAt"]?
      = some (wrapFn2 "Locs.unallocatedAt" "$__heap.Alloc.unallocatedAt" "Heap..alloc!"
          ⟨"h", ()⟩ ⟨"k", ()⟩ heapTy fieldIdTy allocTy locsTy
          heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) := by
  have hq' : q.decls = (supportDeclsBeforeHeap info
      ++ (types ++ (storageDecls fields ++ supportDeclsAfterHeap.take 4)))
      ++ Decl.func locsUnallocAtWritten .empty ::
        (((supportDeclsAfterHeap.take 6).drop 5
          ++ (if b then supportDeclsAfterHeap.drop 6 else [])) ++ clientTail) := by
    rw [hq, afterHeap_split4 b]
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
      ++ (types ++ (storageDecls fields ++ supportDeclsAfterHeap.take 4))
      = (supportDeclsBeforeHeap info ++ (types ++ (storageDecls fields).take 2))
        ++ heapDataDecl :: ((storageDecls fields).drop 3 ++ supportDeclsAfterHeap.take 4) := by
    have h := congrArg
      (fun l => supportDeclsBeforeHeap info ++ (types ++ (l ++ supportDeclsAfterHeap.take 4)))
      (storage_split fields)
    simpa [List.append_assoc] using h
  have hallocEntry := checked_prefix_heapAlloc hsplitStorage hpreRel hpreWT hP' hnodup hborne
  have hentry := locsUnallocAtFn_of_rel hfrel hfresh7 hfwt hallocEntry
  have hf' : f' = (wrapFn2 "Locs.unallocatedAt" "$__heap.Alloc.unallocatedAt" "Heap..alloc!"
      ⟨"h", ()⟩ ⟨"k", ()⟩ heapTy fieldIdTy allocTy locsTy
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc :=
    congrArg LFuncG.toFunc hentry
  rw [hP', hf']
  have hnotin : "Locs.unallocatedAt" ∉ C₁.functions := by
    rw [hf'] at hmem
    exact hmem
  exact runtimeFactoryOf_first Core.Factory pre' post'
    (Decl.func (wrapFn2 "Locs.unallocatedAt" "$__heap.Alloc.unallocatedAt" "Heap..alloc!"
      ⟨"h", ()⟩ ⟨"k", ()⟩ heapTy fieldIdTy allocTy locsTy
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc).toFunc md')
    (wrapFn2 "Locs.unallocatedAt" "$__heap.Alloc.unallocatedAt" "Heap..alloc!"
      ⟨"h", ()⟩ ⟨"k", ()⟩ heapTy fieldIdTy allocTy locsTy
      heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc heapLoc) [] []
    rfl
    (coreFactory_not_mem (by
      show ("Locs.unallocatedAt" : String) ∈ generatedHeapNames
      simp [generatedHeapNames]))
    (by
      simp only [List.append_nil]
      exact DeclsWellTyped_entry_names hpreWT hnotin)

end Core.Heap.Proofs.DirectLaws
