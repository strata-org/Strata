/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.Function
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.TypeDecl
import all Strata.Languages.Core.ConcreteHeapSupport
import all Strata.Languages.Core.InstWellFormedSemanticsEval
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.Languages.Core.Typing.Soundness.ProgramAnnotRel
import all Strata.Languages.Core.Typing.Soundness.Program
import all Strata.Languages.Core.Analysis.DeductiveVerification
import all StrataTest.HeapProofs.DirectLaws.Pins
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix
import all StrataTest.HeapProofs.DirectLaws.CheckedWalk
import all StrataTest.HeapProofs.DirectLaws.CheckedTargets
import all StrataTest.HeapProofs.DirectLaws.Extensional

/-! # Direct heap laws, layer 2: `Locs.extensional` for the checked program

Layer 1 (`Extensional.lean`) proves the documented law `Locs.extensional` valid
for any factory satisfying `LocsExtensionalFacts`. This module discharges those
facts for the runtime factory of the CHECKED program. Beyond the shared
`Locs.mem`/`Locs..bits!` lookups and Core's built-in `Bool.Implies` (which
survives every runtime factory because `pushIfNew` never overwrites), the law
needs two further facts:

- `footprint_get` — the `$__heap.mkFootprint` lookup, read off the `Locs`
  datatype block exactly like `Locs..bits!` (first occurrence binds; the
  constructor is the second generated entry).
- `ctor_unique` — `$__heap.mkFootprint` is the runtime factory's ONLY
  constructor entry at the `Locs` sort. This is a factory-GLOBAL fact: every
  entry is inspected. The proof decomposes membership (an entry comes from
  Core's built-ins, from a declared function, or from a datatype block's
  generated entries), shows Core's built-ins and all generated non-constructor
  entries carry `isConstr = false`, shows declared functions carry whatever
  `isConstr` the written program carried (erasure keeps the flag, so the
  checked flag is the written flag), and pins any other constructor to a
  datatype named `Locs` — impossible, because the checker's name-uniqueness
  output (`programNamesOfKind`) admits exactly one `Locs` datatype, the
  support block's.

CLIENT HYPOTHESIS: the checked theorems here carry
`hnoctor : ∀ d ∈ rest, ∀ f ∈ d.functions, f.isConstr = false` — no client
function or recursive-function declaration sets the `isConstr` flag. Typing
does NOT exclude such entries (`FuncWellTyped` only forbids bodies on
constructors), and a flagged client function at output sort `Locs` would be a
second `Locs` constructor, breaking inversion. Core's surface syntax never
produces flagged functions (`isConstr` is set only by the datatype
elaborator), so the hypothesis is discharged by inspection for any translated
program. `Core.Factory` itself is constructor-free, verified by one kernel
computation over the built-in array (`decide +kernel`; no `native_decide`).

The main theorems carry `q.CFGAnalysesCorrect` (the control-flow-graph
analyses the checker runs are assumed correct); the `_of_no_cfg` corollary
discharges it for structured-body clients. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec Core.Heap Core.Heap.Concrete
open Core.Specification.Analysis

/-! ## Core's built-in factory is constructor-free -/

/-- No Core built-in function sets the constructor flag: one kernel computation
    over the built-in array (the `coreFactory_absent_all` technique of
    `FactoryPrefix.lean`). -/
private theorem wfarray_no_constr :
    ((Core.WFFactoryArray.map (·.func)).toList.all fun g => !g.isConstr) = Bool.true := by
  simp only [Core.WFFactoryArray, Array.toList_map, Array.toList_appendList,
    List.map_append]
  decide +kernel

/-- The membership form: every entry of `Core.Factory` has `isConstr = false`. -/
private theorem coreFactory_no_constr {g : LFunc CoreLParams}
    (hg : g ∈ (Core.Factory : Lambda.Factory CoreLParams).toArray) :
    g.isConstr = Bool.false := by
  have hCF : (Core.Factory : Lambda.Factory CoreLParams)
      = Lambda.FactoryG.ofArray (Core.WFFactoryArray.map (·.func)) := rfl
  rw [hCF] at hg
  have hmem : g ∈ Core.WFFactoryArray.map (·.func) := Lambda.FactoryG.ofArray_mem hg
  have hl : g ∈ (Core.WFFactoryArray.map (·.func)).toList := Array.mem_toList_iff.mpr hmem
  have := List.all_eq_true.mp wfarray_no_constr g hl
  simpa using this

/-! ## Membership in a runtime factory -/

/-- An entry of a `pushIfNew` fold is an entry of the base or one of the pushed
    list. -/
private theorem mem_foldl_pushIfNew {l : List (LFunc CoreLParams)}
    {F : Lambda.Factory CoreLParams} {g : LFunc CoreLParams}
    (hg : g ∈ (l.foldl Lambda.FactoryG.pushIfNew F).toArray) :
    g ∈ F.toArray ∨ g ∈ l := by
  induction l generalizing F with
  | nil => exact .inl hg
  | cons fn rest ih =>
    rw [List.foldl_cons] at hg
    rcases ih hg with h | h
    · rcases Lambda.FactoryG.mem_pushIfNew h with h' | h'
      · exact .inl h'
      · exact .inr (by rw [h']; exact List.mem_cons_self ..)
    · exact .inr (List.mem_cons_of_mem _ h)

/-- An entry of a runtime factory is a base entry or a contribution of one of
    the declarations. -/
private theorem runtimeFactoryOf_mem {base : Lambda.Factory CoreLParams} {ds : List Decl}
    {g : LFunc CoreLParams}
    (hg : g ∈ (runtimeFactoryOf base ds).toArray) :
    g ∈ base.toArray ∨ ∃ d ∈ ds, g ∈ declFactoryEntries d := by
  rw [runtimeFactoryOf_eq_foldl] at hg
  rcases mem_foldl_pushIfNew hg with h | h
  · exact .inl h
  · exact .inr (List.mem_flatMap.mp h)

/-- A contributed entry is a lifted declared function or a generated entry of a
    datatype block. -/
private theorem declFactoryEntries_cases {d : Decl} {g : LFunc CoreLParams}
    (hg : g ∈ declFactoryEntries d) :
    (∃ f ∈ d.functions, g = f.toLFunc) ∨
    (∃ b md fgen, d = .type (.data b) md ∧
      Lambda.genBlockFactory (T := CoreLParams) b = .ok fgen ∧ g ∈ fgen.toArray) := by
  unfold declFactoryEntries at hg
  split at hg
  · -- d = .type (.data block) md
    rename_i block md
    right
    split at hg
    · rename_i fgen hgen
      exact ⟨block, md, fgen, rfl, hgen, by simpa using hg⟩
    · simp at hg
  · -- d = .func f md
    rename_i f md
    left
    exact ⟨f, by simp [Decl.functions], by simpa using hg⟩
  · -- d = .recFuncBlock fs md
    rename_i fs md
    left
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact ⟨f, by simpa [Decl.functions] using hf, rfl⟩
  · -- everything else contributes nothing
    simp at hg

/-! ## The generated entries of a datatype block, characterized -/

/-- `mapIdx` membership, specialized to the no-constructor predicate. -/
private theorem isConstr_of_mem_mapIdx {α : Type _} {l : List α}
    {f : Nat → α → LFunc CoreLParams} {g : LFunc CoreLParams}
    (hg : g ∈ l.mapIdx f) (hf : ∀ i a, (f i a).isConstr = Bool.false) :
    g.isConstr = Bool.false := by
  induction l generalizing f with
  | nil => simp at hg
  | cons a as ih =>
    rw [List.mapIdx_cons] at hg
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact hf 0 a
    · exact ih hmem (fun i a => hf (i + 1) a)

/-- Generated testers never set the constructor flag. -/
private theorem testerFunc_isConstr (block : MutualDatatype Unit) (dt : LDatatype Unit)
    (c : LConstr Unit) (m : CoreExprMetadata) :
    (Lambda.testerFunc (T := CoreLParams) block dt c m).isConstr = Bool.false := rfl

/-- Generated constructors set the constructor flag. -/
private theorem constrFunc_isConstr (c : LConstr Unit) (dt : LDatatype Unit) :
    (Lambda.constrFunc (T := CoreLParams) c dt).isConstr = Bool.true := rfl

/-- A generated constructor's output is its datatype's default instance: the
    type constructor named after the datatype. -/
private theorem constrFunc_output (c : LConstr Unit) (dt : LDatatype Unit) :
    (Lambda.constrFunc (T := CoreLParams) c dt).output
      = .tcons dt.name (dt.typeArgs.map .ftvar) := rfl

/-- Generated eliminators never set the constructor flag. -/
private theorem elimFuncs_no_constr {block : MutualDatatype Unit} {m : CoreExprMetadata}
    {g : LFunc CoreLParams} (hg : g ∈ Lambda.elimFuncs (T := CoreLParams) block m) :
    g.isConstr = Bool.false := by
  unfold Lambda.elimFuncs at hg
  exact isConstr_of_mem_mapIdx (l := block) hg (fun i d => rfl)

/-- Generated destructors never set the constructor flag. -/
private theorem destructorFuncs_no_constr {dt : LDatatype Unit} {c : LConstr Unit}
    {g : LFunc CoreLParams} (hg : g ∈ Lambda.destructorFuncs (T := CoreLParams) dt c) :
    g.isConstr = Bool.false := by
  unfold Lambda.destructorFuncs at hg
  exact isConstr_of_mem_mapIdx hg (fun i a => by obtain ⟨nm, ty⟩ := a; rfl)

/-- Generated unsafe destructors never set the constructor flag. -/
private theorem unsafeDestructorFuncs_no_constr {dt : LDatatype Unit} {c : LConstr Unit}
    {g : LFunc CoreLParams} (hg : g ∈ Lambda.unsafeDestructorFuncs (T := CoreLParams) dt c) :
    g.isConstr = Bool.false := by
  unfold Lambda.unsafeDestructorFuncs at hg
  exact isConstr_of_mem_mapIdx hg (fun i a => by obtain ⟨nm, ty⟩ := a; rfl)

/-- A generated entry of ANY datatype block is an eliminator, a constructor, a
    tester or a (safe or unsafe) destructor of the block — `genBlockFactory`'s
    `tryAddAll` reads back, generalized from `genBlockFactory_locs_toList` to a
    variable block. -/
private theorem genBlockFactory_mem {block : MutualDatatype Unit}
    {fgen : Lambda.Factory CoreLParams} {g : LFunc CoreLParams}
    (h : Lambda.genBlockFactory (T := CoreLParams) block = .ok fgen)
    (hg : g ∈ fgen.toArray) :
    g ∈ Lambda.elimFuncs (T := CoreLParams) block default
      ∨ (∃ dt ∈ block, ∃ c ∈ dt.constrs, g = Lambda.constrFunc (T := CoreLParams) c dt)
      ∨ (∃ dt ∈ block, ∃ c ∈ dt.constrs,
          g = Lambda.testerFunc (T := CoreLParams) block dt c default)
      ∨ (∃ dt ∈ block, ∃ c ∈ dt.constrs, g ∈ Lambda.destructorFuncs (T := CoreLParams) dt c)
      ∨ (∃ dt ∈ block, ∃ c ∈ dt.constrs,
          g ∈ Lambda.unsafeDestructorFuncs (T := CoreLParams) dt c) := by
  unfold Lambda.genBlockFactory at h
  split at h
  · -- empty block: the factory is the default, which has no entries
    simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h] at hg
    simp [Lambda.FactoryG.default] at hg
  · unfold Lambda.FactoryG.tryAddAll at h
    rw [← Array.foldlM_toList] at h
    have hgl : g ∈ (Lambda.elimFuncs (T := CoreLParams) block default
        ++ block.flatMap (fun d => d.constrs.map fun c =>
            Lambda.constrFunc (T := CoreLParams) c d)
        ++ block.flatMap (fun d => d.constrs.map fun c =>
            Lambda.testerFunc (T := CoreLParams) block d c default)
        ++ block.flatMap (fun d => d.constrs.flatMap fun c =>
            Lambda.destructorFuncs (T := CoreLParams) d c)
        ++ block.flatMap (fun d => d.constrs.flatMap fun c =>
            Lambda.unsafeDestructorFuncs (T := CoreLParams) d c)) := by
      have h3 := Lambda.FactoryG.toList_toArray_foldlM_tryPush _ _ _ h
      have hgl0 : g ∈ fgen.toArray.toList := by simpa using hg
      rw [h3] at hgl0
      simpa using hgl0
    simp only [List.mem_append] at hgl
    rcases hgl with ((((h1 | h2) | h3) | h4) | h5)
    · exact .inl h1
    · obtain ⟨dt, hdt, hmem⟩ := List.mem_flatMap.mp h2
      obtain ⟨c, hc, heq⟩ := List.mem_map.mp hmem
      exact .inr (.inl ⟨dt, hdt, c, hc, heq.symm⟩)
    · obtain ⟨dt, hdt, hmem⟩ := List.mem_flatMap.mp h3
      obtain ⟨c, hc, heq⟩ := List.mem_map.mp hmem
      exact .inr (.inr (.inl ⟨dt, hdt, c, hc, heq.symm⟩))
    · obtain ⟨dt, hdt, hmem⟩ := List.mem_flatMap.mp h4
      obtain ⟨c, hc, hmem2⟩ := List.mem_flatMap.mp hmem
      exact .inr (.inr (.inr (.inl ⟨dt, hdt, c, hc, hmem2⟩)))
    · obtain ⟨dt, hdt, hmem⟩ := List.mem_flatMap.mp h5
      obtain ⟨c, hc, hmem2⟩ := List.mem_flatMap.mp hmem
      exact .inr (.inr (.inr (.inr ⟨dt, hdt, c, hc, hmem2⟩)))

/-! ## The constructor flag survives checking -/

/-- Lifting a declared function keeps the constructor flag. -/
private theorem toLFunc_isConstr (f : Function) : (f.toLFunc).isConstr = f.isConstr := rfl

/-- Erasing annotations keeps the constructor flag. -/
private theorem eraseAnnots_isConstr (f : Function) :
    (Function.eraseAnnots f).isConstr = f.isConstr := rfl

/-- The written support block declares no constructor-flagged function: one
    kernel computation over the written list (the schema's field-id datatype
    declares no `Function` at all). -/
private theorem supportDeclsBeforeHeap_no_constr (info : HeapInfo) :
    ∀ d ∈ supportDeclsBeforeHeap info, ∀ f ∈ d.functions, f.isConstr = Bool.false := by
  have hall : ((supportDeclsBeforeHeap info).all
      fun d => d.functions.all fun f => !f.isConstr) = Bool.true := by rfl
  intro d hd f hf
  have hd' := List.all_eq_true.mp hall d hd
  have hf' := List.all_eq_true.mp hd' f hf
  simpa using hf'

/-- One annotation-relation step keeps function declarations constructor-free:
    erasure keeps the declaration's shape and each function's flag. -/
private theorem DeclAnnotRel_no_constr_entry {aliases : List TypeAlias} {d d' : Decl}
    (h : DeclAnnotRel aliases d d')
    (hd : ∀ f ∈ d.functions, f.isConstr = Bool.false) :
    ∀ f' ∈ d'.functions, f'.isConstr = Bool.false := by
  obtain ⟨herase, -⟩ := h
  intro f' hf'
  cases d' with
  | func g' md' =>
    simp only [Decl.functions, List.mem_singleton] at hf'
    subst hf'
    cases d <;> simp [Decl.eraseAnnots] at herase
    case func g md =>
      obtain ⟨hfe, -⟩ := herase
      have hic : f'.isConstr = g.isConstr := by
        have hpr := congrArg (fun x : Function => x.isConstr) hfe
        simpa [eraseAnnots_isConstr] using hpr
      rw [hic]
      exact hd g (by simp [Decl.functions])
  | recFuncBlock fs' md' =>
    simp only [Decl.functions] at hf'
    cases d <;> simp [Decl.eraseAnnots] at herase
    case recFuncBlock fs md =>
      obtain ⟨hmap, -⟩ := herase
      have hmem : Function.eraseAnnots f' ∈ fs.map Function.eraseAnnots := by
        rw [← hmap]
        exact List.mem_map.mpr ⟨f', hf', rfl⟩
      obtain ⟨g, hg, hge⟩ := List.mem_map.mp hmem
      have hic : f'.isConstr = g.isConstr := by
        have hpr := congrArg (fun x : Function => x.isConstr) hge
        simpa [eraseAnnots_isConstr] using hpr.symm
      rw [hic]
      exact hd g (by simpa [Decl.functions] using hg)
  | type t md => simp [Decl.functions] at hf'
  | ax a md => simp [Decl.functions] at hf'
  | «lemma» l md => simp [Decl.functions] at hf'
  | distinct n es md => simp [Decl.functions] at hf'
  | proc p md => simp [Decl.functions] at hf'

/-- The whole annotation relation keeps function declarations constructor-free. -/
private theorem DeclsAnnotRel_no_constr {aliases : List TypeAlias} {ds ds' : List Decl}
    (hrel : DeclsAnnotRel aliases ds ds')
    (h : ∀ d ∈ ds, ∀ f ∈ d.functions, f.isConstr = Bool.false) :
    ∀ d' ∈ ds', ∀ f ∈ d'.functions, f.isConstr = Bool.false := by
  revert h
  induction hrel with
  | nil => intro _ d' hd'; simp at hd'
  | cons hd hds ih =>
    intro h e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact DeclAnnotRel_no_constr_entry hd (h _ (List.mem_cons_self ..))
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) e he'

/-! ## Only the support block names `Locs` -/

/-- The checked program names each datatype at most once at kind `.type`, so a
    datatype named `Locs` anywhere besides the support block's `Locs`
    declaration contradicts the checker's name-uniqueness output. -/
private theorem locs_name_unique {P' : Program} {preL postL : List Decl}
    (hsplit : P'.decls = preL ++ Decl.type (.data locsBlock) .empty :: postL)
    (hnodup : (programNamesOfKind P' .type).Nodup)
    {b : MutualDatatype Unit} {mdd : Imperative.MetaData Core.Expression}
    (hd : Decl.type (.data b) mdd ∈ preL ∨ Decl.type (.data b) mdd ∈ postL)
    {dt : LDatatype Unit} (hdt : dt ∈ b) (hname : dt.name = "Locs") : False := by
  unfold programNamesOfKind at hnodup
  rw [hsplit, List.filter_append, List.filter_cons_of_pos (by rfl),
    List.flatMap_append, List.flatMap_cons] at hnodup
  have hXmem : (⟨"Locs", ()⟩ : Expression.Ident)
      ∈ Decl.names (Decl.type (.data locsBlock) .empty) := by
    simp [Decl.names, TypeDecl.names, locsBlock, locsDt]
  have hdnames : (⟨"Locs", ()⟩ : Expression.Ident)
      ∈ Decl.names (Decl.type (.data b) mdd) := by
    simp only [Decl.names, TypeDecl.names]
    rw [← hname]
    exact List.mem_map.mpr ⟨dt, hdt, rfl⟩
  rw [List.nodup_append] at hnodup
  rcases hd with hpre | hpost
  · have hA : (⟨"Locs", ()⟩ : Expression.Ident)
        ∈ (preL.filter (fun d => declNameKind d == DeclKind.type)).flatMap Decl.names :=
      List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hpre, by rfl⟩, hdnames⟩
    exact (hnodup.2.2 _ hA _ (List.mem_append.mpr (.inl hXmem))) rfl
  · have hB : (⟨"Locs", ()⟩ : Expression.Ident)
        ∈ (postL.filter (fun d => declNameKind d == DeclKind.type)).flatMap Decl.names :=
      List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hpost, by rfl⟩, hdnames⟩
    have hnd2 := hnodup.2.1
    rw [List.nodup_append] at hnd2
    exact (hnd2.2.2 _ hXmem _ hB) rfl

/-! ## The two new facts, discharged for the checked program -/

/-- The Lambda-level pins of `Extensional.lean` are the written support-block
    literals. -/
private theorem locsCtorP_eq : locsCtorP = locsCtor := rfl

/-- The datatype pin, likewise. -/
private theorem locsDtP_eq : locsDtP = locsDt := rfl

/-- `Core.Factory` binds `Bool.Implies` and no later declaration ever disturbs
    an existing binding, so every runtime factory over `Core.Factory` binds it
    identically. -/
theorem runtimeFactoryOf_boolImplies (ds : List Decl) :
    (runtimeFactoryOf Core.Factory ds)["Bool.Implies"]?
      = some (Lambda.boolImpliesFunc (T := CoreLParams)).func :=
  foldl_addToRuntimeFactory_preserved ds coreFactory_boolImplies

/-- The `$__heap.mkFootprint` lookup and the constructor-uniqueness fact for the
    checked program's runtime factory: the constructor is bound by the support
    block's `Locs` datatype (first occurrence binds), and it is the factory's
    ONLY constructor at the `Locs` sort — Core's built-ins are constructor-free
    (kernel computation), declared functions carry the written program's flags
    (all `false`: the support block by computation, the client by `hnoctor`),
    and any other datatype's constructor would name a second `Locs` datatype,
    contradicting the checker's name-uniqueness output. -/
theorem checked_extensional_entries {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (hnoctor : ∀ d ∈ rest, ∀ f ∈ d.functions, f.isConstr = Bool.false) :
    (runtimeFactoryOf Core.Factory P'.decls)["$__heap.mkFootprint"]?
        = some (constrFunc (T := CoreLParams) locsCtorP locsDtP) ∧
    (∀ g ∈ (runtimeFactoryOf Core.Factory P'.decls).toArray, g.isConstr = Bool.true →
      ∀ vt' : TyVarVal, LMonoTy.substTyVars vt' g.output = .tcons "Locs" [] →
      g = constrFunc (T := CoreLParams) locsCtorP locsDtP) := by
  -- every function declaration of the checked program is constructor-free
  have hrelP : DeclsAnnotRel [] q.decls P'.decls :=
    typeCheck_annotRel options q P' none Lambda.FactoryG.default hck
  have hwritten : ∀ d ∈ q.decls, ∀ f ∈ d.functions, f.isConstr = Bool.false := by
    rw [hq]
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact supportDeclsBeforeHeap_no_constr info d h
    · exact hnoctor d h
  have hfuncs : ∀ d' ∈ P'.decls, ∀ f ∈ d'.functions, f.isConstr = Bool.false :=
    DeclsAnnotRel_no_constr hrelP hwritten
  -- the walk: split the written program at `Locs.none`, sub-split at the
  -- `Locs` datatype block (the same walk as `checked_locs_entries`)
  have hq' : q.decls = (supportDeclsBeforeHeap info).take 16 ++ Decl.func noneWritten .empty ::
      ((supportDeclsBeforeHeap info).drop 17 ++ rest) := by
    rw [hq]
    have h := congrArg (· ++ rest) (supportDeclsBeforeHeap_none_split info)
    simpa [List.append_assoc] using h
  obtain ⟨pre', f', md', post', C₁, C₂, Cfin, hP', hpreRel, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩ := checked_func_at hck hana hq'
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
  obtain ⟨Ca, Cb, hpre₂WT, hdxWT, hpost₂WT⟩ := DeclsWellTyped_split hpreWT
  have hadd := DeclWellTyped_data_inv hdxWT
  obtain ⟨-, ds2, fgen, fs2, ks2, -, hfgen, -, -, -⟩ :=
    Lambda.LContext.addMutualBlock_ok_eq _ _ _ hadd
  have hctor_fgen := genBlockFactory_locs_ctor hfgen
  have hfpfresh : "$__heap.mkFootprint" ∉ Ca.functions :=
    addMutualBlock_name_fresh hadd hfgen hctor_fgen
  -- the checked declarations, split at the `Locs` block
  have hP'2 : P'.decls = pre₂' ++ Decl.type (.data locsBlock) .empty ::
      (post₂' ++ Decl.func f' md' :: post') := by
    rw [hP']
    simp [List.append_assoc]
  have hdfe : declFactoryEntries (Decl.type (.data locsBlock) .empty)
      = fgen.toArray.toList := by
    simp only [declFactoryEntries, hfgen]
  constructor
  · -- the `$__heap.mkFootprint` lookup: first occurrence binds at the block;
    -- the constructor is the second generated entry (after the eliminator)
    rw [hP'2]
    exact runtimeFactoryOf_first Core.Factory pre₂' _
      (Decl.type (.data locsBlock) .empty)
      (constrFunc (T := CoreLParams) locsCtorP locsDtP)
      (locsGenList.take 1) (locsGenList.drop 2)
      (by rw [hdfe, genBlockFactory_locs_toList hfgen]; rfl)
      (coreFactory_not_mem (by
        show ("$__heap.mkFootprint" : String) ∈ generatedHeapNames
        simp [generatedHeapNames]))
      (by
        intro hmemb
        rw [List.map_append] at hmemb
        rcases List.mem_append.mp hmemb with h1 | h2
        · exact DeclsWellTyped_entry_names hpre₂WT hfpfresh h1
        · exact absurd h2 (by decide))
  · -- the uniqueness fact
    intro g hg hc vt' hout
    rcases runtimeFactoryOf_mem hg with hcore | ⟨d, hd, hdg⟩
    · rw [coreFactory_no_constr hcore] at hc
      exact Bool.noConfusion hc
    · rcases declFactoryEntries_cases hdg with ⟨f, hf, rfl⟩ | ⟨b, mdd, fgen2, rfl, hgen2, hgb⟩
      · -- declared functions are constructor-free
        have hfalse : (f.toLFunc).isConstr = Bool.false := by
          rw [toLFunc_isConstr]
          exact hfuncs d hd f hf
        rw [hfalse] at hc
        exact Bool.noConfusion hc
      · -- generated entries: only a constructor carries the flag
        rcases genBlockFactory_mem hgen2 hgb with helim | hconstr | htester | hdestr | hudestr
        · rw [elimFuncs_no_constr helim] at hc
          exact Bool.noConfusion hc
        · obtain ⟨dt, hdt, c, hcc, rfl⟩ := hconstr
          -- the output sort's head names the datatype, so the datatype is `Locs`
          rw [constrFunc_output] at hout
          simp only [LMonoTy.substTyVars] at hout
          injection hout with hname hargs
          -- the only `Locs` datatype is the support block's
          rw [hP'2] at hd
          rcases List.mem_append.mp hd with hpre | hrestm
          · exact ((locs_name_unique hP'2 (hnodup .type) (Or.inl hpre) hdt hname)).elim
          · rcases List.mem_cons.mp hrestm with hX | hpost
            · -- the block itself: its one datatype, its one constructor
              injection hX with hty hmdd
              injection hty with hb
              subst hb
              have hdt' : dt = locsDt := by simpa [locsBlock] using hdt
              subst hdt'
              have hcc' : c = locsCtor := by simpa [locsDt] using hcc
              subst hcc'
              rw [locsCtorP_eq, locsDtP_eq]
            · exact ((locs_name_unique hP'2 (hnodup .type) (Or.inr hpost) hdt hname)).elim
        · obtain ⟨dt, hdt, c, hcc, rfl⟩ := htester
          rw [testerFunc_isConstr] at hc
          exact Bool.noConfusion hc
        · obtain ⟨dt, hdt, c, hcc, hmem2⟩ := hdestr
          rw [destructorFuncs_no_constr hmem2] at hc
          exact Bool.noConfusion hc
        · obtain ⟨dt, hdt, c, hcc, hmem2⟩ := hudestr
          rw [unsafeDestructorFuncs_no_constr hmem2] at hc
          exact Bool.noConfusion hc

/-! ## The law for the checked program -/

/-- The factory facts of `Locs.extensional`, discharged for the checked
    program's runtime factory. Carries the client hypothesis `hnoctor`
    (see the module docstring). -/
theorem locsExtensionalFacts_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (hnoctor : ∀ d ∈ rest, ∀ f ∈ d.functions, f.isConstr = Bool.false) :
    LocsExtensionalFacts (runtimeFactoryOf Core.Factory P'.decls) := by
  obtain ⟨hfp, hctor⟩ := checked_extensional_entries hck hana hq hnoctor
  refine ⟨?_, ?_, hfp, hctor, ?_⟩
  · exact ⟨heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc, heapLoc,
      mem_lookup_checked hck hana hq⟩
  · refine ⟨⟨"$__tvar0", ()⟩, #[.evalIfConstr 0],
      fun _ _ => destructorConcreteEval (T := CoreLParams) locsDt locsCtor 0, ?_, ?_⟩
    · rw [bits_lookup_checked hck hana hq, locs_bits_shape]
    · intro md oty m₁ m₂ ann arg
      exact locs_bits_selector md oty m₁ m₂ ann arg
  · exact runtimeFactoryOf_boolImplies P'.decls

/-- Layer-2 `Locs.extensional`: the documented law — its requested axiom text
    verbatim through translator and type checker (it carries no trigger) —
    denotes `true` under every consistent interpretation of the checked
    program's runtime factory, for every typed program whose written
    declarations start with the shipped support block and declare no
    constructor-flagged client function (`hnoctor`; see the module docstring).

    Carries `q.CFGAnalysesCorrect`;
    see `locsExtensional_valid_checked_of_no_cfg` for structured-body
    clients. -/
theorem locsExtensional_valid_checked {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (hnoctor : ∀ d ∈ rest, ∀ f ∈ d.functions, f.isConstr = Bool.false)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawExtensional md)
      (lawExtensional_ty md) :=
  locsExtensional_valid (locsExtensionalFacts_checked hck hana hq hnoctor) md

/-- The corollary for structured-body clients: a program with no CFG bodies
    meets the analysis hypothesis outright. -/
theorem locsExtensional_valid_checked_of_no_cfg {options : VerifyOptions} {q P' : Program}
    {rest : List Decl} {info : HeapInfo}
    (hck : Core.typeCheck options q = .ok P')
    (hnocfg : ∀ proc md, Decl.proc proc md ∈ q.decls → ∀ c o, proc.body ≠ .cfg c o)
    (hq : q.decls = supportDeclsBeforeHeap info ++ rest)
    (hnoctor : ∀ d ∈ rest, ∀ f ∈ d.functions, f.isConstr = Bool.false)
    (md : CoreExprMetadata) :
    Valid (runtimeFactoryOf Core.Factory P'.decls) (lawExtensional md)
      (lawExtensional_ty md) :=
  locsExtensional_valid_checked hck (Program.CFGAnalysesCorrect.of_no_cfg hnocfg) hq
    hnoctor md

/- Axiom audit: the proofs use only the three standard axioms — no `sorryAx`,
no `Lean.ofReduceBool` (`native_decide`; the one `decide` here is
`decide +kernel`, a kernel computation). The names are module-mangled because
`Valid` is not `public` upstream (see the NOTE in `MemNone.lean`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.ExtensionalChecked.0.Core.Heap.Proofs.DirectLaws.locsExtensional_valid_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsExtensional_valid_checked

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.ExtensionalChecked.0.Core.Heap.Proofs.DirectLaws.locsExtensional_valid_checked_of_no_cfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsExtensional_valid_checked_of_no_cfg

end Core.Heap.Proofs.DirectLaws
