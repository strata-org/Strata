/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Core.Typing.Soundness.ProgramAnnotRel
import all Strata.Languages.Core.Typing.Soundness.Core
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.TypeFactoryProps
import all Strata.DL.Lambda.LExprTypeEnv
import all StrataTest.HeapProofs.DirectLaws.FactoryPrefix

/-! # Direct heap laws: positional extraction from the checked program

`Core.typeCheck`'s soundness inventory describes its output as a whole:
`typeCheck_annotRel` relates the checked declaration list to the written one
pointwise (`DeclsAnnotRel`), and `typeCheck_sound_output` types it
(`DeclsWellTyped`), both threading state down the list (the alias list and the
`LContext` respectively). The law targets sit at known positions of the written
list (`elaborate_hosted_shape`), so this module splits both relations at a
position: given `decls = pre ++ d :: post`, it extracts the checked counterpart
`d'` of `d` together with its relation to `d` (`DeclAnnotRel` at the aliases the
checked prefix accumulates) and its typing (`DeclWellTyped` from the context the
checked prefix builds), keeping the prefix/suffix relations for further walking.
`checked_func_at` packages this for a function target, inverting the
declaration-level relations down to `FuncAnnotRel` and `FuncWellTyped` — the
exact inputs of the rigidity lemmas in `CheckedRigidity.lean`. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Imperative Core Core.TypeSpec

/-- The aliases in scope after the declarations `ds`, starting from `al`:
    `Decl.aliasesAfter` folded over the list. -/
def aliasesAfterDecls (ds : List Decl) (al : List TypeAlias) : List TypeAlias :=
  ds.foldl (fun al d => d.aliasesAfter al) al

/-- Splitting `DeclsAnnotRel` at a position of the written list: the checked
    list splits at the same position, the prefixes and suffixes are related, and
    the split declaration is related at the aliases the checked prefix
    accumulates. -/
theorem DeclsAnnotRel_split {aliases : List TypeAlias} {pre post ds' : List Decl} {d : Decl}
    (h : DeclsAnnotRel aliases (pre ++ d :: post) ds') :
    ∃ pre' d' post', ds' = pre' ++ d' :: post' ∧
      DeclsAnnotRel aliases pre pre' ∧
      DeclAnnotRel (aliasesAfterDecls pre' aliases) d d' ∧
      DeclsAnnotRel (d'.aliasesAfter (aliasesAfterDecls pre' aliases)) post post' := by
  induction pre generalizing aliases ds' with
  | nil =>
    cases h with
    | cons hd hds =>
      rename_i d' ds''
      exact ⟨[], d', ds'', rfl, .nil _, hd, hds⟩
  | cons p ps ih =>
    cases h with
    | cons hd hds =>
      rename_i p' ds''
      obtain ⟨pre', d', post', rfl, hpre, hdd, hpost⟩ := ih hds
      exact ⟨p' :: pre', d', post', rfl, .cons hd hpre, hdd, hpost⟩

/-- Splitting `DeclsWellTyped` at a position: some context types the prefix, the
    split declaration steps it, and the suffix is typed from there. -/
theorem DeclsWellTyped_split {P : Program} {C C' : LContext CoreLParams} {ts : TypeScopes}
    {pre post : List Decl} {d : Decl}
    (h : DeclsWellTyped P C ts (pre ++ d :: post) C') :
    ∃ C₁ C₂, DeclsWellTyped P C ts pre C₁ ∧ DeclWellTyped P C₁ ts d C₂ ∧
      DeclsWellTyped P C₂ ts post C' := by
  induction pre generalizing C with
  | nil =>
    cases h with
    | cons _ Cmid _ _ _ _ h1 h2 => exact ⟨C, Cmid, .nil _ _, h1, h2⟩
  | cons p ps ih =>
    cases h with
    | cons _ Cmid _ _ _ _ h1 h2 =>
      obtain ⟨C₁, C₂, hpre, hd, hpost⟩ := ih h2
      exact ⟨C₁, C₂, .cons _ _ _ _ _ _ h1 hpre, hd, hpost⟩

/-- `DeclAnnotRel` off a written function declaration: the checked declaration
    is a function declaration whose function is `FuncAnnotRel`-related. -/
theorem DeclAnnotRel_func_inv {aliases : List TypeAlias} {f : Function}
    {md : MetaData Core.Expression} {d' : Decl}
    (h : DeclAnnotRel aliases (.func f md) d') :
    ∃ f' md', d' = .func f' md' ∧ FuncAnnotRel aliases f f' := by
  obtain ⟨-, hm⟩ := h
  cases d' <;> try exact hm.elim
  case func f' md' => exact ⟨f', md', rfl, hm⟩

/-- `DeclWellTyped` at a function declaration, inverted to its fields. -/
theorem DeclWellTyped_func_inv {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {f : Function} {md : MetaData Core.Expression}
    (h : DeclWellTyped P C ts (.func f md) C') :
    ¬ f.isRecursive ∧ f.name.name ∉ C.functions ∧ FuncWellTyped C ts f ∧
      FactoryExtendedBy (fun a g => g = a) C C' [f.toLFunc] := by
  cases h with
  | func _ _ _ _ hrec hmem hwt hext => exact ⟨hrec, hmem, hwt, hext⟩

/-- The variable scopes `typeCheck_sound_output` types the checked program in. -/
abbrev ts₀ : TypeScopes := (Lambda.TEnv.default (IDMeta := Unit)).context.types

/-- A function target of the checked program, extracted at its written position.

    Given a successful default-parameter `Core.typeCheck` run on `q` (the
    elaborated program) and a split of `q.decls` at a written function
    declaration, the checked declaration list splits at the same position into a
    checked function related by `FuncAnnotRel` (at the aliases the checked
    prefix accumulates) and typed by `FuncWellTyped` (in the context the checked
    prefix builds, whose factory does not yet bind the function's name and which
    the declaration extends by exactly its `toLFunc`). The prefix/suffix
    relations and the per-kind name distinctness of the checked program ride
    along for the later walking stages. -/
theorem checked_func_at {options : VerifyOptions} {q P' : Program}
    {pre post : List Decl} {f : Function} {md : MetaData Core.Expression}
    (hck : Core.typeCheck options q = .ok P')
    (hana : q.CFGAnalysesCorrect)
    (hq : q.decls = pre ++ .func f md :: post) :
    ∃ pre' f' md' post' C₁ C₂ Cfin,
      P'.decls = pre' ++ .func f' md' :: post' ∧
      DeclsAnnotRel [] pre pre' ∧
      FuncAnnotRel (aliasesAfterDecls pre' []) f f' ∧
      DeclsWellTyped P' initTyContext ts₀ pre' C₁ ∧
      (¬ f'.isRecursive) ∧ f'.name.name ∉ C₁.functions ∧
      FuncWellTyped C₁ ts₀ f' ∧
      FactoryExtendedBy (fun a g => g = a) C₁ C₂ [f'.toLFunc] ∧
      DeclsWellTyped P' C₂ ts₀ post' Cfin ∧
      (∀ k, (programNamesOfKind P' k).Nodup) := by
  have hrel : ProgramAnnotRel q P' :=
    typeCheck_annotRel options q P' none Lambda.FactoryG.default hck
  obtain ⟨hnodup, C', hdecls⟩ := (typeCheck_sound_output options q P' hck hana).1
  unfold ProgramAnnotRel at hrel
  rw [hq] at hrel
  obtain ⟨pre', d', post', hP', hpre, hd, hpost⟩ := DeclsAnnotRel_split hrel
  obtain ⟨f', md', rfl, hfrel⟩ := DeclAnnotRel_func_inv hd
  rw [hP'] at hdecls
  obtain ⟨C₁, C₂, hpreWT, hdWT, hpostWT⟩ := DeclsWellTyped_split hdecls
  obtain ⟨hrec, hmem, hfwt, hext⟩ := DeclWellTyped_func_inv hdWT
  exact ⟨pre', f', md', post', C₁, C₂, C', hP', hpre, hfrel, hpreWT, hrec, hmem, hfwt,
    hext, hpostWT, hnodup⟩

/-! ## The factory the walk builds covers the prefix entries

`runtimeFactoryOf_first` needs the target's name absent from every factory entry
the declarations before it generate. The typing walk supplies that: each typed
declaration step keeps every factory name and adds all of its own
`declFactoryEntries` names, so everything a prefix generates is in the context it
reaches — and the target step's own freshness hypothesis (`name ∉ C₁.functions`)
then excludes the target's name from the whole prefix. -/

/-- Registering a known type leaves the factory unchanged. -/
private theorem addKnownTypeWithError_functions {C C' : LContext CoreLParams}
    {k : KnownType} {f : Strata.Message}
    (h : C.addKnownTypeWithError k f = .ok C') : C'.functions = C.functions := by
  simp only [LContext.addKnownTypeWithError, bind, Except.bind] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Except.ok.injEq] at h
    rw [← h]

/-- Membership in a factory, read off its entry list. -/
private theorem factory_mem_iff_toList {F : Lambda.Factory CoreLParams} {nm : String} :
    nm ∈ F ↔ nm ∈ F.toArray.toList.map (fun g => g.name.name) := by
  rw [Lambda.FactoryG.mem_iff_mem_names, Array.mem_def, Array.toList_map]

/-- A typed declaration step keeps every factory name and holds every one of the
    declaration's own entries. -/
theorem DeclWellTyped_functions {P : Program} {C C' : LContext CoreLParams} {ts : TypeScopes}
    {d : Decl} (h : DeclWellTyped P C ts d C') :
    (∀ nm, nm ∈ C.functions → nm ∈ C'.functions) ∧
    (∀ fn ∈ declFactoryEntries d, fn.name.name ∈ C'.functions) := by
  cases h with
  | type_con _ _ _ _ hadd =>
    have hfn : C'.functions = C.functions := addKnownTypeWithError_functions hadd
    exact ⟨fun nm hnm => hfn ▸ hnm, fun fn hfn' => by simp [declFactoryEntries] at hfn'⟩
  | type_syn _ _ _ _ _ _ =>
    exact ⟨fun _ h => h, fun fn hfn' => by simp [declFactoryEntries] at hfn'⟩
  | type_data _ _ _ _ hadd =>
    obtain ⟨fgen, hfgen, htl⟩ := Lambda.LContext.addMutualBlock_functions_toList hadd
    constructor
    · intro nm hnm
      rw [factory_mem_iff_toList] at hnm ⊢
      rw [htl, List.map_append]
      exact List.mem_append_left _ hnm
    · intro fn hfn
      have hmem : fn ∈ fgen.toArray.toList := by
        simpa [declFactoryEntries, hfgen] using hfn
      rw [factory_mem_iff_toList, htl, List.map_append]
      exact List.mem_append_right _ (List.mem_map_of_mem hmem)
  | ax _ _ _ _ _ =>
    exact ⟨fun _ h => h, fun fn hfn' => by simp [declFactoryEntries] at hfn'⟩
  | «lemma» _ _ _ _ _ _ =>
    exact ⟨fun _ h => h, fun fn hfn' => by simp [declFactoryEntries] at hfn'⟩
  | distinct _ _ _ _ _ _ =>
    exact ⟨fun _ h => h, fun fn hfn' => by simp [declFactoryEntries] at hfn'⟩
  | proc _ _ _ _ =>
    exact ⟨fun _ h => h, fun fn hfn' => by simp [declFactoryEntries] at hfn'⟩
  | func _ _ _ _ hrec hmem hwt hext =>
    constructor
    · intro nm hnm
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp
        ((Lambda.FactoryG.mem_iff_getElem?_isSome _ nm).mp hnm)
      rw [Lambda.FactoryG.mem_iff_getElem?_isSome, hext.preserves_old nm g hg]
      rfl
    · intro fn hfn
      simp only [declFactoryEntries, List.mem_singleton] at hfn
      subst hfn
      obtain ⟨g, hg, -⟩ := hext.contains_new _ (List.mem_singleton.mpr rfl)
      rw [Lambda.FactoryG.mem_iff_getElem?_isSome, hg]
      rfl
  | recFuncBlock _ _ _ _ _ _ _ hne hmem hnoinline hstubs hfull hextStub hext hwts hrec' =>
    constructor
    · intro nm hnm
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp
        ((Lambda.FactoryG.mem_iff_getElem?_isSome _ nm).mp hnm)
      rw [Lambda.FactoryG.mem_iff_getElem?_isSome, hext.preserves_old nm g hg]
      rfl
    · intro fn hfn
      simp only [declFactoryEntries] at hfn
      obtain ⟨g, hg, -⟩ := hext.contains_new fn (by rw [hfull]; exact hfn)
      rw [Lambda.FactoryG.mem_iff_getElem?_isSome, hg]
      rfl

/-- A typed declaration list keeps every factory name and holds every entry its
    declarations generate. -/
theorem DeclsWellTyped_functions {P : Program} {C C' : LContext CoreLParams} {ts : TypeScopes}
    {ds : List Decl} (h : DeclsWellTyped P C ts ds C') :
    (∀ nm, nm ∈ C.functions → nm ∈ C'.functions) ∧
    (∀ fn ∈ ds.flatMap declFactoryEntries, fn.name.name ∈ C'.functions) := by
  induction h with
  | nil _ _ => exact ⟨fun _ h => h, by simp⟩
  | cons _ _ _ _ _ _ h1 h2 ih =>
    obtain ⟨hmono, hents⟩ := DeclWellTyped_functions h1
    obtain ⟨hmono', hents'⟩ := ih
    refine ⟨fun nm hnm => hmono' nm (hmono nm hnm), ?_⟩
    intro fn hfn
    rw [List.flatMap_cons, List.mem_append] at hfn
    rcases hfn with hfn | hfn
    · exact hmono' _ (hents fn hfn)
    · exact hents' fn hfn

/-- A name the walk's endpoint lacks is not among the entry names a typed prefix
    generates. -/
theorem DeclsWellTyped_entry_names {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} (h : DeclsWellTyped P C ts ds C')
    {nm : String} (hnm : nm ∉ C'.functions) :
    nm ∉ (ds.flatMap declFactoryEntries).map (fun g => g.name.name) := by
  intro hmem
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hmem
  exact hnm ((DeclsWellTyped_functions h).2 fn hfn)

/-! ## Reading a datatype block's generated entries out of the walk

`DeclWellTyped` at a datatype block is exactly `LContext.addMutualBlock`
succeeding: the context's factory gains `genBlockFactory`'s entries after its
existing ones, and the combined factory's name uniqueness makes every generated
name fresh in the context before the block. A generated binding then transports
down the rest of the walk at its value: every later declaration step keeps
existing bindings (`DeclsWellTyped_getElem?_preserved`). -/

/-- `DeclWellTyped` at a datatype block, inverted to the context step. -/
theorem DeclWellTyped_data_inv {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {block : Lambda.MutualDatatype Unit} {md : MetaData Core.Expression}
    (h : DeclWellTyped P C ts (.type (.data block) md) C') :
    C.addMutualBlock block = .ok C' := by
  cases h with
  | type_data _ _ _ _ hadd => exact hadd

/-- A successful `tryAddAll` looks a name up in the existing factory first, then in
    the pushed array (first occurrence wins). -/
theorem tryAddAll_getElem? {F F' : Lambda.Factory CoreLParams}
    {a : Array (LFunc CoreLParams)}
    (h : F.tryAddAll a = .ok F') (n : String) :
    F'[n]? = (F[n]?).or (a.toList.find? (fun f => f.name.name == n)) := by
  unfold Lambda.FactoryG.tryAddAll at h
  rw [← Array.foldlM_toList] at h
  rw [Lambda.FactoryG.foldlM_tryPush_eq _ F F' h, Lambda.FactoryG.getElem?_foldl_pushIfNew]

/-- The empty factory misses every name. -/
theorem default_getElem?_none (n : String) :
    (Lambda.FactoryG.default (T := CoreLParams) (L := CoreIdent))[n]? = none := by
  rw [Lambda.FactoryG.getElem?_eq_find?]
  rfl

/-- A name `genBlockFactory` binds for a successfully added block is fresh in the
    context's factory before the block: the combined factory's names are unique,
    and the generated entries sit after the existing ones. -/
theorem addMutualBlock_name_fresh {C C' : LContext CoreLParams}
    {block : Lambda.MutualDatatype Unit}
    (hadd : C.addMutualBlock block = .ok C') {fgen : Lambda.Factory CoreLParams}
    (hfgen : Lambda.genBlockFactory (T := CoreLParams) block = .ok fgen) {n : String}
    {g : LFunc CoreLParams} (hg : fgen[n]? = some g) :
    n ∉ C.functions := by
  obtain ⟨fgen₂, hfgen₂, htl⟩ := Lambda.LContext.addMutualBlock_functions_toList hadd
  rw [hfgen] at hfgen₂
  simp only [Except.ok.injEq] at hfgen₂
  subst hfgen₂
  intro hmem
  have hgmem := Lambda.FactoryG.getElem?_eq_some_iff'.mp hg
  have hnd := Lambda.FactoryG.name_nodup C'.functions
  rw [htl, List.map_append] at hnd
  have hdisj := (List.nodup_append.mp hnd).2.2
  exact hdisj n (factory_mem_iff_toList.mp hmem) n
    (by rw [← hgmem.2]; exact List.mem_map_of_mem (Array.mem_def.mp hgmem.1)) rfl

/-- Successfully adding a block binds each name `genBlockFactory` binds, in the
    new context, to the generated entry (the existing factory misses it, so the or of
    `getElem?_addFactory` picks the new binding). -/
theorem addMutualBlock_getElem?_new {C C' : LContext CoreLParams}
    {block : Lambda.MutualDatatype Unit}
    (hadd : C.addMutualBlock block = .ok C') {fgen : Lambda.Factory CoreLParams}
    (hfgen : Lambda.genBlockFactory (T := CoreLParams) block = .ok fgen) {n : String}
    {g : LFunc CoreLParams} (hg : fgen[n]? = some g) :
    C'.functions[n]? = some g := by
  have hfresh : n ∉ C.functions := addMutualBlock_name_fresh hadd hfgen hg
  obtain ⟨-, ds, fgen₂, fs, ks, -, hfgen₂, hfs, -, rfl⟩ :=
    Lambda.LContext.addMutualBlock_ok_eq _ _ _ hadd
  rw [hfgen] at hfgen₂
  simp only [Except.ok.injEq] at hfgen₂
  subst hfgen₂
  show fs[n]? = some g
  rw [Lambda.FactoryG.getElem?_addFactory hfs n,
    Lambda.FactoryG.getElem?_eq_none_of_not_mem hfresh, Option.none_or]
  exact hg

/-- A typed declaration step keeps every existing factory binding, at its value. -/
theorem DeclWellTyped_getElem?_preserved {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (h : DeclWellTyped P C ts d C')
    {nm : String} {g : LFunc CoreLParams} (hg : C.functions[nm]? = some g) :
    C'.functions[nm]? = some g := by
  cases h with
  | type_con _ _ _ _ hadd => rw [addKnownTypeWithError_functions hadd]; exact hg
  | type_syn _ _ _ _ _ _ => exact hg
  | type_data _ _ _ _ hadd =>
    obtain ⟨-, ds, fgen, fs, ks, -, -, hfs, -, rfl⟩ :=
      Lambda.LContext.addMutualBlock_ok_eq _ _ _ hadd
    show fs[nm]? = some g
    rw [Lambda.FactoryG.getElem?_addFactory hfs nm, hg]
    rfl
  | ax _ _ _ _ _ => exact hg
  | «lemma» _ _ _ _ _ _ => exact hg
  | distinct _ _ _ _ _ _ => exact hg
  | proc _ _ _ _ => exact hg
  | func _ _ _ _ hrec hmem hwt hext => exact hext.preserves_old nm g hg
  | recFuncBlock _ _ _ _ _ _ _ hne hmem hnoinline hstubs hfull hextStub hext hwts hrec' =>
    exact hext.preserves_old nm g hg

/-- A typed declaration list keeps every existing factory binding, at its value. -/
theorem DeclsWellTyped_getElem?_preserved {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} (h : DeclsWellTyped P C ts ds C')
    {nm : String} {g : LFunc CoreLParams} (hg : C.functions[nm]? = some g) :
    C'.functions[nm]? = some g := by
  induction h with
  | nil _ _ => exact hg
  | cons _ _ _ _ _ _ h1 h2 ih => exact ih (DeclWellTyped_getElem?_preserved h1 hg)

end Core.Heap.Proofs.DirectLaws
