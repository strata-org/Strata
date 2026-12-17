/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import Strata.Languages.Core.Identifiers
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.Languages.Core.Factory
import Strata.Languages.Core.InstWellFormedSemanticsEval

/-! # Direct heap laws: prefix-factory stability

The verifier reads a procedure's verification conditions under the runtime factory
of the declarations *before* that procedure (`Core.Program.factoryBeforeProcedure`,
a prefix of the program's declaration list). `Lambda.Valid` is not monotone under
arbitrary factory extension in general, so the final law statements quantify over
all prefix factories from the generated head onward. This module provides the
stability facts that make those statements uniform:

* `pushIfNew` and every `Decl.addToRuntimeFactory` step preserve existing bindings
  (first declaration wins), so
* once a prefix establishes a binding, every longer prefix — and the whole program —
  keeps it (`runtimeFactoryOf_take_preserved`), and
* Core's built-ins survive into every runtime factory
  (`runtimeFactoryOf_boolNot` discharges `LocsMemNoneFacts.not_get`).

Everything here is independent of the heap-table representation and of how the
generated prelude lists are produced. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Core Core.Specification.Analysis

/-- `pushIfNew` never disturbs an existing binding: the factory keeps the first
    entry pushed under a name. -/
theorem get?_pushIfNew_preserved {T} {F : Lambda.Factory T} (g : LFunc T) {n : String}
    {fn : LFunc T} (hpres : F[n]? = some fn) : (F.pushIfNew g)[n]? = some fn := by
  unfold Lambda.FactoryG.pushIfNew
  split
  · exact hpres
  · rename_i hnew
    rw [Lambda.FactoryG.push_mem_match]
    have hmem : n ∈ F := Lambda.FactoryG.getElem?_some_implies_mem hpres
    have hne : ¬(n = g.name.name) := fun h => hnew (h ▸ hmem)
    rw [ite_eq_right hne]
    exact hpres

/-- Folding `pushIfNew` over any list of images never disturbs an existing binding. -/
theorem get?_foldl_pushIfNew_preserved {T} {α : Type} (g : α → LFunc T) (l : List α)
    {F : Lambda.Factory T} {n : String} {fn : LFunc T} (hpres : F[n]? = some fn) :
    (l.foldl (fun acc x => acc.pushIfNew (g x)) F)[n]? = some fn := by
  induction l generalizing F with
  | nil => simpa using hpres
  | cons x rest ih => simpa using ih (get?_pushIfNew_preserved (g x) hpres)

/-- `Factory.append` never disturbs an existing binding. -/
theorem get?_append_preserved {T} (a : Array (LFunc T)) {F : Lambda.Factory T}
    {n : String} {fn : LFunc T} (hpres : F[n]? = some fn) :
    (F.append a)[n]? = some fn := by
  unfold Lambda.FactoryG.append
  rw [← Array.foldl_toList]
  exact get?_foldl_pushIfNew_preserved id a.toList hpres

/-- A later declaration never changes the factory entry an earlier one established. -/
theorem addToRuntimeFactory_preserved (d : Decl) {F : Lambda.Factory CoreLParams}
    {n : String} {fn : LFunc CoreLParams} (hpres : F[n]? = some fn) :
    (Decl.addToRuntimeFactory F d)[n]? = some fn := by
  unfold Decl.addToRuntimeFactory
  split
  · split
    · exact get?_append_preserved _ hpres
    · exact hpres
  · unfold Decl.addFunctionsToFactory
    split
    · exact get?_pushIfNew_preserved _ hpres
    · exact get?_foldl_pushIfNew_preserved _ _ hpres
    · exact hpres

/-- Folding declarations never disturbs an existing binding. -/
theorem foldl_addToRuntimeFactory_preserved (ds : List Decl) {F : Lambda.Factory CoreLParams}
    {n : String} {fn : LFunc CoreLParams} (hpres : F[n]? = some fn) :
    (ds.foldl Decl.addToRuntimeFactory F)[n]? = some fn := by
  induction ds generalizing F with
  | nil => simpa using hpres
  | cons d rest ih => simpa using ih (addToRuntimeFactory_preserved d hpres)

/-- Extending the declaration list never disturbs a runtime-factory binding. -/
theorem runtimeFactoryOf_append_preserved (base : Lambda.Factory CoreLParams)
    (ds ds' : List Decl) {n : String} {fn : LFunc CoreLParams}
    (h : (runtimeFactoryOf base ds)[n]? = some fn) :
    (runtimeFactoryOf base (ds ++ ds'))[n]? = some fn := by
  unfold runtimeFactoryOf at h ⊢
  rw [List.foldl_append]
  exact foldl_addToRuntimeFactory_preserved ds' h

/-- The stability form: once the runtime factory of the prefix of the
    first `m` declarations binds a name, the factory of every longer prefix binds
    it identically. The final law statements quantify over all `n ≥ m`. -/
theorem runtimeFactoryOf_take_preserved (base : Lambda.Factory CoreLParams) (ds : List Decl)
    {m n : Nat} (hmn : m ≤ n) {nm : String} {fn : LFunc CoreLParams}
    (h : (runtimeFactoryOf base (ds.take m))[nm]? = some fn) :
    (runtimeFactoryOf base (ds.take n))[nm]? = some fn := by
  have hsplit : ds.take n = ds.take m ++ (ds.drop m).take (n - m) := by
    rw [← List.take_add, Nat.add_sub_cancel' hmn]
  rw [hsplit]
  exact runtimeFactoryOf_append_preserved base _ _ h

/-- Core's built-in `Bool.Not` survives into every runtime factory over
    `Core.Factory`: this discharges `LocsMemNoneFacts.not_get` for every prefix. -/
theorem runtimeFactoryOf_boolNot (ds : List Decl) :
    (runtimeFactoryOf Core.Factory ds)["Bool.Not"]?
      = some (Lambda.boolNotFunc (T := CoreLParams)).func :=
  foldl_addToRuntimeFactory_preserved ds coreFactory_boolNot

/-- Core's built-in `Bool.And` survives into every runtime factory over
    `Core.Factory`: this discharges `HeapNullUnallocatedFacts.and_get` for every
    prefix. -/
theorem runtimeFactoryOf_boolAnd (ds : List Decl) :
    (runtimeFactoryOf Core.Factory ds)["Bool.And"]?
      = some (Lambda.boolAndFunc (T := CoreLParams)).func :=
  foldl_addToRuntimeFactory_preserved ds coreFactory_boolAnd

/-! ## First occurrence binds

The complement of first-wins: a name a prefix never contributes is bound by the
first declaration that does contribute it. `declFactoryEntries` flattens
`Decl.addToRuntimeFactory` into the list of `pushIfNew`ed entries, so every
runtime factory is a plain `pushIfNew` fold over the flattened declaration list
(`runtimeFactoryOf_eq_foldl`), where presence and absence both propagate. Layer 2
uses this to read each generated entry out of the checked program's factory: the
pinned function is the first contribution of its name after `Core.Factory` (the
elaborator refuses client declarations bearing API names). -/

/-- The factory entries a declaration contributes, in order: a function adds its
    lifted self, a recursive block all of its functions, a datatype block the
    generated constructor/tester/destructor/eliminator entries, everything else
    nothing. -/
def declFactoryEntries (d : Decl) : List (LFunc CoreLParams) :=
  match d with
  | .type (.data block) _ =>
    match Lambda.genBlockFactory (T := CoreLParams) block with
    | .ok fs => fs.toArray.toList
    | .error _ => []
  | .func f _ => [f.toLFunc]
  | .recFuncBlock fs _ => fs.map (·.toLFunc)
  | _ => []

/-- `Decl.addToRuntimeFactory` is the `pushIfNew` fold over the declaration's
    contributed entries. -/
theorem addToRuntimeFactory_eq_foldl (F : Lambda.Factory CoreLParams) (d : Decl) :
    Decl.addToRuntimeFactory F d
      = (declFactoryEntries d).foldl Lambda.FactoryG.pushIfNew F := by
  cases d with
  | type t md =>
    cases t with
    | data block =>
      unfold Decl.addToRuntimeFactory declFactoryEntries
      cases h : Lambda.genBlockFactory (T := CoreLParams) block with
      | ok fs =>
        simp only [h]
        unfold Lambda.FactoryG.append
        rw [← Array.foldl_toList]
      | error e => simp only [h]; rfl
    | _ => rfl
  | func f md => rfl
  | recFuncBlock fs md =>
    show Decl.addFunctionsToFactory F (.recFuncBlock fs md) = _
    unfold Decl.addFunctionsToFactory declFactoryEntries
    rw [List.foldl_map]
  | ax a md => rfl
  | «lemma» l md => rfl
  | distinct n es md => rfl
  | proc p md => rfl

/-- A runtime factory is the `pushIfNew` fold over the flattened contributed
    entries of its declaration list. -/
theorem runtimeFactoryOf_eq_foldl (base : Lambda.Factory CoreLParams) (ds : List Decl) :
    runtimeFactoryOf base ds
      = (ds.flatMap declFactoryEntries).foldl Lambda.FactoryG.pushIfNew base := by
  induction ds generalizing base with
  | nil => rfl
  | cons d rest ih =>
    rw [List.flatMap_cons, List.foldl_append, ← addToRuntimeFactory_eq_foldl]
    exact ih (Decl.addToRuntimeFactory base d)

/-- `pushIfNew` of a differently-named entry keeps a name absent. -/
theorem not_mem_pushIfNew {T} {F : Lambda.Factory T} {g : LFunc T} {n : String}
    (hne : n ≠ g.name.name) (habs : n ∉ F) : n ∉ F.pushIfNew g := by
  unfold Lambda.FactoryG.pushIfNew
  split
  · exact habs
  · rename_i hnew
    rw [Lambda.FactoryG.push_mem_iff F g hnew]
    exact fun h => h.elim hne habs

/-- Folding `pushIfNew` over entries that avoid a name keeps the name absent. -/
theorem not_mem_foldl_pushIfNew {T} (l : List (LFunc T)) {F : Lambda.Factory T} {n : String}
    (hl : n ∉ l.map (fun g => g.name.name)) (habs : n ∉ F) :
    n ∉ l.foldl Lambda.FactoryG.pushIfNew F := by
  induction l generalizing F with
  | nil => simpa using habs
  | cons g rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simpa using ih hl.2 (not_mem_pushIfNew hl.1 habs)

/-- `pushIfNew` binds an absent name to the pushed entry. -/
theorem get?_pushIfNew_self {T} {F : Lambda.Factory T} (g : LFunc T)
    (hnew : g.name.name ∉ F) : (F.pushIfNew g)[g.name.name]? = some g := by
  have hpush : F.pushIfNew g = F.push g hnew := by
    unfold Lambda.FactoryG.pushIfNew
    rw [dite_eq_right hnew]
  rw [hpush, Lambda.FactoryG.push_mem_match, ite_eq_left rfl]

/-- First occurrence binds, at the entry level: folding `pushIfNew` over
    `l₁ ++ fn :: l₂` from an `fn`-free factory binds `fn`'s name to `fn` whenever
    `l₁` avoids the name — whatever `l₂` contains (first wins). -/
theorem get?_foldl_pushIfNew_first {T} (l₁ l₂ : List (LFunc T)) (fn : LFunc T)
    {F : Lambda.Factory T}
    (hnew : fn.name.name ∉ F)
    (h₁ : fn.name.name ∉ l₁.map (fun g => g.name.name)) :
    ((l₁ ++ fn :: l₂).foldl Lambda.FactoryG.pushIfNew F)[fn.name.name]? = some fn := by
  rw [List.foldl_append, List.foldl_cons]
  exact get?_foldl_pushIfNew_preserved id l₂
    (get?_pushIfNew_self fn (not_mem_foldl_pushIfNew l₁ h₁ hnew))

/-- A name a factory's lookup misses is not a member. -/
theorem not_mem_of_getElem?_eq_none {T} {F : Lambda.Factory T} {n : String}
    (h : F[n]? = none) : n ∉ F := fun hm => by
  rw [Lambda.FactoryG.mem_iff_getElem?_isSome] at hm
  rw [h] at hm
  simp at hm

/-- The names the concrete heap prelude binds in the runtime factory: its defined and
    declared functions, and the constructors, testers and destructors of its datatype
    blocks. None of them is a Core built-in (`coreFactory_absent`), so in the checked
    program's runtime factory each is bound by its generating declaration (first
    occurrence binds). -/
def generatedHeapNames : List String :=
  ["Ref.null", "Ref.tag", "$__heap.ref", "Ref..tag!", "Ref..serial!", "Ref..token!",
   "$__heap.MkAlloc", "$__heapAlloc..members!",
   "$__heap.Alloc.allocated", "$__heap.Alloc.mark", "$__heap.Alloc.freshFor",
   "$__heap.Alloc.grows", "$__heap.Alloc.allocatesExactly",
   "$__heap.mkFootprint", "Locs..bits!",
   "Locs.mem", "Locs.none", "Locs.at", "Locs.object", "Locs.objs", "Locs.union",
   "Locs.subset", "$__heap.Alloc.unallocated", "$__heap.Alloc.unallocatedAt",
   "Heap..alloc!", "Heap..rows!", "$__heap.MkHeap",
   "Heap.allocated", "Heap.grows", "Heap.allocatesExactly",
   "Locs.unallocated", "Locs.unallocatedAt", "$__heap.markHeap", "Heap.onlyModifies"]

/-- Core's built-in factory misses every generated heap name, as a single kernel
    computation over the built-in function array (`Factory` lookups themselves go
    through a hash map, so the lookup is first turned into the list search
    `Lambda.FactoryG.getElem?_ofArray` computes). -/
theorem coreFactory_absent_all :
    (generatedHeapNames.all fun n =>
      ((Core.WFFactoryArray.map (·.func)).toList.find?
        (fun f => f.name.name == n)).isNone) = Bool.true := by
  simp only [Core.WFFactoryArray, Array.toList_map, Array.toList_appendList,
    List.map_append]
  decide +kernel

/-- The lookup form of `coreFactory_absent_all`, one name at a time. -/
theorem coreFactory_absent {n : String} (h : n ∈ generatedHeapNames) :
    (Core.Factory)[n]? = none := by
  have hCF : (Core.Factory : Lambda.Factory CoreLParams)
      = Lambda.FactoryG.ofArray (Core.WFFactoryArray.map (·.func)) := rfl
  rw [hCF, Lambda.FactoryG.getElem?_ofArray]
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp coreFactory_absent_all n h)

/-- The membership form of `coreFactory_absent`. -/
theorem coreFactory_not_mem {n : String} (h : n ∈ generatedHeapNames) :
    n ∉ (Core.Factory : Lambda.Factory CoreLParams) :=
  not_mem_of_getElem?_eq_none (coreFactory_absent h)

/-- First occurrence binds, at the declaration level: if the base factory lacks the
    name, the declarations before `d` never contribute it, and `d` contributes `fn`
    first among its own entries, then the runtime factory of any list around `d`
    binds the name to `fn`. -/
theorem runtimeFactoryOf_first (base : Lambda.Factory CoreLParams) (pre post : List Decl)
    (d : Decl) (fn : LFunc CoreLParams) (e₁ e₂ : List (LFunc CoreLParams))
    (hd : declFactoryEntries d = e₁ ++ fn :: e₂)
    (hnew : fn.name.name ∉ base)
    (hpre : fn.name.name ∉ (pre.flatMap declFactoryEntries ++ e₁).map (fun g => g.name.name)) :
    (runtimeFactoryOf base (pre ++ d :: post))[fn.name.name]? = some fn := by
  rw [runtimeFactoryOf_eq_foldl, List.flatMap_append, List.flatMap_cons, hd]
  have hassoc : pre.flatMap declFactoryEntries
        ++ ((e₁ ++ fn :: e₂) ++ post.flatMap declFactoryEntries)
      = (pre.flatMap declFactoryEntries ++ e₁)
        ++ fn :: (e₂ ++ post.flatMap declFactoryEntries) := by
    simp [List.append_assoc]
  rw [hassoc]
  exact get?_foldl_pushIfNew_first _ _ fn hnew hpre

end Core.Heap.Proofs.DirectLaws
