/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.DeductiveVerification
public import Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.DL.Lambda.FactoryProps

/-! # Runtime factories

A runtime factory (`runtimeFactoryOf`) is a base factory with the functions each declaration
contributes (`declFns`) pushed in order (`runtimeFactoryOf_eq`). With distinct names, every
function the base and the declarations contribute (`contributed`) is found under its name
(`getElem?_runtimeFactoryOf_of_contributed`), and only those are
(`mem_contributed_of_runtimeFactoryOf`).
-/

public section

namespace Core

open Lambda Core.Specification.Analysis

/-- A runtime factory is the base with the functions the declarations contribute pushed in
    order. -/
theorem runtimeFactoryOf_eq (F : Lambda.Factory CoreLParams) (decls : List Decl) :
    runtimeFactoryOf F decls = (decls.flatMap declFns).foldl Lambda.FactoryG.pushIfNew F := by
  induction decls generalizing F with
  | nil => rfl
  | cons d ds ih =>
    simp only [runtimeFactoryOf, List.foldl_cons, List.flatMap_cons, List.foldl_append] at ih ⊢
    rw [← Decl.addToRuntimeFactory_eq]
    exact ih _

/-- Adding a declaration to the runtime factory keeps the function found under a name. -/
private theorem getElem?_addToRuntimeFactory_of {F : Lambda.Factory CoreLParams} {n : String}
    {g : LFunc CoreLParams} (h : F[n]? = some g) (d : Decl) :
    (d.addToRuntimeFactory F)[n]? = some g := by
  rw [Decl.addToRuntimeFactory_eq]
  exact Lambda.FactoryG.getElem?_foldl_pushIfNew_of _ h

/-- The functions the factory `F` and the declarations `decls` contribute to a runtime
    factory, in order. -/
@[expose] def contributed (F : Lambda.Factory CoreLParams) (decls : List Decl) : List
    (LFunc CoreLParams) :=
  F.toArray.toList ++ decls.flatMap declFns

/-- The functions contributed before a declaration are a sublist of those contributed by all of
    them. -/
theorem contributed_take_sublist (F : Lambda.Factory CoreLParams) (decls : List Decl)
    (i : Nat) :
    List.Sublist (contributed F (decls.take i)) (contributed F decls) := by
  unfold contributed
  refine List.Sublist.append_left ?_ _
  conv => rhs; rw [← List.take_append_drop i decls]
  rw [List.flatMap_append]
  exact List.sublist_append_left _ _

/-- A function a factory and declarations contribute, with names all distinct, is found in
    the runtime factory under its name. -/
theorem getElem?_runtimeFactoryOf_of_contributed {F : Lambda.Factory CoreLParams}
    {decls : List Decl} (hd : ((contributed F decls).map (·.name.name)).Nodup)
    {f : LFunc CoreLParams} (hf : f ∈ contributed F decls) :
    (Core.Specification.Analysis.runtimeFactoryOf F decls)[f.name.name]? = some f := by
  rw [runtimeFactoryOf_eq]
  unfold contributed at hd hf
  rw [List.map_append, List.nodup_append] at hd
  rcases List.mem_append.mp hf with hf | hf
  · exact Lambda.FactoryG.getElem?_foldl_pushIfNew_of _ (Lambda.FactoryG.getElem?_of_mem_toArray F f
      (Array.mem_toList_iff.mp hf))
  · refine Lambda.FactoryG.get?_foldl_pushIfNew_of_mem f _ F hf ?_ hd.2.1
    intro hmem
    rw [Lambda.FactoryG.mem_iff_mem_names, ← Array.mem_toList_iff, Array.toList_map] at hmem
    exact hd.2.2 _ hmem _ (List.mem_map_of_mem hf) rfl

/-- Every function of a runtime factory is one the base or the declarations contribute. -/
theorem mem_contributed_of_runtimeFactoryOf {F : Lambda.Factory CoreLParams}
    {decls : List Decl}
    {f : LFunc CoreLParams}
    (hf : f ∈ (Core.Specification.Analysis.runtimeFactoryOf F decls).toArray) :
    f ∈ contributed F decls := by
  rw [runtimeFactoryOf_eq] at hf
  rcases Lambda.FactoryG.mem_foldl_pushIfNew _ _ _ hf with h | h
  · exact List.mem_append_left _ (Array.mem_toList_iff.mpr h)
  · exact List.mem_append_right _ h

end Core

end -- public section
