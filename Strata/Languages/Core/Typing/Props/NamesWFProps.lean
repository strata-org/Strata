/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Spec.NamesWF
public import Strata.Languages.Core.Typing.Spec.ProgramTypeSpec
import Strata.DL.Lambda.LExprTypeEnvProps
import Strata.DL.Lambda.LTyWFCheckSound
import all Strata.DL.Lambda.LExprTypeEnv
import Strata.DL.Lambda.TypeFactoryProps
import Strata.Languages.Core.Typing.Props.FactoryRegistrationProps
import Strata.DL.Lambda.DatatypeFactoryWFProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.TypeFactory
import all Strata.Languages.Core.Typing.Spec.ProgramTypeSpec
import all Strata.Languages.Core.Typing.Spec.DatatypeTypeSpec
import Strata.Languages.Core.Typing.Props.DatatypeTypeProps
import all Strata.Languages.Core.Typing.Spec.FunctionTypeSpec
import all Strata.Languages.Core.Typing.Spec.ProcedureTypeSpec
import Strata.Languages.Core.StatementProps
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Typing.Spec.NamesWF
import all Strata.Languages.Core.Procedure
import Strata.Languages.Core.ProcedureProps

/-! ## Typing implies the name conditions

A program typed by the typechecker spec has valid names (`ProgramNamesWF.of_programHasType`).
-/

namespace Core

open Lambda Imperative

namespace TypeSpec

public section

/-- Registering a mutual datatype block keeps every function of the context and adds each
    function generated for the block. -/
theorem addMutualBlock_mem_functions {C C' : LContext CoreLParams}
    {block : List (LDatatype Unit)} (h : C.addMutualBlock block = .ok C') (n : String)
    (hn : n ∈ C.functions ∨ n ∈ MutualDatatype.generatedFuncNames block) :
    n ∈ C'.functions := by
  obtain ⟨fgen, hfgen, hlist⟩ := LContext.addMutualBlock_functions_toList h
  rw [FactoryG.mem_iff_mem_names]
  rcases hn with hold | hnew
  · rw [FactoryG.mem_iff_mem_names] at hold
    obtain ⟨g, hg, hgn⟩ := Array.mem_map.mp hold
    refine Array.mem_map.mpr ⟨g, ?_, hgn⟩
    rw [Array.mem_def, hlist]
    exact List.mem_append_left _ (Array.mem_def.mp hg)
  · have hnames := genBlockFactory_names hfgen
    rw [← hnames] at hnew
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hnew
    refine Array.mem_map.mpr ⟨g, ?_, hgn⟩
    rw [Array.mem_def, hlist]
    exact List.mem_append_right _ hg

/-- A program typed by the typechecker spec has valid names. -/
theorem ProgramNamesWF.of_programHasType {C : LContext CoreLParams} {Γ : TContext Unit}
    {P : Program} (h : ProgramHasType C Γ P) : ProgramNamesWF C P := by
  obtain ⟨hnodup, hidents, -⟩ := h
  exact ⟨hnodup, hidents⟩

end -- public section

end TypeSpec
end Core
