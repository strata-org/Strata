/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.GenOpaqueTypeParams

/-! # Premises of the `GenOpaqueTypeParams` contract theorem

The definitions that the premises of
`Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesContractTriple`
(`GenOpaqueTypeParamsCorrect.lean`) mention, and the Boolean check of `Core.Factory`'s axioms
that `factoryHasNoOpaquePrefix_core` (`GenOpaqueTypeParamsProps.lean`) takes: a name with the
opaque-type prefix (`IsOpq`), a factory mentioning no such name (`FactoryHasNoOpaquePrefix`), and
the check `axiomsHaveNoOpaquePrefix`. -/

public section

namespace Core
namespace GenOpaqueTypeParams

/-- A name starting with the opaque-type prefix. -/
abbrev IsOpq (n : String) : Bool := n.startsWith opaqueTypePrefix

/-- No type name the functions of a factory mention, in their signatures, bodies and axioms,
    has the opaque prefix (`IsOpq`), so a substitution of opaque-prefixed names leaves the factory
    alone. -/
structure FactoryHasNoOpaquePrefix (F : Lambda.Factory CoreLParams) : Prop where
  sig : ∀ f ∈ F.toArray, ∀ ty ∈ f.output :: f.inputs.values, ty.allTyNames (!IsOpq ·) = true
  body : ∀ f ∈ F.toArray, ∀ body, f.body = some body → body.allTyNames (!IsOpq ·) = true
  ax : ∀ f ∈ F.toArray, ∀ ax ∈ f.axioms, ax.allTyNames (!IsOpq ·) = true

/-- The axioms of `fn` mention no opaque-prefixed type name: the condition
    `FactoryHasNoOpaquePrefix.ax` puts on them. -/
@[expose] def axiomsHaveNoOpaquePrefix (fn : Lambda.LFunc CoreLParams) : Bool :=
  fn.axioms.all fun ax => ax.allTyNames (!IsOpq ·)

end GenOpaqueTypeParams
end Core

end -- public section
