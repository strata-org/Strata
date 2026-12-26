/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapState
public import Strata.Languages.Cortex.ConcretizeRef
public import Strata.Languages.Core.Interpreter
public import Strata.Languages.Cortex.ExpressionInterp

/-! # What the heap commands need of a program's datatypes and factory

The interpreter's heap commands build references (`compositeRef`, `noObject`) and default
values of fields and elements (`HeapDefaults`). For these runtime values to denote values of the
semantics, the program has to declare the datatypes `ConcretizeRef` builds, with the tag
`withNoObject` adds (`Concretized`), and the factory the interpreter runs with has to hold their
constructors.

- `Concretized prog`: `prog` declares `$Composite` with `$MkComposite`, and `$TypeTag` with a
  tag constructor for each class and each array type of `prog` and for `noObjectTag`.
- `NoObjectDenotes F`, `NullaryCtorsDenote prog F`: the two facts about `F` that the default
  values of `HeapDefaults` rest on, stated as `defaultOf` writes those values.
-/

namespace Cortex

open Lambda Imperative

public section

@[expose] def nullaryCtor (n : String) : LConstr Unit := { name := ⟨n, ()⟩, args := [] }

/-- `prog` declares the datatypes of references as `ConcretizeRef` builds them and `withNoObject`
extends them: `$Composite` with the constructor `$MkComposite(ref : int, typeTag : $TypeTag)`, and
`$TypeTag` with a nullary tag constructor for every class and every array type of `prog` and for
`noObjectTag`. Both datatypes have no type arguments. -/
structure Concretized (prog : UnorderedProgram) : Prop where
  /-- `$Composite` declares `$MkComposite`. -/
  composite : ∃ dt ∈ prog.datatypes, dt.name = LowerComposites.compositeTy ∧ dt.typeArgs = [] ∧
    LowerComposites.compositeCtorDef ∈ dt.constrs
  /-- `$TypeTag` declares the tag of every class of `prog`. -/
  tagClass : ∀ c cd, prog.findComposite? c = some cd →
    ∃ dt ∈ prog.datatypes, dt.name = LowerComposites.typeTagTy ∧ dt.typeArgs = [] ∧
      nullaryCtor (LowerComposites.tagCtor c) ∈ dt.constrs
  /-- `$TypeTag` declares the tag of every array type of `prog`. -/
  tagArray : ∀ t, arrayTy t ∈ LowerComposites.arrayTypes prog →
    ∃ dt ∈ prog.datatypes, dt.name = LowerComposites.typeTagTy ∧ dt.typeArgs = [] ∧
      nullaryCtor (LowerComposites.tagCtor (LowerComposites.arrayTag (arrayTy t))) ∈ dt.constrs
  /-- `$TypeTag` declares the tag of `noObject`. -/
  tagNoObject : ∃ dt ∈ prog.datatypes, dt.name = LowerComposites.typeTagTy ∧ dt.typeArgs = [] ∧
    nullaryCtor (LowerComposites.tagCtor noObjectTag) ∈ dt.constrs

/-- `noObject` denotes a value under `F`. -/
@[expose] def NoObjectDenotes (F : Core.Expression.Factory) : Prop :=
  ∃ v, InterpLang.Denotes (P := CortexExpression) F noObject v

/-- Every nullary constructor of a datatype of `prog` without type arguments, written as
`defaultOf` writes it (`LowerCompositesRef.typedOp` at the datatype's type), denotes a value under `F`. -/
@[expose] def NullaryCtorsDenote (prog : UnorderedProgram) (F : Core.Expression.Factory) : Prop :=
  ∀ dt ∈ prog.datatypes, ∀ c ∈ dt.constrs, dt.typeArgs = [] → c.args = [] →
    ∃ v, InterpLang.Denotes (P := CortexExpression) F (LowerCompositesRef.typedOp c.name.name (tcon dt.name)) v

end -- public section

end Cortex
