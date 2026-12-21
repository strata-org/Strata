/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.LangDef

/-! # The check that expressions keep references safe

`exprSafeOps` admits an operator when it is `Null`, a constructor of the factory annotated at
an instance of its declaration, a destructor of a datatype with one constructor, or an operator
whose results hold no reference. It reads the factory's declarations, here the constructor
`Holder.mk : Composite → Holder` and the destructor `Holder..n : Holder → Composite` of a datatype
`Holder` whose field `n` holds a `Box`, and the constructors and the destructor
`Opt..r : Opt → NullableRef<$Composite>` of a datatype `Opt = None | Some(r : NullableRef<Box>)`
with two constructors. -/

namespace Cortex.SafeOpsExamplesTest

open Imperative Lambda Cortex Cortex.Sem

/-- The type `Holder`. -/
meta def holderTy : LMonoTy := .tcons "Holder" []

/-- The nullable reference type `NullableRef<$Composite>`, the erasure of `NullableRef<C>` at a
class `C`. -/
meta def nullTy : LMonoTy := .tcons nullableName [compositeTy]

/-- The composite type `Box`. -/
meta def boxTy : LMonoTy := .tcons "Box" []

/-- `Holder.mk` and `Holder..n`, at the types the relation reads them, `Box` read as `Composite`. -/
meta def holderFuncs : Array (LFunc Core.CoreLParams) :=
  #[LFuncG.mk ⟨"Holder.mk", ()⟩ (isConstr := true) (inputs := [(⟨"n", ()⟩, compositeTy)])
      (output := holderTy),
    LFuncG.mk ⟨"Holder..n", ()⟩ (inputs := [(⟨"x", ()⟩, holderTy)]) (output := compositeTy)]

/-- The variable `n`. -/
meta def var (n : String) : Core.Expression.Ident := ⟨n, ()⟩

/-- The datatype `Holder` with one constructor `Holder.mk (n : Box)`. -/
meta def holderDt : LDatatype Unit :=
  { name := "Holder", typeArgs := [],
    constrs := [{ name := ⟨"Holder.mk", ()⟩, args := [(⟨"n", ()⟩, boxTy)] }],
    constrs_ne := rfl }

/-- A program with the composite `Box` and a `main` whose body is the block `cmds`. -/
meta def prog (cmds : List IRCmd) : UnorderedProgram :=
  { composites := [{ name := "Box", extending := [], fields := [] }],
    datatypes := [holderDt],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none,
        body := some
          { cfg := { entry := "b", blocks := [("b", { cmds, transfer := .finish .empty })] },
            handlers := [] } }] }

/-- `x := Holder.mk(x)` into `h`, then `y := Holder..n(h)`: a reference stored in a datatype
value and read back with a destructor. -/
meta def holderProg : UnorderedProgram :=
  prog [.cmd (.init (var "x") (.forAll [] boxTy) .nondet .empty),
    .cmd (.init (var "h") (.forAll [] holderTy)
      (.det (apiCall "Holder.mk" [boxTy] holderTy [mkFvar "x"])) .empty),
    .cmd (.init (var "y") (.forAll [] boxTy)
      (.det (apiCall "Holder..n" [holderTy] boxTy [mkFvar "h"])) .empty)]

-- The check accepts the program that builds a `Holder` and reads its reference back.
#guard holderProg.safeOps holderFuncs

-- `NullableRef..value!(n)` has no object that the model fixes when `n` is null: refused.
#guard !(prog [.cmd (.init (var "x") (.forAll [] boxTy) .nondet .empty),
    .cmd (.init (var "n") (.forAll [] (.tcons nullableName [boxTy])) .nondet .empty),
    .cmd (.set (.var (var "x"))
      (.det (nullableValueT (.tcons nullableName [boxTy]) (mkFvar "n"))) .empty)]).safeOps
  holderFuncs

-- `mkRef(5)`, with `mkRef` annotated `int → Box` and no constructor or destructor: refused.
#guard !(prog [.cmd (.init (var "x") (.forAll [] boxTy) .nondet .empty),
    .cmd (.set (.var (var "x"))
      (.det (apiCall "mkRef" [.int] boxTy [.intConst Core.coreLoc 5])) .empty)]).safeOps
  holderFuncs

-- An operator that returns a `Holder` and is no constructor: refused.
#guard !(prog [.cmd (.init (var "h") (.forAll [] holderTy)
    (.det (apiCall "mkHolder" [.int] holderTy [.intConst Core.coreLoc 5])) .empty)]).safeOps
  holderFuncs

-- `update` and `select` over `Map int int` return no reference: accepted.
#guard (prog [.cmd (.init (var "m") (.forAll [] (.tcons "Map" [.int, .int])) .nondet .empty),
    .cmd (.init (var "y") (.forAll [] .int)
      (.det (apiCall "select" [.tcons "Map" [.int, .int], .int] .int
        [mkFvar "m", .intConst Core.coreLoc 1])) .empty)]).safeOps holderFuncs

-- The check reads the annotation and the declarations.
#guard !safeOp holderFuncs "NullableRef..value!" (.arrow nullTy compositeTy)
#guard !safeOp holderFuncs "f" (.arrow (.ftvar "a") (.ftvar "a"))
#guard !safeOp holderFuncs "mkRef" (.arrow .int nullTy)
#guard !safeOp holderFuncs "mkRef" (.arrow .int compositeTy)
#guard !safeOp holderFuncs "Holder.mk" (.arrow .int holderTy)
#guard !safeOp holderFuncs "Holder.mk" (.arrow nullTy holderTy)
#guard safeOp holderFuncs "mkRef" (.arrow .int .int)
#guard safeOp holderFuncs "Holder.mk" (.arrow compositeTy holderTy)
#guard safeOp holderFuncs "Holder..n" (.arrow holderTy compositeTy)
-- A destructor is admitted only at the type of a field of the constructor. At `Holder → int`
-- `Holder..n` is no admitted destructor; `safeOp` still admits it, since an `int` holds no
-- reference.
#guard !destrAnn holderFuncs "Holder..n" (.arrow holderTy .int)
#guard safeOp holderFuncs "Holder..n" (.arrow holderTy .int)
#guard !safeOp holderFuncs "Holder..m" (.arrow holderTy compositeTy)
#guard !safeOp holderFuncs "Holder..n" (.arrow (.tcons "Holder" [.int]) compositeTy)
#guard safeOp holderFuncs "Ref.null" refTy

-- A literal of a sort that holds no reference: accepted.
#guard exprSafeOps holderFuncs (.intConst Core.coreLoc 5)

-- A datatype literal, here a `Holder` with no argument: refused, since its operator need not be
-- a constructor.
#guard !exprSafeOps holderFuncs
  (.const Core.coreLoc (.dataConst "Holder.mk" [] (.tcons "Holder" []) #[]))

/-- The type `Opt`. -/
meta def optTy : LMonoTy := .tcons "Opt" []

/-- The constructors of `Opt = None | Some(r : NullableRef<Box>)` and the destructor `Opt..r`, at
the types the relation reads them. -/
meta def optFuncs : Array (LFunc Core.CoreLParams) :=
  #[LFuncG.mk ⟨"Opt.None", ()⟩ (isConstr := true) (inputs := []) (output := optTy),
    LFuncG.mk ⟨"Opt.Some", ()⟩ (isConstr := true) (inputs := [(⟨"r", ()⟩, nullTy)])
      (output := optTy),
    LFuncG.mk ⟨"Opt..r", ()⟩ (inputs := [(⟨"x", ()⟩, optTy)]) (output := nullTy)]

-- The destructor of a datatype with two constructors: refused, since `Opt..r(None)` has no value
-- that the model fixes.
#guard !destrAnn optFuncs "Opt..r" (.arrow optTy nullTy)
#guard !safeOp optFuncs "Opt..r" (.arrow optTy nullTy)
#guard safeOp optFuncs "Opt.Some" (.arrow nullTy optTy)

-- `select` over `Map int Box` returns a `Box`, which no constructor builds: refused.
#guard !safeOp holderFuncs "select"
  (.arrow (.tcons "Map" [.int, compositeTy]) (.arrow .int compositeTy))
#guard !(prog [.cmd (.init (var "m") (.forAll [] (.tcons "Map" [.int, boxTy])) .nondet .empty),
    .cmd (.init (var "y") (.forAll [] boxTy)
      (.det (apiCall "select" [.tcons "Map" [.int, boxTy], .int] boxTy
        [mkFvar "m", .intConst Core.coreLoc 1])) .empty)]).safeOps holderFuncs

end Cortex.SafeOpsExamplesTest
