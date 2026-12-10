/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Cortex.ExposeRef
import Strata.Languages.Cortex.LowerDispatch
import Strata.Languages.Cortex.LowerDynamic
meta import Strata.Languages.Cortex.ExposeRef
meta import Strata.Languages.Cortex.LowerDynamic

/-!
# Equations of the Cortex helpers, and the types of generated operators

The type helpers of the Cortex passes and `LowerDispatch.splitBlock` unfold by their equations,
so `rfl` computes them; and the operators that `LowerDynamic` and `LowerCompositesRef` generate
carry their type, so `LExpr.typeCheck` gives each one its declared type.
-/

namespace Cortex.TotalHelpersTest

open Lambda Cortex

/-- `Map int bool`. -/
def mapTy : LMonoTy := .tcons "Map" [.tcons "int" [], .tcons "bool" []]

example : mangle mapTy = "Map" ++ "$" ++ String.intercalate "$" ["int", "bool"] := rfl

#guard mangle mapTy == "Map$int$bool"

example : ProgramNames.ofMono mapTy = ["Map", "int", "bool"] := rfl

example : mapMonoTy (fun n => if n == "int" then some (.tcons "real" []) else none) mapTy =
    .tcons "Map" [.tcons "real" [], .tcons "bool" []] := rfl

example : ExposeRef.renameTyCons (· ++ "'") mapTy =
    .tcons "Map'" [.tcons "int'" [], .tcons "bool'" []] := rfl

example : LowerComposites.arrayTysIn (.tcons "Array" [mapTy]) = [.tcons "Array" [mapTy]] := rfl

example : valueTy [] mapTy = mapTy := rfl

example (prog : UnorderedProgram) (l : Label)
    (tr : Imperative.DetTransferCmd Label Core.Expression) :
    LowerDispatch.splitBlock prog l l #[] [] tr =
      LowerDispatch.addBlock l { cmds := [], transfer := tr } :=
  rfl

/-- The operator `$toDynamic` at `int`, applied to `x`. -/
def boxed : Expr := LowerDynamic.toDynamic (.tcons "int" []) (mkFvar "x")

/-- The box constructor that `LowerDynamic` puts for `$toDynamic` at `int`: `$Box$int`, of type
`int → $Box`. -/
def boxOp : Expr := mkOpAt "$Box$int" (.arrow (.tcons "int" []) (.tcons "$Box" []))

#guard LowerDynamic.lowerExpr boxed == .app Core.coreLoc boxOp (mkFvar "x")

example : LExpr.typeCheck [] boxOp = some (.arrow (.tcons "int" []) (.tcons "$Box" [])) := rfl

-- The box destructor that `LowerDynamic` puts for `$fromDynamic` at `int`, of type `$Box → int`.
#guard LowerDynamic.lowerExpr (LowerDynamic.fromDynamic (.tcons "int" []) (mkFvar "x")) ==
  .app Core.coreLoc (mkOpAt "$Box..$val$int!" (.arrow (.tcons "$Box" []) (.tcons "int" [])))
    (mkFvar "x")

/-- A class variable `x` of sort `$Composite`. -/
def refVar : Expr := .fvar Core.coreLoc ⟨"x", ()⟩ (some (.tcons "$Composite" []))

/-- A program with the class `A`. -/
def classProg : UnorderedProgram :=
  { composites := [{ name := "A", extending := [], fields := [] }], procedures := [] }

-- The class constraint of `A` on `x` is a Boolean term: `$Composite.tag(x) == $Tag.A`,
-- each operator at its declared type.
#guard LExpr.typeCheck [] (substFvars [(LowerComposites.compositeBinder, refVar)]
  (LowerCompositesRef.tagConstraint classProg [] "A")) == some .bool

-- The axiom that two tag constants differ is a Boolean term.
#guard (LowerCompositesRef.distinctTags ["A", "B"]).map (LExpr.typeCheck []) == [some .bool]

/-- `Sequence t`. -/
def seqTy (t : String) : LMonoTy := .tcons "Sequence" [.tcons t []]

/-- A program whose global `x : ty` starts as the constant `c`. -/
def initProg (ty : LMonoTy) (c : LConst) : UnorderedProgram :=
  { composites := []
    globals := [(⟨"x", ()⟩, mono ty)]
    globalInit := [.init ⟨"x", ()⟩ (mono ty) (.det (.const Core.coreLoc c)) .empty]
    procedures := [] }

/-- The declared type and the initializer of `x` after `LowerDynamic`, when it succeeds. -/
def loweredInit (p : UnorderedProgram) : Option (LMonoTy × Expr) :=
  match LowerDynamic.run p with
  | .ok q => match q.globalInit with
    | [.init _ (.forAll [] ty) (.det e) _] => some (ty, e)
    | _ => none
  | .error _ => none

/-- The sort `$Dynamic`. -/
def dynS : LSort := .tcons "$Dynamic" []

/-- The sort `$Box`. -/
def boxS : LSort := .tcons "$Box" []

-- `LowerDynamic` gives the empty sequence of `$Dynamic` the sort `Sequence $Box` of the declared
-- type, so the initializer has the declared type.
#guard match loweredInit (initProg (seqTy "$Dynamic") (.sequenceConst dynS #[])) with
  | some (ty, e) => ty == seqTy "$Box" && LExpr.typeCheck [] e == some (seqTy "$Box")
  | none => false

/-- `Map t int`. -/
def mapIntTy (t : String) : LMonoTy := .tcons "Map" [.tcons t [], .tcons "int" []]

-- A map literal of key sort `$Dynamic` gets the key sort `$Box`, and the initializer has the
-- declared type `Map $Box int`.
#guard match loweredInit
    (initProg (mapIntTy "$Dynamic") (.mapConst dynS .int (.intConst 0) #[])) with
  | some (ty, e) => ty == mapIntTy "$Box" &&
      e == .const Core.coreLoc (.mapConst boxS .int (.intConst 0) #[]) &&
      LExpr.typeCheck [] e == some (mapIntTy "$Box")
  | none => false

-- A datatype value `Holder.mk(s)` whose argument sort is `Sequence $Dynamic` gets the argument
-- sort `Sequence $Box`, and its argument, the empty sequence, the element sort `$Box`.
#guard match loweredInit (initProg (.tcons "Holder" [])
    (.dataConst "Holder.mk" [.seq dynS] (.tcons "Holder" []) #[.sequenceConst dynS #[]])) with
  | some (_, e) =>
    e == .const Core.coreLoc
      (.dataConst "Holder.mk" [.seq boxS] (.tcons "Holder" []) #[.sequenceConst boxS #[]])
  | none => false

end Cortex.TotalHelpersTest
