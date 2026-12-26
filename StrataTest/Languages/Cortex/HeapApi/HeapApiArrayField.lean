/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.Pipeline
meta import Strata.Languages.Core.DDMTransform.ASTtoCST

/-! # A class field of an array of a constrained type on the route over the heap API

An array type `Array<T>` is the constrained type `Array$T`, whose base erases to `Ref`. The route
over the heap API keeps the classes down to `ToCore`, which skips them, and accepts a class with a
field of type `Array<nat>`: the field is a `Field Ref`.
-/

namespace Cortex.HeapApiArrayFieldTest

open Lambda

/-- The constrained type `nat`, the integers at least 0, a class `Box` with a field `a` of type
`Array<nat>`, and a procedure `main` that returns at once. -/
private meta def boxOfNats : UnorderedProgram where
  composites := [{
    name := "Box"
    extending := []
    fields := [{ name := "a", ty := .forAll [] (.tcons "Array" [.tcons "nat" []]) }] }]
  constrained := [{
    name := "nat"
    base := .forAll [] .int
    binder := ⟨"v", ()⟩
    constraint := mkCallAt "Int.Ge" (.arrow .int (.arrow .int .bool)) [mkFvar "v", intLit 0] }]
  procedures := [{
    name := "main"
    inputs := []
    outputs := []
    throws := none
    body := some {
      cfg := { entry := "b0", blocks := [("b0", { cmds := [], transfer := .finish .empty })] }
      handlers := [] } }]

-- The route over the heap API accepts the program, and the field `Box.a` holds references.
#guard match toCoreProgramHeapApi boxOfNats with
  | .ok c => ((toString (Std.format c)).splitOn "function Box.a () : Field Ref;").length == 2
  | .error _ => false

end Cortex.HeapApiArrayFieldTest
