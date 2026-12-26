/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.Pipeline
meta import Strata.Languages.Core.DDMTransform.ASTtoCST

/-! # Ordered programs keep their classes

`Ordering.order` keeps the class declarations of its input beside the ordered declarations, and
the translation to Core skips them: the Core program of a program with a class is the Core
program of the same program without it.
-/

namespace Cortex.OrderingClassesTest

/-- A program with the class `Box` and a procedure `main` that returns at once. -/
private meta def withBox : UnorderedProgram where
  composites := [{ name := "Box", extending := [], fields := [] }]
  procedures := [{
    name := "main"
    inputs := []
    outputs := []
    throws := none
    body := some {
      cfg := { entry := "b0", blocks := [("b0", { cmds := [], transfer := .finish .empty })] }
      handlers := [] } }]

-- The ordered program keeps the class.
#guard match Ordering.order withBox with
  | .ok q => q.composites.map (·.name) == ["Box"]
  | .error _ => false

-- The Core program skips the class: it is the Core program of the program without it.
#guard match Ordering.order withBox, Ordering.order { withBox with composites := [] } with
  | .ok q, .ok q' =>
    match ToCore.programToCore (.ordered q), ToCore.programToCore (.ordered q') with
    | .ok c, .ok c' => toString (Std.format c) == toString (Std.format c')
    | _, _ => false
  | _, _ => false

end Cortex.OrderingClassesTest
