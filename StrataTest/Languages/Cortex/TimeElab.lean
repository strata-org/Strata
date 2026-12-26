/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.TimeElab

/-! # The elaboration of time binders, on the capture example

`((λx. x@entry) y)@current`, with `y : int` mutable: the time binder inside the abstraction reads
the bound variable, not `y`. The normal form is `(λx. x) (ŷ current)`, and named it is
`(λx. x) y`, the erasure.
-/

meta section

namespace Cortex.TimeElabTest

open Lambda Cortex.Sem

/-- The program of the example: no composite, no procedure. -/
def captureΓ : UnorderedProgram := { composites := [], procedures := [] }

/-- `((λx. x@entry) y)@current`. -/
def captureEx : LocExpr :=
  .read Core.coreLoc (.stateAt (.app Core.coreLoc
    (.abs Core.coreLoc "x" (some .int)
      (.read Core.coreLoc (.stateAt (.bvar Core.coreLoc 0) .entry) (some .int)))
    (.read Core.coreLoc (.var ⟨"y", ()⟩) (some .int))) .current) (some .int)

/-- `(λx. x) y`. -/
def captureNamed : CExpr :=
  .app Core.coreLoc (.abs Core.coreLoc "x" (some .int) (.bvar Core.coreLoc 0))
    (.read Core.coreLoc ⟨"y", ()⟩ (some .int))

#guard norm (LocExpr.elabAnnot captureΓ (fun _ => true) captureEx) ==
  .app Core.coreLoc (.abs Core.coreLoc "x" (some .int) (.bvar Core.coreLoc 0))
    (.app Core.coreLoc (.read Core.coreLoc ⟨"y", ()⟩ (some (hatTy .int))) (stampLit .current))

#guard name (norm (LocExpr.elabAnnot captureΓ (fun _ => true) captureEx)) == captureNamed

#guard LocExpr.lower captureΓ captureEx == captureNamed

end Cortex.TimeElabTest

end
