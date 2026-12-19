/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.Pipeline

meta section

/-! # The refusals that keep the test variable of `LowerDispatch` apart from the program

`reservedNamesPass` refuses the names whose time stamp names the test variable `$dispatchTest`
(`old $dispatchTest`, `old @l$$dispatchTest`). `LowerDispatch.run` refuses a function that reads
the state and reads a global named `old $dispatchTest`, and a postcondition or a command whose
erasure reads a name of the test variable (`checksNoTest`), such as `dispatchTest@a$`, whose name
`old @a$$dispatchTest` decodes to `$dispatchTest` at the label `a`; it accepts a postcondition
with `old(x)` and a check with `x@l`. -/

namespace Cortex.LowerDispatch.Refusals

/-- Whether `r` is an error. -/
private def refused {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

/-- The program that declares the global `n`. -/
private def withGlobal (n : String) : UnorderedProgram :=
  { composites := [], globals := [(⟨n, ()⟩, .forAll [] .bool)], procedures := [] }

/-- The program with a function that reads the state and reads the global `n`. -/
private def readsGlobal (n : String) : UnorderedProgram :=
  let sf : StateFunc :=
    { name := "f"
      inputs := []
      output := Lambda.LMonoTy.bool
      globals := [(⟨n, ()⟩, Lambda.LMonoTy.bool)]
      body := mkFvar n }
  { composites := [], procedures := [], stateFunctions := [sf] }

#guard refused ((reservedNamesPass.run (.unordered (withGlobal "old $dispatchTest"))))
#guard refused ((reservedNamesPass.run (.unordered (withGlobal "old @l$$dispatchTest"))))
#guard !refused ((reservedNamesPass.run (.unordered (withGlobal "dispatchTest"))))

#guard refused (run (readsGlobal "old $dispatchTest"))
#guard refused (run (readsGlobal "$dispatchTest"))
#guard !refused (run (readsGlobal "g"))

/-- `e` at the stamp `t`. -/
private def at' (e : Expr) (t : StateLabel) : Expr := .read Core.coreLoc (.stateAt e t) none

/-- The program with a procedure `p` with the input `x`, the postcondition `post`, and a body
that records the snapshot `l` and checks `chk`. -/
private def withChecks (post chk : Expr) (l : String := "l") : UnorderedProgram :=
  let blk : LBlock :=
    { cmds := [.snapshot l .empty, .cmd (.assert "a" chk .empty)], transfer := .finish .empty }
  let p : Procedure :=
    { name := "p", inputs := [(⟨"x", ()⟩, .forAll [] .bool)], outputs := [], throws := none
      body := some { cfg := { entry := "b", blocks := [("b", blk)] }, handlers := [] }
      ensures := [{ label := "e", cond := post }] }
  { composites := [], procedures := [p] }

-- `old(x)` in a postcondition and `x@l` in a check: accepted.
#guard !refused (run (withChecks (at' (mkFvar "x") .entry) (at' (mkFvar "x") (.custom "l"))))
-- `dispatchTest@a$` in a check reads `old @a$$dispatchTest`, which decodes to `$dispatchTest`.
#guard refused (run (withChecks (mkFvar "x") (at' (mkFvar "dispatchTest") (.custom "a$")) "a$"))
-- the same in a postcondition.
#guard refused (run (withChecks (at' (mkFvar "dispatchTest") (.custom "a$")) (mkFvar "x") "a$"))
-- `$dispatchTest` under a binder `old(…)` of a check reads `old $dispatchTest`.
#guard refused (run (withChecks (mkFvar "x") (at' (mkFvar "$dispatchTest") .entry)))
-- a label with `$` that decodes to no name of the test variable: accepted.
#guard !refused (run (withChecks (mkFvar "x") (at' (mkFvar "y") (.custom "a$b")) "a$b"))

end Cortex.LowerDispatch.Refusals
