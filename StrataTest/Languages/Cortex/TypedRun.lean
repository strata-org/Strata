/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Languages.Cortex.HandBuilt
meta import Strata.Languages.Cortex.TypedRunProps
meta import Strata.Languages.Cortex.TypeCheck

/-!
# The static check of typed runs, on hand-built programs

`Sem.ProgTyped` accepts a program whose calls pass arguments of the types of the callee's
inputs and whose bodies declare each name at one type, and refuses a call that passes a
Boolean to an integer input. The type checker refuses a call whose target is declared at a type
other than the callee's output.
-/

meta section

namespace Cortex.TypedRunTest

open Imperative Lambda Cortex.HandBuilt

/-- The callee `q(x : int, out y : int) { y := x }`. -/
def callee : Procedure :=
  { name := "q", inputs := [(idn "x", mono .int)], outputs := [(idn "y", mono .int)],
    throws := none,
    body := some { cfg := { entry := "E", blocks := [("E", blk [setV "y" "x"] fin)] },
                   handlers := [] } }

/-- A program whose procedure `main(out r : int)` calls `q` with the argument `a`. -/
def caller (a : Expr) : UnorderedProgram :=
  let main := mkProg "main" [] [("r", .int)] "E"
    [("E", blk [.call [idn "r"] "q" [a] .empty] fin)]
  { main with procedures := main.procedures ++ [callee] }

/-! The call `r := q(1)` is well typed. -/
#guard Sem.ProgTyped (caller (intLit 1))

/-! The call `r := q(true)` passes a Boolean to the integer input `x`, so the check refuses
it. -/
#guard !Sem.ProgTyped (caller (.boolConst Core.coreLoc true))

/-! A body that declares `x` at two types is refused. -/
#guard !Sem.ProgTyped (mkProg "two" [] [] "E"
    [("E", blk [initI "x" 0, .cmd (.init (idn "x") (mono .bool) .nondet .empty)] fin)])

/-- A program whose procedure `main(out r : bool)` calls `q` into `r`. -/
def callerBool : UnorderedProgram :=
  let main := mkProg "main" [] [("r", .bool)] "E"
    [("E", blk [.call [idn "r"] "q" [intLit 1] .empty] fin)]
  { main with procedures := main.procedures ++ [callee] }

/-! The call `r := q(1)` writes the integer output of `q` to the Boolean `r`: the check refuses
it, and so does the type checker. -/
#guard !Sem.ProgTyped callerBool
#guard match TypeCheck.run .source callerBool with
  | .error e => e == "procedure main: the target r of the call of q is declared with the type \
      bool, the output has the type int"
  | .ok _ => false

end Cortex.TypedRunTest

end
