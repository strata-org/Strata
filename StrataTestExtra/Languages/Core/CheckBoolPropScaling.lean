/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.ProgramType
meta import Strata.Languages.Core.ProgramType
meta import StrataTest.Util.Scaling

/-! # Scaling of the type check of a large postcondition

`Function.checkBoolProp` must not pretty-print the condition it checks unless it reports a
free-variable error, since pretty-printing grows faster than linearly in the size of the
condition. The test type-checks a procedure whose postcondition is a balanced conjunction of
`n` comparisons `int.lt(x, y)`, at `n = 256` and `n = 2048`, keeping the fastest of five runs of
each, and asserts the larger takes under 24 times as long as the smaller. The check is linear,
giving a ratio near 8; printing the condition on every check gives a ratio near 34. The test
reads the clock, so it runs under `lake test` rather than `lake build`, where host load could
fail the build. -/

namespace Strata.CheckBoolPropScaling
open _root_.Core Lambda

private def L := Core.coreLoc

private def app2 (f : String) (a b : Expression.Expr) : Expression.Expr :=
  .app L (.app L (.op L ⟨f, ()⟩ none) a) b

/-- A balanced conjunction of `n` copies of `int.lt(x, y)`. -/
private def conj (n : Nat) : Expression.Expr :=
  if n ≤ 1 then app2 "Int.Lt" (.fvar L ⟨"x", ()⟩ none) (.fvar L ⟨"y", ()⟩ none)
  else app2 "Bool.And" (conj (n / 2)) (conj (n - n / 2))

/-- `procedure P(x : int, out y : int)` ensuring `conj n`, with an empty body. -/
private def prog (n : Nat) : Program :=
  { decls := [
      .proc { header := { name := "P", typeArgs := [],
                          inputs := [("x", .int)], outputs := [("y", .int)] },
              spec := { preconditions := [],
                        postconditions := [("post", ⟨conj n, .Default, #[]⟩)] },
              body := .structured [] false } .empty ] }

/-- Whether `p` type-checks. -/
private def check (p : Program) : Bool :=
  (Program.typeCheck initTyContext TEnv.default p).isOk

/-- info: true -/
#guard_msgs in
#eval StrataTest.Scaling.scalesUnder 24 check (prog 256) (prog 2048)

end Strata.CheckBoolPropScaling
