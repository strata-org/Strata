/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples through generic functions

Under `celMode := .gating` a counterexample is confirmed (`❌ fail`) only when
replaying it in the source program fails the assertion it was found for; otherwise the
result is `❓ unknown`. `monoBad` fails for every `x ≥ 0` and is confirmed. `polyBad` is
the same assertion through a call of the generic identity `idf<T>`, and fails for the same
inputs (`off` reports `❌ fail`). The source program, before type checking, annotates the call
`idf(x)` with the generic type `T → T`, which is not an instance the bounded evaluator accepts
(`evalOpsChecked`), so the replay gives the assertion no value and does not confirm the
counterexample: a limit of the lift, and the result is `❓ unknown`, under both `--vcgen wp`
and `--vcgen symbolic`.
-/

meta section
open StrataDDM (Program)

namespace Strata.CounterexamplePolymorphicFunctionTest
open _root_.Core (VerifyOptions)

/-- `polyBad` fails through the generic `idf`; `monoBad` is its control. -/
def genericCallPgm : Program :=
#strata
program Core;
function idf<T>(x : T) : T { x }
procedure mono(x : int) { assert [monoBad]: int.lt(x, 0); };
procedure poly(x : int) { assert [polyBad]: int.lt(idf(x), 0); };
#end

/--
info:
Obligation: monoBad
Property: assert
Result: ❌ fail

Obligation: polyBad
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify genericCallPgm
  (options := { VerifyOptions.quiet with
    vcgen := .wp, solver := "z3", celMode := some .gating })

/--
info:
Obligation: monoBad
Property: assert
Result: ❌ fail

Obligation: polyBad
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify genericCallPgm
  (options := { VerifyOptions.quiet with
    vcgen := .symbolic, solver := "z3", celMode := some .gating })

end Strata.CounterexamplePolymorphicFunctionTest

end
