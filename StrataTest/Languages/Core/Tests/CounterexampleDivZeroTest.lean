/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexample replay past a division by zero

Core gives a division or remainder by zero no value. The replay of a counterexample under
`--cel-mode gating` gives a bitvector division by zero SMT-LIB's value, the one the solver's
model uses (`Core.extendDivZero`), so a failure after such a division is confirmed. An integer
division by zero has no value in the replay: the model's value of it is not read, so a failure
that the replay must pass such a division to reach stays `❓ unknown`. -/

meta section

namespace Strata.CounterexampleDivZeroTest

/-- With `y = 0`, the precondition of `safeSMod` fails after `safeSDiv(x, y)` divides by zero. -/
private def safeBvOps :=
#strata
program Core;
procedure P(x: bv W32, y: bv W32, out r: bv W32)
{
  var e: bv W32;
  var f: bv W32;
  e := bv32.safeSDiv(x, y);
  f := bv32.safeSMod(x, y);
  r := f;
};
#end

/-- An assertion after an integer division by zero. -/
private def intDiv :=
#strata
program Core;
procedure Q(x: int, y: int, out a: int)
{
  assume [yz]: y == 0;
  a := int.div(x, y);
  assert [aOne]: a == 1;
};
#end

/-- The verdicts of `pgm` under `--cel-mode gating` and each vcgen. -/
private def gatingVerdicts (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm
      (options := { Core.VerifyOptions.quiet with vcgen := v, celMode := some .gating })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: Core.VCGenMode.symbolic: [set_e_calls_Bv32.SafeSDiv_0 ❌ fail, set_e_calls_Bv32.SafeSDiv_1 ❌ fail, set_f_calls_Bv32.SafeSMod_0 ❌ fail, set_f_calls_Bv32.SafeSMod_1 ❌ fail]
Core.VCGenMode.wp: [set_e_calls_Bv32.SafeSDiv_0 ❌ fail, set_e_calls_Bv32.SafeSDiv_1 ❌ fail, set_f_calls_Bv32.SafeSMod_0 ❌ fail, set_f_calls_Bv32.SafeSMod_1 ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts safeBvOps

/--
info: Core.VCGenMode.symbolic: [aOne ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [aOne ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval gatingVerdicts intDiv

end Strata.CounterexampleDivZeroTest

end
