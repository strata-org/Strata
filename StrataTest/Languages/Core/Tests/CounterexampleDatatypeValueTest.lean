/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples whose replay builds datatype values

Under `celMode := .gating` a counterexample is confirmed (`❌ fail`) only when
replaying it fails the assertion it was found for; otherwise the result is
`❓ unknown`. Each case here is a real failure whose replay builds a datatype
value, so it must be confirmed as it is with `int` values.
-/

meta section

namespace Strata.CounterexampleDatatypeValueTest

/-! ## Assigned datatype-typed output

`outCtor` assigns its `Box` output `r := MkBox(n)`, so `outBad` fails at
`n = 5`. The failure must be confirmed as it is for an `int` output.
-/

/-- A failure reached when the `Box` output `r`, built by `MkBox`, holds 5. -/
private def ctorOutput :=
#strata
program Core;
datatype Box { MkBox(value: int) };
procedure outCtor(n : int, out r : Box) {
  r := MkBox(n);
  assert [outBad]: Box..value(r) != 5;
};
#end

/-- The same shape with an `int` output. -/
private def intOutput :=
#strata
program Core;
procedure intOut(n : int, out r : int) {
  r := n;
  assert [intOutBad]: r != 5;
};
#end

/--
info:
Obligation: outBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify ctorOutput
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/--
info:
Obligation: outBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify ctorOutput
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: with an `int` output, the failure is confirmed.
/--
info:
Obligation: intOutBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify intOutput
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## Datatype-typed input of a removed definition

`deadBoxDef`'s `y := b` is dead, so the dead-definition phase removes it, and a
counterexample of its output leaves `b` unbound. The replay of the phase's input evaluates
`b`, so `b` must get a `Box` default, as an `int` input gets `0`.
-/

/-- A failure at `n = 0`, after a dead definition reading the `Box` input `b`. -/
private def deadBoxDef :=
#strata
program Core;
datatype Box { MkBox(value: int) };
procedure deadBox(b : Box, n : int) {
  var y : Box := b;
  assert [deadBoxBad]: n != 0;
};
#end

/-- The same shape with an `int` input. -/
private def deadIntDef :=
#strata
program Core;
procedure deadInt(b : int, n : int) {
  var y : int := b;
  assert [deadIntBad]: n != 0;
};
#end

/--
info:
Obligation: deadBoxBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify deadBoxDef
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

-- Control: with an `int` input, the failure is confirmed.
/--
info:
Obligation: deadIntBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify deadIntDef
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

end Strata.CounterexampleDatatypeValueTest

end
