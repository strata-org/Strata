/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples through generic functions

Under `celMode := .gating` a counterexample is confirmed (`❌ fail`) only when replaying it in
the program type checking returns fails the assertion it was found for; otherwise the result is
`❓ unknown`. `monoBad` fails for every `x ≥ 0` and is confirmed. `polyBad` is the same assertion
through a call of the generic identity `idf<T>`. In the program type checking returns, the call
`idf(x)` is annotated at its instance, so the reference semantics evaluates the assertion, the
run for the counterexample fails it, and `polyBad` is confirmed too (`❌ fail`), under
`--vcgen wp`, `--vcgen symbolic` and `--vcgen symexec`. Generic code does not make a
counterexample confirmed when its replay does not reach the failure: behind a branch the replay
does not take, the assertion through `idf` and the precondition of a generic callee stay
`❓ unknown` (`genericUnconfirmedPgm`); the same precondition on a reachable path is `❌ fail`.
A failure after a local declared at a type synonym is confirmed as well (`synonymLocalPgm`), and
so is one after a value of a datatype with a type parameter (`boxInstancePgm`).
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
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify genericCallPgm
  (options := { VerifyOptions.quiet with
    vcgen := .wp, solver := "z3", celMode := .gating })

/--
info:
Obligation: monoBad
Property: assert
Result: ❌ fail

Obligation: polyBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify genericCallPgm
  (options := { VerifyOptions.quiet with
    vcgen := .symbolic, solver := "z3", celMode := .gating })

/--
info:
Obligation: monoBad
Property: assert
Result: ❌ fail

Obligation: polyBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify genericCallPgm
  (options := { VerifyOptions.quiet with
    vcgen := .symexec .default, solver := "z3", celMode := .gating })

/-- Generic code under counterexamples the replay does not confirm. `loopPoly` is the
    assertion of `polyBad` through `idf`, behind `if (i != 10)` after a loop that ends with `i`
    equal to `10`: the loop's invariant `0 <= i` lets the solver pick another value of `i`, which
    the replay does not reach. `callPolyInt` calls the generic `eqp`, whose precondition
    `x == y` the call at `int` fails only behind the same unreachable branch; `callPolyBool`
    calls it at `bool` on a reachable path, where the precondition fails. -/
def genericUnconfirmedPgm : Program :=
#strata
program Core;
function idf<T>(x : T) : T { x }
procedure eqp<T>(x : T, y : T)
spec { requires [eq]: x == y; }
{
};
procedure loopPoly(x : int) {
  var i : int;
  i := 0;
  while (int.lt(i, 10)) invariant int.le(0, i) {
    i := int.add(i, 1);
  }
  if (i != 10) {
    assert [loopPolyBad]: int.lt(idf(x), 0);
  }
};
procedure callPolyInt() {
  var i : int;
  i := 0;
  while (int.lt(i, 10)) invariant int.le(0, i) {
    i := int.add(i, 1);
  }
  if (i != 10) {
    call eqp(i, 0);
  }
};
procedure callPolyBool() {
  call eqp(true, false);
};
#end

/-- The verdicts of `genericUnconfirmedPgm` under `--cel-mode gating`, under `--vcgen symbolic`,
    `wp` and `symexec`: the loop's checks pass, `loopPolyBad` and the `int` call's `eq`
    (`$__callElimAssert_eq_2`) are `❓ unknown`, and the `bool` call's `eq`
    (`$__callElimAssert_eq_5`) is `❌ fail`. Throws on any other verdict. -/
def unconfirmedVerdicts : IO Unit := do
  for vcgen in [_root_.Core.VCGenMode.symbolic, .wp, .symexec .default] do
    let rs ← Core.verify genericUnconfirmedPgm
      (options := { VerifyOptions.quiet with vcgen, solver := "z3", celMode := .gating })
    let got := rs.toList.map fun (r : Core.VCResult) => s!"{r.obligation.label} {r.formatOutcome}"
    let want := ["insertLoopInvAssert_invariant_loop_6_0 ✅ pass",
      "loopPolyBad ❓ unknown (counterexample not confirmed)",
      "insertLoopInvAssert_invariant_loop_7_0 ✅ pass",
      "$__callElimAssert_eq_2 ❓ unknown (counterexample not confirmed)",
      "$__callElimAssert_eq_5 ❌ fail"]
    unless got == want do
      throw (IO.userError s!"{repr vcgen}: {got}")

-- The verifier's progress output is dropped; `unconfirmedVerdicts` throws on any other verdict.
#guard_msgs (drop info) in
#eval unconfirmedVerdicts

/-- A local declared at a type synonym: `v : T` with `type T := int`, set from the input `x`
    so that the solver, not the evaluator, finds the failure. In the program type checking
    returns, the declaration is at the synonym's definition, so the replay of the counterexample
    runs it and fails `synBad` (`❌ fail`), under each vcgen. -/
def synonymLocalPgm : Program :=
#strata
program Core;
type T := int;
procedure syn(x : int) { var v : T := x; assert [synBad]: int.lt(v, 0); };
#end

/--
info:
Obligation: synBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify synonymLocalPgm
  (options := { VerifyOptions.quiet with
    vcgen := .wp, solver := "z3", celMode := .gating })

/--
info:
Obligation: synBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify synonymLocalPgm
  (options := { VerifyOptions.quiet with
    vcgen := .symbolic, solver := "z3", celMode := .gating })

/--
info:
Obligation: synBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify synonymLocalPgm
  (options := { VerifyOptions.quiet with
    vcgen := .symexec .default, solver := "z3", celMode := .gating })

/-- A value of a datatype with a type parameter, at the instance `Box int`, built from the
    input `x` before the failing assertion. In the program type checking returns, `MkBox` is
    annotated at that instance, so the replay of the counterexample evaluates it and fails
    `t` (`❌ fail`), under each vcgen. -/
def boxInstancePgm : Program :=
#strata
program Core;
datatype Box (a : Type) { MkBox(v : a) };
procedure P(x : int) { var b : Box int := MkBox(x); assert [t]: x != 7; };
#end

/--
info:
Obligation: t
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify boxInstancePgm
  (options := { VerifyOptions.quiet with
    vcgen := .wp, solver := "z3", celMode := .gating })

/--
info:
Obligation: t
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify boxInstancePgm
  (options := { VerifyOptions.quiet with
    vcgen := .symbolic, solver := "z3", celMode := .gating })

/--
info:
Obligation: t
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify boxInstancePgm
  (options := { VerifyOptions.quiet with
    vcgen := .symexec .default, solver := "z3", celMode := .gating })

end Strata.CounterexamplePolymorphicFunctionTest

end
