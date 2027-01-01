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
model uses (`Core.extendDivZero`), so a failure after such a division is confirmed. It gives an
integer division by zero the solver model's value when the model gives one
(`Core.extendModelDivZero`), and the standard model's (Lean's, `x / 0 = 0`) otherwise, so a
failure after it is confirmed too when it holds at that value. The programs next to a pruned
quantified axiom stay `❓ unknown`: the replay cannot show that the model satisfies the axiom, and
a counterexample is confirmed only by the replay. -/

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
  check [aOne]: a == 1;
};
#end

/-- Each integer division and remainder operator divides by `b` in an assertion before the
    precondition checks of the `Safe` ones. Each check fails at `b = 0`, and its replay passes
    the earlier assertions' divisions by zero. -/
private def allIntDivisions :=
#strata
program Core;
procedure Q(a: int, b: int) {
  check [euclid_div]: int.div(a, b) == int.div(a, b);
  check [euclid_mod]: int.mod(a, b) == int.mod(a, b);
  check [safe_div]: int.safeDiv(a, b) == int.safeDiv(a, b);
  check [safe_mod]: int.safeMod(a, b) == int.safeMod(a, b);
  check [trunc_div]: int.divT(a, b) == int.divT(a, b);
  check [trunc_mod]: int.modT(a, b) == int.modT(a, b);
  check [safe_trunc_div]: int.safeDivT(a, b) == int.safeDivT(a, b);
  check [safe_trunc_mod]: int.safeModT(a, b) == int.safeModT(a, b);
};
#end

/-- `t` fails exactly at `b = 0`, where the assumption `d` is `int.div(a, 0) == 0`: it holds at
    the replay's value of `int.div(a, 0)`, the model's, which satisfies `t`'s query. -/
private def divAtZero :=
#strata
program Core;
procedure Q(a : int, b : int) {
  assume [d]: int.div(a, b) == 0 || b != 0;
  check [t]: b != 0;
};
#end

/-- As `divAtZero`, for `int.mod`: the assumption at `b = 0` is `int.mod(a, 0) == a`. -/
private def modAtZero :=
#strata
program Core;
procedure Q(a : int, b : int) {
  assume [m]: int.mod(a, b) == a || b != 0;
  check [t]: b != 0;
};
#end

/-- The check of `z != 0` assumes the first precondition, `int.safeDiv(x, y) > 0`. Its
    counterexample has `y = 0` and `z = 0`, and the model gives `int.div(x, 0)` a positive value:
    the replay reads it rather than Lean's `0`, which would falsify the assumption. -/
private def modelDivAtZero :=
#strata
program Core;
function f(x : int, y : int, z : int) : int
  requires int.gt(int.safeDiv(x, y), 0);
  requires int.gt(int.safeDiv(x, z), 0);
{ x }
#end

/-- As `modelDivAtZero`, with `y == 0` required, so every counterexample of the check of
    `z != 0` needs the model's positive `int.div(x, 0)`. -/
private def modelDivAtZeroForced :=
#strata
program Core;
function f(x : int, y : int, z : int) : int
  requires y == 0;
  requires int.gt(int.safeDiv(x, y), 0);
  requires int.gt(int.safeDiv(x, z), 0);
{ x }
#end

/-- The SMT encoding gives `int.modT(a, 0)` the dividend `a`, as the replay does, so no model
    satisfies the assumption at `b = 0` and `t` holds. -/
private def modTAtZero :=
#strata
program Core;
procedure Q(a : int, b : int) {
  assume [m]: !(int.modT(a, b) == a);
  check [t]: b != 0;
};
#end

/-- `xBig` fails whatever `a` is. Its obligation does not hold the unused definition of `a`, so
    the solver is not asked for `int.div(x, 0)`, and the replay gives it Lean's value, `0`. -/
private def intDivUnread :=
#strata
program Core;
procedure R(x: int, y: int, out a: int)
{
  assume [yz]: y == 0;
  a := int.div(x, y);
  check [xBig]: int.gt(x, 100);
};
#end

/-- As `intDivUnread`, with an axiom that gives `int.div(7, 0)` the value `1`. The first
    check's replay gives the unprobed division Lean's `0`, under which `d0` is false, so the
    lift does not confirm it: with a fact in the query it confirms only when the replay's values
    satisfy the whole extracted obligation, `d0` included. The check on the probed query asks
    the solver for `int.div(7, 0)`, the replay reads the model's `1`, and `xBig` is confirmed. -/
private def intDivUnreadAxiom :=
#strata
program Core;
axiom [d0]: int.div(7, 0) == 1;
procedure R(x: int, y: int, out a: int)
{
  assume [x7]: x == 7;
  assume [yz]: y == 0;
  a := int.div(x, y);
  check [xBig]: int.gt(x, 100);
};
#end

/-- Checks next to a quantified axiom that precise irrelevant-axiom removal prunes: `t1` divides
    by the literal `2`, `t2` and `t3` divide nothing, `t4` divides by a variable. Each fails at
    `y = 0`, and each stays `❓ unknown`, since the replay cannot evaluate the axiom. -/
private def divNextToPrunedAxiom :=
#strata
program Core;
function g(x: int): int;
axiom [ga]: (forall x: int :: g(x) == 0);
procedure P(y: int, z: int) {
  check [t1]: int.gt(int.div(y, 2), 0);
  check [t2]: int.gt(y, 0);
  check [t3]: int.gt(y, 1);
  check [t4]: int.gt(int.div(y, z), 0) || z == 0;
};
#end

/-- A failure that holds only at a model's value of `int.div(7, 0)` other than Lean's: the
    replay reads it from the model, through the check on the probed query. -/
private def divByZeroAssumed :=
#strata
program Core;
procedure Q() {
  assume [d]: int.div(7, 0) == 5;
  check [f]: false;
};
#end

/-- The tie `DivT(a, 0) = Div(|a|, 0)` at a negative dividend: the model's value of
    `int.div(5, 0)` gives `int.divT(-5, 0)` its value, which the second assumption reads, so the
    replay reaches `f` only when it looks the truncating division up at `|-5| = 5`. -/
private def divTNegAtZero :=
#strata
program Core;
procedure Q() {
  assume [d]: int.div(5, 0) == 7;
  assume [e]: int.divT(int.neg(5), 0) == 7;
  check [f]: false;
};
#end

/-- A division by zero reached only through the body of `h`, next to a direct division by `2`
    and an axiom that gives `h(7, 0)` the value `1`, so `t` holds: no failure of it is reported,
    whether irrelevant-axiom removal is precise or off. -/
private def divInBody :=
#strata
program Core;
function h(a: int, b: int): int { int.div(a, b) }
axiom [h7]: h(7, 0) == 1;
procedure P(y: int, out s: int) {
  s := h(7, 0);
  check [t]: s == 1 || int.gt(int.div(y, 2), int.div(y, 2));
};
#end

/-- As `divNextToPrunedAxiom`, with `t1`'s division under a quantifier: all four stay
    unconfirmed. -/
private def divUnderBinder :=
#strata
program Core;
function g(x: int): int;
axiom [ga]: (forall x: int :: g(x) == 0);
procedure P(y: int, z: int) {
  check [t1]: (forall w: int :: int.gt(int.div(w, z), y));
  check [t2]: int.gt(y, 0);
  check [t3]: int.gt(y, 1);
  check [t4]: int.gt(y, 2);
};
#end

/-- Fourteen nested applications of a function whose body divides by `z`, next to a quantified
    axiom that precise irrelevant-axiom removal prunes: the failure stays unconfirmed. -/
private def nestedDiv :=
#strata
program Core;
function g(x: int): int;
axiom [ga]: (forall x: int :: g(x) == 0);
function h(a: int, b: int): int { int.add(int.div(a, b), a) }
procedure P(y: int, z: int) {
  check [t]: int.gt(h(h(h(h(h(h(h(h(h(h(h(h(h(h(y, z), z), z), z), z), z), z), z), z), z), z), z), z), z), 0);
};
#end

/-- A constant defined by a body that divides by a literal, next to a pruned quantified axiom:
    the failure stays unconfirmed. -/
private def divConstant :=
#strata
program Core;
function g(x: int): int;
axiom [ga]: (forall x: int :: g(x) == 0);
function c(): int { int.div(10, 2) }
procedure P(y: int) {
  check [t1]: int.gt(int.add(y, c()), 10);
};
#end

/-- A chain of twelve functions that ends in a division by the literal `2`, next to a pruned
    quantified axiom: the failure stays unconfirmed. -/
private def literalDivChain :=
#strata
program Core;
function g(x: int): int;
axiom [ga]: (forall x: int :: g(x) == 0);
function d2(a: int): int { int.div(a, 2) }
function h1(a: int): int { d2(int.add(a, 1)) }
function h2(a: int): int { h1(int.add(a, 1)) }
function h3(a: int): int { h2(int.add(a, 1)) }
function h4(a: int): int { h3(int.add(a, 1)) }
function h5(a: int): int { h4(int.add(a, 1)) }
function h6(a: int): int { h5(int.add(a, 1)) }
function h7(a: int): int { h6(int.add(a, 1)) }
function h8(a: int): int { h7(int.add(a, 1)) }
function h9(a: int): int { h8(int.add(a, 1)) }
function h10(a: int): int { h9(int.add(a, 1)) }
function h11(a: int): int { h10(int.add(a, 1)) }
function h12(a: int): int { h11(int.add(a, 1)) }
procedure P(y: int) {
  check [t]: int.gt(h12(y), 0);
};
#end

/-- As `literalDivChain`, with the divisor a constant `two()` defined as `2`. -/
private def constantDivChain :=
#strata
program Core;
function g(x: int): int;
axiom [ga]: (forall x: int :: g(x) == 0);
function two(): int { 2 }
function h1(a: int): int { int.div(a, two()) }
function h2(a: int): int { h1(int.add(a, 1)) }
function h3(a: int): int { h2(int.add(a, 1)) }
function h4(a: int): int { h3(int.add(a, 1)) }
function h5(a: int): int { h4(int.add(a, 1)) }
function h6(a: int): int { h5(int.add(a, 1)) }
function h7(a: int): int { h6(int.add(a, 1)) }
function h8(a: int): int { h7(int.add(a, 1)) }
function h9(a: int): int { h8(int.add(a, 1)) }
function h10(a: int): int { h9(int.add(a, 1)) }
function h11(a: int): int { h10(int.add(a, 1)) }
function h12(a: int): int { h11(int.add(a, 1)) }
procedure P(y: int) {
  check [t]: int.gt(h12(y), 0);
};
#end

/-- As `literalDivChain`, with the divisor the ground arithmetic `int.add(1, 1)`. -/
private def arithDivChain :=
#strata
program Core;
function g(x: int): int;
axiom [ga]: (forall x: int :: g(x) == 0);
function h1(a: int): int { int.div(a, int.add(1, 1)) }
function h2(a: int): int { h1(int.add(a, 1)) }
function h3(a: int): int { h2(int.add(a, 1)) }
function h4(a: int): int { h3(int.add(a, 1)) }
function h5(a: int): int { h4(int.add(a, 1)) }
function h6(a: int): int { h5(int.add(a, 1)) }
function h7(a: int): int { h6(int.add(a, 1)) }
function h8(a: int): int { h7(int.add(a, 1)) }
function h9(a: int): int { h8(int.add(a, 1)) }
function h10(a: int): int { h9(int.add(a, 1)) }
function h11(a: int): int { h10(int.add(a, 1)) }
function h12(a: int): int { h11(int.add(a, 1)) }
procedure P(y: int) {
  check [t]: int.gt(h12(y), 0);
};
#end

/-- A chain of twelve functions passing a divisor parameter down to `int.div(a, b)`, called with
    `b = 2`, next to a pruned quantified axiom: the failure stays unconfirmed. -/
private def paramDivChain :=
#strata
program Core;
function g(x: int): int;
axiom [ga]: (forall x: int :: g(x) == 0);
function p1(a: int, b: int): int { int.div(a, b) }
function p2(a: int, b: int): int { p1(int.add(a, 1), b) }
function p3(a: int, b: int): int { p2(int.add(a, 1), b) }
function p4(a: int, b: int): int { p3(int.add(a, 1), b) }
function p5(a: int, b: int): int { p4(int.add(a, 1), b) }
function p6(a: int, b: int): int { p5(int.add(a, 1), b) }
function p7(a: int, b: int): int { p6(int.add(a, 1), b) }
function p8(a: int, b: int): int { p7(int.add(a, 1), b) }
function p9(a: int, b: int): int { p8(int.add(a, 1), b) }
function p10(a: int, b: int): int { p9(int.add(a, 1), b) }
function p11(a: int, b: int): int { p10(int.add(a, 1), b) }
function p12(a: int, b: int): int { p11(int.add(a, 1), b) }
procedure P(y: int) {
  check [t]: int.gt(p12(y, 2), 0);
};
#end

/-- An axiom that divides by a constant equal to `0`, next to a pruned quantified axiom: the
    lift reads no division at all, and `t` stays unconfirmed, since the replay cannot evaluate
    the quantified axiom. -/
private def zeroConstantInAxiom :=
#strata
program Core;
function g(x: int): int;
axiom [gq]: (forall x: int :: g(x) == 0);
function z(): int { 0 }
axiom [bad]: int.div(5, z()) == 7;
procedure P(x: int) {
  check [t]: int.gt(x, 100);
};
#end

section
-- The two programs below are larger than `#strata` elaborates under the default depth.
set_option maxRecDepth 100000

/-- More divisions by zero than the verifier probes (`maxProbes`), before a failing check,
    next to a pruned quantified axiom: the replay cannot evaluate the axiom, so `t` stays
    unconfirmed. Without the axiom, the lift with the fallback confirms `t`. -/
private def unprobedDivsAxiom :=
#strata
program Core;
function g(x: int): int;
axiom [ga]: (forall x: int :: g(x) == 0);
procedure P(x: int, y: int, out s: int) {
  assume [yz]: y == 0;
  s := 0;
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 0), y)), int.div(int.add(x, 1), y)), int.div(int.add(x, 2), y)), int.div(int.add(x, 3), y)), int.div(int.add(x, 4), y)), int.div(int.add(x, 5), y)), int.div(int.add(x, 6), y)), int.div(int.add(x, 7), y)), int.div(int.add(x, 8), y)), int.div(int.add(x, 9), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 10), y)), int.div(int.add(x, 11), y)), int.div(int.add(x, 12), y)), int.div(int.add(x, 13), y)), int.div(int.add(x, 14), y)), int.div(int.add(x, 15), y)), int.div(int.add(x, 16), y)), int.div(int.add(x, 17), y)), int.div(int.add(x, 18), y)), int.div(int.add(x, 19), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 20), y)), int.div(int.add(x, 21), y)), int.div(int.add(x, 22), y)), int.div(int.add(x, 23), y)), int.div(int.add(x, 24), y)), int.div(int.add(x, 25), y)), int.div(int.add(x, 26), y)), int.div(int.add(x, 27), y)), int.div(int.add(x, 28), y)), int.div(int.add(x, 29), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 30), y)), int.div(int.add(x, 31), y)), int.div(int.add(x, 32), y)), int.div(int.add(x, 33), y)), int.div(int.add(x, 34), y)), int.div(int.add(x, 35), y)), int.div(int.add(x, 36), y)), int.div(int.add(x, 37), y)), int.div(int.add(x, 38), y)), int.div(int.add(x, 39), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 40), y)), int.div(int.add(x, 41), y)), int.div(int.add(x, 42), y)), int.div(int.add(x, 43), y)), int.div(int.add(x, 44), y)), int.div(int.add(x, 45), y)), int.div(int.add(x, 46), y)), int.div(int.add(x, 47), y)), int.div(int.add(x, 48), y)), int.div(int.add(x, 49), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 50), y)), int.div(int.add(x, 51), y)), int.div(int.add(x, 52), y)), int.div(int.add(x, 53), y)), int.div(int.add(x, 54), y)), int.div(int.add(x, 55), y)), int.div(int.add(x, 56), y)), int.div(int.add(x, 57), y)), int.div(int.add(x, 58), y)), int.div(int.add(x, 59), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 60), y)), int.div(int.add(x, 61), y)), int.div(int.add(x, 62), y)), int.div(int.add(x, 63), y)), int.div(int.add(x, 64), y)), int.div(int.add(x, 65), y)), int.div(int.add(x, 66), y)), int.div(int.add(x, 67), y)), int.div(int.add(x, 68), y)), int.div(int.add(x, 69), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 70), y)), int.div(int.add(x, 71), y)), int.div(int.add(x, 72), y)), int.div(int.add(x, 73), y)), int.div(int.add(x, 74), y)), int.div(int.add(x, 75), y)), int.div(int.add(x, 76), y)), int.div(int.add(x, 77), y)), int.div(int.add(x, 78), y)), int.div(int.add(x, 79), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 80), y)), int.div(int.add(x, 81), y)), int.div(int.add(x, 82), y)), int.div(int.add(x, 83), y)), int.div(int.add(x, 84), y)), int.div(int.add(x, 85), y)), int.div(int.add(x, 86), y)), int.div(int.add(x, 87), y)), int.div(int.add(x, 88), y)), int.div(int.add(x, 89), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 90), y)), int.div(int.add(x, 91), y)), int.div(int.add(x, 92), y)), int.div(int.add(x, 93), y)), int.div(int.add(x, 94), y)), int.div(int.add(x, 95), y)), int.div(int.add(x, 96), y)), int.div(int.add(x, 97), y)), int.div(int.add(x, 98), y)), int.div(int.add(x, 99), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 100), y)), int.div(int.add(x, 101), y)), int.div(int.add(x, 102), y)), int.div(int.add(x, 103), y)), int.div(int.add(x, 104), y)), int.div(int.add(x, 105), y)), int.div(int.add(x, 106), y)), int.div(int.add(x, 107), y)), int.div(int.add(x, 108), y)), int.div(int.add(x, 109), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 110), y)), int.div(int.add(x, 111), y)), int.div(int.add(x, 112), y)), int.div(int.add(x, 113), y)), int.div(int.add(x, 114), y)), int.div(int.add(x, 115), y)), int.div(int.add(x, 116), y)), int.div(int.add(x, 117), y)), int.div(int.add(x, 118), y)), int.div(int.add(x, 119), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 120), y)), int.div(int.add(x, 121), y)), int.div(int.add(x, 122), y)), int.div(int.add(x, 123), y)), int.div(int.add(x, 124), y)), int.div(int.add(x, 125), y)), int.div(int.add(x, 126), y)), int.div(int.add(x, 127), y)), int.div(int.add(x, 128), y)), int.div(int.add(x, 129), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 130), y)), int.div(int.add(x, 131), y)), int.div(int.add(x, 132), y)), int.div(int.add(x, 133), y)), int.div(int.add(x, 134), y)), int.div(int.add(x, 135), y)), int.div(int.add(x, 136), y)), int.div(int.add(x, 137), y)), int.div(int.add(x, 138), y)), int.div(int.add(x, 139), y));
  check [t]: int.gt(x, 100);
};
#end

/-- `unprobedDivsAxiom` without the axiom. -/
private def unprobedDivs :=
#strata
program Core;
procedure P(x: int, y: int, out s: int) {
  assume [yz]: y == 0;
  s := 0;
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 0), y)), int.div(int.add(x, 1), y)), int.div(int.add(x, 2), y)), int.div(int.add(x, 3), y)), int.div(int.add(x, 4), y)), int.div(int.add(x, 5), y)), int.div(int.add(x, 6), y)), int.div(int.add(x, 7), y)), int.div(int.add(x, 8), y)), int.div(int.add(x, 9), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 10), y)), int.div(int.add(x, 11), y)), int.div(int.add(x, 12), y)), int.div(int.add(x, 13), y)), int.div(int.add(x, 14), y)), int.div(int.add(x, 15), y)), int.div(int.add(x, 16), y)), int.div(int.add(x, 17), y)), int.div(int.add(x, 18), y)), int.div(int.add(x, 19), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 20), y)), int.div(int.add(x, 21), y)), int.div(int.add(x, 22), y)), int.div(int.add(x, 23), y)), int.div(int.add(x, 24), y)), int.div(int.add(x, 25), y)), int.div(int.add(x, 26), y)), int.div(int.add(x, 27), y)), int.div(int.add(x, 28), y)), int.div(int.add(x, 29), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 30), y)), int.div(int.add(x, 31), y)), int.div(int.add(x, 32), y)), int.div(int.add(x, 33), y)), int.div(int.add(x, 34), y)), int.div(int.add(x, 35), y)), int.div(int.add(x, 36), y)), int.div(int.add(x, 37), y)), int.div(int.add(x, 38), y)), int.div(int.add(x, 39), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 40), y)), int.div(int.add(x, 41), y)), int.div(int.add(x, 42), y)), int.div(int.add(x, 43), y)), int.div(int.add(x, 44), y)), int.div(int.add(x, 45), y)), int.div(int.add(x, 46), y)), int.div(int.add(x, 47), y)), int.div(int.add(x, 48), y)), int.div(int.add(x, 49), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 50), y)), int.div(int.add(x, 51), y)), int.div(int.add(x, 52), y)), int.div(int.add(x, 53), y)), int.div(int.add(x, 54), y)), int.div(int.add(x, 55), y)), int.div(int.add(x, 56), y)), int.div(int.add(x, 57), y)), int.div(int.add(x, 58), y)), int.div(int.add(x, 59), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 60), y)), int.div(int.add(x, 61), y)), int.div(int.add(x, 62), y)), int.div(int.add(x, 63), y)), int.div(int.add(x, 64), y)), int.div(int.add(x, 65), y)), int.div(int.add(x, 66), y)), int.div(int.add(x, 67), y)), int.div(int.add(x, 68), y)), int.div(int.add(x, 69), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 70), y)), int.div(int.add(x, 71), y)), int.div(int.add(x, 72), y)), int.div(int.add(x, 73), y)), int.div(int.add(x, 74), y)), int.div(int.add(x, 75), y)), int.div(int.add(x, 76), y)), int.div(int.add(x, 77), y)), int.div(int.add(x, 78), y)), int.div(int.add(x, 79), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 80), y)), int.div(int.add(x, 81), y)), int.div(int.add(x, 82), y)), int.div(int.add(x, 83), y)), int.div(int.add(x, 84), y)), int.div(int.add(x, 85), y)), int.div(int.add(x, 86), y)), int.div(int.add(x, 87), y)), int.div(int.add(x, 88), y)), int.div(int.add(x, 89), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 90), y)), int.div(int.add(x, 91), y)), int.div(int.add(x, 92), y)), int.div(int.add(x, 93), y)), int.div(int.add(x, 94), y)), int.div(int.add(x, 95), y)), int.div(int.add(x, 96), y)), int.div(int.add(x, 97), y)), int.div(int.add(x, 98), y)), int.div(int.add(x, 99), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 100), y)), int.div(int.add(x, 101), y)), int.div(int.add(x, 102), y)), int.div(int.add(x, 103), y)), int.div(int.add(x, 104), y)), int.div(int.add(x, 105), y)), int.div(int.add(x, 106), y)), int.div(int.add(x, 107), y)), int.div(int.add(x, 108), y)), int.div(int.add(x, 109), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 110), y)), int.div(int.add(x, 111), y)), int.div(int.add(x, 112), y)), int.div(int.add(x, 113), y)), int.div(int.add(x, 114), y)), int.div(int.add(x, 115), y)), int.div(int.add(x, 116), y)), int.div(int.add(x, 117), y)), int.div(int.add(x, 118), y)), int.div(int.add(x, 119), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 120), y)), int.div(int.add(x, 121), y)), int.div(int.add(x, 122), y)), int.div(int.add(x, 123), y)), int.div(int.add(x, 124), y)), int.div(int.add(x, 125), y)), int.div(int.add(x, 126), y)), int.div(int.add(x, 127), y)), int.div(int.add(x, 128), y)), int.div(int.add(x, 129), y));
  s := int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(int.add(s, int.div(int.add(x, 130), y)), int.div(int.add(x, 131), y)), int.div(int.add(x, 132), y)), int.div(int.add(x, 133), y)), int.div(int.add(x, 134), y)), int.div(int.add(x, 135), y)), int.div(int.add(x, 136), y)), int.div(int.add(x, 137), y)), int.div(int.add(x, 138), y)), int.div(int.add(x, 139), y));
  check [t]: int.gt(x, 100);
};
#end

end

/-- A replay that stops at an assumption its values break, the free postcondition `g_lt_10`,
    which divides only by a non-zero literal, directly or through a function body: the
    counterexample breaks it, and the reason says so. -/
private def stopDivLiteral :=
#strata
program Core;
procedure Proc(inout g : int)
spec {
  free requires [g_eq_15]: g == 15;
  free ensures [g_lt_10]: int.lt(int.div(g, 2), 5);
}
{
  g := int.add(g, 1);
};
procedure ProcCaller (inout g : int) {
  call Proc(inout g);
  check [g_eq_15_internal]: (g == 15);
};
#end

/-- As `stopDivLiteral`, through a function that divides by `2`. -/
private def stopDivBody :=
#strata
program Core;
function half(x: int): int { int.div(x, 2) }
procedure Proc(inout g : int)
spec {
  free requires [g_eq_15]: g == 15;
  free ensures [g_lt_10]: int.lt(half(g), 5);
}
{
  g := int.add(g, 1);
};
procedure ProcCaller (inout g : int) {
  call Proc(inout g);
  check [g_eq_15_internal]: (g == 15);
};
#end

/-- As `stopDivLiteral`, with a remainder by `100`. -/
private def stopModLiteral :=
#strata
program Core;
procedure Proc(inout g : int)
spec {
  free requires [g_eq_15]: g == 15;
  free ensures [g_lt_10]: int.lt(int.mod(g, 100), 10);
}
{
  g := int.add(g, 1);
};
procedure ProcCaller (inout g : int) {
  call Proc(inout g);
  check [g_eq_15_internal]: (g == 15);
};
#end

/-- As `stopDivLiteral`, dividing by a constant `two()` defined as `2`: the replay without the
    fallback stops at the same assumption, so the reason is kept. -/
private def stopDivConstant :=
#strata
program Core;
function two(): int { 2 }
procedure Proc(inout g : int)
spec {
  free requires [g_eq_15]: g == 15;
  free ensures [g_lt_10]: int.lt(int.div(g, two()), 5);
}
{
  g := int.add(g, 1);
};
procedure ProcCaller (inout g : int) {
  call Proc(inout g);
  check [g_eq_15_internal]: (g == 15);
};
#end

/-- As `stopDivLiteral`, through a function given the divisor `2` as an argument. -/
private def stopDivParam :=
#strata
program Core;
function divBy(a: int, b: int): int { int.div(a, b) }
procedure Proc(inout g : int)
spec {
  free requires [g_eq_15]: g == 15;
  free ensures [g_lt_10]: int.lt(divBy(g, 2), 5);
}
{
  g := int.add(g, 1);
};
procedure ProcCaller (inout g : int) {
  call Proc(inout g);
  check [g_eq_15_internal]: (g == 15);
};
#end

/-- The body divides by zero (`g - 15` with `g == 15`), and the free postcondition `g > 10`,
    which has no division, breaks only at Lean's value `0`: the replay without the fallback
    does not reach it, so no reason is given. -/
private def stopAfterZeroDivision :=
#strata
program Core;
procedure Proc(inout g : int)
spec {
  free requires [g_eq_15]: g == 15;
  free ensures [g_lt_10]: int.gt(g, 10);
}
{
  g := int.div(100, int.sub(g, 15));
};
procedure ProcCaller (inout g : int) {
  call Proc(inout g);
  check [g_eq_15_internal]: (g == 15);
};
#end

/-- `stopAfterZeroDivision` after an unrelated procedure. Under `--vcgen symbolic` the
    obligation procedure is named after the program's first procedure, here `A`, which does not
    divide: the gate also walks from the procedure holding the check's label, so no reason is
    given there either. -/
private def stopAfterZeroDivisionFirstUnrelated :=
#strata
program Core;
procedure A(u : int) {
  check [a]: u == u;
};
procedure Proc(inout g : int)
spec {
  free requires [g_eq_15]: g == 15;
  free ensures [g_lt_10]: int.gt(g, 10);
}
{
  g := int.div(100, int.sub(g, 15));
};
procedure ProcCaller (inout g : int) {
  call Proc(inout g);
  check [g_eq_15_internal]: (g == 15);
};
#end

/-- A callee's precondition checked after a call that divides by zero, after an unrelated first
    procedure. Call elimination makes the check's label (`$__callElimAssert_…`), which no source
    procedure holds, so the gate counts the whole program and no reason is given. -/
private def calleePreAfterZeroDivision :=
#strata
program Core;
procedure A(u : int) {
  check [a]: u == u;
};
procedure D(inout x : int)
spec {
  free ensures [dx]: int.gt(x, 10);
}
{
  x := int.div(100, x);
};
procedure Proc(x : int)
spec {
  requires [r0]: x == 7;
}
{
};
procedure Caller(inout x : int)
spec {
  free requires [x0]: x == 0;
}
{
  call D(inout x);
  call Proc(x);
};
#end

/-- A callee that divides by zero (`a - a`) and whose free postcondition `fe` breaks only at
    Lean's value `0`, before a costly assumption `big` and a failing assertion. A phase's replay
    stops at `fe`, and the lift's own stage runs out of the work budget at `big`, at every
    budget: the reason names the work budget and not `fe`. -/
private def stopAfterZeroDivisionOutOfWork :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure D(a : int, out r : int)
spec {
  free ensures [fe]: int.gt(r, 0);
}
{
  r := int.div(100, int.sub(a, a));
};
procedure C(a : int, j : int) {
  var r : int := 0;
  assume [jj]: j == 40;
  call D(a, out r);
  assume [big]: int.ge(fib(j), 0);
  check [t]: r == 5;
};
#end

/-- The verdicts of `pgm` under `--cel-mode gating`, precise irrelevant-axiom removal and each
    vcgen. -/
private def preciseVerdicts (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := .gating, removeIrrelevantAxioms := .Precise })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/-- The verdicts of `pgm` under `--cel-mode gating` and each vcgen, and whether a result holds
    probed values. -/
private def probedVerdicts (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm
      (options := { Core.VerifyOptions.quiet with vcgen := v, celMode := .gating })
    let probed := rs.toList.any fun (r : Core.VCResult) => !r.probeTable.isEmpty
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"} probed: {probed}"

/-- The verdicts of `pgm` under `--cel-mode gating` and each vcgen. -/
private def gatingVerdicts (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm
      (options := { Core.VerifyOptions.quiet with vcgen := v, celMode := .gating })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/-- The verdict of `t` in `pgm` under `--cel-mode gating`, each vcgen and each work budget of
    `budgets`. -/
private def budgetVerdicts (pgm : StrataDDM.SourcedProgram) (budgets : List Nat) :
    IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp, .symexec .always] do
    for b in budgets do
      let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
        vcgen := v, celMode := .gating, liftWorkBudget := b })
      for r in rs do
        if r.obligation.label == "t" then
          IO.println s!"{repr v} {b}: {r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic: [set_e_calls_Bv32.SafeSDiv_0 ❌ fail, set_e_calls_Bv32.SafeSDiv_1 ❌ fail, set_f_calls_Bv32.SafeSMod_0 ❌ fail, set_f_calls_Bv32.SafeSMod_1 ❌ fail]
Core.VCGenMode.wp: [set_e_calls_Bv32.SafeSDiv_0 ❌ fail, set_e_calls_Bv32.SafeSDiv_1 ❌ fail, set_f_calls_Bv32.SafeSMod_0 ❌ fail, set_f_calls_Bv32.SafeSMod_1 ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts safeBvOps

/--
info: Core.VCGenMode.symbolic: [aOne ❌ fail]
Core.VCGenMode.wp: [aOne ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts intDiv

/--
info: Core.VCGenMode.symbolic: [euclid_div ✅ pass, euclid_mod ✅ pass, assert_safe_div_calls_Int.SafeDiv_0 ❌ fail, assert_safe_div_calls_Int.SafeDiv_1 ❌ fail, safe_div ✅ pass, assert_safe_mod_calls_Int.SafeMod_0 ❌ fail, assert_safe_mod_calls_Int.SafeMod_1 ❌ fail, safe_mod ✅ pass, trunc_div ✅ pass, trunc_mod ✅ pass, assert_safe_trunc_div_calls_Int.SafeDivT_0 ❌ fail, assert_safe_trunc_div_calls_Int.SafeDivT_1 ❌ fail, safe_trunc_div ✅ pass, assert_safe_trunc_mod_calls_Int.SafeModT_0 ❌ fail, assert_safe_trunc_mod_calls_Int.SafeModT_1 ❌ fail, safe_trunc_mod ✅ pass]
Core.VCGenMode.wp: [euclid_div ✅ pass, euclid_mod ✅ pass, assert_safe_div_calls_Int.SafeDiv_0 ❌ fail, assert_safe_div_calls_Int.SafeDiv_1 ❌ fail, safe_div ✅ pass, assert_safe_mod_calls_Int.SafeMod_0 ❌ fail, assert_safe_mod_calls_Int.SafeMod_1 ❌ fail, safe_mod ✅ pass, trunc_div ✅ pass, trunc_mod ✅ pass, assert_safe_trunc_div_calls_Int.SafeDivT_0 ❌ fail, assert_safe_trunc_div_calls_Int.SafeDivT_1 ❌ fail, safe_trunc_div ✅ pass, assert_safe_trunc_mod_calls_Int.SafeModT_0 ❌ fail, assert_safe_trunc_mod_calls_Int.SafeModT_1 ❌ fail, safe_trunc_mod ✅ pass]
-/
#guard_msgs in
#eval gatingVerdicts allIntDivisions

/--
info: Core.VCGenMode.symbolic: [t ❌ fail]
Core.VCGenMode.wp: [t ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts divAtZero

/--
info: Core.VCGenMode.symbolic: [t ❌ fail]
Core.VCGenMode.wp: [t ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts modAtZero

/--
info: Core.VCGenMode.symbolic: [f_precond_calls_Int.SafeDiv_0 ❌ fail, f_precond_calls_Int.SafeDiv_0_1 ❌ fail]
Core.VCGenMode.wp: [f_precond_calls_Int.SafeDiv_0 ❌ fail, f_precond_calls_Int.SafeDiv_0_1 ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts modelDivAtZero

/--
info: Core.VCGenMode.symbolic: [f_precond_calls_Int.SafeDiv_0 ❌ fail, f_precond_calls_Int.SafeDiv_0_1 ❌ fail]
Core.VCGenMode.wp: [f_precond_calls_Int.SafeDiv_0 ❌ fail, f_precond_calls_Int.SafeDiv_0_1 ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts modelDivAtZeroForced

/--
info: Core.VCGenMode.symbolic: [t ✅ pass]
Core.VCGenMode.wp: [t ✅ pass]
-/
#guard_msgs in
#eval gatingVerdicts modTAtZero

/--
info: Core.VCGenMode.symbolic: [xBig ❌ fail] probed: false
Core.VCGenMode.wp: [xBig ❌ fail] probed: false
-/
#guard_msgs in
#eval probedVerdicts intDivUnread

/--
info: Core.VCGenMode.symbolic: [xBig ❌ fail] probed: true
Core.VCGenMode.wp: [xBig ❌ fail] probed: true
-/
#guard_msgs in
#eval probedVerdicts intDivUnreadAxiom

/--
info: Core.VCGenMode.symbolic: [t1 ❓ unknown (counterexample not confirmed), t2 ❓ unknown (counterexample not confirmed), t3 ❓ unknown (counterexample not confirmed), t4 ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t1 ❓ unknown (counterexample not confirmed), t2 ❓ unknown (counterexample not confirmed), t3 ❓ unknown (counterexample not confirmed), t4 ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval preciseVerdicts divNextToPrunedAxiom

/--
info: Core.VCGenMode.symbolic: [t ✅ pass]
Core.VCGenMode.wp: [t ✅ pass]
-/
#guard_msgs in
#eval preciseVerdicts divInBody

/--
info: Core.VCGenMode.symbolic: [t ✅ pass]
Core.VCGenMode.wp: [t ✅ pass]
-/
#guard_msgs in
#eval gatingVerdicts divInBody

/--
info: Core.VCGenMode.symbolic: [t1 ❓ unknown (counterexample not confirmed: its replay cannot evaluate the assumption 'ga'), t2 ❓ unknown (counterexample not confirmed), t3 ❓ unknown (counterexample not confirmed), t4 ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t1 ❓ unknown (counterexample not confirmed), t2 ❓ unknown (counterexample not confirmed), t3 ❓ unknown (counterexample not confirmed), t4 ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval preciseVerdicts divUnderBinder

/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval preciseVerdicts nestedDiv

/--
info: Core.VCGenMode.symbolic: [t1 ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t1 ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval preciseVerdicts divConstant

/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval preciseVerdicts literalDivChain

/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval preciseVerdicts constantDivChain

/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval preciseVerdicts arithDivChain

/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval preciseVerdicts paramDivChain

/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval preciseVerdicts zeroConstantInAxiom

/--
info: Core.VCGenMode.symbolic: [g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
Core.VCGenMode.wp: [g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
-/
#guard_msgs in
#eval gatingVerdicts stopDivLiteral

/--
info: Core.VCGenMode.symbolic: [g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
Core.VCGenMode.wp: [g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
-/
#guard_msgs in
#eval gatingVerdicts stopDivBody

/--
info: Core.VCGenMode.symbolic: [g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
Core.VCGenMode.wp: [g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
-/
#guard_msgs in
#eval gatingVerdicts stopModLiteral

/--
info: Core.VCGenMode.symbolic: [g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
Core.VCGenMode.wp: [g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
-/
#guard_msgs in
#eval gatingVerdicts stopDivConstant

/--
info: Core.VCGenMode.symbolic: [g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
Core.VCGenMode.wp: [g_eq_15_internal ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'g_lt_10', which the counterexample breaks)]
-/
#guard_msgs in
#eval gatingVerdicts stopDivParam

/--
info: Core.VCGenMode.symbolic: [g_eq_15_internal ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [g_eq_15_internal ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval gatingVerdicts stopAfterZeroDivision

/--
info: Core.VCGenMode.symbolic: [a ✅ pass, g_eq_15_internal ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [a ✅ pass, g_eq_15_internal ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval gatingVerdicts stopAfterZeroDivisionFirstUnrelated

/--
info: Core.VCGenMode.symbolic: [a ✅ pass, $__callElimAssert_r0_4 ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [a ✅ pass, $__callElimAssert_r0_4 ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval gatingVerdicts calleePreAfterZeroDivision

/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval preciseVerdicts unprobedDivsAxiom

/--
info: Core.VCGenMode.symbolic: [t ❌ fail]
Core.VCGenMode.wp: [t ❌ fail]
-/
#guard_msgs in
#eval preciseVerdicts unprobedDivs

/--
info: Core.VCGenMode.symbolic: [f ❌ fail] probed: true
Core.VCGenMode.wp: [f ❌ fail] probed: true
-/
#guard_msgs in
#eval probedVerdicts divByZeroAssumed

/--
info: Core.VCGenMode.symbolic: [f ❌ fail] probed: true
Core.VCGenMode.wp: [f ❌ fail] probed: true
-/
#guard_msgs in
#eval probedVerdicts divTNegAtZero

/--
info: Core.VCGenMode.symbolic 2000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (222 steps))
Core.VCGenMode.symbolic 7000000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (777777 steps))
Core.VCGenMode.wp 2000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (166 steps))
Core.VCGenMode.wp 7000000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (583333 steps))
Core.VCGenMode.symexec (Core.MergeMode.always) 2000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (222 steps))
Core.VCGenMode.symexec (Core.MergeMode.always) 7000000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (777777 steps))
-/
#guard_msgs in
#eval budgetVerdicts stopAfterZeroDivisionOutOfWork [2000, 7000000]

end Strata.CounterexampleDivZeroTest

end
