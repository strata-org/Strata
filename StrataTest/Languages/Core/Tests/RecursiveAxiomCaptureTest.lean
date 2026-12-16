/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)

/-!
# Recursive axioms do not capture quantified variables

The per-constructor axiom of `g` at `Nil` is `∀ key. g(key, Nil) = (∀ z. z == key)`. The body
binds `y` to `key` in a `have` (a lambda application) under a quantifier; evaluating the axiom's
right-hand side must not let the inner quantifier capture `key`. The axiom then gives
`g(5, Nil) = false`, so `g5false` holds and `bogus` does not follow.

In the second program the body of `k` passes a quantifier that mentions `key` to `h`, which
unfolds only when all its arguments are values or closed quantifiers (`inlineIfAllValues`).
The quantified variable `key` does not stop the unfolding of `h` in the axiom of `k` at `Nil`,
so `allk` and `sym` hold.

In the third program a function is named `$__rax0`, the name the generator would otherwise
give the operator standing for `key`. The generator names its operators apart from every
function of the program, so the axiom of `g` at `Nil` is `∀ key. g(key, Nil) = (key == 7)`,
not `g(key, Nil) = (7 == 7)`, and neither `badsym` nor `badsym2` is proved.
-/

namespace Strata.RecursiveAxiomCaptureTest

def pgm : Program :=
#strata
program Core;

datatype IntList { Nil(), Cons(hd: int, tl: IntList) };

rec function g (key : int, @[cases] xs : IntList) : bool
{
  if IntList..isNil(xs) then (have y : int = key in (forall z : int :: z == y))
  else g(key, IntList..tl(xs))
};

procedure P()
spec {
  ensures [bogus]: forall k : int :: g(k, Nil());
  ensures [g5false]: !g(5, Nil());
}
{
};
#end

/--
info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_IntList..tl_0
Property: assert
Result: ✅ pass

Obligation: bogus
Property: assert
Result: ❓ unknown

Obligation: g5false
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify pgm (options := .quiet)

def unfoldPgm : Program :=
#strata
program Core;

datatype IntList { Nil(), Cons(hd: int, tl: IntList) };

rec function h (b : bool, n : int) : bool
  decreases n
{
  if int.le(n, 0) then b else h(b, int.sub(n, 1))
};

rec function k (key : int, @[cases] xs : IntList) : bool
{
  if IntList..isNil(xs) then h((forall z : int :: int.gt(z, key) || int.le(z, key)), 1)
  else k(key, IntList..tl(xs))
};

procedure Q(j : int, ys : IntList)
spec {
  ensures [allk]: forall i : int :: k(i, Nil());
}
{
  assume IntList..isNil(ys);
  assert [sym]: k(j, ys);
};
#end

/--
info:
Obligation: h_terminates_0
Property: assert
Result: ✅ pass

Obligation: h_terminates_1
Property: assert
Result: ✅ pass

Obligation: k_terminates_0
Property: assert
Result: ✅ pass

Obligation: k_body_calls_IntList..tl_0
Property: assert
Result: ✅ pass

Obligation: sym
Property: assert
Result: ✅ pass

Obligation: allk
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify unfoldPgm (options := .quiet)

def collisionPgm : Program :=
#strata
program Core;

datatype IntList { Nil(), Cons(tl: IntList, hd: int) };

inline function $__rax0 () : int { 7 }

rec function g (key : int, @[cases] xs : IntList) : bool
{
  if IntList..isNil(xs) then key == 7 else g(key, IntList..tl(xs))
};

procedure P(j : int, ys : IntList)
{
  assume IntList..isNil(ys);
  assert [badsym]: g(3, ys);
  assert [badsym2]: forall i : int :: g(i, ys);
};
#end

/--
info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_IntList..tl_0
Property: assert
Result: ✅ pass

Obligation: badsym
Property: assert
Result: ❓ unknown

Obligation: badsym2
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify collisionPgm (options := .quiet)

end Strata.RecursiveAxiomCaptureTest

end
