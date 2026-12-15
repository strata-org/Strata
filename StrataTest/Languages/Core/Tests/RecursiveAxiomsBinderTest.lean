/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Recursive-function axioms over bodies with binders

The per-constructor axiom of a recursive `@[cases]` function is the equation
`f(…, C(fields…), …) == PE(f(…, C(fields…), …))` under quantifiers over the other parameters
and the fields. `mkRecursiveAxioms` replaces those parameters and fields by fresh nullary
operators before it runs the partial evaluator, so every redex the evaluator contracts is
closed. The programs below guard against a regression: a body that inlines under a binder (a
`have`, a lambda passed to another recursive function) must read the parameter it names, which
fails if the evaluator gets the open left side and contracts its redexes without lifting and
lowering loose bound variables.

* `twoParams`: `f(w, v, Cons(h, t))` is `h + v`. The assertion that it is `h + w` is not
  proved under either VC generator (the solver answers unknown: its counterexample is not
  validated), and the assertion that it is `h + v` holds.
* `haveBody`: a body with a `have` over one other parameter; the axiom is well typed and the
  assertion that follows from it holds.
* `lambdaArg`: a lambda over a parameter passed to another recursive function, which only
  appears once that function is inlined; the program verifies. -/

meta section

namespace Strata.RecursiveAxiomsBinderTest

private def twoParams :=
#strata
program Core;
datatype IntList { Nil(), Cons(hd: int, tl: IntList) };
rec function f (w : int, v : int, @[cases] xs : IntList) : int
{
  if IntList..isNil(xs) then w else have c : int = IntList..hd(xs) in int.add(c, v)
};
procedure P(x : int)
{
  assert [wrongP]: forall a : int, b : int, h : int :: f(a, b, Cons(h, Nil())) == int.add(h, a);
  assert [rightP]: forall a : int, b : int, h : int :: f(a, b, Cons(h, Nil())) == int.add(h, b);
};
#end

/--
info: Obligation: f_body_calls_IntList..hd_0
Property: assert
Result: ✅ pass

Obligation: wrongP
Property: assert
Result: ❓ unknown

Obligation: rightP
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify twoParams (options := .quiet)

/--
info: Obligation: f_body_calls_IntList..hd_0
Property: assert
Result: ✅ pass

Obligation: wrongP
Property: assert
Result: ❓ unknown

Obligation: rightP
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify twoParams (options := { Core.VerifyOptions.quiet with vcgen := .wp })

private def haveBody :=
#strata
program Core;
datatype IntList { Nil(), Cons(hd: int, tl: IntList) };
rec function f (w : int, @[cases] xs : IntList) : int
{
  if IntList..isNil(xs) then w else have c : int = IntList..hd(xs) in int.add(c, w)
};
procedure P(x : int)
{
  assert [k]: forall w : int, h : int :: f(w, Cons(h, Nil())) == int.add(h, w);
};
#end

/--
info: Obligation: f_body_calls_IntList..hd_0
Property: assert
Result: ✅ pass

Obligation: k
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify haveBody (options := .quiet)

/--
info: Obligation: f_body_calls_IntList..hd_0
Property: assert
Result: ✅ pass

Obligation: k
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify haveBody (options := { Core.VerifyOptions.quiet with vcgen := .wp })

private def lambdaArg :=
#strata
program Core;
datatype IntList { Nil(), Cons(hd: int, tl: IntList) };
rec function g (h : int -> int, @[cases] ys : IntList) : int
{
  if IntList..isNil(ys) then 0 else int.add((h)(IntList..hd(ys)), g(h, IntList..tl(ys)))
};
rec function f (w : int, @[cases] xs : IntList) : int
{
  if IntList..isNil(xs) then w else g(fun y : int => int.add(y, w), xs)
};
procedure P(x : int)
{
  assert [k]: forall w : int, h : int :: f(w, Cons(h, Nil())) == int.add(int.add(h, w), 0);
};
#end

/--
info: Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_IntList..hd_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_IntList..tl_1
Property: assert
Result: ✅ pass

Obligation: k
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify lambdaArg (options := .quiet)

/--
info: Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_IntList..hd_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_IntList..tl_1
Property: assert
Result: ✅ pass

Obligation: k
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify lambdaArg (options := { Core.VerifyOptions.quiet with vcgen := .wp })

end Strata.RecursiveAxiomsBinderTest
