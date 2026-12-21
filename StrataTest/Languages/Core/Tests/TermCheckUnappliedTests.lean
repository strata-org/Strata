/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.TerminationCheck
import StrataDDM.Integration.Lean.HashCommands

meta section

/-!
# A recursive function used as a value fails its termination check

Termination checking generates an obligation at each call of a function of a recursive block.
A block function used as a value, such as `g` in `h(g, x)`, is not a call, and its use is not
checked to decrease a measure. Each such use in the body of a block function `f` gets the lemma
`false`, named `f_terminates_unapplied_<k>`, so `f`'s termination check fails, even when the
function it is passed to calls it. A partial application counts as such a use. So does every use
of a block function in a precondition of a block function `f`, a call included.

The program `g` of the first test runs under `--vcgen wp` (the default), under `--vcgen wp` with
`recursiveFnsAsDefineFunRec`, under `--vcgen symbolic` and under `--vcgen symexec:per-path`.
-/

namespace Strata.TermCheckUnappliedTest

open StrataDDM (Program)

---------------------------------------------------------------------
-- A block function passed as a value to a function that calls it.
---------------------------------------------------------------------

def valuePgm : Program :=
#strata
program Core;

function app (f : int -> int, x : int) : int { f(x) }
rec function g (x : int) : int decreases x { int.add(app(g, x), 1) };
procedure n() {
  assert [c]: g(0) == int.add(g(0), 1);
  assert [d]: int.gt(g(0), g(0));
  assert [b]: false;
};
#end

/--
info:

Obligation g_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation b: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: c
Property: assert
Result: ❓ unknown

Obligation: d
Property: assert
Result: ❓ unknown

Obligation: b
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify valuePgm (options := .quiet)

/--
info:

Obligation g_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation b: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: c
Property: assert
Result: ❓ unknown

Obligation: d
Property: assert
Result: ❓ unknown

Obligation: b
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify valuePgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/--
info:

Obligation g_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation b: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: c
Property: assert
Result: ❓ unknown

Obligation: d
Property: assert
Result: ❓ unknown

Obligation: b
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify valuePgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/--
info:

Obligation g_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation b: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: c
Property: assert
Result: ❓ unknown

Obligation: d
Property: assert
Result: ❓ unknown

Obligation: b
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify valuePgm (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

---------------------------------------------------------------------
-- Block functions in preconditions, passed as a value or called.
---------------------------------------------------------------------

def precondPgm : Program :=
#strata
program Core;

function app (f : int -> int, x : int) : int { f(x) }
rec function g (x : int) : int
  requires [g_pre]: int.ge(app(g, x), 0);
  decreases x
{ x };
rec function g2 (x : int) : int
  requires [g2_pre]: int.ge(g2(x), 0);
  decreases x
{ x };
#end

/--
info:

Obligation g_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation g2_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: g2_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: g2_precond_calls_g2_0
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify precondPgm (options := .quiet)

---------------------------------------------------------------------
-- A mutual block: `f` passes its sibling `h` as a value.
---------------------------------------------------------------------

def mutualPgm : Program :=
#strata
program Core;

function app (f : int -> int, x : int) : int { f(x) }
rec function f (x : int) : int decreases x
{ if int.le(x, 0) then 0 else app(h, x) }
function h (x : int) : int decreases x
{ if int.le(x, 0) then 0 else f(int.sub(x, 1)) };
#end

/--
info:

Obligation f_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: f_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: h_terminates_0
Property: assert
Result: ✅ pass

Obligation: h_terminates_1
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify mutualPgm (options := .quiet)

---------------------------------------------------------------------
-- A polymorphic block function of structural measure passed as a value.
---------------------------------------------------------------------

def polyPgm : Program :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd : a, tl : MyList a) };
function appL<a> (f : MyList a -> int, xs : MyList a) : int { f(xs) }
rec function len<a> (@[cases] xs : MyList a) : int
{ if MyList..isNil(xs) then 0 else int.add(appL(len, MyList..tl(xs)), 1) };
#end

/--
info:

Obligation len_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: len_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: len_body_calls_MyList..tl_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify polyPgm (options := .quiet)

---------------------------------------------------------------------
-- Partial applications of block functions with a structural and an int-valued measure,
-- passed to a function without a body.
---------------------------------------------------------------------

def partialPgm : Program :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd : a, tl : MyList a) };
function app2 (f : int -> int, x : int) : int;
rec function k (@[cases] xs : MyList int, y : int) : int
{ if MyList..isNil(xs) then y else app2(k(MyList..tl(xs)), y) };
rec function k2 (x : int, y : int) : int decreases x
{ if int.le(x, 0) then y else app2(k2(int.sub(x, 1)), y) };
#end

/--
info:

Obligation k_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation k2_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: k_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: k_body_calls_MyList..tl_0
Property: assert
Result: ✅ pass

Obligation: k2_terminates_unapplied_0
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify partialPgm (options := .quiet)

---------------------------------------------------------------------
-- Block functions passed as values under lambdas, to functions without a body. The use of `g`
-- in `k(g, x)`, whose head is a bound variable, gets one lemma.
---------------------------------------------------------------------

def lambdaPgm : Program :=
#strata
program Core;

function app (f : int -> int, x : int) : int { f(x) }
function app3 (f : int -> int, x : int) : int;
function app4 (c : ((int -> int) -> int -> int) -> int) : int;
rec function g (x : int) : int decreases x
{ if int.le(x, 0) then app(fun y : int => app3(g, y), x)
  else app4(fun k : (int -> int) -> int -> int => k(g, x)) };
#end

/--
info:

Obligation g_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation g_terminates_unapplied_1: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: g_terminates_unapplied_1
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify lambdaPgm (options := .quiet)

---------------------------------------------------------------------
-- Functions that pass themselves to a function that calls them, directly or through another
-- function, are refused although they terminate: the use of `g` in `app(g, x - 1)` is not a full
-- call, and the obligation of its call site, `¬(x ≤ 0) → x < x`, is false at `x = 1`.
---------------------------------------------------------------------

def wrapperPgm : Program :=
#strata
program Core;

function app (f : int -> int, x : int) : int { f(x) }
function app1 (f : int -> int, x : int) : int { app(f, x) }
rec function g (x : int) : int decreases x
{ if int.le(x, 0) then 0 else app(g, int.sub(x, 1)) };
rec function h (x : int) : int decreases x
{ if int.le(x, 0) then 0 else app1(h, int.sub(x, 1)) };
procedure p() { assert [g0]: g(0) == 0; };
#end

/--
info:

Obligation g_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation h_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: h_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: g0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify wrapperPgm (options := .quiet)

---------------------------------------------------------------------
-- A use passed to a function keeps its location: the lemma of `g` passed to `w` is located at
-- the use, one character, which follows the declaration of `w`.
---------------------------------------------------------------------

def locPgm : Program :=
#strata
program Core;

function app3 (f : int -> int, x : int) : int;
function w (f : int -> int, x : int) : int { app3(f, x) }
rec function g (x : int) : int decreases x { int.add(w(g, x), 1) };
#end

/-- For each lemma of `termCheck` on `p`: its name, the length of its source range, and whether
    the range starts after the end of the declaration of the function `after`. -/
private def lemmaRanges (p : Program) (after : String) : String :=
  let cp := (TransM.run Inhabited.default (translateProgram p)).fst
  let init := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match Core.Transform.run cp Core.TermCheck.termCheck init with
  | .error e => s!"transform failed: {e}"
  | .ok (_, q) =>
    let afterEnd := q.decls.findSome? fun
      | .func f md => if f.name.name == after then Imperative.getFileRange md else none
      | _ => none
    String.intercalate "\n" (q.decls.filterMap fun
      | .lemma l md => (Imperative.getFileRange md).map fun r =>
        let len := r.range.stop.byteIdx - r.range.start.byteIdx
        let past := afterEnd.any (·.range.stop.byteIdx ≤ r.range.start.byteIdx)
        s!"{l.name}: length {len}, after {after}: {past}"
      | _ => none)

/-- info: g_terminates_unapplied_0: length 1, after w: true -/
#guard_msgs in
#eval IO.println (lemmaRanges locPgm "w")

---------------------------------------------------------------------
-- A call passing more arguments than the callee has inputs applies its result: only the
-- call's lemma, which passes.
---------------------------------------------------------------------

def overPgm : Program :=
#strata
program Core;

datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function foo (@[cases] n : MyNat) : int -> int
{
  if MyNat..isZero(n) then fun x : int => x
  else fun x : int => int.add((foo(MyNat..pred(n)))(x), 1)
};
#end

/--
info:
Obligation: foo_terminates_0
Property: assert
Result: ✅ pass

Obligation: foo_body_calls_MyNat..pred_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify overPgm (options := .quiet)

---------------------------------------------------------------------
-- A block function without inputs is a call wherever it stands. Its calls get lemmas: those of
-- `f` and `c` pass, and `loop`'s, whose measure does not decrease, fails.
---------------------------------------------------------------------

def nullaryPgm : Program :=
#strata
program Core;

rec function f (x : int) : int decreases int.mul(x, 2)
{ if int.le(x, 0) then 0 else int.add(c, f(int.sub(x, 1))) }
function c () : int decreases 1 { f(0) };
rec function loop () : int decreases 0 { int.add(loop, 1) };
#end

/--
info:

Obligation loop_terminates_1: failed!

Result obtained during evaluation.
---
info:
Obligation: f_terminates_0
Property: assert
Result: ✅ pass

Obligation: f_terminates_1
Property: assert
Result: ✅ pass

Obligation: f_terminates_2
Property: assert
Result: ✅ pass

Obligation: f_terminates_3
Property: assert
Result: ✅ pass

Obligation: c_terminates_0
Property: assert
Result: ✅ pass

Obligation: c_terminates_1
Property: assert
Result: ✅ pass

Obligation: loop_terminates_0
Property: assert
Result: ✅ pass

Obligation: loop_terminates_1
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify nullaryPgm (options := .quiet)

---------------------------------------------------------------------
-- A call nested in an argument of another call: each call gets its lemma.
---------------------------------------------------------------------

def nestedPgm : Program :=
#strata
program Core;

datatype IntList { Nil(), Cons(hd: int, tl: IntList) };
rec function nest (@[cases] xs : IntList, acc : int) : int
{ if IntList..isNil(xs) then acc else nest(IntList..tl(xs), nest(IntList..tl(xs), acc)) };
#end

/--
info:
Obligation: nest_terminates_0
Property: assert
Result: ✅ pass

Obligation: nest_terminates_1
Property: assert
Result: ✅ pass

Obligation: nest_body_calls_IntList..tl_0
Property: assert
Result: ✅ pass

Obligation: nest_body_calls_IntList..tl_1
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify nestedPgm (options := .quiet)

---------------------------------------------------------------------
-- A block function called normally: only its call-site lemmas, which pass.
---------------------------------------------------------------------

def appliedPgm : Program :=
#strata
program Core;

function app (f : int -> int, x : int) : int { f(x) }
function inc (x : int) : int { int.add(x, 1) }
rec function g (x : int) : int decreases x
{ if int.le(x, 0) then app(inc, x) else int.add(g(int.sub(x, 1)), 1) };
procedure n() { assert [b]: g(0) == 1; };
#end

/--
info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_terminates_1
Property: assert
Result: ✅ pass

Obligation: b
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify appliedPgm (options := .quiet)

end Strata.TermCheckUnappliedTest
