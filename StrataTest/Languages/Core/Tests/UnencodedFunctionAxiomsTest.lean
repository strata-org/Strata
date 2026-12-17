/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Languages.Core.Tests.TestUtil

/-! # The own axioms of a function, pruned from a query, and recursive functions without a
  definition

The SMT encoder emits the axioms a function carries itself (`Function.axioms`) only with the
function, so an obligation that reaches no definition of the function has them pruned, and the
solver's `sat` answer to that query is reported as unknown, since its model may break them
(`VCResult.markUnencodedFunctionAxioms`).

* As a program axiom, `pulse` proves both assertions.
* As an axiom of `keeper` itself, it proves the assertion of `Uses`, which assumes `keeper`, and
  is pruned from the query of `Observe`, which mentions nothing of `keeper`: that assertion is
  unknown, not refuted. The same holds with `keeper` a recursive function, the only member of a
  `rec` block.
* With the axiom of `keeper` pruned, a result whose query reads nothing the axiom mentions keeps
  its verdict: a failing assertion on an integer parameter fails, an assertion of `false` the
  evaluator decides fails, and a reachable cover passes. With `celMode := .gating` the
  counterexample lift confirms no counterexample to the query of `Observe`, which stays unknown,
  and confirms the failure of `Unrelated`.
* A polymorphic function `poly` with an axiom of its own is encoded as one copy per type, each
  with its copy of the axiom. The query of `pulseOne` reaches the copy at `int` but not the copy
  at `One`, whose omitted axiom implies `pulse == 1`, so it is unknown. The query of `usesOne`
  reaches `pulse` through the axiom of the copy at `One`, and omits that of the copy at `int`,
  which mentions `pulse`, so it is unknown too.

A recursive function with a body and no `@[cases]` parameter gets no per-constructor axioms, so
the encoder declares it uninterpreted unless recursive functions are emitted as `define-fun-rec`
(`VerifyOptions.recursiveFnsAsDefineFunRec`), and a model may give it values its body rules out
(`undefinedRecursiveFunctions`). A query that reaches such a function and has a model keeps its
answer when Core confirms the model (`VCResult.modelGenuine`); otherwise, when each such function
it reaches terminates (`Program.definedRecFns`), it is asked again with the recursive definitions
emitted as `define-fun-rec` (`VCResult.reaskWithRecDefs`), which decides it.

* The assertion `a` of `undefPgm` reaches `f`: the second query proves it, under every CEL
  mode, and with `define-fun-rec` it holds. The assertion `realFail` fails at `x = 0`: the
  second query refutes it with `celMode` off. Under `celMode := .gating` the failures of
  `undefPgm` are unknown because the termination of `f` is not proved in the run
  (`recTerminationDemotion`). With `define-fun-rec` as an option, the solver answers
  `realFail` unknown. The well-formedness lemma of the body of `g`,
  `g_body_calls_Int.SafeDiv_0`, states the division safe for every function in place of `f`
  (`Lemma.forallAbstractingCalls`), so its query reads no definition of `f` in any mode, and the
  lemma, false for the function returning `-1`, fails.
* An assertion that reads nothing of `f` keeps its failure.
* A recursive function with a `@[cases]` parameter is defined by its per-constructor axioms, so a
  false assertion about it fails.
* In `liftPgm` the first models of `a1` and `a2` give `f` a value its body rules out, and the
  second query refutes them with models of its own, which the counterexample lift replays: under
  `celMode := .gating` and under `.advisory` with SARIF output the lift ends in a failure (it
  then is not reported confirmed, since `f`'s termination is not proved in the run).
* In `budgetPgm` the second queries of `ix0` and `ix1` answer `sat` but leave the
  non-terminating `keeper` uninterpreted, so their answers are not taken; being decided, they do
  not count toward `factRecheckMaxUndecided`, and the second queries of `e0` to `e2` are still
  asked and refute them.
* In `mutualPgm` the queries of `m0` to `m15` reach both members of the block of `isEven` and
  `isOdd`, which would need `define-funs-rec`: the encoder refuses them, so they are not asked
  again, stay unknown and take no second-query slot. The second queries of `e0` to `e2` are
  still asked and refute them.
* In `blocksPgm` sixty-five blocks of two mutually recursive functions each have a failing
  check the encoder refuses; they stay unknown, and the second query of `ev`, after them, proves
  it, with one worker and with four.
* An own axiom of `keeper` that mentions no function, `forall a, b : T :: a == b` in `sortPgm` or
  `false` in `falsePgm`, may change any query, so the checks that hold as program axioms are
  unknown, not failing, when the axiom is `keeper`'s and their queries omit it. One over built-in
  types alone with a quantifier, `forall y : int :: y + 0 == y` in `builtinPgm`, is taken to
  hold, so the failing `plainFail` stays failing.
* A recursive `keeper` with an axiom of its own gets no per-constructor axioms, with or without
  `@[cases]`, so its queries are marked: `recBody` of `recOwnPgm` is unknown, and the second
  query proves `lenNil` of `casesOwnPgm`.
* The encoder refuses only functions that call each other, not every two members of a block:
  in `indepBlockPgm` (`p`, `q`, neither calling anything), `gSoloPgm` (`g` calls `h`, `h` calls
  nothing) and `gPolyPgm` (the same, polymorphic, reached at `int` and at `bool`) the second
  query decides the checks as when the functions are declared apart (`indepSepPgm`,
  `gPlainPgm`).
* Under `stopOnFirstError` the sequential, incremental and parallel back ends give the same
  verdicts: the second query is asked only for functions whose body calls no member of their
  block, since which termination checks a stopped run asks depends on the back end, and never
  for a result that stops the run, which the back end chose the stop on. So `a1` of `liftPgm`
  and `badCtrl` of `stopPgm` stay unknown, and the run stops at them, on each back end. Only
  that result is left out: in `stopLaterPgm` the run stops at `b`, and a parallel run, which
  checks `e` and `v` too, decides them by the second query as a run without the flag does. In
  `stopValidPgm`, `a` holds (the second query proves it without `stopOnFirstError`), but with
  it `a` stays unknown on each back end and the run stops at it. A parallel run still checks
  the goals its workers took (`b`, `c`).
* The VC check of a second query's model evaluates the program's functions by their bodies, as
  for a first query's: under `celMode := .gating` the model of `g0` in `gPlainPgm`, where `g`
  calls the plain function `h`, is checked, and `g0` is unknown only because the run proves no
  termination of `g`. -/

meta section

namespace Strata.UnencodedFunctionAxiomsTest

def placedPgm : StrataDDM.Program :=
#strata
program Core;
const pulse : bool;
const keeper : bool;
axiom [k]: pulse;
procedure Observe() {
  assert [signal]: pulse;
};
procedure Uses() {
  assume [kept]: keeper;
  assert [signalWithKeeper]: pulse;
};
#end

/-- `placedPgm` with `keeper` a recursive function. -/
def placedRecPgm : StrataDDM.Program :=
#strata
program Core;
const pulse : bool;
rec function keeper(n : int) : bool decreases n
{ if int.le(n, 0) then true else keeper(int.sub(n, 1)) };
axiom [k]: pulse;
procedure Observe() {
  assert [signal]: pulse;
};
procedure Uses(x : int) {
  assume [kept]: keeper(x);
  assert [signalWithKeeper]: pulse;
};
#end

/-- `placedPgm` with checks whose queries read nothing the axiom `k` mentions. -/
def unrelatedPgm : StrataDDM.Program :=
#strata
program Core;
const pulse : bool;
const keeper : bool;
axiom [k]: pulse;
procedure Observe() {
  assert [signal]: pulse;
};
procedure Unrelated(x : int) {
  assert [unrelatedFail]: int.gt(x, 0);
};
procedure Decided() {
  assert [decidedFalse]: false;
};
procedure Reach(x : int) {
  cover [reachCover]: int.gt(x, 0);
};
#end

/-- Two recursive functions without `@[cases]`, `f` and `g`, and checks reaching `f`, one of them
    through the body of `g`. -/
def undefPgm : StrataDDM.Program :=
#strata
program Core;
rec function f (x : int) : int decreases 0 { 0 }
function g (x : int) : int decreases 1 { int.safeDiv(1, int.add(f(x), 1)) };
procedure p(x : int) {
  assert [a]: f(x) == 0;
};
procedure q(x : int) {
  assert [unrelated]: int.gt(x, 0);
};
procedure r(x : int) {
  assert [realFail]: int.gt(int.add(f(x), x), 0);
};
#end

/-- A polymorphic function `poly` whose own axiom is `kAx`'s body (moved there by `ownPolyAxiom`),
    instantiated at `int` and at the one-element type `One`: only the copy at `One` implies
    `pulse == 1`, and the query of `pulseOne` reaches only the copy at `int`. -/
def polyPgm : StrataDDM.Program :=
#strata
program Core;
datatype One { one() };
const pulse : int;
function poly<a>(x : a) : bool;
function kAx<a>(x : a) : bool { (forall y : a :: forall z : a :: y == z) ==> pulse == 1 }
procedure O(x : int) {
  assume [p]: poly(x);
  assert [pulseOne]: pulse == 1;
};
procedure U(o : One) {
  assert [usesOne]: poly(o);
};
#end

/-- A recursive function with a `@[cases]` parameter and an assertion about it that fails. -/
def casesPgm : StrataDDM.Program :=
#strata
program Core;
datatype IntList { Nil(), Cons(hd: int, tl: IntList) };
rec function len (@[cases] xs : IntList) : int
{ if IntList..isNil(xs) then 0 else int.add(1, len(IntList..tl(xs))) };
procedure P(x : int) {
  assert [two]: len(Cons(x, Cons(x, Nil()))) == 3;
};
#end

/-- `keeper`, whose termination fails, gets the axiom `k` (moved there by `ownAxiom`), and the
    check `bad` reaches `keeper` and the terminating `f`. Its query has a model, since `f` is
    uninterpreted, and the second query defines `f` by its body but must leave `keeper`
    uninterpreted: under `keeper`'s body `!keeper(n)` there is no model, and `bad` would pass. -/
def keeperPgm : StrataDDM.Program :=
#strata
program Core;
const pulse : bool;
rec function keeper(n : int) : bool decreases n { !keeper(n) };
axiom [k]: pulse;
rec function f (x : int) : int decreases 0 { 0 };
procedure P(x : int) {
  assume [rk]: keeper(x) || !keeper(x);
  assert [bad]: f(x) == 0 && x != 5;
};
#end

/-- A recursive function `f` without `@[cases]` whose body calls nothing, and failing assertions
    whose first models give `f(x)` a value other than `0`. -/
def liftPgm : StrataDDM.Program :=
#strata
program Core;
rec function f (x : int) : int decreases 0 { 0 };
procedure P(x : int) {
  assert [a1]: f(x) == 0 && x != 1;
  assert [a2]: f(x) == 0 && x != 2;
};
#end

/-- `keeperPgm` with two failing assertions `ix0`, `ix1` before three, `e0` to `e2`, that reach `f`
    only. The second queries of `ix0` and `ix1` leave `keeper` uninterpreted, so their `sat`
    answers are not taken. -/
def budgetPgm : StrataDDM.Program :=
#strata
program Core;
const pulse : bool;
rec function keeper(n : int) : bool decreases n { !keeper(n) };
axiom [k]: pulse;
rec function f (x : int) : int decreases 0 { 0 };
procedure P(x : int) {
  assert [ix0]: (keeper(x) || !keeper(x)) && f(x) == 0 && x != 100;
  assert [ix1]: (keeper(x) || !keeper(x)) && f(x) == 0 && x != 101;
  assert [e0]: f(x) == 0 && x != 0;
  assert [e1]: f(x) == 0 && x != 1;
  assert [e2]: f(x) == 0 && x != 2;
};
#end

/-- A block of two mutually recursive functions, `isEven` and `isOdd`, and two failing
    assertions `m0` to `m15` reaching both, before three, `e0` to `e2`, that reach `f` only. -/
def mutualPgm : StrataDDM.Program :=
#strata
program Core;
rec function isEven (n : int) : bool decreases n
{ if int.le(n, 0) then true else isOdd(int.sub(n, 1)) }
function isOdd (n : int) : bool decreases n
{ if int.le(n, 0) then false else isEven(int.sub(n, 1)) };
rec function f (x : int) : int decreases 0 { 0 };
procedure P(x : int) {
  assert [m0]: isEven(x) != isOdd(x) && x != 100;
  assert [m1]: isEven(x) != isOdd(x) && x != 101;
  assert [m2]: isEven(x) != isOdd(x) && x != 102;
  assert [m3]: isEven(x) != isOdd(x) && x != 103;
  assert [m4]: isEven(x) != isOdd(x) && x != 104;
  assert [m5]: isEven(x) != isOdd(x) && x != 105;
  assert [m6]: isEven(x) != isOdd(x) && x != 106;
  assert [m7]: isEven(x) != isOdd(x) && x != 107;
  assert [m8]: isEven(x) != isOdd(x) && x != 108;
  assert [m9]: isEven(x) != isOdd(x) && x != 109;
  assert [m10]: isEven(x) != isOdd(x) && x != 110;
  assert [m11]: isEven(x) != isOdd(x) && x != 111;
  assert [m12]: isEven(x) != isOdd(x) && x != 112;
  assert [m13]: isEven(x) != isOdd(x) && x != 113;
  assert [m14]: isEven(x) != isOdd(x) && x != 114;
  assert [m15]: isEven(x) != isOdd(x) && x != 115;
  assert [e0]: f(x) == 0 && x != 0;
  assert [e1]: f(x) == 0 && x != 1;
  assert [e2]: f(x) == 0 && x != 2;
};
#end

/-- An own axiom that mentions no function: every two values of the type `T` are equal (moved to
    `keeper` by `ownAxiom`). -/
def sortPgm : StrataDDM.Program :=
#strata
program Core;
type T;
const keeper : bool;
axiom [k]: forall a : T :: forall b : T :: a == b;
procedure P(a : T, b : T) {
  assert [sortEq]: a == b;
};
#end

/-- An own axiom `false` (moved to `keeper` by `ownAxiom`). -/
def falsePgm : StrataDDM.Program :=
#strata
program Core;
const keeper : bool;
axiom [k]: false;
procedure P(x : int) {
  assert [vacuous]: int.gt(x, 0);
};
#end

/-- An own axiom over built-in types alone, which holds (moved to `keeper` by `ownAxiom`), and a
    check `plainFail` that fails. -/
def builtinPgm : StrataDDM.Program :=
#strata
program Core;
const keeper : bool;
axiom [k]: forall y : int :: int.add(y, 0) == y;
procedure P(x : int) {
  assert [plainFail]: int.gt(x, 0);
};
#end

/-- A recursive function `keeper` without `@[cases]` (given the axiom `k` by `ownAxiom`), true at
    `n <= 0`, and a check `recBody` that holds. -/
def recOwnPgm : StrataDDM.Program :=
#strata
program Core;
const pulse : bool;
rec function keeper (n : int) : bool decreases n
{ if int.le(n, 0) then true else keeper(int.sub(n, 1)) };
axiom [k]: pulse;
procedure P(x : int) {
  assume [neg]: int.le(x, 0);
  assert [recBody]: keeper(x);
};
#end

/-- A recursive function `keeper` with a `@[cases]` parameter (given the axiom `k` by `ownAxiom`,
    so no per-constructor axioms are generated for it) and a check `lenNil` that holds. -/
def casesOwnPgm : StrataDDM.Program :=
#strata
program Core;
datatype IntList { Nil(), Cons(hd: int, tl: IntList) };
const pulse : bool;
rec function keeper (@[cases] xs : IntList) : int
{ if IntList..isNil(xs) then 0 else int.add(1, keeper(IntList..tl(xs))) };
axiom [k]: pulse;
procedure P(x : int) {
  assert [lenNil]: keeper(Nil()) == 0;
};
#end

set_option maxRecDepth 100000 in
/-- Sixty-five blocks of two mutually recursive functions, each with a failing check reaching
    both, before a check `ev` over `f` that holds. -/
def blocksPgm : StrataDDM.Program :=
#strata
program Core;
rec function ev0 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od0(int.sub(n, 1)) }
function od0 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev0(int.sub(n, 1)) };
rec function ev1 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od1(int.sub(n, 1)) }
function od1 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev1(int.sub(n, 1)) };
rec function ev2 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od2(int.sub(n, 1)) }
function od2 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev2(int.sub(n, 1)) };
rec function ev3 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od3(int.sub(n, 1)) }
function od3 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev3(int.sub(n, 1)) };
rec function ev4 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od4(int.sub(n, 1)) }
function od4 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev4(int.sub(n, 1)) };
rec function ev5 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od5(int.sub(n, 1)) }
function od5 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev5(int.sub(n, 1)) };
rec function ev6 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od6(int.sub(n, 1)) }
function od6 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev6(int.sub(n, 1)) };
rec function ev7 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od7(int.sub(n, 1)) }
function od7 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev7(int.sub(n, 1)) };
rec function ev8 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od8(int.sub(n, 1)) }
function od8 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev8(int.sub(n, 1)) };
rec function ev9 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od9(int.sub(n, 1)) }
function od9 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev9(int.sub(n, 1)) };
rec function ev10 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od10(int.sub(n, 1)) }
function od10 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev10(int.sub(n, 1)) };
rec function ev11 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od11(int.sub(n, 1)) }
function od11 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev11(int.sub(n, 1)) };
rec function ev12 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od12(int.sub(n, 1)) }
function od12 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev12(int.sub(n, 1)) };
rec function ev13 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od13(int.sub(n, 1)) }
function od13 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev13(int.sub(n, 1)) };
rec function ev14 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od14(int.sub(n, 1)) }
function od14 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev14(int.sub(n, 1)) };
rec function ev15 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od15(int.sub(n, 1)) }
function od15 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev15(int.sub(n, 1)) };
rec function ev16 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od16(int.sub(n, 1)) }
function od16 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev16(int.sub(n, 1)) };
rec function ev17 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od17(int.sub(n, 1)) }
function od17 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev17(int.sub(n, 1)) };
rec function ev18 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od18(int.sub(n, 1)) }
function od18 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev18(int.sub(n, 1)) };
rec function ev19 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od19(int.sub(n, 1)) }
function od19 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev19(int.sub(n, 1)) };
rec function ev20 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od20(int.sub(n, 1)) }
function od20 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev20(int.sub(n, 1)) };
rec function ev21 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od21(int.sub(n, 1)) }
function od21 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev21(int.sub(n, 1)) };
rec function ev22 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od22(int.sub(n, 1)) }
function od22 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev22(int.sub(n, 1)) };
rec function ev23 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od23(int.sub(n, 1)) }
function od23 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev23(int.sub(n, 1)) };
rec function ev24 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od24(int.sub(n, 1)) }
function od24 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev24(int.sub(n, 1)) };
rec function ev25 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od25(int.sub(n, 1)) }
function od25 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev25(int.sub(n, 1)) };
rec function ev26 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od26(int.sub(n, 1)) }
function od26 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev26(int.sub(n, 1)) };
rec function ev27 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od27(int.sub(n, 1)) }
function od27 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev27(int.sub(n, 1)) };
rec function ev28 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od28(int.sub(n, 1)) }
function od28 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev28(int.sub(n, 1)) };
rec function ev29 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od29(int.sub(n, 1)) }
function od29 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev29(int.sub(n, 1)) };
rec function ev30 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od30(int.sub(n, 1)) }
function od30 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev30(int.sub(n, 1)) };
rec function ev31 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od31(int.sub(n, 1)) }
function od31 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev31(int.sub(n, 1)) };
rec function ev32 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od32(int.sub(n, 1)) }
function od32 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev32(int.sub(n, 1)) };
rec function ev33 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od33(int.sub(n, 1)) }
function od33 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev33(int.sub(n, 1)) };
rec function ev34 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od34(int.sub(n, 1)) }
function od34 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev34(int.sub(n, 1)) };
rec function ev35 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od35(int.sub(n, 1)) }
function od35 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev35(int.sub(n, 1)) };
rec function ev36 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od36(int.sub(n, 1)) }
function od36 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev36(int.sub(n, 1)) };
rec function ev37 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od37(int.sub(n, 1)) }
function od37 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev37(int.sub(n, 1)) };
rec function ev38 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od38(int.sub(n, 1)) }
function od38 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev38(int.sub(n, 1)) };
rec function ev39 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od39(int.sub(n, 1)) }
function od39 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev39(int.sub(n, 1)) };
rec function ev40 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od40(int.sub(n, 1)) }
function od40 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev40(int.sub(n, 1)) };
rec function ev41 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od41(int.sub(n, 1)) }
function od41 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev41(int.sub(n, 1)) };
rec function ev42 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od42(int.sub(n, 1)) }
function od42 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev42(int.sub(n, 1)) };
rec function ev43 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od43(int.sub(n, 1)) }
function od43 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev43(int.sub(n, 1)) };
rec function ev44 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od44(int.sub(n, 1)) }
function od44 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev44(int.sub(n, 1)) };
rec function ev45 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od45(int.sub(n, 1)) }
function od45 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev45(int.sub(n, 1)) };
rec function ev46 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od46(int.sub(n, 1)) }
function od46 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev46(int.sub(n, 1)) };
rec function ev47 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od47(int.sub(n, 1)) }
function od47 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev47(int.sub(n, 1)) };
rec function ev48 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od48(int.sub(n, 1)) }
function od48 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev48(int.sub(n, 1)) };
rec function ev49 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od49(int.sub(n, 1)) }
function od49 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev49(int.sub(n, 1)) };
rec function ev50 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od50(int.sub(n, 1)) }
function od50 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev50(int.sub(n, 1)) };
rec function ev51 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od51(int.sub(n, 1)) }
function od51 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev51(int.sub(n, 1)) };
rec function ev52 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od52(int.sub(n, 1)) }
function od52 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev52(int.sub(n, 1)) };
rec function ev53 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od53(int.sub(n, 1)) }
function od53 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev53(int.sub(n, 1)) };
rec function ev54 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od54(int.sub(n, 1)) }
function od54 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev54(int.sub(n, 1)) };
rec function ev55 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od55(int.sub(n, 1)) }
function od55 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev55(int.sub(n, 1)) };
rec function ev56 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od56(int.sub(n, 1)) }
function od56 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev56(int.sub(n, 1)) };
rec function ev57 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od57(int.sub(n, 1)) }
function od57 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev57(int.sub(n, 1)) };
rec function ev58 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od58(int.sub(n, 1)) }
function od58 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev58(int.sub(n, 1)) };
rec function ev59 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od59(int.sub(n, 1)) }
function od59 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev59(int.sub(n, 1)) };
rec function ev60 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od60(int.sub(n, 1)) }
function od60 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev60(int.sub(n, 1)) };
rec function ev61 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od61(int.sub(n, 1)) }
function od61 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev61(int.sub(n, 1)) };
rec function ev62 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od62(int.sub(n, 1)) }
function od62 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev62(int.sub(n, 1)) };
rec function ev63 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od63(int.sub(n, 1)) }
function od63 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev63(int.sub(n, 1)) };
rec function ev64 (n : int) : bool decreases n
{ if int.le(n, 0) then true else od64(int.sub(n, 1)) }
function od64 (n : int) : bool decreases n
{ if int.le(n, 0) then false else ev64(int.sub(n, 1)) };
rec function f (x : int) : int decreases 0 { 0 };
procedure P(x : int) {
  assert [b0]: ev0(x) != od0(x) && x != 100;
  assert [b1]: ev1(x) != od1(x) && x != 101;
  assert [b2]: ev2(x) != od2(x) && x != 102;
  assert [b3]: ev3(x) != od3(x) && x != 103;
  assert [b4]: ev4(x) != od4(x) && x != 104;
  assert [b5]: ev5(x) != od5(x) && x != 105;
  assert [b6]: ev6(x) != od6(x) && x != 106;
  assert [b7]: ev7(x) != od7(x) && x != 107;
  assert [b8]: ev8(x) != od8(x) && x != 108;
  assert [b9]: ev9(x) != od9(x) && x != 109;
  assert [b10]: ev10(x) != od10(x) && x != 110;
  assert [b11]: ev11(x) != od11(x) && x != 111;
  assert [b12]: ev12(x) != od12(x) && x != 112;
  assert [b13]: ev13(x) != od13(x) && x != 113;
  assert [b14]: ev14(x) != od14(x) && x != 114;
  assert [b15]: ev15(x) != od15(x) && x != 115;
  assert [b16]: ev16(x) != od16(x) && x != 116;
  assert [b17]: ev17(x) != od17(x) && x != 117;
  assert [b18]: ev18(x) != od18(x) && x != 118;
  assert [b19]: ev19(x) != od19(x) && x != 119;
  assert [b20]: ev20(x) != od20(x) && x != 120;
  assert [b21]: ev21(x) != od21(x) && x != 121;
  assert [b22]: ev22(x) != od22(x) && x != 122;
  assert [b23]: ev23(x) != od23(x) && x != 123;
  assert [b24]: ev24(x) != od24(x) && x != 124;
  assert [b25]: ev25(x) != od25(x) && x != 125;
  assert [b26]: ev26(x) != od26(x) && x != 126;
  assert [b27]: ev27(x) != od27(x) && x != 127;
  assert [b28]: ev28(x) != od28(x) && x != 128;
  assert [b29]: ev29(x) != od29(x) && x != 129;
  assert [b30]: ev30(x) != od30(x) && x != 130;
  assert [b31]: ev31(x) != od31(x) && x != 131;
  assert [b32]: ev32(x) != od32(x) && x != 132;
  assert [b33]: ev33(x) != od33(x) && x != 133;
  assert [b34]: ev34(x) != od34(x) && x != 134;
  assert [b35]: ev35(x) != od35(x) && x != 135;
  assert [b36]: ev36(x) != od36(x) && x != 136;
  assert [b37]: ev37(x) != od37(x) && x != 137;
  assert [b38]: ev38(x) != od38(x) && x != 138;
  assert [b39]: ev39(x) != od39(x) && x != 139;
  assert [b40]: ev40(x) != od40(x) && x != 140;
  assert [b41]: ev41(x) != od41(x) && x != 141;
  assert [b42]: ev42(x) != od42(x) && x != 142;
  assert [b43]: ev43(x) != od43(x) && x != 143;
  assert [b44]: ev44(x) != od44(x) && x != 144;
  assert [b45]: ev45(x) != od45(x) && x != 145;
  assert [b46]: ev46(x) != od46(x) && x != 146;
  assert [b47]: ev47(x) != od47(x) && x != 147;
  assert [b48]: ev48(x) != od48(x) && x != 148;
  assert [b49]: ev49(x) != od49(x) && x != 149;
  assert [b50]: ev50(x) != od50(x) && x != 150;
  assert [b51]: ev51(x) != od51(x) && x != 151;
  assert [b52]: ev52(x) != od52(x) && x != 152;
  assert [b53]: ev53(x) != od53(x) && x != 153;
  assert [b54]: ev54(x) != od54(x) && x != 154;
  assert [b55]: ev55(x) != od55(x) && x != 155;
  assert [b56]: ev56(x) != od56(x) && x != 156;
  assert [b57]: ev57(x) != od57(x) && x != 157;
  assert [b58]: ev58(x) != od58(x) && x != 158;
  assert [b59]: ev59(x) != od59(x) && x != 159;
  assert [b60]: ev60(x) != od60(x) && x != 160;
  assert [b61]: ev61(x) != od61(x) && x != 161;
  assert [b62]: ev62(x) != od62(x) && x != 162;
  assert [b63]: ev63(x) != od63(x) && x != 163;
  assert [b64]: ev64(x) != od64(x) && x != 164;
  assert [ev]: f(x) == 0;
};
#end

/-- A `rec` block of `p` and `q`, neither of which calls anything, a check `pqv` that holds and a
    failing assertion `pq0`, both reaching `p` and `q`. -/
def indepBlockPgm : StrataDDM.Program :=
#strata
program Core;
rec function p (n : int) : int decreases 0 { 0 }
function q (n : int) : int decreases 0 { 0 };
procedure P(x : int) {
  assert [pqv]: p(x) == q(x);
  assert [pq0]: p(x) == q(x) && x != 0;
};
#end

/-- `indepBlockPgm` with `p` and `q` declared as two `rec` functions. -/
def indepSepPgm : StrataDDM.Program :=
#strata
program Core;
rec function p (n : int) : int decreases 0 { 0 };
rec function q (n : int) : int decreases 0 { 0 };
procedure P(x : int) {
  assert [pqv]: p(x) == q(x);
  assert [pq0]: p(x) == q(x) && x != 0;
};
#end

/-- A `rec` block of `g`, which calls `h`, and `h`, which calls nothing, a failing assertion `g0`
    and a check `gv` that holds, both reaching `g` and `h`. -/
def gSoloPgm : StrataDDM.Program :=
#strata
program Core;
rec function g (n : int) : int decreases n
{ if int.le(n, 0) then 0 else h(int.sub(n, 1)) }
function h (n : int) : int decreases n { 0 };
procedure P(x : int) {
  assert [g0]: g(x) == 0 && x != 100;
  assert [gv]: g(x) == 0;
};
#end

/-- `gSoloPgm` with `h` a function of its own, declared before `g`. -/
def gPlainPgm : StrataDDM.Program :=
#strata
program Core;
function h (n : int) : int { 0 }
rec function g (n : int) : int decreases n
{ if int.le(n, 0) then 0 else h(int.sub(n, 1)) };
procedure P(x : int) {
  assert [g0]: g(x) == 0 && x != 100;
  assert [gv]: g(x) == 0;
};
#end

/-- `gSoloPgm` with `g` and `h` polymorphic, and checks reaching both at `int` and at `bool`. -/
def gPolyPgm : StrataDDM.Program :=
#strata
program Core;
rec function g<a> (y : a, n : int) : int decreases n
{ if int.le(n, 0) then 0 else h(y, int.sub(n, 1)) }
function h<a> (y : a, n : int) : int decreases n { 0 };
procedure P(x : int, b : bool) {
  assert [g0]: int.add(g(x, x), g(b, x)) == 0 && x != 100;
  assert [gv]: int.add(g(x, x), g(b, x)) == 0;
};
#end

/-- A failing assertion `b` that reads nothing of `f`, then a failing assertion `e` and a check
    `v` that holds, whose first models give `f` a value its body rules out. -/
def stopLaterPgm : StrataDDM.Program :=
#strata
program Core;
rec function f (x : int) : int decreases 0 { 0 };
procedure P(x : int) {
  assert [b]: int.gt(x, 0);
  assert [e]: f(x) == 0 && x != 5;
  assert [v]: f(x) == 0;
};
#end

/-- A check `a` that holds but whose first model gives `f` a value its body rules out, before
    two failing assertions. -/
def stopValidPgm : StrataDDM.Program :=
#strata
program Core;
rec function f (x : int) : int decreases 0 { 0 };
procedure P(x : int) {
  assert [a]: f(x) == 0;
  assert [b]: int.gt(x, 0);
  assert [c]: x != 3;
};
#end

/-- A terminating recursive function `f` and a failing assertion `badCtrl` that reaches it. -/
def stopPgm : StrataDDM.Program :=
#strata
program Core;
rec function f (x : int) : int decreases x
{ if int.le(x, 0) then 0 else f(int.sub(x, 1)) };
procedure P(x : int) {
  assert [badCtrl]: f(x) == 0 && x != 5;
  assert [after]: int.gt(x, 0);
};
#end

/-- `placedPgm` with a function named like a copy of `keeper` at `int`, which the check
    `signalForged` assumes. -/
def forgedAxPgm : StrataDDM.Program :=
#strata
program Core;
const pulse : bool;
const keeper : bool;
function |$__mono#keeper#int|(x : int) : bool;
axiom [k]: pulse;
procedure Observe(x : int) {
  assume [forged]: |$__mono#keeper#int|(x);
  assert [signalForged]: pulse;
};
#end

/-- `keeperPgm` with `keeper` named like a copy of the terminating `f` at `int`. -/
def forgedDefPgm : StrataDDM.Program :=
#strata
program Core;
rec function |$__mono#f#int|(n : int) : bool decreases n { !|$__mono#f#int|(n) };
rec function f (x : int) : int decreases 0 { 0 };
procedure P(x : int) {
  assume [rk]: |$__mono#f#int|(x) || !|$__mono#f#int|(x);
  assert [bad]: f(x) == 0 && x != 5;
};
#end

/-- `src`, type checked, with the body of `kAx` made an axiom of `poly` itself, and `kAx`
    dropped. -/
private def ownPolyAxiom (src : StrataDDM.Program) : IO _root_.Core.Program := do
  let .ok p := _root_.Core.typeCheck .quiet (_root_.Core.TestUtil.translate src)
    | throw (IO.userError "type checking failed")
  let some ax := p.decls.findSome? fun (d : _root_.Core.Decl) => match d with
      | .func f _ => if f.name.name == "kAx" then f.body else none
      | _ => none
    | throw (IO.userError "no kAx")
  return { decls := p.decls.filterMap fun (d : _root_.Core.Decl) => match d with
    | .func f md =>
      if f.name.name == "kAx" then none
      else some (.func (if f.name.name == "poly" then { f with axioms := [ax] } else f) md)
    | d => some d }

/-- The verdicts of `p`'s obligations under `options`, one per line, each with whether its lift
    confirms a failure when `lifted`. -/
private def verdicts (p : _root_.Core.Program)
    (options := _root_.Core.VerifyOptions.quiet) (lifted := false) (dropped := false) :
    IO Unit := do
  match ← (Strata.Core.verifyProgram p options).toBaseIO with
  | .ok rs => for r in rs do
    IO.println s!"{r.obligation.label} {r.formatOutcome}\
      {if lifted then s!" liftConfirmsFail={r.liftConfirmsFail}" else ""}\
      {if dropped then s!" prunedSat={r.isPrunedSat}" else ""}"
  | .error e => IO.println s!"error: {e}"

/-- For each of `labels`, its verdict in the run of `p` under `options`, and whether the
    counterexample lift ends in a failure (`BackLinkOutcome.isFail`). -/
private def lifts (p : _root_.Core.Program) (options : _root_.Core.VerifyOptions)
    (labels : List String) : IO Unit := do
  match ← (Strata.Core.verifyProgram p options).toBaseIO with
  | .ok rs => for r in rs do
    if labels.contains r.obligation.label then
      let fails := match r.reconstruction with
        | .reconstructed o => o.isFail
        | .reconstructedCFG o => o.isFail
        | .pending _ => false
      IO.println s!"{r.obligation.label} {r.formatOutcome} liftFails={fails}"
  | .error e => IO.println s!"error: {e}"

/-- The verdicts of `labels` in the runs of `p` under `options` with `stopOnFirstError` on the
    sequential, incremental and parallel back ends, one line each, with the goals the
    not-checked results name as the one the run stopped after (not for a parallel run, whose
    not-checked goals depend on timing). -/
private def stopPaths (p : _root_.Core.Program) (options : _root_.Core.VerifyOptions)
    (labels : List String) : IO Unit := do
  let o := { options with stopOnFirstError := true }
  for (name, o) in [("sequential", o), ("incremental", { o with incremental := true }),
      ("parallel", { o with parallelWorkers := 4 })] do
    match ← (Strata.Core.verifyProgram p o).toBaseIO with
    | .ok rs =>
      let after := (rs.toList.filterMap fun (r : _root_.Core.VCResult) => r.notChecked.bind
        fun why => (why.dropPrefix? "the run stopped after ").map (·.toString)).eraseDups
      let stop := if name == "parallel" then "" else s!" stopped after {after}"
      IO.println s!"{name}:{stop} {rs.toList.filterMap fun r =>
        if labels.contains r.obligation.label then some s!"{r.obligation.label} {r.formatOutcome}"
        else none}"
    | .error e => IO.println s!"error: {e}"

/-- `src`, type checked, with its axiom `k` made an axiom of `keeper` itself. -/
private def ownAxiom (src : StrataDDM.Program) : IO _root_.Core.Program := do
  let .ok p := _root_.Core.typeCheck .quiet (_root_.Core.TestUtil.translate src)
    | throw (IO.userError "type checking failed")
  let some ax := p.decls.findSome? fun (d : _root_.Core.Decl) => match d with
      | .ax a _ => some a.e
      | _ => none
    | throw (IO.userError "no axiom")
  return { decls := p.decls.filterMap fun (d : _root_.Core.Decl) => match d with
    | .ax _ _ => none
    | .func f md =>
      some (.func (if f.name.name == "keeper" then { f with axioms := [ax] } else f) md)
    | .recFuncBlock fs md => some (.recFuncBlock (fs.map fun f =>
        if f.name.name == "keeper" then { f with axioms := [ax] } else f) md)
    | d => some d }

/--
info: a program axiom:
signal ✅ pass
signalWithKeeper ✅ pass
an axiom of keeper:
signal ❓ unknown
signalWithKeeper ✅ pass
an axiom of keeper, the only member of a rec block:
keeper_terminates_0 ✅ pass
keeper_terminates_1 ✅ pass
signal ❓ unknown
signalWithKeeper ✅ pass
an axiom mentioning no function, a program axiom, then an axiom of keeper:
sortEq ✅ pass
sortEq ❓ unknown
the axiom false, a program axiom, then an axiom of keeper:
vacuous ✅ pass
vacuous ❓ unknown
an axiom over built-in types alone that holds, a program axiom, then an axiom of keeper:
plainFail ❌ fail
plainFail ❌ fail
a recursive keeper without @[cases], a program axiom, then an axiom of keeper:
keeper_terminates_0 ✅ pass
keeper_terminates_1 ✅ pass
recBody ❓ unknown
keeper_terminates_0 ✅ pass
keeper_terminates_1 ✅ pass
recBody ❓ unknown
a recursive keeper with @[cases], a program axiom, then an axiom of keeper:
keeper_terminates_0 ✅ pass
keeper_body_calls_IntList..tl_0 ✅ pass
lenNil ✅ pass
keeper_terminates_0 ✅ pass
keeper_body_calls_IntList..tl_0 ✅ pass
lenNil ✅ pass
checks reading nothing of an axiom of keeper:


Obligation decidedFalse: failed!

Result obtained during evaluation.
signal ❓ unknown
unrelatedFail ❌ fail
decidedFalse ❌ fail
reachCover ✅ pass
the same, with celMode := .gating:


Obligation decidedFalse: failed!

Result obtained during evaluation.
signal ❓ unknown (counterexample not confirmed: the query leaves out axioms of a function, which the replay does not read) liftConfirmsFail=false
unrelatedFail ❌ fail liftConfirmsFail=true
decidedFalse ❌ fail liftConfirmsFail=true
reachCover ✅ pass liftConfirmsFail=true
-/
#guard_msgs in
#eval show IO Unit from do
  IO.println "a program axiom:"
  verdicts (_root_.Core.TestUtil.translate placedPgm)
  IO.println "an axiom of keeper:"
  verdicts (← ownAxiom placedPgm)
  IO.println "an axiom of keeper, the only member of a rec block:"
  verdicts (← ownAxiom placedRecPgm)
  IO.println "an axiom mentioning no function, a program axiom, then an axiom of keeper:"
  verdicts (_root_.Core.TestUtil.translate sortPgm)
  verdicts (← ownAxiom sortPgm)
  IO.println "the axiom false, a program axiom, then an axiom of keeper:"
  verdicts (_root_.Core.TestUtil.translate falsePgm)
  verdicts (← ownAxiom falsePgm)
  IO.println "an axiom over built-in types alone that holds, a program axiom, then an axiom of keeper:"
  verdicts (_root_.Core.TestUtil.translate builtinPgm)
  verdicts (← ownAxiom builtinPgm)
  IO.println "a recursive keeper without @[cases], a program axiom, then an axiom of keeper:"
  verdicts (_root_.Core.TestUtil.translate recOwnPgm)
  verdicts (← ownAxiom recOwnPgm)
  IO.println "a recursive keeper with @[cases], a program axiom, then an axiom of keeper:"
  verdicts (_root_.Core.TestUtil.translate casesOwnPgm)
  verdicts (← ownAxiom casesOwnPgm)
  IO.println "checks reading nothing of an axiom of keeper:"
  verdicts (← ownAxiom unrelatedPgm)
  IO.println "the same, with celMode := .gating:"
  verdicts (← ownAxiom unrelatedPgm) { _root_.Core.VerifyOptions.quiet with celMode := .gating } (lifted := true)

/--
info: recursive functions without @[cases]:
g_terminates_0 ✅ pass
g_terminates_1 ✅ pass
g_body_calls_Int.SafeDiv_0 ❌ fail
a ✅ pass
unrelated ❌ fail
realFail ❌ fail
the same, with celMode := .gating:
g_terminates_0 ✅ pass
g_terminates_1 ✅ pass
g_body_calls_Int.SafeDiv_0 ❓ unknown (counterexample not confirmed)
a ✅ pass
unrelated ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)
realFail ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)
the same, with define-fun-rec:
g_terminates_0 ✅ pass
g_terminates_1 ✅ pass
g_body_calls_Int.SafeDiv_0 ❌ fail
a ✅ pass
unrelated ❌ fail
realFail ❓ unknown
a recursive function with a @[cases] parameter:


Obligation two: failed!

Result obtained during evaluation.
len_terminates_0 ✅ pass
len_body_calls_IntList..tl_0 ✅ pass
two ❌ fail
a polymorphic function with an axiom of its own:
pulseOne ❓ unknown prunedSat=true
usesOne ❓ unknown prunedSat=true
a non-terminating recursive function with an axiom of its own:
keeper_terminates_0 ❌ fail
keeper_terminates_1 ❌ fail
bad ❓ unknown
the same, with celMode := .gating:
keeper_terminates_0 ❌ fail
keeper_terminates_1 ❌ fail
bad ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval show IO Unit from do
  let q := _root_.Core.VerifyOptions.quiet
  IO.println "recursive functions without @[cases]:"
  verdicts (_root_.Core.TestUtil.translate undefPgm)
  IO.println "the same, with celMode := .gating:"
  verdicts (_root_.Core.TestUtil.translate undefPgm) { q with celMode := .gating }
  IO.println "the same, with define-fun-rec:"
  verdicts (_root_.Core.TestUtil.translate undefPgm) { q with recursiveFnsAsDefineFunRec := true }
  IO.println "a recursive function with a @[cases] parameter:"
  verdicts (_root_.Core.TestUtil.translate casesPgm)
  IO.println "a polymorphic function with an axiom of its own:"
  verdicts (← ownPolyAxiom polyPgm) (dropped := true)
  IO.println "a non-terminating recursive function with an axiom of its own:"
  verdicts (← ownAxiom keeperPgm)
  IO.println "the same, with celMode := .gating:"
  verdicts (← ownAxiom keeperPgm) { q with celMode := .gating }

/--
info: a second query's model, lifted, with celMode := .gating:
a1 ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run) liftFails=true
a2 ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run) liftFails=true
the same, with celMode := .advisory and SARIF output:
a1 ❌ fail liftFails=true
a2 ❌ fail liftFails=true
second queries whose sat is not taken, before three that decide:
keeper_terminates_0 ❌ fail
keeper_terminates_1 ❌ fail
ix0 ❓ unknown
ix1 ❓ unknown
e0 ❌ fail
e1 ❌ fail
e2 ❌ fail
stopOnFirstError, a function whose body calls nothing:
sequential: stopped after [a1] [a1 ❓ unknown]
incremental: stopped after [a1] [a1 ❓ unknown]
parallel: [a1 ❓ unknown]
a block of mutually recursive functions, before three that decide:
isEven_terminates_0 ✅ pass
isEven_terminates_1 ✅ pass
isOdd_terminates_0 ✅ pass
isOdd_terminates_1 ✅ pass
m0 ❓ unknown
m1 ❓ unknown
m2 ❓ unknown
m3 ❓ unknown
m4 ❓ unknown
m5 ❓ unknown
m6 ❓ unknown
m7 ❓ unknown
m8 ❓ unknown
m9 ❓ unknown
m10 ❓ unknown
m11 ❓ unknown
m12 ❓ unknown
m13 ❓ unknown
m14 ❓ unknown
m15 ❓ unknown
e0 ❌ fail
e1 ❌ fail
e2 ❌ fail
sixty-five refused blocks before a check that holds, then with 4 workers:
65 checks b0 to b64: [❓ unknown]
ev ✅ pass
65 checks b0 to b64: [❓ unknown]
ev ✅ pass
a rec block of p and q, neither calling anything:
pqv ✅ pass
pq0 ❌ fail
the same, declared apart:
pqv ✅ pass
pq0 ❌ fail
a rec block whose member g calls h and h calls nothing:
g_terminates_0 ✅ pass
g_terminates_1 ✅ pass
g0 ❌ fail
gv ✅ pass
the same, with h declared apart:
g0 ❌ fail
gv ✅ pass
the same, with celMode := .gating:
g0 ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)
gv ✅ pass
the block of g and h, polymorphic, reached at int and at bool:
g_terminates_0 ✅ pass
g_terminates_1 ✅ pass
g0 ❌ fail
gv ✅ pass
a stop before results that the second query decides, without stopOnFirstError:
b ❌ fail
e ❌ fail
v ✅ pass
the same, with stopOnFirstError:
sequential: stopped after [b] [b ❌ fail, e ❓ not checked: the run stopped after b, v ❓ not checked: the run stopped after b]
incremental: stopped after [b] [b ❌ fail, e ❓ not checked: the run stopped after b, v ❓ not checked: the run stopped after b]
parallel: [b ❌ fail, e ❌ fail, v ✅ pass]
the same, with celMode := .gating:
sequential: stopped after [b] [b ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run), e ❓ not checked: the run stopped after b, v ❓ not checked: the run stopped after b]
incremental: stopped after [b] [b ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run), e ❓ not checked: the run stopped after b, v ❓ not checked: the run stopped after b]
parallel: [b ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run), e ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run), v ✅ pass]
a check that holds, without stopOnFirstError:
a ✅ pass
b ❌ fail
c ❌ fail
the same, with stopOnFirstError:
sequential: stopped after [a] [a ❓ unknown, b ❓ not checked: the run stopped after a, c ❓ not checked: the run stopped after a]
incremental: stopped after [a] [a ❓ unknown, b ❓ not checked: the run stopped after a, c ❓ not checked: the run stopped after a]
parallel: [a ❓ unknown, b ❌ fail, c ❌ fail]
the same, with celMode := .gating:
sequential: stopped after [a] [a ❓ unknown (counterexample not confirmed), b ❓ not checked: the run stopped after a, c ❓ not checked: the run stopped after a]
incremental: stopped after [a] [a ❓ unknown (counterexample not confirmed), b ❓ not checked: the run stopped after a, c ❓ not checked: the run stopped after a]
parallel: [a ❓ unknown (counterexample not confirmed), b ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run), c ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
stopOnFirstError, a terminating recursive function:
sequential: stopped after [badCtrl] [badCtrl ❓ unknown]
incremental: stopped after [badCtrl] [badCtrl ❓ unknown]
parallel: [badCtrl ❓ unknown]
the same, with celMode := .gating:
sequential: stopped after [badCtrl] [badCtrl ❓ unknown (counterexample not confirmed)]
incremental: stopped after [badCtrl] [badCtrl ❓ unknown (counterexample not confirmed)]
parallel: [badCtrl ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval show IO Unit from do
  let q := _root_.Core.VerifyOptions.quiet
  IO.println "a second query's model, lifted, with celMode := .gating:"
  lifts (_root_.Core.TestUtil.translate liftPgm) { q with celMode := .gating } ["a1", "a2"]
  IO.println "the same, with celMode := .advisory and SARIF output:"
  lifts (_root_.Core.TestUtil.translate liftPgm) { q with celMode := .advisory, outputSarif := true }
    ["a1", "a2"]
  IO.println "second queries whose sat is not taken, before three that decide:"
  verdicts (← ownAxiom budgetPgm)
  IO.println "stopOnFirstError, a function whose body calls nothing:"
  stopPaths (_root_.Core.TestUtil.translate liftPgm) q ["a1"]
  IO.println "a block of mutually recursive functions, before three that decide:"
  verdicts (_root_.Core.TestUtil.translate mutualPgm)
  IO.println "sixty-five refused blocks before a check that holds, then with 4 workers:"
  for o in [q, { q with parallelWorkers := 4 }] do
    match ← (Strata.Core.verifyProgram (_root_.Core.TestUtil.translate blocksPgm) o).toBaseIO with
    | .ok rs =>
      let bs := rs.toList.filter fun r => (r.obligation.label.drop 1).all Char.isDigit &&
        r.obligation.label.startsWith "b"
      IO.println s!"{bs.length} checks b0 to b64: {(bs.map (·.formatOutcome)).eraseDups}"
      for r in rs do if r.obligation.label == "ev" then IO.println s!"ev {r.formatOutcome}"
    | .error e => IO.println s!"error: {e}"
  IO.println "a rec block of p and q, neither calling anything:"
  verdicts (_root_.Core.TestUtil.translate indepBlockPgm)
  IO.println "the same, declared apart:"
  verdicts (_root_.Core.TestUtil.translate indepSepPgm)
  IO.println "a rec block whose member g calls h and h calls nothing:"
  verdicts (_root_.Core.TestUtil.translate gSoloPgm)
  IO.println "the same, with h declared apart:"
  verdicts (_root_.Core.TestUtil.translate gPlainPgm)
  IO.println "the same, with celMode := .gating:"
  verdicts (_root_.Core.TestUtil.translate gPlainPgm) { q with celMode := .gating }
  IO.println "the block of g and h, polymorphic, reached at int and at bool:"
  verdicts (_root_.Core.TestUtil.translate gPolyPgm)
  IO.println "a stop before results that the second query decides, without stopOnFirstError:"
  verdicts (_root_.Core.TestUtil.translate stopLaterPgm)
  IO.println "the same, with stopOnFirstError:"
  stopPaths (_root_.Core.TestUtil.translate stopLaterPgm) q ["b", "e", "v"]
  IO.println "the same, with celMode := .gating:"
  stopPaths (_root_.Core.TestUtil.translate stopLaterPgm) { q with celMode := .gating }
    ["b", "e", "v"]
  IO.println "a check that holds, without stopOnFirstError:"
  verdicts (_root_.Core.TestUtil.translate stopValidPgm)
  IO.println "the same, with stopOnFirstError:"
  stopPaths (_root_.Core.TestUtil.translate stopValidPgm) q ["a", "b", "c"]
  IO.println "the same, with celMode := .gating:"
  stopPaths (_root_.Core.TestUtil.translate stopValidPgm) { q with celMode := .gating }
    ["a", "b", "c"]
  IO.println "stopOnFirstError, a terminating recursive function:"
  stopPaths (_root_.Core.TestUtil.translate stopPgm) q ["badCtrl"]
  IO.println "the same, with celMode := .gating:"
  stopPaths (_root_.Core.TestUtil.translate stopPgm) { q with celMode := .gating } ["badCtrl"]

/--
info: a function named like a copy of keeper, keeper's axiom a program axiom, then an axiom of keeper:
signalForged ✅ pass
signalForged ❓ unknown
a non-terminating recursive function named like a copy of the terminating f:
$__mono#f#int_terminates_0 ❌ fail
$__mono#f#int_terminates_1 ❌ fail
bad ❓ unknown
the same, with celMode := .gating:
$__mono#f#int_terminates_0 ❌ fail
$__mono#f#int_terminates_1 ❌ fail
bad ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval show IO Unit from do
  let q := _root_.Core.VerifyOptions.quiet
  IO.println "a function named like a copy of keeper, keeper's axiom a program axiom, then an axiom of keeper:"
  verdicts (_root_.Core.TestUtil.translate forgedAxPgm)
  verdicts (← ownAxiom forgedAxPgm)
  IO.println "a non-terminating recursive function named like a copy of the terminating f:"
  verdicts (_root_.Core.TestUtil.translate forgedDefPgm)
  IO.println "the same, with celMode := .gating:"
  verdicts (_root_.Core.TestUtil.translate forgedDefPgm) { q with celMode := .gating }

end Strata.UnencodedFunctionAxiomsTest
