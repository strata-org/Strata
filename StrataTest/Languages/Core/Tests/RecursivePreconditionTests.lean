/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.EqualitySimplification
import StrataDDM.Integration.Lean.HashCommands

meta section

/-!
# Recursive functions with preconditions

A recursive function's definition holds only where its preconditions hold: when
`precondElim` strips the preconditions `pre` of a recursive function `f`, `f`'s body becomes
`if pre(x̄) then body else f$unguarded(x̄)`, with `f$unguarded` a fresh function without a
body. Its per-constructor axioms and its `define-fun-rec` definition are derived from that
body. Termination is checked under the preconditions only, so an unguarded definition of a
function whose precondition is `false` and whose body is `f(l) + 1` would be inconsistent
and make every query that keeps its axioms valid.

Each program runs under `--vcgen wp` (the default, whose axioms the `declObligations` phase
builds), under `--vcgen wp` with `recursiveFnsAsDefineFunRec`, and under `--vcgen symbolic` and
`--vcgen symexec:per-path`, whose axioms symbolic evaluation and the path explorer build.

The termination check does not justify a use of a function of a recursive block in a
precondition of a member `f` of the block, so each such use gets the lemma
`f_terminates_unapplied_<k>`, whose formula is `false`: it fails in every run of a program
that has one, and the other results below are those that the preconditions give.
-/

namespace Strata.RecursivePreconditionTest

open StrataDDM (Program)

/-- `bad2` does not terminate, but its precondition is `false`, so its termination
    obligation and the well-formedness check of its call in `g` hold. `f` runs `g` from
    any `x`, so its postcondition `x == 7` does not hold. `f_goal` is ❓ rather than ❌:
    the solver finds the model `x = 0`, but `f`'s query replaces the call of `g` by `g`'s
    contract, so a model of it need not be a run of `f`, and without counterexample
    lifting (`--cel-mode gating`, under which `f_goal` is ❌) it is reported unknown. A
    change from ❓ to ❌ is fine; ✅ is the bug these tests catch. -/
def unsatPrePgm : Program :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function bad2(@[cases] l : L) : int
  requires [bad2_pre]: false;
{ int.add(bad2(l), 1) };

procedure g(z : int, out r : int) spec {
  free ensures [g_post]: r == (if int.lt(z, z) then bad2(Nil()) else 0);
} { r := 0; };

procedure f(x : int) spec { ensures [f_goal]: x == 7; } { var y : int; call g(x, out y); };
#end

/--
info:
Obligation: bad2_terminates_0
Property: assert
Result: ✅ pass

Obligation: bad2_body_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: g_post_g_post_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_g_post_2_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: f_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify unsatPrePgm (options := Core.VerifyOptions.quiet)

/--
info:
Obligation: bad2_terminates_0
Property: assert
Result: ✅ pass

Obligation: bad2_body_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: g_post_g_post_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_g_post_2_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: f_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify unsatPrePgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/--
info:
Obligation: bad2_terminates_0
Property: assert
Result: ✅ pass

Obligation: bad2_body_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: g_post_g_post_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_g_post_2_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: f_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify unsatPrePgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/--
info:
Obligation: bad2_terminates_0
Property: assert
Result: ✅ pass

Obligation: bad2_body_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: g_post_g_post_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_g_post_2_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: f_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify unsatPrePgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

/-- `g` does not terminate outside its precondition `isZero(n)`, and every lemma about it
    holds. `vacPre` (`x < x`) and `unrelatedPre` (`false`) are false. -/
def hiddenBodyPgm : Program :=
#strata
program Core;

datatype MyNat { Zero(), Succ(pred: MyNat) };

rec function g (@[cases] n : MyNat) : int
  requires MyNat..isZero(n);
{ if MyNat..isZero(n) then 0 else int.add(g(n), 1) };

procedure P(m : MyNat) spec { requires MyNat..isZero(m); }
{ assert [vacPre]: int.lt(g(m), g(m)); };
procedure Unrelated(z : int) { assert [unrelatedPre]: false; };
#end

/-- info:

Obligation unrelatedPre: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_g_0
Property: assert
Result: ✅ pass

Obligation: assert_vacPre_calls_g_0
Property: assert
Result: ✅ pass

Obligation: assert_vacPre_calls_g_1
Property: assert
Result: ✅ pass

Obligation: vacPre
Property: assert
Result: ❓ unknown

Obligation: unrelatedPre
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify hiddenBodyPgm (options := Core.VerifyOptions.quiet)

/-- info:

Obligation unrelatedPre: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_g_0
Property: assert
Result: ✅ pass

Obligation: assert_vacPre_calls_g_0
Property: assert
Result: ✅ pass

Obligation: assert_vacPre_calls_g_1
Property: assert
Result: ✅ pass

Obligation: vacPre
Property: assert
Result: ❓ unknown

Obligation: unrelatedPre
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify hiddenBodyPgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/-- info:

Obligation unrelatedPre: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_g_0
Property: assert
Result: ✅ pass

Obligation: assert_vacPre_calls_g_0
Property: assert
Result: ✅ pass

Obligation: assert_vacPre_calls_g_1
Property: assert
Result: ✅ pass

Obligation: vacPre
Property: assert
Result: ❓ unknown

Obligation: unrelatedPre
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify hiddenBodyPgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:

Obligation unrelatedPre: failed!

Result obtained during evaluation.
---
info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_g_0
Property: assert
Result: ✅ pass

Obligation: assert_vacPre_calls_g_0
Property: assert
Result: ✅ pass

Obligation: assert_vacPre_calls_g_1
Property: assert
Result: ✅ pass

Obligation: vacPre
Property: assert
Result: ❓ unknown

Obligation: unrelatedPre
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify hiddenBodyPgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

/-- `sumFrom(l, k)` adds `k` to the sum of `l`; its precondition `0 <= k` is satisfiable
    and every call of it satisfies it. -/
def satPrePgm : Program :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function sumFrom(@[cases] l : L, k : int) : int
  requires [sumFrom_pre]: int.le(0, k);
{ if L..isNil(l) then k else int.add(L..hd(l), sumFrom(L..tl(l), k)) };

procedure P(a : int, b : int) spec {
  ensures [P_sum]: sumFrom(Cons(a, Cons(b, Nil())), 0) == int.add(a, b);
} { };
#end

/-- info:
Obligation: sumFrom_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_L..tl_1
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_sumFrom_2
Property: assert
Result: ✅ pass

Obligation: P_post_P_sum_calls_sumFrom_0
Property: assert
Result: ✅ pass

Obligation: P_sum
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify satPrePgm (options := Core.VerifyOptions.quiet)

/-- info:
Obligation: sumFrom_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_L..tl_1
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_sumFrom_2
Property: assert
Result: ✅ pass

Obligation: P_post_P_sum_calls_sumFrom_0
Property: assert
Result: ✅ pass

Obligation: P_sum
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify satPrePgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/-- info:
Obligation: sumFrom_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_L..tl_1
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_sumFrom_2
Property: assert
Result: ✅ pass

Obligation: P_post_P_sum_calls_sumFrom_0
Property: assert
Result: ✅ pass

Obligation: P_sum
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify satPrePgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:
Obligation: sumFrom_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_L..tl_1
Property: assert
Result: ✅ pass

Obligation: sumFrom_body_calls_sumFrom_2
Property: assert
Result: ✅ pass

Obligation: P_post_P_sum_calls_sumFrom_0
Property: assert
Result: ✅ pass

Obligation: P_sum
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify satPrePgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

/-- In the block of `f` and `g`, only `f` has a precondition, `false`, and only `f` is
    guarded. Unguarded, `f`'s definition `f(l) = f(l) + g(l)` would be inconsistent at `Nil()`,
    where `g` is `1`. `g` calls `f` outside its precondition, which its well-formedness check
    reports. `p`'s postcondition `x == 7` does not hold. -/
def mutualPgm : Program :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function f(@[cases] l : L) : int
  requires [f_pre]: false;
{ int.add(f(l), g(l)) }
function g(@[cases] l : L) : int
{ if L..isNil(l) then 1 else f(L..tl(l)) };

procedure q(z : int, out r : int) spec {
  free ensures [q_post]: r == (if int.lt(z, z) then g(Cons(1, Nil())) else 0);
} { r := 0; };

procedure p(x : int) spec { ensures [mut_goal]: x == 7; } { var y : int; call q(x, out y); };
#end

/--
info:
Obligation: f_terminates_0
Property: assert
Result: ✅ pass

Obligation: f_terminates_1
Property: assert
Result: ✅ pass

Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: f_body_calls_f_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_f_1
Property: assert
Result: ❌ fail

Obligation: mut_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify mutualPgm (options := Core.VerifyOptions.quiet)

/--
info:
Obligation: f_terminates_0
Property: assert
Result: ✅ pass

Obligation: f_terminates_1
Property: assert
Result: ✅ pass

Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: f_body_calls_f_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_f_1
Property: assert
Result: ❌ fail

Obligation: mut_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify mutualPgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/--
info:
Obligation: f_terminates_0
Property: assert
Result: ✅ pass

Obligation: f_terminates_1
Property: assert
Result: ✅ pass

Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: f_body_calls_f_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_f_1
Property: assert
Result: ❌ fail

Obligation: mut_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify mutualPgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:
Obligation: f_terminates_0
Property: assert
Result: ✅ pass

Obligation: f_terminates_1
Property: assert
Result: ✅ pass

Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: f_body_calls_f_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_f_1
Property: assert
Result: ❌ fail

Obligation: mut_goal
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify mutualPgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

/-- The polymorphic `pf<a>`, whose precondition is `false`, is called at `MyList int` and at
    `MyList bool`; monomorphization instantiates `pf$unguarded` at each instance with `pf`.
    `p`'s postcondition `x == 7` does not hold. -/
def polyPgm : Program :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd : a, tl : MyList a) };

rec function pf<a>(@[cases] l : MyList a) : int
  requires [pf_pre]: false;
{ int.add(pf(l), 1) };

procedure q(z : int, out r : int) spec {
  free ensures [q_post]: r == (if int.lt(z, z)
    then int.add(pf(Cons(1, Nil())), pf(Cons(true, Nil()))) else 0);
} { r := 0; };

procedure p(x : int) spec { ensures [poly_goal]: x == 7; } { var y : int; call q(x, out y); };
#end

/--
info:
Obligation: pf_terminates_0
Property: assert
Result: ✅ pass

Obligation: pf_body_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: q_post_q_post_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: q_post_q_post_calls_pf_1
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_q_post_2_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_q_post_2_calls_pf_1
Property: assert
Result: ✅ pass

Obligation: poly_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify polyPgm (options := Core.VerifyOptions.quiet)

/--
info:
Obligation: pf_terminates_0
Property: assert
Result: ✅ pass

Obligation: pf_body_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: q_post_q_post_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: q_post_q_post_calls_pf_1
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_q_post_2_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_q_post_2_calls_pf_1
Property: assert
Result: ✅ pass

Obligation: poly_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify polyPgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/--
info:
Obligation: pf_terminates_0
Property: assert
Result: ✅ pass

Obligation: pf_body_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: q_post_q_post_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: q_post_q_post_calls_pf_1
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_q_post_2_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_q_post_2_calls_pf_1
Property: assert
Result: ✅ pass

Obligation: poly_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify polyPgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/--
info:
Obligation: pf_terminates_0
Property: assert
Result: ✅ pass

Obligation: pf_body_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: q_post_q_post_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: q_post_q_post_calls_pf_1
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_q_post_2_calls_pf_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_q_post_2_calls_pf_1
Property: assert
Result: ✅ pass

Obligation: poly_goal
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify polyPgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })


/-- `f`'s precondition `f(l) == 0` calls `f` at its own argument; it is ill-formed, so
    `f_precond_calls_f_0` and `f_terminates_unapplied_0` fail, `f_terminates_0` is unknown,
    and `P_false` is false.
    Evaluating the guard `f(l) == 0` at each unfolding of `f` would unfold `f` again and
    double the term each time, so the guard is `PrecondElim.lazyGuard`'s, which the partial
    evaluator does not unfold, and each run below finishes in seconds. -/
def selfPrePgm : Program :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function f(@[cases] l : L) : int
  requires [f_pre]: f(l) == 0;
{ int.add(f(l), 1) };

procedure P() spec { ensures [P_false]: false; } { };
#end

/-- `headOr` and `sumK` have preconditions that call `len`, a function of their block, and
    every call of them satisfies them. `len` unfolds only at smaller arguments, so the guards
    are the plain preconditions, which the partial evaluator computes on constructor
    arguments: `P_head`, `P_sum` and `S_head` pass, and the false `C_false` fails. The uses of
    `len` in the preconditions are outside what the termination check justifies, so
    `headOr_terminates_unapplied_0`, `sumK_terminates_unapplied_0` and
    `sumK_terminates_unapplied_1` fail. -/
def blockCallPrePgm : Program :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function len(@[cases] l : L) : int
{ if L..isNil(l) then 0 else int.add(1, len(L..tl(l))) }
function headOr(@[cases] l : L, d : int) : int
  requires [headOr_pre]: int.le(0, len(l));
{ if L..isNil(l) then d else L..hd(l) }
function sumK(@[cases] l : L, k : int) : int
  requires [sumK_pre]: int.le(len(l), int.add(len(l), k));
{ if L..isNil(l) then k else int.add(L..hd(l), sumK(L..tl(l), k)) };

procedure P(a : int, b : int) spec {
  ensures [P_head]: headOr(Cons(a, Nil()), 0) == a;
  ensures [P_sum]: sumK(Cons(a, Cons(b, Nil())), 0) == int.add(a, b);
} { };

procedure S(l : L) spec {
  requires [S_pre]: int.le(0, len(l));
  ensures [S_head]: headOr(Cons(5, l), 0) == 5;
} { };

procedure C() spec { } { assert [C_false]: sumK(Cons(1, Nil()), 0) == 2; };
#end

/-- info:

Obligation f_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation P_false: failed!

Result obtained during evaluation.
---
info:
Obligation: f_terminates_0
Property: assert
Result: ❓ unknown

Obligation: f_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_f_0
Property: assert
Result: ❌ fail

Obligation: f_body_calls_f_0
Property: assert
Result: ✅ pass

Obligation: P_false
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify selfPrePgm (options := Core.VerifyOptions.quiet)

/-- info:

Obligation f_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation P_false: failed!

Result obtained during evaluation.
---
info:
Obligation: f_terminates_0
Property: assert
Result: ❓ unknown

Obligation: f_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_f_0
Property: assert
Result: ❌ fail

Obligation: f_body_calls_f_0
Property: assert
Result: ✅ pass

Obligation: P_false
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify selfPrePgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/-- info:

Obligation f_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation P_false: failed!

Result obtained during evaluation.
---
info:
Obligation: f_terminates_0
Property: assert
Result: ❓ unknown

Obligation: f_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_f_0
Property: assert
Result: ❌ fail

Obligation: f_body_calls_f_0
Property: assert
Result: ✅ pass

Obligation: P_false
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify selfPrePgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:

Obligation f_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation P_false: failed!

Result obtained during evaluation.
---
info:
Obligation: f_terminates_0
Property: assert
Result: ❓ unknown

Obligation: f_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_f_0
Property: assert
Result: ❌ fail

Obligation: f_body_calls_f_0
Property: assert
Result: ✅ pass

Obligation: P_false
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify selfPrePgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

/-- info:

Obligation headOr_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_1: failed!

Result obtained during evaluation.


Obligation C_false: failed!

Result obtained during evaluation.
---
info:
Obligation: len_terminates_0
Property: assert
Result: ✅ pass

Obligation: headOr_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumK_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_unapplied_1
Property: assert
Result: ❌ fail

Obligation: len_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: headOr_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..tl_1
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_sumK_2
Property: assert
Result: ✅ pass

Obligation: P_post_P_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: P_post_P_sum_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: P_head
Property: assert
Result: ✅ pass

Obligation: P_sum
Property: assert
Result: ✅ pass

Obligation: S_post_S_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: S_head
Property: assert
Result: ✅ pass

Obligation: assert_C_false_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: C_false
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify blockCallPrePgm (options := Core.VerifyOptions.quiet)

/-- info:

Obligation headOr_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_1: failed!

Result obtained during evaluation.


Obligation C_false: failed!

Result obtained during evaluation.
---
info:
Obligation: len_terminates_0
Property: assert
Result: ✅ pass

Obligation: headOr_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumK_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_unapplied_1
Property: assert
Result: ❌ fail

Obligation: len_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: headOr_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..tl_1
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_sumK_2
Property: assert
Result: ✅ pass

Obligation: P_post_P_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: P_post_P_sum_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: P_head
Property: assert
Result: ✅ pass

Obligation: P_sum
Property: assert
Result: ✅ pass

Obligation: S_post_S_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: S_head
Property: assert
Result: ✅ pass

Obligation: assert_C_false_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: C_false
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify blockCallPrePgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/-- info:

Obligation headOr_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_1: failed!

Result obtained during evaluation.


Obligation C_false: failed!

Result obtained during evaluation.
---
info:
Obligation: len_terminates_0
Property: assert
Result: ✅ pass

Obligation: headOr_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumK_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_unapplied_1
Property: assert
Result: ❌ fail

Obligation: len_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: headOr_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..tl_1
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_sumK_2
Property: assert
Result: ✅ pass

Obligation: P_post_P_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: P_post_P_sum_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: P_head
Property: assert
Result: ✅ pass

Obligation: P_sum
Property: assert
Result: ✅ pass

Obligation: S_post_S_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: S_head
Property: assert
Result: ✅ pass

Obligation: assert_C_false_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: C_false
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify blockCallPrePgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:

Obligation headOr_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_1: failed!

Result obtained during evaluation.


Obligation C_false: failed!

Result obtained during evaluation.
---
info:
Obligation: len_terminates_0
Property: assert
Result: ✅ pass

Obligation: headOr_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumK_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_unapplied_1
Property: assert
Result: ❌ fail

Obligation: len_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: headOr_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..tl_1
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_sumK_2
Property: assert
Result: ✅ pass

Obligation: P_post_P_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: P_post_P_sum_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: S_post_S_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: P_head
Property: assert
Result: ✅ pass

Obligation: P_sum
Property: assert
Result: ✅ pass

Obligation: S_head
Property: assert
Result: ✅ pass

Obligation: assert_C_false_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: C_false
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify blockCallPrePgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

/-- info:

Obligation headOr_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_1: failed!

Result obtained during evaluation.
---
info:
Obligation: len_terminates_0
Property: assert
Result: ✅ pass

Obligation: headOr_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumK_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_unapplied_1
Property: assert
Result: ❌ fail

Obligation: len_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: headOr_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..tl_1
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_sumK_2
Property: assert
Result: ✅ pass

Obligation: P_post_P_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: P_post_P_sum_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: P_head
Property: assert
Result: ✅ pass

Obligation: P_sum
Property: assert
Result: ✅ pass

Obligation: S_post_S_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: S_head
Property: assert
Result: ✅ pass

Obligation: assert_C_false_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: C_false
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify blockCallPrePgm (options := { Core.VerifyOptions.quiet with vcgen := .uwp })

/-- info:

Obligation headOr_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumK_terminates_unapplied_1: failed!

Result obtained during evaluation.
---
info:
Obligation: len_terminates_0
Property: assert
Result: ✅ pass

Obligation: headOr_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumK_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: sumK_terminates_unapplied_1
Property: assert
Result: ❌ fail

Obligation: len_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: headOr_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..hd_0
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_L..tl_1
Property: assert
Result: ✅ pass

Obligation: sumK_body_calls_sumK_2
Property: assert
Result: ✅ pass

Obligation: P_post_P_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: P_post_P_sum_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: P_head
Property: assert
Result: ✅ pass

Obligation: P_sum
Property: assert
Result: ✅ pass

Obligation: S_post_S_head_calls_headOr_0
Property: assert
Result: ✅ pass

Obligation: S_head
Property: assert
Result: ✅ pass

Obligation: assert_C_false_calls_sumK_0
Property: assert
Result: ✅ pass

Obligation: C_false
Property: assert
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify blockCallPrePgm (options := { Core.VerifyOptions.quiet with vcgen := .usp })

/-- `selfPrePgm`'s `f` with a goal that calls it at a constructor. `f(Nil())` is
    unspecified, so `q_goal` and the check of its call are unknown, and
    `f_terminates_unapplied_0` fails as in `selfPrePgm`. `equalitySimplification`
    evaluates the goal in rounds and drops quantifiers whose variable is unused, but keeps
    `f`'s `PrecondElim.lazyGuard`, so the run below with that phase added after `simplify`
    finishes in seconds. -/
def selfPreGoalPgm : Program :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function f(@[cases] l : L) : int
  requires [f_pre]: f(l) == 0;
{ int.add(f(l), 1) };

procedure Q() { assert [q_goal]: f(Nil()) == 0; };
#end

/-- Verify `p` with `equalitySimplification` added after `simplify` in the default order,
    and print each obligation's result. -/
private def verifyWithEqualitySimplification (p : Program) : IO Unit := do
  let options := Core.VerifyOptions.quiet
  let base := Core.corePipelinePhases options
  let phases ← IO.ofExcept <| (Strata.Core.splicePhasesAfter "simplify"
    [Strata.Core.passEqualitySimplification] base)
  let .ok vp := Strata.Core.validatePipeline phases | throw (IO.userError "invalid pipeline")
  let parsed := (TransM.run Inhabited.default (translateProgram p)).fst
  match ← (Strata.Core.verifyProgram parsed options (pipeline := some vp)).toBaseIO with
  | .ok results => IO.println (Std.format results)
  | .error e => IO.println s!"error: {e}"

/-- info:

Obligation f_terminates_unapplied_0: failed!

Result obtained during evaluation.

Obligation: f_terminates_0
Property: assert
Result: ❓ unknown

Obligation: f_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_f_0
Property: assert
Result: ❌ fail

Obligation: f_body_calls_f_0
Property: assert
Result: ✅ pass

Obligation: assert_q_goal_calls_f_0
Property: assert
Result: ❓ unknown

Obligation: q_goal
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval verifyWithEqualitySimplification selfPreGoalPgm

/-- `a` and `b` have no `@[cases]` parameter, so the partial evaluator unfolds their calls
    on values only. `a`'s precondition calls `b` at `0`, and `b`'s body calls `a` at
    `n - 1`, which shrinks and so ends the chain back to `a` (`PrecondElim.guardUnfoldsItself`),
    so the guard is the plain precondition, which the evaluator
    decides at `a(4)`: `Q_a` passes, and likewise `Q_sum` for `sumTo` and `z`.
    `b_body_calls_a_0` and `z_body_calls_sumTo_0` fail because a call's check abstracts the
    functions of the block, so `0 <= b(0)` and `0 <= z(0)` are not known there. The
    precondition calls of `b` and `z` are outside what the termination check justifies, so
    `a_terminates_unapplied_0` and `sumTo_terminates_unapplied_0` fail. -/
def intMeasurePgm : Program :=
#strata
program Core;

rec function a(n : int) : int
  requires [a_pre]: int.le(0, n) && int.le(0, b(0));
  decreases n
{ if n == 0 then 0 else int.add(1, b(int.sub(n, 1))) }
function b(n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else a(int.sub(n, 1)) };

rec function sumTo(n : int) : int
  requires [sumTo_pre]: int.le(0, n) && int.le(0, z(0));
  decreases n
{ if n == 0 then 0 else int.add(n, sumTo(int.sub(n, 1))) }
function z(n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else sumTo(int.sub(n, 1)) };

procedure Q() spec {
  ensures [Q_a]: a(4) == 2;
  ensures [Q_sum]: sumTo(4) == 10;
} { };
#end

/-- `c`'s precondition calls `c` at its own parameter, so its guard is
    `PrecondElim.lazyGuard`'s and each run finishes in seconds. `c(4)` is unspecified, since
    `c`'s precondition does not determine it, so `Q_c` and the check of its call are not
    proved; their queries read no definition of `c`, which the encoder declares uninterpreted
    (`undefinedRecursiveFunctions`), so they are unknown. `c_terminates_unapplied_0` fails, for
    the call of `c` in its precondition. -/
def intSelfPrePgm : Program :=
#strata
program Core;

rec function c(n : int) : int
  requires [c_pre]: c(n) == 0;
  decreases n
{ if int.le(n, 0) then 0 else c(int.sub(n, 1)) };

procedure Q() spec { ensures [Q_c]: c(4) == 0; } { };
#end

/-- info:

Obligation a_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumTo_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: a_terminates_0
Property: assert
Result: ✅ pass

Obligation: a_terminates_1
Property: assert
Result: ✅ pass

Obligation: a_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: b_terminates_0
Property: assert
Result: ✅ pass

Obligation: b_terminates_1
Property: assert
Result: ✅ pass

Obligation: b_body_calls_a_0
Property: assert
Result: ❌ fail

Obligation: sumTo_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumTo_terminates_1
Property: assert
Result: ✅ pass

Obligation: sumTo_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: z_terminates_0
Property: assert
Result: ✅ pass

Obligation: z_terminates_1
Property: assert
Result: ✅ pass

Obligation: sumTo_body_calls_sumTo_0
Property: assert
Result: ✅ pass

Obligation: z_body_calls_sumTo_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_a_calls_a_0
Property: assert
Result: ✅ pass

Obligation: Q_post_Q_sum_calls_sumTo_0
Property: assert
Result: ✅ pass

Obligation: Q_a
Property: assert
Result: ✅ pass

Obligation: Q_sum
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify intMeasurePgm (options := Core.VerifyOptions.quiet)

/-- info:

Obligation a_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumTo_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: a_terminates_0
Property: assert
Result: ✅ pass

Obligation: a_terminates_1
Property: assert
Result: ✅ pass

Obligation: a_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: b_terminates_0
Property: assert
Result: ✅ pass

Obligation: b_terminates_1
Property: assert
Result: ✅ pass

Obligation: b_body_calls_a_0
Property: assert
Result: ❌ fail

Obligation: sumTo_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumTo_terminates_1
Property: assert
Result: ✅ pass

Obligation: sumTo_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: z_terminates_0
Property: assert
Result: ✅ pass

Obligation: z_terminates_1
Property: assert
Result: ✅ pass

Obligation: sumTo_body_calls_sumTo_0
Property: assert
Result: ✅ pass

Obligation: z_body_calls_sumTo_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_a_calls_a_0
Property: assert
Result: ✅ pass

Obligation: Q_post_Q_sum_calls_sumTo_0
Property: assert
Result: ✅ pass

Obligation: Q_a
Property: assert
Result: ✅ pass

Obligation: Q_sum
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify intMeasurePgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:

Obligation a_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation sumTo_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: a_terminates_0
Property: assert
Result: ✅ pass

Obligation: a_terminates_1
Property: assert
Result: ✅ pass

Obligation: a_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: b_terminates_0
Property: assert
Result: ✅ pass

Obligation: b_terminates_1
Property: assert
Result: ✅ pass

Obligation: b_body_calls_a_0
Property: assert
Result: ❌ fail

Obligation: sumTo_terminates_0
Property: assert
Result: ✅ pass

Obligation: sumTo_terminates_1
Property: assert
Result: ✅ pass

Obligation: sumTo_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: z_terminates_0
Property: assert
Result: ✅ pass

Obligation: z_terminates_1
Property: assert
Result: ✅ pass

Obligation: sumTo_body_calls_sumTo_0
Property: assert
Result: ✅ pass

Obligation: z_body_calls_sumTo_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_a_calls_a_0
Property: assert
Result: ✅ pass

Obligation: Q_post_Q_sum_calls_sumTo_0
Property: assert
Result: ✅ pass

Obligation: Q_a
Property: assert
Result: ✅ pass

Obligation: Q_sum
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify intMeasurePgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

/-- info:

Obligation c_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: c_terminates_0
Property: assert
Result: ✅ pass

Obligation: c_terminates_1
Property: assert
Result: ✅ pass

Obligation: c_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: c_precond_calls_c_0
Property: assert
Result: ❌ fail

Obligation: c_body_calls_c_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_c_calls_c_0
Property: assert
Result: ❓ unknown

Obligation: Q_c
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify intSelfPrePgm (options := Core.VerifyOptions.quiet)

/-- info:

Obligation c_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: c_terminates_0
Property: assert
Result: ✅ pass

Obligation: c_terminates_1
Property: assert
Result: ✅ pass

Obligation: c_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: c_precond_calls_c_0
Property: assert
Result: ❌ fail

Obligation: c_body_calls_c_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_c_calls_c_0
Property: assert
Result: ❓ unknown

Obligation: Q_c
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify intSelfPrePgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:

Obligation c_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: c_terminates_0
Property: assert
Result: ✅ pass

Obligation: c_terminates_1
Property: assert
Result: ✅ pass

Obligation: c_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: c_precond_calls_c_0
Property: assert
Result: ❌ fail

Obligation: c_body_calls_c_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_c_calls_c_0
Property: assert
Result: ❓ unknown

Obligation: Q_c
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify intSelfPrePgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })
/-- `intMeasurePgm`'s `a` and `b` with `a`'s precondition calling `b(n)`, at `a`'s own
    parameter. That call does not shrink, but `b` calls `a` back at `n - 1`, which does, so
    the guard is the plain precondition and the evaluator decides `a(4)`: `Q_a` passes, and
    `a_terminates_unapplied_0` fails for the call of `b` in `a`'s precondition. -/
def intMeasureOwnArgPgm : Program :=
#strata
program Core;

rec function a(n : int) : int
  requires [a_pre]: int.le(0, n) && int.le(0, b(n));
  decreases n
{ if n == 0 then 0 else int.add(1, b(int.sub(n, 1))) }
function b(n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else a(int.sub(n, 1)) };

procedure Q() spec { ensures [Q_a]: a(4) == 2; } { };
#end

/-- info:

Obligation a_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: a_terminates_0
Property: assert
Result: ✅ pass

Obligation: a_terminates_1
Property: assert
Result: ✅ pass

Obligation: a_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: b_terminates_0
Property: assert
Result: ✅ pass

Obligation: b_terminates_1
Property: assert
Result: ✅ pass

Obligation: b_body_calls_a_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_a_calls_a_0
Property: assert
Result: ✅ pass

Obligation: Q_a
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify intMeasureOwnArgPgm (options := Core.VerifyOptions.quiet)

/-- info:

Obligation a_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: a_terminates_0
Property: assert
Result: ✅ pass

Obligation: a_terminates_1
Property: assert
Result: ✅ pass

Obligation: a_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: b_terminates_0
Property: assert
Result: ✅ pass

Obligation: b_terminates_1
Property: assert
Result: ✅ pass

Obligation: b_body_calls_a_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_a_calls_a_0
Property: assert
Result: ✅ pass

Obligation: Q_a
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify intMeasureOwnArgPgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:

Obligation a_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: a_terminates_0
Property: assert
Result: ✅ pass

Obligation: a_terminates_1
Property: assert
Result: ✅ pass

Obligation: a_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: b_terminates_0
Property: assert
Result: ✅ pass

Obligation: b_terminates_1
Property: assert
Result: ✅ pass

Obligation: b_body_calls_a_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_a_calls_a_0
Property: assert
Result: ✅ pass

Obligation: Q_a
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify intMeasureOwnArgPgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

/-- `a`'s precondition calls `a` at `n + 1`. No `decreases` measure bounds the calls of a
    precondition, so that call is not shrinking, and `a`'s guard is
    `PrecondElim.lazyGuard`'s: each run below finishes in seconds, where with a plain guard
    each unfolding of `a` at `n` would unfold `a` at `n + 1` in its guard without end.
    `a_terminates_unapplied_0` fails, for the call of `a` in its precondition. -/
def succPrePgm : Program :=
#strata
program Core;

rec function a(n : int) : int
  requires [a_pre]: int.le(0, a(int.add(n, 1)));
  decreases n
{ if int.le(n, 0) then 0 else int.add(1, a(int.sub(n, 1))) };

procedure Q() spec { ensures [Q_a]: a(2) == 2; } { };
#end

/-- info:

Obligation a_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: a_terminates_0
Property: assert
Result: ✅ pass

Obligation: a_terminates_1
Property: assert
Result: ✅ pass

Obligation: a_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: a_precond_calls_a_0
Property: assert
Result: ❌ fail

Obligation: a_body_calls_a_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_a_calls_a_0
Property: assert
Result: ❓ unknown

Obligation: Q_a
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify succPrePgm (options := Core.VerifyOptions.quiet)

/-- info:

Obligation a_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: a_terminates_0
Property: assert
Result: ✅ pass

Obligation: a_terminates_1
Property: assert
Result: ✅ pass

Obligation: a_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: a_precond_calls_a_0
Property: assert
Result: ❌ fail

Obligation: a_body_calls_a_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_a_calls_a_0
Property: assert
Result: ❓ unknown

Obligation: Q_a
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify succPrePgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:

Obligation a_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: a_terminates_0
Property: assert
Result: ✅ pass

Obligation: a_terminates_1
Property: assert
Result: ✅ pass

Obligation: a_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: a_precond_calls_a_0
Property: assert
Result: ❌ fail

Obligation: a_body_calls_a_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_a_calls_a_0
Property: assert
Result: ❓ unknown

Obligation: Q_a
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify succPrePgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

/-- `f`'s precondition calls `g` at `L..tl(l)`, which shrinks, and `g`'s calls `f` at
    `Cons(0, m)`, which gives the argument back its size, so the cycle through the two
    preconditions does not end. A shrinking call in a precondition does not end a chain, so
    both guards are `PrecondElim.lazyGuard`'s and each run below finishes in seconds.
    `f_terminates_unapplied_0` and `g_terminates_unapplied_0` fail, for the two precondition
    calls. -/
def preCyclePgm : Program :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function f(@[cases] l : L) : int
  requires [f_pre]: int.le(0, g(L..tl(l)));
{ g(L..tl(l)) }
function g(@[cases] m : L) : int
  requires [g_pre]: int.le(0, f(Cons(0, m)));
{ 0 };

procedure P() { assert [p_goal]: f(Cons(1, Nil())) == 0; };
#end

/-- info:

Obligation f_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation g_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: f_terminates_0
Property: assert
Result: ❓ unknown

Obligation: f_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: g_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_L..tl_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_g_1
Property: assert
Result: ❌ fail

Obligation: f_body_calls_L..tl_0
Property: assert
Result: ❌ fail

Obligation: f_body_calls_g_1
Property: assert
Result: ❌ fail

Obligation: g_precond_calls_f_0
Property: assert
Result: ❌ fail

Obligation: assert_p_goal_calls_f_0
Property: assert
Result: ❓ unknown

Obligation: p_goal
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify preCyclePgm (options := Core.VerifyOptions.quiet)

/-- info:

Obligation f_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation g_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: f_terminates_0
Property: assert
Result: ❓ unknown

Obligation: f_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: g_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_L..tl_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_g_1
Property: assert
Result: ❌ fail

Obligation: f_body_calls_L..tl_0
Property: assert
Result: ❌ fail

Obligation: f_body_calls_g_1
Property: assert
Result: ❌ fail

Obligation: g_precond_calls_f_0
Property: assert
Result: ❌ fail

Obligation: assert_p_goal_calls_f_0
Property: assert
Result: ❓ unknown

Obligation: p_goal
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify preCyclePgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:

Obligation f_terminates_unapplied_0: failed!

Result obtained during evaluation.


Obligation g_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: f_terminates_0
Property: assert
Result: ❓ unknown

Obligation: f_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: g_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_L..tl_0
Property: assert
Result: ❌ fail

Obligation: f_precond_calls_g_1
Property: assert
Result: ❌ fail

Obligation: f_body_calls_L..tl_0
Property: assert
Result: ❌ fail

Obligation: f_body_calls_g_1
Property: assert
Result: ❌ fail

Obligation: g_precond_calls_f_0
Property: assert
Result: ❌ fail

Obligation: assert_p_goal_calls_f_0
Property: assert
Result: ❓ unknown

Obligation: p_goal
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify preCyclePgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

/-- A limitation of `PrecondElim.guardUnfoldsItself`, which records only whether a chain has
    a call that is not shrinking, not by how much the calls change the argument. `f`'s
    precondition calls `g` at `L..tl(l)`, which shrinks, and `g`'s body calls `f` at `m`,
    which does not, so the chain back to `f` has a call that is not shrinking and `f`'s guard
    is lazy, although the cycle shrinks overall and evaluating the plain guard would end. The
    partial evaluator then does not decide the false `R_false`, which is unknown rather than
    failed: a counterexample is lost, while a verdict that is reported stays correct.
    `f_terminates_unapplied_0` fails, for the call of `g` in `f`'s precondition. -/
def preShrinkCyclePgm : Program :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function f(@[cases] l : L) : int
  requires [f_pre]: if L..isNil(l) then true else int.le(0, g(L..tl(l)));
{ if L..isNil(l) then 0 else f(L..tl(l)) }
function g(@[cases] m : L) : int { if L..isNil(m) then 0 else f(m) };

procedure R() { assert [R_false]: f(Cons(1, Nil())) == 1; };
#end

/-- info:

Obligation f_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: f_terminates_0
Property: assert
Result: ✅ pass

Obligation: f_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: g_terminates_0
Property: assert
Result: ❓ unknown

Obligation: f_precond_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: f_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: f_body_calls_f_1
Property: assert
Result: ❌ fail

Obligation: g_body_calls_f_0
Property: assert
Result: ❌ fail

Obligation: assert_R_false_calls_f_0
Property: assert
Result: ✅ pass

Obligation: R_false
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify preShrinkCyclePgm (options := Core.VerifyOptions.quiet)

/-- A limitation of `PrecondElim.guardUnfoldsItself`: no `decreases` measure bounds the calls of
    a precondition, so `a`'s precondition call `a(n - 1)` is not shrinking and `a`'s guard is
    lazy. The partial evaluator then does not decide `a(4)`, and the true `Q_a` and the check of
    its call are unknown, where the plain guard of the parent decides them: their queries read no
    definition of `a`, which the encoder declares uninterpreted (`undefinedRecursiveFunctions`). Precondition recursion is outside what the termination check justifies:
    `a_terminates_unapplied_0` fails, for the call of `a` in its precondition. -/
def selfPreDecreasesPgm : Program :=
#strata
program Core;

rec function a(n : int) : int
  requires [a_pre]: int.le(0, n) && (if n == 0 then true else int.le(0, a(int.sub(n, 1))));
  decreases n
{ if n == 0 then 0 else int.add(1, a(int.sub(n, 1))) };

procedure Q() spec { ensures [Q_a]: a(4) == 4; } { };
#end

/-- info:

Obligation a_terminates_unapplied_0: failed!

Result obtained during evaluation.
---
info:
Obligation: a_terminates_0
Property: assert
Result: ✅ pass

Obligation: a_terminates_1
Property: assert
Result: ✅ pass

Obligation: a_terminates_unapplied_0
Property: assert
Result: ❌ fail

Obligation: a_precond_calls_a_0
Property: assert
Result: ❌ fail

Obligation: a_body_calls_a_0
Property: assert
Result: ❌ fail

Obligation: Q_post_Q_a_calls_a_0
Property: assert
Result: ❓ unknown

Obligation: Q_a
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify selfPreDecreasesPgm (options := Core.VerifyOptions.quiet)

/-- The datatype `D`, declared after `g`, has a constructor named `g$unguarded`, the name
    `precondElim` would give `g`'s bodiless copy. The copy is named apart from every name of
    the program, datatype-generated ones included (here `g$unguarded_1`), so the program
    verifies. -/
def unguardedClashPgm : Program :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function g(@[cases] l : L, n : int) : int
  requires [g_pre]: int.ge(n, 0);
{ if L..isNil(l) then n else g(L..tl(l), n) };

datatype D { g$unguarded() };

procedure p() spec { ensures [p_goal]: g(Cons(1, Nil()), 3) == 3; } {};
#end

/-- info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_g_1
Property: assert
Result: ✅ pass

Obligation: p_post_p_goal_calls_g_0
Property: assert
Result: ✅ pass

Obligation: p_goal
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify unguardedClashPgm (options := Core.VerifyOptions.quiet)

/-- info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_g_1
Property: assert
Result: ✅ pass

Obligation: p_post_p_goal_calls_g_0
Property: assert
Result: ✅ pass

Obligation: p_goal
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify unguardedClashPgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/-- info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_g_1
Property: assert
Result: ✅ pass

Obligation: p_post_p_goal_calls_g_0
Property: assert
Result: ✅ pass

Obligation: p_goal
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify unguardedClashPgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:
Obligation: g_terminates_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_L..tl_0
Property: assert
Result: ✅ pass

Obligation: g_body_calls_g_1
Property: assert
Result: ✅ pass

Obligation: p_post_p_goal_calls_g_0
Property: assert
Result: ✅ pass

Obligation: p_goal
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify unguardedClashPgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

end Strata.RecursivePreconditionTest
