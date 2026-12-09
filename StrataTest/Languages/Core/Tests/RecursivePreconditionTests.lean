/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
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

procedure f(x : int) spec { ensures [f_goal]: x == 7; } { var y : int; call g(x, out y); };

rec function bad2(@[cases] l : L) : int
  requires [bad2_pre]: false;
{ int.add(bad2(l), 1) };

procedure g(z : int, out r : int) spec {
  free ensures [g_post]: r == (if int.lt(z, z) then bad2(Nil()) else 0);
} { r := 0; };
#end

/-- info:
Obligation: f_goal
Property: assert
Result: ❓ unknown

Obligation: bad2_terminates_0
Property: assert
Result: ✅ pass

Obligation: bad2_body_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: g_post_g_post_calls_bad2_0
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify unsatPrePgm (options := Core.VerifyOptions.quiet)

/-- info:
Obligation: f_goal
Property: assert
Result: ❓ unknown

Obligation: bad2_terminates_0
Property: assert
Result: ✅ pass

Obligation: bad2_body_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: g_post_g_post_calls_bad2_0
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify unsatPrePgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/-- info:
Obligation: f_goal
Property: assert
Result: ❓ unknown

Obligation: bad2_terminates_0
Property: assert
Result: ✅ pass

Obligation: bad2_body_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: g_post_g_post_calls_bad2_0
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify unsatPrePgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:
Obligation: bad2_terminates_0
Property: assert
Result: ✅ pass

Obligation: bad2_body_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: g_post_g_post_calls_bad2_0
Property: assert
Result: ✅ pass

Obligation: f_goal
Property: assert
Result: ❓ unknown-/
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

procedure p(x : int) spec { ensures [mut_goal]: x == 7; } { var y : int; call q(x, out y); };

rec function f(@[cases] l : L) : int
  requires [f_pre]: false;
{ int.add(f(l), g(l)) }
function g(@[cases] l : L) : int
{ if L..isNil(l) then 1 else f(L..tl(l)) };

procedure q(z : int, out r : int) spec {
  free ensures [q_post]: r == (if int.lt(z, z) then g(Cons(1, Nil())) else 0);
} { r := 0; };
#end

/-- info:
Obligation: mut_goal
Property: assert
Result: ❓ unknown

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
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify mutualPgm (options := Core.VerifyOptions.quiet)

/-- info:
Obligation: mut_goal
Property: assert
Result: ❓ unknown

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
Result: ❌ fail-/
#guard_msgs in
#eval Core.verify mutualPgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/-- info:
Obligation: mut_goal
Property: assert
Result: ❓ unknown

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
Result: ❌ fail-/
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

procedure p(x : int) spec { ensures [poly_goal]: x == 7; } { var y : int; call q(x, out y); };

rec function pf<a>(@[cases] l : MyList a) : int
  requires [pf_pre]: false;
{ int.add(pf(l), 1) };

procedure q(z : int, out r : int) spec {
  free ensures [q_post]: r == (if int.lt(z, z)
    then int.add(pf(Cons(1, Nil())), pf(Cons(true, Nil()))) else 0);
} { r := 0; };
#end

/-- info:
Obligation: poly_goal
Property: assert
Result: ❓ unknown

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
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify polyPgm (options := Core.VerifyOptions.quiet)

/-- info:
Obligation: poly_goal
Property: assert
Result: ❓ unknown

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
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify polyPgm
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/-- info:
Obligation: poly_goal
Property: assert
Result: ❓ unknown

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
Result: ✅ pass-/
#guard_msgs in
#eval Core.verify polyPgm (options := { Core.VerifyOptions.quiet with vcgen := .symbolic })

/-- info:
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

Obligation: poly_goal
Property: assert
Result: ❓ unknown-/
#guard_msgs in
#eval Core.verify polyPgm
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .never })

end Strata.RecursivePreconditionTest
