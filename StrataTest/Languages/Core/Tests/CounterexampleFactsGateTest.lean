/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # A confirmed failure is consistent with the facts declared before it

Under `--cel-mode gating`, a failure is reported confirmed (`❌ fail`) only when its counterexample
is consistent with the top-level facts declared before the failing check's declaration; a fact
declared later does not count, even one that makes the whole program inconsistent:
- **Recursive definitions** (`VCResults.demoteUnprovedTermination`): the solver reads a recursive
  definition as an equation, which only a terminating function satisfies. When a recursive
  function declared before the failure's procedure or lemma has a precondition or is not proved
  terminating by the run, the failure is `❓ unknown`, with the reason "a recursive definition's
  termination is not proved in this run", whether or not the failure's solver query includes
  the function. A recursive function declared after the check does not count. A termination
  check of a function counts the recursive functions declared before that function's block.
- **Axioms and `distinct` facts** (`liftConfirmsOf`): the replay reads none of them, so a failure
  whose query contains one confirms only when the model satisfies the whole extracted
  obligation, or when the fact recheck (`VCResult.factRecheck`) finds a model of the facts the
  query contains with the replayed values fixed. A fact marked `generatedFact` (fixed text
  independent of the user's program, such as a front end's prelude:
  `Program.markGeneratedFacts`) counts like any other: no caller is trusted. The Core parser
  refuses the mark as an annotation.

Every run below is under `--cel-mode gating`, z3, with `--vcgen symbolic` and `--vcgen wp`. -/

meta section

namespace Strata.CounterexampleFactsGateTest

/-- The verdicts of `p` under `--cel-mode gating`, z3, each vcgen, with the options `opts`. -/
private def gatedProgram (p : Core.Program)
    (opts : Core.VerifyOptions := Core.VerifyOptions.quiet) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    match ← (Strata.Core.verifyProgram p
        (options := { opts with vcgen := v, celMode := some .gating })).toBaseIO with
    | .ok rs =>
      IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
        s!"{r.obligation.label} {r.formatOutcome}"}"
    -- The error without its source range, which moves with this file.
    | .error e => IO.println s!"{repr v}: error: {") ".intercalate ((e.splitOn ") ").drop 1)}"

/-- The Core program of `pgm`. -/
private def coreOf (pgm : StrataDDM.SourcedProgram) : Core.Program :=
  (Strata.strataProgramToCore pgm).toOption.getD default

/-- `gatedProgram` on the Core program of `pgm`. -/
private def gated (pgm : StrataDDM.SourcedProgram)
    (opts : Core.VerifyOptions := Core.VerifyOptions.quiet) : IO Unit :=
  gatedProgram (coreOf pgm) opts

/-! ## Recursive definitions -/

/-- An inconsistent recursive definition (`f(x) = f(x) + 1`) declared before an unrelated failing
    check. The termination obligations `f_terminates_*` fail, so `t` is not confirmed, although
    its query does not include `f`. The termination obligations count only the functions declared
    before `f`'s block: they are `❌ fail` under both vcgens. -/
private def inconsistentRec :=
#strata
program Core;
rec function f (x : int) : int
decreases x
{ int.add(f(x), 1) };
procedure P(y : int) { assert [t]: int.gt(y, 0); };
#end

/--
info: Core.VCGenMode.symbolic: [f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
Core.VCGenMode.wp: [f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
-/
#guard_msgs in
#eval gated inconsistentRec

/-- A terminating recursive function, its termination proved in the run, beside an unrelated
    failing check: `t` stays `❌ fail`. -/
private def terminatingRec :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.le(k, 1) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(y : int) { assert [t]: int.gt(y, 0); };
#end

/--
info: Core.VCGenMode.symbolic: [fib_terminates_0 ✅ pass, fib_terminates_1 ✅ pass, fib_terminates_2 ✅ pass, fib_terminates_3 ✅ pass, t ❌ fail]
Core.VCGenMode.wp: [fib_terminates_0 ✅ pass, fib_terminates_1 ✅ pass, fib_terminates_2 ✅ pass, fib_terminates_3 ✅ pass, t ❌ fail]
-/
#guard_msgs in
#eval gated terminatingRec

-- The same program verifying only `P` (`--procedures P`): the filter drops the termination
-- lemmas, so the run does not prove the termination of `fib`, declared before `P`, and `t` is not
-- confirmed.
/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
-/
#guard_msgs in
#eval gated terminatingRec { Core.VerifyOptions.quiet with proceduresToVerify := some ["P"] }

/-- `terminatingRec` with the procedure first, under stop-on-first-error: the run stops at `t`
    before the termination obligations, so it does not prove `fib`'s termination, but `fib` is
    declared after `P`, so `t` is confirmed. -/
private def failFirst :=
#strata
program Core;
procedure P(y : int) { assert [t]: int.gt(y, 0); };
rec function fib (k : int) : int
decreases k
{ if int.le(k, 1) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
#end

/--
info: Core.VCGenMode.symbolic: [t ❌ fail, fib_terminates_0 ❓ not checked: the run stopped after t, fib_terminates_1 ❓ not checked: the run stopped after t, fib_terminates_2 ❓ not checked: the run stopped after t, fib_terminates_3 ❓ not checked: the run stopped after t]
Core.VCGenMode.wp: [t ❌ fail, fib_terminates_0 ❓ not checked: the run stopped after t, fib_terminates_1 ❓ not checked: the run stopped after t, fib_terminates_2 ❓ not checked: the run stopped after t, fib_terminates_3 ❓ not checked: the run stopped after t]
-/
#guard_msgs in
#eval gated failFirst { Core.VerifyOptions.quiet with stopOnFirstError := true }

/-- An inconsistent recursive definition under the precondition `false`: its termination
    obligations assume the precondition, so they hold, but a recursive function with a
    precondition counts as not proved terminating whatever its verdicts. `f` is declared before
    `P`, so `t` is not confirmed, although its query does not include `f`. -/
private def falsePrecondRec :=
#strata
program Core;
rec function f (x : int) : int
requires false;
decreases x
{ int.add(f(x), 1) };
procedure P(y : int) { assert [t]: int.gt(y, 0); };
#end

/--
info: Core.VCGenMode.symbolic: [f_terminates_0 ✅ pass, f_terminates_1 ✅ pass, f_body_calls_f_0 ✅ pass, t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
Core.VCGenMode.wp: [f_terminates_0 ✅ pass, f_terminates_1 ✅ pass, f_body_calls_f_0 ✅ pass, t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
-/
#guard_msgs in
#eval gated falsePrecondRec

/-- An inconsistent recursive definition declared after the failing check: it does not count, so
    `t` is confirmed. -/
private def laterRec :=
#strata
program Core;
procedure P(y : int) { assert [t]: int.gt(y, 0); };
rec function f (x : int) : int
decreases x
{ int.add(f(x), 1) };
#end

/--
info: Core.VCGenMode.symbolic: [t ❌ fail, f_terminates_0 ❌ fail, f_terminates_1 ❌ fail]
Core.VCGenMode.wp: [t ❌ fail, f_terminates_0 ❌ fail, f_terminates_1 ❌ fail]
-/
#guard_msgs in
#eval gated laterRec

/-- A terminating recursive function with a precondition, declared before an unrelated failing
    check: a function with a precondition counts as not proved terminating, and it is declared
    before `P`, so `t` is not confirmed although its query does not include `h`. -/
private def precondBefore :=
#strata
program Core;
rec function h (x : int) : int
requires int.ge(x, 0);
decreases x
{ if int.le(x, 0) then 0 else h(int.sub(x, 1)) };
procedure P(y : int) { assert [t]: int.gt(y, 0); };
#end

/--
info: Core.VCGenMode.symbolic: [h_terminates_0 ✅ pass, h_terminates_1 ✅ pass, h_body_calls_h_0 ✅ pass, t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
Core.VCGenMode.wp: [h_terminates_0 ✅ pass, h_terminates_1 ✅ pass, h_body_calls_h_0 ✅ pass, t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
-/
#guard_msgs in
#eval gated precondBefore

/-- A lemma declared before the recursive function and labelled like the procedure's failing
    check: the check belongs to its procedure, declared after `f`, so `f` counts and `t` is not
    confirmed. -/
private def lemmaLabelBefore :=
#strata
program Core;
lemma [t]: int.gt(1, 0);
rec function f (x : int) : int decreases x { int.add(f(x), 1) };
procedure P(y : int) { assert [t]: int.gt(y, 0); };
#end

/--
info: Core.VCGenMode.symbolic: [t ✅ pass, f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
Core.VCGenMode.wp: [t ✅ pass, f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
-/
#guard_msgs in
#eval gated lemmaLabelBefore

/-- A lemma declared before the recursive function and labelled like a procedure's postcondition:
    the postcondition's check belongs to its procedure, whose source range contains it, so `f`
    counts and P's `post1` is not confirmed. -/
private def postLabelBefore :=
#strata
program Core;
lemma [post1]: int.gt(1, 0);
rec function f (x : int) : int decreases x { int.add(f(x), 1) };
procedure P(y : int, out r : int) spec { ensures [post1]: int.gt(r, 0); } { r := y; };
#end

/--
info: Core.VCGenMode.symbolic: [post1 ✅ pass, f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, post1 ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
Core.VCGenMode.wp: [post1 ✅ pass, f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, post1 ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
-/
#guard_msgs in
#eval gated postLabelBefore

/-- A lemma declared before the recursive function and labelled like the entry check of a loop
    invariant that a phase generates in `P`: the check belongs to `P`, whose source range
    contains it, so `f` counts and the check is not confirmed. -/
private def generatedLabelBefore :=
#strata
program Core;
lemma [insertLoopInvAssert_entry_invariant_loop_0_0]: int.gt(1, 0);
rec function f (x : int) : int decreases x { int.add(f(x), 1) };
procedure P(y : int) {
  var i : int := 0;
  while (int.lt(i, 1)) invariant int.gt(y, 0) { i := int.add(i, 1); }
};
#end

/--
info: Core.VCGenMode.symbolic: [insertLoopInvAssert_entry_invariant_loop_0_0 ✅ pass, f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, insertLoopInvAssert_entry_invariant_loop_0_0 ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run), insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 ✅ pass]
Core.VCGenMode.wp: [insertLoopInvAssert_entry_invariant_loop_0_0 ✅ pass, f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, insertLoopInvAssert_entry_invariant_loop_0_0 ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run), insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 ✅ pass]
-/
#guard_msgs in
#eval gated generatedLabelBefore

/-- `precondBefore` with the function declared after the failing check: `t` is confirmed. -/
private def precondAfter :=
#strata
program Core;
procedure P(y : int) { assert [t]: int.gt(y, 0); };
rec function h (x : int) : int
requires int.ge(x, 0);
decreases x
{ if int.le(x, 0) then 0 else h(int.sub(x, 1)) };
#end

/--
info: Core.VCGenMode.symbolic: [t ❌ fail, h_terminates_0 ✅ pass, h_terminates_1 ✅ pass, h_body_calls_h_0 ✅ pass]
Core.VCGenMode.wp: [t ❌ fail, h_terminates_0 ✅ pass, h_terminates_1 ✅ pass, h_body_calls_h_0 ✅ pass]
-/
#guard_msgs in
#eval gated precondAfter

/-- A recursive function whose termination check fails (`f(x)` calls itself at `x`), applied by
    the failing check: the query of `t` includes `f`, so `t` is not confirmed. -/
private def usedRec :=
#strata
program Core;
rec function f (x : int) : int
decreases x
{ if int.le(x, 0) then 0 else f(x) };
procedure P(y : int) { assert [t]: int.gt(f(y), 0); };
#end

/--
info: Core.VCGenMode.symbolic: [f_terminates_0 ✅ pass, f_terminates_1 ❌ fail, t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
Core.VCGenMode.wp: [f_terminates_0 ✅ pass, f_terminates_1 ❌ fail, t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
-/
#guard_msgs in
#eval gated usedRec

/-- A terminating recursive function applied by the failing check: with its termination proved
    in the run, `t` is confirmed. -/
private def usedFib :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.le(k, 1) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(y : int) { assert [t]: int.gt(fib(y), 0); };
#end

/--
info: Core.VCGenMode.symbolic: [fib_terminates_0 ✅ pass, fib_terminates_1 ✅ pass, fib_terminates_2 ✅ pass, fib_terminates_3 ✅ pass, t ❌ fail]
Core.VCGenMode.wp: [fib_terminates_0 ✅ pass, fib_terminates_1 ✅ pass, fib_terminates_2 ✅ pass, fib_terminates_3 ✅ pass, t ❌ fail]
-/
#guard_msgs in
#eval gated usedFib

-- The same program verifying only `P` (`--procedures P`): the run does not prove `fib`'s
-- termination, and the query of `t` includes `fib`, so `t` is not confirmed.
/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
-/
#guard_msgs in
#eval gated usedFib { Core.VerifyOptions.quiet with proceduresToVerify := some ["P"] }

/-- A recursive function without `decreases`: Core refuses it, so no run reports a verdict. -/
private def noDecreases :=
#strata
program Core;
rec function g (x : int) : int
{ g(x) };
procedure P(y : int) { assert [t]: int.gt(y, 0); };
#end

/--
info: Core.VCGenMode.symbolic: error: recursive function 'g' requires a 'decreases' clause or a '@[cases]' parameter for termination checking
Core.VCGenMode.wp: error: recursive function 'g' requires a 'decreases' clause or a '@[cases]' parameter for termination checking
-/
#guard_msgs in
#eval gated noDecreases

/-! ## A lemma checked as declared

A lemma's counterexample is checked against the lemma as declared, in the program type checking
gives, which is not yet monomorphized (`declaredLemmasOf`). A recursive function with a type
parameter is left out of that check: `polyRecBeside`'s lemma, which does not use `r`, is
confirmed, and `polyRecUsed`'s, which does, is not shown false. -/

/-- A false lemma `mono_rw` beside a polymorphic recursive function it does not use. -/
private def polyRecBeside :=
#strata
program Core;
rec function r<a>(x : a, n : int) : int decreases n {
  if int.le(n, 0) then 0 else r(x, int.sub(n, 1)) };
inline function k (v : int) : int { int.add(v, 1) }
lemma [mono_rw] (x : int): int.gt(k(x), 5);
#end

/--
info: Core.VCGenMode.symbolic: [r_terminates_0 ✅ pass, r_terminates_1 ✅ pass, mono_rw ❌ fail]
Core.VCGenMode.wp: [r_terminates_0 ✅ pass, r_terminates_1 ✅ pass, mono_rw ❌ fail]
-/
#guard_msgs in
#eval gated polyRecBeside

/-- A false lemma `poly_rw` that uses the polymorphic recursive function `r`. -/
private def polyRecUsed :=
#strata
program Core;
rec function r<a>(x : a, n : int) : int decreases n {
  if int.le(n, 0) then 0 else r(x, int.sub(n, 1)) };
inline function k (v : int) : int { int.add(v, 1) }
lemma [poly_rw] (x : int): int.gt(k(r(x, 1)), 5);
#end

/--
info: Core.VCGenMode.symbolic: [r_terminates_0 ✅ pass, r_terminates_1 ✅ pass, poly_rw ❓ unknown (counterexample not confirmed: the lemma poly_rw as declared is not shown false)]
Core.VCGenMode.wp: [r_terminates_0 ✅ pass, r_terminates_1 ✅ pass, poly_rw ❓ unknown (counterexample not confirmed: the lemma poly_rw as declared is not shown false)]
-/
#guard_msgs in
#eval gated polyRecUsed

/-! ## Axioms -/

/-- A ground lemma over a function whose body and axiom disagree (`h(1)` is `1` by its body and `0`
    by `hz`): the program's facts are inconsistent, so `lh` holds, and it is not reported
    failing. -/
private def bodyAxiomLemma :=
#strata
program Core;
function h(x : int) : int { x }
axiom [hz]: h(1) == 0;
lemma [lh]: h(1) == 1;
#end

/--
info: Core.VCGenMode.symbolic: [lh ✅ pass]
Core.VCGenMode.wp: [lh ✅ pass]
-/
#guard_msgs in
#eval gated bodyAxiomLemma

/-- A user axiom the replay cannot check (it quantifies), declared before an unrelated failing
    check: the query of `t` contains it and the full-obligation check is not genuine, so the lift
    does not confirm `t`. The fact recheck (`VCResult.factRecheck`), with `y` fixed and the axiom
    kept, answers `sat`, so `t` is `❌ fail`. -/
private def userAxiom :=
#strata
program Core;
function g(x : int) : int;
axiom [gz]: forall x : int :: g(x) == 0;
procedure P(y : int) { assert [t]: int.gt(y, 0); };
#end

/--
info: Core.VCGenMode.symbolic: [t ❌ fail]
Core.VCGenMode.wp: [t ❌ fail]
-/
#guard_msgs in
#eval gated userAxiom

/-- An inconsistent axiom declared after the failing check: the query of `t` does not contain it,
    so `t` is confirmed, although the program's facts are inconsistent. -/
private def laterAxiom :=
#strata
program Core;
procedure P(y : int) { assert [t]: int.gt(y, 0); };
axiom [bad]: 0 == 1;
#end

/--
info: Core.VCGenMode.symbolic: [t ❌ fail]
Core.VCGenMode.wp: [t ❌ fail]
-/
#guard_msgs in
#eval gated laterAxiom

/-- `userAxiom` with an axiom declared after the failing check that contradicts `gz`: the program
    has no model, but the fact recheck (`VCResult.factRecheck`) holds only the facts declared
    before `P`, so it answers `sat` and `t` is `❌ fail`. -/
private def laterContradiction :=
#strata
program Core;
function g(x : int) : int;
axiom [gz]: forall x : int :: g(x) == 0;
procedure P(y : int) { assert [t]: int.gt(y, 0); };
axiom [gone]: forall x : int :: g(x) == 1;
#end

/--
info: Core.VCGenMode.symbolic: [t ❌ fail]
Core.VCGenMode.wp: [t ❌ fail]
-/
#guard_msgs in
#eval gated laterContradiction

/-- An axiom declared before the failing check that gives `T` one value, under precise pruning:
    the solver's model of `t` has `x ≠ y`, which the axiom rules out. The fact recheck holds the
    axiom, answers `unsat`, and `t` stays `❓ unknown`. -/
private def violatedBefore :=
#strata
program Core;
type T;
const k : T;
axiom [onlyk]: forall a : T :: a == k;
procedure P(x : T, y : T) { assert [t]: x == y; };
#end

/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval gated violatedBefore { Core.VerifyOptions.quiet with removeIrrelevantAxioms := .Precise }

/-- `violatedBefore` with the axiom declared after the failing check: the query of `t` does not
    contain it, so `t` is `❌ fail`. -/
private def violatedAfter :=
#strata
program Core;
type T;
const k : T;
procedure P(x : T, y : T) { assert [t]: x == y; };
axiom [onlyk]: forall a : T :: a == k;
#end

/--
info: Core.VCGenMode.symbolic: [t ❌ fail]
Core.VCGenMode.wp: [t ❌ fail]
-/
#guard_msgs in
#eval gated violatedAfter { Core.VerifyOptions.quiet with removeIrrelevantAxioms := .Precise }

/-- A ground user axiom, which every model satisfies, as the full-obligation check shows: `t` is
    confirmed. -/
private def groundAxiom :=
#strata
program Core;
axiom [one]: int.gt(1, 0);
procedure P(y : int) { assert [t]: int.gt(y, 0); };
#end

/--
info: Core.VCGenMode.symbolic: [t ❌ fail]
Core.VCGenMode.wp: [t ❌ fail]
-/
#guard_msgs in
#eval gated groundAxiom

-- `userAxiom` with its axiom marked `generatedFact`, as a prelude's would be: the gate counts it
-- like a user fact, so the lift does not confirm `t`, and the fact recheck, with the axiom kept,
-- confirms it, as for `userAxiom`.
/--
info: Core.VCGenMode.symbolic: [t ❌ fail]
Core.VCGenMode.wp: [t ❌ fail]
-/
#guard_msgs in
#eval gatedProgram (coreOf userAxiom).markGeneratedFacts

/-- The Core parser refuses the marks only Strata sets. -/
private def annotatedAxiom :=
#strata
program Core;
function g(x : int) : int;
@[generatedFact] axiom [gz]: forall x : int :: g(x) == 0;
procedure P(y : int) { assert [t]: int.gt(y, 0); };
#end

/-- info: "annotation `generatedFact` is reserved: only Strata sets it" -/
#guard_msgs in
#eval match Strata.strataProgramToCore annotatedAxiom with
  | .ok _ => "accepted"
  | .error e => (e.splitOn "\n").find? (fun (l : String) => (l.splitOn "reserved").length > 1) |>.getD e

end Strata.CounterexampleFactsGateTest

end
