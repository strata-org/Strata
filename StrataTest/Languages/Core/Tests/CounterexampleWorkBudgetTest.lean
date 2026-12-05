/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # The work budget of the VC check and the lift

The VC check spends at most `liftWorkBudget` steps of the evaluator on a result
(`withinCheckWork`), and the lift at most `liftWorkBudget` steps in all (`withinLiftWork`): the
evaluator's steps on the obligation, then a counted run of the replay (`replayWorkLeft`), one
step per statement and the evaluator's steps on each expression, each callee's body run at its
call and each loop iteration run. A result that needs more is reported `❓ unknown`, with the
budget as the reason; the verdicts below follow from the step count alone:
* `fib26`, `fib34`: the definition `r := fib(j)`, which the evaluator unfolds into exponentially
  many calls at a small depth, before a failing assertion;
* `callee`: `fib(n)` in the body of a callee `G` called with `n == 34`, whose call the
  verification condition replaces by a havoc of its output, so that only the replay runs it;
* `loop`: `fib(j)` in a loop body, for `j` from 1 to 34, which the replay runs at every
  iteration;
* `wide`: one failing assertion after 600 assumptions over 600 inputs and 600 definitions that
  sum them, whose replay runs within the budget: `❌ fail`;
* `tail`: a failing assertion followed by a definition that nests an inline function 12 times
  over an input the obligation does not read. The replay stops at the failing assertion, so
  the count does not include the definition, whose evaluation over the unbound input builds
  terms that grow fivefold at each nesting: `❌ fail`, in a fraction of a second;
* `heapRead`: the in-out input `h`, which the obligation does not read, rebuilt from its own
  field, then read by a function, before a failing assertion. The count starts, as the replay
  does, from the default of each input the counterexample leaves out, so `h` is a value and
  the run is short: `❌ fail`;
* `unitDefault`: three covers and a failing assertion over the input `c`, which the
  counterexample of `t` leaves out; one cover nests an inline function 12 times over `c`. The
  count starts the obligation's unit, as the replay does, from the default of each input the
  counterexample leaves out, so the nested cover evaluates over a value and the run is short:
  `❌ fail` (without that default, under `--vcgen wp` the count exceeds the budget);
* `mapSelfRead`: the in-out map `g`, which the counterexample leaves out and which has no
  default, updated from its own entry (`g[2] := g[0]`) before a cover reads it. The assigned
  value reads `g`, so it is not a value: the replay stops there, and so does the count, which
  does not bind `g` to a value that reads `g`. `a` reads a map from the counterexample, and `c`
  follows the stop: both `❓ unknown`, in a fraction of a second;
* `callSelfRead`: the omitted map `g` passed updated from its own entry to a callee whose
  formal is also named `g` and whose body reads it. In the callee `g` would stand for a value
  that reads `g`, which evaluation unfolds into itself without bound: the count declines such a
  call as over the budget, `❓ unknown`.

At a nondeterministic `ite` of the obligation's unit the count runs the branch the replay takes
(the extraction link's events), and both branches where it has none:
* `otherBranch`: `fib(26)` computed and checked (`u`) only when `x > 0`, and `t` failing only
  when `x <= 0`. The unit of `t` holds both branches, and its count runs only the branch of the
  counterexample of `t`, which does not compute `fib(26)`: `❌ fail` under every VC generator, per
  path and merged;
* `branchCount`: the steps a counted run of a nondeterministic `ite` spends with the branch it
  takes given, and with none given. -/

namespace Strata.CounterexampleWorkBudgetTest

open _root_.Core _root_.Imperative _root_.Lambda

/-- `fib(26)` computed before a failing assertion. -/
private def fib26 :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(x : int, j : int) {
  assume [jj]: j == 26;
  var r : int := fib(j);
  assert [t]: int.gt(x, 0);
};
#end

/-- `fib(34)` computed before a failing assertion. -/
private def fib34 :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(x : int, j : int) {
  assume [jj]: j == 34;
  var r : int := fib(j);
  assert [t]: int.gt(x, 0);
};
#end

/-- `fib(34)` computed by a callee from its argument before a failing assertion. -/
private def callee :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure G(n : int, out r : int) { r := fib(n); };
procedure P(x : int) {
  var r : int := 0;
  call G(34, out r);
  assert [t]: int.gt(x, 0);
};
#end

/-- `fib(j)` computed in a loop for `j` from 1 to 34 before a failing assertion. -/
private def loop :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int) {
  var j : int := 0;
  while (int.lt(j, 34)) { j := int.add(j, 1); var r : int := fib(j); }
  assert [t]: int.gt(x, 0);
};
#end

/-- A failing assertion, then `dup` nested 12 times over the input `c`, which the obligation does
    not read. -/
private def tail :=
#strata
program Core;
inline function dup (v : int) : int
{ if int.gt(v, 0) then int.add(v, v) else int.sub(v, v) }
procedure P(x : int, c : int) {
  assert [t]: int.gt(x, 0);
  var d : int := dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(c))))))))))));
};
#end

/-- The in-out input `h` rebuilt from its field and read by `rd` before a failing assertion. -/
private def heapRead :=
#strata
program Core;
datatype H { MkH(d : int) };
function rd (h : H) : int { H..d!(h) }
procedure P(inout h : H, x : int) {
  h := MkH(H..d!(h));
  var v : int := rd(h);
  assert [t]: x != 7;
};
#end

/-- Covers over the input `c`, one nesting `dup` 12 times, before a failing assertion. -/
private def unitDefault :=
#strata
program Core;
inline function dup (v : int) : int
{ if int.gt(v, 0) then int.add(v, v) else int.sub(v, v) }
procedure P(x : int, c : int) {
  cover [cv]: int.gt(dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(c)))))))))))), 0);
  var d : int := int.add(c, 1);
  cover [cv2]: int.gt(d, 0);
  cover [cv3]: int.lt(d, 5);
  assert [t]: int.gt(x, 0);
};
#end

/-- The omitted map `g` updated from its own entry, then read by a cover. -/
private def mapSelfRead :=
#strata
program Core;
procedure P(inout g : Map int int) {
  assert [a]: int.le(g[5], 1);
  g[2] := g[0];
  cover [c]: int.le(g[1], 1);
};
#end

/-- The omitted map `g` passed updated from its own entry to a formal named `g` that the callee
    reads, before a failing assertion. -/
private def callSelfRead :=
#strata
program Core;
procedure F(g : Map int int, out y : int) { y := g[1]; };
procedure P(inout g : Map int int, x : int) {
  var y : int := 0;
  call F(g[2 := g[0]], out y);
  assert [t]: x != 7;
};
#end

/-- `fib(26)` computed and checked only when `x > 0`, before an assertion that fails only when
    `x <= 0`. -/
private def otherBranch :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 26;
  var r : int := 0;
  if (int.gt(x, 0)) { r := fib(j); assert [u]: int.ge(r, 0); } else { r := 0; }
  assert [t]: int.gt(x, 0);
};
#end

/-- The free variable named `n`, annotated `int`. -/
private def iv (n : String) : Expression.Expr := .fvar coreLoc n (some .int)

/-- The integer operator `op`, of type `int → int → τ`, applied to `a` and `b`. -/
private def iop (op : String) (τ : Lambda.LMonoTy) (a b : Expression.Expr) : Expression.Expr :=
  .app coreLoc (.app coreLoc (.op coreLoc op (some (.arrow .int (.arrow .int τ)))) a) b

/-- A procedure with inputs `x0 … x599`, the assumptions `xi >= 0`, the definitions
    `s0 := x0` and `si := s(i-1) + xi`, and the failing assertion `s599 > 7`. -/
private def wide : Core.Program :=
  let n := 600
  let x (i : Nat) := iv s!"x{i}"
  let s (i : Nat) := iv s!"s{i}"
  { decls := [.proc
      { header := { name := "P", typeArgs := [],
                    inputs := (List.range n).map fun i => (⟨s!"x{i}", ()⟩, .int), outputs := [] },
        spec := { preconditions := [], postconditions := [] },
        body := .structured ((List.range n).map (fun i => Statement.assume s!"a{i}"
            (iop "Int.Ge" .bool (x i) (.intConst coreLoc 0)) .empty) ++
          (List.range n).map (fun i => Statement.init ⟨s!"s{i}", ()⟩ (.forAll [] .int)
            (.det (if i == 0 then x 0 else iop "Int.Add" .int (s (i - 1)) (x i))) .empty) ++
          [Statement.assert "t" (iop "Int.Gt" .bool (s (n - 1)) (.intConst coreLoc 7)) .empty])
          false } .empty] }

/-- The verdict of `t` under `--cel-mode gating`, with the reason the lift gives for not
    confirming it, each VC generator. -/
private def run (verify : VerifyOptions → IO VCResults) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let opts := { VerifyOptions.quiet with vcgen := v, celMode := some .gating }
    for r in ← verify opts do
      if r.obligation.label == "t" then
        IO.println s!"{repr v}: {r.formatOutcome} {r.liftDemotion}"

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
-/
#guard_msgs in
#eval run fun opts => Core.verify fib26 (options := opts)

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
-/
#guard_msgs in
#eval run fun opts => Core.verify fib34 (options := opts)

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
-/
#guard_msgs in
#eval run fun opts => Core.verify callee (options := opts)

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
-/
#guard_msgs in
#eval run fun opts => Core.verify loop (options := opts)

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => IO.FS.withTempDir fun dir => do
  match ← (_root_.Core.verify wide dir opts).toBaseIO with
  | .ok rs => pure rs
  | .error e => throw (IO.userError (toString e.message))

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify tail (options := opts)

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify heapRead (options := opts)

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify unitDefault (options := opts)

/-- The verdict of `t` in `otherBranch` under `--cel-mode gating`, with the reason the lift
    gives for not confirming it, each VC generator. -/
private def runOtherBranch : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp, .symexec .never, .symexec .always] do
    let opts := { VerifyOptions.quiet with vcgen := v, celMode := some .gating }
    for r in ← Core.verify otherBranch (options := opts) do
      if r.obligation.label == "t" then
        IO.println s!"{repr v}: {r.formatOutcome} {r.liftDemotion}"

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.never): ❌ fail (fail on 1 path, pass on 1 path) none
Core.VCGenMode.symexec (Core.MergeMode.always): ❌ fail none
-/
#guard_msgs in
#eval runOtherBranch

/-- The steps left of a budget of 100 after a counted run of `if * { r := 1 + 2 + 3 } else
    { r := 0 }`: with the then branch given, with the else branch given, and with none given. -/
private def branchCount : List (Option Nat) :=
  let rhs := iop "Int.Add" .int (iop "Int.Add" .int (.intConst coreLoc 1) (.intConst coreLoc 2))
    (.intConst coreLoc 3)
  let ss : List Statement :=
    [.ite .nondet [Statement.init ⟨"r", ()⟩ (.forAll [] .int) (.det rhs) .empty]
      [Statement.init ⟨"r", ()⟩ (.forAll [] .int) (.det (.intConst coreLoc 0)) .empty] .empty]
  [some [true], some [false], none].map fun branches =>
    (replayWorkLeft Core.Factory (fun _ => none) vcCheckDefaultFuel (fun _ => none) "t"
      defaultMaxCallDepth { base := fun _ => none }
      { budget := 100, fuel := liftReplayFuel, branches } ss).map (·.left.budget)

/--
info: [some 91, some 97, some 89]
-/
#guard_msgs in
#eval branchCount

/-- The verdict of every check of `mapSelfRead` under `--cel-mode gating`, each VC generator. -/
private def runMapSelfRead : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let opts := { VerifyOptions.quiet with vcgen := v, celMode := some .gating }
    for r in ← Core.verify mapSelfRead (options := opts) do
      IO.println s!"{repr v}: {r.obligation.label}: {r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic: a: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.symbolic: c: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: a: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: c: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval runMapSelfRead

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
-/
#guard_msgs in
#eval run fun opts => Core.verify callSelfRead (options := opts)

end Strata.CounterexampleWorkBudgetTest
