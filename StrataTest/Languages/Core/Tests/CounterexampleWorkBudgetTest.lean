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
evaluator's steps on the obligation, twice (the VC check, and the replay of the obligation's
unit), then a counted run of the replay of the source procedure (`replayWorkLeft`), one step per
statement and the evaluator's steps on each expression the replay evaluates (of the `assert`
and `cover` conditions, only the target's), each callee's body run at its call and each loop
iteration run, up to where the replay stops. A result that needs more is reported
`❓ unknown`, with the budget as the reason; the verdicts below follow from the step count alone:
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
  replay evaluates no condition of a cover that is not its target, and neither does the count:
  `❌ fail`;
* `mapSelfRead`: the in-out map `g`, which the counterexample leaves out, updated from its own
  entry (`g[2] := g[0]`) before a cover reads it. `g` gets its default, the constant map of `0`,
  so the assigned value is a value: the replay reaches the cover and satisfies it, `c` `✅ pass`.
  `a` reads `g` from the counterexample: `❓ unknown`. Both in a fraction of a second;
* `callSelfRead`: the omitted map `g` passed updated from its own entry to a callee whose
  formal is also named `g` and whose body reads it. `g` gets its default, so the argument is a
  value and the replay confirms the failure within the budget: `❌ fail`;
* `callSelfReadSeq`: the same with a map of sequences. `g` gets its default, the constant map
  of the empty sequence, so the replay confirms the failure: `❌ fail`. A map of a declared type
  has no default: the replay has no value for it and stops before the call. No self-reading
  input reaches the work budget: one with a default is a value, and one without stops the
  replay first;
* `coverFib`: a cover that holds, then `fib(26)`. The replay stops at the reached cover, and so
  does the count: `c` is `✅ pass` with and without the lift;
* `coverIte`, `assertIte`: `coverFib` with its cover, or a failing assertion, in the then branch
  of an `if *`. The count runs both branches, and ends where either reaches the target, as the
  replay of the target's counterexample takes that branch: `c` is `✅ pass` and `a` `❌ fail`
  with and without the lift;
* `coverElse`, `coverLoop`: `coverFib` with its cover in the else branch of an `if *`, or in the
  body of a `while *`. The count ends at the target there too. `coverElse`'s `c` is `✅ pass`
  with and without the lift. `coverLoop`'s `c` is `✅ pass` with the lift; without it, its
  model is on a path through loop elimination's over-approximation, so it is `❓ unknown`;
* `callPre`: a call whose callee's precondition fails, then `fib(26)`. The replay stops at the
  failing precondition, and so does the count: the call's check of `qp` is `❌ fail` with and
  without the lift;
* `fibAsserts`: eight assertions comparing the input `x` with `fib(20) + k`, `k` from 0 to 7,
  each failing for its own `x`. The replay of the source procedure evaluates only the target's
  condition, and so does the count, which therefore does not grow with `k`: all eight are
  `❌ fail` with and without the lift, under both VC generators.

The count runs no statement of the obligation's unit: it evaluates the obligation twice, then
runs the source procedure, whose deterministic `if` takes the branch of the counterexample's
values, and runs both branches of a nondeterministic `ite`:
* `otherBranch`: `fib(26)` computed and checked (`u`) only when `x > 0`, and `t` failing only
  when `x <= 0`. The count of `t` runs the source's `else` branch, which does not compute
  `fib(26)`: `❌ fail` under every VC generator, per path and merged;
* `perPath`: eight paths to one assertion, each failing it, under symbolic execution per path
  (one result for each path, each lifted) and merged: `❌ fail`.

A lift that ends at no structured procedure, as one of a CFG body under `--vcgen symexec`
does, has its obligation's unit counted in place of the source procedure; a lift across to the
CFG body also counts its reruns at the CFG (`VCResult.liftAcross?`):
* `cfgFib`: a CFG body that defines `r := fib(26)`, checks it in `a`, then fails `t` for
  `x <= 0`, per path and merged. `a`'s lift needs more than the budget: `❓ unknown` with the
  budget as the reason. So does `t`'s: its obligation does not evaluate `fib(26)`, but the
  rerun at the CFG runs from the entry block, which does. Both are `❌ fail` under
  `--cel-mode off`;
* `cfgBranchFib`: a CFG body that branches on `fib(26) > 0`, joins, then fails `t` for
  `x <= 0`, merged. The merge leaves the branch conditions out of `t`'s obligation, so the
  obligation does not evaluate `fib(26)`, but the replay of the unit runs a branch's
  assumption, which does. The count of the unit runs it too: `t` is `❓ unknown` with the budget
  as the reason, and `❌ fail` under `--cel-mode off`. -/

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

/-- A cover that holds, then `fib(26)`. -/
private def coverFib :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 26;
  cover [c]: int.gt(x, 0);
  var r : int := fib(j);
};
#end

/-- `coverFib` with its cover in the then branch of an `if *`. -/
private def coverIte :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 26;
  if * { cover [c]: int.gt(x, 0); } else { }
  var r : int := fib(j);
};
#end

/-- `coverFib` with its cover in the else branch of an `if *`. -/
private def coverElse :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 26;
  if * { } else { cover [c]: int.gt(x, 0); }
  var r : int := fib(j);
};
#end

/-- `coverFib` with its cover in the body of a `while *`. -/
private def coverLoop :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 26;
  while * { cover [c]: int.gt(x, 0); }
  var r : int := fib(j);
};
#end

/-- A failing assertion in the then branch of an `if *`, then `fib(26)`. -/
private def assertIte :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 26;
  if * { assert [a]: int.lt(x, 0); } else { }
  var r : int := fib(j);
};
#end

/-- A call whose callee's precondition fails, then `fib(26)`. -/
private def callPre :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure Q(y : int) spec { requires [qp]: int.gt(y, 0); } { };
procedure P(x : int, j : int) {
  assume [jj]: j == 26;
  call Q(x);
  var r : int := fib(j);
};
#end

/-- Eight assertions comparing `x` with `fib(20) + k`. -/
private def fibAsserts :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int) {
  assert [a0]: x != int.add(fib(20), 0);
  assert [a1]: x != int.add(fib(20), 1);
  assert [a2]: x != int.add(fib(20), 2);
  assert [a3]: x != int.add(fib(20), 3);
  assert [a4]: x != int.add(fib(20), 4);
  assert [a5]: x != int.add(fib(20), 5);
  assert [a6]: x != int.add(fib(20), 6);
  assert [a7]: x != int.add(fib(20), 7);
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

/-- `callSelfRead` with a map of sequences, whose default is the constant map of the empty
    sequence. -/
private def callSelfReadSeq :=
#strata
program Core;
procedure F(g : Map int (Sequence int), out y : Sequence int) { y := g[1]; };
procedure P(inout g : Map int (Sequence int), x : int) {
  var y : Sequence int;
  call F(g[2 := g[0]], out y);
  assert [t]: x != 7;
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
    let opts := { VerifyOptions.quiet with vcgen := v, celMode := .gating }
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
    let opts := { VerifyOptions.quiet with vcgen := v, celMode := .gating }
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

/-- Eight paths to one assertion, each failing it: three choices of `c`, each adding or
    subtracting one from `s`, before `big`. -/
private def perPath :=
#strata
program Core;
procedure P(out s : int) {
  var c : int;
  s := 0;
  havoc c;
  if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c;
  if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c;
  if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  assert [big]: s == 12345;
};
#end

/-- The verdict of `big` in `perPath` under `--cel-mode gating`, with the reason the lift gives
    for not confirming it, under symbolic execution per path and merged. -/
private def runPerPath : IO Unit := do
  for v in [Core.VCGenMode.symexec .never, .symexec .always] do
    let opts := { VerifyOptions.quiet with vcgen := v, celMode := .gating }
    for r in ← Core.verify perPath (options := opts) do
      IO.println s!"{repr v}: {r.formatOutcome} {r.liftDemotion}"

/--
info: Core.VCGenMode.symexec (Core.MergeMode.never): ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.always): ❌ fail none
-/
#guard_msgs in
#eval runPerPath

/-- The verdict of every check of `mapSelfRead` under `--cel-mode gating`, each VC generator. -/
private def runMapSelfRead : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let opts := { VerifyOptions.quiet with vcgen := v, celMode := .gating }
    for r in ← Core.verify mapSelfRead (options := opts) do
      IO.println s!"{repr v}: {r.obligation.label}: {r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic: a: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.symbolic: c: ✅ pass
Core.VCGenMode.wp: a: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: c: ✅ pass
-/
#guard_msgs in
#eval runMapSelfRead

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify callSelfRead (options := opts)

/-- The verdict of every check of `p` labeled with one of `labels`, under `--cel-mode off` and
    `--cel-mode gating`, each VC generator. -/
private def runModes (p : StrataDDM.Program) (labels : List String) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    for m in [Core.CELMode.off, .gating] do
      let opts := { VerifyOptions.quiet with vcgen := v, celMode := m }
      for r in ← Core.verify p (options := opts) do
        if labels.contains r.obligation.label then
          IO.println s!"{repr v} {repr m}: {r.obligation.label}: {r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: c: ✅ pass
Core.VCGenMode.symbolic Core.CELMode.gating: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.off: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.gating: c: ✅ pass
-/
#guard_msgs in
#eval runModes coverFib ["c"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: c: ✅ pass
Core.VCGenMode.symbolic Core.CELMode.gating: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.off: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.gating: c: ✅ pass
-/
#guard_msgs in
#eval runModes coverIte ["c"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: c: ✅ pass
Core.VCGenMode.symbolic Core.CELMode.gating: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.off: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.gating: c: ✅ pass
-/
#guard_msgs in
#eval runModes coverElse ["c"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: c: ❓ unknown
Core.VCGenMode.symbolic Core.CELMode.gating: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.off: c: ❓ unknown
Core.VCGenMode.wp Core.CELMode.gating: c: ✅ pass
-/
#guard_msgs in
#eval runModes coverLoop ["c"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: a: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a: ❌ fail
-/
#guard_msgs in
#eval runModes assertIte ["a"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: $__callElimAssert_qp_1: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: $__callElimAssert_qp_1: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: $__callElimAssert_qp_1: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: $__callElimAssert_qp_1: ❌ fail
-/
#guard_msgs in
#eval runModes callPre ["$__callElimAssert_qp_1"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: a0: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a1: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a2: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a3: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a4: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a5: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a6: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a7: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a0: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a1: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a2: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a3: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a4: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a5: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a6: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a7: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a0: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a1: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a2: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a3: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a4: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a5: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a6: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a7: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a0: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a1: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a2: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a3: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a4: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a5: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a6: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a7: ❌ fail
-/
#guard_msgs in
#eval runModes fibAsserts ((List.range 8).map (s!"a{·}"))

/-- A CFG body: `fib(26)` defined and checked by `a`, then `t`, which fails for `x <= 0`. -/
private def cfgFib :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int, out r : int)
cfg entry {
  entry: { assume [jj]: j == 26; r := fib(j); assert [a]: int.gt(r, x); goto done; }
  done: { assert [t]: int.gt(x, 0); return; }
};
#end

/-- The verdicts of `a` and `t` in `cfgFib` under `--vcgen symexec`, per path and merged, under
    `--cel-mode off` and `--cel-mode gating`, with the reason the lift gives for not confirming
    them. -/
private def runCFGFib : IO Unit := do
  for v in [Core.VCGenMode.symexec .never, .symexec .always] do
    for m in [Core.CELMode.off, .gating] do
      let opts := { VerifyOptions.quiet with vcgen := v, celMode := m }
      for r in ← Core.verify cfgFib (options := opts) do
        if ["a", "t"].contains r.obligation.label then
          IO.println s!"{repr v} {repr m}: {r.obligation.label}: {r.formatOutcome} {r.liftDemotion}"

/--
info: Core.VCGenMode.symexec (Core.MergeMode.never) Core.CELMode.off: a: ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.never) Core.CELMode.off: t: ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.never) Core.CELMode.gating: a: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
Core.VCGenMode.symexec (Core.MergeMode.never) Core.CELMode.gating: t: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
Core.VCGenMode.symexec (Core.MergeMode.always) Core.CELMode.off: a: ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.always) Core.CELMode.off: t: ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.always) Core.CELMode.gating: a: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
Core.VCGenMode.symexec (Core.MergeMode.always) Core.CELMode.gating: t: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
-/
#guard_msgs in
#eval runCFGFib

private def cfgBranchFib :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int)
cfg entry {
  entry: { assume [jj]: j == 26; branch (int.gt(fib(j), 0)) goto l else goto r; }
  l: { goto done; }
  r: { goto done; }
  done: { assert [t]: int.gt(x, 0); return; }
};
#end

/-- The verdict of `t` in `cfgBranchFib` under `--vcgen symexec`, merged, under `--cel-mode off`
    and `--cel-mode gating`, with the reason the lift gives for not confirming it. -/
private def runCFGBranchFib : IO Unit := do
  for m in [Core.CELMode.off, .gating] do
    let opts := { VerifyOptions.quiet with vcgen := .symexec .always, celMode := m }
    for r in ← Core.verify cfgBranchFib (options := opts) do
      if r.obligation.label == "t" then
        IO.println s!"{repr m}: t: {r.formatOutcome} {r.liftDemotion}"

/--
info: Core.CELMode.off: t: ❌ fail none
Core.CELMode.gating: t: ❓ unknown (counterexample not confirmed: the lift needs more than 1000000 steps) (some (the lift needs more than 1000000 steps))
-/
#guard_msgs in
#eval runCFGBranchFib
/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify callSelfReadSeq (options := opts)

end Strata.CounterexampleWorkBudgetTest
