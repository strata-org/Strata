/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.SarifOutput
import StrataDDM.Integration.Lean.HashCommands

/-! # The model search on programs with sequences

A check the solver leaves undecided is asked again under `--model-search after-unknown`, on its
obligation under the model-search encoding: sequences as records of a length and an element map,
with the solver's model finding on (`Core.ModelSearchMode`, `Core.seqRecordEncoding`). The
encoding is for finding models only. Each program below has a check that is undecided without the
search:

- a failing assertion gets a counterexample whose sequences read back as sequence literals, and
  under `--cel-mode gating` its replay confirms it (`❌ fail`);
- a reachable `cover` gets a witness (`✅ pass`);
- a true assertion the first query leaves undecided stays undecided: the encoding's `unsat` is not
  used;
- a cover no run reaches stays undecided, also when a record that stands for no sequence reaches
  it.

Each program runs under cvc5 and z3 with `--cel-mode off` and `gating`, except `unreachedCover`
(z3 only) and `perPath` (cvc5, the default `--cel-mode`).

In `containsInput`, `datatypeElems`, `mapOfSeqs`, `inputCover`, `appendCover`, `wholeTake` and
`takeDiffers` under cvc5, `gating`, search off, the model gives the input no value that reads
back, so the replay takes its default (the empty sequence; for the map of `mapOfSeqs`, the
constant map of it) and stops at the length precondition. The reason does not say that the input
took its default value. -/

meta section

namespace Strata.ModelSearchSequenceTest

/-- The verdicts of `pgm` under each of `solvers`, each with `--cel-mode off` and `gating`, first
    with `--model-search off`, then with `after-unknown`, and with the array theory when `arrays`
    holds. -/
private def verdicts (pgm : StrataDDM.SourcedProgram) (arrays : Bool := false)
    (solvers : List String := ["cvc5", "z3"]) : IO Unit := do
  for solver in solvers do
    for cel in [Core.CELMode.off, .gating] do
      for search in [Core.ModelSearchMode.off, .afterUnknown] do
        let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
          solver, celMode := cel, useArrayTheory := arrays, modelSearch := search })
        let name := match search with | .off => "off" | .afterUnknown => "search"
        IO.println s!"{solver} {repr cel} {name}: {rs.toList.map fun (r : Core.VCResult) =>
          s!"{r.obligation.label} {r.formatOutcome}"}"

/-- The counterexample of the check `label` of `pgm` under `solver` with
    `--model-search after-unknown`. -/
private def model (pgm : StrataDDM.SourcedProgram) (label : String) (solver : String) :
    IO Unit := do
  let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
    solver, modelSearch := .afterUnknown })
  for r in rs do
    if r.obligation.label == label then
      IO.println s!"{solver}: {r.formatOutcome} {r.lexprModel.format}"

/-! ## Counterexamples -/

/-- A sequence built from two inputs; the assertion fails when `y` is `5`. -/
private def buildAssert :=
#strata
program Core;
procedure P(x : int, y : int)
{
  var s : Sequence int := Sequence.build(Sequence.build(Sequence.empty<int>(), x), y);
  assert [second_not_5]: !(Sequence.select(s, 1) == 5);
};
#end

/--
info: cvc5 Core.CELMode.off off: [assert_second_not_5_calls_Sequence.select_0 ✅ pass, second_not_5 ❓ unknown]
cvc5 Core.CELMode.off search: [assert_second_not_5_calls_Sequence.select_0 ✅ pass, second_not_5 ❌ fail]
cvc5 Core.CELMode.gating off: [assert_second_not_5_calls_Sequence.select_0 ✅ pass, second_not_5 ❌ fail]
cvc5 Core.CELMode.gating search: [assert_second_not_5_calls_Sequence.select_0 ✅ pass, second_not_5 ❌ fail]
z3 Core.CELMode.off off: [assert_second_not_5_calls_Sequence.select_0 ✅ pass, second_not_5 ❓ unknown]
z3 Core.CELMode.off search: [assert_second_not_5_calls_Sequence.select_0 ✅ pass, second_not_5 ❌ fail]
z3 Core.CELMode.gating off: [assert_second_not_5_calls_Sequence.select_0 ✅ pass, second_not_5 ❓ unknown]
z3 Core.CELMode.gating search: [assert_second_not_5_calls_Sequence.select_0 ✅ pass, second_not_5 ❌ fail]
-/
#guard_msgs in
#eval verdicts buildAssert

/-- A sequence input: "if it contains `3`, its first element is `3`" is false, e.g. of `[0, 3]`. -/
private def containsInput :=
#strata
program Core;
procedure P(xs : Sequence int)
spec { requires [nonEmpty]: int.le(1, Sequence.length(xs)); }
{
  if (Sequence.contains(xs, 3)) {
    assert [first_is_3]: Sequence.select(xs, 0) == 3;
  }
};
#end

/--
info: cvc5 Core.CELMode.off off: [assert_first_is_3_calls_Sequence.select_0 ✅ pass, first_is_3 ❓ unknown]
cvc5 Core.CELMode.off search: [assert_first_is_3_calls_Sequence.select_0 ✅ pass, first_is_3 ❌ fail]
cvc5 Core.CELMode.gating off: [assert_first_is_3_calls_Sequence.select_0 ✅ pass, first_is_3 ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'nonEmpty', which the counterexample breaks)]
cvc5 Core.CELMode.gating search: [assert_first_is_3_calls_Sequence.select_0 ✅ pass, first_is_3 ❌ fail]
z3 Core.CELMode.off off: [assert_first_is_3_calls_Sequence.select_0 ✅ pass, first_is_3 ❓ unknown]
z3 Core.CELMode.off search: [assert_first_is_3_calls_Sequence.select_0 ✅ pass, first_is_3 ❌ fail]
z3 Core.CELMode.gating off: [assert_first_is_3_calls_Sequence.select_0 ✅ pass, first_is_3 ❓ unknown]
z3 Core.CELMode.gating search: [assert_first_is_3_calls_Sequence.select_0 ✅ pass, first_is_3 ❌ fail]
-/
#guard_msgs in
#eval verdicts containsInput

/-- A sequence of datatype values of length one; the assertion fails exactly for `[vint(5)]`. -/
private def datatypeElems :=
#strata
program Core;
datatype Value { vint(vint.v : int), vnone() };
procedure P(xs : Sequence Value)
spec { requires [one]: Sequence.length(xs) == 1; }
{
  var x : Value := Sequence.select(xs, 0);
  assert [not_five]: !(Value..isvint(x) && Value..vint.v!(x) == 5);
};
#end

/--
info: cvc5 Core.CELMode.off off: [init_calls_Sequence.select_0 ✅ pass, not_five ❓ unknown]
cvc5 Core.CELMode.off search: [init_calls_Sequence.select_0 ✅ pass, not_five ❌ fail]
cvc5 Core.CELMode.gating off: [init_calls_Sequence.select_0 ✅ pass, not_five ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'one', which the counterexample breaks)]
cvc5 Core.CELMode.gating search: [init_calls_Sequence.select_0 ✅ pass, not_five ❌ fail]
z3 Core.CELMode.off off: [init_calls_Sequence.select_0 ✅ pass, not_five ❓ unknown]
z3 Core.CELMode.off search: [init_calls_Sequence.select_0 ✅ pass, not_five ❌ fail]
z3 Core.CELMode.gating off: [init_calls_Sequence.select_0 ✅ pass, not_five ❓ unknown]
z3 Core.CELMode.gating search: [init_calls_Sequence.select_0 ✅ pass, not_five ❌ fail]
-/
#guard_msgs in
#eval verdicts datatypeElems

-- The counterexample's sequence reads back as the literal `[vint(5)]`.
/--
info: cvc5: ❌ fail (xs@0, Sequence.build(Sequence.empty<Value>(), vint(5)))
z3: ❌ fail (xs@0, Sequence.build(Sequence.empty<Value>(), vint(5)))
-/
#guard_msgs in
#eval do model datatypeElems "not_five" "cvc5"; model datatypeElems "not_five" "z3"

/-- A callee's contract describes its result as the input with `v` appended; the caller's
    assertion that the last element is not `v` fails. Under `--cel-mode off` the call elimination
    cannot vouch for the model, so the failure reads as `❓ unknown`. -/
private def callContract :=
#strata
program Core;
procedure Append(xs : Sequence int, v : int, out ys : Sequence int)
spec {
  ensures [len]: Sequence.length(ys) == int.add(Sequence.length(xs), 1);
  ensures [last]: Sequence.select(ys, Sequence.length(xs)) == v;
}
{
  ys := Sequence.build(xs, v);
};
procedure Caller(xs : Sequence int, v : int)
{
  var ys : Sequence int;
  call Append(xs, v, out ys);
  assert [last_not_v]: !(Sequence.select(ys, Sequence.length(xs)) == v);
};
#end

/--
info: cvc5 Core.CELMode.off off: [Append_post_last_calls_Sequence.select_0 ✅ pass, len ✅ pass, last ✅ pass, assume_$__callElimAssume_last_4_calls_Sequence.select_0 ✅ pass, assert_last_not_v_calls_Sequence.select_0 ✅ pass, last_not_v ❓ unknown]
cvc5 Core.CELMode.off search: [Append_post_last_calls_Sequence.select_0 ✅ pass, len ✅ pass, last ✅ pass, assume_$__callElimAssume_last_4_calls_Sequence.select_0 ✅ pass, assert_last_not_v_calls_Sequence.select_0 ✅ pass, last_not_v ❓ unknown]
cvc5 Core.CELMode.gating off: [Append_post_last_calls_Sequence.select_0 ✅ pass, len ✅ pass, last ✅ pass, assume_$__callElimAssume_last_4_calls_Sequence.select_0 ✅ pass, assert_last_not_v_calls_Sequence.select_0 ✅ pass, last_not_v ❌ fail]
cvc5 Core.CELMode.gating search: [Append_post_last_calls_Sequence.select_0 ✅ pass, len ✅ pass, last ✅ pass, assume_$__callElimAssume_last_4_calls_Sequence.select_0 ✅ pass, assert_last_not_v_calls_Sequence.select_0 ✅ pass, last_not_v ❌ fail]
z3 Core.CELMode.off off: [Append_post_last_calls_Sequence.select_0 ✅ pass, len ✅ pass, last ✅ pass, assume_$__callElimAssume_last_4_calls_Sequence.select_0 ✅ pass, assert_last_not_v_calls_Sequence.select_0 ✅ pass, last_not_v ❓ unknown]
z3 Core.CELMode.off search: [Append_post_last_calls_Sequence.select_0 ✅ pass, len ✅ pass, last ✅ pass, assume_$__callElimAssume_last_4_calls_Sequence.select_0 ✅ pass, assert_last_not_v_calls_Sequence.select_0 ✅ pass, last_not_v ❓ unknown]
z3 Core.CELMode.gating off: [Append_post_last_calls_Sequence.select_0 ✅ pass, len ✅ pass, last ✅ pass, assume_$__callElimAssume_last_4_calls_Sequence.select_0 ✅ pass, assert_last_not_v_calls_Sequence.select_0 ✅ pass, last_not_v ❓ unknown]
z3 Core.CELMode.gating search: [Append_post_last_calls_Sequence.select_0 ✅ pass, len ✅ pass, last ✅ pass, assume_$__callElimAssume_last_4_calls_Sequence.select_0 ✅ pass, assert_last_not_v_calls_Sequence.select_0 ✅ pass, last_not_v ❌ fail]
-/
#guard_msgs in
#eval verdicts callContract

/-- A map whose values are sequences; the assertion fails when the sequence at `0` is `[5]`. -/
private def mapOfSeqs :=
#strata
program Core;
procedure P(heap : Map int (Sequence int))
spec { requires [one]: Sequence.length(heap[0]) == 1; }
{
  assert [not_five]: !(Sequence.select(heap[0], 0) == 5);
};
#end

-- Under the array theory, the map's value at `0` reads back as the sequence literal `[5]`.
/--
info: cvc5 Core.CELMode.off off: [assert_not_five_calls_Sequence.select_0 ✅ pass, not_five ❓ unknown]
cvc5 Core.CELMode.off search: [assert_not_five_calls_Sequence.select_0 ✅ pass, not_five ❌ fail]
cvc5 Core.CELMode.gating off: [assert_not_five_calls_Sequence.select_0 ✅ pass, not_five ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'one', which the counterexample breaks)]
cvc5 Core.CELMode.gating search: [assert_not_five_calls_Sequence.select_0 ✅ pass, not_five ❌ fail]
z3 Core.CELMode.off off: [assert_not_five_calls_Sequence.select_0 ✅ pass, not_five ❓ unknown]
z3 Core.CELMode.off search: [assert_not_five_calls_Sequence.select_0 ✅ pass, not_five ❌ fail]
z3 Core.CELMode.gating off: [assert_not_five_calls_Sequence.select_0 ✅ pass, not_five ❓ unknown]
z3 Core.CELMode.gating search: [assert_not_five_calls_Sequence.select_0 ✅ pass, not_five ❌ fail]
-/
#guard_msgs in
#eval verdicts mapOfSeqs (arrays := true)

/-! ## Witnesses -/

/-- A cover reachable by any sequence input of length at least one. -/
private def inputCover :=
#strata
program Core;
procedure Put(data : Sequence int)
spec { requires [nonEmpty]: int.le(1, Sequence.length(data)); }
{ cover [consistent]: true; };
#end

/--
info: cvc5 Core.CELMode.off off: [consistent ❓ unknown]
cvc5 Core.CELMode.off search: [consistent ✅ pass]
cvc5 Core.CELMode.gating off: [consistent ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'nonEmpty', which the counterexample breaks)]
cvc5 Core.CELMode.gating search: [consistent ✅ pass]
z3 Core.CELMode.off off: [consistent ❓ unknown]
z3 Core.CELMode.off search: [consistent ✅ pass]
z3 Core.CELMode.gating off: [consistent ❓ unknown]
z3 Core.CELMode.gating search: [consistent ✅ pass]
-/
#guard_msgs in
#eval verdicts inputCover

/-- A cover reached after appending to an input. -/
private def appendCover :=
#strata
program Core;
procedure Put(data : Sequence int)
spec { requires [nonEmpty]: int.le(1, Sequence.length(data)); }
{
  var more : Sequence int := Sequence.build(data, 7);
  cover [appended]: Sequence.select(more, Sequence.length(data)) == 7 &&
    int.le(2, Sequence.length(more));
};
#end

/--
info: cvc5 Core.CELMode.off off: [cover_appended_calls_Sequence.select_0 ✅ pass, appended ❓ unknown]
cvc5 Core.CELMode.off search: [cover_appended_calls_Sequence.select_0 ✅ pass, appended ✅ pass]
cvc5 Core.CELMode.gating off: [cover_appended_calls_Sequence.select_0 ✅ pass, appended ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'nonEmpty', which the counterexample breaks)]
cvc5 Core.CELMode.gating search: [cover_appended_calls_Sequence.select_0 ✅ pass, appended ✅ pass]
z3 Core.CELMode.off off: [cover_appended_calls_Sequence.select_0 ✅ pass, appended ❓ unknown]
z3 Core.CELMode.off search: [cover_appended_calls_Sequence.select_0 ✅ pass, appended ✅ pass]
z3 Core.CELMode.gating off: [cover_appended_calls_Sequence.select_0 ✅ pass, appended ❓ unknown]
z3 Core.CELMode.gating search: [cover_appended_calls_Sequence.select_0 ✅ pass, appended ✅ pass]
-/
#guard_msgs in
#eval verdicts appendCover

/-- A cover no run reaches: no sequence has a negative length, and taking a whole sequence gives
    it back. The first query leaves it undecided, since Core's axioms of `Sequence` do not prove
    the second fact. The encoding's records reach it: a record in a map may have a negative length
    (the facts on the check's inputs do not read map values), and a record taken whole may differ
    from the original outside its range. z3's model-search query answers `sat` with the second
    kind of witness. It reads back as sequences that do not reach the cover, so the VC check
    rejects it and the cover stays undecided. Run under z3 only: cvc5's model-search query runs
    to its time limit, which slows the test. -/
private def unreachedCover :=
#strata
program Core;
procedure P(m : Map int (Sequence int), xs : Sequence int)
spec { requires [two]: Sequence.length(xs) == 2; }
{
  cover [neg]: int.lt(Sequence.length(m[0]), 0) ||
    !(Sequence.take(xs, Sequence.length(xs)) == xs);
};
#end

/--
info: z3 Core.CELMode.off off: [cover_neg_calls_Sequence.take_0 ✅ pass, neg ❓ unknown]
z3 Core.CELMode.off search: [cover_neg_calls_Sequence.take_0 ✅ pass, neg ❓ unknown]
z3 Core.CELMode.gating off: [cover_neg_calls_Sequence.take_0 ✅ pass, neg ❓ unknown]
z3 Core.CELMode.gating search: [cover_neg_calls_Sequence.take_0 ✅ pass, neg ❓ unknown]
-/
#guard_msgs in
#eval verdicts unreachedCover (arrays := true) (solvers := ["z3"])

/-! ## Checks the search does not refute -/

/-- True facts stay proved with the search on. -/
private def trueFacts :=
#strata
program Core;
procedure P(xs : Sequence int, v : int)
{
  var ys : Sequence int := Sequence.build(xs, v);
  assert [len]: Sequence.length(ys) == int.add(Sequence.length(xs), 1);
  assert [last]: Sequence.select(ys, Sequence.length(xs)) == v;
  assert [contains]: Sequence.contains(ys, v);
};
#end

/--
info: cvc5 Core.CELMode.off off: [len ✅ pass, assert_last_calls_Sequence.select_0 ✅ pass, last ✅ pass, contains ✅ pass]
cvc5 Core.CELMode.off search: [len ✅ pass, assert_last_calls_Sequence.select_0 ✅ pass, last ✅ pass, contains ✅ pass]
cvc5 Core.CELMode.gating off: [len ✅ pass, assert_last_calls_Sequence.select_0 ✅ pass, last ✅ pass, contains ✅ pass]
cvc5 Core.CELMode.gating search: [len ✅ pass, assert_last_calls_Sequence.select_0 ✅ pass, last ✅ pass, contains ✅ pass]
z3 Core.CELMode.off off: [len ✅ pass, assert_last_calls_Sequence.select_0 ✅ pass, last ✅ pass, contains ❓ unknown]
z3 Core.CELMode.off search: [len ✅ pass, assert_last_calls_Sequence.select_0 ✅ pass, last ✅ pass, contains ❓ unknown]
z3 Core.CELMode.gating off: [len ✅ pass, assert_last_calls_Sequence.select_0 ✅ pass, last ✅ pass, contains ❓ unknown]
z3 Core.CELMode.gating search: [len ✅ pass, assert_last_calls_Sequence.select_0 ✅ pass, last ✅ pass, contains ❓ unknown]
-/
#guard_msgs in
#eval verdicts trueFacts

/-- Taking a whole sequence gives the sequence back. This holds of lists, but Core's axioms of
    `Sequence` do not prove it, and the search's `unsat` is not used: the check stays
    undecided. -/
private def wholeTake :=
#strata
program Core;
procedure P(xs : Sequence int)
spec { requires [two]: Sequence.length(xs) == 2; }
{
  assert [whole]: Sequence.take(xs, Sequence.length(xs)) == xs;
};
#end

/--
info: cvc5 Core.CELMode.off off: [assert_whole_calls_Sequence.take_0 ✅ pass, whole ❓ unknown]
cvc5 Core.CELMode.off search: [assert_whole_calls_Sequence.take_0 ✅ pass, whole ❓ unknown]
cvc5 Core.CELMode.gating off: [assert_whole_calls_Sequence.take_0 ✅ pass, whole ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'two', which the counterexample breaks)]
cvc5 Core.CELMode.gating search: [assert_whole_calls_Sequence.take_0 ✅ pass, whole ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'two', which the counterexample breaks)]
z3 Core.CELMode.off off: [assert_whole_calls_Sequence.take_0 ✅ pass, whole ❓ unknown]
z3 Core.CELMode.off search: [assert_whole_calls_Sequence.take_0 ✅ pass, whole ❓ unknown]
z3 Core.CELMode.gating off: [assert_whole_calls_Sequence.take_0 ✅ pass, whole ❓ unknown]
z3 Core.CELMode.gating search: [assert_whole_calls_Sequence.take_0 ✅ pass, whole ❓ unknown]
-/
#guard_msgs in
#eval verdicts wholeTake

/-- The first element of a sequence of two, taken, is the sequence of that element, so `differ`
    is false: the search finds a counterexample. -/
private def takeDiffers :=
#strata
program Core;
procedure P(xs : Sequence int)
spec { requires [two]: Sequence.length(xs) == 2; }
{
  assert [differ]: !(Sequence.take(xs, 1) ==
    Sequence.build(Sequence.empty<int>(), Sequence.select(xs, 0)));
};
#end

/--
info: cvc5 Core.CELMode.off off: [assert_differ_calls_Sequence.take_0 ✅ pass, assert_differ_calls_Sequence.select_1 ✅ pass, differ ❓ unknown]
cvc5 Core.CELMode.off search: [assert_differ_calls_Sequence.take_0 ✅ pass, assert_differ_calls_Sequence.select_1 ✅ pass, differ ❌ fail]
cvc5 Core.CELMode.gating off: [assert_differ_calls_Sequence.take_0 ✅ pass, assert_differ_calls_Sequence.select_1 ✅ pass, differ ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'two', which the counterexample breaks)]
cvc5 Core.CELMode.gating search: [assert_differ_calls_Sequence.take_0 ✅ pass, assert_differ_calls_Sequence.select_1 ✅ pass, differ ❌ fail]
z3 Core.CELMode.off off: [assert_differ_calls_Sequence.take_0 ✅ pass, assert_differ_calls_Sequence.select_1 ✅ pass, differ ❓ unknown]
z3 Core.CELMode.off search: [assert_differ_calls_Sequence.take_0 ✅ pass, assert_differ_calls_Sequence.select_1 ✅ pass, differ ❌ fail]
z3 Core.CELMode.gating off: [assert_differ_calls_Sequence.take_0 ✅ pass, assert_differ_calls_Sequence.select_1 ✅ pass, differ ❓ unknown]
z3 Core.CELMode.gating search: [assert_differ_calls_Sequence.take_0 ✅ pass, assert_differ_calls_Sequence.select_1 ✅ pass, differ ❌ fail]
-/
#guard_msgs in
#eval verdicts takeDiffers

/-- An axiom quantifies over a datatype with a sequence field, and the assertion is false: it stays
    undecided. Under cvc5 its encoding is not asked, since it quantifies over records. Under z3
    the encoded obligation has a model, which the VC check cannot confirm: it does not evaluate
    the quantified axiom. -/
private def boxAxiom :=
#strata
program Core;
datatype Box { MkBox(contents : Sequence int) };
axiom [nonNeg]: forall b : Box :: int.le(0, Sequence.length(Box..contents(b)));
procedure P(x : int)
{
  assert [wrong]: Sequence.length(Sequence.build(Sequence.empty<int>(), x)) == 2;
};
#end

/--
info: cvc5 Core.CELMode.off off: [wrong ❓ unknown]
cvc5 Core.CELMode.off search: [wrong ❓ unknown]
cvc5 Core.CELMode.gating off: [wrong ❓ unknown (counterexample not confirmed)]
cvc5 Core.CELMode.gating search: [wrong ❓ unknown (counterexample not confirmed)]
z3 Core.CELMode.off off: [wrong ❓ unknown]
z3 Core.CELMode.off search: [wrong ❓ unknown]
z3 Core.CELMode.gating off: [wrong ❓ unknown]
z3 Core.CELMode.gating search: [wrong ❓ unknown]
-/
#guard_msgs in
#eval verdicts boxAxiom

/-! ## One check, several paths -/

/-- Under `--vcgen symexec:per-path` a check has one obligation per path, all of one label; the
    search asks each path's own obligation. The assertion holds on the path where `b` holds and
    fails on the other one for `xs == [0]`: the search finds that path's counterexample. -/
private def perPath :=
#strata
program Core;
procedure B(xs : Sequence int, b : bool)
spec { requires [one]: Sequence.length(xs) == 1; }
{
  var c : bool := Sequence.contains(xs, 0);
  if (b) {
    c := false;
  }
  assert [M]: !c || Sequence.select(xs, 0) == 3;
};
#end

/-- The verdicts of `pgm` under `--vcgen symexec:per-path` and cvc5, without and with the
    search. -/
private def perPathVerdicts (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for search in [Core.ModelSearchMode.off, .afterUnknown] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      solver := "cvc5", vcgen := .symexec .never, modelSearch := search })
    let name := match search with | .off => "off" | .afterUnknown => "search"
    IO.println s!"{name}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: off: [assert_M_calls_Sequence.select_0 ✅ pass, M ❓ unknown (pass on 1 path, unknown on 1 path)]
search: [assert_M_calls_Sequence.select_0 ✅ pass, M ❌ fail (fail on 1 path, pass on 1 path)]
-/
#guard_msgs in
#eval perPathVerdicts perPath

/-! ## The search and other run options -/

open Core.Sarif (sarifMessage)

/-- The results of `pgm` under `solver` with the search on and the options changed by `f`: each
    check's outcome, whether the run asked it, whether it passes, and its SARIF message. -/
private def withOptions (pgm : StrataDDM.SourcedProgram) (solver : String)
    (f : Core.VerifyOptions → Core.VerifyOptions) : IO Unit := do
  let rs ← Core.verify pgm (options := f { Core.VerifyOptions.quiet with
    solver, modelSearch := .afterUnknown })
  for r in rs do
    let sarif := match r.outcome with
      | .ok o => sarifMessage r o
      | .error _ => ""
    IO.println
      s!"{solver} {r.obligation.label} {r.formatOutcome} asked={r.notChecked.isNone} \
        passes={r.passes}"
    IO.println s!"  sarif: {sarif}"

/-- A failing assertion, then a cover after it. -/
private def failThenCover :=
#strata
program Core;
procedure P(x : int, y : int) {
  var s : Sequence int := Sequence.build(Sequence.build(Sequence.empty<int>(), x), y);
  assert [second_not_5]: !(Sequence.select(s, 1) == 5);
  cover [reach]: Sequence.select(s, 0) == 4;
};
#end

-- The SARIF message shows the counterexample the search found.
/--
info: cvc5 assert_second_not_5_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
cvc5 second_not_5 ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 0) (y@1, 5)
z3 assert_second_not_5_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
z3 second_not_5 ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 0) (y@1, 5)
-/
#guard_msgs in
#eval do withOptions buildAssert "cvc5" id; withOptions buildAssert "z3" id

-- With `--stop-on-first-error`, the search does not ask the checks the run did not ask.
/--
info: cvc5 assert_second_not_5_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
cvc5 second_not_5 ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 0) (y@1, 5)
cvc5 cover_reach_calls_Sequence.select_0 ❓ not checked: the run stopped after second_not_5 asked=false passes=false
  sarif: Unknown (solver timeout or incomplete)
cvc5 reach ❓ not checked: the run stopped after second_not_5 asked=false passes=false
  sarif: Unknown (solver timeout or incomplete)
z3 assert_second_not_5_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
z3 second_not_5 ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 0) (y@1, 5)
z3 cover_reach_calls_Sequence.select_0 ❓ not checked: the run stopped after second_not_5 asked=false passes=false
  sarif: Unknown (solver timeout or incomplete)
z3 reach ❓ not checked: the run stopped after second_not_5 asked=false passes=false
  sarif: Unknown (solver timeout or incomplete)
-/
#guard_msgs in
#eval do
  withOptions failThenCover "cvc5" ({ · with stopOnFirstError := true })
  withOptions failThenCover "z3" ({ · with stopOnFirstError := true })

/-- `buildAssert` with an axiom it does not read, which axiom pruning drops. -/
private def prunedAxiom :=
#strata
program Core;
function g(n : int) : int { int.add(n, 1) }
axiom [g0]: g(0) == 1;
procedure P(x : int, y : int)
{
  var s : Sequence int := Sequence.build(Sequence.build(Sequence.empty<int>(), x), y);
  assert [second_not_5]: !(Sequence.select(s, 1) == 5);
};
#end

-- Under axiom pruning, the search asks the check on its obligation with every axiom, and the
-- VC check reads them all, so its counterexample is reported.
/--
info: cvc5 assert_second_not_5_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
cvc5 second_not_5 ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 0) (y@1, 5)
z3 assert_second_not_5_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
z3 second_not_5 ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 0) (y@1, 5)
-/
#guard_msgs in
#eval do
  withOptions prunedAxiom "cvc5" ({ · with removeIrrelevantAxioms := .Precise })
  withOptions prunedAxiom "z3" ({ · with removeIrrelevantAxioms := .Precise })

/-- `prunedAxiom` with the check's label in two procedures. -/
private def prunedSharedLabel :=
#strata
program Core;
function g(n : int) : int { int.add(n, 1) }
axiom [g0]: g(0) == 1;
procedure P(x : int, y : int)
{
  var s : Sequence int := Sequence.build(Sequence.build(Sequence.empty<int>(), x), y);
  assert [a]: !(Sequence.select(s, 1) == 5);
};
procedure R(x : int, y : int)
{
  var s : Sequence int := Sequence.build(Sequence.build(Sequence.empty<int>(), x), y);
  assert [a]: !(Sequence.select(s, 0) == 7);
};
#end

-- Under axiom pruning, each check is asked on its own obligation with every axiom, also when two
-- checks share a label: their obligations differ in their metadata.
/--
info: cvc5 assert_a_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
cvc5 a ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 0) (y@1, 5)
cvc5 assert_a_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
cvc5 a ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 7) (y@1, 0)
z3 assert_a_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
z3 a ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 0) (y@1, 5)
z3 assert_a_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
z3 a ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 7) (y@1, 0)
-/
#guard_msgs in
#eval do
  withOptions prunedSharedLabel "cvc5" ({ · with removeIrrelevantAxioms := .Precise })
  withOptions prunedSharedLabel "z3" ({ · with removeIrrelevantAxioms := .Precise })

/-- A check after a branch, which fails on one of its two paths only, with an axiom it does not
    read. -/
private def prunedPaths :=
#strata
program Core;
function g(n : int) : int { int.add(n, 1) }
axiom [g0]: g(0) == 1;
procedure P(x : int, y : int)
{
  var s : Sequence int := Sequence.build(Sequence.empty<int>(), y);
  var t : int := 0;
  if (int.lt(x, 0)) { t := 1; } else { t := 2; }
  assert [a]: !(Sequence.select(s, 0) == 5 && t == 1);
};
#end

-- Under axiom pruning and `--vcgen symexec:per-path`, the two paths' obligations share a label,
-- metadata and goal; each path is asked on its own obligation with every axiom, told apart from
-- the other by its branch assumption.
/--
info: cvc5 assert_a_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
cvc5 a ❌ fail (fail on 1 path, pass on 1 path) asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: ($__sym0_y_1, 5) ($__sym0_x_0, int.neg(1))
z3 assert_a_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
z3 a ❌ fail (fail on 1 path, pass on 1 path) asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: ($__sym0_y_1, 5) ($__sym0_x_0, int.neg(1))
-/
#guard_msgs in
#eval do
  let perPathPruned (o : Core.VerifyOptions) : Core.VerifyOptions :=
    { o with removeIrrelevantAxioms := .Precise, vcgen := .symexec .never }
  withOptions prunedPaths "cvc5" perPathPruned
  withOptions prunedPaths "z3" perPathPruned

/-- A cover only the model search reaches, then an assertion that fails at `x = y = 7`. -/
private def coverThenFail :=
#strata
program Core;
procedure P(x : int, y : int)
{
  var s : Sequence int := Sequence.build(Sequence.build(Sequence.empty<int>(), x), y);
  cover [reach]: Sequence.select(s, 0) == 4;
  assert [later]: !(x == 7 && y == 7);
};
#end

-- Under `--stop-on-first-error` the first pass stops at `reach`, which it leaves undecided; once
-- the model search reaches it, the run asks `later`, as it would without the stop.
/--
info: cvc5 cover_reach_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
cvc5 reach ✅ pass asked=true passes=true
  sarif: Can be true, unknown if always true
cvc5 later ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 7) (y@1, 7)
z3 cover_reach_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
z3 reach ✅ pass asked=true passes=true
  sarif: Can be true, unknown if always true
z3 later ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 7) (y@1, 7)
-/
#guard_msgs in
#eval do
  let stop (o : Core.VerifyOptions) : Core.VerifyOptions := { o with stopOnFirstError := true }
  withOptions coverThenFail "cvc5" stop
  withOptions coverThenFail "z3" stop

-- The incremental back end gives the same results: the obligations its walk did not ask are
-- asked as the default back end asks them.
/--
info: cvc5 cover_reach_calls_Sequence.select_0 ✅ pass asked=true passes=true
  sarif: Always true if reached, reachability unknown
cvc5 reach ✅ pass asked=true passes=true
  sarif: Can be true, unknown if always true
cvc5 later ❌ fail asked=true passes=false
  sarif: Can be false and is reachable, unknown if always false with counterexample: (x@0, 7) (y@1, 7)
-/
#guard_msgs in
#eval do
  let stop (o : Core.VerifyOptions) : Core.VerifyOptions :=
    { o with stopOnFirstError := true, incremental := true }
  withOptions coverThenFail "cvc5" stop

/-! ## The reported model and the query files -/

/-- A cover over a built sequence, reached when `x` is `9`. -/
private def coverNine :=
#strata
program Core;
procedure P(x : int, y : int)
{
  var s : Sequence int := Sequence.build(Sequence.build(Sequence.empty<int>(), x), y);
  cover [nine]: Sequence.select(s, 0) == 9;
};
#end

-- Under `--check-level full` both checks are asked; the model reported for a cover is the
-- satisfiability check's, so it reaches the cover (`x = 9`), and for an assertion the validity
-- check's, a counterexample (`y = 5`).
/--
info: cvc5: ✅ satisfiable and reachable from declaration entry (x@0, 9) (y@1, 0)
cvc5: 🔶 can be both true and false and is reachable from declaration entry (x@0, 0) (y@1, 5)
z3: ✅ satisfiable and reachable from declaration entry (x@0, 9) (y@1, 0)
z3: 🔶 can be both true and false and is reachable from declaration entry (x@0, 0) (y@1, 5)
-/
#guard_msgs in
#eval do
  for solver in ["cvc5", "z3"] do
    let rs ← Core.verify coverNine (options := { Core.VerifyOptions.quiet with
      solver, modelSearch := .afterUnknown, checkLevel := .full })
    for r in rs do
      if r.obligation.label == "nine" then
        IO.println s!"{solver}: {r.formatOutcome} {(toString r.lexprModel.format).trimAsciiEnd}"
    let rs ← Core.verify buildAssert (options := { Core.VerifyOptions.quiet with
      solver, modelSearch := .afterUnknown, checkLevel := .full })
    for r in rs do
      if r.obligation.label == "second_not_5" then
        IO.println s!"{solver}: {r.formatOutcome} {(toString r.lexprModel.format).trimAsciiEnd}"

/-- A failing assertion whose counterexample needs no value of `xs`. -/
private def selectOrContains :=
#strata
program Core;
procedure P(xs : Sequence int, ys : Sequence int)
spec { requires [one]: Sequence.length(ys) == 1; }
{
  assert [b]: !(Sequence.select(ys, 0) == 5) || Sequence.contains(xs, 4);
};
#end

-- A value the model search's answer gives that does not read back as a sequence is left out of
-- the model, and its variable reported missing.
/--
info: cvc5: ❌ fail (ys@1, Sequence.build(Sequence.empty<int>(), 5)) (xs@0, Sequence.empty<int>()) missing=[]
z3: ❌ fail (ys@1, Sequence.build(Sequence.empty<int>(), 5)) missing=[xs@0]
-/
#guard_msgs in
#eval do
  for solver in ["cvc5", "z3"] do
    let rs ← Core.verify selectOrContains (options := { Core.VerifyOptions.quiet with
      solver, modelSearch := .afterUnknown })
    for r in rs do
      if r.obligation.label == "b" then
        IO.println s!"{solver}: {r.formatOutcome} {(toString r.lexprModel.format).trimAsciiEnd} \
          missing={r.modelMissing}"

/-- Equalities of sequences that fail, in the goal and in an assumption, and one that is assumed. -/
private def seqEqualities :=
#strata
program Core;
procedure P(xs : Sequence int, ys : Sequence int, zs : Sequence int)
spec { requires [same]: xs == ys; requires [differ]: !(ys == zs); }
{
  assert [eqEmpty]: xs == Sequence.empty<int>();
  assert [eqZs]: xs == zs;
};
#end

-- An equality of sequences that can fail compares the records in range, so that records that
-- stand for the same list count as equal; one that is assumed compares the records. The first
-- query decides `eqZs`, with sequences of an uninterpreted sort.
/--
info: cvc5 eqEmpty: ❌ fail (xs@0, Sequence.build(Sequence.empty<int>(), 0)) (ys@1, Sequence.build(Sequence.empty<int>(), 0)) (zs@2, Sequence.build(Sequence.build(Sequence.empty<int>(), 1), 0))
cvc5 eqZs: ❌ fail (xs@0, |@(Sequence Int)_0|) (zs@2, |@(Sequence Int)_1|) (ys@1, |@(Sequence Int)_0|)
z3 eqEmpty: ❌ fail (xs@0, Sequence.build(Sequence.empty<int>(), 4)) (ys@1, Sequence.build(Sequence.empty<int>(), 4)) (zs@2, Sequence.empty<int>())
z3 eqZs: ❌ fail (xs@0, Sequence!val!0) (zs@2, Sequence!val!1) (ys@1, Sequence!val!0)
-/
#guard_msgs in
#eval do
  for solver in ["cvc5", "z3"] do
    let rs ← Core.verify seqEqualities (options := { Core.VerifyOptions.quiet with
      solver, modelSearch := .afterUnknown })
    for r in rs do
      IO.println s!"{solver} {r.obligation.label}: {r.formatOutcome} \
        {(toString r.lexprModel.format).trimAsciiEnd}"

-- With `--vc-directory`, a model-search query is written to a file of its own kind
-- (`<label>_<n>.model-search.smt2`), apart from the check's own query.
/--
info: [second_not_5_0.smt2, second_not_5_1.model-search.smt2]
-/
#guard_msgs in
#eval do
  let dir ← IO.FS.createTempDir
  try
    let _ ← Core.verify buildAssert (options := { Core.VerifyOptions.quiet with
      solver := "cvc5", modelSearch := .afterUnknown, vcDirectory := some dir })
    let names ← (← dir.readDir).mapM fun e => pure e.fileName
    IO.println (names.toList.mergeSort (· ≤ ·))
  finally
    IO.FS.removeDirAll dir

-- With `--lean-directory`, a check is exported with the answer the run reports for it, after
-- the model search: under the default scope, a check the search refutes gets no file; under
-- `all`, its file states the counterexample's answer.
/--
info: undecided: []
all: [second_not_5 exported sat (the solver found a counterexample)]
-/
#guard_msgs in
#eval do
  for scope in [Core.LeanExport.Scope.undecided, .all] do
    let dir ← IO.FS.createTempDir
    try
      let events ← IO.mkRef (#[] : Array String)
      let observe (e : Core.LeanExport.Event) : IO Unit :=
        events.modify (·.push s!"{e.label} {e.stage}")
      let config : Core.LeanExport.ExportConfig := { directory := dir, scope := scope, observe }
      let _ ← Core.verify buildAssert (options := { Core.VerifyOptions.quiet with
        solver := "cvc5", modelSearch := .afterUnknown, leanExport := some config })
      let answers ← (← dir.readDir).toList.filterMapM fun (e : IO.FS.DirEntry) => do
        let tag := "Solver's answer: "
        let lines : Array String ← IO.FS.lines e.path
        pure (lines.findSome? fun (l : String) => (l.splitOn tag)[1]?)
      let evs : List String := (← events.get).toList
      let shown := (evs.zip answers).map fun ((e, a) : String × String) => s!"{e} {a}"
      let name := if scope == Core.LeanExport.Scope.all then "all" else "undecided"
      IO.println s!"{name}: {shown}"
    finally
      IO.FS.removeDirAll dir

/-- A check whose query pruning leaves `sat`, which stays undecided with every axiom. -/
private def prunedUndecided :=
#strata
program Core;
function f(x : int) : int;
axiom [hard]: forall x : int :: int.lt(f(int.add(x, 1)), f(x)) && int.gt(f(x), int.mul(x, x));
procedure P (x : int) {
  assert [usesF]: int.gt(f(0), 0);
  assert [other]: x == 3;
};
#end

-- Under pruning, a pruned `sat` asked again with every axiom that stays undecided is exported
-- with the answer of that second check, with the model search on as with it off.
/--
info: Core.IrrelevantAxiomsMode.Off Core.ModelSearchMode.off: [other exported]
Core.IrrelevantAxiomsMode.Off Core.ModelSearchMode.afterUnknown: [other exported]
Core.IrrelevantAxiomsMode.Precise Core.ModelSearchMode.off: [other exported]
Core.IrrelevantAxiomsMode.Precise Core.ModelSearchMode.afterUnknown: [other exported]
Core.IrrelevantAxiomsMode.Aggressive Core.ModelSearchMode.off: [other exported]
Core.IrrelevantAxiomsMode.Aggressive Core.ModelSearchMode.afterUnknown: [other exported]
-/
#guard_msgs in
#eval do
  for prune in [Core.IrrelevantAxiomsMode.Off, .Precise, .Aggressive] do
    for search in [Core.ModelSearchMode.off, .afterUnknown] do
      let dir ← IO.FS.createTempDir
      try
        let events ← IO.mkRef (#[] : Array String)
        let observe (e : Core.LeanExport.Event) : IO Unit :=
          events.modify (·.push s!"{e.label} {e.stage}")
        let config : Core.LeanExport.ExportConfig := { directory := dir, observe }
        let _ ← Core.verify prunedUndecided (options := { Core.VerifyOptions.quiet with
          solver := "z3", modelSearch := search, removeIrrelevantAxioms := prune,
          leanExport := some config })
        IO.println s!"{repr prune} {repr search}: {(← events.get).toList}"
      finally
        IO.FS.removeDirAll dir

/-- A sequence built in 30 steps, read at a symbolic index and searched with `contains`. -/
private def longChain :=
#strata
program Core;
procedure P(i : int, x : int)
spec { requires [r]: int.le(0, i) && int.lt(i, 30); }
{
  var s : Sequence int :=
    Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(
    Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(
    Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(
    Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(
    Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(
    Sequence.empty<int>()
    , int.add(x, 0)), int.add(x, 1)), int.add(x, 2)), int.add(x, 3)), int.add(x, 4))
    , int.add(x, 5)), int.add(x, 6)), int.add(x, 7)), int.add(x, 8)), int.add(x, 9))
    , int.add(x, 10)), int.add(x, 11)), int.add(x, 12)), int.add(x, 13)), int.add(x, 14))
    , int.add(x, 15)), int.add(x, 16)), int.add(x, 17)), int.add(x, 18)), int.add(x, 19))
    , int.add(x, 20)), int.add(x, 21)), int.add(x, 22)), int.add(x, 23)), int.add(x, 24))
    , int.add(x, 25)), int.add(x, 26)), int.add(x, 27)), int.add(x, 28)), int.add(x, 29));
  assert [atI]: !(Sequence.select(s, i) == x);
  assert [has]: !Sequence.contains(s, int.add(x, 3));
};
#end

-- A rule that uses an argument more than once copies a variable: each value of an encoded type
-- is named before the rewrite (`ModelSearchEncoding.nameObligation`), so the encoded obligation
-- of a long build chain stays small and its counterexamples are found.
/--
info: cvc5 atI: ❌ fail
cvc5 has: ❌ fail
z3 atI: ❌ fail
z3 has: ❌ fail
-/
#guard_msgs in
#eval do
  for solver in ["cvc5", "z3"] do
    let rs ← Core.verify longChain (options := { Core.VerifyOptions.quiet with
      solver, modelSearch := .afterUnknown })
    for r in rs do
      if r.obligation.label == "atI" || r.obligation.label == "has" then
        IO.println s!"{solver} {r.obligation.label}: {r.formatOutcome}"

section Budget
open Lambda Core.ModelSearchEncoding Core.ModelSearchEncoding.Build

/-- `Sequence.build(s, v)` over sequences of integers. -/
private def buildOf (s v : Core.Expression.Expr) : Core.Expression.Expr :=
  app (op "Sequence.build" (arr [.tcons "Sequence" [.int], .int] (.tcons "Sequence" [.int]))) [s, v]

-- A value that reads a bound variable cannot be named: a quantifier over a sequence built from
-- its variable in 14 steps rewrites to a tree above `maxRewrittenSize`, which `run` refuses.
#guard
  let s : Core.Expression.Expr := .fvar loc ⟨"s", ()⟩ (some (.tcons "Sequence" [.int]))
  let body := (List.range 14).foldl (fun acc _ => buildOf acc (.bvar loc 0)) s
  let len := app (op "Sequence.length" (arr [.tcons "Sequence" [.int]] .int)) [body]
  let e : Core.Expression.Expr :=
    .quant loc .all "j" (some .int) (LExpr.noTrigger loc) (.eq loc len (int 14))
  let wf := Core.SeqRecordRewrite.encoding.wf []
  let info : ProgramInfo :=
    { base := id, foreign := fun _ => false, wf }
  (run Core.SeqRecordRewrite.encoding info e).isNone

-- A rule that lifts an argument under a binder does not fire on an argument over the bound: a
-- `contains` over a sequence built from a quantifier's variable in 12 steps is refused at once.
#guard
  let s : Core.Expression.Expr := .fvar loc ⟨"s", ()⟩ (some (.tcons "Sequence" [.int]))
  let built := (List.range 12).foldl (fun acc _ => buildOf acc (.bvar loc 0)) s
  let has := app (op "Sequence.contains" (arr [.tcons "Sequence" [.int], .int] .bool))
    [built, int 0]
  let e : Core.Expression.Expr := .quant loc .all "j" (some .int) (LExpr.noTrigger loc) has
  let wf := Core.SeqRecordRewrite.encoding.wf []
  let info : ProgramInfo :=
    { base := id, foreign := fun _ => false, wf }
  (run Core.SeqRecordRewrite.encoding info e).isNone

end Budget

/-- A lookup nested 8 deep: each index is a lookup in the same sequence. -/
private def nestedSelect :=
#strata
program Core;
procedure P(s : Sequence int, i : int)
spec { requires [len]: Sequence.length(s) == 3; }
{
  assert [deep]: !(
      Sequence.select(s, Sequence.select(s, Sequence.select(s, Sequence.select(s, 
      Sequence.select(s, Sequence.select(s, Sequence.select(s, Sequence.select(s, 
      i
      )))))))) == 2);
};
#end

-- A rule copies the arguments of the operations it rewrites, of any type: the index of a lookup
-- is named too, so a deeply nested lookup stays small; cvc5 finds its counterexample.
/--
info: cvc5 deep: ❌ fail
z3 deep: ❓ unknown
-/
#guard_msgs in
#eval do
  for solver in ["cvc5", "z3"] do
    let rs ← Core.verify nestedSelect (options := { Core.VerifyOptions.quiet with
      solver, modelSearch := .afterUnknown })
    for r in rs do
      if r.obligation.label == "deep" then
        IO.println s!"{solver} {r.obligation.label}: {r.formatOutcome}"

/-- A function whose body rewrites to a tree above the bound, beside a check the search decides. -/
private def largeFunction :=
#strata
program Core;
function grow(s : Sequence int) : Sequence int {
  Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(
  Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(Sequence.build(
  s
  , 0), 1), 2), 3), 4), 5)
  , 6), 7), 8), 9), 10), 11)
}
procedure P(xs : Sequence int)
spec {
  requires [one]: Sequence.length(xs) == 1;
  requires [grows]: Sequence.length(grow(xs)) == 13;
}
{
  assert [notFive]: !(Sequence.select(xs, 0) == 5);
};
#end

-- A function whose body does not rewrite keeps only its signature in the encoded program, which
-- allows more models; the search still runs for the program's checks.
/--
info: cvc5 notFive: ❌ fail
z3 notFive: ❌ fail
-/
#guard_msgs in
#eval do
  for solver in ["cvc5", "z3"] do
    let rs ← Core.verify largeFunction (options := { Core.VerifyOptions.quiet with
      solver, modelSearch := .afterUnknown })
    for r in rs do
      if r.obligation.label == "notFive" then
        IO.println s!"{solver} {r.obligation.label}: {r.formatOutcome}"

section Naming
open Lambda Core.ModelSearchEncoding Core.ModelSearchEncoding.Build

/-- The sequence type of the naming tests. -/
private def seqInt : LMonoTy := .tcons "Sequence" [.int]

/-- `Sequence.select(s, i)` over sequences of integers. -/
private def selectOf (s i : Core.Expression.Expr) : Core.Expression.Expr :=
  app (op "Sequence.select" (arr [seqInt, .int] .int)) [s, i]

/-- An obligation that reads `s[s[i]]` in an assumption and in its goal. -/
private def twiceRead : Imperative.ProofObligation Core.Expression :=
  let s : Core.Expression.Expr := .fvar loc ⟨"s", ()⟩ (some seqInt)
  let i : Core.Expression.Expr := .fvar loc ⟨"i", ()⟩ (some .int)
  let inner := selectOf s (selectOf s i)
  { label := "t", property := .assert, metadata := default,
    assumptions := [[.assumption "a" (.eq loc inner (int 1)) default]],
    obligation := .eq loc inner (int 2) }

/-- The naming info of the sequence encoding, for a program with no datatypes. -/
private def seqInfo : ProgramInfo :=
  let wf := Core.SeqRecordRewrite.encoding.wf []
  { base := id, foreign := fun _ => false, wf }

/-- The definitions an obligation's naming adds. -/
private def namedDefs (ob : Imperative.ProofObligation Core.Expression) :
    List (Imperative.PathConditionEntry Core.Expression) :=
  ob.assumptions.flatten.filter (· matches .varDecl ..)

-- `s[i]`, the index of the outer lookup, is named once, and the assumption and the goal both
-- read that name.
#guard (namedDefs (nameObligation Core.SeqRecordRewrite.encoding seqInfo twiceRead)).length == 1

-- Substituting each definition back, newest first, gives the obligation's own expressions.
#guard
  let named := nameObligation Core.SeqRecordRewrite.encoding seqInfo twiceRead
  let defs := (namedDefs named).filterMap fun
    | .varDecl n _ (.det e) => some (n, e)
    | _ => none
  let unname (e : Core.Expression.Expr) : Core.Expression.Expr :=
    defs.reverse.foldl (fun acc (n, d) => LExpr.substFvar acc n d) e
  let rest := named.assumptions.flatten.filterMap fun
    | .assumption _ e _ => some (unname e)
    | _ => none
  rest.length == 1 &&
    LExpr.beqIgnoringMetadata (rest.headD (int 0)) (.eq loc (selectOf
      (.fvar loc ⟨"s", ()⟩ (some seqInt)) (selectOf (.fvar loc ⟨"s", ()⟩ (some seqInt))
        (.fvar loc ⟨"i", ()⟩ (some .int)))) (int 1)) &&
    LExpr.beqIgnoringMetadata (unname named.obligation) twiceRead.obligation

end Naming

-- A model-search query to cvc5 keeps the per-megabyte allowance for reading its file on top of
-- its wall-clock limit; another run with a wall-clock limit has the limit as given.
open Core.SMT (cvc5ReadMsPerMB) in
#guard cvc5ReadMsPerMB { Core.VerifyOptions.quiet with
  solverWallClockLimit := 2000, modelSearchQuery := true } == 6000
open Core.SMT (cvc5ReadMsPerMB) in
#guard cvc5ReadMsPerMB { Core.VerifyOptions.quiet with solverWallClockLimit := 2000 } == 0

/-! ## Every sequence operation has a rewrite -/

-- Every function of Core's factory whose declared type mentions `Sequence` is a sequence
-- operation the rewrite defines at its number of arguments (`SeqRecordRewrite.opTerm`). A new
-- function over sequences fails this check until the rewrite defines it; a new kind of sequence
-- operation (`SeqOpKind`) fails to compile `opTerm`, whose match has no catch-all case.
#guard Core.Factory.toArray.all fun f =>
  let tys := f.output :: f.inputs.map (·.2)
  !tys.any Core.SeqRecordRewrite.mentionsSequence ||
    match Core.CoreOp.ofString f.name.name with
    | .seq k =>
      let args := f.inputs.map fun _ => Core.ModelSearchEncoding.Build.int 0
      (Core.SeqRecordRewrite.opTerm k .int args).isSome
    | _ => false

end Strata.ModelSearchSequenceTest

end
