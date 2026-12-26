/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core.SarifOutput
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # Counterexamples of CFG bodies under `--cel-mode gating`

Under `--vcgen symexec`, a check that a procedure with a CFG body holds lifts across symbolic
execution to that procedure's bracketed CFG (`Core.VCResult.liftAcross?`), and the reconstruction
gate reads whether that CFG outcome is `Fail`. Each test prints, per check, the verdict under
`--cel-mode gating`, once with every path its own obligation (`never`) and once with paths
merged (`always`), and the lift's outcome: at a CFG or at a statement unit, and whether it is
`Fail`.

* `straight`: a CFG body without calls or loops whose assertion fails: the CFG lift confirms it.
* `withCall` and `withLoop`: a failure after a call or a loop. The CFG back-links of call
  elimination and CFG loop elimination rerun the body with its call and its loop, so a real
  failure is confirmed.
* `entryFails` and `maintainFails`: a loop invariant that fails on entry, and one that fails
  after an iteration. CFG loop elimination's back-link maps its inserted check to the loop's
  invariant at its input (`Core.CFGLinks.loopElimCexLink`), so each failure is confirmed.
* `weakContract` and `weakInvariant`: the solver's model holds only of the callee's contract or
  of the loop's invariant, not of the callee's body or of the loop: the rerun passes the check,
  so the failure is not confirmed.
* `mixed`: a structured and a CFG procedure, each with a failing assertion: each is confirmed,
  the structured one by the statement lift. `srcMarked`: the same with checks whose text
  writes `@[symExecOnlyCheck]`.
* `withCover`: a reachable cover of a CFG body.
* `cfgPoly`: a failing assertion through a call of the generic `idf`. Below monomorphization the
  factory holds only `idf`'s instance, so the rerun at a phase's input extends it by the
  input's functions (`Core.cfgReplayFactory`), and the failure is confirmed.
* `cfgDiv`, `cfgCallPre`, `cfgHavoc`, `cfgCover`: the checks of a CFG body that precondition
  elimination and call elimination add, a `havoc`'s value from the model, and a cover the
  rerun does not reach.
* `lemmaClash`: a false lemma and a failing CFG assertion with the same label and metadata.
  A check with a lemma's id does not lift across to the CFG body (`Core.symExecLemmaId`): the
  two checks are one line, lifted by the statement lift, not by a run of the CFG procedure.
  `lemmaTrue`: the same with a true lemma: the one line fails on the assertion's path, and the
  CFG lift confirms it.

A rerun at the CFG is metered as it runs, within its share of the work budget
(`VerifyOptions.liftWorkBudget`):
`expensiveLoop`, a loop whose body evaluates `fib(12)` on each of its three iterations, fits it,
and the CFG lift confirms `ybig`.

A lift that does not confirm says why (`Core.VCResult.notConfirmedText`). The checks of the
statement lift that are not specific to statements apply to a CFG lift too:
* `nonTerminating`: a recursive function whose termination the run does not prove, declared
  before the procedure, demotes its failure (`Core.VCResults.demoteUnprovedTermination`);
* `externalCall`: a front end's external-call marker in a CFG body keeps the failure unknown
  (`Core.externalCallsAbstractedPhase`);
* `withAxiom`: an axiom declared before the procedure keeps the failure unknown, since the
  values the rerun at the CFG reads are not checked against the program's facts
  (`Core.cfgFactsDemotion`); `noAxiom`, the same program without it, is confirmed.

* `havocAfterCall`: a `havoc` after a call of a bodied callee, in an assertion that fails for
  one value of it. Call elimination replaces the call by a `havoc` of its output, so the run
  below it draws one more value than the run at its input, where the callee's body runs and
  draws none; the `havoc` there takes the value the model gives the output, and the rerun does
  not confirm the failure.
* `nondetLoop`: a loop whose header branches nondeterministically (`goto body, done`). A
  failure before the loop (`neg`) is confirmed. Failures after the loop (`zero`, `small`) stay unknown: their
  rerun at loop elimination's input runs the loop with the choices of the cut loop, which do
  not line up.

`sarif` prints the SARIF counterexample properties of a CFG lift and its per-phase log: the
chain's slices name the values drawn for the procedure's parameters. -/

namespace Strata.CFGCounterexampleGatingTest

private def straight :=
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { branch (int.gt(x, 0)) goto a else goto b; }
  a: { r := x; goto done; }
  b: { r := 0; goto done; }
  done: { check [pos]: int.gt(r, 0); return; }
};
#end

private def withCall :=
#strata
program Core;
procedure Inc(x : int, out y : int)
spec { ensures [inc]: (y == int.add(x, 1)); }
{
  y := int.add(x, 1);
};
procedure Q(x : int, out r : int)
cfg entry {
  entry: { call Inc(x, out r); goto done; }
  done: { check [big]: int.gt(r, 5); return; }
};
#end

private def withLoop :=
#strata
program Core;
procedure L(n : int, out y : int)
spec { requires (int.ge(n, 0)); }
cfg entry {
  entry: { y := 0; goto loop; }
  @[loopInvariant = (int.ge(y, 0))]
  loop: { branch (int.lt(y, n)) goto body else goto done; }
  body: { y := int.add(y, 1); goto loop; }
  done: { check [ybig]: int.gt(y, 3); return; }
};
#end

private def weakContract :=
#strata
program Core;
procedure Grow(x : int, out y : int)
spec { ensures [grows]: int.ge(y, x); }
{
  y := int.add(x, 10);
};
procedure Q(x : int, out r : int)
cfg entry {
  entry: { call Grow(x, out r); goto done; }
  done: { check [far]: int.gt(r, int.add(x, 5)); return; }
};
#end

private def weakInvariant :=
#strata
program Core;
procedure L(n : int, out y : int)
spec { requires (int.ge(n, 0)); }
cfg entry {
  entry: { y := 0; goto loop; }
  @[loopInvariant = (int.ge(y, 0))]
  loop: { branch (int.lt(y, n)) goto body else goto done; }
  body: { y := int.add(y, 1); goto loop; }
  done: { check [exact]: (y == n); return; }
};
#end

private def mixed :=
#strata
program Core;
procedure S(x : int, out r : int)
{
  r := int.sub(x, 1);
  check [spos]: int.gt(r, 0);
};
procedure C(x : int, out r : int)
cfg entry {
  entry: { r := int.add(x, 1); goto done; }
  done: { check [cpos]: int.gt(r, 0); return; }
};
#end

private def withCover :=
#strata
program Core;
procedure V(x : int, out r : int)
cfg entry {
  entry: { branch (int.gt(x, 10)) goto a else goto b; }
  a: { r := x; goto done; }
  b: { r := 0; goto done; }
  done: { cover [big]: int.gt(r, 10); return; }
};
#end

/-- Where the lift of a result ends: at a CFG or at a statement unit, and whether its outcome is
    `Fail`; `pending` when it was not lifted. -/
private def liftKind (r : Core.VCResult) : String :=
  match r.reconstruction with
  | .reconstructedCFG o => s!"CFG, Fail {o.isFail}"
  | .reconstructed o => s!"statement, Fail {o.isFail}"
  | .pending _ => "pending"

/-- Each result of `pgm` under `--vcgen symexec --cel-mode gating`, under the merge policies
    `never` and `always`: its label, verdict and lift (`liftKind`). -/
private def report (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for m in [Core.MergeMode.never, .always] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := .symexec m, celMode := .gating, solverTimeout := 60 })
    for r in rs do
      IO.println s!"{repr m} {r.obligation.label}: {r.formatOutcome}; {liftKind r}"

/--
info: Core.MergeMode.never pos: ❌ fail (fail on 1 path, pass on 1 path); CFG, Fail true
Core.MergeMode.always pos: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report straight

/--
info: Core.MergeMode.never inc: ✅ pass; statement, Fail false
Core.MergeMode.never big: ❌ fail; CFG, Fail true
Core.MergeMode.always inc: ✅ pass; statement, Fail false
Core.MergeMode.always big: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report withCall

/--
info: Core.MergeMode.never $__cfgLoopElimAssert_entry_loop_0: ✅ pass; statement, Fail false
Core.MergeMode.never $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass; statement, Fail false
Core.MergeMode.never ybig: ❌ fail; CFG, Fail true
Core.MergeMode.always $__cfgLoopElimAssert_entry_loop_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass; statement, Fail false
Core.MergeMode.always ybig: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report withLoop

/--
info: Core.MergeMode.never grows: ✅ pass; statement, Fail false
Core.MergeMode.never far: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it); CFG, Fail false
Core.MergeMode.always grows: ✅ pass; statement, Fail false
Core.MergeMode.always far: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it); CFG, Fail false
-/
#guard_msgs in
#eval report weakContract

/--
info: Core.MergeMode.never $__cfgLoopElimAssert_entry_loop_0: ✅ pass; statement, Fail false
Core.MergeMode.never $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass; statement, Fail false
Core.MergeMode.never exact: ❓ unknown (counterexample not confirmed: its replay at the input of the phase cfgLoopElim does not confirm it); CFG, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_entry_loop_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass; statement, Fail false
Core.MergeMode.always exact: ❓ unknown (counterexample not confirmed: its replay at the input of the phase cfgLoopElim does not confirm it); CFG, Fail false
-/
#guard_msgs in
#eval report weakInvariant

/--
info: Core.MergeMode.never spos: ❌ fail; statement, Fail true
Core.MergeMode.never cpos: ❌ fail; CFG, Fail true
Core.MergeMode.always spos: ❌ fail; statement, Fail true
Core.MergeMode.always cpos: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report mixed

-- `mixed` with checks whose text writes the mark (`@[symExecOnlyCheck]`): each is still the
-- only check with its label and metadata, and its failure is confirmed.
private def srcMarked :=
#strata
program Core;
procedure S(x : int, out r : int)
{
  r := int.sub(x, 1);
  @[symExecOnlyCheck] check [spos]: int.gt(r, 0);
};
procedure C(x : int, out r : int)
cfg entry {
  entry: { r := int.add(x, 1); goto done; }
  done: { @[symExecOnlyCheck] check [cpos]: int.gt(r, 0); return; }
};
#end

/--
info: Core.MergeMode.never spos: ❌ fail; statement, Fail true
Core.MergeMode.never cpos: ❌ fail; CFG, Fail true
Core.MergeMode.always spos: ❌ fail; statement, Fail true
Core.MergeMode.always cpos: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report srcMarked

/--
info: Core.MergeMode.never big: ✅ pass (fail on 1 path, pass on 1 path); CFG, Fail true
Core.MergeMode.always big: ✅ pass; CFG, Fail true
-/
#guard_msgs in
#eval report withCover

/-- A loop whose invariant fails on entry when `n < 0`. -/
private def entryFails :=
#strata
program Core;
procedure L(n : int, out y : int)
cfg entry {
  entry: { y := n; goto loop; }
  @[loopInvariant = (int.ge(y, 0))]
  loop: { branch (int.gt(y, 0)) goto body else goto done; }
  body: { y := int.sub(y, 1); goto loop; }
  done: { return; }
};
#end

/--
info: Core.MergeMode.never $__cfgLoopElimAssert_entry_loop_0: ❌ fail; CFG, Fail true
Core.MergeMode.never $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_entry_loop_0: ❌ fail; CFG, Fail true
Core.MergeMode.always $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass; statement, Fail false
-/
#guard_msgs in
#eval report entryFails

/-- A loop whose invariant `y <= 1` holds on entry and fails after its first iteration. -/
private def maintainFails :=
#strata
program Core;
procedure M(n : int, out y : int)
spec { requires (int.ge(n, 0)); }
cfg entry {
  entry: { y := 0; goto loop; }
  @[loopInvariant = (int.le(y, 1))]
  loop: { branch (int.lt(y, n)) goto body else goto done; }
  body: { y := int.add(y, 2); goto loop; }
  done: { return; }
};
#end

/--
info: Core.MergeMode.never $__cfgLoopElimAssert_entry_loop_0: ✅ pass; statement, Fail false
Core.MergeMode.never $__cfgLoopElimAssert_maintain_loop_body_0: ❌ fail; CFG, Fail true
Core.MergeMode.always $__cfgLoopElimAssert_entry_loop_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_maintain_loop_body_0: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report maintainFails

/-- A loop whose body evaluates `fib(12)` on each of its three iterations. -/
private def expensiveLoop :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure L(n : int, out y : int, out z : int)
spec { requires (n == 3); }
cfg entry {
  entry: { y := 0; goto loop; }
  @[loopInvariant = (int.ge(y, 0))]
  loop: { branch (int.lt(y, n)) goto body else goto done; }
  body: { z := fib(12); y := int.add(y, 1); goto loop; }
  done: { check [ybig]: int.gt(y, 3); return; }
};
#end

/--
info: Core.MergeMode.never fib_terminates_0: ✅ pass; statement, Fail false
Core.MergeMode.never fib_terminates_1: ✅ pass; statement, Fail false
Core.MergeMode.never fib_terminates_2: ✅ pass; statement, Fail false
Core.MergeMode.never fib_terminates_3: ✅ pass; statement, Fail false
Core.MergeMode.never $__cfgLoopElimAssert_entry_loop_0: ✅ pass; statement, Fail false
Core.MergeMode.never $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass; statement, Fail false
Core.MergeMode.never ybig: ❌ fail; CFG, Fail true
Core.MergeMode.always fib_terminates_0: ✅ pass; statement, Fail false
Core.MergeMode.always fib_terminates_1: ✅ pass; statement, Fail false
Core.MergeMode.always fib_terminates_2: ✅ pass; statement, Fail false
Core.MergeMode.always fib_terminates_3: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_entry_loop_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass; statement, Fail false
Core.MergeMode.always ybig: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report expensiveLoop

/-- A recursive function whose termination obligations fail, declared before a CFG procedure
    whose assertion fails. -/
private def nonTerminating :=
#strata
program Core;
rec function f (x : int) : int
decreases x
{ int.add(f(x), 1) };
procedure P(y : int, out r : int)
cfg entry {
  entry: { r := y; goto done; }
  done: { check [t]: int.gt(r, 0); return; }
};
#end

/--
info: Core.MergeMode.never f_terminates_0: ❌ fail; statement, Fail true
Core.MergeMode.never f_terminates_1: ❌ fail; statement, Fail true
Core.MergeMode.never t: ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run); CFG, Fail true
Core.MergeMode.always f_terminates_0: ❌ fail; statement, Fail true
Core.MergeMode.always f_terminates_1: ❌ fail; statement, Fail true
Core.MergeMode.always t: ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run); CFG, Fail true
-/
#guard_msgs in
#eval report nonTerminating

/-- A call of a procedure that models code Strata does not see, followed by an assumption that
    `markExternal` labels as the front end's external-call marker. -/
private def externalCall :=
#strata
program Core;
procedure ext(x : int, out r : int);
procedure caller(x : int, out y : int)
cfg entry {
  entry: { call ext(x, out y); assume [extm]: true; goto done; }
  done: { check [y_nonneg]: int.ge(y, 0); return; }
};
#end

/-- `p` with the assumption `extm` of each CFG body labelled as the external-call marker
    `$__externalAssume_0`, which the concrete syntax cannot write. -/
private def markExternal (p : Core.Program) : Core.Program :=
  let relabel : Core.Command → Core.Command
    | .cmd (.assume "extm" e md) => .cmd (.assume s!"{Core.externalAssumePrefix}0" e md)
    | c => c
  { p with decls := p.decls.map fun
    | .proc q md => .proc { q with body := match q.body with
        | .cfg g o => .cfg { g with blocks := g.blocks.map fun (l, b) =>
            (l, { b with cmds := b.cmds.map relabel }) } o
        | b => b } md
    | d => d }

/-- `report` on the Core program of `pgm`, with its external-call marker (`markExternal`) when
    `marked`. -/
private def reportMarked (pgm : StrataDDM.SourcedProgram) (marked : Bool) : IO Unit := do
  let program := (Strata.strataProgramToCore pgm).toOption.getD default
  let program := if marked then markExternal program else program
  for m in [Core.MergeMode.never, .always] do
    let rs ← (Core.verifyProgram program { Core.VerifyOptions.quiet with
      vcgen := .symexec m, celMode := .gating, solverTimeout := 60 }).toIO IO.userError
    for r in rs do
      IO.println s!"{repr m} {r.obligation.label}: {r.formatOutcome}; {liftKind r}"

/--
info: Core.MergeMode.never y_nonneg: ❓ unknown (counterexample not confirmed); CFG, Fail true
Core.MergeMode.always y_nonneg: ❓ unknown (counterexample not confirmed); CFG, Fail true
-/
#guard_msgs in
#eval reportMarked externalCall true

/--
info: Core.MergeMode.never y_nonneg: ❌ fail; CFG, Fail true
Core.MergeMode.always y_nonneg: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval reportMarked externalCall false

/-- A function with an axiom, declared before a CFG procedure whose assertion fails. -/
private def withAxiom :=
#strata
program Core;
function g(x : int) : int;
axiom [gz]: forall x : int :: g(x) == 0;
procedure P(y : int, out r : int)
cfg entry {
  entry: { r := y; goto done; }
  done: { check [t]: int.gt(r, 0); return; }
};
#end

/-- `withAxiom` without the axiom. -/
private def noAxiom :=
#strata
program Core;
function g(x : int) : int;
procedure P(y : int, out r : int)
cfg entry {
  entry: { r := y; goto done; }
  done: { check [t]: int.gt(r, 0); return; }
};
#end

/--
info: Core.MergeMode.never t: ❓ unknown (counterexample not confirmed: the program has axioms or facts, and the CFG rerun's reads are not checked against them); CFG, Fail true
Core.MergeMode.always t: ❓ unknown (counterexample not confirmed: the program has axioms or facts, and the CFG rerun's reads are not checked against them); CFG, Fail true
-/
#guard_msgs in
#eval report withAxiom

/--
info: Core.MergeMode.never t: ❌ fail; CFG, Fail true
Core.MergeMode.always t: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report noAxiom

/-- Each result of the Core program `program` under `--vcgen symexec --cel-mode gating`, under
    the merge policies `never` and `always`: its label, verdict and lift (`liftKind`). -/
private def reportProgram (program : Core.Program) : IO Unit := do
  for m in [Core.MergeMode.never, .always] do
    let rs ← (Core.verifyProgram program { Core.VerifyOptions.quiet with
      vcgen := .symexec m, celMode := .gating, solverTimeout := 60 }).toIO IO.userError
    for r in rs do
      IO.println s!"{repr m} {r.obligation.label}: {r.formatOutcome}; {liftKind r}"

/-- A false lemma and a CFG procedure whose failing assertion has the lemma's label. -/
private def lemmaClash :=
#strata
program Core;
lemma [Q]: forall x : int :: int.gt(x, 0);
procedure P(x : int, out r : int)
cfg entry {
  entry: { r := x; goto done; }
  done: { check [Q]: int.gt(r, 0); return; }
};
#end

/-- `p` with the metadata of every lemma and of every assertion of a CFG body empty, so that a
    lemma and an assertion with the same label have the same id. -/
private def clashIds (p : Core.Program) : Core.Program :=
  let clear : Core.Command → Core.Command
    | .cmd (.assert l e _) => .cmd (.assert l e #[])
    | .cmd (.check l e _) => .cmd (.check l e #[])
    | c => c
  { p with decls := p.decls.map fun
    | .lemma l _ => .lemma l #[]
    | .proc q md => .proc { q with body := match q.body with
        | .cfg g o => .cfg { g with blocks := g.blocks.map fun (l, b) =>
            (l, { b with cmds := b.cmds.map clear }) } o
        | b => b } md
    | d => d }

/--
info: Core.MergeMode.never Q: ❌ fail; statement, Fail true
Core.MergeMode.always Q: ❌ fail; statement, Fail true
-/
#guard_msgs in
#eval reportProgram (clashIds ((Strata.strataProgramToCore lemmaClash).toOption.getD default))

/-- A true lemma and a CFG procedure whose failing assertion has the lemma's label and
    metadata. The two checks are one line; its failing path is the assertion's, which the CFG
    lift confirms. -/
private def lemmaTrue :=
#strata
program Core;
lemma [Q]: forall x : int :: (x == x);
procedure P(x : int, out r : int)
cfg entry {
  entry: { r := x; goto done; }
  done: { check [Q]: int.gt(r, 0); return; }
};
#end

/--
info: Core.MergeMode.never Q: ❌ fail (fail on 1 path, pass on 1 path); CFG, Fail true
Core.MergeMode.always Q: ❌ fail (fail on 1 path, pass on 1 path); CFG, Fail true
-/
#guard_msgs in
#eval reportProgram (clashIds ((Strata.strataProgramToCore lemmaTrue).toOption.getD default))

/-! ### Other checks of CFG bodies

* `cfgDiv`: precondition elimination's check of `int.safeDiv(x, y)` in a CFG body fails for
  `y = 0`;
* `cfgCallPre`: call elimination's check of a callee's precondition at a call in a CFG body
  fails for `x <= 0`. Call elimination's CFG back-link maps its inserted check to the
  precondition at the call in its input (`Core.CFGLinks.callElimCexLink`), so the failure is
  confirmed;
* `weakContractPre`: a precondition check at a call whose argument the solver reads through an
  earlier callee's contract, weaker than its body: the rerun with the body passes the check, so
  the failure is not confirmed; `exactContractPre`, the same with a body the rerun fails at, is
  confirmed;
* `dupLabelPre`: a callee with two preconditions of one label: the second's check maps to the
  second, not to the first, which only the rerun fails;
* `twoCalls`, `nestedLoops`, `callInLoop`: two calls of one callee, an inner loop's invariant
  that fails after an iteration, and a failing precondition of a call inside a loop;
* `cfgHavoc`: the value of a `havoc` in a CFG body comes from the solver's model, and the
  assertion on it fails;
* `secondCfgHavoc`: the same in a CFG procedure after a structured one, whose obligation
  procedure declares its own symbols;
* `cfgCover`: a cover after a call whose contract is weaker than its body: the solver reaches
  it through the contract, the rerun with the callee's body does not, so the cover is not
  confirmed. -/

private def cfgDiv :=
#strata
program Core;
procedure D(x : int, y : int, out r : int)
cfg entry {
  entry: { r := int.safeDiv(x, y); return; }
};
#end

/--
info: Core.MergeMode.never set_r_calls_Int.SafeDiv_0: ❌ fail; CFG, Fail true
Core.MergeMode.always set_r_calls_Int.SafeDiv_0: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report cfgDiv

private def cfgCallPre :=
#strata
program Core;
procedure Pos(a : int, out b : int)
spec { requires [apos]: int.gt(a, 0); ensures [bpos]: int.gt(b, 0); }
{
  b := a;
};
procedure C(x : int, out r : int)
cfg entry {
  entry: { call Pos(x, out r); return; }
};
#end

/--
info: Core.MergeMode.never bpos: ✅ pass; statement, Fail false
Core.MergeMode.never $__callElimAssert_apos_2: ❌ fail; CFG, Fail true
Core.MergeMode.always bpos: ✅ pass; statement, Fail false
Core.MergeMode.always $__callElimAssert_apos_2: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report cfgCallPre

private def weakContractPre :=
#strata
program Core;
procedure Grow(x : int, out y : int)
spec { ensures [grows]: int.ge(y, x); }
{
  y := int.add(x, 10);
};
procedure Pos(a : int, out b : int)
spec { requires [apos]: int.gt(a, 0); }
{
  b := a;
};
procedure C(x : int, out r : int)
cfg entry {
  entry: { var s : int; call Grow(x, out s); call Pos(int.sub(s, x), out r); return; }
};
#end

/--
info: Core.MergeMode.never grows: ✅ pass; statement, Fail false
Core.MergeMode.never $__callElimAssert_apos_5: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it); CFG, Fail false
Core.MergeMode.always grows: ✅ pass; statement, Fail false
Core.MergeMode.always $__callElimAssert_apos_5: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it); CFG, Fail false
-/
#guard_msgs in
#eval report weakContractPre

/-- Two preconditions of `Pos` with one label. The solver reads `s - x` through `Grow`'s
    contract, so its model fails the second (`a < 100`) and meets the first. The rerun with
    `Grow`'s body has `s - x = 0`, which fails the first. The second's check maps to the second
    precondition, so the rerun stops at the first's assumption and the failure is not
    confirmed. -/
private def dupLabelPre :=
#strata
program Core;
procedure Grow(x : int, out y : int)
spec { ensures [grows]: int.ge(y, x); }
{
  y := x;
};
procedure Pos(a : int, out b : int)
spec { requires [r]: int.gt(a, 0); requires [r]: int.lt(a, 100); }
{
  b := a;
};
procedure C(x : int, out r : int)
cfg entry {
  entry: { var s : int; call Grow(x, out s); call Pos(int.sub(s, x), out r); return; }
};
#end

/--
info: Core.MergeMode.never grows: ✅ pass; statement, Fail false
Core.MergeMode.never $__callElimAssert_r_5: ❌ fail; CFG, Fail true
Core.MergeMode.never $__callElimAssert_r_6: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it); CFG, Fail false
Core.MergeMode.always grows: ✅ pass; statement, Fail false
Core.MergeMode.always $__callElimAssert_r_5: ❌ fail; CFG, Fail true
Core.MergeMode.always $__callElimAssert_r_6: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it); CFG, Fail false
-/
#guard_msgs in
#eval report dupLabelPre

/-- `weakContractPre` with `Grow`'s body as weak as its contract allows (`s - x = 0`): the rerun
    fails `apos` as the model does, so the same mapping confirms the failure. -/
private def exactContractPre :=
#strata
program Core;
procedure Grow(x : int, out y : int)
spec { ensures [grows]: int.ge(y, x); }
{
  y := x;
};
procedure Pos(a : int, out b : int)
spec { requires [apos]: int.gt(a, 0); }
{
  b := a;
};
procedure C(x : int, out r : int)
cfg entry {
  entry: { var s : int; call Grow(x, out s); call Pos(int.sub(s, x), out r); return; }
};
#end

/--
info: Core.MergeMode.never grows: ✅ pass; statement, Fail false
Core.MergeMode.never $__callElimAssert_apos_5: ❌ fail; CFG, Fail true
Core.MergeMode.always grows: ✅ pass; statement, Fail false
Core.MergeMode.always $__callElimAssert_apos_5: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report exactContractPre

/-- Two calls of `Pos` in one CFG body: each call's precondition check maps to the precondition
    at its own call. The first fails for `x <= 0`; the second, past the first's assumption, for
    `0 < x <= 5`. -/
private def twoCalls :=
#strata
program Core;
procedure Pos(a : int, out b : int)
spec { requires [apos]: int.gt(a, 0); }
{
  b := a;
};
procedure C(x : int, out r : int)
cfg entry {
  entry: { var t : int; call Pos(x, out t); call Pos(int.sub(x, 5), out r); return; }
};
#end

/--
info: Core.MergeMode.never $__callElimAssert_apos_2: ❌ fail; CFG, Fail true
Core.MergeMode.never $__callElimAssert_apos_6: ❌ fail; CFG, Fail true
Core.MergeMode.always $__callElimAssert_apos_2: ❌ fail; CFG, Fail true
Core.MergeMode.always $__callElimAssert_apos_6: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report twoCalls

/-- Nested loops: the inner loop's invariant `j <= 2` holds on entry and fails after the
    iteration that ends with `j = 3`. -/
private def nestedLoops :=
#strata
program Core;
procedure N(n : int, out s : int)
spec { requires (int.ge(n, 0)); }
cfg entry {
  entry: { var i : int; var j : int; s := 0; i := 0; j := 0; goto outer; }
  @[loopInvariant = (int.ge(i, 0))]
  outer: { branch (int.lt(i, n)) goto pre else goto done; }
  pre: { j := 0; goto inner; }
  @[loopInvariant = (int.le(j, 2))]
  inner: { branch (int.lt(j, n)) goto ibody else goto obody; }
  ibody: { j := int.add(j, 1); s := int.add(s, 1); goto inner; }
  obody: { i := int.add(i, 1); goto outer; }
  done: { return; }
};
#end

/--
info: Core.MergeMode.never $__cfgLoopElimAssert_entry_outer_0: ✅ pass; statement, Fail false
Core.MergeMode.never $__cfgLoopElimAssert_entry_inner_0: ✅ pass; statement, Fail false
Core.MergeMode.never $__cfgLoopElimAssert_maintain_inner_ibody_0: ❌ fail; CFG, Fail true
Core.MergeMode.never $__cfgLoopElimAssert_maintain_outer_obody_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_entry_outer_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_entry_inner_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_maintain_inner_ibody_0: ❌ fail; CFG, Fail true
Core.MergeMode.always $__cfgLoopElimAssert_maintain_outer_obody_0: ✅ pass; statement, Fail false
-/
#guard_msgs in
#eval report nestedLoops

/-- A call inside a loop that CFG loop elimination cuts: the precondition `apos` of `Pos(y)`
    fails on the first iteration, where `y = 0`. -/
private def callInLoop :=
#strata
program Core;
procedure Pos(a : int, out b : int)
spec { requires [apos]: int.gt(a, 0); }
{
  b := a;
};
procedure W(n : int, out y : int)
spec { requires (int.ge(n, 0)); }
cfg entry {
  entry: { var t : int; y := 0; goto loop; }
  @[loopInvariant = (int.ge(y, 0))]
  loop: { branch (int.lt(y, n)) goto body else goto done; }
  body: { call Pos(y, out t); y := int.add(y, 1); goto loop; }
  done: { return; }
};
#end

/--
info: Core.MergeMode.never $__cfgLoopElimAssert_entry_loop_0: ✅ pass; statement, Fail false
Core.MergeMode.never $__callElimAssert_apos_2: ❌ fail; CFG, Fail true
Core.MergeMode.never $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_entry_loop_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__callElimAssert_apos_2: ❌ fail; CFG, Fail true
Core.MergeMode.always $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass; statement, Fail false
-/
#guard_msgs in
#eval report callInLoop

private def cfgHavoc :=
#strata
program Core;
procedure H(out y : int)
cfg entry {
  entry: { var z : int; havoc z; y := z; check [nn]: int.ge(y, 0); return; }
};
#end

/--
info: Core.MergeMode.never nn: ❌ fail; CFG, Fail true
Core.MergeMode.always nn: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report cfgHavoc

/-- A CFG procedure after a structured one, failing at a check reading a havocked local: the
    model of the failure is read at the head of the second procedure's obligation procedure,
    whose leading declarations take their values from the oracle (`Core.symExecHeadEnv`). -/
private def secondCfgHavoc :=
#strata
program Core;
procedure P(x : int, out r : int) {
  r := int.add(x, 1);
  check [p]: int.gt(r, x);
};
procedure Q(y : int, out r : int)
cfg entry {
  entry: { var b : int; havoc b; r := int.add(b, y); check [q]: int.gt(r, 100); return; }
};
#end

/--
info: Core.MergeMode.never p: ✅ pass; statement, Fail false
Core.MergeMode.never q: ❌ fail; CFG, Fail true
Core.MergeMode.always p: ✅ pass; statement, Fail false
Core.MergeMode.always q: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report secondCfgHavoc

private def cfgCover :=
#strata
program Core;
procedure Grow(x : int, out y : int)
spec { ensures [grows]: int.ge(y, x); }
{
  y := int.add(x, 10);
};
procedure Q(x : int, out r : int)
cfg entry {
  entry: { call Grow(x, out r); goto done; }
  done: { cover [same]: (r == x); return; }
};
#end

/--
info: Core.MergeMode.never grows: ✅ pass; statement, Fail false
Core.MergeMode.never same: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it); CFG, Fail false
Core.MergeMode.always grows: ✅ pass; statement, Fail false
Core.MergeMode.always same: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it); CFG, Fail false
-/
#guard_msgs in
#eval report cfgCover

/-- For each result of `pgm` under `--vcgen symexec` (paths not merged) and `--cel-mode
    gating` with SARIF output: its SARIF counterexample status and quality, the chain's slices
    (quality, oracle, claim fuel). -/
private def sarif (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
    vcgen := .symexec .never, celMode := .gating, solverTimeout := 60,
    outputSarif := true })
  for r in rs do
    let p := (_root_.Core.Sarif.vcResultToSarifResult .deductive {} r).properties
    let chain := (p.counterexampleChain.map fun c =>
      c.toList.map fun s => (s.quality, s.oracle.toList, s.claimFuel)).getD []
    IO.println s!"{r.obligation.label}: {p.counterexampleStatus.getD "-"} \
      {p.counterexampleQuality.getD "-"} {chain}"

/--
info: pos: genuine whole-verification-unit [(whole-verification-unit, ([x = 0, r = 0], (some 10000)))]
-/
#guard_msgs in
#eval sarif straight

/-- A call, then a `havoc`, then an assertion that relates the two: the solver's model sets the
    `havoc`ed variable to the call's result plus one. -/
private def havocAfterCall :=
#strata
program Core;
procedure Inc(x : int, out y : int)
spec { ensures [inc]: (y == int.add(x, 1)); }
{
  y := int.add(x, 1);
};
procedure HC(x : int, out y : int)
cfg entry {
  entry: { call Inc(x, out y); var z : int := 0; havoc z; check [hz]: !(z == int.add(y, 1));
    return; }
};
#end

/--
info: Core.MergeMode.never inc: ✅ pass; statement, Fail false
Core.MergeMode.never hz: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it); CFG, Fail false
Core.MergeMode.always inc: ✅ pass; statement, Fail false
Core.MergeMode.always hz: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it); CFG, Fail false
-/
#guard_msgs in
#eval report havocAfterCall

/-- A loop with a nondeterministic branch at its header, and checks before and after it. -/
private def nondetLoop :=
#strata
program Core;
procedure N(n : int, out y : int)
cfg entry {
  entry: { y := 0; check [neg]: int.lt(n, 0); goto h; }
  @[loopInvariant = (int.ge(y, 0))]
  h: { goto body, done; }
  body: { y := int.add(y, 1); goto h; }
  done: { check [zero]: (y == 0); check [small]: int.lt(y, 2); return; }
};
#end

/--
info: Core.MergeMode.never neg: ❌ fail; CFG, Fail true
Core.MergeMode.never $__cfgLoopElimAssert_entry_h_0: ✅ pass; statement, Fail false
Core.MergeMode.never $__cfgLoopElimAssert_maintain_h_body_0: ✅ pass; statement, Fail false
Core.MergeMode.never zero: ❓ unknown (counterexample not confirmed: its replay at the input of the phase cfgLoopElim does not confirm it); CFG, Fail false
Core.MergeMode.never small: ❓ unknown (counterexample not confirmed: its replay at the input of the phase cfgLoopElim does not confirm it); CFG, Fail false
Core.MergeMode.always neg: ❌ fail; CFG, Fail true
Core.MergeMode.always $__cfgLoopElimAssert_entry_h_0: ✅ pass; statement, Fail false
Core.MergeMode.always $__cfgLoopElimAssert_maintain_h_body_0: ✅ pass; statement, Fail false
Core.MergeMode.always zero: ❓ unknown (counterexample not confirmed: its replay at the input of the phase cfgLoopElim does not confirm it); CFG, Fail false
Core.MergeMode.always small: ❓ unknown (counterexample not confirmed: its replay at the input of the phase cfgLoopElim does not confirm it); CFG, Fail false
-/
#guard_msgs in
#eval report nondetLoop

/-- A CFG body whose assertion goes through a call of the generic function `idf`. -/
private def cfgPoly :=
#strata
program Core;
function idf<T>(x : T) : T { x }
procedure P(x : int)
cfg entry {
  entry: { check [cfgPolyBad]: int.lt(idf(x), 0); return; }
};
#end

/--
info: Core.MergeMode.never cfgPolyBad: ❌ fail; CFG, Fail true
Core.MergeMode.always cfgPolyBad: ❌ fail; CFG, Fail true
-/
#guard_msgs in
#eval report cfgPoly

end Strata.CFGCounterexampleGatingTest
