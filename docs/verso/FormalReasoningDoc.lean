/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import VersoManual

import Strata.DL.Imperative.Logic.LangDef
import Strata.DL.Imperative.Logic.TraceInterp
import Strata.DL.Imperative.Logic.HoareTotalTemplate
import Strata.Transform.Specification
import Strata.Transform.CoreSpecification
import Strata.Transform.SpecHoareConnection
import Strata.Transform.SpecificationProps
import Strata.Languages.Core.Analysis.ProcedureCorrectness
import Strata.Languages.Core.Analysis.DeductiveVerification
import Strata.Languages.Core.Analysis.ProcedureCorrectnessHoareConnection
import Strata.Languages.Core.Logic.LangDef
import Strata.Languages.Core.Logic.ContractToHoareTriple
import Strata.Languages.Core.Logic.ContractToSeparationTriple
import Strata.Languages.Core.Logic.ContractAfterTransforms
import Strata.Languages.Core.Logic.Separation
import Strata.Languages.Core.Logic.SeparationTotal
import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
import Strata.Languages.Core.InterpreterReach
import Strata.Languages.Core.Logic.InterpreterHoareRelation
import Strata.Languages.Core.SeparationSpec

open Lambda
open Imperative
open Core

-- This gets access to most of the manual genre
open Verso.Genre Manual

-- This gets access to Lean code that's in code blocks, elaborated in
-- the same process and environment as Verso
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.docstring.allowMissing false

#doc (Manual) "Formal Reasoning about Strata Core" =>
%%%
shortTitle := "Formal Reasoning"
%%%

Strata's semantics of Imperative and Strata Core (see
[The Strata Core Language Semantics](https://github.com/strata-org/Strata/blob/main/docs/verso/LangSemDoc.lean))
is written in Lean, so facts about Core programs and about the tools that process them can be
stated and proved in Lean. This document covers two kinds of such facts:

- facts about a Core program itself: a procedure meets its contract, a loop terminates, a
  procedure changes only the heap cells it owns;
- facts about the analyses and transformations that run on Core programs: what a verifier's
  answer means, and why a transformed program can be verified in place of the original.

Most of the material is shown through the tests in
`StrataTest/Languages/Core/Tests/Logic/`. Each test writes a Core program in the concrete
syntax, translates it to the Core AST, and proves something about it in Lean. The tests are
the best place to look for a proof pattern to copy.

# The Setting: Programs, Traces and Conditions

## Programs as Event Languages

The definitions in this document do not depend on a particular language. They are stated
over an {name Strata.Logic.EventLang}`EventLang`: a one-step relation between configurations
that emits events (assertions, assumptions and covers), and the traces it produces.

{docstring Strata.Logic.EventLang}

Strata Core supplies the instances
{name Core.Logic.EventLang.core}`EventLang.core` (one statement),
{name Core.Logic.EventLang.coreBlock}`EventLang.coreBlock` (a statement list, the one most
Core judgements use) and {name Core.Logic.EventLang.coreCFG}`EventLang.coreCFG` (a
control-flow graph body). Each comes with a well-formedness condition on the environments a
run may start from ({name Core.Logic.BlockInitEnvWF}`BlockInitEnvWF` for blocks): for
example, every variable the body reads without declaring it holds a value whose type matches
the body's annotations, and no variable uses a name prefix reserved for generated names.

## What an Event Means

The semantics records the condition of an `assert` or `assume` together with the store it was
evaluated in, but does not decide whether it holds. A
{name Imperative.ConditionInterp}`ConditionInterp` does: it fixes a set of worlds and says
which captured conditions hold in which world. For Core,
{name Core.Logic.DenoteBasedInterp}`DenoteBasedInterp` reads a condition as true when Core's
denotational evaluator evaluates it to `true`.

{docstring Imperative.ConditionInterp}

A trace is reachable when one world satisfies all of its assumptions. Its assertions are valid
when each one holds in every world that satisfies the assumptions *before* it.

{docstring Imperative.Trace.Reachable}

{docstring Imperative.Trace.AssertionsValid}

The order of events matters. The first two examples of
`StrataTest/Languages/Core/Tests/Logic/Hoare.lean` show it on the two-event traces
`assume false; assert false` and `assert false; assume false`:

```
/-- An assumption can discharge a later assertion. -/
example (model : Lambda.Interp Core.Factory) :
    Trace.AssertionsValid Core.Expression (Core.Logic.DenoteBasedInterp Core.Factory)
    [.assume (falseCondition model), .assert (falseCondition model)] := ...

/-- A later assumption cannot discharge an earlier assertion. -/
example (model : Lambda.Interp Core.Factory) :
    ¬ Trace.AssertionsValid Core.Expression (Core.Logic.DenoteBasedInterp Core.Factory)
    [.assert (falseCondition model), .assume (falseCondition model)] := ...
```

Two choices about Core's denotation are worth knowing before reading the examples. Core `real`
denotes the real numbers (`Strata.Util.Real`), and a rational literal `r` denotes
`Real.ofRat r`. A function without a body is uninterpreted: a contract is checked in every model
of the functions the procedure sees, so a proof may use only what the built-in definitions, the
declared function bodies and the axioms say about them.

# Reasoning about Core Programs

## Hoare Logic

A partial-correctness Hoare triple for Core, {name Core.Logic.Hoare.Triple}`Core.Logic.Hoare.Triple`,
says that from every admitted entry environment satisfying `Pre`:

- every finite execution of the statements, finished or not, has valid assertions, and
- every finished run whose trace is reachable ends in an environment satisfying `Post`.

The first clause makes the triple check assertions on runs that never finish. The second
constrains only runs whose trace is reachable, so a run that an `assume` rules out owes
nothing. The triple is the Core instance of a template
over any `EventLang`:

{docstring Strata.Logic.Hoare.TripleWith}

The proof rules (`skip`, `set`, `init`, `havoc`, `assert`, `assume`, `seq`, `ite`, `block`,
`exit_cons`, `while_rule`, `consequence`, ...) are in `Core.Logic.Hoare`
([`Core/Logic/Hoare.lean`](https://github.com/strata-org/Strata/blob/main/Strata/Languages/Core/Logic/Hoare.lean)).

### Procedure Contracts as Triples

Most tests prove a procedure's contract.
{name Core.Logic.Hoare.Procedure.contractTriple}`Procedure.contractTriple p params name` reads
the `spec` of procedure `name` in program `p` as a triple over its body. Its precondition holds
the `requires` clauses (`free` ones included), the typing of the inputs and outputs, and the
axioms and `distinct` declarations before the procedure. Its postcondition holds the
non-`free` `ensures` clauses. The runtime functions are those declared before the procedure
({name Core.Program.factoryBeforeProcedure}`Program.factoryBeforeProcedure`), under any model of
them. A polymorphic procedure must meet its contract at every instance of its type parameters.

The smallest proved example in `Hoare.lean` with a non-empty body is a single assignment:

```
private def set1Pgm : Program :=
#strata
program Core;

procedure Set1(out y : int)
spec {
  ensures y == 1;
}
{
  y := 1;
};
#end

private def set1PgmAST : Core.Program := cstToAST set1Pgm

theorem set1_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple set1PgmAST testParams "Set1" := ...
```

`cstToAST` translates the program and erases source locations (some tests, such as
`Hoare.lean`, have their own copy; the others use the one in `HoareUtils.lean`, with the other
shared fixtures). `testParams`
reserves no generated names and counts every name as declared. Facts about
the concrete translated AST, such as "the body of `Set1` is exactly `y := 1`", are decided by
`native_decide`: the translation is a `partial` function, so the kernel cannot reduce it.

### A Loop, Proved with the Rules

`loopTerm_meets_contract` in `Hoare.lean` proves a counting loop correct with the structural
rules:

```
procedure LoopTerm(out y : int)
spec {
  ensures y == 10;
}
{
  y := 0;
  while (int.le(y, 9)) {
    y := int.add(y, 1);
  }
};
```

The proof follows the textbook argument. The `seq` rule splits the body after `y := 0`, with
the intermediate assertion "`y` holds some `n` with `0 ≤ n ≤ 10`". The `while` rule takes that
assertion as the invariant. The body preserves it, because under the guard `n ≤ 9` the
assignment produces `n + 1 ≤ 10`. At exit the negated guard gives `¬ (n ≤ 9)`, so `n = 10`.

Two Core-specific steps appear in the Lean proof. The invariant also records that the runtime
functions are `Core.Factory` (the program declares no functions), because only then are
`int.add` and `int.le` known to be integer addition and comparison. The evaluation lemmas
`Core.eval_intAdd` and `Core.eval_intLe` then turn the evaluation of the guard and of the
right-hand side into statements about Lean integers, which `omega` closes.

### Contracts That Do Not Hold

A contract can also be refuted, by exhibiting an admitted entry and a run that breaks it.
`Hoare.lean` has two such examples. In the first, the precondition `x == 1` holds at entry
and the empty body leaves `x == 2` false:

```
procedure OffByOne(x : int)
spec {
  requires x == 1;
  ensures x == 2;
}
{
};
```

The second never finishes, but fails an assertion first:

```
procedure Spin()
{
  assert [a]: false;
  while (true) {
  }
};
```

`spin_violates_contract` proves `¬ Procedure.contractTriple spinPgmAST testParams "Spin"`
from the run prefix that has just emitted the failing assertion. Without the clause about
finite executions, the triple would hold, since `Spin` has no finished run.
`loopForever_meets_contract`, in the same file, shows the opposite case: the body
`y := 7; while (true) { y := 7; }` has no assertion and meets `ensures false`, because partial
correctness owes nothing on runs that do not finish.

### Automation: `gen_hoare_vcs`

Writing the invariants and side conditions by hand is the general method. For bodies in a
loop-free, call-free fragment, the tactic `gen_hoare_vcs`
([`Core/Logic/HoareWPTactic.lean`](https://github.com/strata-org/Strata/blob/main/Strata/Languages/Core/Logic/HoareWPTactic.lean))
does the structural part. The goal it accepts is
{name Core.Logic.HoareWP.ContractAfterTransforms}`ContractAfterTransforms pgm name`: the
procedure meets its contract in the program that the verifier's transform phases produce from
`pgm`. Those phases replace calls by the callee's contract, loops by the checks of their
invariants, nondeterministic choices by fresh Boolean variables, and type parameters by opaque
types, so the transformed body is usually in the fragment. The tactic then states a
precondition of the transformed body that suffices for its contract (`wpBlock`, not always the
weakest one), leaving a goal about evaluations of expressions. The check that
the program is the transforms' output and in the fragment is run as compiled code, so a theorem
proved with the tactic depends on one extra axiom, as with `native_decide`, which trusts the
compiled transforms.

`StrataTest/Languages/Core/Tests/Logic/HoareWP.lean` proves contracts this way:

```
procedure CountUp(n : int, out i : int)
spec {
  requires int.ge(n, 0);
  ensures i == n;
}
{
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
  {
    i := int.add(i, 1);
  }
};

theorem countUp_meets_contract : ContractAfterTransforms pgm "CountUp" := by
  gen_hoare_vcs
  wp_auto
  wp_arith
```

`wp_auto` and `wp_arith` are local macros of the test. `wp_auto` introduces the hypotheses,
splits conjunctions and rewrites each evaluation into a Lean Boolean. `wp_arith` closes the
remaining integer goals with linear arithmetic. The same file has a procedure whose contract
is false (`Wrong`, `y := int.sub(x, 1)` with `ensures int.gt(y, x)`), where the generated
goal reduces to `k - 1 > k`, and `HoareWPScale.lean` runs the tactic on 1000 assignments and
on 10 consecutive `if`s.

`ContractAfterTransforms` is a statement about the transformed program. Carrying it back to
the original program is the job of the transform correctness results described in the last
chapter.

### Running the Body: Maps and Sequences

When every value a straight-line body computes is a literal, the contract can be proved by
running the body with Core's concrete evaluator {name Core.runLits}`runLits`:
{name Core.Logic.Hoare.Procedure.contractTriple_of_meetsContractOnLits}`contractTriple_of_meetsContractOnLits`
turns a successful run that satisfies the postconditions into the contract triple.
`HoareUsingMap.lean` uses this for map programs, packaged as the `contract_by_run` macro of
`HoareUtils.lean`:

```
procedure Swap(out m : Map int int)
spec {
  ensures [swapped]: m[1] == 20 && m[2] == 10;
  ensures [untouched]: m[3] == 0;
}
{
  m := mapConst<int>(0)[1 := 10][2 := 20];
  var t : int := m[1];
  m := m[1 := m[2]];
  m := m[2 := t];
};

theorem swap_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple mapAST testParams "Swap" :=
  contract_by_run mapAST "Swap"
```

`HoareUsingSequence.lean` does the same for `Sequence` operations. Its `OutOfBounds` procedure
reads past the end of a sequence, where `Sequence.select` has no specified value. The
evaluator stops there, so no proof is produced.

### What a Contract Can Rely On

Several tests pin down which declarations a contract sees:

- `HoareAxioms.lean`: a constant `c` with the axiom `int.gt(c, 0)` lets an empty body ensure
  `int.gt(c, 0)`. The position of a declaration decides: the axiom `false` placed before a
  procedure makes its `ensures false` hold, and placed after it does not.
- `HoareUserFuncDecl.lean`: a function with a body declared before the procedure is evaluated
  through that body, and a function declared after the procedure is not visible.
- `HoareDatatypes.lean`: the constructors, testers and destructors of a datatype declared
  before the procedure are available, so `IntList..hd(Cons(1, Nil()))` evaluates to `1`.
- `HoareIntDivMod.lean` and `HoareSeqEval.lean`: contracts that rest on the properties of
  built-in operators (`div` and `mod` by a non-zero divisor, `Sequence.select!` agreeing with
  `Sequence.select` in range) for inputs that are not known values.
- `HoareQuantifiers.lean`: the body `if x then assert (∀ y : bool, y = y) else assert false`.
  The quantified assertion holds in every world. An `assume x` or a `requires x` rules out the
  `else` branch; without either, the `assert false` fails and the contract is refuted.

### Calls

A call to a procedure with a body runs that body; a call to an abstract or opaque procedure
asserts its preconditions, havocs its outputs and assumes its postconditions. A call rule
therefore needs the callee's contract and, when the callee has a body, some facts about its
runs (which variables they write, and that outputs keep their types).
`Procedure.call_of_contract` in `Core/Logic/HoareCall.lean` is that rule. `HoareCall.lean`
uses it to prove the contracts of two bit-vector procedures and of a caller that combines
four calls:

```
procedure Max16(x : bv W16, y : bv W16, out result : bv W16)
spec {
  ensures result == (if bv16.uLe(x, y) then y else x);
}
{
  result := bv16.xor(x, bv16.and(bv16.xor(x, y),
    if bv16.uLe(x, y) then bv{16}(65535) else bv{16}(0)));
};
// Min16 is symmetric.

procedure Run(a : bv W16, b : bv W16,
    out minMaxA : bv W16, out maxMinA : bv W16)
spec {
  ensures maxMinA == minMaxA;
}
{
  var maxAB : bv W16;
  call Max16(a, b, out maxAB);
  call Min16(maxAB, a, out minMaxA);
  var minAB : bv W16;
  call Min16(a, b, out minAB);
  call Max16(minAB, a, out maxMinA);
};
```

`HoarePolymorphicProcedure.lean` covers calls between polymorphic and monomorphic procedures
(`Relay` calling `Id<a>`, a monomorphic caller of a polymorphic callee, and the reverse) and
proves each contract at an arbitrary type.

### Control-Flow-Graph Bodies

A procedure body can be a control-flow graph (`cfg entry { ... }`). The block rule
`Core.Logic.Hoare.TripleUnstructured.of_blocks` proves a CFG triple from a precondition for
each block. `HoareUnstructured.lean` instead proves the contract of a CFG loop directly from
the operational semantics, with an invariant on every configuration a run reaches:

```
procedure sum_to_n(n : int, out result : int)
spec {
  requires (int.ge(n, 0));
  ensures ((int.mul(2, result) == int.mul(n, int.add(n, 1))));
}
cfg entry {
  entry: { var i : int; var s : int; i := 0; s := 0; goto loop; }
  loop:  { branch (int.lt(i, n)) goto body else goto done; }
  body:  { i := int.add(i, 1); s := int.add(s, i); goto loop; }
  done:  { result := s; return; }
};
```

The separation-logic test `SeparationUnstructuredBST.lean` below uses the separation version
of the block rule.

## Total Correctness

A partial triple says nothing about runs that diverge or get stuck. The total-correctness
triple {name Core.Logic.HoareTotal.Triple}`Core.Logic.HoareTotal.Triple` adds that execution
terminates. Termination is relative to a world: in a fixed world, only the steps whose `assume`
events hold there are followed, and all of those executions must finish with valid assertions.

{docstring Strata.Logic.EventLang.MustTerminateAndAssertsValid}

{docstring Strata.Logic.HoareTotal.TripleWith}

{name Core.Logic.Hoare.Procedure.contractTripleTotal}`Procedure.contractTripleTotal` reads a
contract under total correctness. The rules in `Core.Logic.HoareTotal` are the partial ones
with two additions: every command must be able to execute (an assignment's right-hand side
evaluates to a value of the variable's type, a guard evaluates to a Boolean), and the `while`
rule takes a natural-number measure that each iteration decreases.

`HoareTotal.lean` proves two counting loops totally correct:

```
procedure CountUp(out y : int)
spec {
  ensures y == 10;
}
{
  y := 0;
  while (int.le(y, 9)) {
    y := int.add(y, 1);
  }
};

procedure CountDown(n : int, out r : int)
spec {
  requires int.ge(n, 0);
  ensures r == 0;
}
{
  r := n;
  while (int.gt(r, 0)) {
    if (int.gt(r, 1)) {
      r := int.sub(r, 2);
    } else {
      r := int.sub(r, 1);
    }
  }
};
```

The measures are `10 - y` and `r`. Compared with the partial proof of `LoopTerm`, the proofs
add the measure and the facts that each assignment and guard can be evaluated.

The same file shows how `assume` interacts with termination:

- `assume false` establishes `False` (`assume_false_total`). By the same reasoning,
  `assume false; while (true) {}` meets the total triple with postcondition `False`: its
  divergent run is unreachable.
- `havoc r; assume r > 0` establishes `r > 0`.
- `assume r > 0; assert false; assume r < 0; while (true) {}` meets no total triple from an
  entry where `r` holds `1`. It has no finished run, but the failing assertion is reached in a
  world where the first assumption holds.

`HoareTotalCall.lean` proves a total triple for the statement `call z := CountUp()` with
`HoareTotal.Procedure.call_of_contract`: the call terminates with `z` holding `10`. It
also shows the same result for a bodyless `CountUp`, from its contract alone.

`Termination.lean` states termination and divergence directly, without triples:
`while (true) {}` diverges ({name Strata.Logic.EventLang.CanDiverge}`EventLang.CanDiverge`)
and does not terminate; `while * {}` diverges but may also terminate; and a ten-step counting
loop terminates and cannot diverge.

## Separation Logic for a Heap Variable

Core has no built-in heap. A program can model one as a variable `h : Map K V`, where one
value of `V` means "unallocated": `None()` in a `Map int (Option Cell)`, for example. The
separation logic in `Core/Logic/Separation*.lean` reads such a variable as a heap. Its
assertions speak of the fragment of the heap they own, and a separating conjunction splits
the owned fragment into disjoint parts.

{docstring Core.Logic.Separation.Triple}

A separation triple holds under every frame, so the frame rule follows from the definition:

{docstring Core.Logic.Separation.Triple.frame}

In Core programs, the separating conjunction is written with the built-in
`Map.sepConj(h, P, Q, d)`, where `P` and `Q` are predicates on maps and `d` is the
unallocated value. A procedure states a contract about the fragment it owns with
`spec separation(h)`. The translation turns it into a contract about the whole heap
({name Core.SeparationSpec.separationSpec}`separationSpec`): the heap splits into the
fragment and a rest, and the rest is unchanged at exit. Callers use the whole-heap contract.
The proof of a procedure proves the fragment contract
({name Core.Logic.Separation.Procedure.contractSepTriple}`Procedure.contractSepTriple`) and
derives the whole-heap one from it.

The prelude `Core.Logic.SeparationUsingMapHeapPrelude` provides the heap datatypes and the
procedures `MapHeap.Load`, `MapHeap.Store`, `MapHeap.Alloc` and `MapHeap.Free`, whose calls are
local actions: each needs only the cell it touches. `SeparationTotal.lean` swaps two cells with
them:

```
procedure Swap(a : int, b : int, inout h : Map int (Option (Cell int string)))
spec separation(h) {
  requires [owns]: Map.sepConj(h,
    fun ha : Map int (Option (Cell int string)) => singleton(ha, a),
    fun hb : Map int (Option (Cell int string)) => singleton(hb, b), None());
  ensures [swapped]: Map.sepConj(h,
    fun ha : Map int (Option (Cell int string)) => pointsTo(ha, a, old(h)[b]),
    fun hb : Map int (Option (Cell int string)) => pointsTo(hb, b, old(h)[a]), None());
}
{
  var x : Option (Cell int string);
  call MapHeap.Load(a, h, out x);
  var y : Option (Cell int string);
  call MapHeap.Load(b, h, out y);
  call MapHeap.Store(a, y, inout h);
  call MapHeap.Store(b, x, inout h);
};
```

The proof works on the two-cell fragment: each call is framed by the cell it does not touch.
It uses the total-correctness separation triple, which also asks every run to terminate, and
its frame rule:

{docstring Core.Logic.SeparationTotal.Triple}

{docstring Core.Logic.SeparationTotal.Triple.frame}

`swap_meets_sep_contract_total` proves the fragment contract under total correctness, and
`swap_meets_contract_total` the whole-heap contract. The SMT verifier refuses procedures with a
`spec separation(h)` contract, so these contracts are proved in Lean, not by a solver.

Larger examples in the same directory:

- `SeparationWithControlFlow.lean`: sorts two cells, swapping them inside an `if`.
- `SeparationBubbleSort.lean`: bubble sort over `n` cells, calling a bodyless `Swap` through
  its contract.
- `SeparationListReverse.lean`: in-place reversal of a linked list, described by a recursive
  list-segment predicate `lseg` with a ghost list of its data.
- `SeparationUnstructuredBST.lean`: binary-search-tree lookup written as a CFG, proved block
  by block.
- `SeparationWand.lean`: a store whose contract uses the separating implication
  (`Map.sepImp`), proved with the ramification rule. `SeparationSepImpVsWand.lean` shows where
  `Map.sepImp` and the heap-level wand differ.
- `SeparationAllocFullHeap.lean`: why `MapHeap.Alloc` requires a free cell.

# Reasoning about Analyses

## Validity and Satisfiability

A verifier answers questions about the assertions of a program. Strata defines two such
properties over the traces of an `EventLang`. Validity is universal: an assertion holds on
every reachable finite trace. Satisfiability is existential: some reachable trace reaches the
assertion with its condition satisfiable together with the assumptions before it. Covers use
the same existential pattern.

{docstring Imperative.Specification.AssertValidOnTracesWhen}

{docstring Imperative.Specification.AssertSatisfiableOnTracesWhen}

With the trivial postcondition, a Hoare triple says that all assertions are valid on the traces
from its admitted entries, so contract proofs and validity results speak about the same
property. For procedures,
{name Core.Specification.procedureAssertsValidOnTraces_of_contractTriple}`procedureAssertsValidOnTraces_of_contractTriple`
turns a proved `Procedure.contractTriple` into `ProcedureAssertsValidOnTraces`, the property a
pass of the verifier claims in deductive mode (below). `HoareAxioms.lean` applies it to its
`Witness` procedure.

## Soundness of an Analysis

An analysis relates a program to the outputs that are correct answers about it. A pass/fail
analyzer is sound when it passes only programs that have the property, and complete when it
passes every such program:

{docstring Imperative.Analysis.Sound}

{docstring Imperative.Analysis.Complete}

An analyzer that always returns a correct output matches its definition:

{docstring Imperative.Analysis.MatchesAnalysis}

A pass/fail answer is coarse: it is one bit for the whole program. Core's verifier is
specified this way by {name Core.Specification.Analysis.CoreVerifierModel}`CoreVerifierModel`:
in deductive mode a pass claims that every entry procedure's assertions are valid and its
terminating runs satisfy the postconditions, and in bug-finding mode that some run from some
entry reaches each assertion with it satisfiable. Deductive verification
([`Imperative/Analysis/DeductiveVerification.lean`](https://github.com/strata-org/Strata/blob/main/Strata/DL/Imperative/Analysis/DeductiveVerification.lean)
and its Core instance
[`Core/Analysis/DeductiveVerification.lean`](https://github.com/strata-org/Strata/blob/main/Strata/Languages/Core/Analysis/DeductiveVerification.lean))
states the deductive mode per assertion instead, closer to what the verifier reports.

### Verdicts

A deductive verifier gives each assertion a {name Strata.Analysis.Verdict}`Verdict`:

- `valid`: the assertion holds on every run from every entry of the program;
- `failed e`: from the entry `e`, some run raises a trace on which the assertion is not valid;
- `unknown`: no claim, for example when some verification condition is not proved. It may
  carry an entry, such as that of a model the solver returned, and still claims nothing.

An entry is a starting point for runs: for Core, an entry procedure together with values for
its variables. A verdict names an entry, never an intermediate configuration, so a `failed`
verdict is a counterexample the user can replay from the start of a procedure.

{docstring Strata.Analysis.VerdictCorrect}

### Deductive Verification

A report, one verdict per assertion, is deductive verification of a program when every
verdict in it is correct:

{docstring Strata.Analysis.DeductiveVerification}

The definition is stated once for any family of event languages, so it covers structured
bodies, CFG bodies and the declarations of a program alike. `unknown` is always correct, so
an analyzer that answers `unknown` everywhere is trivially sound. What makes a verifier useful
is how many `valid` and `failed` verdicts it gives.

### Deductive Verification of Core Programs

{name Core.Specification.Analysis.DeductiveVerificationOnCoreWith}`DeductiveVerificationOnCoreWith`
reads the results of Core's verifier as verdicts and states that they are deductive
verification of the program. A Core program has two kinds of entries:

- a procedure entry runs a procedure's body from an environment the procedure may start in,
  with the functions declared before the procedure under any model of them;
- the declarations entry walks the program's declarations in order, assuming each axiom and
  `distinct` declaration and asserting each `lemma`.

`StrataTest/Languages/Core/Tests/CoreEntriesTests.lean` pins down both kinds on small
programs.

The verdicts come from the verifier's results by
{name Core.Specification.Analysis.vcResultsVerdict}`vcResultsVerdict`: an assertion is `valid`
when some result is for its label and every result passes, and `unknown` otherwise. Every
result must pass, because a procedure is verified against its callees' contracts, which hold on
runs only when the callees' own obligations pass too. The results carry no entry, so they never
claim `failed`.

For a program without procedures, the definition also asks for exactly one result per lemma
of the program ({name Core.Specification.Analysis.ResultsCover}`ResultsCover`).
`StrataTest/Languages/Core/Tests/ResultsCoverTests.lean` shows why, on the program
`lemma [l1]: true; lemma [l2]: false;`. A pipeline that drops `l2` leaves a program whose only
lemma `l1` the back end proves. The results then give `l2` the verdict `unknown`, which is
always correct, so without `ResultsCover` they would count as deductive verification of the
original program, although they say nothing about `l2`.

### Deductive Verification through the Pipeline

The verifier runs a pipeline of transform phases before it generates verification conditions,
so its results are about the transformed program. A phase must carry deductive verification
back from its output to its input
({name Core.Specification.Analysis.PhasePreservesDeductiveVerificationFrom}`PhasePreservesDeductiveVerificationFrom`).
A phase gets this property when it overapproximates the runs of every entry
({name Core.Specification.Analysis.PhaseOverapproximatesFrom}`PhaseOverapproximatesFrom`) and
keeps the names of the lemmas
({name Core.Specification.Analysis.PhaseKeepsLemmaLabels}`PhaseKeepsLemmaLabels`). A
sequence of such phases has it too.

Only `valid` verdicts carry back
({name Strata.Analysis.Verdict.keepValid}`Verdict.keepValid`). A `failed` verdict is about a
run of the transformed program, and an overapproximating phase may add runs that the original
does not have.

{name Core.Specification.Analysis.CoreVerifyIsDeductive}`CoreVerifyIsDeductive` states that
`Core.verify` is a deductive verifier for every configuration whose pipeline phases each carry
deductive verification back and filter no procedure. It is stated with state-free variants of
the definitions above (`PhasePreservesDeductiveVerification` over
`DeductiveVerificationOnCore`). It is a statement,
not yet a theorem: proving it needs the correctness of the back end, symbolic evaluation and
obligation extraction, and the soundness of the solver.
Proving the phases correct is a separate task. `MonomorphizeFunctionsCorrect.lean`, for
example, proves `PhaseOverapproximatesFrom` for function monomorphization on programs without
procedures.
The symexec phase of `--vcgen symexec` (the path explorer) is proved to over-approximate the checked
body of each procedure, under every merge policy, in a per-procedure form
(`symExecPhase_checks_every_procedure`) rather than as `PhaseOverapproximatesFrom`.

# Reasoning about Program Transformations

Strata's program transformations (passes) live in `Strata/Transform/`, together with their
correctness proofs. Most passes rewrite Core programs, and Core's verifier runs them as phases
of a pipeline (`Core.PipelinePhase`, in `Strata/Languages/Core/PipelinePhase.lean`).
[`Strata/Transform/README.md`](https://github.com/strata-org/Strata/blob/main/Strata/Transform/README.md)
describes the files of a pass and lists the forms its correctness statements take.

## Correctness of Program Transformations

A transformation is correct for verification when a verified output certifies the input. The
primary specification is trace overapproximation
([`Strata/Transform/Specification.lean`](https://github.com/strata-org/Strata/blob/main/Strata/Transform/Specification.lean)):
every execution of the source is matched by an execution of the target with related traces and
related final environments. The target may have more executions than the source, never fewer.

{docstring Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen}

{docstring Imperative.Specification.Transform.OverapproximatesTraces}

Between the two, `OverapproximatesTracesUptoWhen` uses one trace relation for both the prefixes
and the finished runs, and `OverapproximatesTracesWhen` also fixes the environment relations to
equality. Many pass proofs state the first:

{docstring Imperative.Specification.Transform.OverapproximatesTracesUptoWhen}

{docstring Imperative.Specification.Transform.OverapproximatesTracesWhen}

The general member of the family lets the source and target differ in their events and their
environments. Loop elimination, for example, drops the events of the iterations it skips, and
call elimination adds temporaries. Laws about the family let a pass's proof be reused:

- Validity carries back: if the target's assertions are valid and the trace relation reflects
  validity, the source's are valid.
- Hoare triples carry back: when the traces are equal,
  {name Imperative.Specification.Transform.overapproximatesTraces_triple}`overapproximatesTraces_triple`
  turns a triple on the target `T(s)` into the same triple on `s`, and
  {name Imperative.Specification.Transform.overapproximatesTraces2UptoWhen_triple_general}`overapproximatesTraces2UptoWhen_triple_general`
  does the same for related traces, when the relations reflect validity and carry
  reachability and the postcondition back.
- Overapproximations compose, both along a pipeline of passes (vertical composition) and
  across the statements of a block (horizontal composition).

### Statement-Level Correctness Statements

These are about one statement list, usually a procedure body, and the list the pass turns it
into. Besides the overapproximation itself, Core passes state two of its consequences:

- `assertValid` (for example `Core.LoopElim.assertValid`) states
  {name Imperative.Specification.Transform.AssertValidityPreservedWhen}`AssertValidityPreservedWhen`:
  an assertion valid on every trace of the output is valid on every trace of the input.
- `triple` (for example `Core.LoopElim.triple`) carries a Hoare triple proved on the output
  back to the input, when the trace relation matches events one by one.

### Program-Level Correctness Statements

These are about a whole program or a whole `PipelinePhase`:

- `*_coreProgram` lifts a statement-level result to the program: each body of the input is
  related to the body at the same declaration index of the output (for example
  `Core.LoopElim.overapproximatesTraces_coreProgram`).
- `PhasePreservesContractTripleWhen` says that a phase carries every procedure's contract triple
  from its output back to its input, and `PhasePreservesWellTypedWhen` that it keeps programs
  well typed. Both are in `Strata/Transform/CoreSpecification.lean`.
- `PhaseOverapproximatesFrom` with `PhaseKeepsLemmaLabels`, or, on programs without
  procedures, `PhaseReflectsLemmas` with `PhaseKeepsLemmaLabels`, carry deductive
  verification back (previous section).

### Carrying a Proof Back through a Pass

The `HoareAfter*.lean` tests show what this buys in practice: prove a contract on the
simpler output of a pass, then carry it back to the original program with the pass's
correctness theorem. `HoareAfterLoopElim.lean` proves the contract of a loop without an
invariant:

```
procedure Count(out y : int)
spec { ensures !(int.le(y, 9)); }
{ y := 0; while (int.le(y, 9)) { y := int.add(y, 1); } }
```

Loop elimination replaces the loop by a loop-free `if`: when the guard holds, its branch runs
one arbitrary iteration and ends with `assume !(int.le(y, 9))`, and otherwise the guard is
already false. The structural rules prove the contract of the output directly.
`Core.LoopElim.loopElimPipelinePhase_preservesContractTriple` carries it back to the
type-checked `Count`. The same file also checks the transport on a loop left by `exit`: the
source meets no triple, so neither does its output.

`HoareAfterCallElim.lean` does the same for calls. Call elimination replaces
`call Inc(x, out r)` by the callee's contract:

```
var $__callElimTmp_arg_0 : int := x;
var $__callElimTmp_r_1 : int := r;
check [$__callElimAssert_Inc_requires_0_2]: int.ge($__callElimTmp_arg_0, 0);
havoc r;
assume [$__callElimAssume_Inc_ensures_1_3]: int.gt(r, $__callElimTmp_arg_0);
```

The caller's contract is proved on this body with the structural rules, and
`Core.CallElim.triple_coreProgram` carries it back given `Inc`'s own contract.

The other `HoareAfter*.lean` tests follow the same pattern for the other passes:

- `HoareAfterInsertLoopInv.lean`: inserting the checks of loop invariants and measures;
- `HoareAfterCFGLoopElim.lean`: cutting the loops of a CFG body;
- `HoareAfterNondetElim.lean`: replacing nondeterministic choices by fresh Boolean variables;
- `HoareAfterLoopInitHoist.lean`: hoisting a declaration out of a loop body;
- `HoareAfterStructuredToUnstructured.lean` and `HoareAfterStructuredToUnstructuredPipeline.lean`:
  lowering a structured body to a CFG;
- `HoareAfterSSA.lean`: static single assignment;
- `HoareAfterSimplify.lean`, `HoareAfterDeadDefElim.lean`, `HoareAfterContextualRewrite.lean`:
  simplification, dead definition elimination and contextual rewriting;
- `HoareAfterGenOpaqueTypeParams.lean` and `HoareAfterCallElimPoly.lean`: replacing type
  parameters by opaque types, and call elimination with polymorphic procedures;
- `SeparationAfterContextualRewrite.lean`: a separation contract carried back through
  contextual rewriting.

Each test names the premises the pass's theorem needs and shows how they are discharged for a
concrete program, which is the usual starting point for proving a new program through a pass.
