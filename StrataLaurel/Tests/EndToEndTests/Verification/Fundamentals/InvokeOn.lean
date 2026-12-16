/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#eval testLaurelVerification
    (options := { verifyOptions := { Core.VerifyOptions.quiet with solver := "z3" } }) <|
#strata
program Laurel;
procedure P(x: int): bool;
procedure Q(x: int): bool;

procedure assertP(x: int): int requires P(x);
procedure needsPAndQsInvoke1(): int {
  return assertP(3)
};

procedure PAndQ(x: int)
  invokeOn P(x)
  opaque
  ensures P(x) && Q(x);

procedure needsPAndQsInvoke2(): int {
  return assertP(3)
};

// The axiom fires because P(x) appears in the goal.
procedure fireAxiomUsingPattern(x: int)
  opaque
{
  check P(x)
};

procedure axiomDoesNotFireBecauseOfPattern(x: int)
  opaque
{
  check Q(x)
//^^^^^^^^^^ error: assertion could not be proved
};

procedure A(x: int, y: real): bool;
procedure B(x: real): bool;
procedure AAndB(x: int, y: real)
  invokeOn A(x, y)
  opaque
  ensures A(x, y) && B(y);

procedure invokeA(x: int, y :real)
  opaque
{
  check A(x, y)
};

procedure invokeB(x: int, y :real)
  opaque
{
  check B(y)
//^^^^^^^^^^ error: assertion could not be proved
};

procedure R(x: int): bool;
procedure badPostcondition(x: int)
  invokeOn R(x)
  opaque
  ensures R(x)
//        ^^^^ error: postcondition could not be proved
{
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of procedure 'R' in a contract has no pure form: its body is not a single returned expression, Cortex does not support a call of procedure 'A' in a contract has no pure form: its body is not a single returned expression, Cortex does not support a call of procedure 'P' in a contract has no pure form: its body is not a single returned expression, Cortex does not support a call of procedure 'P' in a contract has no pure form: its body is not a single returned expression]
#end

/-! ## A trigger over a composite-valued file-scope global's heap field

`invokeOn P(c#value)` names hidden state: `c` is a file-scope global and `c#value`
lives in the heap, so by the time `contractPass` builds the axiom both have become
inputs of `cellTrigger` (`heapParameterizationPass` and `globalParameterizationPass`
run before it). The axiom is therefore quantified over them with `P(c#value)` as its
pattern, and `usesCellTrigger` receives the `ensures` without ever calling
`cellTrigger`.

`unimpliedArgument` is the control that rules out the two assertions above holding
vacuously: the axiom says nothing about `c#value + 1`, so the same shape one argument
away stays unprovable.

`bumpCell`/`observesBump` carry the other piece of hidden-state metadata on the same
global: `modifies c` is what makes the field write legal and what lets the caller
observe it. Deleting the `invokeOn` line, or either `modifies c`, makes this program
fail — the point of writing it as a source program rather than as a count of
translation diagnostics. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite MetadataCell {
  var value: int
}
var c: MetadataCell := <??>
procedure P(x: int): bool;
procedure Q(x: int): bool;
procedure cellTrigger()
  invokeOn P(c#value)
  opaque
  ensures P(c#value) && Q(c#value)
  reads c;
procedure usesCellTrigger()
  opaque
{
  check P(c#value);
  check Q(c#value)
};
procedure unimpliedArgument()
  opaque
{
  check P(c#value + 1)
//^^^^^^^^^^^^^^^^^^^^ error: assertion could not be proved
};
procedure bumpCell()
  opaque
  ensures c#value == 7
  modifies c
{
  c#value := 7
};
procedure observesBump()
  opaque
  modifies c
{
  bumpCell();
  check c#value == 7
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of procedure 'P' in a contract has no pure form: its body is not a single returned expression]
#end

/-! ## Which heap-field triggers the SMT encoder keeps

A procedure that reads `c#value` gets an axiom quantified over the heap as well as over `c`.
`invokeOn P(c#value)` mentions the heap through the field read, so the SMT encoder keeps its
group; `invokeOn P(c)` does not, so the encoder drops it (`Core.filterTriggers`). This prints what
is wrong with each group the encoder drops from the program's formulas
(`Core.Program.droppedTriggerGroups`). -/

/-- The problem of each trigger group the SMT encoder drops from the Core program `p` lowers to. -/
private def droppedTriggerGroups (p : StrataDDM.Program) : IO Unit := do
  let .ok laurel := Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProgram p)
    | throw (IO.userError "translation failed")
  let (some core, _) ← Laurel.translate {} laurel | throw (IO.userError "lowering failed")
  let .ok core := Core.typeCheck Core.VerifyOptions.quiet core
    | throw (IO.userError "Core type checking failed")
  for (_, problem) in core.droppedTriggerGroups do
    IO.println (problem.format.pretty 100)

/--
info: in the trigger group {R$asFunction(c)}, no pattern of the group mentions the bound variable $heap
-/
#guard_msgs in
#eval droppedTriggerGroups <|
#strata
program Laurel;
composite MetadataCell {
  var value: int
}
var c: MetadataCell := <??>
procedure P(x: int): bool;
procedure R(x: MetadataCell): bool;
procedure keptTrigger()
  invokeOn P(c#value)
  opaque
  ensures P(c#value)
  reads c;
procedure droppedTrigger()
  invokeOn R(c)
  opaque
  ensures R(c) && P(c#value)
  reads c;
#end

/-! ## A trigger that is itself a quantifier

`invokeOn forall(x: nat) => P(x) & g == g` is the one `invokeOn` shape nothing else here
reaches: the clause is a quantified term rather than a bare predicate application. The global
`g` is what makes it bite. `trigger` has an implementation, so its effects are inferred (it
cannot carry an explicit `reads g`), `globalParameterizationPass` turns the read into an input
parameter, and `contractPass` then quantifies the axiom over that parameter with the clause as
the innermost quantifier's PATTERN (`mkInvokeOnAxiom`). The pattern slot therefore receives a
`forall`.

The `ensures` is what makes this a verification case at all. `contractPass`
discards an `invokeOn` whose procedure has no postcondition — `if postconds.isEmpty then
{ proc with invokeOn := none }` — so without `ensures g >= 0` no axiom is built, nothing is
encoded, and the program verifies silently.

A pattern may not contain a quantifier, so the SMT encoder drops the group, and the lemma
reaches the solver with no trigger: the solver picks its own instantiations, and the program
verifies. -/

#eval testLaurelVerification <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
var g: nat := 0
procedure P(x: int): bool;
procedure trigger()
  invokeOn forall(x: nat) => P(x) & g == g
  opaque
  ensures g >= 0
{ };
#end

/-! The axiom built from such an `invokeOn` reaches the solver even though its group is dropped.
Here the postcondition `g < 0` contradicts the constraint on `g`, so the procedure fails to
establish it, and the axiom it adds is false: with the axiom, `assert false` in `user` is proved.
If the axiom did not reach the solver, that assertion would fail. -/

#eval testLaurelVerification <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
var g: nat := 0
procedure P(x: int): bool;
procedure trigger()
  invokeOn forall(x: nat) => P(x) & g == g
  opaque
  ensures g < 0
//        ^^^^^ error: postcondition does not hold
{ };
procedure user() opaque { check false };
// current cortex-verify: extra L11 error: assertion does not hold
#end

/-! ## The axioms of procedures on a cycle of calls

`A` and `B` call each other, so their Core procedures form one procedure block, and `A`'s
`invokeOn` axiom is placed after that block: it holds after the block, for none of its members.
So it proves neither `A`'s own postcondition nor `B`'s assertion, but it proves the assertion of
`afterCycle`, which calls `A` and so comes after the block. The two programs differ only in which
of `A` and `B` is written first. -/

#eval testLaurelVerification
    (options := { verifyOptions := { Core.VerifyOptions.quiet with solver := "z3" } }) <|
#strata
program Laurel;
procedure T(n: int): bool;
procedure A(n: int)
  invokeOn T(n)
  opaque
  ensures T(n)
//        ^^^^ error: postcondition does not hold
{
  if n > 0 then { B(n - 1) } else { }
};
procedure B(n: int)
  opaque
{
  if n > 0 then { A(n - 1) } else { };
  check T(n + 100)
//^^^^^^^^^^^^^^^^ error: assertion does not hold
};
procedure afterCycle(n: int)
  opaque
{
  A(0);
  check T(n + 100)
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of procedure 'T' in a contract has no pure form: its body is not a single returned expression]
#end

#eval testLaurelVerification
    (options := { verifyOptions := { Core.VerifyOptions.quiet with solver := "z3" } }) <|
#strata
program Laurel;
procedure T(n: int): bool;
procedure B(n: int)
  opaque
{
  if n > 0 then { A(n - 1) } else { };
  check T(n + 100)
//^^^^^^^^^^^^^^^^ error: assertion does not hold
};
procedure A(n: int)
  invokeOn T(n)
  opaque
  ensures T(n)
//        ^^^^ error: postcondition does not hold
{
  if n > 0 then { B(n - 1) } else { }
};
procedure afterCycle(n: int)
  opaque
{
  A(0);
  check T(n + 100)
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of procedure 'T' in a contract has no pure form: its body is not a single returned expression]
#end
