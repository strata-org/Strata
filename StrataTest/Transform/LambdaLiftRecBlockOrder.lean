/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands
meta import Strata.Transform.LambdaLift
meta import StrataTest.Languages.Core.Tests.ReparseTestUtils

meta section

/-! # Where lambda lifting declares the functions it lifts

A function lifted from a recursive function block is declared before the block, without its
axiom, which follows the block as a program axiom: below, the body of `foo` calls `$__lam_0`,
lifted from `foo`, and the axiom of `$__lam_0` calls `foo`. A function lifted from any other
declaration is declared just before it with its axiom: `$__lam_1`, lifted from `bar`, precedes
`bar`. -/

open Core Strata

private def recPgm :=
#strata
program Core;

datatype MyNat { Zero(), Succ(pred: MyNat) };

function gi(f : int -> int) : int;

rec function foo(@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else gi(fun x : int => int.add(x, foo(MyNat..pred(n))))
};

function bar(y : int) : int
{
  gi(fun x : int => int.mul(x, y))
}

procedure Test()
{
  assert [t]: foo(Zero()) == foo(Zero());
};
#end

/-- `pgm` type checked, and its lambda lifting, which avoids the names `taken p` for the type
    checked program `p`. -/
private def lifted (pgm : StrataDDM.Program)
    (taken : Core.Program → Std.HashSet String := fun _ => {}) :
    IO (Core.Program × Core.Program) := do
  let p := (TransM.run Inhabited.default (translateProgram pgm)).fst
  let .ok p := Core.typeCheck .quiet p | throw (IO.userError "type checking failed")
  let (r, _) := (Core.LambdaLift.run p (taken p)).run Core.Transform.CoreTransformState.emp
  let .ok (_, p') := r | throw (IO.userError "lambdaLift failed")
  return (p, p')

/-- The operators the expressions `es` call. -/
private def calls (es : List Core.Expression.Expr) : List String :=
  ((es.flatMap Lambda.LExpr.getOps).map fun (o : Core.Expression.Ident) => o.name).eraseDups

/-- The name of a declaration, with the members of a recursive function block in brackets, for
    a lifted function the other operators its axioms call, and for an axiom the operators it
    calls. -/
private def describe (d : Core.Decl) : String :=
  let fn (f : Core.Function) : String :=
    if f.name.name.startsWith Core.NameMangling.liftedLambdaPrefix then
      s!"{f.name.name} calls {(calls f.axioms).filter (· != f.name.name)}"
    else f.name.name
  match d with
  | .func f _ => fn f
  | .recFuncBlock fs _ => s!"rec {fs.map fn}"
  | .ax a _ => s!"axiom {a.name} calls {calls [a.e]}"
  | d => d.name.name

/--
info: [MyNat, gi, $__lam_0 calls [], rec [foo],
axiom $__lam_0_axiom_0 calls [$__lam_0, Int.Add, foo, MyNat..pred],
$__lam_1 calls [Int.Mul], bar, Test]
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  let (_, p') ← lifted recPgm
  IO.println (p'.decls.map describe)

/-! The name of an axiom lifted from a recursive function block is fresh: below, the program
already has an axiom named `$__lam_0_axiom_0`, which the pipeline's `liftTaken` puts in the
names to avoid, so the axiom of `$__lam_0` is named apart from it, and the output type
checks. -/

private def clashPgm :=
#strata
program Core;

datatype MyNat { Zero(), Succ(pred: MyNat) };

function gi(f : int -> int) : int;

function gi2(x : int) : int;

axiom [$__lam_0_axiom_0]: gi2(0) == gi2(0);

rec function foo(@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else gi(fun x : int => int.add(x, foo(MyNat..pred(n))))
};
#end

/--
info: [MyNat, gi, gi2, $__lam_0_axiom_0, $__lam_0, foo, $__lam_0_axiom_0_1]
type checks: true
-/
#guard_msgs in
#eval show IO Unit from do
  let (_, p') ← lifted clashPgm
    (Core.LambdaLift.liftTaken false Core.Factory Lambda.FactoryG.default)
  IO.println (p'.decls.map (·.name.name))
  IO.println s!"type checks: {(Core.typeCheck .quiet p').isOk}"

private def recOnlyPgm :=
#strata
program Core;

datatype MyNat { Zero(), Succ(pred: MyNat) };

function gi(f : int -> int) : int;

rec function foo(@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else gi(fun x : int => int.add(x, foo(MyNat..pred(n))))
};

procedure Test()
{
  assert [t]: foo(Zero()) == foo(Zero());
};
#end

/-! The output of lambda lifting on a program whose only lambda is in a recursive function
block type checks, and prints as text that parses back to a program with the same
declarations, the lifted function's axiom included, which prints the same. -/

/--
info: type checks: true
conversion errors: false
program Core;

datatype MyNat {
  Zero(),
  Succ(pred : MyNat)
};
function gi (f : int -> int) : int;
function $__lam_0 (k0 : MyNat) : int -> int;
rec function foo (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else gi($__lam_0(n))
};
axiom [$__lam_0_axiom_0]: forall __q0 : MyNat :: forall x : int ::  { $__lam_0(__q0, x) }
  $__lam_0(__q0, x) == int.add(x, foo(MyNat..pred(__q0)));
procedure Test ()
{
  assert [t]: foo(Zero) == foo(Zero);
};

reparsed: [MyNat, gi, $__lam_0, foo, $__lam_0_axiom_0, Test]
reprints the same: true
reparsed type checks: true
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  let (_, p') ← lifted recOnlyPgm
  IO.println s!"type checks: {(Core.typeCheck .quiet p').isOk}"
  let printed := (Core.formatProgram p').pretty
  IO.println s!"conversion errors: {(Strata.Test.CoreReparse.withoutErrorBlock printed) != printed}"
  IO.println printed
  match ← Strata.Test.CoreReparse.parseAndTranslate printed with
  | .error e => IO.println s!"does not parse: {e}"
  | .ok q =>
    IO.println s!"reparsed: {q.decls.map (·.name.name)}"
    IO.println s!"reprints the same: {(Core.formatProgram q).pretty == printed}"
    IO.println s!"reparsed type checks: {(Core.typeCheck .quiet q).isOk}"

/-! The program without `bar` verifies end to end, with recursive functions encoded as
uninterpreted functions with axioms (the default) and as `define-fun-rec` definitions. The
query of `v` holds the function lifted from `foo` and its axiom, which calls `foo`. The
verification pipelines hand lambdaLift `foo` as a plain function, not as a recursive function
block, so these runs check the verdicts and do not reach the placement above, which applies
when lambdaLift receives a recursive function block, as under a custom phase order. -/

private def recPgmNoBar : StrataDDM.Program :=
#strata
program Core;

datatype MyNat { Zero(), Succ(pred: MyNat) };

function gi(f : int -> int) : int;

rec function foo(@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else gi(fun x : int => int.add(x, foo(MyNat..pred(n))))
};

procedure Test()
{
  assert [t]: foo(Zero()) == foo(Zero());
};

procedure P(m : MyNat) spec {
  requires [h]: MyNat..isZero(m);
}
{
  assert [v]: foo(m) == 0;
  assert [w]: foo(Succ(m)) == gi(fun x : int => int.add(x, foo(m)));
};
#end

/--
info:
Obligation: foo_terminates_0
Property: assert
Result: ✅ pass

Obligation: foo_body_calls_MyNat..pred_0
Property: assert
Result: ✅ pass

Obligation: t
Property: assert
Result: ✅ pass

Obligation: v
Property: assert
Result: ✅ pass

Obligation: w
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify recPgmNoBar (options := Core.VerifyOptions.quiet)

/--
info:
Obligation: foo_terminates_0
Property: assert
Result: ✅ pass

Obligation: foo_body_calls_MyNat..pred_0
Property: assert
Result: ✅ pass

Obligation: t
Property: assert
Result: ✅ pass

Obligation: v
Property: assert
Result: ✅ pass

Obligation: w
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify recPgmNoBar
  (options := { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/-! The claims of `lambdaLiftPipelinePhase` that have an executable check hold on its output
for these programs, as `LambdaHigherOrderTests` checks them on the programs of that file:
the output has no lambda, and each fact the phase preserves that holds of the input holds of
the output. -/

/-- The claims of `lambdaLift` that fail on its output for `pgm`, after type checking. -/
private def failedClaims (pgm : StrataDDM.Program) : IO (List String) := do
  let (p, p') ← lifted pgm
  let mut failed := []
  unless (Core.ProgramFact.noLambdas.check?.map (· p')).getD false do
    failed := "noLambdas" :: failed
  for f in Strata.Pipeline.factsOf Core.lambdaLiftPipelinePhase.preserves do
    if let some c := f.check? then
      if c p && !c p' then failed := f.name :: failed
  return failed.reverse

/-- info: [[], [], []] -/
#guard_msgs in
#eval show IO Unit from do
  IO.println (← [(recPgm : StrataDDM.Program), (recOnlyPgm : StrataDDM.Program),
    recPgmNoBar].mapM failedClaims)