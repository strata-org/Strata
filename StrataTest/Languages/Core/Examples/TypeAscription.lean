/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import StrataTest.Languages.Core.Tests.TestUtil
meta import StrataTest.Languages.Core.Tests.ReparseTestUtils
import StrataDDM.Integration.Lean.HashCommands

meta section
---------------------------------------------------------------------
open Strata
open StrataDDM (Program)
open Core.TestUtil (coreVerdict translate)

/-!
# Type ascription `(e : T)`

An ascription fixes the type instance of a polymorphic expression that nothing
else determines. It desugars to the identity `(fun x : T => x)(e)` and prints
back as `(e : T)`.
-/

/-- `emp` and `sz` are polymorphic, and nothing in `sz(emp()) == 0` fixes their
    type parameter. -/
private def unfixedPgm : Program :=
#strata
program Core;

function emp<T>() : Sequence T;
function sz<T>(s : Sequence T) : int;

axiom [szEmp]: sz(emp()) == 0;
#end

/--
info: REJECTED: Axiom 'szEmp' leaves a type undetermined: it mentions an unresolved type variable; fix the type, for instance by writing a type ascription `(e : T)` or annotating a binder
-/
#guard_msgs in
#eval coreVerdict (translate unfixedPgm)

/-- An ascription is written in its own parentheses, also as a call argument:
    `sz((emp() : Sequence A))`. The ascriptions fix the instances to the declared type `A`.
    `n() == n()` has two instances of `n`; ascribing one fixes the other through the
    equality. -/
private def ascribedPgm : Program :=
#strata
program Core;

type A;
function emp<T>() : Sequence T;
function sz<T>(s : Sequence T) : int;
function n<T>() : T;

axiom [szEmp]: sz((emp() : Sequence A)) == 0;

procedure P()
{
  var t : Sequence A := (emp() : Sequence A);
  assert [szEmpA]: sz((emp() : Sequence A)) == 0;
  assert [szT]: sz(t) == 0;
  assert [nRefl]: (n() : A) == n();
};
#end

-- The ascriptions print back as written.
/--
info: program Core;

type A;
function emp<T> () : Sequence T;
function sz<T> (s : Sequence T) : int;
function n<T> () : T;
axiom [szEmp]: sz((emp : Sequence A)) == 0;
procedure P ()
{
  var t : Sequence A := (emp : Sequence A);
  assert [szEmpA]: sz((emp : Sequence A)) == 0;
  assert [szT]: sz(t) == 0;
  assert [nRefl]: (n : A) == n;
};
-/
#guard_msgs in
#eval translate ascribedPgm

/-- The printed form of `ascribedPgm`, parsed again. -/
private def reprintedPgm : Program :=
#strata
program Core;

type A;
function emp<T> () : Sequence T;
function sz<T> (s : Sequence T) : int;
function n<T> () : T;
axiom [szEmp]: sz((emp : Sequence A)) == 0;
procedure P ()
{
  var t : Sequence A := (emp : Sequence A);
  assert [szEmpA]: sz((emp : Sequence A)) == 0;
  assert [szT]: sz(t) == 0;
  assert [nRefl]: (n : A) == n;
};
#end

-- The printed form round-trips: it parses to the same program.
/-- info: true -/
#guard_msgs in
#eval toString (Std.format (translate reprintedPgm)) == toString (Std.format (translate ascribedPgm))

/-- info: ACCEPTED -/
#guard_msgs in
#eval coreVerdict (translate ascribedPgm)

/--
info:
Obligation: szEmpA
Property: assert
Result: ✅ pass

Obligation: szT
Property: assert
Result: ✅ pass

Obligation: nRefl
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify ascribedPgm (options := .quiet)

/-! The type-checking phase keeps each ascription, and the phase after it erases it: its output
holds `e` itself, its operators annotated at the instance, and no beta-redex. The input has the
ascriptions' redexes. -/

/-- Whether `p` has no beta-redex, and `p` after the type-checking and erasure phases, printed
    with the operators' instance annotations. -/
private def checkedByPhase (p : Core.Program) : IO Unit := do
  IO.println s!"input noBetaRedexes: {Core.Program.allExprs Lambda.LExpr.noBetaRedex p}"
  let phases := do
    let (_, q) ← (Core.typeCheckPipelinePhase .quiet).transform p
    Core.eraseAscriptionsPipelinePhase.transform q
  match Core.Transform.run p (fun _ => phases) with
  | .error e => IO.println (toString (e.format none))
  | .ok (_, q) =>
    IO.println s!"output noBetaRedexes: {Core.Program.allExprs Lambda.LExpr.noBetaRedex q}"
    for d in q.decls do
      match d with
      | .ax a _ => IO.println (Lambda.LExpr.instToFormatLExpr Core.CoreLParams.mono _ |>.format a.e)
      | _ => pure ()

/--
info: input noBetaRedexes: false
output noBetaRedexes: true
(((~sz : (arrow (Sequence A) int)) (~emp : (Sequence A))) == #0)
-/
#guard_msgs in
#eval checkedByPhase (translate ascribedPgm)

/-- A program after the type-checking phase, as `strata transform` prints it: the ascriptions
    print as written, so the printed program checks again with the same verdict. -/
private def printChecked (p : Core.Program) : IO Unit := do
  match Core.Transform.run p (Core.typeCheckPipelinePhase .quiet).transform with
  | .error e => IO.println (toString (e.format none))
  | .ok (_, q) =>
    let printed := (Core.formatProgram q).pretty
    IO.println printed
    match ← Strata.Test.CoreReparse.parseAndTranslate printed with
    | .error e => IO.println s!"reparse error: {e}"
    | .ok r => IO.println (coreVerdict r)

/--
info: program Core;

type A;
function emp<T> () : Sequence T;
function sz<T> (s : Sequence T) : int;
function n<T> () : T;
axiom [szEmp]: sz((emp : Sequence A)) == 0;
procedure P ()
{
  var t : Sequence A := (emp : Sequence A);
  assert [szEmpA]: sz((emp : Sequence A)) == 0;
  assert [szT]: sz(t) == 0;
  assert [nRefl]: (n : A) == n;
};

ACCEPTED
-/
#guard_msgs in
#eval printChecked (translate ascribedPgm)

/-- Ascriptions in an `if` operand, under a polymorphic call, on a constructor and on a tester's
    argument, and at a caller's type parameter named like the callee's, print as written after
    type checking. -/
private def iteAndCtorPgm : Program :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
function emp<T>() : Sequence T;
function sz<T>(s : Sequence T) : int;
function len<T>(l : MyList T) : int;
function id<T>(x : T) : T;

function isEmp<T>(s : Sequence T) : bool {
  sz(s) == sz((emp() : Sequence T))
}

procedure P(c : bool, d : bool)
{
  assert [ite]: (emp() : Sequence int) == (if c then emp() else emp());
  assert [nested]: sz((if c then (emp() : Sequence int) else if d then emp() else emp())) == 0;
  assert [ctor]: len((Nil() : MyList int)) == 0;
  assert [poly]: sz(id((emp() : Sequence int))) == 0;
  assert [tester]: MyList..isNil((Nil() : MyList int));
};
#end

/--
info: program Core;

datatype MyList (a : Type) {
  Nil(),
  Cons(hd : a, tl : MyList a)
};
function emp<T> () : Sequence T;
function sz<T> (s : Sequence T) : int;
function len<T> (l : MyList T) : int;
function id<T> (x : T) : T;
function isEmp<T> (s : Sequence T) : bool {
  sz(s) == sz((emp : Sequence T))
}
procedure P (c : bool, d : bool)
{
  assert [ite]: (emp : Sequence int) == (if c then emp else emp);
  assert [nested]: sz(if c then (emp : Sequence int) else if d then emp else emp) == 0;
  assert [ctor]: len((Nil : MyList int)) == 0;
  assert [poly]: sz(id((emp : Sequence int))) == 0;
  assert [tester]: MyList..isNil((Nil : MyList int));
};

ACCEPTED
-/
#guard_msgs in
#eval printChecked (translate iteAndCtorPgm)

/-- A datatype measure is the parameter itself; an ascribed one is rejected, with a hint. -/
private def ascribedMeasurePgm : Program :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };

rec function len (l : MyList int) : int
  decreases (l : MyList int)
{
  if MyList..isNil(l) then 0 else int.add(1, len(MyList..tl(l)))
};
#end

/--
info: REJECTED: recursive function 'len': decreases expression must have type int or be a parameter of a datatype type, got '(MyList int)'; a datatype parameter is written bare, as in `decreases l`, not ascribed
-/
#guard_msgs in
#eval coreVerdict (translate ascribedMeasurePgm)

/-- An ascribed literal as the argument of a built-in operator. -/
private def literalPgm : Program :=
#strata
program Core;

procedure P()
{
  assert [sum]: int.add((5 : int), 1) == 6;
};
#end

/--
info:
Obligation: sum
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify literalPgm (options := .quiet)

/-- A written identity application stays an application: only an ascription's own identity,
    whose binder has a reserved name, prints back as `(e : T)`. -/
private def identityPgm : Program :=
#strata
program Core;

procedure P()
{
  assert [id]: (fun x : int => x)(1) == 1;
};
#end

/--
info: program Core;

procedure P ()
{
  assert [id]: (fun x : int => x)(1) == 1;
};
-/
#guard_msgs in
#eval translate identityPgm

/-- An abstraction written with the ascription's binder name and the identity body is an
    identity like an ascription's, so erasing it keeps the meaning: `(λ $__ascribe : int. %0) 1
    == 1` is accepted, and the type-checking phase leaves `1 == 1`. -/
private def forgedAscriptionPgm : Core.Program :=
  let one : Core.Expression.Expr := .intConst Core.coreLoc 1
  let ident : Core.Expression.Expr :=
    .abs Core.coreLoc "$__ascribe" (some .int) (.bvar Core.coreLoc 0)
  { decls := [.ax { name := "forged", e := .eq Core.coreLoc (.app Core.coreLoc ident one) one }
      .empty] }

/--
info: input noBetaRedexes: false
output noBetaRedexes: true
(#1 == #1)
-/
#guard_msgs in
#eval checkedByPhase forgedAscriptionPgm

/-- Ascriptions in a quantifier's trigger and body, and in a function body, give the verdicts
    of the same program without them. -/
private def nestedPgm : Program :=
#strata
program Core;

function f(x : int) : int;
function two() : int { int.add((1 : int), 1) }
axiom [fId]: forall x : int :: { f((x : int)) } f((x : int)) == x;

procedure P()
{
  assert [f3]: f(3) == 3;
  assert [two]: two() == 2;
  assert [wrong]: f(3) == 4;
};
#end

/-- `nestedPgm` without its ascriptions. -/
private def nestedPlainPgm : Program :=
#strata
program Core;

function f(x : int) : int;
function two() : int { int.add(1, 1) }
axiom [fId]: forall x : int :: { f(x) } f(x) == x;

procedure P()
{
  assert [f3]: f(3) == 3;
  assert [two]: two() == 2;
  assert [wrong]: f(3) == 4;
};
#end

/--
info:
Obligation: f3
Property: assert
Result: ✅ pass

Obligation: two
Property: assert
Result: ✅ pass

Obligation: wrong
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify nestedPgm (options := .quiet)

/--
info:
Obligation: f3
Property: assert
Result: ✅ pass

Obligation: two
Property: assert
Result: ✅ pass

Obligation: wrong
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify nestedPlainPgm (options := .quiet)

/-! Erasure leaves a checked program without ascriptions equal to itself, across
declaration kinds: types, functions with a body and a precondition, axioms, a structured
procedure with a contract and a loop, and a CFG procedure. -/

/-- A program without ascriptions. -/
private def plainPgm : Program :=
#strata
program Core;

type T;
function inc(x : int) : int { int.add(x, 1) }
function pos(x : int) : bool
  requires int.gt(x, 0);
{ true }
axiom [incAx]: forall x : int :: inc(x) == int.add(x, 1);

procedure S(n : int, out r : int)
spec {
  requires int.ge(n, 0);
  ensures r == n;
}
{
  r := 0;
  while (int.lt(r, n))
    invariant int.le(r, n)
  {
    r := inc(r);
  }
};
#end

/-- Whether the checked `p` is unchanged by `Program.eraseAscriptions`. -/
private def eraseKeeps (p : Core.Program) : Bool :=
  match Core.typeCheck .quiet p with
  | .ok q => q.eraseAscriptions == q
  | .error _ => false

/-- info: true -/
#guard_msgs in
#eval eraseKeeps (translate plainPgm)

/-- info: true -/
#guard_msgs in
#eval eraseKeeps (translate nestedPlainPgm)

/-- A CFG procedure whose entry block asserts `x == x` and branches on `x == 0`. -/
private def cfgPgm : Core.Program :=
  let x : Core.Expression.Expr := .read Core.coreLoc ⟨"x", ()⟩ none
  { decls := [Core.TestUtil.cfgProc "C" [(⟨"x", ()⟩, .int)] []
      [("entry", { cmds := [.cmd (.assert "a" (.eq Core.coreLoc x x) .empty)],
                   transfer := .condGoto (.eq Core.coreLoc x (.intConst Core.coreLoc 0))
                     "done" "done" .empty }),
       ("done", { cmds := [], transfer := .finish .empty })]] }

/-- info: true -/
#guard_msgs in
#eval eraseKeeps cfgPgm

/-- Parenthesized binders keep parsing as before next to the ascription syntax. -/
private def bindersPgm : Program :=
#strata
program Core;

procedure P()
{
  var b : bool := (forall x : int :: x == x);
  assert [q]: (exists x : int :: x == 0) && (have y : int = 1 in y == 1);
  assert [f]: (fun x : int => int.add(x, 1))(1) == 2;
};
#end

/-- info: ACCEPTED -/
#guard_msgs in
#eval coreVerdict (translate bindersPgm)

/-- A procedure whose assertion leaves the instance of `emp` undetermined is rejected; the
    same procedure with the instance ascribed is accepted. -/
private def procUnfixedPgm : Program :=
#strata
program Core;

function emp<T>() : Sequence T;
function sz<T>(s : Sequence T) : int;

procedure P()
{
  assert [a]: sz(emp()) == 0;
};
#end

/-- info: REJECTED -/
#guard_msgs in
#eval IO.println ((toString (coreVerdict (translate procUnfixedPgm))).take 8)

private def procFixedPgm : Program :=
#strata
program Core;

function emp<T>() : Sequence T;
function sz<T>(s : Sequence T) : int;

procedure P()
{
  assert [a]: sz((emp() : Sequence int)) == 0;
};
#end

/-- info: ACCEPTED -/
#guard_msgs in
#eval coreVerdict (translate procFixedPgm)

/-- Inside the polymorphic `isEmp<a>`, the ascription fixes the instance to the
    function's own type parameter. -/
private def polyPgm : Program :=
#strata
program Core;

function emp<T>() : Sequence T;
function sz<T>(s : Sequence T) : int;

function isEmp<a>(s : Sequence a) : bool {
  sz(s) == sz((emp() : Sequence a))
}
#end

/-- info: ACCEPTED -/
#guard_msgs in
#eval coreVerdict (translate polyPgm)

/-- Without the ascription, nothing fixes the instance of `emp` in `isEmp`. -/
private def polyUnfixedPgm : Program :=
#strata
program Core;

function emp<T>() : Sequence T;
function sz<T>(s : Sequence T) : int;

function isEmp<a>(s : Sequence a) : bool {
  sz(s) == sz(emp())
}
#end

/--
info: REJECTED: Function 'isEmp': the body, the decreases expression, a precondition or an axiom leaves a type undetermined: it mentions an unresolved type variable, which is not a type parameter of the function; fix the type, for instance by writing a type ascription `(e : T)`, annotating a binder or using a type parameter the signature mentions
-/
#guard_msgs in
#eval coreVerdict (translate polyUnfixedPgm)

/-- An ascription at a type the expression does not have is rejected. -/
private def mismatchPgm : Program :=
#strata
program Core;

procedure P()
{
  assert [bad]: (1 : bool);
};
#end

/--
info: REJECTED: Procedure 'P': An ascribed expression has type int, but its ascription expects type bool
-/
#guard_msgs in
#eval coreVerdict (translate mismatchPgm)

/-- An ascription at a synonym of the expression's type is accepted, and an error elsewhere in
    the same expression is reported as such, not as an ascription mismatch. -/
private def synonymPgm : Program :=
#strata
program Core;

type MyInt := int;

procedure P()
{
  assert [ok]: (1 : MyInt) == 1;
};
#end

/-- info: ACCEPTED -/
#guard_msgs in
#eval coreVerdict (translate synonymPgm)

private def synonymElsewherePgm : Program :=
#strata
program Core;

type MyInt := int;

procedure P()
{
  assert [bad]: (1 : MyInt) == true;
};
#end

/--
info: REJECTED: Procedure 'P': Impossible to unify int with bool.
-/
#guard_msgs in
#eval coreVerdict (translate synonymElsewherePgm)

end
