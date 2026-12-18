/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import StrataDDM.Elab
meta import StrataDDM.BuiltinDialects.Init
meta import StrataTest.Languages.Core.Tests.TestUtil
meta import Strata.Transform.LambdaLift

/-! # Migrating the axioms that program functions carry themselves

`Core.Program.blockForwardCalls` (`--migrate-decl-order`) first moves each axiom that a program
function carries itself (`Function.axioms`) out of the function, into a program axiom right
after the function's block, attached to the block (`Core.Program.liftFuncAxioms`), with one
warning per moved axiom. Core's concrete syntax gives a program function no axioms, so each
test parses a program and moves some of its program axioms into a function first. Each test
prints the warnings, with their positions, the migrated program, each axiom's attachment and
whether the program type checks:

* `f` with one axiom, written after the procedure that uses it: the axiom comes back right
  after `f`, so the procedure, verified with `--migrate-decl-order`, proves its assertion;
* the `rec` block of `even` and `odd`, each with one axiom: both axioms come after the block,
  attached to `even`;
* a program whose functions carry no axioms is unchanged, with no warning;
* `f` with an axiom that reads its parameter `y`, not `x`: the program axiom is closed over
  `y` alone, and type checks;
* `id<a>` with an axiom that mentions `a`: it is not moved, with an error;
* `f(x : int)` with an axiom that reads `x` annotated `bool`: it is not moved, with an error,
  so the migration cannot drop the annotation;
* the output of `lambdaLift`, whose lifted function carries its generated defining axiom: the
  axiom, closed already, is moved unchanged. -/

meta section

namespace Strata.MigrateFunctionAxiomsTest

private def dialects : StrataDDM.Elab.LoadedDialects :=
  StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, _root_.Strata.Core]

/-- `src` parsed and translated, with each program axiom named in `owners` moved into the
    axioms of the function it names, and the input context of `src`. -/
private def withOwnAxioms (src : String) (owners : List (String × String)) :
    IO (_root_.Core.Program × Lean.Parser.InputContext) := do
  let ictx := StrataDDM.Parser.stringInputContext ⟨"funcAxioms"⟩ src
  let p ← StrataDDM.Elab.parseStrataProgramFromDialect dialects "Core" ictx
  let (prog, errors) := Strata.TransM.run ictx (Strata.translateProgram p)
  unless errors.isEmpty do throw (IO.userError s!"{errors}")
  let own (n : String) : List _root_.Core.Expression.Expr := prog.decls.filterMap fun
    | .ax a _ => if owners.contains (a.name, n) then some a.e else none
    | _ => none
  let addTo (f : _root_.Core.Function) := { f with axioms := f.axioms ++ own f.name.name }
  let decls := prog.decls.filterMap fun (d : _root_.Core.Decl) => match d with
    | .ax a _ => if owners.any (·.1 == a.name) then none else some d
    | .func f md => some (.func (addTo f) md)
    | .recFuncBlock fs md => some (.recFuncBlock (fs.map addTo) md)
    | d => some d
  return ({ decls }, ictx)

/-- Migrate `p`, print the warnings with their positions in `ictx`, the migrated program, the
    attachment of each axiom, and whether the result type checks. -/
private def migrate (p : _root_.Core.Program) (ictx : Lean.Parser.InputContext) : IO Unit := do
  let (q, warnings) := p.blockForwardCalls
  for w in warnings do IO.println (_root_.Core.migrationWarningLine (some ictx.fileMap) w)
  IO.println s!"unchanged: {q == p}"
  IO.println (Std.format q)
  IO.println s!"attachments: {q.decls.filterMap fun d =>
    if d.kind == .ax then some (d.name.name, d.attachedBlock?) else none}"
  IO.println s!"own axioms left: {q.decls.any (·.funcs.any (!·.axioms.isEmpty))}"
  match _root_.Core.typeCheck .quiet q with
  | .ok _ => IO.println "type checks"
  | .error e => IO.println s!"type error: {e.message}"

/-- `f` with one axiom, written after the procedure `after` that uses it. -/
private def oneSrc : String :=
"function f(x : int) : int;
procedure after() {
  assert [usesAx]: int.gt(f(3), 0);
};
axiom [fpos]: forall x : int :: int.gt(f(x), 0);
"

/--
info: warning: funcAxioms(1, (0-26)) Axiom 'f_axiom_0' of function 'f' is moved out of the function into a program axiom after its function block, attached to the block of 'f': it now holds for every declaration after the block, also those that do not use the function, and no longer inside the block, so the verdicts of the declarations after the block may change (for example from ❌ to ✅), and so may those inside it.
unchanged: false
program Core;

function f (x : int) : int;
axiom [f_axiom_0]: forall x : int :: int.gt(f(x), 0);
procedure after ()
{
  assert [usesAx]: int.gt(f(3), 0);
};

attachments: [(f_axiom_0, (some f))]
own axioms left: false
type checks
-/
#guard_msgs in
#eval show IO Unit from do
  let (p, ictx) ← withOwnAxioms oneSrc [("fpos", "f")]
  migrate p ictx

-- `--migrate-decl-order` on the program with `f`'s own axiom: `after`, placed after the
-- migrated axiom, proves its assertion from it.
/--
info: warning: funcAxioms(0-26) Axiom 'f_axiom_0' of function 'f' is moved out of the function into a program axiom after its function block, attached to the block of 'f': it now holds for every declaration after the block, also those that do not use the function, and no longer inside the block, so the verdicts of the declarations after the block may change (for example from ❌ to ✅), and so may those inside it.
usesAx ✅ pass
-/
#guard_msgs in
#eval show IO Unit from do
  let (p, _) ← withOwnAxioms oneSrc [("fpos", "f")]
  _root_.Core.TestUtil.printVerifyVerdicts p
    { _root_.Core.VerifyOptions.quiet with migrateDeclOrder := true }

/-- The `rec` block of `even` and `odd`, each with one axiom. -/
private def recSrc : String :=
"rec function even(n : int) : bool decreases n
{ if int.le(n, 0) then true else odd(int.sub(n, 1)) }
function odd(n : int) : bool decreases n
{ if int.le(n, 0) then false else even(int.sub(n, 1)) };
axiom [ev]: even(0);
axiom [od]: !odd(0);
procedure after() {
  assert [usesOd]: !odd(0);
};
"

/--
info: warning: funcAxioms((1, 0)-(4, 56)) Axiom 'even_axiom_0' of function 'even' is moved out of the function into a program axiom after its function block, attached to the block of 'even': it now holds for every declaration after the block, also those that do not use the function, and no longer inside the block, so the verdicts of the declarations after the block may change (for example from ❌ to ✅), and so may those inside it.
warning: funcAxioms((1, 0)-(4, 56)) Axiom 'odd_axiom_0' of function 'odd' is moved out of the function into a program axiom after its function block, attached to the block of 'even': it now holds for every declaration after the block, also those that do not use the function, and no longer inside the block, so the verdicts of the declarations after the block may change (for example from ❌ to ✅), and so may those inside it.
unchanged: false
program Core;

rec function even (n : int) : bool
decreases n
  {
  if int.le(n, 0) then true else odd(int.sub(n, 1))
}
function odd (n : int) : bool
decreases n
  {
  if int.le(n, 0) then false else even(int.sub(n, 1))
};
axiom [even_axiom_0]: even(0);
axiom [odd_axiom_0]: !(odd(0));
procedure after ()
{
  assert [usesOd]: !(odd(0));
};

attachments: [(even_axiom_0, (some even)), (odd_axiom_0, (some even))]
own axioms left: false
type checks
-/
#guard_msgs in
#eval show IO Unit from do
  let (p, ictx) ← withOwnAxioms recSrc [("ev", "even"), ("od", "odd")]
  migrate p ictx

/-- A program whose functions carry no axioms. -/
private def noneSrc : String :=
"function f(x : int) : int;
axiom [fpos]: forall x : int :: int.gt(f(x), 0);
procedure after() {
  assert [usesAx]: int.gt(f(3), 0);
};
"

/--
info: unchanged: true
program Core;

function f (x : int) : int;
axiom [fpos]: forall x : int :: int.gt(f(x), 0);
procedure after ()
{
  assert [usesAx]: int.gt(f(3), 0);
};

attachments: [(fpos, none)]
own axioms left: false
type checks
-/
#guard_msgs in
#eval show IO Unit from do
  let (p, ictx) ← withOwnAxioms noneSrc []
  migrate p ictx

/-- `src` parsed and translated, with the preconditions of each function named in `fns` moved
    into its own axioms, and the input context of `src`. A program axiom cannot read a
    function's parameters, so a precondition is how a test writes an own axiom that does. -/
private def withPreAxioms (src : String) (fns : List String) :
    IO (_root_.Core.Program × Lean.Parser.InputContext) := do
  let (p, ictx) ← withOwnAxioms src []
  let move (f : _root_.Core.Function) := if !fns.contains f.name.name then f else
    { f with axioms := f.axioms ++ f.preconditions.map (·.expr), preconditions := [] }
  let decls := p.decls.map fun (d : _root_.Core.Decl) => match d with
    | .func f md => .func (move f) md
    | d => d
  return ({ decls }, ictx)

/-- `f` with an own axiom about `c` alone, and a later procedure that does not use `f`. -/
private def globalSrc : String :=
"const c : int;
function f(x : int) : int;
procedure after() {
  assert [cpos]: int.gt(c, 0);
};
axiom [fa]: int.gt(c, 0);
"

-- Moved out of `f`, the axiom holds for every declaration after `f`, so `cpos`, in a procedure
-- that does not use `f`, turns from ❓ to ✅. Before the move its query omits `f`'s own axiom,
-- which constrains `c` alone, so a counterexample to it refutes only that query: ❓, not ❌.
/--
info: cpos ❓ unknown
warning: funcAxioms(15-41) Axiom 'f_axiom_0' of function 'f' is moved out of the function into a program axiom after its function block, attached to the block of 'f': it now holds for every declaration after the block, also those that do not use the function, and no longer inside the block, so the verdicts of the declarations after the block may change (for example from ❌ to ✅), and so may those inside it.
cpos ✅ pass
-/
#guard_msgs in
#eval show IO Unit from do
  let (p, _) ← withOwnAxioms globalSrc [("fa", "f")]
  _root_.Core.TestUtil.printVerifyVerdicts p _root_.Core.VerifyOptions.quiet
  _root_.Core.TestUtil.printVerifyVerdicts p
    { _root_.Core.VerifyOptions.quiet with migrateDeclOrder := true }

/-- `f` with an axiom that reads its parameter `y`, not `x`. -/
private def formalSrc : String :=
"function g(x : int) : int;
function f(x : int, y : int) : bool requires int.ge(g(y), y); { true }
procedure after() {
  assert [ge]: int.ge(g(3), 3);
};
"

/--
info: warning: funcAxioms(2, (0-70)) Axiom 'f_axiom_0' of function 'f' is moved out of the function into a program axiom after its function block, attached to the block of 'f': it now holds for every declaration after the block, also those that do not use the function, and no longer inside the block, so the verdicts of the declarations after the block may change (for example from ❌ to ✅), and so may those inside it.
unchanged: false
program Core;

function g (x : int) : int;
function f (x : int, y : int) : bool {
  true
}
axiom [f_axiom_0]: forall y : int :: int.ge(g(y), y);
procedure after ()
{
  assert [ge]: int.ge(g(3), 3);
};

attachments: [(f_axiom_0, (some f))]
own axioms left: false
type checks
-/
#guard_msgs in
#eval show IO Unit from do
  let (p, ictx) ← withPreAxioms formalSrc ["f"]
  migrate p ictx

-- Verified without `--migrate-decl-order`, `ge` is unknown: `after` does not use `f`, so its query
-- gets none of `f`'s own axioms, which go with `f`, and a counterexample to it refutes only that
-- query. With it, `ge` passes from the program axiom,
-- which holds for every procedure after it.
/--
info: ge ❓ unknown
warning: funcAxioms(27-97) Axiom 'f_axiom_0' of function 'f' is moved out of the function into a program axiom after its function block, attached to the block of 'f': it now holds for every declaration after the block, also those that do not use the function, and no longer inside the block, so the verdicts of the declarations after the block may change (for example from ❌ to ✅), and so may those inside it.
ge ✅ pass
-/
#guard_msgs in
#eval show IO Unit from do
  let (p, _) ← withPreAxioms formalSrc ["f"]
  _root_.Core.TestUtil.printVerifyVerdicts p _root_.Core.VerifyOptions.quiet
  _root_.Core.TestUtil.printVerifyVerdicts p
    { _root_.Core.VerifyOptions.quiet with migrateDeclOrder := true }

/-- `id<a>` with an axiom that mentions its type parameter `a`. -/
private def tyParamSrc : String :=
"function h<b>(y : b) : bool;
function id<a>(x : a) : a requires forall y : a :: h(y); { x }
"

/--
info: warning: funcAxioms(2, (0-62)) Axiom 0 of function 'id' mentions a type parameter of the function (a), and a program axiom takes none, so it cannot be migrated: it stays in the function. Rewrite it by hand as a program axiom.
unchanged: true
program Core;

function h<b> (y : b) : bool;
function id<a> (x : a) : a {
  x
}

attachments: []
own axioms left: true
type checks
-/
#guard_msgs in
#eval show IO Unit from do
  let (p, ictx) ← withPreAxioms tyParamSrc ["id"]
  migrate p ictx

/-- `e` with each free occurrence of `x` annotated with the type `ty`. -/
private def annotate (x : String) (ty : Lambda.LMonoTy) :
    _root_.Core.Expression.Expr → _root_.Core.Expression.Expr
  | .read m y t => .read m y (if y.name == x then some ty else t)
  | .app m a b => .app m (annotate x ty a) (annotate x ty b)
  | e => e

/-- `f(x : int)`, whose own axiom `h(x)` reads `x` annotated `bool`, and a procedure that
    asserts `h` of an integer. -/
private def misannotSrc : String :=
"function h<b>(y : b) : bool;
function f(x : int) : int requires h(x); { x }
procedure after() {
  assert [hInt]: h(3);
};
"

/-- The program of `misannotSrc`, with the precondition of `f` moved into its own axioms and its
    `x` annotated `bool`. -/
private def misannotProgram : IO (_root_.Core.Program × Lean.Parser.InputContext) := do
  let (p, ictx) ← withPreAxioms misannotSrc ["f"]
  let fix (f : _root_.Core.Function) := { f with axioms := f.axioms.map (annotate "x" .bool) }
  return ({ decls := p.decls.map fun (d : _root_.Core.Decl) => match d with
    | .func f md => .func (fix f) md
    | d => d }, ictx)

-- Closing the axiom over `x : int` would drop its annotation `bool` and give a program axiom
-- `forall x : int :: h(x)`, from which `hInt` would pass. The axiom is not moved: it stays in
-- `f`, with an error, and the program does not type check, with or without the migration.
/--
info: own axioms: [h(x)], free: [[x : (some bool)]]
warning: funcAxioms(2, (0-46)) Axiom 0 of function 'f' reads the parameter 'x' of the function with a type annotation other than the parameter's type, which the program axiom would drop, so it cannot be migrated: it stays in the function. Rewrite it by hand as a program axiom.
unchanged: true
program Core;

function h<b> (y : b) : bool;
function f (x : int) : int {
  x
}
procedure after ()
{
  assert [hInt]: h(3);
};

attachments: []
own axioms left: true
type error: Impossible to unify bool with int.
error: funcAxioms(29-75) ❌ Type checking error.
Impossible to unify bool with int.
warning: funcAxioms(29-75) Axiom 0 of function 'f' reads the parameter 'x' of the function with a type annotation other than the parameter's type, which the program axiom would drop, so it cannot be migrated: it stays in the function. Rewrite it by hand as a program axiom.
error: funcAxioms(29-75) ❌ Type checking error.
Impossible to unify bool with int.
-/
#guard_msgs in
#eval show IO Unit from do
  let (p, ictx) ← misannotProgram
  let axs := p.decls.flatMap fun d => d.funcs.flatMap (·.axioms)
  IO.println s!"own axioms: {axs.map Std.format}, free: {axs.map fun e =>
    (Lambda.LExpr.freeVars e).map fun (x, t) => s!"{x.name} : {t.map Std.format}"}"
  migrate p ictx
  _root_.Core.TestUtil.printVerifyVerdicts p _root_.Core.VerifyOptions.quiet
  _root_.Core.TestUtil.printVerifyVerdicts p
    { _root_.Core.VerifyOptions.quiet with migrateDeclOrder := true }

/-- A function whose body passes a lambda reading its parameter `y`, which `lambdaLift` lifts to
    a function of its own with a defining axiom. -/
private def lambdaSrc : String :=
"function gi(f : int -> int) : int;
function bar(y : int) : int { gi(fun x : int => int.mul(x, y)) }
procedure after() {
  assert [t]: bar(1) == bar(1);
};
"

/--
info: generated axioms: 1, moved unchanged: true
warning: Axiom '$__lam_0_axiom_0' of function '$__lam_0' is moved out of the function into a program axiom after its function block, attached to the block of '$__lam_0': it now holds for every declaration after the block, also those that do not use the function, and no longer inside the block, so the verdicts of the declarations after the block may change (for example from ❌ to ✅), and so may those inside it.
unchanged: false
program Core;

function gi (f : int -> int) : int;
function $__lam_0 (k0 : int) : int -> int;
axiom [$__lam_0_axiom_0]: forall __q0 : int :: forall x : int ::  { $__lam_0(__q0, x) }
  $__lam_0(__q0, x) == int.mul(x, __q0);
function bar (y : int) : int {
  gi($__lam_0(y))
}
procedure after ()
{
  assert [t]: bar(1) == bar(1);
};

attachments: [($__lam_0_axiom_0, (some $__lam_0))]
own axioms left: false
type checks
-/
#guard_msgs in
#eval show IO Unit from do
  let (p, ictx) ← withOwnAxioms lambdaSrc []
  let .ok p := _root_.Core.typeCheck .quiet p | throw (IO.userError "type checking failed")
  let (r, _) := (_root_.Core.LambdaLift.run p).run _root_.Core.Transform.CoreTransformState.emp
  let .ok (_, lifted) := r | throw (IO.userError "lambdaLift failed")
  let generated := lifted.decls.flatMap fun d => d.funcs.flatMap (·.axioms)
  let (q, _) := lifted.blockForwardCalls
  let movedAxioms := q.decls.filterMap fun | .ax a _ => some a.e | _ => none
  IO.println s!"generated axioms: {generated.length}, moved unchanged: {movedAxioms == generated}"
  migrate lifted ictx

end Strata.MigrateFunctionAxiomsTest

end
