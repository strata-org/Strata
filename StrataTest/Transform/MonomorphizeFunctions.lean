/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.ProgramType
meta import Strata.Transform.MonomorphizeFunctions
meta import Strata.Transform.GenOpaqueTypeParams
meta import Strata.Transform.PrecondElim
meta import Strata.Transform.TerminationCheck
meta import StrataTest.Languages.Core.Tests.ReparseTestUtils
meta import StrataTest.Languages.Core.Tests.TestUtil

meta section

open Strata
open Core.TestUtil (translateWithMetaData)

/-! ## `MonomorphizeFunctions` tests

`MonomorphizeFunctions` duplicates each polymorphic top-level function once per
distinct ground type-instantiation it is used at (`$__mono#…` copies), rewrites
references, drops the polymorphic functions the program declares (an unused one vanishes)
and keeps the factory's.

It runs just after `typeCheckPhase`, because a function call site only reveals
its instantiation through the type annotation the type checker attaches to the
`.op` node.  The tests therefore feed the pass a translated, type-checked
program.
-/

section MonomorphizeFunctionsTests

private def quietOpts : Core.VerifyOptions :=
  { Core.VerifyOptions.default with verbose := .quiet }

/-- Translate `t`, type-check, then run `MonomorphizeFunctions`.  Returns the
    transformed program AND the final `Factory` (extracted from the
    `CoreTransformState`). -/
private def monoProgram (prog : Core.Program) :
    Except Message (Core.Program × Lambda.Factory Core.CoreLParams) := do
  let tc ← Core.typeCheck quietOpts prog
  let seedState : Core.Transform.CoreTransformState :=
    { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  let (res, finalState) :=
    Core.Transform.runWith tc Core.MonomorphizeFunctions.run seedState
  match res with
  | .ok p => return (p, finalState.factory)
  | .error msg => throw msg

private def monoFns (t : StrataDDM.Program) :
    Except Message (Core.Program × Lambda.Factory Core.CoreLParams) :=
  monoProgram (translateWithMetaData t)

/-- Fuller-pipeline runner: `typeCheck` + `precondElim` + `termCheck` +
    `genOpaqueTypeParams` + `MonomorphizeFunctions`.
    Each upstream pass can change the set of reachable polymorphic-function callsites:
    `precondElim` inlines `requires` clauses as fresh `assert`s (and
    emits well-formedness lemmas), `termCheck` emits termination lemmas +
    `D..adtRank` axioms for every recursive-function block, and
    `genOpaqueTypeParams` substitutes a polymorphic procedure's type
    variables with fresh opaque types. -/
private def monoFnsFullPipeline (t : StrataDDM.Program) :
    Except Message (Core.Program × Lambda.Factory Core.CoreLParams) := do
  let initState : Core.Transform.CoreTransformState :=
    { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  let tc ← Core.typeCheck quietOpts (translateWithMetaData t)
  let (r1, s1) :=
    Core.Transform.runWith tc Core.PrecondElim.precondElim initState
  let (_, p1) ← r1
  let (r2, s2) := Core.Transform.runWith p1 Core.TermCheck.termCheck s1
  let (_, p2) ← r2
  let (r3, s3) := Core.Transform.runWith p2 Core.genOpaqueTypeParams s2
  let (_, p3) ← r3
  let (r4, sFinal) := Core.Transform.runWith p3 Core.MonomorphizeFunctions.run s3
  let p4 ← r4
  return (p4, sFinal.factory)

/-- Format the monomorphized program as surface syntax. -/
private def fmtMonoFns (t : StrataDDM.Program) : IO Std.Format :=
  match monoFns t with
  | .error msg => throw (IO.userError s!"{msg}")
  | .ok (p, _fac) => return (Std.format p.stripMetaData)

/-- Format the monomorphized program produced by the full pipeline
    (`typeCheck` + `precondElim` + `termCheck` + `genOpaqueTypeParams` +
    `MonomorphizeFunctions`) as surface syntax. -/
private def fmtMonoFnsFullPipeline (t : StrataDDM.Program) : IO Std.Format :=
  match monoFnsFullPipeline t with
  | .error msg => throw (IO.userError s!"{msg}")
  | .ok (p, _fac) => return (Std.format p.stripMetaData)

/-- No top-level function declaration retains type parameters after the pass.
    Returns `false` if the transformation itself failed; every example pairs its
    property guards with a `fmtMonoFns`/`monoSucceeds` guard that reports a
    transform failure loudly and distinctly from a genuine non-mono result. -/
private def allFuncsMonomorphic
    (r : Except Message (Core.Program × Lambda.Factory Core.CoreLParams)) : Bool :=
  match r with
  | .error _ => false
  | .ok (p, _) =>
    p.decls.all fun
      | .func f _ => f.typeArgs.isEmpty
      | .recFuncBlock fs _ => fs.all (·.typeArgs.isEmpty)
      | _ => true

/-- Every Factory entry with type parameters after the pass is one of `Core.Factory`, the
    factory the pass starts from, kept with its type parameters: the pass adds only
    monomorphic copies. Returns `false` if the transformation failed (see
    `allFuncsMonomorphic`). -/
private def factoryAddsOnlyMonomorphic
    (r : Except Message (Core.Program × Lambda.Factory Core.CoreLParams)) : Bool :=
  match r with
  | .error _ => false
  | .ok (_, f) =>
    f.toArray.all fun lfunc =>
      lfunc.typeArgs.isEmpty ||
        (Core.Factory[lfunc.name.name]?).any (·.typeArgs == lfunc.typeArgs)

/-- The Factory after the pass still holds every function of `Core.Factory` under its name,
    unchanged, so a later pass can still write any built-in. Returns `false` if the
    transformation failed. -/
private def factoryKeepsCore
    (r : Except Message (Core.Program × Lambda.Factory Core.CoreLParams)) : Bool :=
  match r with
  | .error _ => false
  | .ok (_, f) =>
    Core.Factory.toArray.all fun lfunc =>
      (f[lfunc.name.name]?).any fun g => decide (g.toFunc = lfunc.toFunc)

/-- Count the top-level function declarations (single + block members).
    Returns `0` if the transformation failed; a `monoSucceeds`/`fmtMonoFns`
    guard on the same program keeps that sentinel from being read as a count. -/
private def funcCount
    (r : Except Message (Core.Program × Lambda.Factory Core.CoreLParams)) : Nat :=
  match r with
  | .error _ => 0
  | .ok (p, _) =>
    p.decls.foldl (init := 0) fun n d =>
      match d with
      | .func _ _ => n + 1
      | .recFuncBlock fs _ => n + fs.length
      | _ => n

/-- The monomorphized program type-checks against the *transformed* factory
    (the factory `MonomorphizeFunctions` produced, which keeps the Factory's functions and
    adds the specialized copies).  Returns `false` if the
    transformation failed (see `allFuncsMonomorphic`). -/
private def typeChecks (t : StrataDDM.Program) : Bool :=
  match monoFns t with
  | .error _ => false
  | .ok (p, fac) =>
    match Core.typeCheck quietOpts p (factory := some fac) with
    | .ok _ => true
    | .error _ => false

private def monoSucceeds (t : StrataDDM.Program) : Bool := (monoFns t).isOk

/-- Full-pipeline analogue of `monoSucceeds`. -/
private def monoFullSucceeds (t : StrataDDM.Program) : Bool := (monoFnsFullPipeline t).isOk

---------------------------------------------------------------------
/-! ### Example 1: a polymorphic function used at a single concrete type -/

private def idPgm :=
#strata
program Core;
function id<a>(x : a) : a { x }
procedure P(out r : int)
spec {
  ensures r == 5;
}
{
  r := id(5);
};
#end

/--
info: program Core;

function |$__mono#id#int| (x : int) : int {
  x
}
procedure P (out r : int)
spec {
  ensures [P_ensures_0]: r == 5;
  } {
  r := |$__mono#id#int|(5);
};
-/
#guard_msgs in
#eval fmtMonoFns idPgm

#guard allFuncsMonomorphic (monoFns idPgm)
#guard factoryAddsOnlyMonomorphic (monoFns idPgm)
#guard factoryKeepsCore (monoFns idPgm)
#guard typeChecks idPgm

---------------------------------------------------------------------
/-! ### Example 2: used at two distinct types → two specialized copies -/

private def idTwoPgm :=
#strata
program Core;
function id<a>(x : a) : a { x }
procedure P(out r : int, out b : bool)
spec {
  ensures r == 5;
}
{
  r := id(5);
  b := id(true);
};
#end

/--
info: program Core;

function |$__mono#id#int| (x : int) : int {
  x
}
function |$__mono#id#bool| (x : bool) : bool {
  x
}
procedure P (out r : int, out b : bool)
spec {
  ensures [P_ensures_0]: r == 5;
  } {
  r := |$__mono#id#int|(5);
  b := |$__mono#id#bool|(true);
};
-/
#guard_msgs in
#eval fmtMonoFns idTwoPgm

#guard allFuncsMonomorphic (monoFns idTwoPgm)
#guard factoryAddsOnlyMonomorphic (monoFns idTwoPgm)
#guard typeChecks idTwoPgm

---------------------------------------------------------------------
/-! ### Example 3: an unused polymorphic function is removed -/

private def unusedPgm :=
#strata
program Core;
function unused<a>(x : a) : a { x }
procedure P(out r : int)
spec {
  ensures r == 5;
}
{
  r := 5;
};
#end

/--
info: program Core;

procedure P (out r : int)
spec {
  ensures [P_ensures_0]: r == 5;
  } {
  r := 5;
};
-/
#guard_msgs in
#eval fmtMonoFns unusedPgm

#guard allFuncsMonomorphic (monoFns unusedPgm)
#guard factoryAddsOnlyMonomorphic (monoFns unusedPgm)
#guard funcCount (monoFns unusedPgm) == 0
#guard typeChecks unusedPgm

---------------------------------------------------------------------
/-! ### Example 3b: a program with no polymorphic functions is a no-op

The pass has nothing to specialize, so it passes every declaration through
unchanged (the monomorphic `inc` keeps its name and body, `funcCount` is
stable, and its call site is untouched). -/

private def monoOnlyPgm :=
#strata
program Core;
function inc(x : int) : int { int.add(x, 1) }
procedure P(out r : int)
spec {
  ensures r == 6;
}
{
  r := inc(5);
};
#end

/--
info: program Core;

function inc (x : int) : int {
  int.add(x, 1)
}
procedure P (out r : int)
spec {
  ensures [P_ensures_0]: r == 6;
  } {
  r := inc(5);
};
-/
#guard_msgs in
#eval fmtMonoFns monoOnlyPgm

#guard allFuncsMonomorphic (monoFns monoOnlyPgm)
#guard factoryAddsOnlyMonomorphic (monoFns monoOnlyPgm)
#guard funcCount (monoFns monoOnlyPgm) == 1
#guard typeChecks monoOnlyPgm

---------------------------------------------------------------------
/-! ### Example 4: transitive specialization across functions -/

private def transitivePgm :=
#strata
program Core;
function g<a>(x : a) : a { x }
function f<a>(x : a) : a { g(x) }
procedure P(out r : int)
spec {
  ensures r == 5;
}
{
  r := f(5);
};
#end

/--
info: program Core;

function |$__mono#g#int| (x : int) : int {
  x
}
function |$__mono#f#int| (x : int) : int {
  |$__mono#g#int|(x)
}
procedure P (out r : int)
spec {
  ensures [P_ensures_0]: r == 5;
  } {
  r := |$__mono#f#int|(5);
};
-/
#guard_msgs in
#eval fmtMonoFns transitivePgm

#guard allFuncsMonomorphic (monoFns transitivePgm)
#guard factoryAddsOnlyMonomorphic (monoFns transitivePgm)
#guard typeChecks transitivePgm

---------------------------------------------------------------------
/-! ### Example 5: end-to-end verification via `Core.verify` -/

private def verifyPgm : StrataDDM.Program :=
#strata
program Core;
function id<a>(x : a) : a { x }
procedure P(out r : int)
spec {
  ensures r == 5;
}
{
  r := id(5);
};
#end

private def verifyMono (t : StrataDDM.Program)
    (options : Core.VerifyOptions := .default) : IO Core.VCResults :=
  EIO.toIO (fun s => IO.userError s) (Core.verifyProgram (translateWithMetaData t) options)

/--
info:
Obligation: P_ensures_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval verifyMono verifyPgm quietOpts

---------------------------------------------------------------------
/-! ### Example 6: a used recursive polymorphic function is monomorphized

A recursive polymorphic function used at a ground type is specialized into a
monomorphic recursive block that the SMT encoder accepts. -/

private def recUsedPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function len<a>(@[cases] xs : MyList a) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, len(MyList..tl(xs)))
};
procedure P(out r : int)
spec {
  ensures true;
}
{
  var xs : MyList int;
  xs := Cons(1, Nil());
  r := len(xs);
};
#end

/--
info: program Core;

datatype MyList (a : Type) {
  Nil(),
  Cons(hd : a, tl : MyList a)
};
rec function |$__mono#len#int| (@[cases] xs : MyList int) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, |$__mono#len#int|(MyList..tl(xs)))
};
procedure P (out r : int)
spec {
  ensures [P_ensures_0]: true;
  } {
  var xs : (MyList int);
  xs := Cons(1, Nil);
  r := |$__mono#len#int|(xs);
};
-/
#guard_msgs in
#eval fmtMonoFns recUsedPgm

#guard allFuncsMonomorphic (monoFns recUsedPgm)
#guard factoryAddsOnlyMonomorphic (monoFns recUsedPgm)
#guard typeChecks recUsedPgm

---------------------------------------------------------------------
/-! ### Example 7: transitive polymorphic calls at distinct type args

`P` calls `f` at two types, and `f<T>` in turn calls `g` at two different type
argument tuples that depend on `T`.  This produces every cross-product of
instantiations: `g<int, int>`, `g<string, int>`, `g<int, bool>`, `g<string, bool>`,
plus `f<int>` and `f<bool>`. -/

private def transitiveMultiInstPgm :=
#strata
program Core;
function g<a, b>(x : a, y : b) : b { y }
function f<a>(x : a) : a { g(1, g("s", x)) }
procedure P(out r : int, out b : bool)
spec {
  ensures true;
}
{
  r := f(5);
  b := f(true);
};
#end

/--
info: program Core;

function |$__mono#g#int#int| (x : int, y : int) : int {
  y
}
function |$__mono#g#string#int| (x : smtString, y : int) : int {
  y
}
function |$__mono#g#int#bool| (x : int, y : bool) : bool {
  y
}
function |$__mono#g#string#bool| (x : smtString, y : bool) : bool {
  y
}
function |$__mono#f#int| (x : int) : int {
  |$__mono#g#int#int|(1, |$__mono#g#string#int|("s", x))
}
function |$__mono#f#bool| (x : bool) : bool {
  |$__mono#g#int#bool|(1, |$__mono#g#string#bool|("s", x))
}
procedure P (out r : int, out b : bool)
spec {
  ensures [P_ensures_0]: true;
  } {
  r := |$__mono#f#int|(5);
  b := |$__mono#f#bool|(true);
};
-/
#guard_msgs in
#eval fmtMonoFns transitiveMultiInstPgm

#guard allFuncsMonomorphic (monoFns transitiveMultiInstPgm)
#guard factoryAddsOnlyMonomorphic (monoFns transitiveMultiInstPgm)
#guard typeChecks transitiveMultiInstPgm

---------------------------------------------------------------------
/-! ### Example 8: a used mutually recursive polymorphic block

`even`/`odd` are mutually recursive and share type parameters, so the pass
handles them as a unit: both members get specialized once for each ground
instantiation reached from a live context (here, `int`). -/

private def mutualRecUsedPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function evenLen<a>(@[cases] xs : MyList a) : bool
{
  if MyList..isNil(xs) then true else oddLen(MyList..tl(xs))
}
function oddLen<a>(@[cases] xs : MyList a) : bool
{
  if MyList..isNil(xs) then false else evenLen(MyList..tl(xs))
};
procedure P(out r : bool)
spec {
  ensures true;
}
{
  var xs : MyList int;
  xs := Cons(1, Nil());
  r := evenLen(xs);
};
#end

/--
info: program Core;

datatype MyList (a : Type) {
  Nil(),
  Cons(hd : a, tl : MyList a)
};
rec function |$__mono#evenLen#int| (@[cases] xs : MyList int) : bool
{
  if MyList..isNil(xs) then true else |$__mono#oddLen#int|(MyList..tl(xs))
}
function |$__mono#oddLen#int| (@[cases] xs : MyList int) : bool
{
  if MyList..isNil(xs) then false else |$__mono#evenLen#int|(MyList..tl(xs))
};
procedure P (out r : bool)
spec {
  ensures [P_ensures_0]: true;
  } {
  var xs : (MyList int);
  xs := Cons(1, Nil);
  r := |$__mono#evenLen#int|(xs);
};
-/
#guard_msgs in
#eval fmtMonoFns mutualRecUsedPgm

#guard allFuncsMonomorphic (monoFns mutualRecUsedPgm)
#guard factoryAddsOnlyMonomorphic (monoFns mutualRecUsedPgm)
#guard typeChecks mutualRecUsedPgm

---------------------------------------------------------------------
/-! ### Example 9: mutually recursive functions whose callees use fixed types

`f<a>` always calls `g` at a fixed argument type (forcing `g<int>`), and `g<a>`
always calls `f` at a fixed argument type (forcing `f<string>`).  Both members
declare `<a>`, but each is bound independently — the pass treats them as
individual polymorphic functions and specializes each only at the
instantiations reached by its own call sites: `f<int>` (from `P`), `g<int>`
(from `f<int>`'s body), `f<string>` (from `g<int>`'s body).  Plus three
`ignore` specializations discovered along the way. -/

private def unrelatedTypeArgsPgm :=
#strata
program Core;
function ignore<a, b>(x : a, y : b) : b { y }
rec function f<a>(x : a) : a
{
  ignore(g(0), x)
}
function g<a>(y : a) : a
{
  ignore(f(""), y)
};
procedure P(out r : int)
spec {
  ensures true;
}
{
  r := f(5);
};
#end

/--
info: program Core;

function |$__mono#ignore#int#int| (x : int, y : int) : int {
  y
}
function |$__mono#ignore#string#int| (x : smtString, y : int) : int {
  y
}
function |$__mono#ignore#int#string| (x : int, y : smtString) : smtString {
  y
}
rec function |$__mono#f#int| (x : int) : int
{
  |$__mono#ignore#int#int|(|$__mono#g#int|(0), x)
}
function |$__mono#f#string| (x : smtString) : smtString
{
  |$__mono#ignore#int#string|(|$__mono#g#int|(0), x)
}
function |$__mono#g#int| (y : int) : int
{
  |$__mono#ignore#string#int|(|$__mono#f#string|(""), y)
};
procedure P (out r : int)
spec {
  ensures [P_ensures_0]: true;
  } {
  r := |$__mono#f#int|(5);
};
-/
#guard_msgs in
#eval fmtMonoFns unrelatedTypeArgsPgm

#guard allFuncsMonomorphic (monoFns unrelatedTypeArgsPgm)
#guard factoryAddsOnlyMonomorphic (monoFns unrelatedTypeArgsPgm)
#guard typeChecks unrelatedTypeArgsPgm

---------------------------------------------------------------------
/-! ### Example 10: mutual `recFuncBlock` whose members have different `typeArgs`

`f` and `g` are mutually recursive but declare separate type parameters (`<a>`
and `<b>`).  `f<a>` always calls `g` at `int` (via the `0` argument) and `g<b>`
always calls `f` at `string` (via the `""` argument), so the specialization
graph reached from `f<int>` is exactly `f<int>`, `g<int>` (from `f<int>`),
`f<string>` (from `g<int>`).  Each member of the block is specialized only at
the instantiations reached by its own call sites — even members that share
`typeArgs` names have independently-bound type parameters — and my pass emits
all specialized copies in one `.recFuncBlock`. -/

private def mutualDiffTypeArgsPgm :=
#strata
program Core;
function ignore<a, b>(x : a, y : b) : b { y }
rec function f<a>(x : a) : a
{
  ignore(g(0), x)
}
function g<b>(y : b) : b
{
  ignore(f(""), y)
};
procedure P(out r : int)
spec {
  ensures true;
}
{
  r := f(5);
};
#end

/--
info: program Core;

function |$__mono#ignore#int#int| (x : int, y : int) : int {
  y
}
function |$__mono#ignore#string#int| (x : smtString, y : int) : int {
  y
}
function |$__mono#ignore#int#string| (x : int, y : smtString) : smtString {
  y
}
rec function |$__mono#f#int| (x : int) : int
{
  |$__mono#ignore#int#int|(|$__mono#g#int|(0), x)
}
function |$__mono#f#string| (x : smtString) : smtString
{
  |$__mono#ignore#int#string|(|$__mono#g#int|(0), x)
}
function |$__mono#g#int| (y : int) : int
{
  |$__mono#ignore#string#int|(|$__mono#f#string|(""), y)
};
procedure P (out r : int)
spec {
  ensures [P_ensures_0]: true;
  } {
  r := |$__mono#f#int|(5);
};
-/
#guard_msgs in
#eval fmtMonoFns mutualDiffTypeArgsPgm

#guard allFuncsMonomorphic (monoFns mutualDiffTypeArgsPgm)
#guard factoryAddsOnlyMonomorphic (monoFns mutualDiffTypeArgsPgm)
#guard typeChecks mutualDiffTypeArgsPgm

---------------------------------------------------------------------
/-! ### Example 11: mutual block with different arities of type parameters

`f<a>` takes one type parameter; `g<b, c>` takes two.  The pass specializes each
member at exactly the instantiations it is called at, and emits both in one
`.recFuncBlock`. -/

private def mutualDiffAritiesPgm :=
#strata
program Core;
function fst<a, b>(x : a, y : b) : a { x }
rec function f<a>(x : a) : a
{
  fst(x, g(0, true))
}
function g<b, c>(u : b, v : c) : b
{
  fst(u, f(""))
};
procedure P(out r : int)
spec {
  ensures true;
}
{
  r := f(5);
};
#end

/--
info: program Core;

function |$__mono#fst#int#int| (x : int, y : int) : int {
  x
}
function |$__mono#fst#int#string| (x : int, y : smtString) : int {
  x
}
function |$__mono#fst#string#int| (x : smtString, y : int) : smtString {
  x
}
rec function |$__mono#f#int| (x : int) : int
{
  |$__mono#fst#int#int|(x, |$__mono#g#int#bool|(0, true))
}
function |$__mono#f#string| (x : smtString) : smtString
{
  |$__mono#fst#string#int|(x, |$__mono#g#int#bool|(0, true))
}
function |$__mono#g#int#bool| (u : int, v : bool) : int
{
  |$__mono#fst#int#string|(u, |$__mono#f#string|(""))
};
procedure P (out r : int)
spec {
  ensures [P_ensures_0]: true;
  } {
  r := |$__mono#f#int|(5);
};
-/
#guard_msgs in
#eval fmtMonoFns mutualDiffAritiesPgm

#guard allFuncsMonomorphic (monoFns mutualDiffAritiesPgm)
#guard factoryAddsOnlyMonomorphic (monoFns mutualDiffAritiesPgm)
#guard typeChecks mutualDiffAritiesPgm

---------------------------------------------------------------------
/-! ### Example 12: polymorphic recursion whose instances never end

Type checking accepts polymorphic recursion: here `f<a>` calls itself at `MyList a`. That
would produce an unbounded family of ground instantiations (`f<int>`, `f<MyList int>`, …),
so the pass refuses it before specializing, naming the first instances the recursion needs. Its
cap on the number of specializations stays as a backstop. -/

private def refiningRecPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function f<a>(x : a) : int { f(Cons(x, Nil())) };
procedure P(out r : int)
spec {
  ensures true;
}
{
  r := f(5);
};
#end

/-- Type-check `prog`, then run `MonomorphizeFunctions` with a small cap.
    Returns the transform's `Except`-shaped error/success message. -/
private def monoProgramCappedMsg (prog : Core.Program) (cap : Nat) : String :=
  match Core.typeCheck quietOpts prog with
  | .error e => toString e.message
  | .ok tc =>
    match Core.Transform.run tc (fun p => Core.MonomorphizeFunctions.run p cap) with
    | .ok _ => "OK"
    | .error m => toString m

/-- `monoProgramCappedMsg` on a translated `#strata` program. -/
private def monoFnsCappedMsg (t : StrataDDM.Program) (cap : Nat) : String :=
  monoProgramCappedMsg (translateWithMetaData t) cap

/--
info: "MonomorphizeFunctions: polymorphic recursion is not supported: f<a> needs f<(MyList a)>,
which needs f<(MyList (MyList a))>, which needs f<(MyList (MyList (MyList a)))>, ..."
-/
#guard_msgs (whitespace := lax) in
#eval monoFnsCappedMsg refiningRecPgm 10

/-- A self-call at a type that grows once and then repeats: from `f<int>` the pass reaches
    `f<MyList int>`, which calls `f<MyList int>` again, so the specializations are finite. -/
private def growsOnceRecPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function f<a>(x : a) : int { f(Cons(1, Nil())) };
procedure P(out r : int)
spec {
  ensures true;
}
{
  r := f(5);
};
#end

/-- info: "OK" -/
#guard_msgs in
#eval monoFnsCappedMsg growsOnceRecPgm 10

/-! The verification pipeline runs termination checking before monomorphization, so `f`
above, which has no `decreases` clause, is refused there: polymorphic recursion is accepted by
type checking and the program gets termination checking's verdict. -/

/--
info: error: recursive function 'f' requires a 'decreases' clause or a '@[cases]' parameter for termination checking
-/
#guard_msgs in
#eval show IO Unit from do
  match ← (Core.verifyProgram (translateWithMetaData refiningRecPgm) quietOpts).toBaseIO with
  | .ok rs => IO.println s!"{rs.size} obligations"
  -- The message starts with the function's source range; leave it out, so the test does not
  -- depend on where the program sits in this file.
  | .error e => IO.println s!"error: {" ".intercalate ((e.splitOn " ").drop 1)}"

/-- `refiningRecPgm` with a `decreases` clause, so termination checking accepts it. -/
private def refiningRecDecreasesPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function f<a>(x : a, n : int) : int
  decreases n
{
  if int.le(n, 0) then 0 else f(Cons(x, Nil()), int.sub(n, 1))
};
procedure P(out r : int)
spec {
  ensures true;
}
{
  r := f(5, 3);
};
#end

/-! Monomorphization refuses it at once, naming the instances the recursion needs, rather than
running to its specialization cap. -/

/--
info: error: MonomorphizeFunctions: polymorphic recursion is not supported: f<a> needs f<(MyList
a)>, which needs f<(MyList (MyList a))>, which needs f<(MyList (MyList (MyList a)))>, ...
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  match ← (Core.verifyProgram (translateWithMetaData refiningRecDecreasesPgm)
      quietOpts).toBaseIO with
  | .ok rs => IO.println s!"{rs.size} obligations"
  | .error e => IO.println s!"error: {e}"

/-- Mutual polymorphic recursion: `g<a>` calls `h<MyList a>`, which calls `g` back at its own
    type argument. The growing call lies on a cycle through both functions, so the chain shown
    goes through both. -/
private def mutualGrowingRecPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function g<a>(x : a, n : int) : int
  decreases n
{
  if int.le(n, 0) then 0 else h(Cons(x, Nil()), int.sub(n, 1))
}
function h<b>(y : b, m : int) : int
  decreases m
{
  if int.le(m, 0) then 0 else g(y, int.sub(m, 1))
};
procedure P(out r : int)
spec {
  ensures true;
}
{
  r := g(5, 3);
};
#end

/--
info: "MonomorphizeFunctions: polymorphic recursion is not supported: g<a> needs h<(MyList a)>,
which needs g<(MyList a)>, which needs h<(MyList (MyList a))>, ..."
-/
#guard_msgs (whitespace := lax) in
#eval monoFnsCappedMsg mutualGrowingRecPgm 10

/-- The same function, never called: monomorphization leaves it alone and drops it. -/
private def unreachedRecPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function f<a>(x : a, n : int) : int
  decreases n
{
  if int.le(n, 0) then 0 else f(Cons(x, Nil()), int.sub(n, 1))
};
procedure P(out r : int)
spec {
  ensures r == 1;
}
{
  r := 1;
};
#end

/-- info: "OK" -/
#guard_msgs in
#eval monoFnsCappedMsg unreachedRecPgm 10

/-! ### Non-uniform recursion that type checking accepts

A self-call at a ground type, whether directly or around a mutual block, is accepted, and the
pass specializes it at that type. A self-call whose operator is unannotated and whose argument
has a type that grows (here `int -> a`) is also accepted by the checker; the pass refuses it
before specializing, naming the instances it needs. -/

/-- The application of the operator `fn`, with no type annotation, to `arg`. -/
private def callOf (fn : String) (arg : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.coreLoc (.op Core.coreLoc ⟨fn, ()⟩ none) arg

/-- `rec function name<typeArg>(x : typeArg) : int { body }`. -/
private def recFn (name : String) (typeArg : String)
    (body : Core.Expression.Expr) : Core.Function :=
  { name := ⟨name, ()⟩, typeArgs := [typeArg], isRecursive := true,
    inputs := [(⟨"x", ()⟩, .ftvar typeArg)], output := .int, body := some body }

/-- A procedure that calls `f` at `int`. -/
private def callsF : Core.Decl :=
  .proc { (default : Core.Procedure) with
    header := { (default : Core.Procedure.Header) with name := ⟨"P", ()⟩ }
    body := .structured [Core.Statement.init ⟨"r", ()⟩ (.forAll [] .int)
      (.det (callOf "f" (.const Core.coreLoc (.intConst 5)))) .empty] false } .empty

/-- The integer literal `42`. -/
private def intLit : Core.Expression.Expr := .const Core.coreLoc (.intConst 42)

/-- `rec function f<a>(x : a) : int { f(42) }`, the self-call operator unannotated. -/
private def unannotatedSelfCall : Core.Program :=
  { decls := [.recFuncBlock [recFn "f" "a" (callOf "f" intLit)] .empty, callsF] }

/-- `f<a>(x : a) : int { g(42) }` and `g<b>(x : b) : int { f(x) }`, mutually recursive. -/
private def mutualNonUniform : Core.Program :=
  { decls := [
      .recFuncBlock [recFn "f" "a" (callOf "g" intLit),
                     recFn "g" "b" (callOf "f" (.fvar Core.coreLoc ⟨"x", ()⟩ none))] .empty,
      callsF] }

/-- info: ACCEPTED -/
#guard_msgs in
#eval Core.TestUtil.coreVerdict unannotatedSelfCall

/--
info: ok: program Core;

rec function |$__mono#f#int| (x : int) : int
{
  |$__mono#f#int|(42)
};
procedure P ()
{
  var r : int := |$__mono#f#int|(5);
};
-/
#guard_msgs in
#eval (monoProgram unannotatedSelfCall).map (fun (p, _) => Std.format p.stripMetaData)

/-- `rec function f<a>(x : a) : int { f(fun z : int => x) }`, the self-call operator unannotated. -/
private def growingSelfCall : Core.Program :=
  { decls := [
      .recFuncBlock [recFn "f" "a" (callOf "f"
        (.abs Core.coreLoc "z" (some .int) (.fvar Core.coreLoc ⟨"x", ()⟩ none)))] .empty,
      callsF] }

/-- info: ACCEPTED -/
#guard_msgs in
#eval Core.TestUtil.coreVerdict growingSelfCall

/--
info: "MonomorphizeFunctions: polymorphic recursion is not supported: f<a> needs f<(arrow int a)>,
which needs f<(arrow int (arrow int a))>, which needs f<(arrow int (arrow int (arrow int a)))>, ..."
-/
#guard_msgs (whitespace := lax) in
#eval monoProgramCappedMsg growingSelfCall 10

/-- info: ACCEPTED -/
#guard_msgs in
#eval Core.TestUtil.coreVerdict mutualNonUniform

/--
info: ok: program Core;

rec function |$__mono#f#int| (x : int) : int
{
  |$__mono#g#int|(42)
}
function |$__mono#g#int| (x : int) : int
{
  |$__mono#f#int|(x)
};
procedure P ()
{
  var r : int := |$__mono#f#int|(5);
};
-/
#guard_msgs in
#eval (monoProgram mutualNonUniform).map (fun (p, _) => Std.format p.stripMetaData)

-- Cap boundary: a program that drains in *exactly* `cap` specializations still
-- succeeds (pins the `0`-fuel `pending.isEmpty` off-by-one fix in `Worklist`).
-- `idPgm` specializes `id` at exactly one ground type (`int`).
/--
info: "OK"
-/
#guard_msgs in
#eval monoFnsCappedMsg idPgm 1

-- `idTwoPgm` needs two specializations of `id`, so a cap of `1` fails. The pass gives
-- the same message whenever the cap is exceeded, though this program has no recursion.
/--
info: "MonomorphizeFunctions: too many specializations (non-uniform polymorphic recursion is not
supported)"
-/
#guard_msgs (whitespace := lax) in
#eval monoFnsCappedMsg idTwoPgm 1

-- The same program succeeds with a cap of `2`.
/--
info: "OK"
-/
#guard_msgs in
#eval monoFnsCappedMsg idTwoPgm 2

---------------------------------------------------------------------
/-! ### Example 13: `MonomorphizeFunctions` after `PrecondElim` / `TermCheck`

`PrecondElim` inlines each call's `requires` clause as a fresh `assert`
(and emits a WF lemma), and `TermCheck` emits termination lemmas +
`D..adtRank` axioms for every recursive-function block.  Both can
introduce new call-sites that reference polymorphic functions or add
polymorphic axioms.  This example exercises `MonomorphizeFunctions` on
the output of that full transform chain to catch surprises those passes
might introduce.

The program has a poly recursive function `len<a>` used at `int` — which
`TermCheck` will decorate with `MyList..adtRank<a>` axioms and `len_terminates_i`
termination lemmas — so `len`, the derived `MyList..adtRank`, and the
termination check are all specialized at `int` and discharged end-to-end.
-/

private def fullPipelinePgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function len<a>(@[cases] xs : MyList a) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, len(MyList..tl(xs)))
};
procedure P(out r : int)
spec {
  ensures true;
}
{
  var xs : MyList int;
  xs := Cons(1, Nil());
  r := len(xs);
};
#end

#guard allFuncsMonomorphic (monoFnsFullPipeline fullPipelinePgm)
#guard factoryAddsOnlyMonomorphic (monoFnsFullPipeline fullPipelinePgm)
#guard monoFullSucceeds fullPipelinePgm

-- End-to-end through the real pipeline: the specialized `len` verifies, its
-- body well-formedness holds, and the termination check (`len_terminates_0`,
-- specialized from the polymorphic `len<a>` at a fresh opaque type) is
-- discharged.
/--
info:
Obligation: len_terminates_0
Property: assert
Result: ✅ pass

Obligation: len_body_calls_MyList..tl_0
Property: assert
Result: ✅ pass

Obligation: P_ensures_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval verifyMono fullPipelinePgm quietOpts

---------------------------------------------------------------------
/-! ### Example 14: polymorphic function with a datatype precondition

A polymorphic function `head<a>(xs : MyList a) : a` guards its body with a
precondition `requires MyList..isCons(xs)`.  `PrecondElim` inlines this
precondition as an `assert` at every call site AND emits a `head$$wf`
well-formedness procedure for the function's body.  `MonomorphizeFunctions`
then specialises `head<a>` and its precondition at `int` (the ground
instantiation reached from `P`).

Exercises the interaction between:
* `PrecondElim` (introduces new call-sites at ground types),
* the datatype selector `MyList..hd` (polymorphic in Factory, must be
  specialised),
* and `MonomorphizeFunctions` (must specialise `head`, `MyList..hd`, and
  any preconditions transitively).
-/

private def polyPrecondPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
function head<a>(xs : MyList a) : a
  requires MyList..isCons(xs);
{
  MyList..hd(xs)
}
procedure P(out r : int)
spec {
  ensures true;
}
{
  var xs : MyList int;
  xs := Cons(7, Nil());
  r := head(xs);
};
#end

#guard allFuncsMonomorphic (monoFnsFullPipeline polyPrecondPgm)
#guard factoryAddsOnlyMonomorphic (monoFnsFullPipeline polyPrecondPgm)

/--
info: program Core;

datatype MyList (a : Type) {
  Nil(),
  Cons(hd : a, tl : MyList a)
};
type $__opaque_head_body_calls_MyList..hd_0_a_0;
lemma [head_body_calls_MyList..hd_0] (xs : (MyList $__opaque_head_body_calls_MyList..hd_0_a_0)): MyList..isCons(xs) ==> MyList..isCons(xs);
function |$__mono#head#int| (xs : MyList int) : int {
  MyList..hd(xs)
}
procedure P (out r : int)
spec {
  ensures [P_ensures_0]: true;
  } {
  var xs : (MyList int);
  xs := Cons(7, Nil);
  assert [set_r_calls_head_0]: MyList..isCons(xs);
  r := |$__mono#head#int|(xs);
};
-/
#guard_msgs in
#eval fmtMonoFnsFullPipeline polyPrecondPgm

---------------------------------------------------------------------
/-! ### Example 15: a polymorphic Factory op (`Map` `select`) end-to-end

`get0<v>(m : Map int v)` reads `m[0]`, i.e. the polymorphic Factory operator
`select`.  Instantiated at `v := int` it forces `select` to be specialised to a
ground `Map int int → int → int`, exercising the SMTEncoder's demangle dispatch
for a used Factory function. -/

private def mapGetPgm : StrataDDM.Program :=
#strata
program Core;
function get0<v>(m : Map int v) : v { m[0] }
procedure P(m : Map int int, out r : int)
spec {
  requires m[0] == 42;
  ensures r == 42;
}
{
  r := get0(m);
};
#end

#guard allFuncsMonomorphic (monoFns mapGetPgm)
#guard factoryAddsOnlyMonomorphic (monoFns mapGetPgm)

/--
info: program Core;

function |$__mono#get0#int| (m : Map int int) : int {
  m[0]
}
procedure P (m : Map int int, out r : int)
spec {
  requires [P_requires_0]: m[0] == 42;
  ensures [P_ensures_1]: r == 42;
  } {
  r := |$__mono#get0#int|(m);
};
-/
#guard_msgs in
#eval fmtMonoFns mapGetPgm

#guard typeChecks mapGetPgm
#guard monoSucceeds mapGetPgm

/--
info:
Obligation: P_ensures_1
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval verifyMono mapGetPgm quietOpts

---------------------------------------------------------------------
/-! ### Example 16: a Factory op whose surface syntax carries a mandatory type
    annotation (`mapConst`)

`mapConst<K>(v)` builds a constant map; its key type `K` cannot be inferred from
the single value argument, so the surface syntax carries it explicitly.  After
monomorphization the reference is the specialized `$__mono#mapConst#int#bool`, and
the CST printer must still recover `K` and emit `mapConst<int>(false)` — a bare
`mapConst(false)` would not re-parse.  Unlike sugar-rendered Factory ops (`m[k]`,
which look identical before and after specialization), this callsite makes the
Factory-op rewrite observable in the golden. -/

private def mapConstPgm :=
#strata
program Core;
procedure P(out r : bool)
spec {
  ensures true;
}
{
  var m : Map int bool;
  m := mapConst<int>(false);
  r := m[9];
};
#end

/--
info: program Core;

procedure P (out r : bool)
spec {
  ensures [P_ensures_0]: true;
  } {
  var m : (Map int bool);
  m := mapConst<int>(false);
  r := m[9];
};
-/
#guard_msgs in
#eval fmtMonoFns mapConstPgm

#guard allFuncsMonomorphic (monoFns mapConstPgm)
#guard factoryAddsOnlyMonomorphic (monoFns mapConstPgm)
-- `mapConst` and `select` are specialized, and the factory keeps their polymorphic originals.
#guard factoryKeepsCore (monoFns mapConstPgm)
#guard match monoFns mapConstPgm with
  | .ok (_, f) => (f["$__mono#mapConst#int#bool"]?).isSome && (f["mapConst"]?).isSome
  | .error _ => false
#guard typeChecks mapConstPgm

/-! ### A call's instantiation does not depend on type variable names

`pair<a, b>(x : a, y : b) : bool` referenced at `b → a → bool` is instantiated at `[b, a]`;
the same reference with the caller's `b` and `a` renamed to `d` and `c` gives `[d, c]`. -/

private def pairGivenTypes (ty : Lambda.LMonoTy) : Std.Format :=
  let pair : Core.Function :=
    { name := ⟨"pair", ()⟩, typeArgs := ["a", "b"],
      inputs := [(⟨"x", ()⟩, .ftvar "a"), (⟨"y", ()⟩, .ftvar "b")], output := .bool }
  match Core.MonomorphizeFunctions.getTypeSubstitution pair (some ty) with
  | some ts => Std.format ts.givenTypes
  | none => "none"

/-- info: [b, a] -/
#guard_msgs in
#eval pairGivenTypes (.arrow (.ftvar "b") (.arrow (.ftvar "a") .bool))

/-- info: [d, c] -/
#guard_msgs in
#eval pairGivenTypes (.arrow (.ftvar "d") (.arrow (.ftvar "c") .bool))

---------------------------------------------------------------------
/-! ### Full Verification Example 1: Procedure opaque types + Function monomorphization, poly pre/post

Combines both passes end-to-end: a polymorphic procedure
`keep<T>` (given an opaque type by `GenOpaqueTypeParams`) whose `requires`/`ensures`
mention a polymorphic function `idf<a>` (specialised by
`MonomorphizeFunctions`). -/

private def prePostPgm : StrataDDM.Program :=
#strata
program Core;
function idf<a>(x : a) : a { x }
procedure keep<T>(x : T, out r : T)
spec {
  requires idf(x) == x;
  ensures r == idf(x);
}
{
  r := x;
};
procedure P(out r : int)
spec {
  ensures r == 7;
}
{
  call keep(7, out r);
};
#end

/--
info:
Obligation: keep_ensures_1
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_keep_requires_0_2
Property: assert
Result: ✅ pass

Obligation: P_ensures_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval verifyMono prePostPgm quietOpts

---------------------------------------------------------------------
/-! ### Full Verification Example 2: polymorphic function used in an axiom

`idf<a>` is referenced from a top-level `axiom` at a ground type (`idf(2)`), so
the axiom is a polymorphic-use site the pass must specialise before SMT.  The
goal `r == 2` is discharged end-to-end. -/

private def axiomPgm : StrataDDM.Program :=
#strata
program Core;
function idf<a>(x : a) : a { x }
axiom [idf_two]: (idf(2) == 2);
procedure P(out r : int)
spec {
  ensures r == 2;
}
{
  r := idf(2);
};
#end

/--
info:
Obligation: P_ensures_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval verifyMono axiomPgm quietOpts

---------------------------------------------------------------------
/-! ### Full Verification Example 3: polymorphic function used in a loop measure and invariant

`idf<a>` is referenced from a loop's `decreases` (measure) and from a loop
`invariant`, both at a ground type — the two remaining polymorphic-use sites.
Every loop-generated obligation (invariant entry, invariant maintenance,
measure lower-bound, measure decrease) plus the postcondition discharges. -/

private def measureInvariantPgm : StrataDDM.Program :=
#strata
program Core;
function idf<a>(x : a) : a { x }
procedure P(n : int, out r : int)
spec {
  requires (int.le(0, n));
  ensures (r == n);
}
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    decreases int.sub(idf(n), i)
    invariant int.le(idf(0), i)
    invariant int.le(i, n)
  {
    i := int.add(i, 1);
  }
  r := i;
};
#end

/--
info:
Obligation: insertLoopInvAssert_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_invariant_loop_0_1
Property: assert
Result: ✅ pass

Obligation: insertLoopInvAssert_measure_loop_0
Property: assert
Result: ✅ pass

Obligation: P_ensures_1
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval verifyMono measureInvariantPgm quietOpts

---------------------------------------------------------------------
/-! ### Print-parse roundtrip: a monomorphized program re-parses

Monomorphization renames functions to `$__mono#<f>#<types>`, whose `#`
separators are not legal in a *bare* Strata identifier, so the printer must
pipe-quote every such name — at its declaration and at every reference — for
the printed program to re-parse.

`monoRoundtrips` checks `print (parse (print p)) = print p`.  Comparing
reformatted output (not merely parse success) catches semantic drift such as
wrong variable indices. -/
private def monoRoundtrips (t : StrataDDM.Program) : IO Bool := do
  match monoFns t with
  | .error _ => pure false
  | .ok (p, _) => Strata.Test.CoreReparse.reprintsSame p

/--
info: done
-/
#guard_msgs in
#eval show IO Unit from do
  let cases : List (String × StrataDDM.Program) :=
    [("id", idPgm), ("idTwo", idTwoPgm), ("transitive", transitivePgm),
     ("transitiveMultiInst", transitiveMultiInstPgm), ("recUsed", recUsedPgm),
     ("mutualRecUsed", mutualRecUsedPgm), ("mutualDiffArities", mutualDiffAritiesPgm),
     ("mapGet", mapGetPgm)]
  for (nm, pgm) in cases do
    if !(← monoRoundtrips pgm) then IO.println s!"FAIL: {nm}"
  IO.println "done"

/-! ### Collection literals

The SMT encoder encodes a map or sequence literal with the specialized copies of the
operators that build it (`mapConst` and `update`, `Sequence.empty` and `Sequence.build`), so
monomorphization creates those copies even where no `.op` names them. -/

private def intS : Lambda.LSort := .tcons "int" []

/-- Two map literals compared, and two sequence literals compared. -/
private def litAxioms : List Core.Expression.Expr :=
  let m (x : Int) : Core.Expression.Expr :=
    .const Core.valueLoc (.mapConst intS intS (.intConst 0) #[(.intConst 1, .intConst x)])
  let q (x : Int) : Core.Expression.Expr :=
    .const Core.valueLoc (.sequenceConst intS #[.intConst 1, .intConst x])
  [.eq Core.coreLoc (m 10) (m 20), .eq Core.coreLoc (q 2) (q 3)]

/-- Monomorphize a program of `litAxioms`, then print the specialized functions in the
    resulting factory and the SMT encoding of each axiom with that factory. The literals
    bring in the copies of `mapConst`, `update`, `Sequence.empty` and `Sequence.build`;
    the others come from those operators' axioms. -/
private def litAxiomsEncode : IO Unit := do
  let p : Core.Program :=
    { decls := litAxioms.map fun e => .ax { name := "lit", e } .empty }
  let seedState : Core.Transform.CoreTransformState :=
    { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  let (res, st) := Core.Transform.runWith p Core.MonomorphizeFunctions.run seedState
  if let .error msg := res then throw (IO.userError s!"{msg}")
  let mono := st.factory.toArray.toList.filterMap fun f =>
    if f.name.name.startsWith "$__mono#" then some f.name.name else none
  for n in mono do IO.println n
  for e in litAxioms do
    IO.print (← Core.toSMTCommandsWithAssert e st.factory)

/--
info: $__mono#update#int#int
$__mono#mapConst#int#int
$__mono#Sequence.build#int
$__mono#Sequence.empty#int
$__mono#select#int#int
$__mono#Sequence.length#int
$__mono#Sequence.select#int
$__mono#Sequence.select!#int
; $__mono#mapConst#int#int
(declare-fun |$__mono#mapConst#int#int| (Int) (Map Int Int))
; $__mono#update#int#int
(declare-fun |$__mono#update#int#int| ((Map Int Int) Int Int) (Map Int Int))
(assert (= (|$__mono#update#int#int| (|$__mono#mapConst#int#int| 0) 1 10) (|$__mono#update#int#int| (|$__mono#mapConst#int#int| 0) 1 20)))
; $__mono#Sequence.empty#int
(declare-const |$__mono#Sequence.empty#int| (Sequence Int))
; $__mono#Sequence.build#int
(declare-fun |$__mono#Sequence.build#int| ((Sequence Int) Int) (Sequence Int))
(assert (= (|$__mono#Sequence.build#int| (|$__mono#Sequence.build#int| |$__mono#Sequence.empty#int| 1) 2) (|$__mono#Sequence.build#int| (|$__mono#Sequence.build#int| |$__mono#Sequence.empty#int| 1) 3)))
-/
#guard_msgs in
#eval litAxiomsEncode

---------------------------------------------------------------------
/-! ### A copy follows the types it is instantiated at

`id` and `twice` are declared before `Foo`, at which the axiom uses `twice`. Their copies at
`Foo` follow the declaration of `Foo`, the copy of `id` before the copy of `twice` that calls it,
so the output type-checks. -/

private def laterTypePgm :=
#strata
program Core;
function id<a>(x : a) : a { x }
function twice<a>(x : a) : a { id(id(x)) }
type Foo;
axiom [ax]: forall x : Foo :: twice(x) == x;
#end

/--
info: program Core;

type Foo;
function |$__mono#id#Foo| (x : Foo) : Foo {
  x
}
function |$__mono#twice#Foo| (x : Foo) : Foo {
  |$__mono#id#Foo|(|$__mono#id#Foo|(x))
}
axiom [ax]: forall x : Foo :: |$__mono#twice#Foo|(x) == x;
-/
#guard_msgs in
#eval fmtMonoFns laterTypePgm

#guard allFuncsMonomorphic (monoFns laterTypePgm)
#guard typeChecks laterTypePgm

/-! The copy of `id` at `Box Foo` follows both `Foo` and the datatype `Box`, declared after
`id`, and the copy at the mutual block's `Forest` follows that block. -/

private def laterDatatypePgm :=
#strata
program Core;
function id<a>(x : a) : a { x }
type Foo;
datatype Box (a : Type) { MkBox(v: a) };
datatype Forest { FNil(), FCons(head: RoseTree, tail: Forest) }
datatype RoseTree { Node(val: int, children: Forest) };
axiom [boxAx]: forall x : Box Foo :: id(x) == x;
axiom [forestAx]: forall x : Forest :: id(x) == x;
#end

/--
info: program Core;

type Foo;
datatype Box (a : Type) {
  MkBox(v : a)
};
function |$__mono#id#Box#1#Foo| (x : Box Foo) : Box Foo {
  x
}
datatype Forest {
  FNil(),
  FCons(head : RoseTree, tail : Forest)
}
datatype RoseTree {
  Node(val : int, children : Forest)
};
function |$__mono#id#Forest| (x : Forest) : Forest {
  x
}
axiom [boxAx]: forall x : (Box Foo) :: |$__mono#id#Box#1#Foo|(x) == x;
axiom [forestAx]: forall x : Forest :: |$__mono#id#Forest|(x) == x;
-/
#guard_msgs in
#eval fmtMonoFns laterDatatypePgm

#guard typeChecks laterDatatypePgm

/-! The copies of a recursive block at a type declared after the block form a new block after
that type's declaration: for `len` alone, for a non-recursive `size` calling it (whose copy
follows the new block), for the mutual `evenLen`/`oddLen`, and for a recursive member calling a
non-recursive polymorphic function declared before the block. -/

private def laterTypeRecPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function len<a>(@[cases] xs : MyList a) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, len(MyList..tl(xs)))
};
type Foo;
axiom [ax]: forall xs : MyList Foo :: len(xs) == len(xs);
#end

/--
info: program Core;

datatype MyList (a : Type) {
  Nil(),
  Cons(hd : a, tl : MyList a)
};
type Foo;
rec function |$__mono#len#Foo| (@[cases] xs : MyList Foo) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, |$__mono#len#Foo|(MyList..tl(xs)))
};
axiom [ax]: forall xs : (MyList Foo) :: |$__mono#len#Foo|(xs) == |$__mono#len#Foo|(xs);
-/
#guard_msgs in
#eval fmtMonoFns laterTypeRecPgm

#guard typeChecks laterTypeRecPgm

private def laterTypeRecCallerPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function len<a>(@[cases] xs : MyList a) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, len(MyList..tl(xs)))
};
function size<a>(xs : MyList a) : int { len(xs) }
type Foo;
axiom [ax]: forall xs : MyList Foo :: size(xs) == size(xs);
#end

/--
info: program Core;

datatype MyList (a : Type) {
  Nil(),
  Cons(hd : a, tl : MyList a)
};
type Foo;
rec function |$__mono#len#Foo| (@[cases] xs : MyList Foo) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, |$__mono#len#Foo|(MyList..tl(xs)))
};
function |$__mono#size#Foo| (xs : MyList Foo) : int {
  |$__mono#len#Foo|(xs)
}
axiom [ax]: forall xs : (MyList Foo) :: |$__mono#size#Foo|(xs) == |$__mono#size#Foo|(xs);
-/
#guard_msgs in
#eval fmtMonoFns laterTypeRecCallerPgm

#guard typeChecks laterTypeRecCallerPgm

private def laterTypeMutualPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function evenLen<a>(@[cases] xs : MyList a) : bool
{
  if MyList..isNil(xs) then true else oddLen(MyList..tl(xs))
}
function oddLen<a>(@[cases] xs : MyList a) : bool
{
  if MyList..isNil(xs) then false else evenLen(MyList..tl(xs))
};
type Foo;
axiom [ax]: forall xs : MyList Foo :: evenLen(xs) == evenLen(xs);
#end

/--
info: program Core;

datatype MyList (a : Type) {
  Nil(),
  Cons(hd : a, tl : MyList a)
};
type Foo;
rec function |$__mono#evenLen#Foo| (@[cases] xs : MyList Foo) : bool
{
  if MyList..isNil(xs) then true else |$__mono#oddLen#Foo|(MyList..tl(xs))
}
function |$__mono#oddLen#Foo| (@[cases] xs : MyList Foo) : bool
{
  if MyList..isNil(xs) then false else |$__mono#evenLen#Foo|(MyList..tl(xs))
};
axiom [ax]: forall xs : (MyList Foo) :: |$__mono#evenLen#Foo|(xs) == |$__mono#evenLen#Foo|(xs);
-/
#guard_msgs in
#eval fmtMonoFns laterTypeMutualPgm

#guard typeChecks laterTypeMutualPgm

private def laterTypeRecCalleePgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
function one<a>(x : a) : int { 1 }
rec function len<a>(@[cases] xs : MyList a) : int
{
  if MyList..isNil(xs) then 0 else int.add(one(MyList..hd(xs)), len(MyList..tl(xs)))
};
type Foo;
axiom [ax]: forall xs : MyList Foo :: len(xs) == len(xs);
#end

/--
info: program Core;

datatype MyList (a : Type) {
  Nil(),
  Cons(hd : a, tl : MyList a)
};
type Foo;
function |$__mono#one#Foo| (x : Foo) : int {
  1
}
rec function |$__mono#len#Foo| (@[cases] xs : MyList Foo) : int
{
  if MyList..isNil(xs) then 0 else int.add(|$__mono#one#Foo|(MyList..hd(xs)), |$__mono#len#Foo|(MyList..tl(xs)))
};
axiom [ax]: forall xs : (MyList Foo) :: |$__mono#len#Foo|(xs) == |$__mono#len#Foo|(xs);
-/
#guard_msgs in
#eval fmtMonoFns laterTypeRecCalleePgm

#guard typeChecks laterTypeRecCalleePgm

/-! `monomorphizeFunctions` requires `noPolymorphicLemmas`, which `genOpaqueTypeParams`
establishes: a pipeline that runs it before `genOpaqueTypeParams` does not compose, even when
`noPolymorphicProcedures` is asserted. -/

/--
info: phase #3 `monomorphizeFunctions` requires `noPolymorphicLemmas` but preceding phases only guarantee `wellFormedCalls, noPolymorphicProcedures, typeAnnotated, exitsCovered` — phase #4 `genOpaqueTypeParams` later in this pipeline establishes it, so it may be ordered too late
-/
#guard_msgs in
#eval match Core.assertPhaseFor (Core.assertPhaseName .noPolymorphicProcedures) with
  | none => IO.println "no assert phase"
  | some pp =>
    match Core.validatePipeline [Core.passTypeCheck .quiet, pp, Core.passMonomorphizeFunctions,
        Core.passGenOpaqueTypeParams] with
    | .ok _ => IO.println "accepted"
    | .error e => IO.println e

/-! The pipeline phase refuses a program in which a procedure body declares a type: the copies
of functions go at the program level, where such a type is not in scope. -/

private def bodyTypePgm :=
#strata
program Core;
procedure P() {
  type T;
  var x : T;
};
#end

/--
info: "MonomorphizeFunctions: procedure 'P' declares the type 'T' in its body; types declared in a
procedure body are not supported"
-/
#guard_msgs (whitespace := lax) in
#eval match Core.typeCheck quietOpts (translateWithMetaData bodyTypePgm) with
  | .error e => toString e.message
  | .ok tc =>
    match Core.Transform.run tc Core.monomorphizeFunctions with
    | .ok _ => "OK"
    | .error m => toString m

end MonomorphizeFunctionsTests

end
