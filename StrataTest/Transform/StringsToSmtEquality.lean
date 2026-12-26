/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.StringsToSmt
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Transform.StringsToSmtTestUtil

meta section

/-!
# `stringsToSmt`: equality where the encoding does not decide it

The encoding fixes a value of a type holding a non-SMT string only on the image of the
encoding. A function from `cpString` becomes a function from SMT-LIB strings, whose values at the
strings that are not pairs nothing determines: two source functions that agree on every
`cpString` may have unequal encodings. An equality between them, translated as the equality of
the encodings, could be proved false where the source equality is true. The phase translates an
equality only when the type of its operands, read off their annotations, is `eqSafe`
(`Core.StringsToSmt.eqDecided`); otherwise the equality is read through an uninterpreted function
of its variables (`abstractAt`), and so is `Sequence.contains` on such elements (`cmpUnsafe`) and
each value of a `distinct` declaration of such values. An obligation that holds one is never a
confirmed failure: its counterexamples are validated, and read unknown.

A translation of these equalities as the equality of the encodings would be unsound at the
function types: the lambdas of `lamPgm` are equal source functions whose encodings differ at the
two-character string `"\u{2ffff}\u{1ffff}"`, outside the pairs. With cvc5, only the back end's
refusals of higher-order terms would stand between such a translation and a wrong pass, so the
phase keeps each of these equalities as it is, and the run fails, naming the declarations that
hold one (`lamPgm`, `havocPgm`, `fnValPgm`, `seqPgm`, `distinctFnPgm`). `mapPgm`
(`Map cpString int`) is translated, its equality read on the encoded keys. An instance of a
datatype whose fields may hold its argument under a function is not translated either; one where
they do not (`Opt cpString`, `dataPgm`) is.
-/

namespace Strata.Test.StringsToSmtEquality

open Strata Lambda Strata.Test.StringsToSmtUtil

/-! ## Lambdas over `cpString`

`f` and `g` are equal on every `cpString`: a code point is below `0x110000`. Their encodings
differ at a two-character string whose high character is above `0x43f`, where the encoded
`to_code` is above `0x110000`. -/

private def lamPgm : StrataDDM.Program :=
#strata
program Core;
procedure L()
{
  var f : cpString -> bool := fun x : cpString => int.lt(cpstr.to_code(x), 1114112);
  var g : cpString -> bool := fun x : cpString => true;
  check [lamNe]: !(f == g);
  check [lamEq]: f == g;
  check [lamNeDirect]: !((fun x : cpString => int.lt(cpstr.len(x), 0)) ==
    (fun x : cpString => false));
};
#end

/--
info: program Core;

procedure L ()
{
  check [lamNe]: !StringsToSmt.Abs.0;
  check [lamEq]: StringsToSmt.Abs.1;
  check [lamNeDirect]: !StringsToSmt.Abs.2;
};


-- Errors encountered during conversion:
Unsupported construct in handleZeroaryOps: unknown operation, rendering as generic call: StringsToSmt.Abs.0
Context: Global scope:
Scope 1:
Scope 2:
Unsupported construct in handleZeroaryOps: unknown operation, rendering as generic call: StringsToSmt.Abs.1
Context: Global scope:
  freeVars: [StringsToSmt.Abs.0]
Scope 1:
Scope 2:
Unsupported construct in handleZeroaryOps: unknown operation, rendering as generic call: StringsToSmt.Abs.2
Context: Global scope:
  freeVars: [StringsToSmt.Abs.0, StringsToSmt.Abs.1]
Scope 1:
Scope 2:
-/
#guard_msgs in
#eval showTranslatedProc lamPgm "L"

/--
info: lamNe: ❓ unknown
lamEq: ❓ unknown
lamNeDirect: ❓ unknown
-/
#guard_msgs in
#eval run lamPgm

/-! ## Function variables over `cpString`

The assumption makes `f` and `g` equal on every `cpString`, so `havocEq` holds and `havocNe`
does not. The encoded assumption constrains them on the pairs only. An equality of `f` and `g`
is not decided on the encodings, and no first-order function reads it, as `f` and `g` are of a
function type: the phase keeps it as it is, so the run fails, `pointwise` included. -/

private def havocPgm : StrataDDM.Program :=
#strata
program Core;
procedure H()
{
  var f : cpString -> int;
  var g : cpString -> int;
  havoc f;
  havoc g;
  assume [agree]: forall x : cpString :: f(x) == g(x);
  check [havocNe]: !(f == g);
  check [havocEq]: f == g;
  check [pointwise]: f(cp"a") == g(cp"a");
};
#end

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: H
-/
#guard_msgs in
#eval showTranslatedProc havocPgm "H"

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: H
-/
#guard_msgs in
#eval run havocPgm

/-! ## Functions used as values -/

private def fnValPgm : StrataDDM.Program :=
#strata
program Core;
function p(x : cpString) : bool { int.lt(cpstr.to_code(x), 1114112) }
function q(x : cpString) : bool { true }
procedure V()
{
  var f : cpString -> bool := p;
  var g : cpString -> bool := q;
  check [fnNe]: !(f == g);
};
#end

/--
info: fnNe: ❓ unknown
-/
#guard_msgs in
#eval run fnValPgm

/-! ## Maps keyed by `cpString` are translated; their variables are unconstrained

A map keyed by `cpString` is written at `smtString` keys and its equality read on the encoded
keys, but its entries at keys that encode no source key are arbitrary: a counterexample to
`mapNe` may differ from the source only there, so it reads unknown. -/

private def mapPgm : StrataDDM.Program :=
#strata
program Core;
procedure M()
{
  var m1 : Map cpString int;
  var m2 : Map cpString int;
  check [mapNe]: !(m1 == m2);
};
#end

/--
info: mapNe: ❓ unknown
-/
#guard_msgs in
#eval run mapPgm

-- A map from `int` to `cpString` and a function from `int` to `cpString` are fixed by their
-- values at every integer, and so are their encodings: their equality is translated. Bound
-- variables of `cpString` are typed from their binder.
private def safePgm : StrataDDM.Program :=
#strata
program Core;
procedure S(m1 : Map int cpString, m2 : Map int cpString)
{
  var h1 : int -> cpString;
  var h2 : int -> cpString;
  havoc h1;
  havoc h2;
  check [mapValEq]: m1 == m2 ==> m1[0] == m2[0];
  check [mapValNe]: !(m1 == m2);
  check [fnFromInt]: h1 == h2 ==> h1(0) == h2(0);
  check [boundEq]: forall x : cpString, y : cpString :: x == y ==> cpstr.len(x) == cpstr.len(y);
};
#end

/--
info: program Core;

function |StringsToSmt.In.I#Map#2#int#cpString| (x : Map int smtString) : bool {
  forall i : int :: str.in.re(x[i], re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(x[i]), 2) == 0
}
procedure S ()
{
  assume [stringsToSmt_range_m1@0_0]: |StringsToSmt.In.I#Map#2#int#cpString|(m1@0);
  assume [stringsToSmt_range_m2@1_1]: |StringsToSmt.In.I#Map#2#int#cpString|(m2@1);
  var h1@4 : (int -> smtString);
  var h2@5 : (int -> smtString);
  check [mapValEq]: m1@0 == m2@1 ==> m1@0[0] == m2@1[0];
  check [mapValNe]: !(m1@0 == m2@1);
  check [fnFromInt]: h1@4 == h2@5 ==> h1@4(0) == h2@5(0);
  check [boundEq]: forall x : smtString :: str.in.re(x, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(x), 2) == 0 ==> (forall y : smtString :: str.in.re(y, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(y), 2) == 0 ==> x == y ==> int.div(str.len(x), 2) == int.div(str.len(y), 2));
};
-/
#guard_msgs in
#eval showTranslatedProc safePgm "S"

/--
info: mapValEq: ✅ pass
mapValNe: ❓ unknown
fnFromInt: ✅ pass
boundEq: ✅ pass
-/
#guard_msgs in
#eval run safePgm

/-! ## `Sequence.contains` compares elements

At `cpString -> bool` elements the phase, which reads the monomorphized `Sequence.contains` as
the operation, keeps it as it is: its element `f` is of a function type, which no first-order
function reads; at `cpString` it is translated, with the monomorphized function itself, and
passes. `containsFn` is a tautology, which contextual rewriting decides before the phase;
`containsFnOpen` holds the function, so the run fails. -/

private def seqPgm : StrataDDM.Program :=
#strata
program Core;
procedure Q()
{
  var s : Sequence (cpString -> bool);
  var f : cpString -> bool;
  var t : Sequence cpString;
  havoc s;
  havoc f;
  havoc t;
  check [containsFn]: Sequence.contains(s, f) || !Sequence.contains(s, f);
  check [containsFnOpen]: Sequence.contains(s, f);
  check [containsCp]: Sequence.contains(Sequence.build(t, cp"a"), cp"a");
};
#end

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Q
-/
#guard_msgs in
#eval showTranslatedProc seqPgm "Q"

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Q
-/
#guard_msgs in
#eval run seqPgm

/-! ## Function-typed equalities in a function's body

The SMT encoder reads a function's body through its formals, which keep no source type, so it
would not refuse an equality of `cpString -> int` values kept as it is there: the phase keeps
`eqfg` as it is, its signature not being first-order, and each command that calls it, so the run
fails. -/

private def fnBodyPgm : StrataDDM.Program :=
#strata
program Core;
function eqfg(f : cpString -> int, g : cpString -> int) : bool { f == g }
procedure P()
{
  var f : cpString -> int;
  var g : cpString -> int;
  havoc f;
  havoc g;
  assume [agree]: forall x : cpString :: f(x) == g(x);
  check [eqAgree]: eqfg(f, g);
  check [neAgree]: !eqfg(f, g);
};
procedure R()
{
  var f : cpString -> int;
  var g : cpString -> int;
  havoc f;
  havoc g;
  assume [ne]: !eqfg(f, g);
  check [vacuous]: false;
};
procedure D()
{
  var f : cpString -> int;
  var g : cpString -> int;
  havoc f;
  havoc g;
  check [direct]: f == g;
};
#end

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: eqfg; P; R; D
-/
#guard_msgs in
#eval run fnBodyPgm

/-! ## A program holding what has no translation fails the run

In `P`, the equality of `qfg` has no translation, so that `assert` is kept as it is; in `C`, the
`assert` that calls `eqfg`, kept as it is, is too. The run fails, naming them, and no obligation,
the exact ones of `P` included, gets a verdict. -/

private def sameProcPgm : StrataDDM.Program :=
#strata
program Core;
function eqfg(f : cpString -> int, g : cpString -> int) : bool { f == g }
procedure P(s : cpString)
{
  check [qfg]: forall f : cpString -> int, g : cpString -> int :: f == g;
  check [exactP]: int.le(0, cpstr.len(s));
  check [exactFalse]: int.lt(cpstr.len(s), 0);
};
procedure C(s : cpString)
{
  var f : cpString -> int;
  havoc f;
  check [exactC]: int.le(0, cpstr.len(s));
  check [usesEq]: eqfg(f, f);
};
#end

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: eqfg; P; C
-/
#guard_msgs in
#eval run sameProcPgm

/-! ## A function with no translation and a first-order signature has no body

The body of `allEq` has no translation, and its signature `cpString -> bool` is first-order, so
the translation declares it with no body; the phase fails the run on a function whose body it
drops, so no obligation, `exactB` included, gets a verdict. -/

private def bodilessPgm : StrataDDM.Program :=
#strata
program Core;
function allEq(s : cpString) : bool { forall f : cpString -> int, g : cpString -> int :: f == g }
function viaAllEq(s : cpString) : bool { allEq(s) }
procedure B(s : cpString)
{
  check [exactB]: int.le(0, cpstr.len(s));
  check [callsAllEq]: allEq(s);
  check [notAllEq]: !allEq(s);
  check [eitherWay]: allEq(s) || !allEq(s);
  check [through]: viaAllEq(s);
};
#end

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: allEq
-/
#guard_msgs in
#eval showTranslatedNamed bodilessPgm ["allEq", "viaAllEq"]

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: allEq
-/
#guard_msgs in
#eval run bodilessPgm

/-! ## A function type nested in a type is not first-order either

`Sequence (cpString -> bool)` and `Map int (cpString -> bool)` hold a function type below the
top level (`LMonoTy.containsArrow`): an equality of such values is not read through a function,
whose signature would not be first-order, but kept as it is, and the run fails, the exact
obligation next to it included. -/

private def nestedFnPgm : StrataDDM.Program :=
#strata
program Core;
procedure N(s : cpString)
{
  var q : Sequence (cpString -> bool);
  var r : Sequence (cpString -> bool);
  var m : Map int (cpString -> bool);
  var n : Map int (cpString -> bool);
  havoc q;
  havoc r;
  havoc m;
  havoc n;
  check [seqFnEq]: q == r;
  check [mapFnEq]: m == n;
  check [exactN]: int.le(0, cpstr.len(s));
};
#end

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: N
-/
#guard_msgs in
#eval showTranslatedProc nestedFnPgm "N"

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: N
-/
#guard_msgs in
#eval run nestedFnPgm

/-! ## `distinct` states disequalities -/

-- At `cpString -> int` the values are of a function type, which no first-order function reads:
-- the declaration is kept as it is, and the run fails.
private def distinctFnPgm : StrataDDM.Program :=
#strata
program Core;
const f1 : cpString -> int;
const f2 : cpString -> int;
distinct [fs]: [f1, f2];
procedure D(x : cpString)
{
  check [afterFs]: int.le(0, cpstr.len(x));
};
#end

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: fs
-/
#guard_msgs in
#eval run distinctFnPgm

-- At `cpString` it is decided.
private def distinctCpPgm : StrataDDM.Program :=
#strata
program Core;
const c1 : cpString;
const c2 : cpString;
distinct [cs]: [c1, c2];
procedure D()
{
  check [useCs]: !(c1 == c2);
};
#end

/-- info: useCs: ✅ pass -/
#guard_msgs in
#eval run distinctCpPgm

/-! ## A datatype instance holding a non-SMT string

An instance of a datatype whose type parameters occur in its fields only where the encoding is one
to one (here a field of type `a`) is translated at the translated arguments, and equality at it
is decided on the encodings. `x` and `y` are constrained by the membership predicate of
`Opt cpString`, so `optOpen` fails. -/

private def dataPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(v : a) };
procedure O(x : Opt cpString, y : Opt cpString)
{
  check [optEq]: x == y || !(x == y);
  check [optOpen]: x == y;
};
#end

-- `optEq`, a tautology, is decided before the phase, which runs last; `optOpen` reaches it.
/--
info: optEq: ✅ pass
optOpen: ❌ fail
-/
#guard_msgs in
#eval run dataPgm

/-! ## A lambda whose body has no exact translation

The term of the body is read through an uninterpreted function of the lambda's binder, so the
lambda stays a lambda whose body is well typed, and each obligation is decided. `lam` is
`f(x) == f(x)`, which symbolic evaluation and, in `wp`, contextual rewriting decide before the
encoder. -/

private def lamBodyPgm : StrataDDM.Program :=
#strata
program Core;
procedure P(x : cpString)
{
  var f : cpString -> int := fun y : cpString => cpstr.to_int(y);
  check [lam]: f(x) == f(x);
  check [ok]: int.le(0, cpstr.len(x));
};
#end

/--
info: wp lam: ✅ pass
wp ok: ✅ pass
symbolic lam: ✅ pass
symbolic ok: ✅ pass
usp lam: ✅ pass
usp ok: ✅ pass
-/
#guard_msgs in
#eval do
  for (n, o) in [("wp", Core.VerifyOptions.quiet),
      ("symbolic", { Core.VerifyOptions.quiet with vcgen := .symbolic }),
      ("usp", { Core.VerifyOptions.quiet with vcgen := .usp })] do
    (← verdictLines (parse lamBodyPgm) o (some (withPhase o))).forM fun l =>
      IO.println s!"{n} {l}"


/-! A lambda nested in a term with no exact translation, capturing the outer binder: the term is
read through an uninterpreted function of `s` and the outer binder, so the inner lambda is gone,
`usesH` is unknown and the other obligation is decided. -/

private def lamNestedPgm : StrataDDM.Program :=
#strata
program Core;
procedure L(s : Sequence (cpString -> int))
{
  var h : int -> bool := fun k : int => Sequence.contains(s, fun y : cpString => k);
  check [other]: true;
  check [usesH]: h(0);
};
#end

/--
info: other: ✅ pass
usesH: ❓ unknown
-/
#guard_msgs in
#eval run lamNestedPgm


/-! ## Phases placed after the phase are moved before it

Two different operations the phase cannot translate, on the same argument, compared equal: the
assertion does not hold. An order that runs `simplify` and `equalitySimplification` after
`stringsToSmt` is repaired, the phase moved last, so that no phase reads its output. That
order is then refused, since `simplify`, run after `betaReduce` and `lambdaLift`, does not keep
`noBetaRedexes` and `noLambdas`, which the back end requires: a configuration refused, with the
phase or without it. The order with the phase right after `monomorphizeFunctions`, which
`simplify` and the rest of the default order follow, is repaired into the default order with the
phase last, and runs: the two operations read `s`, of a type holding a function type, so they are
kept as they are (`abstractAt`), and the run fails. Either way it does not pass. -/

private def twoOpsPgm : StrataDDM.Program :=
#strata
program Core;
procedure M(s : Sequence (cpString -> int))
{
  check [twoOps]: Sequence.contains(s, fun y : cpString => 0) == Sequence.contains(s, fun y : cpString => 1);
};
#end

/--
info: refused: phase #25 `the verification back end` requires:
  • `noBetaRedexes`: guaranteed by phase #18 `betaReduce` but phase #22 `simplify` afterwards does not preserve it
  • `noLambdas`: guaranteed by phase #20 `lambdaLift` but phase #22 `simplify` afterwards does not preserve it
-/
#guard_msgs in
#eval do
  let early := (Core.corePipelinePhases .quiet).flatMap fun ph =>
    if Strata.Core.phaseName ph == "monomorphizeFunctions" then [ph, Core.passStringsToSmt] else [ph]
  printVerdicts (parse twoOpsPgm) .quiet
    (some (early ++ [Core.passSimplify, Core.passEqualitySimplification]))

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: M
-/
#guard_msgs in
#eval do
  let early := (Core.corePipelinePhases .quiet).flatMap fun ph =>
    if Strata.Core.phaseName ph == "monomorphizeFunctions" then [ph, Core.passStringsToSmt] else [ph]
  printVerdicts (parse twoOpsPgm) .quiet (some early)

end Strata.Test.StringsToSmtEquality

end
