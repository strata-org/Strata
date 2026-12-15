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
phase refuses each of these equalities, per obligation (`lamPgm`, `havocPgm`, `fnValPgm`,
`seqPgm`, `distinctFnPgm`). `mapPgm` (`Map cpString int`) is kept as it is. A datatype
instance holding a non-SMT string is kept as it is, because its fields may hold its
argument under a function; for `Opt cpString` (`dataPgm`), where they do not, this is an
incompleteness.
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
  assert [lamNe]: !(f == g);
  assert [lamEq]: f == g;
  assert [lamNeDirect]: !((fun x : cpString => int.lt(cpstr.len(x), 0)) ==
    (fun x : cpString => false));
};
#end

/--
info: program Core;

procedure L ()
{
  assert [lamNe]: !StringsToSmt.Abs.0;
  assert [lamEq]: StringsToSmt.Abs.1;
  assert [lamNeDirect]: !StringsToSmt.Abs.2;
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
function type: the phase keeps it as it is, so the SMT encoder refuses `havocNe` and `havocEq` at
once, before any solver runs, while `pointwise` is decided. -/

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
  assert [havocNe]: !(f == g);
  assert [havocEq]: f == g;
  assert [pointwise]: f(cp"a") == g(cp"a");
};
#end

/--
info: program Core;

procedure H ()
{
  var f@2 : (smtString -> int);
  var g@3 : (smtString -> int);
  assume [agree]: forall x : smtString :: str.in.re(x, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(x), 2) == 0 ==> f@2(x) == g@3(x);
  assert [havocNe]: !(f@2 == g@3);
  assert [havocEq]: f@2 == g@3;
  assert [pointwise]: f@2("\0𐁡") == g@3("\0𐁡");
};
-/
#guard_msgs in
#eval showTranslatedProc havocPgm "H"

/--
info: havocNe: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
havocEq: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
pointwise: ✅ pass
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
  assert [fnNe]: !(f == g);
};
#end

/--
info: fnNe: ❓ unknown
-/
#guard_msgs in
#eval run fnValPgm

/-! ## Maps keyed by `cpString` are kept as they are; other maps and functions are decided -/

private def mapPgm : StrataDDM.Program :=
#strata
program Core;
procedure M()
{
  var m1 : Map cpString int;
  var m2 : Map cpString int;
  assert [mapNe]: !(m1 == m2);
};
#end

/--
info: mapNe: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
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
  assert [mapValEq]: m1 == m2 ==> m1[0] == m2[0];
  assert [mapValNe]: !(m1 == m2);
  assert [fnFromInt]: h1 == h2 ==> h1(0) == h2(0);
  assert [boundEq]: forall x : cpString, y : cpString :: x == y ==> cpstr.len(x) == cpstr.len(y);
};
#end

/--
info: program Core;

procedure S ()
{
  var h1@4 : (int -> smtString);
  var h2@5 : (int -> smtString);
  assert [mapValEq]: m1@0 == m2@1 ==> m1@0[0] == m2@1[0];
  assert [mapValNe]: !(m1@0 == m2@1);
  assert [fnFromInt]: h1@4 == h2@5 ==> h1@4(0) == h2@5(0);
  assert [boundEq]: forall x : smtString :: str.in.re(x, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(x), 2) == 0 ==> (forall y : smtString :: str.in.re(y, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(y), 2) == 0 ==> x == y ==> int.div(str.len(x), 2) == int.div(str.len(y), 2));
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
`containsFnOpen` holds the function, and the SMT encoder refuses it. -/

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
  assert [containsFn]: Sequence.contains(s, f) || !Sequence.contains(s, f);
  assert [containsFnOpen]: Sequence.contains(s, f);
  assert [containsCp]: Sequence.contains(Sequence.build(t, cp"a"), cp"a");
};
#end

/--
info: program Core;

procedure Q ()
{
  var s@4 : (Sequence (smtString -> bool));
  var f@5 : (smtString -> bool);
  var t@6 : (Sequence smtString);
  assert [containsFn]: true;
  assert [containsFnOpen]: Sequence.contains(s@4, f@5);
  assert [containsCp]: Sequence.contains(Sequence.build(t@6, "\0𐁡"), "\0𐁡");
};
-/
#guard_msgs in
#eval showTranslatedProc seqPgm "Q"

/--
info: containsFn: ✅ pass
containsFnOpen: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
containsCp: ✅ pass
-/
#guard_msgs in
#eval run seqPgm

/-! ## Function-typed equalities in a function's body

The SMT encoder reads a function's body through its formals, which keep no source type, so it
would not refuse an equality of `cpString -> int` values kept as it is there: the phase keeps
`eqfg` as it is, its signature not being first-order, and each command that calls it, so the SMT
encoder refuses every obligation that calls it, before any solver runs, while `direct` is
refused as in a procedure. -/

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
  assert [eqAgree]: eqfg(f, g);
  assert [neAgree]: !eqfg(f, g);
};
procedure R()
{
  var f : cpString -> int;
  var g : cpString -> int;
  havoc f;
  havoc g;
  assume [ne]: !eqfg(f, g);
  assert [vacuous]: false;
};
procedure D()
{
  var f : cpString -> int;
  var g : cpString -> int;
  havoc f;
  havoc g;
  assert [direct]: f == g;
};
#end

/--
info: eqAgree: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
neAgree: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
vacuous: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
direct: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
-/
#guard_msgs in
#eval run fnBodyPgm

/-! ## Only the obligations that hold what has no translation are refused

In `P`, the equality of `qfg` has no translation, so that `assert` alone is kept as it is: the
other obligations of `P` get their verdicts. In `C`, only the `assert` that calls `eqfg`, kept as
it is, is refused. -/

private def sameProcPgm : StrataDDM.Program :=
#strata
program Core;
function eqfg(f : cpString -> int, g : cpString -> int) : bool { f == g }
procedure P(s : cpString)
{
  assert [qfg]: forall f : cpString -> int, g : cpString -> int :: f == g;
  assert [exactP]: int.le(0, cpstr.len(s));
  assert [exactFalse]: int.lt(cpstr.len(s), 0);
};
procedure C(s : cpString)
{
  var f : cpString -> int;
  havoc f;
  assert [exactC]: int.le(0, cpstr.len(s));
  assert [usesEq]: eqfg(f, f);
};
#end

/--
info: qfg: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
exactP: ✅ pass
exactFalse: ❓ unknown
exactC: ✅ pass
usesEq: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
-/
#guard_msgs in
#eval run sameProcPgm

/-! ## A function with no translation and a first-order signature has no body

The body of `allEq` has no translation, and its signature `cpString -> bool` is first-order, so
the phase declares it with no body: each obligation that reads it, directly or through
`viaAllEq`, has its counterexamples validated, and is never a confirmed failure. -/

private def bodilessPgm : StrataDDM.Program :=
#strata
program Core;
function allEq(s : cpString) : bool { forall f : cpString -> int, g : cpString -> int :: f == g }
function viaAllEq(s : cpString) : bool { allEq(s) }
procedure B(s : cpString)
{
  assert [exactB]: int.le(0, cpstr.len(s));
  assert [callsAllEq]: allEq(s);
  assert [notAllEq]: !allEq(s);
  assert [eitherWay]: allEq(s) || !allEq(s);
  assert [through]: viaAllEq(s);
};
#end

/--
info: program Core;

function allEq (s : smtString) : bool;
function viaAllEq (s : smtString) : bool {
  allEq(s)
}
-/
#guard_msgs in
#eval showTranslatedNamed bodilessPgm ["allEq", "viaAllEq"]

/--
info: exactB: ✅ pass
callsAllEq: ❓ unknown
notAllEq: ❓ unknown
eitherWay: ✅ pass
through: ❓ unknown
-/
#guard_msgs in
#eval run bodilessPgm

/-! ## A function type nested in a type is not first-order either

`Sequence (cpString -> bool)` and `Map int (cpString -> bool)` hold a function type below the
top level (`LMonoTy.containsArrow`): an equality of such values is not read through a function,
whose signature would not be first-order, but kept as it is, and the SMT encoder refuses the
obligation holding it, while the exact obligation next to it gets its verdict. -/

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
  assert [seqFnEq]: q == r;
  assert [mapFnEq]: m == n;
  assert [exactN]: int.le(0, cpstr.len(s));
};
#end

/--
info: program Core;

procedure N ()
{
  assume [stringsToSmt_range_s@0_0]: str.in.re(s@0, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(s@0), 2) == 0;
  var q@6 : (Sequence (smtString -> bool));
  var r@7 : (Sequence (smtString -> bool));
  var m@8 : (Map int (smtString -> bool));
  var n@9 : (Map int (smtString -> bool));
  assert [seqFnEq]: q@6 == r@7;
  assert [mapFnEq]: m@8 == n@9;
  assert [exactN]: int.le(0, int.div(str.len(s@0), 2));
};
-/
#guard_msgs in
#eval showTranslatedProc nestedFnPgm "N"

/--
info: seqFnEq: 🚨 SMT Encoding Error! SMT encoding: the type (Sequence (arrow cpString bool)) holds strings of a type with no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
mapFnEq: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
exactN: ✅ pass
-/
#guard_msgs in
#eval run nestedFnPgm

/-! ## `distinct` states disequalities -/

-- At `cpString -> int` the values are of a function type, which no first-order function reads:
-- the declaration is kept as it is, and it is an assumption of every obligation, each of which
-- the SMT encoder refuses.
private def distinctFnPgm : StrataDDM.Program :=
#strata
program Core;
const f1 : cpString -> int;
const f2 : cpString -> int;
distinct [fs]: [f1, f2];
procedure D(x : cpString)
{
  assert [afterFs]: int.le(0, cpstr.len(x));
};
#end

/--
info: afterFs: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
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
  assert [useCs]: !(c1 == c2);
};
#end

/-- info: useCs: ✅ pass -/
#guard_msgs in
#eval run distinctCpPgm

/-! ## A datatype instance holding a non-SMT string

A datatype's fields may hold its type argument anywhere, under a function too, and nothing
relates a value of an instance holding a non-SMT string to its encoding, so the phase keeps what
writes the type as it is, and the encoder refuses each obligation over it. -/

private def dataPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(v : a) };
procedure O(x : Opt cpString, y : Opt cpString)
{
  assert [optEq]: x == y || !(x == y);
  assert [optOpen]: x == y;
};
#end

-- `optEq`, a tautology, is decided before the phase, which runs last; `optOpen` reaches it.
/--
info: optEq: ✅ pass
optOpen: 🚨 SMT Encoding Error! SMT encoding: the type (Opt cpString) holds strings of a type with no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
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
  assert [lam]: f(x) == f(x);
  assert [ok]: int.le(0, cpstr.len(x));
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
  assert [other]: true;
  assert [usesH]: h(0);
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
kept as they are (`abstractAt`), and the SMT encoder refuses the assertion. Either way it does not
pass. -/

private def twoOpsPgm : StrataDDM.Program :=
#strata
program Core;
procedure M(s : Sequence (cpString -> int))
{
  assert [twoOps]: Sequence.contains(s, fun y : cpString => 0) == Sequence.contains(s, fun y : cpString => 1);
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
info: twoOps: 🚨 SMT Encoding Error! SMT encoding: the string type cpString has no SMT encoding yet; only SMT-LIB's strings (smtString) are encoded
-/
#guard_msgs in
#eval do
  let early := (Core.corePipelinePhases .quiet).flatMap fun ph =>
    if Strata.Core.phaseName ph == "monomorphizeFunctions" then [ph, Core.passStringsToSmt] else [ph]
  printVerdicts (parse twoOpsPgm) .quiet (some early)

end Strata.Test.StringsToSmtEquality

end
