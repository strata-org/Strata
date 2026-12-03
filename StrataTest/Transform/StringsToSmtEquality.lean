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
(`Core.StringsToSmt.eqDecided`); otherwise the equality fails closed under the marker, and so does
`Sequence.contains` on such elements (`cmpUnsafe`) and a `distinct` declaration of such values.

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
  assert [lamNe]: !(StringsToSmt.FailClosed($__lam_0 == $__lam_1));
  assert [lamEq]: StringsToSmt.FailClosed($__lam_0 == $__lam_1);
  assert [lamNeDirect]: !(StringsToSmt.FailClosed($__lam_2 == $__lam_3));
};


-- Errors encountered during conversion:
Unsupported construct in handleZeroaryOps: unknown operation, rendering as generic call: $__lam_0
Context: Global scope:
Scope 1:
Scope 2:
Unsupported construct in handleZeroaryOps: unknown operation, rendering as generic call: $__lam_1
Context: Global scope:
  freeVars: [$__lam_0]
Scope 1:
Scope 2:
Unsupported construct in handleUnaryOps: unknown operation, rendering as generic call: StringsToSmt.FailClosed
Context: Global scope:
  freeVars: [$__lam_0, $__lam_1]
Scope 1:
Scope 2:
Unsupported construct in handleZeroaryOps: unknown operation, rendering as generic call: $__lam_2
Context: Global scope:
  freeVars: [$__lam_0, $__lam_1, StringsToSmt.FailClosed]
Scope 1:
Scope 2:
Unsupported construct in handleZeroaryOps: unknown operation, rendering as generic call: $__lam_3
Context: Global scope:
  freeVars: [$__lam_0, $__lam_1, StringsToSmt.FailClosed, $__lam_2]
Scope 1:
Scope 2:
-/
#guard_msgs in
#eval showTranslatedProc lamPgm "L"

/--
info: lamNe: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
lamEq: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
lamNeDirect: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
-/
#guard_msgs in
#eval run lamPgm

/-! ## Function variables over `cpString`

The assumption makes `f` and `g` equal on every `cpString`, so `havocEq` holds and `havocNe`
does not. The encoded assumption constrains them on the pairs only. -/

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
  assert [havocNe]: !(StringsToSmt.FailClosed(f@2 == g@3));
  assert [havocEq]: StringsToSmt.FailClosed(f@2 == g@3);
  assert [pointwise]: f@2("\0𐁡") == g@3("\0𐁡");
};


-- Errors encountered during conversion:
Unsupported construct in handleUnaryOps: unknown operation, rendering as generic call: StringsToSmt.FailClosed
Context: Global scope:
Scope 1:
Scope 2:
  boundVars: [f@2, g@3]
-/
#guard_msgs in
#eval showTranslatedProc havocPgm "H"

/--
info: havocNe: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
havocEq: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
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
info: fnNe: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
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

At `cpString -> bool` elements it fails closed in the phase, which reads the monomorphized
`Sequence.contains` as the operation; at `cpString` it is translated, with the monomorphized
function itself, and passes. `containsFn` is a tautology, which contextual rewriting decides
before the encoder meets the marker; `containsFnOpen` reaches it and fails closed. -/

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
  assert [containsFnOpen]: StringsToSmt.FailClosed(Sequence.contains(s@4, f@5));
  assert [containsCp]: Sequence.contains(Sequence.build(t@6, "\0𐁡"), "\0𐁡");
};


-- Errors encountered during conversion:
Unsupported construct in handleUnaryOps: unknown operation, rendering as generic call: StringsToSmt.FailClosed
Context: Global scope:
Scope 1:
Scope 2:
  boundVars: [s@4, f@5, t@6]
-/
#guard_msgs in
#eval showTranslatedProc seqPgm "Q"

/--
info: containsFn: ✅ pass
containsFnOpen: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
containsCp: ✅ pass
-/
#guard_msgs in
#eval run seqPgm

/-! ## `distinct` states disequalities -/

-- At `cpString -> int` the declaration fails closed: it is an assumption of every obligation,
-- each of which is reported with an encoding error.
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
info: afterFs: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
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

/-! ## A lambda whose body fails closed

The whole lambda goes under the marker, at its source type, so lambda lifting does not meet a
body it cannot type: the run goes on and each obligation that holds the marker fails closed. In
`wp` that includes `ok`, whose formula holds the definition of `f` as an assumption; in `usp`,
where it does not, `ok` passes. `lam` is `f(x) == f(x)`, which symbolic evaluation and, in `wp`,
contextual rewriting decide before the encoder. -/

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


/-! A lambda nested in a term that fails closed, capturing the outer binder: the marker stands
alone, so lambda lifting does not meet the inner lambda, and the other obligation is decided. -/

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
usesH: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
-/
#guard_msgs in
#eval run lamNestedPgm


/-! ## Phases placed after the phase are moved before it

Two different operations the phase cannot translate, on the same argument, compared equal: the
assertion does not hold. An order that runs `simplify` and `equalitySimplification` after
`stringsToSmt` is repaired, the phase moved last, so that no phase reads its markers. That
order is then refused, since `simplify`, run after `betaReduce` and `lambdaLift`, does not keep
`noBetaRedexes` and `noLambdas`, which the back end requires: a configuration refused, with the
phase or without it. The order with the phase right after `monomorphizeFunctions`, which
`simplify` and the rest of the default order follow, is repaired into the default order with the
phase last, and runs: the assertion fails closed. Either way it does not pass. -/

private def twoMarkersPgm : StrataDDM.Program :=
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
  printVerdicts (parse twoMarkersPgm) .quiet (some (early ++ [Core.passSimplify, Core.passEqualitySimplification]))

/--
info: twoOps: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
-/
#guard_msgs in
#eval do
  let early := (Core.corePipelinePhases .quiet).flatMap fun ph =>
    if Strata.Core.phaseName ph == "monomorphizeFunctions" then [ph, Core.passStringsToSmt] else [ph]
  printVerdicts (parse twoMarkersPgm) .quiet (some early)

end Strata.Test.StringsToSmtEquality

end
