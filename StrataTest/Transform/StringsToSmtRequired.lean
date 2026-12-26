/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Cli.CoreCommands
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Transform.StringsToSmtTestUtil

meta section

/-!
# `stringsToSmt` runs last in every default order, and what it requires

Every default order ends with the phase. When an obligation may read a declaration the phase
cannot translate, the run fails with one error naming it; a declaration no obligation reads is
dropped. `Strata.Core.withStringsToSmt` puts the phase
last, right before the back end, where the order validates; an order with a phase after it is
repaired, with a warning, by moving it last. From the other facts the phase requires, the phase
alone is refused, and the
diagnostic names the missing one.
-/

namespace Strata.Test.StringsToSmtRequired

open Strata Lambda Strata.Test.StringsToSmtUtil

private def names (ps : List Core.PipelinePhase) : List String := ps.map Strata.Core.phaseName

private def dflt : List Core.PipelinePhase := Core.corePipelinePhases .quiet

/-! ## On by default, last

Every order derived from the default one runs the phase last: `wp` (the default), symbolic
evaluation, symbolic execution, `usp` and `uwp`. -/

#guard [Core.VerifyOptions.quiet, { Core.VerifyOptions.quiet with vcgen := .symbolic },
    { Core.VerifyOptions.quiet with vcgen := .symexec .never },
    { Core.VerifyOptions.quiet with vcgen := .usp },
    { Core.VerifyOptions.quiet with vcgen := .uwp }].all fun o =>
  (names (Core.corePipelinePhases o)).getLast? == some "stringsToSmt"

/-! `withStringsToSmt` puts it last, and each order derived from the default one, with it,
validates as given. -/

/-- `ps` with the phase (`withStringsToSmt`), which has `monomorphizeFunctions` here. -/
private def ins (ps : List Core.PipelinePhase) : List Core.PipelinePhase :=
  match Strata.Core.withStringsToSmt ps with
  | .ok ps' => ps'
  | .error e => panic! e

private def dflt' : List Core.PipelinePhase := ins dflt

/--
info: [true, true, true, true, true]
-/
#guard_msgs in
#eval IO.println ([Core.VerifyOptions.quiet, { Core.VerifyOptions.quiet with vcgen := .symbolic },
    { Core.VerifyOptions.quiet with vcgen := .symexec .never },
    { Core.VerifyOptions.quiet with vcgen := .usp },
    { Core.VerifyOptions.quiet with vcgen := .uwp }].map fun o =>
  let ps := ins (Core.corePipelinePhases o)
  match Strata.Core.validatePipeline ps with
  | .ok vp => names vp.phases == names ps && (names vp.phases).getLast? == some "stringsToSmt"
  | .error _ => false)

/-! An order with phases after `stringsToSmt` is repaired: the phase is moved last, with a
warning, and the repaired order validates. -/

/--
info: Warning: moved phase `stringsToSmt` to the end of the order, after `separateVarNames`: it runs right before the verification back end, so that no phase rewrites the SMT-LIB strings it writes.
true
-/
#guard_msgs in
#eval do
  let early := dflt.flatMap fun ph =>
    if Strata.Core.phaseName ph == "monomorphizeFunctions" then [ph, Core.passStringsToSmt] else [ph]
  match Strata.Core.validatePipelineRepairing early with
  | .ok (vp, ws) =>
    ws.forM IO.println
    IO.println (names vp.phases == names dflt' )
  | .error e => IO.println e

/-! A list of phases without `monomorphizeFunctions` is refused. -/

/-- info: withStringsToSmt: the phases have no monomorphizeFunctions, whose facts stringsToSmt requires -/
#guard_msgs in
#eval IO.println (match Strata.Core.withStringsToSmt (dflt.filter
    (Strata.Core.phaseName · != "monomorphizeFunctions")) with
  | .ok _ => "inserted"
  | .error e => e)

/-! ## What the phase requires

`typesWellKindedAtDeclared` and `triggerOpsInTriggers`, which `typeCheck` establishes,
`opsCoreOrMonotyped`, which `monomorphizeFunctions` establishes, and `noCFGBodies`, which every VC
generator establishes before it. -/

private def smtReqsBut (f : Core.ProgramFact) : Core.ProgramFactSet :=
  Core.ProgramFactSet.ofList ([.noCFGBodies, .noPolymorphicFunctions, .typeAnnotated,
    .closedFunctionBodies, .groundFunctionBodies, .typesWellKindedAtDeclared, .opsCoreOrMonotyped,
    .triggerOpsInTriggers].filter (· != f))

/-- info: rejected: phase #1 `stringsToSmt` requires `opsCoreOrMonotyped` but preceding phases only guarantee `noCFGBodies, noPolymorphicFunctions, typeAnnotated, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers` -/
#guard_msgs in
#eval IO.println (match Strata.Core.validatePipelineFrom (smtReqsBut .opsCoreOrMonotyped)
    [Strata.Core.passStringsToSmt] with
  | .ok _ => "accepted" | .error e => s!"rejected: {e}")

/-- info: rejected: phase #1 `stringsToSmt` requires `typesWellKindedAtDeclared` but preceding phases only guarantee `noCFGBodies, noPolymorphicFunctions, typeAnnotated, closedFunctionBodies, groundFunctionBodies, opsCoreOrMonotyped, triggerOpsInTriggers` -/
#guard_msgs in
#eval IO.println (match Strata.Core.validatePipelineFrom (smtReqsBut .typesWellKindedAtDeclared)
    [Strata.Core.passStringsToSmt] with
  | .ok _ => "accepted" | .error e => s!"rejected: {e}")

/-- info: rejected: phase #1 `stringsToSmt` requires `triggerOpsInTriggers` but preceding phases only guarantee `noCFGBodies, noPolymorphicFunctions, typeAnnotated, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, opsCoreOrMonotyped` -/
#guard_msgs in
#eval IO.println (match Strata.Core.validatePipelineFrom (smtReqsBut .triggerOpsInTriggers)
    [Strata.Core.passStringsToSmt] with
  | .ok _ => "accepted" | .error e => s!"rejected: {e}")

/-- info: rejected: phase #1 `stringsToSmt` requires `noCFGBodies` but preceding phases only guarantee `noPolymorphicFunctions, typeAnnotated, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers` -/
#guard_msgs in
#eval IO.println (match Strata.Core.validatePipelineFrom (smtReqsBut .noCFGBodies)
    [Strata.Core.passStringsToSmt] with
  | .ok _ => "accepted" | .error e => s!"rejected: {e}")

/-! ## Verdicts

The default order gives a `cpString` obligation an encoding error, as before the phase existed;
with the phase it gets a verdict. On a program whose strings are all `smtString`s, both orders
give the same verdicts. -/

private def cpPgm : StrataDDM.Program :=
#strata
program Core;
procedure C(s : cpString)
{
  check [nonneg]: int.le(0, cpstr.len(s));
};
#end

private def smtStringsPgm : StrataDDM.Program :=
#strata
program Core;
procedure S(x : string, y : string)
spec {
  requires [pre]: str.len(x) == 2;
}
{
  var z : string := str.concat(x, y);
  check [len]: str.len(z) == int.add(2, str.len(y));
  check [prefix]: str.prefixof(x, z);
  check [wrong]: x == y;
};
#end

/--
info: nonneg: ✅ pass
nonneg: ✅ pass
len: ✅ pass
prefix: ✅ pass
wrong: ❌ fail
len: ✅ pass
prefix: ✅ pass
wrong: ❌ fail
-/
#guard_msgs in
#eval do
  for p in [cpPgm, smtStringsPgm] do
    (← verdictLines (parse p) (phases := some dflt)).forM IO.println
    (← verdictLines (parse p) (phases := some dflt')).forM
      IO.println

/-! ## Counterexamples

On a program with only SMT-LIB strings the phase returns its input, and a counterexample lifts
through it: under `--cel-mode gating` the failure of `smtStringsPgm` stays a failure. On a
program it rewrote, its link lifts nothing from a unit it rewrote (`Core.stringsToSmtCexLink`:
the model's store holds SMT-LIB strings, which it does not decode), so under `--cel-mode gating`
a failure there reads unknown, never a failure no source run confirmed; without gating it is
reported as the solver found it. -/

private def cpWrongPgm : StrataDDM.Program :=
#strata
program Core;
procedure W(s : cpString)
{
  check [cpWrong]: cpstr.len(s) == 3;
};
#end

/--
info: wrong: ❌ fail
cpWrong: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval do
  let gating := { Core.VerifyOptions.quiet with celMode := .gating }
  ((← verdictLines (parse smtStringsPgm) gating).filter fun (l : String) => l.startsWith "wrong").forM IO.println
  (← verdictLines (parse cpWrongPgm) gating).forM IO.println

/--
info: cpWrong: ❌ fail
-/
#guard_msgs in
#eval do (← verdictLines (parse cpWrongPgm)).forM IO.println

/-! A procedure with no non-SMT string, in a program the phase rewrote, is kept as it is, so its
unit is unchanged and its counterexamples lift as on a program with only SMT-LIB strings: under
`--cel-mode gating` the failure of `Q`, beside an unused `cpString` function, is confirmed. In
`S`, the counterexample the solver finds exists only in the encoding (an odd-length SMT-LIB
string, whose length reads 0 and which is not the encoding of `cp""`), so it is not confirmed:
`spurious` reads unknown, with gating and without. -/

private def unusedCpPgm : StrataDDM.Program :=
#strata
program Core;
function lib(x : cpString) : bool;
function g(n : int) : cpString;
procedure Q(y : int)
{
  check [Qfail]: y == 1;
  check [Qpass]: y == y;
};
procedure S()
{
  check [spurious]: cpstr.len(g(0)) == 0 ==> g(0) == cp"";
};
#end

/--
info: Qfail: ❌ fail
Qpass: ✅ pass
spurious: ❓ unknown (counterexample not confirmed)
Qfail: ❌ fail
Qpass: ✅ pass
spurious: ❓ unknown
-/
#guard_msgs in
#eval do
  (← verdictLines (parse unusedCpPgm) { Core.VerifyOptions.quiet with celMode := .gating }).forM
    IO.println
  (← verdictLines (parse unusedCpPgm)).forM IO.println

/-! An unchanged procedure reads `g`, bodiless, from the model, and an axiom ties `g` to a
`cpString` value the encoding can make one the source does not allow: an odd-length SMT-LIB
string, whose length reads 0 and which is not the encoding of `cp""`. In the source `g(0)` is 0,
so `gZero` holds; the solver can refute it in the encoding. The axiom reaches the unconstrained
result of `mk`, so the phase flags every check possibly unconstrained and keeps no procedure as
it is, and `gZero` is not confirmed. -/

private def axiomCpPgm : StrataDDM.Program :=
#strata
program Core;
function mk(n : int) : cpString;
function g(n : int) : int;
axiom [lenZero]: cpstr.len(mk(0)) == 0;
axiom [isEmpty]: mk(0) == cp"" ==> g(0) == 0;
axiom [notEmpty]: !(mk(0) == cp"") ==> g(0) == 1;
procedure Q()
{
  check [gZero]: g(0) == 0;
};
#end

/--
info: gZero: ❓ unknown (counterexample not confirmed)
gZero: ❓ unknown
-/
#guard_msgs in
#eval do
  (← verdictLines (parse axiomCpPgm) { Core.VerifyOptions.quiet with celMode := .gating }).forM
    IO.println
  (← verdictLines (parse axiomCpPgm)).forM IO.println

/-! An axiom reaching a value the range constraints do not (here a result of the uninterpreted
`mk`) is in every obligation's query, so it makes every counterexample of the program possibly
spurious, an int-only one included: `Rfail` is unknown. It must be: in `vacuousPgm` the axiom
holds of no `cpString` (a string of length `0` other than the empty one), so the source program
has no model and `Vfail` holds vacuously, while the target can satisfy the axiom with a value of
`mk(0)` outside the encodings and refute `Vfail`, a counterexample a source replay of `V`, which
does not read the axioms, would confirm. -/

private def unconstrainedAxPgm : StrataDDM.Program :=
#strata
program Core;
function mk(x : int) : cpString;
axiom [mkAx]: cpstr.len(mk(0)) == 1;
procedure R(y : int)
{
  check [Rfail]: y == 2;
};
#end

private def vacuousPgm : StrataDDM.Program :=
#strata
program Core;
function mk(x : int) : cpString;
axiom [vac]: cpstr.len(mk(0)) == 0 && !(mk(0) == cp"");
procedure V(y : int)
{
  check [Vfail]: y == 2;
};
#end

/--
info: Rfail: ❓ unknown
Vfail: ❓ unknown
-/
#guard_msgs in
#eval do
  (← verdictLines (parse unconstrainedAxPgm)).forM IO.println
  (← verdictLines (parse vacuousPgm)).forM IO.println

/-! ## A kept declaration over a translated function

The datatype `Named` has a field `cpString -> int`, at which equality is not decided on the
encodings, so the phase keeps it and the axiom over it as they are, while it translates `g` and the procedure. The kept axiom refers to `g` at its source type,
`cpString -> int`, and the translated goal to `g` at `string -> int`: were the two read as one
symbol, the axiom could make the goal's facts inconsistent and the goal pass vacuously. The
phase fails the run on a program with a declaration it keeps as it is, so no obligation is
decided. `vac` fails in the source (the axiom makes `g` zero on every name, so on `s`): it must
not pass. -/

private def keptOverTranslatedPgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString, h: cpString -> int) };
function g (s : cpString) : int;
axiom [kept]: forall n : Named :: g(Named..name(n)) == 0;
procedure P(s : cpString)
{
  check [vac]: g(s) == 7;
};
#end

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Named; kept
-/
#guard_msgs in
#eval do (← verdictLines (parse keptOverTranslatedPgm)).forM IO.println

/-! ## Triggers

A trigger over a carrier string is kept when its translation keeps its terms' shape, and dropped
otherwise: `cpstr.len(s)` becomes arithmetic over `str.len`, which is not a pattern, and a term the
phase cannot translate exactly is read through an uninterpreted function, which is no term of the
source trigger. Without a trigger the solver chooses its own, and both obligations pass. -/

private def lenTriggerPgm : StrataDDM.Program :=
#strata
program Core;
function f (n : int) : bool;
axiom [ax]: forall s : cpString :: { f(cpstr.len(s)) } f(cpstr.len(s));
procedure T(x : cpString)
{
  check [useAx]: f(cpstr.len(x));
};
#end

private def absTriggerPgm : StrataDDM.Program :=
#strata
program Core;
function h (s : cpString) : bool;
axiom [ax]: forall s : cpString :: { cpstr.to_int(s) } h(s);
procedure T(x : cpString)
{
  check [useH]: h(x);
  check [unrelated]: int.le(0, cpstr.len(x));
};
#end

/--
info: useAx: ✅ pass
useH: ✅ pass
unrelated: ✅ pass
-/
#guard_msgs in
#eval do
  for p in [lenTriggerPgm, absTriggerPgm] do
    (← verdictLines (parse p)).forM IO.println

/-! A dropped trigger may read a variable the assertion's body does not: here `x`, declared and
not set. The phase requires `noCFGBodies`, so the body is structured: `x` is an `init` (of an
arbitrary value) before the assertion, so `x` is defined where the assertion's condition is
evaluated, in the source as in the target. The checks pin that the body starts with that `init`,
that the program reaching the phase has no CFG body, and that the assertion passes. -/

private def unsetTriggerPgm : StrataDDM.Program :=
#strata
program Core;
function f (n : int, m : int) : bool;
procedure T()
{
  var x : int;
  check [trig]: forall s : cpString :: { f(x, cpstr.len(s)) } true;
};
#end

/--
info: trig: ✅ pass
-/
#guard_msgs in
#eval do (← verdictLines (parse unsetTriggerPgm)).forM IO.println

#guard match (parse unsetTriggerPgm).findProcByString? "T" with
  | some q => q.body.allStatements fun (ss : Core.Statements) =>
    match ss with
    | .cmd (.cmd (.init x _ _ _)) :: _ => x.name == "x"
    | _ => false
  | none => false

/-- Whether the phases of `ps` before `stringsToSmt` leave `p` with no CFG body. -/
private def structuredAtPhase (ps : List Core.PipelinePhase) (p : StrataDDM.Program) : Bool :=
  match runUpTo ps "separateVarNames" (parse p) with
  | .ok q => q.allStructured
  | .error _ => false

#guard structuredAtPhase withPhase unsetTriggerPgm

/-! Under `--vcgen symexec` the early `noCFGBodies` check is skipped, and `symExec` consumes the
CFG bodies, so the program reaching the phase has none, and a strings program with a CFG body is
not refused. -/

private def symexecOpts : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with vcgen := .symexec .default }

private def cfgStrPgm : StrataDDM.Program :=
#strata
program Core;
procedure P(s : cpString)
cfg entry {
  entry: {
    check [cfgLen]: int.le(0, cpstr.len(s));
    return;
  }
};
#end

#guard !(parse cfgStrPgm).allStructured
#guard structuredAtPhase (withPhase symexecOpts) cfgStrPgm

/--
info: cfgLen: ✅ pass
-/
#guard_msgs in
#eval do (← verdictLines (parse cfgStrPgm) symexecOpts).forM IO.println

/-! A trigger over a copy `monomorphizeFunctions` made (`Sequence.contains` at `cpString`) is
kept: the copy keeps its name in the translation, so the translated trigger applies only
operators the source trigger applies. -/

private def copyTriggerPgm : StrataDDM.Program :=
#strata
program Core;
procedure T(s : Sequence cpString)
{
  assume [all]: forall t : cpString :: { Sequence.contains(s, t) } Sequence.contains(s, t);
  check [trig]: Sequence.contains(s, cp"a");
};
#end

/--
info: program Core;

function |StringsToSmt.In.I#Sequence#1#cpString| (x : Sequence smtString) : bool {
  forall i : int :: int.le(0, i) && int.lt(i, Sequence.length(x)) ==> str.in.re(Sequence.select(x, i), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(Sequence.select(x, i)), 2) == 0
}
procedure T ()
{
  assume [stringsToSmt_range_s@0_0]: |StringsToSmt.In.I#Sequence#1#cpString|(s@0);
  assume [all]: forall t : smtString ::  { Sequence.contains(s@0, t) }
    str.in.re(t, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(t), 2) == 0 ==> Sequence.contains(s@0, t);
  check [trig]: Sequence.contains(s@0, "\0𐁡");
};
-/
#guard_msgs in
#eval showTranslatedProc copyTriggerPgm "T"

/-! ## Counterexamples are validated per procedure

An obligation whose query applies an uninterpreted function returning a `cpString` gets its
counterexamples validated (they may give that result a value outside the encodings). One that
does not keeps its definite failure: an obligation of an int-only procedure, one in the same
procedure as such an application (an earlier `assert` is not assumed), and one in a program
whose functions have a parameter of a type holding a `cpString` (its values are the
arguments). -/

private def flagPgm : StrataDDM.Program :=
#strata
program Core;
function f (i : int) : cpString;
procedure IntOnly(n : int)
{
  check [intFail]: n == 1;
};
procedure UsesF()
{
  check [usesF]: cpstr.len(f(0)) == 3;
};
procedure Same(n : int)
{
  check [usesF2]: int.le(0, cpstr.len(f(0)));
  check [intFailSame]: n == 1;
};
function g (s : Sequence cpString) : int { Sequence.length(s) }
procedure IntOnlyG(n : int)
{
  check [intFailG]: n == 1;
};
#end

/--
info: intFail: ❌ fail
usesF: ❓ unknown
usesF2: ✅ pass
intFailSame: ❌ fail
intFailG: ❌ fail
-/
#guard_msgs in
#eval do (← verdictLines (parse flagPgm)).forM IO.println

/-! The same per obligation under symbolic evaluation, where common-subexpression elimination
hoists `f(0)` into an `init` above every obligation, and under `uwp`, where each obligation's
definitions sit in its own branch of a nondeterministic choice: a definition marks only the
obligations that read its variable, and a branch's path does not continue into the statements
after the choice. -/

private def flagModesPgm : StrataDDM.Program :=
#strata
program Core;
function f (i : int) : cpString;
procedure IntOnly(n : int)
{
  check [intFail]: n == 1;
};
procedure Same(n : int)
{
  check [usesF2]: int.le(0, cpstr.len(f(0)));
  check [intFailSame]: n == 1;
};
procedure AssertVac(n : int)
{
  check [vacA]: int.ge(cpstr.to_code(cpstr.at(f(0), 0)), 1114112);
  check [vacB]: n == 1;
};
procedure SeqParam(s : Sequence cpString, n : int)
{
  check [intFailSeq]: n == 1;
};
#end

/--
info: intFail: ❌ fail
usesF2: ✅ pass
intFailSame: ❌ fail
vacA: ❓ unknown
vacB: ❌ fail
intFailSeq: ❌ fail
intFail: ❌ fail
usesF2: ✅ pass
intFailSame: ❌ fail
vacA: ❓ unknown
vacB: ❌ fail
intFailSeq: ❌ fail
-/
#guard_msgs in
#eval do
  for v in [Core.VCGenMode.symbolic, .uwp] do
    (← verdictLines (parse flagModesPgm) { Core.VerifyOptions.quiet with vcgen := v }
      (phases := some (withPhase { Core.VerifyOptions.quiet with vcgen := v }))).forM IO.println

/-! A term the phase cannot translate, holding a lambda, is read through an uninterpreted function
of its variables, so the inner lambda is gone from the output, which the phase leaves after
`lambdaLift`: `usesH` is unknown and `other` passes. -/

private def lamHPgm : StrataDDM.Program :=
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
#eval do (← verdictLines (parse lamHPgm)).forM IO.println

/-! `Map.sepImp` quantifies over every heap that splits off from its heap, so at a type holding a
`cpString` the phase does not translate it: the translated quantification would range over maps
whose cells are not encodings, and no first-order function can read it, as its predicates are of
a function type, so it is kept as it is and the run of `sepPgm` fails. `Map.sepConj` at
`Map int cpString` is translated, since its value type is `eqSafe` and a split of an encoded heap
has encoded cells, and the heap is constrained by the membership predicate of
`Map int cpString` (each cell an encoding): `sepFact` passes (`sepConjPgm`). A predicate over
such heaps written
as a lambda is a function of a type holding a `cpString` inside, which the phase reads through an
uninterpreted function of the heap, so a counterexample to `sepWrong` may be one no source run
has, and it reads unknown rather than fail. When `sep` gets a verdict, `Map.sepImp` at carrier
types needs its own argument. -/

private def sepPgm : StrataDDM.Program :=
#strata
program Core;
procedure S(h : Map int cpString, p : Map int cpString -> bool, q : Map int cpString -> bool)
{
  check [sep]: Map.sepImp(h, p, q, cp"");
  check [plain]: int.le(0, 1);
};
procedure C(h : Map int cpString)
{
  assume [conj]: Map.sepConj(h, fun m : Map int cpString => m[0] == cp"a",
    fun m : Map int cpString => true, cp"");
  check [sepFact]: h[0] == cp"a";
  check [sepWrong]: h[0] == cp"b";
};
#end

/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: S
-/
#guard_msgs in
#eval do (← verdictLines (parse sepPgm)).forM IO.println

private def sepConjPgm : StrataDDM.Program :=
#strata
program Core;
procedure C(h : Map int cpString)
{
  assume [conj]: Map.sepConj(h, fun m : Map int cpString => m[0] == cp"a",
    fun m : Map int cpString => true, cp"");
  check [sepFact]: h[0] == cp"a";
  check [sepWrong]: h[0] == cp"b";
};
#end

/--
info: sepFact: ✅ pass
sepWrong: ❓ unknown
-/
#guard_msgs in
#eval do (← verdictLines (parse sepConjPgm)).forM IO.println

/-! `Map.split` and `Map.sepConj` compare each cell of a heap with the default, an equality at the
heap's value type, and a target heap has cells at keys that encode no source key. They are
translated only at an `eqSafe` heap type, keys and values: at `Map int (cpString -> int)` the
cell equality is not decided on the encodings (two encodings of the same function can differ off
the image), so the phase reads both through uninterpreted functions; at `Map cpString int` the
keys hold a non-SMT string, which `trExpr` refuses with no program context (in a program, the
keys' constraint reads such a map's equality on the encoded keys, `mapKeyEqTy?`). The
surface syntax always applies them, so these cases are built as Core expressions: the operator is
read off its own annotation, so applied to fewer arguments or passed as a value, it is a value of
a function type, kept as it is, and with no annotation at all it is refused; at
`Map int cpString` it is kept. -/

private def fnHeapTy : LMonoTy := .tcons "Map" [.int, .arrow (.tcons "cpString" []) .int]
private def cpHeapTy : LMonoTy := .tcons "Map" [.int, .tcons "cpString" []]
private def cpKeyHeapTy : LMonoTy := .tcons "Map" [.tcons "cpString" [], .int]

/-- The type of `Map.split` on heaps of type `h`, with default of type `v`. -/
private def splitTy (h v : LMonoTy) : LMonoTy := .arrow h (.arrow h (.arrow h (.arrow v .bool)))

/-- The type of `Map.sepConj` on heaps of type `h`, with default of type `v`. -/
private def sepConjTy (h v : LMonoTy) : LMonoTy :=
  .arrow h (.arrow (.arrow h .bool) (.arrow (.arrow h .bool) (.arrow v .bool)))

private def opE (name : String) (ty : Option LMonoTy) : Core.Expression.Expr :=
  .op default ⟨name, ()⟩ ty

/-- Whether translating `e` reads some part of it through an uninterpreted function. -/
private def abstracted (e : Core.Expression.Expr) : Bool :=
  Core.StringsToSmt.abstracts { root := Core.StringsToSmt.genRootBase } e

/-- Whether translating `e` gives `e` itself. -/
private def keptAsIs (e : Core.Expression.Expr) : Bool :=
  match Core.StringsToSmt.trExpr { root := Core.StringsToSmt.genRootBase } e with
  | .ok e' => e' == e
  | .error _ => false

-- Unapplied, at a value type that is not `eqSafe`: a value of a function type, which no
-- first-order function reads, so kept as it is, and a run over it fails.
#guard keptAsIs
  (opE "Map.sepConj" (some (sepConjTy fnHeapTy (.arrow (.tcons "cpString" []) .int))))
#guard keptAsIs
  (opE "Map.split" (some (splitTy fnHeapTy (.arrow (.tcons "cpString" []) .int))))
-- Passed as a value, the argument of a function `g`: the argument is kept as it is too.
#guard
  let sepConj := opE "Map.sepConj" (some (sepConjTy fnHeapTy (.arrow (.tcons "cpString" []) .int)))
  match Core.StringsToSmt.trExpr { root := Core.StringsToSmt.genRootBase }
    (.app default (opE "g" (some (.arrow (sepConjTy fnHeapTy (.arrow (.tcons "cpString" []) .int))
      .bool))) sepConj) with
  | .ok (.app _ _ a) => a == sepConj
  | _ => false
/-- Whether the phase refuses to translate `e`. -/
private def refused (e : Core.Expression.Expr) : Bool :=
  match Core.StringsToSmt.trExpr { root := Core.StringsToSmt.genRootBase } e with
  | .ok _ => false
  | .error _ => true

-- With no annotation: refused, as no signature can be given to a function to read it through.
#guard refused (opE "Map.sepConj" none)
#guard refused (opE "Map.split" none)

-- At a heap type whose keys hold a `cpString`, with no program context: refused.
#guard refused (opE "Map.sepConj" (some (sepConjTy cpKeyHeapTy .int)))
#guard refused (opE "Map.split" (some (splitTy cpKeyHeapTy .int)))
-- At an `eqSafe` heap type: translated.
#guard !abstracted (opE "Map.sepConj" (some (sepConjTy cpHeapTy (.tcons "cpString" []))))
#guard !abstracted (opE "Map.split" (some (splitTy cpHeapTy (.tcons "cpString" []))))

end Strata.Test.StringsToSmtRequired
