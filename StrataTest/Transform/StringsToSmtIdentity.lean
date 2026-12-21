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
# `stringsToSmt` is the identity on programs whose strings are SMT-LIB's

The phase, when an order runs it (after `monomorphizeFunctions`, `Strata.Core.withStringsToSmt`),
returns a program with no `cpString`, `u16String`, `u8String` or `u32String` as it is and says
it changed nothing, so the SMT queries are those of the default order, which does not run it. For a representative set of
programs (SMT-LIB strings and regexes, maps, sequences, datatypes, quantifiers with triggers,
loops with invariants, calls with contracts, functions with bodies and axioms, bitvectors, reals,
`cover`), this file checks both:

* the program the phase is given comes back unchanged, with "unchanged" reported;
* the SMT-LIB files the default order with the phase writes are byte for byte those of the
  default order.
-/

namespace Strata.Test.StringsToSmtIdentity

open Strata Lambda Strata.Test.StringsToSmtUtil

/-- Whether `stringsToSmt` returns the program it is given in the default pipeline unchanged, and
    says so. -/
private def unchanged (p : StrataDDM.Program) : Bool :=
  let before := (withPhase).takeWhile (Core.phaseName · != "stringsToSmt")
  match runPhases before (parse p) with
  | .ok q =>
    match Core.StringsToSmt.stringsToSmtProgram q with
    | .ok (changed, q') => !changed && q' == q
    | .error _ => false
  | .error _ => false

/-- The SMT-LIB files `phases` write for `p`, by name, read back. -/
private def queries (p : StrataDDM.Program) (phases : List Core.PipelinePhase) (dir : String) :
    IO (List (String × String)) := do
  let vcDir : System.FilePath := dir
  if ← vcDir.pathExists then IO.FS.removeDirAll vcDir
  IO.FS.createDirAll vcDir
  let vp ← match Strata.Core.validatePipeline phases with
    | .ok vp => pure vp
    | .error e => throw (IO.userError e)
  let opts := { Core.VerifyOptions.quiet with
    skipSolver := true, vcDirectory := vcDir, alwaysGenerateSMT := true }
  let _ ← (Strata.Core.verifyProgram (parse p) opts (pipeline := some vp)).toBaseIO
  let mut out := []
  for e in ← vcDir.readDir do
    if e.fileName.endsWith ".smt2" then
      out := (e.fileName, ← IO.FS.readFile e.path) :: out
  IO.FS.removeDirAll vcDir
  return out.toArray.qsort (fun a b => a.1 < b.1) |>.toList

/-- For `p`: whether the phase leaves it unchanged, and whether the default order with the phase
    writes the same SMT-LIB files, byte for byte, as the default order, which does not run it. -/
private def check (name : String) (p : StrataDDM.Program) : IO Unit := do
  let a ← queries p withPhase s!"_test_vcs_s2s_identity_{name}_with"
  let b ← queries p (Core.corePipelinePhases .quiet) s!"_test_vcs_s2s_identity_{name}_without"
  IO.println s!"{name}: unchanged {unchanged p}, {a.length} queries, identical {a == b}"

private def stringsPgm : StrataDDM.Program :=
#strata
program Core;
function f(s : string) : int;
axiom [fAx]: forall s : string :: { f(s) } int.le(0, f(s));
procedure Strs(x : string, y : string)
spec {
  requires [pre]: str.len(x) == 3;
  ensures [post]: true;
}
{
  var z : string := str.concat(x, y);
  assert [lenSum]: str.len(z) == int.add(3, str.len(y));
  assert [re]: str.in.re(x, re.*(re.range("a", "z"))) ==> str.prefixof("", x);
  assert [code]: int.lt(str.to_code(str.at(x, 0)), 196608);
  assert [idx]: str.indexof(z, y, 0) == int.neg(1) ==> !str.contains(z, y);
  assert [ax]: int.le(0, f(z));
  assert [lt]: str.lt("a", "b") && str.le(x, x);
  assert [wrong]: x == y;
};
#end

private def mapsPgm : StrataDDM.Program :=
#strata
program Core;
procedure Maps(m : Map int string, k : int)
{
  var n : Map int string := m[k := "v"];
  assert [sel]: n[k] == "v";
  assert [other]: n[int.add(k, 1)] == m[int.add(k, 1)];
};
#end

private def datatypePgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt () { None(), Some(val: string) };
procedure D(o : Opt)
{
  assert [tester]: Opt..isSome(o) ==> !Opt..isNone(o);
  assert [someVal]: Opt..val(Some("a")) == "a";
};
#end

private def controlPgm : StrataDDM.Program :=
#strata
program Core;
procedure Inc(x : int, out y : int)
spec {
  requires [nonneg]: int.le(0, x);
  ensures [bigger]: int.lt(x, y);
}
{
  y := int.add(x, 1);
};
procedure Loop(n : int)
spec {
  requires [pos]: int.le(0, n);
}
{
  var i : int := 0;
  var r : int;
  while (int.lt(i, n))
    invariant int.le(i, n)
  {
    i := int.add(i, 1);
  }
  assert [done]: i == n;
  call Inc(i, out r);
  assert [called]: int.lt(n, r);
  if (int.lt(n, 5)) {
    assert [small]: int.lt(i, 5);
  } else {
    cover [big]: int.le(5, i);
  }
};
#end

private def valuesPgm : StrataDDM.Program :=
#strata
program Core;
function double(x : int) : int { int.add(x, x) }
procedure V(r : real, q : Sequence int)
{
  assert [dbl]: double(3) == 6;
  assert [bv]: bv{8}(0) == bv{8}(0);
  assert [seq]: int.le(0, Sequence.length(q));
  assert [quant]: forall i : int :: exists j : int :: int.lt(i, j);
};
#end

/--
info: strings: unchanged true, 8 queries, identical true
maps: unchanged true, 2 queries, identical true
datatype: unchanged true, 3 queries, identical true
control: unchanged true, 8 queries, identical true
values: unchanged true, 4 queries, identical true
-/
#guard_msgs in
#eval do
  check "strings" stringsPgm
  check "maps" mapsPgm
  check "datatype" datatypePgm
  check "control" controlPgm
  check "values" valuesPgm

/-! `onlySmtStrings` reads the annotation of an applied operator as it reads that of an
unapplied one: an operator applied at a `cpString` type is a non-SMT string, whatever its name.
It also reads the type arguments of a call. -/

private def tmI : ExprSourceLoc := ExprSourceLoc.synthesized "test"

/-- `f x` with `f` at the annotation `ty`, `x` an integer. -/
private def appAt (ty : LMonoTy) : Core.Expression.Expr :=
  .app tmI (.op tmI ⟨"f", ()⟩ (some ty)) (.intConst tmI 0)

#guard !Core.exprHasNonSmtStr (appAt (.arrow .int .int))
#guard Core.exprHasNonSmtStr (appAt (.arrow .int (.tcons "cpString" [])))

-- So does a call's type argument: a call of `q` at `cpString` is a non-SMT string.
#guard Core.cmdHasNonSmtStr (.call "q" (some [.forAll [] (.tcons "cpString" [])]) [] .empty)
#guard !Core.cmdHasNonSmtStr (.call "q" (some [.forAll [] .int]) [] .empty)

end Strata.Test.StringsToSmtIdentity

end
