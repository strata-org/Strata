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
# `stringsToSmt` keeps the instances of a polymorphic function apart

`stringsToSmt` writes `cpString` and `smtString` as one target type, so two instances of a
polymorphic function at those source types have one signature in the target. A model of the
source may read them differently. These tests check that the phase never makes them one
function:

* a trigger operator outside a trigger (`TriggerGroup.addTrigger` at `cpString` and at
  `smtString`, compared on arguments with one encoding, built through the Core API, as the
  parser writes these operators only in triggers): the expression has no translation, so the
  obligation is kept as it is and the run fails, naming its procedure;
* the control: the same comparison on arguments with two encodings;
* two copies `monomorphizeFunctions` made of `Sequence.select!`, at `Sequence cpString` and at
  `Sequence smtString`, stay two functions of the target, in the program and in the factory;
* a sequence literal that symbolic evaluation folds is read through the copies at its source
  instance, so obligations relating it to the program's own copies still pass.
-/

namespace Strata.Test.StringsToSmtInstances

open Strata Lambda Strata.Test.StringsToSmtUtil

/-! ## A trigger operator outside a trigger -/

private abbrev E := Core.Expression.Expr

private def tg : LMonoTy := .tcons "TriggerGroup" []

/-- `TriggerGroup.addTrigger(x, TriggerGroup.empty)`, at the argument type `t`. -/
private def addT (m : Core.ExpressionMetadata) (t : LMonoTy) (x : E) : E :=
  .app m (.app m (.op m ⟨"TriggerGroup.addTrigger", ()⟩ (some (.arrow t (.arrow tg tg)))) x)
    (.op m ⟨"TriggerGroup.empty", ()⟩ (some tg))

private def trigBase : StrataDDM.Program :=
#strata
program Core;
procedure T()
{
  check [trig]: cp"a" == cp"b";
};
#end

/-- `cp"a" == cp"b"` written as `addTrigger@cpString(cp"a", empty) == addTrigger@smtString(s,
    empty)`, where `s` is the encoding of `cp"a"` (`enc`) or of `cp"b"`. With `enc`, the
    phase would make both sides one term if it made the two instances one function. -/
private def swap (enc : Bool) : E → E
  | .eq m (.const mc (.strConst .codePoints x)) (.const _ (.strConst .codePoints y)) =>
      .eq m (addT m (.tcons "cpString" []) (.const mc (.strConst .codePoints x)))
        (addT m .string (.const mc (.strConst .smt (if enc then x.toSmtEnc else y.toSmtEnc))))
  | e => e

private def trigPgm (enc : Bool) : Core.Program :=
  let p := parse trigBase
  { p with decls := p.decls.map fun
      | .proc q md => .proc { q with body := match q.body with
          | .structured ss o => .structured (Core.Statements.mapExprs (swap enc) ss) o
          | b => b } md
      | d => d }

private def wpOpts : Core.VerifyOptions := { Core.VerifyOptions.quiet with vcgen := .wp }
private def symOpts : Core.VerifyOptions := { Core.VerifyOptions.quiet with vcgen := .symbolic }
private def symexecOpts : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with vcgen := .symexec default }

/-- The verdicts of `p` under `wp`, symbolic evaluation and symbolic execution. -/
private def allVerdicts (p : Core.Program) : IO Unit :=
  for o in [wpOpts, symOpts, symexecOpts] do
    for l in ← verdictLines p o do IO.println s!"{o.vcgen.flagName}: {l}"

/-- Does some expression of `p` apply `TriggerGroup.addTrigger`? -/
private def hasAddTrigger (p : Core.Program) : Bool :=
  !p.allExprs fun e => (LExpr.getOps e).all (·.name != "TriggerGroup.addTrigger")

-- `swap` rewrote the assertion of both programs: the verdicts below are those of the
-- comparison of the two `addTrigger` instances, not of `cp"a" == cp"b"`.
#guard !hasAddTrigger (parse trigBase) && hasAddTrigger (trigPgm true) &&
  hasAddTrigger (trigPgm false)

-- The assertion is kept as it is, its `cpString` with it, so the run fails.
/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: T
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: T
symexec: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: T
-/
#guard_msgs in
#eval allVerdicts (trigPgm true)

-- The control: the second argument is the encoding of `cp"b"`. The assertion is kept as well,
-- and the run fails.
/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: T
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: T
symexec: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: T
-/
#guard_msgs in
#eval allVerdicts (trigPgm false)

/-! ## Two copies of `Sequence.select!` stay two functions -/

private def copiesPgm : StrataDDM.Program :=
#strata
program Core;
procedure Copies(s : Sequence cpString, t : Sequence smtString)
{
  assume [cp]: Sequence.select!(s, 0) == cp"a";
  assume [smt]: Sequence.select!(t, 0) == "b";
  check [len]: Sequence.length(s) == Sequence.length(t);
};
#end

/-- The names and annotations of the copies of `Sequence` operations the program after
    `stringsToSmt` applies, and the copies in the factory it leaves, with their signatures. -/
private def showCopies (p : Core.Program) : IO Unit :=
  match runUpToState withPhase "stringsToSmt" p with
  | .ok (out, st) => do
    let isCopy (n : String) := n.startsWith "$__mono#Sequence."
    let occ := out.opOccurrences.filter (isCopy ·.1)
    for (n, ty) in occ.foldl (fun acc o => if acc.contains o then acc else acc ++ [o]) [] do
      IO.println s!"program: {n} : {Std.format ty}"
    for f in st.factory.toArray do
      if isCopy f.name.name then
        IO.println s!"factory: {f.name.name} : {Std.format (f.inputs.map (·.2))} -> {Std.format f.output}"
  | .error e => IO.println s!"error: {e}"

-- The copies at `cpString` keep their names, and the guard of `select!` at `cpString` reads the
-- copy of `length` at `cpString`. The membership predicate of `Sequence cpString` reads its
-- elements through the copy of `select` at `cpString`, which the factory adds.
/--
info: program: $__mono#Sequence.length#cpString : (arrow (Sequence string) int)
program: $__mono#Sequence.select!#cpString : (arrow (Sequence string) (arrow int string))
program: $__mono#Sequence.select#cpString : (arrow (Sequence string) (arrow int string))
program: $__mono#Sequence.select!#string : (arrow (Sequence string) (arrow int string))
program: $__mono#Sequence.length#string : (arrow (Sequence string) int)
factory: $__mono#Sequence.select!#cpString : [(Sequence string), int] -> string
factory: $__mono#Sequence.select!#string : [(Sequence string), int] -> string
factory: $__mono#Sequence.length#cpString : [(Sequence string)] -> int
factory: $__mono#Sequence.length#string : [(Sequence string)] -> int
factory: $__mono#Sequence.select#cpString : [(Sequence string), int] -> string
-/
#guard_msgs in
#eval showCopies (parse copiesPgm)

/-- info: len: ❓ unknown -/
#guard_msgs in
#eval printVerdicts (parse copiesPgm)

/-! ## Literals read through the copies at their source instance

Symbolic evaluation folds `Sequence.build` and `Sequence.empty` over literals into a sequence
literal. The translation writes it with the copies at its source instance, so that it is read
through the same functions as the program's own applications of `Sequence.length` and
`Sequence.select!` at that instance. -/

private def litPgm : StrataDDM.Program :=
#strata
program Core;
procedure P(t : Sequence cpString, v : Sequence smtString)
{
  var s : Sequence cpString;
  var w : Sequence smtString;
  s := Sequence.build(Sequence.empty<cpString>(), cp"a");
  w := Sequence.build(Sequence.empty<smtString>(), "a");
  check [len]: t == s ==> Sequence.length(t) == 1;
  check [sel]: t == s ==> Sequence.select!(t, 0) == cp"a";
  check [lenSmt]: v == w ==> Sequence.length(v) == 1;
  check [selSmt]: v == w ==> Sequence.select!(v, 0) == "a";
};
#end

/--
info: wp: len: ✅ pass
wp: sel: ✅ pass
wp: lenSmt: ✅ pass
wp: selSmt: ✅ pass
symbolic: len: ✅ pass
symbolic: sel: ✅ pass
symbolic: lenSmt: ✅ pass
symbolic: selSmt: ✅ pass
symexec: len: ✅ pass
symexec: sel: ✅ pass
symexec: lenSmt: ✅ pass
symexec: selSmt: ✅ pass
-/
#guard_msgs in
#eval allVerdicts (parse litPgm)

/-! A name of the program starting with `$__mono` makes `monomorphizeFunctions` pad its copies'
prefix (`choosePrefix`). The literal's builders are found by their mark, under that prefix, as
the SMT encoder finds them; a user function named like an unpadded copy
(`$__mono#Sequence.build#cpString`) is not one of them. -/

private def padPgm : StrataDDM.Program :=
#strata
program Core;
function |$__mono_pad|() : int { 0 }
procedure P(t : Sequence cpString, v : Sequence smtString)
{
  var s : Sequence cpString;
  var w : Sequence smtString;
  s := Sequence.build(Sequence.empty<cpString>(), cp"a");
  w := Sequence.build(Sequence.empty<smtString>(), "a");
  check [len]: t == s ==> Sequence.length(t) == 1;
  check [sel]: t == s ==> Sequence.select!(t, 0) == cp"a";
  check [lenSmt]: v == w ==> Sequence.length(v) == 1;
  check [selSmt]: v == w ==> Sequence.select!(v, 0) == "a";
};
#end

private def lookalikePgm : StrataDDM.Program :=
#strata
program Core;
function |$__mono#Sequence.build#cpString|(s : Sequence cpString, x : cpString)
    : Sequence cpString { s }
procedure P(t : Sequence cpString, v : Sequence smtString)
{
  var s : Sequence cpString;
  var w : Sequence smtString;
  s := Sequence.build(Sequence.empty<cpString>(), cp"a");
  w := Sequence.build(Sequence.empty<smtString>(), "a");
  check [len]: t == s ==> Sequence.length(t) == 1;
  check [sel]: t == s ==> Sequence.select!(t, 0) == cp"a";
  check [lenSmt]: v == w ==> Sequence.length(v) == 1;
  check [selSmt]: v == w ==> Sequence.select!(v, 0) == "a";
};
#end

/--
info: wp: len: ✅ pass
wp: sel: ✅ pass
wp: lenSmt: ✅ pass
wp: selSmt: ✅ pass
symbolic: len: ✅ pass
symbolic: sel: ✅ pass
symbolic: lenSmt: ✅ pass
symbolic: selSmt: ✅ pass
symexec: len: ✅ pass
symexec: sel: ✅ pass
symexec: lenSmt: ✅ pass
symexec: selSmt: ✅ pass
-/
#guard_msgs in
#eval allVerdicts (parse padPgm)

/--
info: wp: len: ✅ pass
wp: sel: ✅ pass
wp: lenSmt: ✅ pass
wp: selSmt: ✅ pass
symbolic: len: ✅ pass
symbolic: sel: ✅ pass
symbolic: lenSmt: ✅ pass
symbolic: selSmt: ✅ pass
symexec: len: ✅ pass
symexec: sel: ✅ pass
symexec: lenSmt: ✅ pass
symexec: selSmt: ✅ pass
-/
#guard_msgs in
#eval allVerdicts (parse lookalikePgm)

/-! A literal whose builders the program never applies at its instance (one a front end writes
directly, not one symbolic evaluation folds) has no copy of them in the factory. Its builders are
named as the copies at its source instance, not as the polymorphic operators, which after the
translation would be those a native `Sequence smtString` literal is written with; the factory
then adds those copies. -/

private def directLit : Core.Expression.Expr :=
  .const default (.sequenceConst (.tcons "cpString" []) #[.strConst .codePoints (Strata.Str.StrOf.mk [97] (by decide))])

/-- info: [$__mono#Sequence.build#cpString, $__mono#Sequence.empty#cpString] -/
#guard_msgs in
#eval IO.println ((Lambda.LExpr.getOps (Core.StringsToSmt.expandCarrierLits {}
  (Lambda.FactoryG.ofArray #[]) directLit)).map (·.name)).eraseDups

end Strata.Test.StringsToSmtInstances

end
