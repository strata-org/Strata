/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.Verifier
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # A string literal outside SMT-LIB's alphabet is refused

A Core string is an SMT-LIB string, so a literal with a code point at or above U+30000 has no
Core string value. A Core string literal is an unprefixed `Init.UStr` literal, whose parser
refuses such a code point, so no program text holds one. A program whose syntax tree holds one
anyway (from Ion, say) is refused by translation, through every caller of `translateProgram`:

- `strataProgramToCore` and `Core.getProgram` report the translation error;
- `Strata.typeCheck` (Verifier) reports it too.

A prefixed literal (`cp"…"`, …) is a string of another carrier (`cpString`, …), which can hold
such a code point (`CarrierStringTests`). The other front ends refuse a literal outside the
alphabet: Laurel's translation to Core reports it as unsupported, and so does Cortex's wire
format.
-/

namespace Core.StringLiteralAlphabetTests

open Strata

/--
error: U+E0001 is outside the SMT-LIB string alphabet, which stops below 0x30000
-/
#guard_msgs in
private def rejected : StrataDDM.Program :=
#strata
program Core;
function f(s : string) : int;
procedure P()
{
  assert [usesLiteral]: f("a󠀁b") == 0;
};
#end

private def pgm : StrataDDM.Program :=
#strata
program Core;
function f(s : string) : int;
procedure P()
{
  var x : int;
  assume [pos]: int.gt(x, 0);
  assert [usesLiteral]: f("ab") == x;
  assert [other]: int.ge(x, 1);
};
#end

mutual
/-- `a` with the literal `"ab"` replaced by the code points `a`, U+E0001, `b`. -/
private partial def widenArg : StrataDDM.Arg → StrataDDM.Arg
  | .ustrlit ann k #[0x61, 0x62] => .ustrlit ann k #[0x61, 0xE0001, 0x62]
  | .op o => .op { o with args := o.args.map widenArg }
  | .expr e => .expr (widenExpr e)
  | .option ann a => .option ann (a.map widenArg)
  | .seq ann sep as => .seq ann sep (as.map widenArg)
  | a => a

private partial def widenExpr : StrataDDM.Expr → StrataDDM.Expr
  | .app ann f a => .app ann (widenExpr f) (widenArg a)
  | e => e
end

/-- `pgm` with its literal outside the alphabet, as an Ion file can give it. -/
private def widened : StrataDDM.Program :=
  { pgm with commands := pgm.commands.map fun c => { c with args := c.args.map widenArg } }

#guard (strataProgramToCore pgm).isOk

/--
info: Core DDM translation errors:
string literal has a code point outside SMT-LIB's string alphabet (0x0-0x2FFFF)
-/
#guard_msgs in
#eval match strataProgramToCore widened with
  | .ok _ => IO.println "translated"
  | .error e => IO.println e

/-- info: #[string literal has a code point outside SMT-LIB's string alphabet (0x0-0x2FFFF)] -/
#guard_msgs in
#eval IO.println (Core.getProgram widened).2

/--
info: DDM Transform Error: #["string literal has a code point outside SMT-LIB's string alphabet (0x0-0x2FFFF)"]
-/
#guard_msgs in
#eval match Strata.typeCheck Inhabited.default widened with
  | .ok _ => IO.println "type checked"
  | .error e => IO.println (toString e.message)

/-- A prefixed literal is a string of another carrier: `cp"ab"` is a `cpString`, which translation
    accepts and the type checker refuses where a `string` is expected. -/
private def prefixed : StrataDDM.Program :=
#strata
program Core;
function f(s : string) : int;
procedure P()
{
  assert [usesLiteral]: f(cp"ab") == 0;
};
#end

/--
info: translated
-/
#guard_msgs in
#eval match strataProgramToCore prefixed with
  | .ok _ => IO.println "translated"
  | .error e => IO.println e

/--
info: Procedure 'P': Impossible to unify (arrow string int) with (arrow cpString _).
First mismatch: string with cpString.
-/
#guard_msgs in
#eval match Strata.typeCheck Inhabited.default prefixed with
  | .ok _ => IO.println "type checked"
  | .error e => IO.println (toString e.message)

/-! A Core string with a surrogate, which evaluation or a model can give, prints as a literal
with `\u{…}` for the surrogate. -/
/-- info: "a\u{d800}b" -/
#guard_msgs in
#eval Std.format
  (.strConst Core.coreLoc ((SmtStr.ofList? [0x61, 0xD800, 0x62]).getD SmtStr.empty) :
    Core.Expression.Expr)

/-! The runs at the edges: a leading and a trailing surrogate, two adjacent surrogates, and a
string of surrogates only. -/
/-- info: "\u{dc00}a" -/
#guard_msgs in
#eval Std.format
  (.strConst Core.coreLoc ((SmtStr.ofList? [0xDC00, 0x61]).getD SmtStr.empty) :
    Core.Expression.Expr)

/-- info: "a\u{d800}" -/
#guard_msgs in
#eval Std.format
  (.strConst Core.coreLoc ((SmtStr.ofList? [0x61, 0xD800]).getD SmtStr.empty) :
    Core.Expression.Expr)

/-- info: "\u{d800}\u{dc00}" -/
#guard_msgs in
#eval Std.format
  (.strConst Core.coreLoc ((SmtStr.ofList? [0xD800, 0xDC00]).getD SmtStr.empty) :
    Core.Expression.Expr)

/-! A variable may be named with a code point at or above U+30000: no string value holds it, and
the solver echoes it raw in the model, which is read as text, so the counterexample is kept, as
it is for a variable with a plain name. -/
private def pgmName : StrataDDM.Program :=
#strata
program Core;
procedure Q()
{
  var |𰀀x| : int;
  assume [pos]: int.gt(|𰀀x|, 0);
  assert [neg]: int.lt(|𰀀x|, 0);
};
procedure R()
{
  var y : int;
  assume [posy]: int.gt(y, 0);
  assert [negy]: int.lt(y, 0);
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: neg
Property: assert
Result: ❌ fail
Model:
(𰀀x@0, 1)

Obligation: negy
Property: assert
Result: ❌ fail
Model:
(y@0, 1)
-/
#guard_msgs in
#eval Strata.Core.verify pgmName (options := { Core.VerifyOptions.default with incremental := true })

end Core.StringLiteralAlphabetTests

end
