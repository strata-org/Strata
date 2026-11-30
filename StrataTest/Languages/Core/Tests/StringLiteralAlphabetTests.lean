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

/-! # A string literal outside SMT-LIB's alphabet: refused per obligation, through every caller

A Core string is an SMT-LIB string, so a literal with a code point at or above U+30000 has no
Core string value. Translation writes it as `$Str.OutsideAlphabet` applied to its code points,
an internal function without evaluator, body or axioms, and reports no error: the program type
checks, and the SMT encoder refuses each obligation that contains the literal, with the error
the literal's serialization gives, while the program's other obligations get their verdicts.
These are the callers of `translateProgram`:

- `strataProgramToCore`: returns the program.
- `Strata.typeCheck` (Verifier): type checks it.
- `Core.getProgram`: returns the program with no error, which type checks; `Core.verify` gives
  the obligation that uses the literal an encoding error and proves the other.
- The GOTO translation (CBMC) refuses the literal; `E2E_CoreToGOTO` tests it.
-/

namespace Core.StringLiteralAlphabetTests

open Strata

private def pgm : StrataDDM.Program :=
#strata
program Core;
function f(s : string) : int;
procedure P()
{
  var x : int;
  assume [pos]: int.gt(x, 0);
  assert [usesLiteral]: f("a󠀁b") == x;
  assert [other]: int.ge(x, 1);
};
#end

-- `strataProgramToCore` returns the program.
#guard (strataProgramToCore pgm).isOk

-- `Strata.typeCheck` type checks it.
#guard match Strata.typeCheck Inhabited.default pgm with
  | .ok _ => true
  | .error _ => false

-- `Core.getProgram` reports no error, and the program type checks.
#guard (Core.getProgram pgm).2.size == 0
#guard match Core.typeCheck .default (Core.getProgram pgm).1 with
  | .ok _ => true
  | .error _ => false

-- `Core.verify`: the obligation with the literal gets the encoder's error, the other is proved.
/--
info: usesLiteral: 🚨 SMT Encoding Error! SMT text encoding failed: term serialization: string literal contains code point U+e0001, which is outside the alphabet of SMT-LIB's String sort (0x0-0x2FFFF) and has no literal spelling
other: ✅ pass
-/
#guard_msgs in
#eval show IO Unit from do
  match ← (Strata.Core.verifyProgram (Core.getProgram pgm).1 .quiet).toBaseIO with
  | .error e => IO.println s!"no verdict: {e}"
  | .ok rs => for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

/-! A Core string with a surrogate, which only evaluation or a model gives, has no literal: it
prints as the concatenation of a literal for each run of other code points and of
`str.from_code` for each surrogate. -/
/-- info: str.concat(str.concat("a", str.from_code(55296)), "b") -/
#guard_msgs in
#eval Std.format
  (.strConst Core.coreLoc ((SmtStr.ofList? [0x61, 0xD800, 0x62]).getD SmtStr.empty) :
    Core.Expression.Expr)

/-! The runs at the edges: a leading and a trailing surrogate, two adjacent surrogates, and a
string of surrogates only. -/
/-- info: str.concat(str.from_code(56320), "a") -/
#guard_msgs in
#eval Std.format
  (.strConst Core.coreLoc ((SmtStr.ofList? [0xDC00, 0x61]).getD SmtStr.empty) :
    Core.Expression.Expr)

/-- info: str.concat("a", str.from_code(55296)) -/
#guard_msgs in
#eval Std.format
  (.strConst Core.coreLoc ((SmtStr.ofList? [0x61, 0xD800]).getD SmtStr.empty) :
    Core.Expression.Expr)

/-- info: str.concat(str.from_code(55296), str.from_code(56320)) -/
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
