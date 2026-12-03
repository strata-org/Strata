/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.DDMTransform.ASTtoCST
meta import Strata.Languages.Core.DDMTransform.Translate
meta import StrataTest.Languages.Core.Tests.ReparseTestUtils
meta import StrataDDM.Ion
import StrataDDM.Integration.Lean.HashCommands

meta section

/-!
# Core string literals

A Core string literal is an unprefixed `Init.UStr` literal: an SMT-LIB string, which may hold a
surrogate. Its value goes through parse, translate, format and parse again unchanged, and
through Ion.
-/

namespace Strata.Test.StringLiteralSyntax

open Strata

/-- Translate `p`, format it, parse and translate the text again, and print the text when the
    second translation formats the same. -/
private def roundtrip (p : StrataDDM.Program) : IO Unit := do
  let (ast1, errs1) := TransM.run Inhabited.default (translateProgram p)
  unless errs1.isEmpty do
    IO.println s!"FAIL: translation errors: {errs1}"
    return
  let text := (Core.formatProgram ast1).pretty
  match ← CoreReparse.parseAndTranslate text with
  | .error msg => IO.println s!"FAIL: {msg}"
  | .ok ast2 =>
    if (Core.formatProgram ast2).pretty == text then IO.println text
    else IO.println s!"FAIL: the second format differs from the first:\n{text}"

private def surrogates : StrataDDM.Program :=
#strata
program Core;
function f(s : string) : int;
procedure P()
{
  assert [lone]: f("a\u{d800}b") == f("\u{D800}");
  assert [text]: f("\\ud800") == f("\\u{d800}");
  assert [pair]: f("\u{d83d}\u{de00}") != f("😀");
  assert [escapes]: f("\0\t\n\r\"\\") == f("\x{2ffff}");
  assert [hidden]: f("\u{202e}") == f("\u{23}end");
};
#end

/--
info: program Core;

function f (s : smtString) : int;
procedure P ()
{
  assert [lone]: f("a\u{d800}b") == f("\u{d800}");
  assert [text]: f("\\ud800") == f("\\u{d800}");
  assert [pair]: !(f("\u{d83d}\u{de00}") == f("😀"));
  assert [escapes]: f("\0\t\n\r\"\\") == f("\u{2ffff}");
  assert [hidden]: f("\u{202e}") == f("\u{23}end");
};
-/
#guard_msgs in
#eval roundtrip surrogates

-- The program survives Ion, and translates to the same Core program.
/-- info: true -/
#guard_msgs in
#eval do
  match StrataDDM.Program.fromIon surrogates.dialects surrogates.dialect surrogates.toIon with
  | .error e => IO.println e
  | .ok p =>
    let fmt (q : StrataDDM.Program) :=
      (Core.formatProgram (TransM.run Inhabited.default (translateProgram q)).fst).pretty
    IO.println (p == surrogates && fmt p == fmt surrogates)

/-! A string outside SMT-LIB's alphabet is no Core string: its unprefixed literal is a parse
error (`StrataDDMTest.UStrLit`). Its `cpString` literal round-trips, `\x{30000}` printed as
`\u{30000}`. -/

private def outsideAlphabet : StrataDDM.Program :=
#strata
program Core;
function g(s : cpString) : int;
procedure P()
{
  assert [outside]: g(cp"a\u{e0001}b") == g(cp"\x{30000}");
};
#end

/--
info: program Core;

function g (s : cpString) : int;
procedure P ()
{
  assert [outside]: g(cp"a\u{e0001}b") == g(cp"\u{30000}");
};
-/
#guard_msgs in
#eval roundtrip outsideAlphabet

end Strata.Test.StringLiteralSyntax

end
