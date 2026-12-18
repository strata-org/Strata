/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.DDMTransform.ASTtoCST
meta import Strata.Languages.Core.DDMTransform.Translate
meta import StrataTest.Languages.Core.Tests.ReparseTestUtils
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program initDialect)

/-!
# Check-only assertions in concrete syntax

A check-only assertion (`Cmd.check`) is written `check [l]: e;`. The parser turns `check e`
into `Cmd.check`, and the printer writes it back as `check`, with whatever annotations the
filter emits.
`check` is a keyword, so a label named `check` is a rule of its own (`labelCheckWord`): it
still parses as a label, of an assertion or of a check, and is printed back so.
-/

namespace Strata.Test.CheckOnlyRoundTrip

open Strata
open Strata.CoreDDM

private def pgm : Program :=
#strata
program Core;
procedure P(x : int)
{
  check [c]: int.gt(x, 0);
  assert [check]: int.gt(x, 0);
  @[reachCheck] check [d]: int.gt(x, 1);
  check [check]: int.gt(x, 2);
  check int.gt(x, 3);
};
#end

/-- The kind and label of each command of each structured procedure body of `ast`. -/
private def kinds (ast : Core.Program) : IO Unit := do
  for d in ast.decls do
    if let .proc p _ := d then
      if let .structured ss _ := p.body then
        for s in ss do
          match s with
          | .cmd (.cmd (.event k l _ _)) => IO.println s!"{k} {l}"
          | _ => pure ()

/-- The program translated, printed, then parsed and translated again: the commands of both
    translations, the printed text, and whether printing the second gives the same text. -/
private def roundTrip (program : StrataDDM.Program) : IO Unit := do
  let (ast, errs) := TransM.run Inhabited.default (translateProgram program)
  if !errs.isEmpty then
    IO.println s!"Translation errors: {errs}"
    return
  kinds ast
  let printed := (Core.formatProgram ast).pretty
  IO.println printed
  match ← CoreReparse.parseAndTranslate printed with
  | .error msg => IO.println s!"reparse failed: {msg}"
  | .ok ast' =>
    kinds ast'
    IO.println s!"same: {printed == (Core.formatProgram ast').pretty}"

/--
info: check c
assert check
check d
check check
check assert_4
program Core;

procedure P (x : int)
{
  check [c]: int.gt(x, 0);
  assert [check]: int.gt(x, 0);
  check [d]: int.gt(x, 1);
  check [check]: int.gt(x, 2);
  check [assert_4]: int.gt(x, 3);
};

check c
assert check
check d
check check
check assert_4
same: true
-/
#guard_msgs in
#eval roundTrip pgm

/-! ## A suite program labeled `[check]`

A copy of suite program 569, whose assertion is labeled `check`. It translates as it does on
mainline, where `check` is not a keyword: an assertion labeled `check`, printed back as written
there. -/

private def suite569 : Program :=
#strata
program Core;
procedure Test(out y : int)
{
  y := 42;
  assert [check]: (y == 42);
};
#end

/--
info: assert check
program Core;

procedure Test (out y : int)
{
  y := 42;
  assert [check]: y == 42;
};

assert check
same: true
-/
#guard_msgs in
#eval roundTrip suite569

/-! ## Blocks and goto targets named `check`

A block, a CFG block, an `exit` and a `goto` may name the label `check`, a keyword, through a
rule of their own (`labelNameCheck`). A block `check: { ... }` at the start of a statement is
not a `check` statement: that one needs an expression or a `[` after the keyword. -/

private def labels : Program :=
#strata
program Core;
procedure S(x : int)
{
  check: {
    check [c]: int.gt(x, 0);
    check int.gt(x, 1);
    exit check;
  }
};
procedure G(x : int, out y : int)
cfg check {
  check: {
    branch (int.gt(x, 0)) goto check else goto a;
  }
  a: {
    y := 1;
    goto check, b;
  }
  b: {
    check [c]: int.ge(y, 0);
    goto check;
  }
};
#end

/--
info: program Core;

procedure S (x : int)
{
  check: {
    check [c]: int.gt(x, 0);
    check [assert_1]: int.gt(x, 1);
    exit check;
  }
};
procedure G (x : int, out y : int)
cfg check {
  check: {
    branch (int.gt(x, 0)) goto check else goto a;
  }
  a: {
    y := 1;
    goto check, b;
  }
  b: {
    check [c]: int.ge(y, 0);
    goto check;
  }
};

same: true
-/
#guard_msgs in
#eval roundTrip labels

end Strata.Test.CheckOnlyRoundTrip
