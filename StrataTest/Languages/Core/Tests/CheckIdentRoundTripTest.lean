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
# Identifiers named `check` in Core concrete syntax

`check` is a keyword of Core (the `check` statement), so an identifier named `check` is written
pipe-delimited, `|check|`. The printer quotes every identifier spelled like a keyword
(`quoteKeywords`), so a program with a function, a procedure and a variable named `check`
prints with `|check|` at each of them and parses back to the same program: the same names, and
the same printed text. A label named `check` prints as `[check]`, its own rule.
-/

namespace Strata.Test.CheckIdentRoundTrip

open Strata
open Strata.CoreDDM

private def pgm : Program :=
#strata
program Core;
function |check|(x : int) : int { int.add(x, 1) }
procedure |check|(x : int, out y : int)
{
  var z : int := |check|(x);
  y := z;
  check [check]: int.gt(y, x);
};
procedure Q()
{
  var |check| : int := 2;
  var r : int;
  call |check|(|check|, out r);
  assert [after]: int.gt(r, |check|);
};
#end

/-- The names a program declares: its functions and procedures, and of each procedure its
    parameters and the variables its body declares, and the labels of its commands. -/
private def names (ast : Core.Program) : List String := Id.run do
  let mut out : List String := []
  for d in ast.decls do
    match d with
    | .func f _ => out := out ++ [s!"function {f.name.name}"]
    | .proc p _ =>
      out := out ++ [s!"procedure {p.header.name.name}"] ++
        p.header.inputs.keys.map (s!"  in {·.name}") ++
        p.header.outputs.keys.map (s!"  out {·.name}")
      if let .structured ss _ := p.body then
        for s in ss do
          match s with
          | .cmd (.cmd (.init x _ _ _)) => out := out ++ [s!"  var {x.name}"]
          | .cmd (.cmd (.event k l _ _)) => out := out ++ [s!"  {k} [{l}]"]
          | .cmd (.call n _ _ _) => out := out ++ [s!"  call {n}"]
          | _ => pure ()
    | _ => pure ()
  return out

/-- The program translated, printed, then parsed and translated again: the names of the first
    translation, the printed text, whether the second has the same names, and whether it prints
    as the same text. -/
private def roundTrip (program : StrataDDM.Program) : IO Unit := do
  let (ast, errs) := TransM.run Inhabited.default (translateProgram program)
  if !errs.isEmpty then
    IO.println s!"Translation errors: {errs}"
    return
  IO.println ("\n".intercalate (names ast))
  let printed := (Core.formatProgram ast).pretty
  IO.println printed
  match ← CoreReparse.parseAndTranslate printed with
  | .error msg => IO.println s!"reparse failed: {msg}"
  | .ok ast' =>
    IO.println s!"same names: {names ast == names ast'}"
    IO.println s!"same text: {printed == (Core.formatProgram ast').pretty}"

/--
info: function check
procedure check
  in x
  out y
  var z
  check [check]
procedure Q
  var check
  var r
  call check
  assert [after]
program Core;

function |check| (x : int) : int {
  int.add(x, 1)
}
procedure |check| (x : int, out y : int)
{
  var z : int := |check|(x);
  y := z;
  check [check]: int.gt(y, x);
};
procedure Q ()
{
  var |check| : int := 2;
  var r : int;
  call |check|(|check|, out r);
  assert [after]: int.gt(r, |check|);
};

same names: true
same text: true
-/
#guard_msgs in
#eval roundTrip pgm

end Strata.Test.CheckIdentRoundTrip

end
