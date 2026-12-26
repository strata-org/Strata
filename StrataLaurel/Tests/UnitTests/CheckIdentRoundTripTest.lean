/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Identifiers named `check` in Laurel concrete syntax. `check` is a keyword of Laurel (the
`check` statement), so an identifier named `check` is written pipe-delimited, `|check|`. The
printer (`formatProgram`) pipe-delimits an identifier named `check`, so a program with a
procedure, a parameter, a variable and a field named `check` prints with `|check|` at each of
them and parses back to the same program: the same names, and the same printed text.
-/

import StrataDDM.Elab
import StrataDDM.BuiltinDialects.Init
import StrataDDM.Integration.Lean.HashCommands
import StrataLaurel.Implementation.Grammar.LaurelGrammar
import StrataLaurel.Implementation.Grammar.ConcreteToAbstractTreeTranslator
import StrataLaurel.Implementation.Grammar.AbstractToConcreteTreeTranslator

open Strata
open StrataDDM (initDialect)
open StrataDDM.Elab (parseStrataProgramFromDialect)

namespace Strata.Laurel.CheckIdentRoundTrip

private def parseFromStrata (strataProgram : StrataDDM.Program) : IO LaurelProgram := do
  match Laurel.TransM.run (Strata.Uri.file "test") (Laurel.parseProgram strataProgram) with
  | .error e => throw (IO.userError s!"Translation errors: {e}")
  | .ok program => pure program

/-- The text of a program, with the trailing whitespace of each line removed. -/
private def laurelToText (prog : LaurelProgram) : String :=
  let text := (formatProgram prog).pretty
  "\n".intercalate (text.splitOn "\n" |>.map fun s => s.trimAsciiEnd.toString)

/-- The names a program declares: its composite types and their fields, its procedures and
    their parameters. -/
private def names (prog : LaurelProgram) : List String :=
  (prog.types.flatMap fun
    | .Composite ct => s!"composite {ct.name.text}" :: ct.fields.map (s!"  field {·.name.text}")
    | _ => []) ++
  ((prog.staticFunctions ++ prog.staticProcedures).flatMap fun p =>
    s!"procedure {p.name.text}" :: p.inputs.map (s!"  in {·.name.text}"))

/-- The program parsed, printed, then parsed again: the names of the first parse, the printed
    text, whether the second parse has the same names, and whether it prints as the same text. -/
private def roundTrip (strataProgram : StrataDDM.Program) : IO Unit := do
  let program ← parseFromStrata strataProgram
  IO.println ("\n".intercalate (names program))
  let printed := laurelToText program
  IO.println printed
  let inputCtx := StrataDDM.Parser.stringInputContext "test" printed
  let dialects := StrataDDM.Elab.LoadedDialects.ofDialects! #[initDialect, Laurel]
  let reparsed ← parseFromStrata (← parseStrataProgramFromDialect dialects Laurel.name inputCtx)
  IO.println s!"same names: {names program == names reparsed}"
  IO.println s!"same text: {printed == laurelToText reparsed}"

/--
info: composite Box
  field check
procedure check
  in check
procedure caller
  in x
composite Box { var |check|: int }

procedure |check|(|check|: int): int
  opaque
{
  var r: int := |check| + 1;
  check r > |check|;
  r
};

procedure caller(x: int)
  opaque
{
  var |check|: int := |check|(x);
  check |check| > x
};
same names: true
same text: true
-/
#guard_msgs in
#eval roundTrip <|
#strata
program Laurel;
composite Box { var |check|: int }
procedure |check|(|check|: int): int
  opaque
{
  var r: int := |check| + 1;
  check r > |check|;
  r
};
procedure caller(x: int)
  opaque
{
  var |check|: int := |check|(x);
  check |check| > x
};
#end

end Strata.Laurel.CheckIdentRoundTrip
