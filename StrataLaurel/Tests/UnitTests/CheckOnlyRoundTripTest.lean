/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Check-only assertions in Laurel concrete syntax. A check-only assertion is written `check e`;
the parser reads it as `Assert e s true` and `assert e` as `Assert e s false`. The printer writes
each back as it was written, so an `assert` beside a `check` stays an `assert`.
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

namespace Strata.Laurel.CheckOnlyRoundTrip

private def parseFromStrata (strataProgram : StrataDDM.Program) : IO LaurelProgram := do
  match Laurel.TransM.run (Strata.Uri.file "test") (Laurel.parseProgram strataProgram) with
  | .error e => throw (IO.userError s!"Translation errors: {e}")
  | .ok program => pure program

/-- The text of a program, with the trailing whitespace of each line removed. -/
private def laurelToText (prog : LaurelProgram) : String :=
  let text := (formatProgram prog).pretty
  "\n".intercalate (text.splitOn "\n" |>.map fun s => s.trimAsciiEnd.toString)

/-- Roundtrip through the DDM tree: Laurel AST → StrataDDM.Program → Laurel AST → text -/
private def roundtripViaDDM (prog : LaurelProgram) : IO String := do
  match Laurel.TransM.run (.file "CheckOnlyRoundTripTest.lean")
      (Laurel.parseProgram (programToStrata prog)) with
  | .error e => throw (IO.userError s!"DDM roundtrip parse errors: {e}")
  | .ok program2 => pure (laurelToText program2)

/-- The program parsed, printed through the DDM tree, then parsed and printed again: the text,
    after checking that both passes print the same. -/
private def roundtrip (strataProgram : StrataDDM.Program) : IO String := do
  let program ← parseFromStrata strataProgram
  let firstPass ← roundtripViaDDM program
  let inputCtx := StrataDDM.Parser.stringInputContext "test" firstPass
  let dialects := StrataDDM.Elab.LoadedDialects.ofDialects! #[initDialect, Laurel]
  let reparsed ← parseFromStrata (← parseStrataProgramFromDialect dialects Laurel.name inputCtx)
  let secondPass ← roundtripViaDDM reparsed
  if firstPass != secondPass then
    throw (IO.userError
      s!"Roundtrip does not converge.\nFirst pass:\n{firstPass}\nSecond pass:\n{secondPass}")
  pure firstPass

-- A check-only assertion (`check`) prints back as `check`, with its summary, and an `assert`
-- beside it stays an `assert`.
/--
info: procedure foo(x: int)
  opaque
{
  check x > 0 summary "positive";
  assert x > 0;
  check x > 1
};
-/
#guard_msgs in
#eval do IO.println (← roundtrip <|
#strata
program Laurel;
procedure foo(x: int)
  opaque
{ check x > 0 summary "positive"; assert x > 0; check x > 1 };
#end)

-- The parser reads `check` with the flag `checkOnly` set and `assert` with it unset.
/-- info: [true, false] -/
#guard_msgs in
#eval do
  let prog : LaurelProgram ← parseFromStrata <|
#strata
program Laurel;
procedure foo(x: int)
  opaque
{ check x > 0; assert x > 0 };
#end
  let flags := prog.staticProcedures.flatMap fun (p : Procedure) => match p.body with
    | .Transparent b | .Opaque _ (some b) _ => match b.val with
      | .Block ss _ _ _ => ss.filterMap fun (s : AstNode StmtExpr) => match s.val with
        | .Assert _ _ checkOnly => some checkOnly
        | _ => none
      | _ => []
    | _ => []
  IO.println (repr flags)

end Strata.Laurel.CheckOnlyRoundTrip
