/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import StrataDDM.Elab
meta import StrataDDM.BuiltinDialects.Init
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)

/-!
# Type argument order

Type arguments keep the order written through DDM printing, the Core reader and the
Core writer, for a generic type, a type alias and a datatype.
-/

namespace Strata.TypeArgOrderTest

def pgm : Program :=
#strata
program Core;
type Swap (a : Type, b : Type) := Map b a;
datatype Two (A : Type, B : Type) { mkTwo(a : A, c : B) };
const a : Map int bool;
const m : Swap bool int;
const t : Two int bool;
axiom [given]: a[0];
procedure P () {
  assume [h1]: (m == a);
  assume [h2]: (Two..a(t) == 1);
  assert [lookup]: a[0];
  assert [g]: (Two..c(t) == true || Two..c(t) == false);
};
#end

/-- Verifies `p`, printing each obligation's result, or the error. -/
def verifyAndPrint (p : Program) : IO Unit := do
  try
    let results ← Core.verify p (options := .quiet)
    for r in results do
      IO.println s!"{r.obligation.label}: {r.isSuccess}"
  catch e => IO.println s!"error: {e}"

-- DDM printing shows the types as written.
/--
info: program Core;
type Swap (a : Type, b : Type) := Map b a;
datatype Two (A : Type, B : Type) {
  mkTwo(a : A, c : B)
};
const a:Map int bool;
const m:Swap bool int;
const t:Two int bool;
axiom [given]: a[0];
procedure P ()
{
  assume [h1]: m == a;
  assume [h2]: Two..a(t) == 1;
  assert [lookup]: a[0];
  assert [g]: Two..c(t) == true || Two..c(t) == false;
};
-/
#guard_msgs in
#eval IO.println pgm

/--
info: lookup: true
g: true
-/
#guard_msgs in
#eval verifyAndPrint pgm

-- The printed program parses back and verifies.
/--
info: lookup: true
g: true
-/
#guard_msgs in
#eval do
  let dialects := StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, Core]
  let input := StrataDDM.Parser.stringInputContext ⟨"printed"⟩ (toString pgm)
  match StrataDDM.Elab.elabProgram dialects (← Lean.mkEmptyEnvironment 0) input with
  | .error _ => IO.println "the printed program does not parse"
  | .ok reparsed => verifyAndPrint reparsed

-- Writing a Core program to the generic AST and reading it back is the identity.
/-- info: true -/
#guard_msgs in
#eval do
  let .ok p := strataProgramToCore pgm | IO.println "the program does not translate"
  let .ok q := strataProgramToCore (coreToStrataProgram p)
    | IO.println "the written program does not translate"
  let fmt (p : Core.Program) := (Core.formatProgram p).pretty
  if fmt p == fmt q then IO.println true
  else IO.println s!"before:\n{fmt p}\nafter:\n{fmt q}"

end Strata.TypeArgOrderTest
