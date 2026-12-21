/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import StrataTest.Languages.Core.Tests.CoreTextTestUtils
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)
namespace Strata

/-- Basic uninterpreted type declaration with equality reasoning -/
def typeDeclStmt1 : Program :=
#strata
program Core;

procedure P () {
  type T;
  var a : T;
  var b : T;
  var c : T;
  assume [ab]: (a == b);
  assume [bc]: (b == c);
  assert [trans]: (a == c);
};
#end

/--
info: #[]
-/
#guard_msgs in
#eval TransM.run Inhabited.default (translateProgram typeDeclStmt1) |>.snd

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: trans
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify typeDeclStmt1

/-- The same type name in different procedures -/
def typeDeclStmt2 : Program :=
#strata
program Core;

procedure P1 () {
  type T;
  var x : T;
};

procedure P2 () {
  type T;
  var y : T;
};
#end

-- Each statement-level type becomes a program-level one, so the second declaration of `T` is
-- rejected by the translation.
/--
info: #["0:0: Procedure 'P2': type 'T' is already declared at the program level"]
-/
#guard_msgs in
#eval TransM.run Inhabited.default (translateProgram typeDeclStmt2) |>.snd

/-- Statement-level types in nested blocks and branches -/
def typeDeclStmtNested : Program :=
#strata
program Core;
type U;
procedure P (b : bool) {
  var u : U;
  if (b) {
    type T;
    var x : T;
  }
  inner: {
    type V (a : Type);
    var v : V int;
  }
};
#end

-- The translation places each statement-level type declaration, in order, as a program-level
-- one at the start of the program, before the program's own declarations.
/--
info: program Core;

type T;
type V (a : Type);
type U;
procedure P (b : bool)
{
  var u : U;
  if (b) {
    var x : T;
  }
  inner: {
    var v : (V int);
  }
};
-/
#guard_msgs in
#eval IO.println (toString (TransM.run Inhabited.default (translateProgram typeDeclStmtNested)).fst)

/-- Statement-level types in a CFG block and in a top-level block command -/
def typeDeclStmtCFGAndBlock : Program :=
#strata
program Core;
procedure P ()
cfg entry {
  entry: {
    type T;
    var x : T;
    return;
  }
};
{
  type W;
  var w : W;
};
#end

-- The declarations go, in order, at the start of the program.
/--
info: program Core;

type T;
type W;
procedure P ()
cfg entry {
  entry: {
    var x : T;
    return;
  }
};
procedure || ()
{
  var w : W;
};
-/
#guard_msgs in
#eval IO.println (toString (TransM.run Inhabited.default
  (translateProgram typeDeclStmtCFGAndBlock)).fst)

/-- Multiple distinct uninterpreted types in same procedure -/
def typeDeclStmt3 : Program :=
#strata
program Core;

procedure P () {
  type T;
  type U;
  var x : T;
  var y : U;
  var z : T;
  assume [x_eq_z]: (x == z);
  assert [reflexive]: (x == x);
};
#end

/--
info: #[]
-/
#guard_msgs in
#eval TransM.run Inhabited.default (translateProgram typeDeclStmt3) |>.snd

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: reflexive
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify typeDeclStmt3

/-- Parameterized type declaration -/
def typeDeclStmt4 : Program :=
#strata
program Core;

procedure P () {
  type T (a : Type, b : Type);
  var x : T int bool;
  var y : T int bool;
  assume [diff]: (x != y);
  assert [neq]: (x != y);
};
#end

/--
info: #[]
-/
#guard_msgs in
#eval TransM.run Inhabited.default (translateProgram typeDeclStmt4) |>.snd

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: neq
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify typeDeclStmt4

-- A statement-level type becomes a program-level one, so it may not reuse the name of another
-- program-level type.
def shadowTopLevelType : Program :=
#strata
program Core;
type T;
procedure P () {
  type T;
  var x : T;
};
#end

/--
info: #["0:0: Procedure 'P': type 'T' is already declared at the program level"]
-/
#guard_msgs in
#eval TransM.run Inhabited.default (translateProgram shadowTopLevelType) |>.snd

-- The same name in sibling scopes of one procedure is rejected too, at the second declaration.
/--
info: #[7:4: Procedure 'P': type 'T' is already declared at the program level]
-/
#guard_msgs in
#eval show IO Unit from do
  let text := "program Core;\nprocedure P (b : bool) {\n  if (b) {\n    type T;\n    \
    var x : T;\n  } else {\n    type T;\n    var y : T;\n  }\n};\n"
  let p ← Strata.Core.TestUtils.parseCoreText "siblings" text.toUTF8
  let (_, errors) := TransM.run (Lean.Parser.mkInputContext text "siblings.core.st")
    (translateProgram p)
  IO.println errors

-- A program-level type declared after the procedure counts too: a type, or a datatype.
/--
info: #[3:2: Procedure 'P': type 'T' is already declared at the program level]
#[3:2: Procedure 'P': type 'D' is already declared at the program level]
-/
#guard_msgs in
#eval show IO Unit from do
  for (n, later) in [("T", "type T;"), ("D", "datatype D { mkD () };")] do
    let text := s!"program Core;\nprocedure P () \{\n  type {n};\n  var x : {n};\n};\n{later}\n"
    let p ← Strata.Core.TestUtils.parseCoreText "later" text.toUTF8
    let (_, errors) := TransM.run (Lean.Parser.mkInputContext text "later.core.st")
      (translateProgram p)
    IO.println errors

-- A statement-level type is not visible in another procedure
/--
error: Undeclared type or category T.
-/
#guard_msgs in
def typeScopeError :=
#strata
program Core;
procedure P1 () {
  type T;
  var x : T;
};
procedure P2 () {
  var y : T;
};
#end

-- Type mismatch with parameterized statement-level type.
def typeDeclStmtError1 :=
#strata
program Core;

procedure P () {
  type T (a : Type, b : Type);
  var p1 : T int bool;
  var p2 : T bool int;
  assert [wrong]: (p1 == p2);
};
#end

-- The `T int bool` vs `T bool int` mismatch is now caught by Core's own type
-- checker (`resolve`) rather than DDM. If Core ever relies on DDM type checking
-- again, this could instead be caught at DDM parse time.
/--
error: ❌ Type checking error.
Procedure 'P': Impossible to unify (T int bool) with (T bool int).
First mismatch: int with bool.
-/
#guard_msgs in
#eval Core.verify typeDeclStmtError1 (options := .quiet)


/-- A caller declared before the procedure whose body declares a type: inlining copies uses of
    the type into the caller, so the hoisted declaration must precede the caller too. -/
def typeDeclStmtInlineEarlierCaller : Program :=
#strata
program Core;

procedure Q () { call P(); };
procedure P () {
  type T;
  var x : T;
  var y : T;
  assume [xy]: (x == y);
  assert [yx]: (y == x);
};
#end

/--
info: "retypecheck OK; $__inline1_yx: ✅ pass"
-/
#guard_msgs in
#eval show IO String from do
  let (coreProg, _) := Core.getProgram typeDeclStmtInlineEarlierCaller
  let inlined ← match ← (Core.runTransforms coreProg [Core.passInlineAll]).toBaseIO with
    | .ok (p, _) => pure p
    | .error e => throw (IO.userError s!"Inlining failed: {e}")
  let tc := match Core.Program.typeCheck Core.initTyContext Lambda.TEnv.default inlined with
    | .ok _ => "retypecheck OK"
    | .error e => s!"retypecheck ERROR: {e}"
  let rs ← EIO.toIO (fun e => IO.Error.userError e) (Core.verifyProgram inlined
    { Core.VerifyOptions.default with verbose := .quiet, proceduresToVerify := some ["Q"] })
  let vs := rs.toList.map fun (r : Core.VCResult) => s!"{r.obligation.label}: {r.formatOutcome}"
  return String.intercalate "; " (tc :: vs)

end Strata
end
