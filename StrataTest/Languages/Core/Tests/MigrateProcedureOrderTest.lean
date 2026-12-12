/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import StrataDDM.Elab
meta import StrataDDM.BuiltinDialects.Init
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Languages.Core.Tests.TestUtil

/-! # Migrating programs with calls to later procedures

`Core.Program.blockForwardCalls` turns a program that calls procedures placed later
into one that the type checker accepts, without reordering procedures:
each minimal run of consecutive procedures covering every call to a later procedure becomes one
`rec procedure` block, placed at its last member's position, and the other declarations between
its members move before it. It warns about each procedure moved past an axiom or a `distinct`
declaration, whose obligations now assume them.

Each test prints the warnings and the migrated program, then verifies it.

* The defect programs of the design review "StrataCore program structure changes" (2026/12/16):
  defect 1 (`f`, `bad`, `g`), defect 2 (`f`, `h`, `g`) and its axiom program (`c`, `p`, `B`,
  `q`), and defect 3 (`Ping`, `Pong`).
* A verdict that turns from ❌ to ✅ because the migrated procedure now assumes an axiom.
* A procedure between a caller and its later callee joins their block.
* A program without calls to later procedures outside a block is unchanged, including a
  procedure block whose tag is not its first member's name.
* `Core.verify` migrates only with the option `migrateDeclOrder` (`--migrate-decl-order`). With
  it, so do the type-check-only path (`Strata.typeCheck`, `--type-check`) and
  `typeCheckAndEval`, each writing the warning to the type checker's log.
* Under `.quiet`, `Core.verify` still writes the warning, with the moved procedure's source
  position, and reports it as a diagnostic of its pipeline context. -/

meta section

namespace Strata.MigrateProcedureOrderTest

/-- Migrate `src`, print the warnings and the migrated program, and verify it. -/
private def migrateAndVerify (src : StrataDDM.Program) : IO Unit := do
  let (p, warnings) :=
    _root_.Core.Program.blockForwardCalls (_root_.Core.TestUtil.translateWithMetaData src)
  for w in warnings do IO.println s!"warning: {w.message}"
  IO.println (Std.format p)
  _root_.Core.TestUtil.printVerifyVerdicts p

/-- The verdicts of `src`, verified as it is. -/
private def verifyAsIs (src : StrataDDM.Program) : IO Unit :=
  _root_.Core.TestUtil.printVerifyVerdicts (_root_.Core.TestUtil.translateWithMetaData src)

/-- Defect 1: `f` calls `g`, placed after the non-terminating `bad`. -/
def defect1Pgm : StrataDDM.Program :=
#strata
program Core;
datatype L { Nil(), Cons(hd : int, tl : L) };
procedure f(x : int) spec { ensures [f_goal]: x == 7; } {
  var y : int;
  call g(out y);
};
rec function bad(@[cases] l : L) : int { int.add(bad(l), 1) };
procedure g(out r : int)
spec { ensures [g_post]: r == bad(Nil()); } {
  r := bad(Nil());
};
#end

-- `f` moves past `bad` into a block with `g`. Moving past a function gives no warning, also for
-- a recursive function with defining axioms: the verifier gives a procedure every
-- function, wherever it is declared, so moving `f` does not change the verdict of `f_goal`.
/--
info: program Core;

datatype L {
  Nil(),
  Cons(hd : int, tl : L)
};
rec function bad (@[cases] l : L) : int
{
  int.add(bad(l), 1)
};
rec procedure f (x : int)
spec {
  ensures [f_goal]: x == 7;
  } {
  var y : int;
  call g(out y);
}
procedure g (out r : int)
spec {
  ensures [g_post]: r == bad(Nil);
  } {
  r := bad(Nil);
};

bad_terminates_0 ❓ unknown
f_goal ✅ pass
g_post ✅ pass
-/
#guard_msgs in
#eval migrateAndVerify defect1Pgm

/-- Defect 2: `f` calls `g`, placed after `h`, which `g`'s contract uses. -/
def defect2Pgm : StrataDDM.Program :=
#strata
program Core;
procedure f(out y : int) { call g(out y); };
function h(x : int) : int { x }
procedure g(out r : int) spec { ensures r == h(0); } { r := 0; };
#end

/--
info: program Core;

function h (x : int) : int {
  x
}
rec procedure f (out y : int)
{
  call g(out y);
}
procedure g (out r : int)
spec {
  ensures [g_ensures_0]: r == h(0);
  } {
  r := 0;
};

g_ensures_0 ✅ pass
-/
#guard_msgs in
#eval migrateAndVerify defect2Pgm

/-- Defect 2's axiom program: `q`'s postcondition holds by `B`, placed after `p`, which calls
    `q`. -/
def defect2AxiomPgm : StrataDDM.Program :=
#strata
program Core;
const c : int;
procedure p(out y : int) { call q(out y); assert [pY]: y == 1; };
axiom [B]: c == 1;
procedure q(out r : int) spec { ensures [qR]: r == 1; } {
  r := c;
};
#end

/--
info: warning: Procedure 'p' is moved after axiom 'B', into a procedure block with the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
program Core;

function c () : int;
axiom [B]: c == 1;
rec procedure p (out y : int)
{
  call q(out y);
  assert [pY]: y == 1;
}
procedure q (out r : int)
spec {
  ensures [qR]: r == 1;
  } {
  r := c;
};

pY ✅ pass
qR ✅ pass
-/
#guard_msgs in
#eval migrateAndVerify defect2AxiomPgm

/-- Defect 3: `Ping` and `Pong` call each other. -/
def defect3Pgm : StrataDDM.Program :=
#strata
program Core;
procedure Ping(n : int, out r : int)
spec { requires int.ge(n, 0); ensures int.ge(r, 0); } {
  if (int.gt(n, 0)) {
    call Pong(int.sub(n, 1), out r);
  } else {
    r := 0;
  }
};
procedure Pong(n : int, out r : int)
spec { requires int.ge(n, 0); ensures int.ge(r, 0); } {
  if (int.gt(n, 0)) {
    call Ping(int.sub(n, 1), out r);
  } else {
    r := 1;
  }
};
#end

/--
info: program Core;

rec procedure Ping (n : int, out r : int)
spec {
  requires [Ping_requires_0]: int.ge(n, 0);
  ensures [Ping_ensures_1]: int.ge(r, 0);
  } {
  if (int.gt(n, 0)) {
    call Pong(int.sub(n, 1), out r);
  } else {
    r := 0;
  }
}
procedure Pong (n : int, out r : int)
spec {
  requires [Pong_requires_0]: int.ge(n, 0);
  ensures [Pong_ensures_1]: int.ge(r, 0);
  } {
  if (int.gt(n, 0)) {
    call Ping(int.sub(n, 1), out r);
  } else {
    r := 1;
  }
};

$__callElimAssert_Pong_requires_0_2 ✅ pass
Ping_ensures_1 ✅ pass
$__callElimAssert_Ping_requires_0_6 ✅ pass
Pong_ensures_1 ✅ pass
-/
#guard_msgs in
#eval migrateAndVerify defect3Pgm

/-- `p` calls `q`, placed after the axiom `B`, and asserts what `B` states. -/
def directPgm : StrataDDM.Program :=
#strata
program Core;
const c : int;
procedure p(out y : int) { call q(out y); assert [direct]: c == 1; };
axiom [B]: c == 1;
procedure q(out r : int) { r := 0; };
#end

-- Migrated, `p` follows `B` and assumes it: `direct` is ✅.
/--
info: warning: Procedure 'p' is moved after axiom 'B', into a procedure block with the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
program Core;

function c () : int;
axiom [B]: c == 1;
rec procedure p (out y : int)
{
  call q(out y);
  assert [direct]: c == 1;
}
procedure q (out r : int)
{
  r := 0;
};

direct ✅ pass
-/
#guard_msgs in
#eval migrateAndVerify directPgm

/-- `directPgm` with `q` placed first, so that `p` calls no later procedure and stays before
    `B`, the place the migration moves it from in `directPgm`. -/
def directUnmovedPgm : StrataDDM.Program :=
#strata
program Core;
const c : int;
procedure q(out r : int) { r := 0; };
procedure p(out y : int) { call q(out y); assert [direct]: c == 1; };
axiom [B]: c == 1;
#end

-- `p` does not assume `B`: `direct` is not proved. The verdict is ❓, not ❌: the same assertion
-- is ❌ without the call to `q`, whose counterexample is not confirmed through the call.
/--
info: direct ❓ unknown
-/
#guard_msgs in
#eval verifyAsIs directUnmovedPgm

/-- `p` calls `r`, placed after `q`, which calls nothing; `s` calls the earlier `q`. -/
def betweenPgm : StrataDDM.Program :=
#strata
program Core;
procedure p() { call r(); };
procedure q() { assert [qa]: true; };
function k() : int { 0 }
procedure r() { assert [ra]: true; };
procedure s() { call q(); };
#end

-- `p`, `q` and `r` become one block, placed at `r`'s position after `k`; `s` does not move.
/--
info: program Core;

function k () : int {
  0
}
rec procedure p ()
{
  call r();
}
procedure q ()
{
  assert [qa]: true;
}
procedure r ()
{
  assert [ra]: true;
};
procedure s ()
{
  call q();
};

qa ✅ pass
ra ✅ pass
-/
#guard_msgs in
#eval migrateAndVerify betweenPgm

/-- A program without calls to later procedures, with a procedure block. -/
def orderedPgm : StrataDDM.Program :=
#strata
program Core;
procedure a() { };
axiom [X]: true;
rec procedure b(n : int) { if (int.gt(n, 0)) { call c(int.sub(n, 1)); } }
procedure c(n : int) { if (int.gt(n, 0)) { call b(int.sub(n, 1)); } };
procedure d() { call a(); };
#end

-- The migration returns it unchanged, with no warning.
#guard
  let p := _root_.Core.TestUtil.translateWithMetaData orderedPgm
  _root_.Core.Program.blockForwardCalls p == (p, [])

-- So is `orderedPgm` with its block `b`, `c` tagged `other`, not by its first member's name.
#guard
  let p := _root_.Core.TestUtil.translateWithMetaData orderedPgm
  let p := { p with decls := p.decls.map fun d =>
    if d.procBlockTag?.isSome then d.withProcBlockTag "other" else d }
  p.decls.filterMap (·.procBlockTag?) == ["other", "other"] &&
    _root_.Core.Program.blockForwardCalls p == (p, [])

-- `Core.verify` migrates only with `migrateDeclOrder` (`--migrate-decl-order`). Without it,
-- defect 2's axiom program is rejected:
/--
error: ❌ Type checking error.
Procedure 'p' calls procedure 'q', which is declared later, outside a common procedure block: place 'q' before 'p', or put both in one `rec procedure` block. A program written when calls to later procedures were accepted can be migrated with `--migrate-decl-order`.
-/
#guard_msgs in
#eval Core.verify defect2AxiomPgm

-- With it, the program is migrated, the warning printed, and the program verified.
/--
info: warning: Procedure 'p' is moved after axiom 'B', into a procedure block with the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
[Strata.Core] Type checking succeeded.

---
info:
Obligation: pY
Property: assert
Result: ✅ pass

Obligation: qR
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify defect2AxiomPgm
  (options := { _root_.Core.VerifyOptions.default with migrateDeclOrder := true })

-- The type-check-only path and `typeCheckAndEval` migrate too, with the warning in the type
-- checker's log. The program of `typeCheckAndEval` is translated without source metadata, so
-- its warning has no position; the test of `.quiet` below checks one.
/--
info: warning: Procedure 'p' is moved after axiom 'B', into a procedure block with the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
[Strata.Core] Type checking succeeded.

type check: ok
warning: Procedure 'p' is moved after axiom 'B', into a procedure block with the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
[Strata.Core] Type checking succeeded.

type check and eval: ok
-/
#guard_msgs in
#eval show IO Unit from do
  let options := { _root_.Core.VerifyOptions.default with migrateDeclOrder := true }
  match Strata.typeCheck Inhabited.default defect2AxiomPgm options with
  | .ok _ => IO.println "type check: ok"
  | .error e => IO.println s!"type check: {e.message}"
  match _root_.Core.typeCheckAndEval options
      (_root_.Core.TestUtil.translate defect2AxiomPgm) with
  | .ok _ => IO.println "type check and eval: ok"
  | .error e => IO.println s!"type check and eval: {e.message}"

/-- Verify `src` with migration under a `.quiet` pipeline context, printing the verdicts and
    the context's diagnostics. -/
def verifyQuiet (src : String) (heapApi : Bool) : IO Unit := do
  let ictx := StrataDDM.Parser.stringInputContext ⟨"migrate"⟩ src
  let dialects :=
    StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, _root_.Strata.Core]
  let p ← StrataDDM.Elab.parseStrataProgramFromDialect dialects "Core" ictx
  let pctx ← Strata.Pipeline.PipelineContext.create (outputMode := .quiet)
  let rs ← Core.verify p ictx
    { _root_.Core.VerifyOptions.quiet with migrateDeclOrder := true, heapApi := heapApi }
    (pipelineCtx := some pctx)
  for r in rs do IO.println s!"{r.obligation.label} {r.formatOutcome}"
  for m in ← pctx.getMessages do IO.println s!"diagnostic: {m.kind} {m.message.message}"

-- Under `.quiet` the warning is still written, with the moved procedure's source position, and
-- it is a diagnostic of the pipeline context.
/--
info: warning: migrate(1, (0-48)) Procedure 'p' is moved after axiom 'bad', into a procedure block with the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
pf ✅ pass
diagnostic: warning Procedure 'p' is moved after axiom 'bad', into a procedure block with the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
-/
#guard_msgs in
#eval verifyQuiet (heapApi := false)
  "procedure p() { call q(); assert [pf]: false; };\naxiom [bad]: false;\nprocedure q() {};\n"

-- The same for a heap source, which is migrated before its elaboration.
/--
info: warning: migrate(1, (0-81)) Procedure 'p' is moved after axiom 'bad', into a procedure block with the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
pf ✅ pass
diagnostic: warning Procedure 'p' is moved after axiom 'bad', into a procedure block with the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
-/
#guard_msgs in
#eval verifyQuiet (heapApi := true)
  "procedure p(inout h : Heap, r : Ref) { call q(inout h, r); assert [pf]: false; };\n\
    axiom [bad]: false;\nprocedure q(inout h : Heap, r : Ref) {};\nconst counter : Field int;\n"

end Strata.MigrateProcedureOrderTest
