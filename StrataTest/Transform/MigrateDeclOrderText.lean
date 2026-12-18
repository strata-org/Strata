/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.MigrateDeclOrderText
meta import Strata.Cli.CoreCommands
meta import StrataDDM.Elab
meta import StrataDDM.BuiltinDialects.Init

/-! # Migrating the declaration order of a program's text

`Core.migrateDeclOrderText` (`strata migrateDeclOrder`) rewrites the text of a program as
`--migrate-decl-order` migrates it, keeping its comments and layout. Each test prints the
warnings and the rewritten text, then checks that:

* the text parses and verifies without `--migrate-decl-order`, with the verdicts printed;
* these verdicts are those of the input verified with `--migrate-decl-order`;
* rewriting the text again changes nothing.

The programs are those of `StrataTest/Languages/Core/Tests/MigrateProcedureOrderTest.lean`,
written as text, then programs with comments between and inside declarations, a procedure block
in a span, a program without calls to later procedures (returned byte-identical), a heap
source, a block command and a procedure that calls nothing moved past an axiom, and a comment
after a declaration on its line. -/

meta section

namespace Strata.MigrateDeclOrderTextTest

private def dialects : StrataDDM.Elab.LoadedDialects :=
  StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, _root_.Strata.Core]

private def parse (src : String) : IO (StrataDDM.Program × Lean.Parser.InputContext) := do
  let ictx := StrataDDM.Parser.stringInputContext ⟨"migrate"⟩ src
  return (← StrataDDM.Elab.parseStrataProgramFromDialect dialects "Core" ictx, ictx)

/-- `src` rewritten by `Core.migrateDeclOrderFile`, which `strata migrateDeclOrder` runs, with the
    lines of its warnings, or its error. -/
private def rewriteOrError (src : String) (heapApi : Bool) :
    IO (Except String (String × List String)) := do
  let (p, _) ← parse src
  _root_.Core.migrateDeclOrderFile (fun t => do return (← parse t).1) p src "migrate" heapApi

private def rewrite (src : String) (heapApi : Bool) : IO (String × List String) := do
  match ← rewriteOrError src heapApi with
  | .ok r => return r
  | .error e => throw (IO.userError e)

private def verdicts (src : String) (heapApi migrate : Bool) : IO (List String) := do
  let (p, ictx) ← parse src
  let rs ← Core.verify p ictx
    { _root_.Core.VerifyOptions.quiet with heapApi := heapApi, migrateDeclOrder := migrate }
  return rs.toList.map fun r => s!"{r.obligation.label} {r.formatOutcome}"

/-- Rewrite `src`, print the warnings and the text, verify the text, and compare. The
    verification of `src` with `--migrate-decl-order` writes the warnings again, with their
    positions in `src`. -/
private def check (src : String) (heapApi : Bool := false) : IO Unit := do
  let (out, warnings) ← rewrite src heapApi
  for w in warnings do IO.println w
  IO.println out
  let after ← verdicts out heapApi false
  for v in after do IO.println v
  IO.println s!"verdicts of --migrate-decl-order: {after == (← verdicts src heapApi true)}"
  IO.println s!"idempotent: {(← rewrite out heapApi).1 == out}"

/-! ## The programs of the migration tests -/

/-- Defect 1: `f` calls `g`, placed after the non-terminating `bad`. -/
private def defect1 : String :=
"datatype L { Nil(), Cons(hd : int, tl : L) };
procedure f(x : int) spec { ensures [f_goal]: x == 7; } {
  var y : int;
  call g(out y);
};
rec function bad(@[cases] l : L) : int { int.add(bad(l), 1) };
procedure g(out r : int)
spec { ensures [g_post]: r == bad(Nil()); } {
  r := bad(Nil());
};
"

/--
info: datatype L { Nil(), Cons(hd : int, tl : L) };
rec function bad(@[cases] l : L) : int { int.add(bad(l), 1) };
procedure g(out r : int)
spec { ensures [g_post]: r == bad(Nil()); } {
  r := bad(Nil());
};
procedure f(x : int) spec { ensures [f_goal]: x == 7; } {
  var y : int;
  call g(out y);
};

bad_terminates_0 ❓ unknown
g_post ✅ pass
f_goal ✅ pass
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check defect1

/-- Defect 2: `f` calls `g`, placed after `h`, which `g`'s contract uses. -/
private def defect2 : String :=
"procedure f(out y : int) { call g(out y); };
function h(x : int) : int { x }
procedure g(out r : int) spec { ensures r == h(0); } { r := 0; };
"

/--
info: function h(x : int) : int { x }
procedure g(out r : int) spec { ensures r == h(0); } { r := 0; };
procedure f(out y : int) { call g(out y); };

g_ensures_0 ✅ pass
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check defect2

/-- Defect 2's axiom program: `q`'s postcondition holds by `B`, placed after `p`, which calls
    `q`. -/
private def defect2Axiom : String :=
"const c : int;
procedure p(out y : int) { call q(out y); assert [pY]: y == 1; };
axiom [B]: c == 1;
procedure q(out r : int) spec { ensures [qR]: r == 1; } {
  r := c;
};
"

/--
info: warning: migrate(2, (0-65)) Procedure 'p' is moved after axiom 'B', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
const c : int;
axiom [B]: c == 1;
procedure q(out r : int) spec { ensures [qR]: r == 1; } {
  r := c;
};
procedure p(out y : int) { call q(out y); assert [pY]: y == 1; };

qR ✅ pass
pY ✅ pass
warning: migrate(2, (0-65)) Procedure 'p' is moved after axiom 'B', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check defect2Axiom

/-- Defect 3: `Ping` and `Pong` call each other. -/
private def defect3 : String :=
"procedure Ping(n : int, out r : int)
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
"

/--
info: rec procedure Ping(n : int, out r : int)
spec { requires int.ge(n, 0); ensures int.ge(r, 0); } {
  if (int.gt(n, 0)) {
    call Pong(int.sub(n, 1), out r);
  } else {
    r := 0;
  }
}
procedure Pong(n : int, out r : int)
spec { requires int.ge(n, 0); ensures int.ge(r, 0); } {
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
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check defect3

/-- `p` calls `q`, placed after the axiom `B`, and asserts what `B` states. -/
private def direct : String :=
"const c : int;
procedure p(out y : int) { call q(out y); assert [direct]: c == 1; };
axiom [B]: c == 1;
procedure q(out r : int) { r := 0; };
"

/--
info: warning: migrate(2, (0-69)) Procedure 'p' is moved after axiom 'B', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
const c : int;
axiom [B]: c == 1;
procedure q(out r : int) { r := 0; };
procedure p(out y : int) { call q(out y); assert [direct]: c == 1; };

direct ✅ pass
warning: migrate(2, (0-69)) Procedure 'p' is moved after axiom 'B', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check direct

/-- `p` calls `r`, placed after `q`, which calls nothing; `s` calls the earlier `q`. -/
private def between : String :=
"procedure p() { call r(); };
procedure q() { assert [qa]: true; };
function k() : int { 0 }
procedure r() { assert [ra]: true; };
procedure s() { call q(); };
"

/--
info: function k() : int { 0 }
procedure r() { assert [ra]: true; };
procedure p() { call r(); };
procedure q() { assert [qa]: true; };
procedure s() { call q(); };

ra ✅ pass
qa ✅ pass
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check between

/-! ## Comments -/

/-- `defect2Axiom` with comments before, between, inside and after the declarations. -/
private def commented : String :=
"// Before the first declaration: stays at the top.
const c : int;
/* Owned by p, which follows. */
procedure p(out y : int) {
  // Inside p.
  call q(out y);
  assert [pY]: y == 1;
};
// Owned by B.
axiom [B]: c == 1; // After B on its line, before q: owned by q.
procedure q(out r : int) spec { ensures [qR]: r == 1; } {
  r := c; /* Inside q. */
};
// Owned by s, after the span: does not move.
procedure s() { };
// At the end of the file.
"

-- Each comment moves with the declaration that follows it, the whitespace before it stays in
-- place (so the comment owned by `p` now follows `q` on its line, and the comment after `B` on its
-- line now starts the line after `B`).
/--
info: warning: migrate((4, 0)-(8, 2)) Procedure 'p' is moved after axiom 'B', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
// Before the first declaration: stays at the top.
const c : int;
// Owned by B.
axiom [B]: c == 1;
// After B on its line, before q: owned by q.
procedure q(out r : int) spec { ensures [qR]: r == 1; } {
  r := c; /* Inside q. */
}; /* Owned by p, which follows. */
procedure p(out y : int) {
  // Inside p.
  call q(out y);
  assert [pY]: y == 1;
};
// Owned by s, after the span: does not move.
procedure s() { };
// At the end of the file.

qR ✅ pass
pY ✅ pass
warning: migrate((4, 0)-(8, 2)) Procedure 'p' is moved after axiom 'B', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check commented

/-- A procedure block `b`, `c` between `a` and its later callee `d` stays a block, with the
    comments inside it. -/
private def withBlock : String :=
"procedure a() { call d(); };
// Owned by the block's first member.
rec /* After rec. */ procedure b(n : int) { if (int.gt(n, 0)) { call c(int.sub(n, 1)); } }
// Owned by c.
procedure c(n : int) { if (int.gt(n, 0)) { call b(int.sub(n, 1)); } }
// Before the block's `;`.
;
function k() : int { 0 }
procedure d() { assert [da]: true; };
"

/--
info: function k() : int { 0 }
procedure d() { assert [da]: true; };
procedure a() { call d(); };
// Owned by the block's first member.
rec /* After rec. */ procedure b(n : int) { if (int.gt(n, 0)) { call c(int.sub(n, 1)); } }
// Owned by c.
procedure c(n : int) { if (int.gt(n, 0)) { call b(int.sub(n, 1)); } }
// Before the block's `;`.
;

da ✅ pass
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check withBlock

/-! ## Programs the migration leaves unchanged -/

/-- A program without calls to later procedures, with a procedure block and comments. -/
private def ordered : String :=
"procedure a() { };  // a
axiom [X]: true;
/* the block */ rec procedure b(n : int) { if (int.gt(n, 0)) { call c(int.sub(n, 1)); } }
procedure c(n : int) { if (int.gt(n, 0)) { call b(int.sub(n, 1)); } };
procedure d() { call a(); };"

-- It comes back byte-identical, with no warning.
/-- info: true -/
#guard_msgs in
#eval do IO.println ((← rewrite ordered false) == (ordered, []))

/-! ## A heap source -/

-- A heap source is migrated before its elaboration, from the same translated program.
/--
info: warning: migrate(1, (0-81)) Procedure 'p' is moved after axiom 'bad', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
axiom [bad]: false;
procedure q(inout h : Heap, r : Ref) {};
procedure p(inout h : Heap, r : Ref) { call q(inout h, r); assert [pf]: false; };
const counter : Field int;

pf ✅ pass
warning: migrate(1, (0-81)) Procedure 'p' is moved after axiom 'bad', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check (heapApi := true)
  "procedure p(inout h : Heap, r : Ref) { call q(inout h, r); assert [pf]: false; };\n\
    axiom [bad]: false;\nprocedure q(inout h : Heap, r : Ref) {};\nconst counter : Field int;\n"

/-! ## Top-level block commands

A top-level block command `{ … };` is translated to a procedure without a name, which no
procedure calls: in a span, the migration places it outside any block, as a command. -/

/-- A block command between `p` and its later callee `q`. -/
private def blockBetween : String :=
"procedure p() { call q(); };
{ assert [blk]: true; };
procedure q() { assert [qa]: true; };
"

/--
info: procedure q() { assert [qa]: true; };
procedure p() { call q(); };
{ assert [blk]: true; };

qa ✅ pass
blk ✅ pass
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check blockBetween

/-- A block command that calls the later `q`. -/
private def blockCalls : String :=
"{ call q(); assert [blk]: true; };
procedure q() { assert [qa]: true; };
"

/--
info: procedure q() { assert [qa]: true; };
{ call q(); assert [blk]: true; };

qa ✅ pass
blk ✅ pass
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check blockCalls

/-- Two block commands between `p` and its later callee `q`: both are procedures without a
    name, placed after `q` and `p`, in their order, as commands. The type checker rejects two
    block commands in one program (both procedures are named `""`), with or without the
    migration, so the test prints the rewritten text, rewrites it again, and prints the
    verification errors of the input under `--migrate-decl-order` and of the text without it. -/
private def twoBlocks : String :=
"procedure p() { call q(); };
{ assert [a]: true; };
{ assert [b]: true; };
procedure q() { assert [qa]: true; };
"

/--
info: procedure q() { assert [qa]: true; };
procedure p() { call q(); };
{ assert [a]: true; };
{ assert [b]: true; };
idempotent: true
input, migrated: migrate(3, (0-22)) ❌ Type checking error.
Error in procedure : a declaration of this name already exists.
text: migrate(4, (0-22)) ❌ Type checking error.
Error in procedure : a declaration of this name already exists.
-/
#guard_msgs in
#eval do
  let (out, _) ← rewrite twoBlocks false
  IO.print out
  IO.println s!"idempotent: {(← rewrite out false) == (out, [])}"
  let err (src : String) (migrate : Bool) : IO String := do
    try return s!"{← verdicts src false migrate}" catch e => return s!"{e}"
  IO.println s!"input, migrated: {← err twoBlocks true}"
  IO.println s!"text: {← err out false}"

-- With `q` placed first and the block after the procedures it calls, no declaration is in a span,
-- and the program comes back unchanged.
/-- info: true -/
#guard_msgs in
#eval do
  let moved := "procedure q() { assert [qa]: true; };\nprocedure p() { call q(); };\n\
    { call q(); assert [blk]: true; };\n"
  IO.println ((← rewrite moved false) == (moved, []))

/-- A block command in a span, before the axiom `ca`: it moves after `ca`, and its warning
    names it as the block command. -/
private def blockPastAxiom : String :=
"const c : int;
procedure p() { call q(); };
{ assert [cpos]: int.gt(c, 0); };
axiom [ca]: int.gt(c, 0);
procedure q() { };
"

/--
info: warning: migrate(2, (0-28)) Procedure 'p' is moved after axiom 'ca', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
warning: migrate(3, (0-33)) The block command is moved after axiom 'ca', to the end of its span: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
const c : int;
axiom [ca]: int.gt(c, 0);
procedure q() { };
procedure p() { call q(); };
{ assert [cpos]: int.gt(c, 0); };

cpos ✅ pass
warning: migrate(2, (0-28)) Procedure 'p' is moved after axiom 'ca', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
warning: migrate(3, (0-33)) The block command is moved after axiom 'ca', to the end of its span: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check blockPastAxiom

/-! ## Warnings of procedures that call nothing in their span -/

/-- `R` calls nothing and moves past `A` to the end of the span; `P` moves next to `Q`, which it
    calls. -/
private def callsNothing : String :=
"const c : int;
procedure P() { call Q(); };
procedure R() { assert [rc]: int.gt(c, 0); };
axiom [A]: int.gt(c, 0);
procedure Q() { };
"

/--
info: warning: migrate(2, (0-28)) Procedure 'P' is moved after axiom 'A', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
warning: migrate(3, (0-45)) Procedure 'R' is moved after axiom 'A', to the end of its span: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
const c : int;
axiom [A]: int.gt(c, 0);
procedure Q() { };
procedure P() { call Q(); };
procedure R() { assert [rc]: int.gt(c, 0); };

rc ✅ pass
warning: migrate(2, (0-28)) Procedure 'P' is moved after axiom 'A', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
warning: migrate(3, (0-45)) Procedure 'R' is moved after axiom 'A', to the end of its span: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check callsNothing

/-! ## A comment after a declaration on its line -/

/-- `// note` after `p` on its line: it moves with `B`, and each declaration still starts on a
    line of its own. -/
private def trailingComment : String :=
"procedure p() { call q(); }; // note
axiom [B]: true;
procedure q() { };
"

/--
info: warning: migrate(1, (0-28)) Procedure 'p' is moved after axiom 'B', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
// note
axiom [B]: true;
procedure q() { };
procedure p() { call q(); };

warning: migrate(1, (0-28)) Procedure 'p' is moved after axiom 'B', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
verdicts of --migrate-decl-order: true
idempotent: true
-/
#guard_msgs in
#eval check trailingComment

/-! ## Line endings -/

/-- `direct` with CRLF line endings. -/
private def directCrlf : String :=
  "const c : int;\r\nprocedure p(out y : int) { call q(out y); assert [direct]: c == 1; };\r\n\
    axiom [B]: c == 1;\r\nprocedure q(out r : int) { r := 0; };\r\n"

-- `Core.migrateDeclOrderFile` (the `strata migrateDeclOrder` command) keeps the CRLF line
-- endings, and positions the warning in the text as read: `p` starts at line 2, column 0.
/--
info: warning: migrate(2, (0-69)) Procedure 'p' is moved after axiom 'B', next to the procedures it calls: its obligations now assume them, so its verdicts may change (for example from ❌ to ✅).
const c : int;␍
axiom [B]: c == 1;␍
procedure q(out r : int) { r := 0; };␍
procedure p(out y : int) { call q(out y); assert [direct]: c == 1; };␍
-/
#guard_msgs in
#eval show IO Unit from do
  let (out, warnings) ← rewrite directCrlf false
  for w in warnings do IO.println w
  IO.print (out.replace "\r" "␍")

/-- `trailingComment` with CRLF line endings: the line break left in `p`'s place is `\r\n` too. -/
private def trailingCommentCrlf : String :=
  "procedure p() { call q(); }; // note\r\naxiom [B]: true;\r\nprocedure q() { };\r\n"

/--
info: // note␍
axiom [B]: true;␍
procedure q() { };␍
procedure p() { call q(); };␍
bare LF: false
-/
#guard_msgs in
#eval show IO Unit from do
  let (out, _) ← rewrite trailingCommentCrlf false
  IO.print (out.replace "\r" "␍")
  IO.println s!"bare LF: {(out.replace "\r\n" "").contains '\n'}"

/-! ## Parse errors -/

-- `strata migrateDeclOrder` parses with `Strata.Cli.parseStrataProgramHinted`, as `verify` and
-- `transform` do: with the heap API off, a parse error on a heap spelling gets the quoting hint.
/--
info: hint: true
-/
#guard_msgs in
#eval show IO Unit from do
  let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
  try
    let _ ← Strata.Cli.parseStrataProgramHinted fm "hint.core.st"
      "program Core;\nconst Ref.null : Ref;\n" false
    IO.println "parsed"
  catch e =>
    let hint := "Ref.null is hosted heap vocabulary: write |Ref.null| to use it as your own name"
    IO.println s!"hint: {(toString e).contains hint}"

end Strata.MigrateDeclOrderTextTest
