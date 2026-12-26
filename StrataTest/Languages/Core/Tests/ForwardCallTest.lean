/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Calls to later procedures

A procedure calls only itself, the procedures placed before it, and the members of its own
procedure block (`rec procedure … procedure …;`). The type checker rejects a call to a procedure
placed later outside a common procedure block.

* `f` calls `g`, placed after it: rejected.
* The same program with `g` before `f`: accepted, and `g`'s postcondition is proved.
* Two procedures that call each other outside a block: rejected (inside a block they verify,
  see `ProcBlockTest`).
* Two procedures with the same block tag split by a function: the call to the later one is
  rejected.
* The last member of a procedure block calls the procedure declared right after the block:
  rejected. -/

meta section
open StrataDDM (Program)

namespace Strata.ForwardCallTest

def laterCalleePgm : Program :=
#strata
program Core;
procedure f(out y : int) { call g(out y); };
function h(x : int) : int { x }
procedure g(out r : int) spec { ensures r == h(0); } { r := 0; };
#end

/--
error: ❌ Type checking error.
Procedure 'f' calls procedure 'g', which is declared later, outside a common procedure block: place 'g' before 'f', or put both in one `rec procedure` block. A program written when calls to later procedures were accepted can be migrated with `--migrate-decl-order`.
-/
#guard_msgs in
#eval Core.verify laterCalleePgm

def earlierCalleePgm : Program :=
#strata
program Core;
function h(x : int) : int { x }
procedure g(out r : int) spec { ensures r == h(0); } { r := 0; };
procedure f(out y : int) { call g(out y); };
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: g_ensures_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify earlierCalleePgm

def mutualOutsideBlockPgm : Program :=
#strata
program Core;
procedure Ping(n : int, out r : int)
{
  if (int.gt(n, 0)) { call Pong(int.sub(n, 1), out r); } else { r := 0; }
};
procedure Pong(n : int, out r : int)
{
  if (int.gt(n, 0)) { call Ping(int.sub(n, 1), out r); } else { r := 1; }
};
#end

/--
error: ❌ Type checking error.
Procedure 'Ping' calls procedure 'Pong', which is declared later, outside a common procedure block: place 'Pong' before 'Ping', or put both in one `rec procedure` block. A program written when calls to later procedures were accepted can be migrated with `--migrate-decl-order`.
-/
#guard_msgs in
#eval Core.verify mutualOutsideBlockPgm

/-- A procedure block whose members are split by a function: the translation of a block of
    `Ping` and `Pong`, with the function `h` moved between them. Both keep the tag `Ping`, but
    they are no longer consecutive, so `Ping`'s call to `Pong` is a call to a later procedure. -/
def splitBlockPgm : Program :=
#strata
program Core;
function h(x : int) : int { x }
rec procedure Ping(n : int, out r : int)
{
  if (int.gt(n, 0)) { call Pong(int.sub(n, 1), out r); } else { r := 0; }
}
procedure Pong(n : int, out r : int)
{
  if (int.gt(n, 0)) { call Ping(int.sub(n, 1), out r); } else { r := 1; }
};
#end

/--
info: tags: [none, (some Ping), (some Ping)]
rejected: the call from Ping to the later Pong
-/
#guard_msgs in
#eval show IO Unit from do
  let p := (TransM.run Inhabited.default (translateProgram splitBlockPgm)).fst
  IO.println s!"tags: {p.decls.map (·.procBlockTag?)}"
  let split : _root_.Core.Program := { decls := match p.decls with
    | [h, ping, pong] => [ping, h, pong]
    | ds => ds }
  match _root_.Core.typeCheck .quiet split with
  | .ok _ => IO.println "accepted"
  | .error e =>
    if (toString e).contains "Procedure 'Ping' calls procedure 'Pong', which is declared later" then
      IO.println "rejected: the call from Ping to the later Pong"
    else IO.println s!"error: {e}"

/-- The last member of the block `Ping`, `Pong` calls `After`, declared right after the block. -/
def afterBlockPgm : Program :=
#strata
program Core;
rec procedure Ping(n : int, out r : int)
{
  if (int.gt(n, 0)) { call Pong(int.sub(n, 1), out r); } else { r := 0; }
}
procedure Pong(n : int, out r : int)
{
  if (int.gt(n, 0)) { call Ping(int.sub(n, 1), out r); } else { call After(out r); }
};
procedure After(out r : int) { r := 1; };
#end

/--
error: ❌ Type checking error.
Procedure 'Pong' calls procedure 'After', which is declared later, outside a common procedure block: place 'After' before 'Pong', or put both in one `rec procedure` block. A program written when calls to later procedures were accepted can be migrated with `--migrate-decl-order`.
-/
#guard_msgs in
#eval Core.verify afterBlockPgm

end Strata.ForwardCallTest
