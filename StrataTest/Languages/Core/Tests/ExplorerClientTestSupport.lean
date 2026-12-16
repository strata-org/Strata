/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataTest.Languages.Core.Tests.SymExecTestSupport
public import StrataDDM.Integration.Lean.HashCommands

/-! # Helpers and programs shared by the explorer-client tests

Running a procedure with a client (`runWith`), a client that logs what the explorer tells it at
each step and merge beyond the program text (`logger`, `printLogs`), and the programs
`ExplorerClientTest` runs.
-/

meta section

public section

namespace ExplorerClientTestSupport

open Core Core.SymExec Lambda Imperative SymExecTestSupport

/-! ## Helpers -/

/-- `p` run with client `cl` (and start state `start?`, if given) under merge policy `pol` and
    configuration `cfg`, with at most 10000 steps in total and 1000 per path. -/
def runWith {σ : Type} (p : Option Procedure) (cl : ExplorerClient σ)
    (pol : MergePolicy := .never) (cfg : ExploreCfg := {}) (start? : Option σ := none) :
    Option (Explored σ) :=
  p.map (exploreProcWith cfg 10000 1000 Core.Factory · cl start? (pol := pol))

/-- Text of a Core expression or command on one line. -/
def flat {α : Type} [Std.ToFormat α] (a : α) : String :=
  let s := (toString (Std.format a)).map fun c => if c.isWhitespace then ' ' else c
  " ".intercalate ((s.splitOn " ").filter (!·.isEmpty))

/-- Definitions, oldest first, in Core's text. -/
def defLines (ds : List Def) : String :=
  ", ".intercalate (ds.reverse.map fun d => s!"{flat d.sym} := {flat d.value}")

/-- What the explorer told the client about one outcome, beyond the program text: the symbols
    the step created, the definitions it made, the branch it evaluated (`fork` or `decided`, its
    guard over symbols, the side this outcome took, its region and what the region writes), the
    regions whose end it reached, and why it stopped. Empty if none. -/
def events (i : StepInfo) : List String :=
  (if i.created.isEmpty then [] else [s!"new {" ".intercalate (i.created.map flat)}"]) ++
  (if i.defs.isEmpty then [] else [s!"define {defLines i.defs}"]) ++
  (match i.branch? with
   | some b =>
     let side := match b.side with | .thenSide => "then" | .elseSide => "else"
     let writes := if b.writes.isEmpty then "" else
       s!"; writes {" ".intercalate (b.writes.map (·.name))}"
     let kind := if b.forked then "fork" else "decided"
     [s!"{kind} {flat b.guard}: {side} (region {b.region}{writes})"]
   | none => []) ++
  (if i.left.isEmpty then [] else [s!"left {" ".intercalate (i.left.map toString)}"]) ++
  (match i.stopped? with
   | some r => [s!"stopped ({r})"]
   | none => [])

/-- A client that logs what the explorer tells it: the formals' entry symbols, each step's
    `events`, and each merge, as the merge's guard and definitions and, where the two sides'
    logs differ, the events each side logged after the part both share. -/
def logger : ExplorerClient (Array String) where
  init formals :=
    #[s!"entry: {", ".intercalate (formals.map fun (x, v) => s!"{x.name} = {flat v}")}"]
  step := some fun i log => log ++ (events i).toArray
  merge m a b :=
    let shared := ((a.toList.zip b.toList).takeWhile fun (x, y) => x == y).length
    let side (name : String) (l : Array String) : Array String :=
      #[s!"  {name}: {", ".intercalate (l.extract shared l.size).toList}"]
    let sides := if a == b then #[] else side "then" a ++ side "else" b
    let defs := if m.defs.isEmpty then "" else s!", define {defLines m.defs}"
    ((a.extract 0 shared).push s!"merge on {flat m.guard}{defs}") ++ sides

/-- Print each path that ended: its node and status, then, one per line, the `logger` log and
    the variables of the run's entry (`Result.entry`) whose value at the path's end differs from
    their entry value. -/
def printLogs (r : Option (Explored (Array String))) : IO Unit :=
  match r with
  | none => IO.println "no result"
  | some r => for e in r.ended do
      let changed := r.result.entry.filterMap fun (x, v0) =>
        match e.env.store.get x with
        | some v => if flat v == flat v0 then none else some s!"{x.name} = {flat v}"
        | none => none
      let fin := if changed.isEmpty then [] else [s!"end: {", ".intercalate changed}"]
      IO.println s!"path {e.node} {statusName e.status}"
      for l in e.client.toList ++ fin do IO.println s!"  {l}"
where
  statusName : NodeStatus → String
    | .finished => "finished"
    | .stopped r => s!"stopped ({r})"
    | .outOfWork => "outOfWork"
    | .overPathLimit => "overPathLimit"
    | .unmatchedExit l => s!"unmatchedExit {l}"

    | .infeasible l => s!"infeasible {l}"
    | .joined => "joined"
    | .forked => "forked"
    | .running => "running"

/-- The value of `x` in the store of each path that ended, in Core's text. -/
def endValues {σ : Type} (r : Option (Explored σ)) (x : String) : List String :=
  match r with
  | none => ["no result"]
  | some r => r.ended.toList.map fun e =>
      ((e.env.store.get ⟨x, ()⟩).map flat).getD "unbound"

/-- The definitions (`PathState.defs`) of each path that ended, oldest first, in Core's text. -/
def endJoinDefs {σ : Type} (r : Option (Explored σ)) : List (List String) :=
  match r with
  | none => [["no result"]]
  | some r => r.ended.toList.map fun e =>
      e.st.defs.reverse.map fun d => s!"{flat d.sym} := {flat d.value}"

/-- A summary of a path tree: the obligations, each node's status, the paths that finished, the
    merges, the checks no path reached, and the refused forks and merges. -/
def shape (r : Result) : String × List String × Nat × Nat × Nat × Nat × Nat :=
  (oblLines r.obligations, r.nodes.toList.map (printLogs.statusName ·.status), r.finished,
    r.merges, r.unreached.length, r.joinsNotOpened, r.mergesRefused)

/-! ## Programs -/

/-- A procedure with a `havoc`, a branch on its input, and a check after the branch. -/
def example1 := procOf <|
#strata
program Core;
procedure P(x : int, out r : int) {
  var s : int := 0;
  havoc s;
  if (int.gt(x, 0)) { r := s; } else { r := 0; }
  assert [ok]: int.ge(r, 0);
};
#end

/-- Three branches in a row, each on a variable the one before may write: a fork on `s`, then
    branches on `x` and `y` that each path decides. -/
def chainedBranches := procOf <|
#strata
program Core;
procedure P(s : bool, out x : int, out y : int, out z : int) {
  x := 0; y := 0; z := 0;
  if (s) { x := 1; }
  if (x == 0) { y := 1; }
  if (y == 0) { z := 1; }
  assert [sink]: int.ge(z, 0);
};
#end

/-- A procedure that assigns a value larger than the explorer names (`nameValue`), twice. -/
def bigAssign := procOf <|
#strata
program Core;
procedure P(x : int, out r : int, out q : int) {
  r := int.add(int.add(int.add(int.add(int.add(int.add(int.add(x, 1), 2), 3), 4), 5), 6), 7);
  q := int.add(int.add(int.add(int.add(int.add(int.add(int.add(x, 1), 2), 3), 4), 5), 6), 7);
  assert [ok]: int.ge(r, q);
};
#end

/-- A CFG whose branch on `g` has an error side that assumes `false` (`F`), as a call that cannot
    raise leaves it: `g`'s region ends at `C`, where the one live side goes, not at the end, and
    does not write `w`, which only a block after `F` writes. -/
def raiseCheck := procOf <|
#strata
program Core;
procedure P(g : bool, h : bool, out y : int, out w : int)
cfg B {
  B: { y := 0; branch (g) goto F else goto C; }
  F: { assume [noRaise]: false; goto W; }
  W: { w := 1; goto X; }
  C: { y := 1; branch (h) goto D else goto X; }
  D: { y := 2; goto X; }
  X: { assert [sink]: int.ge(y, 0); return; }
};
#end

/-- A CFG: the branches of `B` merge at `J`, inside `g`'s region, which ends at `X`. The path
    through `J` writes `y := 1` inside the region, so that write is inside `g`'s region. -/
def mergeInRegion := procOf <|
#strata
program Core;
procedure P(g : bool, h : bool, out y : int)
cfg B {
  B: { y := 0; branch (g) goto T else goto E; }
  T: { goto J; }
  E: { branch (h) goto J else goto X; }
  J: { y := 1; goto X; }
  X: { assert [sink]: int.ge(y, 0); return; }
};
#end

/-- A structured body: a branch that sometimes exits `b` ends `g`'s region at the end of `b`, so
    `y := 1` after the `if` is inside it. -/
def exitInRegion := procOf <|
#strata
program Core;
procedure P(g : bool, h : bool, out y : int) {
  y := 0;
  b: {
    if (g) { if (h) { exit b; } }
    y := 1;
  }
};
#end

/-- Code after the `if` that exits further moves the region's end out to the end of `c`: `z := 1`
    runs only on the path that exited `b`, so it is inside `g`'s region. -/
def exitAfterIf := procOf <|
#strata
program Core;
procedure P(g : bool, h : bool, out z : int) {
  z := 0;
  c: {
    b: {
      if (g) { if (h) { exit b; } }
      exit c;
    }
    z := 1;
  }
};
#end

/-- A loop guard opens a region that ends where the loop exits, not where the body ends: the first
    guard forks on the secret `g`; inside, `y := 1` and `b := false` are secret; the second guard
    reads `b` and is decided, and opens a region too. `z := 1` after the loop is not secret. -/
def loopRegion := procOf <|
#strata
program Core;
procedure P(g : bool, out y : int, out z : int) {
  var b : bool := g;
  y := 0;
  while (b) { y := 1; b := false; }
  z := 1;
};
#end

/-- An `exit` out of a loop: `s`'s region ends at `L`'s end, so it holds the rest of the body
    (an `init`, a havoc and a `set`) and the loop statement the interpreter unfolds after it, whose
    `y := 1` comes before the `if`; `z := 1`, after `L`, is outside it. -/
def exitLoop := procOf <|
#strata
program Core;
procedure P(g : bool, s : bool, out x : int, out y : int, out z : int) {
  var b : bool := g;
  x := 0;
  y := 0;
  L: {
    while (b) { y := 1; if (s) { exit L; } var t : int := 0; havoc x; b := false; }
  }
  z := 1;
};
#end

/-- A CFG whose branch's region ends at the body's exit: `T` and `X` both return, and a run jumps
    from each `return` to one exit block (`wrapCFG`); that block post-dominates `B`, so `g`'s region
    ends there, with the writes of `T`, `E` and `X` (`w` only `X` writes). -/
def exitEndCFG := procOf <|
#strata
program Core;
procedure P(g : bool, out y : int, out z : int, out w : int)
cfg B {
  B: { y := 0; z := 0; w := 0; branch (g) goto T else goto E; }
  T: { y := 1; return; }
  E: { z := 1; goto X; }
  X: { w := 1; return; }
};
#end

/-- A CFG whose branch has no region end: both sides assume `false`, so neither reaches the exit
    and no block post-dominates `B`; `g`'s region lasts to each path's end, and its writes are
    those of `T` and `E`. -/
def noRegionEndCFG := procOf <|
#strata
program Core;
procedure P(g : bool, out y : int, out z : int)
cfg B {
  B: { y := 0; z := 0; branch (g) goto T else goto E; }
  T: { y := 1; assume [noT]: false; return; }
  E: { z := 1; assume [noE]: false; return; }
};
#end

/-- A CFG loop: `H`'s region ends at `X`, its post-dominator, and the back edge from `L` puts `H`
    itself in the region, so its `z := 1` is among the writes, with `L`'s; `X`'s `w := 1` is not. -/
def loopCFG := procOf <|
#strata
program Core;
procedure P(g : bool, out b : bool, out y : int, out z : int, out w : int)
cfg E {
  E: { b := g; y := 0; z := 0; w := 0; goto H; }
  H: { z := 1; branch (b) goto L else goto X; }
  L: { y := 1; b := false; goto H; }
  X: { w := 1; return; }
};
#end

end ExplorerClientTestSupport

end -- public section

end -- meta section
