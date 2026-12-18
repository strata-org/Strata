/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelAST
public import StrataLaurel.Implementation.LaurelPass
import StrataLaurel.Implementation.MapStmtExpr
import StrataLaurel.Implementation.LabelledJumps

/-!
# Eliminate While Loops

Lowers every pre-test `while` to a labelled block that a backward `goto` restarts:

```
  while (c) invariant I decreases D { S }
```
becomes
```
  { if (c) { S; goto $while_n } } $while_n invariant I decreases D
```

A labelled block that a backward `goto` targets is a loop: its invariants are checked
on entry and on every jump back to its start, and its measure must decrease from one
jump back to the next, which is what the `while` asks of its invariants and measure.
Running off the end of the block leaves the loop, so a false condition exits it, and
the condition is evaluated again on every jump back. A `break` or `continue` is an
`exit` of a labelled block around the loop or around its body, which the rewrite
leaves in place.

A block that no backward `goto` restarts, enclosed in it or not, is not a loop. A separate pass,
`AssertBlockInvariants`, which runs early, turns its invariants into check-only `assert`s on
entry and drops its measure, which has no iteration to decrease across:

```
  { S } L invariant I
```
becomes
```
  { assert I; { S } L }
```

Afterwards every block that carries invariants or a measure is a loop.

The fresh label `$while_{n}` uses a per-program counter; the leading `$` keeps it out
of the user-name space.

`EliminateWhileLoops` runs before `LiftImperativeExpressions`, so the condition of a
loop, now an `if` at the head of the loop block, has its effects lifted afresh on every
iteration rather than once before the loop. Afterwards the procedure bodies contain no
`while`: the translation to Core emits a control-flow graph for every body, whose loops
are the blocks that backward jumps restart.
-/

namespace Strata.Laurel

private abbrev WhileM := StateM Nat

private def lowerWhile (node : StmtExprMd) : WhileM StmtExprMd := do
  match node.val with
  | .While cond invs dec body false =>
    let label ← modifyGet fun n => (s!"$while_{n}", n + 1)
    let source := node.source
    let iteration : StmtExprMd :=
      ⟨.Block [body, ⟨.Goto label .blockStart, source⟩] none [] none, body.source⟩
    pure ⟨.Block [⟨.IfThenElse cond iteration none, source⟩] (some label) invs dec, source⟩
  | _ => pure node

private def assertBlockInvariants (restarted : Std.HashSet String) (node : StmtExprMd) : StmtExprMd :=
  match node.val with
  | .Block stmts label invs dec =>
    if (invs.isEmpty && dec.isNone) || label.any (fun l => restarted.contains l || isLoopBlock l stmts) then node
    else
      let asserts := invs.zipIdx.map fun (inv, i) =>
        (⟨.Assert inv (some s!"loop invariant {i} on entry") true, inv.source⟩ : StmtExprMd)
      ⟨.Block (asserts ++ [⟨.Block stmts label [] none, node.source⟩]) none [] none, node.source⟩
  | _ => node

public section

/-- Lower every pre-test `while` to a labelled block restarted by a backward `goto`. -/
def eliminateWhileLoops (program : Program) : Program :=
  (mapProgramStmtExprM lowerWhile program).run' 0

/-- Assert on entry the invariants of every block that no backward `goto` restarts, and
    drop its measure. -/
def assertBlockInvariantsOf (program : Program) : Program :=
  mapProgramProcedures (fun proc =>
    Id.run (mapProcedureBodiesM (m := Id) (fun body =>
      pure (mapStmtExpr (assertBlockInvariants (restartedTargets body)) body)) proc)) program

/-- Pipeline pass: assert the invariants of the blocks that are not loops. Runs before
    `LoopInvariantWellFormedness` and `Contracts`, which then see every block with
    invariants as a loop, and the asserted invariants as assertions. -/
public def assertBlockInvariantsPass : LaurelPass where
  name := "AssertBlockInvariants"
  creates := [NodeKind.StmtExpr.Assert, NodeKind.StmtExpr.Block]
  documentation := "A block that no backward `goto` restarts is not a loop: asserts its invariants on entry, as `{ assert I; { S } L }`, and drops its measure, which has no iteration to decrease across. Afterwards every block that carries invariants or a measure is a loop."
  run := fun _ p _m => (assertBlockInvariantsOf p, [], {})

/-- Pipeline pass: lower `while` loops to labelled blocks and backward jumps. -/
public def eliminateWhileLoopsPass : LaurelPass where
  name := "EliminateWhileLoops"
  creates := [
      NodeKind.StmtExpr.Block,
      NodeKind.StmtExpr.IfThenElse,
      NodeKind.StmtExpr.Goto,
      NodeKind.StmtExpr.Goto.destination.blockStart,
      NodeKind.StmtExpr.Block.invariants.cons,
      NodeKind.StmtExpr.Block.decreases.some
    ]
  removes := [NodeKind.StmtExpr.While]
  unsupported := [NodeKind.StmtExpr.While.postTest.true]
  documentation := "Lowers each pre-test `while (c) invariant I decreases D { S }` to `{ if (c) { S; goto $while_n } } $while_n invariant I decreases D`, where `goto $while_n` jumps back to the start of the block. The block is a loop: its invariants are checked on entry and on every jump back, and its measure must decrease from one jump back to the next. Afterwards no procedure body contains a `while`, and the translation to Core emits a control-flow graph whose loops are the blocks that backward jumps restart."
  run := fun _ p _m => (eliminateWhileLoops p, [], {})

end -- public section
end Strata.Laurel
