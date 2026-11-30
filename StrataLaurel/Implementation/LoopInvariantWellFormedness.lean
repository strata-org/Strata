/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelAST
public import StrataLaurel.Implementation.LaurelPass
import StrataLaurel.Implementation.MapStmtExpr

/-!
# Loop Invariant Well-Formedness

A loop invariant is *assumed* and re-asserted at the loop head, over the
loop-carried variables as they stand on an arbitrary iteration. Its
well-formedness (WF) must therefore be established at *that* state.

Checking it in the loop's pre-state instead is checking the wrong state: the
pre-state knows strictly more, so a WF obligation can be vacuously discharged
there and never checked where the invariant is actually used. For a loop where
`d` starts at `1` and decreases toward `0`, an invariant `pureDiv(10, d) >= 0`
has its `d != 0` obligation evaluated where `d == 1` — trivially true — while
the loop head admits `d == 0`.

This pass emits, as the first statement of the header of each loop carrying invariants (a
block that a backward `goto` restarts):

```
if * {
  assume I_0;      -- lowering I_0 here emits its WF obligations
  assume I_1;      -- chained: I_1's WF may rely on I_0
  ...
  assume false;    -- sever: contributes nothing downstream
}
```

The block carries no havocs of its own: the loop cut havocs the loop's modified
variables and assumes the invariants before the header is entered, so the block
already runs in an arbitrary loop-head state, and the obligations are checked
where the invariant is actually used. `assume false` severs the branch, so the
block cannot make downstream obligations vacuous.

The invariants are `assume`d, not `assert`ed. The obligations we want come from
lowering each invariant's *contents* — a call inside it becomes
`assert callee$pre_i(args)`, a partial operation becomes a definedness assert —
and that happens in either position. Asserting the invariant itself would only
duplicate the loop's own entry and maintenance checks of it. Assuming each
invariant in turn also supplies the chaining, so a later invariant's
well-formedness may rely on the earlier ones.

## Why this is a Laurel pass and not a Core one

The natural place for this is `PrecondElim`, which already harvests WF
obligations from expressions. But by the time a loop reaches Core its invariants
are Core *expressions*, and a Core expression cannot carry an `assert`/`assume`.
Any invariant whose WF check needs a statement — most importantly a call to a
procedure with a precondition, whose check is `assert callee$pre_i(args)` — has
nowhere to put it there, so a Core-level pass cannot generate the obligation at
all.

Emitting the block here, while invariants are still Laurel `StmtExpr`s, means
the ordinary WF machinery (contract lowering, precondition asserts, definedness
checks) sees the invariant in statement position and handles it the same way it
handles any other assert. This pass generates no obligations itself; it only
places the invariants at the right program point.

## Placement in the pipeline

Must run before `contractPass`, which lowers calls to their precondition
asserts — the emitted invariant copies have to be in place for it to see them.
Runs after `EliminateWhileLoops`, so every loop is a labelled block that a backward
`goto` restarts, and after `AssertBlockInvariants`, so every block that carries
invariants is such a loop.
-/

namespace Strata.Laurel

/-- Monotonic counter feeding fresh names, mirroring `EliminateDoWhile`. -/
private structure WFState where
  freshCounter : Nat := 0

private abbrev WFM := StateM WFState

private def freshIndex : WFM Nat :=
  modifyGet fun s => (s.freshCounter, { s with freshCounter := s.freshCounter + 1 })

/-- Build the severed WF proof block for one loop, or `none` when the loop
    carries no invariants (nothing to check, so no block is emitted). -/
private def mkWFBlock (invariants : List StmtExprMd) (source : FileRange) :
    WFM (Option StmtExprMd) := do
  if invariants.isEmpty then
    return none
  let idx ← freshIndex
  let chained := invariants.map fun inv =>
    (⟨.Assume inv, inv.source⟩ : StmtExprMd)
  let sever : StmtExprMd := ⟨.Assume ⟨.LiteralBool false, source⟩, source⟩
  let blockBody : StmtExprMd :=
    ⟨.Block (chained ++ [sever]) (some s!"$loop_invariant_wf_{idx}") [] none, source⟩
  return some ⟨.IfThenElse ⟨.Hole (deterministic := false) none, source⟩ blockBody none, source⟩

/-- Emit the WF block as the first statement of the header of each loop that carries invariants: a
    block that a backward `goto` restarts (after `AssertBlockInvariants`, every block with
    invariants is one). It is placed inside the header rather than before it, because a header
    reached only by a jump leaves a preceding sibling unreachable. Applied bottom-up by
    `mapStmtExprM`, so a loop nested in another loop's body gets its own block, emitted
    inside that body. -/
private def wfNode (node : StmtExprMd) : WFM StmtExprMd := do
  match node.val with
  | .Block stmts (some label) invariants dec =>
    match ← mkWFBlock invariants node.source with
    | some blk => return ⟨.Block (blk :: stmts) (some label) invariants dec, node.source⟩
    | none => return node
  | _ => return node

/-- Insert a loop-head invariant well-formedness block as the first statement of the header of
    every loop in the program that carries invariants. -/
private def loopInvariantWellFormedness (program : Program) : Program :=
  let rewrite : Procedure → WFM Procedure := mapProcedureM (mapStmtExprM wfNode)
  (mapProgramProceduresM rewrite program |>.run {}).fst

public section

/-- Pipeline pass: check loop invariant well-formedness at the loop head. -/
public def loopInvariantWellFormednessPass : LaurelPass where
  name := "LoopInvariantWellFormedness"
  creates := [
      NodeKind.StmtExpr.IfThenElse,
      NodeKind.StmtExpr.Hole.deterministic.false,
      NodeKind.StmtExpr.Assume
    ]
  removes := [NodeKind.Pseudo.needsLoopInvariantChecks]
  -- This pass only matches loop blocks, so a `while` would slip through and its
  -- well-formedness obligation would be discharged vacuously. Declaring it unsupported
  -- makes `EliminateWhileLoops`, which removes it, a checked predecessor.
  unsupported := [NodeKind.StmtExpr.While]
  needsResolves := true
  documentation := "Emits `if * { assume each invariant in order; assume false }` as the first statement of the header of each loop carrying invariants, so invariant well-formedness is checked at the loop head (where the invariant is assumed) rather than in the loop's pre-state (where more is known and the obligation can be vacuously discharged). The block carries no havocs: the loop cut havocs the loop's modified variables before the header, so the block runs in an arbitrary loop-head state. Assuming each invariant in turn lets a later invariant's well-formedness rely on the earlier ones."
  run := fun _ p _m => (loopInvariantWellFormedness p, [], {})

end -- public section

end Strata.Laurel
