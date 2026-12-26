/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
meta import StrataDDM.Util.Format
meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Transform.CoreTransform
meta import Strata.Transform.LoopElim
meta import Strata.Languages.Core.Verifier

meta section

open Core
private abbrev testLoc : ExprSourceLoc := ExprSourceLoc.synthesized "test"
open Core.Transform
open Strata

/-! ## LoopElim examples

`LoopElim` performs only the structural conversion of a *bare* loop (guard +
body, with its invariants/measure already stripped by `InsertLoopInvariantAsserts`)
into an acyclic `if` with havocs and guard assumptions. If it is handed a loop
that still carries invariants or a measure, it fails fast rather than silently
dropping those verification conditions. -/
section LoopElimExamples

def translate (t : StrataDDM.SourcedProgram) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram t)).fst

/-- Run `loopElim` with a fresh transform state, formatting the transformed
    program on success or the diagnostic on failure. -/
def runLoopElim (p : Core.Program) : String :=
  match run p loopElim with
  | .ok (_, res) => toString res.eraseTypes
  | .error e => s!"error: {e}"

/-- A bare loop (no invariant, no measure) is converted into its passive
    `if` encoding with two havocs and the guard assumptions. -/
def bareLoopPgm :=
#strata
program Core;
procedure bareLoop(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
  {
    i := int.add(i, 1);
  }
};
#end

/--
info: program Core;

procedure bareLoop (n : int)
{
  var i : int;
  i := 0;
  if (int.lt(i, n)) {
    $__loopElim_arbitrary_iter_facts_loop_0: {
      $__loopElim_havoc_loop_0: {
        havoc i;
      }
      assume [$__loopElimAssume_guard_loop_0]: int.lt(i, n);
      i := int.add(i, 1);
    }
    $__loopElim_havoc_loop_0: {
      havoc i;
    }
    assume [$__loopElimAssume_not_guard_loop_0]: !(int.lt(i, n));
  }
};
-/
#guard_msgs in
#eval IO.println (runLoopElim (translate bareLoopPgm))

/-- A bare *nondeterministic* loop (`while *`) is converted into an `if *`
    with two havocs and no guard assumptions (the `.nondet` branch of the guard
    handling emits neither a `guard` nor a `not_guard` assume). -/
def bareNondetLoopPgm :=
#strata
program Core;
procedure bareNondetLoop(n : int)
{
  var i : int;
  i := 0;
  while *
  {
    i := int.add(i, 1);
  }
};
#end

/--
info: program Core;

procedure bareNondetLoop (n : int)
{
  var i : int;
  i := 0;
  if * {
    $__loopElim_arbitrary_iter_facts_loop_0: {
      $__loopElim_havoc_loop_0: {
        havoc i;
      }
      assume [$__loopElimAssume_guard_loop_0]: true;
      i := int.add(i, 1);
    }
    $__loopElim_havoc_loop_0: {
      havoc i;
    }
    assume [$__loopElimAssume_not_guard_loop_0]: true;
  }
};
-/
#guard_msgs in
#eval IO.println (runLoopElim (translate bareNondetLoopPgm))

/-- A loop that still carries an `invariant` is rejected: its verification
    conditions must first be materialized by `InsertLoopInvariantAsserts`. -/
def invLoopPgm :=
#strata
program Core;
procedure invLoop(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    invariant int.le(0, i)
  {
    i := int.add(i, 1);
  }
};
#end

/-- info: error: LoopElim invoked on a loop that still carries invariants/measure; run InsertLoopInvariantAsserts first (or use the built-in verify pipeline) -/
#guard_msgs in
#eval IO.println (runLoopElim (translate invLoopPgm))

/-- A loop that still carries a `decreases` measure is likewise rejected. -/
def measureLoopPgm :=
#strata
program Core;
procedure measureLoop(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    decreases int.sub(n, i)
  {
    i := int.add(i, 1);
  }
};
#end

/-- info: error: LoopElim invoked on a loop that still carries invariants/measure; run InsertLoopInvariantAsserts first (or use the built-in verify pipeline) -/
#guard_msgs in
#eval IO.println (runLoopElim (translate measureLoopPgm))

/-- A loop body whose `exit` targets a label with the prefix reserved for the blocks LoopElim
    mints (`$__loopElim`) is rejected, since a generated block would otherwise capture that
    exit. -/
def labelConflictPgm :=
#strata
program Core;
procedure conflict(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
  {
    exit $__loopElim_havoc_loop_0;
  }
};
#end

/-- info: error: Exit target in loop body uses the reserved label prefix $__loopElim (loop loop_0) -/
#guard_msgs in
#eval IO.println (runLoopElim (translate labelConflictPgm))

/-- A program with a CFG procedure body and no loops; `loopElim` keeps the body as it is. -/
def cfgOnlyPgm : Core.Program :=
  { decls := [.proc
      { (default : Procedure) with
          header := { (default : Procedure.Header) with name := ⟨"cfgProc", ()⟩ }
          body := .cfg { entry := "entry",
                         blocks := [("entry", { cmds := [], transfer := .finish #[] })] } false }
      default] }

/--
info: program Core;

procedure cfgProc ()
cfg entry {
  entry: {
    return;
  }
};
-/
#guard_msgs in
#eval IO.println (runLoopElim cfgOnlyPgm)

-- `runProgram` with no rewrite for CFG bodies refuses one.
/--
info: error: runProgram: cannot apply statement-level transform to CFG body
  (procedure 'cfgProc')
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (match run cfgOnlyPgm (runProgram (fun _ => pure none)) with
  | .ok _ => "accepted"
  | .error e => s!"error: {e}")

/-- A whole-CFG rewrite: an `assume` named after the procedure at the start of each block. -/
private def tagBlocks (proc : Procedure) (g : DetCFG) : CoreTransformM (Bool × DetCFG) :=
  pure (true, { g with blocks := g.blocks.map fun (l, b) =>
    (l, { b with cmds := .cmd (.assume proc.header.name.1 Core.true #[]) :: b.cmds }) })

-- `runProgram` with a whole-CFG rewrite (`cfgBody`) gives it each CFG procedure and its graph,
-- and does not use `cfgCmd`.
/--
info: changed true
program Core;

procedure cfgProc ()
cfg entry {
  entry: {
    assume [cfgProc]: true;
    return;
  }
};
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (match run cfgOnlyPgm (runProgram (fun _ => pure none)
    (cfgCmd := some fun _ => throw (Strata.Message.fromString "cfgCmd used"))
    (cfgBody := some tagBlocks)) with
  | .ok (changed, res) => s!"changed {changed}\n{(Std.format res.eraseTypes).pretty 96}"
  | .error e => s!"error: {e}")

/-- Run the loop-elimination pipeline phase with a fresh transform state, formatting the
    transformed program on success or the diagnostic on failure. -/
private def runLoopElimPhase (p : Core.Program) : String :=
  match run p loopElimPipelinePhase.transform with
  | .ok (_, res) => (Std.format res.eraseTypes).pretty 96
  | .error e => s!"error: {e}"

/-- A structured procedure with a loop and a CFG procedure whose blocks branch back and forth
    without a loop. -/
private def mixedLoopPgm :=
#strata
program Core;
procedure L(n : int, out i : int)
{
  i := 0;
  while (int.lt(i, n))
  {
    i := int.add(i, 1);
  }
};
procedure C(x : int, out y : int)
cfg entry {
  entry: { y := x; branch (int.gt(x, 0)) goto pos else goto done; }
  pos: { y := int.add(y, 1); goto done; }
  done: { return; }
};
#end

-- The phase eliminates the structured procedure's loop and keeps the CFG body as it is.
/--
info: program Core;

procedure L (n : int, out i : int)
{
  i := 0;
  if (int.lt(i, n)) {
    $__loopElim_arbitrary_iter_facts_loop_0: {
      $__loopElim_havoc_loop_0: {
        havoc i;
      }
      assume [$__loopElimAssume_guard_loop_0]: int.lt(i, n);
      i := int.add(i, 1);
    }
    $__loopElim_havoc_loop_0: {
      havoc i;
    }
    assume [$__loopElimAssume_not_guard_loop_0]: !(int.lt(i, n));
  }
};
procedure C (x : int, out y : int)
cfg entry {
  entry: {
    y := x;
    branch (int.gt(x, 0)) goto pos else goto done;
  }
  pos: {
    y := int.add(y, 1);
    goto done;
  }
  done: {
    return;
  }
};
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (runLoopElimPhase (translate mixedLoopPgm))

end LoopElimExamples

/-! ## Loop-elimination pipeline phase obligation tests -/
section LoopElimPhaseTests
open Strata.SMT
open Core.SMT (Result)

private def satResult : Result := .sat []
private def unknownResult : Result := .unknown (some [])

/-- Obligation with loop-elimination labels in path conditions. -/
private def loopElimObligation : Imperative.ProofObligation Core.Expression :=
  { label := "test_loopElim", property := .assert,
    assumptions := [[.assumption "$__loopElimAssume_invariant_loop_0_0" (.true testLoc) #[],
      .assumption "$__loopElimAssume_guard_loop_0" (.true testLoc) #[]]],
    obligation := .true testLoc, metadata := {} }

/-- Obligation with no abstraction labels — models are sound. -/
private def cleanObligation : Imperative.ProofObligation Core.Expression :=
  { label := "test_clean", property := .assert,
    assumptions := [[.assumption "precond_x_positive" (.true testLoc) #[]]],
    obligation := .true testLoc, metadata := {} }

/-- `labelConflictPgm` with the loop in a block labelled `$__loopElim_havoc_loop_0`, the target of
    its `exit`: a well-formed program whose loop body exits to a label with the prefix of the
    blocks LoopElim mints. -/
def labelBlockPgm :=
#strata
program Core;
procedure conflict(n : int)
{
  var i : int;
  i := 0;
  $__loopElim_havoc_loop_0: {
    while (int.lt(i, n))
    {
      exit $__loopElim_havoc_loop_0;
    }
  }
};
#end

-- The phase labels its blocks under a label prefix no name of the program starts with, so it
-- accepts the loop body of `labelBlockPgm` that exits to the program's block
-- `$__loopElim_havoc_loop_0`, and the exit still targets that block.
/--
info: program Core;

procedure conflict (n : int)
{
  var i : int;
  i := 0;
  $__loopElim_havoc_loop_0: {
    if (int.lt(i, n)) {
      $__loopElim___arbitrary_iter_facts_loop_0: {
        $__loopElim___havoc_loop_0: {

        }
        assume [$__loopElimAssume_guard_loop_0]: int.lt(i, n);
        exit $__loopElim_havoc_loop_0;
      }
      $__loopElim___havoc_loop_0: {

      }
      assume [$__loopElimAssume_not_guard_loop_0]: !(int.lt(i, n));
    }
  }
};
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (runLoopElimPhase (translate labelBlockPgm))

-- loopElimPipelinePhase: rejects sat when obligation has loop-elim labels
#guard (satResult.adjustForPhases [loopElimPipelinePhase.phase] loopElimObligation).1 == unknownResult

-- loopElimPipelinePhase: preserves sat when obligation has no loop-elim labels
#guard (satResult.adjustForPhases [loopElimPipelinePhase.phase] cleanObligation).1 == satResult

end LoopElimPhaseTests
end
