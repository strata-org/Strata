/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.Languages.Core.PipelinePhase
public import Strata.Languages.Core.MarkerLabels
import Strata.Languages.Core.StatementSemantics
import Strata.Transform.CoreTransform
import Strata.Transform.LoopElim

namespace Core
open Imperative

public section

/-- Prefix for variables freshly introduced. -/
def insertLoopInvAssertReservedPrefix : String := "$__loop"
/-- Label prefix for invariant/measure asserts inserted by
    `InsertLoopInvariantAsserts`. -/
def insertLoopInvAssertPrefix : String := "insertLoopInvAssert_"
/-- Label prefix of the entry-invariant assertions. -/
@[expose] def loopInvEntryPrefix : String := insertLoopInvAssertPrefix ++ "entry_invariant_"
/-- Label prefix of the maintained-invariant assertions. -/
@[expose] def loopInvMaintainPrefix : String :=
  insertLoopInvAssertPrefix ++ "arbitrary_iter_maintain_invariant_"
/-- Label prefix of the measure lower-bound assertions. -/
@[expose] def loopInvMeasureLbPrefix : String := insertLoopInvAssertPrefix ++ "measure_lb_"
/-- Label prefix of the measure-decrease assertions. -/
@[expose] def loopInvMeasureDecPrefix : String := insertLoopInvAssertPrefix ++ "measure_decrease_"

/-! ## Inserting loop invariant / measure assertions

This pass materializes the verification conditions that a loop's invariant
`I` and optional measure `D` impose, as explicit check-only assertions (`check`,
which later checks do not assume) and `assume` statements around and inside the
loop, without removing the loop.

### Resulting shape

For `loop (G) decreases D invariant I { S }` this pass produces:

```
check(I); assume(I);            -- before the loop (VC1 + zero-iteration assume)
loop (G) {                      -- invariants/measure stripped: now a "bare" loop
  assume(I);                    -- invariant at the arbitrary mid-loop state
  init(m_old := D); check(!(m_old<0));    -- measure snapshot + VC3
  S;                            -- original body
  check(I);                     -- VC2
  check(D < m_old);             -- VC4
}
assume(I /\ !G);                -- after the loop (exit invariant and negated guard)
```

A nondeterministic loop (`while *`) may carry a `decreases` measure. A measure
that decreases across the body and stays non-negative bounds the number of
iterations however the guard decides to continue, and a nondeterministic guard
can only stop the loop sooner; a `while *` whose body breaks out is how a
bounded loop with a non-guard exit condition gets written. The mechanics agree:
none of the four VCs below mentions the guard, and the one statement that does,
the exit `assume(!G)`, is already omitted for a nondeterministic guard.

### Role of the invariant

The invariant `I` is checked at entry and after an arbitrary iteration, and
assumed at the arbitrary mid-loop state and at loop exit:

- **VC1** (`entry_invariant`): `check(I)` before the loop — `I` holds before
  the first iteration.
- **VC2** (`arbitrary_iter_maintain_invariant`): `check(I)` at the bottom of
  the body — `I` is preserved by one arbitrary iteration.

Two assumptions accompany them: `assume(I)` before the loop (so `I` is
available on the zero-iteration path) and `assume(I)` at the top of the body
(the invariant holds at the arbitrary mid-loop state), plus `assume(I /\ !G)`
after the loop.

### Role of the measure (termination)

When a `decreases D` clause is present, a fresh `init`-declared variable
`m_old` records the pre-body value of `D` — a deterministic `init m_old := D`,
which leaves `m_old` the single value an unconstrained `init` pinned by an
`assume(m_old == D)` would leave it, and draws no nondeterministic value. Two
termination VCs are added inside the body:

- **VC3** (`measure_lb`): `check(!(m_old < 0))` — the measure is non-negative.
- **VC4** (`measure_decrease`): `check(D < m_old)` — the measure strictly
  decreases across the body.

Neither mentions the guard, so a measure says as much about a `while *` loop as
about a `while G` one: a measure that decreases across the body and stays
non-negative bounds the number of iterations, and a nondeterministic guard can
only stop the loop sooner than that bound.
-/

namespace InsertLoopInvariantAsserts

/-- Statistics keys tracked by the loop elimination transformation. -/
inductive Stats where
  | insertedAssertAssumes

#derive_prefixed_toString Stats "InsertLoopInvariantAsserts"

end InsertLoopInvariantAsserts

end -- public section

end Core

/-! ### The statements inserted for one loop

The checked form of one loop (`Stmt.invChecked`), as the module note above describes it.  The
label of each check carries the index `i` of its invariant, which keeps labels unique when source
labels coincide or are empty, and the invariant's source label, so that each check refers back to
its invariant; it carries the invariant's own source location (`MetaData.invariantMd`), falling
back to the loop's.  The definitions are generic over the expression language, so that the
correctness proof of the pass reasons about them over Imperative statements. -/

namespace Imperative

public section

variable {P : PureExpr} {C : Type}

namespace InsertLoopInvAsserts

/-- The phase name the checks of loop invariants and measures are marked with
    (`MetaData.markGenerated`): the origin map reports each on its invariant's or measure's
    line. -/
@[expose] def generatedMark : String := "insertLoopInvariantAsserts"

/-- The label suffix of the invariant at index `i` with source label `lbl`. -/
def invSuffix (i : Nat) (lbl : String) : String :=
  if lbl.isEmpty then toString i else s!"{i}_{lbl}"

/-- The label of the assertion, before loop `n`, of the invariant at index `i` with source
    label `lbl`. -/
def entryAssertLabel (n : String) (i : Nat) (lbl : String) : String :=
  s!"{Core.loopInvEntryPrefix}{n}_{invSuffix i lbl}"

/-- The label of the assumption, before loop `n`, of the invariant at index `i` with source
    label `lbl`. -/
def entryAssumeLabel (n : String) (i : Nat) (lbl : String) : String :=
  s!"{Core.insertLoopInvAssumePrefix}entry_invariant_{n}_{invSuffix i lbl}"

/-- The label of the assumption, at the start of an iteration of loop `n`, of the invariant at
    index `i` with source label `lbl`. -/
def midAssumeLabel (n : String) (i : Nat) (lbl : String) : String :=
  s!"{Core.insertLoopInvAssumePrefix}invariant_{n}_{invSuffix i lbl}"

/-- The label of the assertion, at the end of an iteration of loop `n`, of the invariant at index
    `i` with source label `lbl`. -/
def maintainAssertLabel (n : String) (i : Nat) (lbl : String) : String :=
  s!"{Core.loopInvMaintainPrefix}{n}_{invSuffix i lbl}"

/-- The label of the assumption, after loop `n`, of the invariant at index `i` with source label
    `lbl`. -/
def exitAssumeLabel (n : String) (i : Nat) (lbl : String) : String :=
  s!"{Core.insertLoopInvAssumePrefix}exit_invariant_{n}_{invSuffix i lbl}"

/-- The base prefix of the names of the variables recording loop measures: every snapshot prefix
    the phase uses starts with it (`InsertLoopInvAsserts.chosenPrefix`). -/
@[expose] def measurePrefix : String := s!"{Core.insertLoopInvAssertReservedPrefix}_measure_"

/-- The variable recording the measure of loop `n` before an iteration, under the snapshot
    prefix `mp`. -/
def measureIdent (mp : String) [HasIdent P] (n : String) : P.Ident :=
  HasIdent.ident (mp ++ n)

/-- The prefixes of the measure snapshot variables under the snapshot prefix `mp`, which the
    source must not use: the only names the checks introduce are snapshot variables
    (`measureIdent mp`), which start with `mp`. -/
@[expose] def prefixesReserved (mp : String := measurePrefix) : List String := [mp]

/-- The variables the checks of loop `n` with measure `measure` define: the measure snapshot
    when there is a measure. -/
def measureVars (mp : String) [HasIdent P] (n : String) : Option P.Expr → List P.Ident
  | some _ => [measureIdent mp n]
  | none => []

/-- The check-only assertions (`check`) of the invariants `inv` of loop `n` before the loop. -/
def entryAsserts [HasPassiveCmds P C] (n : String) (inv : List (String × P.Expr))
    (md : MetaData P) : List (Stmt P C) :=
  inv.mapIdx fun i (lbl, e) =>
    Stmt.cmd (HasPassiveCmds.check (entryAssertLabel n i lbl) e
      ((md.invariantMd i).markGenerated generatedMark))

/-- The metadata of an assumption of the invariant at index `i` with source label `lbl` of loop
    `n`: the invariant's own (`MetaData.invariantMd`), naming the checks the assumption stands for
    (`MetaData.withAssumedChecks`). Before the loop that is the entry check; at the start of an
    iteration and after the loop, the entry and the maintenance checks, by induction on the
    iterations. -/
def assumeMd [BEq P.Ident] [HasIdent P] (n : String) (i : Nat) (lbl : String) (md : MetaData P)
    (maintained : Bool) : MetaData P :=
  let imd := md.invariantMd i
  imd.withAssumedChecks (AssumedCheck.of (entryAssertLabel n i lbl) imd ::
    if maintained then [AssumedCheck.of (maintainAssertLabel n i lbl) imd] else [])

/-- The assumptions of the invariants `inv` of loop `n` before the loop. -/
def entryAssumes [BEq P.Ident] [HasIdent P] [HasPassiveCmds P C] (n : String)
    (inv : List (String × P.Expr))
    (md : MetaData P) : List (Stmt P C) :=
  inv.mapIdx fun i (lbl, e) =>
    Stmt.cmd (HasPassiveCmds.assume (entryAssumeLabel n i lbl) e (assumeMd n i lbl md false))

/-- The assumptions of the invariants `inv` of loop `n` at the start of an iteration. -/
def midAssumes [BEq P.Ident] [HasIdent P] [HasPassiveCmds P C] (n : String)
    (inv : List (String × P.Expr))
    (md : MetaData P) : List (Stmt P C) :=
  inv.mapIdx fun i (lbl, e) =>
    Stmt.cmd (HasPassiveCmds.assume (midAssumeLabel n i lbl) e (assumeMd n i lbl md true))

/-- The check-only assertions (`check`) of the invariants `inv` of loop `n` at the end of an
    iteration. -/
def maintainAsserts [HasPassiveCmds P C] (n : String) (inv : List (String × P.Expr))
    (md : MetaData P) : List (Stmt P C) :=
  inv.mapIdx fun i (lbl, e) =>
    Stmt.cmd (HasPassiveCmds.check (maintainAssertLabel n i lbl) e
      ((md.invariantMd i).markGenerated generatedMark))

/-- The assumptions of the invariants `inv` and, for a deterministic guard, of the negation of
    the guard of loop `n` after the loop. -/
def exitAssumes [BEq P.Ident] [HasIdent P] [HasPassiveCmds P C] [HasBoolOps P] (n : String)
    (guard : ExprOrNondet P) (inv : List (String × P.Expr)) (md : MetaData P) :
    List (Stmt P C) :=
  (inv.mapIdx fun i (lbl, e) =>
    Stmt.cmd (HasPassiveCmds.assume (exitAssumeLabel n i lbl) e (assumeMd n i lbl md true))) ++
  match guard with
  | .det g => [Stmt.cmd (HasPassiveCmds.assume
      s!"{Core.insertLoopInvAssumePrefix}exit_not_guard_{n}" (HasBoolOps.not g) md)]
  | .nondet => []

/-- At the start of an iteration of loop `n` with measure `m`: the snapshot of the measure and
    the check-only assertion that it is not negative. -/
def measurePre (mp : String) [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P]
    [HasIntOps P] [HasInit P C] [HasPassiveCmds P C] (n : String) (measure : Option P.Expr)
    (md : MetaData P) : List (Stmt P C) :=
  match measure with
  | none => []
  | some m =>
    [Stmt.cmd (HasInit.init (measureIdent mp n) HasInt.intTy (.det m) md),
     Stmt.cmd (HasPassiveCmds.check s!"{Core.loopInvMeasureLbPrefix}{n}"
      (HasBoolOps.not (HasIntOps.lt (HasFvar.mkTypedFvar (measureIdent mp n) HasInt.intTy)
        HasInt.zero)) (md.markGenerated generatedMark))]

/-- At the end of an iteration of loop `n` with measure `m`: the check-only assertion that the
    measure decreased. -/
def measurePost (mp : String) [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P]
    [HasIntOps P] [HasPassiveCmds P C] (n : String) (measure : Option P.Expr)
    (md : MetaData P) : List (Stmt P C) :=
  match measure with
  | none => []
  | some m =>
    [Stmt.cmd (HasPassiveCmds.check s!"{Core.loopInvMeasureDecPrefix}{n}"
      (HasIntOps.lt m (HasFvar.mkTypedFvar (measureIdent mp n) HasInt.intTy))
      (md.markGenerated generatedMark))]

/-- The body of the checked loop `n`: the body `body` between the checks of the invariants
    `inv` and of the measure `measure`. -/
def loopBody (mp : String) [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P]
    [HasIntOps P] [HasInit P C] [HasPassiveCmds P C] (n : String) (measure : Option P.Expr)
    (inv : List (String × P.Expr)) (body : List (Stmt P C)) (md : MetaData P) :
    List (Stmt P C) :=
  midAssumes n inv md ++ measurePre mp n measure md ++ body ++ maintainAsserts n inv md ++
    measurePost mp n measure md

end InsertLoopInvAsserts

open InsertLoopInvAsserts in
/-- The statements checking the invariants `inv` and the measure `measure` of loop `n` with
    guard `guard`, body `body` and metadata `md`: the loop without invariants and measure
    between the checks before, during and after it (see the module note above). -/
def Stmt.invChecked (mp : String) [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P]
    [HasIntOps P] [HasInit P C] [HasPassiveCmds P C] (n : String) (guard : ExprOrNondet P)
    (measure : Option P.Expr) (inv : List (String × P.Expr)) (body : List (Stmt P C))
    (md : MetaData P) : List (Stmt P C) :=
  entryAsserts n inv md ++ entryAssumes n inv md ++
    [.loop guard none [] (loopBody mp n measure inv body md) md] ++ exitAssumes n guard inv md

end -- public section

end Imperative

namespace Core
open Imperative

public section

/-- Materialize a single loop's invariant/measure VCs as explicit
    `check`/`assume` statements around and inside the loop, and clear the
    loop's `invariants`/`measure` metadata.

    Returns `some` (a list: entry checks/assumes, the bare loop, exit assumes;
    `Stmt.invChecked`) for a loop that still carries invariants or a measure, and
    `none` otherwise.
    A `decreases` measure works for a nondeterministic guard as well as a
    deterministic one: the measure VCs never mention the guard, and a measure
    that decreases across the body and stays non-negative bounds the number of
    iterations however the guard decides to continue. -/
def insertInvariantAsserts (mp : String) (taken : Std.HashSet String) (s : Statement)
    : Transform.CoreTransformM (Option (List Statement)) := do
  match s with
  | .loop guard measure invariants bss md => do
    -- Nothing to materialize for a bare loop; let traversal descend into it.
    if invariants.isEmpty && measure.isNone then
      return none
    let loop_num ← genLoopNumAvoiding taken
    -- Count assert/assume statements inserted (init is not an assert/assume;
    -- the measure contributes assert_lb + assert_decrease = 2).
    let numAssertAssumes :=
      (InsertLoopInvAsserts.entryAsserts (C := Command) loop_num invariants md).length +
      (InsertLoopInvAsserts.entryAssumes (C := Command) loop_num invariants md).length +
      (InsertLoopInvAsserts.midAssumes (C := Command) loop_num invariants md).length +
      (InsertLoopInvAsserts.maintainAsserts (C := Command) loop_num invariants md).length +
      (InsertLoopInvAsserts.exitAssumes (C := Command) loop_num guard invariants md).length +
      (if measure.isSome then 2 else 0)
    Transform.incrementStat s!"{InsertLoopInvariantAsserts.Stats.insertedAssertAssumes}" numAssertAssumes
    return some (Stmt.invChecked mp loop_num guard measure invariants bss md)
  | _ => return none

/-- Insert loop invariant/measure assertions across all procedures of a Core
    program, iterating so that loops nested inside loop bodies are also
    decorated. Each iteration decorates the outermost loops not decorated yet, so
    the iterations are bounded by `numLoops p + 1`, more than the loop nesting
    depth. A CFG procedure body is kept as it is (a block holds no loop). The loops are
    numbered avoiding `taken` (`InsertLoopInvAsserts.takenLoopNums`), and the measure snapshots
    are named under the snapshot prefix `mp`. Returns whether anything changed and the
    transformed program. -/
def insertLoopInvariantAsserts (p : Program) (taken : Std.HashSet String := {})
    (mp : String := InsertLoopInvAsserts.measurePrefix) :
    Transform.CoreTransformM (Bool × Program) :=
  Transform.runProgramUntil (insertInvariantAsserts mp taken) p
    (maxIters := some (numLoops p + 1)) (cfgCmd := some fun _ => pure none)

/-- The loop numbers whose measure snapshots under the snapshot prefix `mp`
    (`InsertLoopInvAsserts.measureIdent mp`) are names of `p`: the numbers the insertion of loop
    invariant checks must not draw. -/
def InsertLoopInvAsserts.takenLoopNums (mp : String) (p : Program) : Std.HashSet String :=
  suffixesAfter p.internalNames [mp]

/-- The loop number `loop_k` that `rest` starts with, if it starts with `loop_` and a digit. -/
def InsertLoopInvAsserts.loopNumPrefix? (rest : String) : Option String :=
  let ds := ((rest.drop "loop_".length).toString.toList.takeWhile Char.isDigit)
  if rest.startsWith "loop_" && !ds.isEmpty then some ("loop_" ++ String.ofList ds) else none

/-- The loop numbers in the labels of `p` that the insertion of loop invariant checks draws: the
    number `n` of every label `pfx ++ n` or `pfx ++ n ++ "_" ++ suffix` of `p` whose prefix
    `pfx` is the prefix of one kind of check (`loopInvEntryPrefix`, `loopInvMaintainPrefix`,
    `loopInvMeasureLbPrefix`, `loopInvMeasureDecPrefix`). -/
def InsertLoopInvAsserts.labelLoopNums (p : Program) : List String :=
  (suffixesAfter (Program.labelsWithPrefix insertLoopInvAssertPrefix p)
    [loopInvEntryPrefix, loopInvMaintainPrefix, loopInvMeasureLbPrefix,
      loopInvMeasureDecPrefix]).toList.filterMap loopNumPrefix?

/-- The snapshot prefix the insertion of loop invariant checks names the measure snapshots of
    `p` under: `InsertLoopInvAsserts.measurePrefix`, or its shortest extension by underscores
    that no internal name of `p` starts with (`Program.freshPrefix`). The snapshots are local
    variables, which no function of the factory can capture, so the choice reads the program
    alone. -/
@[expose] def InsertLoopInvAsserts.chosenPrefix (p : Program) : String :=
  p.freshPrefix InsertLoopInvAsserts.measurePrefix

/-- The loop numbers the phase inserting loop invariant checks does not draw in `p`, whose
    internal names are `names` (`Program.internalNames`) and whose snapshot prefix is `sp`
    (`InsertLoopInvAsserts.chosenPrefix`): those of the measure snapshots under the base prefix
    among `names` (as `takenLoopNums` reads them), as the output of an earlier run has, and those
    of the labels of `p` (`labelLoopNums`), so that no label of the checks it inserts is a label
    of `p`. When `sp` is the base prefix, no internal name of `p` starts with it, so there are no
    snapshots to read. The phase passes the names it chose `sp` from, so that the program is
    walked once. -/
def InsertLoopInvAsserts.avoidedLoopNums (names : List String) (sp : String) (p : Program) :
    Std.HashSet String :=
  let snapshots := if sp == InsertLoopInvAsserts.measurePrefix then {}
    else suffixesAfter names [InsertLoopInvAsserts.measurePrefix]
  snapshots.insertMany (labelLoopNums p)

/-- **Where the checks of a loop come from** (`AbstractedPhase.origin`): the entry and
    maintenance checks of an invariant (`entryAssertLabel`, `maintainAssertLabel`) are reported
    on one line for that invariant, and the two checks of a measure on one line for the measure,
    each under the loop's metadata for that invariant or measure. An invariant or a measure is
    not an assertion of the input, so these lines never join one. Only an assertion marked as
    this phase's (`InsertLoopInvAsserts.generatedMark`) is read so; every other assertion is the
    input's. -/
def insertLoopInvariantAssertsOrigin (a : Imperative.AssertId Expression) : AssertOrigin :=
  if !a.md.isGeneratedBy InsertLoopInvAsserts.generatedMark then .same else
  let p := insertLoopInvAssertPrefix
  let under (kind rest : String) : AssertOrigin := .generated ⟨s!"{p}{kind}_{rest}", a.md⟩
  if let some rest := a.label.dropPrefix? loopInvEntryPrefix then
    under "invariant" rest.toString
  else if let some rest := a.label.dropPrefix? loopInvMaintainPrefix then
    under "invariant" rest.toString
  else if let some rest := a.label.dropPrefix? loopInvMeasureLbPrefix then
    under "measure" rest.toString
  else if let some rest := a.label.dropPrefix? loopInvMeasureDecPrefix then
    under "measure" rest.toString
  else .same

/-- Pipeline phase that materializes loop invariant/measure verification
    conditions (`insertLoopInvariantAsserts`). -/
def insertLoopInvariantAssertsPipelinePhase : PipelinePhase where
  maintainsIdentPrefixes := true
  -- A marker label of the program is rejected. The measure snapshots are named under the
  -- snapshot prefix `InsertLoopInvAsserts.chosenPrefix p`, which no name of the program starts
  -- with, so a measure snapshot never captures one of them. Since the prefix is fresh by
  -- construction, the phase claims none (`Transform.withClaimedPrefixes` with no prefix). It
  -- numbers the loops avoiding the numbers of the program's measure snapshots under the base
  -- prefix and of its labels of checks (`InsertLoopInvAsserts.avoidedLoopNums`), so no label it
  -- generates is a label of the program. The prefixes are recorded when the run inserted checks.
  -- The snapshot prefix and the snapshot numbers come from one walk of the program.
  transform p :=
    let names := p.internalNames
    let sp := Strata.Name.freshPrefix names InsertLoopInvAsserts.measurePrefix
    Transform.withClaimedPrefixes "insertLoopInvariantAsserts" [] p
      (fun _ => do
        rejectMarkerLabels "the insertion of loop invariant checks" insertLoopInvAssumePrefix p
        insertLoopInvariantAsserts p (InsertLoopInvAsserts.avoidedLoopNums names sp p) sp)
      (recorded := fun changed _ => if changed then [sp, insertLoopInvAssumePrefix] else [])
  phase.name := "insertLoopInvariantAsserts"
  phase.validationPrefixes := [insertLoopInvAssumePrefix]
  phase.origin := some insertLoopInvariantAssertsOrigin
  phase.partOf label :=
    if label.startsWith loopInvEntryPrefix then some "entry"
    else if label.startsWith loopInvMaintainPrefix then some "maintenance"
    else if label.startsWith loopInvMeasureLbPrefix then some "lower bound"
    else if label.startsWith loopInvMeasureDecPrefix then some "decreases"
    else none
  phase.getValidation obligation :=
    if obligationHasLabelPrefix obligation insertLoopInvAssumePrefix then
      .modelToValidate (fun _ _ => /- TODO -/ none)
    else .modelPreserving
  -- The measure snapshot is an `init`, which declares rather than reassigns, so
  -- `staticSingleAssignment` survives; the invariants, measure and guard are
  -- relocated unchanged, so no redex appears.
  requires := factSet![.typeAnnotated]
  establishes := factSet![.noLoopInvariants, .noLoopMeasures]
  -- `noAssertOnlyCheckAssume` is declared, like every fact of this phase: the invariants and
  -- measures it materializes are `check`s and `assume`s. Proved outside the contract
  -- (`insertLoopInvariantAsserts_keeps_noAsserts`,
  -- `Strata/Transform/PhaseTransportNoAsserts.lean`).
  preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .staticSingleAssignment,
                      .noBetaRedexes, .noPrecondsFromFuncs, .noNondetGuards, .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered, .noCFGCycles,
                         .opsResolved, .closedFunctionBodies,
                         .typesWellKinded, .typesWellKindedAtDeclared,
                         .triggerOpsInTriggers, .noAssertOnlyCheckAssume]

end -- public section

end Core
