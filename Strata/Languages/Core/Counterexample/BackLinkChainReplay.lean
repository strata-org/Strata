/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.InterpreterReplay
public import Strata.DL.Imperative.InterpreterNested
public import Strata.Util.DecidableEqProps
public import Strata.Languages.Core.InterpreterInterruptBridge
public import Strata.Languages.Core.ReplayWF
public import Strata.DL.Imperative.Counterexample.Run
public import Strata.Languages.Core.Counterexample.Model
public import Strata.Languages.Core.Counterexample.ModelToValuation
public import Strata.Languages.Core.Counterexample.ValuationToRun
public import Strata.Languages.Core.ObligationExtraction
public import Strata.DL.Imperative.Counterexample.Valuation
public import Strata.Languages.Core.Counterexample.Run
public import Strata.Languages.Core.Counterexample.BackLink
public import Strata.Languages.Core.InterpreterProps
import all Strata.DL.Imperative.InterpreterReplayWork
import Strata.DL.Imperative.InterpreterReplayWorkProps
import all Strata.Languages.Core.Counterexample.Model
import all Strata.Languages.Core.Counterexample.ModelToValuation
import all Strata.Languages.Core.Counterexample.ValuationToRun
import all Strata.Languages.Core.Interpreter
import all Strata.Languages.Core.InterpreterReplay
import all Strata.Languages.Core.Counterexample.Run
import all Strata.Languages.Core.Counterexample.BackLink
import Strata.DL.Imperative.Counterexample.Tactics

open Imperative.StmtLift hiding CexValidity

/-! # Chain replay with slice merging (the shared standard replay step)

A `BackLinkOutcome`'s chain is a list of slices of one putative counterexample, in
execution order, with the gaps between consecutive slices *unconfirmed*: nothing says
the run from an earlier slice ever reaches the next one.  This module supplies the one
replay step every replay-based back-link runs to close such gaps:

replay from a slice `sᵢ` (consuming its oracle) step by step, and stop at the first of

* the **target firing** (a false assert / true cover at the target id) — `sᵢ`, extended
  by the oracle consumed so far, is then a counterexample in its own right;
* **reaching the start of a later slice `sⱼ`** — the two slices merge into
  `(sᵢ.cfg, consumed-prefix ++ sⱼ.oracle)`, the slices strictly between them are
  dropped, and the walk continues from the merged slice;
* **any other stop** (fuel or oracle exhausted, an engine refusal) — `sᵢ` is kept as
  an unconfirmed slice and the walk restarts from `sᵢ₊₁`.

"Reaching the start of `sⱼ`" is `configMatches`: the same program point exactly, and
stores that agree on an over-approximation of the variables the rest of the run may
read (`IConfig.readVars`).  Agreement is decided on that finite list.

Soundness does not rest on the walk: a claim the walk proposes is only returned after
one `replayCandidate` re-validation at its fuel (`chainReplayClaim`), so a merge the
replay does not actually support is discarded rather than trusted.

Both replays step the monadic interpreter over its own configurations (`IConfig`) from the
slice's configuration; stop points are compared with the interpreter's bookkeeping forgotten
(`IConfig.norm`).

Key definitions: `sliceRun`, `chainWalk`, `chainReplayClaim`, `chainReplayOutcome`. -/

namespace Core

open Imperative

public section

/-! ## The variables the rest of a run may read

The agreement check reads the variables `IConfig.readVars` lists.
A call is covered by its actuals and targets because Core has no global variables: the
callee starts from a fresh frame built only from the passed values (`callEntryStore`), its
internal variables are gone once it returns, and its outputs land in the caller's targets,
whose later reads are covered by the caller's own continuation.  `IConfig` has no
active-call-frame constructor: `replayStepCmd` runs a callee body to completion inside the
single interpreter step of its `.call`, so every configuration the step-by-step walk
(`attemptSlice`) inspects is at the caller's level, and the walk never matches a slice
start that lies inside a callee body. -/


/-- Same program point: `IConfig.samePointN` on the two configurations with the interpreter's
    bookkeeping forgotten (`IConfig.norm`). -/
def samePoint (c c' : IConfig Expression Command) : Bool :=
  IConfig.samePointN c.norm c'.norm

/-- Do the two stores agree on every variable of `vars`, both undefined or both defined with
    values equal up to metadata (`InterpLang.eqModuloMeta`)?  Decidable because `vars` is
    finite, unlike equality of the stores themselves (a store is a function). -/
def storesAgreeOn (σ σ' : RStore Expression) (vars : List Expression.Ident) : Bool :=
  vars.all fun x =>
    match σ x, σ' x with
    | some v, some v' => InterpLang.eqModuloMeta v v'
    | none, none => true
    | _, _ => false

/-- The walk's slice-start match of an interpreter configuration against a slice start: the same
    program point, and stores agreeing on an over-approximation of the variables the rest of the
    run may read. -/
def configMatches (current target : IConfig Expression Command) : Bool :=
  samePoint current target &&
    storesAgreeOn current.getEnv.store.get target.getEnv.store.get (IConfig.readVars target)

/-! ## One replay attempt from a slice -/

/-- The outcome of walking one slice forward. -/
inductive AttemptResult where
  /-- The target fired; `used` is the oracle consumed up to and including the firing
      step. -/
  | fired (used : List Expression.Expr)
  /-- The run reached the start of the stop configuration at index `index`, having
      consumed `used`. -/
  | hit (index : Nat) (used : List Expression.Expr)
  /-- No target and no slice start was reached. -/
  | stuck
  deriving Repr

/-- Step-by-step replay from `cex`, at fuel `fuel`, stopping at the first target firing
    or the first configuration matching an element of `stops`.  `stops` is matched only
    after at least one step, so the starting configuration never matches itself.

    The replay runs in `withDefaults defaults` oracle mode: once `cex`'s oracle is
    exhausted (e.g. inside a callee body the slice's oracle never covered), a choice is
    resolved by `defaults`.  Every value drawn — from the oracle or synthesized — is
    recorded in the replay state's `usedRev` at its draw position, so `used` is exactly
    the oracle a strict replay needs to reproduce this run.  The replay starts from `cex`'s
    configuration.

    Each step runs under the stop hook `targetInterrupt target fuel`, so a failing target
    occurrence throws in the step that emits it and the walk reads the firing off that one
    step's outcome.  The walk therefore never rescans the trace it has already seen: a
    rescan before every step costs one bounded evaluation of the target's condition per
    recorded occurrence of the target's id, which for a target inside a loop is one per
    iteration, and makes the walk quadratic in the iterations the replay runs.

    The walk is metered (`ReplayWM`, counted stop hook `Calls.targetInterruptW`) from `work`
    steps, which also pay for the firing check; a walk that runs out is `stuck`. Returns the
    work left. -/
def attemptSlice (π : String → Option Procedure) (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty →
      Option Expression.Expr) (fuel : Nat)
    (stops : List (IConfig Expression Command)) (cex : CexA Expression Command) (work : Nat) :
    AttemptResult × Nat :=
  go fuel cex.cfg { remaining := cex.oracle } work false
where
  /-- `budget` steps left, `work` the work left; `started` records whether a step has been
      taken. -/
  go (budget : Nat) (c : IConfig Expression Command) (st : ReplayState Expression)
      (work : Nat) (started : Bool) : AttemptResult × Nat :=
    match (if started then stops.findIdx? (configMatches c) else none) with
    | some i => (.hit i st.usedRev.reverse, work)
    | none =>
      match budget with
      | 0 => (.stuck, work)
      | budget + 1 =>
        match replayRunW
            (stepInterp (replayStepCmd (m := ReplayWM Expression) π defaultMaxCallDepth) fuel c)
            { base := { oracleConfig := .withDefaults defaults,
                        interruptOn := targetInterrupt target fuel },
              hook := Calls.targetInterruptW target fuel } st work with
        | (.error .outOfWork, _) => (.stuck, 0)
        | (.error _, st', w) =>
          match anyCountedLeft (Calls.assertFailureHaltW target fuel) st'.traceRev w with
          | some (true, w') => (.fired st'.usedRev.reverse, w')
          | some (false, w') => (.stuck, w')
          | none => (.stuck, 0)
        | (.ok c', st', w) => go budget c' st' w true

/-! ## The slicing replay (shared run loop)

A back-link whose pass abstracts part of the execution (call elimination replaces a
call by its contract; loop elimination replaces iterations by an arbitrary one)
cannot follow the downstream counterexample through that part: the downstream run
picks the abstracted values freely.  It replays the *source* instead, and at every
abstracted point it *cuts*: it closes the current slice, takes the values the
downstream picked from the oracle, and opens a new slice at the continuation.  The
gap between the two slices is an open reachability question, which the chain walk
(`chainWalk`) later tries to close with a real replay.

`sliceRun` is the one run loop; the pass-specific part is a `CutHandler`, consulted
before every interpreter step. -/

/-- What a pass-specific cut handler decides before a interpreter step. -/
inductive CutStep (H : Type) where
  /-- Take one ordinary interpreter step. -/
  | step
  /-- The handler's own check emitted a failing target occurrence; `st` is the replay
      state after the check. -/
  | fire (st : ReplayState Expression)
  /-- Stop the run: close the current slice with no claim. -/
  | stop
  /-- The handler took the step itself, without cutting: continue from `next` in state
      `st`, with handler state `h`. -/
  | moved (next : IConfig Expression Command) (st : ReplayState Expression) (h : H)
  /-- Cut: close the current slice with the oracle `closed` it consumed, and open a new
      one at `next`, whose oracle is `remaining`; continue from `next` with handler state
      `h`. -/
  | cut (next : IConfig Expression Command) (closed remaining : List Expression.Expr) (h : H)

/-- A pass-specific cut handler with state `H`: given its state, the eval fuel, the
    configuration about to be stepped, the replay state and the work left, decide what to do,
    with the work its own runs leave. -/
abbrev CutHandler (H : Type) :=
  H → Nat → IConfig Expression Command → ReplayState Expression → Nat → CutStep H × Nat

/-- The result of a slicing replay: the closed slices in execution order, and the
    claim (the last slice, with the oracle it consumed up to the target firing, and
    the fuel it must be re-checked at) if the target fired. -/
structure SliceResult where
  slices : List (CexA Expression Command)
  claim : Option (CexA Expression Command × Nat)
  /-- Why the replay stopped at an assumption, if it did (`lastAssumeStop`). -/
  stop : Option CexLift.UnconfirmedReason := none

/-- One replay step of `c` from the replay state `st` (callees resolved by `π`, eval fuel `fuel`,
    oracle mode `o`, stop hook `targetInterrupt target fuel`), metered (`ReplayWM`, counted stop
    hook `Calls.targetInterruptW`) from `work` steps: its outcome, replay state and the work
    left, `none` when it runs out. -/
def replayStepW (π : String → Option Procedure) (target : AssertId Expression)
    (fuel : Nat)
    (o : OracleMode Expression) (c : IConfig Expression Command) (st : ReplayState Expression)
    (work : Nat) :
    Option (Except StopReason (IConfig Expression Command) × ReplayState Expression × Nat) :=
  match replayRunW
      (stepInterp (replayStepCmd (m := ReplayWM Expression) π defaultMaxCallDepth) fuel c)
      { base := { oracleConfig := o, interruptOn := targetInterrupt target fuel },
        hook := Calls.targetInterruptW target fuel } st work with
  | (.error .outOfWork, _) => none
  | (r, st', w) => some (r, st', w)

/-- Does the replay state record a failing occurrence of `target`? -/
def targetFired (target : AssertId Expression) (fuel : Nat) (st : ReplayState Expression) :
    Bool :=
  st.traceRev.any (assertFailureHalt target fuel)

/-- **The slicing replay.**  Replay step by step from `start` (strict oracle, callees
    resolved by `π`, eval fuel `fuel`, at most `fuel` interpreter steps, handler moves and
    cuts overall), consulting `handler` (initial state `h₀`) before each step.  The
    current slice is `(sliceStart, sliceOracle)`; the oracle it consumed so far is the
    replay state's `usedRev`.

    * the target fires (in a interpreter step or in the handler's check) — the current slice,
      with the oracle consumed up to the firing, becomes the claim at `fuel`;
    * the handler cuts — the current slice is closed with the oracle the handler says it
      consumed and a new slice opens at the handler's configuration with the handler's
      oracle;
    * the handler moves — the run continues from the handler's configuration and state;
    * anything else stops the run (fuel or oracle exhausted, an engine refusal, the end
      of the program, or the handler) — the current slice is closed with no claim and keeps the
      whole oracle it was opened with.

    Each step of the run itself takes the stop hook `targetInterrupt target fuel`, so a
    failing target occurrence throws in the step that emits it and is read off that step's
    outcome; the run never rescans the trace it has already seen (which, the target's
    condition being evaluated once per recorded occurrence of its id, is quadratic in the
    iterations a target inside a loop runs).  A handler that takes steps of its own
    (`loopElimCutHandler`, `callElimCutHandler`) takes the same hook and reports a firing
    as `.fire`; the firing check on `.moved` covers a handler that does not.

    The run's own steps and the runs of its handler are metered (`ReplayWM`, counted stop hook
    `Calls.targetInterruptW`) from `work` steps, which they consume in turn and which also pay
    for the firing check after a step; a run that runs out stops with no claim. A step that ends
    with an error after an assumption that does not hold records it (`lastAssumeStop`, within the
    work left, which it does not consume). Returns the work left. -/
def sliceRun {H : Type} (π : String → Option Procedure)
    (target : AssertId Expression)
    (fuel : Nat) (handler : CutHandler H) (h₀ : H) (start : CexA Expression Command)
    (work : Nat) : SliceResult × Nat :=
  go fuel work h₀ start.cfg { remaining := start.oracle } start.cfg start.oracle []
where
  /-- `budget` interpreter steps left, `work` the work left; `acc` the closed slices, most
      recent first. -/
  go (budget work : Nat) (h : H) (c : IConfig Expression Command) (st : ReplayState Expression)
      (sliceStart : IConfig Expression Command) (sliceOracle : List Expression.Expr)
      (acc : List (CexA Expression Command)) : SliceResult × Nat :=
    let open_ : CexA Expression Command := { cfg := sliceStart, oracle := sliceOracle }
    let stopped : SliceResult := { slices := (open_ :: acc).reverse, claim := none }
    let claimAt (st' : ReplayState Expression) : SliceResult :=
      { slices := acc.reverse,
        claim := some ({ cfg := sliceStart, oracle := st'.usedRev.reverse }, fuel) }
    if c.Done then (stopped, work)
    else
      match budget with
      | 0 => (stopped, work)
      | budget + 1 =>
        match handler h fuel c st work with
        | (.fire st', w) => (claimAt st', w)
        | (.stop, w) => (stopped, w)
        | (.moved next st' h', w) =>
          if targetFired target fuel st' then (claimAt st', w)
          else go budget w h' next st' sliceStart sliceOracle acc
        | (.cut next closed remaining h', w) =>
          go budget w h' next { remaining := remaining } next remaining
            ({ cfg := sliceStart, oracle := closed } :: acc)
        | (.step, w) =>
          match replayRunW
              (stepInterp (replayStepCmd (m := ReplayWM Expression) π defaultMaxCallDepth) fuel c)
              { base := { oracleConfig := .strict, interruptOn := targetInterrupt target fuel },
                hook := Calls.targetInterruptW target fuel } st w with
          | (.error .outOfWork, _) => (stopped, 0)
          | (.error _, st', w) =>
            match anyCountedLeft (Calls.assertFailureHaltW target fuel) st'.traceRev w with
            | some (true, w') => (claimAt st', w')
            | some (false, w') =>
              ({ stopped with stop := lastAssumeStop fuel st'.traceRev w' }, w')
            | none => (stopped, 0)
          | (.ok c', st', w) => go budget w h c' st' sliceStart sliceOracle acc

/-! ## The chain walk -/

/-- The start configurations a walk may stop at: those of the slices `rest`, then the
    claim's (if any) last. -/
private def stopConfigs (rest : List (CexA Expression Command))
    (claim : Option (CexA Expression Command × Nat)) : List (IConfig Expression Command) :=
  rest.map (·.cfg) ++ claim.toList.map (·.1.cfg)

/-- Walk the chain `slices` (with trailing `claim`) merging slices, at per-attempt fuel
    `fuel`.  Returns the reduced chain: the slices kept unconfirmed, and the claim —
    the incoming one, one inherited through a merge, or one newly found by a target
    firing.  The claim this returns is a *proposal*: `chainReplayClaim` re-validates it
    before any back-link emits it.  The attempts (`attemptSlice`) run from `work` steps, each
    from the steps the previous one left; also returns the work left. -/
def chainWalk (π : String → Option Procedure) (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty →
      Option Expression.Expr) (fuel : Nat)
    (slices : List (CexA Expression Command))
    (claim : Option (CexA Expression Command × Nat)) (work : Nat) :
    (List (CexA Expression Command) × Option (CexA Expression Command × Nat)) × Nat :=
  match slices with
  | [] => (([], claim), work)
  | s :: rest =>
    match attemptSlice π target defaults fuel (stopConfigs rest claim) s work with
    | (.fired used, w) =>
      -- The target is reached from `s` itself: it becomes the claim and every later
      -- slice is dropped.
      (([], some ({ cfg := s.cfg, oracle := used }, fuel)), w)
    | (.hit i used, w) =>
      if hi : i < rest.length then
        -- Merge with the later slice `rest[i]`, dropping the slices in between, and
        -- continue from the merged slice.
        let sj := rest[i]
        let merged : CexA Expression Command := { cfg := s.cfg, oracle := used ++ sj.oracle }
        chainWalk π target defaults fuel (merged :: rest.drop (i + 1)) claim w
      else
        -- The stop was the claim's own slice: the merged slice inherits the claim, with
        -- the fuel of this attempt added to the claim's fuel.
        match claim with
        | some (c, f) => (([], some ({ cfg := s.cfg, oracle := used ++ c.oracle }, fuel + f)), w)
        | none => ((s :: rest, claim), w)
    | (.stuck, w) =>
      let ((kept, claim'), w') := chainWalk π target defaults fuel rest claim w
      ((s :: kept, claim'), w')
  termination_by slices.length
  decreasing_by all_goals grind

/-! ## The re-validated claim a back-link may emit -/

/-- Executable form of `isTopLevelAt`'s configuration test. -/
def isTopLevelAtB (stmts : List (Stmt Expression Command))
    (cfg : IConfig Expression Command) : Bool :=
  match cfg with
  | .stmts ss _ => decide (ss = stmts)
  | _ => false

/-- `isTopLevelAtB` comparing the statement lists by pointer first (`ptrFastEq`). -/
def isTopLevelAtBPtr (stmts : List (Stmt Expression Command))
    (cfg : IConfig Expression Command) : Bool :=
  match cfg with
  | .stmts ss _ => ptrFastEq ss stmts
  | _ => false

/-- `isTopLevelAtB` is `isTopLevelAtBPtr`, which the compiler runs in its place. -/
@[csimp] theorem isTopLevelAtB_eq_ptr : @isTopLevelAtB = @isTopLevelAtBPtr := by
  funext stmts cfg
  cases cfg <;> try rfl
  exact (ptrFastEq_eq_decide _ _).symm

/-- The guessed replay fuel used whenever a counterexample must be replayed without a
    fuel derived from the obligation.  A guess, not derived from the program: a replay
    that needs more is reported unconfirmed, never wrongly confirmed. -/
def replayFuelGuess : Nat := 10000

/-- The metered configuration of a replay of the lift at the target `target` and fuel `fuel`,
    with the oracle policy `oracleConfig`: the enforcing stop hook (`enforceInterrupt`), decided
    by its counted form (`Calls.enforceInterruptW`). -/
@[expose] def liftReplayWCfg (target : AssertId Expression) (fuel : Nat)
    (oracleConfig : OracleMode Expression) : ReplayWCfg Expression :=
  { base := { interruptOn := enforceInterrupt target fuel, oracleConfig },
    hook := Calls.enforceInterruptW target fuel }

/-- Re-validate a candidate counterexample: run it under a default-filling,
    interrupt-on-target search, and if that reaches the failing target, strictly
    re-validate under the consumed oracle.  The runs are metered (`ReplayWM`) from `work` steps,
    the second from the steps the first left; a run that runs out gives no verdict.  Returns the
    re-validated `CexA` with its fuel, or `none`, and the work left. -/
@[expose] def replayCandidate (π : String → Option Procedure)
    (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty → Option
        Expression.Expr)
    (candidate : CexCandidateA Expression Command) (fuel work : Nat) :
    Option (CexA Expression Command × Nat) × Nat :=
  if !candidate.sourceRelation candidate.cfg then (none, work)
  else
      match runReplayWLeft (runCoreInterp (m := ReplayWM Expression) π fuel candidate.cfg)
               (liftReplayWCfg target fuel (.withDefaults defaults))
               (Calls.assertFailureHaltW target fuel) work candidate.oracle with
      | ((.genuine, used), w) =>
        let cex : CexA Expression Command :=
          { cfg := candidate.cfg, oracle := used }
        match runReplayWLeft (runCoreInterp (m := ReplayWM Expression) π fuel cex.cfg)
                 (liftReplayWCfg target fuel .strict)
                 (Calls.assertFailureHaltW target fuel) w cex.oracle with
        | ((.genuine, _), w') => (some (cex, fuel), w')
        | (_, w') => (none, w')
      | (_, w) => (none, w)

/-- `runCoreInterp` in `ReplayWM`, computed by `runInterpNested`, which runs the inner
    configuration of each block context on its own: the run of a candidate in a tower of
    nested blocks is then linear, not quadratic, in the tower's depth. -/
def runCoreInterpNested (π : String → Option Procedure) (fuel : Nat)
    (cfg : IConfig Expression Command) : ReplayWM Expression (IConfig Expression Command) :=
  (·.1) <$> runInterpNested (replayStepCmd π defaultMaxCallDepth) fuel cfg
    { parent := cfg.getEnv.store, defined := none }

/-- `replayCandidate` with its interpreter runs computed by `runCoreInterpNested`. -/
def replayCandidateNested (π : String → Option Procedure)
    (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty → Option
        Expression.Expr)
    (candidate : CexCandidateA Expression Command) (fuel work : Nat) :
    Option (CexA Expression Command × Nat) × Nat :=
  if !candidate.sourceRelation candidate.cfg then (none, work)
  else
      match runReplayWLeft (runCoreInterpNested π fuel candidate.cfg)
               (liftReplayWCfg target fuel (.withDefaults defaults))
               (Calls.assertFailureHaltW target fuel) work candidate.oracle with
      | ((.genuine, used), w) =>
        let cex : CexA Expression Command :=
          { cfg := candidate.cfg, oracle := used }
        match runReplayWLeft (runCoreInterpNested π fuel cex.cfg)
                 (liftReplayWCfg target fuel .strict)
                 (Calls.assertFailureHaltW target fuel) w cex.oracle with
        | ((.genuine, _), w') => (some (cex, fuel), w')
        | (_, w') => (none, w')
      | (_, w) => (none, w)

/-- A `throw` in `ReplayWM` ends the computation. -/
private theorem replayWM_throw_bind {α β : Type} (e : StopReason)
    (f : α → ReplayWM Expression β) : (throw e : ReplayWM Expression α) >>= f = throw e := rfl

/-- `ReplayWM`'s `tick` spends one step, then runs the step it wraps. -/
private theorem replayWM_tickIsCharge : TickIsCharge (P := Expression) (m := ReplayWM Expression) :=
  ⟨InterpMeter.tick (P := Expression) (pure ()), fun x => by
    funext c
    refine ExceptT.ext (funext fun s => ?_)
    rcases s with ⟨st, _ | w⟩ <;> rfl⟩

/-- `replayCandidate` is `replayCandidateNested`, which the compiler runs in its place. -/
@[csimp] theorem replayCandidate_eq_nested : @replayCandidate = @replayCandidateNested := by
  funext π target defaults candidate fuel work
  have hrun : ∀ (sc : StepCmdM Expression Command (ReplayWM Expression)) fuel cfg,
      runInterp sc fuel cfg = (·.1) <$> runInterpNested sc fuel cfg
        { parent := cfg.getEnv.store, defined := none } := fun sc fuel cfg =>
    runInterp_eq_nested_meter replayWM_throw_bind replayWM_tickIsCharge sc fuel cfg _
  simp only [replayCandidate, replayCandidateNested, runCoreInterpNested, runCoreInterp,
    Calls.runCallInterp, hrun]
  rfl

/-- `replayCandidate` with the reason the run that decided its result stopped at an assumption
    (`replayAssumptionStop`), read off that run: `none` when it re-validates the candidate, when
    the candidate is not related to its source, and when no run stopped at an assumption. -/
@[expose] def replayCandidateStop (π : String → Option Procedure)
    (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty → Option
        Expression.Expr)
    (candidate : CexCandidateA Expression Command) (fuel work : Nat) :
    (Option (CexA Expression Command × Nat) × Nat) × Option CexLift.UnconfirmedReason :=
  if !candidate.sourceRelation candidate.cfg then ((none, work), none)
  else
      match runReplayWLeftStop (runCoreInterp (m := ReplayWM Expression) π fuel candidate.cfg)
               (liftReplayWCfg target fuel (.withDefaults defaults))
               (Calls.assertFailureHaltW target fuel) work candidate.oracle
               (replayAssumptionStop fuel) with
      | (((.genuine, used), w), _) =>
        let cex : CexA Expression Command :=
          { cfg := candidate.cfg, oracle := used }
        match runReplayWLeftStop (runCoreInterp (m := ReplayWM Expression) π fuel cex.cfg)
                 (liftReplayWCfg target fuel .strict)
                 (Calls.assertFailureHaltW target fuel) w cex.oracle
                 (replayAssumptionStop fuel) with
        | (((.genuine, _), w'), _) => ((some (cex, fuel), w'), none)
        | ((_, w'), stop) => ((none, w'), stop)
      | ((_, w), stop) => ((none, w), stop)

/-- `replayCandidateStop` with its interpreter runs computed by `runCoreInterpNested`. -/
def replayCandidateStopNested (π : String → Option Procedure)
    (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty → Option
        Expression.Expr)
    (candidate : CexCandidateA Expression Command) (fuel work : Nat) :
    (Option (CexA Expression Command × Nat) × Nat) × Option CexLift.UnconfirmedReason :=
  if !candidate.sourceRelation candidate.cfg then ((none, work), none)
  else
      match runReplayWLeftStop (runCoreInterpNested π fuel candidate.cfg)
               (liftReplayWCfg target fuel (.withDefaults defaults))
               (Calls.assertFailureHaltW target fuel) work candidate.oracle
               (replayAssumptionStop fuel) with
      | (((.genuine, used), w), _) =>
        let cex : CexA Expression Command :=
          { cfg := candidate.cfg, oracle := used }
        match runReplayWLeftStop (runCoreInterpNested π fuel cex.cfg)
                 (liftReplayWCfg target fuel .strict)
                 (Calls.assertFailureHaltW target fuel) w cex.oracle
                 (replayAssumptionStop fuel) with
        | (((.genuine, _), w'), _) => ((some (cex, fuel), w'), none)
        | ((_, w'), stop) => ((none, w'), stop)
      | ((_, w), stop) => ((none, w), stop)

/-- `replayCandidateStop` is `replayCandidateStopNested`, which the compiler runs in its
    place. -/
@[csimp] theorem replayCandidateStop_eq_nested :
    @replayCandidateStop = @replayCandidateStopNested := by
  funext π target defaults candidate fuel work
  have hrun : ∀ (sc : StepCmdM Expression Command (ReplayWM Expression)) fuel cfg,
      runInterp sc fuel cfg = (·.1) <$> runInterpNested sc fuel cfg
        { parent := cfg.getEnv.store, defined := none } := fun sc fuel cfg =>
    runInterp_eq_nested_meter replayWM_throw_bind replayWM_tickIsCharge sc fuel cfg _
  simp only [replayCandidateStop, replayCandidateStopNested, runCoreInterpNested, runCoreInterp,
    Calls.runCallInterp, hrun]
  rfl

/-- The result of `replayCandidateStop` without the label is that of `replayCandidate`. -/
theorem replayCandidateStop_fst (π : String → Option Procedure) (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty → Option
        Expression.Expr)
    (candidate : CexCandidateA Expression Command) (fuel work : Nat) :
    (replayCandidateStop π target defaults candidate fuel work).1 =
      replayCandidate π target defaults candidate fuel work := by
  unfold replayCandidateStop replayCandidate
  split
  · rfl
  rw [← runReplayWLeftStop_fst (stopOf := replayAssumptionStop fuel)]
  generalize runReplayWLeftStop (runCoreInterp (m := ReplayWM Expression) π fuel candidate.cfg)
    (liftReplayWCfg target fuel (.withDefaults defaults)) (Calls.assertFailureHaltW target fuel)
    work candidate.oracle (replayAssumptionStop fuel) = p
  obtain ⟨⟨⟨_ | _ | _, o⟩, w⟩, _⟩ := p <;> try rfl
  dsimp only
  rw [← runReplayWLeftStop_fst (stopOf := replayAssumptionStop fuel)]
  generalize runReplayWLeftStop (runCoreInterp (m := ReplayWM Expression) π fuel candidate.cfg)
    (liftReplayWCfg target fuel .strict) (Calls.assertFailureHaltW target fuel) w o
    (replayAssumptionStop fuel) = q
  obtain ⟨⟨⟨_ | _ | _, _⟩, _⟩, _⟩ := q <;> rfl

/-- Search an ordered candidate list (outermost first); first that validates.  The candidates'
    runs share `work` steps, each from the steps the previous one left; also returns the work
    left. -/
@[expose] def replayCandidateLadder (π : String → Option Procedure)
    (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty → Option
        Expression.Expr)
    (candidates : List (CexCandidateA Expression Command)) (fuel work : Nat) :
    Option (CexA Expression Command × Nat) × Nat :=
  match candidates with
  | [] => (none, work)
  | c :: cs =>
    match replayCandidate π target defaults c fuel work with
    | (some r, w) => (some r, w)
    | (none, w) => replayCandidateLadder π target defaults cs fuel w

/-- **The standard replay step of a back-link**, as a claim usable at the source unit
    `stmts`: walk the incoming outcome's chain merging slices, then *re-validate* the
    proposed claim with one `replayCandidate` at its fuel.  `none` unless the walk
    proposes a claim that both re-validates and is strictly inside `stmts` (a claim at
    the top of `stmts` is the top-level claim the back-link searches for directly, and
    is not routed through here).  The returned counterexample is `replayCandidate`'s
    own output.  The walk and the re-validation share `work` steps; also returns the work
    left. -/
@[expose] def chainReplayClaim (π : String → Option Procedure)
    (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty →
      Option Expression.Expr)
    (stmts : List (Stmt Expression Command)) (o : BackLinkOutcome Expression Command)
    (work : Nat) : Option (CexA Expression Command × Nat) × Nat :=
  match chainWalk π target defaults replayFuelGuess o.slices o.claim.get? work with
  | ((_, none), w) => (none, w)
  | ((_, some (cand, f)), w) =>
    if isTopLevelAtB stmts cand.cfg then (none, w)
    else replayCandidate π target defaults { cfg := cand.cfg, oracle := cand.oracle } f w

/-- **Chain replay as an outcome** at the source unit `stmts`, headed by the top-level
    slice `top`: walk the chain of `o` merging slices, then re-validate the proposed
    claim with one `replayCandidate` at its fuel.  A re-validated claim at the top of
    `stmts` is the lone claim; one strictly inside `stmts` follows the unconfirmed `top`; no
    (re-validated) claim leaves `top` alone, with the reason of the walk or the re-validation
    (out of work when it runs out) above the reason of `o` (`UnconfirmedReason.above`).  The
    walk and the re-validation share `work` steps. -/
@[expose] def chainReplayOutcome (π : String → Option Procedure)
    (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty →
      Option Expression.Expr)
    (stmts : List (Stmt Expression Command)) (top : CexA Expression Command)
    (o : BackLinkOutcome Expression Command) (work : Nat) : BackLinkOutcome Expression Command :=
  match chainWalk π target defaults replayFuelGuess o.slices o.claim.get? work with
  | ((_, none), w) => ⟨[top], .unconfirmed (o.reason.above (.ofLeft w))⟩
  | ((_, some (cand, f)), w) =>
    match replayCandidateStop π target defaults { cfg := cand.cfg, oracle := cand.oracle } f w
    with
    | ((none, w'), stop) => ⟨[top], .unconfirmed (o.reason.above (.ofStop stop w'))⟩
    | ((some claim, _), _) =>
      if isTopLevelAtB stmts claim.1.cfg then ⟨[], .confirmed claim.1 claim.2⟩
      else ⟨[top], .confirmed claim.1 claim.2⟩

end -- public section

end Core
