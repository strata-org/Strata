/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Counterexample.BackLinkExact
public import Strata.Languages.Core.Counterexample.BackLinkPhases
public import Strata.Languages.Core.Counterexample.RunTarget
public import Strata.DL.Imperative.Counterexample.Pipeline
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterObs
import all Strata.DL.Imperative.InterpreterCall
import all Strata.Languages.Core.InterpreterReplay
import all Strata.Languages.Core.Counterexample.BackLinkExact
import all Strata.DL.Imperative.Counterexample.Run
import all Strata.DL.Imperative.Counterexample.BackLink
import all Strata.DL.Imperative.Counterexample.RunProps
import all Strata.DL.Imperative.Counterexample.BackLinkProps
import all Strata.Languages.Core.Counterexample.BackLinkPhases
import all Strata.Languages.Core.Counterexample.Run
import all Strata.Languages.Core.Counterexample.BackLink
import all Strata.Languages.Core.Counterexample.ValuationToRun
import Strata.DL.Imperative.Counterexample.Tactics

open Imperative.StmtLift hiding CexValidity
open Core.StmtLift

/-! # Counterexample targets: assertions and loop verification conditions

A back-link lifts a counterexample *for a target*, the obligation it violates.  An assertion is
named by its id (`AssertId`) and fires on a replay event.  A loop verification condition (VC:
the invariant at entry or after an iteration, the measure's lower bound or decrease) is not a
statement of the source program; it is named by the loop's metadata and the VC kind
(`LoopVCId`), and its failure is a run reaching the loop at the relevant moment in a store
where the VC's expression evaluates to false.

`RunTarget` defines `Target`; `Counterexample.Run` defines `loopVCRun` (the
replay deciding a loop-VC target) and claim validity over targets, `genuineFeasibleT`
(`genuineFeasible` for an assertion, `loopVCRun` for a loop VC).

Key definitions: `directTargetBackLink` (the direct back-link of a target),
`TargetedBackLinkPreserves` (per-level preservation of a target-rewriting link),
`ForwardChainT` (a forward chain of such links), `callElimBackLinkT`.  Their properties
are in `BackLinkTargetProps`. -/

namespace Core

open Imperative
open BackLinkOutcome

public section

/-! ## Direct back-links over `Target`

The analogue of `directAssertionBackLink` for every kind of target: rebuild the top of the
source unit from the environment and oracle of the incoming chain's head, and decide the
target there.  A loop VC or a point check is decided by its walk (`loopVCRun`,
`pointRun`) at the shared replay fuel; an assertion, or a declaration check (an assertion
of its derived unit), by `directAssertionBackLink`. -/

/-- Direct back-link for a target decided by `check`: the rebuilt top claims the target
    when `check` accepts it at the shared replay fuel, and is otherwise kept as an
    unconfirmed slice. -/
@[expose] def directCheckedBackLink (name : String)
    (check : Nat → CexA Expression Command → Bool) : BackLink Expression Command Command where
  name := name
  lift := fun st incoming =>
    match incoming.chain.head? with
    | none => .empty
    | some inTop =>
      if st.isEmpty then .empty else
        let top : CexA Expression Command :=
          { cfg := .stmts st inTop.cfg.getEnv,
            oracle := inTop.oracle }
        if check replayFuelGuess top then ⟨[], .confirmed top replayFuelGuess⟩
        else ⟨[top], .unconfirmed incoming.reason⟩

/-! ### Back-links that share a stage's work in sequence

A linked phase's back-link may run more than one metered replay for one outcome: a primary
run, then a fallback where the primary claims nothing. All of them draw on the phase's one
share of the work budget (`LiftWorkBudget`), in sequence: each run starts from the steps the
runs before it left. `WorkCheck` and `WorkLink` are a check and a back-link run from a given
number of steps, which also return the steps they leave; `WorkLink.at w` is the back-link
that runs from `w` steps. -/

/-- What a check run from a number of steps of work (`WorkCheck`) gives. -/
structure WorkCheckResult where
  /-- Whether the check accepts the counterexample. -/
  accepts : Bool
  /-- The steps of work the check leaves. -/
  left : Nat
  /-- The assumption the check's replay stopped at, if it did. -/
  stop : Option CexLift.UnconfirmedReason := none

/-- A check run from a number of steps of work: from a fuel, a counterexample and `w` steps,
    what it gives (`WorkCheckResult`). -/
abbrev WorkCheck := Nat → CexA Expression Command → Nat → WorkCheckResult

/-- A back-link run from a number of steps of work: from the input unit, the outcome at the
    phase's output and `w` steps, the outcome at the input unit and the steps it leaves. -/
structure WorkLink where
  /-- The name the link reports under. -/
  name : String
  /-- The outcome at the input unit and the steps left, from `w` steps. -/
  liftW : List (Stmt Expression Command) → BackLinkOutcome Expression Command → Nat →
    BackLinkOutcome Expression Command × Nat

/-- The back-link that runs `l` from `w` steps of work. -/
@[expose] def WorkLink.at (l : WorkLink) (w : Nat) : BackLink Expression Command Command where
  name := l.name
  lift st o := (l.liftW st o w).1

/-- A back-link that runs no metered work, as a `WorkLink`: it leaves every step. -/
@[expose] def WorkLink.ofLink (l : BackLink Expression Command Command) : WorkLink where
  name := l.name
  liftW st o w := (l.lift st o, w)

/-- `l`, lifting nothing (and spending nothing) at an empty unit. -/
@[expose] def WorkLink.guardEmptyUnit (l : WorkLink) : WorkLink where
  name := l.name
  liftW st o w := if st.isEmpty then (.empty, w) else l.liftW st o w

/-- `fallback` where `primary` translates nothing of a non-empty chain, from the steps
    `primary` leaves. -/
@[expose] def WorkLink.orElseIfEmpty (primary fallback : WorkLink) : WorkLink where
  name := primary.name
  liftW st o w :=
    let r := primary.liftW st o w
    if r.1.chain.isEmpty && !o.chain.isEmpty then fallback.liftW st o r.2 else r

/-- `fallback`'s outcome where `primary` claims nothing and `fallback`, run from the steps
    `primary` leaves, does; where neither does, `primary`'s outcome with `fallback`'s reason
    above `primary`'s (`UnconfirmedReason.above`). -/
@[expose] def WorkLink.preferClaim (primary fallback : WorkLink) : WorkLink where
  name := primary.name
  liftW st o w :=
    let r := primary.liftW st o w
    if r.1.claim.isNone then
      let r' := fallback.liftW st o r.2
      if r'.1.claim.isSome then r'
      else (⟨r.1.slices, .unconfirmed (r.1.reason.above r'.1.reason)⟩, r'.2)
    else r

/-- `directCheckedBackLink` with a check run from the steps of work it is given: the rebuilt
    top claims the target when `check` accepts it at the shared replay fuel. -/
@[expose] def directCheckedWorkLink (name : String) (check : WorkCheck) : WorkLink where
  name := name
  liftW := fun st incoming w =>
    match incoming.chain.head? with
    | none => (.empty, w)
    | some inTop =>
      if st.isEmpty then (.empty, w) else
        let top : CexA Expression Command :=
          { cfg := .stmts st inTop.cfg.getEnv,
            oracle := inTop.oracle }
        let d := check replayFuelGuess top w
        (if d.accepts then ⟨[], .confirmed top replayFuelGuess⟩
         else ⟨[top], .unconfirmed (incoming.reason.above (.ofStop d.stop d.left))⟩, d.left)

/-- The loop-VC walk of `id` as a check from the steps it is given (`targetWalkWork`): it
    accepts when the walk decides `true`, and reports where the walk stops. -/
@[expose] def loopVCWorkCheck (π : String → Option Procedure) (id : LoopVCId) : WorkCheck :=
  fun f c w =>
    let r := targetWalkWork π (loopVCFire id f) f c w
    { accepts := r.1 == some true, left := r.2.1, stop := r.2.2 }

/-- The point-check walk of `id` as a check from the steps it is given (`targetWalkWork`): it
    accepts when the walk decides `true`, and reports where the walk stops. -/
@[expose] def pointWorkCheck (π : String → Option Procedure) (id : PointCheckId) : WorkCheck :=
  fun f c w =>
    let r := targetWalkWork π (pointFire id f) f c w
    { accepts := r.1 == some true, left := r.2.1, stop := r.2.2 }

/-- Direct back-link for a loop-VC target: the loop-VC walk from `liftWorkBudget` steps. -/
@[expose] def directLoopVCBackLink [LiftWorkBudget] (π : String → Option Procedure) (id : LoopVCId)
    (name : String) : BackLink Expression Command Command :=
  (directCheckedWorkLink name (loopVCWorkCheck π id)).at liftWorkBudget

/-- Direct back-link for a point-check target: the point-check walk from `liftWorkBudget`
    steps. -/
@[expose] def directPointBackLink [LiftWorkBudget] (π : String → Option Procedure)
    (id : PointCheckId)
    (name : String) : BackLink Expression Command Command :=
  (directCheckedWorkLink name (pointWorkCheck π id)).at liftWorkBudget

/-- **The direct back-link of a target**: `directAssertionBackLink` for an assertion and
    for a declaration check (at its assertion), the checked direct back-link deciding by
    `loopVCRun` for a loop VC and by `pointRun` for a point check. -/
@[expose] def directTargetBackLink [LiftWorkBudget] (π : String → Option Procedure)
    (name : String) :
    Target → BackLink Expression Command Command
  | .assert a => directAssertionBackLink π a name
  | .loopVC id => directLoopVCBackLink π id name
  | .atPoint id => directPointBackLink π id name
  | .declCheck id => directAssertionBackLink π id.check name

/-! ## Target-threading composition over `Target`

`composeTargeted` instantiates each link at the target as rewritten by the links
downstream of it (`TargetedBackLink.upstream`).  Validity is then per level: the
outcome at a phase's output is valid for the target there, and the lifted outcome at
its input is valid for the rewritten target. -/

/-- Per-level preservation for a target-rewriting link: for every target `t` at the
    phase's output, an outcome valid for `t` at the output unit lifts to one valid for
    `link.upstream t` at the input unit, the link being built at `link.upstream t`. -/
abbrev TargetedBackLinkPreserves (π : String → Option Procedure)
    (T : List (Stmt Expression Command) → Option (List (Stmt Expression Command)))
    (link : TargetedBackLink Expression Command Target) : Prop :=
  CexLift.TargetedPreserves isTopLevelAt CexWF (genuineFeasibleT π) T link

/-- Forward chain of target-rewriting passes, in forward order, mapping the
    global-source unit to the final unit, each with its per-level preservation fact. -/
abbrev ForwardChainT (π : String → Option Procedure) :
    List (TargetedBackLink Expression Command Target) →
    List (List (Stmt Expression Command) → Option (List (Stmt Expression Command))) →
    List (Stmt Expression Command) → List (Stmt Expression Command) → Type :=
  CexLift.ForwardChainT isTopLevelAt CexWF (genuineFeasibleT π)

/-- The per-link input units a `ForwardChainT` traverses, in forward order. -/
abbrev ForwardChainT.inputUnits {π} {links Ts} {st st' : List (Stmt Expression Command)}
    (h : ForwardChainT π links Ts st st') : List (List (Stmt Expression Command)) :=
  CexLift.ForwardChainT.inputUnits h

/-- The call-elimination back-link over `Target`: `callElimBackLink` for an assertion
    target, the direct back-link of the target otherwise. -/
@[expose] def callElimBackLinkT [LiftWorkBudget] (π : String → Option Procedure)
    (origins : List CallElim.CallOrigin) : Target → BackLink Expression Command Command
  | .assert a => callElimBackLink π a origins
  | t => directTargetBackLink π "callElim" t

end -- public section

end Core
