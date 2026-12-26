/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.InterpreterCall

/-! # `ReplayWM`: the replay monad metered by a work budget

`ReplayWM` is `ReplayM` with a work budget: its state carries, next to the `ReplayState`, the
number of steps the run may still spend, and survives a throw.  Each engine step
(`InterpMeter.tick`) spends one step, each expression evaluation (`InterpMeter.evalE`) spends the
steps of the language's counted evaluator (`InterpLangCounted.countedEval`), and each emitted
event spends the steps the counted stop hook (`ReplayWCfg.hook`) takes to decide it.  A run that
needs more than it has left stops with `StopReason.outOfWork`, which supports no verdict.

`runReplayW` runs a `ReplayWM` program from a budget and classifies it as `runReplay` does, the
halt predicate checked over the trace by a counted evaluation (`anyCounted`) from the work left.
The counted counterparts of the replay predicates of `Calls` are `Calls.assertFailureHaltW`,
`Calls.enforceInterruptW`, `Calls.PathFeasibleBW` and `Calls.PathFeasibleBWIf`;
`Calls.failingAssumeW` finds, counted as `Calls.PathFeasibleBW` counts it, the assumption at
which that check fails, and `Calls.PathFeasibleBWIfAt` is `Calls.PathFeasibleBWIf` with that
assumption.

Lemmas (`WorkBridge`: a metered run that does not run out of work is the `ReplayM` run) are in
`InterpreterReplayWorkProps.lean`. -/

namespace Imperative

public section

variable {P : PureExpr} {CmdT : Type}

/-- A language's bounded evaluator, counting its work. -/
class InterpLangCounted (P : PureExpr) [InterpLang P] where
  /-- `countedEval fuel budget factory store e`: `none` when evaluating `e` at fuel `fuel` needs
      more than `budget` steps, and otherwise the result of `InterpLang.boundedEval` with the
      budget left. -/
  countedEval : Nat → Nat → InterpLang.RFactory P → RStore P → P.Expr →
    Option (Option P.Expr × Nat)
  /-- A counted evaluation that stays within its budget gives the bounded evaluator's result. -/
  countedEval_agrees : ∀ fuel budget factory store e r left,
    countedEval fuel budget factory store e = some (r, left) →
      InterpLang.boundedEval (P := P) fuel factory store e = r

/-- A stop hook that counts its work: on an event and a budget, `none` when deciding needs more
    than the budget, and otherwise the decision (a stop reason to throw, `none` to go on) with
    the budget left. -/
abbrev WorkHook (P : PureExpr) [InterpLang P] := IEvent P → Nat → Option (Option StopReason × Nat)

/-- The configuration of a metered replay run: the replay configuration, and the counted stop
    hook that the run's `emit` decides with in place of `ReplayCfg.interruptOn`. -/
structure ReplayWCfg (P : PureExpr) [InterpLang P] where
  /-- The replay configuration (oracle policy and stop hook). -/
  base : ReplayCfg P
  /-- The counted stop hook. -/
  hook : WorkHook P

/-- The metered replay monad: it reads a `ReplayWCfg`, throws `StopReason`, and threads the
    replay state with the work left; the state survives a throw. -/
abbrev ReplayWM (P : PureExpr) [InterpLang P] :=
  ReaderT (ReplayWCfg P) (ExceptT StopReason (StateT (ReplayState P × Nat) Id))

/-- Run a `ReplayM` computation in `ReplayWM`, under the run's replay configuration, spending no
    work. -/
@[expose] def ReplayWM.lift [InterpLang P] {α : Type} (x : ReplayM P α) : ReplayWM P α :=
  fun c => ExceptT.mk fun (s : ReplayState P × Nat) =>
    let r := ((x.run c.base).run).run s.1
    (r.1, (r.2, s.2))

/-- `choose` is `ReplayM`'s; `emit` records the event, spends the work of the counted stop hook
    and throws as it decides (`outOfWork`, without recording, when the hook runs out). -/
instance [HasBool P] [DecidableEq P.Expr] [InterpLang P] : InterpEffects P (ReplayWM P) where
  choose factory store ty := ReplayWM.lift (InterpEffects.choose (P := P) factory store ty)
  emit ev := fun c => ExceptT.mk fun (s : ReplayState P × Nat) =>
    match c.hook ev s.2 with
    | none => (.error .outOfWork, s)
    | some (stop, left) =>
      let st := { s.1 with traceRev := ev :: s.1.traceRev }
      match stop with
      | none => (.ok (), (st, left))
      | some r => (.error r, (st, left))

/-- A step spends one unit of work; an evaluation spends the steps of the counted evaluator.
    Either throws `outOfWork` when the work left does not cover it. -/
instance [InterpLang P] [InterpLangCounted P] : InterpMeter P (ReplayWM P) where
  tick x := fun c => ExceptT.mk fun (s : ReplayState P × Nat) =>
    match s.2 with
    | 0 => (.error .outOfWork, s)
    | w + 1 => (x c).run (s.1, w)
  evalE fuel factory store e k := fun c => ExceptT.mk fun (s : ReplayState P × Nat) =>
    match InterpLangCounted.countedEval fuel s.2 factory store e with
    | none => (.error .outOfWork, s)
    | some (r, left) => (k r c).run (s.1, left)

/-- Run a `ReplayWM` computation under `c` from the replay state `st` and `work` steps of work,
    returning its outcome, final replay state and the work left. -/
@[expose] def replayRunW {α : Type} [InterpLang P] (x : ReplayWM P α) (c : ReplayWCfg P)
    (st : ReplayState P) (work : Nat) : Except StopReason α × (ReplayState P × Nat) :=
  (x c).run (st, work)

/-- `evs.any` of a halt predicate, with the counted predicate `haltW` (on an event and a budget,
    `none` when deciding needs more than the budget, else the decision with the budget left),
    from `work` steps, in list order: `none` when the work runs out first. -/
@[expose] def anyCounted [InterpLang P] (haltW : IEvent P → Nat → Option (Bool × Nat)) :
    List (IEvent P) → Nat → Option Bool
  | [], _ => some false
  | ev :: evs, w =>
    match haltW ev w with
    | none => none
    | some (true, _) => some true
    | some (false, w') => anyCounted haltW evs w'

/-- `anyCounted` with the work left: the decision and the steps left after it, or `none` when the
    work runs out first. -/
@[expose] def anyCountedLeft [InterpLang P] (haltW : IEvent P → Nat → Option (Bool × Nat)) :
    List (IEvent P) → Nat → Option (Bool × Nat)
  | [], w => some (false, w)
  | ev :: evs, w =>
    match haltW ev w with
    | none => none
    | some (true, w') => some (true, w')
    | some (false, w') => anyCountedLeft haltW evs w'

/-- Run a `ReplayWM` computation from the oracle with `work` steps, and classify it as
    `runReplay` does: *genuine* iff some emitted event fires the halt predicate (checked first,
    by `anyCounted haltW` from the work left), else *cantValidate* on an error, else *spurious*.
    A run or a halt check that runs out of work is *cantValidate* `outOfWork`.  Also returns the
    consumed oracle. -/
@[expose] def runReplayW [InterpLang P] (driver : ReplayWM P (IConfig P CmdT)) (c : ReplayWCfg P)
    (haltW : IEvent P → Nat → Option (Bool × Nat)) (work : Nat) (oracle : List P.Expr) :
    CEValidationVerdict StopReason × List P.Expr :=
  let (res, st, left) := replayRunW driver c { remaining := oracle } work
  let verdict :=
    match res with
    | .error .outOfWork => .cantValidate .outOfWork
    | _ =>
      match anyCounted haltW st.traceRev left with
      | none => .cantValidate .outOfWork
      | some true => .genuine
      | some false =>
        match res with
        | .error r => .cantValidate r
        | .ok _ => .spurious
  (verdict, st.usedRev.reverse)

/-- `runReplayW` with the work left after the run and its halt check: `0` when either runs out. -/
@[expose] def runReplayWLeft [InterpLang P] (driver : ReplayWM P (IConfig P CmdT))
    (c : ReplayWCfg P) (haltW : IEvent P → Nat → Option (Bool × Nat)) (work : Nat)
    (oracle : List P.Expr) : (CEValidationVerdict StopReason × List P.Expr) × Nat :=
  let (res, st, left) := replayRunW driver c { remaining := oracle } work
  match res with
  | .error .outOfWork => ((.cantValidate .outOfWork, st.usedRev.reverse), 0)
  | _ =>
    match anyCountedLeft haltW st.traceRev left with
    | none => ((.cantValidate .outOfWork, st.usedRev.reverse), 0)
    | some (true, w) => ((.genuine, st.usedRev.reverse), w)
    | some (false, w) =>
      match res with
      | .error r => ((.cantValidate r, st.usedRev.reverse), w)
      | .ok _ => ((.spurious, st.usedRev.reverse), w)

/-- `runReplayWLeft`, with what `stopOf` reads off the run that ends with an error, from the
    error and the run's trace (most recent event first); `none` for a run that does not. -/
@[expose] def runReplayWLeftStop [InterpLang P] {α : Type} (driver : ReplayWM P (IConfig P CmdT))
    (c : ReplayWCfg P) (haltW : IEvent P → Nat → Option (Bool × Nat)) (work : Nat)
    (oracle : List P.Expr) (stopOf : StopReason → List (IEvent P) → Option α) :
    ((CEValidationVerdict StopReason × List P.Expr) × Nat) × Option α :=
  let (res, st, left) := replayRunW driver c { remaining := oracle } work
  (match res with
    | .error .outOfWork => ((.cantValidate .outOfWork, st.usedRev.reverse), 0)
    | _ =>
      match anyCountedLeft haltW st.traceRev left with
      | none => ((.cantValidate .outOfWork, st.usedRev.reverse), 0)
      | some (true, w) => ((.genuine, st.usedRev.reverse), w)
      | some (false, w) =>
        match res with
        | .error r => ((.cantValidate r, st.usedRev.reverse), w)
        | .ok _ => ((.spurious, st.usedRev.reverse), w),
   match res with
    | .error r => stopOf r st.traceRev
    | .ok _ => none)

namespace Calls

variable [HasBool P] [DecidableEq P.Expr] [DecidableEq P.Ident] [InterpLang P]
  [InterpLangCounted P]

/-- `assertFailureHalt` with its evaluation counted: on an event and a budget, `none` when the
    evaluation needs more than the budget, else the decision with the budget left.  An event
    that does not match the target is decided without evaluation. -/
@[expose] def assertFailureHaltW (target : AssertId P) (fuel : Nat) :
    IEvent P → Nat → Option (Bool × Nat)
  | .assert arg, w | .check arg, w =>
    if target.label == arg.label && decide (target.md = arg.metadata) then
      (InterpLangCounted.countedEval fuel w arg.factory arg.store arg.expr).map fun (r, w') =>
        (match r with
         | some v => InterpLang.eqModuloMeta v (HasBool.ff (P := P))
         | none => false, w')
    else some (false, w)
  | .cover arg, w =>
    if target.label == arg.label && decide (target.md = arg.metadata) then
      (InterpLangCounted.countedEval fuel w arg.factory arg.store arg.expr).map fun (r, w') =>
        (match r with
         | some v => InterpLang.eqModuloMeta v (HasBool.tt (P := P))
         | none => false, w')
    else some (false, w)
  | .assume _, w => some (false, w)

/-- `enforceInterrupt` with its evaluations counted (`WorkHook`). -/
@[expose] def enforceInterruptW (target : AssertId P) (fuel : Nat) : WorkHook P
  | .assume arg, w =>
    (InterpLangCounted.countedEval fuel w arg.factory arg.store arg.expr).map fun (r, w') =>
      (match r with
       | some v =>
         match InterpLang.boolLit? v with
         | some true => none
         | some false => some (.assumptionFalseUnderReplay arg.label)
         | none => some .expressionWasNotBoolean
       | none => some .expressionDidNotEvaluate, w')
  | ev@(.assert _), w | ev@(.check _), w | ev@(.cover _), w =>
    (assertFailureHaltW target fuel ev w).map fun (b, w') =>
      (if b then some (.interrupted "target failure reached") else none, w')

/-- `targetInterrupt` with its evaluation counted (`WorkHook`). -/
@[expose] def targetInterruptW (target : AssertId P) (fuel : Nat) : WorkHook P :=
  fun ev w => (assertFailureHaltW target fuel ev w).map fun (b, w') =>
    (if b then some (.interrupted "target failure reached") else none, w')

/-- `PathFeasibleB` with its evaluations counted, from `work` steps, in list order: the decision
    with the steps left, or `none` when the work runs out first. -/
@[expose] def PathFeasibleBW (fuel : Nat) : List (IEvent P) → Nat → Option (Bool × Nat)
  | [], w => some (true, w)
  | .assume arg :: evs, w =>
    match InterpLangCounted.countedEval fuel w arg.factory arg.store arg.expr with
    | none => none
    | some (r, w') =>
      if (assumeHolds? r == some true) then PathFeasibleBW fuel evs w'
      else some (false, w')
  | .assert _ :: evs, w | .check _ :: evs, w | .cover _ :: evs, w => PathFeasibleBW fuel evs w

/-- The first assumption of `evs`, in list order, whose condition does not hold, with its
    evaluations counted from `work` steps as `PathFeasibleBW` counts them: its label and what
    `assumeHolds?` gives of it (`some false` for a false condition, `none` for one that is no
    Boolean literal), or `none` when every assumption holds, with the steps left; `none` when
    the work runs out first. -/
@[expose] def failingAssumeW (fuel : Nat) :
    List (IEvent P) → Nat → Option (Option (String × Option Bool) × Nat)
  | [], w => some (none, w)
  | .assume arg :: evs, w =>
    match InterpLangCounted.countedEval fuel w arg.factory arg.store arg.expr with
    | none => none
    | some (r, w') =>
      if assumeHolds? r == some true then failingAssumeW fuel evs w'
      else some (some (arg.label, assumeHolds? r), w')
  | _ :: evs, w => failingAssumeW fuel evs w

/-- `cond && PathFeasibleB fuel evs` with its evaluations counted (`PathFeasibleBW`): the check
    runs only when `cond` holds. -/
@[expose] def PathFeasibleBWIf (cond : Bool) (fuel : Nat) (evs : List (IEvent P)) (w : Nat) :
    Option (Bool × Nat) :=
  if cond then PathFeasibleBW fuel evs w else some (false, w)

/-- `PathFeasibleBWIf` with the assumption at which the check fails: the decision, the steps
    left and, when the check runs and fails, the failing assumption's label and what
    `assumeHolds?` gives of it (`failingAssumeW`, which counts as the check does); `none` when
    the work runs out first. -/
@[expose] def PathFeasibleBWIfAt (cond : Bool) (fuel : Nat) (evs : List (IEvent P)) (w : Nat) :
    Option (Bool × Nat × Option (String × Option Bool)) :=
  if cond then (failingAssumeW fuel evs w).map fun (s, w') => (s.isNone, w', s)
  else some (false, w, none)

end Calls

end -- public section

end Imperative
