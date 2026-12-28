/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CFGLoopElimReplay
public import Strata.Transform.CFGLoopElim
public import Strata.Languages.Core.Counterexample.BackLinkExactInsert
public import Strata.DL.Imperative.InterpreterObs
public import Strata.Languages.Core.ProgramEval
public import Strata.Languages.Core.Counterexample.CFGLift
public import Strata.Languages.Core.Counterexample.CFGTarget

/-! # Deciding a counterexample of a CFG procedure by rerunning it

A counterexample of a CFG procedure is a start configuration of the CFG interpreter and the
values of the run's nondeterministic choices (`CFGCex`). This module decides whether one is a
counterexample for a target: it reruns the CFG and checks that the run fails the target. The
back-links of the counterexample pipeline supply the CFG and the target; `decideAtW` gives back
the counterexample when it is valid, or why not.

A target is a check of the CFG a counterexample is replayed through: the procedure's body with
its contract around it (`CFGLoopElim.bracketed`). `prepare` turns a check of the procedure
(`SourceCheck`) into that CFG and its target (`CFGTarget`):

* an assertion, a checked postcondition, a cover, or call elimination's assertion of a callee's
  precondition: the command itself, by label and metadata, as the run's events carry it;
* CFG loop elimination's check of an invariant on entry to a loop, or after an iteration: a
  walk over the run that watches the steps into the loop's header (`edgeFires`);
* precondition elimination's check of a call in a command or a branch condition: a walk that
  watches for that command (`pointFires`).

An assertion target is valid when its strict replay fails it on a path whose assumptions all
hold (`genuineFeasibleCFG`): an assertion target by an assertion that is false, a cover target
by a cover reached with its condition true (`failureOfKind`); a walk target when its walk
accepts (`cfgWalk`). Callees run as the procedure table has them. A call asserts and then
assumes each of the callee's preconditions, and each of its postconditions after the body, so a
replay never runs past a callee that leaves its contract.

Key definitions: `CFGSeed`, `SourceCheck`, `prepare`, `genuineFeasibleCFG`,
`failureOfKind`, `kindInterrupt`, `cfgWalk`, `CFGTarget.Valid`, `startEnv`,
`CFGTarget.validity`, `oracleOf`, `cfgRerunFuel`, `boundedRunW`, `decideAtW`. Their
properties are in `CFGSourceReplayProps.lean`. -/

namespace Core.CFGSourceReplay

open Imperative Lambda
open Core.CFGLift (CFGCex)

@[expose] public section

/-! ## Seeds and checks -/

/-- A counterexample of a CFG procedure as the bottom of the pipeline gives it: each
    parameter's value on entry, by name, and the values of the body's nondeterministic
    choices, in the order the run makes them. -/
structure CFGSeed where
  entry : List (String × Expression.Expr)
  oracle : List Expression.Expr

/-- A check of a CFG procedure that an obligation is about. -/
inductive SourceCheck where
  /-- An assertion or checked postcondition of the procedure, by label and metadata. -/
  | check (label : String) (md : MetaData Expression)
  /-- A cover of the procedure, by label and metadata. -/
  | cover (label : String) (md : MetaData Expression)
  /-- Call elimination's assertion of the precondition of `callee` with label `label` and
      metadata `md`, at the call with metadata `callMd`. -/
  | precondition (callee : Procedure) (label : String) (md callMd : MetaData Expression)
  /-- Invariant `inv` of the loop headed by `header`, on entry to the loop. -/
  | loopEntry (header : String) (inv : Expression.Expr)
  /-- Invariant `inv` of the loop headed by `header`, after an iteration that ends in the
      back edge from `src`. -/
  | loopMaintain (header src : String) (inv : Expression.Expr)
  /-- A check of `expr` just before the command with metadata `cmdMd` (`atTransfer`: the
      branch condition of the block whose transfer has that metadata). -/
  | point (cmdMd : MetaData Expression) (atTransfer : Bool) (expr : Expression.Expr)

/-- A label no command of a program has (`noTarget`). -/
def targetLabel : String := "$cfgSourceTarget"

/-! ## Procedures and loops -/

/-- The procedures of a program. -/
def procsOf (p : Program) : List Procedure :=
  p.decls.filterMap fun
    | .proc q _ => some q
    | _ => none

/-- The loop headers of a CFG with the sources of their back edges. -/
def loopEdges (cfg : DetCFG) : Array (String × Array String) :=
  let reachable := cfg.reachableLabels
  if (CFG.cycleLabelsWith cfg.succMap [cfg.entry]).isEmpty then #[]
  else CFG.backEdges cfg.computeDominators reachable cfg

/-- The commands of a CFG. -/
def cmdsOf (cfg : DetCFG) : List Command := cfg.blocks.flatMap (·.2.cmds)

/-! ## Targets -/

/-- The metadata of a command. -/
def cmdMd : Command → MetaData Expression
  | .cmd c => c.getMetaData
  | .call _ _ _ md => md

/-- The number of places of `cfg` a point check at the metadata `md` names. -/
def pointPlaces (cfg : DetCFG) (md : MetaData Expression) (atTransfer : Bool) : Nat :=
  if atTransfer then
    (cfg.blocks.filter fun (_, b) => b.transfer matches .condGoto _ _ _ _ &&
      b.transfer.md == md).length
  else ((cmdsOf cfg).filter (cmdMd · == md)).length

/-- The CFG a counterexample of `p` for the check `c` is replayed through, and the target:
    `p`'s body bracketed (`CFGLoopElim.bracketed`: parameters declared, preconditions assumed,
    postconditions asserted). An assertion, cover or precondition target is the check's label
    and metadata, as the run's events carry them (for a callee's precondition, its metadata
    with the call's file range, `MetaData.setCallSiteFileRange`), with whether it is a cover.
    `none` when the body is not a CFG, the callee has no precondition with that label and
    metadata, or a point check's place is not unique. -/
def prepare (p : Procedure) (c : SourceCheck) : Option (DetCFG × CFGTarget) := do
  let .cfg cfg _ := p.body | none
  let g := CFGLoopElim.bracketed p cfg
  match c with
  | .check l md => return (g, .assert { label := l, md } false)
  | .cover l md => return (g, .assert { label := l, md } true)
  | .precondition callee l md callMd =>
    if !callee.spec.preconditions.toList.any fun (l', c) => l' == l && decide (c.md = md) then
      none
    return (g, .assert { label := l, md := md.setCallSiteFileRange callMd } false)
  | .loopEntry h inv =>
    let back := (((loopEdges cfg).toList.find? (·.1 == h)).map (·.2.toList)).getD []
    return (g, .loopEntry h back inv)
  | .loopMaintain h b inv => return (g, .loopMaintain h b inv)
  | .point md atTransfer e =>
    if pointPlaces g md atTransfer != 1 then none
    return (g, .point md atTransfer e)

/-! ## Claims and their validity -/

/-- An event fails the check `target` of the kind `isCover` (`Calls.assertFailureHalt`): for an
    assertion, an assertion or check-only assertion event with the target's id whose condition is
    false; for a cover, a cover event with the target's id whose condition is true. -/
def failureOfKind (isCover : Bool) (target : AssertId Expression) (fuel : Nat) :
    IEvent Expression → Bool
  | ev@(.assert _) | ev@(.check _) => !isCover && Calls.assertFailureHalt target fuel ev
  | ev@(.cover _) => isCover && Calls.assertFailureHalt target fuel ev
  | .assume _ => false

/-- The stop hook of a CFG replay for the check `target` of the kind `isCover`: a stop at an
    assumption that is false or does not evaluate to a boolean (`Calls.enforceInterrupt`), and at
    a failure of the target of its kind (`failureOfKind`). A check of the other kind with the
    target's id does not stop the run. -/
def kindInterrupt (isCover : Bool) (target : AssertId Expression) (fuel : Nat) :
    IEvent Expression → Option StopReason
  | ev@(.assume _) => Calls.enforceInterrupt target fuel ev
  | ev@(.assert _) | ev@(.check _) | ev@(.cover _) =>
    if failureOfKind isCover target fuel ev then some (.interrupted "target failure reached")
    else none

/-- The strict replay of `c` through `runCoreInterpCFG π` at fuel `fuel`, stopping at a false
    assumption and at a failure of the target of its kind (`kindInterrupt`): its outcome and
    final state, whose trace is the run's events, most recent first. -/
def cfgReplayRun (π : String → Option Procedure) (target : AssertId Expression) (isCover : Bool)
    (fuel : Nat) (c : CFGCex) :
    Except StopReason (ICFGConfig String Command Expression) × ReplayState Expression :=
  replayRun (runCoreInterpCFG (m := ReplayM Expression) π fuel c.cfg)
    { oracleConfig := .strict, interruptOn := kindInterrupt isCover target fuel }
    { remaining := c.oracle }

/-- **Genuineness of a CFG counterexample**: its strict replay, stopping at a false assumption
    and at the target's failure (`cfgReplayRun`), records a failure of the target of its kind
    (`failureOfKind`: an assertion target false, or a cover target reached with its condition
    true). The CFG counterpart of `Calls.genuineEnforced`, which agrees with
    `Calls.genuineFeasible` on statement runs (`Calls.genuineFeasible_iff_genuineEnforced`). -/
def genuineCFG (π : String → Option Procedure) (target : AssertId Expression) (isCover : Bool)
    (fuel : Nat) (c : CFGCex) : Prop :=
  ((cfgReplayRun π target isCover fuel c).2.traceRev.any (failureOfKind isCover target fuel)) = true

/-- **Genuineness with path feasibility**: genuine, and every assumption on the run's trace
    holds. -/
def genuineFeasibleCFG (π : String → Option Procedure) (target : AssertId Expression)
    (isCover : Bool) (fuel : Nat) (c : CFGCex) : Prop :=
  genuineCFG π target isCover fuel c ∧
    Calls.PathFeasible fuel (cfgReplayRun π target isCover fuel c).2.traceRev

/-- The decision procedure of `genuineFeasibleCFG`. -/
def genuineFeasibleCFGB (π : String → Option Procedure) (target : AssertId Expression)
    (isCover : Bool) (fuel : Nat) (c : CFGCex) : Bool :=
  let traceRev := (cfgReplayRun π target isCover fuel c).2.traceRev
  traceRev.any (failureOfKind isCover target fuel) && Calls.PathFeasibleB fuel traceRev

/-- What a CFG walk watches for: a configuration (`pre`) or a step (`post`). -/
structure CFGFire where
  pre : ICFGConfig String Command Expression → Bool
  post : ICFGConfig String Command Expression → ICFGConfig String Command Expression → Bool

/-- **The CFG target walk.**  Replay `c` step by step (strict oracle, callees resolved by `π`,
    eval fuel `f`, at most `f` steps) from its configuration: it succeeds at the first
    configuration or step where `W` fires on a feasible path (every assumption recorded so far
    holds), and fails when the run ends, throws or runs out of steps first. The CFG counterpart
    of `targetWalk`. -/
def cfgWalk (π : String → Option Procedure) (W : CFGFire) (f : Nat) (c : CFGCex) : Bool :=
  go f c.cfg { remaining := c.oracle }
where
  go : Nat → ICFGConfig String Command Expression → ReplayState Expression → Bool
    | budget, cfg, st =>
      if W.pre cfg && Calls.PathFeasibleB f st.traceRev then true else
      match cfg with
      | .terminal _ => false
      | _ =>
        match budget with
        | 0 => false
        | budget + 1 =>
          match replayRun (stepInterpCFG (Calls.cfgStepCmd (m := ReplayM Expression) π
              defaultMaxCallDepth) f cfg) { oracleConfig := .strict } st with
          | (.error _, _) => false
          | (.ok c', st') =>
            if W.post cfg c' && Calls.PathFeasibleB f st'.traceRev then true
            else go budget c' st'

/-- A point check fires: the configuration is about to run the command with metadata `md`
    (`atTransfer`: the branch of a block whose transfer has it), and `e` is false in its store. -/
def pointFires (md : MetaData Expression) (atTransfer : Bool) (e : Expression.Expr) (f : Nat) :
    ICFGConfig String Command Expression → Bool
  | .inBlock _ _ (c :: _) _ ρ => !atTransfer && cmdMd c == md && evalsFalse f ρ e
  | .inBlock _ _ [] (.condGoto _ _ _ tmd) ρ => atTransfer && tmd == md && evalsFalse f ρ e
  | _ => false

/-- A loop check fires: the step goes from the end of a block `src` that `fromOk` accepts to
    the header `h`, and `inv` is false there. -/
def edgeFires (h : String) (fromOk : String → Bool) (inv : Expression.Expr) (f : Nat) :
    ICFGConfig String Command Expression → ICFGConfig String Command Expression → Bool
  | .inBlock _ src [] _ _, .atBlock _ h' ρ => h' == h && fromOk src && evalsFalse f ρ inv
  | _, _ => false

/-- The decision procedure of a target's validity. -/
def CFGTarget.validB (π : String → Option Procedure) (f : Nat) (c : CFGCex) :
    CFGTarget → Bool
  | .assert a k => genuineFeasibleCFGB π a k f c
  | .point md atT e => cfgWalk π ⟨pointFires md atT e f, fun _ _ => false⟩ f c
  | .loopEntry h back inv =>
    cfgWalk π ⟨fun _ => false, edgeFires h (fun b => !back.contains b) inv f⟩ f c
  | .loopMaintain h src inv => cfgWalk π ⟨fun _ => false, edgeFires h (· == src) inv f⟩ f c

/-- **Validity of a CFG counterexample for a target**: for an assertion or a cover, genuine and
    path-feasible for a check of its kind (`genuineFeasibleCFG`); for a check decided by a walk,
    the walk accepts. The CFG counterpart of `genuineFeasibleT`. -/
def CFGTarget.Valid (π : String → Option Procedure) (f : Nat) (c : CFGCex) :
    CFGTarget → Prop
  | .assert a k => genuineFeasibleCFG π a k f c
  | t => t.validB π f c = true

/-- The environment a run of `decideAtW` starts in: an empty store and the factory `F`. -/
def startEnv (F : Lambda.Factory CoreLParams) : IEnv Expression :=
  { store := .ofStore (fun _ => none), factory := F }

/-- The claim validity of CFG targets through the procedure table `π`, as back-links use it:
    the claim is valid for the target (`CFGTarget.Valid`) and starts with an empty store
    (`startEnv`). -/
def CFGTarget.validity (π : String → Option Procedure) : Core.CFGLift.CexValidity CFGTarget :=
  fun t f c => t.Valid π f c ∧ ∃ F, c.cfg.env = startEnv F

/-- A procedure table, by name. -/
def tableOf (ps : List Procedure) : String → Option Procedure :=
  fun n => ps.find? (·.header.name.name == n)

/-! ## The decision -/

/-- The runtime factory of the procedure `name` of `source`: the functions declared before
    it, each non-recursive function with a body unfolded at its calls as the statement lane's
    replay unfolds them (`Program.inlineBodiedFunctions`), and those of its datatypes. -/
def factoryFor (source : Program) (name : String) : Lambda.Factory CoreLParams :=
  let before : Program := { source with decls := source.declsBeforeProcedure name }
  (Program.inlineBodiedFunctions before).decls.foldl Decl.addToRuntimeFactory Core.Factory

/-- The oracle of the bracketed CFG's run from `seed`: the parameters' entry values, in the
    order the entry block declares them (inputs, then output-only parameters, each taking the
    seed's value or else its type's default), and then the seed's choices. -/
def oracleOf (F : Lambda.Factory CoreLParams) (p : Procedure) (seed : CFGSeed) :
    Option (List Expression.Expr) := do
  let entryValue (x : Expression.Ident) (ty : Lambda.LMonoTy) : Option Expression.Expr :=
    ((seed.entry.lookup x.name).map (CFGLoopElim.annotateOps F)).orElse fun _ =>
      defaultValueIn F ty
  let inputs ← p.header.inputs.toList.mapM fun (x, ty) => entryValue x ty
  let outputs ← p.header.getOutputOnlyParams.toList.mapM fun (x, ty) => entryValue x ty
  return inputs ++ outputs ++ seed.oracle

/-- An assertion id no check has, for a run that watches for no assertion. -/
def noTarget : AssertId Expression := { label := targetLabel, md := .empty }

/-- Why the candidate run of `decideAtW` for `target` does not give a claim, as far as the run
    tells (`stop`: why it stopped before it ended; `last`: its last event; `failed`: it failed an
    assertion target; `ok`: the claim is valid): the reason (`CexLift.UnconfirmedReason`), with
    the text of what the reason does not say. A cover target (`CFGTarget.isCover`) is met when
    it is reached with its condition true. The cases:
    * the run stopped at an assumption the counterexample breaks: `stopsAt` its label;
    * the run stopped after its step budget;
    * the run stopped at an expression it cannot evaluate (`StopReason.isNonValue`, as
      `replayAssumptionStop` classifies a structured replay's stop): `cannotEvaluateExpr`;
    * the run ended without failing an assertion target (or reaching a cover target with its
      condition true);
    * the run's own choices, replayed strictly, do not do so either, or the run's walk does not
      reach the check failing.
    The reason is `notGenuine` in every other case. -/
def whyNot (target : CFGTarget) (stop : Option StopReason)
    (last : Option (IEvent Expression)) (failed ok : Bool) :
    CexLift.UnconfirmedReason × Option String :=
  let isAssert := target matches .assert _ _
  let notMet :=
    if target.isCover then "reach the cover with its condition true" else "fail the check"
  match stop, last with
  | some (.assumptionFalseUnderReplay _), some (.assume arg) =>
    if isAssert && failed then (.notGenuine, none) else (.stopsAt arg.label, none)
  | some .replayFuelExhausted, _ =>
    (.notGenuine, some "its replay does not reach the check within its step budget")
  | _, _ =>
    if stop.any (·.isNonValue) then (.cannotEvaluateExpr, none) else
    (.notGenuine,
      if isAssert && !failed then some s!"its replay does not {notMet}"
      else if !ok then
        some (if isAssert then s!"its replay, with the values it took, does not {notMet} on a \
            path whose assumptions all hold"
          else "its replay does not reach the check failing")
      else none)

/-- The fuel of a rerun of a CFG (`decideAtW`): the most steps the run takes, and the evaluation
    fuel of each expression it evaluates. One value serves both because a claim carries one fuel,
    and its validity check (`CFGTarget.Valid`) replays with it as both the step bound and the
    evaluation fuel. A rerun that runs out of steps gives no claim, with the reason that its
    replay does not reach the check within its step budget (`whyNot`). A step's evaluation may
    itself take many steps of the evaluator, so this does not bound the rerun's work. -/
def cfgRerunFuel : Nat := 10000

/-! ## The metered decision

The decision reruns the CFG metered (`ReplayWM`) within the work budget (`LiftWorkBudget`): the
run (its stop hook included), the check of its trace and the validity check consume one budget
in turn. A decision whose run or check runs out of work gives no claim. -/

/-- `failureOfKind` with its evaluation counted (`Calls.assertFailureHaltW`): on an event and a
    budget, `none` when the evaluation needs more than the budget, else the decision with the
    budget left. -/
def failureOfKindW (isCover : Bool) (target : AssertId Expression) (fuel : Nat) :
    IEvent Expression → Nat → Option (Bool × Nat)
  | ev@(.assert _), w | ev@(.check _), w =>
    if isCover then some (false, w) else Calls.assertFailureHaltW target fuel ev w
  | ev@(.cover _), w =>
    if isCover then Calls.assertFailureHaltW target fuel ev w else some (false, w)
  | .assume _, w => some (false, w)

/-- `kindInterrupt` with its evaluations counted (`WorkHook`). -/
def kindInterruptW (isCover : Bool) (target : AssertId Expression) (fuel : Nat) :
    WorkHook Expression
  | ev@(.assume _), w => Calls.enforceInterruptW target fuel ev w
  | ev@(.assert _), w | ev@(.check _), w | ev@(.cover _), w =>
    (failureOfKindW isCover target fuel ev w).map fun (b, w') =>
      (if b then some (.interrupted "target failure reached") else none, w')

/-- `genuineFeasibleCFGB` within the work budget: the replay (`cfgReplayRun`) metered with
    `liftWorkBudget` steps, then its trace checked from the steps left: the failure scan, then
    the feasibility check from what the scan leaves; `none` when the run or a check runs out. -/
def genuineFeasibleCFGBW [LiftWorkBudget] (π : String → Option Procedure)
    (target : AssertId Expression) (isCover : Bool) (fuel : Nat) (c : CFGCex) : Option Bool :=
  match replayRunW (runInterpCFG (StepCmdM.toStore (replayStepCmd (m := ReplayWM Expression) π
      defaultMaxCallDepth)) fuel c.cfg)
      { base := { oracleConfig := .strict, interruptOn := kindInterrupt isCover target fuel },
        hook := kindInterruptW isCover target fuel } { remaining := c.oracle } liftWorkBudget with
  | (.error .outOfWork, _) => none
  | (_, st, w) =>
    match anyCountedLeft (failureOfKindW isCover target fuel) st.traceRev w with
    | none => none
    | some (false, _) => some false
    | some (true, w') => (Calls.PathFeasibleBW fuel st.traceRev w').map (·.1)

/-- `cfgWalk` within the work budget: the walk's steps and its feasibility checks
    (`PathFeasibleBWIf`) are metered with one budget of `liftWorkBudget` steps, which each of
    them consumes in turn. `some b` is the walk's decision; `none` when it runs out of the
    budget. A walk that decides `true` is a successful `cfgWalk`. -/
def cfgWalkW [LiftWorkBudget] (π : String → Option Procedure) (W : CFGFire) (f : Nat)
    (c : CFGCex) : Option Bool :=
  go f c.cfg { remaining := c.oracle } liftWorkBudget
where
  /-- `budget` interpreter steps left, `work` steps of work left. -/
  go : Nat → ICFGConfig String Command Expression → ReplayState Expression → Nat → Option Bool
    | budget, cfg, st, work =>
      match Calls.PathFeasibleBWIf (W.pre cfg) f st.traceRev work with
      | none => none
      | some (true, _) => some true
      | some (false, work) =>
        match cfg with
        | .terminal _ => some false
        | _ =>
          match budget with
          | 0 => some false
          | budget + 1 =>
            match replayRunW (stepInterpCFG (StepCmdM.toStore
                (replayStepCmd (m := ReplayWM Expression) π defaultMaxCallDepth)) f cfg)
                { base := { oracleConfig := .strict }, hook := fun _ w => some (none, w) } st
                work with
            | (.error .outOfWork, _) => none
            | (.error _, _) => some false
            | (.ok c', st', w) =>
              match Calls.PathFeasibleBWIf (W.post cfg c') f st'.traceRev w with
              | none => none
              | some (true, _) => some true
              | some (false, w) => go budget c' st' w

/-- `CFGTarget.validB` within the work budget (`genuineFeasibleCFGBW`, `cfgWalkW`): `some b` is
    the decision; `none` when a run or a check runs out of the budget. -/
def CFGTarget.validBW [LiftWorkBudget] (π : String → Option Procedure) (f : Nat) (c : CFGCex) :
    CFGTarget → Option Bool
  | .assert a k => genuineFeasibleCFGBW π a k f c
  | .point md atT e => cfgWalkW π ⟨pointFires md atT e f, fun _ _ => false⟩ f c
  | .loopEntry h back inv =>
    cfgWalkW π ⟨fun _ => false, edgeFires h (fun b => !back.contains b) inv f⟩ f c
  | .loopMaintain h src inv => cfgWalkW π ⟨fun _ => false, edgeFires h (· == src) inv f⟩ f c

/-- **The candidate run.** Step a CFG from `c` under `cfg` (at most `budget` steps), drawing
    choices from the state's oracle, metered (`ReplayWM`) from `work` steps of work. Returns why
    the run stopped before it ended (`none` when it ended), the state it stopped in and the work
    left; `none` when the run runs out of work. -/
def boundedRunW (π : String → Option Procedure) (fuel : Nat) (cfg : ReplayWCfg Expression) :
    Nat → ICFGConfig String Command Expression → ReplayState Expression → Nat →
      Option (Option StopReason × ReplayState Expression × Nat)
  | 0, c, st, w => some (if c matches .terminal _ then none else some .replayFuelExhausted, st, w)
  | budget + 1, c, st, w =>
    match c with
    | .terminal _ => some (none, st, w)
    | _ =>
      match replayRunW (stepInterpCFG (StepCmdM.toStore (replayStepCmd (m := ReplayWM Expression) π
          defaultMaxCallDepth)) fuel c) cfg st w with
      | (.error .outOfWork, _) => none
      | (.error r, st', w') => some (some r, st', w')
      | (.ok c', st', w') => boundedRunW π fuel cfg budget c' st' w'

/-- **Decide a target at a CFG within the work budget.** Run `g` from its entry block, with an
    empty store and the factory `F`, callees resolved by `π`, drawing choices from `oracle` (a
    choice beyond it takes its type's default), at most `fuel` steps, metered with
    `liftWorkBudget` steps of work (`boundedRunW`). The run stops at a false assumption and at a
    failure of an assertion or cover target of its kind (`kindInterrupt`, counted as
    `kindInterruptW`), but, like `Calls.genuine`, not at another check that fails before it. The
    counterexample is the run's start with the values it took. It is the claim, with the fuel,
    when the run failed an assertion or cover target as a check of its kind (`failureOfKindW`,
    on the work the run leaves; any other target is decided by its walk alone) and it is valid
    for `target` (`CFGTarget.validBW`, on the work that check leaves). Otherwise the second
    component says why not, as a reason with the text of what it does not say (`whyNot`); a run
    or check that runs out of work gives the reason `outOfWork`. -/
def decideAtW [LiftWorkBudget] (π : String → Option Procedure) (F : Lambda.Factory CoreLParams)
    (g : DetCFG) (target : CFGTarget) (oracle : List Expression.Expr)
    (fuel : Nat := cfgRerunFuel) :
    Option (CFGCex × Nat) × CexLift.UnconfirmedReason × Option String :=
  let tid := match target with
    | .assert a _ => a
    | .point .. | .loopEntry .. | .loopMaintain .. => noTarget
  let env : IEnv Expression := startEnv F
  let start : ICFGConfig String Command Expression := .atBlock g g.entry env
  let interruptOn : IEvent Expression → Option StopReason := kindInterrupt target.isCover tid fuel
  let getDefault : InterpLang.RFactory Expression → RStore Expression → Expression.Ty →
      Option Expression.Expr := fun _ _ ty => ty.toMonoType?.bind (defaultValueIn F)
  match boundedRunW π fuel
      { base := { oracleConfig := .withDefaults getDefault, interruptOn },
        hook := kindInterruptW target.isCover tid fuel } fuel start { remaining := oracle }
      liftWorkBudget with
  | none => (none, .outOfWork, none)
  | some (stop, st, w) =>
    match anyCountedLeft (failureOfKindW target.isCover tid fuel) st.traceRev w with
    | none => (none, .outOfWork, none)
    | some (failed, w) =>
      let cex : CFGCex := { cfg := start, oracle := st.usedRev.reverse }
      let reached := !((target matches .assert _ _) && !failed)
      match if reached then @CFGTarget.validBW ⟨w⟩ π fuel cex target else some false with
      | none => (none, .outOfWork, none)
      | some ok =>
        (if ok then some (cex, fuel) else none,
         if ok then (.notGenuine, none) else whyNot target stop st.traceRev.head? failed ok)

end -- public section

end Core.CFGSourceReplay
