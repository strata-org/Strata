/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.CFGSymExecLink
public import Strata.Languages.Core.PassiveVCBackLink

/-! # From the solver's model at the passive VC phase's output to a CFG run

Under `--vcgen usp/uwp`, a failed check of a procedure with a CFG body comes back from the solver
as a model of the procedure's obligation procedure, whose variables are the incarnations of the
procedure's variables. The passive VC phase's cross back-link (`crossLink`) turns that model into
a run of the procedure's bracketed CFG (`CFGLoopElim.bracketed`) and reruns it there
(`CFGSymExecLink.crossRerun`), as symbolic execution's cross back-link does for its models
(`CFGSymExecLink.crossLink`):

* the holder: the one procedure with a CFG body whose bracketed CFG has the check, when no
  structured procedure's unit has it (`holder?`);
* the run: the seed the model gives along its path through the phase's passive form of the
  holder (`PassiveVC.passiveSeedW`, on the phase recomputed on the holder, `PassiveVC.seedPlan`),
  as the oracle of a run of the bracketed CFG (`CFGSourceReplay.oracleOf`) (`modelRun`).

The phase brackets a CFG body as `CFGLoopElim.bracketed` does (`PassiveVC.bracketCfgSpec`, the
parameters declared and the preconditions assumed at the entry, the checked postconditions
asserted where it returns), so the choices along the model's path through the passive form are
the bracketed CFG's choices along the same path, in order.

The model is read from the store of the incoming head's environment, as the cross carrier reads
it (`CFGCross.modelRun`); the phase after the passive VC phase puts the values its obligation's
declarations take in that store (`passiveModelCexLink`).

Key definitions: `holder?`, `CrossCtx`, `modelRun`, `crossLink`. -/

namespace Core.PassiveVC

open Imperative
open Imperative.StmtLift hiding CexValidity
open Core.CFGLift (CFGCex)
open Core.CFGSourceReplay (CFGSeed CFGTarget)

@[expose] public section

/-- Does the command check the obligation `a` (an `assert`, `check` or `cover` with its id)? -/
def cmdChecks (a : AssertId Expression) : Command → Bool
  | .cmd (.assert l _ md) | .cmd (.check l _ md) | .cmd (.cover l _ md) =>
    ObligationIds.sameId a { label := l, md }
  | .cmd (.assume ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. => false

/-- **The holder of a check.** The procedure with a CFG body, among those `byLabel` gives for
    the check's label (`CFGSymExecLink.cfgProcsByLabel`), whose bracketed CFG has the check `a`
    (`cmdChecks`); `none` unless exactly one has it and no structured procedure's unit has it
    (`inStructured`). -/
def holder? (byLabel : Std.HashMap String (Array Procedure))
    (inStructured : AssertId Expression → Bool) (a : AssertId Expression) : Option Procedure := do
  guard !(inStructured a)
  let found := (byLabel.getD a.label #[]).toList.filter fun p => match p.body with
    | .cfg cfg _ => (CFGSourceReplay.cmdsOf (CFGLoopElim.bracketed p cfg)).any (cmdChecks a)
    | _ => false
  let [p] := found | none
  return p

/-- What the cross back-link reads about the passive VC phase's input, each part computed once
    per phase, on first use: the procedures with a CFG body by the labels of their checks
    (`CFGSymExecLink.cfgProcsByLabel`), whether a structured procedure's unit has a check with a
    given id, and the phase recomputed on each procedure with a CFG body, by name
    (`PassiveVC.seedPlan`). -/
structure CrossCtx where
  byLabel : Thunk (Std.HashMap String (Array Procedure))
  inStructured : AssertId Expression → Bool
  plans : Thunk (Std.HashMap String (Thunk (Option SeedPlan)))

/-- The `CrossCtx` of the passive VC phase's input `input`, the phase's names avoiding `avoid`
    (`PassiveVC.programNames` of `input` and the names of the functions given outside it). -/
def CrossCtx.of (input : Program) (inStructured : AssertId Expression → Bool)
    (avoid : Thunk (List String)) : CrossCtx where
  byLabel := Thunk.mk fun _ => CFGSymExecLink.cfgProcsByLabel input
  inStructured := inStructured
  plans := Thunk.mk fun _ => (CFGSourceReplay.procsOf input).foldl (init := {}) fun m p =>
    match p.body with
    | .cfg .. =>
      if m.contains p.header.name.name then m
      else m.insert p.header.name.name (Thunk.mk fun _ => seedPlan avoid.get p)
    | _ => m

/-- The evaluation fuel of the seed's walk (`PassiveVC.passiveSeedW`), as the replays'. -/
def seedFuel : Nat := 10000

/-- **The run a model gives.** For the CFG target `tC` (an assertion, by its id at the phase's
    input; a cover when `isCover`) and the environment `env` whose store is the solver's model:
    the holder (`holder?`), and the oracle of the run of its bracketed CFG
    (`CFGSourceReplay.oracleOf` at `env`'s factory) from the seed the model gives along its path
    through the phase's passive form of the holder (`PassiveVC.passiveSeedW`, its evaluations
    metered from the phase's `liftWorkBudget` steps), with whether the check is a cover, and the
    steps it leaves, from which the rerun (`CFGSymExecLink.crossRerun`) runs. `none` for any
    other target and when no CFG procedure holds the check; otherwise a step that gives nothing
    gives the reason. -/
def modelRun [LiftWorkBudget] (ctx : CrossCtx) (isCover : Bool) (tC : CFGTarget)
    (env : IEnv Expression) :
    Option (Except String (Procedure × Bool × List Expression.Expr) × Nat) :=
  match tC with
  | .assert a _ =>
    match holder? ctx.byLabel.get ctx.inStructured a with
    | none => none
    | some p =>
      let pn := p.header.name.name
      match (ctx.plans.get[pn]?).bind (·.get) with
      | none => some (.error s!"the passive VC phase's lowering of `{pn}` cannot be recomputed",
          liftWorkBudget)
      | some plan =>
        match (passiveSeedW seedFuel plan env.factory p a env.store.get).run liftWorkBudget with
        | (none, w) => some (.error s!"the solver's model describes no path through the passive \
            form of `{pn}` to the check", w)
        | (some (pv, oracle), w) =>
          let seed : CFGSeed :=
            { entry := pv.filterMap fun (x, v) => v.map (x.name, ·), oracle }
          match CFGSourceReplay.oracleOf env.factory p seed with
          | none => some (.error "a parameter has no entry value and its type no default value", w)
          | some o => some (.ok (p, isCover, o), w)
  | .point .. | .loopEntry .. | .loopMaintain .. => none

/-- The holder (`holder?`) of the check at the phase's input of an assertion target `t` of its
    output (`inputId` maps its id); `none` for any other target. -/
def holderOf? (inputId : AssertId Expression → AssertId Expression) (ctx : CrossCtx) :
    Target → Option Procedure
  | .assert a => holder? ctx.byLabel.get ctx.inStructured (inputId a)
  | _ => none

/-- **The passive VC phase's cross back-link**, from statement outcomes at the phase's output to
    CFG outcomes at a procedure of its input, for a check that is a cover when `isCover`;
    `inputId` maps a check's id at the output to its id at the input. It applies to an
    assertion target whose check a procedure with a CFG body holds (`holderOf?`), names that
    procedure, and lifts at its bracketed CFG (`CFGSourceReplay.prepare`; the empty CFG when
    there is none), for the check as a CFG target (`CFGSymExecLink.crossTarget`). The link reads
    the run the model at the head of the outcome (`CFGSymExecLink.headEnv?`) gives
    (`modelRun`, from the phase's `liftWorkBudget` steps), and reruns it at the CFG it is
    given (`CFGSymExecLink.crossRerun`, from the steps `modelRun` left). -/
def crossLink [LiftWorkBudget] (name : String)
    (inputId : AssertId Expression → AssertId Expression)
    (ctx : CrossCtx) (isCover : Bool) :
    CexLift.RuntimeCrossLink (String → Option Procedure) DetCFG CFGCex CFGTarget
      (CexA Expression Command) Target where
  build tC _ π :=
    { name
      lift := fun g o =>
        match (CFGSymExecLink.headEnv? o).bind fun env =>
            (modelRun ctx isCover tC env).map (env, ·) with
        | some (env, .ok r, w) => (CFGSymExecLink.crossRerun π g tC env w r).1
        | _ => .empty }
  sourceUnit t _ :=
    match t, holderOf? inputId ctx t with
    | .assert a, some p =>
      let up := inputId a
      ((CFGSourceReplay.prepare p (.check up.label up.md)).map (·.1)).getD CexLift.LiftUnit.empty
    | _, _ => CexLift.LiftUnit.empty
  upstreamTarget t _ := CFGSymExecLink.crossTarget inputId isCover t
  rename t _ := (holderOf? inputId ctx t).map (·.header.name.name)
  applies t _ := (holderOf? inputId ctx t).isSome

end -- public section

end Core.PassiveVC
