/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.CFGSourceReplay
public import Strata.Languages.Core.SymExecReplay
public import Strata.DL.Imperative.Counterexample.Run
public import Strata.Languages.Core.ObligationIds
public import Strata.DL.Lambda.LExprEvalCounted

/-! # From the solver's model at symbolic execution's output to a CFG run

Under `--vcgen symexec`, a failed check of a procedure with a CFG body comes back from the solver
as a model over the path explorer's symbols. This module turns that model into a run of the
procedure's bracketed CFG (`CFGLoopElim.bracketed`) and decides it, as pure functions over the
explorer's runs (`Runs`):

* the holder: the one procedure with a CFG body whose run has the check, when no structured
  procedure has it (`holder?`); only the runs of procedures with a check of that label are
  read;
* the path: the obligation of that check whose path condition the model satisfies, of the
  check's kind (`path?`);
* the seed: the entry values and choices the path gives under the model (`seed?`); nothing when
  a merge guard or a choice does not evaluate;
* the decision: the seed's run of the holder's CFG, decided at the check (`decideModel`).

Checks are named by their id at the explorer's input, as `Core.symExecInputId` recovers it
from the explorer's output.

The cross back-link at symbolic execution (`crossLink`) lifts a statement outcome at the
explorer's output to a CFG outcome at the holder's bracketed CFG: it reads the run the model at
the outcome's head (`headEnv?`) gives for a check of the reported kind (`crossModelRun`), and
reruns it at the CFG it is given (`crossRerun`).

Key definitions: `Runs`, `cfgProcsByLabel`, `Holders`, `holder?`, `path?`, `seed?`,
`modelRun?`, `decideModel`, `headEnv?`, `rerunOutcome`, `decideOutcome`, `crossRerun`,
`crossModelRun`, `crossLink`. -/

namespace Core.CFGSymExecLink

open Imperative
open Imperative.StmtLift hiding CexValidity
open Core.CFGLift (CFGCex)
open Core.CFGSourceReplay (CFGSeed CFGTarget)

@[expose] public section

/-- The path explorer's run of each procedure, by name, with the run's obligations by check
    (`SymExec.checkIndex`, keyed by metadata at the explorer's input). -/
abbrev Runs :=
  Std.HashMap String (Thunk (SymExec.Result × Std.HashMap String
    (Array (MetaData Expression × SymExec.PcTrie))))

/-- The procedures of `input` with a CFG body, by the label of each `assert`, `check` and
    `cover` of their bracketed CFG (`CFGLoopElim.bracketed`), once per label and name (the first
    procedure of a name). These are the procedures whose run can have a check of that label. -/
def cfgProcsByLabel (input : Program) : Std.HashMap String (Array Procedure) :=
  let add (pn : String) (p : Procedure) (m : Std.HashMap String (Array Procedure)) :
      Command → Std.HashMap String (Array Procedure)
    | .cmd (.assert l _ _) | .cmd (.check l _ _) | .cmd (.cover l _ _) =>
      let ps := m.getD l #[]
      if (ps.back?.map (·.header.name.name)) == some pn then m else m.insert l (ps.push p)
    | .cmd (.assume ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. => m
  let step (st : Std.HashMap String (Array Procedure) × Std.HashSet String) (p : Procedure) :=
    let pn := p.header.name.name
    if st.2.contains pn then st else
    match p.body with
    | .cfg cfg _ =>
      ((CFGSourceReplay.cmdsOf (CFGLoopElim.bracketed p cfg)).foldl (add pn p) st.1,
        st.2.insert pn)
    | _ => (st.1, st.2.insert pn)
  ((CFGSourceReplay.procsOf input).foldl step ({}, {})).1

/-- What finding the holder of a check reads about the explorer's input: the procedures with
    a CFG body by the labels of their checks (`cfgProcsByLabel`), whether a structured
    procedure's unit has a check with a given id, and whether a check of the explorer's output
    has the id of a lemma's obligation. -/
structure Holders where
  /-- The procedures with a CFG body, by the labels of their checks. -/
  cfgByLabel : Std.HashMap String (Array Procedure)
  /-- Whether the unit of a structured procedure has a check with the id. -/
  inStructured : AssertId Expression → Bool
  /-- Whether a lemma of the input has the label and metadata of the id of a check of the
      explorer's output. -/
  isLemma : AssertId Expression → Bool := fun _ => false

/-- The holders of `input` (`Holders`), with `inStructured` for the structured procedures and
    `isLemma` for the lemmas. -/
def Holders.of (input : Program) (inStructured : AssertId Expression → Bool)
    (isLemma : AssertId Expression → Bool := fun _ => false) : Holders :=
  { cfgByLabel := cfgProcsByLabel input, inStructured, isLemma }

/-- Whether the ids of the structured procedures' units, grouped by label with the position
    and name of their procedure (as `symbolicEvalCexLink.holdersByLabel` groups them), have
    the id `a` (`ObligationIds.sameId`). -/
def inIndex (index : Thunk (Std.HashMap String (Array (Nat × String × AssertId Expression))))
    (a : AssertId Expression) : Bool :=
  (index.get.getD a.label #[]).any fun (_, _, i) => ObligationIds.sameId a i

/-- **The holder of a check.** The procedure with a CFG body whose run in `runs` has
    obligations for the check `a` (label, and metadata at the explorer's input), with that run
    and those obligations. `none` unless exactly one such procedure's run has the check and no
    structured procedure's unit has it (`Holders.inStructured`). Only the runs of the
    procedures whose bracketed CFG has a check labeled `a.label` are read
    (`Holders.cfgByLabel`), so a check of a structured procedure forces no run. -/
def holder? (hs : Holders) (runs : Thunk Runs) (a : AssertId Expression) :
    Option (Procedure × SymExec.Result × SymExec.PcTrie) := do
  let found := (hs.cfgByLabel.getD a.label #[]).toList.filterMap fun p => do
    let r ← runs.get[p.header.name.name]?
    let g ← (r.get.2.getD a.label #[]).find? fun g => decide (g.1 = a.md)
    return (p, r.get.1, g.2)
  let [h] := found | none
  guard !(hs.inStructured a)
  return h

/-- **The path a model describes.** The obligation of `trie` whose path condition holds under
    the store of `env` completed by the obligation's definitions (`PcTrie.pickW`, at `env`'s
    factory), with that completion; `none` if there is none or it is not of the check's kind
    (a cover when `isCover`). A cover and an assertion can share a label and metadata; they are
    different checks. The evaluations are metered from the steps left in the state. -/
def path? (isCover : Bool) (trie : SymExec.PcTrie) (env : IEnv Expression) :
    StateM Nat (Option (SymExec.Obl × SymExec.CompletedModel)) := do
  match ← trie.pickW env.factory env.store.get with
  | some (ob, cm) => return if (ob.kind == .cover) == isCover then some (ob, cm) else none
  | none => return none

/-- **The seed of a path.** The entry value of each formal (and `old` name) that has one, by
    name, and the oracle of the run the completed model `cm` picks along obligation `ob` of run
    `r` (`CompletedModel.seedW`, at the factory `F`). `none` when that oracle is: a choice has
    no value or a merge guard does not evaluate. The evaluations are metered from the steps
    left in the state. -/
def seed? (F : Lambda.Factory CoreLParams) (r : SymExec.Result) (ob : SymExec.Obl)
    (cm : SymExec.CompletedModel) : StateM Nat (Option CFGSeed) := do
  let s ← cm.seedW F r ob
  return s.2.map fun oracle => { entry := s.1.filterMap fun (x, v) => v.map (x.name, ·), oracle }

/-- **The run a model gives.** For the check `a` at the explorer's input (a cover when
    `isCover`) and the environment `env` whose store is the solver's model: the holder
    (`holder?`), the path of the check's kind (`path?`), the seed (`seed?`, at `env`'s factory)
    and the oracle of the run of the holder's bracketed CFG (`CFGSourceReplay.oracleOf` at
    `F`), with whether the path's check is a cover. `none` when no CFG procedure holds the
    check; otherwise a step that gives nothing gives the reason. The evaluations of `path?` and
    `seed?` are metered from the steps left in the state. -/
def modelRun? (F : Lambda.Factory CoreLParams) (hs : Holders) (runs : Thunk Runs)
    (isCover : Bool) (a : AssertId Expression) (env : IEnv Expression) :
    StateM Nat (Option (Except String (Procedure × Bool × List Expression.Expr))) := do
  match holder? hs runs a with
  | none => return none
  | some (p, r, trie) =>
  match ← path? isCover trie env with
  | none => return some (.error s!"the solver's model describes no path of the path explorer's \
      run of `{p.header.name.name}` to the check")
  | some (ob, cm) =>
  match ← seed? env.factory r ob cm with
  | none => return some (.error "a choice or a merge guard on the model's path does not \
      evaluate under the model")
  | some seed =>
  match CFGSourceReplay.oracleOf F p seed with
  | none => return some (.error "a parameter has no entry value and its type no default value")
  | some oracle => return some (.ok (p, ob.kind == .cover, oracle))

/-- **Decide a model at the holder's CFG.** For the check `a` at the explorer's input (a cover
    when `isCover`) and the environment `env` whose store is the solver's model: the run the
    model gives (`modelRun?`, from `liftWorkBudget` steps), the holder's bracketed CFG with the
    check as its target (`CFGSourceReplay.prepare`), and the decision of that run
    (`CFGSourceReplay.decideAtW π F`, from the steps `modelRun?` left). A check no CFG
    procedure holds gets neither a claim nor a reason; otherwise a step that gives nothing gives
    the reason: the work budget when reading the run left no step, else why the model gives no
    run as text, or the decision's reason with the text of what it does not say. -/
def decideModel [LiftWorkBudget] (π : String → Option Procedure) (F : Lambda.Factory CoreLParams)
    (hs : Holders)
    (runs : Thunk Runs) (isCover : Bool) (a : AssertId Expression) (env : IEnv Expression) :
    Option (CFGCex × Nat) × CexLift.UnconfirmedReason × Option String :=
  match (modelRun? F hs runs isCover a env).run liftWorkBudget with
  | (none, _) => (none, .notGenuine, none)
  | (some (.error why), w) => (none, .ofLeft w, if w = 0 then none else some why)
  | (some (.ok (p, _, oracle)), w) =>
  let check : CFGSourceReplay.SourceCheck :=
    if isCover then .cover a.label a.md else .check a.label a.md
  match CFGSourceReplay.prepare p check with
  | none => (none, .notGenuine, some s!"`{p.header.name.name}` has no CFG body")
  | some (g, target) =>
    @CFGSourceReplay.decideAtW ⟨w⟩ π F g target oracle CFGSourceReplay.cfgRerunFuel

/-- The environment of the head of a statement outcome, where the solver's model is, as
    `headEnv` reads it off the head (by default, the head's own environment). -/
def headEnv? (o : BackLinkOutcome Expression Command)
    (headEnv : CexA Expression Command → IEnv Expression := fun h => h.cfg.getEnv) :
    Option (IEnv Expression) :=
  o.chain.head?.map headEnv

/-! ## The cross back-link -/

/-- The start of a run of the CFG `g` with the oracle `oracle`, as `CFGSourceReplay.decideAtW`
    starts it: at the entry block, with an empty store and the factory `F`. -/
def topCex (F : Lambda.Factory CoreLParams) (g : DetCFG) (oracle : List Expression.Expr) :
    CFGCex :=
  { cfg := .atBlock g g.entry { store := .ofStore (fun _ => none), factory := F }, oracle }

/-- **The outcome of a rerun's claim.** The claim a rerun at the CFG `g` gives
    (`CFGSourceReplay.decideAtW`, at the factory `F` and with `oracle`), if any; otherwise the
    run's start as an unconfirmed slice (`topCex`), for the reason `r` the rerun gives. -/
def rerunOutcome (F : Lambda.Factory CoreLParams) (g : DetCFG) (oracle : List Expression.Expr)
    (r : CexLift.UnconfirmedReason) :
    Option (CFGCex × Nat) → Imperative.CFGLift.BackLinkOutcome Expression Command
  | some cf => ⟨[], .confirmed cf.1 cf.2⟩
  | none => ⟨[topCex F g oracle], .unconfirmed r⟩

/-- **The outcome of a rerun at a CFG.** The claim when `CFGSourceReplay.decideAtW` at `g`, for
    `target` at the factory `F` and with `oracle`, returns one; otherwise the run's start as an
    unconfirmed slice for the reason the decision gives (`rerunOutcome`). -/
def decideOutcome [LiftWorkBudget] (π : String → Option Procedure) (F : Lambda.Factory CoreLParams)
    (g : DetCFG)
    (target : CFGTarget) (oracle : List Expression.Expr) :
    Imperative.CFGLift.BackLinkOutcome Expression Command :=
  let d := CFGSourceReplay.decideAtW π F g target oracle
  rerunOutcome F g oracle d.2.1 d.1

/-- **The rerun at a CFG.** The decision (`CFGSourceReplay.decideAtW`) at the CFG `g`, for
    `target`, at the factory of `env`, of the run `r` the model gives (`modelRun?`: the
    procedure, whether the check is a cover, the oracle): its outcome (`rerunOutcome`, with the
    decision's reason), and the text of why it gives no claim that the reason does not say. Whether the check is a cover is the target's (`CFGTarget.isCover`). The
    rerun runs from `w` steps of work: the steps reading the run (`crossModelRun`) left of the
    phase's share. -/
def crossRerun (π : String → Option Procedure) (g : DetCFG) (target : CFGTarget)
    (env : IEnv Expression) (w : Nat) (r : Procedure × Bool × List Expression.Expr) :
    Imperative.CFGLift.BackLinkOutcome Expression Command × Option String :=
  let d := @CFGSourceReplay.decideAtW ⟨w⟩ π env.factory g target r.2.2
    CFGSourceReplay.cfgRerunFuel
  (rerunOutcome env.factory g r.2.2 d.2.1 d.1, d.2.2)

/-- **The run the cross back-link reruns.** For a check that is a cover when `isCover`, the CFG
    target `tC` (an assertion, by its id at the explorer's input) and the environment `env`
    whose store is the solver's model: the run the model gives (`modelRun?` at `env`'s
    factory, from the phase's `liftWorkBudget` steps), with the steps it leaves, from which the
    rerun (`crossRerun`) runs; `none` for any other target and when no CFG procedure holds the
    check. -/
def crossModelRun [LiftWorkBudget] (holders : Thunk Holders) (runs : Thunk Runs) (isCover : Bool)
    (tC : CFGTarget) (env : IEnv Expression) :
    Option (Except String (Procedure × Bool × List Expression.Expr) × Nat) :=
  match tC with
  | .assert a _ =>
    match (modelRun? env.factory holders.get runs isCover a env).run liftWorkBudget with
    | (some r, w) => some (r, w)
    | (none, _) => none
  | .point .. | .loopEntry .. | .loopMaintain .. => none

/-- The CFG target of an assertion target `t` of the explorer's output, for a check that is a
    cover when `isCover`: the check of that kind whose id at the explorer's input is `inputId`
    of `t`'s. Any other target has no check at the input and maps to a check no command has
    (`CFGSourceReplay.noTarget`). -/
def crossTarget (inputId : AssertId Expression → AssertId Expression) (isCover : Bool) :
    Target → CFGTarget
  | .assert a => .assert (inputId a) isCover
  | _ => .assert CFGSourceReplay.noTarget isCover

/-- The holder (`holder?`) of the check at the explorer's input of an assertion target `t` of
    its output (`inputId` maps its id); `none` for any other target, and for a target with a
    lemma's id (`Holders.isLemma`): a lemma's obligation and a check with the same id are not
    told apart there, so neither is taken for a CFG procedure's. -/
def holderOf? (inputId : AssertId Expression → AssertId Expression) (hs : Holders)
    (runs : Thunk Runs) : Target → Option (Procedure × SymExec.Result × SymExec.PcTrie)
  | .assert a => if hs.isLemma a then none else holder? hs runs (inputId a)
  | _ => none

/-- **The cross back-link at symbolic execution**, from statement outcomes at the explorer's
    output to CFG outcomes at a procedure of its input, for a check that is a cover when
    `isCover`, given what finding a check's holder reads about that input (`holders`) and the
    explorer's runs `runs`; `inputId` maps a check's id at the output to its id at the input.
    It applies to an assertion target whose check a procedure with a CFG body holds
    (`holderOf?`), names that procedure, and lifts at its bracketed CFG
    (`CFGSourceReplay.prepare`; the empty CFG when there is none), for the check as a CFG
    target (`crossTarget`). The link reads the run the model at the head of the outcome
    (`headEnv?`) gives for a check of its kind (`crossModelRun`), and reruns it at the CFG it is
    given (`crossRerun`). The model's environment at the head is the one `headEnv` reads off
    it (`headEnv?`). -/
def crossLink [LiftWorkBudget] (name : String) (inputId : AssertId Expression → AssertId Expression)
    (holders : Thunk Holders) (runs : Thunk Runs)
    (headEnv : CexA Expression Command → IEnv Expression) (isCover : Bool) :
    CexLift.RuntimeCrossLink (String → Option Procedure) DetCFG CFGCex CFGTarget
      (CexA Expression Command) Target where
  build tC _ π :=
    { name
      lift := fun g o =>
        match (headEnv? o headEnv).bind fun env =>
            (crossModelRun holders runs isCover tC env).map (env, ·) with
        | some (env, .ok r, w) => (crossRerun π g tC env w r).1
        | _ => .empty }
  sourceUnit t _ :=
    match t, holderOf? inputId holders.get runs t with
    | .assert a, some (p, _, _) =>
      let up := inputId a
      ((CFGSourceReplay.prepare p (.check up.label up.md)).map (·.1)).getD CexLift.LiftUnit.empty
    | _, _ => CexLift.LiftUnit.empty
  upstreamTarget t _ := crossTarget inputId isCover t
  rename t _ := (holderOf? inputId holders.get runs t).map (·.1.header.name.name)
  applies t _ := (holderOf? inputId holders.get runs t).isSome

end -- public section

end Core.CFGSymExecLink
