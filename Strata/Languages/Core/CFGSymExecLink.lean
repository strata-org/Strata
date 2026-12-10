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

Checks are named by their id at the explorer's input: the label, and the metadata as
`Core.symExecInputMd` reads it off the explorer's output.

The cross back-link at symbolic execution (`crossLink`) lifts a statement outcome at the
explorer's output to a CFG outcome at the holder's bracketed CFG: it reads the run the model at
the outcome's head (`headEnv?`) gives for a check of the reported kind (`crossModelRun`), and
reruns it at the CFG it is given (`crossRerun`).

Key definitions: `Runs`, `cfgProcsByLabel`, `Holders`, `holder?`, `path?`, `seed?`,
`modelRun?`, `decideModel`, `modelRunFuel`, `pickWork`, `oracleWork`, `modelRunWorkLeft`,
`crossModelRunWorkLeft`, `headEnv?`, `rerunOutcome`, `decideOutcome`, `crossRerun`,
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

/-- The procedures of `input` with a CFG body, by the label of each `assert` and `cover` of
    their bracketed CFG (`CFGLoopElim.bracketed`), once per label and name (the first
    procedure of a name). These are the procedures whose run can have a check of that label. -/
def cfgProcsByLabel (input : Program) : Std.HashMap String (Array Procedure) :=
  let add (pn : String) (p : Procedure) (m : Std.HashMap String (Array Procedure)) :
      Command → Std.HashMap String (Array Procedure)
    | .cmd (.assert l _ _) | .cmd (.cover l _ _) =>
      let ps := m.getD l #[]
      if (ps.back?.map (·.header.name.name)) == some pn then m else m.insert l (ps.push p)
    | _ => m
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
    the store of `env` completed by the obligation's definitions (`PcTrie.pick?`, at `env`'s
    factory), with that completion; `none` if there is none or it is not of the check's kind
    (a cover when `isCover`). A cover and an assertion can share a label and metadata; they are
    different checks. -/
def path? (isCover : Bool) (trie : SymExec.PcTrie) (env : IEnv Expression) :
    Option (SymExec.Obl × SymExec.CompletedModel) := do
  let (ob, cm) ← trie.pick? env.factory env.store.get
  guard ((ob.kind == .cover) == isCover)
  return (ob, cm)

/-- **The seed of a path.** The entry value of each formal (and `old` name) that has one, by
    name, and the oracle of the run the completed model `cm` picks along obligation `ob` of run
    `r` (`CompletedModel.seed`, at the factory `F`). `none` when that oracle is: a choice has no
    value or a merge guard does not evaluate. -/
def seed? (F : Lambda.Factory CoreLParams) (r : SymExec.Result) (ob : SymExec.Obl)
    (cm : SymExec.CompletedModel) : Option CFGSeed :=
  let s := cm.seed F r ob
  s.2.map fun oracle => { entry := s.1.filterMap fun (x, v) => v.map (x.name, ·), oracle }

/-- **The run a model gives.** For the check `a` at the explorer's input (a cover when
    `isCover`) and the environment `env` whose store is the solver's model: the holder
    (`holder?`), the path of the check's kind (`path?`), the seed (`seed?`, at `env`'s factory)
    and the oracle of the run of the holder's bracketed CFG (`CFGSourceReplay.oracleOf` at
    `F`), with whether the path's check is a cover. `none` when no CFG procedure holds the
    check; otherwise a step that gives nothing gives the reason. -/
def modelRun? (F : Lambda.Factory CoreLParams) (hs : Holders) (runs : Thunk Runs)
    (isCover : Bool) (a : AssertId Expression) (env : IEnv Expression) :
    Option (Except String (Procedure × Bool × List Expression.Expr)) :=
  match holder? hs runs a with
  | none => none
  | some (p, r, trie) =>
  match path? isCover trie env with
  | none => some (.error s!"the solver's model describes no path of the path explorer's run \
      of `{p.header.name.name}` to the check")
  | some (ob, cm) =>
  match seed? env.factory r ob cm with
  | none => some (.error "a choice or a merge guard on the model's path does not evaluate \
      under the model")
  | some seed =>
  match CFGSourceReplay.oracleOf F p seed with
  | none => some (.error "a parameter has no entry value and its type no default value")
  | some oracle => some (.ok (p, ob.kind == .cover, oracle))

/-- **Decide a model at the holder's CFG.** For the check `a` at the explorer's input (a cover
    when `isCover`) and the environment `env` whose store is the solver's model: the run the
    model gives (`modelRun?`), the holder's bracketed CFG with the check as its target
    (`CFGSourceReplay.prepare`), and the decision of that run (`CFGSourceReplay.decideAt π F`).
    A check no CFG procedure holds gets neither a claim nor a reason; otherwise a step that
    gives nothing gives the reason. -/
def decideModel (π : String → Option Procedure) (F : Lambda.Factory CoreLParams) (hs : Holders)
    (runs : Thunk Runs) (isCover : Bool) (a : AssertId Expression) (env : IEnv Expression) :
    Option (CFGCex × Nat) × Option String :=
  match modelRun? F hs runs isCover a env with
  | none => (none, none)
  | some (.error why) => (none, some why)
  | some (.ok (p, _, oracle)) =>
  let check : CFGSourceReplay.SourceCheck :=
    if isCover then .cover a.label a.md else .check a.label a.md
  match CFGSourceReplay.prepare p check with
  | none => (none, some s!"`{p.header.name.name}` has no CFG body")
  | some (g, target) => CFGSourceReplay.decideAt π F g target oracle

/-! ## The work of the run a model gives -/

/-- The fuel `modelRun?` evaluates at: the default of `SymExec.PcTrie.pick?` and
    `SymExec.CompletedModel.seed`. -/
def modelRunFuel : Nat := 10000

/-- The value `Lambda.LExpr.evalCounted` gives `e` under `σ` at `fuel` in the factory `F`, from
    the budget `b`, when the evaluation decides one, with the steps left; `none` when the budget
    runs out. -/
def evalWork (F : Lambda.Factory CoreLParams) (fuel : Nat) (σ : RStore Expression)
    (e : Expression.Expr) (b : Nat) : Option (Option Expression.Expr × Nat) :=
  (Lambda.LExpr.evalCounted fuel b F σ e).map fun (v, r, b) =>
    (if r.isValueTrue then some v else none, b)

/-- The store `SymExec.guardUnder` evaluates `e` in: each free variable of `e` with its value
    under `model` (`SymExec.modelValue`, `defined` the defined symbols). -/
def guardStore (F : Lambda.Factory CoreLParams)
    (model : CoreIdent → Option Expression.Expr) (defined : Std.HashSet String)
    (e : Expression.Expr) : RStore Expression :=
  let vars := Lambda.LExpr.freeVars e
  fun y => (vars.find? (·.1 == y)).bind fun (y, ty) =>
    SymExec.modelValue F model (.fvar SymExec.symExecLoc y ty) defined

/-- `SymExec.guardUnder` counted from the budget `b` (`evalWork`): the guard's Boolean value, if
    any, and the steps left; `none` when the budget runs out. -/
def guardWork (F : Lambda.Factory CoreLParams)
    (model : CoreIdent → Option Expression.Expr) (defined : Std.HashSet String)
    (g : Expression.Expr) (b : Nat) : Option (Option Bool × Nat) :=
  (evalWork F modelRunFuel (guardStore F model defined g) g b).map fun (v, b) =>
    (v.bind (InterpLang.boolLit? (P := Expression)), b)

/-- `SymExec.completedModel` counted from the budget `b`: `model` completed by the definitions
    of `o` (`SymExec.withDefValues`), each evaluated as `evalWork` counts it, and the steps
    left; `none` when the budget runs out. -/
def completedWork (F : Lambda.Factory CoreLParams) (o : SymExec.Obl)
    (model : CoreIdent → Option Expression.Expr) (b : Nat) :
    Option (SymExec.CompletedModel × Nat) := do
  let defined := SymExec.definedNames o.defs
  let lookup (ov : Std.HashMap CoreIdent Expression.Expr) : CoreIdent → Option Expression.Expr :=
    fun x => ov[x]?.orElse fun _ => model x
  let (ov, b) ← o.defs.reverse.foldlM (init := (({} : Std.HashMap CoreIdent Expression.Expr), b))
    fun (ov, b) d =>
      match d.sym with
      | .fvar _ s _ =>
        if (lookup ov s).isSome then some (ov, b) else
        (evalWork F modelRunFuel (guardStore F (lookup ov) defined d.value) d.value b).map
          fun (v, b) => ((v.map (ov.insert s ·)).getD ov, b)
      | _ => some (ov, b)
  pure ({ model := lookup ov, defined }, b)

/-- `SymExec.CompletedModel.pathHolds` counted from the budget `b` (`guardWork`), stopping at
    the first entry that does not hold: whether every entry holds, and the steps left; `none`
    when the budget runs out. -/
def pathWork (F : Lambda.Factory CoreLParams) (o : SymExec.Obl)
    (cm : SymExec.CompletedModel) (b : Nat) : Option (Bool × Nat) :=
  (SymExec.pcExprs o.pc).foldlM (init := (true, b)) fun (ok, b) e =>
    if !ok then some (false, b) else
    (guardWork F cm.model cm.defined e b).map fun (v, b) => (v == some true, b)

/-- `SymExec.PcTrie.pick?` counted from the budget `b` (`completedWork`, `pathWork`,
    `guardWork`): the obligation it picks with its completion, and the steps left; `none` when
    the budget runs out. -/
partial def pickWork (F : Lambda.Factory CoreLParams)
    (model : CoreIdent → Option Expression.Expr) :
    SymExec.PcTrie → Nat → Option (Option (SymExec.Obl × SymExec.CompletedModel) × Nat)
  | t@(.mk here kids), b => do
    let mut b := b
    for o in here do
      let (cm, b') ← completedWork F o model b
      let (ok, b'') ← pathWork F o cm b'
      b := b''
      if ok then return (some (o, cm), b)
    match t.first? with
    | none => return (none, b)
    | some rep =>
      let (cm, b') ← completedWork F rep model b
      b := b'
      for ((_, e, _), c) in kids do
        let (v, b') ← guardWork F cm.model cm.defined e b
        b := b'
        if v == some true then
          let (r, b') ← pickWork F model c b
          b := b'
          if r.isSome then return (r, b)
      return (none, b)

/-- The oracle of `SymExec.CompletedModel.seed` counted from the budget `b`: each merge guard on
    the record of choices `cs` evaluated as `guardWork` counts it, the branch it picks followed;
    the steps left, or `none` when the budget runs out. -/
partial def oracleWork (F : Lambda.Factory CoreLParams) (cm : SymExec.CompletedModel) :
    List SymExec.Choice → Nat → Option Nat
  | [], b => some b
  | .sym _ :: rest, b => oracleWork F cm rest b
  | .merge g t e :: rest, b => do
    let (v, b) ← guardWork F cm.model cm.defined g b
    match v with
    | some true => oracleWork F cm rest (← oracleWork F cm t b)
    | some false => oracleWork F cm rest (← oracleWork F cm e b)
    | none => some b

/-- **The work of the run a model gives.** The steps of the budget `b` left after the
    evaluations `modelRun?` makes for the check `a` (a cover when `isCover`) under the
    environment `env` whose store is the solver's model: finding the path the model describes
    (`SymExec.PcTrie.pick?`: completing the model by a candidate obligation's definitions and
    evaluating its path condition) and the merge guards of its oracle
    (`SymExec.CompletedModel.seed`), each evaluation counted as `Lambda.LExpr.evalCounted`
    counts it (`pickWork`, `oracleWork`). `none` when the budget runs out. Finding the holder
    reads the explorer's runs (`holder?`), which this does not count. -/
def modelRunWorkLeft (hs : Holders) (runs : Thunk Runs) (isCover : Bool)
    (a : AssertId Expression) (env : IEnv Expression) (b : Nat) : Option Nat :=
  match holder? hs runs a with
  | none => some b
  | some (_, _, trie) => do
    let (found, b) ← pickWork env.factory env.store.get trie b
    match found with
    | some (ob, cm) =>
      if (ob.kind == .cover) == isCover then oracleWork env.factory cm ob.choices.reverse b
      else some b
    | none => some b

/-- `modelRunWorkLeft` for the CFG target `tC` (an assertion, by its id at the explorer's input)
    and the check's kind `isCover`, as `crossModelRun` reads the run: the budget `b` unchanged
    for any other target. -/
def crossModelRunWorkLeft (holders : Thunk Holders) (runs : Thunk Runs) (isCover : Bool)
    (tC : CFGTarget) (env : IEnv Expression) (b : Nat) : Option Nat :=
  match tC with
  | .assert a _ => modelRunWorkLeft holders.get runs isCover a env b
  | .point .. | .loopEntry .. | .loopMaintain .. => some b

/-- The environment of the head of a statement outcome, where the solver's model is. -/
def headEnv? (o : BackLinkOutcome Expression Command) : Option (IEnv Expression) :=
  o.chain.head?.map (·.cfg.getEnv)

/-! ## The cross back-link -/

/-- The start of a run of the CFG `g` with the oracle `oracle`, as `CFGSourceReplay.decideAt`
    starts it: at the entry block, with an empty store and the factory `F`. -/
def topCex (F : Lambda.Factory CoreLParams) (g : DetCFG) (oracle : List Expression.Expr) :
    CFGCex :=
  { cfg := .atBlock g g.entry { store := .ofStore (fun _ => none), factory := F }, oracle }

/-- **The outcome of a rerun's claim.** The claim a rerun at the CFG `g` gives
    (`CFGSourceReplay.decideAt`, at the factory `F` and with `oracle`), if any; otherwise the
    run's start as an unconfirmed slice (`topCex`). -/
def rerunOutcome (F : Lambda.Factory CoreLParams) (g : DetCFG) (oracle : List Expression.Expr) :
    Option (CFGCex × Nat) → Imperative.CFGLift.BackLinkOutcome Expression Command
  | some cf => ⟨[], some cf⟩
  | none => ⟨[topCex F g oracle], none⟩

/-- **The outcome of a rerun at a CFG.** The claim when `CFGSourceReplay.decideAt` at `g`, for
    `target` at the factory `F` and with `oracle`, returns one; otherwise the run's start as an
    unconfirmed slice (`rerunOutcome`). -/
def decideOutcome (π : String → Option Procedure) (F : Lambda.Factory CoreLParams) (g : DetCFG)
    (target : CFGTarget) (oracle : List Expression.Expr) :
    Imperative.CFGLift.BackLinkOutcome Expression Command :=
  rerunOutcome F g oracle (CFGSourceReplay.decideAt π F g target oracle).1

/-- **The rerun at a CFG.** The decision (`CFGSourceReplay.decideAt`) at the CFG `g`, for
    `target`, at the factory of `env`, of the run `r` the model gives (`modelRun?`: the
    procedure, whether the check is a cover, the oracle): its outcome (`rerunOutcome`), and why
    it gives no claim. Whether the check is a cover is the target's (`CFGTarget.isCover`). -/
def crossRerun (π : String → Option Procedure) (g : DetCFG) (target : CFGTarget)
    (env : IEnv Expression) (r : Procedure × Bool × List Expression.Expr) :
    Imperative.CFGLift.BackLinkOutcome Expression Command × Option String :=
  let d := CFGSourceReplay.decideAt π env.factory g target r.2.2
  (rerunOutcome env.factory g r.2.2 d.1, d.2)

/-- **The run the cross back-link reruns.** For a check that is a cover when `isCover`, the CFG
    target `tC` (an assertion, by its id at the explorer's input) and the environment `env`
    whose store is the solver's model: the run the model gives (`modelRun?` at `env`'s
    factory); `none` for any other target and when no CFG procedure holds the check. -/
def crossModelRun (holders : Thunk Holders) (runs : Thunk Runs) (isCover : Bool)
    (tC : CFGTarget) (env : IEnv Expression) :
    Option (Except String (Procedure × Bool × List Expression.Expr)) :=
  match tC with
  | .assert a _ => modelRun? env.factory holders.get runs isCover a env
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
    given (`crossRerun`). -/
def crossLink (name : String) (inputId : AssertId Expression → AssertId Expression)
    (holders : Thunk Holders) (runs : Thunk Runs) (isCover : Bool) :
    CexLift.RuntimeCrossLink (String → Option Procedure) DetCFG CFGCex CFGTarget
      (CexA Expression Command) Target where
  build tC _ π :=
    { name
      lift := fun g o =>
        match (headEnv? o).bind fun env =>
            (crossModelRun holders runs isCover tC env).map (env, ·) with
        | some (env, .ok r) => (crossRerun π g tC env r).1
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
