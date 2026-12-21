/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Counterexample.CexLift

/-! # Lifting along a pipeline

Validity of a lifted counterexample is proved one phase at a time and the proofs are composed,
for any kind of program.
This module states the per-level property of a target-rewriting link
(`TargetedPreserves`), the forward chain of such links (`ForwardChainT`), the
per-level forward maps of a run of the phases (`unitStep`, `levelMaps`), and a runtime
carrier of a phase's back-link (`RuntimeLink`) with the fold that lifts through the carriers
(`composeRuntime`).  Validity is fixed by `Top`, `WF` and `V` for the whole chain; the
proofs are in `PipelineProps`.

Key definitions: `TargetedPreserves`, `ForwardChainT`, `unitStep`, `levelMaps`,
`RuntimeLink`, `composeRuntime.step`, `composeRuntime`, `RuntimeLink.toTargeted`,
`RuntimeLink.buildWhere`, `runtimeState`, `runtimeTargeted`, `runtimeUnits`, `LinkPreservesAt`,
`LevelsOK`, `LinkPreservesAtT`, `LevelsOKT`, `levelChain`, `RuntimeCrossLink`,
`composeAcrossRuntime`, `CrossPreservesAt`.
-/

namespace Imperative.CexLift

public section

variable {U C Tgt : Type}

/-! ## Forward chains -/

/-- Per-level preservation of a target-rewriting link along the forward map `T`: for every
    target `t` at the output, the link built at `link.upstream t` lifts an outcome valid for
    `t` at the output unit to one valid for `link.upstream t` at the input unit. -/
@[expose] def TargetedPreserves (Top : U → C → Prop) (WF : C → Prop)
    (V : CexValidity Tgt C) (T : U → Option U) (link : TargetedBackLink U C Tgt) : Prop :=
  ∀ t, PreservesOf Top WF V Top WF V t (link.upstream t) T (link.build (link.upstream t))

/-- A forward chain of target-rewriting links, in forward order, from the unit `st` to the
    unit `last`, each with its forward map and per-level preservation fact. -/
inductive ForwardChainT (Top : U → C → Prop) (WF : C → Prop) (V : CexValidity Tgt C) :
    List (TargetedBackLink U C Tgt) → List (U → Option U) → U → U → Type where
  | nil (st : U) : ForwardChainT Top WF V [] [] st st
  | cons (link) (T) (links) (Ts) (st mid last : U)
      (hpres : TargetedPreserves Top WF V T link) (hstep : T st = some mid)
      (rest : ForwardChainT Top WF V links Ts mid last) :
      ForwardChainT Top WF V (link :: links) (T :: Ts) st last

/-- The per-link input units a forward chain traverses, in forward order. -/
@[expose] def ForwardChainT.inputUnits {Top : U → C → Prop} {WF : C → Prop}
    {V : CexValidity Tgt C} {links Ts} {st st' : U} :
    ForwardChainT Top WF V links Ts st st' → List U
  | .nil _ => []
  | .cons _ _ _ _ st _ _ _ _ rest => st :: rest.inputUnits

/-! ## Per-level forward maps -/

/-- The forward map sending exactly the unit `a` to the unit `b`. -/
@[expose] def unitStep {UIn UOut : Type} [DecidableEq UIn] (a : UIn) (b : UOut) :
    UIn → Option UOut :=
  fun u => if u = a then some b else none

/-- The per-level forward maps through `units`: level `i` maps its unit to the next level's
    (`last` after the last level). -/
@[expose] def levelMaps [DecidableEq U] (last : U) : List U → List (U → Option U)
  | [] => []
  | u :: us => unitStep u (us.headD last) :: levelMaps last us

/-! ## Runtime carriers -/

/-- The carrier a phase records for lifting: a deferred back-link builder, instantiated at
    lift time at the upstream target, the name of the obligation's procedure at the phase's
    output, and the lift-time environment `Env` (e.g. a procedure table).  `sourceUnit` is
    the unit the link lifts at, `upstreamTarget` the target the obligation has at the phase's
    input. -/
inductive RuntimeLink (Env U C Tgt : Type) where
  /-- A linked phase: the procedure name passes up unchanged, or as no name at an empty
      unit. -/
  | linked (build : Tgt → Option String → Env → BackLink U C C)
      (sourceUnit : Tgt → Option String → U)
      (upstreamTarget : Tgt → Option String → Tgt := fun t _ => t)
  /-- A linked phase that renames the obligation's procedure (`rename`). -/
  | linkedRenaming (build : Tgt → Option String → Env → BackLink U C C)
      (sourceUnit : Tgt → Option String → U)
      (upstreamTarget : Tgt → Option String → Tgt)
      (rename : Tgt → Option String → Option String)
  /-- A phase without a back-link, named `phase`: lifting stops here. -/
  | unavailable (phase : String)

variable {Env : Type}

/-- One step of the runtime fold over a carrier: the state is the outcome lifted so far, the
    target and the procedure name.  An empty outcome stays empty, with its reason; an unavailable
    carrier empties it, for lack of a back-link; a linked carrier lifts at its unit with its link
    built at the upstream target. -/
@[expose] def composeRuntime.step [LiftUnit U] (env : Env)
    (st : Outcome C × Tgt × Option String) (runtimeLink : RuntimeLink Env U C Tgt) :
    Outcome C × Tgt × Option String :=
  match st with
  | (outcome, tgt, procName) =>
    match outcome with
    | ⟨[], .unconfirmed r⟩ => (⟨[], .unconfirmed r⟩, tgt, procName)
    | _ =>
      match runtimeLink with
      | .unavailable p => (⟨[], .unconfirmed (.noBackLink p)⟩, tgt, procName)
      | .linked build sourceUnit upstreamTarget =>
        let tgt' := upstreamTarget tgt procName
        let unit := sourceUnit tgt procName
        ((build tgt' procName env).lift unit outcome, tgt',
          if LiftUnit.isEmpty unit then none else procName)
      | .linkedRenaming build sourceUnit upstreamTarget rename =>
        let tgt' := upstreamTarget tgt procName
        ((build tgt' procName env).lift (sourceUnit tgt procName) outcome, tgt',
          rename tgt procName)

/-- Lift `initial`, produced after the last phase, back through the carriers `links` (in
    execution order): the fold of `composeRuntime.step` over them in reverse. -/
@[expose] def composeRuntime [LiftUnit U] (target : Tgt) (env : Env)
    (links : List (RuntimeLink Env U C Tgt)) (initial : Outcome C)
    (procName : Option String := none) : Outcome C :=
  (links.reverse.foldl (composeRuntime.step env) (initial, target, procName)).1

/-- A carrier as a targeted back-link, its builder and target map applied at `env` and the
    procedure name `procName` at its output; an unavailable carrier lifts nothing. -/
@[expose] def RuntimeLink.toTargeted (env : Env) (procName : Option String) :
    RuntimeLink Env U C Tgt → TargetedBackLink U C Tgt
  | .linked build _ upstreamTarget | .linkedRenaming build _ upstreamTarget _ =>
    { build := fun t => build t procName env, upstream := fun t => upstreamTarget t procName }
  | .unavailable phase => { build := fun _ => BackLink.empty phase, upstream := fun t => t }

/-- The deferred builder of a carrier; for an unavailable one, the empty back-link it lifts
    with. -/
@[expose] def RuntimeLink.builder :
    RuntimeLink Env U C Tgt → Tgt → Option String → Env → BackLink U C C
  | .linked build _ _ | .linkedRenaming build _ _ _ => build
  | .unavailable phase => fun _ _ _ => BackLink.empty phase

/-- The target map of a carrier; the identity for an unavailable one. -/
@[expose] def RuntimeLink.upstream : RuntimeLink Env U C Tgt → Tgt → Option String → Tgt
  | .linked _ _ upstreamTarget | .linkedRenaming _ _ upstreamTarget _ => upstreamTarget
  | .unavailable _ => fun t _ => t

/-- `link` with its builder replaced by the builder of `other` (`RuntimeLink.builder`) at every
    upstream target and procedure name where `test` is false; its units, target map and renaming
    are `link`'s. -/
@[expose] def RuntimeLink.buildWhere (link : RuntimeLink Env U C Tgt)
    (test : Tgt → Option String → Bool) (other : RuntimeLink Env U C Tgt) :
    RuntimeLink Env U C Tgt :=
  match link with
  | .linked build sourceUnit upstreamTarget =>
    .linked (fun t n env => if test t n then build t n env else other.builder t n env)
      sourceUnit upstreamTarget
  | .linkedRenaming build sourceUnit upstreamTarget rename =>
    .linkedRenaming (fun t n env => if test t n then build t n env else other.builder t n env)
      sourceUnit upstreamTarget rename
  | .unavailable phase => .unavailable phase

/-- The target and procedure name the runtime fold holds when it reaches the carrier just
    upstream of `links`, starting from `(target, procName0)` after the last one. -/
@[expose] def runtimeState [LiftUnit U] (target : Tgt) (procName0 : Option String := none) :
    List (RuntimeLink Env U C Tgt) → Tgt × Option String
  | [] => (target, procName0)
  | l :: ls =>
    let (tgt, procName) := runtimeState target procName0 ls
    match l with
    | .unavailable _ => (tgt, procName)
    | .linked _ sourceUnit upstreamTarget =>
      (upstreamTarget tgt procName,
        if LiftUnit.isEmpty (sourceUnit tgt procName) then none else procName)
    | .linkedRenaming _ _ upstreamTarget rename =>
      (upstreamTarget tgt procName, rename tgt procName)

/-- The targeted readings of `links`, each at the procedure name the fold holds at its
    output. -/
@[expose] def runtimeTargeted [LiftUnit U] (env : Env) (target : Tgt)
    (procName0 : Option String := none) :
    List (RuntimeLink Env U C Tgt) → List (TargetedBackLink U C Tgt)
  | [] => []
  | l :: ls =>
    l.toTargeted env (runtimeState target procName0 ls).2 :: runtimeTargeted env target procName0 ls

/-- The unit each carrier lifts at (forward order); the empty unit for an unavailable one. -/
@[expose] def runtimeUnits [LiftUnit U] (target : Tgt) (procName0 : Option String := none) :
    List (RuntimeLink Env U C Tgt) → List U
  | [] => []
  | l :: ls =>
    let (tgt, procName) := runtimeState target procName0 ls
    (match l with
     | .unavailable _ => LiftUnit.empty
     | .linked _ sourceUnit _ | .linkedRenaming _ sourceUnit _ _ => sourceUnit tgt procName) ::
      runtimeUnits target procName0 ls

/-! ## Per-level validity -/

variable (Top : U → C → Prop) (WF : C → Prop) (V : CexValidity Tgt C)

/-- A carrier is valid at the unit pair `(a, b)`: read as a targeted link at any procedure
    name, it preserves validity along `unitStep a b`. -/
@[expose] def LinkPreservesAt [DecidableEq U] (env : Env) (link : RuntimeLink Env U C Tgt)
    (a b : U) : Prop :=
  ∀ procName, TargetedPreserves Top WF V (unitStep a b) (link.toTargeted env procName)

/-- Every level's carrier is valid at its unit pair: `units` are the carriers' input units in
    forward order, `last` the unit after the last level. -/
@[expose] def LevelsOK [DecidableEq U] (env : Env) (last : U) :
    List (RuntimeLink Env U C Tgt) → List U → Prop
  | [], [] => True
  | l :: ls, u :: us => LinkPreservesAt Top WF V env l u (us.headD last) ∧ LevelsOK env last ls us
  | _, _ => False

/-- A carrier is valid at `(a, b)` for the target `t` and procedure name `procName` at its
    output. -/
@[expose] def LinkPreservesAtT [DecidableEq U] (env : Env) (link : RuntimeLink Env U C Tgt)
    (t : Tgt) (procName : Option String) (a b : U) : Prop :=
  PreservesOf Top WF V Top WF V t ((link.toTargeted env procName).upstream t)
    (unitStep a b)
    ((link.toTargeted env procName).build ((link.toTargeted env procName).upstream t))

/-- Every level's carrier is valid at its unit pair for the target and procedure name the
    runtime fold lifts it for. -/
@[expose] def LevelsOKT [DecidableEq U] [LiftUnit U] (env : Env) (last : U) (target : Tgt)
    (procName0 : Option String) : List (RuntimeLink Env U C Tgt) → Prop
  | [] => True
  | l :: ls =>
    LinkPreservesAtT Top WF V env l (runtimeState target procName0 ls).1
      (runtimeState target procName0 ls).2
      ((runtimeUnits target procName0 (l :: ls)).headD LiftUnit.empty)
      ((runtimeUnits target procName0 ls).headD last) ∧
    LevelsOKT env last target procName0 ls

/-! ## The chain of levels -/

/-- The forward chain of the carriers' targeted readings through `units`, from per-level
    validity. -/
@[expose] def levelChain [DecidableEq U] [LiftUnit U] (env : Env) (last : U) (target : Tgt)
    (procName0 : Option String) :
    (links : List (RuntimeLink Env U C Tgt)) → (units : List U) →
    LevelsOK Top WF V env last links units →
    ForwardChainT Top WF V (runtimeTargeted env target procName0 links) (levelMaps last units)
      (units.headD last) last
  | [], [], _ => .nil last
  | l :: ls, u :: us, h =>
    .cons (l.toTargeted env (runtimeState target procName0 ls).2) (unitStep u (us.headD last))
      (runtimeTargeted env target procName0 ls) (levelMaps last us) u (us.headD last) last
      (h.1 _) (by simp [unitStep]) (levelChain env last target procName0 ls us h.2)
  | [], _ :: _, h => absurd h (by simp [LevelsOK])
  | _ :: _, [], h => absurd h (by simp [LevelsOK])

/-! ## A phase whose units change kind -/

/-- The carrier of a phase whose input units are of one kind and output units of another.
    `RuntimeLink` lifts within one kind, so such a phase needs its own carrier: symbolic
    execution turns CFG procedures into statement obligations, and a structured-to-unstructured
    phase would turn statement bodies into CFGs.  A phase may cross for some obligations and
    not others (symbolic execution crosses only for checks held by a CFG procedure), so
    `applies` says per obligation whether it crosses.  The caller dispatches on `applies`:
    `composeAcrossRuntime` lifts an obligation that crosses, and one that does not continues up
    its own kind's fold (`composeRuntime`).  Each field reads the target and procedure name the
    carriers below it reach (`runtimeState`). -/
structure RuntimeCrossLink (Env UIn CIn TgtIn COut TgtOut : Type) where
  /-- The deferred back-link, built at the upstream target, the procedure name below and the
      lift-time environment. -/
  build : TgtIn → Option String → Env → BackLink UIn CIn COut
  /-- The input unit the link lifts at. -/
  sourceUnit : TgtOut → Option String → UIn
  /-- The target the obligation has at the phase's input. -/
  upstreamTarget : TgtOut → Option String → TgtIn
  /-- The name of the obligation's procedure at the phase's input. -/
  rename : TgtOut → Option String → Option String
  /-- Whether the obligation crosses at this phase (otherwise it stays in the lower kind),
      chosen per obligation, e.g. by the kind of the procedure holding it. -/
  applies : TgtOut → Option String → Bool

/-- Lift `initial` through the lower carriers, then across the cross carrier `x`, then through
    the upper carriers: the upper fold starts from the target, unit and procedure name `x`
    gives at the state the lower carriers reach.  This is the lift of an obligation that
    crosses; it does not read `x.applies`, on which the caller dispatches. -/
@[expose] def composeAcrossRuntime {US CS TgtS UC CC TgtC : Type} [LiftUnit US] [LiftUnit UC]
    (env : Env) (target : TgtS) (procName0 : Option String)
    (lower : List (RuntimeLink Env US CS TgtS)) (x : RuntimeCrossLink Env UC CC TgtC CS TgtS)
    (upper : List (RuntimeLink Env UC CC TgtC)) (initial : Outcome CS) : Outcome CC :=
  let st := runtimeState target procName0 lower
  let tC := x.upstreamTarget st.1 st.2
  composeRuntime tC env upper
    (composeCross (x.sourceUnit st.1 st.2) (composeRuntime target env lower initial procName0)
      (x.build tC st.2 env))
    (x.rename st.1 st.2)

/-- The cross carrier is valid at the unit pair `(a, b)` for the target `tS` and procedure name
    `nS` below it: its link, built at the upstream target, lifts an outcome valid for `tS` at
    `b` to one valid for that target at `a`. -/
@[expose] def CrossPreservesAt {UC CC TgtC US CS TgtS : Type} [DecidableEq UC]
    (TopC : UC → CC → Prop) (WFC : CC → Prop) (VC : CexValidity TgtC CC)
    (TopS : US → CS → Prop) (WFS : CS → Prop) (VS : CexValidity TgtS CS)
    (env : Env) (x : RuntimeCrossLink Env UC CC TgtC CS TgtS) (tS : TgtS) (nS : Option String)
    (a : UC) (b : US) : Prop :=
  PreservesOf TopC WFC VC TopS WFS VS tS (x.upstreamTarget tS nS) (unitStep a b)
    (x.build (x.upstreamTarget tS nS) nS env)

end -- public section

end Imperative.CexLift
