/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Strata.DL.Imperative.CexOf

/-! # Lifting counterexamples: outcomes, validity, back-links and exact certificates

The definitions of counterexample lifting, parameterized over the program form.  A *unit* `U`
is the program fragment a back-link works on (a statement list, a CFG), a *counterexample* `C`
is a run start with its oracle, and `Top u c` says that `c` starts at the top of `u`.  The
statement lane's names (`BackLinkOutcome`, `ValidOutcomeWF`, `BackLink`, Core's
`ValidOutcomeOf`, …) are abbreviations of these at statement lists, `CexA` and
`isTopLevelAt`; the CFG lane (`Imperative.CFGLift`, `Core.CFGLift`) uses them at CFGs.

Write these names qualified (`CexLift.Valid`), without opening `Imperative.CexLift`: some short
names (`BackLink`, `composeStep`, `CexValidity`) are also the statement lane's.

Key definitions: `UnconfirmedReason`, `Claim`, `Outcome`, `Valid`, `BackLink`,
`composeBackLinks`, `composeCross`, `PreservesOf`, `TargetedBackLink`, `composeTargeted`,
`SliceCert`, `exactBackLink`, `CexCert`, `LiftUnit`.
-/

namespace Imperative.CexLift

public section

/-! ## Units -/

/-- A unit type with an empty unit: the unit used when the obligation has no program fragment
    at that level (e.g. a procedure the phase synthesized). -/
class LiftUnit (U : Type) where
  /-- The empty unit. -/
  empty : U
  /-- Whether a unit is empty. -/
  isEmpty : U → Bool

/-- Statement lists: the empty list. -/
@[reducible] instance {α : Type} : LiftUnit (List α) where
  empty := []
  isEmpty := List.isEmpty

/-! ## Outcomes and their validity -/

/-- Why a lift claims no slice. -/
inductive UnconfirmedReason where
  /-- A replay ran out of its work budget. -/
  | outOfWork
  /-- No replay confirmed a slice, and none ran out of work: the reason of the empty outcome,
      and of a level that does not replay. -/
  | notGenuine
  /-- A replay stopped at the assumption labelled `label`, which is false. -/
  | stopsAt (label : String)
  /-- A replay stopped at the assumption labelled `label`, whose condition it cannot evaluate to
      a Boolean literal. -/
  | cannotEvaluate (label : String)
  /-- A replay stopped at an expression it cannot evaluate (`StopReason.isNonValue`): one with
      no value, a guard or assumption that does not reduce to a Boolean literal, or an ill-typed
      value. -/
  | cannotEvaluateExpr
  /-- The phase `phase` has no back-link: lifting stopped there. -/
  | noBackLink (phase : String)
  /-- A replay ran out of its work budget, and a replay stopped for the reason `stop` (a
      `stopsAt`, a `cannotEvaluate`, a `cannotEvaluateExpr` or a `noBackLink`). -/
  | outOfWorkAnd (stop : UnconfirmedReason)
  deriving DecidableEq, Repr, Inhabited

/-- Whether the reason says that a replay ran out of its work budget. -/
@[expose] def UnconfirmedReason.ranOut : UnconfirmedReason → Bool
  | .outOfWork | .outOfWorkAnd _ => true
  | _ => false

/-- The stop the reason names (a `stopsAt`, a `cannotEvaluate`, a `cannotEvaluateExpr` or a
    `noBackLink`), if any. -/
@[expose] def UnconfirmedReason.stop? : UnconfirmedReason → Option UnconfirmedReason
  | .stopsAt l => some (.stopsAt l)
  | .cannotEvaluate l => some (.cannotEvaluate l)
  | .cannotEvaluateExpr => some .cannotEvaluateExpr
  | .noBackLink p => some (.noBackLink p)
  | .outOfWorkAnd s => some s
  | _ => none

/-- The reason with the label of the assumption it stops at renamed by `f`. -/
@[expose] def UnconfirmedReason.mapLabel (f : String → String) :
    UnconfirmedReason → UnconfirmedReason
  | .stopsAt l => .stopsAt (f l)
  | .cannotEvaluate l => .cannotEvaluate (f l)
  | .outOfWorkAnd s => .outOfWorkAnd (s.mapLabel f)
  | r => r

/-- How the reasons of two levels of a lift combine. The reason of a level whose own reason is
    `upper` above a level whose reason is `lower` keeps both causes: the work budget when either
    ran out, and the stop of `lower`, else of `upper`, except that a `cannotEvaluateExpr` of
    `lower`, which names no assumption, gives way to another stop of `upper`. So neither a stop
    nor the work budget hides the other, and `notGenuine`, which says nothing of the cause,
    remains only when neither has one. -/
@[expose] def UnconfirmedReason.above (lower upper : UnconfirmedReason) : UnconfirmedReason :=
  let stop := match lower.stop?, upper.stop? with
    | some .cannotEvaluateExpr, some s => some s
    | some s, _ => some s
    | none, s => s
  match lower.ranOut || upper.ranOut, stop with
  | true, some s => .outOfWorkAnd s
  | true, none => .outOfWork
  | false, some s => s
  | false, none => .notGenuine

/-- The reason of a metered replay that confirmed nothing and left `w` steps of work: out of work
    when it left none (a run that runs out leaves none), else `notGenuine`. -/
@[expose] def UnconfirmedReason.ofLeft (w : Nat) : UnconfirmedReason :=
  if w = 0 then .outOfWork else .notGenuine

/-- The reason of a metered replay that confirmed nothing, stopped at an assumption for the
    reason `r` when `stop = some r`, and left `w` steps of work: `r` when it stopped at an
    assumption, with the work budget when it left none (`(ofLeft w).above r`), else `ofLeft w`. -/
@[expose] def UnconfirmedReason.ofStop (stop : Option UnconfirmedReason) (w : Nat) :
    UnconfirmedReason :=
  match stop with
  | some r => (ofLeft w).above r
  | none => .ofLeft w

/-- The claim of an outcome: its last slice, confirmed genuine at a fuel, or why there is none. -/
inductive Claim (C : Type) where
  /-- The slice `c`, genuine at fuel `fuel`. -/
  | confirmed (c : C) (fuel : Nat)
  /-- No slice is confirmed, for the reason `r`. -/
  | unconfirmed (r : UnconfirmedReason)

namespace Claim

variable {C : Type}

/-- The confirmed slice and its fuel, if any. -/
@[expose] def get? : Claim C → Option (C × Nat)
  | .confirmed c f => some (c, f)
  | .unconfirmed _ => none

/-- Whether a slice is confirmed. -/
@[expose] def isSome (k : Claim C) : Bool := k.get?.isSome

/-- Whether no slice is confirmed. -/
@[expose] def isNone (k : Claim C) : Bool := k.get?.isNone

/-- Why no slice is confirmed: `notGenuine` for a confirmed claim. -/
@[expose] def reason : Claim C → UnconfirmedReason
  | .confirmed _ _ => .notGenuine
  | .unconfirmed r => r

/-- The claim with its confirmed slice and fuel mapped by `f`; unconfirmed (`notGenuine`) where
    `f` gives none. -/
@[expose] def bindSome {C' : Type} (k : Claim C) (f : C → Nat → Option (C' × Nat)) : Claim C' :=
  match k with
  | .confirmed c n => match f c n with
    | some (c', n') => .confirmed c' n'
    | none => .unconfirmed .notGenuine
  | .unconfirmed r => .unconfirmed r

/-- The claim with its confirmed slice mapped by `f`. -/
@[expose] def map {C' : Type} (f : C → C') : Claim C → Claim C'
  | .confirmed c n => .confirmed (f c) n
  | .unconfirmed r => .unconfirmed r

end Claim

/-- The result of lifting a counterexample: the slices of the counterexample being lifted, in
    execution order, plus at most one genuineness claim on the last slice, with its fuel, or the
    reason there is none. Nothing guarantees reachability between consecutive slices. -/
structure Outcome (C : Type) where
  /-- Unconfirmed slices, in execution order; the head (if any) starts at the top. -/
  slices : List C
  /-- The last slice, claimed genuine at the given fuel, or why there is no claim. -/
  claim : Claim C

namespace Outcome

variable {C : Type}

/-- The outcome carrying no counterexample data. -/
@[expose] def empty : Outcome C := ⟨[], .unconfirmed .notGenuine⟩

/-- The whole chain, claim last. -/
@[expose] def chain (o : Outcome C) : List C :=
  o.slices ++ o.claim.get?.toList.map (·.1)

/-- Whether the outcome has no slice and no claim. -/
@[expose] def isEmpty (o : Outcome C) : Bool :=
  o.slices.isEmpty && o.claim.isNone

/-- Why the outcome claims no slice (`notGenuine` when it claims one). -/
@[expose] def reason (o : Outcome C) : UnconfirmedReason := o.claim.reason

/-- `o` above a level whose reason is `lower`: unchanged when it claims a slice, else with the
    reason `lower.above o.reason` (`UnconfirmedReason.above`). -/
@[expose] def withLower (lower : UnconfirmedReason) (o : Outcome C) : Outcome C :=
  match o.claim with
  | .confirmed _ _ => o
  | .unconfirmed r => ⟨o.slices, .unconfirmed (lower.above r)⟩

/-- `o` with the reason `f r` in place of its reason `r` when it claims no slice. -/
@[expose] def mapReason (f : UnconfirmedReason → UnconfirmedReason) (o : Outcome C) : Outcome C :=
  match o.claim with
  | .confirmed _ _ => o
  | .unconfirmed r => ⟨o.slices, .unconfirmed (f r)⟩

/-- The executable `Fail` verdict: no unconfirmed slices and a claim present. -/
@[expose] def isFail (o : Outcome C) : Bool :=
  o.slices.isEmpty && o.claim.isSome

/-- The `Fail` verdict at the unit `u`: the outcome claims a slice that starts at the top
    of `u`. -/
@[expose] def Fail {U : Type} (Top : U → C → Prop) (u : U) (o : Outcome C) : Prop :=
  ∃ c f, o.claim = .confirmed c f ∧ Top u c

end Outcome

/-- A claim-validity predicate: the target, the claim's fuel, and the claimed slice. -/
abbrev CexValidity (Tgt C : Type) := Tgt → Nat → C → Prop

/-- Validity of an outcome for the target `t` at the unit `u`: the head starts at the top of
    `u` (`Top`); a claim is valid for `t` (`V`) and, behind unconfirmed slices, does not start
    at the top; every slice is well-formed (`WF`). -/
@[expose] def Valid {U C Tgt : Type} (Top : U → C → Prop) (WF : C → Prop)
    (V : CexValidity Tgt C) (t : Tgt) (u : U) (o : Outcome C) : Prop :=
  (∀ h, o.chain.head? = some h → Top u h) ∧
  (∀ c f, o.claim = .confirmed c f → V t f c ∧ (o.slices ≠ [] → ¬ Top u c)) ∧
  (∀ c ∈ o.chain, WF c)

/-! ## Back-links and their composition -/

/-- A back-link: maps an outcome at a phase's output to one at its input unit.  The two
    sides may differ in kind (`CIn`, `COut`), e.g. a link from statement outcomes to CFG
    outcomes. -/
structure BackLink (UIn CIn COut : Type) where
  /-- The name the link reports under. -/
  name : String
  /-- Lift an outcome at the phase's output to one at the given input unit. -/
  lift : UIn → Outcome COut → Outcome CIn

/-- The back-link of a phase named `name` that has none: every outcome becomes one with no slice
    and no claim, for lack of a back-link. -/
@[expose] def BackLink.empty {UIn CIn COut : Type} (name : String) : BackLink UIn CIn COut where
  name := name
  lift := fun _ _ => ⟨[], .unconfirmed (.noBackLink name)⟩

/-- The back-link of a phase that leaves the unit unchanged: the outcome passes through. -/
@[expose] def BackLink.id {U C : Type} (name : String) : BackLink U C C where
  name := name
  lift := fun _ o => o

/-- A back-link that lifts nothing at an empty unit. -/
@[expose] def BackLink.guardEmptyUnit {UIn CIn COut : Type} [LiftUnit UIn]
    (link : BackLink UIn CIn COut) : BackLink UIn CIn COut where
  name := link.name
  lift u o := if LiftUnit.isEmpty u then .empty else link.lift u o

/-- Use `fallback` where `primary` translates nothing of a non-empty chain. -/
@[expose] def BackLink.orElseIfEmpty {UIn CIn COut : Type}
    (primary fallback : BackLink UIn CIn COut) : BackLink UIn CIn COut where
  name := primary.name
  lift u o :=
    let r := primary.lift u o
    if r.chain.isEmpty && !o.chain.isEmpty then fallback.lift u o else r

/-- Use `fallback`'s outcome where `primary` claims nothing and `fallback` does; where neither
    does, `primary`'s outcome with `fallback`'s reason above `primary`'s
    (`UnconfirmedReason.above`). -/
@[expose] def BackLink.preferClaim {UIn CIn COut : Type}
    (primary fallback : BackLink UIn CIn COut) : BackLink UIn CIn COut where
  name := primary.name
  lift u o :=
    let r := primary.lift u o
    if r.claim.isNone then
      let r' := fallback.lift u o
      if r'.claim.isSome then r' else ⟨r.slices, .unconfirmed (r.reason.above r'.reason)⟩
    else r

/-- One step of reverse composition through a link whose two sides differ in kind (e.g.
    from statement outcomes to CFG outcomes); the empty outcome stays empty. -/
@[expose] def composeCross {UIn CIn COut : Type} (u : UIn) (o : Outcome COut)
    (link : BackLink UIn CIn COut) : Outcome CIn :=
  match o with | ⟨[], .unconfirmed r⟩ => ⟨[], .unconfirmed r⟩ | _ => link.lift u o

/-- One step of reverse composition through a link whose two sides have the same kind
    (`composeCross` at `CIn = COut`). -/
abbrev composeStep {U C : Type} (u : U) : Outcome C → BackLink U C C → Outcome C :=
  composeCross u

/-- Apply back-links in reverse forward order, each at its unit, keeping the empty outcome
    sticky. -/
@[expose] def composeBackLinks {U C : Type} (links : List (BackLink U C C)) (us : List U)
    (initial : Outcome C) : Outcome C :=
  (links.zip us).reverse.foldl (init := initial) fun outcome (link, u) => composeStep u outcome link

/-- Validity preservation of a link along the forward map `T`: whenever `T` maps `u` to
    `u'`, the link lifts every outcome valid for the output target `t` at `u'` to one valid for
    the input target `t'` at `u`.  The two sides may have different target types. -/
@[expose] def PreservesOf {UIn UOut CIn COut TgtIn TgtOut : Type}
    (TopIn : UIn → CIn → Prop) (WFIn : CIn → Prop) (V : CexValidity TgtIn CIn)
    (TopOut : UOut → COut → Prop) (WFOut : COut → Prop) (V' : CexValidity TgtOut COut)
    (t : TgtOut) (t' : TgtIn) (T : UIn → Option UOut) (link : BackLink UIn CIn COut) : Prop :=
  ∀ u u', T u = some u' →
    ∀ o, Valid TopOut WFOut V' t u' o → Valid TopIn WFIn V t' u (link.lift u o)

/-! ## Target-threading composition -/

/-- A back-link builder keyed on the target it explains, with the map from the target at the
    phase's output to the target at its input. -/
structure TargetedBackLink (U C Tgt : Type) where
  /-- The link that explains a given target at the phase's input. -/
  build : Tgt → BackLink U C C
  /-- The target at the phase's input of a target at its output. -/
  upstream : Tgt → Tgt := fun t => t

/-- The target at the input of the first of `links`, given the target `t` at the output of
    the last. -/
@[expose] def targetIn {U C Tgt : Type} : List (TargetedBackLink U C Tgt) → Tgt → Tgt
  | [], t => t
  | l :: ls, t => l.upstream (targetIn ls t)

/-- Reverse composition with target threading: each link is built at the target at its
    input and lifts at its own unit. -/
@[expose] def composeTargeted {U C Tgt : Type} :
    List (TargetedBackLink U C Tgt) → List U → Tgt → Outcome C → Outcome C
  | l :: ls, u :: us, t, initial =>
    composeStep u (composeTargeted ls us t initial) (l.build (targetIn (l :: ls) t))
  | _, _, _, initial => initial

/-! ## Replay-free back-links of exact phases -/

/-- **Simulation certificate of an exact phase**, which loses no behaviour.  `T` is the
    phase's forward map on units; `TopIn`/`TopOut`, `WFIn`/`WFOut` and `V`/`V'` are the top
    predicates, slice well-formedness and claim validity at its input/output.  `backCex` maps a
    whole output slice, configuration and oracle together, so the oracle may be mapped
    depending on the configuration. -/
structure SliceCert {UIn UOut CIn COut TgtIn TgtOut : Type}
    (TopIn : UIn → CIn → Prop) (WFIn : CIn → Prop) (V : CexValidity TgtIn CIn)
    (TopOut : UOut → COut → Prop) (WFOut : COut → Prop) (V' : CexValidity TgtOut COut)
    (T : UIn → Option UOut) where
  /-- Map an output slice into the input unit `u` (`none`: no counterpart); the flag says
      whether the slice heads the chain. -/
  backCex : UIn → Bool → COut → Option CIn
  /-- Map an output target to the input one. -/
  backTarget : TgtOut → TgtIn
  /-- Input fuel sufficient for an output claim fuel in the input unit `u`. -/
  backFuel : UIn → Nat → Nat
  /-- A slice at the top of the output unit maps to one at the top of the input unit. -/
  top_back : ∀ u u', T u = some u' → ∀ c' c, TopOut u' c' → backCex u true c' = some c →
    TopIn u c
  /-- A slice not at the top of the output unit maps to one not at the top of the input unit. -/
  nontop_back : ∀ u u', T u = some u' → ∀ c' c, ¬ TopOut u' c' → backCex u false c' = some c →
    ¬ TopIn u c
  /-- A well-formed slice maps to a well-formed one. -/
  wf_back : ∀ u u', T u = some u' → ∀ head c' c, WFOut c' → backCex u head c' = some c → WFIn c
  /-- A valid, well-formed output claim maps to a valid input claim. -/
  claim_back : ∀ u u', T u = some u' → ∀ t f head c' c, WFOut c' → V' t f c' →
    backCex u head c' = some c → V (backTarget t) (backFuel u f) c

namespace SliceCert

variable {UIn UOut CIn COut TgtIn TgtOut : Type}
  {TopIn : UIn → CIn → Prop} {WFIn : CIn → Prop} {V : CexValidity TgtIn CIn}
  {TopOut : UOut → COut → Prop} {WFOut : COut → Prop} {V' : CexValidity TgtOut COut}
  {T : UIn → Option UOut}

/-- Translate an output outcome into the input unit `u`, with no replay.  The head slice must
    have a counterpart (otherwise the outcome is empty); a later slice without one is
    dropped; the claim is translated with its fuel mapped by `backFuel`. -/
@[expose] def liftOutcome (cert : SliceCert TopIn WFIn V TopOut WFOut V' T) (u : UIn)
    (o : Outcome COut) : Outcome CIn :=
  match o.slices with
  | [] =>
    match o.claim with
    | .unconfirmed r => ⟨[], .unconfirmed r⟩
    | .confirmed c' f =>
      match cert.backCex u true c' with
      | none => .empty
      | some c => ⟨[], .confirmed c (cert.backFuel u f)⟩
  | h' :: rest =>
    match cert.backCex u true h' with
    | none => .empty
    | some h =>
      ⟨h :: rest.filterMap (cert.backCex u false),
       o.claim.bindSome fun c' f => (cert.backCex u false c').map fun c => (c, cert.backFuel u f)⟩

end SliceCert

/-- **The replay-free back-link of an exact phase.** -/
@[expose] def exactBackLink {UIn UOut CIn COut TgtIn TgtOut : Type}
    {TopIn : UIn → CIn → Prop} {WFIn : CIn → Prop} {V : CexValidity TgtIn CIn}
    {TopOut : UOut → COut → Prop} {WFOut : COut → Prop} {V' : CexValidity TgtOut COut}
    {T : UIn → Option UOut} (name : String) (cert : SliceCert TopIn WFIn V TopOut WFOut V' T) :
    BackLink UIn CIn COut where
  name := name
  lift := cert.liftOutcome


/-! ## Exact certificates with separate configuration and oracle maps -/

/-- **Simulation certificate of an exact phase**, for counterexamples of the form
    `CexOf Cfg E` (a start configuration and an oracle): the configuration and the oracle of a
    slice are mapped separately (`backCfg`, `backOracle`), and well-formedness is stated on
    configurations.  Both sides draw oracle values from the same `E`.  `toLift` turns it into a
    `CexLift.SliceCert`.  `T` is the phase's forward map on units. -/
structure CexCert {UIn UOut CfgIn CfgOut E Tgt : Type}
    (TopIn : UIn → CexOf CfgIn E → Prop) (WFIn : CfgIn → Prop)
    (V : CexValidity Tgt (CexOf CfgIn E))
    (TopOut : UOut → CexOf CfgOut E → Prop) (WFOut : CfgOut → Prop)
    (V' : CexValidity Tgt (CexOf CfgOut E)) (T : UIn → Option UOut) where
  /-- Map a downstream slice start back into the upstream unit `st` (`none`: no
      counterpart).  The flag says whether the slice heads the chain (the head starts at
      the top of the downstream unit; a later element need not). -/
  backCfg : UIn → Bool → CfgOut → Option CfgIn
  /-- Map a downstream oracle (of a slice starting at the given configuration) to the
      upstream one. -/
  backOracle : UIn → CfgOut → List E → List E
  /-- Map a downstream target to the upstream one (identity unless the phase renames). -/
  backTarget : Tgt → Tgt
  /-- Upstream fuel sufficient for a downstream claim fuel in the upstream unit `st`.  It
      sees the unit so a phase can bound the upstream run statically by the unit's size. -/
  backFuel : UIn → Nat → Nat
  /-- A slice that starts at the top of the downstream unit maps to one that starts at
      the top of the upstream unit. -/
  top_back : ∀ st st', T st = some st' → ∀ (c' : CexOf CfgOut E) c,
    TopOut st' c' → backCfg st true c'.cfg = some c →
    ∀ oracle, TopIn st ⟨c, oracle⟩
  /-- A slice that does not start at the top of the downstream unit maps to one that
      does not start at the top of the upstream unit. -/
  nontop_back : ∀ st st', T st = some st' → ∀ (c' : CexOf CfgOut E) c,
    ¬ TopOut st' c' → backCfg st false c'.cfg = some c →
    ∀ oracle, ¬ TopIn st ⟨c, oracle⟩
  /-- A well-formed downstream slice start maps to a well-formed upstream one. -/
  wf_back : ∀ st st', T st = some st' → ∀ (head : Bool) (c' : CfgOut) (c : CfgIn),
    WFOut c' → backCfg st head c' = some c → WFIn c
  /-- A valid, well-formed downstream claim, translated, is valid upstream. -/
  claim_back : ∀ st st', T st = some st' → ∀ (t : Tgt) (f : Nat) (head : Bool)
    (c' : CexOf CfgOut E) c, WFOut c'.cfg → V' t f c' → backCfg st head c'.cfg = some c →
    V (backTarget t) (backFuel st f) ⟨c, backOracle st c'.cfg c'.oracle⟩

namespace CexCert

variable {UIn UOut CfgIn CfgOut E Tgt : Type}
  {TopIn : UIn → CexOf CfgIn E → Prop} {WFIn : CfgIn → Prop}
  {V : CexValidity Tgt (CexOf CfgIn E)}
  {TopOut : UOut → CexOf CfgOut E → Prop} {WFOut : CfgOut → Prop}
  {V' : CexValidity Tgt (CexOf CfgOut E)} {T : UIn → Option UOut}

/-- Translate one downstream slice into the upstream unit `st`: its configuration by
    `backCfg`, its oracle by `backOracle`. -/
@[expose] def backCex (cert : CexCert TopIn WFIn V TopOut WFOut V' T) (st : UIn)
    (head : Bool) (c' : CexOf CfgOut E) : Option (CexOf CfgIn E) :=
  (cert.backCfg st head c'.cfg).map fun c => ⟨c, cert.backOracle st c'.cfg c'.oracle⟩

/-- A translated slice has a translated configuration and oracle. -/
private theorem backCex_eq_some {cert : CexCert TopIn WFIn V TopOut WFOut V' T} {st : UIn}
    {head : Bool} {c' : CexOf CfgOut E} {c : CexOf CfgIn E}
    (h : cert.backCex st head c' = some c) :
    ∃ cfg, cert.backCfg st head c'.cfg = some cfg ∧
      c = ⟨cfg, cert.backOracle st c'.cfg c'.oracle⟩ := by
  simp only [backCex, Option.map_eq_some_iff] at h
  obtain ⟨cfg, h, rfl⟩ := h
  exact ⟨cfg, h, rfl⟩

/-- The certificate as a `CexLift.SliceCert`, with the configuration and oracle maps combined
    into `backCex`. -/
@[expose] def toLift (cert : CexCert TopIn WFIn V TopOut WFOut V' T) :
    SliceCert TopIn (fun c => WFIn c.cfg) V TopOut (fun c => WFOut c.cfg) V' T where
  backCex := cert.backCex
  backTarget := cert.backTarget
  backFuel := cert.backFuel
  top_back st st' hT c' c htop hb := by
    obtain ⟨cfg, hcfg, rfl⟩ := backCex_eq_some hb
    exact cert.top_back st st' hT c' cfg htop hcfg _
  nontop_back st st' hT c' c hnt hb := by
    obtain ⟨cfg, hcfg, rfl⟩ := backCex_eq_some hb
    exact cert.nontop_back st st' hT c' cfg hnt hcfg _
  wf_back st st' hT head c' c hw hb := by
    obtain ⟨cfg, hcfg, rfl⟩ := backCex_eq_some hb
    exact cert.wf_back st st' hT head _ _ hw hcfg
  claim_back st st' hT t f head c' c hw hv hb := by
    obtain ⟨cfg, hcfg, rfl⟩ := backCex_eq_some hb
    exact cert.claim_back st st' hT t f head c' cfg hw hv hcfg

end CexCert

end -- public section

end Imperative.CexLift
