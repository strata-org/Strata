/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Counterexample.Run

open Imperative.StmtLift

/-! # Back-links: level-(a) counterexamples across program transformations

A *back-link* translates a level-(a) counterexample (a run of the program, `CexA`) of a
transformation's output into one of its input.  This module holds the generic machinery,
in the pure-expression bundle and command language: the `BackLink` a transformation's
inverse is, the composition of back-links along a pipeline (`composeBackLinks`, and
`composeTargeted` for phases that rewrite the target), and the replay-free back-link of an
exact phase built from a simulation certificate (`ExactCert`, `exactBackLink`).  `BackLink`
and the compositions are abbreviations of the `Imperative.CexLift` ones at statement lists;
`ExactCert` is `CexLift.CexCert` at statement units (separate configuration and oracle maps),
which builds a `CexLift.SliceCert` (`toLift`).

Key definitions: `StmtLift.BackLink` (with `guardEmptyUnit`, `orElseIfEmpty`, `preferClaim`),
`composeBackLinks`, `composeStep`, `TargetedBackLink`, `composeTargeted`, `ExactCert`,
`exactBackLink`.
-/

namespace Imperative

public section

universe u
variable {P : PureExpr.{u}} {CmdT : Type}

/-! ## Back-link procedures (specification and composition)

The generic machinery for chaining back-links: the `BackLink` specification a
transformation's inverse satisfies, and the generic `composeBackLinks` that
chains them.  A back-link maps the downstream `BackLinkOutcome` to its own.
This section uses only the counterexample structures of `Counterexample.Run`: it does not
run the replay (an individual back-link may), and the validation verdicts do not depend on
it.  It defines no transformation-specific back-link. -/

namespace StmtLift

/-- Counterexample back-link over statement units: maps the downstream node's outcome to this
    node's outcome.  It is only the lift; the forward pass it inverts, and the
    obligation that `lift` preserves outcome validity across that pass, are supplied
    where the forward transformation is known, not stored here. -/
abbrev BackLink (P : PureExpr) (CmdIn CmdOut : Type)
    [HasBool P] [DecidableEq P.Expr] [InterpLang P] :=
  CexLift.BackLink (List (Stmt P CmdIn)) (CexA P CmdIn) (CexA P CmdOut)

end StmtLift

/-- Apply back-links in reverse forward-execution order, threading the outcome.
    The empty chain is sticky: once composition reaches an outcome with no
    counterexample data to carry backward, it stays `BackLinkOutcome.empty` (a
    missing/dead-ending link cannot resurrect a witness for an earlier node).
    Composition does not inspect claims; whether a link claims its last slice by
    validation or by a one-time proof is internal to the link. -/
abbrev composeBackLinks [HasBool P] [DecidableEq P.Expr] [InterpLang P]
    (links : List (BackLink P CmdT CmdT))
    (sts : List (List (Stmt P CmdT)))
    (initial : BackLinkOutcome P CmdT) :
    BackLinkOutcome P CmdT :=
  CexLift.composeBackLinks links sts initial

namespace StmtLift

/-- A back-link that lifts nothing at an empty unit: at run time a phase whose input has
    no unit for the obligation (e.g. a procedure the phase synthesized) is lifted at `[]`,
    and translating a chain there would carry configurations of a unit that does not
    exist upstream. -/
abbrev BackLink.guardEmptyUnit [HasBool P] [DecidableEq P.Expr] [InterpLang P]
    {CmdIn CmdOut : Type} (link : BackLink P CmdIn CmdOut) : BackLink P CmdIn CmdOut :=
  CexLift.BackLink.guardEmptyUnit link

/-- Use `fallback` where `primary` translates nothing of a non-empty chain (e.g. an
    exact back-link whose checker rejects the unit). -/
abbrev BackLink.orElseIfEmpty [HasBool P] [DecidableEq P.Expr] [InterpLang P]
    {CmdIn CmdOut : Type} (primary fallback : BackLink P CmdIn CmdOut) :
    BackLink P CmdIn CmdOut :=
  CexLift.BackLink.orElseIfEmpty primary fallback

/-- Use `fallback`'s outcome where `primary` claims nothing and `fallback` does. -/
abbrev BackLink.preferClaim [HasBool P] [DecidableEq P.Expr] [InterpLang P]
    {CmdIn CmdOut : Type} (primary fallback : BackLink P CmdIn CmdOut) :
    BackLink P CmdIn CmdOut :=
  CexLift.BackLink.preferClaim primary fallback

end StmtLift

/-- The sticky per-link fold step used by `composeBackLinks`: thread the outcome
    through one back-link, keeping the empty outcome sticky. -/
abbrev composeStep [HasBool P] [DecidableEq P.Expr] [InterpLang P]
    (st : List (Stmt P CmdT)) :
    BackLinkOutcome P CmdT → BackLink P CmdT CmdT → BackLinkOutcome P CmdT :=
  CexLift.composeStep st

/-! ## Target-threading composition

A back-link lifts a counterexample for one *target* (the obligation being explained).
Most phases keep the target's identity, but a phase that synthesizes the obligation
(call elimination's precondition asserts, loop-invariant asserts) must rewrite it for
the phases upstream of it.  A `TargetedBackLink` pairs the deferred back-link builder
with that rewrite; the composition instantiates each link at the target *as rewritten
by the links downstream of it*.  The target type `Tgt` is a parameter, so a richer
target (e.g. a loop-VC id) reuses the same composition. -/

/-- A back-link builder keyed on the target it explains, with the map from the target
    at the phase's output to the target at its input (`id` for a phase that keeps
    obligation ids). -/
abbrev TargetedBackLink (P : PureExpr) (CmdT : Type) (Tgt : Type)
    [HasBool P] [DecidableEq P.Expr] [InterpLang P] :=
  CexLift.TargetedBackLink (List (Stmt P CmdT)) (CexA P CmdT) Tgt

/-- The target at the input of the first of `links` (forward order), given the target
    `t` at the output of the last: each link's `upstream` applied from the last link
    back to the first. -/
abbrev targetIn [HasBool P] [DecidableEq P.Expr] [InterpLang P] {Tgt : Type} :
    List (TargetedBackLink P CmdT Tgt) → Tgt → Tgt :=
  CexLift.targetIn

/-- Reverse composition with target threading: the first link (forward order) is
    applied last, at its own input unit, built at the target at its input
    (`targetIn`).  The empty outcome is sticky (`composeStep`). -/
abbrev composeTargeted [HasBool P] [DecidableEq P.Expr] [InterpLang P] {Tgt : Type} :
    List (TargetedBackLink P CmdT Tgt) → List (List (Stmt P CmdT)) → Tgt →
      BackLinkOutcome P CmdT → BackLinkOutcome P CmdT :=
  CexLift.composeTargeted

/-! ## Replay-free back-links of exact phases

An *exact* phase loses no behaviour: every downstream execution has an upstream counterpart.
Its back-link translates the incoming outcome (every slice and the claim, with its fuel) with
no replay, and the translated outcome is valid by one proof (`exactBackLink_preserves` in
`Strata.DL.Imperative.Counterexample.BackLinkProps`) from a per-phase *simulation
certificate* (`ExactCert`).  The definitions are generic over the language, the target type
`Tgt`, the claim-validity predicate of each side and the well-formedness `WF` of a slice
start; the only place a target is transformed is the certificate field `backTarget`. -/

/-- **Simulation certificate of an exact phase** over statement units: `CexLift.CexCert` at
    `CexA` and `isTopLevelAt`, with well-formedness `WF` of a slice start.  `T` is the phase's
    per-unit forward map; `V'`/`V` are the claim-validity predicates downstream/upstream. -/
abbrev ExactCert [InterpLang P] (WF : IConfig P CmdT → Prop)
    (T : List (Stmt P CmdT) → Option (List (Stmt P CmdT)))
    {Tgt : Type} (V' V : CexValidity P CmdT Tgt) :=
  CexLift.CexCert isTopLevelAt WF V isTopLevelAt WF V' T

namespace ExactCert

variable [InterpLang P] {WF : IConfig P CmdT → Prop}
  {T : List (Stmt P CmdT) → Option (List (Stmt P CmdT))} {Tgt : Type}
  {V' V : CexValidity P CmdT Tgt}

/-- Translate one downstream slice into the upstream unit `st`. -/
abbrev backCex (cert : ExactCert WF T V' V) (st : List (Stmt P CmdT))
    (head : Bool) (c' : CexA P CmdT) : Option (CexA P CmdT) :=
  CexLift.CexCert.backCex cert st head c'

/-- The certificate as a `CexLift.SliceCert` over statement units. -/
abbrev toLift (cert : ExactCert WF T V' V) :
    CexLift.SliceCert isTopLevelAt (fun c => WF c.cfg) V isTopLevelAt (fun c => WF c.cfg) V' T :=
  CexLift.CexCert.toLift cert

/-- Translate a downstream outcome into the upstream unit `st`, with no replay
    (`CexLift.SliceCert.liftOutcome` of `toLift`). -/
abbrev liftOutcome (cert : ExactCert WF T V' V) (st : List (Stmt P CmdT))
    (o : BackLinkOutcome P CmdT) : BackLinkOutcome P CmdT :=
  cert.toLift.liftOutcome st o

end ExactCert

/-- **The replay-free back-link of an exact phase.** -/
abbrev exactBackLink [HasBool P] [DecidableEq P.Expr] [InterpLang P]
    {WF : IConfig P CmdT → Prop} {T : List (Stmt P CmdT) → Option (List (Stmt P CmdT))}
    {Tgt : Type} {V' V : CexValidity P CmdT Tgt} (name : String) (cert : ExactCert WF T V' V) :
    BackLink P CmdT CmdT :=
  CexLift.exactBackLink name cert.toLift

end -- public section

end Imperative
