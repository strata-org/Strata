/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
public import Strata.Languages.Core.Counterexample.BackLinkPhases
public import Strata.Languages.Core.Counterexample.BackLinkTarget
import Strata.Languages.Core.Counterexample.BackLinkTargetProps
public import Strata.DL.Imperative.Counterexample.PipelineProps
import all Strata.Languages.Core.PipelinePhase
import all Strata.DL.Imperative.Counterexample.Run
import all Strata.DL.Imperative.Counterexample.BackLink
import all Strata.DL.Imperative.Counterexample.RunProps
import all Strata.DL.Imperative.Counterexample.BackLinkProps
import all Strata.Languages.Core.Counterexample.BackLinkPhases
import all Strata.Languages.Core.Counterexample.BackLinkTarget
import Strata.DL.Imperative.Counterexample.Tactics

open Imperative.StmtLift hiding CexValidity
open Core.StmtLift

/-! # The runtime back-link composition is the proved composition

The runtime fold `composeRuntimeBackLinks` coincides with
`Imperative.composeTargeted`, once each runtime link is read as a `TargetedBackLink`
(`RuntimeBackLink.toTargeted`, with `.unavailable` read as the link lifting every outcome
to the empty one, each link's target map applied at the procedure name the runtime fold
holds at its output: `runtimeTargeted`) and the units are those the runtime fold threads
(`runtimeUnits`).

Key definitions: `StmtLift.RuntimeBackLink.toTargeted`, `runtimeState`, `runtimeTargeted`,
`runtimeUnits`.

Key theorems: `composeRuntimeBackLinks_eq_composeTargeted`, `composeRuntimeBackLinks_sound`.

The results are not in `PipelinePhaseProps.lean`: they relate `composeRuntimeBackLinks` to the
composition of back-links of `BackLinkPhases` and `BackLinkTarget`, which
`PipelinePhase.lean` and `PipelinePhaseProps.lean` do not import, and this module defines the
readings (`RuntimeBackLink.toTargeted`, `runtimeTargeted`, `runtimeUnits`) they are stated
with. -/

namespace Core

open Imperative

public section

/-- The back-link lifting every outcome to the empty outcome: the reading of a
    `RuntimeBackLink.unavailable` phase. -/
abbrev emptyBackLink (name : String) : BackLink Expression Command Command :=
  CexLift.BackLink.empty name

/-- A runtime link as a targeted back-link at the procedure table `π`, its builder and
    target map applied at `procName` (the name of the obligation's procedure at the link's
    output). -/
abbrev StmtLift.RuntimeBackLink.toTargeted (π : String → Option Procedure)
    (procName : Option String) (l : RuntimeBackLink) : TargetedBackLink Expression Command Target :=
  CexLift.RuntimeLink.toTargeted π procName l

/-- The target id and procedure name the runtime fold holds when it reaches the link
    just upstream of `links` (forward order), starting from `(target, procName0)` after
    the last link (`procName0`: the procedure the producer's unit belongs to, if known).
    A `linked` phase passes the name up unchanged when its unit is not empty, and no name
    when it is; a `linkedRenaming` phase passes up the name its `rename` gives. -/
abbrev runtimeState (target : Target) (procName0 : Option String := none)
    (links : List RuntimeBackLink) : Target × Option String :=
  CexLift.runtimeState target procName0 links

/-- The targeted readings of `links` (forward order), each at the procedure name the runtime
    fold holds at the link's output (the second component of `runtimeState`). -/
abbrev runtimeTargeted (π : String → Option Procedure) (target : Target)
    (procName0 : Option String := none) (links : List RuntimeBackLink) :
    List (TargetedBackLink Expression Command Target) :=
  CexLift.runtimeTargeted π target procName0 links

/-- The unit each runtime link lifts at (forward order): a linked phase's
    `sourceUnit` at the state threaded from downstream; `[]` for an unavailable one. -/
abbrev runtimeUnits (target : Target) (procName0 : Option String := none)
    (links : List RuntimeBackLink) : List (List (Stmt Expression Command)) :=
  CexLift.runtimeUnits target procName0 links

/-- Rewriting `target` along the targeted readings of `links` (`targetIn` over
    `runtimeTargeted`: each link's `upstream` map, from the last link to the first) gives
    the target the runtime fold holds after all of `links` (the first component of
    `runtimeState`). -/
theorem targetIn_toTargeted (π : String → Option Procedure) (target : Target)
    (procName0 : Option String)
    (links : List RuntimeBackLink) :
    targetIn (runtimeTargeted π target procName0 links) target
      = (runtimeState target procName0 links).1 :=
  CexLift.targetIn_toTargeted π target procName0 links

/-- The runtime fold `composeRuntimeBackLinks` equals `composeTargeted` over the links'
    targeted readings (`runtimeTargeted`) at the units the runtime fold lifts at
    (`runtimeUnits`). -/
theorem composeRuntimeBackLinks_eq_composeTargeted (target : Target)
    (π : String → Option Procedure) (links : List RuntimeBackLink)
    (initial : BackLinkOutcome Expression Command) (procName0 : Option String := none) :
    composeRuntimeBackLinks target π links initial procName0
      = composeTargeted (runtimeTargeted π target procName0 links)
          (runtimeUnits target procName0 links) target initial :=
  CexLift.composeRuntime_eq_composeTargeted target π links initial procName0

/-- The reading of an unavailable phase (lifting every outcome to the empty outcome) is
    per-level preserving along any forward map `T` (`TargetedBackLinkPreserves`: for every
    target, an outcome valid at the output unit lifts to one valid at the input unit). -/
theorem toTargeted_unavailable_preserves (π : String → Option Procedure) (phase : String)
    (T : List (Stmt Expression Command) → Option (List (Stmt Expression Command)))
    (procName : Option String) :
    TargetedBackLinkPreserves π T ((RuntimeBackLink.unavailable phase).toTargeted π procName) :=
  CexLift.toTargeted_unavailable_preserves π phase T procName

/-- Let `links` be the pipeline's runtime links (forward order).  Phases transform
    programs, not units, so the per-level units are hypotheses: `hchain` is a forward chain
    of the links' targeted readings, from the global-source unit `st` to the final unit
    `st'`, whose per-link input units are the units the runtime fold lifts at (`hunits`);
    each link's per-level preservation fact is carried by `hchain`.  Then, whenever the
    producer outcome is valid for `target` at `st'`, the runtime outcome is valid at `st`
    for the target as rewritten along the pipeline. -/
theorem composeRuntimeBackLinks_sound (π : String → Option Procedure)
    (links : List RuntimeBackLink)
    (Ts : List (List (Stmt Expression Command) → Option (List (Stmt Expression Command))))
    (st st' : List (Stmt Expression Command)) (target : Target) (procName0 : Option String)
    (hchain : ForwardChainT π (runtimeTargeted π target procName0 links) Ts st st')
    (hunits : hchain.inputUnits = runtimeUnits target procName0 links)
    (producer : BackLinkOutcome Expression Command)
    (hproducer : ValidOutcomeOf (genuineFeasibleT π) target st' producer) :
    ValidOutcomeOf (genuineFeasibleT π) (runtimeState target procName0 links).1 st
      (composeRuntimeBackLinks target π links producer procName0) :=
  CexLift.composeRuntime_sound π links Ts st st' target procName0 hchain hunits producer hproducer

end -- public section

end Core
