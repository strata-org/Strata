/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.RuntimeCompositionProof
public import Strata.Languages.Core.Counterexample.BackLinkExact
public import Strata.DL.Imperative.Counterexample.PipelineProps

open Imperative.StmtLift hiding CexValidity
open Core.StmtLift

/-! # Per-level units of the runtime pipeline, and the forward chain they form

`composeRuntimeBackLinks_sound` takes a forward chain (`ForwardChainT`) of the links'
targeted readings whose per-link input units are the units the runtime fold lifts at
(`runtimeUnits`).  Phases transform programs, not units, so this file builds that chain
from the units themselves: level `i`'s forward map is the graph `unitStep uᵢ uᵢ₊₁` of the
pair (its input unit, the next level's input unit — the final unit after the last
level).  Chaining then holds by construction (`levelChain`), and what remains per level is
the link's validity at that one pair (`LinkPreservesAt`, collected over the levels by
`LevelsOK`).

Key definitions: `Program.bodyOf`, `Program.unitBodyOf` (the body and the unit of a named
procedure), `unitStep`, `LinkPreservesAt`, `LevelsOK`, `levelChain`, their counterparts for
the target each level lifts (`LinkPreservesAtT`, `LevelsOKT`), and `PhaseRecord` (one
executed phase with its input and output programs) with `PhaseRecord.link`,
`PhaseRecord.cfgCarriers`, `PhaseRecord.Chained` and `PhaseRecord.KeepsDeclCheck`. -/

namespace Core

open Imperative

public section

/-! ## Units of a program -/

/-- The structured body of the procedure named `n` in `p` (the first such procedure);
    `[]` when there is none or its body is a CFG. -/
@[expose] def Program.bodyOf (p : Program) (n : String) : List Statement :=
  (p.decls.findSome? (Decl.bodyNamed n)).getD []

/-- The unit of the procedure named `n` in `p` (the first such procedure): its
    contract-wrapped body (`Decl.unitNamed`); `[]` when there is none or its body is a
    CFG. -/
@[expose] def Program.unitBodyOf (p : Program) (n : String) : List Statement :=
  (p.decls.findSome? (Decl.unitNamed n)).getD []

/-! ## Per-level forward maps -/

/-- The forward map sending exactly the unit `a` to the unit `b`. -/
abbrev unitStep (a b : List Statement) : List Statement → Option (List Statement) :=
  CexLift.unitStep a b

/-- The forward map `unitStep a b` sends `a` to `b`. -/
theorem unitStep_self (a b : List Statement) : unitStep a b a = some b :=
  CexLift.unitStep_self a b

/-- A runtime link is valid at the unit pair `(a, b)`: read as a targeted link at any
    procedure name, it preserves validity along the forward map `unitStep a b`. -/
abbrev LinkPreservesAt (π : String → Option Procedure) (link : RuntimeBackLink)
    (a b : List Statement) : Prop :=
  CexLift.LinkPreservesAt isTopLevelAt CexWF (genuineFeasibleT π) π link a b

/-! ## The chain of levels -/

/-- Every level's link is valid at its unit pair: `units` are the links' input units in
    forward order, `last` the unit after the last level. -/
abbrev LevelsOK (π : String → Option Procedure) (last : List Statement)
    (links : List RuntimeBackLink) (units : List (List Statement)) : Prop :=
  CexLift.LevelsOK isTopLevelAt CexWF (genuineFeasibleT π) π last links units

/-- The per-level forward maps: level `i` maps its unit to the next level's. -/
abbrev levelMaps (last : List Statement) (units : List (List Statement)) :
    List (List Statement → Option (List Statement)) :=
  CexLift.levelMaps last units

/-- The forward chain of the links' targeted readings (`runtimeTargeted` from `target` and
    `procName0`) through `units`. -/
abbrev levelChain (π : String → Option Procedure) (last : List Statement)
    (target : Target) (procName0 : Option String)
    (links : List RuntimeBackLink) (units : List (List Statement))
    (h : LevelsOK π last links units) :
    ForwardChainT π (runtimeTargeted π target procName0 links) (levelMaps last units)
      (units.headD last) last :=
  CexLift.levelChain isTopLevelAt CexWF (genuineFeasibleT π) π last target procName0 links units h

/-! ## Per-level validity for the target each level lifts -/

/-- A runtime link is valid at the unit pair `(a, b)` for the target `t` and the procedure
    name `procName` at its output: the link built at `t`'s upstream id lifts an outcome
    valid for `t` at `b` to one valid for that upstream id at `a`. -/
abbrev LinkPreservesAtT (π : String → Option Procedure) (link : RuntimeBackLink)
    (t : Target) (procName : Option String) (a b : List Statement) : Prop :=
  CexLift.LinkPreservesAtT isTopLevelAt CexWF (genuineFeasibleT π) π link t procName a b

/-- Every level's link is valid at its unit pair for the target the runtime fold lifts it
    for: the level's input unit as the fold computes it (`runtimeUnits`), the next level's
    input unit (`last` after the last level), and the target and procedure name the fold
    holds at the level's output (`runtimeState` of the levels below). -/
abbrev LevelsOKT (π : String → Option Procedure) (last : List Statement)
    (target : Target) (procName0 : Option String) (links : List RuntimeBackLink) : Prop :=
  CexLift.LevelsOKT isTopLevelAt CexWF (genuineFeasibleT π) π last target procName0 links

/-! ## Links recorded from a run of the phases -/

/-- One executed phase with the programs it was run on and produced. -/
structure PhaseRecord where
  phase : PipelinePhase
  input : Program
  output : Program

/-- The runtime carrier `runTransformsWithBackLinks` records for one executed phase. -/
@[expose] def PhaseRecord.link (r : PhaseRecord) : RuntimeBackLink :=
  (r.phase.buildBackLink r.input r.output).withPrograms r.input r.output

/-- The carriers for CFG bodies the recording run records for one executed phase
    (`PipelinePhase.cfgCarriers`). -/
@[expose] def PhaseRecord.cfgCarriers (r : PhaseRecord) : CFGCarriers :=
  r.phase.cfgCarriers r.input r.output

/-- Consecutive records chain: each phase ran on the previous phase's output. -/
@[expose] def PhaseRecord.Chained : List PhaseRecord → Prop
  | [] => True
  | [_] => True
  | r :: r' :: rs => r.output = r'.input ∧ PhaseRecord.Chained (r' :: rs)

/-- The next recorded phase is linked and keeps a declaration-check target. -/
@[expose] def PhaseRecord.KeepsDeclCheck (next : PhaseRecord) : Prop :=
  ∃ build sourceUnit up, next.phase.buildBackLink next.input next.output =
    .linked build sourceUnit up ∧ ∀ id n, up (.declCheck id) n = .declCheck id

end -- public section

end Core
