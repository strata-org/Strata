/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Counterexample.CFGLift
public import Strata.DL.Imperative.Counterexample.Pipeline
public import Strata.Languages.Core.ConfigWF

/-! # Lifting counterexamples of Core CFG procedures

`Imperative.CFGLift` at Core's expressions and commands, with the Core statement lane's names
(as in `Core.StmtLift`): well-formedness of a start configuration is `EnvWF` of its environment
(`CexWF`), and a runtime carrier is built at the procedure table (`RuntimeBackLink`). Write
these names qualified (`CFGLift.ValidOutcomeOf`).

Key definitions: `CFGCex`, `CexWF`, `CexValidity`, `ValidOutcomeOf`, `BackLinkPreservesOf`,
`RuntimeBackLink`.
-/

namespace Core.CFGLift

open Imperative

public section

/-- A counterexample of a Core CFG procedure. -/
abbrev CFGCex := Imperative.CFGLift.CFGCex Expression Command

/-- Well-formedness of a CFG counterexample's start configuration: its environment is
    well-formed (`EnvWF`). -/
@[expose] def CexWF (c : CFGCex) : Prop :=
  EnvWF c.cfg.env

/-- A claim-validity predicate for Core CFG counterexamples. -/
abbrev CexValidity (Tgt : Type) := Imperative.CFGLift.CexValidity Expression Command Tgt

/-- Validity of a Core CFG outcome for the target `t` at the CFG `g`. -/
abbrev ValidOutcomeOf {Tgt : Type} (V : CexValidity Tgt) (t : Tgt) (g : DetCFG)
    (o : Imperative.CFGLift.BackLinkOutcome Expression Command) : Prop :=
  CexLift.Valid Imperative.CFGLift.isTopLevelAt CexWF V t g o

/-- Validity preservation of a CFG back-link along the forward map `T`. -/
abbrev BackLinkPreservesOf {Tgt : Type} (V : CexValidity Tgt) (t t' : Tgt)
    (T : DetCFG → Option DetCFG) (link : Imperative.CFGLift.BackLink Expression Command Command) :
    Prop :=
  CexLift.PreservesOf Imperative.CFGLift.isTopLevelAt CexWF V Imperative.CFGLift.isTopLevelAt CexWF
    V t t' T link

/-- The runtime carrier of a phase's CFG back-link, built at the procedure table. -/
abbrev RuntimeBackLink (Tgt : Type) :=
  CexLift.RuntimeLink (String → Option Procedure) DetCFG CFGCex Tgt

end -- public section

end Core.CFGLift
