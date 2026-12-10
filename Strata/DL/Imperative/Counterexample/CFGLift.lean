/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.InterpreterCFG
public import Strata.DL.Imperative.Procedure
public import Strata.DL.Imperative.Counterexample.CexLift

/-! # Lifting counterexamples of CFGs

The lifting layer (`Imperative.CexLift`) at control-flow graphs, with the statement lane's names
(as in `Imperative.StmtLift`): the unit is a CFG (`DetCFG P CmdT`), a counterexample is a start
configuration of the CFG interpreter with the oracle of the nondeterministic values its run
takes (`CFGCex`), and it starts at the top of a CFG when it is about to fetch the CFG's entry
block (`isTopLevelAt`). Well-formedness and claim validity are parameters, as in the statement
lane. Write these names qualified (`CFGLift.BackLinkOutcome`); `Core.CFGLift` is the Core
instance.

Key definitions: `CFGCex`, `isTopLevelAt`, `BackLinkOutcome`, `BackLink`, `CexValidity`,
`ValidOutcomeWF`.
-/

namespace Imperative.CFGLift

public section

/-- A CFG with no blocks is the empty unit (nothing runs). -/
@[reducible] instance {P : PureExpr} {CmdT : Type} : CexLift.LiftUnit (DetCFG P CmdT) where
  empty := ⟨"", []⟩
  isEmpty g := g.blocks.isEmpty

/-- A counterexample of a CFG: the CFG interpreter's start configuration and the oracle of
    the nondeterministic values the run takes. -/
abbrev CFGCex (P : PureExpr) [InterpLang P] (CmdT : Type) :=
  CexOf (ICFGConfig String CmdT P) P.Expr

variable {P : PureExpr} [InterpLang P] {CmdT : Type}

/-- `c` starts at the top of the CFG `g`: it is about to fetch `g`'s entry block. -/
@[expose] def isTopLevelAt (g : DetCFG P CmdT) (c : CFGCex P CmdT) : Prop :=
  ∃ ρ, c.cfg = .atBlock g g.entry ρ

/-- An outcome of lifting a CFG counterexample. -/
abbrev BackLinkOutcome (P : PureExpr) [InterpLang P] (CmdT : Type) :=
  CexLift.Outcome (CFGCex P CmdT)

/-- A back-link between CFG units. -/
abbrev BackLink (P : PureExpr) [InterpLang P] (CmdIn CmdOut : Type) :=
  CexLift.BackLink (DetCFG P CmdIn) (CFGCex P CmdIn) (CFGCex P CmdOut)

/-- A claim-validity predicate for CFG counterexamples. -/
abbrev CexValidity (P : PureExpr) [InterpLang P] (CmdT : Type) (Tgt : Type) :=
  CexLift.CexValidity Tgt (CFGCex P CmdT)

/-- Validity of a CFG outcome for the target `t` at the CFG `g`: `CexLift.Valid` at
    `isTopLevelAt`, with well-formedness `WF` of the start configuration. -/
abbrev ValidOutcomeWF (WF : ICFGConfig String CmdT P → Prop) {Tgt : Type}
    (V : CexValidity P CmdT Tgt) (t : Tgt) (g : DetCFG P CmdT) (o : BackLinkOutcome P CmdT) :
    Prop :=
  CexLift.Valid isTopLevelAt (fun c => WF c.cfg) V t g o

end -- public section

end Imperative.CFGLift
