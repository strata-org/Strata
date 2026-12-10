/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Counterexample.BackLink
public import Strata.DL.Imperative.Counterexample.RunProps
public import Strata.DL.Imperative.Counterexample.CexLiftProps
import all Strata.DL.Imperative.Counterexample.Run
import all Strata.DL.Imperative.Counterexample.BackLink

open Imperative.StmtLift

/-! # Properties of back-links and their composition

Key theorems:
- `composeBackLinks_cons_eq`: prepending a link composes it as the outermost `composeStep`.
- `composeTargeted_id`: with identity target maps, target-threading composition is
  `composeBackLinks`.
- `exactBackLink_preserves`: the replay-free back-link of an exact phase maps valid outcomes
  to valid outcomes.
-/

namespace Imperative

public section

/-- Prepending a link (in forward order) to a back-link chain composes it as the
    outermost `composeStep`, applied after the rest of the chain. -/
theorem composeBackLinks_cons_eq [HasBool P] [DecidableEq P.Expr] [InterpLang P]
    (link : BackLink P CmdT CmdT) (links : List (BackLink P CmdT CmdT))
    (st : List (Stmt P CmdT)) (sts : List (List (Stmt P CmdT)))
    (initial : BackLinkOutcome P CmdT) :
    composeBackLinks (link :: links) (st :: sts) initial
      = composeStep st (composeBackLinks links sts initial) link :=
  CexLift.composeBackLinks_cons_eq link links st sts initial

/-- With identity target maps, target-threading composition is `composeBackLinks`. -/
theorem composeTargeted_id [HasBool P] [DecidableEq P.Expr] [InterpLang P] {Tgt : Type}
    (build : List (Tgt → BackLink P CmdT CmdT)) (sts : List (List (Stmt P CmdT)))
    (t : Tgt) (initial : BackLinkOutcome P CmdT) (hlen : build.length = sts.length) :
    composeTargeted (build.map fun b => { build := b, upstream := id }) sts t initial
      = composeBackLinks (build.map fun b => b t) sts initial :=
  CexLift.composeTargeted_id build sts t initial hlen

/-! ## Replay-free back-links of exact phases -/

/-- **Once-and-for-all validity of the replay-free back-link.**  A valid downstream
    outcome for target `t` translates to a valid upstream outcome for
    `cert.backTarget t`. -/
theorem exactBackLink_preserves {P : PureExpr} [HasBool P] [DecidableEq P.Expr] [InterpLang P]
    {CmdT : Type} {WF : IConfig P CmdT → Prop}
    {T : List (Stmt P CmdT) → Option (List (Stmt P CmdT))}
    {Tgt : Type} {V' V : CexValidity P CmdT Tgt} (name : String) (cert : ExactCert WF T V' V) :
    ∀ st st', T st = some st' → ∀ (t : Tgt) (o : BackLinkOutcome P CmdT),
      ValidOutcomeWF WF V' t st' o →
      ValidOutcomeWF WF V (cert.backTarget t) st ((exactBackLink name cert).lift st o) :=
  fun st st' hT t o h => CexLift.exactBackLink_preserves name cert.toLift t st st' hT o h

end -- public section

end Imperative
