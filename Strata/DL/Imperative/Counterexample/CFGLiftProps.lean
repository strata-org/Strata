/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Counterexample.CFGLift
public import Strata.DL.Imperative.Counterexample.PipelineProps

/-! # Properties of lifting CFG counterexamples

Key theorems: `isTopLevelAt_atBlock` (the configuration fetching the entry block is at the
top), `idLink_preserves` (the pass-through link preserves CFG validity).
-/

namespace Imperative.CFGLift

public section

variable {P : PureExpr} [InterpLang P] {CmdT : Type}

/-- The configuration about to fetch the entry block of `g` starts at the top of `g`. -/
theorem isTopLevelAt_atBlock (g : DetCFG P CmdT) (ρ : IEnv P) (oracle : List P.Expr) :
    isTopLevelAt g ⟨.atBlock g g.entry ρ, oracle⟩ :=
  ⟨ρ, rfl⟩

/-- A phase that keeps the CFG passes CFG outcomes through: the pass-through link
    preserves CFG validity, for every well-formedness `WF` and claim validity `V`, at every
    pair of equal units. -/
theorem idLink_preserves [DecidableEq (DetCFG P CmdT)] (WF : CFGCex P CmdT → Prop) {Tgt : Type}
    (V : CexValidity P CmdT Tgt) (t : Tgt) (name : String) (g : DetCFG P CmdT) :
    CexLift.PreservesOf isTopLevelAt WF V isTopLevelAt WF V t t (CexLift.unitStep g g)
      (CexLift.BackLink.id name) :=
  CexLift.BackLink.id_preserves name t t _
    (fun _ _ h => (CexLift.unitStep_eq_some h).1 ▸ (CexLift.unitStep_eq_some h).2)
    (fun _ _ h => h)

end -- public section

end Imperative.CFGLift
