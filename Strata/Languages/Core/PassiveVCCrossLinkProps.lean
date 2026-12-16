/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PassiveVCCrossLink
public import Strata.Languages.Core.CFGSymExecLinkProps
import all Strata.Languages.Core.PassiveVCCrossLink
import all Strata.Languages.Core.CFGSymExecLink
import Strata.DL.Imperative.Counterexample.CexLiftProps

/-! # The passive VC phase's cross back-link is valid

Like symbolic execution's (`CFGSymExecLink.crossLink_preserves`), the passive VC phase's cross
back-link (`PassiveVC.crossLink`) re-decides the run it reads at the CFG it is given
(`CFGSymExecLink.crossRerun`), so what it returns is valid whatever run the model gives: it reads
of the incoming outcome only that its head's environment is well-formed.

Key theorem: `crossLink_preserves`. -/

namespace Core.PassiveVC

open Imperative
open Imperative.StmtLift hiding CexValidity
open Core.StmtLift
open Core.CFGSourceReplay (CFGTarget)

public section

/-- The environment of the head of a well-formed outcome is well-formed. -/
private theorem headEnv?_wf {o : BackLinkOutcome Expression Command} {env : IEnv Expression}
    (hwf : ∀ x ∈ o.chain, CexWF x) (h : CFGSymExecLink.headEnv? o = some env) : EnvWF env := by
  unfold CFGSymExecLink.headEnv? at h
  cases hh : o.chain.head? with
  | none => simp [hh] at h
  | some x =>
    simp only [hh, Option.map_some, Option.some.injEq] at h
    subst h
    exact headEnv_wf hwf hh

/-- **The passive VC phase's cross back-link is valid** at every unit pair `(g, b)`, for every
    check kind `isCover`, target `tS` and procedure name `nS` at the phase's output: it lifts a
    statement outcome valid for `tS` at `b` to a CFG outcome valid at `g` for the CFG target it
    maps `tS` to. -/
theorem crossLink_preserves [LiftWorkBudget] (name : String)
    (inputId : AssertId Expression → AssertId Expression) (ctx : CrossCtx) (isCover : Bool)
    (π : String → Option Procedure) (tS : Target) (nS : Option String) (g : DetCFG)
    (b : List Statement) :
    CexLift.CrossPreservesAt Imperative.CFGLift.isTopLevelAt CFGLift.CexWF
      (CFGTarget.validity π) isTopLevelAt CexWF (genuineFeasibleT π) π
      (crossLink name inputId ctx isCover) tS nS g b := by
  intro u _ _ o ⟨_, _, hwf⟩
  simp only [crossLink]
  generalize CFGSymExecLink.crossTarget inputId isCover tS = tC
  split
  next env r w hh =>
    obtain ⟨env', hh', hr⟩ := Option.bind_eq_some_iff.1 hh
    obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 hr
    cases he
    exact CFGSymExecLink.crossRerun_valid π (headEnv?_wf hwf hh') u _ w r
  next => exact CexLift.valid_empty _ _

end -- public section

end Core.PassiveVC
