/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.CFGSymExecLink
public import Strata.Languages.Core.CFGSourceReplayProps
public import Strata.Languages.Core.Counterexample.BackLinkPhasesProps
import all Strata.Languages.Core.CFGSymExecLink
import all Strata.Languages.Core.CFGSourceReplay
import all Strata.Languages.Core.CFGSourceReplayProps
import all Strata.Languages.Core.ConfigWF
import Strata.DL.Imperative.InterpreterConfigProps
import Strata.DL.Imperative.Counterexample.CexLiftProps

/-! # The cross back-link at symbolic execution is valid

The cross back-link (`CFGSymExecLink.crossLink`) re-decides the model it reads at the CFG it is
given, so what it returns is valid whatever it is given: a claim is valid for its target and
starts at the top of the CFG; an unconfirmed slice starts there too; each starts with an empty
store and the factory of the environment the link reads at the incoming head (`headEnv`), which
is well-formed when the incoming outcome is and `headEnv` keeps the head's factory (`hfac`).

Key theorems:
* `decideOutcome_valid`: at a well-formed factory, a rerun at a CFG gives a valid CFG outcome;
* `crossRerun_valid`: at an environment with a well-formed factory, `crossRerun` gives a valid
  CFG outcome;
* `crossLink_preserves`: the cross back-link is valid at every unit pair, for every check kind,
  target and procedure name (`CexLift.CrossPreservesAt`), when `headEnv` keeps the head's
  factory. -/

namespace Core.CFGSymExecLink

open Imperative
open Imperative.StmtLift hiding CexValidity
open Core.StmtLift
open Core.CFGSourceReplay (CFGTarget decideAtW_valid decideAtW_start startEnv)

public section

/-- The environment a run of `decideAtW` starts in is well-formed when its factory is. -/
private theorem startEnv_wf {F : Lambda.Factory CoreLParams} (hF : FactoryOK F) :
    EnvWF (startEnv F) :=
  ⟨hF, fun x v hx => by simp [startEnv, IStore.get_ofStore] at hx⟩

/-- The factory of the environment `headEnv?` reads off a statement outcome's head is
    well-formed when every slice is and `headEnv` keeps the head's factory. -/
theorem headEnv?_factoryOK {o : BackLinkOutcome Expression Command}
    {headEnv : CexA Expression Command → IEnv Expression}
    (hfac : ∀ h, (headEnv h).factory = h.cfg.getEnv.factory) {env : IEnv Expression}
    (hwf : ∀ x ∈ o.chain, CexWF x) (h : headEnv? o headEnv = some env) :
    FactoryOK env.factory := by
  unfold headEnv? at h
  cases hh : o.chain.head? with
  | none => simp [hh] at h
  | some x =>
    simp only [hh, Option.map_some, Option.some.injEq] at h
    subst h
    rw [hfac]
    exact (headEnv_wf hwf hh).1

/-- **`decideOutcome` gives a valid CFG outcome** for its target at the CFG it is given, when
    the factory it decides at is well-formed (`FactoryOK`): a claim is valid and starts at the
    top of the CFG (`decideAtW_valid`), an unconfirmed slice starts there (`topCex`), and both
    start with an empty store and that factory. -/
theorem decideOutcome_valid [LiftWorkBudget] (π : String → Option Procedure)
    {F : Lambda.Factory CoreLParams}
    (hF : FactoryOK F) (g : DetCFG) (target : CFGTarget) (oracle : List Expression.Expr) :
    CFGLift.ValidOutcomeOf (CFGTarget.validity π) target g
      (decideOutcome π F g target oracle) := by
  have hstart : EnvWF (startEnv F) := startEnv_wf hF
  unfold decideOutcome rerunOutcome
  dsimp only
  split
  next cf hd =>
    obtain ⟨c, f⟩ := cf
    obtain ⟨hv, htop⟩ := decideAtW_valid hd
    have hc := decideAtW_start hd
    refine ⟨?_, ?_, ?_⟩
    · intro h hh
      simp only [CexLift.Outcome.chain, List.nil_append, CexLift.Claim.get?_confirmed,
        Option.toList_some, List.map_cons,
        List.map_nil, List.head?_cons, Option.some.injEq] at hh
      exact hh ▸ htop
    · intro c' f' hcf
      simp only [CexLift.Claim.confirmed.injEq] at hcf
      obtain ⟨rfl, rfl⟩ := hcf
      exact ⟨⟨hv, F, by rw [hc]; rfl⟩, fun h => absurd rfl h⟩
    · intro x hx
      simp only [CexLift.Outcome.chain, List.nil_append, CexLift.Claim.get?_confirmed,
        Option.toList_some, List.map_cons,
        List.map_nil, List.mem_singleton] at hx
      subst hx
      rw [CFGLift.CexWF, hc]
      exact hstart
  next =>
    refine ⟨?_, ?_, ?_⟩
    · intro h hh
      simp only [CexLift.Outcome.chain, CexLift.Claim.get?_unconfirmed,
        Option.toList_none, List.map_nil, List.append_nil,
        List.head?_cons, Option.some.injEq] at hh
      exact hh ▸ ⟨_, rfl⟩
    · intro c f hcf
      cases hcf
    · intro x hx
      simp only [CexLift.Outcome.chain, CexLift.Claim.get?_unconfirmed,
        Option.toList_none, List.map_nil, List.append_nil,
        List.mem_singleton] at hx
      subst hx
      exact hstart

/-- **`crossRerun` gives a valid CFG outcome** for its target at the CFG it is given, when the
    factory of the environment it reads is well-formed (`FactoryOK`): its outcome is
    `decideOutcome`'s (`decideOutcome_valid`). -/
theorem crossRerun_valid (π : String → Option Procedure) {env : IEnv Expression}
    (hF : FactoryOK env.factory) (g : DetCFG) (target : CFGTarget) (w : Nat)
    (r : Procedure × Bool × List Expression.Expr) :
    CFGLift.ValidOutcomeOf (CFGTarget.validity π) target g (crossRerun π g target env w r).1 :=
  @decideOutcome_valid ⟨w⟩ π _ hF g target r.2.2

/-- **The cross back-link at symbolic execution is valid** at every unit pair `(g, b)`, for
    every check kind `isCover`, target `tS` and procedure name `nS` at the explorer's output:
    it lifts a statement outcome valid for `tS` at `b` (`isTopLevelAt`, `CexWF`,
    `genuineFeasibleT π`) to a CFG outcome valid at `g` for the CFG target it maps `tS` to
    (`isTopLevelAt` of the CFG, `CFGLift.CexWF`, `CFGTarget.validity π`), when the environment
    it reads at the head (`headEnv`) keeps the head's factory. It re-decides what it returns, so
    it reads of the incoming outcome only that its head's factory is well-formed. -/
theorem crossLink_preserves [LiftWorkBudget] (name : String)
    (inputId : AssertId Expression → AssertId Expression) (holders : Thunk Holders)
    (runs : Thunk Runs) (headEnv : CexA Expression Command → IEnv Expression)
    (hfac : ∀ h, (headEnv h).factory = h.cfg.getEnv.factory) (isCover : Bool)
    (π : String → Option Procedure) (tS : Target) (nS : Option String) (g : DetCFG)
    (b : List Statement) :
    CexLift.CrossPreservesAt Imperative.CFGLift.isTopLevelAt CFGLift.CexWF
      (CFGTarget.validity π) isTopLevelAt CexWF (genuineFeasibleT π) π
      (crossLink name inputId holders runs headEnv isCover) tS nS g b := by
  intro u _ _ o ⟨_, _, hwf⟩
  simp only [crossLink]
  generalize crossTarget inputId isCover tS = tC
  split
  next env r w hh =>
    obtain ⟨env', hh', hr⟩ := Option.bind_eq_some_iff.1 hh
    obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 hr
    cases he
    exact crossRerun_valid π (headEnv?_factoryOK hfac hwf hh') u _ w r
  next => exact CexLift.valid_empty _ _

end -- public section

end Core.CFGSymExecLink
