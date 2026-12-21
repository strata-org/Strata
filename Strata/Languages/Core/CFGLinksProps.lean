/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.CFGLinks
public import Strata.Languages.Core.CFGSymExecLinkProps
import all Strata.Languages.Core.CFGLinks
import Strata.DL.Imperative.Counterexample.CexLiftProps
import Strata.DL.Imperative.Counterexample.PipelineProps

/-! # The CFG back-links above symbolic execution are valid

Each carrier of `CFGLinks` is valid at its level (`CexLift.LinkPreservesAtT` at the CFG
instance: the top of a bracketed CFG, `CFGLift.CexWF`, `CFGTarget.validity π`), the fact
`CexLift.LevelsOKT` asks of every level of the CFG lift. The direct link reruns what it
returns, so it is valid at every unit pair and reads of the incoming outcome only that its head
is well-formed. The identity is valid where the next level's unit is this level's.

Key theorems:
* `directLink_preserves`, `directLinkWith_preserves`: the direct link, and the direct link with
  an extended factory that stays well formed, preserve validity along any forward map;
* `directCexLink_preserves`, `directCexLinkWith_preserves`, `precondElimCexLink_preserves`,
  `loopElimCexLink_preserves`, `callElimCexLink_preserves`: their carriers are valid at every
  unit pair, for every target and procedure name;
* `unchangedOrDirectCexLink_preserves`: the guarded identity's carrier is valid at a unit pair
  `(a, b)` when `b = a` wherever the phase left the procedure's bracketed CFG unchanged. -/

namespace Core.CFGLinks

open Imperative
open Core.CFGSourceReplay (CFGTarget)

public section

/-- **The direct CFG back-link preserves validity** along every forward map `T`, from any
    output target `t` to the target `t'` it is built at: what it returns is a rerun at the unit
    it lifts at (`CFGSymExecLink.decideOutcome_valid`), at the factory of the incoming head,
    which is well-formed when the incoming outcome is. -/
theorem directLink_preserves [LiftWorkBudget] (name : String) (π : String → Option Procedure)
    (t t' : CFGTarget) (T : DetCFG → Option DetCFG) :
    CFGLift.BackLinkPreservesOf (CFGTarget.validity π) t t' T (directLink name π t') := by
  intro u _ _ o ⟨_, _, hwf⟩
  simp only [directLink]
  split
  next h hh =>
    have hw : EnvWF h.cfg.env := hwf h (List.mem_of_mem_head? hh)
    exact CFGSymExecLink.decideOutcome_valid π hw.1 u t' _
  next => exact CexLift.valid_empty _ _

/-- **The direct carrier is valid at every unit pair** `(a, b)`, for every target `t` and
    procedure name `n` at the phase's output. -/
theorem directCexLink_preserves [LiftWorkBudget] (name : String) (input : Program)
    (π : String → Option Procedure) (t : CFGTarget) (n : Option String) (a b : DetCFG) :
    CexLift.LinkPreservesAtT Imperative.CFGLift.isTopLevelAt CFGLift.CexWF
      (CFGTarget.validity π) π (directCexLink name input) t n a b :=
  directLink_preserves name π t t _

/-- **The direct CFG back-link with an extended factory preserves validity** along every
    forward map `T`, from any output target `t` to the target `t'` it is built at, when the
    extension `ext` keeps a factory well formed (`FactoryOK`): what it returns is a rerun at the
    unit it lifts at (`CFGSymExecLink.decideOutcome_valid`), at `ext` of the incoming head's
    factory. -/
theorem directLinkWith_preserves [LiftWorkBudget]
    {ext : Lambda.Factory CoreLParams → Lambda.Factory CoreLParams}
    (hext : ∀ F, FactoryOK F → FactoryOK (ext F)) (name : String)
    (π : String → Option Procedure) (t t' : CFGTarget) (T : DetCFG → Option DetCFG) :
    CFGLift.BackLinkPreservesOf (CFGTarget.validity π) t t' T (directLinkWith ext name π t') := by
  intro u _ _ o ⟨_, _, hwf⟩
  simp only [directLinkWith]
  split
  next h hh =>
    have hw : EnvWF h.cfg.env := hwf h (List.mem_of_mem_head? hh)
    exact CFGSymExecLink.decideOutcome_valid π (hext _ hw.1) u t' _
  next => exact CexLift.valid_empty _ _

/-- **The carrier of the direct link with an extended factory is valid at every unit pair**
    `(a, b)`, for every target `t` and procedure name `n`, when the extension keeps a factory
    well formed. -/
theorem directCexLinkWith_preserves [LiftWorkBudget]
    {ext : Lambda.Factory CoreLParams → Lambda.Factory CoreLParams}
    (hext : ∀ F, FactoryOK F → FactoryOK (ext F)) (name : String) (input : Program)
    (π : String → Option Procedure) (t : CFGTarget) (n : Option String) (a b : DetCFG) :
    CexLift.LinkPreservesAtT Imperative.CFGLift.isTopLevelAt CFGLift.CexWF
      (CFGTarget.validity π) π (directCexLinkWith ext name input) t n a b :=
  directLinkWith_preserves hext name π t t _

/-- **The guarded identity's carrier is valid at a unit pair** `(a, b)`, for every target `t`
    and procedure name `n` at the phase's output, when `b = a` wherever the phase left the
    bracketed CFG of `n` unchanged (`unitOf`). Where it did not, the carrier is the direct
    link, valid at every pair. -/
theorem unchangedOrDirectCexLink_preserves [LiftWorkBudget] (name : String) (input output : Program)
    (π : String → Option Procedure) (t : CFGTarget) (n : Option String) (a b : DetCFG)
    (hab : unitOf input n = unitOf output n → b = a) :
    CexLift.LinkPreservesAtT Imperative.CFGLift.isTopLevelAt CFGLift.CexWF
      (CFGTarget.validity π) π (unchangedOrDirectCexLink name input output) t n a b := by
  simp only [CexLift.LinkPreservesAtT, CexLift.RuntimeLink.toTargeted, unchangedOrDirectCexLink]
  split
  next h =>
    intro u u' hT o ho
    obtain ⟨rfl, rfl⟩ := CexLift.unitStep_eq_some hT
    rw [hab h] at ho
    exact ho
  next => exact directLink_preserves name π t t _

/-- **Precondition elimination's CFG carrier is valid at every unit pair** `(a, b)`, for every
    target `t` and procedure name `n` at the phase's output: its link is the direct link at
    the target it maps `t` to (`precondElimCFGTarget`). -/
theorem precondElimCexLink_preserves [LiftWorkBudget] (name : String) (input output : Program)
    (π : String → Option Procedure) (t : CFGTarget) (n : Option String) (a b : DetCFG) :
    CexLift.LinkPreservesAtT Imperative.CFGLift.isTopLevelAt CFGLift.CexWF
      (CFGTarget.validity π) π (precondElimCexLink name input output) t n a b :=
  directLink_preserves name π t (precondElimCFGTarget input output t n) _

/-- **CFG loop elimination's CFG carrier is valid at every unit pair** `(a, b)`, for every
    target `t` and procedure name `n` at the phase's output: its link is the direct link at the
    target it maps `t` to (`loopElimCFGTarget`). -/
theorem loopElimCexLink_preserves [LiftWorkBudget] (name : String) (input output : Program)
    (π : String → Option Procedure) (t : CFGTarget) (n : Option String) (a b : DetCFG) :
    CexLift.LinkPreservesAtT Imperative.CFGLift.isTopLevelAt CFGLift.CexWF
      (CFGTarget.validity π) π (loopElimCexLink name input output) t n a b :=
  directLink_preserves name π t (loopElimCFGTarget input output t n) _

/-- **Call elimination's CFG carrier is valid at every unit pair** `(a, b)`, for every target
    `t` and procedure name `n` at the phase's output: its link is the direct link at the target
    it maps `t` to (`callElimCFGTarget`). -/
theorem callElimCexLink_preserves [LiftWorkBudget] (name : String) (input output : Program)
    (π : String → Option Procedure) (t : CFGTarget) (n : Option String) (a b : DetCFG) :
    CexLift.LinkPreservesAtT Imperative.CFGLift.isTopLevelAt CFGLift.CexWF
      (CFGTarget.validity π) π (callElimCexLink name input output) t n a b :=
  directLink_preserves name π t (callElimCFGTarget input output t n) _

end -- public section

end Core.CFGLinks
