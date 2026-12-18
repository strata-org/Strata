/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Checks
public import Strata.DL.Imperative.Monadic.Config
public import Strata.DL.Semantics.Monadic

/-! # Relational observations

The outcomes of a run of the reference relations, built only from those relations, as
observations `Obs`: a normal end or an exit with its trace, the first rejected assertion or
assumption, a stuck configuration, or divergence. A call is one relational step that exists
only when its callee finishes, so a callee that gets stuck or diverges leaves its caller without
a step; the body-mode predicates `StuckU` and `DivergesU` therefore descend into the active
call's callee run. A call of an opaque callee runs as the callee's contract, with no callee run:
it is stuck exactly when it has no step. Configurations of both body kinds are covered
(`AnyConfig`, `StepAnyE`).

Key definitions: `CallMode.cmdRel`, `StepAnyE`, `CalleeEntry`, `StuckU`, `StuckAt`, `DivergesU`,
`DivergesC`, `Obs`, `Obs.ofRun`, `RelObs`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u

variable {P : PureExpr.{u}} [DecidableEq P.Ident] [HasOldIdent P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]
  [HasBool P] [HasBoolOps P] [HasFvar P] [HasFvars P]
  [DecidableEq P.Expr] [DecidableEq P.Ty]

/-- The relational command semantics of a call mode: calls run their bodies (`EvalCmdExtE`) or
    are replaced by their contracts (`EvalCmdExtContractE`). -/
@[expose] def CallMode.cmdRel (mode : CallMode) (π : String → Option (Procedure P (CmdExt P) Hdr)) :
    EvalCmdParamE P (CmdExt P) (Event P) :=
  match mode with
  | .body => EvalCmdExtE π
  | .contract => EvalCmdExtContractE π

/-- One step of either body kind over the command relation `EvalCmd`: `StepStmtE` on
    structured configurations and `StepCFGE` on CFG configurations. -/
inductive StepAnyE {CmdT : Type} (EvalCmd : EvalCmdParamE P CmdT (Event P)) :
    AnyConfig P CmdT → Trace P → AnyConfig P CmdT → Prop where
  | stmt {c : Config P CmdT} {evs : Trace P} {c' : Config P CmdT} :
      StepStmtE P EvalCmd c evs c' → StepAnyE EvalCmd (.stmt c) evs (.stmt c')
  | cfg {c : CFGConfig String CmdT P} {evs : Trace P} {c' : CFGConfig String CmdT P} :
      StepCFGE P EvalCmd c evs c' → StepAnyE EvalCmd (.cfg c) evs (.cfg c')

/-- The active command of a structured configuration and its environment. -/
@[expose] def activeCmd {CmdT : Type} : Config P CmdT → Option (CmdT × Env P)
  | .stmt (.cmd c) ρ => some (c, ρ)
  | .seq inner _ => activeCmd inner
  | .block _ _ inner => activeCmd inner
  | _ => none

/-- The active command of a configuration of either kind and its environment. -/
@[expose] def AnyConfig.activeCmd {CmdT : Type} : AnyConfig P CmdT → Option (CmdT × Env P)
  | .stmt c => Imperative.Monadic.activeCmd c
  | .cfg (.inBlock _ _ (c :: _) _ ρ) => some (c, ρ)
  | .cfg _ => none

/-- `c` has finished: it is terminal, of either kind, or a structured exit. -/
@[expose] def AnyConfig.IsFinal {CmdT : Type} : AnyConfig P CmdT → Prop
  | .stmt (.terminal _) => True
  | .stmt (.exiting _ _) => True
  | .cfg (.terminal _) => True
  | _ => False

/-- `c` is terminal, of either kind, with environment `ρ`. -/
@[expose] def AnyConfig.TerminalAt {CmdT : Type} : AnyConfig P CmdT → Env P → Prop
  | .stmt (.terminal ρ'), ρ => ρ = ρ'
  | .cfg (.terminal ρ'), ρ => ρ = ρ'
  | _, _ => False

/-- The configuration a procedure body starts in from the entry environment `ρ`, as
    `BigStepE` runs it. An abstract body starts as an empty structured body, as deductive
    verification starts it (`coreStart`). -/
@[expose] def _root_.Imperative.Body.startConfig :
    Body P (CmdExt P) → Env P → AnyConfig P (CmdExt P)
  | .structured ss _, ρ => .stmt (.stmt (Stmt.block "" ss #[]) ρ)
  | .cfg g _, ρ => .cfg (.atBlock g g.entry ρ)
  | .abstract, ρ => .stmt (.stmt (Stmt.block "" [] #[]) ρ)

/-- `c` is a terminal configuration of a body entered with store `σ₀`, and `σ` is the final
    store `BigStepE` reports for it. -/
@[expose] def BodyEnd (σ₀ : SemanticStore P) : AnyConfig P (CmdExt P) → SemanticStore P → Prop
  | .stmt (.terminal ρ'), σ => σ = ρ'.store
  | .cfg (.terminal ρ'), σ => σ = projectStore σ₀ ρ'.store
  | _, _ => False

/-- The final environment `BigStepE` reports for a body entered in `ρ₀` that ends in `ρ'`: `ρ'`
    for a structured or abstract body, and `ρ'` with its store projected through `ρ₀.store` for a
    CFG body. -/
@[expose] def _root_.Imperative.Body.finalEnv : Body P (CmdExt P) → Env P → Env P → Env P
  | .structured _ _, _, ρ' => ρ'
  | .cfg _ _, ρ₀, ρ' => { ρ' with store := projectStore ρ₀.store ρ'.store }
  | .abstract, _, ρ' => ρ'

/-- `c₀` is the entry configuration of the callee of the call that `c` is about to run, whose
    callee, instantiated at the call's type arguments, is not opaque. -/
@[expose] def CalleeEntry (π : String → Option (Procedure P (CmdExt P) Hdr))
    (c c₀ : AnyConfig P (CmdExt P)) : Prop :=
  ∃ n tyArgs args md ρ p σAO, c.activeCmd = some (.call n tyArgs args md, ρ) ∧
    Calls.typeInstantiatedCallee π n tyArgs = some p ∧ p.body.isOpaque = false ∧
    Calls.CallEntry ρ.factory ρ.store p args σAO ∧ c₀ = p.body.startConfig ⟨σAO, ρ.factory⟩

/-- A configuration is stuck in body mode: it is not final and has no step, and its active
    command is not a call of a callee that is not opaque; or its active call has no callee
    (instantiated at the call's type arguments), no entry, or a callee that is not opaque whose
    run gets stuck, ends with an exit, or ends without an exit of the call. -/
inductive StuckU (π : String → Option (Procedure P (CmdExt P) Hdr)) :
    AnyConfig P (CmdExt P) → Prop where
  | noStep {c : AnyConfig P (CmdExt P)} :
      (∀ n tyArgs args md ρ p, c.activeCmd = some (CmdExt.call n tyArgs args md, ρ) →
        Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = true) →
      ¬ c.IsFinal → (∀ evs c', ¬ StepAnyE (EvalCmdExtE π) c evs c') → StuckU π c
  | noProc {c : AnyConfig P (CmdExt P)} {n tyArgs args md ρ} :
      c.activeCmd = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = none → StuckU π c
  | noEntry {c : AnyConfig P (CmdExt P)} {n tyArgs args md ρ p} :
      c.activeCmd = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = some p →
      (∀ σAO, ¬ Calls.CallEntry ρ.factory ρ.store p args σAO) → StuckU π c
  | calleeStuck {c c₀ c₁ : AnyConfig P (CmdExt P)} {tr : Trace P} :
      CalleeEntry π c c₀ → ReflTransTrace (StepAnyE (EvalCmdExtE π)) c₀ tr c₁ →
      StuckU π c₁ → StuckU π c
  | calleeExits {c c₀ : AnyConfig P (CmdExt P)} {tr : Trace P} {l : String} {ρ' : Env P} :
      CalleeEntry π c c₀ → ReflTransTrace (StepAnyE (EvalCmdExtE π)) c₀ tr (.stmt (.exiting l ρ')) →
      StuckU π c
  | exitFails {c c₁ : AnyConfig P (CmdExt P)} {n tyArgs args md ρ p σAO} {tr : Trace P}
      {σEnd : SemanticStore P} :
      c.activeCmd = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = false →
      Calls.CallEntry ρ.factory ρ.store p args σAO →
      ReflTransTrace (StepAnyE (EvalCmdExtE π)) (p.body.startConfig ⟨σAO, ρ.factory⟩) tr c₁ →
      BodyEnd σAO c₁ σEnd →
      (∀ σ', ¬ Calls.CallExit ρ.factory ρ.store p args σEnd σ') → StuckU π c

/-- A configuration is stuck in the given call mode. -/
@[expose] def StuckAt (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (c : AnyConfig P (CmdExt P)) : Prop :=
  match mode with
  | .body => StuckU π c
  | .contract => ¬ c.IsFinal ∧ ∀ evs c', ¬ StepAnyE (EvalCmdExtContractE π) c evs c'

/-- An infinite body-mode run from `c`, which may descend into the callee of the active call,
    with no constraint on its events. A callee's events are observed only when it returns
    (`EvalCmdExtE.call_sem`), so a failing check inside a callee that does not return is not
    observed: the run is observed as diverging. -/
@[expose] def DivergesU (π : String → Option (Procedure P (CmdExt P) Hdr))
    (c : AnyConfig P (CmdExt P)) :
    Prop :=
  (∃ evs c', StepAnyE (EvalCmdExtE π) c evs c' ∧ DivergesU π c') ∨
  (∃ c₀, CalleeEntry π c c₀ ∧ DivergesU π c₀)
coinductive_fixpoint

/-- An infinite run from `c` in the given call mode whose top-level events pass the checks, or a
    descent into a callee that diverges. -/
@[expose] def DivergesC (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (chk : Event P → Bool) (c : AnyConfig P (CmdExt P)) : Prop :=
  (∃ evs c', StepAnyE (mode.cmdRel π) c evs c' ∧ ChecksPass chk evs ∧ DivergesC π mode chk c') ∨
  (mode = .body ∧ ∃ c₀, CalleeEntry π c c₀ ∧ DivergesU π c₀)
coinductive_fixpoint

/-- The observation of a run: a normal end or an exit with its environment and trace, a
    rejected assertion or assumption, a stuck run with its trace, or divergence. -/
inductive Obs (P : PureExpr.{u}) : Type u where
  | normal (ρ : Env P) (tr : Trace P)
  | exiting (label : String) (ρ : Env P) (tr : Trace P)
  | failed (tr : Trace P)
  | blocked (tr : Trace P)
  | stuck (tr : Trace P)
  | diverges

/-- The observation of a reference-runtime monadic run. -/
@[expose] def Obs.ofRun :
    Option (Except (Exit PEmpty.{u + 1} (Event P)) (Outcome P (Runtime.ofPure P)) ×
      MState P (Runtime.ofPure P)) → Obs P
  | none => .diverges
  | some (.ok (.normal ρ), s) => .normal ρ.toEnv s.trace
  | some (.ok (.exiting l ρ), s) => .exiting l ρ.toEnv s.trace
  | some (.error (.failed _), s) => .failed s.trace
  | some (.error (.blocked _), s) => .blocked s.trace
  | some (.error .stuck, s) => .stuck s.trace
  | some (.error (.lang e), _) => nomatch e

/-- The observations of the reference relations from `c₀` in a call mode, under the check
    reading `chk`. -/
inductive RelObs (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (chk : Event P → Bool) (c₀ : AnyConfig P (CmdExt P)) : Obs P → Prop where
  | normal {tr : Trace P} {c : AnyConfig P (CmdExt P)} {ρ : Env P} :
      ReflTransTrace (StepAnyE (mode.cmdRel π)) c₀ tr c → c.TerminalAt ρ → ChecksPass chk tr →
      RelObs π mode chk c₀ (.normal ρ tr)
  | exiting {tr : Trace P} {l : String} {ρ : Env P} :
      ReflTransTrace (StepAnyE (mode.cmdRel π)) c₀ tr (.stmt (.exiting l ρ)) → ChecksPass chk tr →
      RelObs π mode chk c₀ (.exiting l ρ tr)
  | failed {tr pre post : Trace P} {c c' : AnyConfig P (CmdExt P)} {a : EventArg P} :
      ReflTransTrace (StepAnyE (mode.cmdRel π)) c₀ tr c → ChecksPass chk tr →
      StepAnyE (mode.cmdRel π) c (pre ++ Event.assert a :: post) c' → ChecksPass chk pre →
      chk (.assert a) = false →
      RelObs π mode chk c₀ (.failed (tr ++ pre ++ [Event.assert a]))
  | failedCheck {tr pre post : Trace P} {c c' : AnyConfig P (CmdExt P)} {a : EventArg P} :
      ReflTransTrace (StepAnyE (mode.cmdRel π)) c₀ tr c → ChecksPass chk tr →
      StepAnyE (mode.cmdRel π) c (pre ++ Event.check a :: post) c' → ChecksPass chk pre →
      chk (.check a) = false →
      RelObs π mode chk c₀ (.failed (tr ++ pre ++ [Event.check a]))
  | blocked {tr pre post : Trace P} {c c' : AnyConfig P (CmdExt P)} {a : EventArg P} :
      ReflTransTrace (StepAnyE (mode.cmdRel π)) c₀ tr c → ChecksPass chk tr →
      StepAnyE (mode.cmdRel π) c (pre ++ Event.assume a :: post) c' → ChecksPass chk pre →
      chk (.assume a) = false →
      RelObs π mode chk c₀ (.blocked (tr ++ pre ++ [Event.assume a]))
  | stuck {tr : Trace P} {c : AnyConfig P (CmdExt P)} :
      ReflTransTrace (StepAnyE (mode.cmdRel π)) c₀ tr c → ChecksPass chk tr →
      StuckAt π mode c → RelObs π mode chk c₀ (.stuck tr)
  | diverges : DivergesC π mode chk c₀ → RelObs π mode chk c₀ .diverges

end -- public section

end Imperative.Monadic
