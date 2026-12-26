/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.StmtCallFree
public import Strata.Languages.Core.ReplayWF
public import Strata.Languages.Core.InterpreterProps
public import Strata.DL.Imperative.InterpreterReplayWorkProps
import all Strata.DL.Imperative.InterpreterReplayWork
import all Strata.DL.Imperative.InterpreterCall
import all Strata.Languages.Core.InterpreterReplay
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterReplay
import all Strata.Languages.Core.StmtCallFree
import all Strata.Languages.Core.ReplayWF

/-! # Replay of call-free code does not depend on the callee environment

The replay engine consults the callee environment `π` only at a `.call` command. A
configuration containing no `.call` (`CfgCallFree`) therefore replays identically under
every `π`.

Key theorems:
- `runCoreInterp_callFree`: replay of a call-free configuration is the same under every `π`.
- `runCoreInterpW_callFree`: the same for the metered replay monad `ReplayWM`.
-/

namespace Core

open Imperative

public section

variable {d : Nat}

mutual
/-- No `.call` occurs anywhere in the configuration (its statements and frames). -/
@[expose] def CfgCallFree : IConfig Expression Command → Bool
  | .stmt s _ => StmtCallFree s
  | .stmts ss _ => StmtsCallFree ss
  | .terminal _ => true
  | .exiting _ _ => true
  | .block _ _ inner => CfgCallFree inner
  | .seq inner rest => CfgCallFree inner && StmtsCallFree rest
  | .seqs inner _ => CfgCallFree inner
end

/-- A sequence tower `c.wrapSeqs k` is call-free exactly when its innermost configuration `c`
    is. -/
private theorem cfgCallFree_wrapSeqs (c : IConfig Expression Command) (k : Nat) :
    CfgCallFree (c.wrapSeqs k) = CfgCallFree c := by
  induction k <;> simp_all [IConfig.wrapSeqs, CfgCallFree, StmtsCallFree]

/-- One step of a call-free configuration is the same computation under every `π`, in every
    effect monad. -/
private theorem stepInterp_callFree_congrM {m : Type → Type} [Monad m]
    [InterpEffects Expression m] [MonadExcept StopReason m] [InterpMeter Expression m]
    (π π' : String → Option Procedure) (n : Nat) :
    ∀ (c : IConfig Expression Command), CfgCallFree c = true →
      stepInterp (m := m) (replayStepCmd π d) n c = stepInterp (replayStepCmd π' d) n c := by
  intro c
  induction c with
  | stmt s _ =>
    intro h
    cases s <;> (try cases ‹CmdExt _›) <;> simp_all! [CfgCallFree, StmtCallFree]
    unfold replayStepCmd Calls.stepCmd Calls.stepCmdWith
    rfl
  | seq _ _ ih | block _ _ _ ih | seqs _ _ ih =>
    intro h
    unfold stepInterp
    split <;> grind [CfgCallFree, cfgCallFree_wrapSeqs]
  | _ => exact fun _ => rfl

/-- One step of a call-free configuration is the same computation under every `π`. -/
private theorem stepInterp_callFree_congr (π π' : String → Option Procedure) (n : Nat) :
    ∀ (c : IConfig Expression Command), CfgCallFree c = true →
      stepInterp (m := ReplayM Expression) (replayStepCmd π d) n c =
        stepInterp (replayStepCmd π' d) n c := stepInterp_callFree_congrM π π' n

set_option hygiene false in
/-- `callfree_preserved`: prove that a step of a call-free configuration yields a call-free
    configuration, for a postcondition predicate with `pure`, `throw`, `bind` and `true`
    lemmas in its namespace. -/
local macro "callfree_preserved" : tactic => `(tactic| (
    intro c
    induction c <;> intro h <;> (try cases ‹Stmt _ _›) <;> (try cases ‹CmdExt _›) <;>
      (try cases ‹IConfig _ _›) <;> first
      | (simp [CfgCallFree, StmtCallFree] at h; done)
      | exact .bind (‹_ → _› (by grind [CfgCallFree])) fun _ _ =>
          .pure (by grind [CfgCallFree])
      | exact .bind (‹_ → _› (by grind [CfgCallFree, cfgCallFree_wrapSeqs]))
          fun _ _ => by
            split <;> exact .pure (by grind [CfgCallFree, cfgCallFree_wrapSeqs])
      | simp only [stepInterp, replayStepCmd, Calls.stepCmd]
        (try unfold Calls.stepCmdWith)
        (try simp only [Calls.CmdExt.view])
        (repeat' split) <;> first
          | exact .throw _
          | exact .pure (by
              grind [CfgCallFree, StmtsCallFree, StmtCallFree, cfgCallFree_wrapSeqs])
          | refine .bind (.true _) fun _ _ => ?_
            (repeat' split) <;> first
              | exact .throw _
              | exact .pure (by grind [CfgCallFree, StmtsCallFree, StmtCallFree])
              | exact .bind (.true _) fun _ _ => .pure (by
                  (try split) <;> grind [CfgCallFree, StmtsCallFree, StmtCallFree])
          | grind [CfgCallFree, StmtCallFree]))

/-- A step of a call-free configuration yields a call-free configuration. -/
private theorem stepInterp_callFree_preserved (π : String → Option Procedure) (n : Nat) :
    ∀ (c : IConfig Expression Command), CfgCallFree c = true →
      OkPost (stepInterp (m := ReplayM Expression) (replayStepCmd π d) n c)
        (fun c' => CfgCallFree c' = true) := by
  callfree_preserved

/-- A whole run of a call-free configuration is the same under every `π` (run
    projection form). -/
private theorem runInterp_callFree_wrun (π π' : String → Option Procedure) :
    ∀ (n : Nat) (c : IConfig Expression Command), CfgCallFree c = true →
      ∀ cfg st, wrun (runInterp (m := ReplayM Expression) (replayStepCmd π d) n c) cfg st =
        wrun (runInterp (replayStepCmd π' d) n c) cfg st := by
  suffices ∀ (b n : Nat) (c : IConfig Expression Command), CfgCallFree c = true → ∀ cfg st,
      wrun (runInterp.go (m := ReplayM Expression) (replayStepCmd π d) b n c) cfg st =
        wrun (runInterp.go (replayStepCmd π' d) b n c) cfg st from fun n => this n n
  intro b n
  induction n <;> intro c h cfg st <;> cases c <;> simp only [runInterp.go,
        InterpMeter.tick_unmetered] <;> (try rfl)
  all_goals
    rw [stepInterp_callFree_congr π π' _ _ h]
    simp only [replayM_run_bind]
    split <;> rename_i heq <;> simp only [heq] <;> (try rfl)
    all_goals apply_rules [stepInterp_callFree_preserved]

/-- Every successful result of the metered computation `X` (any run configuration, replay
    state and budget) satisfies `Q`. -/
private def OkPostW {α : Type} (X : ReplayWM Expression α) (Q : α → Prop) : Prop :=
  ∀ cfg s w a s' w', replayRunW X cfg s w = (.ok a, s', w') → Q a

/-- Every successful result of `pure a` satisfies `Q` when `Q a` holds. -/
private theorem OkPostW.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) :
    OkPostW (Pure.pure a : ReplayWM Expression α) Q := by
  rintro _ _ _ _ _ _ ⟨⟩
  exact h

/-- `throw e` has no successful result. -/
private theorem OkPostW.throw {α : Type} {Q : α → Prop} (e : StopReason) :
    OkPostW (MonadExcept.throw e : ReplayWM Expression α) Q := nofun

/-- Every successful result of `x >>= g` satisfies `Q` when every successful result `a` of `x`
    satisfies `R` and, for every such `a`, every successful result of `g a` satisfies `Q`. -/
private theorem OkPostW.bind {α β : Type} {x : ReplayWM Expression α}
    {g : α → ReplayWM Expression β} {R : α → Prop} {Q : β → Prop} (hx : OkPostW x R)
    (hg : ∀ a, R a → OkPostW (g a) Q) : OkPostW (x >>= g) Q := by
  grind [OkPostW, replayRunW_bind]

/-- Every successful result of every computation satisfies `True`. -/
private theorem OkPostW.true {α : Type} (X : ReplayWM Expression α) :
    OkPostW X (fun _ => True) := by simp [OkPostW]

/-- Every successful result of a step `tick x` is a successful result of `x`. -/
private theorem OkPostW.tick {α : Type} {x : ReplayWM Expression α} {Q : α → Prop}
    (hx : OkPostW x Q) : OkPostW (InterpMeter.tick (P := Expression) x) Q := by
  rintro _ _ (_ | w) _ _ _ h
  · cases h
  · exact hx _ _ _ _ _ _ h

/-- A metered step of a call-free configuration yields a call-free configuration. -/
private theorem stepInterpW_callFree_preserved (π : String → Option Procedure) (n : Nat) :
    ∀ (c : IConfig Expression Command), CfgCallFree c = true →
      OkPostW (stepInterp (m := ReplayWM Expression) (replayStepCmd π d) n c)
        (fun c' => CfgCallFree c' = true) := by
  callfree_preserved

/-- A whole metered run of a call-free configuration is the same under every `π`. -/
private theorem runInterpW_callFree (π π' : String → Option Procedure) :
    ∀ (b n : Nat) (c : IConfig Expression Command), CfgCallFree c = true → ∀ cfg st w,
      replayRunW (runInterp.go (m := ReplayWM Expression) (replayStepCmd π d) b n c) cfg st w =
        replayRunW (runInterp.go (replayStepCmd π' d) b n c) cfg st w := by
  intro b n
  induction n <;> intro c h cfg st w <;> cases c <;> simp only [runInterp.go] <;> (try rfl)
  all_goals
    rw [stepInterp_callFree_congrM π π' _ _ h]
    simp only [replayRunW_bind]
    split <;> rename_i heq <;> simp only [heq] <;> (try rfl)
    all_goals apply_rules [(stepInterpW_callFree_preserved _ _ _ h).tick _ _ _ _ _ _ heq]

/-- **Metered replay of a call-free configuration does not depend on `π`.**  For an interpreter
    configuration that contains no `.call` (`CfgCallFree`), `runCoreInterp` in the metered
    replay monad `ReplayWM` at any fuel is the same computation under any two callee
    environments `π` and `π'`. -/
theorem runCoreInterpW_callFree (π π' : String → Option Procedure) (n : Nat)
    (c : IConfig Expression Command) (h : CfgCallFree c = true) :
    runCoreInterp (m := ReplayWM Expression) π n c = runCoreInterp π' n c :=
  funext fun cfg => funext fun s => runInterpW_callFree π π' n n c h cfg s.1 s.2

/-- **Replay of a call-free configuration does not depend on `π`.**  For an interpreter
    configuration whose abstraction `c.abs` contains no `.call` (`CfgCallFree`),
    `runCoreInterp` at any fuel is the same computation under any two callee environments
    `π` and `π'`. -/
theorem runCoreInterp_callFree (π π' : String → Option Procedure) (n : Nat)
    (c : IConfig Expression Command) (h : CfgCallFree c = true) :
    runCoreInterp (m := ReplayM Expression) π n c = runCoreInterp π' n c :=
  funext fun cfg => funext fun st => runInterp_callFree_wrun π π' n c h cfg st

end -- public section

end Core
