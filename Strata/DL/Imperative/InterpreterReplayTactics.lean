/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.InterpreterReplay

/-! # Shared proof automation for the DL-level replay modules

Tactic macros for proofs about `ReplayM` programs and interpreter runs:
* `bridge_close` / `bridge_ind`: close a goal stated with a bridge predicate (`DBridge`,
  `FeasBridge`, `StopBridge`, `CoBridge`) by its per-construct lemmas (`dBridge_…`,
  `feasBridge_…`, `stopBridge_…`, `coBridge_…`), and prove those lemmas by recursion;
* `eff_simp` / `eff_inv`: simplify a run of `choose`/`emit` effects, and invert an equation on
  such a run into its success paths.
-/

namespace Imperative

set_option hygiene false in
/-- `bridge_close X` (`X` = `dBridge`, `feasBridge`, `stopBridge` or `coBridge`, the lemma
    prefix of a bridge predicate): close the bridge goal for a `ReplayM` program by the `X_…`
    lemmas and the local hypotheses, at reducible transparency, unfolding `resolveGuard` and
    `Calls.runAbstractCallee` and the unmetered `InterpMeter`. -/
macro "bridge_close " b:ident : tactic => do
  let n (s : String) := Lean.mkIdent (b.getId.appendAfter s)
  `(tactic| repeat' with_reducible first
    | simp only [InterpMeter.evalE_unmetered, InterpMeter.tick_unmetered]
    | simp only [Calls.evalListE_unmetered]
    | apply $(n "_pure")
    | apply $(n "_throw")
    | apply $(n "_choose")
    | apply $(n "_branch")
    | apply $(n "_emit")
    | apply $(n "_forM_emit")
    | apply $(n "_bind'") (hg := fun _ _ => ?_)
    | split
    | dsimp only
    | unfold resolveGuard
    | unfold Calls.runAbstractCallee
    | apply $(n "_stepBaseCmdStore")
    | (apply $(n "_runInterp")
       exact fun _ => by assumption)
    | (apply $(n "_runCallee")
       exact fun _ => by assumption)
    | (apply $(n "_runInterpCFG")
       intro _ _ _ _ _ _
       apply $(n "_bind'") (hg := fun _ _ => ?_))
    | apply $(n "_havocVarList")
    | apply_assumption
    | apply $(n "_stepInterp")
    | apply $(n "_stepInterpCFG"))

set_option hygiene false in
/-- `bridge_ind X`: prove an
    `X_{forM_emit,stepBaseCmdStore,stepInterp,runInterp,stepInterpCFG,runInterpCFG,stepCmd}`
    lemma by its recursion, then `bridge_close X`.  A `stepCmd` lemma is stated over the fuel
    and then the call-depth budget; its recursion is on the fuel, and the callee body's case
    uses the induction hypothesis at the callee's budget.  A `runInterp` or `runInterpCFG` lemma
    recurses as its loop `go` does, at a fixed bound; its cases drop their hypotheses that the
    configuration does not stop, which `apply_assumption` would apply to every goal. -/
macro "bridge_ind " b:ident : tactic => `(tactic| first
  | (match evs with
      | [] | _ :: _ =>
        simp only [List.forM]
        bridge_close $b)
  | (unfold stepBaseCmdStore
     bridge_close $b)
  | (intro n c
     induction c <;> intro _ _ <;> unfold stepInterp <;> bridge_close $b
     done)
  | (intro n c
     unfold runInterp
     fun_induction runInterp.go with
     | case1 => intro _ _; bridge_close $b
     | case2 => intro _ _; bridge_close $b
     | case3 _ h h' => clear h h'; intro _ _; bridge_close $b
     | case4 _ _ h h' _ => clear h h'; intro _ _; bridge_close $b)
  | (intro n c
     cases c <;> intro _ _ <;> unfold stepInterpCFG <;> bridge_close $b
     done)
  | (intro n c
     unfold runInterpCFG
     fun_induction runInterpCFG.go with
     | case1 => intro _ _; bridge_close $b
     | case2 _ h => clear h; intro _ _; bridge_close $b
     | case3 _ _ h _ => clear h; intro _ _; bridge_close $b)
  | (intro k
     induction k with
     | zero =>
       intro _ _ c _ _
       cases c <;>
         (rw [stepCmd, stepCmdWith]
          simp only [CmdExt.view, dispatchCall, callBody, core_protocol]) <;>
         bridge_close $b
     | succ k ih =>
       intro d _ c _ _
       cases c
       · (rw [stepCmd, stepCmdWith]
          simp only [CmdExt.view, dispatchCall, callBody, core_protocol])
         bridge_close $b
       · cases d
         · (rw [stepCmd, stepCmdWith]
            simp only [CmdExt.view, dispatchCall, callBody, core_protocol])
           bridge_close $b
         · rename_i d
           (rw [stepCmd, stepCmdWith]
            simp only [CmdExt.view, dispatchCall, callBody, core_protocol])
           have ih := ih d
           bridge_close $b))

set_option hygiene false in
/-- `eff_simp [l] at loc`: `simp` unfolding `choose`/`emit`/`branch` and the `replayRun`
    equations for `read`, `get`, `modify`, `pure` and `throw`. -/
macro "eff_simp" "[" a:Lean.Parser.Tactic.simpLemma,* "]" l:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp [InterpEffects.choose, InterpEffects.emit, InterpEffects.branch,
    replayRun_read_bind,
    replayRun_get_bind, replayRun_modify_bind, replayRun_pure, replayRun_throw, $a,*] $(l)?)

set_option hygiene false in
/-- `eff_inv [l]`: split `h : run (choose/emit/branch …) … = …` into its success paths. -/
macro "eff_inv" "[" a:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [InterpEffects.choose, InterpEffects.emit, InterpEffects.branch, replayRun_read_bind,
    replayRun_get_bind,
    replayRun_modify_bind, replayRun_pure, replayRun_throw, $a,*] at h
  (repeat' split at h) <;> cases h))

end Imperative
