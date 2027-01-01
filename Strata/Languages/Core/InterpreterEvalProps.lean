/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Languages.Core.InterpreterEval
import all Strata.Languages.Core.Interpreter
import all Strata.Languages.Core.InterpreterEval
import all Strata.DL.Imperative.Interpreter

/-! # Properties of Core's `EvalM` effect monad

Lemmas about the definitions of `Core/InterpreterEval.lean`.

Key theorems:
* `evalM_emit_assert`, `evalM_emit_assume`, `evalM_emit_cover`: `emit` unfolded on each event
  kind.
* `evalM_run_read_bind`, `evalM_run_pure`, `evalM_run_throwH`, `evalM_run_throw`,
  `evalM_run_modify_throwH`: `read`, `pure`, `throw` and `modify`-then-`throw` under the run
  projection.
* `EvalOpts.ofFuel_fuel`, `EvalOpts.ofFuel_assertPolicy`, `EvalOpts.ofFuel_assumePolicy`: the
  fields of the `EvalOpts.ofFuel` options (also under the names `EvalOpts.legacy_fuel`,
  `EvalOpts.legacy_assertPolicy` and `EvalOpts.legacy_assumePolicy`).
* `runCoreEvalOn_evalFactory`: `runCoreEvalOn` at `evalFactory G o.axiomOps` is
  `runCoreEvalWith` at `G`. -/

namespace Core

open Imperative

public section

/-! ## `emit` and the run projection -/

/-- Running `read >>= f` under the options `opts` runs `f opts`: `read` returns the options. -/
theorem evalM_run_read_bind {α : Type} (f : EvalOpts → EvalM α) (opts : EvalOpts) :
    ((read >>= f : EvalM α).run opts) = (f opts).run opts := by
  simp only [bind, ReaderT.bind, ReaderT.run, read, readThe, MonadReaderOf.read,
    ReaderT.read]
  rfl

/-- `EvalM.emit` on an `assume`: `.ignore` records and continues, unless the assertion policy is
    `.collect` and the assume assumes the condition of the check the run just failed
    (`EvalState.assumesFailedCheck`); `.enforce`, and `.ignore` in that case, evaluate the
    condition and stop unless it is the true literal up to metadata. -/
theorem evalM_emit_assume (arg : REventArg Expression (Lambda.Factory CoreLParams)) :
    (InterpEffects.emit (m := EvalM) (.assume arg))
      = (do let opts ← (read : EvalM EvalOpts)
            let st ← (get : EvalM EvalState)
            let enforce := match opts.assumePolicy with
              | .ignore => opts.assertPolicy == .collect && st.assumesFailedCheck arg
              | .enforce => true
            if !enforce then
              modify (fun st => { st with traceRev := (REvent.assume arg) :: st.traceRev })
            else
              match evalBounded opts.fuel arg.factory arg.store arg.expr with
              | some v =>
                match InterpLang.boolLit? (P := Expression) v with
                | some true =>
                  modify (fun st => { st with traceRev := (REvent.assume arg) :: st.traceRev })
                | some false => do
                  if st.assumesFailedCheck arg then
                    modify (fun st => { st with stoppedAtFailedCheck := true })
                  throw (StopReason.assumptionFalseUnderReplay arg.label)
                | none =>
                  throwThe EvalHalt (EvalHalt.assumeDidNotReduceToBool arg.label)
              | none =>
                throwThe EvalHalt (EvalHalt.assumeDidNotReduceToBool arg.label)) := rfl

/-- `EvalM.emit` on a `cover` records the event and continues, under every policy. -/
theorem evalM_emit_cover (arg : REventArg Expression (Lambda.Factory CoreLParams)) :
    (InterpEffects.emit (m := EvalM) (.cover arg))
      = (do let _ ← (read : EvalM EvalOpts)
            modify (fun st => { st with traceRev := (REvent.cover arg) :: st.traceRev })) := rfl

/-- The run of `pure x` returns `.ok x` and leaves the state unchanged. -/
theorem evalM_run_pure {α : Type} (x : α) (opts : EvalOpts) (s : EvalState) :
    (((pure x : EvalM α).run opts).run).run s = (.ok x, s) := by
  simp only [pure, ReaderT.pure, ReaderT.run, ExceptT.pure, ExceptT.mk, ExceptT.run,
    StateT.pure, StateT.run]

/-- The run of a throw of an `EvalHalt` `h` returns `.error h` and leaves the state unchanged. -/
theorem evalM_run_throwH {α : Type} (h : EvalHalt) (opts : EvalOpts) (s : EvalState) :
    (((throwThe EvalHalt h : EvalM α).run opts).run).run s = (.error h, s) := by
  simp only [throwThe, MonadExceptOf.throw, ReaderT.run, ExceptT.run, StateT.run]
  rfl

/-- The run of a throw of a `StopReason` `r` returns the `EvalHalt.stuck r` error and leaves the
    state unchanged. -/
theorem evalM_run_throw {α : Type} (r : StopReason) (opts : EvalOpts) (s : EvalState) :
    (((throw r : EvalM α).run opts).run).run s = (.error (.stuck r), s) := by
  simp only [throw, throwThe, MonadExceptOf.throw, ReaderT.run, ExceptT.run, StateT.run,
    ExceptT.mk, pure]
  rfl

/-- The run of `modify`-then-`throw` of an `EvalHalt`: the modified state persists and the
    outcome is `.error`. -/
theorem evalM_run_modify_throwH {α : Type} (g : EvalState → EvalState) (h : EvalHalt)
    (opts : EvalOpts) (s : EvalState) :
    ((((modify g : EvalM PUnit) >>= fun _ => (throwThe EvalHalt h : EvalM α)).run opts).run).run s
      = (.error h, g s) := by
  simp only [bind, ReaderT.bind, ReaderT.run, modify, modifyGet, MonadStateOf.modifyGet,
    throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run]
  rfl

/-- `EvalM.emit` on an `assert`: evaluate the condition; false records and halts or collects,
    true records, anything else halts with `assertDidNotReduceToBool`. -/
theorem evalM_emit_assert (arg : REventArg Expression (Lambda.Factory CoreLParams)) :
    (InterpEffects.emit (m := EvalM) (.assert arg))
      = (do let opts ← (read : EvalM EvalOpts)
            match evalBounded opts.fuel arg.factory arg.store arg.expr with
            | some v =>
              match InterpLang.boolLit? (P := Expression) v with
              | some false =>
                match opts.assertPolicy with
                | .halt => do
                  modify (fun st => { st with traceRev := REvent.assert arg :: st.traceRev })
                  throwThe EvalHalt (EvalHalt.assertFailed arg)
                | .collect =>
                  modify (fun st =>
                      { st with
                        traceRev := REvent.assert arg :: st.traceRev,
                        assertFailures := (arg.label, v, arg.metadata) :: st.assertFailures })
              | some true =>
                modify (fun st => { st with traceRev := REvent.assert arg :: st.traceRev })
              | none =>
                throwThe EvalHalt
                  (.assertDidNotReduceToBool arg.label .expressionWasNotBoolean)
            | none =>
              throwThe EvalHalt
                (.assertDidNotReduceToBool arg.label .expressionDidNotEvaluate))
      := rfl

/-! ## The `EvalOpts.ofFuel` options -/

/-- `EvalOpts.ofFuel n` has fuel `n`. -/
@[simp] theorem EvalOpts.ofFuel_fuel (n : Nat) : (EvalOpts.ofFuel n).fuel = n := rfl

/-- `EvalOpts.ofFuel` halts on a false assertion. -/
@[simp] theorem EvalOpts.ofFuel_assertPolicy (n : Nat) :
    (EvalOpts.ofFuel n).assertPolicy = .halt := rfl

/-- `EvalOpts.ofFuel` ignores assumes. -/
@[simp] theorem EvalOpts.ofFuel_assumePolicy (n : Nat) :
    (EvalOpts.ofFuel n).assumePolicy = .ignore := rfl

/-- `EvalOpts.legacy n` has fuel `n`. -/
@[simp] theorem EvalOpts.legacy_fuel (n : Nat) : (EvalOpts.legacy n).fuel = n := rfl

/-- `EvalOpts.legacy` halts on a false assertion. -/
@[simp] theorem EvalOpts.legacy_assertPolicy (n : Nat) :
    (EvalOpts.legacy n).assertPolicy = .halt := rfl

/-- `EvalOpts.legacy` ignores assumes. -/
@[simp] theorem EvalOpts.legacy_assumePolicy (n : Nat) :
    (EvalOpts.legacy n).assumePolicy = .ignore := rfl

/-- `runCoreEvalOn` at `evalFactory G o.axiomOps` is `runCoreEvalWith` from the statements `ss`
    and the store `σ` at the factory `G`, for every `G`: both run the same configuration. -/
theorem runCoreEvalOn_evalFactory (π : String → Option Procedure) (o : EvalOpts) (fuel : Nat)
    (ss : List Statement) (σ : Expression.Ident → Option Expression.Expr)
    (G : Lambda.Factory CoreLParams) :
    runCoreEvalOn π o fuel ss σ (evalFactory G o.axiomOps) =
      runCoreEvalWith π o fuel (.stmts ss (IEnv.ofStore σ G)) := by
  rfl

end
end Core
