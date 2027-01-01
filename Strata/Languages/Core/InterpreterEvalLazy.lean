/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.InterpreterEval
public import Strata.DL.Lambda.LExprEvalLazy

/-! # `EvalM` with the lazy evaluator

`evalBoundedLazy` is `evalBounded` with `Lambda.LExpr.evalLazy` in place of `Lambda.LExpr.eval`:
an inline call's result is its body's, whatever the results of the arguments the body does not
read. `runCoreEvalLazyOn` is `runCoreEvalOn` with `evalBoundedLazy` at the evaluation fuel of its
options as the bounded evaluator of the engine (`lazyLang`) and of `EvalM`'s `emit`
(`lazyEffects`, `EvalM`'s effects built by `evalEffectsWith` as its `InterpEffects` instance is),
whatever the run fuel. `evalBounded` and Core's `InterpLang` instance are unchanged; `lazyLang`
and `lazyEffects` are not instances.

Each value `evalBoundedLazy` returns is a value (`isValue`), and `Lambda.LExpr.eval` returns it
at the same fuel (`evalBoundedLazy_sound`); `evalBoundedLazy` returns each value `evalBounded`
returns (`evalBoundedLazy_of_evalBounded`), in `Core/InterpreterEvalLazyProps.lean`. -/

namespace Core

open Imperative

public section

/-- `evalBounded` with `Lambda.LExpr.evalLazy`: on an expression in `evalTypedDomain` that passes
    `evalOpsChecked`, the value `evalLazy` reduces `e` to at `fuel` when it is fully decided
    (`.value true`) and type checks against the factory; otherwise, `none`. -/
@[expose] def evalBoundedLazy (fuel : Nat) :
    Lambda.Factory CoreLParams → RStore Expression → Expression.Expr → Option Expression.Expr :=
  fun F store e =>
    if evalTypedDomain store e && evalOpsChecked F store e then
      match Lambda.LExpr.evalLazy fuel F store e with
      | (v, .value true) => if (v.typeCheckWith F []).isSome then some v else none
      | _ => none
    else none

/-- Core's `InterpLang` with `evalBoundedLazy` at fuel `k` as the bounded evaluator, whatever
    fuel the engine passes it. Not an instance: pass it explicitly (`letI`). -/
@[expose, reducible] def lazyLang (k : Nat) : InterpLang Expression :=
  { (inferInstance : InterpLang Expression) with boundedEval := fun _ => evalBoundedLazy k }

/-- `EvalM`'s effects over `lazyLang k`: `evalEffectsWith`, as `EvalM`'s `InterpEffects` instance,
    with `evalBoundedLazy` at fuel `k` evaluating the conditions of `emit`. Not an instance. -/
@[expose, reducible] def lazyEffects (k : Nat) : @InterpEffects Expression (lazyLang k) EvalM :=
  let E := evalEffectsWith fun _ => evalBoundedLazy k
  @InterpEffects.mk Expression (lazyLang k) EvalM E.choose E.emit (fun {_} => E.branch)

/-- `runCoreEvalOn` with `evalBoundedLazy` at fuel `o.fuel` as the bounded evaluator of every
    expression (`lazyLang`, `lazyEffects`), the run fuel `fuel` bounding the steps only. -/
def runCoreEvalLazyOn (π : String → Option Procedure) (o : EvalOpts) (fuel : Nat)
    (ss : List Statement) (σ : Expression.Ident → Option Expression.Expr)
    (G' : Lambda.Factory CoreLParams) :
    Except EvalHalt (@IConfig Expression (lazyLang o.fuel) Command) × EvalState :=
  letI := lazyLang o.fuel
  letI := lazyEffects o.fuel
  (((Calls.runCallInterp (m := EvalM) π o.callMode fuel (.stmts ss (IEnv.ofStore σ G'))
    o.maxCallDepth).run o).run).run {}

end -- public section

end Core
