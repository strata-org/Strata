/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.Exec
public import Strata.Languages.Core.Monadic.Equiv
public import Strata.DL.Imperative.InterpreterSemanticsSpec

/-! # Agreement of the executable and the reference runtime

An executable value agrees with a reference value when it denotes it (`InterpLang.Denotes`, the
denotation of Core's interpreter: a Lambda value that type checks against the factory, read by
`Lambda.LExpr.denoteEval`). Executable and reference stores agree when the executable store
denotes the reference one (`StoreDenotes`: the same variables are bound, each to a value
denoting the reference value), and environments and outcomes agree when their stores do
(`EnvAgrees`, `OutcomeAgrees`). On a factory where Core's bounded evaluator is sound
(`BoundedEvalSoundAt`, which holds for Core's built-in factory by
`Core.boundedEvalSoundAt_coreFactory`), every executable evaluation in agreeing stores is matched
by an agreeing reference evaluation (`eval_agrees`). `ExecTransfer.lean` lifts the agreement to
whole runs.

Key definitions: `EnvAgrees`, `OutcomeAgrees`. Key theorem: `eval_agrees`.
-/

namespace Core.Monadic.Exec

open Imperative hiding CallMode
open Imperative.Monadic Strata.Semantics.Monadic Lambda

public section

/-- Environments agree: the executable factory is `F`'s, the reference factory is `F`, and the
    executable store denotes the reference store under `F` (`StoreDenotes`). -/
@[expose] def EnvAgrees (F : Expression.Factory) (ρe : REnv Expression ExecRuntime)
    (ρ : Imperative.Env Expression) : Prop :=
  ρe.factory = F.factory ∧ ρ.factory = F ∧ StoreDenotes F ρe.store ρ.store

/-- Outcomes agree: both end normally, or both exit with the same label, in agreeing
    environments. -/
@[expose] def OutcomeAgrees (F : Expression.Factory) :
    Outcome Expression ExecRuntime → Outcome Expression Ref → Prop
  | .normal ρe, .normal ρ => EnvAgrees F ρe ρ.toEnv
  | .exiting l ρe, .exiting l' ρ => l = l' ∧ EnvAgrees F ρe ρ.toEnv
  | _, _ => False

/-- **executable ⇒ reference**, one expression: on a factory `F` where Core's bounded evaluator
    is sound (`BoundedEvalSoundAt`), an executable evaluation of any expression in a store that
    denotes the store `σ` returns a value denoting the reference value of the expression in
    `σ`. -/
theorem eval_agrees (F : Expression.Factory) (hF : BoundedEvalSoundAt Expression F)
    {e : Expression.Expr} {σe : RStore Expression ExecRuntime} {σ : CoreStore}
    (hσ : StoreDenotes F σe σ) {v : Expression.Expr}
    (hv : ExecRuntime.eval F.factory σe e = some v) :
    ∃ sv, Expression.eval F σ e = some sv ∧ InterpLang.Denotes F v sv :=
  hF exprFuel σe σ e v hσ hv

end -- public section

end Core.Monadic.Exec
