/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.DL.Lambda.LExprEval

/-! # The fixpoint evaluator `evalFully`

`evalFully` runs the fuel-bounded evaluator `LExpr.eval` at fuel `0, 1, 2, …` and returns the
first fully reduced result (`.value true`); it is `none` when no fuel yields one, and
run as code it returns only when some fuel yields `.value true` or `.stuck`. Its properties, and
the properties of `LExpr.eval` they rest on, are in `LExprEvalFuelProps`.
-/

namespace Lambda
open Std (ToFormat Format format)

public section

namespace LExpr

variable {TBase : LExprParams} [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta]
  [Traceable EvalProvenance TBase.Metadata]

/-- Run `eval` at `fuel`, `fuel + 1`, … and return the first fully reduced result
    (`.value true`); `none` when no fuel from `fuel` on yields one (`partial_fixpoint`). A
    `.stuck` result is `none` at once: more fuel does not change it (`eval_full_mono`). The other
    results are not known to be stable under more fuel, so the search goes on past them: run as
    code, it does not return when no fuel yields `.value true` or `.stuck` (for example on
    `u(1) == u(2)`, `u` without a body), and `none` is then the value of the `partial_fixpoint`
    only.

    `@[expose]` works around a panic of `partial_fixpoint` on non-exposed bodies in the
    current Lean release. -/
@[expose] def evalFullyAux (F : @Factory TBase) (env : Env TBase) (e : LExprM TBase)
    (fuel : Nat) : Option (LExprM TBase) :=
  let (e', res) := eval fuel F env e
  match res with
  | .value true => some e'
  | .value false => evalFullyAux F env e (fuel + 1)
  | .nonvalue => evalFullyAux F env e (fuel + 1)
  | .stuck => none
  | .outOfFuel => evalFullyAux F env e (fuel + 1)
partial_fixpoint

/-- Fully evaluate an expression: `evalFullyAux` from fuel `0`. -/
def evalFully (F : @Factory TBase) (env : Env TBase) (e : LExprM TBase)
    : Option (LExprM TBase) :=
  evalFullyAux F env e 0

end LExpr
end -- public section
end Lambda
