/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.Denote
public import Strata.Languages.Core.Interpreter

/-! # An executable runtime for Core's monadic semantics

`ExecRuntime` runs Core statements with Lambda expressions as values and Core's fuel-bounded
evaluator `Core.evalBounded` as the expression evaluator. That evaluator returns a value only for
an expression that type checks at a ground type with its variables annotated by the types of
their values, and only when the value type checks against the factory, so on every factory meeting
`BoundedEvalSoundAt` each value it returns denotes the reference evaluator's value
(`Lambda.LExpr.denoteEval`); an ill-typed expression such as `1 == true` has no value in either.
A value of a type is a Lambda value that type checks to that type (`Core.valueHasType`), and a
value has the stored type of a previous value when both type check to the same type. An event
records its kind, the assertion id of its check (label and metadata), and the truth of its
condition when that evaluates to a Boolean literal. `run` is the fuelled monadic run of a
statement over this runtime.

Key definitions: `ExecEvent`, `execAsBool`, `ExecRuntime`, `chk`, `run`.
-/

namespace Core.Monadic.Exec

open Imperative hiding CallMode
open Imperative.Monadic Strata.Semantics.Monadic

public section

/-- An executed check: its kind, its label and metadata (the assertion id of the check), and the
    truth of its condition, if the condition evaluates to a Boolean literal. -/
structure ExecEvent where
  /-- The kind of the check. -/
  kind : CheckKind
  /-- The check's label. -/
  label : String
  /-- The check's metadata. -/
  metadata : MetaData Expression
  /-- The truth of the condition, if it evaluates to a Boolean literal. -/
  truth : Option Bool
deriving DecidableEq, Repr

/-- The fuel of each expression evaluation. -/
@[expose] def exprFuel : Nat := 10000

/-- The type `int`. -/
@[expose] def intTy : Expression.Ty := .forAll [] .int

/-- The type `bool`. -/
@[expose] def boolTy : Expression.Ty := .forAll [] .bool

/-- The Boolean a Boolean literal stands for. -/
@[expose] def execAsBool : Expression.Expr → Option Bool
  | .const _ (.boolConst b) => some b
  | _ => none

/-- The executable runtime: Lambda expressions as values, evaluated by `Core.evalBounded` at
    the fuel `exprFuel`; a value of a type is a Lambda value that type checks to it
    (`Core.valueHasType`), and a value has the stored type of a previous value when both type
    check to the same type. It chooses no values (`choose`), so the havoc of a call run as its
    callee's contract is `stuck` when neither the oracle values nor the outputs' current values
    give a havoc and a write-back. An event carries the label and metadata of its check, and its
    truth is its condition read by `Core.evalBounded` and `execAsBool`. -/
@[expose] def ExecRuntime : Imperative.Monadic.Runtime.{1, 0} Expression where
  Fac := @Lambda.Factory CoreLParams
  Val := Expression.Expr
  Event := ExecEvent
  eval := Core.evalBounded exprFuel
  asBool _ := execAsBool
  isVal f v := Lambda.LExpr.isValue f v
  ofTy f v ty := Lambda.LExpr.isValue f v && Core.valueHasType f v ty
  storedTy f prev v := Lambda.LExpr.isValue f v &&
    match prev.typeCheckWith f [], v.typeCheckWith f [] with
    | some a, some b => a == b
    | _, _ => false
  inhabitant _ ty :=
    if ty = intTy then some (.intConst default 0)
    else if ty = boolTy then some (.boolConst default false)
    else none
  choose _ := none
  event k l e md f σ := ⟨k, l, md, (Core.evalBounded exprFuel f σ e).bind execAsBool⟩
  kind e := e.kind

unif_hint execRuntime_val where ⊢ ExecRuntime.Val =?= Expression.Expr
unif_hint execRuntime_fac where ⊢ ExecRuntime.Fac =?= @Lambda.Factory CoreLParams
unif_hint execRuntime_event where ⊢ ExecRuntime.Event =?= ExecEvent

/-- The check reading of executed events: the condition evaluated to `true`. -/
@[expose] def chk : ExecEvent → Bool := fun e => e.truth == some true

/-- The fuelled monadic run of a statement over the executable runtime. -/
@[expose] def run (p : Program) (mode : CallMode) (scope : String) (fuel : Nat) (s : Statement)
    (ρ : REnv Expression ExecRuntime) (ω : Oracle Expression ExecRuntime) :=
  Imperative.Monadic.run ExecRuntime p.findProcByString? mode chk scope fuel (.stmt (.stmt s ρ))
    (MState.init ω)

end -- public section

end Core.Monadic.Exec
