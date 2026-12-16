/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Factory
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory

/-! # Values the solver's model gives function applications, in counterexample replay

The replay of a counterexample evaluates the program under the lift's factory, and stops at an
application the factory cannot evaluate: a function without a body or a concrete evaluator
(an uninterpreted function or constant), or a partial function outside its domain (a bitvector
shift by at least the width, a datatype selector applied to another constructor; a division by
zero has a value, `extendDivZero`, and an integer one takes the table's value first,
`extendModelDivZero`). The solver's model interprets every such application, and
the verifier asks it for the value of each one the obligation holds
(`Core.Counterexample.ProbeEncode`). The answers form a *probe table*: for a function, the type
it is applied at and the values of its arguments, the value of the application.

The factory a counterexample is replayed with (`extendProbes`) evaluates such an application
by its table entry: each function the table names, when it is not a constructor, has no body
and is not short-circuit, gets the table as a fallback of its concrete evaluator. An entry
applies at the type annotation it was read at, so each instance of a polymorphic function has
entries of its own; arguments are compared with the entry's up to metadata and type annotations
(`probeKey`). Every other function, and these where their own evaluator gives a value, evaluate
as in the factory extended. Within one table, the same instance and arguments always give the
same value, so the extended factory interprets each instance of a function by one function of
its arguments.

Key definitions: `ProbeEntry`, `ProbeTable`, `probeKey`, `probeEval`, `probeFunc`,
`extendProbes`. -/

namespace Core
open Lambda

public section

/-- One application's value in the solver's model: the function's name, the type annotation of
    the function at the application (its instance), the values of its arguments, and the value
    of the application. -/
structure ProbeEntry where
  fn : String
  ty : LMonoTy
  args : List (Core.CoreExpr)
  value : Core.CoreExpr

/-- The application values a solver's model gives, in the order they were asked for. -/
abbrev ProbeTable := List ProbeEntry

/-- The form in which a probe table compares arguments: without metadata and type
    annotations. -/
@[expose] def probeKey (e : Core.CoreExpr) :=
  (LExpr.eraseMetadata e).eraseTypes

/-- The value `table` gives the function named `name` at the type annotation `ty` on `args`:
    the value of the first entry for `name` at `ty` whose arguments agree with `args` up to
    metadata and type annotations (`probeKey`), when that value has no free variable; `none`
    otherwise, and when the application has no type annotation. -/
@[expose] def probeEval (table : ProbeTable) (name : String) : ConcreteEval CoreLParams :=
  fun _ ty args =>
    (table.find? fun en =>
      en.fn == name && ty == some en.ty && en.args.map probeKey == args.map probeKey).bind
      fun en => if LExpr.LExpr.getVars en.value = [] then some en.value else none

/-- Whether `probeFunc` extends `f` with `table`: `f` is not a constructor, has no body, is
    not short-circuit, and `table` has an entry for it. -/
@[expose] def probeExtends (table : ProbeTable) (f : LFunc CoreLParams) : Bool :=
  !f.isConstr && f.body.isNone && !Strata.DL.Util.FuncAttr.hasShortCircuit f.attr &&
    table.any (·.fn == f.name.name)

/-- `f` with `table` as the fallback of its concrete evaluator, on as many arguments as `f`
    has inputs, when `probeExtends table f`: its own evaluator first, when it has one and that
    gives a value, `probeEval` otherwise; `f` itself when not `probeExtends table f`. The replay
    factory relies on this order at a zero divisor: there `extendDivZero`, beneath this layer,
    answers every integer division and remainder, so the table is never read for them, and in
    particular never breaks the tie `Int.ModT(a, 0) = a`. -/
@[expose] def probeFunc (table : ProbeTable) (f : LFunc CoreLParams) : LFunc CoreLParams :=
  if probeExtends table f then
    { f with concreteEval := some fun md ty args =>
        (f.concreteEval.bind fun ce => ce md ty args).orElse fun _ =>
          if args.length = f.inputs.length then probeEval table f.name.name md ty args
          else none }
  else f

/-- `probeFunc` keeps the function's name. -/
theorem probeFunc_name (table : ProbeTable) (f : LFunc CoreLParams) :
    (probeFunc table f).name.name = f.name.name := by
  unfold probeFunc; split <;> rfl

/-- The factory a counterexample is replayed with: `F` with every function that `table` names
    extended by its entries (`probeFunc`). -/
@[expose] def extendProbes (table : ProbeTable) (F : @Lambda.Factory CoreLParams) :
    @Lambda.Factory CoreLParams :=
  if table.isEmpty then F else F.map (probeFunc table) (probeFunc_name table)

end -- public section
end Core
