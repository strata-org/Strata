/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.FactoryWF
public import Strata.Languages.Core.Factory
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory

/-! # Bitvector division by zero in counterexample replay

Core gives a bitvector division or remainder by zero no value: the factory's evaluators of
`Bv<n>.UDiv`, `UMod`, `SDiv`, `SMod`, `SafeSDiv` and `SafeSMod` are guarded by a non-zero
divisor, so the replay of a counterexample stops at such an application. The SMT encoding sends
these operators to SMT-LIB's `bvudiv`, `bvurem`, `bvsdiv` and `bvsrem`, which SMT-LIB defines at
a zero divisor, so every model the solver returns interprets them so.

The factory a counterexample is replayed with (`extendDivZero`) gives these operators that
value at a zero divisor (`bvDivZeroValue`): `bvudiv x 0` is all ones, `bvurem x 0` and
`bvsrem x 0` are `x`, and `bvsdiv x 0` is `1` when `x` is negative and all ones otherwise. It
is one interpretation of Core's unspecified result, the one the solver's model uses, and a
function of the arguments. Every other function, and these at a non-zero divisor, evaluate as
in Core's factory. In particular the shifts `Bv<n>.Shl`, `UShr` and `SShr`, whose evaluators
are guarded by a shift amount below the width while SMT-LIB's `bvshl`, `bvlshr` and `bvashr`
are defined at every amount, are not extended: the replay of a counterexample that needs a
shift by at least the width stops there, and that counterexample stays unconfirmed.

Key definitions: `bvDivZeroValue`, `divZeroEval`, `divZeroFunc`, `extendDivZero`; their
properties are in `DivZeroProps.lean`.
Key theorem: `divZeroFunc_name` (`divZeroFunc` keeps a function's name), public so that
exposed definitions may refer to it. -/

namespace Core
open Lambda

public section

/-- The value SMT-LIB gives the bitvector division operator of kind `op` at a zero divisor,
    with dividend `x`; `none` for any other operator. -/
@[expose] def bvDivZeroValue (op : BvOpKind) {n : Nat} (x : BitVec n) : Option (BitVec n) :=
  match op with
  | .UDiv => some (BitVec.allOnes n)
  | .UMod | .SMod | .SafeSMod => some x
  | .SDiv | .SafeSDiv => some (if x.msb then 1 else BitVec.allOnes n)
  | _ => none

/-- The evaluation of the bitvector function named `name` at a zero divisor: on two bitvector
    literals whose second is zero, the literal `bvDivZeroValue` gives for the operator kind of
    `name` (`CoreOp.ofString`), with metadata `md`; `none` on any other arguments, and for a
    name that is not a bitvector operator. -/
@[expose] def divZeroEval (name : String) : ConcreteEval CoreLParams := fun md _ args =>
  match args, CoreOp.ofString name with
  | [.const _ (.bitvecConst n x), .const _ (.bitvecConst _ y)], .bv ⟨_, op⟩ =>
    if y.toNat = 0 then (bvDivZeroValue op x).map fun v => .const md (.bitvecConst n v)
    else none
  | _, _ => none

/-- `f` with its concrete evaluator falling back to `divZeroEval` where it gives no value, when
    `f` has an evaluator, two inputs, is not a constructor and is not short-circuit; `f`
    otherwise. -/
@[expose] def divZeroFunc (f : LFunc CoreLParams) : LFunc CoreLParams :=
  match f.concreteEval with
  | some ce =>
    if f.inputs.length = 2 ∧ f.isConstr = false ∧
        Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = false then
      { f with concreteEval := some fun md ty args =>
          (ce md ty args).orElse fun _ => divZeroEval f.name.name md ty args }
    else f
  | none => f

/-- `divZeroFunc` keeps the function's name. -/
theorem divZeroFunc_name (f : LFunc CoreLParams) : (divZeroFunc f).name.name = f.name.name := by
  unfold divZeroFunc; split <;> (try split) <;> rfl

/-- The factory a counterexample is replayed with: `F` with every function's evaluator
    extended at a zero divisor (`divZeroFunc`). -/
@[expose] def extendDivZero (F : @Lambda.Factory CoreLParams) : @Lambda.Factory CoreLParams :=
  F.map divZeroFunc divZeroFunc_name

end -- public section
end Core
