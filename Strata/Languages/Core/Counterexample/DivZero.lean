/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.FactoryWF
public import Strata.Languages.Core.Factory
public import Strata.Languages.Core.Counterexample.Probes
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory

/-! # Division by zero in counterexample replay

Core gives a division or remainder by zero no value: the factory's evaluators of the bitvector
operators `Bv<n>.UDiv`, `UMod`, `SDiv`, `SMod`, `SafeSDiv` and `SafeSMod`, and of the integer
operators `Int.Div`, `Mod`, `DivT`, `ModT`, `SafeDiv`, `SafeMod`, `SafeDivT` and `SafeModT`, are
guarded by a non-zero divisor, so the replay of a counterexample stops at such an application.

The factory a counterexample is replayed with gives these operators a value at a zero divisor,
a function of the dividend. It is one interpretation of Core's unspecified result:
- Bitvectors (`bvDivZeroValue`, `extendDivZero`): SMT-LIB's value. The SMT encoding sends
  these operators to `bvudiv`, `bvurem`, `bvsdiv` and `bvsrem`, which SMT-LIB defines at a zero
  divisor, so every model the solver returns interprets them so: `bvudiv x 0` is all ones,
  `bvurem x 0` and `bvsrem x 0` are `x`, and `bvsdiv x 0` is `1` when `x` is negative and all
  ones otherwise.
- Integers: the solver model's value where the model gives one, the standard model's
  (`Core.standardModel`, Lean's) elsewhere. SMT-LIB leaves integer `div x 0` and `mod x 0`
  unspecified, and so does `Core.DivShiftAsSMTLIB`: a `Core.Model` interprets them by any
  function of the dividend, and ties the other operators to them (`SafeDiv` is `Div`,
  `SafeMod` is `Mod`, `DivT a 0` is `Div |a| 0`, `ModT a 0` is `a`).
  - The model's value (`modelIntDivZeroValue`, `extendModelDivZero`): the value of a probed
    application at a zero divisor in the probe table (`Core.Counterexample.ProbeEncode`). One
    entry fixes the value at its dividend for every operator so tied to it: an entry of `Div`
    or `SafeDiv` at `x`, or of `DivT` or `SafeDivT` at `a` with `|a| = x`, gives `Div`,
    `SafeDiv` at `x` and `DivT`, `SafeDivT` at `±x`; an entry of `Mod` or `SafeMod` gives `Mod`
    and `SafeMod`. The replay factory reads it first (`extendModelDivZero` over `extendProbes`
    and `extendDivZero`), so the replay gives each dividend one value, the model's when the
    model gives one for it.
  - Elsewhere, the standard model's value (`intDivZeroValue`, `extendDivZero`): the Lean
    functions the standard model interprets these operators as, `x / 0` (`Int.div`, the
    Euclidean `Int.ediv`) for `Div`, `x % 0` (`Int.emod`) for `Mod`, `Int.tdiv x 0` for `DivT`
    and `Int.tmod x 0` for `ModT`, and the same for each `Safe` variant; these are `0`, `x`, `0`
    and `x`.
    `Core.intDivZeroValue_eq_standardModel` (`FactoryInterpSmtlib.lean`) proves each equal to
    the standard model's value of the operator.

Every other function, and these at a non-zero divisor, evaluate as in Core's factory. In
particular real division `Real.Div` is not extended, nor are the shifts `Bv<n>.Shl`, `UShr` and
`SShr`, whose evaluators are guarded by a shift amount below the width while SMT-LIB's `bvshl`,
`bvlshr` and `bvashr` are defined at every amount: the replay of a counterexample that needs a
shift by at least the width stops there, and that counterexample stays unconfirmed.

Key definitions: `bvDivZeroValue`, `intDivZeroValue`, `divZeroEval`, `divZeroFunc`,
`extendDivZero`, `modelIntDivZeroValue`, `modelDivZeroEval`, `modelDivZeroFunc`,
`extendModelDivZero`, `isModelDivZeroOp`, `divZeroEntry?`, `modZeroEntry?`, `zeroDivisorValue`,
`intDivNames`; their properties are in `DivZeroProps.lean`.
Key theorems: `divZeroFunc_name` and `modelDivZeroFunc_name` (they keep a function's name),
public so that exposed definitions may refer to them. -/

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

/-- The value the standard model gives the integer division or remainder operator of kind `op`
    at a zero divisor, with dividend `x`: the Lean operation the standard model interprets it
    as, applied to `x` and `0`; `none` for any other operator.
    `Core.intDivZeroValue_eq_standardModel` states the agreement. -/
@[expose] def intDivZeroValue (op : NumericOpKind) (x : Int) : Option Int :=
  match op with
  | .Div | .SafeDiv => some (x / 0)
  | .Mod | .SafeMod => some (x % 0)
  | .DivT | .SafeDivT => some (Int.tdiv x 0)
  | .ModT | .SafeModT => some (Int.tmod x 0)
  | _ => none

/-- The evaluation of the function named `name` at a zero divisor: on two bitvector literals
    whose second is zero, the literal `bvDivZeroValue` gives for the bitvector operator kind of
    `name` (`CoreOp.ofString`); on two integer literals whose second is zero, the literal
    `intDivZeroValue` gives for the integer operator kind of `name`, when `ints`; with metadata
    `md`. `none` on any other arguments, and for a name that is neither. -/
@[expose] def divZeroEval (ints : Bool) (name : String) : ConcreteEval CoreLParams :=
  fun md _ args =>
  match args, CoreOp.ofString name with
  | [.const _ (.bitvecConst n x), .const _ (.bitvecConst _ y)], .bv ⟨_, op⟩ =>
    if y.toNat = 0 then (bvDivZeroValue op x).map fun v => .const md (.bitvecConst n v)
    else none
  | [.const _ (.intConst x), .const _ (.intConst y)], .numeric ⟨.int, op⟩ =>
    if y = 0 ∧ ints = true then (intDivZeroValue op x).map fun v => .const md (.intConst v)
    else none
  | _, _ => none

/-- `f` with its concrete evaluator falling back to `divZeroEval ints` where it gives no value,
    when `f` has an evaluator, two inputs, is not a constructor and is not short-circuit; `f`
    otherwise. -/
@[expose] def divZeroFunc (ints : Bool) (f : LFunc CoreLParams) : LFunc CoreLParams :=
  match f.concreteEval with
  | some ce =>
    if f.inputs.length = 2 ∧ f.isConstr = false ∧
        Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = false then
      { f with concreteEval := some fun md ty args =>
          (ce md ty args).orElse fun _ => divZeroEval ints f.name.name md ty args }
    else f
  | none => f

/-- `divZeroFunc` keeps the function's name. -/
theorem divZeroFunc_name (ints : Bool) (f : LFunc CoreLParams) :
    (divZeroFunc ints f).name.name = f.name.name := by
  unfold divZeroFunc; split <;> (try split) <;> rfl

/-- The factory a counterexample is replayed with: `F` with every function's evaluator
    extended at a zero divisor (`divZeroFunc`), the integer operators too when `ints`. The fact
    recheck confirms a lift without them (`ints := false`), so that every value its replay reads
    at an integer zero divisor is the model's. -/
@[expose] def extendDivZero (F : @Lambda.Factory CoreLParams) (ints : Bool := true) :
    @Lambda.Factory CoreLParams :=
  F.map (divZeroFunc ints) (divZeroFunc_name ints)

/-- The names of the integer division and remainder operators, all encoded through SMT-LIB's
    `div` and `mod`. -/
@[expose] def intDivNames : List String :=
  ["Int.Div", "Int.SafeDiv", "Int.Mod", "Int.SafeMod", "Int.DivT", "Int.SafeDivT", "Int.ModT",
    "Int.SafeModT"]

/-- The dividend and value of the probe-table entry `en` when it is an application, to the
    integer literals `a` and `0`, of a function named in `names`, with an integer value. -/
@[expose] def zeroDivisorEntry? (names : List String) (en : ProbeEntry) : Option (Int × Int) :=
  match en.args.map LExpr.denoteInt, LExpr.denoteInt en.value with
  | [some a, some 0], some v => if names.contains en.fn then some (a, v) else none
  | _, _ => none

/-- The dividend and value of the probe-table entry `en` when it gives Euclidean integer division
    by zero a value: an entry of `Int.Div` or `Int.SafeDiv` at `a` and `0`, at the dividend `a`,
    or of `Int.DivT` or `Int.SafeDivT` at `a` and `0`, at the dividend `|a|` (the SMT encoding
    of `DivT a 0` is `div |a| 0`). -/
@[expose] def divZeroEntry? (en : ProbeEntry) : Option (Int × Int) :=
  match zeroDivisorEntry? ["Int.Div", "Int.SafeDiv"] en,
      zeroDivisorEntry? ["Int.DivT", "Int.SafeDivT"] en with
  | some (a, v), _ => some (a, v)
  | none, some (a, v) => some (a.natAbs, v)
  | none, none => none

/-- The dividend and value of the probe-table entry `en` when it gives Euclidean integer
    remainder by zero a value: an entry of `Int.Mod` or `Int.SafeMod` at `a` and `0`. -/
@[expose] def modZeroEntry? (en : ProbeEntry) : Option (Int × Int) :=
  zeroDivisorEntry? ["Int.Mod", "Int.SafeMod"] en

/-- The value of the first entry of `table` that `entry?` reads at the dividend `x`. -/
@[expose] def zeroDivisorValue (entry? : ProbeEntry → Option (Int × Int)) (table : ProbeTable)
    (x : Int) : Option Int :=
  table.findSome? fun en => (entry? en).bind fun (a, v) => if a = x then some v else none

/-- The value `table`, the solver model's values of probed applications, gives Euclidean integer
    division by zero at the dividend `x` (`divZeroEntry?`); `none` when there is none. -/
@[expose] def modelIntDiv0 (table : ProbeTable) (x : Int) : Option Int :=
  zeroDivisorValue divZeroEntry? table x

/-- The value `table` gives Euclidean integer remainder by zero at the dividend `x`
    (`modZeroEntry?`); `none` when there is none. -/
@[expose] def modelIntMod0 (table : ProbeTable) (x : Int) : Option Int :=
  zeroDivisorValue modZeroEntry? table x

/-- The value the solver model, through the probe table `table`, gives the integer division
    operator of kind `op` at a zero divisor, with dividend `x`: `modelIntDiv0 table x` for `Div`
    and `SafeDiv`, `modelIntDiv0 table |x|` for `DivT` and `SafeDivT` (whose value at `x` and
    `0` is that of `Div` at `|x|` and `0`), `modelIntMod0 table x` for `Mod` and `SafeMod`;
    `none` for `ModT` and `SafeModT`, whose value there, `x`, every model gives, and for any
    other operator. -/
@[expose] def modelIntDivZeroValue (table : ProbeTable) (op : NumericOpKind) (x : Int) :
    Option Int :=
  match op with
  | .Div | .SafeDiv => modelIntDiv0 table x
  | .DivT | .SafeDivT => modelIntDiv0 table x.natAbs
  | .Mod | .SafeMod => modelIntMod0 table x
  | _ => none

/-- The evaluation of the function named `name` at a zero divisor in the solver model: on two
    integer literals whose second is zero, the literal `modelIntDivZeroValue table` gives for
    the integer operator kind of `name`, with metadata `md`; `none` otherwise. -/
@[expose] def modelDivZeroEval (table : ProbeTable) (name : String) : ConcreteEval CoreLParams :=
  fun md _ args =>
    match args, CoreOp.ofString name with
    | [.const _ (.intConst x), .const _ (.intConst y)], .numeric ⟨.int, op⟩ =>
      if y = 0 then (modelIntDivZeroValue table op x).map fun v => .const md (.intConst v)
      else none
    | _, _ => none

/-- Whether `name` is an integer division or remainder operator the solver model may give a value
    at a zero divisor (`modelIntDivZeroValue`): `Int.Div`, `Int.Mod`, `Int.DivT` and their `Safe`
    variants. -/
@[expose] def isModelDivZeroOp (name : String) : Bool :=
  match CoreOp.ofString name with
  | .numeric ⟨.int, .Div⟩ | .numeric ⟨.int, .SafeDiv⟩ | .numeric ⟨.int, .DivT⟩
  | .numeric ⟨.int, .SafeDivT⟩ | .numeric ⟨.int, .Mod⟩ | .numeric ⟨.int, .SafeMod⟩ => true
  | _ => false

/-- `f` with `modelDivZeroEval table` evaluated before its concrete evaluator, when `f` is an
    operator the model may answer at a zero divisor (`isModelDivZeroOp`), has an evaluator, two
    inputs, is not a constructor and is not short-circuit; `f` otherwise, so the replay of every
    other function costs what it did. -/
@[expose] def modelDivZeroFunc (table : ProbeTable) (f : LFunc CoreLParams) : LFunc CoreLParams :=
  match f.concreteEval with
  | some ce =>
    if f.inputs.length = 2 ∧ f.isConstr = false ∧
        Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = false ∧
        isModelDivZeroOp f.name.name = true then
      { f with concreteEval := some fun md ty args =>
          (modelDivZeroEval table f.name.name md ty args).orElse fun _ => ce md ty args }
    else f
  | none => f

/-- `modelDivZeroFunc` keeps the function's name. -/
theorem modelDivZeroFunc_name (table : ProbeTable) (f : LFunc CoreLParams) :
    (modelDivZeroFunc table f).name.name = f.name.name := by
  unfold modelDivZeroFunc; split <;> (try split) <;> rfl

/-- The factory a counterexample is replayed with, over `extendProbes table` and
    `extendDivZero`: `F` with every function's evaluator preceded by the solver model's value at
    a zero divisor (`modelDivZeroFunc table`); `F` itself when `table` is empty. -/
@[expose] def extendModelDivZero (table : ProbeTable) (F : @Lambda.Factory CoreLParams) :
    @Lambda.Factory CoreLParams :=
  if table.isEmpty then F else F.map (modelDivZeroFunc table) (modelDivZeroFunc_name table)

end -- public section
end Core
