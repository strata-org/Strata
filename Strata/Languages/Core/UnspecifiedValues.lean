/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.DataLits
public import Strata.Languages.Core.Counterexample.DivZero
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory

/-! # Values for the applications whose value Core leaves unspecified

Core gives some operator applications no value:
- division and remainder by zero: the factory's evaluators of the bitvector and integer
  division and remainder operators are guarded by a non-zero divisor. `Core.DivShiftAsSMTLIB`
  (`FactoryInterpSmtlib.lean`) gives the bitvector ones SMT-LIB's value there, in every model;
  it leaves `Int.Div` and `Int.Mod` free at a zero divisor, as SMT-LIB does, and ties the other
  integer division and remainder operators to them;
- a destructor applied to a value of another constructor: the destructors are partial
  (`Lambda.unsafeDestructorFuncs`: `List..head!(Nil)` is undefined), and their evaluators
  (`Lambda.destructorConcreteEval`) answer only on a value of their own constructor.

`evalDivZero ints F` is `Core.extendDivZero F ints`, which gives a division or remainder by
zero SMT-LIB's value for bitvectors and Lean's (the standard model's, `intDivZeroValue`) for
integers when `ints`, provided each division and remainder operator of `F` has the signature of
Core's (`divZeroTyped`); `F` otherwise. `extendUnspecified dflt ops F` gives a destructor named
in no `ops` a value where the evaluator of `F` gives none: on a constructor application of
another constructor, the constant `dflt` gives the destructor's result type. A model of the
extended factories is a model of `F` that interprets these applications by these values. A
concrete interpreter running with them resolves the values Core leaves free as it resolves a
nondeterministic choice, to a default. `ops` names the operators whose values an axiom of the
program may constrain: such an axiom may fix another value, so the run leaves them without one.

The safe operators (`int.safeDiv`, …) and the destructors have a precondition that rules these
applications out (the unsafe `Int.Div` and `Int.Mod` have none, and leave the value free);
the precondition is an obligation, checked by an `assert` that
`PrecondElim.precondElim` places before a call in a procedure body, and by a well-formedness
`lemma` for a call in a function body or a contract clause. The extension does not check it:
`Program.interpretEntriesEval` runs the program with those `assert`s by default
(`Program.withPrecondChecks`), so a run that reaches such an application in a procedure body
fails the assertion before it. A run that reaches one in a function body or a contract clause
takes the value the extension gives.

The extension reads its arguments with their metadata erased, answers only with a constant of
the operator's result type whose datatype values name constructors of `F`, a datatype value as
the application of its constructor (`dataLitsConst`), and leaves every other function,
constructors and short-circuit functions as they are.

Key definitions: `divZeroTyped`, `evalDivZero`, `isUnspecifiedOp`, `unspecifiedConst`,
`unspecifiedEval`, `unspecifiedFunc`, `extendUnspecified`. Their properties are in
`Strata.Languages.Core.UnspecifiedValuesProps`. -/

namespace Core
open Lambda

public section

/-- Whether `f` has the signature at which `divZeroEval` gives it a value: when its name is that
    of a bitvector division or remainder operator that `bvDivZeroValue` answers, its inputs and
    output are one bitvector type; when it is that of an integer one that `intDivZeroValue`
    answers, they are `int`. Every other function has it. -/
@[expose] def divZeroTyped (f : LFunc CoreLParams) : Bool :=
  match CoreOp.ofString f.name.name with
  | .bv ⟨_, op⟩ => (bvDivZeroValue op (0 : BitVec 0)).isNone ||
    match f.inputs.map Prod.snd, f.output with
    | [.bitvec a, .bitvec b], .bitvec c => a == c && b == c
    | _, _ => false
  | .numeric ⟨.int, op⟩ => (intDivZeroValue op 0).isNone ||
    (f.inputs.map Prod.snd == [.int, .int] && f.output == .int)
  | _ => true

/-- `F` with its division and remainder operators given a value at a zero divisor
    (`extendDivZero F ints`, the integer ones only when `ints`), when every function of `F` has
    the signature at which it is given one (`divZeroTyped`); `F` otherwise. -/
@[expose] def evalDivZero (ints : Bool) (F : @Lambda.Factory CoreLParams) :
    @Lambda.Factory CoreLParams :=
  if F.toArray.all divZeroTyped then extendDivZero F ints else F

/-- Whether `f` is an operator whose value Core leaves unspecified at some arguments and `ops`
    does not name: a function with one input evaluated only on a constructor application
    (`FuncAttr.evalIfConstr`), as destructors are. -/
@[expose] def isUnspecifiedOp (ops : List String) (f : LFunc CoreLParams) : Bool :=
  !ops.contains f.name.name && f.inputs.length == 1 &&
    f.attr.any fun a => a matches .evalIfConstr _

/-- The name of the operator at the head of an application spine, if it is one. -/
@[expose] def headOpName? {T : LExprParamsT} {L : Type} : LExpr T L → Option String
  | .op _ o _ => some o.name
  | .app _ fn _ => headOpName? fn
  | _ => none

/-- The value `unspecifiedConst` gives on arguments with their metadata erased: on one argument
    headed by a constructor of `F`, when `name` is a destructor name, the constant `dflt` gives
    the result type of the annotation `ty`; `none` otherwise. -/
@[expose] def unspecifiedConstE (F : @Lambda.Factory CoreLParams) (dflt : LMonoTy → Option LConst)
    (name : String) (ty : Option LMonoTy) :
    List (LExpr ⟨⟨Unit, CoreLParams.IDMeta⟩, LMonoTy⟩ (Identifier CoreLParams.IDMeta)) →
      Option LConst
  | [a] =>
    if isDestructorName name && (headOpName? a).any (fun c => (F[c]?).any (·.isConstr)) then
      (ty.map (LMonoTy.arrowResult 1)).bind dflt
    else none
  | _ => none

/-- The constant `extendUnspecified` gives the application of the function named `name`, at the
    annotation `ty`, to `args`: `unspecifiedConstE` on the arguments with their metadata erased. -/
@[expose] def unspecifiedConst (F : @Lambda.Factory CoreLParams) (dflt : LMonoTy → Option LConst)
    (name : String) (ty : Option LMonoTy) (args : List (LExprM CoreLParams)) : Option LConst :=
  unspecifiedConstE F dflt name ty (args.map LExpr.eraseMetadata)

/-- The evaluator `ce` of the function named `name` with `n` inputs, extended at the arguments
    where Core leaves its value unspecified: the result `ce` gives, else the constant
    `unspecifiedConst` gives, with metadata `md`, when there are `n` arguments and the constant is
    well typed (`LConst.wt`) at the result type of the annotation after `n` arguments and its
    datatype values name constructors of `F` (`LConst.ctorsIn`). A datatype value is given as the
    application of its constructor (`dataLitsConst`), so destructors and testers evaluate on it. -/
@[expose] def unspecifiedEval (F : @Lambda.Factory CoreLParams) (dflt : LMonoTy → Option LConst)
    (name : String) (n : Nat) (ce : ConcreteEval CoreLParams) : ConcreteEval CoreLParams :=
  fun md ty args =>
    (ce md ty args).orElse fun _ =>
      (unspecifiedConst F dflt name ty args).bind fun c =>
        if args.length = n ∧ c.wt = true ∧ ty.map (LMonoTy.arrowResult n) = some c.ty ∧
            c.ctorsIn F = true then
          some (dataLitsConst F md c)
        else none

/-- A function of `F` with its evaluator extended by `unspecifiedEval`, when it has an evaluator,
    is neither a constructor nor short-circuit, and is an operator whose value Core leaves
    unspecified at some arguments and `ops` does not name (`isUnspecifiedOp`); any other
    function as it is. -/
@[expose] def unspecifiedFunc (F : @Lambda.Factory CoreLParams) (dflt : LMonoTy → Option LConst)
    (ops : List String) (f : LFunc CoreLParams) : LFunc CoreLParams :=
  match f.concreteEval with
  | some ce =>
    if isUnspecifiedOp ops f = true ∧ f.isConstr = false ∧
        Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = false then
      { f with concreteEval := some (unspecifiedEval F dflt f.name.name f.inputs.length ce) }
    else f
  | none => f

/-- The factory that gives a value to the destructor applications whose value Core leaves
    unspecified, of the destructors `ops` does not name: `F` with each function extended by
    `unspecifiedFunc F dflt ops`. -/
@[expose] def extendUnspecified (dflt : LMonoTy → Option LConst) (ops : List String)
    (F : @Lambda.Factory CoreLParams) : @Lambda.Factory CoreLParams :=
  F.map (unspecifiedFunc F dflt ops) fun f => by
    unfold unspecifiedFunc; split <;> (try split) <;> rfl

end -- public section
end Core
