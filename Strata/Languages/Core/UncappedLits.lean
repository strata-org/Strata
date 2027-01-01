/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.AggregateTypesFactory
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory

/-! # Collection literals of any size for concrete evaluation

The evaluators of the `Map` and `Sequence` operations of `Core.Factory` return a literal of at most
`maxLitSize` constants (`polyLitOp`), and `select` builds the chain of a map literal of at most
that many constants at a key holding a datatype value (`AggregateLitEval.selectChainEval`). The
bound keeps the SMT encoding small, which spells a literal out constant by constant. A concrete
run encodes nothing, and a heap of a dozen objects already passes the bound.

`extendUncapped G` extends the evaluator of each such operation of `G` (`litOpOf?`): where it gives
no result, the operation's literal evaluator gives its literal of any size (`litEvalU`), and for
`select` the chain of a map literal of any size (`chainEvalU`). Either is returned only when it is
well typed at the result type of the operator's annotation, and when the literals it reads or
returns have datatype values naming constructors of `G` (`LConst.ctorsIn`). The values are those
`Core.Factory`'s evaluators give below the bound.

Key definitions: `litOpOf?`, `litEvalU`, `chainEvalU`, `uncappedEval`, `uncapFunc`,
`extendUncapped`. Their properties are in `Strata.Languages.Core.UncappedLitsProps`. -/

namespace Core
open Lambda

public section

/-- A literal evaluator: from the operator's annotation and the literal arguments, the literal
    result. -/
abbrev LitEval := Option LMonoTy → List LConst → Option LConst

/-- For the name of a `Map` or `Sequence` operation whose evaluator `polyLitOp` builds: its number
    of inputs, its literal evaluator, and whether it is `select`, whose evaluator also builds the
    chain of a map literal at a key holding a datatype value (`AggregateLitEval.selectChainEval`). -/
@[expose] def litOpOf? : String → Option (Nat × LitEval × Bool)
  | "mapConst" => some (1, AggregateLitEval.mapConst, false)
  | "select" => some (2, AggregateLitEval.mapSelect, true)
  | "update" => some (3, AggregateLitEval.mapUpdate, false)
  | "Sequence.length" => some (1, AggregateLitEval.seqLength, false)
  | "Sequence.empty" => some (0, AggregateLitEval.seqEmpty, false)
  | "Sequence.append" => some (2, AggregateLitEval.seqAppend, false)
  | "Sequence.select" | "Sequence.select!" => some (2, AggregateLitEval.seqSelect, false)
  | "Sequence.build" => some (2, AggregateLitEval.seqBuild, false)
  | "Sequence.update" | "Sequence.update!" => some (3, AggregateLitEval.seqUpdate, false)
  | "Sequence.contains" => some (2, AggregateLitEval.seqContains, false)
  | "Sequence.take" | "Sequence.take!" => some (2, AggregateLitEval.seqTake, false)
  | "Sequence.drop" | "Sequence.drop!" => some (2, AggregateLitEval.seqDrop, false)
  | _ => none

/-- The literal evaluator `eval` of a function with `n` inputs, as `polyLitOp` builds it but with
    no bound on the size of the result: on `n` arguments that are all constants, the constant
    `eval` computes, when it is well typed at the result type of the annotation after `n`
    arguments and its datatype values name constructors of `G`. -/
@[expose] def litEvalU (G : @Lambda.Factory CoreLParams) (n : Nat) (eval : LitEval) :
    ConcreteEval CoreLParams := fun md opTy args =>
  if args.length = n then
    ((LExpr.constArgs? args).bind (eval opTy)).bind fun r =>
      if r.wt && decide (opTy.map (LMonoTy.arrowResult n) = some r.ty) && r.ctorsIn G then
        some (LExpr.const md r)
      else none
  else none

/-- `AggregateLitEval.selectChainEval` with no bound on the size of the map literal: the chain
    `selectChain` of a well-typed map literal and a well-typed key of its key sort holding a
    datatype value, when the annotation has the value sort as its result type and the datatype
    values of the literal and the key name constructors of `G`. -/
@[expose] def chainEvalU (G : @Lambda.Factory CoreLParams) : ConcreteEval CoreLParams :=
  fun md opTy args =>
  match LExpr.constArgs? args with
  | some [.mapConst k v d ⟨es⟩, key] =>
    if key.hasData && (LConst.mapConst k v d ⟨es⟩).wt && key.wt &&
        decide (key.sort = k) && decide (opTy.map (LMonoTy.arrowResult 2) = some v.toMonoTy) &&
        (LConst.mapConst k v d ⟨es⟩).ctorsIn G && key.ctorsIn G then
      some (AggregateLitEval.selectChain md key d es)
    else none
  | _ => none

/-- The evaluator `ce` of a function with `n` inputs and the literal evaluator `eval`, extended to
    literals of any size: the result of `ce`, else that of `litEvalU`, else, for `select`
    (`chain`), that of `chainEvalU`. -/
@[expose] def uncappedEval (G : @Lambda.Factory CoreLParams) (n : Nat) (eval : LitEval)
    (chain : Bool) (ce : ConcreteEval CoreLParams) : ConcreteEval CoreLParams :=
  fun md opTy args =>
  (ce md opTy args).orElse fun _ =>
    (litEvalU G n eval md opTy args).orElse fun _ =>
      if chain && args.length == n then chainEvalU G md opTy args else none

/-- The operation `litOpOf?` names that a factory function is: by its name, or by the function it
    is a monomorphic copy of. -/
@[expose] def litOpOfFunc? (f : LFunc CoreLParams) : Option (Nat × LitEval × Bool) :=
  (litOpOf? f.name.name).orElse fun _ =>
    (Strata.DL.Util.FuncAttr.findMonoCopyOf f.attr).bind litOpOf?

/-- A function of `G` with its evaluator extended by `uncappedEval`, when it has an evaluator, is
    an operation `litOpOfFunc?` names with as many inputs as the operation, and is neither a
    constructor nor short-circuit; any other function as it is. -/
@[expose] def uncapFunc (G : @Lambda.Factory CoreLParams) (f : LFunc CoreLParams) :
    LFunc CoreLParams :=
  match f.concreteEval, litOpOfFunc? f with
  | some ce, some (n, eval, chain) =>
    if n = f.inputs.length ∧ f.isConstr = false ∧
        Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = false then
      { f with concreteEval := some (uncappedEval G n eval chain ce) }
    else f
  | _, _ => f

/-- The factory whose `Map` and `Sequence` operations evaluate to literals of any size: `G` with
    each function extended by `uncapFunc G`. -/
@[expose] def extendUncapped (G : @Lambda.Factory CoreLParams) : @Lambda.Factory CoreLParams :=
  G.map (uncapFunc G) fun f => by unfold uncapFunc; split <;> (try split) <;> rfl

end -- public section
end Core
