/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.DataLits
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory

/-! # Set values for concrete evaluation

Core declares the `Set` operations (`Set.empty`, `Set.contains`, `Set.insert`, `Set.remove`,
`Set.union`, `Set.intersect`, `Set.difference`) without evaluators: their axioms give their
meaning, and no value of a `Set` sort exists. This file gives sets values and the operations
evaluators.

A set value is `Set#lit(m)`: the constructor `Set#lit` (`setLitFunc`, of the datatype
`setDatatype`, `Set a = Set#lit (m : Map a bool)`) applied to a map literal `m`
(`LConst.mapConst`) from the elements to `bool`, the set of the keys that `m` sends to `true`.
`withSetLit F` adds the constructor to a factory `F`. Since `Set#lit` is a constructor, its
applications to literals are values, and a model of `withSetLit F` interprets `Set a` as the
maps from `a` to `bool`, the predicates on `a` (a model of `F` that is also one of Core's
factory interprets `Set a` so, `Core.FactoryInterp`).

`extendSets G` gives each `Set` operation of `G` an evaluator (`setEval`) that computes on set
values whose map literals have the default `false` and keys holding no map literal
(`LConst.hasMapLit`). Keys holding no datatype value (`LConst.hasData`) are compared syntactically
by the map evaluators, and datatype values naming constructors of `G` by `LConst.eqlIn G`, which
tells values of different constructors apart (`setLitData`, `setElemIn`, `setBinaryIn`):
`Set.empty` is the map literal sending every element to `false`, `Set.insert` and
`Set.remove` update the element to `true` and `false` (`AggregateLitEval.mapUpdate`),
`Set.contains` selects it (`AggregateLitEval.mapSelect`), and the binary operations combine the
two literals' values at the keys of their entries. The evaluator answers only with a constant, or
a set value whose operator annotation `G` accepts for `Set#lit` (`setLitAnnOk`), well typed at
the result type of the operator's annotation, and whose datatype values name constructors of
`G` (`LConst.ctorsIn`).

`withSetLitChecked F` adds the constructor only when no function body of `F` has an operator named
`Set#lit` (`setLitFree`).

Key definitions: `setDatatype`, `setLitFunc`, `withSetLit`, `setLitFree`, `withSetLitChecked`,
`setOpE`, `setEval`, `setsFunc`, `extendSets`. Their properties are in
`Strata.Languages.Core.SetLitsProps`; that `withSetLit` and `withSetLitChecked` keep the conditions
under which the bounded evaluator is sound is `Core.withSetLit_evalFactoryWF` and
`Core.withSetLitChecked_evalFactoryWF` (`Strata.Languages.Core.InterpreterEvalDataLits`). -/

namespace Core
open Lambda

public section

/-- The name of the constructor of set values. It contains `#`, which no Core program can write. -/
@[expose] def setLitName : String := "Set#lit"

/-- The constructor `Set#lit (m : Map a bool)` of set values. -/
@[expose] def setLitConstr : LConstr CoreLParams.IDMeta :=
  { name := ⟨setLitName, ()⟩, args := [(⟨"m", ()⟩, mapTy (.ftvar "a") .bool)] }

/-- The datatype of set values: `Set a = Set#lit (m : Map a bool)`. -/
@[expose] def setDatatype : LDatatype CoreLParams.IDMeta :=
  { name := "Set", typeArgs := ["a"], constrs := [setLitConstr], constrs_ne := rfl }

/-- The constructor function of `setLitConstr`, of type `∀a. Map a bool → Set a`. -/
@[expose] def setLitFunc : LFunc CoreLParams := constrFunc setLitConstr setDatatype

/-- `F` with the constructor of set values (`setLitFunc`), unless it has a function of its name. -/
@[expose] def withSetLit (F : @Lambda.Factory CoreLParams) : @Lambda.Factory CoreLParams :=
  F.pushIfNew setLitFunc

/-- Whether no function body of `F` has an operator named `Set#lit` (`setLitName`). -/
@[expose] def setLitFree (F : @Lambda.Factory CoreLParams) : Bool :=
  F.toArray.all fun fn => fn.body.all fun body => body.getOps.all fun o => o.name != setLitName

/-- `F` with the constructor of set values (`withSetLit`) when no function body of `F` has an
    operator named `Set#lit` (`setLitFree`), and `F` otherwise. -/
@[expose] def withSetLitChecked (F : @Lambda.Factory CoreLParams) : @Lambda.Factory CoreLParams :=
  if setLitFree F then withSetLit F else F

/-- The operator annotation of `Set#lit` at the element sort `a`: `Map a bool → Set a`. -/
@[expose] def setLitTy (a : LSort) : LMonoTy :=
  .arrow (mapTy a.toMonoTy .bool) (setTy a.toMonoTy)

/-- What a `Set` operation evaluates to: the set value of the element sort `a` holding the map
    literal `m`, or a constant. -/
inductive SetResult where
  /-- The set value `Set#lit(m)` of element sort `a`. -/
  | set (a : LSort) (m : LConst)
  /-- A constant. -/
  | val (c : LConst)

/-- The expression of a `SetResult` with metadata `md`: `Set#lit(m)`, its operator annotated with
    `setLitTy a`, or the constant. -/
@[expose] def SetResult.toLExpr (md : CoreExprMetadata) : SetResult → LExprM CoreLParams
  | .set a m => .app md (.op md ⟨setLitName, ()⟩ (some (setLitTy a))) (.const md m)
  | .val c => .const md c

/-- Whether `G` accepts `ann` as an annotation of `Set#lit`: `G` has a function of that name, and
    `ann` is the instance of its type `LFuncG.opTypeSubst` finds. -/
@[expose] def setLitAnnOk (G : @Lambda.Factory CoreLParams) (ann : LMonoTy) : Bool :=
  match G[setLitName]? with
  | some f =>
    match f.opTypeSubst (.op default ⟨setLitName, ()⟩ (some ann) : LExprM CoreLParams) with
    | some S => decide (ann = (LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd)).subst S)
    | none => false
  | none => false

/-- Whether a `SetResult` may be the result of a call whose type is `rty`: a well-typed map literal
    from `a` to `bool` whose datatype values name constructors of `G`, for a set of `rty = Set a`
    whose annotation `G` accepts (`setLitAnnOk`); a well-typed constant of type `rty` whose datatype
    values name constructors of `G`. -/
@[expose] def SetResult.ok (G : @Lambda.Factory CoreLParams) (rty : LMonoTy) : SetResult → Bool
  | .set a m => m.wt && decide (m.ty = mapTy a.toMonoTy .bool) &&
      decide (rty = setTy a.toMonoTy) && m.ctorsIn G && setLitAnnOk G (setLitTy a)
  | .val c => c.wt && decide (c.ty = rty) && c.ctorsIn G

/-- The map literal of a set value `Set#lit(m)` with its metadata erased. -/
@[expose] def setLitArgE? :
    LExpr ⟨⟨Unit, CoreLParams.IDMeta⟩, LMonoTy⟩ (Identifier CoreLParams.IDMeta) → Option LConst
  | .app _ (.op _ o _) (.const _ m) => if o.name = setLitName then some m else none
  | _ => none

/-- Whether a map literal is one a set evaluator computes on: of value sort `bool`, with default
    `false`, and with keys holding no map literal and no datatype value, which the map evaluators
    compare syntactically. -/
@[expose] def setLitCanonical : LConst → Bool
  | .mapConst _ v d es =>
    decide (v = .bool) && decide (d = .boolConst false) &&
      es.all fun e => !e.1.hasMapLit && !e.1.hasData
  | _ => false

/-- `Set.contains` of the map literal's entries `es` at `k`, as a Boolean. -/
@[expose] def setMem (es : Array (LConst × LConst)) (k : LConst) : Bool :=
  LConst.mapSelect (.boolConst false) es k == .boolConst true

/-- The entries `acc` with every key `k` of the entries `es` for which `p k` holds set to `true`. -/
@[expose] def setAddWhere (p : LConst → Bool) (es acc : Array (LConst × LConst)) :
    Array (LConst × LConst) :=
  es.foldl (fun acc e => if p e.1 then LConst.mapUpdate (.boolConst false) acc e.1 (.boolConst true)
    else acc) acc

/-- The result of the binary set operation `name` on the entries `es₁` and `es₂` of two set
    values of element sort `a`: the elements of either (`Set.union`), of both (`Set.intersect`),
    of the first and not the second (`Set.difference`). -/
@[expose] def setBinary (name : String) (a : LSort) (es₁ es₂ : Array (LConst × LConst)) :
    Option SetResult :=
  let lit es := LConst.mapConst a .bool (.boolConst false) es
  if name = "Set.union" then some (.set a (lit (setAddWhere (setMem es₂) es₂ es₁)))
  else if name = "Set.intersect" then
    some (.set a (lit (setAddWhere (fun k => setMem es₁ k && setMem es₂ k) es₁ #[])))
  else if name = "Set.difference" then
    some (.set a (lit (setAddWhere (fun k => setMem es₁ k && !setMem es₂ k) es₁ #[])))
  else none

/-- Whether a map literal is one the set evaluators compute on by `LConst.eqlIn G`, as for a set
    of datatype values: of value sort `bool`, with default `false`, and with keys holding no map
    literal whose datatype values name constructors of `G` (`LConst.ctorsIn`). -/
@[expose] def setLitData (G : @Lambda.Factory CoreLParams) : LConst → Bool
  | .mapConst _ v d es =>
    decide (v = .bool) && decide (d = .boolConst false) &&
      es.all fun e => !e.1.hasMapLit && e.1.ctorsIn G
  | _ => false

/-- `Set.contains` of the entries `es` of a set value at `k`, comparing keys by `LConst.eqlIn G`:
    the value of the first entry whose key it does not decide different from `k`, when it decides
    that key equal to `k`; `false` when it decides every key different; `none` otherwise. -/
@[expose] def setMemIn (G : @Lambda.Factory CoreLParams) (es : Array (LConst × LConst))
    (k : LConst) : Option Bool :=
  match es.find? fun e => LConst.eqlIn G e.1 k != some false with
  | none => some false
  | some e => if LConst.eqlIn G e.1 k = some true then some (e.2 == .boolConst true) else none

/-- The entries `es` of a set value with `k` set to `b`: the entries whose keys `LConst.eqlIn G`
    decides different from `k`, then `k` with `b`; `none` when it leaves one undecided. -/
@[expose] def setUpdIn (G : @Lambda.Factory CoreLParams) (es : Array (LConst × LConst))
    (k : LConst) (b : Bool) : Option (Array (LConst × LConst)) :=
  if es.all fun e => (LConst.eqlIn G e.1 k).isSome then
    some ((es.filter fun e => LConst.eqlIn G e.1 k = some false).push (k, .boolConst b))
  else none

/-- `setBinary` comparing keys by `LConst.eqlIn G` (`setMemIn`, `setUpdIn`); `none` when it
    leaves a comparison undecided. -/
@[expose] def setBinaryIn (G : @Lambda.Factory CoreLParams) (name : String) (a : LSort)
    (es₁ es₂ : Array (LConst × LConst)) : Option SetResult :=
  let lit es := SetResult.set a (LConst.mapConst a .bool (.boolConst false) es)
  let addWhere (p : LConst → Option Bool) (src acc : Array (LConst × LConst)) :=
    src.foldlM (fun acc e => do if (← p e.1) then setUpdIn G acc e.1 true else pure acc) acc
  if name = "Set.union" then (addWhere (setMemIn G es₂) es₂ es₁).map lit
  else if name = "Set.intersect" then
    (addWhere (fun k => do pure ((← setMemIn G es₁ k) && (← setMemIn G es₂ k))) es₁ #[]).map lit
  else if name = "Set.difference" then
    (addWhere (fun k => do pure ((← setMemIn G es₁ k) && !(← setMemIn G es₂ k))) es₁ #[]).map lit
  else none

/-- `Set.contains`, `Set.insert` and `Set.remove` (`name`) of the set value of element sort `a`
    with entries `es` at `x`, comparing keys by `LConst.eqlIn G` (`setMemIn`, `setUpdIn`). -/
@[expose] def setElemIn (G : @Lambda.Factory CoreLParams) (name : String) (a : LSort)
    (es : Array (LConst × LConst)) (x : LConst) : Option SetResult :=
  let lit es := SetResult.set a (LConst.mapConst a .bool (.boolConst false) es)
  if x.hasMapLit || !x.ctorsIn G then none
  else if name = "Set.contains" then (setMemIn G es x).map (.val ∘ .boolConst)
  else if name = "Set.insert" then (setUpdIn G es x true).map lit
  else if name = "Set.remove" then (setUpdIn G es x false).map lit
  else none

/-- The result of the `Set` operation `name` at the operator annotation `ty` on arguments with
    their metadata erased: `Set.empty` at a ground annotation `Set a` is the map literal sending
    every element of `a` to `false`; `Set.contains`, `Set.insert` and `Set.remove` on a set value
    and a constant select it, and update it to `true` and to `false`; `Set.union`,
    `Set.intersect` and `Set.difference` combine two set values (`setBinary`). A set value whose
    map literal holds no datatype value (`setLitCanonical`) is computed on by the map evaluators;
    one that holds datatype values naming constructors of `G` (`setLitData`), or read at an
    element that is a datatype value, by `LConst.eqlIn G` (`setElemIn`, `setBinaryIn`). -/
@[expose] def setOpE (G : @Lambda.Factory CoreLParams) (name : String) (ty : Option LMonoTy) :
    List (LExpr ⟨⟨Unit, CoreLParams.IDMeta⟩, LMonoTy⟩ (Identifier CoreLParams.IDMeta)) →
      Option SetResult
  | [] =>
    if name = "Set.empty" then
      match ty.bind LMonoTy.toSort? with
      | some (.tcons "Set" [a]) => some (.set a (.mapConst a .bool (.boolConst false) #[]))
      | _ => none
    else none
  | [s, t] =>
    match setLitArgE? s with
    | some m@(.mapConst a _ _ es₁) =>
      if name = "Set.contains" ∨ name = "Set.insert" ∨ name = "Set.remove" then
        match t with
        | .const _ x =>
          if setLitCanonical m && !x.hasData then
            if name = "Set.contains" then
              (AggregateLitEval.mapSelect none [m, x]).map .val
            else if name = "Set.insert" then
              (AggregateLitEval.mapUpdate none [m, x, .boolConst true]).map (.set a)
            else (AggregateLitEval.mapUpdate none [m, x, .boolConst false]).map (.set a)
          else if setLitData G m then setElemIn G name a es₁ x else none
        | _ => none
      else
        match setLitArgE? t with
        | some m₂@(.mapConst _ _ _ es₂) =>
          if setLitCanonical m && setLitCanonical m₂ then setBinary name a es₁ es₂
          else if setLitData G m && setLitData G m₂ then setBinaryIn G name a es₁ es₂
          else none
        | _ => none
    | _ => none
  | _ => none

/-- The arguments `args` of the `Set` operation `name`, with the element of `Set.contains`,
    `Set.insert` and `Set.remove` passed as the constant it stands for (`dataLitsArg G`), such as
    the datatype value of a constructor application. -/
@[expose] def setArgs (G : @Lambda.Factory CoreLParams) (name : String) :
    List (LExprM CoreLParams) → List (LExprM CoreLParams)
  | [s, t] =>
    if name = "Set.contains" ∨ name = "Set.insert" ∨ name = "Set.remove" then
      [s, dataLitsArg G t]
    else [s, t]
  | args => args

/-- The evaluator of the `Set` operation `name` with `n` inputs against the factory `G`: on `n`
    arguments, the result `setOpE` gives on the arguments (`setArgs`) with their metadata
    erased, as an
    expression with metadata `md` (`SetResult.toLExpr`), when it may be the result of the call at
    the result type of the annotation after `n` arguments (`SetResult.ok`). -/
@[expose] def setEval (G : @Lambda.Factory CoreLParams) (name : String) (n : Nat) :
    ConcreteEval CoreLParams := fun md ty args =>
  if args.length = n then
    match ty, setOpE G name ty ((setArgs G name args).map LExpr.eraseMetadata) with
    | some t, some x => if x.ok G (t.arrowResult n) then some (x.toLExpr md) else none
    | _, _ => none
  else none

/-- The names of the `Set` operations `setEval` evaluates. -/
@[expose] def setOpNames : List String :=
  ["Set.empty", "Set.contains", "Set.insert", "Set.remove", "Set.union", "Set.intersect",
    "Set.difference"]

/-- The `Set` operation a factory function is: its name, or the function it is a monomorphic copy
    of, when that is one of `setOpNames`. -/
@[expose] def setOpOf? (f : LFunc CoreLParams) : Option String :=
  [f.name.name, (Strata.DL.Util.FuncAttr.findMonoCopyOf f.attr).getD ""].find? (· ∈ setOpNames)

/-- A function of `G` with the evaluator `setEval` of the `Set` operation it is (`setOpOf?`), when
    it has neither an evaluator nor a body and is neither a constructor nor short-circuit; any
    other function as it is. -/
@[expose] def setsFunc (G : @Lambda.Factory CoreLParams) (f : LFunc CoreLParams) :
    LFunc CoreLParams :=
  match setOpOf? f with
  | some name =>
    if f.concreteEval = none ∧ f.body = none ∧ f.isConstr = false ∧
        Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = false then
      { f with concreteEval := some (setEval G name f.inputs.length) }
    else f
  | none => f

/-- The factory whose `Set` operations evaluate on set values: `G` with each function extended by
    `setsFunc G`. -/
@[expose] def extendSets (G : @Lambda.Factory CoreLParams) : @Lambda.Factory CoreLParams :=
  G.map (setsFunc G) fun f => by unfold setsFunc; split <;> (try split) <;> rfl

end -- public section
end Core
