/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapDefaults
public import Strata.Languages.Cortex.Module
public import Strata.Languages.Cortex.Ordering
public import Strata.Languages.Core.Factory
public import Strata.Languages.Cortex.FloatFactory
public import Strata.Languages.Core.Program
import all Strata.DL.Lambda.FactoryProps

/-!
# The direct Cortex interpreter (for debugging)

A Cortex interpreter with its own heap and exceptions, not connected to Core's semantics; no
pipeline runs it, and one test (`CortexConstrainedFields.lean`) compares it with `Cortex.Interp`.
`interpretProgramDirect` runs it after the cleanup, LowerDispatch, LowerGlobals, FieldCasts, the
witness writes of constrained fields (`withWitnessWrites`) and LowerCTE, to compare a run with
`Cortex.Interp`: a difference points at the lowering passes `Cortex.Interp` runs and this
interpreter does not. These passes differ from the interpreter route's in that `LowerGlobals` runs
before `FieldCasts`, LowerCTE is `runWith true` instead of `runTests`, there is no `noObjectPass`
(this interpreter's reference to no object is the integer `-1`), and no shared pass runs beyond the
cleanup and LowerDispatch. `LowerGlobals` passes each global as an in-out parameter named like the
global, so the run takes the names of the globals before `LowerGlobals` (`lowered`): after a call
that raises, the caller gets back the in-out results of those parameters, as a raised call copies
the globals back in the relation (`CallProc.raised`), and keeps every other target.
-/

namespace Cortex.DirectInterp

open Imperative hiding Trace Event EventArg
open Lambda

public section

abbrev LFactory := Lambda.Factory Core.CoreLParams

abbrev Val := LocExpr

abbrev Store := Core.Expression.Ident → Option Val

@[expose] def Store.empty : Store := fun _ => none

@[expose] def Store.update (σ : Store) (x : Core.Expression.Ident) (v : Val) : Store :=
  fun y => if y = x then some v else σ y

structure EventArg where
  factory : LFactory
  store : Store
  label : String
  expr : Expr
  metadata : MD

inductive Event where
  | assert : EventArg → Event
  | check : EventArg → Event
  | assume : EventArg → Event
  | cover : EventArg → Event

abbrev Trace := List Event

@[expose] def emittedEvents : Cmd CortexExpression → LFactory → Store → Trace
  | .assert label expr metadata, f, σ => [.assert { factory := f, store := σ, label, expr, metadata }]
  | .check label expr metadata, f, σ => [.check { factory := f, store := σ, label, expr, metadata }]
  | .assume label expr metadata, f, σ => [.assume { factory := f, store := σ, label, expr, metadata }]
  | .cover label expr metadata, f, σ => [.cover { factory := f, store := σ, label, expr, metadata }]
  | .init .., _, _ | .set .., _, _ => []

@[expose] def exprFuel : Nat := 1000

@[expose] def evalPure (f : LFactory) (σ : Store) (e : Expr) : Option Val :=
  match LocExpr.toCore? e with
  | some c =>
    match LExpr.eval exprFuel f (fun x => (σ x).bind LocExpr.toCore?) c with
    | (v, .value true) => some (LocExpr.ofCore v)
    | _ => none
  | none => none

inductive StopReason where
  | fuelExhausted
  | noChoice
  | missingBlock (label : Label)
  | expressionDidNotEvaluate
  | expressionWasNotBoolean
  | unknownProcedure (name : ProcName)
  | procedureWithoutBody (name : ProcName)
  | unknownComposite (name : TypeName)
  | unknownField (field : FieldRef)
  | notAReference
  | unsupportedLocation
  | danglingReference
  | missingObjectField (field : FieldRef)
  | illTypedValue
  | notAValue
  | undefinedVariable
  | variableAlreadyDefined
  | variableNotDefined
  | arityMismatch
  | aliasedResults
  | exceptionWithoutType
  | calleeDidNotTerminate (name : ProcName)
  | invalidDatatypes (msg : String)
  | notAnArray
  | negativeArrayLength (len : Int)
  | arrayLengthOverLimit (len : Int) (limit : Nat)
  | indexOutOfRange (index : Int) (length : Nat)
  | elementTypeMismatch (elemTy : Core.Expression.Ty) (array : LMonoTy)
  | elementNotAReference (array : LMonoTy)
  /-- A command this interpreter does not run. -/
  | unsupported (what : String)
  /-- `r`, located at `md` (`StopReason.locate`). -/
  | at (md : MD) (r : StopReason)
  deriving Repr, Inhabited

/-- `r`, located at `md` unless it is already located at a command with a source range: an error in a callee
keeps the callee's command. -/
@[expose] def StopReason.locate (md : MD) : StopReason → StopReason
  | r@(.at m inner) => if (Imperative.getFileRange m).isSome then r else .at md inner
  | r => .at md r

class Effects (m : Type → Type) where
  emit : Trace → m Unit
  choose : LFactory → Core.Expression.Ty → m Val

@[expose] def isValueC (f : LFactory) (v : Core.Expression.Expr) : Bool :=
  LExpr.isValue f v

@[expose] def isValue (f : LFactory) (v : Val) : Bool :=
  match LocExpr.toCore? v with
  | some c => isValueC f c
  | none => false

@[expose] def isRefExprC (e : Core.Expression.Expr) : Bool :=
  match e with
  | .const _ (.intConst _) => true
  | _ => false

@[expose] def isRefExpr (e : Val) : Bool :=
  match LocExpr.toCore? e with
  | some c => isRefExprC c
  | none => false

/-- Whether the values of type `ty` are references: an `$Any` type, a composite or an array
type. -/
@[expose] def isRefTy (prog : UnorderedProgram) (ty : Core.Expression.Ty) : Bool :=
  match (ty : LTy) with
  | .forAll [] (.tcons n []) => n.startsWith "$Any" || (prog.findComposite? n).isSome
  | .forAll [] t => (arrayElem? t).isSome
  | _ => false

/-- The type of the objects that a variable of type `ty` refers to, when `ty` is a composite
or an array type. -/
@[expose] def objectTy? (prog : UnorderedProgram) (ty : Core.Expression.Ty) : Option LMonoTy :=
  match (ty : LTy) with
  | .forAll [] (.tcons n []) => if (prog.findComposite? n).isSome then some (.tcons n []) else none
  | .forAll [] t => if (arrayElem? t).isSome then some t else none
  | _ => none

@[expose] def coreHasTypeC (f : LFactory) (v : Core.Expression.Expr) (ty : Core.Expression.Ty) : Bool :=
  isValueC f v &&
    match LTy.toMonoType? (ty : LTy), LExpr.typeCheck [] v with
    | some a, some b => a == b
    | _, _ => false

@[expose] def hasTypeC (prog : UnorderedProgram) (f : LFactory) (v : Core.Expression.Expr)
    (ty : Core.Expression.Ty) : Bool :=
  coreHasTypeC f v ty || (isRefTy prog ty && isRefExprC v && isValueC f v) ||
    (isValueC f v &&
      match _h : FactoryG.callOfLFunc f v true, (ty : LTy) with
      | some (_, args, fn), .forAll [] (.tcons n []) =>
        fn.isConstr && fn.typeArgs.isEmpty && fn.output == .tcons n [] &&
          args.length == fn.inputs.length &&
          ((args.attach.zip fn.inputs.values).all fun (⟨a, _ha⟩, aty) =>
            hasTypeC prog f a (.forAll [] aty))
      | _, _ => false)
termination_by v.sizeOf
decreasing_by exact FactoryG.callOfLFunc_smaller (T := Core.CoreLParams) _h a _ha

@[expose] def coreHasType (f : LFactory) (v : Val) (ty : Core.Expression.Ty) : Bool :=
  match LocExpr.toCore? v with
  | some c => coreHasTypeC f c ty
  | none => false

@[expose] def hasType (prog : UnorderedProgram) (f : LFactory) (v : Val) (ty : Core.Expression.Ty) : Bool :=
  match LocExpr.toCore? v with
  | some c => hasTypeC prog f c ty
  | none => false

@[expose] def typeOf? (f : LFactory) (v : Val) : Option Core.Expression.Ty :=
  if isValue f v then
    match (LocExpr.toCore? v).bind (LExpr.typeCheck []) with
    | some t => if LTy.toMonoType? (LTy.forAll [] t) == some t then some (LTy.forAll [] t) else none
    | none => none
  else none

structure IEnv where
  store : Store
  heap : Heap
  factory : LFactory
  next : Nat
  tys : Core.Expression.Ident → Option Core.Expression.Ty := fun _ => none

inductive IConfig where
  | atBlock : Body → Label → IEnv → IConfig
  | inBlock : Body → Label → List IRCmd → TransferCmd Label CortexExpression → IEnv → IConfig
  | terminal : IEnv → IConfig
  | raised : IEnv → Val → MD → IConfig

structure CmdResult where
  store : Store
  heap : Heap
  next : Nat
  outcome : Outcome

variable {m : Type → Type} [Monad m] [Effects m] [MonadExcept StopReason m]

@[expose] def evalExpr (f : LFactory) (σ : Store) (e : Expr) : m Val :=
  match evalPure f σ e with
  | some v => pure v
  | none => throw .expressionDidNotEvaluate

@[expose] def initVar (σ : Store) (x : Core.Expression.Ident) (v : Val) : m (Store) :=
  if (σ x).isNone then pure (σ.update x v) else throw .variableAlreadyDefined

@[expose] def setVar (σ : Store) (x : Core.Expression.Ident) (v : Val) : m (Store) :=
  if (σ x).isSome then pure (σ.update x v) else throw .variableNotDefined

@[expose] def chooseTyped (prog : UnorderedProgram) (f : LFactory) (ty : Core.Expression.Ty) : m Val := do
  let v ← Effects.choose f ty
  if hasType prog f v ty then pure v else throw .illTypedValue

@[expose] def storedTyOk (prog : UnorderedProgram) (f : LFactory) (σ : Store) (x : Core.Expression.Ident) (v : Val) : Bool :=
  match σ x with
  | some prev =>
    match typeOf? f prev with
    | some ty => hasType prog f v ty
    | none => false
  | none => false

@[expose] def evalBaseCmd (prog : UnorderedProgram) (f : LFactory) (σ : Store) (tys : Core.Expression.Ident → Option Core.Expression.Ty) :
    Cmd CortexExpression → m (Store)
  | .init x ty (.det e) _ => do
    let v ← evalExpr f σ e
    if hasType prog f v ty then initVar σ x v else throw .illTypedValue
  | .init x ty .nondet _ => do
    let v ← chooseTyped prog f ty
    initVar σ x v
  | .set (.var x) (.det e) _ => do
    let v ← evalExpr f σ e
    if storedTyOk prog f σ x v then setVar σ x v else throw .illTypedValue
  | .set (.field ..) _ _ | .set (.elem ..) _ _ | .set (.stateAt ..) _ _ =>
    throw .unsupportedLocation
  | .set (.var x) .nondet _ => do
    match (tys x).orElse fun _ => (σ x).bind (typeOf? f) with
    | some ty =>
      let v ← chooseTyped prog f ty
      if storedTyOk prog f σ x v then setVar σ x v else throw .illTypedValue
    | none => throw .illTypedValue
  | c@(.assert ..) | c@(.check ..) | c@(.assume ..) | c@(.cover ..) => do
    Effects.emit (emittedEvents c f σ)
    pure σ

@[expose] def deref (h : Heap) (v : Val) : m (Nat × Obj) :=
  match getRef? v with
  | none => throw .notAReference
  | some a =>
    match h a with
    | some o => pure (a, o)
    | none => throw .danglingReference

/-- The monomorphic type that `ty` is. -/
@[expose] def monoTy (ty : Core.Expression.Ty) : m LMonoTy :=
  match LTy.toMonoType? (ty : LTy) with
  | some t => pure t
  | none => throw .illTypedValue

/-- The elements of the array that `v` refers to, with the object and its address. The run
stops when the object is not an array, or when its type is not a subtype of `Array elemTy`. -/
@[expose] def derefArray (prog : UnorderedProgram) (h : Heap) (v : Val) (elemTy : Option Core.Expression.Ty) :
    m (Nat × Obj × Array Val) := do
  let (a, o) ← deref h v
  match o.elems with
  | some elts =>
    match elemTy with
    | some t =>
      if prog.isSubtypeTy o.type (arrayTy (← monoTy t)) then pure (a, o, elts)
      else throw (.elementTypeMismatch t o.type)
    | none => pure (a, o, elts)
  | none => throw .notAnArray

/-- The `int` that `v` is, as an array index or length. -/
@[expose] def intValue (v : Val) : m Int :=
  match v with
  | .const _ (.intConst k) => pure k
  | _ => throw .illTypedValue

/-- The fields of an object of type `ty`: those of every composite that `ty` is a subtype of. -/
@[expose] def objectFieldRefs (prog : UnorderedProgram) (ty : LMonoTy) : List FieldRef :=
  prog.composites.flatMap fun c =>
    if prog.isSubtypeTy ty (tcon c.name) then c.fields.map fun fd => ⟨c.name, fd.name⟩ else []

@[expose] def chooseFields (prog : UnorderedProgram) (f : LFactory) :
    List FieldRef → m (List (FieldRef × Val))
  | [] => pure []
  | r :: rs => do
    match prog.findField? r with
    | some d =>
      let v ← chooseTyped prog f d.ty
      let vs ← chooseFields prog f rs
      pure ((r, v) :: vs)
    | none => throw (.unknownField r)

@[expose] def freshObject (prog : UnorderedProgram) (f : LFactory) (ty : LMonoTy) : m (Obj) := do
  let vals ← chooseFields prog f (objectFieldRefs prog ty)
  pure { type := ty
         fields := fun r =>
           if prog.isSubtypeTy ty (tcon r.owner) && (prog.findField? r).isSome then vals.lookup r else none }

@[expose] def evalArgs (f : LFactory) (σ : Store) : List Expr → m (List Val)
  | [] => pure []
  | e :: es => do
    if (HasFvars.getFvars (P := CortexExpression) e).all (fun x => (σ x).isSome) then
      let v ← evalExpr f σ e
      let vs ← evalArgs f σ es
      pure (v :: vs)
    else throw .undefinedVariable

@[expose] def readValues (f : LFactory) (σ : Store) : List Core.Expression.Ident → m (List Val)
  | [] => pure []
  | x :: xs =>
    match σ x with
    | some v =>
      if isValue f v then do
        let vs ← readValues f σ xs
        pure (v :: vs)
      else throw .notAValue
    | none => throw .variableNotDefined

@[expose] def initStates (σ : Store) : List Core.Expression.Ident → List Val → m (Store)
  | [], [] => pure σ
  | x :: xs, v :: vs => do
    let σ' ← initVar σ x v
    initStates σ' xs vs
  | _, _ => throw .arityMismatch

@[expose] def updateStates (σ : Store) : List Core.Expression.Ident → List Val → m (Store)
  | [], [] => pure σ
  | x :: xs, v :: vs => do
    let σ' ← setVar σ x v
    updateStates σ' xs vs
  | _, _ => throw .arityMismatch

@[expose] def chooseValues (prog : UnorderedProgram) (f : LFactory) : List Core.Expression.Ty → m (List Val)
  | [] => pure []
  | ty :: tys => do
    let v ← chooseTyped prog f ty
    let vs ← chooseValues prog f tys
    pure (v :: vs)

@[expose] def callFrame (prog : UnorderedProgram) (f : LFactory) (σ : Store) (p : Procedure)
    (args : List Expr) : m (Store) := do
  let gnames := prog.globals.map Prod.fst
  let gvals ← readValues f σ gnames
  let σG ← initStates Store.empty gnames gvals
  let ins ← evalArgs f σ args
  let σI ← initStates σG (p.inputs.map Prod.fst) ins
  let fresh := p.outputs.filter fun (x, _) => !p.inputs.any (·.1 == x)
  let outs ← chooseValues prog f (fresh.map Prod.snd)
  initStates σI (fresh.map Prod.fst) outs

@[expose] def globalsBack (prog : UnorderedProgram) (f : LFactory) (σ σEnd : Store) :
    m (Store) := do
  let gnames := prog.globals.map Prod.fst
  let gvals ← readValues f σEnd gnames
  updateStates σ gnames gvals

@[expose] def paramTys (p : Procedure) (x : Core.Expression.Ident) : Option Core.Expression.Ty :=
  (p.inputs ++ p.outputs).lookup x

/-- `x`, whose error is located at `md` (`StopReason.locate`). -/
@[expose] def locatedAt {α : Type} (md : MD) (x : m α) : m α :=
  tryCatch x fun e => throw (e.locate md)

@[expose] def stepWith (prog : UnorderedProgram) (evalCmd : IEnv → IRCmd → m CmdResult) :
    IConfig → m (IConfig)
  | .atBlock b t ρ =>
    match List.lookup t b.cfg.blocks with
    | some blk => pure (.inBlock b t blk.cmds blk.transfer ρ)
    | none => throw (.missingBlock t)
  | .inBlock b t (c :: cs) tr ρ => locatedAt (IRCmd.md c) do
    let r ← evalCmd ρ c
    let tys := match c with
      | .cmd (.init x ty _ _) => fun y => @ite _ (y = x) (Core.CoreIdentDec y x) (some ty) (ρ.tys y)
      | _ => ρ.tys
    let ρ' : IEnv := { ρ with store := r.store, heap := r.heap, next := r.next, tys }
    match r.outcome with
    | .normal => pure (.inBlock b t cs tr ρ')
    | .exn v =>
      match dynType r.heap v with
      | none => throw .exceptionWithoutType
      | some ty =>
        match b.handlerFor? prog t ty with
        | some hd => pure (.atBlock b hd.target { ρ' with store := r.store.update hd.binder v })
        | none => pure (.raised ρ' v (IRCmd.md c))
  | .inBlock b _ [] (.condGoto e lt lf md) ρ => locatedAt md do
    match evalPure ρ.factory ρ.store e with
    | some v =>
      if (LocExpr.toCore? v).map Core.eraseLocs = some (HasBool.tt (P := Core.Expression)) then pure (.atBlock b lt ρ)
      else if (LocExpr.toCore? v).map Core.eraseLocs = some (HasBool.ff (P := Core.Expression)) then pure (.atBlock b lf ρ)
      else throw .expressionWasNotBoolean
    | none => throw .expressionDidNotEvaluate
  | .inBlock b _ [] (.nondetGoto lt lf md) ρ => locatedAt md do
    let v ← chooseTyped prog ρ.factory (HasBool.boolTy (P := Core.Expression))
    if (LocExpr.toCore? v).map Core.eraseLocs = some (HasBool.tt (P := Core.Expression)) then pure (.atBlock b lt ρ)
    else if (LocExpr.toCore? v).map Core.eraseLocs = some (HasBool.ff (P := Core.Expression)) then pure (.atBlock b lf ρ)
    else throw .expressionWasNotBoolean
  | .inBlock _ _ [] (.finish _) ρ => pure (.terminal ρ)
  | .terminal ρ => pure (.terminal ρ)
  | .raised ρ v md => pure (.raised ρ v md)

/-- The check of precondition `pre` at a call at `callMd`: located at the call,
with the precondition's property summary. -/
@[expose] def preconditionMd (callMd : MD) (pre : Precondition) : MD :=
  match pre.md.getPropertySummary with
  | some s => callMd.pushElem Imperative.MetaData.propertySummary (.msg s)
  | none => callMd

/-- Give each output of composite type a fresh object, allocated as `new`
allocates it, and each output of array type a fresh array without elements.
The other outputs keep their values. -/
@[expose] def freshOutputs (prog : UnorderedProgram) (ρ : IEnv) :
    List (Core.Expression.Ident × Core.Expression.Ty) → m IEnv
  | [] => pure ρ
  | (x, ty) :: rest =>
    match objectTy? prog ty with
    | some t => do
      let o ← freshObject prog ρ.factory t
      let o := if (arrayElem? t).isSome then { o with elems := some #[] } else o
      let σ' ← setVar ρ.store x (mkRef ρ.next)
      freshOutputs prog { ρ with store := σ', heap := ρ.heap.update ρ.next o, next := ρ.next + 1 } rest
    | none => freshOutputs prog ρ rest

/-- Call procedure `n`. The callee starts in the frame that `callFrame` builds,
in which every output holds a value from `Effects.choose`. Its preconditions
are checked in that frame, each located at the call.

The interpreter executes: a callee with a body runs that body, an opaque one
(`Body.isOpaque`) included, as Core's interpreter does under `CallMode.execute`.
The relation, like verification, reads a call of an opaque callee by its contract.

A procedure without a body returns from that frame at once, with one change:
each output of composite type that is not also an input gets a fresh object, so
the caller can read and write the fields of the result, and each such output of
array type gets a fresh array of length 0. Every other output
keeps its value: the chosen one, or the argument for an output that is also an
input, which is how a lowered global passes through the call. That includes an
output of an `$Any` type, which names no composite to allocate.
The objects that exist before the call and the globals are left as they are.
This is one of the behaviours such a procedure can have, not all of them: a
real callee could return other values, write the heap or throw, so what the
caller computes from the results can differ from a run against the real
callee. -/
@[expose] def callProc (prog : UnorderedProgram) (lowered : List Core.Expression.Ident) (runBody : IConfig → m (IConfig)) (ρ : IEnv)
    (lhs : List Core.Expression.Ident) (n : ProcName) (args : List Expr) (callMd : MD) : m CmdResult := do
  match prog.findProcedure? n with
  | none => throw (.unknownProcedure n)
  | some p =>
    let σ₀ ← callFrame prog ρ.factory ρ.store p args
    for pre in p.requires do
      let label := s!"requires_{p.name}"
      let md := preconditionMd callMd pre
      Effects.emit (emittedEvents (if pre.free then .assume label pre.cond md
        else .check label pre.cond md) ρ.factory σ₀)
    let ρ₀ : IEnv :=
      { store := σ₀, heap := ρ.heap, factory := ρ.factory, next := ρ.next, tys := paramTys p }
    let final ← match p.body with
      | some body => runBody (.atBlock body body.cfg.entry ρ₀)
      | none => do
        let ρ₁ ← freshOutputs prog ρ₀ (p.outputs.filter fun (x, _) => !p.inputs.any (·.1 == x))
        pure (.terminal ρ₁)
    match final with
    | .terminal ρE =>
      if lhs.Nodup then
        let outs ← readValues ρ.factory ρE.store (p.outputs.map Prod.fst)
        let σG ← globalsBack prog ρ.factory ρ.store ρE.store
        let σ' ← updateStates σG lhs outs
        pure ⟨σ', ρE.heap, ρE.next, .normal⟩
      else throw .aliasedResults
    | .raised ρE v _ =>
      unless lhs.Nodup do throw .aliasedResults
      let σ' ← globalsBack prog ρ.factory ρ.store ρE.store
      let inouts := (lhs.zip (p.outputs.map Prod.fst)).filter fun (_, o) =>
        lowered.contains o && p.inputs.any (·.1 == o)
      let vals ← readValues ρ.factory ρE.store (inouts.map Prod.snd)
      let σ' ← updateStates σ' (inouts.map Prod.fst) vals
      pure ⟨σ', ρE.heap, ρE.next, .exn v⟩
    | _ => throw (.calleeDidNotTerminate n)

def datatypeDefault (prog : UnorderedProgram) (n : String) : Option Val :=
  prog.datatypes.find? (·.name == n) >>= fun d =>
    if d.typeArgs.isEmpty then
      (d.constrs.find? (·.args.isEmpty)).map fun c => LocExpr.ofCore (constrFunc (T := Core.CoreLParams) c d).opExpr
    else none

def defaultValue (prog : UnorderedProgram) (_f : LFactory) (ty : Core.Expression.Ty) (_n : Nat) : Option Val :=
  match (ty : LTy) with
  | .forAll [] (.tcons "int" []) => some (.const Core.valueLoc (.intConst 0) : Val)
  | .forAll [] (.tcons "bool" []) => some (.const Core.valueLoc (.boolConst false) : Val)
  | .forAll [] (.tcons "string" []) =>
    some (.const Core.valueLoc (.strConst .smt Strata.SmtStr.empty) : Val)
  | .forAll [] (.tcons "cpString" []) =>
    some (.const Core.valueLoc (.strConst .codePoints (Strata.Str.StrOf.empty _)) : Val)
  | .forAll [] (.tcons "u16String" []) =>
    some (.const Core.valueLoc (.strConst .units (Strata.Str.StrOf.empty _)) : Val)
  | .forAll [] (.tcons "u8String" []) =>
    some (.const Core.valueLoc (.strConst .bytes (Strata.Str.StrOf.empty _)) : Val)
  | .forAll [] (.tcons "u32String" []) =>
    some (.const Core.valueLoc (.strConst .units32 (Strata.Str.StrOf.empty _)) : Val)
  | .forAll [] (.tcons "real" []) => some (.const Core.valueLoc (.rationalConst 0) : Val)
  | .forAll [] (.bitvec n) => some (.const Core.valueLoc (.bitvecConst n 0) : Val)
  | t@(.forAll [] (.tcons n [])) =>
    if isRefTy prog t then some (.const Core.valueLoc (.intConst (-1)) : Val)
    else datatypeDefault prog n
  | t => if isRefTy prog t then some (.const Core.valueLoc (.intConst (-1)) : Val) else none

mutual

@[expose] def evalCmd (prog : UnorderedProgram) (lowered : List Core.Expression.Ident) : Nat → IEnv → IRCmd → m CmdResult
  | _, ρ, .writeField obj r rhs _ => do
    let v ← evalExpr ρ.factory ρ.store obj
    let (a, o) ← deref ρ.heap v
    if (o.fields r).isSome then
      let w ← evalExpr ρ.factory ρ.store rhs
      match prog.findField? r with
      | some d =>
        if hasType prog ρ.factory w d.ty then
          pure ⟨ρ.store, ρ.heap.update a (o.setField r w), ρ.next, .normal⟩
        else throw .illTypedValue
      | none => throw (.unknownField r)
    else throw (.missingObjectField r)
  | _, ρ, .cmd (.set (.var x) (.det (.read _ (.field obj r) _)) _) => do
    let v ← evalExpr ρ.factory ρ.store obj
    let (_, o) ← deref ρ.heap v
    match o.fields r with
    | some w =>
      let σ' ← setVar ρ.store x w
      pure ⟨σ', ρ.heap, ρ.next, .normal⟩
    | none => throw (.missingObjectField r)
  | _, ρ, .cmd c => do
    let σ' ← evalBaseCmd prog ρ.factory ρ.store ρ.tys c
    pure ⟨σ', ρ.heap, ρ.next, .normal⟩
  | _, ρ, .cast x t e mode md => do
    let v ← evalExpr ρ.factory ρ.store e
    let σ' ← setVar ρ.store x v
    let p? := match mode with
      | .check => pred prog.constrained t (mkFvar x.name) (checkedOnly := true)
      | .assume => (readTyOf prog.constrained (readOkSyntax (prog.composites.map (·.name))) t).bind
          fun u => pred prog.constrained u (mkFvar x.name)
    match p? with
    | some p =>
      let c : Cmd CortexExpression := match mode with
        | .check => .check s!"constraint_{t}" p md
        | .assume => .assume s!"constraint_{t}" p md
      Effects.emit (emittedEvents c ρ.factory σ')
    | none => pure ()
    pure ⟨σ', ρ.heap, ρ.next, .normal⟩
  | _, _, .new _ _ (_ :: _) _ => throw (.unsupported "new with initializers")
  | _, ρ, .new x ty [] _ => do
    if (prog.findComposite? ty).isSome then
      let o ← freshObject prog ρ.factory (tcon ty)
      let σ' ← setVar ρ.store x (mkRef ρ.next)
      pure ⟨σ', ρ.heap.update ρ.next o, ρ.next + 1, .normal⟩
    else throw (.unknownComposite ty)
  | _, ρ, .instanceOf x obj ty _ => do
    let t ← monoTy ty
    let v ← evalExpr ρ.factory ρ.store obj
    let (_, o) ← deref ρ.heap v
    let σ' ← setVar ρ.store x (if prog.isSubtypeTy o.type t then HasBool.tt (P := CortexExpression) else HasBool.ff (P := CortexExpression))
    pure ⟨σ', ρ.heap, ρ.next, .normal⟩
  | _, ρ, .newArray x ety len _ => do
    let et ← monoTy ety
    let k ← intValue (← evalExpr ρ.factory ρ.store len)
    if k < 0 then throw (.negativeArrayLength k) else
    if k > maxArrayLength then throw (.arrayLengthOverLimit k maxArrayLength) else
    -- Every element starts at the default of the element type's values, whatever the choice
    -- oracle is.
    match defaultValue prog ρ.factory (mono (valueTy prog.constrained et)) 0 with
    | none => throw .noChoice
    | some d =>
      let o ← freshObject prog ρ.factory (arrayTy et)
      let σ' ← setVar ρ.store x (mkRef ρ.next)
      pure ⟨σ', ρ.heap.update ρ.next { o with elems := some (Array.replicate k.toNat d) }, ρ.next + 1, .normal⟩
  | _, ρ, .readElem x arr i ty _ => do
    let (_, _, elts) ← derefArray prog ρ.heap (← evalExpr ρ.factory ρ.store arr) (some ty)
    let k ← intValue (← evalExpr ρ.factory ρ.store i)
    match (if 0 ≤ k then elts[k.toNat]? else none) with
    | some w =>
      let σ' ← setVar ρ.store x w
      pure ⟨σ', ρ.heap, ρ.next, .normal⟩
    | none => throw (.indexOutOfRange k elts.size)
  | _, ρ, .writeElem arr i rhs ty _ => do
    let (a, o, elts) ← derefArray prog ρ.heap (← evalExpr ρ.factory ρ.store arr) (some ty)
    let k ← intValue (← evalExpr ρ.factory ρ.store i)
    if 0 ≤ k && k.toNat < elts.size then
      let w ← evalExpr ρ.factory ρ.store rhs
      if hasType prog ρ.factory w (mono (valueTy prog.constrained (← monoTy ty))) then
        pure ⟨ρ.store, ρ.heap.update a { o with elems := some (elts.setIfInBounds k.toNat w) }, ρ.next, .normal⟩
      else throw .illTypedValue
    else throw (.indexOutOfRange k elts.size)
  | _, ρ, .arrayLength x arr _ => do
    let (_, _, elts) ← derefArray prog ρ.heap (← evalExpr ρ.factory ρ.store arr) none
    let σ' ← setVar ρ.store x (intLit elts.size)
    pure ⟨σ', ρ.heap, ρ.next, .normal⟩
  | _, ρ, .instanceOfComponent x obj arr _ => do
    let (_, a, _) ← derefArray prog ρ.heap (← evalExpr ρ.factory ρ.store arr) none
    match arrayElem? a.type with
    | none => throw .notAnArray
    | some et =>
      let ct := prog.componentOf et
      if isRefTy prog (mono ct) then
        let (_, o) ← deref ρ.heap (← evalExpr ρ.factory ρ.store obj)
        let σ' ← setVar ρ.store x (if prog.isSubtypeTy o.type ct then HasBool.tt (P := CortexExpression) else HasBool.ff (P := CortexExpression))
        pure ⟨σ', ρ.heap, ρ.next, .normal⟩
      else throw (.elementNotAReference a.type)
  | _, ρ, .throw e _ => do
    let v ← evalExpr ρ.factory ρ.store e
    pure ⟨ρ.store, ρ.heap, ρ.next, .exn v⟩
  | _, _, .snapshot .. => throw (.unsupported "snapshot")
  | 0, _, .call _ _ _ _ | 0, _, .virtualCall _ _ _ _ _ => throw .fuelExhausted
  | fuel + 1, ρ, .call lhs n args md => callProc prog lowered (run prog lowered fuel) ρ lhs n args md
  | fuel + 1, ρ, .virtualCall lhs owner meth args md => do
    let recv ← match args with
      | r :: _ => evalExpr ρ.factory ρ.store r
      | [] => throw .arityMismatch
    let (_, o) ← deref ρ.heap recv
    callProc prog lowered (run prog lowered fuel) ρ lhs (prog.dispatch owner meth o.type) args md

@[expose] def run (prog : UnorderedProgram) (lowered : List Core.Expression.Ident) : Nat → IConfig → m (IConfig)
  | _, .terminal ρ => pure (.terminal ρ)
  | _, .raised ρ v md => pure (.raised ρ v md)
  | 0, _ => throw .fuelExhausted
  | fuel + 1, c => do
    let c' ← stepWith prog (fun ρ cmd => evalCmd prog lowered fuel ρ cmd) c
    run prog lowered fuel c'

end

abbrev HostM :=
  ReaderT (LFactory → Core.Expression.Ty → Nat → Option Val) (StateT (Trace × Nat) (Except StopReason))

instance : Effects HostM where
  emit es := modify fun (t, n) => (t ++ es, n)
  choose f ty := do
    let oracle ← read
    let (t, n) ← get
    set (t, n + 1)
    match oracle f ty n with
    | some v => pure v
    | none => throw .noChoice

@[expose] def runHost (prog : UnorderedProgram) (lowered : List Core.Expression.Ident) (fuel : Nat) (oracle : LFactory → Core.Expression.Ty → Nat → Option Val)
    (c : IConfig) : Except StopReason (IConfig × Trace) :=
  match ((run prog lowered fuel c : HostM IConfig).run oracle).run ([], 0) with
  | .ok (c', (t, _)) => .ok (c', t)
  | .error e => .error e

/-- The factory of the program's datatypes, registered by groups of mutually recursive ones
(`Ordering.checkedDatatypeGroups`), as `TypeCheck.context` registers them, over Core's functions
and the floating-point ones. A datatype name declared twice is refused. -/
def programFactory (prog : UnorderedProgram) : Except Strata.Message LFactory := do
  let F ← Lambda.FactoryG.addFactory Core.Factory FloatFactory.factory
  let gs ← (Ordering.checkedDatatypeGroups prog.datatypes).mapError Strata.Message.fromString
  gs.foldlM (init := F) fun F g => do
    Lambda.FactoryG.addFactory F (← Lambda.genBlockFactory (T := Core.CoreLParams) g)


def isEntry (p : Procedure) : Bool :=
  match p.md.findElem Imperative.MetaData.interpretEntry with
  | some { value := .switch true, .. } => true
  | _ => false

/-- Start `p` as the program's entry: its frame has no caller to take the globals from, so
the globals are defined by running `globalInit` first, in a block in front of the body. -/
def startProc (prog : UnorderedProgram) (lowered : List Core.Expression.Ident) (f : LFactory) (fuel : Nat) (p : Procedure) : HostM IConfig := do
  match p.body with
  | none => throw (.procedureWithoutBody p.name)
  | some body =>
    let outs ← chooseValues prog f (p.outputs.map Prod.snd)
    let σ₀ ← initStates Store.empty (p.outputs.map Prod.fst) outs
    let entry := freshLabel "$globalsEntry" (body.cfg.blocks.map (·.1))
    let initBlock : Cortex.LBlock := { cmds := prog.globalInit.map .cmd, transfer := .jump body.cfg.entry }
    let body := if prog.globalInit.isEmpty then body else
      { body with cfg := { entry := entry, blocks := (entry, initBlock) :: body.cfg.blocks } }
    run prog lowered fuel (.atBlock body body.cfg.entry
      { store := σ₀, heap := fun _ => none, factory := f, next := 0, tys := paramTys p })

def runEntry (prog : UnorderedProgram) (lowered : List Core.Expression.Ident) (fuel : Nat) (p : Procedure) :
    Except StopReason (IConfig × Trace) :=
  match programFactory prog with
  | .error e => .error (.invalidDatatypes e.message)
  | .ok f =>
    match ((startProc prog lowered f fuel p).run (defaultValue prog)).run ([], 0) with
    | .ok (c, (t, _)) => .ok (c, t)
    | .error e => .error e

def evalsTo (a : EventArg) (b : Bool) : Bool :=
  match evalPure a.factory a.store a.expr with
  | some v => decide ((LocExpr.toCore? v).map Core.eraseLocs = some (if b then HasBool.tt (P := Core.Expression) else HasBool.ff (P := Core.Expression)))
  | none => false

def unevaluated : Trace → Nat
  | [] => 0
  | .assert a :: rest | .check a :: rest =>
    (if evalsTo a true || evalsTo a false then 0 else 1) + unevaluated rest
  | .assume _ :: rest | .cover _ :: rest => unevaluated rest

def failures : Trace → List (MD × String)
  | [] => []
  | .assert a :: rest | .check a :: rest =>
    if evalsTo a false then
      ((a.metadata : MD), (((a.metadata : MD).getPropertySummary).getD "assertion")) :: failures rest
    else failures rest
  | .assume _ :: rest => failures rest
  | .cover _ :: rest => failures rest

end

end Cortex.DirectInterp
