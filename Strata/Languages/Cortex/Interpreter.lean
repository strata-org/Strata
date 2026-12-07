/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapDefaults
public import Strata.Languages.Cortex.HeapFactoryCheck
public import Strata.Languages.Cortex.Module
public import Strata.Languages.Cortex.TypeCheck
public import Strata.Languages.Cortex.Pipeline
public import Strata.Languages.Cortex.LowerDispatch
public import Strata.Languages.Cortex.LowerExceptions
public import Strata.Languages.Cortex.LowerComposites
public import Strata.Languages.Cortex.FieldCasts
public import Strata.Languages.Cortex.LowerGlobals
public import Strata.Languages.Cortex.LowerCTE
public import Strata.Languages.Core.Factory
public import Strata.Languages.Cortex.FloatFactory
public import Strata.Languages.Core.Program
public import Strata.Languages.Core.Interpreter
public import Strata.Languages.Core.StatementSemantics
public import Strata.DL.Imperative.InterpreterCall

namespace Cortex.Interp

open Lambda
open Imperative (Cmd InterpLang InterpEffects IStore IEnv ICFGConfig IEvent REvent REventArg
  HasBool HasFvar HasOldIdent CallArg CmdDefs ProcedureHeader)
open Imperative.Calls (CmdView stepCmdWith)

public section

abbrev LFactory := Lambda.Factory Core.CoreLParams

abbrev CortexExpression : Imperative.PureExpr := Core.Expression

@[expose] def exprFuel : Nat := 1000

@[expose] def isRefTy (prog : UnorderedProgram) (ty : Core.Expression.Ty) : Bool :=
  match (ty : LTy) with
  | .forAll [] (.tcons n []) => n.startsWith "$Any" || (prog.findComposite? n).isSome
  | _ => false

abbrev Store := IStore CortexExpression
abbrev Env := IEnv CortexExpression
abbrev Event := IEvent CortexExpression
abbrev EventArg := REventArg CortexExpression LFactory
abbrev Trace := List Event
abbrev Config := ICFGConfig Label IRCmd CortexExpression

@[expose] def Store.empty : Store := IStore.ofStore fun _ => none

structure Hdr where
  name : String
  inputs : List Core.Expression.Ident
  outputs : List Core.Expression.Ident
  deriving DecidableEq, Inhabited

instance : ProcedureHeader CortexExpression Hdr where
  name h := ⟨h.name, ()⟩
  inputParams h := h.inputs
  outputParams h := h.outputs

abbrev IProcedure := Imperative.Procedure CortexExpression IRCmd Hdr

instance : CmdDefs CortexExpression IRCmd where
  defs
    | .cmd (.init x _ _ _) => [x]
    | _ => []

inductive StopReason where
  | engine (reason : Imperative.StopReason)
  | lowering (msg : String)
  | typeError (msg : String)
  | notLowered (what : String)
  | exceptionsUnsupported
  | inoutArgumentMismatch (name : ProcName)
  | procedureWithoutBody (name : ProcName)
  | callWithoutBody (name : ProcName)
  | invalidDatatypes (msg : String)
  /-- A stop that a frontend placed where it has no model (`stopSummary?`). -/
  | stop (summary : String)
  /-- A heap command used a reference to no object: `noObject`, or an address that no
  allocation gave. -/
  | danglingReference
  /-- An element access at an index outside the array. -/
  | indexOutOfRange (index : Int) (length : Nat)
  /-- A `newArray` of a negative length. -/
  | negativeArrayLength (len : Int)
  /-- A `newArray` of a length over the interpreter's limit (`maxArrayLength`). -/
  | arrayLengthOverLimit (len : Int) (limit : Nat)
  /-- An element access at an element type that the array's type is not an array type of. -/
  | arrayTypeMismatch (elemTy : Core.Expression.Ty) (array : Lambda.LMonoTy)
  /-- A command that needs an array used an object that is not one. -/
  | notAnArray
  /-- An `instanceOfComponent` on an array whose elements are not references. -/
  | elementNotAReference (array : Lambda.LMonoTy)
  /-- A field access to an object that does not have the field. -/
  | missingField (field : FieldRef)
  /-- A read of a field of an object that holds no value: the field's type has no default
  (`initialFields`), and nothing was written to the field before. -/
  | uninitializedField (field : FieldRef)
  /-- An allocation of an array with elements of a type without a default value
  (`elemDefault`). -/
  | noDefault (msg : String)
  | at (md : MD) (r : StopReason)
  deriving Repr, Inhabited

@[expose] def StopReason.locate (md : MD) : StopReason → StopReason
  | r@(.at m inner) => if (Imperative.getFileRange m).isSome then r else .at md inner
  | r => .at md r

/-- The kinds of stop, each the start of a stop's summary, `<kind>: <detail>`. -/
def stopKinds : List String :=
  ["unsupported", "no-model", "implementation-defined", "dangling-reference", "resource-limit",
    "index-out-of-range", "negative-array-length", "array-type-mismatch"]

/-- The summary of the stop that an assertion or precondition `e` at `md` is: the literal `false` with a summary
that starts with a kind of stop. Any other `assert false` is an ordinary check, as Strata's exception lowerings use
it for an uncaught exception. -/
@[expose] def stopSummary? (e : Expr) (md : MD) : Option String :=
  if Core.eraseLocs e = HasBool.ff (P := Core.Expression) then
    md.getPropertySummary.filter fun s => stopKinds.any fun k => s.startsWith s!"{k}: "
  else none

/-- The heap of a run (`HState`), which the heap commands read and write. -/
class HeapEffects (m : Type → Type) where
  getHeap : m HState
  setHeap : HState → m Unit

variable {m : Type → Type} [Monad m] [InterpEffects CortexExpression m]
  [MonadExcept Imperative.StopReason m] [MonadExceptOf StopReason m]

@[expose] def stop {α : Type} (r : Imperative.StopReason) : m α := throw r

@[expose] def evalExpr (fuel : Nat) (f : LFactory) (σ : Store) (e : Expr) : m Expr :=
  match InterpLang.boundedEval (P := CortexExpression) fuel f σ.get e with
  | some v => pure v
  | none => stop .expressionDidNotEvaluate

@[expose] def setVar (σ : Store) (x : Core.Expression.Ident) (v : Expr) : m Store :=
  if (σ.get x).isSome then pure (σ.update x v)
  else stop .programSetTargetUndefined

@[expose] def chooseTyped (f : LFactory) (σ : Store) (ty : Core.Expression.Ty) : m Expr :=
  InterpEffects.choose (P := CortexExpression) f σ.get ty

def datatypeDefault (prog : UnorderedProgram) (n : String) (args : List LMonoTy := []) : Option Expr :=
  if n == LowerComposites.compositeTy && args.isEmpty then some noObject else
  prog.datatypes.find? (·.name == n) >>= fun d =>
    if d.typeArgs.length == args.length then
      (d.constrs.find? (·.args.isEmpty)).map fun c => (constrFunc (T := Core.CoreLParams) c d).opExpr
    else none

def defaultValue (prog : UnorderedProgram) (_f : LFactory) (ty : Core.Expression.Ty) (_n : Nat) : Option Expr :=
  match (ty : LTy) with
  | .forAll [] (.tcons "int" []) => some (.const Core.valueLoc (.intConst 0) : Core.Expression.Expr)
  | .forAll [] (.tcons "bool" []) => some (.const Core.valueLoc (.boolConst false) : Core.Expression.Expr)
  | .forAll [] (.tcons "string" []) =>
    some (.const Core.valueLoc (.strConst .smt Strata.SmtStr.empty) : Core.Expression.Expr)
  | .forAll [] (.tcons "cpString" []) =>
    some (.const Core.valueLoc (.strConst .codePoints (Strata.Str.StrOf.empty _)) : Core.Expression.Expr)
  | .forAll [] (.tcons "u16String" []) =>
    some (.const Core.valueLoc (.strConst .units (Strata.Str.StrOf.empty _)) : Core.Expression.Expr)
  | .forAll [] (.tcons "u8String" []) =>
    some (.const Core.valueLoc (.strConst .bytes (Strata.Str.StrOf.empty _)) : Core.Expression.Expr)
  | .forAll [] (.tcons "u32String" []) =>
    some (.const Core.valueLoc (.strConst .units32 (Strata.Str.StrOf.empty _)) : Core.Expression.Expr)
  | .forAll [] (.tcons "real" []) => some (.const Core.valueLoc (.rationalConst 0) : Core.Expression.Expr)
  | .forAll [] (.bitvec n) => some (.const Core.valueLoc (.bitvecConst n 0) : Core.Expression.Expr)
  | t@(.forAll [] (.tcons n [])) =>
    if isRefTy prog t then some noObject
    else datatypeDefault prog n
  | .forAll [] (.tcons n args) => datatypeDefault prog n args
  | _ => none

/-- Check that `v` is a reference to an object, one with a non-negative address: the run stops at
a reference with a negative address, `noObject`, which refers to no object
(`danglingReference`), and at a value that is not a reference. -/
@[expose] def liveRef (v : Expr) : m Unit :=
  match refAddr? v with
  | some _ => pure ()
  | none =>
    if (refAddrInt? v).isSome then throwThe StopReason .danglingReference else stop .illTypedValue

/-- The address and object of the reference `v` in `hs`: the run stops at a reference that refers
to no object, `noObject` or an address that no allocation gave (`danglingReference`). -/
@[expose] def deref (hs : HState) (v : Expr) : m (Nat × Obj) :=
  match refAddr? v with
  | none =>
    if (refAddrInt? v).isSome then throwThe StopReason .danglingReference else stop .illTypedValue
  | some a =>
    match hs.lookup a with
    | some o => pure (a, o)
    | none => throwThe StopReason .danglingReference

/-- The `int` that the value `v` is, if it is an integer literal. -/
@[expose] def intOf? : Expr → Option Int
  | .const _ (.intConst k) => some k
  | _ => none

/-- The `int` that `v` is, as an index or a length. -/
@[expose] def intValue (v : Expr) : m Int :=
  match intOf? v with
  | some k => pure k
  | none => stop .illTypedValue

/-- The monomorphic type `ty` is. -/
@[expose] def monoOf (ty : Core.Expression.Ty) : m Lambda.LMonoTy :=
  match LTy.toMonoType? (ty : LTy) with
  | some t => pure t
  | none => stop .illTypedValue

/-- The Boolean literal `b`. -/
@[expose] def boolLit (b : Bool) : Expr := if b then tt else ff

/-- The class or array type a type test against `ty` tests, which the interpreter runs on the
reference's tag. `LowerCTE` lowers a test against a constrained type before the run, and the
interpreter does not run a test against any other type. -/
@[expose] def testedTy? (prog : UnorderedProgram) (ty : Core.Expression.Ty) : Option Lambda.LMonoTy :=
  (LTy.toMonoType? (ty : LTy)).filter fun t =>
    (arrayElem? t).isSome || match t with
      | .tcons n [] => (prog.findComposite? n).isSome
      | _ => false

/-- Allocate `o` in the run's heap, at the type whose tag is named `tag`, and set `x` to the
reference. -/
@[expose] def allocTo [HeapEffects m] (σ : Store) (x : Core.Expression.Ident) (tag : TypeName)
    (o : Obj) : m Store := do
  let (hs, a) := (← HeapEffects.getHeap).alloc o
  let σ' ← setVar σ x (compositeRef a tag)
  HeapEffects.setHeap hs
  pure σ'

/-- The step of a Cortex command that is not a base command or a call: a cast, and the heap
commands, which read and write the run's heap (`HeapEffects`) with the functions of
`Cortex.HState`.

A type test (`instanceOf`, and the tested reference of `instanceOfComponent`) reads the
reference's tag and no heap, as the `instanceOf` rule of `Cortex.Semantics` does: a reference
carries the tag of its type from its allocation, or from the choice of a havoc'd reference. So a
reference with a non-negative address and a tag is tested by that tag whether or not the heap has
an object at its address, and only a reference to no object (a negative address) stops the run.
`instanceOfComponent` looks up the array, to learn its element type. -/
@[expose] def extCmd [HeapEffects m] (prog : UnorderedProgram) (fuel : Nat) (f : LFactory)
    (σ : Store) : IRCmd → m Store
  | .cast x _ e _ _ => do
    setVar σ x (← evalExpr fuel f σ e)
  | .new x c _ => do
    if (prog.findComposite? c).isNone then throwThe StopReason (.typeError s!"unknown class {c}")
    allocTo σ x c (newObject prog c)
  | .readField x o r _ => do
    let hs ← HeapEffects.getHeap
    let (a, ob) ← deref hs (← evalExpr fuel f σ o)
    match hs.readField? a r with
    | some w => setVar σ x w
    | none =>
      if declaresField prog ob.type r then throwThe StopReason (.uninitializedField r)
      else throwThe StopReason (.missingField r)
  | .writeField o r v _ => do
    let hs ← HeapEffects.getHeap
    let (a, ob) ← deref hs (← evalExpr fuel f σ o)
    let w ← evalExpr fuel f σ v
    if declaresField prog ob.type r then
      match hs.writeField? a r w with
      | some hs' => HeapEffects.setHeap hs'; pure σ
      | none => throwThe StopReason (.missingField r)
    else throwThe StopReason (.missingField r)
  | .instanceOf x o ty _ =>
    match testedTy? prog ty with
    | none => throwThe StopReason (.notLowered "instanceOf")
    | some t => do
      let v ← evalExpr fuel f σ o
      liveRef v
      match refTag? v with
      | some tag => setVar σ x (boolLit (tagIsSubtype prog (LowerComposites.arrayTypes prog) tag t))
      | none => stop .illTypedValue
  | .newArray x ety len _ => do
    let t ← monoOf ety
    if !(LowerComposites.arrayTypes prog).contains (arrayTy t) then
      throwThe StopReason (.typeError s!"unknown array type {arrayTy t}")
    let k ← intValue (← evalExpr fuel f σ len)
    if k < 0 then throwThe StopReason (.negativeArrayLength k)
    if k > maxArrayLength then throwThe StopReason (.arrayLengthOverLimit k maxArrayLength)
    match newArrayObject prog t k.toNat with
    | .error msg => throwThe StopReason (.noDefault msg)
    | .ok o => allocTo σ x (LowerComposites.arrayTag (arrayTy t)) o
  | .readElem x arr idx ety _ => do
    let hs ← HeapEffects.getHeap
    let (a, o) ← deref hs (← evalExpr fuel f σ arr)
    let i ← intValue (← evalExpr fuel f σ idx)
    let t ← monoOf ety
    if o.elems.isNone then throwThe StopReason .notAnArray
    if !(prog.isSubtypeTy o.type (arrayTy t)) then
      throwThe StopReason (.arrayTypeMismatch ety o.type)
    match hs.readElem? a i with
    | some w => setVar σ x w
    | none => throwThe StopReason (.indexOutOfRange i (o.length?.getD 0))
  | .writeElem arr idx v ety _ => do
    let hs ← HeapEffects.getHeap
    let (a, o) ← deref hs (← evalExpr fuel f σ arr)
    let i ← intValue (← evalExpr fuel f σ idx)
    let w ← evalExpr fuel f σ v
    let t ← monoOf ety
    if o.elems.isNone then throwThe StopReason .notAnArray
    if !(prog.isSubtypeTy o.type (arrayTy t)) then
      throwThe StopReason (.arrayTypeMismatch ety o.type)
    match hs.writeElem? a i w with
    | some hs' => HeapEffects.setHeap hs'; pure σ
    | none => throwThe StopReason (.indexOutOfRange i (o.length?.getD 0))
  | .arrayLength x arr _ => do
    let hs ← HeapEffects.getHeap
    let (a, _) ← deref hs (← evalExpr fuel f σ arr)
    match hs.length? a with
    | some n => setVar σ x (intLit n)
    | none => throwThe StopReason .notAnArray
  | .instanceOfComponent x obj arr _ => do
    let hs ← HeapEffects.getHeap
    let (_, ao) ← deref hs (← evalExpr fuel f σ arr)
    let ov ← evalExpr fuel f σ obj
    match arrayElem? ao.type with
    | none => throwThe StopReason .notAnArray
    | some et =>
      if !isRefElem prog (prog.componentOf et) then
        throwThe StopReason (.elementNotAReference ao.type)
      liveRef ov
      match refTag? ov with
      | some tag =>
        setVar σ x (boolLit (tagIsSubtype prog (LowerComposites.arrayTypes prog) tag
          (prog.componentOf et)))
      | none => stop .illTypedValue
  | _ => pure σ

@[expose] def callArgs (p : Procedure) (lhs : List Core.Expression.Ident)
    (args : List Expr) : Option (List (CallArg CortexExpression)) :=
  let ins := p.inputs.map Prod.fst
  let outs := p.outputs.map Prod.fst
  if ins.length != args.length || outs.length != lhs.length then none
  else merge (ins.zip args) (outs.zip lhs)
where
  merge : List (Core.Expression.Ident × Expr) → List (Core.Expression.Ident × Core.Expression.Ident) →
      Option (List (CallArg CortexExpression))
    | [], os => some (os.map fun (_, x) => .outArg x)
    | (n, a) :: is, os =>
      match os.findIdx? (·.1 == n) with
      | some j =>
        match os.drop j, a with
        | (_, x) :: after, .fvar _ y _ =>
          if x == y then
            (merge is after).map fun rest =>
              ((os.take j).map fun (_, z) => CallArg.outArg (P := CortexExpression) z) ++
                [CallArg.inoutArg (P := CortexExpression) x] ++ rest
          else none
        | _, _ => none
      | none => (merge is os).map (CallArg.inArg (P := CortexExpression) a :: ·)

/-- Whether a call to `p` fails the run at once: `p` has no body to run, and no precondition of it marks a stop. -/
@[expose] def callsWithoutBody (p : Procedure) : Bool :=
  p.body.isNone && (p.requires.findSome? fun pre => stopSummary? pre.cond pre.md).isNone

@[expose] def view [HeapEffects m] (prog : UnorderedProgram) : IRCmd → CmdView CortexExpression IRCmd Hdr m
  | .cmd c =>
    -- A stop ends the run here, rather than continuing on values a frontend invented.
    match c with
    | .assert _ e md => match stopSummary? e md with
      | some s => .ext fun _ _ => throwThe StopReason (.stop s)
      | none => .base c
    | _ => .base c
  | .call lhs n args md =>
    match prog.findProcedure? n with
    | none => .call n (args.map (CallArg.inArg (P := CortexExpression)) ++
        lhs.map (CallArg.outArg (P := CortexExpression))) md some
    | some p =>
      if callsWithoutBody p then .ext fun _ _ => throwThe StopReason (.callWithoutBody n) else
      match callArgs p lhs args with
      | some cas => .call n cas md some
      | none => .ext fun _ _ => throwThe StopReason (.inoutArgumentMismatch n)
  | .virtualCall .. => .ext fun _ _ => throwThe StopReason (.notLowered "virtualCall")
  | .throw _ _ => .ext fun _ _ => throwThe StopReason .exceptionsUnsupported
  | c => .ext fun fuel env => do
    pure (.done (← extCmd prog fuel env.factory env.store c))

/-- A free precondition becomes a `Free` check, assumed at a call and not checked; any other
precondition a `Default` one. -/
@[expose] def preAttr (pre : Precondition) : Imperative.CheckAttr :=
  if pre.free then .Free else .Default

@[expose] def ensuresChecks (p : Procedure) : ListMap String (Imperative.Check CortexExpression) :=
  ListMap.ofList ((p.ensures.zip (postconditionLabels (p.ensures.map (·.label)))).map fun (post, label) =>
    (label, ({ expr := post.cond, md := post.md, attr := if post.free then .Free else .Default }
      : Imperative.Check CortexExpression)))

@[expose] def calleeTable (prog : UnorderedProgram) (n : String) : Option IProcedure :=
  (prog.findProcedure? n).map fun p =>
    let body := (p.body.getD { cfg := { entry := "$none", blocks := [] }, handlers := [] }).cfg
    -- A call checks the callee's other preconditions, then stops at its first command, without running the callee.
    let body := match p.requires.findSome? (fun pre => stopSummary? pre.cond pre.md) with
      | none => body
      | some s =>
        let entry := freshLabel "$stop" (body.blocks.map (·.1))
        let marker : Cortex.LBlock :=
          { cmds := [.cmd (.assert "$stop" HasBool.ff ((.empty : MD).withPropertySummary s))],
            transfer := .goto body.entry }
        { entry, blocks := (entry, marker) :: body.blocks }
    { header := { name := p.name, inputs := p.inputs.map Prod.fst,
                  outputs := p.outputs.map Prod.fst }
      spec := { preconditions := ListMap.ofList ((p.requires.zipIdx.filter fun (pre, _) =>
                    (stopSummary? pre.cond pre.md).isNone).map fun (pre, i) =>
                  (s!"requires_{i}", ({ expr := pre.cond, md := pre.md, attr := preAttr pre }
                    : Imperative.Check CortexExpression)))
                postconditions := ensuresChecks p }
      body := .cfg body false }

@[expose] def locatedAt {α : Type} (md : MD) (x : m α) : m α :=
  tryCatchThe StopReason x fun e => throwThe StopReason (e.locate md)

@[expose] def stepper [HeapEffects m] (prog : UnorderedProgram) :
    Imperative.StepCmdM CortexExpression IRCmd m :=
  fun fuel env c =>
    locatedAt (IRCmd.md c) (stepCmdWith (view prog) (fun c x => locatedAt (IRCmd.md c) x)
      (calleeTable prog) .execute Imperative.defaultMaxCallDepth fuel env c)

/-- The first source location the run reaches from `cmds` and then `tr`: the passes that lower a program add commands
and jumps without one, as the prologue of an entry, which runs before its first command. A jump without a location
to one block is followed there, at most `n` blocks deep. -/
@[expose] def firstLocated (g : Cortex.LCFG) :
    Nat → List IRCmd → Imperative.DetTransferCmd Label Core.Expression → MD
  | n, cmds, tr =>
    match cmds.find? (fun c => (Imperative.getFileRange (IRCmd.md c)).isSome) with
    | some c => IRCmd.md c
    | none =>
      match n, tr with
      | n + 1, .condGoto _ lt lf md =>
        if (Imperative.getFileRange md).isNone && lt == lf then
          match List.lookup lt g.blocks with
          | some blk => firstLocated g n blk.cmds blk.transfer
          | none => md
        else md
      | _, .condGoto _ _ _ md | _, .finish md => md

/-- Where the run in `c` goes on: its next command, or its block's transfer, the first of them with a source
location. -/
@[expose] def nextMd : Config → MD
  | .atBlock g t _ =>
    match List.lookup t g.blocks with
    | some blk => firstLocated g g.blocks.length blk.cmds blk.transfer
    | none => .empty
  | .inBlock g _ cmds tr _ => firstLocated g g.blocks.length cmds tr
  | .terminal _ => .empty

/-- Run `cfgc` until it ends or `fuel` runs out, each step at `fuel`. -/
@[expose] def runCFG (step : Imperative.StepCmdStoreM CortexExpression IRCmd m) (fuel : Nat)
    (cfgc : Config) : m Config :=
  go fuel cfgc
where
  /-- Step with `n` fuel left, each step at the bound `fuel`, the fuel the run starts with. -/
  go : Nat → Config → m Config
    | n, cfgc =>
      match cfgc with
      | .terminal _ => pure cfgc
      | _ =>
        match n with
        -- Out of fuel: the stop is where the run would have gone on; in a callee, which Core's call rule runs, the call.
        | 0 => locatedAt (nextMd cfgc) (throw .replayFuelExhausted)
        | n + 1 => do
          let next ← match cfgc with
            | .inBlock _ _ [] (.condGoto _ _ _ md) _ =>
              locatedAt md (Imperative.stepInterpCFG step fuel cfgc)
            | _ => Imperative.stepInterpCFG step fuel cfgc
          go n next

abbrev Oracle := LFactory → Core.Expression.Ty → Nat → Option Expr

structure HostState where
  trace : Array Event := #[]
  choices : Nat := 0
  /-- The heap of the run. -/
  hs : HState := {}

abbrev HostM := ReaderT Oracle (ExceptT StopReason (StateM HostState))

instance : MonadExceptOf Imperative.StopReason HostM where
  throw r := throwThe StopReason (.engine r)
  tryCatch x h := tryCatchThe StopReason x fun e =>
    match e with
    | .engine r => h r
    | e => throwThe StopReason e

instance : InterpEffects CortexExpression HostM where
  choose rf _ ty := do
    let oracle ← read
    let n ← modifyGetThe HostState fun st => (st.choices, { st with choices := st.choices + 1 })
    match oracle rf ty n with
    | some v =>
      let ops := InterpLang.ops (P := CortexExpression)
      if ops.isValue rf v && ops.hasType rf v ty then pure v
      else throwThe Imperative.StopReason .illTypedValue
    | none => throwThe Imperative.StopReason .oracleExhausted
  emit ev := modifyThe HostState fun st => { st with trace := st.trace.push ev }

instance : HeapEffects HostM where
  getHeap := return (← getThe HostState).hs
  setHeap hs := modifyThe HostState fun st => { st with hs }

structure RunResult where
  final : Config
  trace : Trace

/-- The functions an expression of `prog` may call: Core's, the floating-point ones, those of
the program's datatypes and the program's own. The datatypes are registered by groups of mutually
recursive ones (`Ordering.checkedDatatypeGroups`), as `TypeCheck.context` registers them, so that
the eliminator of a datatype has the same type in the checker and in the evaluator, and a datatype
name declared twice is refused. -/
def programFactory (prog : UnorderedProgram) : Except Strata.Message LFactory := do
  let F ← Lambda.Factory.addFactory Core.Factory FloatFactory.factory
  let gs ← (Ordering.checkedDatatypeGroups prog.datatypes).mapError Strata.Message.fromString
  let F ← gs.foldlM (init := F) fun F g => do
    Lambda.Factory.addFactory F (← Lambda.genBlockFactory (T := Core.CoreLParams) g)
  Lambda.Factory.addFactory F (Lambda.Factory.ofArray prog.functions.toArray)

def isEntry (p : Procedure) : Bool :=
  match p.md.findElem Imperative.MetaData.interpretEntry with
  | some { value := .switch true, .. } => true
  | _ => false

/-- The CFG an entry procedure runs: when `globalInit` is nonempty, the body's CFG with a fresh
entry block in front, which runs the `globalInit` commands and then jumps to the body's entry;
otherwise the body's CFG unchanged. -/
@[expose] def entryCfg (prog : UnorderedProgram) (body : Body) :
    Imperative.DetCFG Core.Expression IRCmd :=
  if prog.globalInit.isEmpty then body.cfg else
    let entry := freshLabel "$globalsEntry" (body.cfg.blocks.map (·.1))
    let initBlock : Cortex.LBlock :=
      { cmds := prog.globalInit.map .cmd, transfer := .goto body.cfg.entry }
    { entry := entry, blocks := (entry, initBlock) :: body.cfg.blocks }

/-- Start `p` as the program's entry: its frame has no caller to take the globals from, so
the globals are defined by running `globalInit` first, in a block in front of the body. -/
def startProc (prog : UnorderedProgram) (f : LFactory) (fuel : Nat) (p : Procedure) : HostM Config := do
  match p.body with
  | none => throwThe StopReason (.procedureWithoutBody p.name)
  | some body =>
    let outs ← (p.outputs.map Prod.snd).mapM (chooseTyped f Store.empty)
    let σ₀ := Store.empty.bindPositional (p.outputs.map Prod.fst) outs
    let g := entryCfg prog body
    runCFG (stepper prog).toStore fuel (.atBlock g g.entry { store := σ₀, factory := f })

def invariantsAsAsserts (b : Body) : Body :=
  { b with
    cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
      let checks : List IRCmd := b.invariants.flatMap fun inv =>
        if inv.header == l then
          inv.invariants.zipIdx.map fun ((name, e), i) => .cmd (.assert name e (inv.mds.getD i .empty))
        else []
      (l, { blk with cmds := checks ++ blk.cmds }) }
    invariants := [] }

def lower (prog : UnorderedProgram) : Except String UnorderedProgram := do
  let prog := prog.mapProcedures fun p => { p with body := p.body.map invariantsAsAsserts }
  let typed ← match ← runPasses (sharedPasses true ++ interpreterPasses) (.unordered prog) with
    | .unordered p => pure p
    | .ordered _ => throw "the shared passes gave an ordered program"
  let prog ← (LowerCTE.runTests true true typed).mapError (s!"LowerCTE: {·}")
  return eraseArrays prog

/-- The functions of `prog` that a run may evaluate: those whose names the program uses outside
its functions (`ProgramNames.usedOps`), and those that the body, an axiom, a precondition or the
measure of such a function names, transitively. A worklist over the names: each name enters the
set once and is expanded once, so the time is linear in the size of `prog`. -/
def usedFunctions (prog : UnorderedProgram) : Std.HashSet String :=
  let callees : Std.HashMap String (List String) := prog.functions.foldl (init := {}) fun m f =>
    m.insert f.name.name (f.toFunc.exprs.flatMap ProgramNames.opsOfExpr ++ m.getD f.name.name [])
  let push (ns : List String) (acc : List String × Std.HashSet String) :=
    ns.foldl (init := acc) fun (w, s) n => if s.contains n then (w, s) else (n :: w, s.insert n)
  let roots := ProgramNames.usedOps { prog with functions := [] }
  -- Every name is pushed at most once, so the number of pushes bounds the iterations.
  let rec go : Nat → List String × Std.HashSet String → Std.HashSet String
    | fuel + 1, (n :: work, seen) => go fuel (push (callees.getD n []) (work, seen))
    | _, (_, seen) => seen
  go (callees.fold (fun k _ l => k + l.length) roots.length) (push roots ([], {}))

/-- The refusal of a function that a run may evaluate (`usedFunctions`) whose input or output has
a reference type (a class, a `$Any…` type or an array type, `TypeCheck.eraseMono`). The lowering
rewrites the `$Any…` types of a function's signature to `$Composite` (`LowerCompositesRef`,
`ConcretizeRef`), but keeps its class and array types, which the lowered program's references,
values of `$Composite`, do not have. The signature of a function over a `$Any…` type does
type-check after that rewrite, and the refusal covers it too: it refuses every type that erases
to one that mentions `$Composite`, which is wider than the typing reason. A function that no run
evaluates is not refused. -/
def refuseRefFunctions (prog : UnorderedProgram) : Except String Unit :=
  let used := usedFunctions prog
  (prog.functions.filter (used.contains ·.name.name)).forM fun f =>
    (f.inputs.map (·.2) ++ [f.output]).forM fun t =>
      if (TypeCheck.eraseMono .lowered prog t).getTyConstructors.contains TypeCheck.Form.lowered.ref
      then throw s!"function {f.name.name}: the interpreter does not run a function over the \
        reference type {Std.format t}"
      else pure ()

def prepare (prog : UnorderedProgram) : Except StopReason UnorderedProgram := do
  (refuseRefFunctions prog).mapError StopReason.typeError
  let prog ← (lower prog).mapError StopReason.lowering
  let prog ← (TypeCheck.run .lowered prog).mapError StopReason.typeError
  unless Concretized.check prog do
    throw (.invalidDatatypes "the lowered program does not declare $Composite with $MkComposite, \
      and $TypeTag with a tag for each class and array type and for $NoObject")
  return prog

/-- Run `name` of a prepared program as its entry: how the run ended, and the trace up to there, also when a stop
ended it. -/
def runPreparedTraced (prog : UnorderedProgram) (fuel : Nat) (name : ProcName) : Except StopReason Config × Trace :=
  match prog.findProcedure? name with
  | none => (.error (.procedureWithoutBody name), [])
  | some p =>
    if p.body.isNone then (.error (.procedureWithoutBody p.name), []) else
    match programFactory prog with
    | .error e => (.error (.invalidDatatypes e.message), [])
    | .ok lf =>
      let oracle : Oracle := match TypeCheck.context .lowered prog with
        | .ok C => fun lf ty n => (defaultValue prog lf ty n).map fun v =>
            (TypeCheck.annotate .lowered prog C [] v (LTy.toMonoType? (ty : LTy))).toOption.getD v
        | .error _ => defaultValue prog
      let (r, st) := (((startProc prog lf fuel p).run oracle).run).run {}
      (r, st.trace.toList)

def runPrepared (prog : UnorderedProgram) (fuel : Nat) (name : ProcName) : Except StopReason RunResult :=
  match runPreparedTraced prog fuel name with
  | (.ok c, trace) => .ok { final := c, trace }
  | (.error e, _) => .error e

def runEntry (prog : UnorderedProgram) (fuel : Nat) (p : Procedure) : Except StopReason RunResult := do
  if p.body.isNone then throw (.procedureWithoutBody p.name)
  runPrepared (← prepare prog) fuel p.name

def evalsTo (a : EventArg) (b : Bool) : Bool :=
  match InterpLang.boundedEval (P := CortexExpression) exprFuel a.factory a.store a.expr with
  | some v => InterpLang.boolLit? (P := CortexExpression) v == some b
  | none => false

def unevaluated : Trace → Nat
  | [] => 0
  | .assert a :: rest =>
    (if evalsTo a true || evalsTo a false then 0 else 1) + unevaluated rest
  | _ :: rest => unevaluated rest

def failures : Trace → List (MD × String)
  | [] => []
  | .assert a :: rest =>
    if evalsTo a false then
      ((a.metadata : MD), (((a.metadata : MD).getPropertySummary).getD "assertion")) :: failures rest
    else failures rest
  | .assume _ :: rest => failures rest
  | .cover _ :: rest => failures rest

end

end Cortex.Interp
