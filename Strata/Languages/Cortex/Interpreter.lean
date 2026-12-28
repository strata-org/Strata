/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapDefaults
public import Strata.Languages.Cortex.ExpressionInterp
public import Strata.Languages.Cortex.Module
public import Strata.Languages.Cortex.TypeCheck
public import Strata.Languages.Cortex.Pipeline
public import Strata.Languages.Cortex.LowerExceptions
public import Strata.Languages.Cortex.LowerComposites
public import Strata.Languages.Cortex.LowerGlobals
public import Strata.Languages.Core.Factory
public import Strata.Languages.Cortex.FloatFactory
public import Strata.Languages.Core.Program
public import Strata.Languages.Core.Interpreter
public import Strata.Languages.Core.StatementSemantics
public import Strata.DL.Imperative.InterpreterCall
public import Strata.Languages.Cortex.Semantics

/-! # The Cortex interpreter

A run of a Cortex program as it is, on Core's interpreter, with only the lowering of its time binders
(`lowerStamps`) and its unspecified values (`withOpaqueValues`): Core's call
stepper (`Calls.stepCmdWith`) steps each command through Cortex's view of it (`viewWith`), and calls
through Cortex's call protocol (`Calls.CallProtocol` of `HostM`), which passes the globals in and
out of a callee and runs a callee's body under Cortex's driver (`runCFG`). The driver runs each
command of a block with its constraint checks (`Sem.Fr.blockCmds`), with every reference type
erased to `$Composite` (`eraseIRCmd`), and routes an exception (`StopReason.raised`) to
the handler that catches it, out of the procedure, or to the end of the procedure after the failed
check that it is not uncaught (`route`). The heap is the run's `HState`, in the monad's state; a
reference is a value `$MkComposite(address, tag)` of the datatype `$Composite`, which the
interpreter's factory declares (`programFactory`). A read of a state other than the current one (`old`, a
snapshot label) reads the state that the run recorded for it (`HeapEffects.takeSnapshot`): the body records its
entry state when it starts, a `snapshot` command records the state at its point, and a return releases the records
of the body and of its calls (`releaseAtReturns`).
-/

namespace Cortex.Interp

open Lambda
open Imperative (Cmd InterpLang InterpEffects IStore IEnv ICFGConfig IEvent REvent REventArg
  stepBaseCmdStore HasBool HasFvar HasOldIdent CallArg CmdDefs ProcedureHeader)
open Imperative.Calls (CmdView stepCmdWith)

public section

abbrev LFactory := Lambda.Factory Core.CoreLParams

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
    | .snapshot l _ => [labelIdent l heapIdent]
    | _ => []

inductive StopReason where
  | engine (reason : Imperative.StopReason)
  /-- A time binder that `lowerStamps` leaves: the run does not evaluate it. -/
  | lowering (msg : String)
  | typeError (msg : String)
  | notLowered (what : String)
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
  /-- A command used an unspecified value (`opaqueValue`) in a way the value would decide: `what` says which. -/
  | implementationDefined (what : String)
  /-- A thrown exception, the value `v`, on its way to a handler: it leaves a callee with the values
  `globals` of the globals the call copies back (`Sem.callGlobals`). It is not a stop of the run
  until it leaves the entry procedure. -/
  | raised (v : Expr) (globals : List (Core.Expression.Ident × Expr))
  | at (md : MD) (r : StopReason)
  deriving Repr, Inhabited

@[expose] def StopReason.locate (md : MD) : StopReason → StopReason
  | r@(.raised ..) => r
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
  if (LocExpr.toCore? e).map Core.eraseLocs = some (HasBool.ff (P := Core.Expression)) then
    md.getPropertySummary.filter fun s => stopKinds.any fun k => s.startsWith s!"{k}: "
  else none

/-- The heap of a run (`HState`), which the heap commands read and write, and the states the
run records for the time stamps other than `current` (`snapshot`). -/
class HeapEffects (m : Type → Type) where
  getHeap : m HState
  setHeap : HState → m Unit
  /-- Record the store `σ` with the current heap, and give the index of the record. -/
  takeSnapshot : Imperative.RStore CortexExpression → m Nat
  /-- The store and the heap recorded at the index `k`, if any. -/
  getSnapshot : Nat → m (Option (Imperative.RStore CortexExpression × HState))
  /-- Drop the records from the index `k` on. -/
  releaseSnapshots : Nat → m Unit

/-- The label of the state that the interpreter records at the start of each body, which the
time stamp `entry` reads. No snapshot of a program has it, since a front end's labels are
identifiers. -/
@[expose] def entryLabel : String := "$entry"

/-- The label of the `snapshot` that `prepare` places at each return of a body that records its
entry state (`releaseAtReturns`): it records nothing, and drops the record of the entry state and
every later one, those of the body and of the calls it made. No snapshot of a program has it. -/
@[expose] def releaseLabel : String := "$release"

/-- The label of the recorded state that the time stamp `t` reads: none for `current`. -/
@[expose] def stampLabel? : StateLabel → Option String
  | .entry => some entryLabel
  | .current => none
  | .custom l => some l

/-- The variable of a body's store that holds the index of the record of its snapshot `l`. -/
@[expose] def snapIndexVar (l : String) : Core.Expression.Ident := labelIdent l heapIdent

/-- The target of the `i`-th read of an annotation that a time binder bound to the label `l`
hoists in front of the annotation (`lowerStamps`): the read reads the state recorded under `l`. -/
@[expose] def atTarget (l : String) (i : Nat) : Core.Expression.Ident := ⟨s!"$at{i}:{l}", ()⟩

/-- The label of the recorded state that a read into `x` reads: `l` for `atTarget l i`. -/
@[expose] def atLabel? (x : Core.Expression.Ident) : Option String :=
  match x.name.toList with
  | '$' :: 'a' :: 't' :: rest =>
    match rest.span Char.isDigit with
    | (_ :: _, ':' :: l) => some (String.ofList l)
    | _ => none
  | _ => none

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
      (d.constrs.find? (·.args.isEmpty)).map fun c => LocExpr.ofCore (constrFunc (T := Core.CoreLParams) c d).opExpr
    else none

/-- The default value of `ty` if its values are literals. -/
@[expose] def literalDefault (ty : Core.Expression.Ty) : Option Expr :=
  match (ty : LTy) with
  | .forAll [] (.tcons "int" []) => some (.const Core.valueLoc (.intConst 0) : LocExpr)
  | .forAll [] (.tcons "bool" []) => some (.const Core.valueLoc (.boolConst false) : LocExpr)
  | .forAll [] (.tcons "string" []) =>
    some (.const Core.valueLoc (.strConst .smt Strata.SmtStr.empty) : LocExpr)
  | .forAll [] (.tcons "cpString" []) =>
    some (.const Core.valueLoc (.strConst .codePoints (Strata.Str.StrOf.empty _)) : LocExpr)
  | .forAll [] (.tcons "u16String" []) =>
    some (.const Core.valueLoc (.strConst .units (Strata.Str.StrOf.empty _)) : LocExpr)
  | .forAll [] (.tcons "u8String" []) =>
    some (.const Core.valueLoc (.strConst .bytes (Strata.Str.StrOf.empty _)) : LocExpr)
  | .forAll [] (.tcons "u32String" []) =>
    some (.const Core.valueLoc (.strConst .units32 (Strata.Str.StrOf.empty _)) : LocExpr)
  | .forAll [] (.tcons "real" []) => some (.const Core.valueLoc (.rationalConst 0) : LocExpr)
  | .forAll [] (.bitvec n) => some (.const Core.valueLoc (.bitvecConst n 0) : LocExpr)
  | _ => none

/-- One if `ty` is `int`, `real` or a bitvector type, a divisor where the default is not; else the default. -/
@[expose] def literalOne (ty : Core.Expression.Ty) : Option Expr :=
  match (ty : LTy) with
  | .forAll [] (.tcons "int" []) => some (.const Core.valueLoc (.intConst 1) : LocExpr)
  | .forAll [] (.tcons "real" []) => some (.const Core.valueLoc (.rationalConst 1) : LocExpr)
  | .forAll [] (.bitvec n) => some (.const Core.valueLoc (.bitvecConst n 1) : LocExpr)
  | _ => literalDefault ty

def defaultValue (prog : UnorderedProgram) (_f : LFactory) (ty : Core.Expression.Ty) (_n : Nat) : Option Expr :=
  (literalDefault ty).orElse fun _ =>
    match (ty : LTy) with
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
reference's tag. It does not run a test against any other type. -/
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

/-- The constructor of the unspecified values of type `ty` (`opaqueValue`). -/
@[expose] def opaqueCtor (ty : LMonoTy) : String := s!"$opaque:{mangle ty}"

/-- The function that a value of `tag` applies to the keys (`opaqueValue`). It has no body, so an application of it
does not evaluate. -/
@[expose] def opaqueKeys (tag : String) : String := s!"$opaqueKeys:{tag}"

/-- The value of type `ty` of `tag`, a function without a body, at `keys`, each with its type: `opaqueCtor ty` applied to
a function whose body applies `opaqueKeys tag` to the keys. Its operators are annotated with their types, as no type
checker runs after it. The function makes it a value (`Lambda.LExpr.isValue`), as Core does not
evaluate under a binder. Core decides it equal to another value only when that is the same, of the same tag and keys
(`Lambda.LExpr.eql`), and gets stuck at any other use of it. -/
@[expose] def opaqueValue (ty : LMonoTy) (tag : String) (keys : List (Core.CoreExpr × LMonoTy)) :
    Core.CoreExpr :=
  let op (n : String) (t : LMonoTy) : Core.CoreExpr := .op Core.coreLoc ⟨n, ()⟩ (some t)
  .app Core.coreLoc (op (opaqueCtor ty) (.arrow (.arrow .int .bool) ty))
    (.abs Core.coreLoc "_" (some .int)
      (Lambda.LExpr.mkApp Core.coreLoc (op (opaqueKeys tag) (keys.foldr (fun (_, t) r => .arrow t r) .bool))
        (keys.map (·.1))))

/-- The tag of `v`, if `v` is an unspecified value (`opaqueValue`). -/
@[expose] def opaqueTag? (v : Expr) : Option String :=
  match v with
  | .app _ (.op _ c _) (.abs _ _ _ body) =>
    if c.name.startsWith "$opaque:" then
      match getLFuncCall body with
      | (.op _ k _, _) => (k.name.dropPrefix? (opaqueKeys "")).map (·.toString)
      | _ => none
    else none
  | _ => none

/-- `e` with each of the largest subexpressions whose values at `σ` are unspecified, such as a variable that holds one
or the application of a function without a body (`unspecifiedFunction`), replaced by `g` of its value. -/
@[expose] partial def mapUnspecified {m : Type → Type} [Monad m] (fuel : Nat) (f : LFactory)
    (σ : Core.Expression.Ident → Option Expr) (g : Expr → m Expr) (e : Expr) : m Expr :=
  match (InterpLang.boundedEval (P := CortexExpression) fuel f σ e).filter (opaqueTag? · |>.isSome) with
  | some v => g v
  | none =>
    let go := mapUnspecified fuel f σ g
    match e with
    | .app md a b => return .app md (← go a) (← go b)
    | .eq md a b => return .eq md (← go a) (← go b)
    | .ite md c t e => return .ite md (← go c) (← go t) (← go e)
    | .read md (.field o r) ty => return .read md (.field (← go o) r) ty
    | .read md (.elem a i) ty => return .read md (.elem (← go a) (← go i)) ty
    | .abs md n ty b => return .abs md n ty (← go b)
    | .quant md k n ty t b => return .quant md k n ty (← go t) (← go b)
    | e => pure e

/-- The tags of the unspecified values `e` uses at `σ` (`mapUnspecified`). When `f` has no `opaqueKeys` function
(`withOpaqueValues`), there are none, and nothing is evaluated. -/
@[expose] def unspecifiedIn (fuel : Nat) (f : LFactory) (σ : Core.Expression.Ident → Option Expr) (e : Expr) :
    List String :=
  if f.toArray.any (·.name.name.startsWith (opaqueKeys "")) then
    (mapUnspecified (m := StateM (List String)) fuel f σ (fun v => do modify (· ++ (opaqueTag? v).toList); pure v) e
      |>.run []).2
  else []

/-- The operands of each `==` in `e`, outer ones first. -/
@[expose] partial def comparisons : Expr → List (Expr × Expr)
  | .eq _ a b => (a, b) :: comparisons a ++ comparisons b
  | .app _ f a => comparisons f ++ comparisons a
  | .read _ (.field o _) _ => comparisons o
  | .read _ (.elem a i) _ => comparisons a ++ comparisons i
  | .ite _ c t e => comparisons c ++ comparisons t ++ comparisons e
  | _ => []

/-- Why a use of `e` at `σ` is stuck, if `e` evaluates with each unspecified value it uses (`unspecifiedIn`) replaced by
its type's default, or with each replaced by one (`literalOne`): the first comparison of unspecified values that it
leaves undecided, or else the tag of the first unspecified value. -/
@[expose] def unspecifiedUse? (fuel : Nat) (f : LFactory)
    (σ : Core.Expression.Ident → Option Expr) (e : Expr) : Option String := do
  let tag ← (unspecifiedIn fuel f σ e).head?
  let evaluatesWith (lit : Core.Expression.Ty → Option Expr) : Bool := Option.isSome do
    InterpLang.boundedEval (P := CortexExpression) fuel f σ
      (← mapUnspecified fuel f σ (fun v => InterpLang.typeOf (P := CortexExpression) f v >>= lit) e)
  guard (evaluatesWith literalDefault || evaluatesWith literalOne)
  let eval := fun a => InterpLang.boundedEval (P := CortexExpression) fuel f σ a
  let undecided := fun (a, b) => do
    if (eval (.eq Core.coreLoc a b)).isSome then none else return (← eval a >>= opaqueTag?, ← eval b >>= opaqueTag?)
  match (comparisons e).findSome? undecided with
  | some (ta, tb) =>
    if ta != tb then some s!"{ta} and {tb} are unspecified" else some s!"{ta} of different keys may collide"
  | none => some s!"{tag} is unspecified"

/-- Why a step that evaluates `es` in order is stuck at a use of an unspecified value that would decide it
(`unspecifiedUse?`): the step is stuck at the first of them that does not evaluate at `σ` or whose value is unspecified,
such as an index. -/
@[expose] def stuckUse? (fuel : Nat) (f : LFactory) (σ : Core.Expression.Ident → Option Expr) (es : List Expr) :
    Option String :=
  (es.find? fun a => match InterpLang.boundedEval (P := CortexExpression) fuel f σ a with
    | none => true
    | some v => (opaqueTag? v).isSome).bind (unspecifiedUse? fuel f σ)

/-- `x`, in which a step stuck at a use of an unspecified value that would decide it (`stuckUse?`) stops the run
(`implementationDefined`). -/
@[expose] def stopAtUnspecified {α : Type} (fuel : Nat) (f : LFactory)
    (σ : Core.Expression.Ident → Option Expr) (es : List Expr) (x : m α) : m α :=
  tryCatch x fun e =>
    match e with
    | .expressionDidNotEvaluate | .illTypedValue =>
      match stuckUse? fuel f σ es with
      | some w => throwThe StopReason (.implementationDefined w)
      | none => throw e
    | e => throw e

/-- The recorded state that a read into `x` reads: for a hoisted read of a time binder bound to
the label `l` (`atLabel? x`), the record whose index the store holds in `snapIndexVar l`; none
for any other read, and for a label whose snapshot the body has not taken, which reads the current
state, as the relation does (`Stamps.bind`). An index that is not an integer, or one without a
record, stops the run. -/
@[expose] def snapshotFor [HeapEffects m] (σ : Store) (x : Core.Expression.Ident) :
    m (Option (Imperative.RStore CortexExpression × HState)) :=
  match atLabel? x with
  | none => pure none
  | some l =>
    match σ.get (snapIndexVar l) with
    | none => pure none
    | some v =>
      match intOf? v with
      | none => throwThe StopReason (.notLowered s!"the snapshot {l}")
      | some k => do
        match ← HeapEffects.getSnapshot k.toNat with
        | some s => pure (some s)
        | none => throwThe StopReason (.notLowered s!"the snapshot {l}")

/-- The heap that a field or element read into `x` reads: the recorded one of `snapshotFor`, or
the current heap. -/
@[expose] def readHeap [HeapEffects m] (σ : Store) (x : Core.Expression.Ident) : m HState := do
  match ← snapshotFor σ x with
  | some (_, hs) => pure hs
  | none => HeapEffects.getHeap

/-- The expressions that the step of an extension command evaluates, in order (`stopAtUnspecified`). -/
@[expose] def extExprs : IRCmd → List Expr
  | .cmd (.set (.var _) (.det (.read _ (.field e _) _)) _) => [e]
  | .cast _ _ e _ _ | .instanceOf _ e _ _ | .newArray _ _ e _ | .arrayLength _ e _ => [e]
  | .writeField o _ v _ => [o, v]
  | .readElem _ arr idx _ _ => [arr, idx]
  | .writeElem arr idx v _ _ => [arr, idx, v]
  | .instanceOfComponent _ obj arr _ => [arr, obj]
  | _ => []

/-- The values of the witnesses of the fields of a new object of type `t` whose types are
constrained types that have one (`witnessOf`), so that such a field holds a value of its type. -/
@[expose] def witnessValues (prog : UnorderedProgram) (fuel : Nat) (f : LFactory) (σ : Store)
    (t : LMonoTy) : m (List (FieldRef × Expr)) :=
  (objectFields prog t).filterMapM fun (r, ty) =>
    match witnessOf prog ty with
    | some w => return some (r, ← evalExpr fuel f σ (TypeCheck.eraseExpr .lowered prog w))
    | none => return none

/-- A new object or array `o` (`newObject`, `newArrayObject`) with the types in its initial values
erased (`TypeCheck.eraseExpr`), as the witnesses are (`witnessValues`) and the program's
expressions before a run: the default `Null()` of a `NullableRef<C>` field or element, written at
`NullableRef<C>`, is annotated at `NullableRef<$Composite>`, the type the run gives it. -/
@[expose] def erasedNew (prog : UnorderedProgram) (o : Obj) : Obj :=
  let erase := TypeCheck.eraseExpr .lowered prog
  { o with fields := fun r => (o.fields r).map erase, elems := o.elems.map (·.map erase) }

/-- The step of a Cortex command that is not a base command or a call: a cast, and the heap
commands, which read and write the run's heap (`HeapEffects`) with the functions of
`Cortex.HState`.

A type test (`instanceOf`, and the tested reference of `instanceOfComponent`) reads the
reference's tag and no heap, as the `instanceOf` rule of `Cortex.Semantics` does: a reference
carries the tag of its type from its allocation, or from the choice of a havoc'd reference. So a
reference with a non-negative address and a tag is tested by that tag whether or not the heap has
an object at its address, and only a reference to no object (a negative address) stops the run.
`instanceOfComponent` looks up the array, to learn its element type. -/
@[expose] def extCmdWith [HeapEffects m] (prog : UnorderedProgram) (arrays : List LMonoTy) (fuel : Nat)
    (f : LFactory) (σ : Store) : IRCmd → m Store
  | .cast x _ e _ _ => do
    setVar σ x (← evalExpr fuel f σ e)
  | .new x c inits _ => do
    if (prog.findComposite? c).isNone then throwThe StopReason (.typeError s!"unknown class {c}")
    let vals ← inits.mapM fun (r, e) => return (r, ← evalExpr fuel f σ e)
    let wits ← witnessValues prog fuel f σ (tcon c)
    let o := erasedNew prog (newObject prog c)
    allocTo σ x c { o with fields := fun r =>
      ((vals.lookup r).orElse fun _ => wits.lookup r).orElse fun _ => o.fields r }
  | .cmd (.set (.var x) (.det (.read _ (.field o r) _)) _) => do
    let hs ← readHeap σ x
    let (a, ob) ← deref hs (← evalExpr fuel f σ o)
    match hs.readField? a r with
    | some w => setVar σ x w
    | none =>
      if declaresField prog ob.type r then throwThe StopReason (.uninitializedField r)
      else throwThe StopReason (.missingField r)
  | .cmd (.set (.field o r) (.det v) _) => do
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
      | some tag => setVar σ x (boolLit (tagIsSubtype prog arrays tag t))
      | none => stop .illTypedValue
  | .newArray x ety len _ => do
    let t ← monoOf ety
    if !arrays.contains (arrayTy t) then
      throwThe StopReason (.typeError s!"unknown array type {arrayTy t}")
    let k ← intValue (← evalExpr fuel f σ len)
    if k < 0 then throwThe StopReason (.negativeArrayLength k)
    if k > maxArrayLength then throwThe StopReason (.arrayLengthOverLimit k maxArrayLength)
    match newArrayObject prog t k.toNat with
    | .error msg => throwThe StopReason (.noDefault msg)
    | .ok o =>
      let o := erasedNew prog o
      let wits ← witnessValues prog fuel f σ (arrayTy t)
      allocTo σ x (LowerComposites.arrayTag (arrayTy t))
        { o with fields := fun r => (wits.lookup r).orElse fun _ => o.fields r }
  | .readElem x arr idx ety _ => do
    let hs ← readHeap σ x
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
        setVar σ x (boolLit (tagIsSubtype prog arrays tag
          (prog.componentOf et)))
      | none => stop .illTypedValue
  | .cmd (.set (.var x) (.det (.read _ (.var y) _)) _) => do
    let snap ← snapshotFor σ x
    let recorded := if (atLabel? y).isSome then none else snap.bind fun p => p.1 y
    match recorded.or (σ.get y) with
    | some w => setVar σ x w
    | none => stop .expressionDidNotEvaluate
  | .snapshot l _ =>
    if l = releaseLabel then
      match σ.get (snapIndexVar entryLabel) with
      | none => pure σ
      | some v =>
        match intOf? v with
        | some k => do
          HeapEffects.releaseSnapshots k.toNat
          pure σ
        | none => throwThe StopReason (.notLowered s!"the snapshot {entryLabel}")
    else do
      let k ← HeapEffects.takeSnapshot σ.get
      pure (σ.update (snapIndexVar l) (intLit k))
  | _ => pure σ

/-- `extCmdWith` at the array types of `prog` (`LowerComposites.arrayTypes`). -/
@[expose] def extCmd [HeapEffects m] (prog : UnorderedProgram) (fuel : Nat) (f : LFactory)
    (σ : Store) : IRCmd → m Store :=
  extCmdWith prog (LowerComposites.arrayTypes prog) fuel f σ

/-- Whether a call to `p` fails the run at once: `p` has no body to run, and no precondition of it marks a stop. -/
@[expose] def callsWithoutBody (p : Procedure) : Bool :=
  p.body.isNone && (p.requires.findSome? fun pre => stopSummary? pre.cond pre.md).isNone

/-- The command `c` as the interpreter runs it: its expressions, and the types of its base
commands, erased (`TypeCheck.eraseMono`): every constrained type as its base and every
reference type as `$Composite`. The types that a type test and an array command state stay: the heap
commands read them as the program's types. -/
@[expose] def eraseIRCmd (prog : UnorderedProgram) : IRCmd → IRCmd :=
  mapCmd (TypeCheck.eraseExpr .lowered prog)
    (fun | .forAll vs t => .forAll vs (TypeCheck.eraseMono .lowered prog t)) id id

/-- The command `c`, in which a declaration without a value, or a havoc, of a variable of a
constrained type with a witness gives the variable the witness (`witnessOf`): the interpreter's
choice of a value of the type, which the assumption of its constraint that follows
(`Sem.checkedBaseCmd`) holds of. `vars` gives the constrained types of the variables. -/
@[expose] def witnessInit (prog : UnorderedProgram) (vars : List (String × String)) :
    IRCmd → IRCmd
  | c@(.cmd (.init x ty .nondet md)) =>
    match witnessOf prog ty with
    | some w => .cmd (.init x ty (.det w) md)
    | none => c
  | c@(.cmd (.set (.var x) .nondet md)) =>
    match vars.lookup x.name >>= fun t => witnessOf prog (.forAll [] (tcon t)) with
    | some w => .cmd (.set (.var x) (.det w) md)
    | none => c
  | c => c

/-- The command `c` with the checks of the heap commands and type tests that the constraint
checks of a command (`Sem.checkedCmd`) do not make, for the constrained variables `vars`:
- a type test against a constrained type whose base is a class tests the type of the object the
  reference refers to, then the constraint, as a constrained type over a class holds only of the
  class's objects; one whose base is an array type tests the constraint alone, after it checks that
  the reference refers to an object;
- a write to a field or an element of a constrained type, and an initializer of a `new`, is checked
  against the constraint before it reaches the heap, as an assignment to a variable of that type is;
- the target of a type test, of a `new`, of a `newArray` and of a read of a field or an element is
  checked against its type, as the target of an assignment is, also when the field's type is the
  target's. -/
@[expose] def nativeChecks (prog : UnorderedProgram) (vars : List (String × String)) :
    IRCmd → List IRCmd
  | c@(.instanceOf x o t md) =>
    let target := (Sem.checkVar prog vars true x md).map .cmd
    match conTyName? t >>= fun n => (baseOf prog.constrained n).map (n, ·) with
    | some (n, base) =>
      if (prog.findComposite? n).isSome then [c] ++ target else
      let test := IRCmd.instanceOf x o (.forAll [] base) md
      let p := (pred prog.constrained n o).getD tt
      match base with
      | .tcons b [] =>
        if (prog.findComposite? b).isSome then
          [test, .cmd (.set (.var x) (.det (mkAnd (mkFvar x.name) p)) md)] ++ target
        else [c]
      | _ =>
        if (arrayElem? base).isSome then [test, .cmd (.set (.var x) (.det p) md)] ++ target else [c]
    | none => [c] ++ target
  | c@(.writeField _ r v md) =>
    match prog.findField? r with
    | some d => (Sem.checkOf prog true (mangle (Sem.fieldDeclTy d)) v md).map .cmd ++ [c]
    | none => [c]
  | c@(.writeElem _ _ v (.forAll _ m) md) => (Sem.checkOf prog true (mangle m) v md).map .cmd ++ [c]
  | c@(.new x _ inits md) =>
    (inits.flatMap fun (r, v) => match prog.findField? r with
      | some d => (Sem.checkOf prog true (mangle (Sem.fieldDeclTy d)) v md).map .cmd
      | none => []) ++ c :: (Sem.checkVar prog vars true x md).map .cmd
  | c@(.newArray x _ _ md) => c :: (Sem.checkVar prog vars true x md).map .cmd
  | c@(.cmd (.set (.var x) (.det (.read _ (.field _ _) _)) md)) | c@(.readElem x _ _ _ md) => c :: (Sem.checkVar prog vars true x md).map .cmd
  | c => [c]

/-- The globals of `prog` of a constrained type, each with that type. -/
@[expose] def constrainedGlobals (prog : UnorderedProgram) : List (String × String) :=
  Sem.constrainedVars prog prog.globals none

/-- The checks of the constraints of the constrained globals that a call of `p` passes
(`Sem.callGlobals`): assertions when `assert`, assumptions otherwise. A call passes a global in and
out, so its callee assumes the global's constraint on entry and checks it on a normal return, as it
does for an input and an output. -/
@[expose] def globalChecks (prog : UnorderedProgram) (p : Procedure) (assert : Bool) :
    List (Cmd CortexExpression) :=
  (Sem.callGlobals prog p).flatMap fun g => Sem.checkVar prog (constrainedGlobals prog) assert g p.md

/-- The frame of the body `b` of `p` (`Sem.procFrame`), with the constrained globals: an entry
procedure, which declares the globals, checks each write to one, as it does a local's; another
procedure checks them on a normal return (`globalChecks`). -/
@[expose] def frameOf (prog : UnorderedProgram) (p : Procedure) (b : Body) (entry : Bool) : Sem.Fr :=
  let fr := Sem.procFrame prog p b
  if entry then { fr with vars := fr.vars ++ constrainedGlobals prog }
  else { fr with exits := fr.exits ++ globalChecks prog p true }

/-- The CFG the interpreter runs for the body `b` of `p`: the commands of each block with their
constraint checks (`Sem.Fr.blockCmds`, each command with its checks, and the checks of a normal
return in a block that ends the procedure) at the frame `frameOf` gives, all erased (`eraseIRCmd`). -/
@[expose] def frameCfg (prog : UnorderedProgram) (p : Procedure) (b : Body) (entry : Bool := false) :
    Imperative.DetCFG CortexExpression IRCmd :=
  let fr := frameOf prog p b entry
  { entry := b.cfg.entry
    blocks := b.cfg.blocks.map fun (l, blk) =>
      (l, { blk with
        cmds := (fr.blockCmds prog { blk with cmds := blk.cmds.flatMap (nativeChecks prog fr.vars) }).map
          (eraseIRCmd prog ∘ witnessInit prog fr.vars)
        transfer := blk.transfer.mapGuard (TypeCheck.eraseExpr .lowered prog) }) }

/-- The arguments of a call as `Calls.callBody` passes them to the call protocol of Cortex: the
arguments as inputs, then the targets as outputs. The protocol (`enter`, `leave`) matches them to
the callee's inputs and outputs by position. -/
@[expose] def cortexArgs (lhs : List Core.Expression.Ident) (args : List Expr) :
    List (CallArg CortexExpression) :=
  args.map (CallArg.inArg (P := CortexExpression)) ++ lhs.map (CallArg.outArg (P := CortexExpression))

/-- The type of the object a reference `v` refers to: the class or array type its tag names, among
the array types `arrays` of `prog`. -/
@[expose] def dynTy? (prog : UnorderedProgram) (arrays : List LMonoTy) (v : Expr) : Option LMonoTy := do
  let tag ← refTag? v
  if (prog.findComposite? tag).isSome then return tcon tag
  arrays.find? (LowerComposites.arrayTag · == tag)

/-- The values in `σ` of the globals that a call of `p` passes (`Sem.callGlobals`). -/
@[expose] def globalsOf (prog : UnorderedProgram) (p : Procedure) (σ : Store) :
    List (Core.Expression.Ident × Expr) :=
  (Sem.callGlobals prog p).filterMap fun g => (σ.get g).map (g, ·)

/-- `σ` with each of `gs` bound. -/
@[expose] def bindAll (σ : Store) (gs : List (Core.Expression.Ident × Expr)) : Store :=
  gs.foldl (fun σ (g, v) => σ.update g v) σ

/-- Whether `c` is a hoisted read of a variable in a recorded state (`atLabel?`), which `extCmdWith`
runs. -/
@[expose] def atVarRead : Cmd CortexExpression → Bool
  | .set (.var x) (.det (.read _ (.var _) _)) _ => (atLabel? x).isSome
  | _ => false

/-- The view of a command for the stepper. A call of a procedure without a body stops the run
(`callsWithoutBody`), a virtual call of a method whose dispatch target has none as well. Whether a
method without a body is closed (an override must exist in the program) or open (read by its
contract) is left to a later change. -/
@[expose] def viewWith [HeapEffects m] (prog : UnorderedProgram) (arrays : List LMonoTy) :
    IRCmd → CmdView CortexExpression IRCmd Hdr m
  | c@(.cmd (.set (.var _) (.det (.read _ (.field _ _) _)) _)) | c@(.cmd (.set (.field _ _) (.det _) _)) =>
    .ext fun fuel env => do
      pure (.done (← stopAtUnspecified fuel env.factory env.store.get (extExprs c)
        (extCmdWith prog arrays fuel env.factory env.store c)))
  | .cmd c =>
    -- A stop ends the run here, rather than continuing on values a frontend invented.
    match c with
    | .assert _ e md | .check _ e md => match stopSummary? e md with
      | some s => .ext fun _ _ => throwThe StopReason (.stop s)
      | none => .base c
    | _ =>
      if atVarRead c then
        .ext fun fuel env => do pure (.done (← extCmdWith prog arrays fuel env.factory env.store (.cmd c)))
      else .ext fun fuel env => do
        pure (.done (← stopAtUnspecified fuel env.factory env.store.get c.readExprs
          (stepBaseCmdStore (P := CortexExpression) fuel env.factory env.store c)))
  | .call lhs n args md =>
    match prog.findProcedure? n with
    | some p =>
      if callsWithoutBody p then .ext fun _ _ => throwThe StopReason (.callWithoutBody n)
      else .call n (cortexArgs lhs args) md some
    | none => .call n (cortexArgs lhs args) md some
  | .virtualCall lhs owner meth args md => .ext fun fuel env => do
    let some recv := args.head? | throwThe StopReason (.typeError "virtual call without a receiver")
    let r ← evalExpr fuel env.factory env.store recv
    liveRef r
    let some t := dynTy? prog arrays r | stop .illTypedValue
    let target := prog.dispatch owner meth t
    if let some p := prog.findProcedure? target then
      if callsWithoutBody p then throwThe StopReason (.callWithoutBody target)
    let pre := Sem.callPreChecks prog (implName owner meth) args md
    let store ← pre.foldlM (init := env.store) fun σ c =>
      stepBaseCmdStore (P := CortexExpression) fuel env.factory σ
        (mapBaseCmd (TypeCheck.eraseExpr .lowered prog) id c)
    pure (.call { env with store } target (cortexArgs lhs args) md some)
  | .throw e _ => .ext fun fuel env => do
    let v ← evalExpr fuel env.factory env.store e
    liveRef v
    throwThe StopReason (.raised v [])
  | c => .ext fun fuel env => do
    pure (.done (← stopAtUnspecified fuel env.factory env.store.get (extExprs c)
      (extCmdWith prog arrays fuel env.factory env.store c)))

/-- A free precondition becomes a `Free` check, assumed at a call and not checked; any other
precondition a `Default` one. -/
@[expose] def preAttr (pre : Precondition) : Imperative.CheckAttr :=
  if pre.free then .Free else .Default

@[expose] def ensuresChecks (p : Procedure) : ListMap String (Imperative.Check CortexExpression) :=
  ListMap.ofList ((p.ensures.zip (postconditionLabels (p.ensures.map (·.label)))).map fun (post, label) =>
    (label, ({ expr := post.cond, md := post.md, attr := if post.free then .Free else .Default }
      : Imperative.Check CortexExpression)))

/-- The procedure a call of `p` runs, for Core's call stepper: its preconditions as checks, the
assumptions of the constraints of its inputs (`Sem.entryChecks`) as free checks after them, its
postconditions as checks, and its body as the CFG `frameCfg` gives. A precondition that marks a
stop makes the call check the other preconditions, then stop at the body's first command. -/
@[expose] def calleeOf (prog : UnorderedProgram) (p : Procedure) : IProcedure :=
  let b := p.body.getD { cfg := { entry := "$none", blocks := [] }, handlers := [] }
  let body := frameCfg prog p b
  let body := match p.requires.findSome? (fun pre => stopSummary? pre.cond pre.md) with
    | none => body
    | some s =>
      let entry := freshLabel "$stop" (body.blocks.map (·.1))
      let marker : Cortex.LBlock :=
        { cmds := [.cmd (.check "$stop" HasBool.ff ((.empty : MD).withPropertySummary s))],
          transfer := .jump body.entry }
      { entry, blocks := (entry, marker) :: body.blocks }
  let erase := TypeCheck.eraseExpr .lowered prog
  let pres := (p.requires.zipIdx.filter fun (pre, _) => (stopSummary? pre.cond pre.md).isNone).map
    fun (pre, i) => (s!"requires_{i}", ({ expr := erase pre.cond, md := pre.md, attr := preAttr pre }
      : Imperative.Check CortexExpression))
  let entry := (Sem.entryChecks prog p ++ globalChecks prog p false).zipIdx.filterMap fun (c, i) =>
    match c with
    | .assume _ e md => some (s!"$entry_{i}", ({ expr := erase e, md, attr := .Free }
        : Imperative.Check CortexExpression))
    | _ => none
  { header := { name := p.name, inputs := p.inputs.map Prod.fst,
                outputs := p.outputs.map Prod.fst }
    spec := { preconditions := ListMap.ofList (pres ++ entry)
              postconditions := ListMap.ofList ((ensuresChecks p).toList.map fun (l, c) =>
                (l, { c with expr := erase c.expr })) }
    body := .cfg body false }

/-- The procedures of `prog` that a call may enter, by name (the first of a name, as
`UnorderedProgram.findProcedure?` finds it), each as `calleeOf` gives it. Each is built when a call first
enters it, and once for the run: building one frames its whole body, which a call must not repeat. -/
@[expose] def calleeTable (prog : UnorderedProgram) : Std.HashMap String (Thunk IProcedure) :=
  prog.procedures.foldl (init := {}) fun t p =>
    if t.contains p.name then t else t.insert p.name (Thunk.mk fun _ => calleeOf prog p)

@[expose] def locatedAt {α : Type} (md : MD) (x : m α) : m α :=
  tryCatchThe StopReason x fun e => throwThe StopReason (e.locate md)

/-- The first source location the run reaches from `cmds` and then `tr`: the passes that lower a program add commands
and jumps without one, as the prologue of an entry, which runs before its first command. A jump without a location
to one block is followed there, at most `n` blocks deep. -/
@[expose] def firstLocated (g : Cortex.LCFG) :
    Nat → List IRCmd → Imperative.DetTransferCmd Label CortexExpression → MD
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
      | _, _ => .empty

/-- Where the run in `c` goes on: its next command, or its block's transfer, the first of them with a source
location. -/
@[expose] def nextMd : Config → MD
  | .atBlock g t _ =>
    match List.lookup t g.blocks with
    | some blk => firstLocated g g.blocks.length blk.cmds blk.transfer
    | none => .empty
  | .inBlock g _ cmds tr _ => firstLocated g g.blocks.length cmds tr
  | .terminal _ => .empty

/-- Where an exception `v` raised by the command `c` of the block `t` of a body of `p` goes: to
the first handler of `p`'s body that covers `t` and
catches the type of the object `v` refers to, with its binder set to `v`; out of the body when
`p` declares the exceptions it throws, with the values of the globals; and else to the end of the
body, after the failed check that the exception is not uncaught. A raise that leaves a callee
comes with the values of the globals of the callee, which the caller gets back first. -/
@[expose] def route (prog : UnorderedProgram) (arrays : List LMonoTy) (p : Procedure) (g : Imperative.DetCFG CortexExpression IRCmd)
    (t : Label) (c : IRCmd) (env : Env) (v : Expr) (gs : List (Core.Expression.Ident × Expr)) :
    m Config := do
  let σ := bindAll env.store gs
  let some ty := dynTy? prog arrays v | stop .illTypedValue
  match p.body.bind fun b => b.handlerFor? prog t ty with
  | some h => pure (.atBlock g h.target { env with store := σ.update h.binder v })
  | none =>
    match p.throws with
    | some _ => throwThe StopReason (.raised v (globalsOf prog p σ))
    | none =>
      let ff : Expr := HasBool.ff (P := CortexExpression)
      let arg (md : MD) : EventArg :=
        { factory := env.factory, store := σ.get, label := "uncaught_exception", expr := ff,
          metadata := md }
      InterpEffects.emit (P := CortexExpression)
        (.check (arg (LowerExceptions.uncaughtMd (Sem.raiseSummary prog c) (IRCmd.md c))))
      InterpEffects.emit (P := CortexExpression) (.assume (arg (IRCmd.md c)))
      pure (.terminal { env with store := σ })

/-- Run the body of `p` from `cfgc` until it ends or `fuel` runs out, each step at `fuel`, with
the exceptions its commands raise routed as `route` routes them. Where the fuel runs out the stop is
placed at the command the run would have gone on with if `locateOutOfFuel` holds, and is left to the
caller of the body to place otherwise. -/
@[expose] def runCFG (prog : UnorderedProgram) (arrays : List LMonoTy) (p : Procedure)
    (step : Imperative.StepCmdStoreM CortexExpression IRCmd m) (fuel : Nat) (cfgc : Config)
    (locateOutOfFuel : Bool := true) : m Config :=
  go fuel cfgc
where
  /-- Step with `n` fuel left, each step at the bound `fuel`, the fuel the run starts with. -/
  go : Nat → Config → m Config
    | n, cfgc =>
      match cfgc with
      | .terminal _ => pure cfgc
      | _ =>
        match n with
        | 0 =>
          if locateOutOfFuel then locatedAt (nextMd cfgc) (throw .replayFuelExhausted)
          else throw .replayFuelExhausted
        | n + 1 => do
          let next ← match cfgc with
            | .inBlock _ _ [] (.condGoto e _ _ md) env =>
              locatedAt md (stopAtUnspecified fuel env.factory env.store.get [e]
                (Imperative.stepInterpCFG step fuel cfgc))
            | .inBlock g t (c :: _) _ env =>
              tryCatchThe StopReason (Imperative.stepInterpCFG step fuel cfgc) fun
                | .raised v gs => route prog arrays p g t c env v gs
                | e => throwThe StopReason e
            | _ => Imperative.stepInterpCFG step fuel cfgc
          go n next

abbrev Oracle := LFactory → Core.Expression.Ty → Nat → Option Expr

/-- What a run reads: the program, and the oracle that gives the values of its choices; the array types
of the program (`LowerComposites.arrayTypes`) and the table of its callees (`calleeTable`), which a run
computes once, as each is a traversal of the whole program or of a whole body. -/
structure HostCfg where
  prog : UnorderedProgram
  oracle : Oracle
  arrays : List LMonoTy
  callees : Std.HashMap String (Thunk IProcedure)

/-- The configuration of a run of `prog`, with the array types and the callee table computed for it. -/
def HostCfg.ofProg (prog : UnorderedProgram) (oracle : Oracle) : HostCfg :=
  { prog, oracle, arrays := LowerComposites.arrayTypes prog, callees := calleeTable prog }

structure HostState where
  trace : Array Event := #[]
  choices : Nat := 0
  /-- The heap of the run. -/
  hs : HState := {}
  /-- The states the run recorded for the time stamps other than `current`, by index, but those
  that a return released (`releaseLabel`). -/
  snaps : Array (Imperative.RStore CortexExpression × HState) := #[]

abbrev HostM := ReaderT HostCfg (ExceptT StopReason (StateM HostState))

instance : MonadExceptOf Imperative.StopReason HostM where
  throw r := throwThe StopReason (.engine r)
  tryCatch x h := tryCatchThe StopReason x fun e =>
    match e with
    | .engine r => h r
    | e => throwThe StopReason e

instance : InterpEffects CortexExpression HostM where
  choose rf _ ty := do
    let oracle := (← read).oracle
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
  takeSnapshot σ := modifyGetThe HostState fun st =>
    (st.snaps.size, { st with snaps := st.snaps.push (σ, st.hs) })
  getSnapshot k := return (← getThe HostState).snaps[k]?
  releaseSnapshots k := modifyThe HostState fun st => { st with snaps := st.snaps.shrink k }

/-- The Cortex procedure of the callee `n` of a run's program. -/
@[expose] def calleeProc (n : String) : HostM Procedure := do
  match (← read).prog.findProcedure? n with
  | some p => pure p
  | none => throw (.unsupportedCalleeNotFound n)

/-- Cortex's call protocol:
- on entry, the callee's frame holds the values of the globals the call passes (`Sem.callGlobals`),
  the arguments at the inputs, and the values of the targets of the outputs that are not inputs
  (`Sem.chosenOutputs`) at those outputs;
- the body runs under Cortex's own driver (`runCFG`), which routes the exceptions it raises; an exception
  that leaves the body drops the records the body and its calls took, as a return does
  (`releaseAtReturns`), which an exit by an exception does not reach;
- a callee with a body is run, also when its body is opaque, and its postconditions are checked: the
  `contract` hook (`Imperative.Calls.coreContract`) is not reached;
- on leaving, the caller gets back the globals, then the outputs at the targets, each with the type
  of the value its target held. -/
instance : Imperative.Calls.CallProtocol CortexExpression IRCmd Hdr HostM where
  enter fuel env _ n args := fun {_} k => do
    let prog := (← read).prog
    let p ← calleeProc n
    let ins := Imperative.Calls.getInputExprs args
    let lhs := CallArg.getLhs args
    let some insV := Imperative.Calls.evalBoundedList fuel env.factory env.store.get ins
      | throw .expressionDidNotEvaluate
    if insV.length ≠ p.inputs.length then throw (.programCallInputArityMismatch n)
    let some outs := Imperative.Calls.readVarList env.store.get (Sem.outOnlyLhs p lhs)
      | throw (.programCallLhsUndefined n)
    let gs := globalsOf prog p env.store
    let σ₀ := (bindAll Store.empty gs).bindPositional (p.inputs.map Prod.fst) insV
    let σ₀ := σ₀.bindPositional ((Sem.chosenOutputs p).map Prod.fst) outs
    k σ₀.get
  runBody step n body fac fuel σ₀ := do
    let prog := (← read).prog
    let p ← calleeProc n
    match body with
    | .cfg g _ =>
      let held := (← getThe HostState).snaps.size
      let finalCfg ← tryCatchThe StopReason
        (runCFG prog (← read).arrays p step.toStore fuel (.atBlock g g.entry
          { store := .ofStore σ₀, factory := fac }) (locateOutOfFuel := false))
        fun e => do
          HeapEffects.releaseSnapshots held
          throwThe StopReason e
      let .terminal ρ := finalCfg | throw (.programCallBodyExited n)
      pure (Imperative.RStore.project σ₀ ρ.store.get)
    | _ => throw (.unsupportedAbstractBody n)
  contract := Imperative.Calls.coreContract
  leave env _ n args σE := fun {_} k => do
    let prog := (← read).prog
    let p ← calleeProc n
    let lhs := CallArg.getLhs args
    let σG := bindAll env.store (globalsOf prog p (.ofStore σE))
    let outNames := p.outputs.map Prod.fst
    let some outs := Imperative.Calls.readVarList σE outNames | throw (.programCallOutputUndefinedOnReturn n)
    if lhs.length ≠ outNames.length then throw (.programCallOutputArityMismatch n)
    let some olds := Imperative.Calls.readVarList σG.get lhs | throw (.programCallLhsUndefined n)
    if !Imperative.Calls.writeBackTyped (InterpLang.ops (P := CortexExpression)) env.factory olds outs then
      throw .illTypedValue
    k (σG.bindPositional lhs outs)

/-- The stepper of the interpreter, over the array types and the callee table that the run's `HostCfg`
holds. -/
@[expose] def stepper : Imperative.StepCmdM CortexExpression IRCmd HostM :=
  fun fuel env c => do
    let cfg ← read
    locatedAt (IRCmd.md c) (stepCmdWith (viewWith cfg.prog cfg.arrays) (fun c x => locatedAt (IRCmd.md c) x)
      (fun n => (cfg.callees[n]?).map Thunk.get) .execute Imperative.defaultMaxCallDepth fuel env c)

structure RunResult where
  final : Config
  trace : Trace

/-- The datatype of the tags of references: one tag per class and array type of `prog`, and the
tag of `noObject`. -/
@[expose] def tagDt (prog : UnorderedProgram) : LDatatype Unit :=
  let names := prog.composites.map (·.name) ++ (LowerComposites.arrayTypes prog).map LowerComposites.arrayTag
  { name := LowerComposites.typeTagTy, typeArgs := []
    constrs := (names ++ [noObjectTag]).map fun n => { name := ⟨LowerComposites.tagCtor n, ()⟩, args := [] }
    constrs_ne := by simp }

/-- The functions an expression of `prog` may call, as the interpreter evaluates it: Core's, the
floating-point ones, the references (`$Composite`, with the tags `tagDt`), those of the program's
datatypes and the program's own, with every reference type erased to `$Composite`, and those that
the unspecified values apply (`withOpaqueValues`). The datatypes are registered by groups of
mutually recursive ones (`Ordering.checkedDatatypeGroups`), as `TypeCheck.context` registers them,
so that the eliminator of a datatype has the same type in the checker and in the evaluator, and a
datatype name declared twice is refused. -/
def programFactory (prog : UnorderedProgram) : Except Strata.Message LFactory := do
  let F ← Lambda.FactoryG.addFactory Core.Factory FloatFactory.factory
  let erase := TypeCheck.eraseMono .lowered prog
  let dts := [tagDt prog, LowerComposites.compositeDt] ++ prog.datatypes.map (mapDatatypeTys erase)
  let gs ← (Ordering.checkedDatatypeGroups dts).mapError Strata.Message.fromString
  let F ← gs.foldlM (init := F) fun F g => do
    Lambda.FactoryG.addFactory F (← Lambda.genBlockFactory (T := Core.CoreLParams) g)
  Lambda.FactoryG.addFactory F
    (Lambda.FactoryG.ofArray (prog.functions.map (TypeCheck.eraseFunc .lowered prog)).toArray)

def isEntry (p : Procedure) : Bool :=
  match p.md.findElem Imperative.MetaData.interpretEntry with
  | some { value := .switch true, .. } => true
  | _ => false

/-- The CFG an entry procedure runs: when `globalInit` is nonempty, the CFG of its body with a
fresh entry block in front, which runs the `globalInit` commands and then jumps to the body's
entry; otherwise the CFG of its body unchanged. -/
@[expose] def entryCfg (prog : UnorderedProgram) (p : Procedure) (body : Body) :
    Imperative.DetCFG CortexExpression IRCmd :=
  let g := frameCfg prog p body (entry := true)
  if prog.globalInit.isEmpty then g else
    let entry := freshLabel "$globalsEntry" (g.blocks.map (·.1))
    let initBlock : Cortex.LBlock :=
      { cmds := (prog.globalInit.flatMap (Sem.checkedBaseCmd prog (constrainedGlobals prog))).map
          fun c => eraseIRCmd prog (witnessInit prog (constrainedGlobals prog) (.cmd c))
        transfer := .jump g.entry }
    { entry := entry, blocks := (entry, initBlock) :: g.blocks }

/-- Start `p` as the program's entry: its frame has no caller to take the globals from, so
the globals are defined by running `globalInit` first, in a block in front of the body. An
exception that no handler of the entry catches ends the run as one that is not declared: after
the failed check that it is not uncaught. -/
def startProc (prog : UnorderedProgram) (f : LFactory) (fuel : Nat) (p : Procedure) : HostM Config := do
  match p.body with
  | none => throwThe StopReason (.procedureWithoutBody p.name)
  | some body =>
    let outs ← (p.outputs.map Prod.snd).mapM fun ty =>
      chooseTyped f Store.empty (.forAll [] (TypeCheck.eraseMono .lowered prog
        ((LTy.toMonoType? (ty : LTy)).getD .int)))
    let σ₀ := Store.empty.bindPositional (p.outputs.map Prod.fst) outs
    let g := entryCfg prog p body
    runCFG prog (← read).arrays { p with throws := none } stepper.toStore fuel
      (.atBlock g g.entry { store := σ₀, factory := f })

/-- The functions of `prog` that a run may evaluate: those whose names the program uses outside
its functions (`ProgramNames.usedOps`), and those that the body, an axiom, a precondition or the
measure of such a function names, transitively. A worklist over the names: each name enters the
set once and is expanded once, so the time is linear in the size of `prog`. -/
def usedFunctions (prog : UnorderedProgram) : Std.HashSet String :=
  let callees : Std.HashMap String (List String) := prog.functions.foldl (init := {}) fun m f =>
    m.insert f.name.name ((f.toFunc.exprs.map LocExpr.ofCore).flatMap ProgramNames.opsOfExpr ++ m.getD f.name.name [])
  let push (ns : List String) (acc : List String × Std.HashSet String) :=
    ns.foldl (init := acc) fun (w, s) n => if s.contains n then (w, s) else (n :: w, s.insert n)
  let roots := ProgramNames.usedOps { prog with functions := [] }
  -- Every name is pushed at most once, so the number of pushes bounds the iterations.
  let rec go : Nat → List String × Std.HashSet String → Std.HashSet String
    | fuel + 1, (n :: work, seen) => go fuel (push (callees.getD n []) (work, seen))
    | _, (_, seen) => seen
  go (callees.fold (fun k _ l => k + l.length) roots.length) (push roots ([], {}))

/-- `b` with each loop invariant checked as a `check` at the start of its loop's header block, so that
the run evaluates it as it evaluates an annotation. -/
def invariantsAsAsserts (b : Body) : Body :=
  { b with
    cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
      let checks : List IRCmd := b.invariants.flatMap fun inv =>
        if inv.header == l then
          inv.invariants.zipIdx.map fun ((name, e), i) =>
            .cmd (.check name e (inv.mds.getD i .empty))
        else []
      (l, { blk with cmds := checks ++ blk.cmds }) }
    invariants := [] }

/-- Whether `f` has an unspecified value at each argument, the same for the same arguments: it has no body, axiom,
built-in evaluation or type parameter, is no constructor, and has a result type that `opaqueValueTy` admits. -/
@[expose] def unspecifiedFunction (f : Lambda.LFunc Core.CoreLParams) : Bool :=
  f.body.isNone && f.axioms.isEmpty && f.concreteEval.isNone && !f.isConstr && f.typeArgs.isEmpty &&
    opaqueValueTy (.forAll [] f.output)

/-- Each function without a body (`unspecifiedFunction`) that a run may evaluate (`usedFunctions`) with the body
`opaqueValue` of its arguments, which the evaluator inlines, and its signature erased as the lowered program's
references need; the program gets the functions the values apply. -/
def withOpaqueValues (prog : UnorderedProgram) : UnorderedProgram :=
  let used := usedFunctions prog
  let unspecified := (prog.functions.filter fun f => unspecifiedFunction f && used.contains f.name.name).map fun fn =>
    let fn := TypeCheck.eraseFunc .lowered prog fn
    let body := opaqueValue fn.output fn.name.name (fn.inputs.map fun x => (.read Core.coreLoc x.1 none, x.2))
    { fn with body := some body, attr := fn.attr.push .inline }
  let functions := prog.functions.map fun fn => (unspecified.find? (·.name == fn.name)).getD fn
  let keys := unspecified.map fun fn =>
    LFuncG.mk ⟨opaqueKeys fn.name.name, ()⟩ (inputs := fn.inputs.zipIdx.map fun ((_, t), i) => (⟨s!"k{i}", ()⟩, t))
      (output := .bool)
  let ctors := (unspecified.map (·.output)).eraseDups.map fun ty =>
    LFuncG.mk ⟨opaqueCtor ty, ()⟩ (isConstr := true) (inputs := [(⟨"keys", ()⟩, .arrow .int .bool)]) (output := ty)
  { prog with functions := functions ++ keys ++ ctors }

/-- Whether `prog`, lowered, can hold unspecified values: whether it has the functions they apply. -/
def hasOpaqueValues (prog : UnorderedProgram) : Bool :=
  prog.functions.any (·.name.name.startsWith (opaqueKeys ""))

/-! ## Time binders

The run evaluates an annotation (an `assert`, a `check`, an `assume`, a `cover`, and a loop invariant,
which the run checks as a `check`) after `lowerStamps` hoists the reads of locations that are not
variables, and of variables bound to a time stamp other than `current`, into commands in front of
it: a read of a field or an element of the current heap is a heap command; a read bound to a stamp
`t` other than `current` reads into a target `atTarget l i`, where `l` is the label of the state
that `t` reads (`stampLabel?`), and `extCmdWith` runs it on the state recorded under `l`. The body
records its entry state under `entryLabel` with a `snapshot` at its start, and its custom
snapshots as the program's `snapshot` commands do. An `assert`, a `check` or an `assume` of `c ==> e`,
`c && e`, `c || e`, `!(c && e)` or `ite c e e'` whose later operands read the state is a branch
on `c` (`guarded?`): each branch checks its side, with the reads of that side hoisted in it, so a
read under a guard that does not hold is not evaluated. Any other hoisted read is evaluated
before the annotation, also where the annotation would not evaluate it, and in a `cover`. An
annotation with a field or element read whose receiver, array or index reads a variable bound
inside the annotation, as under a quantifier, cannot be hoisted: the run stops there, as at a stop
the front end placed. An `assert` or an `assume` of `∀ k:int. (lo <= k && k < hi) ==> body` is a
loop over a fresh counter that runs `body` with the counter for `k` (`stampCheck`), so its reads
are hoisted in each iteration. A postcondition with a time binder is checked as an annotation at
each return of the body (`postsInBody`). -/

/-- The state of `lowerStamps` on a body: the number of reads hoisted, the declarations of their
targets, the hoisted reads of the annotation being lowered, and whether the annotation has a read
that cannot be hoisted. -/
structure StampSt where
  next : Nat := 0
  decls : Array IRCmd := #[]
  pre : Array IRCmd := #[]
  unsupported : Bool := false
  /-- The counters of the expanded quantifiers (`stampCheck`), which are read in the current
  state whatever the stamp around them. -/
  counters : List Core.Expression.Ident := []
  /-- The blocks of the body done so far. -/
  blocks : Array (Label × LBlock) := #[]
  /-- The labels in use, for fresh ones. -/
  labels : List String := []

abbrev StampM := StateM StampSt

/-- Whether `e` reads a bound variable of one of the `d` binders around it. -/
partial def readsBound (d : Nat) : Expr → Bool
  | .bvar _ i => i < d
  | .abs _ _ _ b => readsBound (d + 1) b
  | .quant _ _ _ _ tr b => readsBound (d + 1) tr || readsBound (d + 1) b
  | .app _ f a | .eq _ f a => readsBound d f || readsBound d a
  | .ite _ c t f => readsBound d c || readsBound d t || readsBound d f
  | .read _ l _ => l.exprs.any (readsBound d)
  | _ => false

/-- Whether `e` reads a location that is not a variable, or has a time binder. -/
partial def readsState : Expr → Bool
  | .abs _ _ _ b => readsState b
  | .quant _ _ _ _ tr b => readsState tr || readsState b
  | .app _ f a | .eq _ f a => readsState f || readsState a
  | .ite _ c t f => readsState c || readsState t || readsState f
  | .read _ (.var _) _ => false
  | .read _ _ _ => true
  | _ => false

/-- Hoist a read into a fresh target of type `ty`, which `mk` builds the read command for: a target
`atTarget l i` for a read in the state recorded under `l`, a fresh variable for a read in the
current state. -/
def hoistRead (l? : Option String) (ty : Lambda.LMonoTy) (mk : Core.Expression.Ident → IRCmd) :
    StampM Core.Expression.Ident := do
  let s ← get
  let x := match l? with
    | some l => atTarget l s.next
    | none => ⟨s!"$read{s.next}", ()⟩
  set { s with next := s.next + 1, pre := s.pre.push (mk x),
               decls := s.decls.push (.cmd (.init x (.forAll [] ty) .nondet .empty)) }
  return x

/-- Mark the annotation being lowered as one with a read that cannot be hoisted. -/
def stampUnsupported (e : Expr) : StampM Expr := do
  modify fun s => { s with unsupported := true }
  return e

/-- The element type of the array that `a` refers to, from the declared types `tys` of the
variables and the fields of `prog`. -/
partial def arrayElemTy (prog : UnorderedProgram) (tys : Core.Expression.Ident → Option LMonoTy) :
    Expr → Option LMonoTy
  | .read _ (.var x) _ => tys x >>= arrayElem?
  | .read _ (.field _ f) _ => (fieldMono prog f).toOption >>= arrayElem?
  | .read _ (.stateAt e _) _ => arrayElemTy prog tys e
  | .read _ _ (some t) => arrayElem? t
  | _ => none

/-- The annotation expression `e`, under `d` binders and bound to the stamp `t`, with its reads
hoisted (see the section's description). -/
partial def stampExpr (prog : UnorderedProgram) (tys : Core.Expression.Ident → Option LMonoTy)
    (md : MD) (t : StateLabel) (d : Nat) : Expr → StampM Expr
  | .read _ (.stateAt e t') _ => stampExpr prog tys md t' d e
  | e@(.read m (.var x) ty) => do
    if (← get).counters.contains x then return e
    match stampLabel? t, tys x with
    | none, _ => pure e
    | some l, some vty => do
      let y ← hoistRead (some l) vty fun y => .cmd (.set (.var y) (.det e) md)
      return .read m (.var y) ty
    | some _, none => stampUnsupported e
  | e@(.read m (.field o f) ty) => do
    let o' ← stampExpr prog tys md t d o
    match readsBound d o', fieldMono prog f with
    | false, .ok fty => do
      let y ← hoistRead (stampLabel? t) fty fun y =>
        .cmd (.set (.var y) (.det (.read m (.field o' f) ty)) md)
      return .read m (.var y) ty
    | _, _ => stampUnsupported e
  | e@(.read m (.elem a i) ty) => do
    let a' ← stampExpr prog tys md t d a
    let i' ← stampExpr prog tys md t d i
    match readsBound d a' || readsBound d i', ty.orElse fun _ => arrayElemTy prog tys a with
    | false, some ety => do
      let y ← hoistRead (stampLabel? t) ety fun y => .readElem y a' i' (.forAll [] ety) md
      return .read m (.var y) ty
    | _, _ => stampUnsupported e
  | .app m f a => return .app m (← stampExpr prog tys md t d f) (← stampExpr prog tys md t d a)
  | .eq m a b => return .eq m (← stampExpr prog tys md t d a) (← stampExpr prog tys md t d b)
  | .ite m c a b =>
    return .ite m (← stampExpr prog tys md t d c) (← stampExpr prog tys md t d a)
      (← stampExpr prog tys md t d b)
  | .abs m n ty b => return .abs m n ty (← stampExpr prog tys md t (d + 1) b)
  | .quant m k n ty tr b =>
    return .quant m k n ty (← stampExpr prog tys md t (d + 1) tr)
      (← stampExpr prog tys md t (d + 1) b)
  | e => pure e

/-- The stop at `md`, labelled `label`, of an annotation with a read that cannot be hoisted. -/
def stampUnsupportedCheck (label : String) (md : MD) : IRCmd :=
  .cmd (.check label HasBool.ff (md.withPropertySummary
    "unsupported: a heap read that depends on a bound variable"))

/-- The commands that run the annotation `mk e` at `md`: its hoisted reads, then the annotation
over their targets; a stop when a read cannot be hoisted. -/
def stampAnnotation (prog : UnorderedProgram) (tys : Core.Expression.Ident → Option LMonoTy)
    (label : String) (e : Expr) (md : MD) (mk : Expr → IRCmd) : StampM (List IRCmd) := do
  if !readsState e then return [mk e]
  modify fun s => { s with pre := #[], unsupported := false }
  let e' ← stampExpr prog tys md .current 0 e
  let s ← get
  if s.unsupported then return [stampUnsupportedCheck label md]
  return s.pre.toList ++ [mk e']

/-- `e` with the bound variable of index `d` replaced by the closed `v`. -/
partial def instBound (d : Nat) (v : Expr) : Expr → Expr
  | e@(.bvar m i) => if i == d then v else if i > d then .bvar m (i - 1) else e
  | .abs m n ty b => .abs m n ty (instBound (d + 1) v b)
  | .quant m k n ty tr b => .quant m k n ty (instBound (d + 1) v tr) (instBound (d + 1) v b)
  | .app m f a => .app m (instBound d v f) (instBound d v a)
  | .eq m a b => .eq m (instBound d v a) (instBound d v b)
  | .ite m c a b => .ite m (instBound d v c) (instBound d v a) (instBound d v b)
  | .read m l ty => .read m (match l with
    | .var x => .var x
    | .field o f => .field (instBound d v o) f
    | .elem a i => .elem (instBound d v a) (instBound d v i)
    | .stateAt e t => .stateAt (instBound d v e) t) ty
  | e => e

/-- The bounds `lo`, `hi` and the body of `∀ k:int. (lo <= k && k < hi) ==> body`, in the form
the front end gives it, with `lo` and `hi` free of `k`. -/
def boundedForall? : Expr → Option (Expr × Expr × Expr)
  | .quant _ .all _ _ _ (.ite _ (.ite _ (.app _ (.app _ (.op _ le _) lo) (.bvar _ 0))
      (.app _ (.app _ (.op _ lt _) (.bvar _ 0)) hi) (.const _ (.boolConst false))) body
      (.const _ (.boolConst true))) =>
    if le.name == "Int.Le" && lt.name == "Int.Lt" && !readsBound 1 lo && !readsBound 1 hi then
      some (lo, hi, body)
    else none
  | _ => none

/-- The guard `c` and the sides `e`, `e'` of an annotation `ite c e e'` whose sides read the
state (`readsState`), or of an annotation that has the value of such an `ite`, whose later
operand `a` reads the state: `c ==> a` is `ite c a true`, `c && a` is `ite c a false`, `c || a` is
`ite c true a`, and `!(c && a)` is `ite c (!a) true`. -/
def guarded? : Expr → Option (Expr × Expr × Expr)
  | .ite _ c a b => if readsState a || readsState b then some (c, a, b) else none
  | .app _ (.app _ (.op _ o _) c) a =>
    if !readsState a then none
    else if o.name == "Bool.Implies" then some (c, a, tt)
    else if o.name == "Bool.And" then some (c, a, ff)
    else if o.name == "Bool.Or" then some (c, tt, a)
    else none
  | .app _ (.op _ n _) (.app _ (.app _ (.op _ o _) c) a) =>
    if n.name == "Bool.Not" && o.name == "Bool.And" && readsState a then
      some (c, mkCallAt "Bool.Not" (.arrow .bool .bool) [a], tt)
    else none
  | _ => none

/-- Add a block to the body. -/
def emitBlock (b : Label × LBlock) : StampM Unit :=
  modify fun s => { s with blocks := s.blocks.push b }

/-- A fresh label from `base`. -/
def freshStampLabel (base : String) : StampM Label := do
  let s ← get
  let l := freshLabel base s.labels
  set { s with labels := l :: s.labels }
  return l

/-- A fresh `int` variable from `base`, declared with the targets of the hoisted reads. -/
def freshIntVar (base : String) : StampM Core.Expression.Ident := do
  let s ← get
  let x : Core.Expression.Ident := ⟨s!"{base}{s.next}", ()⟩
  set { s with next := s.next + 1,
               decls := s.decls.push (.cmd (.init x (.forAll [] .int) .nondet .empty)) }
  return x

/-- The block `l` being built, with its commands so far, after the annotation `mk e` at `md`
(an `assert` or an `assume`) is added. An annotation `∀ k:int. (lo <= k && k < hi) ==> body`
(`boundedForall?`) is a loop: a fresh counter `k'` runs from `lo` to `hi`, both evaluated once
before it, and each iteration runs the annotation `body[k := k']`, so the block ends with a jump
to the loop's header and the block after the loop is returned. The counter is read in the
current state. An annotation `c ==> e` or `ite c e e'` whose sides read the state (`guarded?`)
is a branch on `c`, evaluated after its hoisted reads, to a block that checks `e` and one that
checks `e'` (`true` for `==>`), each lowered as an annotation; both jump to the block after the
branch, which is returned. Any other annotation is `stampAnnotation`. -/
partial def stampCheck (prog : UnorderedProgram) (tys : Core.Expression.Ident → Option LMonoTy)
    (label : String) (md : MD) (mk : Expr → IRCmd) :
    Label × Array IRCmd → Expr → StampM (Label × Array IRCmd)
  | (l, cmds), e => match boundedForall? e, guarded? e with
    | none, none => return (l, cmds ++ (← stampAnnotation prog tys label e md mk).toArray)
    | none, some (c, a, b) => do
      modify fun s => { s with pre := #[], unsupported := false }
      let c ← stampExpr prog tys md .current 0 c
      let s ← get
      if s.unsupported then return (l, cmds.push (stampUnsupportedCheck label md))
      let (yes, no) := (← freshStampLabel "$guardThen", ← freshStampLabel "$guardElse")
      let cont ← freshStampLabel "$guardNext"
      emitBlock (l, { cmds := (cmds ++ s.pre).toList, transfer := .condGoto c yes no md })
      for (bl, side) in [(yes, a), (no, b)] do
        let (bl, bcmds) ← stampCheck prog tys label md mk (bl, #[]) side
        emitBlock (bl, { cmds := bcmds.toList, transfer := .jump cont })
      return (cont, #[])
    | some (lo, hi, body), _ => do
      modify fun s => { s with pre := #[], unsupported := false }
      let lo ← stampExpr prog tys md .current 0 lo
      let hi ← stampExpr prog tys md .current 0 hi
      let s ← get
      if s.unsupported then return (l, cmds.push (stampUnsupportedCheck label md))
      let k ← freshIntVar "$bound"
      let n ← freshIntVar "$boundHi"
      modify fun s => { s with counters := k :: s.counters }
      let (head, next) := (← freshStampLabel "$forallHead", ← freshStampLabel "$forallBody")
      let cont ← freshStampLabel "$forallNext"
      let assign x v := IRCmd.cmd (.set (.var x) (.det v) md)
      let ki := mkFvar k.name
      emitBlock (l, { cmds := (cmds ++ s.pre ++ #[assign k lo, assign n hi]).toList,
                        transfer := .jump head })
      let lt := mkCallAt "Int.Lt" (.arrow .int (.arrow .int .bool)) [ki, mkFvar n.name]
      emitBlock (head, { cmds := [], transfer := .condGoto lt next cont md })
      let (bl, bcmds) ← stampCheck prog tys label md mk (next, #[]) (instBound 0 ki body)
      let inc := mkCallAt "Int.Add" (.arrow .int (.arrow .int .int)) [ki, intLit 1]
      emitBlock (bl, { cmds := (bcmds.push (assign k inc)).toList, transfer := .jump head })
      return (cont, #[])

/-- The block `l` being built, with its commands so far, after the command `c`: an `assert`, a
`check` or an `assume` by `stampCheck`, a `cover` by `stampAnnotation`. -/
def stampCmd (prog : UnorderedProgram) (tys : Core.Expression.Ident → Option LMonoTy) :
    Label × Array IRCmd → IRCmd → StampM (Label × Array IRCmd)
  | seg, .cmd (.assert l e md) => stampCheck prog tys l md (fun e => .cmd (.assert l e md)) seg e
  | seg, .cmd (.check l e md) => stampCheck prog tys l md (fun e => .cmd (.check l e md)) seg e
  | seg, .cmd (.assume l e md) => stampCheck prog tys l md (fun e => .cmd (.assume l e md)) seg e
  | (b, cs), .cmd (.cover l e md) => do
    return (b, cs ++ (← stampAnnotation prog tys l e md fun e => .cmd (.cover l e md)).toArray)
  | (b, cs), c => pure (b, cs.push c)

/-- The declared types of the variables of `p`: its inputs, outputs, the globals of `prog`, and
the variables its body declares. -/
def varTypes (prog : UnorderedProgram) (p : Procedure) : Core.Expression.Ident → Option LMonoTy :=
  let decls := p.inputs ++ p.outputs ++ prog.globals ++ ((p.body.map fun b =>
    b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
      | .cmd (.init x ty _ _) => some (x, ty)
      | _ => none).getD [])
  fun x => (decls.lookup x).bind fun ty => LTy.toMonoType? (ty : LTy)

/-- The body `b` of `p` with its annotations lowered (`stampCmd`), a block split where a
quantifier is expanded into a loop or a guarded annotation into a branch, each handler covering
the blocks split off a block it covers, and, when it hoisted a read, expanded a quantifier or has a
`snapshot`, a new entry block that records the entry state under `entryLabel` and declares the
targets of the hoisted reads and the counters. -/
def stampBody (prog : UnorderedProgram) (p : Procedure) (b : Body) : Body :=
  let tys := varTypes prog p
  let step : Label × LBlock → StampM (Label × List Label) := fun (l, blk) => do
    let n := (← get).blocks.size
    let (l', cmds) ← blk.cmds.foldlM (stampCmd prog tys) (l, #[])
    emitBlock (l', { blk with cmds := cmds.toList })
    return (l, ((← get).blocks.toList.drop n).map (·.1) |>.filter (· != l))
  let (split, s) := (b.cfg.blocks.mapM step).run { labels := b.cfg.blocks.map (·.1) }
  let blocks := s.blocks.toList
  let handlers := b.handlers.map fun h =>
    { h with covered := h.covered ++ (split.filter (h.covered.contains ·.1)).flatMap (·.2) }
  let b := { b with handlers }
  let snaps := blocks.any fun (_, blk) => blk.cmds.any (· matches .snapshot ..)
  if s.decls.isEmpty && !snaps then { b with cfg := { b.cfg with blocks } } else
    let entry := freshLabel "$stampsEntry" (blocks.map (·.1))
    let start : LBlock := { cmds := .snapshot entryLabel .empty :: s.decls.toList,
                            transfer := .jump b.cfg.entry }
    { b with cfg := { entry, blocks := (entry, start) :: blocks } }

/-- Whether `e` has a time binder. -/
partial def hasStamp : Expr → Bool
  | .read _ (.stateAt _ _) _ => true
  | .read _ l _ => l.exprs.any hasStamp
  | .abs _ _ _ b => hasStamp b
  | .quant _ _ _ _ tr b => hasStamp tr || hasStamp b
  | .app _ f a | .eq _ f a => hasStamp f || hasStamp a
  | .ite _ c t f => hasStamp c || hasStamp t || hasStamp f
  | _ => false

/-- A postcondition `e` as a condition at a return of the body: a read of an input `x` in `ins`,
which a postcondition reads at its entry value, is `x@entry`, and a read of `old g`, for `g` in
`olds` (an in-out formal or a global), is `g@entry`. -/
partial def postAtReturn (ins olds : List Core.Expression.Ident) : Expr → Expr
  | e@(.read m (.var x) ty) =>
    if ins.contains x then .read m (.stateAt e .entry) none
    else match olds.find? (oldIdent · == x) with
      | some g => .read m (.stateAt (.read m (.var g) ty) .entry) none
      | none => e
  | .read m (.field o f) ty => .read m (.field (postAtReturn ins olds o) f) ty
  | .read m (.elem a i) ty =>
    .read m (.elem (postAtReturn ins olds a) (postAtReturn ins olds i)) ty
  | .read m (.stateAt e t) ty => .read m (.stateAt (postAtReturn ins olds e) t) ty
  | .app m f a => .app m (postAtReturn ins olds f) (postAtReturn ins olds a)
  | .eq m a b => .eq m (postAtReturn ins olds a) (postAtReturn ins olds b)
  | .ite m c a b =>
    .ite m (postAtReturn ins olds c) (postAtReturn ins olds a) (postAtReturn ins olds b)
  | .abs m n ty b => .abs m n ty (postAtReturn ins olds b)
  | .quant m k n ty tr b => .quant m k n ty (postAtReturn ins olds tr) (postAtReturn ins olds b)
  | e => e

/-- `p` with each postcondition that has a time binder checked in its body instead: an `assert`
of it (an `assume` for a free one), as `postAtReturn` reads it, at the end of each block that
returns. The run then evaluates its reads as those of an annotation, in the body's states. A
procedure without a body loses these postconditions: a call of it stops the run before its
postconditions are assumed (`callsWithoutBody`, or the stop that a precondition marks). -/
def postsInBody (globals : List Core.Expression.Ident) (p : Procedure) : Procedure :=
  match p.body with
  | none => { p with ensures := p.ensures.filter (!hasStamp ·.cond) }
  | some b =>
    let outs := p.outputs.map (·.1)
    let ins := (p.inputs.map (·.1)).filter (!outs.contains ·)
    let olds := (p.inputs.map (·.1)).filter outs.contains ++ globals
    let labeled := p.ensures.zip (postconditionLabels (p.ensures.map (·.label)))
    let checks : List IRCmd := (labeled.filter (hasStamp ·.1.cond)).map fun (post, label) =>
      let md := if post.md.getPropertySummary.isSome then post.md
        else post.md.withPropertySummary "postcondition"
      let e := postAtReturn ins olds post.cond
      if post.free then .cmd (.assume label e md) else .cmd (.check label e md)
    if checks.isEmpty then p else
    { p with
      ensures := p.ensures.filter (!hasStamp ·.cond)
      body := some { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
        match blk.transfer with
        | .finish _ => (l, { blk with cmds := blk.cmds ++ checks })
        | _ => (l, blk) } } }

/-- `prog` with the time binders of its annotations lowered for the run: its postconditions with
time binders checked in the bodies (`postsInBody`), then the annotations of each body lowered by
`stampBody`. -/
def lowerStamps (prog : UnorderedProgram) : UnorderedProgram :=
  let globals := prog.globals.map (·.1)
  prog.mapProcedures fun p =>
    let p := postsInBody globals p
    { p with body := p.body.map (stampBody prog p) }

/-- The name of a procedure of `prog` with a time binder (`hasStamp`) in a precondition, a
postcondition, a loop invariant, a command or a jump condition, and which of these it is in.
After `lowerStamps` there is none in a postcondition or an annotation; the front ends place time
binders only there. -/
def stampLeft? (prog : UnorderedProgram) : Option (String × String) :=
  prog.procedures.findSome? fun p =>
    let any (es : List Expr) := es.any hasStamp
    let blocks := (p.body.map (·.cfg.blocks)).getD []
    let kind? :=
      if any (p.requires.map (·.cond)) then some "a precondition"
      else if any (p.ensures.map (·.cond)) then some "a postcondition"
      else if p.body.any (fun b => any (b.invariants.flatMap (·.invariants.map (·.2)))) then
        some "a loop invariant"
      else if blocks.any (fun (_, blk) => any (blk.cmds.flatMap ProgramNames.cmdExprs)) then
        some "a command"
      else if blocks.any (fun (_, blk) => any blk.transfer.guards) then some "a jump condition"
      else none
    kind?.map (p.name, ·)

/-- The body `b` with, when it records its entry state (`snapshot entryLabel`), a
`snapshot releaseLabel` at the end of each block that returns, which drops the records of the
body and of the calls it made: nothing reads them after the return. So a run holds the records of
the calls in progress only. -/
def releaseAtReturns (b : Body) : Body :=
  if !b.cfg.blocks.any (·.2.cmds.any fun | .snapshot l _ => l == entryLabel | _ => false) then b
  else { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
    match blk.transfer with
    | .finish _ => (l, { blk with cmds := blk.cmds ++ [.snapshot releaseLabel .empty] })
    | _ => (l, blk) } }

/-- The refusal of a function that a run may evaluate (`usedFunctions`) whose input or output has
a reference type: the interpreter's references are values of `$Composite`, which the function's
signature does not take. A function whose value is unspecified (`unspecifiedFunction`) is not refused:
`withOpaqueValues` erases its signature. -/
def refuseRefFunctions (prog : UnorderedProgram) : Except String Unit :=
  let used := usedFunctions prog
  (prog.functions.filter fun f => used.contains f.name.name && !unspecifiedFunction f).forM fun f =>
    (f.inputs.map (·.2) ++ [f.output]).forM fun t =>
      if (TypeCheck.eraseMono .lowered prog t).getTyConstructors.contains TypeCheck.Form.lowered.ref
      then throw s!"function {f.name.name}: the interpreter does not run a function over the \
        reference type {Std.format t}"
      else pure ()

/-- The refusal of a procedure with a body that, itself or through its callees, writes a global
outside its `modifies` clause (`LowerGlobals.effects`). -/
def checkModifies (prog : UnorderedProgram) : Except String Unit := do
  let eff := LowerGlobals.effects prog
  if let some p := prog.procedures.find? fun p =>
      p.body.isSome && ((eff.getD p.name {}).writes.any fun g => !(p.modifiesOf [g]).contains g) then
    throw s!"'{p.name}' writes a global outside its modifies clause"

/-- The refusal of a call of an entry procedure, which has no caller to take the globals from. -/
def checkEntriesNotCalled (prog : UnorderedProgram) : Except String Unit :=
  let entries := (prog.procedures.filter isEntry).map (·.name)
  let called := prog.procedures.findSome? fun pr => pr.body.bind fun b =>
    b.cfg.blocks.findSome? fun (_, blk) => blk.cmds.findSome? fun c =>
      (c.callees prog).find? entries.contains
  match called with
  | some q => .error s!"call of '{q}': entry procedures cannot be called"
  | none => .ok ()

/-- The refusal of a procedure with an inferred `throws` clause (`Procedure.throwsInferred`) and no body:
there is nothing to infer from, so the type must be declared. -/
def checkInferredHaveBodies (prog : UnorderedProgram) : Except String Unit :=
  match prog.procedures.find? fun p => p.throwsInferred && p.body.isNone with
  | some p => .error s!"cannot infer the `throws` type of procedure '{p.name}': it has no body. Declare the `throws` type instead."
  | none => .ok ()

/-- `TypeCheck.run` without its checks of time binders and of state-reading functions (`timeBindCheck`,
`timeTypeCheck`): the run lowers the time binders it evaluates (`lowerStamps`) before it type checks, and a constraint
may read the globals (`Form.globalsInConstraints`), which the elaboration of a constraint that `timeTypeCheck` types
does not bind. -/
def typeCheckRun (F : TypeCheck.Form) (prog : UnorderedProgram) : Except String UnorderedProgram := do
  let C ← TypeCheck.context F prog
  TypeCheck.checkStateFuncs F prog C
  let tysG ← prog.globals.foldlM (init := ({} : TypeCheck.Tys)) fun acc (x, t) => do
    TypeCheck.bindTys acc x (← TypeCheck.eraseTy F prog t)
  let globalInit ← prog.globalInit.mapM (TypeCheck.checkBaseCmd F prog C tysG)
  let constrained ← prog.constrained.mapM
    (TypeCheck.checkConstrained F prog C (globals := TypeCheck.constraintGlobals F prog))
  let functions ← prog.functions.mapM fun f => do
    let Γ := f.inputs.map fun (x, t) => ((⟨x.name, ()⟩ : Core.Expression.Ident), TypeCheck.eraseMono F prog t)
    let body ← f.body.mapM fun b => ((TypeCheck.annotate F prog C Γ (LocExpr.ofCore b)
      (some (TypeCheck.eraseMono F prog f.output))).bind LocExpr.toCore).mapError
      fun e => s!"function {f.name.name}: {e}"
    return { f with body }
  let procedures ← prog.procedures.mapM fun p =>
    (TypeCheck.checkProcedure F prog C p).mapError fun e => s!"procedure {p.name}: {e}"
  return { prog with globalInit, constrained, functions, procedures }

/-- The checks a program passes before it runs: no function a run evaluates is over a reference
type (`refuseRefFunctions`), no procedure writes a global outside its `modifies` clause
(`checkModifies`), no procedure calls an entry procedure (`checkEntriesNotCalled`), no procedure with an
inferred `throws` clause lacks a body (`checkInferredHaveBodies`), and the program
type checks (`typeCheckRun`), which annotates its operators with their types, as the evaluator needs them; a
constraint may read the globals. The program it gives is the annotated one, in which the annotations of the bodies and
the postconditions with time binders are lowered (`lowerStamps`), after the loop invariants are made asserts
(`invariantsAsAsserts`), and a time binder that `lowerStamps` leaves is refused (`stampLeft?`), as is a
state-reading function, which only the route to Core lowers (`HeapExplicit.lowerStateFuncs`). -/
def checkProgram (prog : UnorderedProgram) : Except StopReason UnorderedProgram := do
  if !prog.stateFunctions.isEmpty then
    throw (.lowering "the program has a state-reading function, which only the route to Core lowers")
  let prog := lowerStamps (prog.mapProcedures fun p => { p with body := p.body.map invariantsAsAsserts })
  if let some (p, kind) := stampLeft? prog then
    throw (.lowering s!"procedure {p}: a time binder in {kind}, which the run does not evaluate")
  (refuseRefFunctions prog *> checkModifies prog *> checkEntriesNotCalled prog *>
    checkInferredHaveBodies prog *>
    typeCheckRun { TypeCheck.Form.source with globalsInConstraints := true } prog).mapError
    StopReason.typeError

/-- A program ready to run entry procedures: the checked and lowered one (`checkProgram`), in which the `throws` clause
of a procedure that marks it inferred (`Procedure.throwsInferred`) is the type of the exceptions it lets escape
(`inferThrows`), and which has the functions of its unspecified values (`withOpaqueValues`) and releases the records of
its entry state at each return (`releaseAtReturns`); its factory, or why it has none, which stops only the entry
procedures that run (`StopReason.invalidDatatypes`); and the oracle of the unspecified values. -/
structure Prepared where
  prog : UnorderedProgram
  factory : Except StopReason LFactory
  oracle : Oracle
  /-- The array types of `prog` (`LowerComposites.arrayTypes`), which a run reads rather than computes. -/
  arrays : List LMonoTy
  /-- The callees of `prog` (`calleeTable`), each framed once, when a call first enters it, for all the runs. -/
  callees : Std.HashMap String (Thunk IProcedure)

/-- The configuration of a run of a prepared program. -/
def Prepared.hostCfg (pre : Prepared) : HostCfg :=
  { prog := pre.prog, oracle := pre.oracle, arrays := pre.arrays, callees := pre.callees }

/-- The program `prog` checked and lowered once (`checkProgram`), which annotates its operators with their types, as the
evaluator needs them, and lowers its time binders, and in which a procedure whose `throws` clause is marked inferred
gets the type of the exceptions it lets escape (`inferThrows`), so that they reach the caller's handlers. The records
of the entry state are released at each return (`releaseAtReturns`), after the type checker, which allows one snapshot
per label, and the program gets the functions of its unspecified values (`withOpaqueValues`). Nothing else of it is
lowered. The error is the one `checkProgram` gives. It is the preparation that `runPrepared` runs each entry
procedure from, so that a program with many entry procedures is checked once. -/
def prepare (prog : UnorderedProgram) : Except StopReason Prepared := do
  let prog := inferThrows (← checkProgram prog)
  let prog := (withOpaqueValues prog).mapProcedures fun p => { p with body := p.body.map releaseAtReturns }
  let form : TypeCheck.Form := { TypeCheck.Form.lowered with declareRef := true, eraseDecls := true }
  let oracle : Oracle := match TypeCheck.context form prog with
    | .ok C => fun lf ty n => (defaultValue prog lf ty n).map fun v =>
        (TypeCheck.annotate form prog C [] v (LTy.toMonoType? (ty : LTy))).toOption.getD v
    | .error _ => defaultValue prog
  return { prog, oracle, arrays := LowerComposites.arrayTypes prog, callees := calleeTable prog
           factory := (programFactory prog).mapError fun e => .invalidDatatypes e.message }

/-- Run `name` of a prepared program as its entry: how the run ended, and the trace up to there, also when a stop
ended it. A name that is no procedure, or the name of one without a body, ends it on `procedureWithoutBody`. -/
def runPrepared (pre : Prepared) (fuel : Nat) (name : ProcName) : Except StopReason Config × Trace :=
  match pre.prog.findProcedure? name with
  | none => (.error (.procedureWithoutBody name), [])
  | some p =>
    if p.body.isNone then (.error (.procedureWithoutBody p.name), []) else
    match pre.factory with
    | .error e => (.error e, [])
    | .ok lf =>
      let (r, st) := (((startProc pre.prog lf fuel p).run pre.hostCfg).run).run {}
      (r, st.trace.toList)

/-- Run `name` of `prog` as its entry: how the run ended, and the trace up to there, also when a
stop ended it. The program is prepared first (`prepare`). To run several entry procedures of one program,
prepare it once and use `runPrepared`. -/
def runTraced (prog : UnorderedProgram) (fuel : Nat) (name : ProcName) : Except StopReason Config × Trace :=
  match prepare prog with
  | .error e => (.error e, [])
  | .ok pre => runPrepared pre fuel name

def runEntry (prog : UnorderedProgram) (fuel : Nat) (p : Procedure) : Except StopReason RunResult :=
  match runTraced prog fuel p.name with
  | (.ok c, trace) => .ok { final := c, trace }
  | (.error e, _) => .error e

def evalsTo (a : EventArg) (b : Bool) : Bool :=
  match InterpLang.boundedEval (P := CortexExpression) exprFuel a.factory a.store a.expr with
  | some v => InterpLang.boolLit? (P := CortexExpression) v == some b
  | none => false

/-- What a check's condition comes to in a run. -/
inductive CheckOutcome where
  | holds
  | fails
  /-- An unspecified value leaves it undecided (`unspecifiedUse?`), for the reason given. -/
  | undecided (why : String)
  | unevaluated

/-- The outcome of the condition of event `a`. -/
def checkOutcome (a : EventArg) : CheckOutcome :=
  match (InterpLang.boundedEval (P := CortexExpression) exprFuel a.factory a.store a.expr).bind
      (InterpLang.boolLit? (P := CortexExpression)) with
  | some true => .holds
  | some false => .fails
  | none => match unspecifiedUse? exprFuel a.factory a.store a.expr with
    | some why => .undecided why
    | none => .unevaluated

/-- The assertions of `trace` in order, each with its summary and outcome. -/
def classify (trace : Trace) : List (MD × String × CheckOutcome) :=
  trace.filterMap fun
    | .assert a | .check a =>
      some ((a.metadata : MD), ((a.metadata : MD).getPropertySummary).getD "assertion",
        checkOutcome a)
    | .assume _ | .cover _ => none

def unevaluated (trace : Trace) : Nat := (classify trace).countP (·.2.2 matches .unevaluated)

/-- The checks of `checks` that fail, each with its summary. -/
def failuresOf (checks : List (MD × String × CheckOutcome)) : List (MD × String) :=
  checks.filterMap fun (md, summary, o) => if o matches .fails then some (md, summary) else none

def failures (trace : Trace) : List (MD × String) := failuresOf (classify trace)

/-- `result` and `trace`, unless an unspecified value would decide an assumption of `trace`, or an assumption that uses
one does not evaluate even with the substitutes of `unspecifiedUse?`: then a stop at the first such assumption
(`implementationDefined`) and the trace before it. The run cannot tell which implementations satisfy such an assumption,
if any, so it claims no failure past it. One without a source location, such as a callee's of its precondition, stops
the run at the last event before it that has one. -/
def stopAtUndecidedAssumption {α : Type} (result : Except StopReason α) (trace : Trace) :
    Except StopReason α × Trace :=
  let undecided (a : EventArg) : Option String := match checkOutcome a with
    | .undecided why => some why
    | .unevaluated => (unspecifiedIn exprFuel a.factory a.store a.expr).head?.map (s!"{·} is unspecified")
    | _ => none
  match trace.zipIdx.findSome? fun
      | (.assume a, i) => (undecided a).map fun why => (i, (a.metadata : MD), why)
      | (.assert _, _) | (.check _, _) | (.cover _, _) => none with
  | some (i, md, why) =>
    let before := trace.take i
    let mds := md :: before.reverse.map fun
      | .assert a | .check a | .assume a | .cover a => (a.metadata : MD)
    let at_ := (mds.find? fun md => (Imperative.getFileRange md).isSome).getD md
    (.error (.at at_ (.implementationDefined why)), before)
  | none => (result, trace)

end

end Cortex.Interp
