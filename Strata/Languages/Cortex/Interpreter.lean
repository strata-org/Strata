/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapDefaults
public import Strata.Languages.Cortex.HeapFactoryCheck
public import Strata.Languages.Cortex.ExpressionInterp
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
  /-- A command used an unspecified value (`opaqueValue`) in a way the value would decide: `what` says which. -/
  | implementationDefined (what : String)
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

/-- The constructor of the unspecified values of type `ty` (`opaqueValue`). -/
@[expose] def opaqueCtor (ty : LMonoTy) : String := s!"$opaque:{mangle ty}"

/-- The function that a value of `tag` applies to the keys (`opaqueValue`). It has no body, so an application of it
does not evaluate. -/
@[expose] def opaqueKeys (tag : String) : String := s!"$opaqueKeys:{tag}"

/-- The value of type `ty` of `tag`, a function without a body, at `keys`: `opaqueCtor ty` applied to a function whose
body applies `opaqueKeys tag` to the keys. The function makes it a value (`Lambda.LExpr.isValue`), as Core does not
evaluate under a binder. Core decides it equal to another value only when that is the same, of the same tag and keys
(`Lambda.LExpr.eql`), and gets stuck at any other use of it. -/
@[expose] def opaqueValue (ty : LMonoTy) (tag : String) (keys : List Core.CoreExpr) : Core.CoreExpr :=
  let op (n : String) : Core.CoreExpr := .op Core.coreLoc ⟨n, ()⟩ none
  .app Core.coreLoc (op (opaqueCtor ty))
    (.abs Core.coreLoc "_" (some .int) (Lambda.LExpr.mkApp Core.coreLoc (op (opaqueKeys tag)) keys))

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
@[expose] def stopAtUnspecified (fuel : Nat) (f : LFactory) (σ : Core.Expression.Ident → Option Expr)
    (es : List Expr) (x : m Store) : m Store :=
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
  | .cast x _ e _ _ => do
    setVar σ x (← evalExpr fuel f σ e)
  | .new x c [] _ => do
    if (prog.findComposite? c).isNone then throwThe StopReason (.typeError s!"unknown class {c}")
    allocTo σ x c (newObject prog c)
  | .new _ _ (_ :: _) _ => throwThe StopReason (.notLowered "new with initializers")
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
    | .ok o => allocTo σ x (LowerComposites.arrayTag (arrayTy t)) o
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
    -- A target of a hoisted read is read in the current store: a recorded store may hold the
    -- value it had before the read.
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
        | (_, x) :: after, .read _ (.var y) _ =>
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

/-- Whether `c` is a hoisted read of a variable in a recorded state (`atLabel?`), which `extCmd`
runs. -/
@[expose] def atVarRead : Cmd CortexExpression → Bool
  | .set (.var x) (.det (.read _ (.var _) _)) _ => (atLabel? x).isSome
  | _ => false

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
    pure (.done (← stopAtUnspecified fuel env.factory env.store.get (extExprs c)
      (extCmdWith prog arrays fuel env.factory env.store c)))

/-- `viewWith` at the array types of `prog`. -/
@[expose] def view [HeapEffects m] (prog : UnorderedProgram) : IRCmd → CmdView CortexExpression IRCmd Hdr m :=
  viewWith prog (LowerComposites.arrayTypes prog)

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
          { cmds := [.cmd (.check "$stop" HasBool.ff ((.empty : MD).withPropertySummary s))],
            transfer := .jump body.entry }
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

/-- The stepper of the interpreter, at the array types `arrays` of `prog`. A run binds
`LowerComposites.arrayTypes prog` once and passes it here (`startProc`), since computing it is a
traversal of the whole program. -/
@[expose] def stepperWith [HeapEffects m] (prog : UnorderedProgram) (arrays : List LMonoTy) :
    Imperative.StepCmdM CortexExpression IRCmd m :=
  fun fuel env c =>
    locatedAt (IRCmd.md c) (stepCmdWith (viewWith prog arrays) (fun c x => locatedAt (IRCmd.md c) x)
      (calleeTable prog) .execute Imperative.defaultMaxCallDepth fuel env c)

@[expose] def stepper [HeapEffects m] (prog : UnorderedProgram) :
    Imperative.StepCmdM CortexExpression IRCmd m :=
  stepperWith prog (LowerComposites.arrayTypes prog)

/-- The first source location the run reaches from `cmds` and then `tr`: the passes that lower a program add commands
and jumps without one, as the prologue of an entry, which runs before its first command. A jump without a location
to one block is followed there, at most `n` blocks deep. -/
@[expose] def firstLocated (g : Cortex.LCFG) :
    Nat → List IRCmd → Imperative.TransferCmd Label CortexExpression → MD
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
      | _, .condGoto _ _ _ md | _, .finish md | _, .nondetGoto _ _ md => md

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
            | .inBlock _ _ [] (.condGoto _ _ _ md) _ | .inBlock _ _ [] (.nondetGoto _ _ md) _ =>
              locatedAt md (Imperative.stepInterpCFG step fuel cfgc)
            | _ => Imperative.stepInterpCFG step fuel cfgc
          go n next

abbrev Oracle := LFactory → Core.Expression.Ty → Nat → Option Expr

structure HostState where
  trace : Array Event := #[]
  choices : Nat := 0
  /-- The heap of the run. -/
  hs : HState := {}
  /-- The states the run recorded for the time stamps other than `current`, by index, but those
  that a return released (`releaseLabel`). -/
  snaps : Array (Imperative.RStore CortexExpression × HState) := #[]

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
  takeSnapshot σ := modifyGetThe HostState fun st =>
    (st.snaps.size, { st with snaps := st.snaps.push (σ, st.hs) })
  getSnapshot k := return (← getThe HostState).snaps[k]?
  releaseSnapshots k := modifyThe HostState fun st => { st with snaps := st.snaps.shrink k }

structure RunResult where
  final : Config
  trace : Trace

/-- The functions an expression of `prog` may call: Core's, the floating-point ones, those of
the program's datatypes and the program's own. The datatypes are registered by groups of mutually
recursive ones (`Ordering.checkedDatatypeGroups`), as `TypeCheck.context` registers them, so that
the eliminator of a datatype has the same type in the checker and in the evaluator, and a datatype
name declared twice is refused. -/
def programFactory (prog : UnorderedProgram) : Except Strata.Message LFactory := do
  let F ← Lambda.FactoryG.addFactory Core.Factory FloatFactory.factory
  let gs ← (Ordering.checkedDatatypeGroups prog.datatypes).mapError Strata.Message.fromString
  let F ← gs.foldlM (init := F) fun F g => do
    Lambda.FactoryG.addFactory F (← Lambda.genBlockFactory (T := Core.CoreLParams) g)
  Lambda.FactoryG.addFactory F (Lambda.FactoryG.ofArray prog.functions.toArray)

def isEntry (p : Procedure) : Bool :=
  match p.md.findElem Imperative.MetaData.interpretEntry with
  | some { value := .switch true, .. } => true
  | _ => false

/-- The CFG an entry procedure runs: when `globalInit` is nonempty, the body's CFG with a fresh
entry block in front, which runs the `globalInit` commands and then jumps to the body's entry;
otherwise the body's CFG unchanged. -/
@[expose] def entryCfg (prog : UnorderedProgram) (body : Body) :
    Imperative.DetCFG CortexExpression IRCmd :=
  if prog.globalInit.isEmpty then body.cfg else
    let entry := freshLabel "$globalsEntry" (body.cfg.blocks.map (·.1))
    let initBlock : Cortex.LBlock :=
      { cmds := prog.globalInit.map .cmd, transfer := .jump body.cfg.entry }
    { entry := entry, blocks := (entry, initBlock) :: body.cfg.blocks }

/-- Start `p` as the program's entry: its frame has no caller to take the globals from, so
the globals are defined by running `globalInit` first, in a block in front of the body. -/
def startProc (prog : UnorderedProgram) (f : LFactory) (fuel : Nat) (p : Procedure) : HostM Config := do
  -- Bound once for the run and passed to `stepperWith`, not through `stepper prog`, which is equal
  -- but may recompute it at each step.
  let arrays := LowerComposites.arrayTypes prog
  match p.body with
  | none => throwThe StopReason (.procedureWithoutBody p.name)
  | some body =>
    let outs ← (p.outputs.map Prod.snd).mapM (chooseTyped f Store.empty)
    let σ₀ := Store.empty.bindPositional (p.outputs.map Prod.fst) outs
    let g := entryCfg prog body
    runCFG (stepperWith prog arrays).toStore fuel (.atBlock g g.entry { store := σ₀, factory := f })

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
    let body := opaqueValue fn.output fn.name.name (fn.inputs.map fun x => .read Core.coreLoc x.1 none)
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

/-- `b` with the condition of each jump set, right before the jump, to a fresh variable that a new entry block
declares. The step of a command stops the run where it uses an unspecified value (`stopAtUnspecified`); a jump's
does not, and Core's call rule takes a callee's jumps itself. A condition that is a variable or a literal stays: a
variable holds a value, and no unspecified value is a Boolean (`opaqueValueTy`). -/
def hoistJumpConditions (b : Body) : Body :=
  let hoisted : Imperative.TransferCmd Label CortexExpression → Bool
    | .condGoto (.read ..) .. | .condGoto (.const ..) .. | .finish _ | .nondetGoto .. => false
    | .condGoto .. => true
  let cond (i : Nat) := s!"$jumpCond{i}"
  let blocks := b.cfg.blocks.zipIdx.map fun ((l, blk), i) => match blk.transfer with
    | .condGoto e lt lf md =>
      if hoisted blk.transfer then
        (l, { blk with cmds := blk.cmds ++ [.cmd (.set (.var ⟨cond i, ()⟩) (.det e) md)],
                       transfer := .condGoto (mkFvar (cond i)) lt lf md })
      else (l, blk)
    | _ => (l, blk)
  let decls := b.cfg.blocks.zipIdx.filterMap fun ((_, blk), i) =>
    if hoisted blk.transfer then some (IRCmd.cmd (.init ⟨cond i, ()⟩ (.forAll [] .bool) .nondet .empty)) else none
  if decls.isEmpty then b else
    let entry := freshLabel "$jumpConds" (b.cfg.blocks.map (·.1))
    { b with cfg := { entry, blocks := (entry, { cmds := decls, transfer := .jump b.cfg.entry }) :: blocks } }

/-! ## Time binders

The run evaluates an annotation (an `assert`, an `assume`, a `cover`, and a loop invariant, which
the run checks as an `assert`) after `lowerStamps` hoists the reads of locations that are not
variables, and of variables bound to a time stamp other than `current`, into commands in front of
it: a read of a field or an element of the current heap is a heap command; a read bound to a stamp
`t` other than `current` reads into a target `atTarget l i`, where `l` is the label of the state
that `t` reads (`stampLabel?`), and `extCmd` runs it on the state recorded under `l`. The body
records its entry state under `entryLabel` with a `snapshot` at its start, and its custom
snapshots as the program's `snapshot` commands do. An `assert` or an `assume` of `c ==> e`,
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

def lower (prog : UnorderedProgram) : Except String UnorderedProgram := do
  let prog := lowerStamps <|
    prog.mapProcedures fun p => { p with body := p.body.map invariantsAsAsserts }
  if let some (p, kind) := stampLeft? prog then
    throw s!"procedure {p}: a time binder in {kind}, which the run does not evaluate"
  let typed ← match ← runPasses (sharedPasses true ++ interpreterPasses) (.unordered prog) with
    | .unordered p => pure p
    | .ordered _ => throw "the shared passes gave an ordered program"
  let prog := withOpaqueValues typed
  let prog ← (LowerCTE.runTests true true prog).mapError (s!"LowerCTE: {·}")
  let prog ← (InoutArgs.run prog).mapError (s!"InoutArgs: {·}")
  let prog := eraseArrays prog
  if !hasOpaqueValues prog then return prog
  return prog.mapProcedures fun p => { p with body := p.body.map hoistJumpConditions }

/-- The refusal of a function that a run may evaluate (`usedFunctions`) whose input or output has
a reference type (a class, a `$Any…` type or an array type, `TypeCheck.eraseMono`). The lowering
rewrites the `$Any…` types of a function's signature to `$Composite` (`LowerCompositesRef`,
`ConcretizeRef`), but keeps its class and array types, which the lowered program's references,
values of `$Composite`, do not have. The signature of a function over a `$Any…` type does
type-check after that rewrite, and the refusal covers it too: it refuses every type that erases
to one that mentions `$Composite`, which is wider than the typing reason. A function that no run
evaluates is not refused, nor is one whose value is unspecified (`unspecifiedFunction`): `withOpaqueValues`
erases its signature. -/
def refuseRefFunctions (prog : UnorderedProgram) : Except String Unit :=
  let used := usedFunctions prog
  (prog.functions.filter fun f => used.contains f.name.name && !unspecifiedFunction f).forM fun f =>
    (f.inputs.map (·.2) ++ [f.output]).forM fun t =>
      if (TypeCheck.eraseMono .lowered prog t).getTyConstructors.contains TypeCheck.Form.lowered.ref
      then throw s!"function {f.name.name}: the interpreter does not run a function over the \
        reference type {Std.format t}"
      else pure ()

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

/-- `prog` lowered for a run (`lower`) and type-checked, with the records of the entry state
released at each return (`releaseAtReturns`), after the type checker, which allows one snapshot
per label. -/
def prepare (prog : UnorderedProgram) : Except StopReason UnorderedProgram := do
  (refuseRefFunctions prog).mapError StopReason.typeError
  let prog ← (lower prog).mapError StopReason.lowering
  let prog ← (TypeCheck.run .lowered prog).mapError StopReason.typeError
  let prog := prog.mapProcedures fun p => { p with body := p.body.map releaseAtReturns }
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
