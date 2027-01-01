/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module
public import Strata.Util.FileRange
public import Strata.Util.Provenance
import Strata.Util.IonDeserializer

/-!
# Cortex wire format

A serializable form of a Cortex program, for frontends that emit Cortex
directly. Its Ion encoding is the one `getIonSerializer%` gives the Java side.

Expressions name Core functions by their factory names (`Int.Add`,
`Bool.And`, …) and the program's functions; Core's type checker resolves them.
Types are primitives, the names of composites and constrained types the program
declares, the array types over them, and the applications of a prelude's generic datatypes to
them (`NullableRef<C>`). Every local, a handler's binder
included, is declared by an `init` before it is assigned. A procedure or a
composite may carry metadata entries: facts the frontend records for backends,
which Cortex keeps but does not interpret.
-/

namespace Cortex.Wire

public section

open Imperative Lambda

inductive Ty where
  | int
  | bool
  /-- Core's `string`, an SMT-LIB string. -/
  | string
  /-- Core's `u16String`, a string of UTF-16 code units (`Strata.Str.Carrier.units`). -/
  | u16String
  /-- Core's `u8String`, a string of bytes (`Strata.Str.Carrier.bytes`): Go's `string`. -/
  | u8String
  | real
  | bv (width : Nat)
  | named (name : String)
  /-- The type of the arrays whose elements have type `elem`. -/
  | array (elem : Ty)
  /-- The type constructor `name` applied to `args`, `NullableRef<C>` for the Java prelude's
  `NullableRef` at the class `C` (`app "NullableRef" [named "C"]`). Only a generic datatype of
  a prelude has type arguments; `Program.toCortexWithPreludes` refuses any other application. A
  constructor without arguments is written `named`. -/
  | app (name : String) (args : List Ty)
  deriving Repr, Inhabited

inductive Expr where
  | var (name : String)
  | int (value : Int)
  | bool (value : Bool)
  | str (value : String)
  /-- A `u16String` of the UTF-16 code units `units`, each below `0x10000`. A lone surrogate is
  a unit like any other, so the literal holds any Java string. -/
  | u16str (units : List Nat)
  /-- A `u8String` of the bytes `bytes`, each below `0x100`. Any byte sequence is one, valid UTF-8
  or not, so the literal holds any Go string. -/
  | u8str (bytes : List Nat)
  | bv (width : Nat) (value : Int)
  | op (name : String) (args : List Expr)
  | ite (cond thenExpr elseExpr : Expr)
  | eq (lhs rhs : Expr)
  /-- The field `field` of the class `owner` of the object that `obj` refers to: a read of the
  location `obj.field` of the heap. -/
  | field (obj : Expr) (owner field : String)
  /-- The value of `e` at the entry of the running procedure, `e@entry` (`Cortex.Location.stateAt`):
  its reads read the entry state. Only an input or a global has an entry value, so every variable
  `e` reads is one (`Expr.entryReads`). -/
  | old (e : Expr)
  /-- The element at `index` of the array `arr`: a read of the location `arr[index]` of the heap,
  without the bounds check of `readElem`. -/
  | elem (arr index : Expr)
  deriving Repr, Inhabited

inductive Cmd where
  | init (name : String) (ty : Ty) (value : Option Expr) (source : Strata.FileRange)
  | set (name : String) (value : Option Expr) (source : Strata.FileRange)
  | assert (label : String) (cond : Expr) (summary : Option String) (source : Strata.FileRange)
  | assume (label : String) (cond : Expr) (source : Strata.FileRange)
  | new (lhs : String) (ty : String) (source : Strata.FileRange)
  | readField (lhs : String) (obj : Expr) (owner field : String) (source : Strata.FileRange)
  | writeField (obj : Expr) (owner field : String) (rhs : Expr) (source : Strata.FileRange)
  | instanceOf (lhs : String) (obj : Expr) (ty : Ty) (source : Strata.FileRange)
  | newArray (lhs : String) (elemTy : Ty) (len : Expr) (source : Strata.FileRange)
  | readElem (lhs : String) (arr : Expr) (index : Expr) (elemTy : Ty) (source : Strata.FileRange)
  | writeElem (arr : Expr) (index : Expr) (rhs : Expr) (elemTy : Ty) (source : Strata.FileRange)
  | arrayLength (lhs : String) (arr : Expr) (source : Strata.FileRange)
  | instanceOfComponent (lhs : String) (obj : Expr) (arr : Expr) (source : Strata.FileRange)
  | call (lhs : List String) (proc : String) (args : List Expr) (source : Strata.FileRange)
  | virtualCall (lhs : List String) (owner method : String) (args : List Expr) (source : Strata.FileRange)
  | throw (exn : Expr) (summary : Option String) (source : Strata.FileRange)
  deriving Repr, Inhabited

inductive Transfer where
  | goto (target : String) (source : Strata.FileRange)
  | condGoto (cond : Expr) (thenTarget elseTarget : String) (source : Strata.FileRange)
  | finish (source : Strata.FileRange)
  deriving Repr, Inhabited

structure Block where
  label : String
  cmds : List Cmd
  transfer : Transfer
  deriving Repr, Inhabited

structure Handler where
  covered : List String
  catchType : Option String
  binder : String
  target : String
  source : Strata.FileRange
  deriving Repr, Inhabited

structure Invariant where
  name : String
  cond : Expr
  summary : Option String
  source : Strata.FileRange
  deriving Repr, Inhabited

structure LoopInvariants where
  header : String
  invariants : List Invariant
  deriving Repr, Inhabited

structure Body where
  entry : String
  blocks : List Block
  handlers : List Handler
  /-- Whether the body is opaque: a call takes the procedure's contract. -/
  isOpaque : Bool := false
  invariants : List LoopInvariants := []
  deriving Repr, Inhabited

structure Param where
  name : String
  ty : Ty
  deriving Repr, Inhabited

/-- A global variable. `init` is its value when an entry procedure starts; without one it
starts with an arbitrary value of its type. Every other procedure starts with an arbitrary
value in each global. -/
structure Global where
  name : String
  ty : Ty
  init : Option Expr
  source : Strata.FileRange
  deriving Repr, Inhabited

/-- A function without a body: its value is unspecified, the same for the same arguments, such as a hash
(`Cortex.Interp.unspecifiedFunction`). Its result type is `int`, `real`, a string type or a bitvector type. -/
structure Function where
  name : String
  inputs : List Param
  output : Ty
  deriving Repr, Inhabited

/-- A precondition over the procedure's inputs, checked at each call with the
call's location and `summary`. The wire format has no free precondition: only passes produce
one (`Cortex.Precondition.free`). -/
structure Precondition where
  cond : Expr
  summary : Option String
  deriving Repr, Inhabited

/-- A postcondition, checked when the procedure returns normally. It reads the parameters
and the globals at return, an input at its entry value, and the entry values `old(e)` (or the
variable `old x` for an input or a global `x`). -/
structure Postcondition where
  /-- The source's name for this postcondition, reported when it fails; empty when the source
  gave none, in which case Core names it `ensures_i`, `i` its index among the procedure's
  postconditions (`Cortex.postconditionLabels`). The labels of a procedure's postconditions,
  after that naming, are distinct, and none is the label of an `assert` of its body in the wire
  input. Lowering adds asserts of its own (`uncaught_exception`, `constraint_…`), whose labels
  are not checked against them. -/
  label : String
  cond : Expr
  summary : Option String
  source : Strata.FileRange
  /-- Whether the postcondition is free: assumed by callers, not checked. -/
  free : Bool := false
  deriving Repr, Inhabited

/-- The value of a procedure's or a composite's metadata entry. -/
inductive MetaValue where
  | str (value : String)
  | bool (value : Bool)
  /-- A structured fact, such as an annotation with its element values, as an expression:
  usually operations over literals. Converting to Cortex refuses one that names a variable or that
  Core can't hold. -/
  | tree (value : Expr)
  deriving Repr, Inhabited

/-- A fact that a frontend records about a procedure or a composite and that Cortex has no
construct for, such as a procedure's name, signature or annotations in the source language, for a
backend that needs them. A key is two identifiers joined by a dot, `java.owner`, the form
of the dialect-prefixed keys of Core's metadata annotations (`python.source_line`). Cortex's own
metadata labels have no dot, so an entry never names one of them. A key may repeat (one entry
per annotation, say); a reader of a single-valued key takes the first, as `findElem` does. -/
structure MetaEntry where
  key : String
  value : MetaValue
  deriving Repr, Inhabited

structure Procedure where
  name : String
  inputs : List Param
  outputs : List Param
  throws : Option String
  requires : List Precondition
  body : Option Body
  entry : Bool
  source : Strata.FileRange
  /-- Whether the procedure models code that Strata does not see (`Cortex.Procedure.external`).
  A message without the field reads as `false`. -/
  external : Bool := false
  /-- Whether `throws` is an inferred clause (`Cortex.Procedure.throwsInferred`). A message without
  the field reads as `false`. -/
  throwsInferred : Bool := false
  ensures : List Postcondition := []
  /-- The globals the procedure may write; every global when absent. -/
  modifies : Option (List String) := none
  /-- Each entry becomes an element of the procedure's metadata, after the provenance and
  the entry flag. -/
  metadata : List MetaEntry := []
  deriving Repr, Inhabited

structure Field where
  name : String
  ty : Ty
  deriving Repr, Inhabited

/-- An entry of a composite's dispatch table (`Cortex.CompositeDecl.selects`): a virtual call that names procedure
`called` runs `target` on an object of the composite, or of a subtype without a nearer entry for the call. -/
structure Select where
  called : String
  target : String
  deriving Repr, Inhabited

structure Composite where
  name : String
  extending : List String
  fields : List Field
  selects : List Select := []
  /-- Each entry becomes an element of the composite's metadata, in order. -/
  metadata : List MetaEntry := []
  deriving Repr, Inhabited

structure Constrained where
  name : String
  base : Ty
  binder : String
  constraint : Expr
  witness : Option Expr
  /-- The composite or array type that the type stands for as an array element type; see
  `Cortex.ConstrainedDecl.component`. -/
  component : Option Ty := none
  /-- The property summary of the check that a value meets the constraint; see
  `Cortex.ConstrainedDecl.summary`. -/
  summary : Option String := none
  deriving Repr, Inhabited

structure Program where
  composites : List Composite
  constrained : List Constrained
  procedures : List Procedure
  globals : List Global := []
  /-- The functions expressions may apply, besides Core's, each without a body. -/
  functions : List Function := []
  /-- Preludes whose procedures the program calls, such as `"java"`; see
  `Cortex.Preludes`. -/
  preludes : List String := []
  /-- Whether an array type is a subtype of the array type of each supertype of its element
  type, when the element type is a composite or an array type, or a constrained type with
  such a `component`. -/
  covariantArrays : Bool := false
  /-- The composites that every array type is a subtype of. -/
  arrayParents : List String := []
  deriving Repr, Inhabited

mutual
def Ty.toMono : Ty → LMonoTy
  | .int => .int
  | .bool => .bool
  | .string => .string
  | .u16String => .u16String
  | .u8String => .u8String
  | .real => .real
  | .bv w => .bitvec w
  | .named n => .tcons n []
  | .array elem => arrayTy elem.toMono
  | .app n args => .tcons n (Ty.toMonoList args)

/-- `Ty.toMono` on each type of a list. -/
def Ty.toMonoList : List Ty → List LMonoTy
  | [] => []
  | t :: ts => t.toMono :: Ty.toMonoList ts
end

def Ty.toLTy (t : Ty) : LTy := .forAll [] t.toMono

/-- The variables an expression mentions. -/
partial def Expr.vars : Expr → List String
  | .var n => [n]
  | .op _ args => args.flatMap Expr.vars
  | .ite c t e => c.vars ++ t.vars ++ e.vars
  | .eq a b => a.vars ++ b.vars
  | .field o _ _ => o.vars
  | .old e => e.vars
  | .elem a i => a.vars ++ i.vars
  | .int _ | .bool _ | .str _ | .u16str _ | .u8str _ | .bv .. => []

/-- The variables whose entry values `e` reads: the variables under `old`, and `g` for the
variable `old g`. -/
partial def Expr.entryReads : Expr → List String
  | .var n => match Core.CoreIdent.splitOlds n with
    | (_ + 1, g) => [g]
    | (0, _) => []
  | .op _ args => args.flatMap Expr.entryReads
  | .ite c t e => c.entryReads ++ t.entryReads ++ e.entryReads
  | .eq a b => a.entryReads ++ b.entryReads
  | .field o _ _ => o.entryReads
  | .old e => e.vars.map fun n => (Core.CoreIdent.splitOlds n).2
  | .elem a i => a.entryReads ++ i.entryReads
  | .int _ | .bool _ | .str _ | .u16str _ | .u8str _ | .bv .. => []

/-- The read of `e` at the entry of the running procedure. -/
def oldOf (e : Cortex.Expr) : Cortex.Expr := .read Core.coreLoc (.stateAt e .entry) none

/-- The Cortex expression of a wire expression at the position `pos`: `none` for the condition
of a postcondition, an `assert`, an `assume` or a loop invariant, which may read the state
(`old`, fields and array elements); `some p` for any other position, which `p` names in the
error. In a condition, the variable `old g` is `old` of `g`. -/
partial def Expr.toCoreIn (pos : Option String) : Expr → Except String Cortex.Expr
  | .var n => match pos, Core.CoreIdent.splitOlds n with
    | none, (k + 1, g) => pure (Nat.repeat oldOf (k + 1) (mkFvar g))
    | _, _ => pure (mkFvar n)
  | .int i => pure (intLit i)
  | .bool b => pure (if b then tt else ff)
  | .str s => match Strata.SmtStr.ofString? s with
    | some v => pure (.const Core.valueLoc (.strConst .smt v))
    | none => throw s!"the string literal {s.quote} has a code point at or above U+30000, \
        which Core's strings (SMT-LIB strings) do not hold"
  | .u16str us => match Strata.Str.StrOf.ofList? .units us with
    | some v => pure (.const Core.valueLoc (.strConst .units v))
    | none => throw s!"the u16String literal {us} has a unit at or above 0x10000, \
        which is not a UTF-16 code unit"
  | .u8str bs => match Strata.Str.StrOf.ofList? .bytes bs with
    | some v => pure (.const Core.valueLoc (.strConst .bytes v))
    | none => throw s!"the u8String literal {bs} has a byte at or above 0x100"
  | .bv w v => pure (.const Core.valueLoc (.bitvecConst w (BitVec.ofInt w v)))
  | .op n [] => pure (mkOp n)
  | .op n args => return mkCall n (← args.mapM (·.toCoreIn pos))
  | .ite c t e =>
    return .ite Core.coreLoc (← c.toCoreIn pos) (← t.toCoreIn pos) (← e.toCoreIn pos)
  | .eq a b => return .eq Core.coreLoc (← a.toCoreIn pos) (← b.toCoreIn pos)
  | .field o owner f => match pos with
    | none => return .read Core.coreLoc (.field (← o.toCoreIn pos) { owner, field := f }) none
    | some _ => throw s!"a read of the field {owner}.{f} that is not the whole right-hand \
      side of an assignment is not supported; assign it to a variable first"
  | .elem a i => match pos with
    | none => return .read Core.coreLoc (.elem (← a.toCoreIn pos) (← i.toCoreIn pos)) none
    | some p => throw s!"an array read in {p} is not supported; read it with readElem first"
  | .old e => match pos with
    | none => return oldOf (← e.toCoreIn pos)
    | some p => throw s!"old is accepted only in the conditions of postconditions, asserts, \
      assumes and loop invariants, not in {p}"

/-- The Cortex expression of a wire expression at a position that does not read the state,
named `pos` in the error. -/
def Expr.toCore (e : Expr) (pos : String := "this position") : Except String Cortex.Expr :=
  e.toCoreIn (some pos)

/-- The Cortex expression of a condition that may read the state. -/
def Expr.toCond (e : Expr) : Except String Cortex.Expr := e.toCoreIn none

/-- The Core expression of the right-hand side of an assignment: a field read is a location
read only as the whole right-hand side, with a receiver that reads no field. -/
def Expr.toCoreRhs : Expr → Except String Cortex.Expr
  | .field o owner f => return .read Core.coreLoc (.field (← o.toCore) { owner, field := f }) none
  | e => e.toCore "an assignment"

/-- A range whose file path is empty stands for no location. -/
def mdOf (source : Strata.FileRange) : Cortex.MD :=
  match source.file with
  | .file "" => .empty
  | _ => MetaData.ofProvenance (Strata.Provenance.ofSourceRange source.file source.range)

/-- Whether `s` is an identifier part of a metadata key: a letter or `_`, then letters, digits
and `_`. -/
def MetaEntry.isKeyPart (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_'
  | [] => false

/-- Pushes `entries` onto `md` in order, each as an element labeled with its key: a string as
a message, a boolean as a switch, a tree as a Core expression. `owner` names the
declaration, as an error shows it (`'f'` for a procedure, `composite 'C'` for a composite), in
the error for a key that is not two identifiers joined by a dot, for a tree that names a variable,
which nothing would bind, and for a tree that Core can't hold (a string at or above U+30000). -/
def MetaEntry.pushAll (owner : String) (entries : List MetaEntry) (md : Cortex.MD) :
    Except String Cortex.MD :=
  entries.foldlM (init := md) fun md e => do
    unless (match e.key.splitOn "." with | [d, n] => isKeyPart d && isKeyPart n | _ => false) do
      throw s!"{owner}: metadata key '{e.key}' is not of the form 'dialect.name'"
    let value ← match e.value with
      | .str s => pure (.msg s)
      | .bool b => pure (.switch b)
      | .tree x => do
        if let v :: _ := x.vars then
          throw s!"{owner}: metadata entry '{e.key}' names the variable '{v}'"
        match x.toCore "a metadata entry" with
        | .ok c => pure (.expr c)
        | .error m => throw s!"{owner}: metadata entry '{e.key}': {m}"
    pure (md.pushElem (.label e.key) value)

def ident (n : String) : Core.Expression.Ident := ⟨n, ()⟩

/-- The Core expression of an optional initializer or right-hand side. -/
def exprOrNondet (pos : String) : Option Expr → Except String (ExprOrNondet CortexExpression)
  | some e => return .det (← e.toCore pos)
  | none => pure .nondet

/-- The right-hand side of an assignment, which may be a field read. -/
def rhsOrNondet : Option Expr → Except String (ExprOrNondet CortexExpression)
  | some e => return .det (← e.toCoreRhs)
  | none => pure .nondet

def Cmd.toCortex : Cmd → Except String IRCmd
  | .init x ty v src => return .cmd (.init (ident x) ty.toLTy
    (← exprOrNondet "an init" v) (mdOf src))
  | .set x v src => return .cmd (.set (.var (ident x)) (← rhsOrNondet v) (mdOf src))
  | .assert l c summary src => do
    let md := mdOf src
    let md := match summary with
      | some s => md.pushElem MetaData.propertySummary (.msg s)
      | none => md
    -- A frontend's assert is a check-only assertion (`check`): later checks do not assume it.
    return .cmd (.check l (← c.toCond) md)
  | .assume l c src => return .cmd (.assume l (← c.toCond) (mdOf src))
  | .new x ty src => pure (.new (ident x) ty [] (mdOf src))
  | .readField x o owner f src =>
    return .readField (ident x) (← o.toCore) { owner, field := f } (mdOf src)
  | .writeField o owner f v src =>
    return .writeField (← o.toCore) { owner, field := f } (← v.toCore) (mdOf src)
  | .instanceOf x o ty src => return .instanceOf (ident x) (← o.toCore) ty.toLTy (mdOf src)
  | .newArray x ty len src => return .newArray (ident x) ty.toLTy (← len.toCore) (mdOf src)
  | .readElem x a i ty src =>
    return .readElem (ident x) (← a.toCore) (← i.toCore) ty.toLTy (mdOf src)
  | .writeElem a i v ty src =>
    return .writeElem (← a.toCore) (← i.toCore) (← v.toCore) ty.toLTy (mdOf src)
  | .arrayLength x a src => return .arrayLength (ident x) (← a.toCore) (mdOf src)
  | .instanceOfComponent x o a src =>
    return .instanceOfComponent (ident x) (← o.toCore) (← a.toCore) (mdOf src)
  | .call lhs p args src =>
    return .call (lhs.map ident) p (← args.mapM (·.toCore "a call argument")) (mdOf src)
  | .virtualCall lhs o m args src =>
    return .virtualCall (lhs.map ident) o m (← args.mapM (·.toCore "a call argument")) (mdOf src)
  | .throw e summary src => do
    let md := mdOf src
    return .throw (← e.toCore) (match summary with
      | some s => md.pushElem MetaData.propertySummary (.msg s)
      | none => md)

def Transfer.toCortex : Transfer → Except String (TransferCmd Cortex.Label CortexExpression)
  | .goto l src => pure (.jump l (mdOf src))
  | .condGoto c lt lf src => return .condGoto (← c.toCore "a branch condition") lt lf (mdOf src)
  | .finish src => pure (.finish (mdOf src))

def Transfer.targets : Transfer → List String
  | .goto l _ => [l]
  | .condGoto _ lt lf _ => [lt, lf]
  | .finish _ => []

def checkUnique (what : String) (names : List String) : Except String Unit := do
  let mut seen : Std.HashSet String := {}
  for n in names do
    if seen.contains n then throw s!"duplicate {what} '{n}'"
    seen := seen.insert n

def Body.toCortex (proc : String) (b : Body) : Except String Cortex.Body := do
  checkUnique s!"block label in '{proc}'" (b.blocks.map (·.label))
  let labels := b.blocks.map (·.label)
  unless labels.contains b.entry do throw s!"'{proc}': entry block '{b.entry}' is not a block"
  for blk in b.blocks do
    for t in blk.transfer.targets do
      unless labels.contains t do throw s!"'{proc}': block '{blk.label}' jumps to unknown block '{t}'"
  let blocks ← b.blocks.mapM fun blk => do
    return (blk.label,
      ({ cmds := (← blk.cmds.mapM Cmd.toCortex), transfer := (← blk.transfer.toCortex) } : LBlock))
  let handlers := b.handlers.map fun h =>
    ({ covered := h.covered, catchType := h.catchType, binder := ident h.binder, target := h.target,
       md := mdOf h.source } : Cortex.Handler)
  let sums := fun (s : Option String) (source : Strata.FileRange) =>
    match s with
    | some s => (mdOf source).pushElem MetaData.propertySummary (.msg s)
    | none => mdOf source
  let invariants ← b.invariants.mapM fun inv => do
    let conds ← inv.invariants.mapM fun i => do return (i.name, ← i.cond.toCond)
    return ({ header := inv.header, invariants := conds,
              mds := inv.invariants.map fun i => sums i.summary i.source } : Cortex.LoopInvariants)
  for inv in invariants do
    unless labels.contains inv.header do throw s!"'{proc}': loop invariants name unknown block '{inv.header}'"
  return { cfg := { entry := b.entry, blocks }, handlers, isOpaque := b.isOpaque, invariants }

/-- `globals` are the program's global names. Lowering matches a variable to a global by its
name, so a parameter or local may not have one. -/
def Procedure.toCortex (globals : List String) (p : Procedure) : Except String Cortex.Procedure := do
  let params := fun (ps : List Param) => ps.map fun q => (ident q.name, q.ty.toLTy)
  checkUnique s!"parameter of '{p.name}'" ((p.inputs ++ p.outputs).map (·.name))
  for q in p.inputs ++ p.outputs do
    if globals.contains q.name then throw s!"'{p.name}': parameter '{q.name}' has the name of a global"
  -- An entry procedure starts with the globals at their initializers, and no call checks
  -- its precondition, so a precondition over a global would be meaningless; one over the
  -- inputs is assumed, as in any procedure.
  if p.entry then
    for pre in p.requires do
      for v in pre.cond.vars do
        if globals.contains v then
          throw s!"'{p.name}': the precondition of an entry procedure reads global '{v}', which starts at its initializer there"
  -- A postcondition's label names it in a lookup and in a diagnostic, so two
  -- postconditions of one procedure may not share a label, once an unlabeled one is named
  -- `ensures_i` as Core names it.
  let postLabels := Cortex.postconditionLabels (p.ensures.map (·.label))
  checkUnique s!"postcondition label of '{p.name}'" postLabels
  -- A postcondition and a body `assert` are both obligations reported under their label, so
  -- a postcondition's label, once named, may not be the label of an `assert` of the body.
  for b in p.body.toList do
    for blk in b.blocks do
      for c in blk.cmds do
        if let .assert l .. := c then
          if postLabels.contains l then
            throw s!"'{p.name}': postcondition label '{l}' is also the label of an assert"
  -- A postcondition reads the parameters, an input at its entry value, the globals at
  -- return, and the entry value `old x` of an input or a global, and nothing else: a local of
  -- the body is out of scope there. An output has no entry value of its own: no name is both an
  -- input and an output here. The entry procedure's globals are locals of its body, out of
  -- scope in its postconditions.
  for post in p.ensures do
    for v in post.cond.vars do
      if ((p.inputs ++ p.outputs).map (·.name)).contains v then continue
      if globals.contains v then
        if p.entry then
          throw s!"'{p.name}': the postcondition of an entry procedure reads global '{v}', \
which is a local of its body there"
      else match Core.CoreIdent.splitOlds v with
        | (_ + 1, g) =>
          if (p.inputs.map (·.name)).contains g then continue
          unless globals.contains g do
            throw s!"'{p.name}': the postcondition reads the entry value of '{g}', \
but only an input or a global has one"
          if p.entry then
            throw s!"'{p.name}': the postcondition of an entry procedure reads the entry value \
of global '{g}', which is a local of its body there"
        | (0, _) =>
          throw s!"'{p.name}': the postcondition reads '{v}', which is not a parameter or a global"
  -- A check reads the entry value only of an input or a global, as a postcondition does.
  let entryOk := fun (pos : String) (e : Expr) => do
    for v in e.entryReads do
      unless (p.inputs.map (·.name)).contains v || globals.contains v do
        throw s!"'{p.name}': {pos} reads the entry value of '{v}', but only an input or a global \
has one"
  for post in p.ensures do entryOk "a postcondition" post.cond
  for b in p.body.toList do
    for blk in b.blocks do
      for c in blk.cmds do
        match c with
        | .assert _ e .. => entryOk "an assert" e
        | .assume _ e _ => entryOk "an assume" e
        | _ => pure ()
    for li in b.invariants do
      for inv in li.invariants do entryOk "a loop invariant" inv.cond
  for b in p.body.toList do
    for blk in b.blocks do
      for c in blk.cmds do
        if let .init x _ _ _ := c then
          if globals.contains x then throw s!"'{p.name}': local '{x}' has the name of a global"
  for g in p.modifies.getD [] do
    unless globals.contains g do throw s!"'{p.name}': modifies '{g}', which is not a global"
  let body ← p.body.mapM (Body.toCortex p.name)
  let md := mdOf p.source
  let md := if p.entry then md.pushElem MetaData.interpretEntry (.switch true) else md
  let md ← MetaEntry.pushAll s!"'{p.name}'" p.metadata md
  let withSummary := fun (md : Cortex.MD) => fun
    | some s => md.pushElem MetaData.propertySummary (.msg s)
    | none => md
  let requires ← p.requires.mapM fun pre =>
    return ({ cond := ← pre.cond.toCore "a precondition", md := withSummary .empty pre.summary } :
      Cortex.Precondition)
  let ensures ← p.ensures.mapM fun post =>
    return ({ label := post.label, cond := ← post.cond.toCond, free := post.free,
              md := withSummary (mdOf post.source) post.summary } : Cortex.Postcondition)
  return { name := p.name, inputs := params p.inputs, outputs := params p.outputs, throws := p.throws,
           throwsInferred := p.throwsInferred, body, md, requires, ensures, external := p.external,
           modifies := p.modifies.map (·.map ident) }

def Program.checkCallArities (p : Program) : Except String Unit := do
  let arities : Std.HashMap String (Nat × Nat) :=
    p.procedures.foldl (fun m q => m.insert q.name (q.inputs.length, q.outputs.length)) {}
  let check := fun (caller callee : String) (args results : Nat) => do
    match arities[callee]? with
    | none => pure ()
    | some (ins, outs) =>
      unless args == ins do
        throw s!"'{caller}': call to '{callee}' passes {args} arguments, but it takes {ins}"
      unless results == outs do
        throw s!"'{caller}': call to '{callee}' assigns {results} results, but it returns {outs}"
  for q in p.procedures do
    for b in q.body.toList do
      for blk in b.blocks do
        for c in blk.cmds do
          match c with
          | .call lhs proc args _ => check q.name proc args.length lhs.length
          | .virtualCall lhs owner method args _ =>
            check q.name (Cortex.implName owner method) args.length lhs.length
          | _ => pure ()
  for c in p.composites do
    for e in c.selects do
      let some a := arities[e.called]?
        | throw s!"composite '{c.name}': dispatch table entry for unknown procedure '{e.called}'"
      let some a' := arities[e.target]?
        | throw s!"composite '{c.name}': dispatch table entry for '{e.called}' runs unknown procedure '{e.target}'"
      unless a' == a do
        throw s!"composite '{c.name}': '{e.target}' takes or returns another number of values than '{e.called}'"

def Program.toCortex (p : Program) : Except String Cortex.UnorderedProgram := do
  checkUnique "composite" (p.composites.map (·.name))
  checkUnique "constrained type" (p.constrained.map (·.name))
  -- Classes and constrained types share one namespace of types: the composite lowering turns each
  -- class into a constrained type of its name.
  if let some c := p.constrained.find? fun c => p.composites.any (·.name == c.name) then
    throw s!"the constrained type '{c.name}' has the name of a composite"
  checkUnique "procedure" (p.procedures.map (·.name))
  checkUnique "global" (p.globals.map (·.name))
  for c in p.composites do
    checkUnique s!"dispatch table entry of composite '{c.name}' for" (c.selects.map (·.called))
  let composites ← p.composites.mapM fun c => do
    pure ({ name := c.name, extending := c.extending,
            fields := c.fields.map fun f => { name := f.name, ty := f.ty.toLTy },
            selects := c.selects.map fun e => (e.called, e.target),
            md := ← MetaEntry.pushAll s!"composite '{c.name}'" c.metadata .empty } : Cortex.CompositeDecl)
  for c in composites do
    for parent in c.extending do
      unless composites.any (·.name == parent) do
        throw s!"composite '{c.name}' extends unknown composite '{parent}'"
  for parent in p.arrayParents do
    unless composites.any (·.name == parent) do
      throw s!"array parent '{parent}' is not a composite"
  for c in p.constrained do
    match c.component with
    | none | some (.array _) => pure ()
    | some (.named n) =>
      unless composites.any (·.name == n) do
        throw s!"constrained type '{c.name}': its component '{n}' is not a composite"
    | some _ => throw s!"constrained type '{c.name}': its component is not a composite or an array type"
  let constrained ← p.constrained.mapM fun c => do
    let constraint ← c.constraint.toCore "a constraint"
    let witness ← c.witness.mapM (·.toCore "a witness")
    return ({ name := c.name, base := c.base.toLTy, binder := ident c.binder, constraint, witness,
              component := c.component.map Ty.toMono, summary := c.summary } : Cortex.ConstrainedDecl)
  let procedures ← p.procedures.mapM (Procedure.toCortex (p.globals.map (·.name)))
  p.checkCallArities
  -- The initializers run in declaration order, each able to read the globals before it.
  let mut earlier : List String := []
  for g in p.globals do
    for v in (g.init.map Expr.vars).getD [] do
      unless earlier.contains v do
        throw s!"global '{g.name}': initializer refers to '{v}', which is not a global declared before it"
    earlier := earlier ++ [g.name]
  let globals := p.globals.map fun g => (ident g.name, g.ty.toLTy)
  let globalInit : List (Imperative.Cmd CortexExpression) ← p.globals.mapM fun g => do
    return .init (ident g.name) g.ty.toLTy (← exprOrNondet "a global initializer" g.init)
      (mdOf g.source)
  checkUnique "function" (p.functions.map (·.name))
  let functions ← p.functions.mapM fun f => do
    if (Core.Factory.get? f.name).isSome then
      throw s!"function '{f.name}' has the name of a Core function"
    if p.procedures.any (·.name == f.name) then
      throw s!"function '{f.name}' has the name of a procedure"
    checkUnique s!"parameter of function '{f.name}'" (f.inputs.map (·.name))
    unless opaqueValueTy f.output.toLTy do
      throw s!"function '{f.name}' has result type {Std.format f.output.toMono}, not int, real, a string type or \
        a bitvector type"
    return ({ name := ident f.name, inputs := f.inputs.map fun x => (ident x.name, x.ty.toMono),
              output := f.output.toMono } : Lambda.LFunc Core.CoreLParams)
  let program : Cortex.UnorderedProgram :=
    { composites, covariantArrays := p.covariantArrays, arrayParents := p.arrayParents, constrained, procedures,
      globals, globalInit, functions }
  program.checkHandlers
  return program

private partial def deserializeProgram : ByteArray → Except Std.Format Program :=
  getIonDeserializer% Program

def readProgram (bytes : ByteArray) : Except String Program :=
  match deserializeProgram bytes with
  | .ok p => .ok p
  | .error e => .error s!"Failed to deserialize Cortex program: {e}"

end

end Cortex.Wire
