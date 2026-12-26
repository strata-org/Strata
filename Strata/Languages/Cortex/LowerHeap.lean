/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerComposites
public import Strata.Languages.Cortex.LowerDynamic

/-!
# The boxed heap, and the lowering of bodies shared by the heap encodings

`LowerHeap` lowers the Cortex heap to one global `$heap : $Heap`, whose nested map holds the
boxed value of every field. The parts of the lowering that do not depend on the encoding, the
walk over the commands of a body, the `allocated` assumptions and the snapshot of the next
reference around calls, are written once here, over a `HeapOps` record that each encoding
fills in; `LowerHeapPerField` is the other encoding.
-/

namespace Cortex.LowerHeap

open Imperative Lambda
open Cortex.LowerComposites (compositeTy compositeCtor refOf tagOf)
open Cortex.LowerDynamic (dynamicTy toDynamic fromDynamic mkDatatype)

public section

def heapVar : String := "$heap"
def heapTy : String := "$Heap"
def heapCtor : String := "$MkHeap"
def fieldTy : String := "$Field"
def heapData (h : Expr) : Expr := mkCall "$Heap..data!" [h]
def heapNext (h : Expr) : Expr := mkCall "$Heap..nextReference!" [h]
def heap : Expr := mkFvar heapVar
def snapVar : String := "$heapNextSnap"

def ident (n : String) : Core.Expression.Ident := ⟨n, ()⟩

def fieldCtor (f : FieldRef) : String := s!"$field${f.owner}.{f.field}"

/-- Whether `t` is a reference: `$Composite`, a composite, or a constrained type over one.
`LowerCTE` has not yet replaced the constrained types when this pass runs. -/
def isComposite (p : UnorderedProgram) : LMonoTy → Bool
  | .tcons n [] =>
    let isRef := fun (m : String) => m == compositeTy || p.composites.any (·.name == m)
    isRef n || match baseOf p.constrained n with
      | some (.tcons b []) => isRef b
      | _ => false
  | _ => false

/-- Whether `t` is an array type, whose objects have no Core form. -/
def isArrayTy : LTy → Bool
  | .forAll [] t => (arrayElem? t).isSome
  | _ => false

/-- Whether `t` is a reference type: a composite or an array type. -/
def isRef (p : UnorderedProgram) (t : LMonoTy) : Bool := isComposite p t || (arrayElem? t).isSome

def arrayTypeError : String := "Cortex array types are not lowered to Core"

/-- The procedures that `direct` holds of, and the procedures that call one, directly or not. -/
def closure (p : UnorderedProgram) (direct : Procedure → Bool) : Std.HashSet String := Id.run do
  let mut ws : Std.HashSet String :=
    p.procedures.foldl (fun s pr => if direct pr then s.insert pr.name else s) {}
  let mut changed := true
  let mut fuel := p.procedures.length + 2
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    for pr in p.procedures do
      if !ws.contains pr.name && (callees p pr).any ws.contains then
        ws := ws.insert pr.name
        changed := true
  return ws
where
  callees (p : UnorderedProgram) (pr : Procedure) : List String :=
    match pr.body with
    | none => []
    | some b => b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap (IRCmd.callees p)

/-- What a heap encoding provides to the shared lowering of bodies. -/
structure HeapOps where
  name : String
  /-- The next reference to allocate. -/
  next : Expr
  /-- `x := new c`. -/
  alloc : Core.Expression.Ident → TypeName → MD → List IRCmd
  /-- The value of field `f` of object `o`, at the field's declared type. -/
  readField : FieldRef → Expr → Except String Expr
  /-- `o.f := tmp`, where `tmp` holds a value of the field's type. -/
  writeField : FieldRef → Expr → Expr → MD → Except String (List IRCmd)
  /-- Whether a reference is allocated in the encoding's current heap. -/
  allocated : Expr → Expr
  /-- The encoding's allocation state grows from the first expression to the second. -/
  monotone : Expr → Expr → Expr
  /-- The procedures whose call may change the next reference, around which it is snapshotted:
  under `LowerHeap` every heap writer, since a call havocs the whole `$heap`; under
  `LowerHeapPerField` the allocators. -/
  effectful : Std.HashSet String

/-- `ref(e) < next`: the object `e` refers to is allocated. -/
def freshAssumeWith (ops : HeapOps) (e : Expr) (md : MD) : IRCmd :=
  .cmd (.assume "allocated" (ops.allocated e) md)

/-- The temporary that holds the value of the `i`-th initializer of a `new`, `tmp` being the
command's temporary. -/
def initVar (tmp : String) (i : Nat) : String := s!"{tmp}${i}"

/-- One heap command onto the encoding `ops`, its expressions' field reads already lowered. A
`new x C(f := e, …)` evaluates its initializers into temporaries (`initVar`), allocates, and
writes each listed field; its initializers must not read `x`. -/
def lowerCmdWith' (_p : UnorderedProgram) (ops : HeapOps) (outs : Std.HashMap String (List Bool))
    (tmp : String) : IRCmd → Except String (List IRCmd)
  | .new x c [] md => .ok (ops.alloc x c md)
  | .new x c inits md => do
    if inits.any fun (_, e) => e.freeVars.any (·.1.name == x.name) then
      throw s!"the initializers of a `new {c}` read the variable it writes"
    let sets := inits.zipIdx.map fun ((_, e), i) =>
      IRCmd.cmd (.set (.var (ident (initVar tmp i))) (.det e) md)
    let writes ← inits.zipIdx.flatMapM fun ((f, _), i) =>
      ops.writeField f (mkFvar x.name) (mkFvar (initVar tmp i)) md
    return sets ++ ops.alloc x c md ++ writes
  | .writeField o f v md => do
    return [.cmd (.set (.var (ident tmp)) (.det v) md)] ++ (← ops.writeField f o (mkFvar tmp) md)
  | c@(.call lhs q _ md) =>
    let flags := (outs.get? q).getD []
    let post := (lhs.zip flags).filterMap fun (x, comp) =>
      if comp then some (freshAssumeWith ops (mkFvar x.name) md) else none
    if ops.effectful.contains q then
      .ok ([.cmd (.set (.var (ident snapVar)) (.det ops.next) md), c,
            .cmd (.assume "heapMonotone" (ops.monotone (mkFvar snapVar) ops.next) md)] ++ post)
    else .ok (c :: post)
  | .virtualCall .. =>
    .error s!"Cortex `virtualCall` must be lowered by LowerDispatch before {ops.name}"
  | .newArray .. | .readElem .. | .writeElem .. | .arrayLength .. | .instanceOfComponent .. =>
    .error "Cortex array commands are not lowered to Core"
  | c@(.cmd (.init _ ty _ _)) | c@(.instanceOf _ _ ty _) => if isArrayTy ty then .error arrayTypeError else .ok [c]
  | c => .ok [c]

/-- The temporaries, with their types, that hold the values `c` stores, `tmp` being the command's
temporary: `tmp` for a field write, one per initializer for a `new` (`initVar`). -/
def storedTys (p : UnorderedProgram) (tmp : String) : IRCmd → Except String (List (String × LMonoTy))
  | .writeField _ f _ _ => (fun t => [(tmp, t)]) <$> fieldMono p f
  | .new _ _ inits _ => inits.zipIdx.mapM fun ((f, _), i) => (initVar tmp i, ·) <$> fieldMono p f
  | _ => pure []

/-- The expression `e` with each field read replaced by the encoding's read of the field. -/
def lowerReadsWith (ops : HeapOps) (e : Expr) : Expr :=
  LocExpr.lowerReads (fun f o => (ops.readField f o).toOption) (fun _ => none) e

/-- A command lowered onto the encoding: a field read into a variable is its read, cast to the
field's declared type, and a reference it reads is assumed allocated; the field reads in any
other command's expressions are the encoding's reads. -/
def lowerCmdWith (p : UnorderedProgram) (ops : HeapOps) (outs : Std.HashMap String (List Bool))
    (tmp : String) (c : IRCmd) : Except String (List IRCmd) :=
  match c.fieldRead? with
  | some (x, o, f, md) => do
    let t ← fieldMono p f
    let v ← ops.readField f (lowerReadsWith ops o)
    return [IRCmd.cast x (mangle t) v .assume md] ++
      (if isRef p t then [freshAssumeWith ops (mkFvar x.name) md] else [])
  | none =>
    let c' := mapCmdExprs (lowerReadsWith ops) id c
    if (ProgramNames.cmdExprs c').any LocExpr.hasRead then
      .error s!"{ops.name} cannot lower a read of an element, or of an unknown field"
    else lowerCmdWith' p ops outs tmp c'


def lowerBodyWith (p : UnorderedProgram) (ops : HeapOps) (outs : Std.HashMap String (List Bool))
    (inputs : List (Core.Expression.Ident × LTy)) (b : Body) : Except String Body := do
  let mut n := 0
  let mut tmps : List (String × LMonoTy) := []
  let mut blocks : List (Label × LBlock) := []
  for (l, blk) in b.cfg.blocks do
    let mut cmds : List IRCmd := []
    for c in blk.cmds do
      let tmp := fieldValueVar n
      n := n + 1
      tmps := tmps ++ (← storedTys p tmp c)
      cmds := cmds ++ (← lowerCmdWith p ops outs tmp c)
    let blk' : LBlock := { blk with cmds, transfer := mapTransfer (lowerReadsWith ops) blk.transfer }
    blocks := blocks ++ [(l, blk')]
  let ins : List IRCmd := inputs.filterMap fun (x, t) => match t with
    | .forAll [] m =>
      if isRef p m then some (freshAssumeWith ops (mkFvar x.name) .empty) else none
    | _ => none
  let entry := freshLabel "$heapEntry" b.cfg.labels
  let usesSnap := blocks.any fun (_, blk) => blk.cmds.any fun
    | .cmd (.set (.var x) _ _) => x.name == snapVar
    | _ => false
  let init : List IRCmd := if usesSnap then [.cmd (.init (ident snapVar) (mono .int) .nondet .empty)] else []
  let init := init ++ tmps.map fun (x, t) => .cmd (.init (ident x) (mono t) .nondet .empty)
  return { b with
    invariants := b.invariants.map fun inv =>
      { inv with invariants := inv.invariants.map fun (n, e) => (n, lowerReadsWith ops e) }
    cfg := { entry, blocks := (entry, { cmds := init ++ ins, transfer := .jump b.cfg.entry }) :: blocks } }

/-- For each procedure, which of its outputs are references. -/
def refOutputs (p : UnorderedProgram) : Std.HashMap String (List Bool) :=
  p.procedures.foldl (fun s pr =>
    s.insert pr.name (pr.outputs.map fun (_, t) => match t with
      | .forAll [] mt => isRef p mt
      | _ => false)) {}

/-- Every procedure body lowered with `ops`. -/
def lowerProcedures (p : UnorderedProgram) (ops : HeapOps) : Except String (List Procedure) :=
  let outs := refOutputs p
  p.procedures.mapM fun pr => do
    let body ← match pr.body with
      | some b => some <$> lowerBodyWith p ops outs pr.inputs b
      | none => pure none
    return { pr with body }

/-- Refuses a program that declares an array type: arrays are not lowered to Core. -/
def refuseArrayTypes (p : UnorderedProgram) : Except String Unit :=
  let declared := p.globals ++ p.procedures.flatMap fun pr => pr.inputs ++ pr.outputs
  if declared.any (isArrayTy ·.2) || p.composites.any (·.fields.any (isArrayTy ·.ty)) then
    throw arrayTypeError
  else pure ()

/-- The prefixes of the variable names the heap encodings generate: the heap globals and the
snapshot start with `$heap`, the temporaries of field writes with `$fieldValue`. The entry
label is not a variable; `freshLabel` keeps it apart from the body's labels. -/
def reservedPrefixes : List String := ["$heap", "$fieldValue"]

/-- The names a program declares or assigns: its types, datatype constructors and testers,
functions, procedures and globals, and the parameters, handler binders and assigned variables of its
procedures. Assigned names are included even when malformed input writes a variable without first
declaring it, because a heap-generated name must never capture that write. -/
def programNames (p : UnorderedProgram) : List String :=
  p.composites.map (·.name) ++ p.constrained.map (·.name) ++ p.datatypes.map (·.name) ++
    p.datatypes.flatMap (fun d => d.constrs.flatMap fun c => [c.name.name, c.testerName]) ++
    p.opaqueTypes.map (·.name) ++ p.functions.map (·.name.name) ++
    p.procedures.map (·.name) ++ p.globals.map (·.1.name) ++
    p.procedures.flatMap fun pr => (pr.inputs ++ pr.outputs).map (·.1.name) ++
      (pr.body.map fun b => b.assignedNames ++ b.handlers.map (·.binder.name)).getD []

/-- Refuses a program that uses a name with one of `reservedPrefixes`, which the lowering
would redeclare or capture. `LowerHeapPerField` refuses such a program; `LowerHeap` does not
check. -/
def refuseReservedNames (p : UnorderedProgram) : Except String Unit :=
  match (programNames p).find? fun n => reservedPrefixes.any (·.isPrefixOf n) with
  | some n => throw s!"the program uses '{n}', a name reserved for the heap lowering"
  | none => pure ()

/-! ## The mono encoding: one boxed map -/

/-- Whether `pr` writes the monolithic heap by itself, without its callees: it is abstract
(`Procedure.isAbstract`: no body, or an opaque one), or its body allocates or writes a field or
an element. A call of an abstract procedure takes its contract and havocs `$heap`, so it counts
as a writer whatever its body does. Its callers get the `heapMonotone` assumption across the
call, which rests on every Cortex heap operation being monotone (allocating or writing, never
freeing); for a bodiless procedure implemented outside Cortex this is trusted, not checked. -/
def directWriter (pr : Procedure) : Bool :=
  pr.isAbstract || pr.body.any fun b => b.cfg.blocks.any fun (_, blk) => blk.cmds.any fun
    | .new .. | .writeField .. | .newArray .. | .writeElem .. => true
    | _ => false

def heapWriters (p : UnorderedProgram) : Std.HashSet String := closure p directWriter

def monoOps (p : UnorderedProgram) : HeapOps where
  name := "LowerHeap"
  next := heapNext heap
  alloc := fun x c md =>
    [.cmd (.set (.var x) (.det (mkCall compositeCtor [heapNext heap, tagOf c])) md),
     .cmd (.set (.var (ident heapVar))
       (.det (mkCall heapCtor [heapData heap, mkCall "Int.Add" [heapNext heap, intLit 1]])) md)]
  readField := fun f o => do
    let t ← fieldMono p f
    let row := mkCall "select" [heapData heap, refOf o]
    return fromDynamic t (mkCall "select" [row, mkOp (fieldCtor f)])
  writeField := fun f o tmp md => do
    let t ← fieldMono p f
    let r := refOf o
    let row := mkCall "select" [heapData heap, r]
    let row' := mkCall "update" [row, mkOp (fieldCtor f), toDynamic t tmp]
    let data' := mkCall "update" [heapData heap, r, row']
    return [.cmd (.set (.var (ident heapVar)) (.det (mkCall heapCtor [data', heapNext heap])) md)]
  allocated := fun e => mkCall "Int.Lt" [refOf e, heapNext heap]
  monotone := fun before after => mkCall "Int.Le" [before, after]
  effectful := heapWriters p

def heapInit (mapTy : LMonoTy → LMonoTy → LMonoTy) : List (Cmd CortexExpression) :=
  let dataTy := mapTy .int (mapTy (tcon fieldTy) (tcon dynamicTy))
  [.init (ident "$heapData$init") (mono dataTy) .nondet .empty,
   .init (ident heapVar) (mono (tcon heapTy)) (.det (mkCall heapCtor [mkFvar "$heapData$init", intLit 0])) .empty]

def run (p : UnorderedProgram) : Except String UnorderedProgram := do
  refuseArrayTypes p
  let fields : List FieldRef := p.composites.flatMap fun c => c.fields.map fun f => { owner := c.name, field := f.name }
  let fieldDt := mkDatatype fieldTy (fields.map fun f => { name := ⟨fieldCtor f, ()⟩, args := [] }) "$NoField"
  let mapTy := fun (k v : LMonoTy) => LMonoTy.tcons "Map" [k, v]
  let heapArgs : List (Core.Expression.Ident × LMonoTy) :=
    [(⟨"data", ()⟩, mapTy .int (mapTy (tcon fieldTy) (tcon dynamicTy))), (⟨"nextReference", ()⟩, .int)]
  let heapC : LConstr Unit := { name := ⟨heapCtor, ()⟩, args := heapArgs }
  let heapDt := mkDatatype heapTy [heapC] heapCtor
  let procs ← lowerProcedures p (monoOps p)
  return { p with procedures := procs.map (·.addModifies [ident heapVar]),
                  globals := p.globals ++ [(ident heapVar, mono (tcon heapTy))],
                  globalInit := p.globalInit ++ heapInit mapTy,
                  datatypes := p.datatypes ++ [fieldDt, heapDt] }

def pass : Pass := Pass.onUnordered "LowerHeap" run

end

end Cortex.LowerHeap
