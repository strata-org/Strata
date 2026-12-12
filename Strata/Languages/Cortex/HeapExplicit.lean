/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerCompositesRef
public import Strata.Languages.Cortex.LangDef
public import Strata.Languages.Cortex.LowerGlobals
public import Std.Data.HashMap

/-! # The heap made explicit over the heap API

A Cortex-to-Cortex pass, run after `LowerCompositesRef`: the implicit heap of the heap
commands becomes the global `$heap` of the heap API's abstract sort `Heap`.

- `x := o.f` becomes `$heap$obj := o; x := Heap.read($heap, $heap$obj, C.f)`, a cast to the
  field's declared type `T` that assumes `T`'s constraint. For a field of a reference type, the
  cast follows the assumption that the value read is `Ref.null` or allocated in `$heap`. The default
  route reads a field with the same assumptions;
- `o.f := e` becomes `$heap$obj := o; assert T(e); $heap := Heap.write($heap, $heap$obj, C.f,
  e)`, where `assert T(e)` asserts the constraint of the field's declared type `T` on `e`, as
  the default route checks the value written, and is absent when `T` has no constraint to
  check;
- `x := new C` becomes `call $heap, x := Heap.new($heap, C$Tag)`, a call of the procedure
  `Heap.new` without a body, whose contract is the heap API's, with `$heap` in-out.

The temporaries are locals of each body, declared in a new entry block, which, in an entry
procedure, also assumes each reference input `Ref.null` or allocated in `$heap`; the operator terms
are the relation's (`Cortex.Sem.readT`, `writeT`), over variables, so that a lowered command
evaluates the term by which the relation states the step. A nondeterministic write of a
variable of a reference type, a local, a parameter or a global, is followed by the assumption
that its value is `Ref.null` or allocated in `$heap`, but an `init` of a class type, after which the
relation assumes the constraint of the class; so is a global of a reference type without an
initial value, in the global initialization after `$heap` gets an arbitrary value (`heapInit`).
Every procedure but an entry procedure gets a free contract (`addRefContract`): each reference
input is `Ref.null` or allocated in `$heap`, and each reference output and written global is,
`$heap` grows `old $heap`, and `$heap` is closed (`$Heap.closed`). The facts that a value of a
class type is not `Ref.null` and is allocated are the input's: the constraint of each class, after
`ExposeRef`, states the first, the relation adds the second (`semConstrained`), and it assumes
the constraint where a value of a class type enters a procedure (its inputs, the results of its
calls, its nondeterministic writes and its field reads).

`x := new C(f₁ := e₁, …)` becomes `call $heap, x := Heap.new($heap, C$Tag); $heap$obj := x`
followed by the write of every field that the initializers list (`Sem.listedFields`): one
`$heap := Heap.write($heap, $heap$obj, C.f, e)` per field, after the check of the constraint of
the field's declared type on `e`. Every other field holds the value `Heap.new` gives it, as in
the relation. The pass refuses initializers that name another field, a field twice, or the
variable the `new` writes (`badInit?`), and initializers out of the order of the fields or naming
a field whose name has a `.` (`newCanon`), so that the lowering of a `new` determines it.

The elements of the arrays of an erased element type `T` are the field `Array$elems$…` of type
`Field (Map int T)` (`Sem.elemsField`), and the length of an array is `Array$length(o)`, a
function of its reference. `x := a[i]` reads
`Heap.read($heap, $heap$obj, Array$elems$…)[$heap$idx]` after the assertion that the index is in
bounds; `a[i] := v` writes `Heap.write($heap, $heap$obj, Array$elems$…,
Heap.read($heap, $heap$obj, Array$elems$…)[$heap$idx := $heap$val])`. `x := new T[n]` becomes
`$heap$len := n; assert 0 <= $heap$len; call $heap, x := Heap.new($heap, Array$Tag$…);
assume Array$length(x) == $heap$len; assume $Heap.closed($heap)`: the elements of the new array
are those the heap held at its reference, arbitrary but closed.

The pass also refuses, so that its output over-approximates its input (`inputError?`): a field
access, `new` or `throw` whose operand does not type-check at `Ref` (`heapCmdTyped`), as a value of
the sort `Composite` has no step in `$heap$obj := o`; a field of a type that erases to `Composite`
(`fieldsNoComposite`).

The pass declares the heap API in the program, with the names and types of the heap API
of Core (`HeapSignatures`): the opaque types `Heap`, `Field T`, `FieldId` and `Locs`; the
functions without bodies `Field.id`, `Heap.read`, `Heap.write`, `Heap.allocated`, `Heap.grows`,
`Heap.onlyModifies`, `Locs.mem`, `Locs.none`, `Locs.at` and `Locs.object`; a constant `C.f`
of type `Field T` per field; the axiom `Heap.nullNotAllocated`; the closedness predicate
`$Heap.closed`, which Core's heap API does not have, defined over it (`closedFunc`); and
`Heap.new(inout h : Heap, t : Tag, out r : Ref)` with its six postconditions and an
empty `modifies` clause, so that `LowerGlobals` passes it no global. It refuses a program that
declares one of these names, that uses a name starting with `$heap` or the name `old $heap` (in a
declaration, a procedure's parameters, body, handlers' binders, preconditions or
postconditions, or a constraint), or whose erasure of
types (`Cortex.Sem.eraseMono`) changes `Ref`, `Tag`, `bool` or the erased type of a field when
applied again, so that the relation reads the lowered heap terms and the inserted assumptions at
the types they state, or that
declares a constrained type `Ref` or `Tag` or a global `old h` (`heapNewClean`), or that
binds a variable of a body at two types or a call of a body that is not well typed
(`refVarsTyped`, `namesTyped`, `callsTyped`), that names a parameter or a global with the prefix `old ` (`paramsOldClean`), with a procedure
with two inputs or two outputs of the same name (`paramsDistinct`), with a field name containing
`.` (`fieldsDotFree`), so that a field constant `C.f` names one field, or with a constraint that
reads a variable other than its binder (`constraintsClosed`), so that the constraint checks the
lowering of a field write inserts read only the value written.

The compiler runs `namesTyped`, `callsTyped` and `inputError?` as `namesTypedFast`,
`callsTypedFast` and `inputErrorFast` (`@[csimp]`), which read the declared types of a body from a
hash map built once for it (`declTyMap`) and the procedures from another (`procMap`).

Globals elimination and the encoding of the heap are later phases.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- The prefix of the names the pass generates. -/
def pfx : String := "$heap"
/-- The global that holds the heap. -/
def heapVar : String := readHeapVar
/-- The local that holds the receiver of a field access. -/
def objVar : String := readObjVar
/-- The heap API's allocation procedure. -/
def heapNewName : String := "Heap.new"

def ident (n : String) : Core.Expression.Ident := ⟨n, ()⟩

/-- `x := e`. -/
def setTo (x : String) (e : Expr) (md : MD) : IRCmd := .cmd (.set (ident x) (.det e) md)

/-- The type `ty` erases to `Ref`. -/
def isRefTy (Γ : UnorderedProgram) (ty : Core.Expression.Ty) : Bool :=
  match eraseTy Γ ty with
  | .forAll [] m => m == refTy
  | _ => false

/-- `assume [allocated]: x == Ref.null || Heap.allocated($heap, x)`. -/
def assumeSafe (x : Core.Expression.Ident) (md : MD) : IRCmd :=
  .cmd (.assume "allocated" (entryAllocatedT x) md)

/-- The assumption after a base command that a variable of a reference type it gives an
arbitrary value is `Ref.null` or allocated, as the relation restricts that choice: after an `init`
of a type that erases to `Ref` and is no class or array type (`isCompositeTy`), and after a `set`
of a variable of `refVars`. The constraint of a class or array type, which the relation assumes
after an `init` of the type, states that the reference is allocated (`semConstrained`). -/
def nondetAssume (Γ : UnorderedProgram) (refVars : List String) :
    Cmd Core.Expression → List IRCmd
  | .init x ty .nondet md => if isRefTy Γ ty && !isCompositeTy Γ ty then [assumeSafe x md] else []
  | .set x .nondet md => if refVars.contains x.name then [assumeSafe x md] else []
  | _ => []

/-- The commands that write the field `r`, declared by `d`, of the reference `$heap$obj` with
`e`: the check of the constraint of the field's declared type on `e`, then the write. -/
def writeCmds (Γ : UnorderedProgram) (r : FieldRef) (d : FieldDecl) (e : Expr) (md : MD) :
    List IRCmd :=
  let t := fieldMonoTy Γ d
  (checkOf Γ true (mangle (fieldDeclTy d)) e md).map .cmd ++
    [setTo heapVar (writeT t (mkFvar heapVar) (mkFvar objVar) (fieldConst r t) e) md]

/-- The erased element type `t` of an element write is the type of the temporary `$heap$val`,
which the entry of a body declares with any value of `t` that is safe in every heap: `t` is
ground, is `Ref` (whose value `Ref.null` is safe) or no datatype sort, `Ref` or `Composite` (whose
values are all safe), and is no constrained type; erasing it again changes nothing, and it
mentions no array type. -/
def valTyOk (Γ : UnorderedProgram) (t : LMonoTy) : Bool :=
  decide t.IsGround &&
    (t == refTy || (t != compositeTy && !IsDataSort (t.substTyVars refTyVarVal))) &&
    (constrainedName? Γ (.forAll [] t)).isNone &&
    decide (eraseMono Γ t = t) && (monoArrayTys t).isEmpty

def trueT : Expr := .const Core.coreLoc (.boolConst true)

/-- The label of the assumption `true` that the lowering of an element access of the element
type `m` inserts: it names `m` by its code (`tyCode`), so that the lowering is injective. -/
def elemLabel (m : LMonoTy) : String := "Heap.elem_" ++ String.ofList (tyCode m)

/-- One heap command onto the heap API; a base command is kept, followed by the assumption
that a reference it chooses is `Ref.null` or allocated, its variable a reference if it is in
`refVars`; other commands are kept. -/
def lowerCmd (Γ : UnorderedProgram) (refVars : List String) : IRCmd → Except String (List IRCmd)
  | .readField x o r md => match Γ.findField? r with
    | some d =>
      let t := fieldMonoTy Γ d
      let read := readT t (mkFvar heapVar) (mkFvar objVar) (fieldConst r t)
      .ok ([setTo objVar o md] ++
        (if t = refTy then [.cmd (.assume "allocated" (readAllocatedT r) md)] else []) ++
        [.cast x (mangle (fieldDeclTy d)) read .assume md])
    | none => .error s!"unknown field {r.owner}.{r.field}"
  | .writeField o r e md => match Γ.findField? r with
    | some d => .ok (setTo objVar o md :: writeCmds Γ r d e md)
    | none => .error s!"unknown field {r.owner}.{r.field}"
  | .new x c inits md => do
    let writes ← (listedFields Γ c inits).flatMapM fun (r, d) => match inits.lookup r with
      | some e => .ok (writeCmds Γ r d e md)
      | none => .error s!"the field {r.owner}.{r.field} of a new '{c}' has no initializer"
    .ok (.call [ident heapVar, x] heapNewName [mkFvar heapVar, tagConst c] md ::
      setTo objVar (mkFvar x.name) md :: writes)
  | .readElem x a i (.forAll [] m) md =>
    let t := eraseMono Γ m
    let read := elemAtT t (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar)
    .ok ([setTo objVar a md, .cmd (.assume (elemLabel m) trueT md),
          setTo idxVar i md,
          .cmd (.assert "index-out-of-range" inBoundsT md)] ++
      (if t = refTy then [.cmd (.assume "allocated" (nullOrAllocatedT (mkFvar heapVar) read) md)]
        else []) ++
      [.cast x (mangle m) read .assume md])
  | .writeElem a i v (.forAll [] m) md =>
    let t := eraseMono Γ m
    if !valTyOk Γ t then .error "an element write is at a datatype type or at an unstable type"
    else .ok ([setTo objVar a md, .cmd (.assume (elemLabel m) trueT md),
          setTo idxVar i md,
          .cmd (.assert "index-out-of-range" inBoundsT md), setTo elemValVar v md] ++
      (checkOf Γ true (mangle m) (mkFvar elemValVar) md).map .cmd ++
      [setTo heapVar (elemPutT t (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar)
        (mkFvar elemValVar)) md])
  | .arrayLength x a md =>
    .ok [setTo objVar a md, .cmd (.set x (.det (lengthT (mkFvar objVar))) md)]
  | .newArray x (.forAll [] m) n md =>
    .ok [setTo lenVar n md, .cmd (.assert "negative-array-length" nonNegT md),
      .call [ident heapVar, x] heapNewName [mkFvar heapVar, arrayTagT m] md,
      .cmd (.assume "length" (.eq Core.coreLoc (lengthT (mkFvar x.name)) (mkFvar lenVar)) md),
      .cmd (.assume "Heap.closed" (closedT (mkFvar heapVar)) md)]
  | .readElem .. | .writeElem .. | .newArray .. => .error "an element type has type variables"
  | .instanceOfComponent .. => .error "array component tests are not lowered onto the heap API"
  | .cmd c => .ok (.cmd c :: nondetAssume Γ refVars c)
  | c => .ok [c]

/-- The temporaries a lowered command uses, with their types. -/
def temps (Γ : UnorderedProgram) : IRCmd → List (String × LMonoTy)
  | .readField _ _ r _ => (Γ.findField? r).toList.map fun _ => (objVar, refTy)
  | .writeField _ r _ _ => (Γ.findField? r).toList.map fun _ => (objVar, refTy)
  | .new .. => [(objVar, refTy)]
  | .readElem .. => [(objVar, refTy), (idxVar, .int)]
  | .arrayLength .. => [(objVar, refTy)]
  | .writeElem _ _ _ (.forAll _ m) _ =>
    [(objVar, refTy), (idxVar, .int)] ++
      if valTyOk Γ (eraseMono Γ m) then [(elemValVar, eraseMono Γ m)] else []
  | .newArray .. => [(lenVar, .int)]
  | _ => []

/-- The variables that the `init`s of `b` declare at a type that erases to `Ref`. -/
def refLocals (Γ : UnorderedProgram) (b : Body) : List String :=
  b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
    | .cmd (.init x ty _ _) => if isRefTy Γ ty then some x.name else none
    | _ => none

/-- The variables of a reference type of the body `b` with the reference parameters `refPars`:
those parameters, its `refLocals`, and the globals of `Γ` of a type that erases to `Ref`. -/
def bodyRefVars (Γ : UnorderedProgram) (refPars : List Core.Expression.Ident) (b : Body) :
    List String :=
  refPars.map (·.name) ++ refLocals Γ b ++ (Γ.globals.filter (isRefTy Γ ·.2)).map (·.1.name)

/-- A body with its heap commands lowered, entered at a new block that assumes each reference
input of `refIns` null or allocated and declares the temporaries at their erased types. Its
variables of a reference type are `bodyRefVars Γ refPars b`. -/
def lowerBody (Γ : UnorderedProgram) (refIns refPars : List Core.Expression.Ident) (b : Body) :
    Except String Body := do
  let refVars := bodyRefVars Γ refPars b
  let blocks ← b.cfg.blocks.mapM fun (l, blk) => do
    let cmds ← blk.cmds.flatMapM (lowerCmd Γ refVars)
    pure (l, { blk with cmds })
  let ts := (b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap (temps Γ)).eraseDups
  let entry := freshLabel s!"{pfx}$entry" b.cfg.labels
  let decls : List IRCmd := refIns.map (fun x => assumeSafe x .empty) ++
    ts.map fun (x, t) => .cmd (.init (ident x) (mono t) .nondet .empty)
  pure { b with cfg := { entry, blocks := (entry, { cmds := decls, transfer := .jump b.cfg.entry })
    :: blocks } }

/-- The reference inputs the lowered body of `p` assumes null or allocated at its entry: those
of an entry procedure (`LowerGlobals.isEntry`), which gets no free precondition
(`addRefContract`), none for another procedure. -/
def entryRefInputs (Γ : UnorderedProgram) (p : Procedure) : List Core.Expression.Ident :=
  if LowerGlobals.isEntry p then refInputs Γ p else []

/-- The parameters of `p` of a type that erases to `Ref`. -/
def refParams (Γ : UnorderedProgram) (p : Procedure) : List Core.Expression.Ident :=
  ((p.inputs ++ p.outputs).filter fun (_, t) => isRefTy Γ t).map Prod.fst

/-- A function without a body. -/
def opaqueFunc (name : String) (typeArgs : List String)
    (inputs : List (String × LMonoTy)) (output : LMonoTy) : LFunc Core.CoreLParams :=
  LFunc.mk ⟨name, ()⟩ (typeArgs := typeArgs) (inputs := inputs.map fun (x, t) => (ident x, t))
    (output := output)

/-- The heap API's opaque types. -/
def apiTypes : List TypeConstructor :=
  [{ name := "Heap", params := [] }, { name := "Field", params := ["T"] },
   { name := "FieldId", params := [] }, { name := "Locs", params := [] }]

/-- The heap API's axiom `Heap.nullNotAllocated`, an axiom of `Heap.allocated`:
`forall h : Heap :: {Heap.allocated(h, Null)} !Heap.allocated(h, Null)`. -/
def nullNotAllocated : Expr :=
  let m := Core.coreLoc
  let alloc := allocatedT (.bvar m 0) nullRef
  let trigger : Expr := .app m (.app m Core.addTriggerGroupOp
    (.app m (.app m Core.addTriggerOp alloc) Core.emptyTriggerGroupOp)) Core.emptyTriggersOp
  .quant m .all "h" (some heapTy) trigger (notT alloc)

/-- The axiom of `Heap.grows`, the half of its meaning a caller uses:
`forall h0 : Heap, h1 : Heap, o : Ref :: Heap.grows(h0, h1) ==> Heap.allocated(h0, o) ==>
Heap.allocated(h1, o)`. -/
def growsKeepsAllocated : Expr :=
  let m := Core.coreLoc
  let (h0, h1, o) : Expr × Expr × Expr := (.bvar m 2, .bvar m 1, .bvar m 0)
  .quant m .all "h0" (some heapTy) (LExpr.noTrigger m) <|
    .quant m .all "h1" (some heapTy) (LExpr.noTrigger m) <|
      .quant m .all "o" (some refTy) (LExpr.noTrigger m) <|
        impliesT (growsT h0 h1) (impliesT (allocatedT h0 o) (allocatedT h1 o))

/-- The closedness predicate `$Heap.closed(h)`, which Core's heap API does not have, defined over
it: `forall o : Ref :: Heap.allocated(h, o) ==> c₁ && … && cₖ`, with one conjunct
`Heap.read(h, o, C.f) == Ref.null || Heap.allocated(h, Heap.read(h, o, C.f))` per field `C.f` of
`Γ` of a reference type, and, when `Γ` has an element type `Ref` (`elemTys`), the conjunct
`forall i : int :: Heap.read(h, o, Array$elems$Ref)[i] == Ref.null || Heap.allocated(h, …)`;
`true` when there is no conjunct. The quantifier over `Ref` is guarded by `Heap.allocated`, as
Core's heap API admits it. A closed heap satisfies it (`HeapApiModel.closed`). -/
def closedFunc (Γ : UnorderedProgram) : LFunc Core.CoreLParams :=
  let m := Core.coreLoc
  let h : Expr := .fvar m ⟨"h", ()⟩ (some heapTy)
  let fieldC (r : FieldRef) : Expr :=
    nullOrAllocatedT h (readT refTy h (.bvar m 0) (fieldConst r refTy))
  let elemC : Expr := .quant m .all "i" (some .int) (LExpr.noTrigger m)
    (nullOrAllocatedT h (elemAtT refTy h (.bvar m 1) (.bvar m 0)))
  let cs := ((programFields Γ).filter fun (_, d) => fieldMonoTy Γ d == refTy).map (fieldC ·.1) ++
    if (elemTys Γ).contains refTy then [elemC] else []
  let body : Expr := match cs with
    | [] => .const m (.boolConst true)
    | c :: cs => .quant m .all "o" (some refTy) (LExpr.noTrigger m)
        (impliesT (allocatedT h (.bvar m 0)) (cs.foldl andT c))
  LFunc.mk ⟨closedName, ()⟩ (inputs := [(⟨"h", ()⟩, heapTy)]) (output := .bool) (body := some body)

/-- The name of `closedFunc`. -/
@[simp] theorem closedFunc_name (Γ : UnorderedProgram) : (closedFunc Γ).name.name = closedName :=
  by simp only [closedFunc, LFunc.mk]

/-- The heap API's functions, without bodies. -/
def apiFuncs : List (LFunc Core.CoreLParams) :=
  let T : LMonoTy := .ftvar "T"
  [opaqueFunc "Field.id" ["T"] [("f", fieldTy T)] fieldIdTy,
   opaqueFunc "Heap.read" ["T"] [("h", heapTy), ("o", refTy), ("f", fieldTy T)] T,
   opaqueFunc "Heap.write" ["T"] [("h", heapTy), ("o", refTy), ("f", fieldTy T), ("v", T)] heapTy,
   { opaqueFunc "Heap.allocated" [] [("h", heapTy), ("o", refTy)] .bool with
     axioms := [nullNotAllocated] },
   { opaqueFunc "Heap.grows" [] [("h0", heapTy), ("h1", heapTy)] .bool with
     axioms := [growsKeepsAllocated] },
   opaqueFunc "Heap.onlyModifies" [] [("h0", heapTy), ("h1", heapTy), ("L", locsTy)] .bool,
   opaqueFunc "Locs.mem" [] [("L", locsTy), ("o", refTy), ("k", fieldIdTy)] .bool,
   opaqueFunc "Locs.none" [] [] locsTy,
   opaqueFunc "Locs.at" [] [("p", refTy), ("k", fieldIdTy)] locsTy,
   opaqueFunc "Locs.object" [] [("p", refTy)] locsTy]

/-- The field constants of `Γ`, `C.f : Field T`. -/
def fieldConsts (Γ : UnorderedProgram) : List (LFunc Core.CoreLParams) :=
  (programFields Γ).map fun (r, d) =>
    opaqueFunc (fieldConstName r) [] [] (fieldTy (fieldMonoTy Γ d))

/-- The vocabulary of arrays, declared when `Γ` has an array type (`arrayTys`): the length
`Array$length(o : Ref) : int` of an array, a function of its reference, and, for each erased
element type `T` (`elemTys`), the field constant `Array$elems$… : Field (Map int T)`
(`elemsName`) whose value maps each index to an element. -/
def arrayFuncs (Γ : UnorderedProgram) : List (LFunc Core.CoreLParams) :=
  if (arrayTys Γ).isEmpty then [] else
    opaqueFunc lengthName [] [("o", refTy)] .int ::
      (elemTys Γ).map fun t => opaqueFunc (elemsName t) [] [] (fieldTy (elemMapTy t))

/-- The postconditions of the heap API's `Heap.new`, over `h` and `old h` and the result `r`,
free, like the documented heap laws of Core: callers assume them, and nothing checks them. -/
def heapNewEnsures : List Postcondition :=
  let h := mkFvar "h"
  let h0 := mkFvar (Core.CoreIdent.mkOld "h").name
  let r := mkFvar "r"
  let o : Expr := .bvar Core.coreLoc 0
  [{ label := "Heap.new_fresh", cond := notT (allocatedT h0 r), free := true },
   { label := "Heap.new_allocated", cond := allocatedT h r, free := true },
   { label := "Heap.new_tag", cond := .eq Core.coreLoc (tagOfT r) (mkFvar "t"), free := true },
   { label := "Heap.new_exactly", free := true,
     cond := .quant Core.coreLoc .all "o" (some refTy) (LExpr.noTrigger Core.coreLoc)
       (impliesT (allocatedT h o) (orT (allocatedT h0 o) (.eq Core.coreLoc o r))) },
   { label := "Heap.new_grows", cond := growsT h0 h, free := true },
   { label := "Heap.new_noField", cond := onlyModifiesT h0 h locsNoneT, free := true }]

/-- The free preconditions the pass adds to a procedure `p` of `Γ`: each input of a type that
erases to `Ref` is `Ref.null` or allocated in `$heap`. -/
def refRequires (Γ : UnorderedProgram) (p : Procedure) : List Precondition :=
  (refInputs Γ p).map fun x => { cond := entryAllocatedT x, free := true }

/-- The free postconditions the pass adds to a procedure `p` of `Γ`: each output and each
global `p` may write of a type that erases to `Ref` (`refResults`) is `Ref.null` or allocated in
`$heap` (`Heap.safe_x`), `$heap` grows `old $heap`, and `$heap` is closed. Each label is one
`p`'s postconditions do not use (`freshLabel`). -/
def refEnsures (Γ : UnorderedProgram) (p : Procedure) : List Postcondition :=
  let h := mkFvar heapVar
  let conds := (refResults Γ p).map (fun x => (s!"Heap.safe_{x.name}", entryAllocatedT x)) ++
    [("Heap.grows", growsT (mkFvar (Core.CoreIdent.mkOld heapVar).name) h),
     ("Heap.closed", closedT h)]
  (conds.foldl (fun (acc : List Postcondition) (l, c) =>
    acc ++ [{ label := freshLabel l ((p.ensures ++ acc).map (·.label)), cond := c, free := true }])
    [])

/-- `p` with the free preconditions of `refRequires` and the free postconditions of
`refEnsures`, unless it is an entry procedure, which no call reaches and whose contract reads no
global. -/
def addRefContract (Γ : UnorderedProgram) (p : Procedure) : Procedure :=
  if LowerGlobals.isEntry p then p
  else { p with requires := p.requires ++ refRequires Γ p, ensures := p.ensures ++ refEnsures Γ p }

/-- The heap API's `Heap.new(inout h : Heap, t : Tag, out r : Ref)`, abstract (without a
body), with an empty `modifies` clause: it writes no global, and changes only its in-out
heap. -/
def heapNew : Procedure :=
  { name := heapNewName, inputs := [(ident "h", mono heapTy), (ident "t", mono tagTy)],
    outputs := [(ident "h", mono heapTy), (ident "r", mono refTy)], throws := none,
    body := none, ensures := heapNewEnsures,
    modifies := some [] }

/-- A type that mentions the array types `as` and is no constrained type: `Map a₁ (Map a₂ …
int)`. -/
def arrayCarrierTy : List LMonoTy → LMonoTy
  | [] => .int
  | a :: as => .tcons "Map" [a, arrayCarrierTy as]

/-- The name of the procedure that mentions the array types of the input
(`arrayTypesProc`). -/
def arrayTypesName : String := "Heap.arrayTypes"

/-- A procedure without a body or a caller, whose input mentions the array types of `Γ`
(`arrayCarrierTy`): the lowered commands of arrays mention none, and the output keeps the array
types of the input, which the relation reads (`arrayTys`). -/
def arrayTypesProc (Γ : UnorderedProgram) : Procedure :=
  { name := arrayTypesName, inputs := [(ident "a", mono (arrayCarrierTy (arrayTys Γ)))],
    outputs := [], throws := none, body := none, ensures := [], modifies := some [] }

/-- The procedures the pass adds for arrays: `arrayTypesProc`, when `Γ` has an array type. -/
def arrayProcs (Γ : UnorderedProgram) : List Procedure :=
  if (arrayTys Γ).isEmpty then [] else [arrayTypesProc Γ]

/-- The names the pass declares. -/
def declaredNames (Γ : UnorderedProgram) : List String :=
  apiTypes.map (·.name) ++
    (apiFuncs ++ fieldConsts Γ ++ arrayFuncs Γ ++ [closedFunc Γ]).map (·.name.name) ++
    [heapNewName] ++ (arrayProcs Γ).map (·.name)

/-- The names a program declares: its types, datatype constructors and testers, functions,
procedures and globals. -/
def programNames (Γ : UnorderedProgram) : List String :=
  Γ.composites.map (·.name) ++ Γ.constrained.map (·.name) ++ Γ.datatypes.map (·.name) ++
    Γ.datatypes.flatMap (fun d => d.constrs.flatMap fun c => [c.name.name, c.testerName]) ++
    Γ.opaqueTypes.map (·.name) ++ Γ.functions.map (·.name.name) ++
    Γ.procedures.map (·.name) ++ Γ.globals.map (·.1.name)

/-- The variable names of a procedure: its parameters, those its body uses or declares or
its handlers bind, and the free variables of its pre- and postconditions. -/
def procVarNames (p : Procedure) : List String :=
  (p.inputs ++ p.outputs).map (·.1.name) ++
    ((p.body.map fun b => b.used ++ b.declared ++ b.handlers.map (·.binder)).getD []).map (·.name) ++
    (p.requires.flatMap (HasFvars.getFvars (P := Core.Expression) ·.cond) ++
      p.ensures.flatMap (HasFvars.getFvars (P := Core.Expression) ·.cond)).map (·.name)

/-- The names the pass reserves: those with the prefix `$heap`, and `old $heap`, the entry value
of `$heap` that a postcondition of the output reads. The refusal is a contract with the front ends,
not a name the pass renames: no front end produces such a name, and a front end whose source
language allows one mangles it. -/
def reservedName (n : String) : Bool :=
  pfx.isPrefixOf n || n == (Core.CoreIdent.mkOld heapVar).name

/-- The variable names of the constraints of `Γ`'s constrained types: their binders and the
free variables of their predicates. -/
def constraintVarNames (Γ : UnorderedProgram) : List String :=
  Γ.constrained.flatMap fun c =>
    (c.binder :: HasFvars.getFvars (P := Core.Expression) c.constraint).map (·.name)

/-- The free variable names of the witnesses of `Γ`'s constrained types, which a `new` and a
`newArray` evaluate as the defaults of fields and elements. -/
def witnessVarNames (Γ : UnorderedProgram) : List String :=
  Γ.constrained.flatMap fun c =>
    (c.witness.map fun w => (HasFvars.getFvars (P := Core.Expression) w).map (·.name)).getD []

/-- The relation's erasure keeps `int`, `Ref`, `Tag`, `bool`, the erased type of each field and
each erased element type (`elemTys`), the types of the lowered heap terms and of the assumptions
the pass inserts: erasing them again changes nothing. -/
def erasureStable (Γ : UnorderedProgram) : Bool :=
  decide (eraseMono Γ .int = .int) && decide (eraseMono Γ refTy = refTy) &&
    decide (eraseMono Γ tagTy = tagTy) && decide (eraseMono Γ .bool = .bool) &&
    Γ.composites.all (fun c => c.fields.all fun d =>
      decide (eraseMono Γ (fieldMonoTy Γ d) = fieldMonoTy Γ d)) &&
    (elemTys Γ).all fun t => decide (eraseMono Γ t = t)

/-- No constrained type is named `Ref` or `Tag`, the types of `Heap.new`'s reference and tag,
and no global is named `old h`, which `Heap.new`'s postconditions read: a call of `Heap.new`
then checks no constraint and passes no global. -/
def heapNewClean (Γ : UnorderedProgram) : Bool :=
  !(Γ.constrained.any fun c => c.name == "Ref" || c.name == "Tag" || c.name == "int") &&
    !(Γ.globals.any fun g => g.1.name == (Core.CoreIdent.mkOld "h").name)

/-- The variables of a reference type of the body `b` of `p` (`bodyRefVars`) are bound only at
types that erase to `Ref`: no parameter of `p`, no `init` of `b` and no global of `Γ` with one of
their names has a type that erases to something else, as Core's type checker refuses a local
declared at two types (`initTypeConflict?`). A nondeterministic write of such a variable then
chooses a reference. -/
def refVarsTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Bool :=
  let rv := bodyRefVars Γ (refParams Γ p) b
  (p.inputs ++ p.outputs ++ Γ.globals).all (fun (x, t) => !rv.contains x.name || isRefTy Γ t) &&
    b.cfg.blocks.all fun (_, blk) => blk.cmds.all fun
      | .cmd (.init x t _ _) => !rv.contains x.name || isRefTy Γ t
      | _ => true

/-- The type the body `b` of `p` declares for the name `n`: that of a parameter of `p`, else of
a global of `Γ`, else of an `init` of `b`. -/
def declTyOf (Γ : UnorderedProgram) (p : Procedure) (b : Body) (n : String) : Option LTy :=
  match ((p.inputs ++ p.outputs) ++ Γ.globals).find? (·.1.name == n) with
  | some xt => some xt.2
  | none => (b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
      | .cmd (.init x t _ _) => if x.name == n then some t else none
      | _ => none).head?

/-- A declaration of `n` at the type `t` has, once erased, the erased type the body `b` of `p`
declares for `n`. -/
def declAgrees (Γ : UnorderedProgram) (p : Procedure) (b : Body) (n : String) (t : LTy) : Bool :=
  (declTyOf Γ p b n).all fun t' => decide (eraseTy Γ t' = eraseTy Γ t)

/-- Every name of the body `b` of `p` has one type once erased: each parameter, global and
`init` of the name agrees with the declared type (`declTyOf`), as Core's type checker refuses a
local declared at two types (`initTypeConflict?`); and a handler's binder that is declared has a
type that erases to `Ref`, the type of an exception. -/
def namesTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Bool :=
  ((p.inputs ++ p.outputs) ++ Γ.globals).all (fun (x, t) => declAgrees Γ p b x.name t) &&
  b.cfg.blocks.all (fun (_, blk) => blk.cmds.all fun
    | .cmd (.init x t _ _) => declAgrees Γ p b x.name t
    | _ => true) &&
  b.handlers.all fun h => (declTyOf Γ p b h.binder.name).all (isRefTy Γ)

/-- The erased type the body `b` of `p` declares for a variable. -/
def declAnn (Γ : UnorderedProgram) (p : Procedure) (b : Body) (x : Core.Expression.Ident) :
    Option LMonoTy :=
  (declTyOf Γ p b x.name).bind fun t => (eraseTy Γ t).toMonoType?

/-- The erasure of `e` names only variables the body `b` of `p` declares, and type-checks at the
erased type of `t`, a ground monotype, with its variables at their declared types. -/
def argTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) (e : Expr) (t : LTy) : Bool :=
  (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e)).all (fun x =>
    (declAnn Γ p b x).isSome) &&
  match (eraseTy Γ t).toMonoType? with
  | some τ => decide τ.IsGround &&
    LExpr.typeCheck [] ((eraseExpr Γ e).annotateFvars (declAnn Γ p b)) == some τ
  | none => false

/-- A call of `q` into `lhs` with arguments `args` in the body `b` of `p` is well typed: each
argument type-checks at the type of its input, and each target is declared at the type of its
output, once erased, as Core's typing of a call (`CmdExtWellTyped.call`). -/
def callTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) (lhs : List Core.Expression.Ident)
    (q : ProcName) (args : List Expr) : Bool :=
  match Γ.findProcedure? q with
  | none => true
  | some c => (args.zip c.inputs).all (fun (e, xt) => argTyped Γ p b e xt.2) &&
      (lhs.zip c.outputs).all fun (x, xt) =>
        (declTyOf Γ p b x.name).any fun t => decide (eraseTy Γ t = eraseTy Γ xt.2)

/-- Every call of the body `b` of `p` is well typed (`callTyped`); a virtual call for every
procedure it may dispatch to. -/
def callsTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Bool :=
  b.cfg.blocks.all fun (_, blk) => blk.cmds.all fun
    | .call lhs q args _ => callTyped Γ p b lhs q args
    | .virtualCall lhs o m args _ => (Γ.virtualTargets o m).all fun q => callTyped Γ p b lhs q args
    | _ => true

/-- The pairs of a name and the type the body `b` of `p` declares it at, in the order `declTyOf`
reads them: the parameters of `p`, the globals of `Γ`, then the `init`s of `b`. -/
def declTyPairs (Γ : UnorderedProgram) (p : Procedure) (b : Body) : List (String × LTy) :=
  ((p.inputs ++ p.outputs) ++ Γ.globals).map (fun xt => (xt.1.name, xt.2)) ++
    b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
      | .cmd (.init x t _ _) => some (x.name, t)
      | _ => none

/-- The first type `declTyPairs` gives each name, the type `declTyOf` reads for it. -/
def declTyMap (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Std.HashMap String LTy :=
  (declTyPairs Γ p b).foldl (fun m nt => m.insertIfNew nt.1 nt.2) {}

/-- The procedures of `Γ` by name, the first of each name, as `findProcedure?` reads them. -/
def procMap (Γ : UnorderedProgram) : Std.HashMap ProcName Procedure :=
  Γ.procedures.foldl (fun m q => m.insertIfNew q.name q) {}

/-- `declAgrees` with the declared types `dt`. -/
def declAgreesBy (Γ : UnorderedProgram) (dt : String → Option LTy) (n : String) (t : LTy) : Bool :=
  (dt n).all fun t' => decide (eraseTy Γ t' = eraseTy Γ t)

/-- `namesTyped` with the declared types `dt`. -/
def namesTypedBy (Γ : UnorderedProgram) (dt : String → Option LTy) (p : Procedure) (b : Body) :
    Bool :=
  ((p.inputs ++ p.outputs) ++ Γ.globals).all (fun (x, t) => declAgreesBy Γ dt x.name t) &&
  b.cfg.blocks.all (fun (_, blk) => blk.cmds.all fun
    | .cmd (.init x t _ _) => declAgreesBy Γ dt x.name t
    | _ => true) &&
  b.handlers.all fun h => (dt h.binder.name).all (isRefTy Γ)

/-- `declAnn` with the declared types `dt`. -/
def declAnnBy (Γ : UnorderedProgram) (dt : String → Option LTy) (x : Core.Expression.Ident) :
    Option LMonoTy :=
  (dt x.name).bind fun t => (eraseTy Γ t).toMonoType?

/-- `argTyped` with the declared types `dt`. -/
def argTypedBy (Γ : UnorderedProgram) (dt : String → Option LTy) (e : Expr) (t : LTy) : Bool :=
  (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e)).all (fun x =>
    (declAnnBy Γ dt x).isSome) &&
  match (eraseTy Γ t).toMonoType? with
  | some τ => decide τ.IsGround &&
    LExpr.typeCheck [] ((eraseExpr Γ e).annotateFvars (declAnnBy Γ dt)) == some τ
  | none => false

/-- `callTyped` with the declared types `dt` and the procedures `fp`. -/
def callTypedBy (Γ : UnorderedProgram) (dt : String → Option LTy) (fp : ProcName → Option Procedure)
    (lhs : List Core.Expression.Ident) (q : ProcName) (args : List Expr) : Bool :=
  match fp q with
  | none => true
  | some c => (args.zip c.inputs).all (fun (e, xt) => argTypedBy Γ dt e xt.2) &&
      (lhs.zip c.outputs).all fun (x, xt) =>
        (dt x.name).any fun t => decide (eraseTy Γ t = eraseTy Γ xt.2)

/-- `callsTyped` with the declared types `dt` and the procedures `fp`. -/
def callsTypedBy (Γ : UnorderedProgram) (dt : String → Option LTy)
    (fp : ProcName → Option Procedure) (b : Body) : Bool :=
  b.cfg.blocks.all fun (_, blk) => blk.cmds.all fun
    | .call lhs q args _ => callTypedBy Γ dt fp lhs q args
    | .virtualCall lhs o m args _ => (Γ.virtualTargets o m).all fun q =>
        callTypedBy Γ dt fp lhs q args
    | _ => true

/-- `refTyped` with the declared types `dt`. -/
def refTypedBy (Γ : UnorderedProgram) (dt : String → Option LTy) (o : Expr) : Bool :=
  (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ o)).all (fun x =>
    (declAnnBy Γ dt x).isSome) &&
  decide (LExpr.typeCheck [] ((eraseExpr Γ o).annotateFvars (declAnnBy Γ dt)) = some refTy)

/-- Inserting the elements `a` of `l` into `m` at the key `k a` with `insertIfNew` gives each
key its value in `m`, else the value `v a` of the first element of `l` at that key. -/
private theorem foldl_insertIfNew_getElem? {α β : Type} (k : α → String) (v : α → β)
    (l : List α) (m : Std.HashMap String β) (n : String) :
    (l.foldl (fun m a => m.insertIfNew (k a) (v a)) m)[n]? =
      m[n]?.or ((l.find? (k · == n)).map v) := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih => grind

/-- `declTyMap` gives each name the type `declTyOf` reads. -/
theorem declTyMap_getElem? (Γ : UnorderedProgram) (p : Procedure) (b : Body) (n : String) :
    (declTyMap Γ p b)[n]? = declTyOf Γ p b n := by
  simp only [declTyMap, foldl_insertIfNew_getElem?, declTyOf, declTyPairs,
    Std.HashMap.getElem?_empty, Option.none_or]
  rw [List.find?_append, List.find?_map, Option.map_or, Option.map_map]
  simp only [Function.comp_def]
  split
  next xt h => rw [h]; rfl
  next h =>
    rw [h, Option.map_none, Option.none_or, List.find?_flatMap, List.head?_flatMap,
      List.map_findSome?]
    congr 1
    funext bl
    rw [List.head?_filterMap, Function.comp_apply]
    induction bl.2.cmds with
    | nil => rfl
    | cons c cs ih =>
      cases c with
      | cmd c => cases c <;> simp only [List.filterMap_cons, List.findSome?_cons] <;> grind
      | _ => simp only [List.filterMap_cons, List.findSome?_cons]; exact ih

/-- `procMap` gives each name the procedure `findProcedure?` reads. -/
theorem procMap_getElem? (Γ : UnorderedProgram) (n : ProcName) :
    (procMap Γ)[n]? = Γ.findProcedure? n := by
  simp [procMap, foldl_insertIfNew_getElem?, UnorderedProgram.findProcedure?]

/-- `namesTyped` read with the declared types of `declTyMap`, built once for the body. -/
def namesTypedFast (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Bool :=
  let m := declTyMap Γ p b
  namesTypedBy Γ (fun n => m[n]?) p b

/-- `callsTyped` read with the declared types of `declTyMap` and the procedures of `procMap`,
each built once. -/
def callsTypedFast (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Bool :=
  let m := declTyMap Γ p b
  let pm := procMap Γ
  callsTypedBy Γ (fun n => m[n]?) (fun n => pm[n]?) b

/-- `namesTypedFast` decides `namesTyped`. Through `@[csimp]` the compiler runs it, while proofs
keep `namesTyped`. Public because `@[csimp]` requires it. -/
@[csimp] theorem namesTyped_eq_fast : @namesTyped = @namesTypedFast := by
  funext Γ p b
  show _ = namesTypedBy Γ (fun n => (declTyMap Γ p b)[n]?) p b
  rw [funext (declTyMap_getElem? Γ p b)]
  rfl

/-- `callsTypedFast` decides `callsTyped`. Through `@[csimp]` the compiler runs it, while proofs
keep `callsTyped`. Public because `@[csimp]` requires it. -/
@[csimp] theorem callsTyped_eq_fast : @callsTyped = @callsTypedFast := by
  funext Γ p b
  show _ = callsTypedBy Γ (fun n => (declTyMap Γ p b)[n]?) (fun n => (procMap Γ)[n]?) b
  rw [funext (declTyMap_getElem? Γ p b), funext (procMap_getElem? Γ)]
  rfl

/-- A parameter of a procedure or a global with the prefix `old `, the offender of
`paramsOldClean`. -/
def oldParam? (Γ : UnorderedProgram) : Option (Core.Expression.Ident × LTy) :=
  ((Γ.procedures.flatMap fun p => p.inputs ++ p.outputs) ++ Γ.globals).find? fun x =>
    Core.CoreIdent.oldStr.isPrefixOf x.1.name

/-- A procedure with two inputs or two outputs of the same name, the offender of
`paramsDistinct`. -/
def dupParams? (Γ : UnorderedProgram) : Option Procedure :=
  Γ.procedures.find? fun p => (p.inputs.map Prod.fst).eraseDups.length != p.inputs.length ||
    (p.outputs.map Prod.fst).eraseDups.length != p.outputs.length

/-- A field whose name contains `.`, as `C.f`, the offender of `fieldsDotFree`. -/
def dottedField? (Γ : UnorderedProgram) : Option String :=
  Γ.composites.findSome? fun c =>
    (c.fields.find? fun d => d.name.toList.contains '.').map fun d => s!"{c.name}.{d.name}"

/-- A constrained type whose constraint reads a variable other than its binder, the offender of
`constraintsClosed`. -/
def openConstraint? (Γ : UnorderedProgram) : Option ConstrainedDecl :=
  Γ.constrained.find? fun c =>
    !(HasFvars.getFvars (P := Core.Expression) c.constraint).all (·.name == c.binder.name)

/-- No parameter of a procedure and no global has the prefix `old `, the prefix of the names under
which a postcondition reads entry values (`Core.CoreIdent.mkOld`): such a variable would be read as
the entry value of another. Core refuses a local that shadows an `old` binding
(`initsNotHeaderB`). The refusal is a contract with the front ends, as for `reservedName`. -/
def paramsOldClean (Γ : UnorderedProgram) : Bool := (oldParam? Γ).isNone

/-- Every procedure has distinct inputs and distinct outputs, as Core requires of a procedure's
formals: the free postcondition that an output of a reference type holds a reference reads the
output's value. -/
def paramsDistinct (Γ : UnorderedProgram) : Bool := (dupParams? Γ).isNone

/-- No field name contains `.`, so that the name `C.f` of a field constant determines the
composite `C` and the field `f`, and the lowering of a body determines the body. The refusal is a
contract with the front ends, as for `reservedName`. -/
def fieldsDotFree (Γ : UnorderedProgram) : Bool := (dottedField? Γ).isNone

/-- The constraint of each constrained type reads no variable but its binder, so that a check of
the constraint on a value reads only the variables of the value, as the lowering of a field write
puts such a check into the body. -/
def constraintsClosed (Γ : UnorderedProgram) : Bool := (openConstraint? Γ).isNone

/-- The refusal of a body that fails `refVarsTyped`, `namesTyped` or `callsTyped`: the first
procedure whose body fails one, and the check it fails. -/
def bodyCheckError (Γ : UnorderedProgram) : String :=
  let err := Γ.procedures.findSome? fun p => p.body.bind fun b =>
    if !refVarsTyped Γ p b then
      some s!"'{p.name}': a variable that holds a reference is declared at a type that does not \
        erase to `Ref`"
    else if !namesTyped Γ p b then some s!"'{p.name}': a variable is bound at two types"
    else if !callsTyped Γ p b then some s!"'{p.name}': a call is not well typed"
    else none
  err.getD "a body is not well typed"

/-- The classes of `Γ` erase to `Ref`, none is named `Ref`, and an output `$thrown` erases to
`bool`: its output's temporaries of type `Ref` are no class, and its non-null facts on outputs are
guarded by `$thrown || …` (`guardThrown`). -/
def classesRef (Γ : UnorderedProgram) : Bool :=
  !(Γ.composites.any (·.name == "Ref")) &&
    Γ.composites.all (fun c => decide (eraseMono Γ (.tcons c.name []) = refTy)) &&
    Γ.procedures.all fun p => p.outputs.all fun (x, t) =>
      x.name != "$thrown" || decide (eraseTy Γ t = .forAll [] .bool)

/-- The refusal of a program that fails `paramsOldClean`, `paramsDistinct`, `fieldsDotFree` or
`constraintsClosed`: the first check it fails, with the offending declaration. -/
def declCheckError (Γ : UnorderedProgram) : String :=
  match oldParam? Γ, dupParams? Γ, dottedField? Γ, openConstraint? Γ with
  | some (x, _), _, _, _ => s!"the parameter or global '{x.name}' has the prefix `old `"
  | none, some p, _, _ => s!"'{p.name}': two inputs or two outputs have the same name"
  | none, none, some f, _ => s!"the name of the field '{f}' contains `.`"
  | none, none, none, some c =>
    s!"the constraint of '{c.name}' reads a variable other than its binder"
  | none, none, none, none =>
    if !classesRef Γ then
      "a class is named `Ref` or does not erase to `Ref`, or an output `$thrown` is no `bool`"
    else "a declaration is refused"

/-- The commands the pass appends to the global initialization: `$heap` gets an arbitrary value,
and then each global of a type that erases to `Ref` without an initial value is assumed
`Ref.null` or allocated in it, as the relation's initial stores are (`SafeEntry`), so the output
justifies the free contracts of its procedures. -/
def heapInit (Γ : UnorderedProgram) : List (Cmd Core.Expression) :=
  .init (ident heapVar) (mono heapTy) .nondet .empty :: Γ.globalInit.filterMap fun
    | .init x ty .nondet md =>
      if isRefTy Γ ty then some (.assume "allocated" (entryAllocatedT x) md) else none
    | _ => none

/-- A `new` of a body of `Γ` whose initializers name a field that is not a field of the new
object's class (`newFields`), name a field twice, or read the variable the `new` writes, which
the initializers' values, evaluated before the allocation, do not see written: the procedure and
the class. -/
def badInit? (Γ : UnorderedProgram) : Option (ProcName × TypeName) :=
  Γ.procedures.findSome? fun p => p.body.bind fun b => b.cfg.blocks.findSome? fun (_, blk) =>
    blk.cmds.findSome? fun
      | .new x c inits _ =>
        let fs := (newFields Γ c).map Prod.fst
        if inits.all (fs.contains ·.1) && (inits.map Prod.fst).eraseDups.length == inits.length &&
            inits.all (fun (_, e) => !(HasFvars.getFvars (P := Core.Expression) e).contains x)
        then none else some (p.name, c)
      | _ => none

/-- The expression `o` names only variables the body `b` of `p` declares and type-checks at `Ref`
with them at their declared erased types: a value of a class type that reaches the pass is a
reference, never an object of the sort `Composite`. -/
def refTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) (o : Expr) : Bool :=
  (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ o)).all (fun x =>
    (declAnn Γ p b x).isSome) &&
  decide (LExpr.typeCheck [] ((eraseExpr Γ o).annotateFvars (declAnn Γ p b)) = some refTy)

/-- The heap command `c` of the body `b` of `p` is over references: the receiver of a field
access and a thrown value type-check at `Ref` (`refTyped`), and the variable a `new` writes is
declared at `Ref`. -/
def heapCmdTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) : IRCmd → Bool
  | .readField _ o _ _ | .writeField o _ _ _ | .throw o _ => refTyped Γ p b o
  | .readElem _ a _ _ _ | .writeElem a _ _ _ _ | .arrayLength _ a _ => refTyped Γ p b a
  | .new x _ _ _ | .newArray x _ _ _ => decide (declAnn Γ p b x = some refTy)
  | _ => true

/-- The values a `new x k(inits)` writes, its initializers of the fields of `k`, name no variable
with the prefix `$heap` and do not read `x`, as the lowered writes read them after `$heap`,
`$heap$obj` and `x` are written. -/
def newInitsOff (Γ : UnorderedProgram) : IRCmd → Bool
  | .new x k inits _ => (newFields Γ k).all fun rd => (inits.lookup rd.1).all fun e =>
      (eraseExpr Γ e).freeVars.all fun yt => !pfx.isPrefixOf yt.1.name && decide (yt.1 ≠ x)
  | _ => true

/-- No field of `Γ` has a type that erases to `Composite`: the lowered read of a field assumes only
the facts of a field of type `Ref`. -/
def fieldsNoComposite (Γ : UnorderedProgram) : Bool :=
  (programFields Γ).all fun rd => decide (fieldMonoTy Γ rd.2 ≠ compositeTy)

/-- No element type of `Γ` erases to `Composite`: the lowered read of an element assumes only the
facts of an element of type `Ref`. -/
def elemsNoComposite (Γ : UnorderedProgram) : Bool :=
  (elemTys Γ).all fun t => decide (t ≠ compositeTy)

/-- The erased element types of the element writes of the body `b`. -/
def elemWriteTys (Γ : UnorderedProgram) (b : Body) : List LMonoTy :=
  (b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
    | .writeElem _ _ _ (.forAll _ m) _ => some (eraseMono Γ m)
    | _ => none).eraseDups

/-- The element writes of each body are at one erased element type, the type of the temporary
`$heap$val` that holds the value written. -/
def elemWritesTyped (Γ : UnorderedProgram) : Bool :=
  Γ.procedures.all fun p => p.body.all fun b => (elemWriteTys Γ b).length ≤ 1

/-- The canonical initializers of a `new k(inits)`: those of `inits` of the fields of `k`, in the
order of `newFields`. Two `new`s of `k` whose initializers are canonical and list the same
fields with the same values have the same initializers, so the lowering of a canonical `new`
determines it. -/
def canonInits (Γ : UnorderedProgram) (k : TypeName) (inits : List (FieldRef × Expr)) :
    List (FieldRef × Expr) :=
  (newFields Γ k).filterMap fun rd => (inits.lookup rd.1).map (rd.1, ·)

/-- The initializers of the `new` `c`, if it is one, are canonical (`canonInits`) and name fields
whose names have no `.`. -/
def newCanon (Γ : UnorderedProgram) : IRCmd → Bool
  | .new _ k inits _ => decide (inits = canonInits Γ k inits) &&
      inits.all fun ri => !ri.1.field.toList.contains '.'
  | _ => true

/-- The refusal message of the first check `Γ` fails among: the initializers of its `new`s
(`badInit?`); its fields (`fieldsNoComposite`); and, for each command of a body,
`heapCmdTyped`, `newInitsOff` and `newCanon`. -/
def inputError? (Γ : UnorderedProgram) : Option String :=
  if let some (p, c) := badInit? Γ then
    some s!"'{p}': the initializers of a `new {c}` name a field that is no field of '{c}', name \
      one twice, or read the variable the `new` writes"
  else if !fieldsNoComposite Γ then
    some "a field has a type that erases to `Composite`; \
      a field of a class type must erase to `Ref`"
  else if !elemsNoComposite Γ then
    some "an element type erases to `Composite`; an element of a class type must erase to `Ref`"
  else if !elemWritesTyped Γ then
    some "a body writes elements of two erased element types"
  else Γ.procedures.findSome? fun p => p.body.bind fun b =>
    (b.cfg.blocks.flatMap fun (_, blk) => blk.cmds).findSome? fun c =>
      if !heapCmdTyped Γ p b c then
        some s!"'{p.name}': the receiver of a field access, the target of a `new` or a thrown \
          value is not of a type that erases to `Ref`"
      else if !newInitsOff Γ c then
        some s!"'{p.name}': a value a `new` writes reads a variable with the prefix `$heap` or \
          the variable the `new` writes"
      else if !newCanon Γ c then
        some s!"'{p.name}': the initializers of a `new` are not in the order of the fields of \
          its class, or name a field whose name has a `.`"
      else none

/-- `heapCmdTyped` with the declared types `dt`. -/
def heapCmdTypedBy (Γ : UnorderedProgram) (dt : String → Option LTy) : IRCmd → Bool
  | .readField _ o _ _ | .writeField o _ _ _ | .throw o _ => refTypedBy Γ dt o
  | .readElem _ a _ _ _ | .writeElem a _ _ _ _ | .arrayLength _ a _ => refTypedBy Γ dt a
  | .new x _ _ _ | .newArray x _ _ _ => decide (declAnnBy Γ dt x = some refTy)
  | _ => true

/-- `inputError?` with each body's declared types read from `declTyMap`, built once for the
body. -/
def inputErrorFast (Γ : UnorderedProgram) : Option String :=
  if let some (p, c) := badInit? Γ then
    some s!"'{p}': the initializers of a `new {c}` name a field that is no field of '{c}', name \
      one twice, or read the variable the `new` writes"
  else if !fieldsNoComposite Γ then
    some "a field has a type that erases to `Composite`; \
      a field of a class type must erase to `Ref`"
  else if !elemsNoComposite Γ then
    some "an element type erases to `Composite`; an element of a class type must erase to `Ref`"
  else if !elemWritesTyped Γ then
    some "a body writes elements of two erased element types"
  else Γ.procedures.findSome? fun p => p.body.bind fun b =>
    let m := declTyMap Γ p b
    (b.cfg.blocks.flatMap fun (_, blk) => blk.cmds).findSome? fun c =>
      if !heapCmdTypedBy Γ (fun n => m[n]?) c then
        some s!"'{p.name}': the receiver of a field access, the target of a `new` or a thrown \
          value is not of a type that erases to `Ref`"
      else if !newInitsOff Γ c then
        some s!"'{p.name}': a value a `new` writes reads a variable with the prefix `$heap` or \
          the variable the `new` writes"
      else if !newCanon Γ c then
        some s!"'{p.name}': the initializers of a `new` are not in the order of the fields of \
          its class, or name a field whose name has a `.`"
      else none

/-- `inputErrorFast` computes `inputError?`. Through `@[csimp]` the compiler runs it, while
proofs keep `inputError?`. Public because `@[csimp]` requires it. -/
@[csimp] theorem inputError?_eq_fast : @inputError? = @inputErrorFast := by
  funext Γ
  have hc : ∀ p b c, heapCmdTypedBy Γ (fun n => (declTyMap Γ p b)[n]?) c = heapCmdTyped Γ p b c :=
    fun p b c => by
      rw [funext (declTyMap_getElem? Γ p b)]
      cases c <;> rfl
  simp only [inputErrorFast, inputError?, hc]

def run (Γ : UnorderedProgram) : Except String UnorderedProgram := do

  let names := programNames Γ
  if let some n := (declaredNames Γ).find? names.contains then
    throw s!"the program declares '{n}', a name of the heap API"
  if let some n := (names ++ Γ.procedures.flatMap procVarNames ++ constraintVarNames Γ).find?
      reservedName then
    throw s!"the program uses '{n}', a name reserved for the heap"
  if !erasureStable Γ then
    throw "the erasure of the type of a field, of `Ref`, of `Tag` or of `bool` is \
      not stable"
  if !heapNewClean Γ then
    throw "a constrained type `Ref` or `Tag`, or a global `old h`, clashes with \
      `Heap.new`"
  if !(Γ.procedures.all fun p => p.body.all fun b =>
      refVarsTyped Γ p b && namesTyped Γ p b && callsTyped Γ p b) then
    throw (bodyCheckError Γ)
  if !(paramsOldClean Γ && paramsDistinct Γ && fieldsDotFree Γ && constraintsClosed Γ &&
      classesRef Γ) then
    throw (declCheckError Γ)
  if let some e := inputError? Γ then throw e
  let procs ← Γ.procedures.mapM fun p => do
    let body ← p.body.mapM (lowerBody Γ (entryRefInputs Γ p) (refParams Γ p))
    pure { p with body := body }
  pure { Γ with
    globals := Γ.globals ++ [(ident heapVar, mono heapTy)]
    globalInit := Γ.globalInit ++ heapInit Γ
    opaqueTypes := Γ.opaqueTypes ++ apiTypes
    functions := Γ.functions ++ apiFuncs ++ fieldConsts Γ ++ arrayFuncs Γ ++ [closedFunc Γ]
    procedures := procs.map (fun p => (addRefContract Γ p).addModifies [ident heapVar]) ++
      arrayProcs Γ ++ [heapNew] }

def pass : Pass := Pass.onUnordered "HeapExplicit" run

/-- The program with the initialization of `$heap` first in its global initialization, before
the checks of the class constraints of the globals read it. The composites stay, for the relation;
the translation to Core skips them. -/
def heapInitFirst : Pass := Pass.onUnordered "HeapInitFirst" fun Γ =>
  let (heapInits, rest) := Γ.globalInit.partition fun
    | .init x _ _ _ => x.name == heapVar
    | _ => false
  .ok { Γ with globalInit := heapInits ++ rest }

/-- `t` with each array type replaced by `Ref`. -/
partial def arrayToRef : LMonoTy → LMonoTy
  | .tcons "Array" [_] => refTy
  | .tcons n args => .tcons n (args.map arrayToRef)
  | t => t

/-- The program without its array types: after the heap is explicit, the later passes read the
arrays only through `Array$elems$…` and `Array$length`. Every array type becomes `Ref`
(`arrayToRef`), and `Heap.arrayTypes`, which only mentions them (`arrayTypesProc`), goes, so no
constrained type stays declared for an element type (`LowerCTE.runTests`). -/
def dropArrayTypes : Pass := Pass.onUnordered "DropArrayTypes" fun Γ =>
  .ok ({ Γ with procedures := Γ.procedures.filter (·.name != arrayTypesName) }.mapMonoTys
    arrayToRef)

end

end Cortex.HeapExplicit
