/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerCompositesRef
public import Strata.Languages.Cortex.LangDef
public import Strata.Languages.Cortex.LowerGlobals
public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitPassCheck
public import Std.Data.HashMap

/-! # The heap made explicit over the heap API

A Cortex-to-Cortex pass, run after `LowerCompositesRef.heapApiPass`: the implicit heap of the heap
commands becomes the global `$heap` of the heap API's abstract sort `Heap`, whose receivers are
objects, values of the sort `$Composite`. A value has a safety fact (`Sem.safeT`) when it is an
object, which is allocated in `$heap`, or a nullable reference, which is null or whose object is
allocated in `$heap`.

- `x := o.f` becomes a cast of the read `o.f` to the field's declared type `T` that assumes
  `T`'s constraint, as the relation's `checkedCmd` assumes it after the read. A read of a field in
  an expression stays a read of its location, which the relation's erasure reads in `$heap`;
  `pass` then replaces each by its explicit `Heap.read($heap, o, C.f)` (`lowerReads`). That a
  value read is safe is not assumed: the heap is closed (`$Heap.closed`);
- `o.f := e` becomes `check T(e); $heap := Heap.write($heap, o, C.f, e)`, where `check T(e)`
  checks (with a check-only assertion) the constraint of the field's declared type `T` on `e`,
  as the default route checks the value written, and is absent when `T` has no constraint to check;
- `x := new C` becomes `call $heap, x := Heap.new($heap, C$Tag)`, a call of the procedure
  `Heap.new` without a body, whose contract is the heap API's, with `$heap` in-out.

The temporaries are locals of each body, declared in a new entry block, which, in an entry
procedure, also assumes the safety fact of each input whose values have one; the operator terms
are the relation's (`Cortex.Sem.readT`, `writeT`), over `$heap`, the temporaries and the
operands of the command, so that a lowered command evaluates the term by which the relation
states the step. A nondeterministic write of a
variable of a class or nullable reference type, a local, a parameter or a global, is followed
by the assumption of its safety fact; so is a global of such a type without an initial value, in
the global initialization after `$heap` gets an arbitrary value (`heapInit`). Every procedure but
an entry procedure gets a free contract (`addRefContract`): the safety fact of each class-typed
or nullable input, output and written global, `$heap` grows `old $heap`, and `$heap` is closed
(`$Heap.closed`).

`x := new C(f₁ := e₁, …)` becomes the checks of the constraints of the declared types of the
fields that the initializers list (`Sem.listedFields`) on their initializers (`Sem.newChecks`),
as the relation asserts them before the allocation, then `call $heap, x := Heap.new($heap,
C$Tag)` and the write of each of these fields, one `$heap := Heap.write($heap, x, C.f, e)` per
field. Every other field holds the value `Heap.new` gives it, as in the relation. The pass
refuses initializers that name another field, a field twice, or the variable the `new` writes
(`badInit?`), and initializers out of the order of the fields or naming a field whose name has a
`.` (`newCanon`), so that the lowering of a `new` determines it.

The elements of the arrays of an erased element type `T` are the field `Array$elems$…` of type
`Field (Map int T)` (`Sem.elemsField`), and the length of an array is `Array$length(o)`, a
function of its reference. `x := a[i]` reads `Heap.read($heap, a, Array$elems$…)[i]` after the
check-only assertion (`check`) that the index is in bounds; `a[i] := v` writes `Heap.write($heap,
a, Array$elems$…, Heap.read($heap, a, Array$elems$…)[i := v])` after the checks that the index is
in bounds and that `v` meets the constraint of the element type. `x := new T[n]` becomes
`$heap$len := n; check 0 <= $heap$len; call $heap, x := Heap.new($heap, Array$Tag$…);
assume Array$length(x) == $heap$len; assume $Heap.closed($heap)`: the elements of the new array
are those the heap held at its reference, arbitrary but closed.

The pass also refuses, so that its output over-approximates its input (`inputError?`): a field
access, `new` or `throw` whose operand does not type-check at `$Composite` (`heapCmdTyped`); and
a variable with the prefix `old ` that a body reads or writes outside a check, or that a
state-reading function reads (`oldLocal?`), since a check reads such a name at the time stamps.

The pass declares the heap API in the program, with the names and types of the heap API
of Core (`HeapSignatures`): the opaque types `Heap`, `Field T`, `FieldId` and `Locs`; the
functions without bodies `Field.id`, `Heap.read`, `Heap.write`, `Heap.allocated`, `Heap.grows`,
`Heap.onlyModifies`, `Locs.mem`, `Locs.none`, `Locs.at` and `Locs.object`; a constant `C.f`
of type `Field T` per field; the closedness predicate
`$Heap.closed`, which Core's heap API does not have, defined over it (`closedFunc`); and
`Heap.new(inout h : Heap, t : Tag, out r : $Composite)` with its six postconditions and an
empty `modifies` clause, so that `LowerGlobals` passes it no global. It refuses a program that
declares one of these names, that uses a name starting with `$heap` or the name `old $heap` (in a
declaration, a procedure's parameters, body, handlers' binders, preconditions or
postconditions, or a constraint), or whose erasure of
types (`Cortex.Sem.eraseMono`) changes `$Composite`, `Tag`, `bool` or the erased type of a field
when applied again, so that the relation reads the lowered heap terms and the inserted assumptions
at the types they state, or that declares a constrained type `$Composite`, `Tag` or `int` or a
global `old h` (`heapNewClean`), or that
binds a variable of a body at two types or a call of a body that is not well typed
(`refVarsTyped`, `namesTyped`, `callsTyped`), that names a parameter or a global with the prefix `old ` (`paramsOldClean`), with a procedure
with two inputs or two outputs of the same name (`paramsDistinct`), with a field name containing
`.` (`fieldsDotFree`), so that a field constant `C.f` names one field, or with a constraint that
reads a variable other than its binder and the heap or calls a state-reading function
(`constraintsClosed`), so that the constraint checks the lowering of a field write inserts read
only the value written and `$heap` before the write, as the relation checks them (`checkedCmd`). A
constraint that reads the heap reads it at the check. The pass also refuses a type test against a
constrained type whose test reads the heap (`lowerCmd`).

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
/-- The heap API's allocation procedure. -/
def heapNewName : String := "Heap.new"

def ident (n : String) : Core.Expression.Ident := ⟨n, ()⟩

/-- `x := e`. -/
def setTo (x : String) (e : Expr) (md : MD) : IRCmd := .cmd (.set (.var (ident x)) (.det e) md)

/-- The type `ty` erases to a type whose values have a safety fact (`safeMono?`). -/
def isSafeTy (Γ : UnorderedProgram) (ty : Core.Expression.Ty) : Bool := (safeMono? Γ ty).isSome

/-- The type `ty` erases to `$Composite`, the sort of objects. -/
def isObjTy (Γ : UnorderedProgram) (ty : Core.Expression.Ty) : Bool :=
  eraseTy Γ ty == .forAll [] compositeTy

/-- `assume [allocated]: safe(x)`, the safety fact of the variable `x` of the erased type `t`
(`Sem.entryAllocatedT`) in `$heap`. -/
def assumeSafe (t : LMonoTy) (x : Core.Expression.Ident) (md : MD) : IRCmd :=
  .cmd (.assume "allocated" (entryAllocatedT x t) md)

/-- The assumption after a base command that a variable it gives an arbitrary value is safe
(`safeMono?`): after an `init` of such a type that is no class or array type (`isCompositeTy`),
whose constraint, which the relation assumes after the `init`, states that the object is
allocated, and after a `set` of a variable of `refVars`, with its erased type. -/
def nondetAssume (Γ : UnorderedProgram) (refVars : List (String × LMonoTy)) :
    Cmd CortexExpression → List IRCmd
  | .init x ty .nondet md => match safeMono? Γ ty with
    | some t => if isCompositeTy Γ ty then [] else [assumeSafe t x md]
    | none => []
  | .set (.var x) .nondet md => match refVars.lookup x.name with
    | some t => [assumeSafe t x md]
    | none => []
  | _ => []

/-- The write of the field `r`, declared by `d`, of the object `o` with `e`, onto `$heap`. -/
def writeSet (Γ : UnorderedProgram) (r : FieldRef) (d : FieldDecl) (o e : Expr) (md : MD) :
    IRCmd :=
  let t := fieldMonoTy Γ d
  setTo heapVar (writeT t (mkFvar heapVar) o (fieldConst r t) e) md

/-- The commands that write the field `r`, declared by `d`, of the object `o` with `e`: the check
of the constraint of the field's declared type on `e`, then the write. -/
def writeCmds (Γ : UnorderedProgram) (r : FieldRef) (d : FieldDecl) (o e : Expr) (md : MD) :
    List IRCmd :=
  (checkOf Γ true (mangle (fieldDeclTy d)) e md).map .cmd ++ [writeSet Γ r d o e md]

def trueT : Expr := .const Core.coreLoc (.boolConst true)

/-- The label of the assumption `true` that the lowering of an element access of the element
type `m` inserts: it names `m` by its code (`tyCode`), so that the lowering is injective. -/
def elemLabel (m : LMonoTy) : String := "Heap.elem_" ++ String.ofList (tyCode m)

/-- One heap command onto the heap API; a base command is kept, followed by the assumption that a
value it chooses is safe where the pass assumes it (`nondetAssume`), with the erased types of the
variables `refVars`; other commands are kept. -/
def lowerCmd (Γ : UnorderedProgram) (refVars : List (String × LMonoTy)) :
    IRCmd → Except String (List IRCmd)
  | .cmd (.set (.var x) (.det e@(.read _ (.field _ r) _)) md) => match Γ.findField? r with
    | some d => .ok [.cast x (mangle (fieldDeclTy d)) e .assume md]
    | none => .error s!"unknown field {r.owner}.{r.field}"
  | .writeField o r e md => match Γ.findField? r with
    | some d => .ok (writeCmds Γ r d o e md)
    | none => .error s!"unknown field {r.owner}.{r.field}"
  | .new x c inits md => do
    let writes ← (listedFields Γ c inits).flatMapM fun (r, d) => match inits.lookup r with
      | some e => .ok [writeSet Γ r d (mkFvar x.name) e md]
      | none => .error s!"the field {r.owner}.{r.field} of a new '{c}' has no initializer"
    .ok ((newChecks Γ c inits md).map .cmd ++
      .call [ident heapVar, x] heapNewName [mkFvar heapVar, tagConst c] md :: writes)
  | .readElem x a i (.forAll [] m) md =>
    let t := eraseMono Γ m
    let read := elemAtT t (mkFvar heapVar) a i
    .ok ([.cmd (.assume (elemLabel m) trueT md),
          .cmd (.check "index-out-of-range" (inBoundsT a i) md)] ++
      (if hasSafeT t then [.cmd (.assume "allocated" (safeT t (mkFvar heapVar) read) md)]
        else []) ++
      [.cast x (mangle m) read .assume md])
  | .writeElem a i v (.forAll [] m) md =>
    let t := eraseMono Γ m
    .ok ([.cmd (.assume (elemLabel m) trueT md),
          .cmd (.check "index-out-of-range" (inBoundsT a i) md)] ++
      (checkOf Γ true (mangle m) v md).map .cmd ++
      [setTo heapVar (elemPutT t (mkFvar heapVar) a i v) md])
  | .arrayLength x a md => .ok [.cmd (.set (.var x) (.det (lengthT a)) md)]
  | .newArray x (.forAll [] m) n md =>
    .ok [setTo lenVar n md, .cmd (.check "negative-array-length" nonNegT md),
      .call [ident heapVar, x] heapNewName [mkFvar heapVar, arrayTagT m] md,
      .cmd (.assume "length" (.eq Core.coreLoc (lengthT (mkFvar x.name)) (mkFvar lenVar)) md),
      .cmd (.assume "Heap.closed" (closedT (mkFvar heapVar)) md)]
  | .readElem .. | .writeElem .. | .newArray .. => .error "an element type has type variables"
  | .instanceOfComponent .. => .error "array component tests are not lowered onto the heap API"
  | c@(.instanceOf _ o t _) =>
    match (conTyName? t).filter (fun n => (Γ.findComposite? n).isNone &&
        (LTy.toMonoType? t >>= arrayElem?).isNone) >>= fun n => pred Γ.constrained n o with
    | some q =>
      if (eraseExpr Γ q).freeVars.all fun x => !pfx.isPrefixOf x.1.name then .ok [c]
      else .error "a type test against a constrained type whose constraint reads the heap is not \
        lowered onto the heap API"
    | none => .ok [c]
  | .cmd (.set (.field _ _) .nondet _) | .cmd (.set (.elem _ _) _ _) =>
    .error "a nondeterministic field write and an element write are not lowered onto the heap API"
  | .cmd (.set (.stateAt _ _) _ _) => .error "a time binder is not written"
  | .cmd c => .ok (.cmd c :: nondetAssume Γ refVars c)
  | c => .ok [c]

/-- The temporaries a lowered command uses, with their types. -/
def temps (_Γ : UnorderedProgram) : IRCmd → List (String × LMonoTy)
  | .newArray .. => [(lenVar, .int)]
  | _ => []

/-- The variables that the `init`s of `b` declare at a type whose values the pass assumes safe
after a nondeterministic write (`safeMono?`), with that erased type. -/
def refLocals (Γ : UnorderedProgram) (b : Body) : List (String × LMonoTy) :=
  b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
    | .cmd (.init x ty _ _) => (safeMono? Γ ty).map (x.name, ·)
    | _ => none

/-- The variables of the body `b` whose values the pass assumes safe after a nondeterministic
write, with their erased types: the parameters `refPars`, its `refLocals`, and the globals of `Γ`
of such a type. -/
def bodyRefVars (Γ : UnorderedProgram) (refPars : List (Core.Expression.Ident × LMonoTy))
    (b : Body) : List (String × LMonoTy) :=
  refPars.map (fun (x, t) => (x.name, t)) ++ refLocals Γ b ++
    Γ.globals.filterMap fun (x, ty) => (safeMono? Γ ty).map (x.name, ·)

/-- A body with its heap commands lowered, entered at a new block that assumes each input of
`refIns` safe at its erased type and declares the temporaries at their erased types. Its
variables assumed safe after nondeterministic writes are `bodyRefVars Γ refPars b`. -/
def lowerBody (Γ : UnorderedProgram) (refIns refPars : List (Core.Expression.Ident × LMonoTy))
    (b : Body) : Except String Body := do
  let refVars := bodyRefVars Γ refPars b
  let blocks ← b.cfg.blocks.mapM fun (l, blk) => do
    let cmds ← blk.cmds.flatMapM (lowerCmd Γ refVars)
    pure (l, { blk with cmds })
  let ts := (b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap (temps Γ)).eraseDups
  let entry := freshLabel s!"{pfx}$entry" b.cfg.labels
  let decls : List IRCmd := refIns.map (fun (x, t) => assumeSafe t x .empty) ++
    ts.map fun (x, t) => .cmd (.init (ident x) (mono t) .nondet .empty)
  pure { b with cfg := { entry, blocks := (entry, { cmds := decls, transfer := .jump b.cfg.entry })
    :: blocks } }

/-- The inputs the lowered body of `p` assumes safe at its entry: those of an entry procedure
(`LowerGlobals.isEntry`), whose values the relation's initial store makes safe (`SafeEntry`), none
for another procedure. -/
def entryRefInputs (Γ : UnorderedProgram) (p : Procedure) :
    List (Core.Expression.Ident × LMonoTy) :=
  if LowerGlobals.isEntry p then refInputs Γ p else []

/-- The parameters of `p` whose values the pass assumes safe after a nondeterministic write
(`safeMono?`), with their erased types. -/
def refParams (Γ : UnorderedProgram) (p : Procedure) : List (Core.Expression.Ident × LMonoTy) :=
  (p.inputs ++ p.outputs).filterMap fun (x, ty) => (safeMono? Γ ty).map (x, ·)

/-- A function without a body. -/
def opaqueFunc (name : String) (typeArgs : List String)
    (inputs : List (String × LMonoTy)) (output : LMonoTy) : LFunc Core.CoreLParams :=
  LFuncG.mk ⟨name, ()⟩ (typeArgs := typeArgs) (inputs := inputs.map fun (x, t) => (ident x, t))
    (output := output)

/-- The heap API's opaque types. -/
def apiTypes : List TypeConstructor :=
  [{ name := "Heap", params := [] }, { name := "Field", params := ["T"] },
   { name := "FieldId", params := [] }, { name := "Locs", params := [] }]

/-- The axiom of `Heap.grows`, the half of its meaning a caller uses:
`forall h0 : Heap, h1 : Heap, o : $Composite :: Heap.grows(h0, h1) ==> Heap.allocated(h0, o) ==>
Heap.allocated(h1, o)`. -/
def growsKeepsAllocated : CExpr :=
  let m := Core.coreLoc
  let (h0, h1, o) : CExpr × CExpr × CExpr := (.bvar m 2, .bvar m 1, .bvar m 0)
  .quant m .all "h0" (some heapTy) (LExpr.noTrigger m) <|
    .quant m .all "h1" (some heapTy) (LExpr.noTrigger m) <|
      .quant m .all "o" (some compositeTy) (LExpr.noTrigger m) <|
        impliesT (growsT h0 h1) (impliesT (allocatedT h0 o) (allocatedT h1 o))

/-- The closedness predicate `$Heap.closed(h)`, which Core's heap API does not have, defined over
it: `forall o : $Composite :: Heap.allocated(h, o) ==> c₁ && … && cₖ`, with one conjunct
`safe(Heap.read(h, o, C.f))` (`Sem.safeT`) per field `C.f` of `Γ` of a type whose values have a
safety fact (`Sem.hasSafeT`), and, for each such element type `t` of `Γ` (`elemTys`), the conjunct
`forall i : int :: safe(Heap.read(h, o, Array$elems$t)[i])`; `true` when there is no conjunct. The
quantifier over `$Composite` is guarded by `Heap.allocated`, as Core's heap API admits it. A closed
heap satisfies it (`HeapApiModel.closed`). -/
def closedFunc (Γ : UnorderedProgram) : LFunc Core.CoreLParams :=
  let m := Core.coreLoc
  let h : CExpr := .read m ⟨"h", ()⟩ (some heapTy)
  let fieldC (r : FieldRef) (t : LMonoTy) : CExpr :=
    safeT t h (readT t h (.bvar m 0) (fieldConst r t))
  let elemC (t : LMonoTy) : CExpr := .quant m .all "i" (some .int) (LExpr.noTrigger m)
    (safeT t h (elemAtT t h (.bvar m 1) (.bvar m 0)))
  let cs := ((programFields Γ).filterMap fun (r, d) =>
      if hasSafeT (fieldMonoTy Γ d) then some (fieldC r (fieldMonoTy Γ d)) else none) ++
    ((elemTys Γ).filter hasSafeT).map elemC
  let body : CExpr := match cs with
    | [] => .const m (.boolConst true)
    | c :: cs => .quant m .all "o" (some compositeTy) (LExpr.noTrigger m)
        (impliesT (allocatedT h (.bvar m 0)) (cs.foldl andT c))
  LFuncG.mk ⟨closedName, ()⟩ (inputs := [(⟨"h", ()⟩, heapTy)]) (output := .bool) (body := some body)

/-- The name of `closedFunc`. -/
@[simp] theorem closedFunc_name (Γ : UnorderedProgram) : (closedFunc Γ).name.name = closedName :=
  by simp only [closedFunc, LFuncG.mk]

/-- The heap API's functions, without bodies. -/
def apiFuncs : List (LFunc Core.CoreLParams) :=
  let T : LMonoTy := .ftvar "T"
  [opaqueFunc "Field.id" ["T"] [("f", fieldTy T)] fieldIdTy,
   opaqueFunc "Heap.read" ["T"] [("h", heapTy), ("o", compositeTy), ("f", fieldTy T)] T,
   opaqueFunc "Heap.write" ["T"]
     [("h", heapTy), ("o", compositeTy), ("f", fieldTy T), ("v", T)] heapTy,
   opaqueFunc "Heap.allocated" [] [("h", heapTy), ("o", compositeTy)] .bool,
   { opaqueFunc "Heap.grows" [] [("h0", heapTy), ("h1", heapTy)] .bool with
     axioms := [growsKeepsAllocated] },
   opaqueFunc "Heap.onlyModifies" [] [("h0", heapTy), ("h1", heapTy), ("L", locsTy)] .bool,
   opaqueFunc "Locs.mem" [] [("L", locsTy), ("o", compositeTy), ("k", fieldIdTy)] .bool,
   opaqueFunc "Locs.none" [] [] locsTy,
   opaqueFunc "Locs.at" [] [("p", compositeTy), ("k", fieldIdTy)] locsTy,
   opaqueFunc "Locs.object" [] [("p", compositeTy)] locsTy]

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
    opaqueFunc lengthName [] [("o", compositeTy)] .int ::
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
     cond := .quant Core.coreLoc .all "o" (some compositeTy) (LExpr.noTrigger Core.coreLoc)
       (impliesT (allocatedT h o) (orT (allocatedT h0 o) (.eq Core.coreLoc o r))) },
   { label := "Heap.new_grows", cond := growsT h0 h, free := true },
   { label := "Heap.new_noField", cond := onlyModifiesT h0 h locsNoneT, free := true }]

/-- The free preconditions the pass adds to a procedure `p` of `Γ`: each input of a type whose
values the pass assumes safe (`safeMono?`) is safe in `$heap`. -/
def refRequires (Γ : UnorderedProgram) (p : Procedure) : List Precondition :=
  (refInputs Γ p).map fun (x, t) =>
    { cond := entryAllocatedT x t, free := true }

/-- The free postconditions the pass adds to a procedure `p` of `Γ`: each output and each
global `p` may write of a type whose values the pass assumes safe (`safeMono?`) is safe in
`$heap` (`Heap.safe_x`), `$heap` grows `old $heap`, and `$heap` is closed. Each label is one
`p`'s postconditions do not use (`freshLabel`). -/
def refEnsures (Γ : UnorderedProgram) (p : Procedure) : List Postcondition :=
  let h := mkFvar heapVar
  let conds :=
    (refResults Γ p).map (fun (x, t) => (s!"Heap.safe_{x.name}", entryAllocatedT x t)) ++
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
    outputs := [(ident "h", mono heapTy), (ident "r", mono compositeTy)], throws := none,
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
    (p.requires.flatMap (LocExpr.fvs ·.cond) ++
      p.ensures.flatMap (LocExpr.fvs ·.cond)).map (·.name)

/-- The names the pass reserves: those with the prefix `$heap`, and the names of the time stamps
of such a name (`stampVar?`: `old $heap…` and `old @l$$heap…`), which the store of a check reads
at the recorded states; `old $heap` is the entry value of `$heap` that a postcondition of the
output reads. The refusal is a contract with the front ends, not a name the pass renames: no front
end produces such a name, and a front end whose source language allows one mangles it. -/
def reservedName (n : String) : Bool :=
  pfx.isPrefixOf n || (stampVar? n).any pfx.isPrefixOf

/-- A name that the erasure of a contract or of a check may read (`LocExpr.hfvs`): a name the pass
does not reserve (`reservedName`), `$heap`, or a name of `$heap` at a time stamp (`stampVar?`).
The stamped store of the output (`Stamps.bind`) reads such a name as the input's does. -/
def stampName (n : String) : Bool :=
  !reservedName n || n == heapVar || stampVar? n == some heapVar

/-- The first name that the erasure of a contract or of an expression of a command of `Γ` reads
(`LocExpr.hfvs`, with the variables the calls of its state-reading functions read) and that is no
`stampName`. A time binder `e@l` whose label `l` has a `$`, or that reads a variable whose name
starts with `@`, gives names that `labelOf?` decodes at their first `$`, possibly to a variable
with the prefix `$heap`. -/
def badStampName? (Γ : UnorderedProgram) : Option String :=
  ((Γ.procedures.flatMap fun p =>
    p.requires.map (·.cond) ++ p.ensures.map (·.cond) ++
      (p.body.map fun b => b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap IRCmd.exprs).getD
        []).flatMap fun e => (LocExpr.hfvs e .current Γ.sfReads).map (·.name)).find?
    (!stampName ·)

/-- The variable names of the constraints of `Γ`'s constrained types: their binders and the
free variables of their predicates. -/
def constraintVarNames (Γ : UnorderedProgram) : List String :=
  Γ.constrained.flatMap fun c =>
    (c.binder :: (LocExpr.hfvs c.constraint).filter (· != heapIdent)).map (·.name)

/-- The free variable names of the witnesses of `Γ`'s constrained types, which a `new` and a
`newArray` evaluate as the defaults of fields and elements. -/
def witnessVarNames (Γ : UnorderedProgram) : List String :=
  Γ.constrained.flatMap fun c =>
    (c.witness.map fun w => (HasFvars.getFvars (P := CortexExpression) w).map (·.name)).getD []

/-- The relation's erasure keeps `int`, `$Composite`, `Tag`, `bool`, the erased type of each field,
each erased element type (`elemTys`) and the two nullable reference types, the types of the lowered
heap terms and of the assumptions the pass inserts: erasing them again changes nothing. -/
def erasureStable (Γ : UnorderedProgram) : Bool :=
  decide (eraseMono Γ .int = .int) && decide (eraseMono Γ compositeTy = compositeTy) &&
    decide (eraseMono Γ tagTy = tagTy) && decide (eraseMono Γ .bool = .bool) &&
    Γ.composites.all (fun c => c.fields.all fun d =>
      decide (eraseMono Γ (fieldMonoTy Γ d) = fieldMonoTy Γ d)) &&
    ((elemTys Γ).all fun t => decide (eraseMono Γ t = t)) &&
    [.tcons nullableName [], .tcons nullableName [compositeTy]].all fun t =>
      decide (eraseMono Γ t = t)

/-- No constrained type is named `$Composite`, `Tag` or `int`, among them the types of
`Heap.new`'s object and tag, and no global is named `old h`, which `Heap.new`'s postconditions
read: a call of `Heap.new`
then checks no constraint and passes no global. -/
def heapNewClean (Γ : UnorderedProgram) : Bool :=
  !(Γ.constrained.any fun c =>
      c.name == "$Composite" || c.name == "Tag" || c.name == "int") &&
    !(Γ.globals.any fun g => g.1.name == (Core.CoreIdent.mkOld "h").name)

/-- The variables of the body `b` of `p` assumed safe after a nondeterministic write
(`bodyRefVars`) are bound only at types that erase to the type the list gives them: no parameter of
`p`, no `init` of `b` and no global of `Γ` with one of their names has a type that erases to
something else, as Core's type checker refuses a local declared at two types
(`initTypeConflict?`). A nondeterministic write of such a variable then chooses a value of that
type. -/
def refVarsTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Bool :=
  let rv := bodyRefVars Γ (refParams Γ p) b
  let ok (x : Core.Expression.Ident) (t : Core.Expression.Ty) : Bool :=
    (rv.lookup x.name).all fun m => safeMono? Γ t == some m
  (p.inputs ++ p.outputs ++ Γ.globals).all (fun (x, t) => ok x t) &&
    b.cfg.blocks.all fun (_, blk) => blk.cmds.all fun
      | .cmd (.init x t _ _) => ok x t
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
type that erases to `$Composite`, the type of an exception. -/
def namesTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Bool :=
  ((p.inputs ++ p.outputs) ++ Γ.globals).all (fun (x, t) => declAgrees Γ p b x.name t) &&
  b.cfg.blocks.all (fun (_, blk) => blk.cmds.all fun
    | .cmd (.init x t _ _) => declAgrees Γ p b x.name t
    | _ => true) &&
  b.handlers.all fun h => (declTyOf Γ p b h.binder.name).all (isObjTy Γ)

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
  b.handlers.all fun h => (dt h.binder.name).all (isObjTy Γ)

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
  decide (LExpr.typeCheck [] ((eraseExpr Γ o).annotateFvars (declAnnBy Γ dt)) = some compositeTy)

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

/-- A constrained type whose constraint reads a variable other than its binder and the heap, has
a time binder or calls a state-reading function, the offender of `constraintsClosed`. -/
def openConstraint? (Γ : UnorderedProgram) : Option ConstrainedDecl :=
  Γ.constrained.find? fun c =>
    !(c.constraint.timePure && c.constraint.noCalls (opReads Γ.sfReads) &&
      (LocExpr.hfvs c.constraint .current Γ.sfReads).all
        (fun x => x.name == c.binder.name || x == heapIdent) &&
      (LExpr.freeVars c.constraint).all (·.1.name == c.binder.name))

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

/-- The constraint of each constrained type reads no variable but its binder and the heap, by a
read of a field or the guard of a quantifier over objects, has no time binder and calls no
state-reading function, so that a check of the constraint on a value reads only the variables of
the value and `$heap`, as the lowering of a field write puts such a check into the body, before the
write. -/
def constraintsClosed (Γ : UnorderedProgram) : Bool := (openConstraint? Γ).isNone

/-- Whether the expressions of a command may read the heap: those of an assignment of a variable,
of a declaration and of a check. -/
def readsAllowed : IRCmd → Bool
  | .cmd (.set (.var _) _ _) | .cmd (.init ..) | .cmd (.assert ..) | .cmd (.check ..)
  | .cmd (.assume ..) | .cmd (.cover ..) => true
  | _ => false

/-- Every call of a state-reading function, which reads the heap (`UnorderedProgram.sfReads`), is
in a command whose expressions may read the heap (`readsAllowed`): it is in no other command and
in no condition of a jump, as no read of a field is. -/
def stateCallsPlaced (Γ : UnorderedProgram) : Bool :=
  Γ.procedures.all fun p => p.body.all fun b => b.cfg.blocks.all fun lb =>
    (lb.2.cmds.all fun c => readsAllowed c || c.exprs.all (·.noCalls Γ.sfReads)) &&
    lb.2.transfer.guards.all (·.noCalls Γ.sfReads)

/-- The refusal of a body that fails `refVarsTyped`, `namesTyped` or `callsTyped`: the first
procedure whose body fails one, and the check it fails. -/
def bodyCheckError (Γ : UnorderedProgram) : String :=
  let err := Γ.procedures.findSome? fun p => p.body.bind fun b =>
    if !refVarsTyped Γ p b then
      some s!"'{p.name}': a variable that holds a nullable reference is declared at two \
        erased types"
    else if !namesTyped Γ p b then some s!"'{p.name}': a variable is bound at two types"
    else if !callsTyped Γ p b then some s!"'{p.name}': a call is not well typed"
    else none
  err.getD "a body is not well typed"

/-- The classes of `Γ` erase to `$Composite`, and an output `$thrown` erases to `bool`. -/
def classesRef (Γ : UnorderedProgram) : Bool :=
    Γ.composites.all (fun c => decide (eraseMono Γ (.tcons c.name []) = compositeTy)) &&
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
    s!"the constraint of '{c.name}' reads a variable other than its binder and the heap, or \
      calls a function that reads the state"
  | none, none, none, none =>
    if !classesRef Γ then
      "a class does not erase to `$Composite`, or an output `$thrown` is no `bool`"
    else if let some e := Γ.computationBinderRefusal? then e
    else if !stateCallsPlaced Γ then
      "a function that reads the state is called in a command or a condition that may not read \
        the heap"
    else if !Γ.sfNamesPlain then
      "the name of a function that reads the state has a `.` or a `$`, or is `select` or `update`"
    else "a declaration is refused"

/-- The commands the pass appends to the global initialization: `$heap` gets an arbitrary value,
and then each global without an initial value of a type whose values the pass assumes safe
(`safeMono?`) is assumed safe in it, as the relation's initial stores are (`SafeEntry`), so
the output justifies the free contracts of its procedures. -/
def heapInit (Γ : UnorderedProgram) : List (Cmd CortexExpression) :=
  .init (ident heapVar) (mono heapTy) .nondet .empty :: Γ.globalInit.filterMap fun
    | .init x ty .nondet md =>
      (safeMono? Γ ty).map fun t => .assume "allocated" (entryAllocatedT x t) md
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
            inits.all (fun (_, e) => !(HasFvars.getFvars (P := CortexExpression) e).contains x)
        then none else some (p.name, c)
      | _ => none

/-- The expression `o` names only variables the body `b` of `p` declares and type-checks at
`$Composite` with them at their declared erased types: it is an object. -/
def refTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) (o : Expr) : Bool :=
  (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ o)).all (fun x =>
    (declAnn Γ p b x).isSome) &&
  decide (LExpr.typeCheck [] ((eraseExpr Γ o).annotateFvars (declAnn Γ p b)) = some compositeTy)

/-- The heap command `c` of the body `b` of `p` is over objects: the receiver of a field write or
of a field read `x := o.f` and a thrown value type-check at `$Composite` (`refTyped`), and the
variable a `new` writes is declared at `$Composite`. -/
def heapCmdTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) : IRCmd → Bool
  | .writeField o _ _ _ | .throw o _ | .cmd (.set (.var _) (.det (.read _ (.field o _) _)) _) =>
    refTyped Γ p b o
  | .readElem _ a _ _ _ | .writeElem a _ _ _ _ | .arrayLength _ a _ => refTyped Γ p b a
  | .new x _ _ _ | .newArray x _ _ _ => decide (declAnn Γ p b x = some compositeTy)
  | _ => true

/-- The values a `new x k(inits)` writes, its initializers of the fields of `k`, name no variable
with the prefix `$heap` and do not read `x`, as the lowered writes read them after `$heap` and
`x` are written. -/
def newInitsOff (Γ : UnorderedProgram) : IRCmd → Bool
  | .new x k inits _ => (newFields Γ k).all fun rd => (inits.lookup rd.1).all fun e =>
      (eraseExpr Γ e).freeVars.all fun yt => !pfx.isPrefixOf yt.1.name && decide (yt.1 ≠ x)
  | _ => true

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

/-- The variables a command reads or writes outside a check (`assert`, `check`, `assume`,
`cover`): those its expressions read, and those it updates or declares. -/
def compVars : IRCmd → List Core.Expression.Ident
  | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.assume ..) | .cmd (.cover ..) => []
  | c => c.exprs.flatMap LocExpr.fvs ++ c.updated ++ c.declared

/-- The variables a body reads or writes outside its checks (`compVars`), and those the
conditions of its jumps read. -/
def bodyCompVars (b : Body) : List Core.Expression.Ident :=
  b.cfg.blocks.flatMap fun (_, blk) =>
    blk.cmds.flatMap compVars ++ blk.transfer.guards.flatMap LocExpr.fvs

/-- A variable with the prefix `old ` that a body reads or writes outside its checks
(`bodyCompVars`), or that a state-reading function reads. A check reads such a name at the time
stamps (`Stamps.bind`), any other command in the current store: the pass moves reads of a
computation into the checks it inserts, and assumes facts of the variables a command writes. -/
def oldLocal? (Γ : UnorderedProgram) : Option Core.Expression.Ident :=
  ((Γ.procedures.flatMap fun p => (p.body.map bodyCompVars).getD []) ++
    Γ.stateFunctions.flatMap (·.globals.map (·.1))).find? fun x =>
      Core.CoreIdent.oldStr.isPrefixOf x.name

/-- The refusal message of the first check `Γ` fails among: a variable with the prefix `old `
outside a check (`oldLocal?`); the initializers of its `new`s (`badInit?`); a name read once erased
that is no `stampName` (`badStampName?`); and, for each command of a body, `heapCmdTyped`,
`newInitsOff` and `newCanon`. -/
def inputError? (Γ : UnorderedProgram) : Option String :=
  if let some x := oldLocal? Γ then
    some s!"the variable '{x.name}' has the prefix `old ` and is read or written outside a check, \
      or read by a function that reads the state"
  else if let some (p, c) := badInit? Γ then
    some s!"'{p}': the initializers of a `new {c}` name a field that is no field of '{c}', name \
      one twice, or read the variable the `new` writes"
  else if let some n := badStampName? Γ then
    some s!"a contract or a command reads '{n}' once erased, a name of a time stamp that the \
      pass reserves"
  else Γ.procedures.findSome? fun p => p.body.bind fun b =>
    (b.cfg.blocks.flatMap fun (_, blk) => blk.cmds).findSome? fun c =>
      if !heapCmdTyped Γ p b c then
        some s!"'{p.name}': the receiver of a field access, the target of a `new` or a thrown \
          value is not of a type that erases to `$Composite`"
      else if !newInitsOff Γ c then
        some s!"'{p.name}': a value a `new` writes reads a variable with the prefix `$heap` or \
          the variable the `new` writes"
      else if !newCanon Γ c then
        some s!"'{p.name}': the initializers of a `new` are not in the order of the fields of \
          its class, or name a field whose name has a `.`"
      else none

/-- `heapCmdTyped` with the declared types `dt`. -/
def heapCmdTypedBy (Γ : UnorderedProgram) (dt : String → Option LTy) : IRCmd → Bool
  | .writeField o _ _ _ | .throw o _ | .cmd (.set (.var _) (.det (.read _ (.field o _) _)) _) =>
    refTypedBy Γ dt o
  | .readElem _ a _ _ _ | .writeElem a _ _ _ _ | .arrayLength _ a _ => refTypedBy Γ dt a
  | .new x _ _ _ | .newArray x _ _ _ => decide (declAnnBy Γ dt x = some compositeTy)
  | _ => true

/-- `inputError?` with each body's declared types read from `declTyMap`, built once for the
body. -/
def inputErrorFast (Γ : UnorderedProgram) : Option String :=
  if let some x := oldLocal? Γ then
    some s!"the variable '{x.name}' has the prefix `old ` and is read or written outside a check, \
      or read by a function that reads the state"
  else if let some (p, c) := badInit? Γ then
    some s!"'{p}': the initializers of a `new {c}` name a field that is no field of '{c}', name \
      one twice, or read the variable the `new` writes"
  else if let some n := badStampName? Γ then
    some s!"a contract or a command reads '{n}' once erased, a name of a time stamp that the \
      pass reserves"
  else Γ.procedures.findSome? fun p => p.body.bind fun b =>
    let m := declTyMap Γ p b
    (b.cfg.blocks.flatMap fun (_, blk) => blk.cmds).findSome? fun c =>
      if !heapCmdTypedBy Γ (fun n => m[n]?) c then
        some s!"'{p.name}': the receiver of a field access, the target of a `new` or a thrown \
          value is not of a type that erases to `$Composite`"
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
  if let some n := (names ++ Γ.procedures.flatMap procVarNames ++ constraintVarNames Γ ++
      Γ.stateFunctions.flatMap (·.globals.map (·.1.name))).find? reservedName then
    throw s!"the program uses '{n}', a name reserved for the heap"
  if !erasureStable Γ then
    throw "the erasure of the type of a field, of `$Composite`, of `Tag` or of `bool` is \
      not stable"
  if !heapNewClean Γ then
    throw "a constrained type `$Composite`, `Tag` or `int`, or a global `old h`, clashes with \
      `Heap.new`"
  if !(Γ.procedures.all fun p => p.body.all fun b =>
      refVarsTyped Γ p b && namesTyped Γ p b && callsTyped Γ p b) then
    throw (bodyCheckError Γ)
  if !(paramsOldClean Γ && paramsDistinct Γ && fieldsDotFree Γ && constraintsClosed Γ &&
      classesRef Γ && Γ.computationBinderRefusal?.isNone && stateCallsPlaced Γ &&
      Γ.sfNamesPlain) then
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

/-- The explicit heap read of the field `f` of the object `o`, in a program that declares the
field: the term that the relation's erasure gives the read of a location. -/
def readExplicit (Γ : UnorderedProgram) (f : FieldRef) (o : Expr) : Option Expr := do
  let d ← Γ.findField? f
  let oc ← o.toCore?
  pure (LocExpr.ofCore (readT (fieldMonoTy Γ d) (.read Core.coreLoc heapIdent none) oc
    (fieldConst f (fieldMonoTy Γ d))))

/-- The binder type and the guard of the body of a quantifier whose guard reads the heap, the
term that the relation's erasure gives the quantifier: for a binder with tags (`binderTags`), the
type `$Composite` and the bound object allocated in `$heap` with one of the tags of `ty`
(`guardObj`); for a constrained type over a class, the type `$Composite` and the range of `ty`
(`quantRange`, `guardRange`): the allocated objects of the class that satisfy the constraints in
`$heap`; for another constrained type whose range reads the heap (`rangeReadsHeap`), its erased
type and its range. The guard reads `$heap`, so a later `LowerOld` reads it at the stamp of the
quantifier, and the binder no longer has a constrained type, which `LowerCTE` would guard by a
constraint read at the current heap. -/
def quantGuard (Γ : UnorderedProgram) (ty : Option LMonoTy) : Option (Option LMonoTy ×
    (Lambda.QuantifierKind → Core.ExpressionMetadata → LocExpr → LocExpr)) :=
  match binderTags Γ ty with
  | some ns => some (some compositeTy, fun k m body =>
    guardQ k (boolOpT "Bool.And" (allocatedT (.read Core.coreLoc (.var heapIdent) none) (.bvar m 0))
      (tagInT (.bvar m 0) ns)) body)
  | none =>
    if isObjBinder Γ ty then
      (quantRange Γ ty .current).map fun g =>
        (some compositeTy, fun k _ body => guardQ k (LocExpr.ofCore g) body)
    else if rangeReadsHeap Γ ty && !nullBinder ty then
      (quantRange Γ ty .current).map fun g =>
        (ty.map (eraseMono Γ), fun k _ body => guardQ k (LocExpr.ofCore g) body)
    else none

/-- Whether the tags `binderTags Γ ty` are the whole type test of the binder type `ty`: no array
type is below the class `ty`, and arrays are not covariant when `ty` is an array type. -/
def binderTestExact (Γ : UnorderedProgram) : Option LMonoTy → Bool
  | some (.tcons "Array" [_]) => !Γ.covariantArrays
  | some (.tcons c []) => !Γ.arrayParents.any (Γ.isSubtype · c)
  | _ => true

mutual
/-- The binder type of a quantifier of `e` over objects whose type test is not its tags
(`binderTags`, `binderTestExact`) and that has no range either (`quantRange`), as a constrained
type over a class whose constraints read no heap has. -/
def LocExpr.untaggedBinder? (Γ : UnorderedProgram) : LocExpr → Option LMonoTy
  | .quant _ _ _ ty tr e =>
    (if isObjBinder Γ ty && ((binderTags Γ ty).isNone && (quantRange Γ ty .current).isNone ||
        (binderTags Γ ty).isSome && !binderTestExact Γ ty) then ty
      else none) <|>
      LocExpr.untaggedBinder? Γ tr <|> LocExpr.untaggedBinder? Γ e
  | .read _ l _ => Location.untaggedBinder? Γ l
  | .abs _ _ _ e => LocExpr.untaggedBinder? Γ e
  | .app _ f e => LocExpr.untaggedBinder? Γ f <|> LocExpr.untaggedBinder? Γ e
  | .ite _ c t e =>
    LocExpr.untaggedBinder? Γ c <|> LocExpr.untaggedBinder? Γ t <|> LocExpr.untaggedBinder? Γ e
  | .eq _ a b => LocExpr.untaggedBinder? Γ a <|> LocExpr.untaggedBinder? Γ b
  | _ => none
/-- `LocExpr.untaggedBinder?` of the expressions of a location. -/
def Location.untaggedBinder? (Γ : UnorderedProgram) : Location → Option LMonoTy
  | .var _ => none
  | .field r _ => LocExpr.untaggedBinder? Γ r
  | .elem a i => LocExpr.untaggedBinder? Γ a <|> LocExpr.untaggedBinder? Γ i
  | .stateAt e _ => LocExpr.untaggedBinder? Γ e
end

/-- The refusal of a quantifier over objects whose binder type has no tags (`binderTags`), or
whose type test admits objects whose tags it does not list (`binderTestExact`: arrays below a
class, covariant arrays): its guard to the allocated objects of the type would be missing or
too narrow. -/
def untaggedBinderError? (Γ : UnorderedProgram) : Option String :=
  (Γ.exprs.findSome? (LocExpr.untaggedBinder? Γ)).map fun ty =>
    s!"a quantifier over objects of the type {Std.format ty}, whose type test is not a list of \
      tags (no declared class, arrays below the class, or covariant arrays), is not lowered"

/-- The term reads the heap variable `$heap`. -/
def readsHeap (e : Core.CoreExpr) : Bool :=
  (LExpr.freeVars e).any (·.1.name == heapVar)

/-- The functions of `fs` that read the heap: those whose body, axioms, preconditions or measure
read `$heap` (`readsHeap`), and those that call one of them, to a depth of `fuel`. -/
def heapFunctions (fs : List (LFunc Core.CoreLParams)) : Nat → List String
  | 0 => []
  | fuel + 1 =>
    let prev := heapFunctions fs fuel
    (fs.filter fun f =>
      prev.contains f.name.name ||
        (f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr) ++ f.measure.toList).any fun e =>
          readsHeap e || (LExpr.getOps e).any (prev.contains ·.name)).map (·.name.name)

/-- `e` with each operator `g` of `names` applied to `$heap` first: `g(a, …)` becomes
`g($heap, a, …)`. -/
def passHeap (names : List String) (e : Expr) : Expr :=
  mapExpr (fun
    | .op m g ty =>
      if names.contains g.name then
        some (.app m (.op m g (ty.map (.arrow heapTy))) (.read m (.var heapIdent) none))
      else none
    | _ => none) e

/-- The functions of `Γ` with the quantifiers of their bodies guarded (`quantGuard`). -/
def guardedFns (Γ : UnorderedProgram) : List (LFunc Core.CoreLParams) :=
  Γ.functions.map (mapFunctionExprs (viaLoc (LocExpr.lowerReads (readExplicit Γ) (quantGuard Γ))))

/-- The functions of `Γ` that read the heap once their quantifiers are guarded
(`heapFunctions`). -/
def heapFnNames (Γ : UnorderedProgram) : List String :=
  let fs := guardedFns Γ
  heapFunctions fs (fs.length + 1)

/-- The functions of `Γ` with their quantifiers guarded, each call of a function of `names`
passed the heap (`passHeap`), and each function of `names` taking `$heap` as its first input. -/
def heapFnsWith (Γ : UnorderedProgram) (names : List String) : List (LFunc Core.CoreLParams) :=
  if names.isEmpty then guardedFns Γ else
  (guardedFns Γ).map fun f =>
    let f := mapFunctionExprs (viaLoc (passHeap names)) f
    if names.contains f.name.name then { f with inputs := (⟨heapVar, ()⟩, heapTy) :: f.inputs } else f

/-- `heapFnsWith` at the functions of `Γ` that read the heap (`heapFnNames`). -/
def heapFns (Γ : UnorderedProgram) : List (LFunc Core.CoreLParams) :=
  heapFnsWith Γ (heapFnNames Γ)

/-- The rewrite of an expression of `Γ` that `lowerReads` makes, with `names` the functions that
read the heap: the explicit reads of the fields and the guards of the quantifiers, then the heap
passed to each call of a function of `names`. The names are an argument so that a caller computes
them once for all the expressions it rewrites. -/
@[expose] def readsMapWith (Γ : UnorderedProgram) (names : List String) : Expr → Expr :=
  let g := LocExpr.lowerReads (readExplicit Γ) (quantGuard Γ)
  if names.isEmpty then g else passHeap names ∘ g

/-- `readsMapWith` at the functions of `Γ` that read the heap (`heapFnNames`). -/
@[expose] def readsMap (Γ : UnorderedProgram) : Expr → Expr :=
  readsMapWith Γ (heapFnNames Γ)

/-- The program with each read of a field in an expression replaced by its explicit heap read,
and each quantifier over objects ranging over the allocated objects of its type (`quantGuard`).
A quantifier in a function body is guarded too: a function that then reads the heap
(`heapFunctions`) takes `$heap` as its first input, and each of its calls passes the heap
(`passHeap`). The constraints stay as they are: the relation reads a field in a constraint in the
heap at the check, and the route to Core makes those reads explicit
(`Cortex.constraintReadsPass`). -/
def lowerReads (Γ : UnorderedProgram) : UnorderedProgram :=
  let names := heapFnNames Γ
  { Γ.mapExprs (readsMapWith Γ names) with
    functions := heapFnsWith Γ names, constrained := Γ.constrained }

mutual
/-- `e` with each read of an element at the type `t` replaced by its explicit read in `$heap`
(`elemAtT`), the term that the erasure gives it. -/
@[expose] def LocExpr.lowerElems (Γ : UnorderedProgram) : LocExpr → LocExpr
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m l ty => Location.lowerElems Γ m ty l
  | .abs m n ty e => .abs m n ty (LocExpr.lowerElems Γ e)
  | .quant m k n ty tr e => .quant m k n ty (LocExpr.lowerElems Γ tr) (LocExpr.lowerElems Γ e)
  | .app m f e => .app m (LocExpr.lowerElems Γ f) (LocExpr.lowerElems Γ e)
  | .ite m c t e =>
    .ite m (LocExpr.lowerElems Γ c) (LocExpr.lowerElems Γ t) (LocExpr.lowerElems Γ e)
  | .eq m a b => .eq m (LocExpr.lowerElems Γ a) (LocExpr.lowerElems Γ b)
/-- `LocExpr.lowerElems` of the read of the location `l` with the metadata `m` and the annotation
`ty`. A read of an element without an annotation is kept. -/
@[expose] def Location.lowerElems (Γ : UnorderedProgram) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) : Location → LocExpr
  | .var x => .read m (.var x) ty
  | .field r f => .read m (.field (LocExpr.lowerElems Γ r) f) ty
  | .elem a i => match ty with
    | some t => Sem.elemAtT (eraseMono Γ t) (.read Core.coreLoc (.var heapIdent) none)
        (LocExpr.lowerElems Γ a) (LocExpr.lowerElems Γ i)
    | none => .read m (.elem (LocExpr.lowerElems Γ a) (LocExpr.lowerElems Γ i)) ty
  | .stateAt e t => .read m (.stateAt (LocExpr.lowerElems Γ e) t) ty
end

mutual
/-- `e` with each call of a state-reading function `f` of `Γ` replaced by the call of its Core
function `f$heap` on the heap and on the globals `f` reads (`StateFunc.callT`), read at the
current stamp. Under a time binder `e@t`, these reads are reads at `t`, so a call under `old`
calls `f$heap` on `old $heap`: the rewrite goes under time binders too. -/
@[expose] def LocExpr.lowerSFCalls (Γ : UnorderedProgram) : LocExpr → LocExpr
  | .const m c => .const m c
  | .op m o ty => match Γ.findStateFunc? o.name with
    | some f => LocExpr.ofCore (f.callT Γ .current)
    | none => .op m o ty
  | .bvar m i => .bvar m i
  | .read m l ty => .read m (Location.lowerSFCalls Γ l) ty
  | .abs m n ty e => .abs m n ty (LocExpr.lowerSFCalls Γ e)
  | .quant m k n ty tr e =>
    .quant m k n ty (LocExpr.lowerSFCalls Γ tr) (LocExpr.lowerSFCalls Γ e)
  | .app m f e => .app m (LocExpr.lowerSFCalls Γ f) (LocExpr.lowerSFCalls Γ e)
  | .ite m c t e =>
    .ite m (LocExpr.lowerSFCalls Γ c) (LocExpr.lowerSFCalls Γ t) (LocExpr.lowerSFCalls Γ e)
  | .eq m a b => .eq m (LocExpr.lowerSFCalls Γ a) (LocExpr.lowerSFCalls Γ b)
/-- `LocExpr.lowerSFCalls` on the expressions of a location, the expression of a time binder
included. -/
@[expose] def Location.lowerSFCalls (Γ : UnorderedProgram) : Location → Location
  | .var x => .var x
  | .field r f => .field (LocExpr.lowerSFCalls Γ r) f
  | .elem a i => .elem (LocExpr.lowerSFCalls Γ a) (LocExpr.lowerSFCalls Γ i)
  | .stateAt e t => .stateAt (LocExpr.lowerSFCalls Γ e) t
end

/-- The program with each call of a state-reading function `f` replaced by its erasure, the call
of the Core function `f$heap` on the heap and on the globals `f` reads (`LocExpr.lowerSFCalls`),
and with `f$heap` (`StateFunc.toFunc`) among its functions: no state-reading function remains. -/
def lowerStateFuncs (Γ : UnorderedProgram) : UnorderedProgram :=
  { Γ.mapExprs (LocExpr.lowerSFCalls Γ) with
    functions := Γ.functions ++ Γ.stateFunctions.map (·.toFunc Γ), stateFunctions := [] }

/-- The calls of the state-reading functions of `Γ` rewritten into the calls of their Core
functions, as `lowerStateFuncs` rewrites them. -/
@[expose] def sfCallMap (Γ : UnorderedProgram) : Expr → Expr := LocExpr.lowerSFCalls Γ

/-- The rewrite of the expressions of the output `Γ'` of `run` that `pass` makes: the explicit
reads of the fields, then those of the elements, then the calls of the Core functions of the
state-reading functions. -/
@[expose] def passMap (Γ' : UnorderedProgram) : Expr → Expr :=
  sfCallMap ((lowerReads Γ').mapExprs (LocExpr.lowerElems Γ')) ∘ LocExpr.lowerElems Γ' ∘
    readsMap Γ'

/-- Every entry frame of a procedure of `Γ` that `run` lowers runs, in the output `Γo` of `pass`,
as in the output `Γ'` of `run` (`frameAgrees`), its expressions rewritten by `passMap`. The body of
such a frame is the body of the procedure lowered with the reference inputs and parameters of the
procedure, or with none, for a frame whose inputs are not the procedure's (`lowerFrame`); the
check reads a frame only through its body and the name of its procedure. The variables that the
rewrite may read where the frame does not are the heap variable and the globals that the
state-reading functions read. The program whose state-reading functions `passMap Γ'` reads is
computed once, before the frames, rather than at each expression the rewrite maps. -/
def entryFramesAgree (Γ Γ' Γo : UnorderedProgram) : Bool :=
  let extra := heapIdent :: Γ'.stateFunctions.flatMap (·.globals.map (·.1))
  let Γr := (lowerReads Γ').mapExprs (LocExpr.lowerElems Γ')
  let rm := readsMapWith Γ' (heapFnNames Γ')
  let pm : Expr → Expr := fun e => LocExpr.lowerSFCalls Γr (LocExpr.lowerElems Γ' (rm e))
  let c' := (Program.unordered Γ').ctx
  let co := (Program.unordered Γo).ctx
  Γ.procedures.all fun p => p.body.all fun b =>
    [(refInputs Γ p, refParams Γ p), ([], [])].all fun (ri, rp) =>
      match lowerBody Γ ri rp b with
      | .ok b' =>
        let fr : Frame :=
          { body := b', throws := none, inputs := [], outputs := [], proc := p.name }
        frameAgrees c' co extra fr
          { fr with body := mapBody (fun c => [mapCmdExprs pm id c]) pm b' }
      | .error _ => true

def pass : Pass := Pass.onUnordered "HeapExplicit" fun Γ => do
  let Γ' ← run Γ
  if let some e := untaggedBinderError? Γ' then throw e
  let Γo := lowerStateFuncs ((lowerReads Γ').mapExprs (LocExpr.lowerElems Γ'))
  if !ctxAgrees (Program.unordered Γ').ctx (Program.unordered Γo).ctx then
    throw "the explicit heap reads do not erase as the reads they replace"
  if !entryFramesAgree Γ Γ' Γo then
    throw "the explicit heap reads of an entry frame do not erase as the reads they replace"
  if !heapFnTysStable (Program.unordered Γ').ctx then
    throw "the type of the Core function of a state-reading function does not erase to itself"
  return Γo

/-- The program with the initialization of `$heap` first in its global initialization, before
the checks of the class constraints of the globals read it. The composites stay, for the relation;
the translation to Core skips them. -/
def heapInitFirst : Pass := Pass.onUnordered "HeapInitFirst" fun Γ =>
  let (heapInits, rest) := Γ.globalInit.partition fun
    | .init x _ _ _ => x.name == heapVar
    | _ => false
  .ok { Γ with globalInit := heapInits ++ rest }

/-- `t` with each array type replaced by `$Composite`. -/
partial def arrayToRef : LMonoTy → LMonoTy
  | .tcons "Array" [_] => compositeTy
  | .tcons n args => .tcons n (args.map arrayToRef)
  | t => t

/-- The program without its array types: after the heap is explicit, the later passes read the
arrays only through `Array$elems$…` and `Array$length`. Every array type becomes `$Composite`
(`arrayToRef`), and `Heap.arrayTypes`, which only mentions them (`arrayTypesProc`), goes, so no
constrained type stays declared for an element type (`LowerCTE.runTests`). -/
def dropArrayTypes : Pass := Pass.onUnordered "DropArrayTypes" fun Γ =>
  .ok ({ Γ with procedures := Γ.procedures.filter (·.name != arrayTypesName) }.mapMonoTys
    arrayToRef)

end

end Cortex.HeapExplicit
