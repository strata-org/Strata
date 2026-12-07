/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module
public import Strata.Languages.Cortex.LowerExceptions
public import Strata.Languages.Cortex.LowerDynamic
public import Strata.DL.Imperative.StmtSemantics
public import Strata.DL.Imperative.CFGSemantics
public import Strata.DL.Imperative.StmtCFGCallSemantics

/-! # Relational semantics of Cortex

An event-trace small-step relation over Cortex configurations. It covers the base commands,
the object commands, calls and virtual calls, `throw`, exception tables and the `raised`
outcome. It has no step for the array commands or the `opaque` command. A call or a virtual
call of an abstract procedure, one without a body or with an opaque body
(`Procedure.isAbstract`), is read by the procedure's contract (`CallProc.abstract`).

Values are Core's semantic values (`Lambda.SemValue`) and expressions evaluate by
`Core.Expression.eval` under the factory of the environment. Evaluation types an expression by
its annotations, so an operator without a type annotation has no value, nor has any expression
that contains one. The wire format builds every operator without an annotation, and the Laurel
translation builds some without one, such as calls of functions that are not built-in
operators: the relation has no run of such a program past the first command or jump that
evaluates such an expression. Annotating the operators on the
Cortex route is a follow-up.

- **References.** A reference is a value of the datatype `Ref = Null | Obj (id : int)
  (tag : Tag)`, and `Tag` has one constant `C$Tag` per composite `C`, all distinct. Both are
  declared by the factory. The relation reads every composite type and every `$Any…` type
  as `Ref` (`eraseExpr`, `eraseCmd`), so a variable of any composite type holds any
  reference. A reference's class is its tag (`semDynType`); type tests and dispatch read
  the value, not the heap.
- **The heap** is a value of the heap API's sort `Heap`, and every heap command is the API
  operation that the factory interprets (`apiEval`): `Heap.read`, `Heap.write`,
  `Heap.allocated`, `Ref.tag`, `Heap.grows`, `Heap.onlyModifies`. Allocation (`NewObj`)
  picks any reference that the API's `Heap.new` postconditions allow. A run starts from the
  heap that the initial store binds to the reserved name `$entryHeap` (`entryHeap`), any heap
  whose allocated objects have the tag of a class (`WellTagged`).
- **Exceptions.** A command that throws records the exception in the state (`CState.exn`).
  An exception that no handler catches ends a procedure with `throws` in `raised`; in a
  procedure without `throws` it emits the failing assertion and the assumption of `false` that
  `LowerExceptions` emits (`uncaughtEvents`) and the procedure returns normally.
- **Constrained types.** A constrained type reads as its base type (`eraseMono`), and its
  constraint is checked where `LowerCTE` checks it: a block runs each command with the
  checks `checkedCmd` puts around it, a call assumes the constraints of the callee's inputs
  at entry (`entryChecks`), and a normal return asserts those of its outputs (`exitChecks`).
- **Calls** of a procedure that is not abstract run the callee's body to its end
  (`RunBody`), copying the globals in and out, and emit the callee's preconditions before its
  body's events. The callee's entry store
  holds the arguments at the inputs and, at the outputs that are not inputs, the values the
  call's targets hold, as Core's `InitCallFrame` (`CallFrame`); an output that is also an input
  holds the argument. A call writes each result to its target only if the result has the type of
  the value the target holds, as an assignment does (`valueOfStoredTy`). A normal return
  emits the callee's postconditions, which read the outputs and globals at return,
  the inputs that are not outputs at entry, and `old x` at entry for a global or an input
  and output `x`.

## Key definitions

- `Program.ctx`: the part of a program the relation reads.
- `eraseExpr`, `eraseCmd`, `ceval`: constrained types erased to their base types and
  reference types to `Ref`, and evaluation.
- `checkedCmd`, `entryChecks`, `exitChecks`: the checks of the constraints of constrained
  types.
- `apiEval`, `RefTagModel`, `HeapApiModel`: the heap API's operations under the factory,
  and the laws a lawful model of references and of the heap API satisfies.
- `SafeRef`, `StoreSafe`, `HeapClosed`: a value whose references, nested ones in datatype and
  dynamic values included (`ConstrOf`), are `Null` or allocated, a store of such values, and a
  heap whose fields hold only such values.
- `SafeValues`: every ground type has a value that is safe in every heap.
- `WellTagged`, `entryHeapVar`, `entryHeap`: the invariant of a run's heaps, and the heap a
  run starts from.
- `CState`, `Fr`, `CConfig`: states, frames and
  configurations; `semDynType`, the class of a reference.
- `NewObj`, `CallFrame`, `chosenOutputs`, `GlobalsBack`: allocation, call entry and call
  exit.
- `StepCortex`: the step relation, parametric in the command relation.
- `ProcConfig`, `StepProc`: the execution of a procedure, its body's steps followed by the
  assertions of its postconditions after a normal return.
- `EvalIRCmd`, `CallProc`, `RunBody`: the mutually inductive command, call and body
  relations.
-/

namespace Cortex.Sem

open Imperative Lambda

public section

/-- A store of Core semantic values. -/
abbrev Store := SemanticStore Core.Expression

/-- A Core factory with its model. -/
abbrev Fac := Core.Expression.Factory

/-! ## Helpers on commands, calls and postconditions -/

/-- The metadata of a command. -/
@[expose] def IRCmd.md : IRCmd → MD
  | .cmd (.init _ _ _ md) | .cmd (.set _ _ md) | .cmd (.assert _ _ md) | .cmd (.assume _ _ md)
  | .cmd (.cover _ _ md) => md
  | .cast _ _ _ _ md | .new _ _ md | .readField _ _ _ md | .writeField _ _ _ md
  | .instanceOf _ _ _ md | .call _ _ _ md | .virtualCall _ _ _ _ md | .throw _ md => md
  | .newArray _ _ _ md | .readElem _ _ _ _ md | .writeElem _ _ _ _ md | .arrayLength _ _ md
  | .instanceOfComponent _ _ _ md => md
  | .opaque _ _ _ _ md => md

/-- The check of precondition `pre` at a call at `callMd`: located at the call, with the
precondition's property summary. -/
@[expose] def preconditionMd (callMd : MD) (pre : Precondition) : MD :=
  match pre.md.getPropertySummary with
  | some s => callMd.pushElem Imperative.MetaData.propertySummary (.msg s)
  | none => callMd

/-- The fields of an object of type `ty`: those of every composite that `ty` is a subtype of. -/
@[expose] def objectFieldRefs (prog : UnorderedProgram) (ty : LMonoTy) : List FieldRef :=
  prog.composites.flatMap fun c =>
    if prog.isSubtypeTy ty (tcon c.name) then c.fields.map fun fd => ⟨c.name, fd.name⟩ else []

/-- The entry values a postcondition reads, from the entry store `σ₀` of a procedure with
inputs `ins` and outputs `outs`: `Core.CoreIdent.mkOld x` is `x`'s entry value for every
global and every input `x` that is also an output, and an input that is not an output has
its entry value. Every other variable is undefined, so a postcondition reads it at
return. -/
@[expose] def entryOld (prog : UnorderedProgram) (ins outs : List Core.Expression.Ident)
    (σ₀ : Store) : Store :=
  fun x =>
    match (prog.globals.map Prod.fst ++ ins.filter (· ∈ outs)).find?
        (Core.CoreIdent.mkOld ·.name == x) with
    | some g => σ₀ g
    | none => if x ∈ ins ∧ x ∉ outs then σ₀ x else none

/-- The store a postcondition reads: the entry values `old`, and `σ` elsewhere. -/
@[expose] def postStore (old σ : Store) : Store := fun x => (old x).or (σ x)

/-! ## Program context -/

/-- The procedures an ordered program declares, in order. -/
@[expose] def _root_.Cortex.OrderedProgram.procedures (q : OrderedProgram) : List Procedure :=
  q.decls.filterMap fun
    | .procedure p => some p
    | _ => none

/-- The part of a program the relation reads: its composites, constrained types, globals
and procedures. An ordered program has no composites, no constrained types and no globals. -/
@[expose] def _root_.Cortex.Program.ctx : Program → UnorderedProgram
  | .unordered p =>
    { composites := p.composites, constrained := p.constrained, globals := p.globals,
      procedures := p.procedures }
  | .ordered q => { composites := [], procedures := q.procedures }

/-- A procedure of a program by name: the first one with that name. -/
@[expose] def _root_.Cortex.Program.findProcedure? (prog : Program) (n : ProcName) :
    Option Procedure :=
  prog.ctx.findProcedure? n

/-- The names of a program's globals. -/
@[expose] def globalNames (Γ : UnorderedProgram) : List Core.Expression.Ident :=
  Γ.globals.map Prod.fst

/-! ## Reference types -/

/-- The API's sort of references. -/
@[expose] def refTy : LMonoTy := .tcons "Ref" []

/-- A type name read as `Ref`: a composite of `Γ`, or a `$Any…` name. -/
@[expose] def isRefName (Γ : UnorderedProgram) (n : String) : Bool :=
  n.startsWith "$Any" || (Γ.findComposite? n).isSome

mutual
/-- `t` with every composite and `$Any…` type read as `Ref`. -/
@[expose] def eraseRefs (Γ : UnorderedProgram) : LMonoTy → LMonoTy
  | .tcons n args =>
    if args.isEmpty && isRefName Γ n then refTy else .tcons n (eraseRefsList Γ args)
  | t => t

/-- `eraseRefs` on each type of a list. -/
@[expose] def eraseRefsList (Γ : UnorderedProgram) : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => eraseRefs Γ t :: eraseRefsList Γ ts
end

/-- The base type of the constrained type `n` among `cs`, as `Cortex.baseOf` computes it:
the base of `n`'s base when that is itself a constrained type, to a depth of `fuel`. -/
@[expose] def constrainedBase (cs : List ConstrainedDecl) (n : String) : Nat → Option LMonoTy
  | 0 => none
  | fuel + 1 =>
    match cs.find? (·.name == n) with
    | none => none
    | some c =>
      match c.base with
      | .forAll _ (.tcons b []) => (constrainedBase cs b fuel).orElse fun _ => some (.tcons b [])
      | .forAll _ t => some t

mutual
/-- The type of the values of type `t`, as `Cortex.valueTy` computes it: each constrained
type of `cs` read as its base type, except inside the element type of an array type, which
identifies the array type. -/
@[expose] def constrainedValueTy (cs : List ConstrainedDecl) : LMonoTy → LMonoTy
  | t@(.tcons n []) => (constrainedBase cs n 32).getD t
  | t@(.tcons n args) =>
    if (arrayElem? t).isSome then t else .tcons n (constrainedValueTyList cs args)
  | t => t

/-- `constrainedValueTy` on each type of a list. -/
@[expose] def constrainedValueTyList (cs : List ConstrainedDecl) : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => constrainedValueTy cs t :: constrainedValueTyList cs ts
end

/-- `t` with every constrained type of `Γ` read as its base type, as `LowerCTE` replaces it
(`constrainedValueTy`), and then every composite and `$Any…` type read as `Ref`. -/
@[expose] def eraseMono (Γ : UnorderedProgram) (t : LMonoTy) : LMonoTy :=
  eraseRefs Γ (constrainedValueTy Γ.constrained t)

/-- `eraseMono` on a type scheme. -/
@[expose] def eraseTy (Γ : UnorderedProgram) : LTy → LTy
  | .forAll vs t => .forAll vs (eraseMono Γ t)

/-- `e` with every type annotation erased by `eraseMono`. -/
@[expose] def eraseExpr (Γ : UnorderedProgram) (e : Expr) : Expr :=
  LExpr.replaceUserProvidedType e (eraseMono Γ)

/-- A base command with its types and expressions erased. -/
@[expose] def eraseCmd (Γ : UnorderedProgram) (c : Cmd Core.Expression) : Cmd Core.Expression :=
  mapBaseCmd (eraseExpr Γ) (eraseTy Γ) c

/-- Evaluation of a Cortex expression: its erasure, evaluated by `Core.Expression.eval`. -/
@[expose] def ceval (Γ : UnorderedProgram) (f : Fac) (σ : Store) (e : Expr) : Option SemValue :=
  Core.Expression.eval f σ (eraseExpr Γ e)

/-! ## The heap API in the factory

The API's operations as annotated Core terms over the free variables `$h`, `$h'`, `$o`,
`$w`, `$t`, `$L`, `$M`, evaluated in a store that binds those variables (`apiEval`). -/

/-- The API's sort of heaps. -/
@[expose] def heapTy : LMonoTy := .tcons "Heap" []
/-- The API's sort of tags. -/
@[expose] def tagTy : LMonoTy := .tcons "Tag" []
/-- The API's sort of fields of type `t`. -/
@[expose] def fieldTy (t : LMonoTy) : LMonoTy := .tcons "Field" [t]
/-- The API's sort of field identities. -/
@[expose] def fieldIdTy : LMonoTy := .tcons "FieldId" []
/-- The API's sort of location sets. -/
@[expose] def locsTy : LMonoTy := .tcons "Locs" []

/-- The operator `n` at the monomorphic type of a function from `args` to `res`. -/
@[expose] def apiCall (n : String) (args : List LMonoTy) (res : LMonoTy) (es : List Expr) : Expr :=
  mkApp (.op Core.coreLoc ⟨n, ()⟩ (some (args.foldr LMonoTy.arrow res))) es

/-- The variable `n` of an API term. -/
@[expose] def apiVar (n : String) : Expr := mkFvar n

/-- The store binding the variables of an API term. -/
@[expose] def bindStore (bs : List (String × SemValue)) : Store := fun x => bs.lookup x.name

/-- The value of the API term `e` under `f`, its variables bound by `bs`. -/
@[expose] def apiEval (f : Fac) (bs : List (String × SemValue)) (e : Expr) : Option SemValue :=
  Core.Expression.eval f (bindStore bs) e

/-- The API term `e` evaluates to `true`. -/
@[expose] def apiHolds (f : Fac) (bs : List (String × SemValue)) (e : Expr) : Prop :=
  apiEval f bs e = some (HasBool.ttVal (P := Core.Expression) f)

/-- The API term `e` evaluates to `false`. -/
@[expose] def apiFails (f : Fac) (bs : List (String × SemValue)) (e : Expr) : Prop :=
  apiEval f bs e = some (HasBool.ffVal (P := Core.Expression) f)

/-- `v` is a value of the monomorphic type `t`. -/
@[expose] def IsOfTy (f : Fac) (v : SemValue) (t : LMonoTy) : Prop :=
  HasVal.valueOfTy (P := Core.Expression) f v (.forAll [] t)

/-- The type names of the heap API. -/
@[expose] def heapApiTypeNames : List String := ["Ref", "Tag", "Heap", "Field", "FieldId", "Locs"]

/-- The function and procedure names of the heap API. -/
@[expose] def heapApiFuncNames : List String :=
  ["Null", "Ref.tag", "Field.id", "Heap.read", "Heap.write", "Heap.allocated", "Heap.closed",
   "Heap.grows", "Heap.onlyModifies", "Locs.mem", "Locs.none", "Locs.at", "Locs.object", "Heap.new"]

/-- The name `C.f` of the field constant of the field `r`. -/
@[expose] def fieldConstName (r : FieldRef) : String := s!"{r.owner}.{r.field}"

/-- The field constant `C.f` of the field `r`, of sort `Field t`. -/
@[expose] def fieldConst (r : FieldRef) (t : LMonoTy) : Expr :=
  .op Core.coreLoc ⟨fieldConstName r, ()⟩ (some (fieldTy t))

/-- The tag constant `C$Tag` of the composite `C`. -/
@[expose] def tagConst (c : TypeName) : Expr := .op Core.coreLoc ⟨s!"{c}$Tag", ()⟩ (some tagTy)

/-- The null reference `Null`. -/
@[expose] def nullRef : Expr := .op Core.coreLoc ⟨"Null", ()⟩ (some refTy)

/-- `Heap.read(h, o, f)` at field type `t`. -/
@[expose] def readT (t : LMonoTy) (h o fld : Expr) : Expr :=
  apiCall "Heap.read" [heapTy, refTy, fieldTy t] t [h, o, fld]

/-- `Heap.write(h, o, f, v)` at field type `t`. -/
@[expose] def writeT (t : LMonoTy) (h o fld v : Expr) : Expr :=
  apiCall "Heap.write" [heapTy, refTy, fieldTy t, t] heapTy [h, o, fld, v]

/-- `Heap.allocated(h, o)`. -/
@[expose] def allocatedT (h o : Expr) : Expr :=
  apiCall "Heap.allocated" [heapTy, refTy] .bool [h, o]

/-- `Ref.tag(o)`. -/
@[expose] def tagOfT (o : Expr) : Expr := apiCall "Ref.tag" [refTy] tagTy [o]

/-- `Ref..isObj(o)`: `o` is not `Null`. -/
@[expose] def isObjT (o : Expr) : Expr := apiCall "Ref..isObj" [refTy] .bool [o]

/-- `Obj(a, t)`. -/
@[expose] def objT (a t : Expr) : Expr := apiCall "Obj" [.int, tagTy] refTy [a, t]

/-- `Field.id(f)` at field type `t`. -/
@[expose] def fieldIdT (t : LMonoTy) (fld : Expr) : Expr :=
  apiCall "Field.id" [fieldTy t] fieldIdTy [fld]

/-- `Heap.grows(h0, h1)`. -/
@[expose] def growsT (h0 h1 : Expr) : Expr := apiCall "Heap.grows" [heapTy, heapTy] .bool [h0, h1]

/-- `Heap.onlyModifies(h0, h1, L)`. -/
@[expose] def onlyModifiesT (h0 h1 l : Expr) : Expr :=
  apiCall "Heap.onlyModifies" [heapTy, heapTy, locsTy] .bool [h0, h1, l]

/-- `Locs.mem(L, o, k)`. -/
@[expose] def locsMemT (l o k : Expr) : Expr :=
  apiCall "Locs.mem" [locsTy, refTy, fieldIdTy] .bool [l, o, k]

/-- `Locs.at(p, k)`. -/
@[expose] def locsAtT (p k : Expr) : Expr := apiCall "Locs.at" [refTy, fieldIdTy] locsTy [p, k]

/-- `Locs.object(p)`: every field of `p`. -/
@[expose] def locsObjectT (p : Expr) : Expr := apiCall "Locs.object" [refTy] locsTy [p]

/-- `Locs.none()`: no location. -/
@[expose] def locsNoneT : Expr := .op Core.coreLoc ⟨"Locs.none", ()⟩ (some locsTy)

/-- The monomorphic type of a field, erased. -/
@[expose] def fieldMonoTy (Γ : UnorderedProgram) (d : FieldDecl) : LMonoTy :=
  match d.ty with
  | .forAll _ t => eraseMono Γ t

/-- The declared type of a field, before erasure: a constrained type stays constrained. -/
@[expose] def fieldDeclTy (d : FieldDecl) : LMonoTy :=
  match d.ty with
  | .forAll _ t => t

/-- `!e`, with Core's negation. -/
@[expose] def notT (e : Expr) : Expr :=
  .app Core.coreLoc (Lambda.boolNotFunc (T := Core.CoreLParams)).opExpr e

/-- `a || b`, with Core's disjunction. -/
@[expose] def orT (a b : Expr) : Expr :=
  mkApp (Lambda.boolOrFunc (T := Core.CoreLParams)).opExpr [a, b]

/-- `a && b`, with Core's conjunction. -/
@[expose] def andT (a b : Expr) : Expr :=
  mkApp (Lambda.boolAndFunc (T := Core.CoreLParams)).opExpr [a, b]

/-- `a ==> b`, with Core's implication. -/
@[expose] def impliesT (a b : Expr) : Expr :=
  mkApp (Lambda.boolImpliesFunc (T := Core.CoreLParams)).opExpr [a, b]

/-- `e == Null || Heap.allocated(h, e)`: the reference `e` is null or allocated in `h`. -/
@[expose] def nullOrAllocatedT (h e : Expr) : Expr :=
  orT (.eq Core.coreLoc e nullRef) (allocatedT h e)

/-- The variable that holds the heap in the assumption of a field read: the global `$heap` of
`HeapExplicit`. -/
@[expose] def readHeapVar : String := "$heap"

/-- The variable that holds the receiver in the assumption of a field read: the local
`$heap$obj` of `HeapExplicit`. -/
@[expose] def readObjVar : String := "$heap$obj"

/-- The assumption of a read of the field `r` of a reference type: the value read is null or
allocated, over the variables `readHeapVar` and `readObjVar`. -/
@[expose] def readAllocatedT (r : FieldRef) : Expr :=
  nullOrAllocatedT (mkFvar readHeapVar)
    (readT refTy (mkFvar readHeapVar) (mkFvar readObjVar) (fieldConst r refTy))

/-- The sort `s` is a datatype sort whose values may hold references: a sort the
type-constructor interpretation gives meaning to (`LSort.isDataSort`) that is not a sort of the
heap API. A reference, a heap or a set of locations is not taken apart: `SafeRef` checks a
reference itself, and `HeapClosed` the references a heap holds. -/
@[expose] def IsDataSort : LSort → Bool
  | s@(.tcons n _) => s.isDataSort && !heapApiTypeNames.contains n
  | .bitvec _ => false

/-- The components of a heterogeneous list of values of the sorts `ss` under `tc`, as semantic
values. -/
@[expose] def semValues (tc : TyConstrInterp) : {ss : List LSort} → HList (SortDenote tc) ss →
    List SemValue
  | _, .nil => []
  | s :: _, .cons x xs => ⟨tc, s, x⟩ :: semValues tc xs

/-- The value `v` is a constructor application with the arguments `as`: a constructor of the
factory `f` applied, under `f`'s model, at a datatype sort (`IsDataSort`), or a dynamic value
`$toDynamic(x)` of the sort `$Dynamic`, whose one argument is `x`, at the input sort of a box
constructor of `f` (a constructor with the prefix `$Box$` and one input). -/
@[expose] def ConstrOf (f : Fac) (v : SemValue) (as : List SemValue) : Prop :=
  (IsDataSort v.sort ∧ ∃ c ∈ f.factory.toArray, c.isConstr = true ∧ ∃ (vt : TyVarVal)
    (args : HList (SortDenote f.model.tcInterp) (c.inputs.values.map (LMonoTy.substTyVars vt))),
    v = ⟨f.model.tcInterp, c.output.substTyVars vt,
      constrApp f.model.tcInterp f.model.opInterp c vt args⟩ ∧ as = semValues _ args) ∨
  ∃ c ∈ f.factory.toArray, c.isConstr = true ∧ "$Box$".isPrefixOf c.name.name = true ∧
    ∃ (t : LMonoTy) (vt : TyVarVal) (x : SortDenote f.model.tcInterp (t.substTyVars vt)),
      c.inputs.values = [t] ∧
      v = ⟨f.model.tcInterp, .tcons LowerDynamic.dynamicTy [],
        (f.model.opInterp LowerDynamic.toDynamicOp
          (.tcons "arrow" [t.substTyVars vt, .tcons LowerDynamic.dynamicTy []]) :
          SortDenote _ (t.substTyVars vt) → SortDenote _ _) x⟩ ∧
      as = [⟨f.model.tcInterp, t.substTyVars vt, x⟩]

/-- The value `v` holds only safe references in the heap `h`: a reference among them is `Null`
or allocated in `h`, and a constructor application (`ConstrOf`) holds only safe arguments. The
references nested in datatype values are reached through the constructors, and those in dynamic
values through `$toDynamic`, so `$toDynamic(r)` is safe only if `r` is; those inside maps,
sequences and functions are not. -/
inductive SafeRef (f : Fac) (h : SemValue) : SemValue → Prop where
  /-- A value that is no constructor application is safe when, if it is a reference, it is
  `Null` or allocated in `h`. -/
  | atom {v : SemValue} : (∀ as, ¬ ConstrOf f v as) →
      (IsOfTy f v refTy →
        apiHolds f [("$o", v)] (.eq Core.coreLoc (apiVar "$o") nullRef) ∨
          apiHolds f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o"))) →
      SafeRef f h v
  /-- A constructor application of safe arguments is safe. -/
  | constr {v : SemValue} {as : List SemValue} : ConstrOf f v as → (∀ a ∈ as, SafeRef f h a) →
      SafeRef f h v

/-- Every ground type has, under the factory `f`, a value that holds only safe references in every
heap. A run that declares a variable without giving it a value steps only if such a value
exists. -/
@[expose] def SafeValues (f : Fac) : Prop :=
  ∀ τ : LMonoTy, τ.IsGround → ∃ v, IsOfTy f v τ ∧ ∀ h, SafeRef f h v

/-- Every value the store `σ` binds is a safe reference in the heap `h`. -/
@[expose] def StoreSafe (f : Fac) (h : SemValue) (σ : Store) : Prop :=
  ∀ x v, σ x = some v → SafeRef f h v

/-- The heap `h` is closed: every field `r` of `Γ`, with the declaration `d` that a field
access of `r` reads (`findField?`), at every reference, allocated or not, holds a value whose
references, nested ones included, are `Null` or allocated in `h` (`SafeRef`). -/
@[expose] def HeapClosed (Γ : UnorderedProgram) (f : Fac) (h : SemValue) : Prop :=
  ∀ r d, Γ.findField? r = some d → ∀ o w, IsOfTy f o refTy →
    apiEval f [("$h", h), ("$o", o)]
      (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))) =
      some w →
    SafeRef f h w

/-- `Heap.closed(h)`: every reference stored in `h` is `Null` or allocated in `h`. -/
@[expose] def closedT (h : Expr) : Expr := apiCall "Heap.closed" [heapTy] .bool [h]

/-! ## Lawful models of references and of the heap API

The factory interprets the datatypes `Ref` and `Tag` and the heap API's operations. These
predicates state what the relation may assume of that interpretation: the datatype laws,
and the heap API's laws (`Heap.nullNotAllocated`, the definition of `Heap.grows`,
`Heap.onlyModifies_refl`, `Heap.onlyModifies_trans`, `Locs.mem_at`, `Locs.mem_object`,
`Heap.frame`, `Heap.readWriteSame`, `Heap.writeOnlyModifies`, `Heap.writeKeepsAllocated`)
at the type of every field of the program, `Locs.mem_none`, the meanings of `Bool.Or` and
`Bool.Implies`, and the meaning of `Heap.closed` (`HeapClosed`). A law over a term
built from another (`Heap.read(Heap.write(h, …), …)`) is stated over the value of the
inner term. They do not fix the interpretation: any model satisfying them is allowed. -/

/-- The fields of the composites of `Γ`, each with its declaration. -/
@[expose] def programFields (Γ : UnorderedProgram) : List (FieldRef × FieldDecl) :=
  Γ.composites.flatMap fun c => c.fields.map fun d => (⟨c.name, d.name⟩, d)

/-- The names of the reference datatypes' functions that the relation uses. -/
@[expose] def refTagNames (Γ : UnorderedProgram) : List String :=
  ["Null", "Obj", "Ref..isObj", "Ref.tag"] ++ Γ.composites.map fun c => s!"{c.name}$Tag"

/-- The names of the heap API's functions that the relation uses, with the field
constants of `Γ`. -/
@[expose] def heapApiNames (Γ : UnorderedProgram) : List String :=
  ["Heap.read", "Heap.write", "Heap.allocated", "Heap.closed", "Heap.grows", "Heap.onlyModifies",
    "Field.id", "Locs.mem", "Locs.none", "Locs.at", "Locs.object"] ++
    (programFields Γ).map fun (r, _) => fieldConstName r

/-- The factory `f` models the references of `Γ`: `Ref = Null | Obj (id : int) (tag : Tag)`,
and `Tag` has one constant `C$Tag` per composite `C`, all distinct. `Tag` may have other
values; that the objects a run allocates have the tag of a composite is an invariant of the
run's heaps (`WellTagged`), not a law of the model. -/
structure RefTagModel (Γ : UnorderedProgram) (f : Fac) : Prop where
  /-- The functions are declared. -/
  declared : ∀ n ∈ refTagNames Γ, n ∈ f.factory
  /-- Distinct composites have distinct tags. -/
  tagsDistinct : ∀ c ∈ Γ.composites, ∀ d ∈ Γ.composites, c.name ≠ d.name →
    apiFails f [] (.eq Core.coreLoc (tagConst c.name) (tagConst d.name))
  /-- `Null` is no object. -/
  nullNotObj : apiFails f [] (isObjT nullRef)
  /-- `Obj(a, t)` is an object. -/
  objIsObj : ∀ a t, IsOfTy f a .int → IsOfTy f t tagTy →
    apiHolds f [("$a", a), ("$t", t)] (isObjT (objT (apiVar "$a") (apiVar "$t")))
  /-- The tag of `Obj(a, t)` is `t`. -/
  tagOfObj : ∀ a t, IsOfTy f a .int → IsOfTy f t tagTy →
    apiHolds f [("$a", a), ("$t", t)]
      (.eq Core.coreLoc (tagOfT (objT (apiVar "$a") (apiVar "$t"))) (apiVar "$t"))
  /-- A reference that is no object is `Null`. -/
  refCases : ∀ o, IsOfTy f o refTy → apiFails f [("$o", o)] (isObjT (apiVar "$o")) →
    apiHolds f [("$o", o)] (.eq Core.coreLoc (apiVar "$o") nullRef)

/-- The factory `f` is a lawful model of the heap API at the fields of `Γ`. -/
structure HeapApiModel (Γ : UnorderedProgram) (f : Fac) : Prop where
  /-- The functions and the field constants are declared. -/
  declared : ∀ n ∈ heapApiNames Γ, n ∈ f.factory
  /-- `Locs.mem_none`: `Locs.none()` holds no location. -/
  memNone : ∀ o k, IsOfTy f o refTy → IsOfTy f k fieldIdTy →
    apiFails f [("$o", o), ("$k", k)] (locsMemT locsNoneT (apiVar "$o") (apiVar "$k"))
  /-- `Null` is never allocated. -/
  nullNotAllocated : ∀ h, IsOfTy f h heapTy →
    apiFails f [("$h", h)] (allocatedT (apiVar "$h") nullRef)
  /-- `Heap.grows(h0, h1)`: every reference allocated in `h0` is allocated in `h1`. -/
  grows : ∀ h0 h1, IsOfTy f h0 heapTy → IsOfTy f h1 heapTy →
    (apiHolds f [("$h", h0), ("$h'", h1)] (growsT (apiVar "$h") (apiVar "$h'")) ↔
      ∀ o, IsOfTy f o refTy →
        apiHolds f [("$h", h0), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
        apiHolds f [("$h", h1), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")))
  /-- `Heap.onlyModifies(h, h, L)`. -/
  onlyModifiesRefl : ∀ h L, IsOfTy f h heapTy → IsOfTy f L locsTy →
    apiHolds f [("$h", h), ("$h'", h), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L"))
  /-- `Heap.onlyModifies` composes when the second set is included in the first. -/
  onlyModifiesTrans : ∀ h0 h1 h2 L M, IsOfTy f h0 heapTy → IsOfTy f h1 heapTy →
    IsOfTy f h2 heapTy → IsOfTy f L locsTy → IsOfTy f M locsTy →
    apiHolds f [("$h", h0), ("$h'", h1), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) →
    apiHolds f [("$h", h1), ("$h'", h2), ("$L", M)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) →
    (∀ o k, IsOfTy f o refTy → IsOfTy f k fieldIdTy →
      apiHolds f [("$L", M), ("$o", o), ("$k", k)]
        (locsMemT (apiVar "$L") (apiVar "$o") (apiVar "$k")) →
      apiHolds f [("$L", L), ("$o", o), ("$k", k)]
        (locsMemT (apiVar "$L") (apiVar "$o") (apiVar "$k"))) →
    apiHolds f [("$h", h0), ("$h'", h2), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L"))
  /-- `Locs.mem(Locs.at(p, j), o, k)` holds exactly when `o == p` and `k == j`. -/
  memAt : ∀ p j o k, IsOfTy f p refTy → IsOfTy f j fieldIdTy → IsOfTy f o refTy →
    IsOfTy f k fieldIdTy →
    (apiHolds f [("$p", p), ("$j", j), ("$o", o), ("$k", k)]
        (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) ↔
      apiHolds f [("$p", p), ("$o", o)] (.eq Core.coreLoc (apiVar "$o") (apiVar "$p")) ∧
        apiHolds f [("$j", j), ("$k", k)] (.eq Core.coreLoc (apiVar "$k") (apiVar "$j")))
  /-- `Locs.mem(Locs.object(p), o, k)` holds exactly when `o == p`. -/
  memObject : ∀ p o k, IsOfTy f p refTy → IsOfTy f o refTy → IsOfTy f k fieldIdTy →
    (apiHolds f [("$p", p), ("$o", o), ("$k", k)]
        (locsMemT (locsObjectT (apiVar "$p")) (apiVar "$o") (apiVar "$k")) ↔
      apiHolds f [("$p", p), ("$o", o)] (.eq Core.coreLoc (apiVar "$o") (apiVar "$p")))
  /-- Distinct fields have distinct ids. -/
  fieldIdsDistinct : ∀ r d, (r, d) ∈ programFields Γ → ∀ r' d', (r', d') ∈ programFields Γ →
    r ≠ r' →
    apiFails f [] (.eq Core.coreLoc (fieldIdT (fieldMonoTy Γ d) (fieldConst r (fieldMonoTy Γ d)))
      (fieldIdT (fieldMonoTy Γ d') (fieldConst r' (fieldMonoTy Γ d'))))
  /-- `Heap.frame`: a field outside the modified locations keeps its value. -/
  frame : ∀ r d, (r, d) ∈ programFields Γ → ∀ h0 h1 L o, IsOfTy f h0 heapTy →
    IsOfTy f h1 heapTy → IsOfTy f L locsTy → IsOfTy f o refTy →
    apiHolds f [("$h", h0), ("$h'", h1), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) →
    apiFails f [("$L", L), ("$o", o)] (locsMemT (apiVar "$L") (apiVar "$o")
      (fieldIdT (fieldMonoTy Γ d) (fieldConst r (fieldMonoTy Γ d)))) →
    apiEval f [("$h", h1), ("$o", o)]
        (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))) =
      apiEval f [("$h", h0), ("$o", o)]
        (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d)))
  /-- `Heap.readWriteSame`: a field reads the value last written to it. -/
  readWriteSame : ∀ r d, (r, d) ∈ programFields Γ → ∀ h o w h', IsOfTy f h heapTy →
    IsOfTy f o refTy → IsOfTy f w (fieldMonoTy Γ d) →
    apiEval f [("$h", h), ("$o", o), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
        (apiVar "$w")) = some h' →
    apiEval f [("$h", h'), ("$o", o)]
      (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))) =
      some w
  /-- `Heap.writeOnlyModifies`: a write modifies only its location. -/
  writeOnlyModifies : ∀ r d, (r, d) ∈ programFields Γ → ∀ h o w h', IsOfTy f h heapTy →
    IsOfTy f o refTy → IsOfTy f w (fieldMonoTy Γ d) →
    apiEval f [("$h", h), ("$o", o), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
        (apiVar "$w")) = some h' →
    apiHolds f [("$h", h), ("$h'", h'), ("$o", o)] (onlyModifiesT (apiVar "$h") (apiVar "$h'")
      (locsAtT (apiVar "$o") (fieldIdT (fieldMonoTy Γ d) (fieldConst r (fieldMonoTy Γ d)))))
  /-- `Heap.writeKeepsAllocated`: a write allocates and frees nothing. -/
  writeKeepsAllocated : ∀ r d, (r, d) ∈ programFields Γ → ∀ h o w h' p,
    IsOfTy f h heapTy → IsOfTy f o refTy → IsOfTy f w (fieldMonoTy Γ d) →
    IsOfTy f p refTy →
    apiEval f [("$h", h), ("$o", o), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
        (apiVar "$w")) = some h' →
    apiEval f [("$h", h'), ("$o", p)] (allocatedT (apiVar "$h") (apiVar "$o")) =
      apiEval f [("$h", h), ("$o", p)] (allocatedT (apiVar "$h") (apiVar "$o"))
  /-- `Bool.Not` is Boolean negation, as in Core's factory. -/
  boolNot : ∀ a : Bool,
    (f.model.opInterp "Bool.Not" (LSort.mkArrow .bool [.bool]) a : Bool) = !a
  /-- `Bool.Or` is Boolean disjunction, as in Core's factory. -/
  boolOr : ∀ a b : Bool,
    (f.model.opInterp "Bool.Or" (LSort.mkArrow .bool [.bool, .bool]) a b : Bool) = (a || b)
  /-- `Bool.Implies` is Boolean implication, as in Core's factory. -/
  boolImplies : ∀ a b : Bool,
    (f.model.opInterp "Bool.Implies" (LSort.mkArrow .bool [.bool, .bool]) a b : Bool) = (!a || b)
  /-- `Heap.closed(h)` holds exactly when `h` is closed (`HeapClosed`). -/
  closed : ∀ h, IsOfTy f h heapTy →
    (apiHolds f [("$h", h)] (closedT (apiVar "$h")) ↔ HeapClosed Γ f h)

/-- Every reference allocated in the heap `h` has the tag of a composite of `Γ`. The laws of a
model do not imply it, since `Tag` may have other values; the heap a run starts from has it
(`CortexInitEnvWF.entryHeap`), and allocation and field writes keep it. -/
@[expose] def WellTagged (Γ : UnorderedProgram) (f : Fac) (h : SemValue) : Prop :=
  ∀ o, IsOfTy f o refTy →
    apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
    ∃ c ∈ Γ.composites,
      apiHolds f [("$o", o)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst c.name))

/-- The reserved name under which the initial store of a run binds the heap the run starts
from. -/
@[expose] def entryHeapVar : Core.Expression.Ident := ⟨"$entryHeap", ()⟩

/-- The heap a run from the store `σ` starts from: the value of `$entryHeap`; a Boolean if it
is unbound, which `CortexInitEnvWF.entryHeap` excludes. -/
@[expose] def entryHeap (f : Fac) (σ : Store) : SemValue :=
  (σ entryHeapVar).getD (SemValue.ofBool f.model.tcInterp false)

/-! ## States and events -/

/-- A Cortex state: an environment, a heap and the exception that a command has thrown and
that no handler has caught yet. -/
structure CState where
  /-- The store and the factory. -/
  env : Imperative.Env Core.Expression
  /-- The heap, a value of the API's sort `Heap`. -/
  heap : SemValue
  /-- The exception thrown and not yet caught. -/
  exn : Option SemValue

/-- The dynamic class of a reference `v`: the first composite `C` of `Γ` such that `v`
is an object with tag `C$Tag`; `none` for `Null` and for a value that is no reference. -/
@[expose] noncomputable def semDynType (Γ : UnorderedProgram) (f : Fac) (v : SemValue) :
    Option TypeName :=
  open Classical in
  (Γ.composites.find? fun c =>
    decide (apiHolds f [("$o", v)] (isObjT (apiVar "$o")) ∧
      apiHolds f [("$o", v)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst c.name)))).map (·.name)

/-! ## Constraint checks

A variable of a constrained type holds a value of the type's base type (`eraseMono`), and
the type's constraint is an event at the places where `LowerCTE` puts it: asserted after a
deterministic write and before a call on the arguments of constrained parameters, assumed
after a nondeterministic write and on the results of a call, assumed of the inputs at
procedure entry and asserted of the outputs at a normal return. -/

/-- The constrained type of `Γ` that the type `t` names. -/
@[expose] def constrainedName? (Γ : UnorderedProgram) (t : LTy) : Option String :=
  (conTyName? t).filter fun n => Γ.constrained.any (·.name == n)

/-- The variable `x` with its type name when that is a constrained type of `Γ`, added in
front of `m`. -/
@[expose] def addConstrainedVar (Γ : UnorderedProgram) (m : List (String × String))
    (x : Core.Expression.Ident) (t : LTy) : List (String × String) :=
  match constrainedName? Γ t with
  | some n => (x.name, n) :: m
  | none => m

/-- The variables among the parameters `ps` and the `init`s of the body `b` whose type is a
constrained type of `Γ`, each with that type and the last binding of a name first, as
`LowerCTE.varTypes` collects them. -/
@[expose] def constrainedVars (Γ : UnorderedProgram) (ps : List (Core.Expression.Ident × LTy))
    (b : Option Body) : List (String × String) :=
  let params := ps.foldl (fun m (x, t) => addConstrainedVar Γ m x t) []
  match b with
  | none => params
  | some b => b.cfg.blocks.foldl (fun m (_, blk) => blk.cmds.foldl (fun m c =>
      match c with
      | .cmd (.init x t _ _) => addConstrainedVar Γ m x t
      | _ => m) m) params

/-- The check of the constraint of the constrained type `t` on `e`, as `LowerCTE.checkOf`:
an assertion of its checked parts when `assert`, an assumption of all of them otherwise,
and nothing when there is nothing to check. -/
@[expose] def checkOf (Γ : UnorderedProgram) (assert : Bool) (t : String) (e : Expr) (md : MD) :
    List (Cmd Core.Expression) :=
  match pred Γ.constrained t e (checkedOnly := assert) with
  | none => []
  | some p =>
    if assert then [.assert s!"constraint_{t}" p md] else [.assume s!"constraint_{t}" p md]

/-- The check of the constraint of the type that `vars` gives the variable `x`. -/
@[expose] def checkVar (Γ : UnorderedProgram) (vars : List (String × String)) (assert : Bool)
    (x : Core.Expression.Ident) (md : MD) : List (Cmd Core.Expression) :=
  match vars.lookup x.name with
  | some t => checkOf Γ assert t (mkFvar x.name) md
  | none => []

/-- The constrained types of the inputs and of the outputs of the procedure `q`, the last
one of that name, as `LowerCTE` reads a callee's signature. -/
@[expose] def procConstrained (Γ : UnorderedProgram) (q : ProcName) :
    List (Option String) × List (Option String) :=
  match Γ.procedures.reverse.find? (·.name == q) with
  | some p => (p.inputs.map (constrainedName? Γ ·.2), p.outputs.map (constrainedName? Γ ·.2))
  | none => ([], [])

/-- A check `e` as the check `$v || e`, which holds when the Boolean variable `v` does. -/
@[expose] def guardCheck (v : String) : Cmd Core.Expression → Cmd Core.Expression
  | .assert l e md => .assert l (mkCall "Bool.Or" [mkFvar v, e]) md
  | .assume l e md => .assume l (mkCall "Bool.Or" [mkFvar v, e]) md
  | c => c

/-- The checks before a call of `q` with arguments `args`: an assertion of the constraint
of each constrained input on its argument. -/
@[expose] def callPreChecks (Γ : UnorderedProgram) (q : ProcName) (args : List Expr) (md : MD) :
    List (Cmd Core.Expression) :=
  ((procConstrained Γ q).1.zip args).flatMap fun (t?, a) =>
    match t? with
    | some t => checkOf Γ true t a md
    | none => []

/-- The checks after a call of `q` into `lhs`, with the caller's constrained variables
`vars`: for each result, an assumption of the constraint of the callee's output type, and
an assertion of the constraint of the result variable's own type when that differs; all
guarded by `$callThrown` when the call writes it, as after `LowerExceptions`. -/
@[expose] def callPostChecks (Γ : UnorderedProgram) (vars : List (String × String))
    (lhs : List Core.Expression.Ident) (q : ProcName) (md : MD) : List (Cmd Core.Expression) :=
  let post := ((procConstrained Γ q).2.zip lhs).flatMap fun (t?, x) =>
    (match t? with
      | some t => checkOf Γ false t (mkFvar x.name) md
      | none => []) ++
    (if vars.lookup x.name == t? then [] else checkVar Γ vars true x md)
  if lhs.any (·.name == "$callThrown") then post.map (guardCheck "$callThrown") else post

/-- A base command followed by its constraint check: an assertion after a deterministic
write, an assumption after a nondeterministic one. -/
@[expose] def checkedBaseCmd (Γ : UnorderedProgram) (vars : List (String × String)) :
    Cmd Core.Expression → List (Cmd Core.Expression)
  | c@(.init x _ (.det _) md) | c@(.set x (.det _) md) => c :: checkVar Γ vars true x md
  | c@(.init x _ .nondet md) | c@(.set x .nondet md) => c :: checkVar Γ vars false x md
  | c => [c]

/-- A command with the constraint checks `LowerCTE.lowerCmd` puts around it, for the
constrained variables `vars` of the running procedure. A type test of a constrained type
is the test of its constraint, and a cast is an assignment followed by the cast's check. A
field read is followed by the checks of the cast to the field's declared type that
`FieldCasts` puts after it: the assumption of that type's constraint on the value read. -/
@[expose] def checkedCmd (Γ : UnorderedProgram) (vars : List (String × String)) :
    IRCmd → List IRCmd
  | .cmd c => (checkedBaseCmd Γ vars c).map .cmd
  | c@(.instanceOf x o t md) =>
    match conTyName? t >>= fun n => pred Γ.constrained n o with
    | some test => .cmd (.set x (.det test) md) :: (checkVar Γ vars true x md).map .cmd
    | none => [c]
  | c@(.call lhs q args md) =>
    (callPreChecks Γ q args md).map .cmd ++ [c] ++ (callPostChecks Γ vars lhs q md).map .cmd
  | c@(.virtualCall lhs o meth args md) =>
    (callPreChecks Γ (implName o meth) args md).map .cmd ++ [c] ++
      (callPostChecks Γ vars lhs (implName o meth) md).map .cmd
  | .cast x t e mode md =>
    .cmd (.set x (.det e) md) :: (checkOf Γ (mode == .check) t (mkFvar x.name) md ++
      (if vars.lookup x.name == some t then [] else checkVar Γ vars true x md)).map .cmd
  | c@(.readField x _ r md) =>
    match Γ.findField? r with
    | some d =>
      let t := mangle (fieldDeclTy d)
      c :: (checkOf Γ false t (mkFvar x.name) md ++
        (if vars.lookup x.name == some t then [] else checkVar Γ vars true x md)).map .cmd
    | none => [c]
  | c => [c]

/-- The constrained variables of the procedure `p` with the outputs left out, whose writes
the body checks. -/
@[expose] def procVars (Γ : UnorderedProgram) (p : Procedure) : List (String × String) :=
  (constrainedVars Γ (p.inputs ++ p.outputs) p.body).filter fun (x, _) =>
    !(p.outputs.map (·.1.name)).contains x

/-- The assumptions of the constraints of the inputs of `p` at its entry. -/
@[expose] def entryChecks (Γ : UnorderedProgram) (p : Procedure) : List (Cmd Core.Expression) :=
  p.inputs.flatMap fun (x, _) =>
    checkVar Γ (constrainedVars Γ (p.inputs ++ p.outputs) p.body) false x p.md

/-- The assertions of the constraints of the outputs of `p` at a normal return, guarded by
`$thrown` when `p` has that output. -/
@[expose] def exitChecks (Γ : UnorderedProgram) (p : Procedure) : List (Cmd Core.Expression) :=
  p.outputs.flatMap fun (x, _) =>
    (checkVar Γ (constrainedVars Γ (p.inputs ++ p.outputs) p.body) true x p.md).map fun c =>
      if p.outputs.any (·.1.name == "$thrown") then guardCheck "$thrown" c else c

/-- The events of the checks `cs` at factory `f` and store `σ`. -/
@[expose] def checkEvents (Γ : UnorderedProgram) (cs : List (Cmd Core.Expression)) (f : Fac)
    (σ : Store) : Trace Core.Expression :=
  cs.flatMap fun c => Cmd.emittedEvents (P := Core.Expression) (eraseCmd Γ c) f σ

/-! ## Frames and configurations -/

/-- The running procedure: its body, its `throws` clause, the constrained variables whose
writes its body checks, and the checks of a normal return. -/
structure Fr where
  body : Body
  throws : Option TypeName
  vars : List (String × String)
  exits : List (Cmd Core.Expression)

/-- The commands the relation runs for the block `blk` of the frame `fr`: each command with
its constraint checks, and the checks of a normal return in a block that ends the
procedure. -/
@[expose] def Fr.blockCmds (Γ : UnorderedProgram) (fr : Fr) (blk : LBlock) : List IRCmd :=
  blk.cmds.flatMap (checkedCmd Γ fr.vars) ++
    match blk.transfer with
    | .finish _ => fr.exits.map .cmd
    | .condGoto .. => []

/-- A block of a run: the commands it runs and the transfer that ends it, the handlers that
cover it, in order, and the `throws` clause of its procedure. -/
structure IBlock where
  /-- The commands of the block, with their constraint checks. -/
  cmds : List IRCmd
  /-- The transfer that ends the block. -/
  transfer : DetTransferCmd Label Core.Expression
  /-- The handlers that cover the block, in order. -/
  handlers : ExnTable
  /-- The `throws` clause of the procedure the block belongs to. -/
  throws : Option TypeName

instance : BlockLike Label IRCmd Core.Expression IBlock where
  commands b := b.cmds
  transfer b := b.transfer

/-- The first handler of the block `blk` that catches an exception of type `ty`. -/
@[expose] def IBlock.handlerFor? (Γ : UnorderedProgram) (blk : IBlock) (ty : Lambda.LMonoTy) :
    Option Handler :=
  blk.handlers.find? fun h => h.catches Γ ty

/-- The CFG that runs the body of the frame `fr`: the blocks of the body with the commands that
`Fr.blockCmds` gives them, the handlers that cover each, and the `throws` clause. -/
@[expose] def Fr.cfg (Γ : UnorderedProgram) (fr : Fr) : CFG Label IBlock :=
  { entry := fr.body.cfg.entry
    blocks := fr.body.cfg.blocks.map fun (t, blk) =>
      (t, { cmds := fr.blockCmds Γ blk, transfer := blk.transfer,
            handlers := fr.body.handlers.filter (·.covered.contains t), throws := fr.throws }) }

/-- A Cortex configuration of a body run. -/
inductive CConfig where
  /-- Before fetching the block `t` of the CFG `cfg`. -/
  | atBlock (cfg : CFG Label IBlock) (t : Label) (s : CState)
  /-- Inside the block `t` of the CFG `cfg`, with its remaining commands and its transfer. -/
  | inBlock (cfg : CFG Label IBlock) (t : Label) (cs : List IRCmd)
      (tr : DetTransferCmd Label Core.Expression) (s : CState)
  /-- The procedure returned normally. -/
  | returned (s : CState)
  /-- The procedure ended with the exception `v`. -/
  | raised (s : CState) (v : SemValue)

/-- The environment of a configuration. -/
@[expose] def CConfig.getEnv : CConfig → Imperative.Env Core.Expression
  | .atBlock _ _ s | .inBlock _ _ _ _ s | .returned s | .raised s _ => s.env

/-- The state of an `atBlock`, `inBlock` or `returned` configuration records no exception. -/
@[expose] def CConfig.NoExn : CConfig → Prop
  | .atBlock _ _ s | .inBlock _ _ _ _ s | .returned s => s.exn = none
  | .raised _ _ => True

/-- The pairs of a result variable in `lhs` and the output of `p` it receives that is also
an input of `p`: on an exception these are the results a call still copies back. -/
@[expose] def inoutResults (p : Procedure) (lhs : List Core.Expression.Ident) :
    List (Core.Expression.Ident × Core.Expression.Ident) :=
  (lhs.zip (p.outputs.map Prod.fst)).filter fun (_, o) => p.inputs.any (·.1 == o)

/-- The events `mk` of the postconditions `L` at factory `f` and store `σ`, their conditions
erased in `Γ`. -/
@[expose] def postEvents (mk : EventArg Core.Expression → Event Core.Expression)
    (Γ : UnorderedProgram) (f : Fac) (σ : Store) (L : List Postcondition) :
    Trace Core.Expression :=
  L.map fun post => mk
    { factory := f, store := σ, label := post.label, expr := eraseExpr Γ post.cond,
      metadata := post.md }

/-- The postcondition events of a normal return of a procedure with the postconditions `ens`, the
inputs `ins` and the outputs `outs`, entered at the store `σ₀`, at state `s`: an assertion per
postcondition that is not free, in order, with the postcondition's metadata, reading the entry
values of `σ₀` for `old`. -/
@[expose] def ensuresEvents (Γ : UnorderedProgram) (ens : List Postcondition)
    (ins outs : List Core.Expression.Ident) (σ₀ : Store) (s : CState) : Trace Core.Expression :=
  postEvents Event.assert Γ s.env.factory (postStore (entryOld Γ ins outs σ₀) s.env.store)
    (ens.filter (!·.free))

/-- The precondition events of a call to `p` at metadata `md`, at the callee's entry
store `σ₀`: an assertion per precondition, an assumption per free precondition. -/
@[expose] def requiresEvents (Γ : UnorderedProgram) (p : Procedure) (md : MD) (f : Fac)
    (σ₀ : Store) : Trace Core.Expression :=
  p.requires.map fun pre =>
    (if pre.free then Event.assume else Event.assert)
      { factory := f, store := σ₀, label := s!"requires_{p.name}",
        expr := eraseExpr Γ pre.cond, metadata := preconditionMd md pre }

/-- The summary of the failed property when the exception of `c` escapes a procedure
without `throws`, as `LowerExceptions` words it. -/
@[expose] def raiseSummary (Γ : UnorderedProgram) : IRCmd → String
  | .throw .. => "uncaught exception is not thrown"
  | .call _ q _ _ => callSummary q
  | .virtualCall _ o m _ _ => callSummary (implName o m)
  | _ => ""
where
  callSummary (q : ProcName) : String :=
    match (Γ.findProcedure? q).bind (·.throws) with
    | some ty => s!"call does not throw an uncaught '{ty}'"
    | none => ""

/-- The events of an exception raised by `c` that escapes a procedure without `throws`, at the
factory `f` and the store `σ`: the failing assertion and the assumption of `false` that
`LowerExceptions` emits for it, the assertion with the summary of the failed property. -/
@[expose] def uncaughtEvents (Γ : UnorderedProgram) (f : Fac) (σ : Store) (c : IRCmd) :
    Trace Core.Expression :=
  [.assert { factory := f, store := σ, label := "uncaught_exception", expr := ff,
             metadata := LowerExceptions.uncaughtMd (raiseSummary Γ c) (IRCmd.md c) },
   .assume { factory := f, store := σ, label := "uncaught_exception", expr := ff,
             metadata := IRCmd.md c }]

/-! ## Step relation -/

/-- The configurations of a Cortex run: the state is the factory and the store with the heap,
and a run that finishes returns. -/
@[expose, reducible] def cortexConfig :
    CFGConfigGeneric Label IRCmd Core.Expression IBlock (Store × SemValue) CConfig where
  atBlock cfg t f m := .atBlock cfg t ⟨⟨m.1, f⟩, m.2, none⟩
  inBlock cfg t cs tr f m := .inBlock cfg t cs tr ⟨⟨m.1, f⟩, m.2, none⟩
  finished f m := .returned ⟨⟨m.1, f⟩, m.2, none⟩

/-- The branch condition `CFGBranchCond` for the evaluator `ceval Γ`, on the store of the state. -/
@[expose] def cortexGuard (Γ : UnorderedProgram) (f : Fac) (m : Store × SemValue)
    (c : Expr) (b : Bool) : Prop :=
  CFGBranchCond (ceval Γ) f m.1 c b

/-- A command that ends normally, from a state of the factory `f`, which it keeps. -/
@[expose] def cortexCommand
    (EvalCmd : CState → IRCmd → CState → Trace Core.Expression → Prop)
    (f : Fac) (m : Store × SemValue) (c : IRCmd) (m' : Store × SemValue)
    (evs : Trace Core.Expression) :
    Prop :=
  EvalCmd ⟨⟨m.1, f⟩, m.2, none⟩ c ⟨⟨m'.1, f⟩, m'.2, none⟩ evs

/-- One step of a Cortex configuration, with the command relation `EvalCmd` as a
parameter. Its fetch, normal command, jump and `finish` steps are Imperative's
`StepCFGGeneric` (rule `base`). A command step updates the state and, on an exception, routes
it to the covering handler, to `raised`, or (without `throws`) to the events of an escaping
exception (`uncaughtEvents`) and a normal return. No rule applies to an exception whose value
has no dynamic class. -/
inductive StepCortex (Γ : UnorderedProgram)
    (EvalCmd : CState → IRCmd → CState → Trace Core.Expression → Prop) :
    CConfig → Trace Core.Expression → CConfig → Prop where
  /-- A fetch, a command that ends normally, a jump, or `finish`: a step of the
  state-generic CFG rules at Cortex's states and configurations, with `ceval` for
  guards and `finish` ending in `returned`. -/
  | base {c evs c'} :
      StepCFGGeneric cortexConfig (cortexGuard Γ) (cortexCommand EvalCmd) c evs c' →
      StepCortex Γ EvalCmd c evs c'
  /-- An exception caught by the handler `h`, its binder set to the exception. -/
  | cmd_caught {cfg t c cs tr s s' v evs ty h blk} :
      EvalCmd s c s' evs →
      s'.exn = some v →
      semDynType Γ s.env.factory v = some ty →
      List.lookup t cfg.blocks = some blk →
      blk.handlerFor? Γ (tcon ty) = some h →
      StepCortex Γ EvalCmd (.inBlock cfg t (c :: cs) tr s) evs
        (.atBlock cfg h.target
          ⟨{ s'.env with store := s'.env.store.update h.binder v }, s'.heap, none⟩)
  /-- An uncaught exception in a procedure with `throws`. -/
  | cmd_uncaught_throws {cfg t c cs tr s s' v evs ty th blk} :
      EvalCmd s c s' evs →
      s'.exn = some v →
      semDynType Γ s.env.factory v = some ty →
      List.lookup t cfg.blocks = some blk →
      blk.handlerFor? Γ (tcon ty) = none →
      blk.throws = some th →
      StepCortex Γ EvalCmd (.inBlock cfg t (c :: cs) tr s) evs (.raised s' v)
  /-- An uncaught exception in a procedure without `throws`: the events of an escaping
  exception (`uncaughtEvents`), and a normal return. -/
  | cmd_uncaught_nothrows {cfg t c cs tr s s' v evs ty blk} :
      EvalCmd s c s' evs →
      s'.exn = some v →
      semDynType Γ s.env.factory v = some ty →
      List.lookup t cfg.blocks = some blk →
      blk.handlerFor? Γ (tcon ty) = none →
      blk.throws = none →
      StepCortex Γ EvalCmd (.inBlock cfg t (c :: cs) tr s)
        (evs ++ uncaughtEvents Γ s'.env.factory s'.env.store c)
        (.returned { s' with exn := none })

/-! ## Command relation -/

/-- The result of a procedure body: a normal return or an exception. -/
inductive RunResult where
  | returned (s : CState)
  | raised (s : CState) (v : SemValue)

/-- The outputs of `p` that are not also inputs, which a call gives values of their
types; an output that is also an input holds the argument. -/
@[expose] def chosenOutputs (p : Procedure) : List (Core.Expression.Ident × Core.Expression.Ty) :=
  p.outputs.filter fun (x, _) => !p.inputs.any (·.1 == x)

/-- The globals that the contract of `p` reads (`Procedure.contractReads`, which `LowerGlobals`
shares). -/
@[expose] def contractGlobals (Γ : UnorderedProgram) (p : Procedure) :
    List (Core.Expression.Ident × Core.Expression.Ty) :=
  Γ.globals.filter fun (g, _) => (p.contractReads (Γ.globals.map (·.1.name))).contains g.name

/-- The globals a call of `p` passes to the callee and copies back: every global, except for a
procedure without a body and with a `modifies` clause, which gets, as `LowerGlobals` passes
them, the globals its contract reads (`contractGlobals`) and those it may write
(`Procedure.modifiesOf`). -/
@[expose] def callGlobals (Γ : UnorderedProgram) (p : Procedure) : List Core.Expression.Ident :=
  (if p.body.isNone && p.modifies.isSome then
    Γ.globals.filter fun (g, _) => (contractGlobals Γ p).any (·.1 == g) ||
      (p.modifiesOf [g.name]).contains g.name
  else Γ.globals).map Prod.fst

/-- The globals a call of the abstract procedure `p` may write: those of its `modifies` clause,
every global without a clause. -/
@[expose] def writtenGlobals (Γ : UnorderedProgram) (p : Procedure) :
    List (Core.Expression.Ident × Core.Expression.Ty) :=
  Γ.globals.filter fun (g, _) => (p.modifiesOf [g.name]).contains g.name

/-- The targets among `lhs` of the outputs of `p` that are not inputs (`chosenOutputs`): the
targets matched to those outputs by position. -/
@[expose] def outOnlyLhs (p : Procedure) (lhs : List Core.Expression.Ident) :
    List Core.Expression.Ident :=
  ((lhs.zip (p.outputs.map Prod.fst)).filter fun (_, o) => !p.inputs.any (·.1 == o)).map Prod.fst

/-- The callee's entry store `σ₀` of a call to `p` from store `σ` into the targets `lhs`: the
values in `σ` of the globals the call passes (`callGlobals`), the evaluated arguments at the
inputs, and the values in `σ` of their targets (`outOnlyLhs`) at the outputs that are not
inputs (`chosenOutputs`), in the empty store, as Core's `InitCallFrame` builds a callee frame. -/
@[expose] def CallFrame (Γ : UnorderedProgram) (f : Fac) (σ : Store) (p : Procedure)
    (args : List Expr) (lhs : List Core.Expression.Ident) (σ₀ : Store) : Prop :=
  ∃ gvals ins outs σG σI,
    ReadValues f σ (callGlobals Γ p) gvals ∧
    InitStates emptyStore (callGlobals Γ p) gvals σG ∧
    EvalExpressions f σ (args.map (eraseExpr Γ)) ins ∧
    InitStates σG (p.inputs.map Prod.fst) ins σI ∧
    ReadValues f σ (outOnlyLhs p lhs) outs ∧
    InitStates σI ((chosenOutputs p).map Prod.fst) outs σ₀

/-- The caller's store `σ'` after a call of `p`: `σ` with the values, in the callee's final
store `σE`, of the globals the call passes (`callGlobals`). -/
@[expose] def GlobalsBack (Γ : UnorderedProgram) (f : Fac) (p : Procedure) (σ σE σ' : Store) :
    Prop :=
  ∃ gvals, ReadValues f σE (callGlobals Γ p) gvals ∧ UpdateStates σ (callGlobals Γ p) gvals σ'

/-- The frame of `p`'s body `b`. -/
@[expose] def procFrame (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Fr :=
  ⟨b, p.throws, procVars Γ p, exitChecks Γ p⟩

/-- Allocation of a reference `v` of class `ty`, turning the heap `h` into `h'`: the
postconditions of the heap API's `Heap.new`, in order. `v` is unallocated in `h`
(`new_fresh`) and allocated in `h'` (`new_allocated`), has tag `ty$Tag` (`new_tag`), every
reference allocated in `h'` is allocated in `h` or is `v` (`new_exactly`, its `o == r` read as
equality of values), `h'` grows `h`
(`new_grows`), and no field changes (`new_noField`). -/
@[expose] def NewObj (f : Fac) (h : SemValue) (ty : TypeName) (v h' : SemValue) : Prop :=
  apiFails f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")) ∧
  apiHolds f [("$h", h'), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")) ∧
  apiHolds f [("$o", v)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst ty)) ∧
  (∀ o, IsOfTy f o refTy →
    apiHolds f [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
    apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) ∨ o = v) ∧
  apiHolds f [("$h", h), ("$h'", h')] (growsT (apiVar "$h") (apiVar "$h'")) ∧
  apiHolds f [("$h", h), ("$h'", h')] (onlyModifiesT (apiVar "$h") (apiVar "$h'") locsNoneT)

/-- A variable write on a Cortex state by the store relation `R` (`InitState` or
`UpdateState`): the store changes as `R` says, and the factory and the heap are kept. -/
@[expose] def CState.WriteVar (R : Store → Core.Expression.Ident → SemValue → Store → Prop)
    (s : CState) (x : Core.Expression.Ident) (v : SemValue) (s' : CState) : Prop :=
  ∃ σ', R s.env.store x v σ' ∧ s' = { s with env := { s.env with store := σ' } }

/-- The base commands at Cortex's state: `EvalCmdStateE` reading and evaluating in the store of
the state, and initializing and updating a variable by `CState.WriteVar`. -/
abbrev EvalCState : Fac → CState → Cmd Core.Expression → CState → Trace Core.Expression → Prop :=
  EvalCmdStateE Core.Expression (fun s => s.env.store)
    (fun f s e => Core.Expression.eval f s.env.store e)
    (CState.WriteVar (InitState Core.Expression)) (CState.WriteVar (UpdateState Core.Expression))

/-- A base command at a Cortex state is the command at its store, by `EvalCmdE`, with the
state after it holding the resulting store, the same factory and the same heap. -/
theorem evalCState_iff {f : Fac} {s : CState} {c : Cmd Core.Expression} {s' : CState}
    {evs : Trace Core.Expression} :
    EvalCState f s c s' evs ↔
      ∃ σ', EvalCmdE Core.Expression f s.env.store c σ' evs ∧
        s' = { s with env := { s.env with store := σ' } } := by
  refine ⟨fun h => ?_, fun ⟨σ', h, hs⟩ => hs ▸ ?_⟩
  · cases h
    all_goals try obtain ⟨σ', hw, rfl⟩ := ‹CState.WriteVar _ _ _ _ _›
    all_goals exact ⟨_, by constructor <;> assumption, rfl⟩
  · cases h <;> constructor <;> first | assumption | exact ⟨_, ‹_›, rfl⟩

/-- The events of a read of the field `r`, declared by `d`, of the reference `v` in the heap
`h`, at metadata `md`: for a field of a reference type, the assumption that the value read is
null or allocated, as `LowerHeap` assumes it after a read. -/
@[expose] def readEvents (Γ : UnorderedProgram) (f : Fac) (h v : SemValue) (r : FieldRef)
    (d : FieldDecl) (md : MD) : Trace Core.Expression :=
  if fieldMonoTy Γ d = refTy then
    [.assume
      { factory := f, store := bindStore [(readHeapVar, h), (readObjVar, v)],
        label := "allocated", expr := eraseExpr Γ (readAllocatedT r), metadata := md }]
  else []

/-- The inputs of `p` of a reference type: those whose type erases to `Ref`. -/
@[expose] def refInputs (Γ : UnorderedProgram) (p : Procedure) : List Core.Expression.Ident :=
  (p.inputs.filter fun (_, t) => match eraseTy Γ t with
    | .forAll [] m => m == refTy
    | _ => false).map Prod.fst

/-- `x == Null || Heap.allocated($heap, x)`: the reference input `x` is null or allocated in
the heap held by `readHeapVar`. -/
@[expose] def entryAllocatedT (x : Core.Expression.Ident) : Expr :=
  nullOrAllocatedT (mkFvar readHeapVar) (mkFvar x.name)

/-- The store `σ₁` of a call to the abstract procedure `p`, from its entry store `σ₀`:
`σ₀` with the globals `p` may write (`writtenGlobals`) and every output of `p`, including an
output that is also an input, havocked at the types of the values they hold, as Core's
`HavocVars`. -/
@[expose] def Havoc (Γ : UnorderedProgram) (f : Fac) (p : Procedure) (σ₀ σ₁ : Store) : Prop :=
  Calls.HavocVars (P := Core.Expression) f σ₀
    ((writtenGlobals Γ p).map Prod.fst ++ p.outputs.map Prod.fst) σ₁

/-- The results of a call of the procedure `p` of a type that erases to `Ref`: its outputs and
the globals it may write (`writtenGlobals`). -/
@[expose] def refResults (Γ : UnorderedProgram) (p : Procedure) : List Core.Expression.Ident :=
  ((p.outputs ++ writtenGlobals Γ p).filter fun (_, t) => match eraseTy Γ t with
    | .forAll [] m => m == refTy
    | _ => false).map Prod.fst

/-- The postcondition events of a call to `p` that is abstract: an assumption per
postcondition, in order, read at the callee's store `σ₁` after its outputs are chosen, with
the entry values of `σ₀` for `old`. -/
@[expose] def assumeEnsuresEvents (Γ : UnorderedProgram) (p : Procedure) (f : Fac)
    (σ₀ σ₁ : Store) : Trace Core.Expression :=
  postEvents Event.assume Γ f
    (postStore (entryOld Γ (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀) σ₁) p.ensures

mutual

/-- One Cortex command: the state after it, which records the exception it throws, and its
events. -/
inductive EvalIRCmd (Γ : UnorderedProgram) :
    CState → IRCmd → CState → Trace Core.Expression → Prop where
  /-- A base command, by the base-command rules at Cortex's state (`EvalCState`) on its
  erasure, whose write is a safe reference. -/
  | baseState {s c s' evs} :
      EvalCState s.env.factory s (eraseCmd Γ c) s' evs →
      (∀ x v, s'.env.store x = some v → s.env.store x ≠ some v → SafeRef s.env.factory s.heap v) →
      EvalIRCmd Γ s (.cmd c) s' evs
  /-- Allocation of any fresh reference of class `ty`, written to a variable that holds a value
  of the reference's type. -/
  | new {s x ty md cd v h' σ'} :
      Γ.findComposite? ty = some cd →
      NewObj s.env.factory s.heap ty v h' →
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v →
      UpdateState Core.Expression s.env.store x v σ' →
      EvalIRCmd Γ s (.new x ty md) { s with env := { s.env with store := σ' }, heap := h' } []
  /-- A field read of an allocated reference, into a variable whose value has the type of the
  value read, as for an assignment. A read of a field of a reference type assumes that the
  value read is null or allocated (`readEvents`). -/
  | readField {s x obj r md v d w σ'} :
      ceval Γ s.env.factory s.env.store obj = some v →
      apiHolds s.env.factory [("$h", s.heap), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      Γ.findField? r = some d →
      apiEval s.env.factory [("$h", s.heap), ("$o", v)]
        (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d)))
        = some w →
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w →
      UpdateState Core.Expression s.env.store x w σ' →
      EvalIRCmd Γ s (.readField x obj r md) { s with env := { s.env with store := σ' } }
        (readEvents Γ s.env.factory s.heap v r d md)
  /-- A field write of an allocated reference, with a value of the field's type that is a
  safe reference. -/
  | writeField {s obj r rhs md v w d h'} :
      ceval Γ s.env.factory s.env.store obj = some v →
      apiHolds s.env.factory [("$h", s.heap), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      ceval Γ s.env.factory s.env.store rhs = some w →
      SafeRef s.env.factory s.heap w →
      Γ.findField? r = some d →
      IsOfTy s.env.factory w (fieldMonoTy Γ d) →
      apiEval s.env.factory [("$h", s.heap), ("$o", v), ("$w", w)]
        (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
          (apiVar "$w")) = some h' →
      EvalIRCmd Γ s (.writeField obj r rhs md) { s with heap := h' } []
  /-- A type test of a reference's class, written to a variable that holds a value of the
  type of the test's Boolean, as for an assignment; it reads no heap. -/
  | instanceOf {s x obj ty md v t mty σ'} :
      LTy.toMonoType? ty = some mty →
      ceval Γ s.env.factory s.env.store obj = some v →
      semDynType Γ s.env.factory v = some t →
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
        (SemValue.ofBool s.env.factory.model.tcInterp (Γ.isSubtypeTy (tcon t) mty)) →
      UpdateState Core.Expression s.env.store x
        (SemValue.ofBool s.env.factory.model.tcInterp (Γ.isSubtypeTy (tcon t) mty)) σ' →
      EvalIRCmd Γ s (.instanceOf x obj ty md) { s with env := { s.env with store := σ' } } []
  /-- A throw of the value of `e`, a safe reference. -/
  | throw {s e md v} :
      ceval Γ s.env.factory s.env.store e = some v →
      SafeRef s.env.factory s.heap v →
      EvalIRCmd Γ s (.throw e md) { s with exn := some v } []
  /-- A call of the procedure `n`. -/
  | call {s lhs n args md s' evs} :
      CallProc Γ s lhs n args md s' evs →
      EvalIRCmd Γ s (.call lhs n args md) s' evs
  /-- A virtual call, dispatched on the class of its receiver; it reads no heap. -/
  | virtualCall {s lhs owner meth r rs md v t s' evs} :
      ceval Γ s.env.factory s.env.store r = some v →
      semDynType Γ s.env.factory v = some t →
      CallProc Γ s lhs (Γ.dispatch owner meth (tcon t)) (r :: rs) md s' evs →
      EvalIRCmd Γ s (.virtualCall lhs owner meth (r :: rs) md) s' evs

/-- A call of the procedure `n` from state `s`. A callee that is not abstract
(`Procedure.isAbstract`) runs its body: the callee's preconditions and the assumptions of the
constraints of its inputs, then its body from its entry frame, then the outputs and globals
copied back. The callee's entry store holds only safe references: its arguments and the values
of the targets of its outputs that are not inputs (`CallFrame`). Each result written to a target has the type of the value
the target holds (`valueOfStoredTy`). An abstract callee, without a body or with an opaque one,
is read by its contract (`CallProc.abstract`). -/
inductive CallProc (Γ : UnorderedProgram) :
    CState → List Core.Expression.Ident → ProcName → List Expr → MD →
      CState → Trace Core.Expression → Prop where
  /-- The callee returned normally. -/
  | normal {s lhs n args md p σ₀ evs sE outs σL σ'} :
      Γ.findProcedure? n = some p →
      p.isAbstract = false →
      CallFrame Γ s.env.factory s.env.store p args lhs σ₀ →
      StoreSafe s.env.factory s.heap σ₀ →
      RunBody Γ p ⟨⟨σ₀, s.env.factory⟩, s.heap, none⟩ evs (.returned sE) →
      lhs.Nodup →
      ReadValues s.env.factory sE.env.store (p.outputs.map Prod.fst) outs →
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store)
        lhs outs →
      UpdateStates s.env.store lhs outs σL →
      GlobalsBack Γ s.env.factory p σL sE.env.store σ' →
      CallProc Γ s lhs n args md { s with env := { s.env with store := σ' }, heap := sE.heap }
        (requiresEvents Γ p md s.env.factory σ₀ ++
          checkEvents Γ (entryChecks Γ p) s.env.factory σ₀ ++ evs ++
            ensuresEvents Γ p.ensures (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ sE)
  /-- The callee ended with the exception `v`. The globals and the results of the outputs
  that are also inputs, the channel of a lowered global, are copied back; the other results
  keep their values. -/
  | raised {s lhs n args md p σ₀ evs sE v σG vals σ'} :
      Γ.findProcedure? n = some p →
      p.isAbstract = false →
      CallFrame Γ s.env.factory s.env.store p args lhs σ₀ →
      StoreSafe s.env.factory s.heap σ₀ →
      RunBody Γ p ⟨⟨σ₀, s.env.factory⟩, s.heap, none⟩ evs (.raised sE v) →
      lhs.Nodup →
      GlobalsBack Γ s.env.factory p s.env.store sE.env.store σG →
      ReadValues s.env.factory sE.env.store ((inoutResults p lhs).map Prod.snd) vals →
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG)
        ((inoutResults p lhs).map Prod.fst) vals →
      UpdateStates σG ((inoutResults p lhs).map Prod.fst) vals σ' →
      CallProc Γ s lhs n args md
        { s with env := { s.env with store := σ' }, heap := sE.heap, exn := some v }
        (requiresEvents Γ p md s.env.factory σ₀ ++
          checkEvents Γ (entryChecks Γ p) s.env.factory σ₀ ++ evs)

  /-- A call of an abstract procedure, without a body or with an opaque one, by its contract,
  as Core's `call_abstract_sem`: its preconditions asserted and the constraints of its inputs
  assumed, as for a call that runs a body, then the globals it may write (`writtenGlobals`)
  and the outputs havocked at the types of the values they hold (`Havoc`), then its
  postconditions assumed. The heap becomes any well-tagged, closed heap that keeps the references the caller's heap allocates:
  a `modifies` clause frames globals only, and the heap stays open whatever the clause, but the
  callee, library code, neither frees nor forges a reference. The callee's store after the
  havoc holds only safe references in the new heap (`StoreSafe`), so its results are `Null` or
  allocated. As for a call that runs a body, the callee's entry store holds only safe references
  in the caller's heap. Each result written to a target has the type of the value the target
  holds (`valueOfStoredTy`). -/
  | abstract {s lhs n args md p σ₀ σ₁ outs σL σ' h'} :
      Γ.findProcedure? n = some p →
      p.isAbstract = true →
      CallFrame Γ s.env.factory s.env.store p args lhs σ₀ →
      StoreSafe s.env.factory s.heap σ₀ →
      Havoc Γ s.env.factory p σ₀ σ₁ →
      IsOfTy s.env.factory h' heapTy →
      WellTagged Γ s.env.factory h' →
      (∀ o, IsOfTy s.env.factory o refTy →
        apiHolds s.env.factory [("$h", s.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
        apiHolds s.env.factory [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))) →
      StoreSafe s.env.factory h' σ₁ →
      HeapClosed Γ s.env.factory h' →
      lhs.Nodup →
      ReadValues s.env.factory σ₁ (p.outputs.map Prod.fst) outs →
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store)
        lhs outs →
      UpdateStates s.env.store lhs outs σL →
      GlobalsBack Γ s.env.factory p σL σ₁ σ' →
      CallProc Γ s lhs n args md { s with env := { s.env with store := σ' }, heap := h' }
        (requiresEvents Γ p md s.env.factory σ₀ ++
          checkEvents Γ (entryChecks Γ p) s.env.factory σ₀ ++
          assumeEnsuresEvents Γ p s.env.factory σ₀ σ₁)

/-- A run of the body of `p` from its entry state `s₀` to a normal return or an
exception. -/
inductive RunBody (Γ : UnorderedProgram) :
    Procedure → CState → Trace Core.Expression → RunResult → Prop where
  /-- The body returned normally. -/
  | returned {p b s₀ evs sE} :
      p.body = some b →
      ReflTransTrace (StepCortex Γ (EvalIRCmd Γ))
        (.atBlock ((procFrame Γ p b).cfg Γ) b.cfg.entry s₀) evs (.returned sE) →
      RunBody Γ p s₀ evs (.returned sE)
  /-- The body ended with the exception `v`. -/
  | raised {p b s₀ evs sE v} :
      p.body = some b →
      ReflTransTrace (StepCortex Γ (EvalIRCmd Γ))
        (.atBlock ((procFrame Γ p b).cfg Γ) b.cfg.entry s₀) evs (.raised sE v) →
      RunBody Γ p s₀ evs (.raised sE v)

end

/-! ## Procedure executions -/

/-- A configuration of the execution of a procedure: its body running in the configuration `c`,
with the postconditions `ens`, the inputs `ins` and the outputs `outs` of the procedure and its
entry store `σ₀`, or the end of a procedure that returned normally, in the environment `ρ`. -/
inductive ProcConfig where
  /-- The body runs in the configuration `c`. -/
  | running (ens : List Postcondition) (ins outs : List Core.Expression.Ident) (σ₀ : Store)
      (c : CConfig)
  /-- The procedure returned normally, its postconditions asserted. -/
  | done (ρ : Imperative.Env Core.Expression)

/-- The environment of a procedure configuration. -/
@[expose] def ProcConfig.getEnv : ProcConfig → Imperative.Env Core.Expression
  | .running _ _ _ _ c => c.getEnv
  | .done ρ => ρ

/-- One step of the execution of a procedure: a step of its body (`StepCortex`), or, once the
body returned normally, the assertions of the postconditions (`ensuresEvents`), as a call
asserts them. A body that ended with an exception has no step: the procedure ends abruptly,
without its postconditions. -/
inductive StepProc (Γ : UnorderedProgram)
    (EvalCmd : CState → IRCmd → CState → Trace Core.Expression → Prop) :
    ProcConfig → Trace Core.Expression → ProcConfig → Prop where
  /-- A step of the body. -/
  | body {ens ins outs σ₀ c evs c'} :
      StepCortex Γ EvalCmd c evs c' →
      StepProc Γ EvalCmd (.running ens ins outs σ₀ c) evs (.running ens ins outs σ₀ c')
  /-- The body returned normally: the postconditions are asserted. -/
  | ret {ens ins outs σ₀ s} :
      StepProc Γ EvalCmd (.running ens ins outs σ₀ (.returned s))
        (ensuresEvents Γ ens ins outs σ₀ s) (.done s.env)

/-- A base command, by `EvalCmdE` on its erasure, whose write is a safe reference; the heap is
unchanged. -/
theorem EvalIRCmd.base {Γ : UnorderedProgram} {s : CState} {c : Cmd Core.Expression} {σ' : Store}
    {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression s.env.factory s.env.store (eraseCmd Γ c) σ' evs)
    (hsafe : ∀ x v, σ' x = some v → s.env.store x ≠ some v → SafeRef s.env.factory s.heap v) :
    EvalIRCmd Γ s (.cmd c) { s with env := { s.env with store := σ' } } evs :=
  .baseState (evalCState_iff.2 ⟨σ', h, rfl⟩) hsafe

end -- public section

end Cortex.Sem
