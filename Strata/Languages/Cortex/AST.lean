/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Procedure
public import Strata.Languages.Core.Expressions
public import Strata.Languages.Cortex.Expression
public import Strata.DL.Lambda.TypeConstructor
public import Strata.DL.Lambda.TypeFactory
public import Std.Data.HashMap

namespace Cortex

public section

open Imperative

abbrev ProcName := String
abbrev Label := String

abbrev Expr := LocExpr
abbrev MD := MetaData CortexExpression

structure FieldDecl where
  name : FieldName
  ty : Core.Expression.Ty

structure CompositeDecl where
  name : TypeName
  extending : List TypeName
  fields : List FieldDecl
  /-- The composite's dispatch table: an entry `(called, target)` makes a virtual call that names procedure `called`
  run `target` on an object of the composite, or of a subtype without a nearer entry for the call
  (`UnorderedProgram.dispatchTargets`). -/
  selects : List (ProcName × ProcName) := []
  /-- Facts a frontend records about the type, which Cortex keeps but does not interpret. -/
  md : MD := .empty

/-- The type `Array elem` of the arrays whose elements have type `elem`. It is built in: a
program uses it for any element type, an array type included, without declaring it. The
element type identifies the array type: for constrained types `a` and `b` over one base type,
`Array a`, `Array b` and the array type of the base type are three different types. -/
@[expose] def arrayTy (elem : Lambda.LMonoTy) : Lambda.LMonoTy := .tcons "Array" [elem]

/-- The element type of an array type. -/
@[expose] def arrayElem? : Lambda.LMonoTy → Option Lambda.LMonoTy
  | .tcons "Array" [elem] => some elem
  | _ => none

structure ConstrainedDecl where
  name : TypeName
  base : Core.Expression.Ty
  binder : Core.Expression.Ident
  constraint : Expr
  free : Bool := false
  witness : Option Expr := none
  /-- The reference type, a composite or an array type, that the type stands for as the element
  type of an array type. The elements of an `Array name` are values of `base` that hold a
  reference to an object of type `component` or to none, such as the values of a datatype with
  a constructor for no reference. Subtyping between array types (`isSubtypeTy`) and the store
  check (`instanceOfComponent`) take `component` for the element type. -/
  component : Option Lambda.LMonoTy := none
  /-- The property summary of the assertion that a value meets the constraint, such as "the
  reference is not null", in place of a generic one (`constraintMd`). -/
  summary : Option String := none

/-- The metadata of the assertion that a value meets the constraint of the constrained type `t` of
`cs`: `md`, with the type's property summary (`ConstrainedDecl.summary`) where it has one and `md`
has none. -/
@[expose] def constraintMd (cs : List ConstrainedDecl) (t : String) (md : MD) : MD :=
  match (cs.find? (·.name == t)).bind (·.summary), md.getPropertySummary with
  | some s, none => md.pushElem Imperative.MetaData.propertySummary (.msg s)
  | _, _ => md

inductive CastMode where
  | check
  | assume
  deriving DecidableEq, Repr, Inhabited

inductive IRCmd where
  | cmd (c : Cmd CortexExpression)
  | cast (lhs : Core.Expression.Ident) (ty : TypeName) (e : Expr) (mode : CastMode) (md : MD)
  /-- Allocates an object of the class `ty` into `lhs` and sets its fields in one step: each
  field `f` listed in `inits` to the value of its expression, evaluated before the allocation,
  and every other field to an arbitrary value of its erased type. -/
  | new (lhs : Core.Expression.Ident) (ty : TypeName) (inits : List (FieldRef × Expr)) (md : MD)
  /-- Sets `lhs` to whether the type of the object that `obj` refers to is a subtype of `ty`,
  a composite or an array type. -/
  | instanceOf (lhs : Core.Expression.Ident) (obj : Expr) (ty : Core.Expression.Ty) (md : MD)
  /-- Allocates an array of type `Array elemTy` with `len` elements, each an arbitrary value of
  the erased element type that keeps the heap closed. `elemTy` must be inhabited (the relation's
  `ElemInhabited`). A negative `len` is a failed check. The Cortex interpreters give each element
  the default value of `elemTy`'s base type, which for a constrained `elemTy` is not its witness:
  such a run is not one of the relation's. -/
  | newArray (lhs : Core.Expression.Ident) (elemTy : Core.Expression.Ty) (len : Expr) (md : MD)
  /-- Reads the element at `index`, an `int`. `elemTy` is the element type that the command
  reads the array at, the erased locations of the elements being those of `elemTy` (a covariant
  array shares them). The front end guarantees that the type of the array that `arr` refers to
  is a subtype of `Array elemTy`; no check enforces it. An index outside the array is a failed
  check, after which the command reads the value the heap holds at the index. -/
  | readElem (lhs : Core.Expression.Ident) (arr : Expr) (index : Expr) (elemTy : Core.Expression.Ty) (md : MD)
  /-- Writes the element at `index`, with the conventions of `readElem`. -/
  | writeElem (arr : Expr) (index : Expr) (rhs : Expr) (elemTy : Core.Expression.Ty) (md : MD)
  /-- Reads the number of elements, an `int` that is fixed when the array is allocated. -/
  | arrayLength (lhs : Core.Expression.Ident) (arr : Expr) (md : MD)
  /-- Sets `lhs` to whether the type of the object that `obj` refers to is a subtype of the
  element type of the array that `arr` refers to. The element type is that of the array's own
  type, whatever the type of the variable that holds the array, and its `component` when it
  is a constrained type that has one (`UnorderedProgram.componentOf`). The test is `true` when
  `obj` is `Null`, and `false` for an array whose element type is not a reference type and has
  no component. -/
  | instanceOfComponent (lhs : Core.Expression.Ident) (obj : Expr) (arr : Expr) (md : MD)
  | call (lhs : List Core.Expression.Ident) (proc : ProcName) (args : List Expr) (md : MD)
  | virtualCall (lhs : List Core.Expression.Ident) (owner : TypeName) (method : String) (args : List Expr)
      (md : MD)
  | throw (exn : Expr) (md : MD)
  /-- An unspecified value of type `ty`, the same in a run for the same `tag` and key values: a value the
  language leaves to the implementation, such as a hash. Each key comes with its type, and may itself be
  an unspecified value; `UnorderedProgram.checkOpaque` gives the types a tag may have. The interpreter
  decides only `==` and `!=` between two values of one tag whose keys are equal (`Interp.opaqueValue`); on the
  routes to Core it is an uninterpreted function of the keys, one per tag. -/
  | opaque (lhs : Core.Expression.Ident) (ty : Core.Expression.Ty) (tag : String)
      (keys : List (Expr × Core.Expression.Ty)) (md : MD)
  /-- Records the current state, its store and its heap, under the label `label`: a later
  annotation of the same body reads it with the time stamp `custom label`. -/
  | snapshot (label : String) (md : MD)

/-- A read of the field `field` of the object that `obj` refers to, into `lhs`: the assignment of the
value of the field location. -/
@[expose] def IRCmd.readField (lhs : Core.Expression.Ident) (obj : Expr) (field : FieldRef)
    (md : MD) : IRCmd :=
  .cmd (.set (.var lhs) (.det (.read LocExpr.loc (.field obj field) none)) md)

/-- The variable, the object, the field and the metadata of a command that assigns a field read
to a variable. -/
@[expose] def IRCmd.fieldRead? : IRCmd → Option (Core.Expression.Ident × Expr × FieldRef × MD)
  | .cmd (.set (.var x) (.det (.read _ (.field o f) _)) md) => some (x, o, f, md)
  | _ => none

/-- A write to the field `field` of the object that `obj` refers to: the assignment to the field location. -/
@[match_pattern, expose] def IRCmd.writeField (obj : Expr) (field : FieldRef) (rhs : Expr) (md : MD) : IRCmd :=
  .cmd (.set (.field obj field) (.det rhs) md)

structure Handler where
  covered : List Label
  catchType : Option TypeName
  binder : Core.Expression.Ident
  target : Label
  md : MD

abbrev ExnTable := List Handler

structure LoopInvariants where
  header : Label
  invariants : List (String × Expr)
  mds : List MD := []

structure Body where
  cfg : DetCFG CortexExpression IRCmd
  handlers : ExnTable
  /-- An opaque body is not run by a call: a call of its procedure takes the procedure's
  contract, as for a procedure without a body, as Core's opaque bodies. -/
  isOpaque : Bool := false
  invariants : List LoopInvariants := []

/-- A precondition over a procedure's inputs: checked at each call, with the
call's location and this precondition's property summary, and assumed by the
body. -/
structure Precondition where
  cond : Expr
  md : MD := .empty
  /-- A free precondition is assumed at a call and not checked, as Core's `free requires`. -/
  free : Bool := false

/-- A postcondition, checked when its procedure returns normally, with this
postcondition's location and property summary. Its condition reads the outputs and
the globals at return, an input that is not an output at entry, and `old x` (the
variable `CoreIdent.mkOld x`) at entry for a global or an input and output `x`. -/
structure Postcondition where
  label : String
  cond : Expr
  md : MD := .empty
  /-- A free postcondition is assumed after a call that takes the contract, and not checked
  at a return, as Core's `free ensures`. -/
  free : Bool := false

/-- The labels under which postconditions with the labels `labels` reach Core: the empty label
of the postcondition at index `i` becomes `ensures_i`, as the precondition at index `i` is named
`requires_i`, and a non-empty label is kept. -/
@[expose] def postconditionLabels (labels : List String) : List String :=
  labels.zipIdx.map fun (l, i) => if l.isEmpty then s!"ensures_{i}" else l

structure Procedure where
  name : ProcName
  inputs : List (Core.Expression.Ident × Core.Expression.Ty)
  outputs : List (Core.Expression.Ident × Core.Expression.Ty)
  throws : Option TypeName
  body : Option Body
  md : MD := .empty
  requires : List Precondition := []
  /-- Whether the procedure models code that Strata does not see, such as a library method:
  its contract is a model of that code. The lowering to Core marks every call to it
  (`Core.externalAssumePrefix`), so a counterexample through the call is not reported as a
  failure, and leaves out its body, which is a model too: only a consumer that runs the program,
  such as the interpreter, uses it. A procedure that is not external, such as a primitive of the
  API, means exactly its contract, with or without a body. -/
  external : Bool := false
  ensures : List Postcondition := []
  /-- The globals the procedure may write, as Core's `spec.modifies`: every global when absent,
  none when empty. `LowerGlobals` checks that a body keeps it. -/
  modifies : Option (List Core.Expression.Ident) := none

/-- A function whose body may read state: fields and elements of the heap, and the globals
`globals`. The erasure makes it the heap-explicit Core function `f$heap(h, g₁, …, gₙ, formals)`
(`StateFunc.heapName`), with the heap and the globals as leading parameters, and a call of it
the application of that function to the heap and the globals at the call's stamp. -/
structure StateFunc where
  name : String
  /-- The formals, with their types. -/
  inputs : List (Core.CoreIdent × Lambda.LMonoTy)
  output : Lambda.LMonoTy
  /-- The globals the body reads, and those that the functions it calls read, at their types. -/
  globals : List (Core.CoreIdent × Lambda.LMonoTy) := []
  body : Expr

/-- The name `f$heap` of the heap-explicit Core function of a function that reads state. -/
@[expose] def StateFunc.heapName (f : StateFunc) : String := f.name ++ "$heap"

structure UnorderedProgram where
  composites : List CompositeDecl
  /-- Whether `Array S` is a subtype of `Array T` for a reference type `S` that is a subtype
  of another one `T`, and for element types `S` and `T` whose components are so related
  (`isSubtypeTy`). -/
  covariantArrays : Bool := false
  /-- The composites that every array type is a subtype of. -/
  arrayParents : List TypeName := []
  constrained : List ConstrainedDecl := []
  globals : List (Core.Expression.Ident × Core.Expression.Ty) := []
  globalInit : List (Cmd CortexExpression) := []
  datatypes : List (Lambda.LDatatype Unit) := []
  opaqueTypes : List TypeConstructor := []
  functions : List (Lambda.LFunc Core.CoreLParams) := []
  /-- The functions whose bodies may read state (`StateFunc`). -/
  stateFunctions : List StateFunc := []
  procedures : List Procedure

/-- The function that reads state named `n`. -/
@[expose] def UnorderedProgram.findStateFunc? (p : UnorderedProgram) (n : String) :
    Option StateFunc :=
  p.stateFunctions.find? (·.name == n)

/-- A program without state-reading functions finds none. -/
theorem UnorderedProgram.findStateFunc?_eq_none {p : UnorderedProgram} (h : p.stateFunctions = [])
    (n : String) : p.findStateFunc? n = none := by
  simp [UnorderedProgram.findStateFunc?, h]

inductive OrderedDecl where
  | datatypes (ds : List (Lambda.LDatatype Unit))
  | opaqueType (tc : TypeConstructor)
  | function (f : Lambda.LFunc Core.CoreLParams)
  | procedure (p : Procedure)

structure OrderedProgram where
  decls : List OrderedDecl
  /-- The class declarations, which the semantics reads and the translation to Core skips. -/
  composites : List CompositeDecl := []

inductive Program where
  | unordered (p : UnorderedProgram)
  | ordered (p : OrderedProgram)

@[expose] def UnorderedProgram.findComposite? (p : UnorderedProgram) (n : TypeName) : Option CompositeDecl :=
  p.composites.find? (·.name == n)

@[expose] def UnorderedProgram.findProcedure? (p : UnorderedProgram) (n : ProcName) : Option Procedure :=
  p.procedures.find? (·.name == n)

@[expose] def UnorderedProgram.findField? (p : UnorderedProgram) (f : FieldRef) : Option FieldDecl :=
  (p.findComposite? f.owner).bind fun c => c.fields.find? (·.name == f.field)

@[expose] def UnorderedProgram.parents (p : UnorderedProgram) (n : TypeName) : List TypeName :=
  ((p.findComposite? n).map (·.extending)).getD []

@[expose] def UnorderedProgram.isSubtype (p : UnorderedProgram) (sub sup : TypeName) : Bool :=
  go (p.composites.length + 1) [sub]
where
  go : Nat → List TypeName → Bool
    | 0, _ => false
    | _, [] => false
    | fuel + 1, frontier => frontier.contains sup || go fuel (frontier.flatMap p.parents).eraseDups

/-- The parents of each composite of `p` in a hash map, as `UnorderedProgram.parents` gives them:
the first composite of a name gives its parents. -/
def UnorderedProgram.parentsMap (p : UnorderedProgram) : Std.HashMap TypeName (List TypeName) :=
  p.composites.foldr (fun c m => m.insert c.name c.extending) {}

/-- `UnorderedProgram.isSubtype.go` with the parents of a composite read from `pm`. -/
def isSubtypeBy (pm : Std.HashMap TypeName (List TypeName)) (sup : TypeName) :
    Nat → List TypeName → Bool
  | 0, _ => false
  | _, [] => false
  | fuel + 1, frontier => frontier.contains sup ||
      isSubtypeBy pm sup fuel (frontier.flatMap fun n => pm[n]?.getD []).eraseDups

/-- The types that the search of `isSubtypeBy pm _ fuel frontier` visits, each frontier in turn:
the supertypes it can find. -/
def reachBy (pm : Std.HashMap TypeName (List TypeName)) : Nat → List TypeName → List TypeName
  | 0, _ => []
  | _, [] => []
  | fuel + 1, frontier =>
    frontier ++ reachBy pm fuel (frontier.flatMap fun n => pm[n]?.getD []).eraseDups

/-- The search of `isSubtypeBy` finds `sup` exactly when `sup` is a type it visits
(`reachBy`), so the visited types, computed once, answer the search for every `sup`. -/
theorem isSubtypeBy_eq_reach (pm : Std.HashMap TypeName (List TypeName)) (sup : TypeName) :
    ∀ fuel frontier, isSubtypeBy pm sup fuel frontier = (reachBy pm fuel frontier).contains sup
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, n :: ns => by
    simp only [isSubtypeBy, reachBy, List.contains_append, isSubtypeBy_eq_reach pm sup fuel]

/-- `parentsMap` gives the parents of `UnorderedProgram.parents`. -/
private theorem parentsMap_getD (p : UnorderedProgram) (n : TypeName) :
    p.parentsMap[n]?.getD [] = p.parents n := by
  unfold UnorderedProgram.parentsMap UnorderedProgram.parents UnorderedProgram.findComposite?
  induction p.composites with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons]
    by_cases h : c.name = n
    · simp [h]
    · simp [beq_eq_false_iff_ne.2 h, ih]

/-- Subtyping between composites is `isSubtypeBy` over `parentsMap`, which reads the parents of a
composite in a time independent of the number of composites. -/
theorem UnorderedProgram.isSubtype_eq_by (p : UnorderedProgram) (sub sup : TypeName) :
    p.isSubtype sub sup = isSubtypeBy p.parentsMap sup (p.composites.length + 1) [sub] := by
  suffices h : ∀ n l, isSubtypeBy p.parentsMap sup n l = UnorderedProgram.isSubtype.go p sup n l
    from (h _ _).symm
  intro n
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    cases l <;> simp only [isSubtypeBy, UnorderedProgram.isSubtype.go, ih, parentsMap_getD]

/-- The base type and the `component` of the constrained type that `t` names, when it has a
component. -/
@[expose] def UnorderedProgram.component? (p : UnorderedProgram) :
    Lambda.LMonoTy → Option (Core.Expression.Ty × Lambda.LMonoTy)
  | .tcons n [] => (p.constrained.find? (·.name == n)).bind fun c => c.component.map (c.base, ·)
  | _ => none

/-- The reference type that the element type `t` stands for: the `component` of the constrained
type that `t` names, and `t` itself when it names none with a component. -/
@[expose] def UnorderedProgram.componentOf (p : UnorderedProgram) (t : Lambda.LMonoTy) : Lambda.LMonoTy :=
  ((p.component? t).map (·.2)).getD t

/-- The number of array types around the innermost element type of `t`. -/
@[expose] def arrayDepth : Lambda.LMonoTy → Nat
  | .tcons "Array" [elem] => arrayDepth elem + 1
  | _ => 0

/-- Whether an object of type `sub` is one of type `sup`. A composite is a subtype of the
composites it extends, and every array type of `arrayParents` and of what they extend. An
array type is a subtype of itself and, with `covariantArrays`, `Array S` is one of `Array T`
when `S` is one of `T`. Only reference types have a subtype other than themselves, so an array
of any other element type is a subtype of no other array type.

Element types with a `component` are compared by their components: `Array S` is an `Array T`
when both are constrained types over one base type and the component of `S` is a subtype of
the component of `T`. An element type with a component and one without are unrelated, since
their elements are different values.

Each step into an element type takes off one array type of `sub` or of a component, so the
fuel is the number of array types in them. It runs out only when a component refers back to
its own type, and then the answer is `false`. -/
@[expose] def UnorderedProgram.isSubtypeTy (p : UnorderedProgram) (sub sup : Lambda.LMonoTy) : Bool :=
  go (arrayDepth sub + ((p.constrained.filterMap (·.component)).map arrayDepth).sum) sub sup
where
  go : Nat → Lambda.LMonoTy → Lambda.LMonoTy → Bool
    | fuel + 1, .tcons "Array" [s], .tcons "Array" [t] =>
      s == t || (p.covariantArrays &&
        match p.component? s, p.component? t with
        | some (bs, cs), some (bt, ct) => bs == bt && go fuel cs ct
        | none, none => go fuel s t
        | _, _ => false)
    | _, .tcons "Array" [_], .tcons c [] => p.arrayParents.any (p.isSubtype · c)
    | _, .tcons s [], .tcons t [] => p.isSubtype s t
    | _, _, _ => false

@[expose] def implName (c : TypeName) (method : String) : ProcName := s!"{c}${method}"

@[expose] def UnorderedProgram.ancestors (p : UnorderedProgram) (n : TypeName) : List TypeName :=
  go (p.composites.length + 1) (p.parents n).eraseDups []
where
  go : Nat → List TypeName → List TypeName → List TypeName
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, frontier, seen =>
      let seen := seen ++ frontier.filter (!seen.contains ·)
      go fuel ((frontier.flatMap p.parents).eraseDups.filter (!seen.contains ·)) seen

@[expose] def UnorderedProgram.overriders (p : UnorderedProgram) (owner : TypeName) (method : String) : List TypeName :=
  let ds := p.composites.filter fun c =>
    c.name != owner && (p.ancestors c.name).contains owner &&
      (p.findProcedure? (implName c.name method)).isSome
  (ds.map (·.name)).mergeSort fun a b => (p.ancestors a).length ≥ (p.ancestors b).length

/-- The procedures a virtual call of `owner`'s `method` may run, each with the composite whose objects run it, in the
order dispatch tries them: the call's entries in the composites' dispatch tables, those of composites with more
ancestors first, in declaration order among equals; then those of the overriders (`overriders`) that are not one of a
tabled composite, whose entry takes their objects. -/
@[expose] def UnorderedProgram.dispatchTargets (p : UnorderedProgram) (owner : TypeName) (method : String) :
    List (TypeName × ProcName) :=
  let tabled := (p.composites.filterMap fun c => (c.selects.lookup (implName owner method)).map (c.name, ·)).mergeSort
    fun a b => (p.ancestors a.1).length ≥ (p.ancestors b.1).length
  let named := (p.overriders owner method).filter fun d => !tabled.any fun (t, _) => p.isSubtype d t
  tabled ++ named.map fun d => (d, implName d method)

/-- The procedure a virtual call of `owner`'s `method` runs on an object of type `dyn`: the first of `dispatchTargets`
whose composite `dyn` is one of, else `owner`'s. -/
@[expose] def UnorderedProgram.dispatch (p : UnorderedProgram) (owner : TypeName) (method : String)
    (dyn : Lambda.LMonoTy) : ProcName :=
  match (p.dispatchTargets owner method).find? fun (d, _) => p.isSubtypeTy dyn (.tcons d []) with
  | some (_, target) => target
  | none => implName owner method

@[expose] def UnorderedProgram.virtualTargets (p : UnorderedProgram) (owner : TypeName) (method : String) :
    List ProcName :=
  implName owner method :: (p.dispatchTargets owner method).map (·.2)

@[expose] def IRCmd.callees (p : UnorderedProgram) : IRCmd → List ProcName
  | .call _ q _ _ => [q]
  | .virtualCall _ o m _ _ => p.virtualTargets o m
  | _ => []

@[expose] def IRCmd.isVirtualCall : IRCmd → Bool
  | .virtualCall .. => true
  | _ => false

@[expose] def IRCmd.md : IRCmd → MD
  | .cmd (.init _ _ _ md) | .cmd (.set _ _ md) | .cmd (.assert _ _ md) | .cmd (.assume _ _ md)
  | .cmd (.cover _ _ md) => md
  | .cast _ _ _ _ md | .new _ _ _ md | .instanceOf _ _ _ md
  | .call _ _ _ md | .virtualCall _ _ _ _ md | .throw _ md => md
  | .newArray _ _ _ md | .readElem _ _ _ _ md | .writeElem _ _ _ _ md | .arrayLength _ _ md
  | .instanceOfComponent _ _ _ md => md
  | .opaque _ _ _ _ md | .snapshot _ md => md

@[expose] def Body.hasVirtualCall (b : Body) : Bool :=
  b.cfg.blocks.any fun (_, blk) => blk.cmds.any IRCmd.isVirtualCall

@[expose] def UnorderedProgram.hasVirtualCall (p : UnorderedProgram) : Bool :=
  p.procedures.any (·.body.any Body.hasVirtualCall)

/-- Whether `h` catches a thrown object of type `ty`. -/
@[expose] def Handler.catches (p : UnorderedProgram) (h : Handler) (ty : Lambda.LMonoTy) : Bool :=
  match h.catchType with
  | none => true
  | some c => p.isSubtypeTy ty (.tcons c [])

@[expose] def Body.handlerFor? (p : UnorderedProgram) (b : Body) (l : Label) (ty : Lambda.LMonoTy) :
    Option Handler :=
  b.handlers.find? fun h => h.covered.contains l && h.catches p ty

@[expose] def Body.checkHandlers (p : UnorderedProgram) (b : Body) : Except String Unit := do
  let labels := b.cfg.labels
  for h in b.handlers do
    unless labels.contains h.target do
      throw s!"exception handler target '{h.target}' is not a block"
    for l in h.covered do
      unless labels.contains l do
        throw s!"exception handler covers unknown block '{l}'"
    if let some t := h.catchType then
      unless (p.findComposite? t).isSome do
        throw s!"exception handler catches unknown type '{t}'"

@[expose] def UnorderedProgram.checkHandlers (p : UnorderedProgram) : Except String Unit :=
  p.procedures.forM fun proc => match proc.body with
    | some b => b.checkHandlers p
    | none => pure ()

/-- Each tag of the `opaque` commands of `ps`, with the key types and the value type of its first command. -/
@[expose] def opaqueSigs (ps : List Procedure) : List (String × List Core.Expression.Ty × Core.Expression.Ty) :=
  let uses := ps.flatMap fun p => ((p.body.map (·.cfg.blocks)).getD []).flatMap fun (_, blk) =>
    blk.cmds.filterMap fun | .opaque _ ty tag keys _ => some (tag, keys.map (·.2), ty) | _ => none
  uses.foldl (fun sigs s => if (sigs.lookup s.1).isSome then sigs else sigs ++ [s]) []

/-- Whether `ty` may be the value type of an `opaque` command. The interpreter's unspecified value is a constructor's
application (`Interp.opaqueValue`): Core decides it differs from another constructor's, such as a reference, and no
branch or check takes it as a Boolean. -/
@[expose] def opaqueValueTy (ty : Lambda.LTy) : Bool :=
  ty matches .forAll [] .int | .forAll [] .real | .forAll [] .string | .forAll [] .cpString | .forAll [] .u16String
    | .forAll [] .u8String | .forAll [] .u32String | .forAll [] (.bitvec _)

/-- The `opaque` commands of a tag have the same key and value types, and the value type is the type of the variable
the command sets, one that `opaqueValueTy` admits. A variable of a constrained type would need its constraint checked,
which no pass does after an `opaque` command. -/
@[expose] def UnorderedProgram.checkOpaque (p : UnorderedProgram) : Except String Unit := do
  let sigs := opaqueSigs p.procedures
  for proc in p.procedures do
    let blocks := (proc.body.map (·.cfg.blocks)).getD []
    let declared := proc.inputs ++ proc.outputs ++ p.globals ++ blocks.flatMap fun (_, blk) =>
      blk.cmds.filterMap fun | .cmd (.init x ty _ _) => some (x, ty) | _ => none
    for (_, blk) in blocks do
      for c in blk.cmds do
        let .opaque x ty tag keys _ := c | continue
        unless opaqueValueTy (ty : Lambda.LTy) do
          throw s!"'{proc.name}': opaque '{tag}' has type {Std.format (ty : Lambda.LTy)}, \
            not int, real, a string type or a bitvector type"
        if let some t := declared.lookup x then
          unless t == ty do
            throw s!"'{proc.name}': opaque '{tag}' gives {x.name}, of type {Std.format (t : Lambda.LTy)}, \
              a value of type {Std.format (ty : Lambda.LTy)}"
        unless sigs.lookup tag == some (keys.map (·.2), ty) do
          throw s!"'{proc.name}': opaque '{tag}' is used with two signatures"

end

end Cortex
