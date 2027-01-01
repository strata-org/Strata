/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.HeapApi
import Strata.Languages.Core.ProgramType
public import Strata.DL.Lambda.LExprTraversal
public import Strata.DL.Lambda.LExprWF

/-! # `heapWellFormed`: the abstract heap form's checks

A heap layout may represent the heap differently from the concrete source (the
monolithic row the elaboration installs), as long as the program cannot tell:
`heapWellFormed` rejects the programs that could, for example by
comparing two whole heaps. It never changes a program; it accepts it as is or reports
errors. `concreteClientErrors` is the entry point: the concrete elaboration runs it
on every admitted client (`heapWellFormed` exists only as the prefix of the messages).
An admitted program follows four rules, each named in the errors it reports.
Rule 4 alone is enforced later, by the optional per-field split on the programs it
transforms; the other three hold of every admitted client:

1. **Heap only through the API:** a heap appears only as an argument of an API operation, a
   user function or a procedure, or as the value assigned to a heap variable, and it is
   there a heap variable, the `old` value of one, or a chain of `Heap.write`s on one. So
   there is no `h == h0`: to say two heaps agree, write
   `Heap.onlyModifies(a, b, Locs.none()) && Heap.grows(a, b) && Heap.grows(b, a)`. There is
   no heap `out` parameter that is not `inout`, and no heap inside a datatype, a synonym, a
   field, a variable that is not a heap, or a function's result or other parameters.
   Polymorphic operations cannot be instantiated at `Heap` or containers of heaps. No axiom
   binds a heap; the free heap parameter of an axiom attached to a function counts as a
   heap binder. A lemma may bind heaps: it is proved, never assumed. A procedure may take
   several heaps and declare heap locals; any heap variable may be assigned a heap, and
   `havoc h` assigns it an arbitrary one. Core's own rules apply: an input changes only if
   it is `inout`, and `old h` exists only for an `inout` heap `h`.
2. **Fields are API-only:** a program declares fields as `const C.f : Field T`, monomorphic
   (a `function C.f<T>() : Field T` is not a field). A field appears only as the field
   argument of `Heap.read`, `Heap.write` or `Field.id`; a field id appears only as
   `Field.id(C.f)` in a `Locs` argument. There are no field or `FieldId` variables,
   parameters, results, quantifiers, comparisons or constants, and no axiom applies
   `Field.id`, directly or through a function. Core generates the ids: distinct fields have
   distinct ids, and there are further ids of fields the program does not declare.
3. **Reserved names:** no name the program introduces starts with `$__`: no declaration,
   type parameter, parameter, local variable, datatype constructor or argument, or variable
   bound by a quantifier or a lambda. No field and no procedure heap variable contains `#`.
   The layouts name their declarations `$__heap.…`, and the per-field split names its
   local components `$__heap#<heap>#<field>` and its temporaries `$__heap#$__…`; a program
   name of either shape would collide with one of them, and the layouts would then report
   only a duplicate-name or type error on their output.
4. **Checks in heap operands** (checked only by the per-field split): membership, subset,
   comparison with a footprint constructor, `Heap.onlyModifies` and `Heap.write` may discard
   or guard an operand during lowering. Their operands must use functions known to have no
   preconditions, and cannot call the current recursive group, whether or not its functions
   take a heap. Bind the checked result first, with `var y : T := e` or `have y : T = e in
   …`, to retain its source obligation.

No axiom binds a heap because a binder over `Heap` ranges over every heap of the encoding,
including heaps no run reaches: a monolithic heap wraps an arbitrary `Map Ref bool`
allocation table. A fact true of every reachable heap can therefore be false of the
encoding: an axiom that every heap has a free non-null reference is refuted by a heap
wrapping an all-true table, so the axiom set is inconsistent and every check holds
vacuously. Prove such a fact as a lemma, or state it of the current heap.

The heaps a procedure starts from — the entry heap, a heap after `havoc`, an uninitialized
heap local, a heap returned by a call to a procedure without a contract — are each any heap
of the encoding, including one whose table marks every reference allocated. Over such heaps
an assert is only harder to prove. A cover and a true fact about free references are not:
`cover forall r : Ref :: r != Ref.null ==> Heap.allocated(h, r)` over the entry heap is
reported covered by z3 under `smt.mbqi=true`, though no run allocates every reference;
`assert exists r : Ref :: r != Ref.null && !Heap.allocated(h, r)` holds in every run, yet
the solver can answer it with a counterexample whose table is all true; and
`assert !Locs.subset(Locs.unallocated(h), Locs.object(Ref.null))` holds in every run but
cannot be proved. An assumption that the heap keeps infinitely many free references at every
tag would exclude those heaps; Core does not assume it. A cover reported covered over such a
heap is therefore not certified: the cover above is covered over the entry heap, after
`havoc h`, over an uninitialized heap local and in a spelling guarded by a select that is
true at every reference, and is never reported uncovered after a call to a procedure without
a contract.

Quantifiers over `Ref` are the client's to write, guarded or not. One who assumes a fact
no admissible heap satisfies — a full reference pool, say — gets a program whose later
`Heap.new` has no fresh reference to assume, so the checks after that call pass
vacuously, exactly as in the source, whose allocator carries the same assumption;
`--check-level full` reports those checks as unreachable.

A `Locs` is any set of (reference, field id) locations, not only one the constructors
build; a quantifier over `Locs` ranges over all of them, as a `Locs` parameter does.
-/

namespace Core.Heap

public section

open Lambda Imperative

/-- `heapWellFormed`'s rules, each named in the messages it reports. -/
private inductive Rule where
  | throughApi
  | fieldsApiOnly
  | reservedNames
  | operandChecks

/-- How a message of `r` starts: `heapWellFormed (<the rule's name>)`. -/
private def Rule.tag : Rule → String
  | .throughApi => "heapWellFormed (heap only through the API)"
  | .fieldsApiOnly => "heapWellFormed (fields are API-only)"
  | .reservedNames => "heapWellFormed (reserved names)"
  | .operandChecks => "heapWellFormed (checks in heap operands)"

/-- An error of `heapWellFormed`: the metadata of the declaration or statement it is about,
    which gives its source position, and its message. -/
abbrev WFError := MetaData Expression × String

/-- An error of rule `r`, with the message `r.tag: msg`; the one place that formats it. -/
private def Rule.err (r : Rule) (md : MetaData Expression) (msg : String) : WFError :=
  (md, s!"{r.tag}: {msg}")

private structure WFCtx where
  info : HeapInfo
  heapVars : List String
  loc : String
  /-- The metadata of the declaration or statement checked, where its errors are located. -/
  md : MetaData Expression := #[]
  /-- The binders opened in the expressions checked, printed by their names. -/
  binders : List Binder := []

private def WFCtx.heap? (c : WFCtx) (e : Expr) : Option HeapExpr :=
  parseHeap c.heapVars c.info.isField e

private def WFCtx.err (c : WFCtx) (r : Rule) (msg : String) : WFError :=
  r.err c.md s!"{c.loc}: {msg}"

/-- The name `x` is written with: an opened binder's own name. -/
private def WFCtx.name (c : WFCtx) (x : CoreIdent) : String :=
  ((c.binders.find? (·.var == x)).map (·.name)).getD x.name

/-- `e` as written: each opened binder by its name. -/
private def WFCtx.fmt (c : WFCtx) (e : Expr) : String :=
  toString (Std.format
    (e.substFvars (c.binders.map fun b => (b.var, .read heapLoc ⟨b.name, ()⟩ none))))

/-! A value of a type mentioning `Heap` exists only as a heap variable (rule 1), and one of a
type mentioning `Field` or `FieldId` only as a field constant or `Field.id` of one (rule 2):
no other variable, binder, parameter, result or datatype argument may have such a type. -/

private def mentionsHeap (t : LMonoTy) : Bool := t.mentionsTyCon [tyName heapTy]
private def mentionsField (t : LMonoTy) : Bool := t.mentionsTyCon [fieldTyName]
private def mentionsFieldId (t : LMonoTy) : Bool := t.mentionsTyCon [tyName fieldIdTy]

/-- The errors for a value of type `t` stored where `what` (located at `md`) says: a heap
    (rule 1), a field or a field id (rule 2). -/
private def storedErrs (md : MetaData Expression) (what : String) (t : LMonoTy) :
    List WFError :=
  (if mentionsHeap t then [Rule.throughApi.err md s!"{what} stores a heap"] else [])
  ++ (if mentionsField t then [Rule.fieldsApiOnly.err md s!"{what} stores a field"] else [])
  ++ (if mentionsFieldId t then [Rule.fieldsApiOnly.err md s!"{what} stores a field id"]
      else [])

/-- The functions of `p` whose bodies apply `Field.id`, directly or through other functions
    of `p`. -/
private def fieldIdFns (p : Program) : List String :=
  let fs := p.decls.flatMap fun d => match d with
    | .func f _ => [f]
    | .recFuncBlock fs _ => fs
    | _ => []
  let step (acc : List String) : List String :=
    acc ++ ((fs.filter fun f => !acc.contains f.name.name &&
      f.body.any fun b => b.getOps.any fun o =>
        o.name == Op.fieldId.name || acc.contains o.name).map (·.name.name))
  (List.range (fs.length + 1)).foldl (fun acc _ => step acc) []

/-- Does `e` apply `Field.id`, directly or through one of the functions `idFns`? -/
private def reachesFieldId (idFns : List String) (e : Expr) : Bool :=
  e.getOps.any fun o => o.name == Op.fieldId.name || idFns.contains o.name

/-! ## "Heap only through the API" and "fields are API-only" on expressions -/

/-- How an application consumes its arguments: as `Heap.write`, as `Field.id`, or as any
    other API operation or user function over a heap. -/
private inductive Consumer where
  | write
  | fieldId
  | other

/-- The parameter types of the public API function `f`. -/
private def apiParams? (f : String) : Option (List LMonoTy) :=
  (publicApiFuncs.find? (·.name.name == f)).map (·.inputs.values)

/-- The public API operation or the user function over a heap that `e` applies to all its
    arguments: how it consumes them, and their parameter types. -/
private def WFCtx.consumer? (c : WFCtx) (e : Expr) : Option (Consumer × List LMonoTy) :=
  match getLFuncCall e with
  | (.op _ f _, args) =>
    match apiParams? f.name with
    | some ps =>
      if args.length != ps.length then none
      else if f.name == Op.write.name then some (.write, ps)
      else if f.name == Op.fieldId.name then some (.fieldId, ps)
      else some (.other, ps)
    | none => (c.info.heapCall? e).map fun (_, args) => (.other, args.map (·.2))
  | _ => none

/-- Is `e` a field constant? -/
private def WFCtx.isFieldConst (c : WFCtx) : Expr → Bool
  | .op _ f _ => c.info.isField f.name
  | _ => false

/-- A recognized heap observer may mention Heap only at its declared heap inputs.
    An inferred generic instantiation must not smuggle Heap into another argument
    (including containers) or the result. The input type checker supplies `sig`. -/
private def heapAtOtherPosition (formals : List LMonoTy) (e : Expr) : Bool :=
  match getLFuncCall e with
  | (.op _ _ (some sig), _) =>
    (formals.zip sig.getArrowArgs).any (fun (f, a) => !isHeapTy f && mentionsHeap a) ||
      mentionsHeap (sig.arrowResult formals.length)
  | _ => false

/-- The misuse of a binder of type `ty`, a quantifier's or a lambda's (`what`, printed
    as written): a binder over a field, a field id or a heap. -/
private def WFCtx.binderErr? (c : WFCtx) (ty : LMonoTy) (what : String) : Option WFError :=
  if mentionsField ty then some (c.err .fieldsApiOnly s!"{what} over a field type")
  else if mentionsFieldId ty then some (c.err .fieldsApiOnly s!"{what} over FieldId")
  else if mentionsHeap ty then some (c.err .throughApi s!"{what} over Heap")
  else none

mutual
/-- The misuses of heaps and fields in `e`, where no heap is expected. An API operation or a
    user function over a heap consumes its heap and field arguments; any other heap or field
    is misused. -/
private def WFCtx.observe (c : WFCtx) (e : Expr) : List WFError :=
  let heapErr (msg : String) := [c.err .throughApi msg]
  let fieldErr (msg : String) := [c.err .fieldsApiOnly msg]
  match c.consumer? e with
  | some (.write, _) => heapErr s!"a Heap.write term where no heap is expected: `{c.fmt e}`"
  | some (.fieldId, ps) =>
    fieldErr s!"a field id outside a Locs argument: `{c.fmt e}`" ++ c.args ps.reverse e
  | some (.other, ps) =>
    if heapAtOtherPosition ps e then
      heapErr s!"a heap at a non-Heap argument or result: `{c.fmt e}`"
    else c.args ps.reverse e
  | none => match e with
    | .read _ x ty =>
      if (c.heap? e).isSome || ty.any mentionsHeap then
        heapErr s!"the heap {c.name x} is used outside the heap API"
      else []
    | .op _ f ty =>
      if c.isFieldConst e then
        fieldErr s!"field {f.name} used outside an API field argument"
      else if ty.any mentionsHeap then
        heapErr s!"{f.name} uses Heap outside a declared heap parameter"
      else if ty.any mentionsField then
        fieldErr s!"{f.name} uses a field type outside an API field argument"
      else if ty.any mentionsFieldId then
        fieldErr s!"{f.name} uses FieldId outside a Locs argument"
      else []
    | .eq _ a b =>
      if (c.heap? a).isSome || (c.heap? b).isSome then heapErr s!"heap equality: `{c.fmt e}`"
      else c.observe a ++ c.observe b
    | .quant _ _ _ ty tr b =>
      match ty.bind (c.binderErr? · "quantifier") with
      | some (md, msg) => [(md, s!"{msg}: `{c.fmt e}`")]
      | none => c.observe tr ++ c.observe b
    | .app _ fn a => c.observe fn ++ c.observe a
    | .abs _ n ty b =>
      -- A lambda binds a variable as a quantifier does, so it is checked the same way.
      match ty.bind (c.binderErr? · "lambda") with
      | some (md, msg) => [(md, s!"{msg}: binder `{n}`")]
      | none => c.observe b
    | .ite _ x y z => c.observe x ++ c.observe y ++ c.observe z
    | .const _ k =>
      if mentionsHeap k.ty then heapErr "a constant stores a heap" else []
    | .bvar _ _ => []
termination_by 3 * e.sizeOf + 1
decreasing_by all_goals simp_wf; all_goals omega

/-- The misuses in the arguments of an application `e` whose last parameters have the types
    `ts`, last first. -/
private def WFCtx.args (c : WFCtx) : List LMonoTy → Expr → List WFError
  | t :: ts, .app _ fn a => c.arg t a ++ c.args ts fn
  | _, _ => []
termination_by _ e => 3 * e.sizeOf
decreasing_by all_goals simp_wf; all_goals omega

/-- The misuses in an argument `a` of a parameter of type `t`. A heap argument must be a heap;
    a field argument, a field constant; a field id argument (a `Locs` operation's),
    `Field.id(C.f)` of a field constant. -/
private def WFCtx.arg (c : WFCtx) (t : LMonoTy) (a : Expr) : List WFError :=
  let notConst (x : Expr) :=
    c.err .fieldsApiOnly s!"expected a field constant, found `{c.fmt x}`"
  let notId := c.err .fieldsApiOnly s!"expected a field id Field.id(C.f), found `{c.fmt a}`"
  if isHeapTy t then c.heapArg a
  else if t == fieldIdTy then
    match _h : a with
    | .app _ (.op _ f _) x =>
      if f.name != Op.fieldId.name then notId :: c.observe a
      else if c.isFieldConst x then []
      else notConst x :: c.observe x
    | _ => notId :: c.observe a
  else if mentionsField t then
    if c.isFieldConst a then [] else notConst a :: c.observe a
  else c.observe a
termination_by 3 * a.sizeOf + 2
decreasing_by all_goals simp_wf; all_goals (try (subst _h; simp_wf)); all_goals omega

/-- The misuses in `a`, where a heap is expected: it must be a heap, and the objects and
    values it writes are checked. -/
private def WFCtx.heapArg (c : WFCtx) (a : Expr) : List WFError :=
  if (c.heap? a).isNone then [c.err .throughApi s!"expected a heap, found `{c.fmt a}`"]
  else match c.consumer? a with
    | some (.write, ps) => c.args ps.reverse a
    | _ => []
termination_by 3 * a.sizeOf + 1
decreasing_by all_goals simp_wf; all_goals omega
end

/-- `observe` on an expression, which may be a heap. -/
private def WFCtx.observeAny (c : WFCtx) (e : Expr) : List WFError :=
  if (c.heap? e).isSome then c.heapArg e else c.observe e

/-- The variable `x` of type `t` stores a heap, a field or a field id. -/
private def WFCtx.storedVar (c : WFCtx) (x : String) (t : LMonoTy) : List WFError :=
  if isHeapTy t then [] else storedErrs c.md s!"{c.loc}: the variable {x}" t

mutual
/-- The misuses in a statement, with the heaps in scope before it, located at the statement. -/
private def WFCtx.stmtErrs (c : WFCtx) : Statement → List WFError
  | .block _ b _ => c.blockErrs b
  | .ite g t e md =>
    let c := { c with md := md }
    c.condErrs g ++ c.blockErrs t ++ c.blockErrs e
  | .loop g m inv b md =>
    let c := { c with md := md }
    c.condErrs g ++ (m.toList ++ inv.map (·.2)).flatMap c.observe ++ c.blockErrs b
  | s@(.cmd (.cmd (.init x ty _ md))) =>
    let c := { c with md := md }
    (ty.toMonoType?.toList.flatMap (c.storedVar x.name)) ++
      (Statement.collectExprs s).flatMap c.observeAny
  | s@(.cmd (.call q tys args md)) =>
    -- A heap at a parameter not declared `Heap` (a polymorphic procedure's `x : T`): a
    -- lowering that eliminates the `Heap` type has no heap value to pass, so such a call
    -- is outside the fragment.
    let c := { c with md := md }
    let atWrongParam := match c.info.proc? q with
      | some callee =>
        (callee.header.inputs.toList.zip (CallArg.inputArgs args)).filterMap
          fun ((x, t), a) =>
            let heapArg? : Option String := match a with
              | .inArg e => if (c.heap? e).isSome then some (c.fmt e) else none
              | .inoutArg w => if c.heapVars.contains w.name then some w.name else none
              | _ => none
            match heapArg? with
            | some n =>
              if isHeapTy t then none
              else some (c.err .throughApi
                s!"the heap {n} is passed at parameter {x.name} of {q}, which is not \
                  declared Heap")
            | none => none
      | none => []
    -- A heap at a pure `out` argument: inside the fragment no procedure has a `Heap`
    -- output that is not inout (checked at its header), so the parameter is not a heap
    -- (a polymorphic one, say) and a lowering that eliminates `Heap` would have no
    -- variable to pass.
    let atOut := args.filterMap fun a => match a with
      | .outArg w =>
        if c.heapVars.contains w.name then
          some (c.err .throughApi
            s!"the heap {w.name} is passed out at a call to {q}; a heap parameter must \
              be inout")
        else none
      | _ => none
    let instantiates (p : LMonoTy → Bool) := tys.any (·.any (fun t => !allLTyTys (!p ·) t))
    let atHeapType := if instantiates mentionsHeap then
        [c.err .throughApi s!"the call to {q} instantiates a type parameter at Heap"]
      else []
    let atFieldType := if instantiates (fun t => mentionsField t || mentionsFieldId t) then
        [c.err .fieldsApiOnly s!"the call to {q} instantiates a type parameter at a field \
          type or FieldId"]
      else []
    atWrongParam ++ atOut ++ atHeapType ++ atFieldType ++
      (Statement.collectExprs s).flatMap c.observeAny
  | s => (Statement.collectExprs s).flatMap ({ c with md := s.getMetaData } : WFCtx).observeAny

/-- The misuses in statements, each with the heaps in scope before it. -/
private def WFCtx.blockErrs (c : WFCtx) : List Statement → List WFError
  | [] => []
  | s :: ss => c.stmtErrs s ++ { c with heapVars := heapsAfter c.heapVars s }.blockErrs ss

private def WFCtx.condErrs (c : WFCtx) : ExprOrNondet Expression → List WFError
  | .det e => c.observe e
  | .nondet => []
end

/-! ## Declarations -/

/-- The metadata of the declaration named `name` in `p`, or none. -/
private def declMd (p : Program) (name : String) : MetaData Expression :=
  ((p.decls.find? (·.name.name == name)).map Decl.metadata).getD #[]

private def procWF (info : HeapInfo) (p : Procedure) (md : MetaData Expression) :
    List WFError :=
  let params := p.header.inputs.toList ++ p.header.outputs.toList
  let c : WFCtx := { info := info, heapVars := heapNames params, md := md,
                     loc := s!"procedure {p.header.name.name}" }
  -- A CFG body's heap-typed locals extend the scope flatly: its locals are
  -- dominance-scoped with one type per local (the CFG type checker), so its
  -- commands, branch guards and block metadata — which `Body.statements` and
  -- `ownExprs` surface — are checked with every heap of the body in scope.
  let c := match p.body with
    | .cfg g _ => { c with heapVars := c.heapVars ++ cfgHeapLocals g }
    | .structured _ _ | .abstract => c
  (params.flatMap fun (x, t) => c.storedVar x.name t).eraseDups
    ++ (p.header.outputs.toList.filterMap fun (x, t) =>
      if isHeapTy t && !p.header.inputs.keys.contains x then
        some (c.err .throughApi s!"the heap {x.name} is an out parameter; make it inout") else none)
    ++ (Decl.proc p .empty).ownExprs.flatMap c.observeAny ++ c.blockErrs p.body.statements

/-- Does the attached axiom `e` of `f` (implicitly) range over heap values? An
    attached axiom is universal in every free formal it uses, so a free formal at a
    heap-mentioning type quantifies over heaps just as an explicit binder would. -/
def functionAxiomRangesOverHeap (f : Function) (e : Expr) : Bool :=
  bindsHeap e || e.freeVars.any fun (x, ty) => (f.inputs.find? x <|> ty).any mentionsHeap

/-- The message for an axiom that binds a heap. -/
private def heapAxiomMsg : String :=
  "an axiom may not bind a heap: prove the fact as a lemma, or state it of the current heap"

/-- The message for an axiom that mentions a field id. -/
private def idAxiomMsg : String := "an axiom may not mention a field id"

private def funcWF (info : HeapInfo) (idFns : List String) (f : Function)
    (md : MetaData Expression) : List WFError :=
  let c : WFCtx := {
    info := info, loc := s!"function {f.name.name}", heapVars := heapNames f.inputs.toList,
    md := md }
  let heapAxiomErrs := if f.axioms.any (functionAxiomRangesOverHeap f) then
    [c.err .throughApi s!"{heapAxiomMsg} (a free heap parameter of an attached axiom \
      binds one)"] else []
  let idAxiomErrs := if f.axioms.any (reachesFieldId idFns) then
    [c.err .fieldsApiOnly s!"attached axiom: {idAxiomMsg}"] else []
  heapAxiomErrs ++ idAxiomErrs ++ f.exprs.flatMap c.observe

/-- Check one axiom or lemma (`isAxiom` selects which): its binder types may not store a
    heap, a field or a field id, and its triggers and body are observed. An axiom also binds
    no heap and applies no `Field.id`, directly or through a function in `idFns`; a lemma is
    proved, never assumed, so it may bind heaps and name field ids, still only as
    `Field.id(C.f)` in a `Locs` argument. -/
private def axiomWF (info : HeapInfo) (idFns : List String) (name : String) (e : Expr)
    (isAxiom : Bool) (md : MetaData Expression) : List WFError :=
  let (binders, core) := openForalls e
  let hs := heapNames (binders.map fun b => (b.var, b.ty))
  let what := if isAxiom then "axiom" else "lemma"
  let c : WFCtx := { info := info, heapVars := hs, loc := s!"{what} {name}",
                     binders := binders, md := md }
  (if isAxiom && !hs.isEmpty then [c.err .throughApi heapAxiomMsg] else [])
  ++ (if isAxiom && reachesFieldId idFns e then [c.err .fieldsApiOnly idAxiomMsg] else [])
  ++ binders.filterMap (fun b =>
    if mentionsField b.ty || mentionsFieldId b.ty then c.binderErr? b.ty "quantifier"
    else if !isHeapTy b.ty && mentionsHeap b.ty then
      some (c.err .throughApi s!"the quantified type of {b.name} stores a heap")
    else none) ++ binders.flatMap (fun b => c.observe b.trigger) ++ c.observe core

/-! ## Reserved names -/

/-- A name a declaration introduces: where its errors are located, the name, and how a
    message describes it. -/
private abbrev Named := MetaData Expression × String × String

/-- The variables the quantifiers and lambdas of `e` bind, located at `md`. -/
private def boundNames (md : MetaData Expression) (e : Expr) : List Named :=
  LExpr.Traversal.visitDFS .preorder (fun (n : Expr) => match n with
    | .quant _ _ x _ _ _ | .abs _ x _ _ => [(md, x, s!"the bound variable {x}")]
    | _ => []) e

mutual
/-- The names a statement introduces: its local variables and the binders of its
    expressions, located at the statement. -/
private def stmtNames : Statement → List Named
  | .block _ b _ => blockNames b
  | .ite g t e md =>
    (match g with | .det x => boundNames md x | .nondet => []) ++ blockNames t ++ blockNames e
  | .loop g m inv b md =>
    ((match g with | .det x => [x] | .nondet => []) ++ m.toList ++ inv.map (·.2)).flatMap
      (boundNames md) ++ blockNames b
  | s@(.cmd (.cmd (.init x _ _ md))) =>
    (md, x.name, s!"the local variable {x.name}") :: (Statement.collectExprs s).flatMap
      (boundNames md)
  | s => (Statement.collectExprs s).flatMap (boundNames s.getMetaData)

private def blockNames : List Statement → List Named
  | [] => []
  | s :: ss => stmtNames s ++ blockNames ss
end

/-- The names a function introduces, located at `md`: its name, type parameters and
    parameters, and the binders of its body, axioms and preconditions. -/
private def funcNames (md : MetaData Expression) (f : Function) : List Named :=
  (md, f.name.name, s!"the name {f.name.name}")
    :: f.typeArgs.map (fun a => (md, a, s!"the type parameter {a}"))
    ++ f.inputs.keys.map (fun x => (md, x.name, s!"the parameter {x.name}"))
    ++ f.exprs.flatMap (boundNames md)

/-- Reserved names: no name the program introduces starts with `$__`. -/
private def reservedNamesWF (p : Program) : List WFError :=
  let named (loc : String) (ns : List Named) : List WFError := ns.filterMap fun (md, x, what) =>
    if x.startsWith "$__" then
      some (Rule.reservedNames.err md
        s!"{loc}: {what} starts with `$__`, which is reserved for generated names")
    else none
  let tyParams (md : MetaData Expression) (as : List String) : List Named :=
    as.map fun a => (md, a, s!"the type parameter {a}")
  p.decls.flatMap fun d =>
    if isApiDecl d then []
    else match d with
    | .proc q md =>
      let h := q.header
      named s!"procedure {h.name.name}" <|
        (md, h.name.name, s!"the name {h.name.name}") :: tyParams md h.typeArgs
        ++ h.inputs.keys.map (fun x => (md, x.name, s!"the input {x.name}"))
        ++ h.outputs.keys.map (fun x => (md, x.name, s!"the output {x.name}"))
        ++ d.ownExprs.flatMap (boundNames md)
        -- A CFG body's statements are its commands (`Body.statements`).
        ++ blockNames q.body.statements
    | .func f md => named s!"function {f.name.name}" (funcNames md f)
    | .recFuncBlock fs md => fs.flatMap fun f => named s!"function {f.name.name}" (funcNames md f)
    | .ax a md =>
      named s!"axiom {a.name}" ((md, a.name, s!"the name {a.name}") :: boundNames md a.e)
    | .lemma l md =>
      named s!"lemma {l.name}" ((md, l.name, s!"the name {l.name}") :: boundNames md l.e)
    | .distinct n es md =>
      named s!"distinct {n.name}"
        ((md, n.name, s!"the name {n.name}") :: es.flatMap (boundNames md))
    | .type (.con tc) md =>
      named s!"type {tc.name}" ((md, tc.name, s!"the name {tc.name}") :: tyParams md tc.params)
    | .type (.syn s) md =>
      named s!"type {s.name}" ((md, s.name, s!"the name {s.name}") :: tyParams md s.typeArgs)
    | .type (.data dts) md => dts.flatMap fun dt =>
      named s!"datatype {dt.name}" <|
        (md, dt.name, s!"the name {dt.name}") :: tyParams md dt.typeArgs
        ++ dt.constrs.flatMap fun k => (md, k.name.name, s!"the constructor {k.name.name}")
          :: k.args.map fun (a, _) => (md, a.name, s!"the argument {a.name} of {k.name.name}")

mutual
/-- The variables a statement declares, with whether each is a heap, located at the
    statement. -/
private def stmtVars : Statement → List (MetaData Expression × String × Bool)
  | .block _ b _ => blockVars b
  | .ite _ t e _ => blockVars t ++ blockVars e
  | .loop _ _ _ b _ => blockVars b
  | .cmd (.cmd (.init x ty _ md)) => [(md, x.name, ty.toMonoType?.any isHeapTy)]
  | _ => []

private def blockVars : List Statement → List (MetaData Expression × String × Bool)
  | [] => []
  | s :: ss => stmtVars s ++ blockVars ss
end

/-- Field and procedure heap variable names cannot contain the delimiter used to form
    component names. -/
private def componentNamesWF (info : HeapInfo) (p : Program) : List WFError :=
  let fields := info.fields.filterMap fun f =>
    if f.name.contains '#' then
      some (Rule.reservedNames.err (declMd p f.name)
        s!"field {f.name}: a field's name must not contain `#`")
    else none
  let heaps := p.decls.flatMap fun d => match d with
    | .proc q md =>
      if isApiDecl d then [] else
      let h := q.header
      let vars := (h.inputs.toList ++ h.outputs.toList).map (fun (x, t) => (md, x.name, isHeapTy t))
        ++ blockVars q.body.statements
      vars.filterMap fun (md', x, isHeap) =>
        if isHeap && x.contains '#' then
          some (Rule.reservedNames.err md'
            s!"procedure {h.name.name}: the heap {x} must not have `#` in its name")
        else none
    | _ => []
  fields ++ heaps

/-- The structural rules, inspecting explicit binder and instantiated operator types. -/
private def clientRules (p : Program) : List WFError :=
  let info := HeapInfo.ofDecls p.decls
  let stored : List (MetaData Expression × String × LMonoTy) :=
    p.decls.flatMap (fun d => match d with
    | .type (.data dts) md => dts.flatMap fun dt => dt.constrs.flatMap fun k =>
        k.args.map fun (a, t) =>
          (md, s!"datatype {dt.name}: the argument {a.name} of {k.name.name}", t)
    | .type (.syn s) md => [(md, s!"type {s.name}", s.type)]
    | _ => [])
    ++ info.fields.map (fun f => (declMd p f.name, s!"field {f.name}", f.ty))
    ++ (info.funcs.filter (!info.isField ·.name.name)).flatMap fun f =>
      (f.output :: f.inputs.values.filter (!isHeapTy ·)).map
        (declMd p f.name.name, s!"function {f.name.name}: a parameter or the result", ·)
  let typeErrs := stored.flatMap fun (md, w, t) => storedErrs md w t
  let idFns := fieldIdFns p
  let declErrs := p.decls.flatMap fun d => match d with
    | .proc q md => if isApiDecl d then [] else procWF info q md
    | .func f md => if isApiDecl d then [] else funcWF info idFns f md
    | .recFuncBlock fs md => fs.flatMap (funcWF info idFns · md)
    | .ax a md =>
      if isApiDecl d then []
      else axiomWF info idFns a.name a.e true md
    | .lemma l md => axiomWF info idFns l.name l.e false md
    | .distinct n es md =>
      es.flatMap ({ info := info, heapVars := [], loc := s!"distinct {n.name}", md := md } :
        WFCtx).observe
    | _ => []
  typeErrs ++ declErrs ++ reservedNamesWF p ++ componentNamesWF info p

/-- Every admission error of `p` under the rules above (rule 4 excepted — the
    per-field split checks it on the programs it transforms). The checks read `p`
    against the public signatures; the elaboration generates the field ids. -/
def concreteClientErrors (p : Program) : List WFError := clientRules p

/-- The footprint observation rewrites and per-field heap projections can erase a
    source call before Core generates precondition and termination obligations. -/
private def mayDiscardOperand (e : Expr) : Bool :=
  let name (a : Expr) := match (getLFuncCall a).1 with
    | .op _ id _ => id.name
    | _ => ""
  match e with
  | .eq _ a b => [a, b].any fun x =>
      ([.locsNone, .locsAt, .locsObjs, .locsUnion, .locsUnallocated, .locsUnallocatedAt]
        |>.map Op.name |>.cons "Locs.object").contains (name x)
  | _ => ["Locs.mem", "Locs.subset", Op.onlyModifies.name, Op.write.name].contains (name e)

private def operandCheckErrors (p : Program) : List WFError :=
  let factory := p.decls.foldl Decl.addToRuntimeFactory Core.Factory
  p.decls.filterMap fun d => Id.run do
    if isApiDecl d then return none
    let recNames := match d with
      | .recFuncBlock fs _ => fs.map (fun (f : Function) => f.name.name)
      | _ => []
    let inspect (e : Expr) := LExpr.Traversal.applyOnceDFS .preorder (fun sub =>
      if !mayDiscardOperand sub then (none, []) else
      let pending := sub.getOps.find? fun id =>
        recNames.contains id.name || (factory[id.name]?).all (!·.preconditions.isEmpty)
      (some sub, pending.toList)) e |>.2
    for e in d.ownExprs ++ Statements.allExprs d.statements do
      if let id :: _ := inspect e then
        return some (Rule.operandChecks.err d.metadata
          s!"{d.name.name}: a heap operation may discard \
          an operand containing {id.name}. Bind its result first to preserve its checks.")
    return none

/-- A per-field projection can discard source operands. Keep any precondition or
    termination checks on those operands by declining the projection. -/
def perFieldOperandErrors (client : Program) : List WFError :=
  operandCheckErrors { decls := publicApiDecls ++ client.decls }

end -- public section

end Core.Heap
