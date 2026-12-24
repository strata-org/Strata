/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.Module
public import Std.Data.HashSet
public import Strata.Languages.Cortex.LowerExceptions
public import Strata.Languages.Cortex.LowerDynamic

public import Strata.DL.Imperative.StmtSemantics
public import Strata.DL.Imperative.CFGSemantics
public import Strata.DL.Imperative.StmtCFGCallSemantics

/-! # Relational semantics of Cortex

An event-trace small-step relation over Cortex configurations. It covers the base commands,
the object and array commands, calls and virtual calls, `throw`, exception tables and the
`raised` outcome. A call or a virtual call of an abstract procedure, one without a body or with an
opaque body (`Procedure.isAbstract`), is read by the procedure's contract (`CallProc.abstract`).

Values are Core's semantic values (`Lambda.SemValue`) and expressions evaluate by
`Core.Expression.eval` under the factory of the environment. Evaluation types an expression by
its annotations, so an operator without a type annotation has no value, nor has any expression
that contains one. The wire reader (`wireToCortexForRun`) and the Laurel translation
(`FromLaurel.run`) annotate the operators of a program the type checker accepts as the checker
types them (`TypeCheck.annotateOps`); `Wire.Program.toCortex` alone leaves them bare.

- **Objects.** An object, a class value, is a value of the sort `$Composite`, which has no null.
  `Tag` has one constant `C$Tag` per composite `C`, all distinct (`RefTagModel`), and the tag of
  an object `o` is `Composite.tag(o)`. The relation reads every composite type and every `$Any…`
  type as `$Composite` (`eraseExpr`, `eraseCmd`), and an array type `Array<T>` through its
  constrained type `Array$…` over class values (`conTyName?`, `arrayValueTy`): a slot of a class
  or array type holds an object, allocated where its constraint is assumed (`semConstrained`).
  A nullable reference is a value of the datatype `NullableRef`: `Null()`, or `NonNull(o)` for an
  object `o`. An object's type is its tag (`semDynTy`): the tag of a class, or the tag
  `arrayTagT t` of the arrays of the element type `t`, a function of `t` (`arrayTagName`), so no
  list of the program's array types is read. Type tests and dispatch read the value, not the
  heap.
- **The heap** is a value of the heap API's sort `Heap`, keyed by objects, and every heap
  command is the API operation that the factory interprets (`apiEval`): `Heap.read`,
  `Heap.write`, `Heap.allocated`, `Composite.tag`, `Heap.grows`, `Heap.onlyModifies`. A field
  access through the object `o` reads or writes at `o`. A field of a class type holds an object;
  a field of a nullable type holds a nullable reference. Allocation (`NewObj`)
  picks any object that the API's `Heap.new` postconditions allow. A run starts from the
  heap that the initial store binds to the reserved name `$entryHeap` (`entryHeap`), any heap
  that allocates finitely many objects (`FiniteAlloc`), each with the tag of a class or of arrays
  (`WellTagged`).
- **Arrays.** An array is an allocated object with the tag of its array type. Its length is
  `Array$length(o)`, a function of the reference alone, which an allocation assumes
  (`NewArr`). The heap holds its elements in the field `Array$elems$…` of sort `Field (Map int
  t)` (`elemsField`), one per erased element type `t`, with constrained types read as their base
  types and class types as `$Composite`, so covariant arrays share their locations: an element is
  read by Core's `select` of that map and written by its `update` (`elemAtT`, `elemPutT`). As a
  field, an element of a class type holds an object and an element of a nullable type a
  reference. A new array's elements are arbitrary values of the erased element type (`NewArr`),
  and an element read assumes the constraint of the element type as a field read does
  (`readCheckOf`): for a class its allocation included, and of a constraint that reads the heap
  only its part that reads no heap (`readTy`).
  The checks of an array command are events, after which the run continues with the value the
  heap gives: an index outside the array (`boundsEvents`), a negative length (`negLenEvents`),
  and the constraint of the element type on a value written.
- **Exceptions.** A command that throws records the exception in the state (`CState.exn`).
  Handlers are chosen by the dynamic type of the exception (`semDynTy`), and a handler writes the
  exception to its binder only if it has the type of the value the binder holds, as an assignment
  does (`valueOfStoredTy`). An exception that no handler catches ends a procedure with `throws`
  in `raised`; in a procedure without `throws` it emits the failing check-only assertion and the
  assumption of `false` that `LowerExceptions` emits (`uncaughtEvents`) and the procedure
  returns normally.
- **Constrained types.** A constrained type reads as its base type (`eraseMono`), and its
  constraint is checked where `LowerCTE` checks it: a block runs each command with the
  checks `checkedCmd` puts around it, a virtual call checks its arguments once its receiver
  has a class, a call assumes the constraints of the callee's inputs
  at entry (`entryChecks`), and a normal return asserts those of its outputs (`exitChecks`).
- **Calls** of a procedure that is not abstract run the callee's body to its end
  (`RunBody`), copying the globals in and out, and emit the callee's preconditions before its
  body's events. The callee's entry store
  holds the arguments at the inputs and, at the outputs that are not inputs, the values the
  call's targets hold, as Core's `InitCallFrame` (`CallFrame`); an output that is also an input
  holds the argument. A normal return copies the globals back and then writes each result to its
  target, so a target that is a global gets the result, and only if the result has the type of
  the value the target holds, as an assignment does (`valueOfStoredTy`); a call that raises
  copies the globals back and keeps its targets, as the Laurel and Core interpreters do. A normal return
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
  dynamic values included (`ConstrOf`), are `Ref.null` or allocated, and whose objects are
  allocated, a store of such values, and a heap whose fields and elements hold only such values.
- `arrayTys`, `elemTys`: the array types of a program and the types its elements are stored at;
  `arrayTagName`, `arrayTagT`: the tag of the arrays of an element type.
- `SafeValues`: every ground type but `$Composite` has a value that is safe in every heap.
- `WellTagged`, `entryHeapVar`, `entryHeap`: the invariant of a run's heaps, and the heap a
  run starts from.
- `CState`, `Fr`, `CConfig`: states, frames and configurations; `semDynType`, the class of a
  reference, and `semDynTy`, its class or array type; `IsArrayOf`, an array of an element
  type; `TypeTest`, `ComponentTest`: the results of the type tests.
- `boundsEvents`, `negLenEvents`: the checks of an index and of a length.
- `NewObj`, `NewArr`, `ElemInhabited`, `CallFrame`, `chosenOutputs`,
  `GlobalsBack`: allocation of an object and of an array, the
  inhabitation of an element type, call entry and call exit.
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

/-- A Core expression. -/
abbrev CExpr := Core.Expression.Expr

/-- A Core expression over the locations `L`. -/
abbrev GExpr (L : Type) := Lambda.LExpr Core.CoreLParams.mono L

/-! ## Helpers on commands, calls and postconditions -/

/-- The expressions a command evaluates. -/
@[expose] def _root_.Cortex.IRCmd.exprs : IRCmd → List Expr
  | .cmd (.init _ _ (.det e) _) => [e]
  | .cmd (.set l (.det e) _) => l.exprs ++ [e]
  | .cmd (.set l .nondet _) => l.exprs
  | .cmd (.event _ _ e _) => [e]
  | .cmd _ => []
  | .new _ _ inits _ => inits.map Prod.snd
  | .instanceOf _ o _ _ | .throw o _ => [o]
  | .cast _ _ e _ _ => [e]
  | .newArray _ _ len _ => [len]
  | .readElem _ a i _ _ => [a, i]
  | .writeElem a i v _ _ => [a, i, v]
  | .arrayLength _ a _ => [a]
  | .instanceOfComponent _ o a _ => [o, a]
  | .call _ _ args _ | .virtualCall _ _ _ args _ => args
  | .snapshot _ _ => []

/-- The expressions of `p`, the ones `UnorderedProgram.mapExprs` maps and the bodies of the
state-reading functions: the constraints of the constrained types, the bodies of the
state-reading functions, the global initialization, the contracts, and the commands, the jump
conditions and the loop invariants of the bodies. -/
@[expose] def _root_.Cortex.UnorderedProgram.exprs (p : UnorderedProgram) : List Expr :=
  p.constrained.map (·.constraint) ++ p.stateFunctions.map (·.body) ++
    p.globalInit.flatMap (fun c => (IRCmd.cmd c).exprs) ++
    p.procedures.flatMap fun pr => pr.requires.map (·.cond) ++ pr.ensures.map (·.cond) ++
      (pr.body.map fun b => b.cfg.blocks.flatMap fun (_, blk) =>
        blk.cmds.flatMap IRCmd.exprs ++ blk.transfer.guards ++
          b.invariants.flatMap fun inv => inv.invariants.map (·.2)).getD []

/-- Each computation of the body `b` has no time binder (`LocExpr.timePure`): the expressions of
its commands other than a check, and the conditions of its jumps. -/
@[expose] def _root_.Cortex.Body.computationsTimePure (b : Body) : Bool :=
  b.cfg.blocks.all fun (_, blk) =>
    (blk.cmds.all fun c => match c with
      | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.assume ..) | .cmd (.cover ..) => true
      | c => c.exprs.all (·.timePure)) &&
    blk.transfer.guards.all (·.timePure)

/-- No contract and no command of a procedure of the program has a time binder. -/
@[expose] def _root_.Cortex.UnorderedProgram.contractsTimePure (prog : UnorderedProgram) : Bool :=
  prog.procedures.all fun p =>
    p.requires.all (·.cond.timePure) && p.ensures.all (·.cond.timePure) &&
      p.body.all fun b => b.cfg.blocks.all fun lb => lb.2.cmds.all fun c => c.exprs.all (·.timePure)

/-- The refusal of a program that the passes of the route to Core after the time binders do not
lower: a program with a time binder in the constraint of a constrained type, in a loop invariant,
in a contract, in a command or in the condition of a jump. -/
@[expose] def _root_.Cortex.UnorderedProgram.timeBinderRefusal? (prog : UnorderedProgram) :
    Option String :=
  if !prog.constrained.all (·.constraint.timePure) then
    some "the constraint of a constrained type has a time binder"
  else if !prog.procedures.all (fun p => p.body.all fun b =>
      b.invariants.all (·.invariants.all (·.2.timePure))) then
    some "a loop invariant has a time binder, which the route to Core does not lower"
  else if !prog.contractsTimePure then
    some "a contract or a command has a time binder"
  else if !prog.procedures.all (fun p => p.body.all (·.computationsTimePure)) then
    some "the condition of a jump has a time binder"
  else none

/-- The refusal of a program whose time binders a pass before the lowering of the time binders does
not carry: a time binder in the constraint of a constrained type, or in a computation of a body
(`Body.computationsTimePure`: a command other than a check, or the condition of a jump). -/
@[expose] def _root_.Cortex.UnorderedProgram.computationBinderRefusal? (prog : UnorderedProgram) :
    Option String :=
  if !prog.constrained.all (·.constraint.timePure) then
    some "the constraint of a constrained type has a time binder"
  else if !prog.procedures.all (fun p => p.body.all (·.computationsTimePure)) then
    some "a computation or the condition of a jump has a time binder"
  else none

/-- The variables a command updates, which must be defined before it runs. -/
@[expose] def _root_.Cortex.IRCmd.updated : IRCmd → List Core.Expression.Ident
  | .cmd (.set l _ _) => l.assigned
  | .new x _ _ _ | .instanceOf x _ _ _ => [x]
  | .cast x _ _ _ _ | .newArray x _ _ _ | .readElem x _ _ _ _ | .arrayLength x _ _ => [x]
  | .instanceOfComponent x _ _ _ => [x]
  | .call lhs .. | .virtualCall lhs .. => lhs
  | _ => []

/-- The metadata of a command. -/
@[expose] def IRCmd.md : IRCmd → MD
  | .cmd (.init _ _ _ md) | .cmd (.set _ _ md) | .cmd (.event _ _ _ md) => md
  | .cast _ _ _ _ md | .new _ _ _ md
  | .instanceOf _ _ _ md | .call _ _ _ md | .virtualCall _ _ _ _ md | .throw _ md => md
  | .newArray _ _ _ md | .readElem _ _ _ _ md | .writeElem _ _ _ _ md | .arrayLength _ _ md
  | .instanceOfComponent _ _ _ md => md
  | .snapshot _ md => md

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

/-- The part of a program the relation reads: its composites, constrained types, globals,
procedures and state-reading functions. An ordered program has its composites and procedures, and
no constrained types, no globals and no state-reading functions. -/
@[expose] def _root_.Cortex.Program.ctx : Program → UnorderedProgram
  | .unordered p =>
    { composites := p.composites, constrained := p.constrained, globals := p.globals,
      procedures := p.procedures, stateFunctions := p.stateFunctions }
  | .ordered q => { composites := q.composites, procedures := q.procedures }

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

/-- The sort of objects, the non-null references: `Ref.ofComposite` maps them into `Ref`. -/
@[expose] def compositeTy : LMonoTy := .tcons "$Composite" []

/-- A type name read as `Composite`: a composite of `Γ`, or a `$Any…` name. -/
@[expose] def isRefName (Γ : UnorderedProgram) (n : String) : Bool :=
  n.startsWith "$Any" || (Γ.findComposite? n).isSome

mutual
/-- `t` with every composite and `$Any…` type read as `Composite`. An array type is read through
its constrained base (`constrainedValueTy`) before. -/
@[expose] def eraseRefs (Γ : UnorderedProgram) : LMonoTy → LMonoTy
  | .tcons n args =>
    if args.isEmpty && isRefName Γ n then compositeTy else .tcons n (eraseRefsList Γ args)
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

/-- The type of the values of the array type `a`: the base type of the constrained type that
`conTyName?` names for `a` (`Array$…`) when `cs` declares it, the sort of class values of the
lowering; `Composite` when `cs` does not declare it, as for a class of a program that declares no
constrained type for it (`eraseRefs`). -/
@[expose] def arrayValueTy (cs : List ConstrainedDecl) (a : LMonoTy) : LMonoTy :=
  (constrainedBase cs (mangledName a) 32).getD compositeTy

mutual
/-- The type of the values of type `t`, as `Cortex.valueTy` computes it: each constrained
type of `cs` read as its base type, an array type, also as the base of a constrained type, read
through its own constrained type (`arrayValueTy`), and the element type of an array type kept,
since it identifies the array type. -/
@[expose] def constrainedValueTy (cs : List ConstrainedDecl) : LMonoTy → LMonoTy
  | t@(.tcons n []) =>
    ((constrainedBase cs n 32).map fun b =>
      if (arrayElem? b).isSome then arrayValueTy cs b else b).getD t
  | t@(.tcons n args) =>
    if (arrayElem? t).isSome then arrayValueTy cs t else .tcons n (constrainedValueTyList cs args)
  | t => t

/-- `constrainedValueTy` on each type of a list. -/
@[expose] def constrainedValueTyList (cs : List ConstrainedDecl) : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => constrainedValueTy cs t :: constrainedValueTyList cs ts
end

/-- `t` with every constrained type of `Γ` read as its base type, as `LowerCTE` replaces it
(`constrainedValueTy`), and then every composite and `$Any…` type read as `Composite`. -/
@[expose] def eraseMono (Γ : UnorderedProgram) (t : LMonoTy) : LMonoTy :=
  eraseRefs Γ (constrainedValueTy Γ.constrained t)

/-- `eraseMono` on a type scheme. -/
@[expose] def eraseTy (Γ : UnorderedProgram) : LTy → LTy
  | .forAll vs t => .forAll vs (eraseMono Γ t)

/-! ## Array types -/

mutual
/-- The array types that the type `t` mentions, `t` itself included, outermost first, as
`LowerComposites.arrayTysIn` collects them. -/
@[expose] def monoArrayTys : LMonoTy → List LMonoTy
  | t@(.tcons _ args) => (if (arrayElem? t).isSome then [t] else []) ++ monoArrayTysList args
  | _ => []

/-- `monoArrayTys` on each type of a list. -/
@[expose] def monoArrayTysList : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => monoArrayTys t ++ monoArrayTysList ts
end

/-- The array types that a base command's types mention: those of the type of an `init`. -/
@[expose] def baseArrayTys : Cmd CortexExpression → List LMonoTy
  | .init _ (.forAll _ m) _ _ => monoArrayTys m
  | _ => []

/-- The array types that a command's types mention: those of the type of an `init` and of a
type test, and, for an array command, the array type of its element type and the array types
the element type mentions. -/
@[expose] def cmdArrayTys : IRCmd → List LMonoTy
  | .cmd c => baseArrayTys c
  | .instanceOf _ _ (.forAll _ m) _ => monoArrayTys m
  | .newArray _ (.forAll _ m) _ _ | .readElem _ _ _ (.forAll _ m) _
  | .writeElem _ _ _ (.forAll _ m) _ => arrayTy m :: monoArrayTys m
  | _ => []

/-- The array types that the types `ts` mention. -/
@[expose] def tysArrayTys (ts : List LTy) : List LMonoTy :=
  ts.flatMap fun
    | .forAll _ m => monoArrayTys m

/-- The array types that the commands of the body `b` mention (`cmdArrayTys`). -/
@[expose] def bodyArrayTys (b : Body) : List LMonoTy :=
  b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap cmdArrayTys

/-- The array types that the parameters and the body of the procedure `p` mention. -/
@[expose] def procArrayTys (p : Procedure) : List LMonoTy :=
  tysArrayTys (p.inputs.map (·.2)) ++ tysArrayTys (p.outputs.map (·.2)) ++
    (p.body.map bodyArrayTys).getD []

/-- The array types of the program context `Γ`, each once, as `LowerComposites.arrayTypes`
collects them from the parts of a program the relation reads: those the types of the fields,
the bases of the constrained types, the globals and the parameters of the procedures mention,
and those the commands of the procedures' bodies mention (`cmdArrayTys`). The relation reads a
reference as an array of one of these types when its tag is that type's (`semDynTy`). -/
@[expose] def arrayTys (Γ : UnorderedProgram) : List LMonoTy :=
  (Γ.composites.flatMap (fun c => tysArrayTys (c.fields.map (·.ty))) ++
    Γ.constrained.flatMap (fun c => tysArrayTys [c.base]) ++
    tysArrayTys (Γ.globals.map (·.2)) ++ Γ.procedures.flatMap procArrayTys).eraseDups

/-- The erased element types of the array types of `Γ`, each once, as distinct array types may
erase to one, such as two arrays of classes: the locations of elements are at these types. -/
@[expose] def elemTys (Γ : UnorderedProgram) : List LMonoTy :=
  ((arrayTys Γ).filterMap fun a => (arrayElem? a).map (eraseMono Γ)).eraseDups

/-- The code of the name `s`: each of its characters after a `\`, then `.`. No code is a proper
prefix of another. -/
@[expose] def escName (s : String) : List Char := s.toList.flatMap (fun c => ['\\', c]) ++ ['.']

mutual
/-- A code of the type `t` from which `t` is read back (`tyCode_inj`): a letter for the
constructor, then the code of a type variable's name (`escName`), the size of a bit vector in
unary, or the code of a type constructor's name followed by the codes of its arguments and `)`. -/
@[expose] def tyCode : LMonoTy → List Char
  | .ftvar a => 'v' :: escName a
  | .bitvec n => 'b' :: List.replicate n '|' ++ ['.']
  | .tcons n args => 'c' :: escName n ++ tyCodes args ++ [')']

/-- The codes of the types `ts`, one after the other. -/
@[expose] def tyCodes : List LMonoTy → List Char
  | [] => []
  | t :: ts => tyCode t ++ tyCodes ts
end

/-- The name of the tag of arrays of the element type `t`: `Array$Tag$` followed by the code of
`t` (`tyCode`). Distinct element types give distinct names (`arrayTagName_inj`), and no name of
an array tag is that of a class tag `C$Tag`, which ends with `g` where an array tag's ends with `.`
or `)`. -/
@[expose] def arrayTagName (t : LMonoTy) : String := "Array$Tag$" ++ String.ofList (tyCode t)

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
@[expose] def apiCall {L : Type} (n : String) (args : List LMonoTy) (res : LMonoTy) (es : List (GExpr L)) : GExpr L :=
  LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨n, ()⟩ (some (args.foldr LMonoTy.arrow res))) es

/-- The variable `n` of an API term. -/
@[expose] def apiVar (n : String) : CExpr := .read Core.coreLoc ⟨n, ()⟩ none

/-- The store binding the variables of an API term. -/
@[expose] def bindStore (bs : List (String × SemValue)) : Store := fun x => bs.lookup x.name

/-- The value of the API term `e` under `f`, its variables bound by `bs`. -/
@[expose] def apiEval (f : Fac) (bs : List (String × SemValue)) (e : CExpr) : Option SemValue :=
  Core.Expression.eval f (bindStore bs) e

/-- The API term `e` evaluates to `true`. -/
@[expose] def apiHolds (f : Fac) (bs : List (String × SemValue)) (e : CExpr) : Prop :=
  apiEval f bs e = some (HasBool.ttVal (P := Core.Expression) f)

/-- The API term `e` evaluates to `false`. -/
@[expose] def apiFails (f : Fac) (bs : List (String × SemValue)) (e : CExpr) : Prop :=
  apiEval f bs e = some (HasBool.ffVal (P := Core.Expression) f)

/-- `v` is a value of the monomorphic type `t`. -/
@[expose] def IsOfTy (f : Fac) (v : SemValue) (t : LMonoTy) : Prop :=
  HasVal.valueOfTy (P := Core.Expression) f v (.forAll [] t)

/-- The type names of the heap API. -/
@[expose] def heapApiTypeNames : List String :=
  ["Ref", "$Composite", "Tag", "Heap", "Field", "FieldId", "Locs"]

/-- The function and procedure names of the heap API. -/
@[expose] def heapApiFuncNames : List String :=
  ["Ref.null", "Ref.tag", "Composite.tag", "Field.id",
 "Heap.read", "Heap.write", "Heap.allocated", "$Heap.closed",
   "Heap.grows", "Heap.onlyModifies", "Locs.mem", "Locs.none", "Locs.at", "Locs.object", "Heap.new"]

/-- The field constant `C.f` of the field `r`, of sort `Field t`. -/
@[expose] def fieldConst {L : Type} (r : FieldRef) (t : LMonoTy) : GExpr L :=
  .op Core.coreLoc ⟨fieldConstName r, ()⟩ (some (fieldTy t))

/-- The tag constant `C$Tag` of the composite `C`. -/
@[expose] def tagConst {L : Type} (c : TypeName) : GExpr L := .op Core.coreLoc ⟨s!"{c}$Tag", ()⟩ (some tagTy)

/-- The tag `Array$Tag$…` of the arrays of the element type `t` (`arrayTagName`). -/
@[expose] def arrayTagT {L : Type} (t : LMonoTy) : GExpr L :=
  .op Core.coreLoc ⟨arrayTagName t, ()⟩ (some tagTy)

/-- The null reference `Ref.null`. -/
@[expose] def nullRef {L : Type} : GExpr L := .op Core.coreLoc ⟨"Ref.null", ()⟩ (some refTy)

/-- `Heap.read(h, o, f)` at field type `t`. -/
@[expose] def readT {L : Type} (t : LMonoTy) (h o fld : GExpr L) : GExpr L :=
  apiCall "Heap.read" [heapTy, compositeTy, fieldTy t] t [h, o, fld]

/-- `Heap.write(h, o, f, v)` at field type `t`. -/
@[expose] def writeT {L : Type} (t : LMonoTy) (h o fld v : GExpr L) : GExpr L :=
  apiCall "Heap.write" [heapTy, compositeTy, fieldTy t, t] heapTy [h, o, fld, v]

/-- `Heap.allocated(h, o)`. -/
@[expose] def allocatedT {L : Type} (h o : GExpr L) : GExpr L :=
  apiCall "Heap.allocated" [heapTy, compositeTy] .bool [h, o]

/-- `Composite.tag(o)`: the tag of the object `o`. -/
@[expose] def tagOfT {L : Type} (o : GExpr L) : GExpr L := apiCall "Composite.tag" [compositeTy] tagTy [o]

/-- `Field.id(f)` at field type `t`. -/
@[expose] def fieldIdT {L : Type} (t : LMonoTy) (fld : GExpr L) : GExpr L :=
  apiCall "Field.id" [fieldTy t] fieldIdTy [fld]

/-- `Heap.grows(h0, h1)`. -/
@[expose] def growsT {L : Type} (h0 h1 : GExpr L) : GExpr L := apiCall "Heap.grows" [heapTy, heapTy] .bool [h0, h1]

/-- `Heap.onlyModifies(h0, h1, L)`. -/
@[expose] def onlyModifiesT {L : Type} (h0 h1 l : GExpr L) : GExpr L :=
  apiCall "Heap.onlyModifies" [heapTy, heapTy, locsTy] .bool [h0, h1, l]

/-- `Locs.mem(L, o, k)`. -/
@[expose] def locsMemT {L : Type} (l o k : GExpr L) : GExpr L :=
  apiCall "Locs.mem" [locsTy, compositeTy, fieldIdTy] .bool [l, o, k]

/-- `Locs.at(p, k)`. -/
@[expose] def locsAtT {L : Type} (p k : GExpr L) : GExpr L :=
  apiCall "Locs.at" [compositeTy, fieldIdTy] locsTy [p, k]

/-- `Locs.object(p)`: every field of `p`. -/
@[expose] def locsObjectT {L : Type} (p : GExpr L) : GExpr L := apiCall "Locs.object" [compositeTy] locsTy [p]

/-- `Locs.none()`: no location. -/
@[expose] def locsNoneT {L : Type} : GExpr L := .op Core.coreLoc ⟨"Locs.none", ()⟩ (some locsTy)

/-- The sort `Map int t` of the elements of an array at the erased element type `t`. -/
@[expose] def elemMapTy (t : LMonoTy) : LMonoTy := .tcons "Map" [.int, t]

/-- The name `Array$elems$…` of the field that holds the elements of an array at the erased
element type `t`, by the code of `t` (`tyCode`). -/
@[expose] def elemsName (t : LMonoTy) : String := "Array$elems$" ++ String.ofList (tyCode t)

/-- The field constant `Array$elems$…` of sort `Field (Map int t)`: an array holds its elements
at the erased element type `t` in one map from indices to values. -/
@[expose] def elemsField {L : Type} (t : LMonoTy) : GExpr L :=
  .op Core.coreLoc ⟨elemsName t, ()⟩ (some (fieldTy (elemMapTy t)))

/-- `m[i]`, Core's `select` on `Map int t`. -/
@[expose] def selectT {L : Type} (t : LMonoTy) (m i : GExpr L) : GExpr L :=
  apiCall "select" [elemMapTy t, .int] t [m, i]

/-- `m[i := v]`, Core's `update` on `Map int t`. -/
@[expose] def updateT {L : Type} (t : LMonoTy) (m i v : GExpr L) : GExpr L :=
  apiCall "update" [elemMapTy t, .int, t] (elemMapTy t) [m, i, v]

/-- `Heap.read(h, o, Array$elems$…)[i]`: the element at index `i` of the array `o` in `h`, at
the erased element type `t`. -/
@[expose] def elemAtT {L : Type} (t : LMonoTy) (h o i : GExpr L) : GExpr L :=
  selectT t (readT (elemMapTy t) h o (elemsField t)) i

/-- `Heap.write(h, o, Array$elems$…, Heap.read(h, o, Array$elems$…)[i := v])`: the heap `h`
with the element at index `i` of the array `o` set to `v`, at the erased element type `t`. -/
@[expose] def elemPutT {L : Type} (t : LMonoTy) (h o i v : GExpr L) : GExpr L :=
  writeT (elemMapTy t) h o (elemsField t) (updateT t (readT (elemMapTy t) h o (elemsField t)) i v)

/-- `elemAtT` over the variables `$h`, `$o` and `$i`. -/
@[expose] def elemReadT (t : LMonoTy) : CExpr :=
  elemAtT t (apiVar "$h") (apiVar "$o") (apiVar "$i")

/-- `elemPutT` over the variables `$h`, `$o`, `$i` and `$w`. -/
@[expose] def elemWriteT (t : LMonoTy) : CExpr :=
  elemPutT t (apiVar "$h") (apiVar "$o") (apiVar "$i") (apiVar "$w")

/-- `Field.id(Array$elems$…)`: the identity of the location of every element of an array at the
erased element type `t`. -/
@[expose] def elemIdT {L : Type} (t : LMonoTy) : GExpr L := fieldIdT (elemMapTy t) (elemsField t)

/-- The name of the length of an array, a function of the reference alone: an array's length is
fixed at its allocation. -/
@[expose] def lengthName : String := "Array$length"

/-- `Array$length(o)`. -/
@[expose] def lengthT {L : Type} (o : GExpr L) : GExpr L := apiCall lengthName [compositeTy] .int [o]

/-- `Array$length($o)`. -/
@[expose] def lengthReadT : CExpr := lengthT (apiVar "$o")

/-- The integer literal `i`. -/
@[expose] def intLitT {L : Type} (i : Int) : GExpr L := .const Core.coreLoc (.intConst i)

/-- `a <= b` on integers. -/
@[expose] def intLeT {L : Type} (a b : GExpr L) : GExpr L := apiCall "Int.Le" [.int, .int] .bool [a, b]

/-- `a < b` on integers. -/
@[expose] def intLtT {L : Type} (a b : GExpr L) : GExpr L := apiCall "Int.Lt" [.int, .int] .bool [a, b]

/-- The monomorphic type of a field, erased. -/
@[expose] def fieldMonoTy (Γ : UnorderedProgram) (d : FieldDecl) : LMonoTy :=
  match d.ty with
  | .forAll _ t => eraseMono Γ t

/-- The declared type of a field, before erasure: a constrained type stays constrained. -/
@[expose] def fieldDeclTy (d : FieldDecl) : LMonoTy :=
  match d.ty with
  | .forAll _ t => t

/-- The Core term for an expression or a command that has no meaning in the relation: an operator
that no factory interprets. -/
@[expose] def unsupportedTerm : CExpr := .op Core.coreLoc ⟨"$unsupported", ()⟩ none

/-- The Core term for a read that has no meaning in the relation: the unsupported term applied to
the heap variable `h` and to the terms of what the read reads. -/
@[expose] def unsupportedRead (m : Core.ExpressionMetadata) (args : CExpr)
    (h : Core.CoreIdent := heapIdent) : CExpr :=
  .app m (.app m unsupportedTerm (.read Core.coreLoc h none)) args

/-- `a && b`, with Core's conjunction. -/
@[expose] def andT {L : Type} (a b : GExpr L) : GExpr L :=
  LExpr.mkApp Core.coreLoc (Lambda.boolAndFunc (T := Core.CoreLParams)).opExprL [a, b]

/-- `a ==> b`, with Core's implication. -/
@[expose] def impliesT {L : Type} (a b : GExpr L) : GExpr L :=
  LExpr.mkApp Core.coreLoc (Lambda.boolImpliesFunc (T := Core.CoreLParams)).opExprL [a, b]

/-- `a || b`, with Core's disjunction. -/
@[expose] def orT {L : Type} (a b : GExpr L) : GExpr L :=
  LExpr.mkApp Core.coreLoc (Lambda.boolOrFunc (T := Core.CoreLParams)).opExprL [a, b]

/-- Whether a quantifier binder ranges over objects: a type that is not `Composite` and is read
as `Composite`. -/
@[expose] def isObjBinder (Γ : UnorderedProgram) : Option LMonoTy → Bool
  | some t => decide (eraseMono Γ t = compositeTy) && !decide (t = compositeTy)
  | none => false
/-- `e == Ref.null || Heap.allocated(h, e)`: the reference `e` is null or allocated in `h`. -/
@[expose] def nullOrAllocatedT {L : Type} (h e : GExpr L) : GExpr L :=
  orT (.eq Core.coreLoc e nullRef) (allocatedT h e)

/-- The name of the datatype of nullable references. -/
@[expose] def nullableName : String := "NullableRef"

/-- The erased type `t` is a nullable reference: the monomorphic `NullableRef`, or the generic
`NullableRef<$Composite>`, the erasure of `NullableRef<C>` at a class `C`. -/
@[expose] def isNullableTy : LMonoTy → Bool
  | .tcons n [] => n == nullableName
  | .tcons n [a] => n == nullableName && a == compositeTy
  | _ => false

/-- `NullableRef..isNull(e)` at the nullable type `t`. -/
@[expose] def isNullT {L : Type} (t : LMonoTy) (e : GExpr L) : GExpr L :=
  apiCall s!"{nullableName}..isNull" [t] .bool [e]

/-- `NullableRef..value!(e)` at the nullable type `t`: the object a non-null `e` holds. -/
@[expose] def nullableValueT {L : Type} (t : LMonoTy) (e : GExpr L) : GExpr L :=
  apiCall s!"{nullableName}..value!" [t] compositeTy [e]

/-- The safety fact of the value `e` of the erased type `t` in the heap `h`: for a nullable
reference (`isNullableTy`), `isNull(e) || Heap.allocated(h, value!(e))`; otherwise, for an
object, `Heap.allocated(h, e)`. -/
@[expose] def safeT {L : Type} (t : LMonoTy) (h e : GExpr L) : GExpr L :=
  if isNullableTy t then orT (isNullT t e) (allocatedT h (nullableValueT t e)) else allocatedT h e

/-- The Core boolean operator `n` (`Bool.And`, `Bool.Or` or `Bool.Implies`) applied to `a` and
`b`, with the metadata `Core.coreLoc` throughout, which a signature map keeps (`andT`, `orT` and
`impliesT` give the operator the default metadata). -/
@[expose] def boolOpT {L : Type} (n : String) (a b : GExpr L) : GExpr L :=
  .app Core.coreLoc (.app Core.coreLoc
    (.op Core.coreLoc ⟨n, ()⟩ (some (.arrow .bool (.arrow .bool .bool)))) a) b

/-- The body of a quantifier of kind `k` guarded by `g`: `g ==> body` for `forall`, `g && body`
for `exists` (`boolOpT`). -/
@[expose] def guardQ {L : Type} (k : Lambda.QuantifierKind) (g body : GExpr L) : GExpr L :=
  match k with
  | .all => boolOpT "Bool.Implies" g body
  | .exist => boolOpT "Bool.And" g body
/-- The names of the tags of the values of the object binder type `ty`, the erasure of the type
test `o instanceof ty`: for a class `C`, the tags `D$Tag` of the classes `D` below `C`
(`UnorderedProgram.isSubtype`); for `Array e`, the tag `arrayTagName e`. There are none for a
binder type that is no object binder and for any other type. Where arrays are below a class
(`arrayParents`) or covariant, the type test also admits other tags; `HeapExplicit.pass` refuses
such binders. -/
@[expose] def binderTags (Γ : UnorderedProgram) (ty : Option LMonoTy) : Option (List String) :=
  if isObjBinder Γ ty then
    match ty with
    | some (.tcons "Array" [e]) => some [arrayTagName e]
    | some (.tcons c []) =>
      if Γ.composites.any (·.name == c) then
        some ((Γ.composites.filter (Γ.isSubtype ·.name c)).map fun d => s!"{d.name}$Tag")
      else none
    | _ => none
  else none

/-- The tag constant of the name `n`: `tagConst C` for `n = C$Tag`, `arrayTagT e` for
`n = arrayTagName e`. -/
@[expose] def tagNameT {L : Type} (n : String) : GExpr L := .op Core.coreLoc ⟨n, ()⟩ (some tagTy)

/-- `Composite.tag(o) == n₁ || … || Composite.tag(o) == nₖ` for the tag names `n₁ … nₖ`, and
`false` for none. -/
@[expose] def tagInT {L : Type} (o : GExpr L) (ns : List String) : GExpr L :=
  match ns.map fun n => (.eq Core.coreLoc (tagOfT o) (tagNameT n) : GExpr L) with
  | [] => .const Core.coreLoc (.boolConst false)
  | e :: es => es.foldl (boolOpT "Bool.Or") e

/-- The body of a quantifier of kind `k` with binder type `ty`: for an object
binder with tags `ns` (`binderTags`), the body guarded (`guardQ`) to the objects `o` allocated
in the heap `h` whose tag is among `ns`, `Heap.allocated(h, o) && tagInT o ns`; else `body`. -/
@[expose] def guardObj {L : Type} (Γ : UnorderedProgram) (ty : Option LMonoTy)
    (k : Lambda.QuantifierKind) (h o body : GExpr L) : GExpr L :=
  match binderTags Γ ty with
  | some ns => guardQ k (boolOpT "Bool.And" (allocatedT h o) (tagInT o ns)) body
  | none => body

/-- The objects of a subclass of the class `c` of `Γ`, `c` included, allocated in the heap
`$heap` at the stamp `s`, as a condition on the object `o`: the reading of a slot of type `c`
(`semConstrained`), the guard that `guardObj` gives a binder of type `c`. -/
@[expose] def classRange (Γ : UnorderedProgram) (c : TypeName) (o : CExpr)
    (s : StateLabel) : CExpr :=
  boolOpT "Bool.And" (allocatedT (.read Core.coreLoc (s.ident heapIdent) none) o)
    (tagInT o ((Γ.composites.filter (Γ.isSubtype ·.name c)).map fun d => s!"{d.name}$Tag"))

/-- The first class on the chain of bases of the constrained type `n` of `cs`, within `fuel`
steps: the chain stops at a class of `classes` rather than following it further, as the classes
are constrained types over `$Composite` once `LowerCompositesRef` declares them. -/
@[expose] def classBase? (classes : List TypeName) (cs : List ConstrainedDecl) (n : String) :
    Nat → Option TypeName
  | 0 => none
  | fuel + 1 =>
    match cs.find? (·.name == n) with
    | some { base := .forAll _ (.tcons b []), .. } =>
      if classes.contains b then some b else classBase? classes cs b fuel
    | _ => none

/-- The bound variable of `quantRange`, while the constraint of a constrained type is
instantiated at it. -/
@[expose] def quantRangeVar : String := "$quantRange"

/-- The formals of the Core function `f$heap` of the state-reading function `f`: the heap, the
globals `f` reads and the inputs of `f`, at their erased types. -/
@[expose] def _root_.Cortex.StateFunc.formals (Γ : UnorderedProgram) (f : StateFunc) :
    List (Core.CoreIdent × LMonoTy) :=
  (heapIdent, heapTy) :: (f.globals ++ f.inputs).map fun (x, t) => (x, eraseMono Γ t)

/-- The type of the Core function `f$heap` of the state-reading function `f`. -/
@[expose] def _root_.Cortex.StateFunc.heapFnTy (Γ : UnorderedProgram) (f : StateFunc) :
    LMonoTy :=
  (eraseMono Γ f.output).mkArrow' ((f.formals Γ).map (·.2))

/-- The Core term of the function of a call of the state-reading function `f` at the ambient
stamp `s`: the Core function `f$heap` applied to the heap variable and to the globals `f` reads,
each at `s` (`StateLabel.ident`). The call's arguments follow. -/
@[expose] def _root_.Cortex.StateFunc.callT (Γ : UnorderedProgram) (f : StateFunc)
    (s : StateLabel) : CExpr :=
  LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨f.heapName, ()⟩ (some (f.heapFnTy Γ)))
    ((heapIdent :: f.globals.map (·.1)).map fun g => .read Core.coreLoc (s.ident g) none)

/-- The type of time stamps. -/
@[expose] def stampTy : LMonoTy := .tcons "$Stamp" []

/-- Whether a term has no abstraction over `$Stamp`. -/
@[expose] def stampAbsFree : CExpr → Bool
  | .abs _ _ ty b => decide (ty ≠ some stampTy) && stampAbsFree b
  | .app _ f a => stampAbsFree f && stampAbsFree a
  | .quant _ _ _ _ tr b => stampAbsFree tr && stampAbsFree b
  | .ite _ c t e => stampAbsFree c && stampAbsFree t && stampAbsFree e
  | .eq _ a b => stampAbsFree a && stampAbsFree b
  | _ => true

/-- `isNull(e) || Heap.allocated(h, value!(e))` at the nullable type `t` (`safeT`), its
disjunction Core's at the metadata `Core.coreLoc` (`boolOpT`), which a signature map keeps: the
range of a binder of a nullable reference type. -/
@[expose] def nullRangeT {L : Type} (t : LMonoTy) (h e : GExpr L) : GExpr L :=
  boolOpT "Bool.Or" (isNullT t e) (allocatedT h (nullableValueT t e))

/-- Whether the quantifier binder type `ty` is a nullable reference, as `quantRange` reads it:
`NullableRef` with at most one argument. -/
@[expose] def nullBinder : Option LMonoTy → Bool
  | some (.tcons c args) => c == nullableName && decide (args.length ≤ 1)
  | _ => false

/-- Whether the quantifier binder type `ty` is a constrained type of `Γ`, whose range
(`quantRange`) is its constraints. -/
@[expose] def hasRangeTy (Γ : UnorderedProgram) : Option LMonoTy → Bool
  | some (.tcons c args) => args.isEmpty && Γ.constrained.any (·.name == c)
  | _ => false

/-- The heap that the constraints of a range read: the heap variable at the current stamp, which
the range binds to the heap at the quantifier's stamp (`conPart`). -/
@[expose] def rangeHeap : CExpr := .read Core.coreLoc heapIdent none

/-- The Core term `body` of the body of a quantifier of kind `k` with binder type `ty` inside a
constraint, with `R` giving the ranges of binder types, as `LocExpr.lower` guards the body of a
quantifier: for a binder with tags (`binderTags`), `body` guarded to the objects allocated in the
heap with those tags (`guardObj`), the heap read as `rangeHeap`; for a constrained type
(`hasRangeTy`), `body` guarded (`guardQ`) by the range `R ty` (`guardRange`); `body` for a binder
type that has no range. There is none for a nullable reference (`nullBinder`) and for a
constrained type when `R` gives no range. -/
@[expose] def innerGuard (Γ : UnorderedProgram) (R : Option LMonoTy → Option CExpr)
    (ty : Option LMonoTy) (k : Lambda.QuantifierKind) (body : CExpr) : Option CExpr :=
  if nullBinder ty then none
  else if (binderTags Γ ty).isSome then some (guardObj Γ ty k rangeHeap (.bvar Core.coreLoc 0) body)
  else if hasRangeTy Γ ty then
    match R ty with
    | some g => some (guardQ k g body)
    | none => none
  else some body

mutual
/-- The Core term of a Cortex expression that reads only variables and fields (`LocExpr.toCore?`),
with the annotations of its operators and binders erased by `eraseMono`, as `LocExpr.lower` erases
them, and those of its free variables dropped. A read of a field is the heap API's `Heap.read` of
`rangeHeap`, as `LocExpr.lower` reads it at the current stamp. A call of a state-reading function
is its erasure at the current stamp (`StateFunc.callT`), as `LocExpr.lower` gives it, which reads
the heap. The body of each quantifier is guarded by the range `R` gives its binder type
(`innerGuard`). -/
@[expose] def LocExpr.lowerRangeWith (Γ : UnorderedProgram) (R : Option LMonoTy → Option CExpr) :
    LocExpr → Option CExpr
  | .const m c => some (.const m c)
  | .op m o ty => some (match Γ.findStateFunc? o.name with
    | some f => f.callT Γ .current
    | none => .op m o (ty.map (eraseMono Γ)))
  | .bvar m i => some (.bvar m i)
  | .read m l _ => Location.lowerRangeWith Γ R m l
  | .abs m n ty e => (LocExpr.lowerRangeWith Γ R e).map (.abs m n (ty.map (eraseMono Γ)))
  | .quant m k n ty tr e => do
    let tr' ← LocExpr.lowerRangeWith Γ R tr
    let e' ← LocExpr.lowerRangeWith Γ R e
    let e'' ← innerGuard Γ R ty k e'
    pure (.quant m k n (ty.map (eraseMono Γ)) tr' e'')
  | .app m f e => do
    let f' ← LocExpr.lowerRangeWith Γ R f
    let e' ← LocExpr.lowerRangeWith Γ R e
    pure (.app m f' e')
  | .ite m c t e => do
    let c' ← LocExpr.lowerRangeWith Γ R c
    let t' ← LocExpr.lowerRangeWith Γ R t
    let e' ← LocExpr.lowerRangeWith Γ R e
    pure (.ite m c' t' e')
  | .eq m a b => do
    let a' ← LocExpr.lowerRangeWith Γ R a
    let b' ← LocExpr.lowerRangeWith Γ R b
    pure (.eq m a' b')
/-- `LocExpr.lowerRangeWith` of the read of a location with the metadata `m`: a variable is read
without its annotation, and a field `f` of the receiver `r` is `Heap.read(rangeHeap, r, C.f)`
at the field's erased type, as `Location.lower` reads it at the current stamp. A read of an
element and a time binder have no Core term. -/
@[expose] def Location.lowerRangeWith (Γ : UnorderedProgram) (R : Option LMonoTy → Option CExpr)
    (m : Core.ExpressionMetadata) : Location → Option CExpr
  | .var x => some (.read m x none)
  | .field r f => do
    let d ← Γ.findField? f
    let r' ← LocExpr.lowerRangeWith Γ R r
    pure (readT (fieldMonoTy Γ d) rangeHeap r' (fieldConst f (fieldMonoTy Γ d)))
  | .elem _ _ => none
  | .stateAt _ _ => none
end

/-- The terms `gs` joined by Core's `Bool.And` at the metadata `Core.coreLoc` (`boolOpT`), from
the left; `none` for no term. -/
@[expose] def conjoinT : List CExpr → Option CExpr
  | [] => none
  | g :: gs => some (gs.foldl (boolOpT "Bool.And") g)

/-- The constraints of the constrained type `c` of `Γ` and of the constrained types it is built
on (`atomsFuel`, in the order of `pred`), at the free variable `quantRangeVar`. -/
@[expose] def rangeAtoms (Γ : UnorderedProgram) (c : String) : List Expr :=
  (atomsFuel Γ.constrained c (mkFvar quantRangeVar) (Γ.constrained.length + 1)).map (·.2)

/-- `predRange` with the atoms read as `L` reads them. -/
@[expose] def predRangeWith (Γ : UnorderedProgram) (L : LocExpr → Option CExpr) (c : String) :
    Option CExpr := do
  let gs ← (rangeAtoms Γ c).mapM L
  conjoinT gs

/-- A term that a range may hold as it is: it reads no variable (`LExpr.closed`), has no
abstraction over `$Stamp` (`stampAbsFree`), which the elaboration of time binders
(`LocExpr.elabC`) could not keep, and no loose bound variable other than the binder
(`LExpr.lcAt`). -/
@[expose] def rangeOk (g : CExpr) : Bool := g.closed && stampAbsFree g && LExpr.lcAt 1 g

/-- The constraint part `g` of a range, its binder the free variable `quantRangeVar` and its heap
`rangeHeap`, as a function of the heap: `λ ($h : Heap). g`, with the binder of the range the
bound variable outside the abstraction. -/
@[expose] def heapAbs (g : CExpr) : CExpr :=
  .abs Core.coreLoc "$h" (some heapTy)
    (LExpr.varClose 0 (heapIdent, none) (LExpr.varClose 1 (⟨quantRangeVar, ()⟩, none) g))

/-- The constraint part `g` of a range, its binder the free variable `quantRangeVar`, read in the
heap `h`: `g` with its binder closed, when it reads no other variable (`rangeOk`); else, when it
reads only the heap (`rangeHeap`) besides, `g` as a function of the heap (`heapAbs`) applied to
`h`; none otherwise. -/
@[expose] def conPart (g h : CExpr) : Option CExpr :=
  if rangeOk (LExpr.varClose 0 (⟨quantRangeVar, ()⟩, none) g) then
    some (LExpr.varClose 0 (⟨quantRangeVar, ()⟩, none) g)
  else if rangeOk (heapAbs g) then some (.app Core.coreLoc (heapAbs g) h)
  else none

/-- A constraint part (`conPart`) in the heap `h`: the term `c` applied to `h` when `red`, the
term `c` otherwise. -/
@[expose] def conAt (c : CExpr) (red : Bool) (h : CExpr) : CExpr :=
  if red then .app Core.coreLoc c h else c

/-- A constraint part (`conPart`) is a term that `rangeOk` accepts, applied to the heap or not, the
same in every heap. -/
theorem conPart_cases {g h r : CExpr} (hc : conPart g h = some r) :
    ∃ c red, rangeOk c = true ∧ r = conAt c red h ∧ ∀ h', conPart g h' = some (conAt c red h') := by
  unfold conPart at hc ⊢
  split at hc
  · rename_i h1
    simp only [Option.some.injEq] at hc
    subst hc
    exact ⟨_, false, h1, rfl, fun _ => by simp only [h1, ↓reduceIte]; rfl⟩
  · rename_i h1
    split at hc
    · rename_i h2
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨_, true, h2, rfl, fun _ => by simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; rfl⟩
    · cases hc

/-- Whether a constraint has a constraint part (`conPart`) does not depend on the heap. -/
theorem conPart_none {g h h' : CExpr} (hc : conPart g h = none) : conPart g h' = none := by
  unfold conPart at hc ⊢
  split at hc
  · cases hc
  · rename_i h1
    split at hc
    · cases hc
    · rename_i h2
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]

/-- `rangeAt` with the constraint part of the range of a binder of the constrained type `c`
given by `P c`. -/
@[expose] def rangeWith (Γ : UnorderedProgram) (P : String → Option CExpr) (ty : Option LMonoTy)
    (h : CExpr) : Option CExpr :=
  if (binderTags Γ ty).isSome then none else
  match ty with
  | some (.tcons c args) =>
    let o : CExpr := .bvar Core.coreLoc 0
    if c == nullableName && args.length ≤ 1 then
      let t : LMonoTy :=
        if args.isEmpty then .tcons nullableName [] else .tcons nullableName [compositeTy]
      some (nullRangeT t h o)
    else if args.isEmpty && Γ.constrained.any (·.name == c) then do
      let g ← P c
      let g ← conPart g h
      match classBase? (Γ.composites.map (·.name)) Γ.constrained c (Γ.constrained.length + 1) with
      | some b => some (boolOpT "Bool.And" (boolOpT "Bool.And" (allocatedT h o)
          (tagInT o ((Γ.composites.filter (Γ.isSubtype ·.name b)).map fun d => s!"{d.name}$Tag")))
          g)
      | none => some g
    else none
  | _ => none

/-- `LocExpr.lowerRange` with the fuel `fuel` for the quantifiers inside constraints: the body of
a quantifier is guarded (`innerGuard`) by the range of its binder type at the current stamp, its
constraints read at one less fuel (`rangeWith`, `predRangeWith`); with no fuel left, a constrained
type (`hasRangeTy`) gets no range, so a constraint that quantifies over its own type, directly or
through other constrained types, has no Core term. -/
@[expose] def LocExpr.lowerRangeF (Γ : UnorderedProgram) : Nat → LocExpr → Option CExpr
  | 0 => LocExpr.lowerRangeWith Γ fun _ => none
  | fuel + 1 => LocExpr.lowerRangeWith Γ fun ty =>
    rangeWith Γ (predRangeWith Γ (LocExpr.lowerRangeF Γ fuel)) ty
      (.read Core.coreLoc (StateLabel.ident .current heapIdent) none)

/-- The Core term of a Cortex expression that reads only variables and fields as a constraint,
with the annotations of its operators and binders erased by `eraseMono`, as `LocExpr.lower` erases
them, and those of its free variables dropped. A read of a field reads the heap `rangeHeap`, and a
call of a state-reading function is its erasure at the current stamp (`StateFunc.callT`), as
`LocExpr.lower` gives them. The body of a quantifier is guarded by the range of its binder type,
as `LocExpr.lower` guards it (`innerGuard`), its constraints read in the same way, to the depth of
the number of constrained types of `Γ` (`LocExpr.lowerRangeF`). A quantifier over a nullable
reference, or over a constrained type that has no range, gives no Core term. -/
@[expose] def LocExpr.lowerRange (Γ : UnorderedProgram) : LocExpr → Option CExpr :=
  LocExpr.lowerRangeF Γ (Γ.constrained.length + 1)

/-- The constraint part of the range of a binder of the constrained type `c` (`quantRange`),
before its variable is closed: the constraints of `c` and of the constrained types it is built on
(`rangeAtoms`), each read as `LocExpr.lowerRange` reads it, joined by Core's `Bool.And`
(`conjoinT`). The conjunction is built on the Core terms, so its operator has Core's type
`bool → bool → bool` whatever types the program declares. -/
@[expose] def predRange (Γ : UnorderedProgram) (c : String) : Option CExpr := do
  let gs ← (rangeAtoms Γ c).mapM (LocExpr.lowerRange Γ)
  conjoinT gs

/-- The values a quantifier binder of type `ty` without tags (`binderTags`) ranges over, as a
condition on the bound variable (`.bvar _ 0`), the values a slot of type `ty` holds, in the heap
at the stamp `s`. A binder with tags, a class or an array type, ranges over the allocated objects
with those tags (`guardObj`); for the others:
- for a constrained type `T` of `Γ`, the values that satisfy the constraints of `T` and of the
  constrained types it is built on (`predRange`) in the heap at `s`, and, when the chain of `T`
  reaches a class `C` (`classBase?`), the objects of `classRange` of `C`. The constraints are read
  as the relation reads them, their type annotations erased and those of their free variables
  dropped, and each quantifier inside them guarded by the range of its binder type
  (`LocExpr.lowerRange`), joined by Core's `Bool.And`. They may read the heap, by a read of a field
  or the guard of a quantifier inside them, and no other variable (`conPart`): a constraint that
  reads the heap is read in the heap at `s`, as a function of the heap applied to the heap at `s`
  (`heapAbs`). So a quantifier over a constrained type ranges over the values that satisfy the
  constraint in the heap at the quantifier, which after a write to the heap can exclude the value
  of a variable declared with that type. A constraint that reads
  another variable, as a call of a state-reading function reads globals, gives no range, and so
  does one with an abstraction over `$Stamp` (`stampAbsFree`) or a loose bound variable other than
  the binder (`LExpr.lcAt`), which the elaboration of time binders (`LocExpr.elabC`) could not
  keep, and one with a quantifier whose binder type has a range it cannot state (`innerGuard`);
- for a nullable reference, `Null()` or a reference to an object allocated in `$heap`
  (`nullRangeT`);
- `none`, every value of the erased type, otherwise. -/
@[expose] def quantRange (Γ : UnorderedProgram) (ty : Option LMonoTy) (s : StateLabel) :
    Option CExpr :=
  if (binderTags Γ ty).isSome then none else
  match ty with
  | some (.tcons c args) =>
    let o : CExpr := .bvar Core.coreLoc 0
    if c == nullableName && args.length ≤ 1 then
      let t : LMonoTy := if args.isEmpty then .tcons nullableName [] else .tcons nullableName [compositeTy]
      some (nullRangeT t (.read Core.coreLoc (s.ident heapIdent) none) o)
    else if args.isEmpty && Γ.constrained.any (·.name == c) then do
      let g ← predRange Γ c
      let g ← conPart g (.read Core.coreLoc (s.ident heapIdent) none)
      match classBase? (Γ.composites.map (·.name)) Γ.constrained c (Γ.constrained.length + 1) with
      | some b => some (boolOpT "Bool.And" (classRange Γ b o s) g)
      | none => some g
    else none
  | _ => none

/-- `quantRange` with the heap read as the term `h` instead of the heap variable at a stamp:
`quantRange Γ ty s` is `rangeAt Γ ty` of the heap variable at `s` (`quantRange_eq_rangeAt`). The
elaboration (`LocExpr.elabC`) reads the heap through the monad's heap function. -/
@[expose] def rangeAt (Γ : UnorderedProgram) (ty : Option LMonoTy) (h : CExpr) : Option CExpr :=
  rangeWith Γ (predRange Γ) ty h

/-- `quantRange` at the stamp `s` is `rangeAt` of the heap variable at `s`. -/
theorem quantRange_eq_rangeAt (Γ : UnorderedProgram) (ty : Option LMonoTy) (s : StateLabel) :
    quantRange Γ ty s = rangeAt Γ ty (.read Core.coreLoc (s.ident heapIdent) none) := rfl

/-- The body `body` of a quantifier of kind `k` whose binder of type `ty` has a range with the
heap read as `h` (`rangeAt`) guarded (`guardQ`) by that range; else `body`. -/
@[expose] def guardRangeAt (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : Lambda.QuantifierKind)
    (h : CExpr) (body : CExpr) : CExpr :=
  (rangeAt Γ ty h).elim body fun g => guardQ k g body

/-- The body `body` of a quantifier of kind `k` whose binder of type `ty` has a range
(`quantRange`) at the stamp `s` guarded (`guardQ`) by that range; else `body`. -/
@[expose] def guardRange (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : Lambda.QuantifierKind)
    (s : StateLabel) (body : CExpr) : CExpr :=
  (quantRange Γ ty s).elim body fun g => guardQ k g body

/-- `guardRange` at the stamp `s` is `guardRangeAt` of the heap variable at `s`. -/
theorem guardRange_eq_guardRangeAt (Γ : UnorderedProgram) (ty : Option LMonoTy)
    (k : Lambda.QuantifierKind) (s : StateLabel) (body : CExpr) :
    guardRange Γ ty k s body =
      guardRangeAt Γ ty k (.read Core.coreLoc (s.ident heapIdent) none) body := rfl

/-- A binder type without a range (`quantRange`) leaves the body unguarded. -/
theorem guardRange_of_none {Γ : UnorderedProgram} {ty : Option LMonoTy} {s : StateLabel}
    (h : quantRange Γ ty s = none) (k : Lambda.QuantifierKind) (body : CExpr) :
    guardRange Γ ty k s body = body := by
  simp [guardRange, h]

/-- A binder type with tags (`binderTags`) has no range (`quantRange`): `guardObj` guards it. -/
theorem quantRange_of_binderTags {Γ : UnorderedProgram} {ty : Option LMonoTy} {ns : List String}
    (h : binderTags Γ ty = some ns) (s : StateLabel) : quantRange Γ ty s = none := by
  simp [quantRange, h]

/-- The guard of a range (`guardRange`) determines the body. -/
theorem guardRange_inj {Γ : UnorderedProgram} {ty : Option LMonoTy} {k : Lambda.QuantifierKind}
    {s : StateLabel} {b b' : CExpr} : guardRange Γ ty k s b = guardRange Γ ty k s b' ↔ b = b' := by
  unfold guardRange
  cases quantRange Γ ty s with
  | none => rfl
  | some g =>
    cases k <;> simp only [Option.elim, guardQ, boolOpT] <;>
      exact ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩

/-- The range of the binder type `ty` (`quantRange`) reads the heap: a nullable reference, a
constrained type over a class, or a constrained type whose constraint reads the heap. -/
@[expose] def rangeReadsHeap (Γ : UnorderedProgram) (ty : Option LMonoTy) : Bool :=
  (quantRange Γ ty .current).any fun g => (LExpr.freeVars g).any (·.1 == heapIdent)

/-- The variables that a call of each operator, and a quantifier over each binder type, read at
the current stamp in `Γ` (`ReadsOf`): the heap and the globals of a state-reading function, which
its erasure `StateFunc.callT` reads; the heap for a quantifier over objects, whose guard
(`guardObj`) reads it, and for a quantifier whose range reads it (`rangeReadsHeap`); none for every
other operator and binder type. -/
@[expose] def _root_.Cortex.UnorderedProgram.sfReads (Γ : UnorderedProgram) : ReadsOf
  | .op n => ((Γ.findStateFunc? n).map fun f => heapIdent :: f.globals.map (·.1)).getD []
  | .binder ty =>
    if (binderTags Γ ty).isSome || rangeReadsHeap Γ ty then [heapIdent] else []

/-- A call of a state-reading function, and a quantifier over objects, reads the heap. -/
theorem _root_.Cortex.UnorderedProgram.sfReads_readsHeap (Γ : UnorderedProgram) :
    Γ.sfReads.ReadsHeap := fun n h => by
  cases n with
  | op n =>
    simp only [UnorderedProgram.sfReads] at h ⊢
    revert h; cases Γ.findStateFunc? n <;> simp
  | binder ty =>
    simp only [UnorderedProgram.sfReads] at h ⊢
    revert h; split <;> simp

/-- A quantifier reads only the heap. -/
theorem _root_.Cortex.UnorderedProgram.sfReads_binder_mem {Γ : UnorderedProgram}
    {ty : Option LMonoTy} {y : Core.CoreIdent} (h : y ∈ Γ.sfReads (.binder ty)) :
    y = heapIdent := by
  simp only [UnorderedProgram.sfReads] at h
  split at h <;> simp_all

/-- Whether a name is plain: it has no `.` and no `$`, and is not Core's `select` or `update`.
The operators that the passes build terms over have names that are not plain (`Heap.read`,
`C.f`, `C$Tag`, `Array$length`, `Int.Le`, …), so none of them is a function with a plain name. -/
@[expose] def plainName (n : String) : Bool :=
  !n.toList.contains '.' && !n.toList.contains '$' && n != "select" && n != "update"

/-- The name `C.f` of a field constant is not plain. -/
@[simp] theorem plainName_fieldConstName (r : FieldRef) : plainName (fieldConstName r) = false := by
  have h : '.' ∈ (fieldConstName r).toList := by
    simp [fieldConstName, String.toList_append, show toString "." = "." from rfl]
  simp [plainName, h]

/-- A name with a `.` is not plain. -/
theorem plainName_of_dot {n : String} (h : '.' ∈ n.toList) : plainName n = false := by
  simp [plainName, h]

/-- A name with a `$` is not plain. -/
theorem plainName_of_dollar {n : String} (h : '$' ∈ n.toList) : plainName n = false := by
  simp [plainName, h]

/-- The name `Array$Tag$…` of an array tag is not plain. -/
@[simp] theorem plainName_arrayTagName (t : LMonoTy) : plainName (arrayTagName t) = false :=
  plainName_of_dollar (by simp [arrayTagName, String.toList_append])

/-- The name `Array$elems$…` of an element map is not plain. -/
@[simp] theorem plainName_elemsName (t : LMonoTy) : plainName (elemsName t) = false := by
  have h : '$' ∈ (elemsName t).toList := by simp [elemsName, String.toList_append]
  simp [plainName, h]

/-- The state-reading functions of `Γ` have plain names (`plainName`). -/
@[expose] def _root_.Cortex.UnorderedProgram.sfNamesPlain (Γ : UnorderedProgram) : Bool :=
  Γ.stateFunctions.all (plainName ·.name)

/-- In a program whose state-reading functions have plain names, an operator whose name is not
plain is no state-reading function. -/
theorem _root_.Cortex.UnorderedProgram.findStateFunc?_eq_none_of_not_plain {Γ : UnorderedProgram}
    (h : Γ.sfNamesPlain = true) {n : String} (hn : plainName n = false) :
    Γ.findStateFunc? n = none := by
  cases hf : Γ.findStateFunc? n with
  | none => rfl
  | some f =>
    have hm := List.mem_of_find?_eq_some hf
    have he : f.name = n := by simpa using List.find?_some hf
    have := List.all_eq_true.1 h f hm
    simp [he, hn] at this

/-- In a program whose state-reading functions have plain names, no field constant is one. -/
theorem _root_.Cortex.UnorderedProgram.findStateFunc?_fieldConst {Γ : UnorderedProgram}
    (h : Γ.sfNamesPlain = true) (r : FieldRef) : Γ.findStateFunc? (fieldConstName r) = none :=
  Γ.findStateFunc?_eq_none_of_not_plain h (plainName_fieldConstName r)

/-- In a program whose state-reading functions have plain names, the element map
`Array$elems$…` is no state-reading function. -/
theorem _root_.Cortex.UnorderedProgram.findStateFunc?_elemsName {Γ : UnorderedProgram}
    (h : Γ.sfNamesPlain = true) (t : LMonoTy) : Γ.findStateFunc? (elemsName t) = none :=
  Γ.findStateFunc?_eq_none_of_not_plain h (plainName_elemsName t)

/-- In a program whose state-reading functions have plain names, the array tag `Array$Tag$…` is no
state-reading function. -/
theorem _root_.Cortex.UnorderedProgram.findStateFunc?_arrayTagName {Γ : UnorderedProgram}
    (h : Γ.sfNamesPlain = true) (t : LMonoTy) : Γ.findStateFunc? (arrayTagName t) = none :=
  Γ.findStateFunc?_eq_none_of_not_plain h (plainName_arrayTagName t)

/-- In a program whose state-reading functions have plain names, an operator whose name is not
plain reads nothing. -/
theorem _root_.Cortex.UnorderedProgram.sfReads_eq_nil_of_not_plain {Γ : UnorderedProgram}
    (h : Γ.sfNamesPlain = true) {n : String} (hn : plainName n = false) :
    Γ.sfReads (.op n) = [] := by
  simp [UnorderedProgram.sfReads, Γ.findStateFunc?_eq_none_of_not_plain h hn]

/-- In a program whose state-reading functions have plain names, an operator named `a ++ b` with a
`.` in `b` is no state-reading function. -/
theorem _root_.Cortex.UnorderedProgram.findStateFunc?_append_dot {Γ : UnorderedProgram}
    (h : Γ.sfNamesPlain = true) (a b : String) (hb : '.' ∈ b.toList := by decide) :
    Γ.findStateFunc? (a ++ b) = none :=
  Γ.findStateFunc?_eq_none_of_not_plain h (plainName_of_dot (by simp [String.toList_append, hb]))

/-- In a program whose state-reading functions have plain names, the tag constant `C$Tag` is no
state-reading function. -/
theorem _root_.Cortex.UnorderedProgram.findStateFunc?_tagConst {Γ : UnorderedProgram}
    (h : Γ.sfNamesPlain = true) (c : TypeName) :
    Γ.findStateFunc? (toString c ++ toString "$Tag") = none :=
  Γ.findStateFunc?_eq_none_of_not_plain h (plainName_of_dollar (by
    simp only [String.toList_append, List.mem_append, show toString "$Tag" = "$Tag" from rfl]
    exact .inr (by decide)))

/-- What the calls of operators and the quantifiers read depends only on the state-reading
functions, the tags of binder types and the ranges of binder types (`quantRange`), since a
quantifier whose range reads the heap reads it (`rangeReadsHeap`). -/
theorem _root_.Cortex.UnorderedProgram.sfReads_congr {Γ₁ Γ₂ : UnorderedProgram}
    (h : Γ₁.stateFunctions = Γ₂.stateFunctions) (hb : binderTags Γ₁ = binderTags Γ₂)
    (hq : quantRange Γ₁ = quantRange Γ₂) :
    Γ₁.sfReads = Γ₂.sfReads := by
  funext n
  cases n <;> simp only [UnorderedProgram.sfReads, UnorderedProgram.findStateFunc?, h, hb,
    rangeReadsHeap, hq] <;> rfl

/-- A program without state-reading functions has calls that read nothing. -/
theorem _root_.Cortex.UnorderedProgram.sfReads_op_eq_nil {Γ : UnorderedProgram}
    (h : Γ.stateFunctions = []) (n : String) : Γ.sfReads (.op n) = [] := by
  simp [UnorderedProgram.sfReads, UnorderedProgram.findStateFunc?_eq_none h]

mutual
/-- The Core term of a Cortex expression at the ambient stamp `s`, its type annotations erased by
`eraseMono`. A read of a variable bound to the stamp `t` reads its name at `t`
(`StateLabel.ident`), and so does the heap variable that a read of a field or of an element
names. A read of a field is the heap API's `Heap.read` of the heap variable, the receiver's term
and the field constant, at the field's erased type; a read of an element at the type `t` is the
array API's read of the element (`elemAtT`) in the heap variable, at `t` erased. A time binder
`e@t` is the term of `e` at the stamp `t`. -/
@[expose] def LocExpr.lower (Γ : UnorderedProgram) :
    LocExpr → (s : StateLabel := .current) → CExpr
  | .const m c, _ => .const m c
  | .op m o ty, s => match Γ.findStateFunc? o.name with
    | some f => f.callT Γ s
    | none => .op m o (ty.map (eraseMono Γ))
  | .bvar m i, _ => .bvar m i
  | .read m l ty, s => Location.lower Γ m ty l s
  | .abs m n ty e, s => .abs m n (ty.map (eraseMono Γ)) (LocExpr.lower Γ e s)
  | .quant m k n ty tr e, s =>
    .quant m k n (ty.map (eraseMono Γ)) (LocExpr.lower Γ tr s)
      (guardObj Γ ty k (.read Core.coreLoc (s.ident heapIdent) none) (.bvar m 0)
        (guardRange Γ ty k s (LocExpr.lower Γ e s)))
  | .app m f e, s => .app m (LocExpr.lower Γ f s) (LocExpr.lower Γ e s)
  | .ite m c t e, s => .ite m (LocExpr.lower Γ c s) (LocExpr.lower Γ t s) (LocExpr.lower Γ e s)
  | .eq m a b, s => .eq m (LocExpr.lower Γ a s) (LocExpr.lower Γ b s)
/-- The Core term of the read of a location with the annotation `ty` and metadata `m`, at the
ambient stamp `s`. -/
@[expose] def Location.lower (Γ : UnorderedProgram) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) : Location → (s : StateLabel := .current) → CExpr
  | .var x, s => .read m (s.ident x) (ty.map (eraseMono Γ))
  | .field r f, s =>
    match Γ.findField? f with
    | some d =>
      readT (fieldMonoTy Γ d) (.read Core.coreLoc (s.ident heapIdent) none)
        (LocExpr.lower Γ r s) (fieldConst f (fieldMonoTy Γ d))
    | none => unsupportedRead m (LocExpr.lower Γ r s) (s.ident heapIdent)
  | .elem a i, s =>
    match ty with
    | some t => elemAtT (eraseMono Γ t) (.read Core.coreLoc (s.ident heapIdent) none)
        (LocExpr.lower Γ a s) (LocExpr.lower Γ i s)
    | none =>
      unsupportedRead m (.app m (LocExpr.lower Γ a s) (LocExpr.lower Γ i s)) (s.ident heapIdent)
  | .stateAt e t, _ => LocExpr.lower Γ e t
end

/-- The body of the Core function `f$heap` of the state-reading function `f`: the erasure of the
body of `f`, each free variable annotated at its type among the formals (`StateFunc.formals`). -/
@[expose] def _root_.Cortex.StateFunc.bodyT (Γ : UnorderedProgram) (f : StateFunc) :
    Core.Expression.Expr :=
  (LocExpr.lower Γ f.body).annotateFvars fun x => (f.formals Γ).lookup x

/-- The Core function `f$heap` of the state-reading function `f`: the formals
`StateFunc.formals`, the erased output type of `f`, and the body `StateFunc.bodyT`. -/
@[expose] def _root_.Cortex.StateFunc.toFunc (Γ : UnorderedProgram) (f : StateFunc) :
    LFunc Core.CoreLParams :=
  LFuncG.mk ⟨f.heapName, ()⟩ (inputs := f.formals Γ) (output := eraseMono Γ f.output)
    (body := some (f.bodyT Γ))

/-- `binderTags` reads the program only through the erasure of types and the composites. -/
theorem binderTags_congr {Γ Γ' : UnorderedProgram} (hm : eraseMono Γ' = eraseMono Γ)
    (hc : Γ'.composites = Γ.composites) : binderTags Γ' = binderTags Γ := by
  have hpar : Γ'.parents = Γ.parents := by
    funext n; simp only [UnorderedProgram.parents, UnorderedProgram.findComposite?, hc]
  have hgo : ∀ sup n l, UnorderedProgram.isSubtype.go Γ' sup n l =
      UnorderedProgram.isSubtype.go Γ sup n l := by
    intro sup n
    induction n with
    | zero => intro l; rfl
    | succ n ih => intro l; cases l <;> simp only [UnorderedProgram.isSubtype.go, ih, hpar]
  have hs : ∀ a b, Γ'.isSubtype a b = Γ.isSubtype a b := by
    intro a b; simp only [UnorderedProgram.isSubtype, hgo, hc]
  funext ty; simp only [binderTags, isObjBinder, hm, hc, hs]; rfl

/-- A term found by `mapM` in the option monad is the image of an element. -/
theorem List.mapM_option_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; cases hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self .., hz⟩
    · obtain ⟨x', hx', h'⟩ := List.mapM_option_mem hzs y hy
      exact ⟨x', List.mem_cons_of_mem _ hx', h'⟩

/-- `mapM` in the option monad of functions that agree on the list. -/
theorem List.mapM_option_congr {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x (List.mem_cons_self ..),
      List.mapM_option_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- `mapM` in the option monad of a function that maps the images of `f` by `F`, over a list
mapped by `φ`. -/
theorem List.mapM_option_map {α α' β β' : Type} {f : α → Option β} {f' : α' → Option β'}
    {φ : α → α'} {F : β → β'} :
    ∀ {xs : List α}, (∀ x ∈ xs, f' (φ x) = (f x).map F) →
      (xs.map φ).mapM f' = (xs.mapM f).map (List.map F)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.mapM_cons, h x (List.mem_cons_self ..),
      List.mapM_option_map fun y hy => h y (List.mem_cons_of_mem _ hy)]
    cases f x <;> cases xs.mapM f <;> rfl

/-- `isSubtype` reads the program only through the composites. -/
theorem UnorderedProgram.isSubtype_congr {Γ Γ' : UnorderedProgram}
    (hc : Γ'.composites = Γ.composites) : Γ'.isSubtype = Γ.isSubtype := by
  have hpar : Γ'.parents = Γ.parents := by
    funext n; simp only [UnorderedProgram.parents, UnorderedProgram.findComposite?, hc]
  have hgo : ∀ sup n l, UnorderedProgram.isSubtype.go Γ' sup n l =
      UnorderedProgram.isSubtype.go Γ sup n l := by
    intro sup n
    induction n with
    | zero => intro l; rfl
    | succ n ih => intro l; cases l <;> simp only [UnorderedProgram.isSubtype.go, ih, hpar]
  funext a b; simp only [UnorderedProgram.isSubtype, hgo, hc]

/-- `hasRangeTy` reads the program only through the constrained types. -/
theorem hasRangeTy_congr {Γ Γ' : UnorderedProgram} (hk : Γ'.constrained = Γ.constrained) :
    hasRangeTy Γ' = hasRangeTy Γ := by
  funext ty; unfold hasRangeTy; rw [hk]

/-- `rangeWith` reads the program only through the tags of binder types, the composites and the
constrained types. -/
theorem rangeWith_congr {Γ Γ' : UnorderedProgram} (hb : binderTags Γ' = binderTags Γ)
    (hc : Γ'.composites = Γ.composites) (hk : Γ'.constrained = Γ.constrained)
    {P P' : String → Option CExpr} (hP : P' = P) : rangeWith Γ' P' = rangeWith Γ P := by
  have hsub := UnorderedProgram.isSubtype_congr hc
  funext ty h
  unfold rangeWith
  rw [hb, hc, hk, hsub, hP]

/-- `guardObj` reads the program only through the tags of binder types. -/
theorem guardObj_congr {Γ Γ' : UnorderedProgram} (hb : binderTags Γ' = binderTags Γ) :
    @guardObj Location Γ' = @guardObj Location Γ := by
  funext ty k h o body; simp only [guardObj, hb]

/-- `guardObj` on Core terms reads the program only through the tags of binder types. -/
theorem guardObjC_congr {Γ Γ' : UnorderedProgram} (hb : binderTags Γ' = binderTags Γ) :
    @guardObj Core.CoreLParams.mono.base.Identifier Γ' =
      @guardObj Core.CoreLParams.mono.base.Identifier Γ := by
  funext ty k h o body; simp only [guardObj, hb]

mutual
/-- `LocExpr.lowerRangeWith` reads the program only through the erasure of types, the
state-reading functions, the fields, the tags of binder types and the binder types that have a
range. -/
theorem LocExpr.lowerRangeWith_congr {Γ Γ' : UnorderedProgram} (hm : eraseMono Γ' = eraseMono Γ)
    (hs : Γ'.stateFunctions = Γ.stateFunctions) (hf : Γ'.findField? = Γ.findField?)
    (hb : binderTags Γ' = binderTags Γ)
    (hh : hasRangeTy Γ' = hasRangeTy Γ) (R : Option LMonoTy → Option CExpr) :
    ∀ e : LocExpr, LocExpr.lowerRangeWith Γ' R e = LocExpr.lowerRangeWith Γ R e
  | .const _ _ | .bvar _ _ => rfl
  | .op _ o _ => by
    simp only [LocExpr.lowerRangeWith, UnorderedProgram.findStateFunc?, hs]
    split <;> simp [StateFunc.callT, StateFunc.heapFnTy, StateFunc.formals, hm]
  | .read m l _ => by
    simp only [LocExpr.lowerRangeWith]
    exact Location.lowerRangeWith_congr hm hs hf hb hh R m l
  | .abs _ _ _ e => by
    simp only [LocExpr.lowerRangeWith, hm, LocExpr.lowerRangeWith_congr hm hs hf hb hh R e]
  | .quant _ _ _ _ tr e => by
    simp only [LocExpr.lowerRangeWith, innerGuard, hm, hb, hh, guardObjC_congr hb,
      LocExpr.lowerRangeWith_congr hm hs hf hb hh R tr,
      LocExpr.lowerRangeWith_congr hm hs hf hb hh R e]
  | .app _ f e | .eq _ f e => by
    simp only [LocExpr.lowerRangeWith, LocExpr.lowerRangeWith_congr hm hs hf hb hh R f,
      LocExpr.lowerRangeWith_congr hm hs hf hb hh R e]
  | .ite _ c t e => by
    simp only [LocExpr.lowerRangeWith, LocExpr.lowerRangeWith_congr hm hs hf hb hh R c,
      LocExpr.lowerRangeWith_congr hm hs hf hb hh R t,
      LocExpr.lowerRangeWith_congr hm hs hf hb hh R e]
/-- `Location.lowerRangeWith` reads the program as `LocExpr.lowerRangeWith` does. -/
theorem Location.lowerRangeWith_congr {Γ Γ' : UnorderedProgram} (hm : eraseMono Γ' = eraseMono Γ)
    (hs : Γ'.stateFunctions = Γ.stateFunctions) (hf : Γ'.findField? = Γ.findField?)
    (hb : binderTags Γ' = binderTags Γ)
    (hh : hasRangeTy Γ' = hasRangeTy Γ) (R : Option LMonoTy → Option CExpr)
    (m : Core.ExpressionMetadata) :
    ∀ l : Location, Location.lowerRangeWith Γ' R m l = Location.lowerRangeWith Γ R m l
  | .var _ | .elem .. | .stateAt .. => rfl
  | .field r f => by
    simp only [Location.lowerRangeWith, hf, fieldMonoTy, hm,
      LocExpr.lowerRangeWith_congr hm hs hf hb hh R r]
end

/-- `findField?` reads the program only through the composites. -/
theorem findField?_congr {Γ Γ' : UnorderedProgram} (hc : Γ'.composites = Γ.composites) :
    Γ'.findField? = Γ.findField? := by
  funext r; simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?, hc]

/-- `LocExpr.lowerRangeF` reads the program only through the erasure of types, the
state-reading functions, the composites and the constrained types. -/
theorem LocExpr.lowerRangeF_congr {Γ Γ' : UnorderedProgram} (hm : eraseMono Γ' = eraseMono Γ)
    (hs : Γ'.stateFunctions = Γ.stateFunctions) (hc : Γ'.composites = Γ.composites)
    (hk : Γ'.constrained = Γ.constrained) :
    ∀ fuel, LocExpr.lowerRangeF Γ' fuel = LocExpr.lowerRangeF Γ fuel
  | 0 =>
    funext (LocExpr.lowerRangeWith_congr hm hs (findField?_congr hc) (binderTags_congr hm hc)
      (hasRangeTy_congr hk) _)
  | fuel + 1 => by
    have ih := LocExpr.lowerRangeF_congr hm hs hc hk fuel
    have hP : predRangeWith Γ' (LocExpr.lowerRangeF Γ' fuel) =
        predRangeWith Γ (LocExpr.lowerRangeF Γ fuel) := by
      funext c; simp only [predRangeWith, rangeAtoms, hk, ih]
    funext e
    simp only [LocExpr.lowerRangeF, rangeWith_congr (binderTags_congr hm hc) hc hk hP]
    exact LocExpr.lowerRangeWith_congr hm hs (findField?_congr hc) (binderTags_congr hm hc)
      (hasRangeTy_congr hk) _ e

/-- `LocExpr.lowerRange` reads the program only through the erasure of types, the state-reading
functions, the composites and the constrained types. -/
theorem LocExpr.lowerRange_congr {Γ Γ' : UnorderedProgram} (hm : eraseMono Γ' = eraseMono Γ)
    (hs : Γ'.stateFunctions = Γ.stateFunctions) (hc : Γ'.composites = Γ.composites)
    (hk : Γ'.constrained = Γ.constrained) :
    ∀ e : LocExpr, LocExpr.lowerRange Γ' e = LocExpr.lowerRange Γ e := by
  intro e
  simp only [LocExpr.lowerRange, hk, LocExpr.lowerRangeF_congr hm hs hc hk]

/-- `quantRange` reads the program only through the erasure of types, the composites, the
constrained types and the state-reading functions. -/
theorem quantRange_congr {Γ Γ' : UnorderedProgram} (hm : eraseMono Γ' = eraseMono Γ)
    (hc : Γ'.composites = Γ.composites) (hk : Γ'.constrained = Γ.constrained)
    (hs : Γ'.stateFunctions = Γ.stateFunctions) :
    quantRange Γ' = quantRange Γ := by
  have hsub := UnorderedProgram.isSubtype_congr hc
  have hr : classRange Γ' = classRange Γ := by
    funext c o s; simp only [classRange, hc, hsub]
  have hl : LocExpr.lowerRange Γ' = LocExpr.lowerRange Γ := by
    funext e; exact LocExpr.lowerRange_congr hm hs hc hk e
  have hp : predRange Γ' = predRange Γ := by
    funext c; simp only [predRange, rangeAtoms, hk, hl]
  funext ty s
  unfold quantRange
  simp only [binderTags_congr hm hc, hc, hk, hr, hp]

/-- The variables that the calls of the operators of `rd` read, and none for a quantifier: the
reads of `rd` that are calls (`LocExpr.noCalls` of `opReads rd` says that an expression calls no
operator `rd` lists variables for). -/
@[expose] def opReads (rd : ReadsOf) : ReadsOf
  | .op n => rd (.op n)
  | .binder _ => []

mutual
/-- `LocExpr.lowerRangeWith` of an expression that calls no state-reading function
(`LocExpr.noCalls` of `opReads`) is the same in a program without state-reading functions with
the same erasure of types, fields, tags of binder types and binder types that have a range. -/
theorem LocExpr.lowerRangeWith_of_heapFree {Γ Γ₀ : UnorderedProgram}
    (hm : eraseMono Γ₀ = eraseMono Γ) (h₀ : Γ₀.stateFunctions = [])
    (hf : Γ₀.findField? = Γ.findField?)
    (hb : binderTags Γ₀ = binderTags Γ) (hh : hasRangeTy Γ₀ = hasRangeTy Γ)
    (R : Option LMonoTy → Option CExpr) :
    ∀ e : LocExpr, LocExpr.noCalls (opReads Γ.sfReads) e = true →
      LocExpr.lowerRangeWith Γ₀ R e = LocExpr.lowerRangeWith Γ R e
  | .const _ _, _ | .bvar _ _, _ => rfl
  | .op _ o _, h => by
    simp only [LocExpr.lowerRangeWith, UnorderedProgram.findStateFunc?_eq_none h₀]
    cases hf : Γ.findStateFunc? o.name with
    | some f => exact absurd h (by simp [LocExpr.noCalls, opReads, UnorderedProgram.sfReads, hf])
    | none => simp [hm]
  | .read m l _, h => by
    simp only [LocExpr.noCalls] at h
    simp only [LocExpr.lowerRangeWith]
    exact Location.lowerRangeWith_of_heapFree hm h₀ hf hb hh R m l h
  | .abs _ _ _ e, h => by
    simp only [LocExpr.noCalls] at h
    simp only [LocExpr.lowerRangeWith, hm,
      LocExpr.lowerRangeWith_of_heapFree hm h₀ hf hb hh R e h]
  | .quant _ _ _ _ tr e, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    simp only [LocExpr.lowerRangeWith, innerGuard, hm, hb, hh, guardObjC_congr hb,
      LocExpr.lowerRangeWith_of_heapFree hm h₀ hf hb hh R tr h.1.1,
      LocExpr.lowerRangeWith_of_heapFree hm h₀ hf hb hh R e h.2]
  | .app _ f e, h | .eq _ f e, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    simp only [LocExpr.lowerRangeWith, LocExpr.lowerRangeWith_of_heapFree hm h₀ hf hb hh R f h.1,
      LocExpr.lowerRangeWith_of_heapFree hm h₀ hf hb hh R e h.2]
  | .ite _ c t e, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    simp only [LocExpr.lowerRangeWith,
      LocExpr.lowerRangeWith_of_heapFree hm h₀ hf hb hh R c h.1.1,
      LocExpr.lowerRangeWith_of_heapFree hm h₀ hf hb hh R t h.1.2,
      LocExpr.lowerRangeWith_of_heapFree hm h₀ hf hb hh R e h.2]
/-- `Location.lowerRangeWith` of a location that calls no state-reading function is the same in
a program without state-reading functions, as for `LocExpr.lowerRangeWith_of_heapFree`. -/
theorem Location.lowerRangeWith_of_heapFree {Γ Γ₀ : UnorderedProgram}
    (hm : eraseMono Γ₀ = eraseMono Γ) (h₀ : Γ₀.stateFunctions = [])
    (hf : Γ₀.findField? = Γ.findField?)
    (hb : binderTags Γ₀ = binderTags Γ) (hh : hasRangeTy Γ₀ = hasRangeTy Γ)
    (R : Option LMonoTy → Option CExpr) (m : Core.ExpressionMetadata) :
    ∀ l : Location, Location.noCalls (opReads Γ.sfReads) l = true →
      Location.lowerRangeWith Γ₀ R m l = Location.lowerRangeWith Γ R m l
  | .var _, _ | .elem .., _ | .stateAt .., _ => rfl
  | .field r f, h => by
    simp only [Location.noCalls] at h
    simp only [Location.lowerRangeWith, hf, fieldMonoTy, hm,
      LocExpr.lowerRangeWith_of_heapFree hm h₀ hf hb hh R r h]
end

/-- `LocExpr.lowerRangeF` of an expression that calls no state-reading function is the same in a
program without state-reading functions with the same erasure of types, composites and
constrained types, when the constraints of the constrained types call none either. -/
theorem LocExpr.lowerRangeF_of_heapFree {Γ Γ₀ : UnorderedProgram}
    (hm : eraseMono Γ₀ = eraseMono Γ) (hc : Γ₀.composites = Γ.composites)
    (hk : Γ₀.constrained = Γ.constrained) (h₀ : Γ₀.stateFunctions = [])
    (hp : ∀ c, ∀ p ∈ rangeAtoms Γ c, LocExpr.noCalls (opReads Γ.sfReads) p = true) :
    ∀ fuel (e : LocExpr), LocExpr.noCalls (opReads Γ.sfReads) e = true →
      LocExpr.lowerRangeF Γ₀ fuel e = LocExpr.lowerRangeF Γ fuel e
  | 0, e, h =>
    LocExpr.lowerRangeWith_of_heapFree hm h₀ (findField?_congr hc) (binderTags_congr hm hc)
      (hasRangeTy_congr hk) _ e h
  | fuel + 1, e, h => by
    have hP : predRangeWith Γ₀ (LocExpr.lowerRangeF Γ₀ fuel) =
        predRangeWith Γ (LocExpr.lowerRangeF Γ fuel) := by
      funext c
      have ha : rangeAtoms Γ₀ c = rangeAtoms Γ c := by simp only [rangeAtoms, hk]
      simp only [predRangeWith, ha, List.mapM_option_congr fun p hp' =>
        LocExpr.lowerRangeF_of_heapFree hm hc hk h₀ hp fuel p (hp c p hp')]
    simp only [LocExpr.lowerRangeF, rangeWith_congr (binderTags_congr hm hc) hc hk hP]
    exact LocExpr.lowerRangeWith_of_heapFree hm h₀ (findField?_congr hc) (binderTags_congr hm hc)
      (hasRangeTy_congr hk) _ e h

/-- The Core term as a constraint (`LocExpr.lowerRange`) of an expression that calls no
state-reading function (`LocExpr.noCalls` of `opReads`) is the same in a program without
state-reading functions with the same erasure of types, composites and constrained types, when
the constraints of the constrained types, which the ranges of its quantifiers read, call none
either. -/
theorem LocExpr.lowerRange_of_heapFree {Γ Γ₀ : UnorderedProgram} (hm : eraseMono Γ₀ = eraseMono Γ)
    (hc : Γ₀.composites = Γ.composites) (hk : Γ₀.constrained = Γ.constrained)
    (h₀ : Γ₀.stateFunctions = [])
    (hp : ∀ c, ∀ p ∈ rangeAtoms Γ c, LocExpr.noCalls (opReads Γ.sfReads) p = true) :
    ∀ e : LocExpr, LocExpr.noCalls (opReads Γ.sfReads) e = true →
      LocExpr.lowerRange Γ₀ e = LocExpr.lowerRange Γ e := by
  intro e h
  simp only [LocExpr.lowerRange, hk]
  exact LocExpr.lowerRangeF_of_heapFree hm hc hk h₀ hp _ e h

/-- A test of terms that holds of the terms `gs` and of their conjunctions holds of their
conjunction (`conjoinT`). -/
theorem conjoinT_all (P : CExpr → Prop) (hand : ∀ a b, P a → P b → P (boolOpT "Bool.And" a b)) :
    ∀ {gs : List CExpr} {g : CExpr}, (∀ a ∈ gs, P a) → conjoinT gs = some g → P g
  | [], _, _, h => by cases h
  | a :: gs, g, ha, h => by
    simp only [conjoinT, Option.some.injEq] at h
    subst h
    have : ∀ (acc : CExpr) (l : List CExpr), P acc → (∀ b ∈ l, P b) →
        P (l.foldl (boolOpT "Bool.And") acc) := by
      intro acc l
      induction l generalizing acc with
      | nil => exact fun h _ => h
      | cons b l ih =>
        exact fun h hl => ih _ (hand _ _ h (hl b (List.mem_cons_self ..)))
          fun c hc => hl c (List.mem_cons_of_mem _ hc)
    exact this a gs (ha a (List.mem_cons_self ..)) fun b hb => ha b (List.mem_cons_of_mem _ hb)

/-- A map of terms that commutes with Core's `Bool.And` (`boolOpT`) commutes with conjunctions
(`conjoinT`). -/
theorem conjoinT_map (F : CExpr → CExpr)
    (hand : ∀ a b, F (boolOpT "Bool.And" a b) = boolOpT "Bool.And" (F a) (F b))
    (gs : List CExpr) : conjoinT (gs.map F) = (conjoinT gs).map F := by
  cases gs with
  | nil => rfl
  | cons a gs =>
    simp only [List.map_cons, conjoinT, Option.map_some, Option.some.injEq]
    induction gs generalizing a with
    | nil => rfl
    | cons b gs ih => simp only [List.map_cons, List.foldl_cons, ← hand, ih]

/-- The constraint part of a range (`predRange`) is the conjunction of the Core terms of its
atoms (`rangeAtoms`). -/
theorem predRange_eq_some {Γ : UnorderedProgram} {c : String} {g : CExpr} :
    predRange Γ c = some g ↔
      ∃ gs, (rangeAtoms Γ c).mapM (LocExpr.lowerRange Γ) = some gs ∧ conjoinT gs = some g := by
  simp only [predRange, bind, Option.bind_eq_some_iff]

/-- A test of terms that holds of the Core term of each atom of a range (`rangeAtoms`) and of
conjunctions holds of its constraint part (`predRange`). -/
theorem predRange_all {Γ : UnorderedProgram} {c : String} {g : CExpr} (P : CExpr → Prop)
    (hand : ∀ a b, P a → P b → P (boolOpT "Bool.And" a b))
    (hp : ∀ p ∈ rangeAtoms Γ c, ∀ q, LocExpr.lowerRange Γ p = some q → P q)
    (h : predRange Γ c = some g) : P g := by
  obtain ⟨gs, hgs, hg⟩ := predRange_eq_some.1 h
  refine conjoinT_all P hand (fun a ha => ?_) hg
  obtain ⟨p, hp', hq⟩ := List.mapM_option_mem hgs a ha
  exact hp p hp' a hq

/-- A program whose constrained types have constraints that call no state-reading function
(`LocExpr.noCalls` of `opReads`) gives the ranges (`quantRange`) it gives in a program without
state-reading functions with the same erasure of types, composites and constrained types. -/
theorem quantRange_of_heapFree {Γ Γ₀ : UnorderedProgram} (hm : eraseMono Γ₀ = eraseMono Γ)
    (hc : Γ₀.composites = Γ.composites) (hk : Γ₀.constrained = Γ.constrained)
    (h₀ : Γ₀.stateFunctions = [])
    (hp : ∀ c, ∀ p ∈ rangeAtoms Γ c, LocExpr.noCalls (opReads Γ.sfReads) p = true) :
    quantRange Γ₀ = quantRange Γ := by
  have hsub := UnorderedProgram.isSubtype_congr hc
  have hr : classRange Γ₀ = classRange Γ := by
    funext c o s; simp only [classRange, hc, hsub]
  have ha : ∀ c, rangeAtoms Γ₀ c = rangeAtoms Γ c := fun c => by simp only [rangeAtoms, hk]
  have key : predRange Γ₀ = predRange Γ := by
    funext c
    simp only [predRange, ha, List.mapM_option_congr fun p hp' =>
      LocExpr.lowerRange_of_heapFree hm hc hk h₀ hp p (hp c p hp')]
  have hb := binderTags_congr hm hc
  funext ty s
  unfold quantRange
  rw [hb, hc, hk, hr, key]

mutual
/-- The Core term of an expression depends on the program only through the erasure of types, the
lookup of fields, the state-reading functions, the composites and the ranges of quantifier
binders. -/
theorem LocExpr.lower_congr {Γ Γ' : UnorderedProgram} (hm : eraseMono Γ' = eraseMono Γ)
    (hf : ∀ r, Γ'.findField? r = Γ.findField? r)
    (hs : Γ'.stateFunctions = Γ.stateFunctions) (hc : Γ'.composites = Γ.composites)
    (hq : quantRange Γ' = quantRange Γ) :
    ∀ (e : LocExpr) (s : StateLabel := .current),
    LocExpr.lower Γ' e s = LocExpr.lower Γ e s
  | .const _ _, _ => rfl
  | .op _ _ _, _ => by
    simp only [LocExpr.lower, UnorderedProgram.findStateFunc?, hs]
    split <;> simp [StateFunc.callT, StateFunc.heapFnTy, StateFunc.formals, hm]
  | .bvar _ _, _ => rfl
  | .read m l ty, s => by
    simp only [LocExpr.lower]
    exact Location.lower_congr hm hf hs hc hq m ty l s
  | .abs _ _ _ e, s => by simp [LocExpr.lower, hm, LocExpr.lower_congr hm hf hs hc hq e s]
  | .quant _ _ _ _ tr e, s => by
    simp [LocExpr.lower, hm, guardObj, binderTags_congr hm hc, guardRange, hq,
      LocExpr.lower_congr hm hf hs hc hq tr s,
      LocExpr.lower_congr hm hf hs hc hq e s]
  | .app _ f e, s => by
    simp [LocExpr.lower, LocExpr.lower_congr hm hf hs hc hq f s,
      LocExpr.lower_congr hm hf hs hc hq e s]
  | .ite _ c t e, s => by
    simp [LocExpr.lower, LocExpr.lower_congr hm hf hs hc hq c s,
      LocExpr.lower_congr hm hf hs hc hq t s, LocExpr.lower_congr hm hf hs hc hq e s]
  | .eq _ a b, s => by
    simp [LocExpr.lower, LocExpr.lower_congr hm hf hs hc hq a s,
      LocExpr.lower_congr hm hf hs hc hq b s]
/-- The Core term of a location's read depends on the program only through the erasure of types,
the lookup of fields, the state-reading functions, the composites and the ranges of quantifier
binders. -/
theorem Location.lower_congr {Γ Γ' : UnorderedProgram} (hm : eraseMono Γ' = eraseMono Γ)
    (hf : ∀ r, Γ'.findField? r = Γ.findField? r)
    (hs : Γ'.stateFunctions = Γ.stateFunctions) (hc : Γ'.composites = Γ.composites)
    (hq : quantRange Γ' = quantRange Γ)
    (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) : ∀ (l : Location) (s : StateLabel := .current),
    Location.lower Γ' m ty l s = Location.lower Γ m ty l s
  | .var _, _ => by simp [Location.lower, hm]
  | .field r f, s => by
    simp only [Location.lower, hf f, LocExpr.lower_congr hm hf hs hc hq r s]
    cases Γ.findField? f with
    | none => rfl
    | some d => simp [fieldMonoTy, hm]
  | .elem a i, s => by
    simp only [Location.lower, LocExpr.lower_congr hm hf hs hc hq a s,
      LocExpr.lower_congr hm hf hs hc hq i s, hm]
  | .stateAt e t, _ => by simp only [Location.lower, LocExpr.lower_congr hm hf hs hc hq e t]
end

/-- `e` as a Core term, every type annotation erased by `eraseMono`, and every read of a field the
heap API's. -/
@[expose] def eraseExpr (Γ : UnorderedProgram) (e : Expr) : Core.Expression.Expr :=
  LocExpr.lower Γ e

/-- The right-hand side of a base command with its expression erased. -/
@[expose] def eraseRhs (Γ : UnorderedProgram) : ExprOrNondet CortexExpression → ExprOrNondet Core.Expression
  | .det e => .det (eraseExpr Γ e)
  | .nondet => .nondet

/-- A base command with its types and expressions erased. A write to a location that is not a
variable has no erasure: its meaning is `EvalIRCmd.setLoc`, and it erases to a failing assertion. -/
@[expose] def eraseCmd (Γ : UnorderedProgram) : Cmd CortexExpression → Cmd Core.Expression
  | .init x ty e md => .init x (eraseTy Γ ty) (eraseRhs Γ e) (MetaData.toCore md)
  | .set (.var x) e md => .set x (eraseRhs Γ e) (MetaData.toCore md)
  | .set _ _ md => .assume "$unsupported" (.const Core.valueLoc (.boolConst false)) (MetaData.toCore md)
  | .assert l b md => .assert l (eraseExpr Γ b) (MetaData.toCore md)
  | .check l b md => .check l (eraseExpr Γ b) (MetaData.toCore md)
  | .assume l b md => .assume l (eraseExpr Γ b) (MetaData.toCore md)
  | .cover l b md => .cover l (eraseExpr Γ b) (MetaData.toCore md)

/-- The erasure of a base command depends on the program only through the erasure of types, the
lookup of fields, the state-reading functions, the composites and the ranges of quantifier
binders. -/
theorem eraseCmd_congr {Γ Γ' : UnorderedProgram} (hm : eraseMono Γ' = eraseMono Γ)
    (hf : ∀ r, Γ'.findField? r = Γ.findField? r) (hs : Γ'.stateFunctions = Γ.stateFunctions)
    (hc : Γ'.composites = Γ.composites) (hq : quantRange Γ' = quantRange Γ)
    (c : Cmd CortexExpression) :
    eraseCmd Γ' c = eraseCmd Γ c := by
  have he : eraseExpr Γ' = eraseExpr Γ := funext (LocExpr.lower_congr hm hf hs hc hq)
  have ht : eraseTy Γ' = eraseTy Γ := by funext t; cases t; simp [eraseTy, hm]
  have hr : eraseRhs Γ' = eraseRhs Γ := by funext r; cases r <;> simp [eraseRhs, he]
  cases c with
  | init x ty e md => simp [eraseCmd, ht, hr]
  | set l e md =>
    cases l with
    | var x => simp [eraseCmd, hr]
    | field r f => cases e <;> simp [eraseCmd]
    | elem a i => cases e <;> simp [eraseCmd]
    | stateAt e' l => cases e <;> simp [eraseCmd]
  | assert l b md => simp [eraseCmd, he]
  | check l b md => simp [eraseCmd, he]
  | assume l b md => simp [eraseCmd, he]
  | cover l b md => simp [eraseCmd, he]

/-- Whether the expression of a right-hand side reads a location that is not a variable, or calls
an operator of the read set `rd` that reads one. -/
@[expose] def rhsHasRead (e : ExprOrNondet CortexExpression) (rd : ReadsOf := noReads) : Bool :=
  match e with
  | .det e => LocExpr.hasRead e .current rd
  | .nondet => false

/-- Whether a base command reads a location that is not a variable in an expression, or calls an
operator of the read set `rd` that reads one, as a state-reading function reads the heap
(`UnorderedProgram.sfReads`): such a command is evaluated in the view of the state. -/
@[expose] def cmdHasRead (c : Cmd CortexExpression) (rd : ReadsOf := noReads) : Bool :=
  match c with
  | .init _ _ e _ => rhsHasRead e rd
  | .set _ e _ => rhsHasRead e rd
  | .assert _ b _ => LocExpr.hasRead b .current rd
  | .check _ b _ => LocExpr.hasRead b .current rd
  | .assume _ b _ => LocExpr.hasRead b .current rd
  | .cover _ b _ => LocExpr.hasRead b .current rd

/-- A base command that reads no location with the read set `rd` reads none without one. -/
theorem cmdHasRead_noReads {c : Cmd CortexExpression} {rd : ReadsOf} (h : cmdHasRead c rd = false) :
    cmdHasRead c = false := by
  rcases c with ⟨_, _, _ | _, _⟩ | ⟨_, _ | _, _⟩ | _ | _ | _ | _ <;>
    first | rfl | exact LocExpr.hasRead_noReads_of h

/-- A command that is no write of a location that is not a variable. -/
@[expose] def NoLocWrite (c : Cmd CortexExpression) : Prop :=
  ∀ l r md, c = .set l r md → CortexExpression.toIdent? l = none → False

/-- A command that is no write of a location that is not a variable and reads none in an
expression. -/
@[expose] def CmdLocFree (_Γ : UnorderedProgram) (c : Cmd CortexExpression) : Prop :=
  cmdHasRead c _Γ.sfReads = false ∧ NoLocWrite c

/-- A write to a variable is no write of a location that is not a variable. -/
theorem NoLocWrite.setVar (x : Core.CoreIdent) (r : ExprOrNondet CortexExpression) (md : MD) :
    NoLocWrite (.set (.var x) r md) := by
  intro l r' md' h hn
  cases h
  simp [CortexExpression, Location.toIdent?] at hn

/-- A command that is no write of a location that is not a variable assigns a variable. -/
theorem NoLocWrite.set_var {l : Location} {r : ExprOrNondet CortexExpression} {md : MD}
    (h : NoLocWrite (.set l r md)) : ∃ x, l = .var x := by
  cases l with
  | var x => exact ⟨x, rfl⟩
  | field o f => exact (h _ _ _ rfl rfl).elim
  | elem a i => exact (h _ _ _ rfl rfl).elim
  | stateAt e l => exact (h _ _ _ rfl rfl).elim

/-- Evaluation of a Cortex expression: its erasure, evaluated by `Core.Expression.eval`. -/
@[expose] def ceval (Γ : UnorderedProgram) (f : Fac) (σ : Store) (e : Expr) : Option SemValue :=
  Core.Expression.eval f σ (eraseExpr Γ e)


/-- `!e`, with Core's negation. -/
@[expose] def notT {L : Type} (e : GExpr L) : GExpr L :=
  .app Core.coreLoc (Lambda.boolNotFunc (T := Core.CoreLParams)).opExprL e


/-- The erased type `t` holds values with a safety fact (`safeT`): `$Composite` or a nullable
reference. -/
@[expose] def hasSafeT (t : LMonoTy) : Bool := t == compositeTy || isNullableTy t

/-- The variable that holds the heap in the assumption of a field read: the global `$heap` of
`HeapExplicit`. -/
@[expose] def readHeapVar : String := "$heap"

/-- The store `σ` with the variable `readHeapVar` bound to the heap `h` where `σ` does not bind
it: the store in which the relation evaluates a check (`EvalIRCmd.check`, `checkEvents`). Before
`HeapExplicit` no store binds `$heap`, and the variable reads the implicit heap; after it, it is
the global `$heap`, which the store binds. -/
@[expose] def heapStore (σ : SemanticStore Core.Expression) (h : SemValue) :
    SemanticStore Core.Expression :=
  fun x => (σ x).or (if x.name = readHeapVar then some h else none)

/-- The assumption of a read of the field `r` of the erased type `t` of the object `o`, whose
values have a safety fact (`hasSafeT`): the value read is safe (`safeT`) in the heap held by the
variable `readHeapVar`. -/
@[expose] def readSafeT (t : LMonoTy) (o : Expr) (r : FieldRef) : Expr :=
  safeT t (mkFvar readHeapVar) (readT t (mkFvar readHeapVar) o (fieldConst r t))

/-- The variable that holds the length in the check of an allocation of an array. -/
@[expose] def lenVar : String := "$heap$len"


/-- The check of an access of the element at index `i` of the array `a`:
`0 <= i && i < Array$length(a)`. -/
@[expose] def inBoundsT {L : Type} (a i : GExpr L) : GExpr L :=
  andT (intLeT (intLitT 0) i) (intLtT i (lengthT a))

/-- The variable that holds the value written in the check of an element write. -/
@[expose] def elemValVar : String := "$heap$val"

/-- The check of an allocation of an array: `0 <= n`, over the variable `lenVar`. -/
@[expose] def nonNegT : Expr := intLeT (intLitT 0) (mkFvar lenVar)

/-- The sort `s` is a datatype sort whose values may hold objects: a sort the type-constructor
interpretation gives meaning to (`LSort.isDataSort`) that is not a sort of the heap API and not
the sort of nullable references. A nullable reference, a heap or a set of locations is not taken
apart: `SafeRef` checks a nullable reference by its safety fact (`safeT`), and `HeapClosed` the
objects a heap holds. -/
@[expose] def IsDataSort : LSort → Bool
  | s@(.tcons n _) => s.isDataSort && !heapApiTypeNames.contains n && n != nullableName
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

/-- The value `v` holds only safe objects in the heap `h`: an object among them is allocated in
`h`, a nullable reference among them is null or holds an object allocated in `h` (`safeT`), and a
constructor application (`ConstrOf`) holds only safe arguments. The objects nested in datatype
values are reached through the constructors, and those in dynamic values through `$toDynamic`, so
`$toDynamic(o)` is safe only if `o` is; those inside maps, sequences and functions are not. -/
inductive SafeRef (f : Fac) (h : SemValue) : SemValue → Prop where
  /-- A value that is no constructor application is safe when, if it is an object, it is
  allocated in `h`, and, if it is a nullable reference, it is null or the object it holds
  (`value!`) is allocated in `h`: its safety fact `safeT`, `isNull(v) || allocated(h, value!(v))`,
  read disjunct by disjunct. -/
  | atom {v : SemValue} : (∀ as, ¬ ConstrOf f v as) →
      (IsOfTy f v compositeTy →
        apiHolds f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o"))) →
      (∀ t, isNullableTy t = true → IsOfTy f v t →
        apiHolds f [("$o", v)] (isNullT t (apiVar "$o")) ∨
          ∃ o, apiEval f [("$o", v)] (nullableValueT t (apiVar "$o")) = some o ∧
            apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))) →
      SafeRef f h v
  /-- A constructor application of safe arguments is safe. -/
  | constr {v : SemValue} {as : List SemValue} : ConstrOf f v as → (∀ a ∈ as, SafeRef f h a) →
      SafeRef f h v

/-- Every ground type but `$Composite` has, under the factory `f`, a value that is safe in every
heap (`SafeRef`). A run that declares a variable without giving it a value steps only if a safe
value of its type exists. `$Composite` is excluded because no object is safe in every heap: an
object is safe only in a heap that allocates it. A datatype every one of whose constructors has an
argument of a class type has no such value. -/
@[expose] def SafeValues (f : Fac) : Prop :=
  ∀ τ : LMonoTy, τ.IsGround → τ ≠ compositeTy → ∃ v, IsOfTy f v τ ∧ ∀ h, SafeRef f h v

/-- Every value the store `σ` binds is a safe reference in the heap `h`. -/
@[expose] def StoreSafe (f : Fac) (h : SemValue) (σ : Store) : Prop :=
  ∀ x v, σ x = some v → SafeRef f h v

/-- The heap `h` is closed: every field `r` of `Γ`, with the declaration `d` that a field
access of `r` reads (`findField?`), and every element, at every erased element type of `Γ`
(`elemTys`) and every index, of every object, allocated or not, holds a value whose
objects, nested ones included, are safe in `h` (`SafeRef`). -/
@[expose] def HeapClosed (Γ : UnorderedProgram) (f : Fac) (h : SemValue) : Prop :=
  (∀ r d, Γ.findField? r = some d → ∀ o w, IsOfTy f o compositeTy →
    apiEval f [("$h", h), ("$o", o)]
      (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))) =
      some w →
    SafeRef f h w) ∧
  ∀ t ∈ elemTys Γ, ∀ o i w, IsOfTy f o compositeTy → IsOfTy f i .int →
    apiEval f [("$h", h), ("$o", o), ("$i", i)] (elemReadT t) = some w → SafeRef f h w

/-- The name of the closedness predicate, which `HeapExplicit` defines over the heap API, as Core's
heap API has none. -/
@[expose] def closedName : String := "$Heap.closed"

/-- `$Heap.closed(h)`: every reference stored in `h` at an allocated reference is `Ref.null` or
allocated in `h`. -/
@[expose] def closedT {L : Type} (h : GExpr L) : GExpr L := apiCall closedName [heapTy] .bool [h]

/-! ## Lawful models of references and of the heap API

The factory interprets the sorts `$Composite` and `Tag` and the heap API's operations. These
predicates state what the relation may assume of that interpretation: the laws of the tags,
and the heap API's laws (the definition of `Heap.grows`,
`Heap.onlyModifies_refl`, `Heap.onlyModifies_trans`, `Locs.mem_at`, `Locs.mem_object`,
`Heap.frame`, `Heap.readWriteSame`, `Heap.writeOnlyModifies`, `Heap.writeKeepsAllocated`)
at the type of every field of the program and of every element type, `Locs.mem_none`, the
meanings of `Bool.Or` and `Bool.Implies`, and the meaning of `Heap.closed` (`HeapClosed`). A law
over a term built from another (`Heap.read(Heap.write(h, …), …)`) is stated over the value of
the inner term. They do not fix the interpretation: any model satisfying them is allowed. -/

/-- The fields of the composites of `Γ`, each with its declaration. -/
@[expose] def programFields (Γ : UnorderedProgram) : List (FieldRef × FieldDecl) :=
  Γ.composites.flatMap fun c => c.fields.map fun d => (⟨c.name, d.name⟩, d)

/-- The names of the functions on objects and tags that the relation uses. -/
@[expose] def refTagNames (Γ : UnorderedProgram) : List String :=
  ["Composite.tag"] ++ Γ.composites.map fun c => s!"{c.name}$Tag"

/-- The names of the heap API's functions that the relation uses, with the field
constants of `Γ`. -/
@[expose] def heapApiNames (Γ : UnorderedProgram) : List String :=
  ["Heap.read", "Heap.write", "Heap.allocated", closedName, "Heap.grows", "Heap.onlyModifies",
    "Field.id", "Locs.mem", "Locs.none", "Locs.at", "Locs.object"] ++
    (programFields Γ).map (fun (r, _) => fieldConstName r) ++
    if (arrayTys Γ).isEmpty then [] else [lengthName, "select", "update"]

/-- The factory `f` models the references of `Γ`: `Tag` has one constant `C$Tag` per
composite `C`, all distinct, and the tag `arrayTagT t` of the arrays of each element type `t`, a
function of `t`, injective whatever `Γ`, so that an array has one element type (`semDynTy`) and
no list of array types is read. When `Γ` has an array type, the tags of arrays are distinct from
the tags of the composites. `Tag` may have other values; that the objects a run allocates have
the tag of a composite or of arrays is an invariant of the run's heaps (`WellTagged`), not a law
of the model. -/
structure RefTagModel (Γ : UnorderedProgram) (f : Fac) : Prop where
  /-- The functions are declared. -/
  declared : ∀ n ∈ refTagNames Γ, n ∈ f.factory
  /-- Distinct composites have distinct tags. -/
  tagsDistinct : ∀ c ∈ Γ.composites, ∀ d ∈ Γ.composites, c.name ≠ d.name →
    apiFails f [] (.eq Core.coreLoc (tagConst c.name) (tagConst d.name))
  /-- Arrays of distinct element types have distinct tags. -/
  arrayTagsDistinct : ∀ t t', t ≠ t' →
    apiFails f [] (.eq Core.coreLoc (arrayTagT t) (arrayTagT t'))
  /-- When `Γ` has an array type, the tag of arrays is the tag of no composite. -/
  arrayTagsNotClass : arrayTys Γ ≠ [] → ∀ t, ∀ c ∈ Γ.composites,
    apiFails f [] (.eq Core.coreLoc (arrayTagT t) (tagConst c.name))

/-- The factory `f` is a lawful model of the heap API at the fields of `Γ`. -/
structure HeapApiModel (Γ : UnorderedProgram) (f : Fac) : Prop where
  /-- The functions and the field constants are declared. -/
  declared : ∀ n ∈ heapApiNames Γ, n ∈ f.factory
  /-- `Locs.mem_none`: `Locs.none()` holds no location. -/
  memNone : ∀ o k, IsOfTy f o compositeTy → IsOfTy f k fieldIdTy →
    apiFails f [("$o", o), ("$k", k)] (locsMemT locsNoneT (apiVar "$o") (apiVar "$k"))
  /-- `Heap.grows(h0, h1)`: every object allocated in `h0` is allocated in `h1`. -/
  grows : ∀ h0 h1, IsOfTy f h0 heapTy → IsOfTy f h1 heapTy →
    (apiHolds f [("$h", h0), ("$h'", h1)] (growsT (apiVar "$h") (apiVar "$h'")) ↔
      ∀ o, IsOfTy f o compositeTy →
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
    (∀ o k, IsOfTy f o compositeTy → IsOfTy f k fieldIdTy →
      apiHolds f [("$L", M), ("$o", o), ("$k", k)]
        (locsMemT (apiVar "$L") (apiVar "$o") (apiVar "$k")) →
      apiHolds f [("$L", L), ("$o", o), ("$k", k)]
        (locsMemT (apiVar "$L") (apiVar "$o") (apiVar "$k"))) →
    apiHolds f [("$h", h0), ("$h'", h2), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L"))
  /-- `Locs.mem(Locs.at(p, j), o, k)` holds exactly when `o == p` and `k == j`. -/
  memAt : ∀ p j o k, IsOfTy f p compositeTy → IsOfTy f j fieldIdTy → IsOfTy f o compositeTy →
    IsOfTy f k fieldIdTy →
    (apiHolds f [("$p", p), ("$j", j), ("$o", o), ("$k", k)]
        (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) ↔
      apiHolds f [("$p", p), ("$o", o)] (.eq Core.coreLoc (apiVar "$o") (apiVar "$p")) ∧
        apiHolds f [("$j", j), ("$k", k)] (.eq Core.coreLoc (apiVar "$k") (apiVar "$j")))
  /-- `Locs.mem(Locs.object(p), o, k)` holds exactly when `o == p`. -/
  memObject : ∀ p o k, IsOfTy f p compositeTy → IsOfTy f o compositeTy → IsOfTy f k fieldIdTy →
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
    IsOfTy f h1 heapTy → IsOfTy f L locsTy → IsOfTy f o compositeTy →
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
    IsOfTy f o compositeTy → IsOfTy f w (fieldMonoTy Γ d) →
    apiEval f [("$h", h), ("$o", o), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
        (apiVar "$w")) = some h' →
    apiEval f [("$h", h'), ("$o", o)]
      (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))) =
      some w
  /-- `Heap.writeOnlyModifies`: a write modifies only its location. -/
  writeOnlyModifies : ∀ r d, (r, d) ∈ programFields Γ → ∀ h o w h', IsOfTy f h heapTy →
    IsOfTy f o compositeTy → IsOfTy f w (fieldMonoTy Γ d) →
    apiEval f [("$h", h), ("$o", o), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
        (apiVar "$w")) = some h' →
    apiHolds f [("$h", h), ("$h'", h'), ("$o", o)] (onlyModifiesT (apiVar "$h") (apiVar "$h'")
      (locsAtT (apiVar "$o") (fieldIdT (fieldMonoTy Γ d) (fieldConst r (fieldMonoTy Γ d)))))
  /-- `Heap.writeKeepsAllocated`: a write allocates and frees nothing. -/
  writeKeepsAllocated : ∀ r d, (r, d) ∈ programFields Γ → ∀ h o w h' p,
    IsOfTy f h heapTy → IsOfTy f o compositeTy → IsOfTy f w (fieldMonoTy Γ d) →
    IsOfTy f p compositeTy →
    apiEval f [("$h", h), ("$o", o), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
        (apiVar "$w")) = some h' →
    apiEval f [("$h", h'), ("$o", p)] (allocatedT (apiVar "$h") (apiVar "$o")) =
      apiEval f [("$h", h), ("$o", p)] (allocatedT (apiVar "$h") (apiVar "$o"))
  /-- `Heap.frame` at the element fields: the elements of an array at a location outside the
  modified ones keep their values. -/
  elemFrame : ∀ t ∈ elemTys Γ, ∀ h0 h1 L o i, IsOfTy f h0 heapTy → IsOfTy f h1 heapTy →
    IsOfTy f L locsTy → IsOfTy f o compositeTy → IsOfTy f i .int →
    apiHolds f [("$h", h0), ("$h'", h1), ("$L", L)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) →
    apiFails f [("$L", L), ("$o", o)] (locsMemT (apiVar "$L") (apiVar "$o") (elemIdT t)) →
    apiEval f [("$h", h1), ("$o", o), ("$i", i)] (elemReadT t) =
      apiEval f [("$h", h0), ("$o", o), ("$i", i)] (elemReadT t)
  /-- `Heap.readWriteSame` at the element fields, with Core's `select` of an `update` at the
  same index: the element written is read back. -/
  elemReadWriteSame : ∀ t ∈ elemTys Γ, ∀ h o i w h', IsOfTy f h heapTy → IsOfTy f o compositeTy →
    IsOfTy f i .int → IsOfTy f w t →
    apiEval f [("$h", h), ("$o", o), ("$i", i), ("$w", w)] (elemWriteT t) = some h' →
    apiEval f [("$h", h'), ("$o", o), ("$i", i)] (elemReadT t) = some w
  /-- `Heap.readWriteSame` at the element fields, with Core's `select` of an `update` at
  another index: the other elements of the array keep their values. -/
  elemReadWriteOther : ∀ t ∈ elemTys Γ, ∀ h o i j w h', IsOfTy f h heapTy → IsOfTy f o compositeTy →
    IsOfTy f i .int → IsOfTy f j .int → IsOfTy f w t → i ≠ j →
    apiEval f [("$h", h), ("$o", o), ("$i", i), ("$w", w)] (elemWriteT t) = some h' →
    apiEval f [("$h", h'), ("$o", o), ("$i", j)] (elemReadT t) =
      apiEval f [("$h", h), ("$o", o), ("$i", j)] (elemReadT t)
  /-- `Heap.writeOnlyModifies` at the element fields. -/
  elemWriteOnlyModifies : ∀ t ∈ elemTys Γ, ∀ h o i w h', IsOfTy f h heapTy →
    IsOfTy f o compositeTy → IsOfTy f i .int → IsOfTy f w t →
    apiEval f [("$h", h), ("$o", o), ("$i", i), ("$w", w)] (elemWriteT t) = some h' →
    apiHolds f [("$h", h), ("$h'", h'), ("$o", o)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (locsAtT (apiVar "$o") (elemIdT t)))
  /-- `Heap.writeKeepsAllocated` at the element fields. -/
  elemWriteKeepsAllocated : ∀ t ∈ elemTys Γ, ∀ h o i w h' p, IsOfTy f h heapTy →
    IsOfTy f o compositeTy → IsOfTy f i .int → IsOfTy f w t → IsOfTy f p compositeTy →
    apiEval f [("$h", h), ("$o", o), ("$i", i), ("$w", w)] (elemWriteT t) = some h' →
    apiEval f [("$h", h'), ("$o", p)] (allocatedT (apiVar "$h") (apiVar "$o")) =
      apiEval f [("$h", h), ("$o", p)] (allocatedT (apiVar "$h") (apiVar "$o"))
  /-- The element fields of distinct element types have distinct ids. -/
  elemIdsDistinct : ∀ t ∈ elemTys Γ, ∀ t' ∈ elemTys Γ, t ≠ t' →
    apiFails f [] (.eq Core.coreLoc (elemIdT t) (elemIdT t'))
  /-- An element field and a field of the program have distinct ids. -/
  elemFieldIdsDistinct : ∀ t ∈ elemTys Γ, ∀ r d, (r, d) ∈ programFields Γ →
    apiFails f [] (.eq Core.coreLoc (elemIdT t)
      (fieldIdT (fieldMonoTy Γ d) (fieldConst r (fieldMonoTy Γ d))))
  /-- `Bool.Not` is Boolean negation, as in Core's factory. -/
  boolNot : ∀ a : Bool,
    (f.model.opInterp "Bool.Not" (LSort.mkArrow .bool [.bool]) a : Bool) = !a
  /-- `Bool.Or` is Boolean disjunction, as in Core's factory. -/
  boolOr : ∀ a b : Bool,
    (f.model.opInterp "Bool.Or" (LSort.mkArrow .bool [.bool, .bool]) a b : Bool) = (a || b)
  /-- `Bool.Implies` is Boolean implication, as in Core's factory. -/
  boolImplies : ∀ a b : Bool,
    (f.model.opInterp "Bool.Implies" (LSort.mkArrow .bool [.bool, .bool]) a b : Bool) = (!a || b)
  /-- `$Heap.closed(h)` holds when `h` is closed (`HeapClosed`). The converse is not a law:
  `$Heap.closed` reads only the allocated references, and `HeapClosed` every reference. -/
  closed : ∀ h, IsOfTy f h heapTy → HeapClosed Γ f h →
    apiHolds f [("$h", h)] (closedT (apiVar "$h"))

/-- Every object allocated in the heap `h` has the tag of a composite of `Γ` or the tag of the
arrays of some element type (`arrayTagT`). The laws of a model do not imply it, since `Tag` may
have other values; the heap a run starts from has it (`CortexInitEnvWF.entryHeap`), and
allocation and field writes keep it. -/
@[expose] def WellTagged (Γ : UnorderedProgram) (f : Fac) (h : SemValue) : Prop :=
  ∀ o, IsOfTy f o compositeTy →
    apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
    (∃ c ∈ Γ.composites,
      apiHolds f [("$o", o)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst c.name))) ∨
    ∃ t, apiHolds f [("$o", o)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (arrayTagT t))

/-- The heap `h` allocates finitely many objects: every object it allocates is in a list. Every
heap a run reaches has it, as a run starts from such a heap, an allocation adds one object and a
callee without a body returns such a heap (`CortexGrows`). A quantifier over a class ranges over
the allocated objects of the class (`quantRange`), so the law bounds what such a quantifier can
state. -/
@[expose] def FiniteAlloc (f : Fac) (h : SemValue) : Prop :=
  ∃ os : List SemValue, ∀ o, IsOfTy f o compositeTy →
    apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) → o ∈ os

/-- The reserved name under which the initial store of a run binds the heap the run starts
from. -/
@[expose] def entryHeapVar : Core.Expression.Ident := ⟨"$entryHeap", ()⟩

/-- The heap a run from the store `σ` starts from: the value of `$entryHeap`; a Boolean if it
is unbound, which `CortexInitEnvWF.entryHeap` excludes. -/
@[expose] def entryHeap (f : Fac) (σ : Store) : SemValue :=
  (σ entryHeapVar).getD (SemValue.ofBool f.model.tcInterp false)

/-! ## States and events -/

/-- A state that a time stamp other than `current` reads: a store and a heap. -/
structure EntryVals where
  /-- The store. -/
  store : Store
  /-- The heap. -/
  heap : SemValue

/-- The states that the time stamps other than `current` read: the state at the entry of the
running procedure, and the state that each snapshot (`IRCmd.snapshot`) of its body last recorded
under its label. -/
structure Stamps where
  /-- The entry state: the entry store of the running procedure and the heap it was entered
  with. -/
  entry : EntryVals
  /-- The state recorded under each label, if any. -/
  snapshots : String → Option EntryVals

/-- The stamps of a procedure entered with the store `σ` and the heap `h`: that entry state, and
no snapshot. -/
@[expose] def Stamps.init (σ : Store) (h : SemValue) : Stamps := ⟨⟨σ, h⟩, fun _ => none⟩

/-- The stamps `T` with the store `σ` and the heap `h` recorded under the label `l`. -/
@[expose] def Stamps.record (T : Stamps) (l : String) (σ : Store) (h : SemValue) : Stamps :=
  { T with snapshots := fun l' => if l' = l then some ⟨σ, h⟩ else T.snapshots l' }

/-- The value of `x` in the recorded state `E`: its store's value; for the heap variable that
the store does not bind, its heap, as `bindHeap` binds it; and for any other variable that `E`'s
store does not bind, the value in the current store `σ`, which the type checker refuses to read at
a time stamp. -/
@[expose] def EntryVals.read (E : EntryVals) (σ : Store) (x : Core.Expression.Ident) :
    Option SemValue :=
  if x = heapIdent then (E.store x).or (some E.heap) else (E.store x).or (σ x)

/-- The store in which an annotation is evaluated, from the current store `σ`: a name
`labelIdent l x` (decoded by `labelOf?`) is the value of `x` in the snapshot `l`
(`EntryVals.read`), or in `σ` when there is no snapshot `l`, a read that the type checker
refuses; any other `old` name `oldIdent x` (decoded by `oldOf?`) is the value of `x` in the entry
state; every other name is as in `σ`. A name `labelIdent l x` is also an `old` name, so the
snapshot labels are decoded first. The decoding inverts `labelIdent` on the labels without `$`,
the labels the type checker accepts (`Stamps.bind_labelIdent`). -/
@[expose] def Stamps.bind (T : Stamps) (σ : Store) : Store := fun y =>
  match labelOf? y with
  | some (l, x) => match T.snapshots l with
    | some E => E.read σ x
    | none => σ x
  | none => match oldOf? y with
    | some x => T.entry.read σ x
    | none => σ y

/-- A Cortex state: an environment, a heap, the exception that a command has thrown and that no
handler has caught yet, and the states that the time stamps read. -/
structure CState where
  /-- The store and the factory. -/
  env : Imperative.Env Core.Expression
  /-- The heap, a value of the API's sort `Heap`. -/
  heap : SemValue
  /-- The exception thrown and not yet caught. -/
  exn : Option SemValue
  /-- The states that the time stamps other than `current` read. -/
  times : Stamps

/-- The entry state of the running procedure of a state. -/
abbrev CState.entry (s : CState) : EntryVals := s.times.entry

/-- The snapshots of the running procedure of a state, by label. -/
abbrev CState.snapshots (s : CState) : String → Option EntryVals := s.times.snapshots

/-- The state in which a run from the environment `ρ` and the heap `h` enters its first
procedure. -/
@[expose] def CState.init (ρ : Imperative.Env Core.Expression) (h : SemValue) : CState :=
  ⟨ρ, h, none, .init ρ.store h⟩

/-- The store in which a check of the state `s` is evaluated, from the store `σ` that binds the
heap: `σ` with the names of the time stamps bound to the states of `s` (`Stamps.bind`). -/
@[expose] noncomputable def CState.checkStore (s : CState) (σ : Store) : Store :=
  s.times.bind σ

/-- The store in which the expressions of a state are evaluated: the state's store, with the
heap bound to the variable that the erasure of a read of a field names. -/
@[expose] def CState.view (s : CState) : Store :=
  fun x => if x = heapIdent then some s.heap else s.env.store x

/-- The store in which the contract of a procedure is evaluated: `σ`, with the heap `h` bound to
the variable that the erasure of a read of a field names unless `σ` binds it, as for a base
command. -/
@[expose] def bindHeap (σ : Store) (h : SemValue) : Store :=
  fun x => if x = heapIdent then (σ x).or (some h) else σ x

/-- The store of a state after a step taken in its view: the store, with the heap's variable as
it was, since the heap variable of the view is not the state's. -/
@[expose] def CState.unview (s : CState) (σ' : Store) : Store :=
  fun x => if x = heapIdent then s.env.store x else σ' x

/-- The dynamic class of a value `v` of a class type: the first composite `C` of `Γ` such that
the object `v` has the tag `C$Tag`; `none` for a value that is no object. -/
@[expose] noncomputable def semDynType (Γ : UnorderedProgram) (f : Fac) (v : SemValue) :
    Option TypeName :=
  open Classical in
  (Γ.composites.find? fun c =>
    decide (apiHolds f [("$o", v)]
      (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst c.name)))).map (·.name)

/-- The value `v` is an object with the tag of the arrays of the element type `t`
(`arrayTagT`). -/
@[expose] def IsArrayOf (f : Fac) (v : SemValue) (t : LMonoTy) : Prop :=
  apiHolds f [("$o", v)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (arrayTagT t))

/-- The type of a value `v` of a class or array type: the class `C` of `semDynType` when `v` has
one, else `Array t` when `v` is an array of the element type `t` (`IsArrayOf`), the `t` that the
laws of the model make unique (`RefTagModel.arrayTagsDistinct`); `none` for a value that is no
object. It reads no list of the program's array types. -/
@[expose] noncomputable def semDynTy (Γ : UnorderedProgram) (f : Fac) (v : SemValue) :
    Option LMonoTy :=
  open Classical in
  match semDynType Γ f v with
  | some c => some (tcon c)
  | none => if h : ∃ t, IsArrayOf f v t then some (arrayTy h.choose) else none

/-- The value `v` is a null nullable reference: `isNull(v)` holds at a nullable type. -/
@[expose] def IsNullV (f : Fac) (v : SemValue) : Prop :=
  ∃ t, isNullableTy t = true ∧ apiHolds f [("$o", v)] (isNullT t (apiVar "$o"))

/-- The result `b` of the type test of `v` against the type `t`: whether the type of `v`
(`semDynTy`) is a subtype of `t`. -/
@[expose] def TypeTest (Γ : UnorderedProgram) (f : Fac) (v : SemValue) (t : LMonoTy) (b : Bool) :
    Prop :=
  ∃ d, semDynTy Γ f v = some d ∧ b = Γ.isSubtypeTy d t

/-- The result `b` of the test that `v` may be stored in the array `a`: `true` when `v` is a null
nullable reference (`IsNullV`), which an element of a nullable type may hold; when `v` has a type,
whether that type is a subtype of the element type of the array type of `a`, or of its component
(`UnorderedProgram.componentOf`), `false` when `a` has no array type. -/
@[expose] def ComponentTest (Γ : UnorderedProgram) (f : Fac) (v a : SemValue) (b : Bool) : Prop :=
  (IsNullV f v ∧ b = true) ∨
    ∃ d, semDynTy Γ f v = some d ∧
      b = ((semDynTy Γ f a).bind arrayElem?).any (Γ.isSubtypeTy d ∘ Γ.componentOf)

/-- The type name `n` is a class of `Γ`, a composite: a slot of type `n` holds an object. -/
@[expose] def isClassName (Γ : UnorderedProgram) (n : String) : Bool :=
  Γ.composites.any (·.name == n)

/-- The type name `n` is the name `Array$…` that `conTyName?` gives the constrained type of an
array type (`mangledName`), which `LowerCompositesRef` declares over class values: a slot of an
array type holds an object. `LowerCompositesRef` refuses a program that declares a type of such a
name. -/
@[expose] def isArrayName (n : String) : Bool := n.startsWith "Array$"

/-- The type name `n` is a class of `Γ` (`isClassName`) or names the constrained type of an array
type (`isArrayName`): the values of its constrained type are objects. -/
@[expose] def isCompositeName (Γ : UnorderedProgram) (n : String) : Bool :=
  isClassName Γ n || isArrayName n

/-- The type `t` is a class of `Γ` or an array type, a non-null reference type
(`isCompositeName`). -/
@[expose] def isCompositeTy (Γ : UnorderedProgram) (t : LTy) : Bool :=
  (conTyName? t).any (isCompositeName Γ)

/-- `Heap.allocated($heap, e)` for the value `e` of a class or array type whose constrained type
has the base `base`, the receiver at that base: `$Composite`, or `Ref` on the route over the heap
API once its back end has mapped `$Composite` to `Ref`. The relation
binds the variable `$heap` (`readHeapVar`) to the implicit heap where the store does not
(`heapStore`); after `HeapExplicit` it is the global that holds the heap. -/
@[expose] def compositeAllocT (base : LTy) (e : Expr) : Expr :=
  match base with
  | .forAll _ b => apiCall "Heap.allocated" [heapTy, b] .bool [mkFvar readHeapVar, e]

/-- The constrained types whose constraints the relation checks: those of `Γ`, with the
constraint of each class of `Γ` and of each array type (`isCompositeName`) conjoined with the
allocation of its value (`compositeAllocT`). A class `C` is so the constrained type
`{o | tag(o) ∈ subclasses(C) && Heap.allocated($heap, o)}`, and an array type `Array<T>` the
constrained type `{o | tag(o) ∈ subtypes(Array<T>) && Heap.allocated($heap, o)}`, whose tags are
those of the array types of the program that are subtypes of `Array<T>`. Their constraints are
free: assumed where a value of the type enters a procedure or a variable is given an arbitrary
value, never asserted. -/
@[expose] def semConstrained (Γ : UnorderedProgram) : List ConstrainedDecl :=
  Γ.constrained.map fun c =>
    if isCompositeName Γ c.name then
      { c with constraint := andT c.constraint (compositeAllocT c.base (mkFvar c.binder.name)) }
    else c

/-- `semConstrained` with the class names of `Γ` in a hash set, built once. -/
def semConstrainedFast (Γ : UnorderedProgram) : List ConstrainedDecl :=
  let classes : Std.HashSet String := Std.HashSet.ofList (Γ.composites.map (·.name))
  Γ.constrained.map fun c =>
    if classes.contains c.name || isArrayName c.name then
      { c with constraint := andT c.constraint (compositeAllocT c.base (mkFvar c.binder.name)) }
    else c

/-- `semConstrainedFast` computes `semConstrained`. Through `@[csimp]` the compiler runs it, while
proofs keep `semConstrained`. Public because `@[csimp]` requires it. -/
@[csimp] theorem semConstrained_eq_fast : @semConstrained = @semConstrainedFast := by
  funext Γ
  have hc : ∀ n, (Std.HashSet.ofList (Γ.composites.map (·.name))).contains n = isClassName Γ n :=
    fun n => by simp [isClassName, Std.HashSet.contains_ofList, List.any_eq]
  simp only [semConstrained, semConstrainedFast, isCompositeName, hc]
  rfl

/-- The fields of a new object of the class `ty`: those of `ty` and of its ancestors, with
their declarations, in the order of `programFields`. -/
@[expose] def newFields (Γ : UnorderedProgram) (ty : TypeName) : List (FieldRef × FieldDecl) :=
  (programFields Γ).filter fun (r, _) => Γ.isSubtypeTy (tcon ty) (tcon r.owner)

/-- `newFields` with the supertypes of `ty` computed once (`reachBy` over
`UnorderedProgram.parentsMap`) into a hash set. -/
def newFieldsFast (Γ : UnorderedProgram) (ty : TypeName) : List (FieldRef × FieldDecl) :=
  let sups : Std.HashSet TypeName :=
    Std.HashSet.ofList (reachBy Γ.parentsMap (Γ.composites.length + 1) [ty])
  (programFields Γ).filter fun (r, _) => sups.contains r.owner

/-- `newFieldsFast` computes `newFields`. Through `@[csimp]` the compiler runs it, while proofs
keep `newFields`. Public because `@[csimp]` requires it. -/
@[csimp] theorem newFields_eq_fast : @newFields = @newFieldsFast := by
  funext Γ ty
  have hty : ∀ a b, Γ.isSubtypeTy (tcon a) (tcon b) = Γ.isSubtype a b := by
    intro a b
    unfold UnorderedProgram.isSubtypeTy
    generalize arrayDepth _ + _ = n
    cases n <;> simp [UnorderedProgram.isSubtypeTy.go, tcon]
  simp only [newFields, newFieldsFast, hty, UnorderedProgram.isSubtype_eq_by,
    isSubtypeBy_eq_reach, Std.HashSet.contains_ofList]

/-- The fields of a new object of the class `ty` that the initializers `inits` list, with their
declarations, in the order of `newFields`: a `new` writes these, and every other field holds the
value the allocation gives it (`NewObj`), an arbitrary one. -/
@[expose] def listedFields (Γ : UnorderedProgram) (ty : TypeName) (inits : List (FieldRef × Expr)) :
    List (FieldRef × FieldDecl) :=
  (newFields Γ ty).filter fun rd => (inits.lookup rd.1).isSome

/-! ## Constraint checks

A variable of a constrained type holds a value of the type's base type (`eraseMono`), and
the type's constraint is an event at the places where `LowerCTE` puts it: asserted after a
deterministic write and before a call on the arguments of constrained parameters, assumed
on the results of a call, assumed of the inputs at procedure entry and asserted of the outputs at
a normal return, asserted before a field write on the value written and before an allocation on
its initializers. After a nondeterministic write and after a read of a field or an element, where
no check in the current heap precedes, only the constraint that a write to the heap cannot break
is assumed (`readTy`). -/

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
a check-only assertion (`check`) of its checked parts when `assert`, with the type's property
summary (`constraintMd`), an assumption of all of them otherwise, and nothing when there is
nothing to check. -/
@[expose] def checkOf (Γ : UnorderedProgram) (assert : Bool) (t : String) (e : Expr) (md : MD) :
    List (Cmd CortexExpression) :=
  match pred (semConstrained Γ) t e (checkedOnly := assert) with
  | none => []
  | some p =>
    if assert then [.check s!"constraint_{t}" p (constraintMd Γ.constrained t md)]
    else [.assume s!"constraint_{t}" p md]

/-- The erasure of `e` reads the heap: it names the variable `$heap`, as a read of a field, of an
element, a quantifier over objects and the allocation conjunct of a class constraint do. -/
@[expose] def readsHeapE (Γ : UnorderedProgram) (e : Expr) : Bool :=
  (LExpr.freeVars (eraseExpr Γ e)).any (·.1 == heapIdent)

/-- A constraint a read of a value from a field or an element assumes (`readCheckOf`): one whose
erasure reads no heap, which a write to the heap cannot break, or the constraint of a class or an
array type, free, whose tag and allocation stay true of an object once it is allocated. -/
@[expose] def readOk (Γ : UnorderedProgram) (c : ConstrainedDecl) : Bool :=
  !readsHeapE Γ c.constraint || (c.free && isCompositeName Γ c.name)

/-- The type whose constraint a read of a value of the constrained type `t` from a field or an
element assumes (`readTyOf` at `readOk`): `t` when its constraint and those of the types it is
built on read no heap, otherwise the first type it is built on with that property, such as the
class of a type constrained over a class. -/
@[expose] def readTy (Γ : UnorderedProgram) (t : String) : Option String :=
  readTyOf Γ.constrained (readOk Γ) t

/-- The assumption of the constraint of the constrained type `t` on a value `e` read from a field
or an element: the assumption of the constraint of `readTy Γ t` (`checkOf`). A write to the heap
can break a constraint that reads it, so the value read need not meet it in the current heap. The
heap invariant states the checked parts of the constraint of `readTy Γ t` of the value of every
field of declared type `t` (`CheckedConstraint`, `HeapConstrained`); the free parts are assumed
and never checked. Nothing when there is no such type. -/
@[expose] def readCheckOf (Γ : UnorderedProgram) (t : String) (e : Expr) (md : MD) :
    List (Cmd CortexExpression) :=
  match readTy Γ t with
  | some u => checkOf Γ false u e md
  | none => []

/-- The check of a cast of `e` to the type `t` in the mode `mode`: the assertion of the checked
parts of `t`'s constraint for a checking cast (`checkOf`), the assumption a read assumes
(`readCheckOf`) for an assuming one, which the lowerings put after a read of a field or an
element. -/
@[expose] def castCheckOf (Γ : UnorderedProgram) (mode : CastMode) (t : String) (e : Expr)
    (md : MD) : List (Cmd CortexExpression) :=
  match mode with
  | .check => checkOf Γ true t e md
  | .assume => readCheckOf Γ t e md

/-- A check of a constrained type depends on the program only through its composites and its
constrained types. -/
theorem checkOf_congrCK {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained) : checkOf Γ' = checkOf Γ := by
  have hn : isCompositeName Γ' = isCompositeName Γ := by
    funext n; simp only [isCompositeName, isClassName, hk]
  have hs : semConstrained Γ' = semConstrained Γ := by simp only [semConstrained, hn, hc]
  funext a t e md; simp only [checkOf, hs, hc]

/-- The type a read assumes depends on the program only through its composites, its constrained
types and the erasure of expressions. -/
theorem readTy_congr {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained) (he : eraseExpr Γ' = eraseExpr Γ) :
    readTy Γ' = readTy Γ := by
  have hn : isCompositeName Γ' = isCompositeName Γ := by
    funext n; simp only [isCompositeName, isClassName, hk]
  have hr : readsHeapE Γ' = readsHeapE Γ := by funext e; simp only [readsHeapE, he]
  have ho : readOk Γ' = readOk Γ := by funext c; simp only [readOk, hn, hr]
  funext t; simp only [readTy, hc, ho]

/-- The types of a chain (`chainFuel`) are constrained types of the list. -/
theorem chainFuel_subset {cs : List ConstrainedDecl} :
    ∀ {fuel : Nat} {n : String} {c : ConstrainedDecl}, c ∈ chainFuel cs n fuel → c ∈ cs
  | 0, _, _, h => by simp [chainFuel] at h
  | fuel + 1, n, c, h => by
    simp only [chainFuel] at h
    split at h
    · cases h
    · rename_i k hk
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_of_find?_eq_some hk
      · cases hb : conTyName? k.base with
        | none => simp [hb] at h
        | some m =>
          simp only [hb, Option.map_some, Option.getD_some] at h
          exact chainFuel_subset h

/-- The type `firstOkTy` chooses is the name of a type of the list. -/
theorem firstOkTy_mem {ok : ConstrainedDecl → Bool} :
    ∀ {l : List ConstrainedDecl} {u : String}, firstOkTy ok l = some u → ∃ c ∈ l, c.name = u
  | [], _, h => by simp [firstOkTy] at h
  | c :: rest, u, h => by
    simp only [firstOkTy] at h
    split at h
    · exact ⟨c, List.mem_cons_self .., Option.some.inj h⟩
    · obtain ⟨k, hk, hku⟩ := firstOkTy_mem h
      exact ⟨k, List.mem_cons_of_mem _ hk, hku⟩

/-- The type a read assumes is a constrained type of the program. -/
theorem readTy_mem {Γ : UnorderedProgram} {t u : String} (h : readTy Γ t = some u) :
    ∃ k ∈ Γ.constrained, k.name = u := by
  obtain ⟨k, hk, hku⟩ := firstOkTy_mem h
  exact ⟨k, chainFuel_subset hk, hku⟩

/-- A read of a value of a name that no constrained type has assumes no type. -/
theorem readTy_none {Γ : UnorderedProgram} {t : String} (h : ∀ k ∈ Γ.constrained, k.name ≠ t) :
    readTy Γ t = none := by
  have hf : Γ.constrained.find? (·.name == t) = none :=
    List.find?_eq_none.2 fun k hk => by simpa using h k hk
  simp [readTy, readTyOf, chainFuel, hf, firstOkTy]

/-- The assumption at a read depends on the program only through its composites, its
constrained types and the erasure of expressions. -/
theorem readCheckOf_congr {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained) (he : eraseExpr Γ' = eraseExpr Γ) :
    readCheckOf Γ' = readCheckOf Γ := by
  funext t e md
  simp only [readCheckOf, readTy_congr hk hc he, checkOf_congrCK hk hc]

/-- A command of the assumption at a read is a command of the assumption of the constraint of
some type (`checkOf`). -/
theorem mem_readCheckOf {Γ : UnorderedProgram} {t : String} {e : Expr} {md : MD}
    {c : Cmd CortexExpression} (h : c ∈ readCheckOf Γ t e md) :
    ∃ u, readTy Γ t = some u ∧ c ∈ checkOf Γ false u e md := by
  simp only [readCheckOf] at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

/-- The check of the constraint of the type that `vars` gives the variable `x`. -/
@[expose] def checkVar (Γ : UnorderedProgram) (vars : List (String × String)) (assert : Bool)
    (x : Core.Expression.Ident) (md : MD) : List (Cmd CortexExpression) :=
  match vars.lookup x.name with
  | some t => checkOf Γ assert t (mkFvar x.name) md
  | none => []

/-- The assumption after a nondeterministic write of the variable `x`, at the type that `vars`
gives it: the assumption that a read of a value of that type from a field or an element assumes
(`readCheckOf`). No check of the constraint in the current heap precedes the write, so only the
constraints that a write to the heap cannot break are assumed of the arbitrary value. -/
@[expose] def havocCheck (Γ : UnorderedProgram) (vars : List (String × String))
    (x : Core.Expression.Ident) (md : MD) : List (Cmd CortexExpression) :=
  match vars.lookup x.name with
  | some t => readCheckOf Γ t (mkFvar x.name) md
  | none => []

/-- A command of the assumption after a nondeterministic write is a command of the assumption of
the constraint of some type (`checkOf`). -/
theorem mem_havocCheck {Γ : UnorderedProgram} {vars : List (String × String)}
    {x : Core.Expression.Ident} {md : MD} {c : Cmd CortexExpression}
    (h : c ∈ havocCheck Γ vars x md) :
    ∃ t u, vars.lookup x.name = some t ∧ readTy Γ t = some u ∧
      c ∈ checkOf Γ false u (mkFvar x.name) md := by
  simp only [havocCheck] at h
  split at h
  · obtain ⟨u, hu, hc⟩ := mem_readCheckOf h
    exact ⟨_, u, ‹_›, hu, hc⟩
  · cases h

/-- The constrained types of the inputs and of the outputs of the procedure `q`, the last
one of that name, as `LowerCTE` reads a callee's signature. -/
@[expose] def procConstrained (Γ : UnorderedProgram) (q : ProcName) :
    List (Option String) × List (Option String) :=
  match Γ.procedures.reverse.find? (·.name == q) with
  | some p => (p.inputs.map (constrainedName? Γ ·.2), p.outputs.map (constrainedName? Γ ·.2))
  | none => ([], [])

/-- A check `e` as the check `$v || e`, which holds when the Boolean variable `v` does. -/
@[expose] def guardCheck (v : String) : Cmd CortexExpression → Cmd CortexExpression
  | .assert l e md => .assert l (mkOr (mkFvar v) e) md
  | .check l e md => .check l (mkOr (mkFvar v) e) md
  | .assume l e md => .assume l (mkOr (mkFvar v) e) md
  | c => c

/-- The checks before a call of `q` with arguments `args`: an assertion of the constraint
of each constrained input on its argument. -/
@[expose] def callPreChecks (Γ : UnorderedProgram) (q : ProcName) (args : List Expr) (md : MD) :
    List (Cmd CortexExpression) :=
  ((procConstrained Γ q).1.zip args).flatMap fun (t?, a) =>
    match t? with
    | some t => checkOf Γ true t a md
    | none => []

/-- The checks after a call of `q` into `lhs`, with the caller's constrained variables
`vars`: for each result, an assumption of the constraint of the callee's output type, and
an assertion of the constraint of the result variable's own type when that differs; all
guarded by `$callThrown` when the call writes it, as after `LowerExceptions`. -/
@[expose] def callPostChecks (Γ : UnorderedProgram) (vars : List (String × String))
    (lhs : List Core.Expression.Ident) (q : ProcName) (md : MD) : List (Cmd CortexExpression) :=
  let post := ((procConstrained Γ q).2.zip lhs).flatMap fun (t?, x) =>
    (match t? with
      | some t => checkOf Γ false t (mkFvar x.name) md
      | none => []) ++
    (if vars.lookup x.name == t? then [] else checkVar Γ vars true x md)
  if lhs.any (·.name == "$callThrown") then post.map (guardCheck "$callThrown") else post

/-- A base command followed by its constraint check: an assertion after a deterministic
write, and after a nondeterministic one the assumption that a read of the variable's type assumes
(`havocCheck`). -/
@[expose] def checkedBaseCmd (Γ : UnorderedProgram) (vars : List (String × String)) :
    Cmd CortexExpression → List (Cmd CortexExpression)
  | c@(.init x _ (.det _) md) | c@(.set (.var x) (.det _) md) => c :: checkVar Γ vars true x md
  | c@(.init x _ .nondet md) | c@(.set (.var x) .nondet md) => c :: havocCheck Γ vars x md
  | c => [c]

/-- The checks before an allocation of the class `ty` with the initializers `inits`: an assertion
of the constraint of the declared type of each field the initializers list (`listedFields`), on
its initializer. -/
@[expose] def newChecks (Γ : UnorderedProgram) (ty : TypeName) (inits : List (FieldRef × Expr))
    (md : MD) : List (Cmd CortexExpression) :=
  (listedFields Γ ty inits).flatMap fun (r, d) => match inits.lookup r with
    | some e => checkOf Γ true (mangle (fieldDeclTy d)) e md
    | none => []

/-- A command with the constraint checks `LowerCTE.lowerCmd` puts around it, for the constrained
variables `vars` of the running procedure. A type test of a constrained type is the test of its
constraint, and a cast is an assignment followed by the cast's check (`castCheckOf`). A field read
is followed by the checks of the cast to the field's declared type that `FieldCasts` puts after it:
the assumption of the constraint that a read of that type assumes (`readCheckOf`) on the value read.
A type test of a composite or of an array type is always the test of the reference's type
(`TypeTest`), even if a constrained type has the composite's name or is the array type's
(`conTyName?`). A field write is preceded by the assertion of the constraint of the field's declared
type on the value written, and an allocation by the assertions of the constraints of the fields its
initializers list on the initializers (`newChecks`), as `HeapExplicit` checks them; the write and
the allocation have no step for values outside those constraints. An element read is followed by the
checks a field read gets, at the element type: the assumption that a read assumes (`readCheckOf`) on
the value read, and the assertion of the target's constraint when the target has another type. An
array length is followed by the assertion of the target's constraint, and a component test by its
assertion. A virtual call gets only the checks after it: its rule (`EvalIRCmd.virtualCall`) checks
its arguments once its receiver has a type, as the type tests of `LowerDispatch` do. -/
@[expose] def checkedCmd (Γ : UnorderedProgram) (vars : List (String × String)) :
    IRCmd → List IRCmd
  | c@(.cmd (.set (.var x) (.det (.read _ (.field _ r) _)) md)) =>
    match Γ.findField? r with
    | some d =>
      let t := mangle (fieldDeclTy d)
      c :: (readCheckOf Γ t (mkFvar x.name) md ++
        (if vars.lookup x.name == some t then [] else checkVar Γ vars true x md)).map .cmd
    | none => [c]
  | c@(.cmd (.set (.field _ r) (.det e) md)) =>
    match Γ.findField? r with
    | some d => (checkOf Γ true (mangle (fieldDeclTy d)) e md).map .cmd ++ [c]
    | none => [c]
  | .cmd c => (checkedBaseCmd Γ vars c).map .cmd
  | c@(.instanceOf x o t md) =>
    match (conTyName? t).filter (fun n => (Γ.findComposite? n).isNone &&
        (LTy.toMonoType? t >>= arrayElem?).isNone) >>= fun n => pred Γ.constrained n o with
    | some test => .cmd (.set (.var x) (.det test) md) :: (checkVar Γ vars true x md).map .cmd
    | none => [c]
  | c@(.call lhs q args md) =>
    (callPreChecks Γ q args md).map .cmd ++ [c] ++ (callPostChecks Γ vars lhs q md).map .cmd
  | c@(.virtualCall lhs o meth _ md) =>
    c :: (callPostChecks Γ vars lhs (implName o meth) md).map .cmd
  | .cast x t e mode md =>
    .cmd (.set (.var x) (.det e) md) :: (castCheckOf Γ mode t (mkFvar x.name) md ++
      (if vars.lookup x.name == some t then [] else checkVar Γ vars true x md)).map .cmd
  | c@(.new _ ty inits md) => (newChecks Γ ty inits md).map .cmd ++ [c]
  | c@(.readElem x _ _ (.forAll _ m) md) =>
    let t := mangle m
    c :: (readCheckOf Γ t (mkFvar x.name) md ++
      (if vars.lookup x.name == some t then [] else checkVar Γ vars true x md)).map .cmd
  | c@(.arrayLength x _ md) => c :: (checkVar Γ vars true x md).map .cmd
  | c@(.instanceOfComponent x _ _ md) => c :: (checkVar Γ vars true x md).map .cmd
  | c => [c]

/-- A base command that reads no location is no field read. -/
theorem fieldRead_none_of_noRead {c : Cmd CortexExpression} (h : cmdHasRead c = false) :
    (IRCmd.cmd c).fieldRead? = none := by
  rcases c with _ | ⟨l, e, md⟩ | _ | _ | _ <;> try rfl
  cases l <;> try rfl
  cases e <;> try rfl
  rename_i p
  cases p <;> try rfl
  rename_i m loc ty
  cases loc <;> try rfl
  revert h
  simp [cmdHasRead, rhsHasRead, LocExpr.hasRead, Location.hasRead]

/-- The checked form of a base command that is no field read and no write of a location that is
not a variable is the checked form of the base command. -/
theorem checkedCmd_cmd_of_fieldRead_none {Γ : UnorderedProgram} {vars : List (String × String)}
    {c : Cmd CortexExpression} (h : (IRCmd.cmd c).fieldRead? = none) (hn : NoLocWrite c) :
    checkedCmd Γ vars (.cmd c) = (checkedBaseCmd Γ vars c).map .cmd := by
  rcases c with _ | ⟨l, e, md⟩ | _ | _ | _ <;> try (simp [checkedCmd]; done)
  cases l with
  | field o r => exact (hn _ _ _ rfl rfl).elim
  | elem a i => exact (hn _ _ _ rfl rfl).elim
  | stateAt e l => exact (hn _ _ _ rfl rfl).elim
  | var x => ?_
  cases e <;> try (simp [checkedCmd]; done)
  rename_i p
  cases p <;> try (simp [checkedCmd]; done)
  rename_i m loc ty
  cases loc <;> try (simp [checkedCmd]; done)
  simp [IRCmd.fieldRead?] at h

/-- The constrained variables of the procedure `p` with the outputs left out, whose writes
the body checks. -/
@[expose] def procVars (Γ : UnorderedProgram) (p : Procedure) : List (String × String) :=
  (constrainedVars Γ (p.inputs ++ p.outputs) p.body).filter fun (x, _) =>
    !(p.outputs.map (·.1.name)).contains x

/-- The assumptions of the constraints of the inputs of `p` at its entry. -/
@[expose] def entryChecks (Γ : UnorderedProgram) (p : Procedure) : List (Cmd CortexExpression) :=
  p.inputs.flatMap fun (x, _) =>
    checkVar Γ (constrainedVars Γ (p.inputs ++ p.outputs) p.body) false x p.md

/-- The assertions of the constraints of the outputs of `p` at a normal return, guarded by
`$thrown` when `p` has that output. -/
@[expose] def exitChecks (Γ : UnorderedProgram) (p : Procedure) : List (Cmd CortexExpression) :=
  p.outputs.flatMap fun (x, _) =>
    (checkVar Γ (constrainedVars Γ (p.inputs ++ p.outputs) p.body) true x p.md).map fun c =>
      if p.outputs.any (·.1.name == "$thrown") then guardCheck "$thrown" c else c

/-- The events of the checks `cs` at factory `f` and store `σ`. -/
@[expose] def checkEvents (Γ : UnorderedProgram) (cs : List (Cmd CortexExpression)) (f : Fac)
    (σ : Store) : Trace Core.Expression :=
  cs.flatMap fun c => Cmd.emittedEvents (P := Core.Expression) (eraseCmd Γ c) f σ

/-! ## Frames and configurations -/

/-- The running procedure: its body, its `throws` clause, the constrained variables whose
writes its body checks, and the checks of a normal return. -/
structure Fr where
  body : Body
  throws : Option TypeName
  vars : List (String × String)
  exits : List (Cmd CortexExpression)

/-- The commands the relation runs for the block `blk` of the frame `fr`: each command with
its constraint checks, and the checks of a normal return in a block that ends the
procedure. -/
@[expose] def Fr.blockCmds (Γ : UnorderedProgram) (fr : Fr) (blk : LBlock) : List IRCmd :=
  blk.cmds.flatMap (checkedCmd Γ fr.vars) ++
    match blk.transfer with
    | .finish _ => fr.exits.map .cmd
    | .goto .. => []

/-- A block of a run: the commands it runs and the transfer that ends it, the handlers that
cover it, in order, and the `throws` clause of its procedure. -/
structure IBlock where
  /-- The commands of the block, with their constraint checks. -/
  cmds : List IRCmd
  /-- The transfer that ends the block. -/
  transfer : TransferCmd Label CortexExpression
  /-- The handlers that cover the block, in order. -/
  handlers : ExnTable
  /-- The `throws` clause of the procedure the block belongs to. -/
  throws : Option TypeName

instance : BlockLike Label IRCmd CortexExpression IBlock where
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
      (tr : TransferCmd Label CortexExpression) (s : CState)
  /-- The procedure returned normally. -/
  | returned (s : CState)
  /-- The procedure ended with the exception `v`. -/
  | raised (s : CState) (v : SemValue)

/-- The environment of a configuration. -/
@[expose] def CConfig.getEnv : CConfig → Imperative.Env Core.Expression
  | .atBlock _ _ s | .inBlock _ _ _ _ s | .returned s | .raised s _ => s.env

/-- The state `s` with the variable `x` bound to the value `n`. -/
@[expose] def CState.bind (s : CState) (x : Core.Expression.Ident) (n : SemValue) : CState :=
  { s with env := { s.env with store := s.env.store.update x n } }

/-- The state of an `atBlock`, `inBlock` or `returned` configuration records no exception. -/
@[expose] def CConfig.NoExn : CConfig → Prop
  | .atBlock _ _ s | .inBlock _ _ _ _ s | .returned s => s.exn = none
  | .raised _ _ => True

/-- The events `mk` of the postconditions `L` at factory `f` and store `σ`, their conditions
erased in `Γ`. -/
@[expose] def postEvents (mk : EventArg Core.Expression → Event Core.Expression)
    (Γ : UnorderedProgram) (f : Fac) (σ : Store) (L : List Postcondition) :
    Trace Core.Expression :=
  L.map fun post => mk
    { factory := f, store := σ, label := post.label, expr := eraseExpr Γ post.cond,
      metadata := MetaData.toCore post.md }

/-- The events `mk` of the postconditions `L` at factory `f`, their conditions erased in `Γ`, each
read in the store `σT` that binds the names of the time stamps. -/
@[expose] def postEventsAt (mk : EventArg Core.Expression → Event Core.Expression)
    (Γ : UnorderedProgram) (f : Fac) (σT : Store) (L : List Postcondition) :
    Trace Core.Expression :=
  L.map fun post => mk
    { factory := f, store := σT, label := post.label, expr := eraseExpr Γ post.cond,
      metadata := MetaData.toCore post.md }

/-- The postcondition events of a normal return of a procedure with the postconditions `ens`, the
inputs `ins` and the outputs `outs`, entered at the store `σ₀`, at state `s`: a check per
postcondition that is not free, in order, with the postcondition's metadata, reading the entry
values of `σ₀` for `old`, the heap of `s` for the heap variable, and the other names of the time
stamps as the stamps of `s` bind them (`Stamps.bind`). -/
@[expose] noncomputable def ensuresEvents (Γ : UnorderedProgram) (ens : List Postcondition)
    (ins outs : List Core.Expression.Ident) (σ₀ : Store) (s : CState) : Trace Core.Expression :=
  postEventsAt Event.check Γ s.env.factory
    (postStore (entryOld Γ ins outs σ₀) (s.times.bind (bindHeap s.env.store s.heap)))
    (ens.filter (!·.free))

/-- The precondition events of a call to `p` at metadata `md`, at the callee's entry
store `σ₀`: a check per precondition that is not free, an assumption per free precondition. -/
@[expose] def requiresEvents (Γ : UnorderedProgram) (p : Procedure) (md : MD) (f : Fac)
    (σ₀ : Store) : Trace Core.Expression :=
  p.requires.map fun pre =>
    (if pre.free then Event.assume else Event.check)
      { factory := f, store := σ₀, label := s!"requires_{p.name}",
        expr := eraseExpr Γ pre.cond, metadata := MetaData.toCore (preconditionMd md pre) }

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
factory `f` and the store `σ`: the failing check-only assertion and the assumption of `false`
that `LowerExceptions` emits for it, the check with the summary of the failed property. -/
@[expose] def uncaughtEvents (Γ : UnorderedProgram) (f : Fac) (σ : Store) (c : IRCmd) :
    Trace Core.Expression :=
  [.check { factory := f, store := σ, label := "uncaught_exception",
             expr := .const Core.valueLoc (.boolConst false),
             metadata := MetaData.toCore
               (LowerExceptions.uncaughtMd (raiseSummary Γ c) (IRCmd.md c)) },
   .assume { factory := f, store := σ, label := "uncaught_exception",
             expr := .const Core.valueLoc (.boolConst false),
             metadata := MetaData.toCore (IRCmd.md c) }]

/-- The name of the procedure that unwraps a nullable reference, `$nullableRefValue`, whose
precondition is that the reference is not null. -/
@[expose] def nullableValueName : ProcName := "$nullableRefValue"

/-- A precondition `pre` of the unwrap `p` (`nullableValueName`), with the input `x`, fails on
the argument `n`. -/
@[expose] def UnwrapFails (Γ : UnorderedProgram) (f : Fac) (x : Core.Expression.Ident)
    (n : SemValue) (pre : Precondition) : Prop :=
  pre.free = false ∧ Core.Expression.eval f (bindStore [(x.name, n)]) (eraseExpr Γ pre.cond) =
    some (HasBool.ffVal (P := Core.Expression) f)

/-- The failed precondition `pre` of the unwrap at metadata `md` on the argument `n`. -/
@[expose] def unwrapEvent (Γ : UnorderedProgram) (f : Fac) (x : Core.Expression.Ident)
    (n : SemValue) (pre : Precondition) (md : MD) : Event Core.Expression :=
  .check { factory := f, store := bindStore [(x.name, n)],
           label := s!"requires_{nullableValueName}", expr := eraseExpr Γ pre.cond,
           metadata := MetaData.toCore (preconditionMd md pre) }

/-! ## Step relation -/

/-- The configurations of a Cortex run: the state is the factory and the store with the heap
and the stamps, and a run that finishes returns. -/
@[expose, reducible] def cortexConfig :
    CFGConfigGeneric Label IRCmd CortexExpression IBlock (Store × SemValue × Stamps) CConfig where
  atBlock cfg t f m := .atBlock cfg t ⟨⟨m.1, f⟩, m.2.1, none, m.2.2⟩
  inBlock cfg t cs tr f m := .inBlock cfg t cs tr ⟨⟨m.1, f⟩, m.2.1, none, m.2.2⟩
  finished f m := .returned ⟨⟨m.1, f⟩, m.2.1, none, m.2.2⟩

/-- The branch condition `CFGBranchCond` for the evaluator `ceval Γ`, on the store of the state. -/
@[expose] def cortexGuard (Γ : UnorderedProgram) (f : Fac) (m : Store × SemValue × Stamps)
    (c : Expr) (b : Bool) : Prop :=
  CFGBranchCond (P := CortexExpression) (ceval Γ) f m.1 c b

/-- A command that ends normally, from a state of the factory `f`, which it keeps. -/
@[expose] def cortexCommand
    (EvalCmd : CState → IRCmd → CState → Trace Core.Expression → Prop)
    (f : Fac) (m : Store × SemValue × Stamps) (c : IRCmd) (m' : Store × SemValue × Stamps)
    (evs : Trace Core.Expression) :
    Prop :=
  EvalCmd ⟨⟨m.1, f⟩, m.2.1, none, m.2.2⟩ c ⟨⟨m'.1, f⟩, m'.2.1, none, m'.2.2⟩ evs

/-- One step of a Cortex configuration, with the command relation `EvalCmd` as a
parameter. Its fetch, normal command, jump and `finish` steps are Imperative's
`StepCFGGeneric` (rule `base`). A command step updates the state and, on an exception, routes
it to the covering handler, to `raised`, or (without `throws`) to the events of an escaping
exception (`uncaughtEvents`) and a normal return, by its dynamic type (`semDynTy`), so a
handler of `java.lang.Object` catches an array. No rule applies to an exception whose value has no
dynamic type. -/
inductive StepCortex (Γ : UnorderedProgram)
    (EvalCmd : CState → IRCmd → CState → Trace Core.Expression → Prop) :
    CConfig → Trace Core.Expression → CConfig → Prop where
  /-- A fetch, a command that ends normally, a jump, or `finish`: a step of the
  state-generic CFG rules at Cortex's states and configurations, with `ceval` for
  guards and `finish` ending in `returned`. -/
  | base {c evs c'} :
      StepCFGGeneric cortexConfig (cortexGuard Γ) (cortexCommand EvalCmd) c evs c' →
      StepCortex Γ EvalCmd c evs c'
  /-- An exception caught by the handler `h`, its binder set to the exception, which must have
  the type of the value the binder holds, as for an assignment (`valueOfStoredTy`). -/
  | cmd_caught {cfg t c cs tr s s' v evs ty h blk} :
      EvalCmd s c s' evs →
      s'.exn = some v →
      semDynTy Γ s.env.factory v = some ty →
      List.lookup t cfg.blocks = some blk →
      blk.handlerFor? Γ ty = some h →
      HasVal.valueOfStoredTy (P := Core.Expression) s'.env.factory s'.env.store h.binder v →
      StepCortex Γ EvalCmd (.inBlock cfg t (c :: cs) tr s) evs
        (.atBlock cfg h.target
          ⟨{ s'.env with store := s'.env.store.update h.binder v }, s'.heap, none, s'.times⟩)
  /-- An uncaught exception in a procedure with `throws`. -/
  | cmd_uncaught_throws {cfg t c cs tr s s' v evs ty th blk} :
      EvalCmd s c s' evs →
      s'.exn = some v →
      semDynTy Γ s.env.factory v = some ty →
      List.lookup t cfg.blocks = some blk →
      blk.handlerFor? Γ ty = none →
      blk.throws = some th →
      StepCortex Γ EvalCmd (.inBlock cfg t (c :: cs) tr s) evs (.raised s' v)
  /-- An uncaught exception in a procedure without `throws`: the events of an escaping
  exception (`uncaughtEvents`), and a normal return. -/
  | cmd_uncaught_nothrows {cfg t c cs tr s s' v evs ty blk} :
      EvalCmd s c s' evs →
      s'.exn = some v →
      semDynTy Γ s.env.factory v = some ty →
      List.lookup t cfg.blocks = some blk →
      blk.handlerFor? Γ ty = none →
      blk.throws = none →
      StepCortex Γ EvalCmd (.inBlock cfg t (c :: cs) tr s)
        (evs ++ uncaughtEvents Γ s'.env.factory s'.env.store c)
        (.returned { s' with exn := none })
  /-- A call of the unwrap of a nullable reference (`nullableValueName`) whose precondition
  fails on its argument, a null reference: the failed precondition, after which the run goes on,
  as after a failed assertion, with an arbitrary value of the target's type in the target `y`,
  safe, as every written value is (`WriteSafe`). The call does not run (`CallProc`
  requires the precondition), so no object is made out of the null reference; the checks that
  follow the call assume the constraint of the target's type. -/
  | unwrapNull {cfg t lhs args md cs tr s p a n x ty pre y w σ'} :
      Γ.findProcedure? nullableValueName = some p → p.inputs = [(x, ty)] → args = [a] →
      ceval Γ s.env.factory s.env.store a = some n → pre ∈ p.requires →
      UnwrapFails Γ s.env.factory x n pre → lhs = [y] →
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store y w →
      SafeRef s.env.factory s.heap w →
      UpdateState Core.Expression s.env.store y w σ' →
      StepCortex Γ EvalCmd (.inBlock cfg t (.call lhs nullableValueName args md :: cs) tr s)
        [unwrapEvent Γ s.env.factory x n pre md]
        (.inBlock cfg t cs tr ⟨{ s.env with store := σ' }, s.heap, none, s.times⟩)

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

/-- The writes of a `new`: from the heap `h₁` after the allocation of the reference `o`, each
field of `fs` in order written with the value of its initializer in `inits`, evaluated in the
store `σ` before the allocation and safe in the heap `h` before it, ending in the heap `h'`. -/
@[expose] def NewWrites (Γ : UnorderedProgram) (f : Fac) (σ : Store) (h o : SemValue)
    (inits : List (FieldRef × Expr)) : List (FieldRef × FieldDecl) → SemValue → SemValue → Prop
  | [], h₁, h' => h' = h₁
  | (r, d) :: fs, h₁, h' => ∃ e w h₂, Γ.findField? r = some d ∧ inits.lookup r = some e ∧
      ceval Γ f σ e = some w ∧

      SafeRef f h w ∧ IsOfTy f w (fieldMonoTy Γ d) ∧
      apiEval f [("$h", h₁), ("$o", o), ("$w", w)]
        (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
          (apiVar "$w")) = some h₂ ∧
      NewWrites Γ f σ h o inits fs h₂ h'

/-- The base command is a check, an assertion, an assumption or a cover, whose condition reads
the variable `$heap` (`readHeapVar`), as the allocation conjunct of a class constraint does
(`compositeAllocT`), or an `old` name, the name of a variable at entry or in a snapshot, as the
erasure of a time binder does. -/
@[expose] def _root_.Imperative.Cmd.readsHeap : Cmd Core.Expression → Bool
  | .assert _ e _ | .check _ e _ | .assume _ e _ | .cover _ e _ =>
    (HasFvars.getFvars (P := Core.Expression) e).any
      (fun x => x.name == readHeapVar || Core.CoreIdent.isOldIdent x)
  | _ => false

/-- A value `v` that a base command writes is safe in the heap `h` (`SafeRef`): an object is
allocated, and a nullable reference is null or holds an allocated object. A nondeterministic write
of a class type therefore chooses an allocated object, and has no step in a heap that has none. -/
@[expose] def WriteSafe (f : Fac) (h v : SemValue) : Prop :=
  SafeRef f h v

/-- Allocation of an object `v` of class `ty`, turning the heap `h` into `h'`: the postconditions
of the heap API's `Heap.new`, in order. `v` is unallocated in `h` (`new_fresh`) and allocated in
`h'` (`new_allocated`), has tag `ty$Tag` (`new_tag`), every object allocated in `h'` is allocated
in `h` or is `v` (`new_exactly`, its `o == r` read as equality of values), `h'` grows `h`
(`new_grows`), and no field changes (`new_noField`). -/
@[expose] def NewObj (f : Fac) (h : SemValue) (ty : TypeName) (v h' : SemValue) : Prop :=
  apiFails f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")) ∧
  apiHolds f [("$h", h'), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")) ∧
  apiHolds f [("$o", v)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst ty)) ∧
  (∀ o, IsOfTy f o compositeTy →
    apiHolds f [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
    apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) ∨ o = v) ∧
  apiHolds f [("$h", h), ("$h'", h')] (growsT (apiVar "$h") (apiVar "$h'")) ∧
  apiHolds f [("$h", h), ("$h'", h')] (onlyModifiesT (apiVar "$h") (apiVar "$h'") locsNoneT)

/-- The value `w` satisfies the constraint of the type `t`: all of its parts, checked and free,
when `t` is a constrained type of `Γ`; any value otherwise. -/
@[expose] def ElemConstraint (Γ : UnorderedProgram) (f : Fac) (t : LMonoTy) (w : SemValue) :
    Prop :=
  ∀ n p, constrainedName? Γ (.forAll [] t) = some n → pred Γ.constrained n (mkFvar "$w") = some p →
    apiHolds f [("$w", w)] (eraseExpr Γ p)

/-- The element type `t` is inhabited: some value of its erased type satisfies its constraint
(`ElemConstraint`), as the witness of a constrained type does. The rule `EvalIRCmd.newArray`
takes it as a premise, a fact about the program and the factory that the composition
establishes from the witnesses of the constrained types. -/
@[expose] def ElemInhabited (Γ : UnorderedProgram) (f : Fac) (t : LMonoTy) : Prop :=
  ∃ w, IsOfTy f w (eraseMono Γ t) ∧ ElemConstraint Γ f t w

/-- The value `w` meets the checked parts of the constraint that a read of a value of the type `t`
from a field or an element assumes (`readCheckOf`): the parts of the constraint of
`readTy Γ (mangle t)` that an assertion of it checks (`checkOf`), as the allocation conjunct of a
class constraint is free. These read no heap (`readOk`), so a write to the heap cannot break them
and the fact holds of every heap a run reaches (`HeapConstrained`); the premise that their erasure
names no `$heap` keeps the fact independent of the heap. Any value meets it when no such type
exists. The assertion that `checkedCmd` puts before a write checks the whole constraint of `t` in
the heap of the write. -/
@[expose] def CheckedConstraint (Γ : UnorderedProgram) (f : Fac) (t : LMonoTy) (w : SemValue) :
    Prop :=
  ∀ u p, readTy Γ (mangle t) = some u →
    pred Γ.constrained u (mkFvar "$w") (checkedOnly := true) = some p →
    (∀ ty, (heapIdent, ty) ∉ (eraseExpr Γ p).freeVars) →
    apiHolds f [("$w", w)] (eraseExpr Γ p)

/-- In the heap `h`, every field of the object `o` meets the checked constraints of `readTy` of
its declared type (`CheckedConstraint`), the part of its constraint that reads no heap: every field of each composite of `Γ` whose tag `o` has, its own and
those of its supertypes. -/
@[expose] def ObjConstrained (Γ : UnorderedProgram) (f : Fac) (h o : SemValue) : Prop :=
  ∀ c ∈ Γ.composites,
    apiHolds f [("$o", o)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst c.name)) →
    ∀ r d, Γ.findField? r = some d → Γ.isSubtypeTy (tcon c.name) (tcon r.owner) = true → ∀ w,
      apiEval f [("$h", h), ("$o", o)]
        (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))) =
        some w →
      CheckedConstraint Γ f (fieldDeclTy d) w

/-- Every object allocated in the heap `h` has fields that meet the checked constraints of
`readTy` of their declared types (`ObjConstrained`). The heap a run starts from has it
(`SafeStart.heapConstrained`); a field write of a value that meets the constraint, an allocation
whose new object has such fields, and a call keep it. -/
@[expose] def HeapConstrained (Γ : UnorderedProgram) (f : Fac) (h : SemValue) : Prop :=
  ∀ o, IsOfTy f o compositeTy →
    apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
    ObjConstrained Γ f h o

/-- The heap `h'` that a callee without a body returns from the caller's heap `h`: it keeps the
objects `h` allocates, its objects have the tags of composites or arrays (`WellTagged`), it is
closed (`HeapClosed`), the fields of its objects meet their constraints (`HeapConstrained`), and
it allocates finitely many objects (`FiniteAlloc`). -/
@[expose] def CortexGrows (Γ : UnorderedProgram) (f : Fac) (h h' : SemValue) : Prop :=
  (∀ o, IsOfTy f o compositeTy →
    apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
    apiHolds f [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))) ∧
  WellTagged Γ f h' ∧ HeapClosed Γ f h' ∧ HeapConstrained Γ f h' ∧ FiniteAlloc f h'

/-- Allocation of an array `v` of the element type `t` and of length `n`, turning the heap `h`
into `h'`: `v` is unallocated in `h` and allocated in `h'`, has the tag `arrayTagT t`, every
object allocated in `h'` is allocated in `h` or is `v`, `h'` grows `h`, no location changes, as
for `Heap.new` (`NewObj`), the length of `v` (`Array$length`) is `n`, and `h'` is closed
(`HeapClosed`). The elements of `v` are those the unallocated `v` held in `h`: arbitrary values
of the erased element type, safe in `h'` as `h'` is closed. -/
@[expose] def NewArr (Γ : UnorderedProgram) (f : Fac) (h : SemValue) (t : LMonoTy)
    (n v h' : SemValue) : Prop :=
  apiFails f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")) ∧
  apiHolds f [("$h", h'), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")) ∧
  apiHolds f [("$o", v)]
    (.eq Core.coreLoc (tagOfT (apiVar "$o")) (arrayTagT t)) ∧
  (∀ o, IsOfTy f o compositeTy →
    apiHolds f [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
    apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) ∨ o = v) ∧
  apiHolds f [("$h", h), ("$h'", h')] (growsT (apiVar "$h") (apiVar "$h'")) ∧
  apiHolds f [("$h", h), ("$h'", h')] (onlyModifiesT (apiVar "$h") (apiVar "$h'") locsNoneT) ∧
  apiEval f [("$h", h'), ("$o", v)] lengthReadT = some n ∧
  HeapClosed Γ f h'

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
    all_goals exact ⟨_, by
      first
        | (constructor! <;> assumption)
        | (apply EvalCmdStateE.eval_set_loc <;> assumption)
        | (apply EvalCmdStateE.eval_set_loc_nondet <;> assumption), rfl⟩
  · cases h <;>
      first
        | (constructor! <;> first | assumption | exact ⟨_, ‹_›, rfl⟩)
        | (apply EvalCmdStateE.eval_set_loc <;> first | assumption | exact ⟨_, ‹_›, rfl⟩)
        | (apply EvalCmdStateE.eval_set_loc_nondet <;> first | assumption | exact ⟨_, ‹_›, rfl⟩)

/-- The events of a read of the field `r`, declared by `d`, of the object that `o` denotes, from
the store `σ` and the heap `h`, at metadata `md`: for a field whose values have a safety fact
(`hasSafeT`), the assumption that the value read is safe (`readSafeT`), read in `σ` with `$heap`
bound to `h` (`heapStore`), as `HeapExplicit` assumes it before the read's assignment. -/
@[expose] def readEvents (Γ : UnorderedProgram) (f : Fac) (σ : Store) (h : SemValue) (o : Expr)
    (r : FieldRef) (d : FieldDecl) (md : MD) : Trace Core.Expression :=
  if hasSafeT (fieldMonoTy Γ d) then
    [.assume
      { factory := f, store := heapStore σ h,
        label := "allocated", expr := eraseExpr Γ (readSafeT (fieldMonoTy Γ d) o r),
        metadata := MetaData.toCore md }]
  else []


/-- The events of the check of an access of the element at the index `i` of the array `a`, from
the store `σ` and the heap `h`, at metadata `md`: the check-only assertion (`check`) that the
index is within the array's length (`inBoundsT`), read in `σ` with `$heap` bound to `h`
(`heapStore`). -/
@[expose] def boundsEvents (Γ : UnorderedProgram) (f : Fac) (σ : Store) (h : SemValue) (a i : Expr)
    (md : MD) : Trace Core.Expression :=
  [.check
    { factory := f, store := heapStore σ h,
      label := "index-out-of-range", expr := eraseExpr Γ (inBoundsT a i),
      metadata := MetaData.toCore md }]

/-- The events of the check of an allocation of an array of length `n` at metadata `md`: the
check-only assertion (`check`) that `n` is not negative, over the variable `lenVar`. -/
@[expose] def negLenEvents (Γ : UnorderedProgram) (f : Fac) (n : SemValue) (md : MD) :
    Trace Core.Expression :=
  [.check
    { factory := f, store := bindStore [(lenVar, n)],
      label := "negative-array-length", expr := eraseExpr Γ nonNegT, metadata := MetaData.toCore md }]

/-- The erased type of `ty` when its values have a safety fact (`hasSafeT`): an object or a
nullable reference. -/
@[expose] def safeMono? (Γ : UnorderedProgram) (ty : Core.Expression.Ty) : Option LMonoTy :=
  match eraseTy Γ ty with
  | .forAll [] m => if hasSafeT m then some m else none
  | _ => none

/-- The inputs of `p` whose type has a safety fact (`safeMono?`), with their erased types. -/
@[expose] def refInputs (Γ : UnorderedProgram) (p : Procedure) :
    List (Core.Expression.Ident × LMonoTy) :=
  p.inputs.filterMap fun (x, ty) => (safeMono? Γ ty).map (x, ·)

/-- `safe(x)` (`safeT`) at the erased type `t`, in the heap held by `readHeapVar`. -/
@[expose] def entryAllocatedT (x : Core.Expression.Ident) (t : LMonoTy) : Expr :=
  safeT t (mkFvar readHeapVar) (mkFvar x.name)

/-- The store `σ₁` of a call to the abstract procedure `p`, from its entry store `σ₀`:
`σ₀` with the globals `p` may write (`writtenGlobals`) and every output of `p`, including an
output that is also an input, havocked at the types of the values they hold, as Core's
`HavocVars`. -/
@[expose] def Havoc (Γ : UnorderedProgram) (f : Fac) (p : Procedure) (σ₀ σ₁ : Store) : Prop :=
  Calls.HavocVars (P := Core.Expression) f σ₀
    ((writtenGlobals Γ p).map Prod.fst ++ p.outputs.map Prod.fst) σ₁

/-- The results of a call of the procedure `p` whose type has a safety fact (`safeMono?`),
with their erased types: its outputs and the globals it may write (`writtenGlobals`). -/
@[expose] def refResults (Γ : UnorderedProgram) (p : Procedure) :
    List (Core.Expression.Ident × LMonoTy) :=
  (p.outputs ++ writtenGlobals Γ p).filterMap fun (x, ty) => (safeMono? Γ ty).map (x, ·)

/-- The postcondition events of a call to `p` that is abstract: an assumption per

postcondition, in order, read at the callee's store `σ₁` after its outputs are chosen, with
the entry values of `σ₀` for `old`, and the other names of the time stamps bound to the entry
state of the callee, `σ₀` and the caller's heap `h₀` (`Stamps.bind`). -/
@[expose] noncomputable def assumeEnsuresEvents (Γ : UnorderedProgram) (p : Procedure)
    (f : Fac) (σ₀ : Store) (h₀ : SemValue) (σ₁ : Store) : Trace Core.Expression :=
  postEventsAt Event.assume Γ f
    (postStore (entryOld Γ (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀)
      ((Stamps.init σ₀ h₀).bind σ₁)) p.ensures

/-- The events of the checks `cs` that the relation runs in the state `s`, each check in the
store it reads: a check whose erasure reads `$heap` (`Cmd.readsHeap`) in the store with `$heap`
bound to the heap of `s` (`heapStore`) and the names of the time stamps bound
(`CState.checkStore`), as the rule `EvalIRCmd.check` runs it, the others in the
store of `s`, as the rule `EvalIRCmd.baseState` runs them. -/
@[expose] noncomputable def stateCheckEvents (Γ : UnorderedProgram)
    (cs : List (Cmd CortexExpression)) (s : CState) : Trace Core.Expression :=
  cs.flatMap fun c => checkEvents Γ [c] s.env.factory
    (if (eraseCmd Γ c).readsHeap then s.checkStore (heapStore s.env.store s.heap)
      else s.env.store)

/-- Writing a value to a location of a Cortex state that is not a variable: for a field of an
allocated object, the heap with the field of the object set to a safe value of the field's type,
by the heap API's `Heap.write`; the receiver is evaluated in the view of the state. The value
meets the checked constraint of the field's declared type (`CheckedConstraint`), which
`checkedCmd` asserts before the write: a write of a value outside the constraint has no step. -/
inductive CState.WriteLoc (Γ : UnorderedProgram) :
    Fac → CState → Location → SemValue → CState → Prop where
  | field {f s r fld v o d h'} :
      ceval Γ f s.view r = some o →
      apiHolds f [("$h", s.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      Γ.findField? fld = some d →
      SafeRef f s.heap v →
      IsOfTy f v (fieldMonoTy Γ d) →
      apiEval f [("$h", s.heap), ("$o", o), ("$w", v)]
        (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst fld (fieldMonoTy Γ d))
          (apiVar "$w")) = some h' →
      CheckedConstraint Γ f (fieldDeclTy d) v →
      CState.WriteLoc Γ f s (.field r fld) v { s with heap := h' }

/-- The base commands of Cortex over its state, including the writes to locations that are not
variables: `EvalCmdLocStateE` at the view of the state. -/
abbrev EvalCLoc (Γ : UnorderedProgram) :
    Fac → CState → Cmd CortexExpression → CState → Trace CortexExpression → Prop :=
  EvalCmdLocStateE CortexExpression CState.view (fun f s e => ceval Γ f s.view e)
    (fun _ _ _ _ => False) (fun _ _ _ _ => False) (CState.WriteLoc Γ)

mutual

/-- One Cortex command: the state after it, which records the exception it throws, and its
events. -/
inductive EvalIRCmd (Γ : UnorderedProgram) :
    CState → IRCmd → CState → Trace Core.Expression → Prop where
  /-- A base command, by the base-command rules at Cortex's state (`EvalCState`) on its
  erasure, whose writes are safe (`WriteSafe`), and that is no check whose erasure reads `$heap`,
  which `check` runs. A command that reads a location that is not a variable in an expression
  runs in a store that binds the heap variable, which its erasure names: the output of the heap's
  lowering. -/
  | baseState {s c s' evs} :
      EvalCState s.env.factory s (eraseCmd Γ c) s' evs →
      (∀ x v, s'.env.store x = some v → s.env.store x ≠ some v →
        WriteSafe s.env.factory s.heap v) →
      (eraseCmd Γ c).readsHeap = false →
      NoLocWrite c →
      (cmdHasRead c Γ.sfReads = false ∨ s.env.store heapIdent ≠ none) →
      EvalIRCmd Γ s (.cmd c) s' evs
  /-- A check whose erasure reads `$heap` (`Cmd.readsHeap`), by the base-command rules on its
  erasure in the store with `$heap` bound to the heap where the store does not bind it
  (`heapStore`), so that the allocation conjunct of a class or array constraint
  (`compositeAllocT`) and a read of a field read the implicit heap, and with the names of the
  time stamps bound to the states they read (`CState.checkStore`).
  The state is unchanged. -/
  | check {s c σ evs} :
      (eraseCmd Γ c).readsHeap = true →
      EvalCmdE Core.Expression s.env.factory (s.checkStore (heapStore s.env.store s.heap))
        (eraseCmd Γ c) σ evs →
      EvalIRCmd Γ s (.cmd c) s evs
  /-- A base command that reads a location that is not a variable, by `EvalCmdE` on its erasure
  in the view of the state, the state's heap bound to the heap variable the erasure reads; the
  state after it has the store without that binding. It applies to a state whose store does not
  bind the heap variable, as the states of the input of the heap's lowering, and to a command that
  is no check whose erasure reads `$heap`, which `check` runs. -/
  | baseHeap {s c σ' evs} :
      cmdHasRead c Γ.sfReads = true →
      s.env.store heapIdent = none →
      EvalCmdE Core.Expression s.env.factory s.view (eraseCmd Γ c) σ' evs →
      (∀ x v, σ' x = some v → s.view x ≠ some v → WriteSafe s.env.factory s.heap v) →
      NoLocWrite c →
      (eraseCmd Γ c).readsHeap = false →
      EvalIRCmd Γ s (.cmd c) { s with env := { s.env with store := s.unview σ' } } evs
  /-- A write to a location that is not a variable, by the state's `CState.WriteLoc`. -/
  | setLoc {s loc rhs md s'} :
      CortexExpression.toIdent? loc = none →
      EvalCLoc Γ s.env.factory s (.set loc rhs md) s' [] →
      EvalIRCmd Γ s (.cmd (.set loc rhs md)) s' []
  /-- Allocation of any fresh object `v` of class `ty` (`NewObj`), then the writes of the fields
  its initializers list (`NewWrites`,
  `listedFields`), with the values of the initializers evaluated before the allocation, as one
  step: no intermediate heap is observable. Every other field holds the arbitrary value the
  allocation gives it. Every field of the new object then meets the checked constraint of its
  declared type (`ObjConstrained`): `checkedCmd` asserts the constraint of each initializer before
  the allocation, and an allocation that gives a field without an initializer a value outside its
  constraint has no step. The object is written to a variable that holds a value of its type. -/
  | new {s x ty inits md cd v h₁ h' σ'} :
      Γ.findComposite? ty = some cd →
      NewObj s.env.factory s.heap ty v h₁ →
      NewWrites Γ s.env.factory s.env.store s.heap v inits (listedFields Γ ty inits) h₁ h' →
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v →
      UpdateState Core.Expression s.env.store x v σ' →
      ObjConstrained Γ s.env.factory h' v →
      EvalIRCmd Γ s (.new x ty inits md) { s with env := { s.env with store := σ' }, heap := h' } []
  /-- A type test of an object's type (`TypeTest`), written to a variable that holds a value of
  the type of the test's Boolean, as for an assignment; it reads no heap. -/
  | instanceOf {s x obj ty md v mty b σ'} :
      LTy.toMonoType? ty = some mty →
      ceval Γ s.env.factory s.env.store obj = some v →
      TypeTest Γ s.env.factory v mty b →
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
        (SemValue.ofBool s.env.factory.model.tcInterp b) →
      UpdateState Core.Expression s.env.store x
        (SemValue.ofBool s.env.factory.model.tcInterp b) σ' →
      EvalIRCmd Γ s (.instanceOf x obj ty md) { s with env := { s.env with store := σ' } } []
  /-- Allocation of any fresh array `v` of the element type `t`, an array type
  of `Γ` whose element type is inhabited (`ElemInhabited`), of the length `n` and with arbitrary
  elements (`NewArr`), written to a variable that holds a value of the array's type. It asserts
  that `n` is not negative (`negLenEvents`), and allocates whatever `n` is. -/
  | newArray {s x ety len md t n v h' σ'} :
      LTy.toMonoType? ety = some t →
      arrayTy t ∈ arrayTys Γ →
      ElemInhabited Γ s.env.factory t →
      ceval Γ s.env.factory s.env.store len = some n →
      IsOfTy s.env.factory n .int →
      NewArr Γ s.env.factory s.heap t n v h' →
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v →
      UpdateState Core.Expression s.env.store x v σ' →
      EvalIRCmd Γ s (.newArray x ety len md)
        { s with env := { s.env with store := σ' }, heap := h' }
        (negLenEvents Γ s.env.factory n md)
  /-- A read of the element at index `i` of the allocated array `a`, at the
  erased element type of the command, into a variable whose value has the type of the value
  read. It asserts that `i` is within the array's length (`boundsEvents`), and reads the value
  the heap gives at `i` whatever `i` is. The premise that `a` is allocated never blocks a run:
  the constraint of an array type (`semConstrained`) assumes an array allocated wherever a value
  of the type enters a procedure or a variable is given an arbitrary value. -/
  | readElem {s x arr idx ety md a i t w σ'} :
      ceval Γ s.env.factory s.env.store arr = some a →
      apiHolds s.env.factory [("$h", s.heap), ("$o", a)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      ceval Γ s.env.factory s.env.store idx = some i →
      IsOfTy s.env.factory i .int →
      LTy.toMonoType? ety = some t →
      arrayTy t ∈ arrayTys Γ →
      apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i)] (elemReadT (eraseMono Γ t)) =
        some w →
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w →
      UpdateState Core.Expression s.env.store x w σ' →
      EvalIRCmd Γ s (.readElem x arr idx ety md) { s with env := { s.env with store := σ' } }
        (boundsEvents Γ s.env.factory s.env.store s.heap arr idx md)
  /-- A write of the element at index `i` of the allocated array `a`, at the erased element type
  of the command, with a value `w` of that type that is safe. It asserts that `i` is within the
  array's length and the constraint of the element type on the value expression, evaluated in
  the store with `$heap` bound to the heap (`heapStore`), and writes whatever `i` is. The premise
  that `a` is allocated never blocks a run, as for `readElem`. -/
  | writeElem {s arr idx rhs ety md a i w t h'} :
      ceval Γ s.env.factory s.env.store arr = some a →
      apiHolds s.env.factory [("$h", s.heap), ("$o", a)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      ceval Γ s.env.factory s.env.store idx = some i →
      IsOfTy s.env.factory i .int →
      ceval Γ s.env.factory s.env.store rhs = some w →
      SafeRef s.env.factory s.heap w →
      LTy.toMonoType? ety = some t →
      arrayTy t ∈ arrayTys Γ →
      IsOfTy s.env.factory w (eraseMono Γ t) →
      apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i), ("$w", w)]
        (elemWriteT (eraseMono Γ t)) = some h' →
      EvalIRCmd Γ s (.writeElem arr idx rhs ety md) { s with heap := h' }
        (boundsEvents Γ s.env.factory s.env.store s.heap arr idx md ++
          checkEvents Γ (checkOf Γ true (mangle t) rhs md) s.env.factory
            (heapStore s.env.store s.heap))
  /-- The length of the allocated array `a`, into a variable whose value has the type of the
  length. The premise that `a` is allocated never blocks a run, as for `readElem`. -/
  | arrayLength {s x arr md a n σ'} :
      ceval Γ s.env.factory s.env.store arr = some a →
      apiHolds s.env.factory [("$h", s.heap), ("$o", a)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      apiEval s.env.factory [("$h", s.heap), ("$o", a)] lengthReadT = some n →
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x n →
      UpdateState Core.Expression s.env.store x n σ' →
      EvalIRCmd Γ s (.arrayLength x arr md) { s with env := { s.env with store := σ' } } []
  /-- The test that `obj` may be stored in the array `arr` (`ComponentTest`), `true` for a null
  nullable reference,
  written to a variable that holds a value of the type of the test's Boolean; it reads no
  heap. -/
  | instanceOfComponent {s x obj arr md v a b σ'} :
      ceval Γ s.env.factory s.env.store obj = some v →
      ceval Γ s.env.factory s.env.store arr = some a →
      ComponentTest Γ s.env.factory v a b →
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
        (SemValue.ofBool s.env.factory.model.tcInterp b) →
      UpdateState Core.Expression s.env.store x
        (SemValue.ofBool s.env.factory.model.tcInterp b) σ' →
      EvalIRCmd Γ s (.instanceOfComponent x obj arr md)
        { s with env := { s.env with store := σ' } } []
  /-- A throw of the value of `e`, a safe value. -/
  | throw {s e md v} :
      ceval Γ s.env.factory s.env.store e = some v →
      SafeRef s.env.factory s.heap v →
      EvalIRCmd Γ s (.throw e md) { s with exn := some v } []
  /-- A snapshot records the store and the heap of the state under its label, with no event. -/
  | snapshot {s l md} :
      EvalIRCmd Γ s (.snapshot l md) { s with times := s.times.record l s.env.store s.heap } []
  /-- A call of the procedure `n`. -/
  | call {s lhs n args md s' evs} :
      CallProc Γ s lhs n args md s' evs →
      EvalIRCmd Γ s (.call lhs n args md) s' evs
  /-- A virtual call, dispatched on the type of its receiver (`semDynTy`), so a call on an array
  runs the method of the array types' parents; it reads no heap. Once the receiver has a type,
  the call emits the checks of the constraints of its arguments (`callPreChecks`), each in the
  store it reads (`stateCheckEvents`), then the events of the call of the procedure it
  dispatches to, so a receiver without a value or without a type checks nothing. -/
  | virtualCall {s lhs owner meth r rs md v t s' evs} :
      ceval Γ s.env.factory s.env.store r = some v →
      semDynTy Γ s.env.factory v = some t →
      CallProc Γ s lhs (Γ.dispatch owner meth t) (r :: rs) md s' evs →
      EvalIRCmd Γ s (.virtualCall lhs owner meth (r :: rs) md) s'
        (stateCheckEvents Γ (callPreChecks Γ (implName owner meth) (r :: rs) md) s ++ evs)

/-- A call of the procedure `n` from state `s`. A callee that is not abstract
(`Procedure.isAbstract`) runs its body: the callee's preconditions and the assumptions of the
constraints of its inputs, then its body from its entry frame, then the globals copied back and
then the outputs written to the targets, so a target that is a global gets the output. The
callee's entry store holds only safe references: its arguments and the values of the targets of
its outputs that are not inputs (`CallFrame`). Each result written to a target has the type of
the value the target holds after the globals are copied back (`valueOfStoredTy`). An abstract
callee, without a body or with an opaque one, is read by its contract (`CallProc.abstract`). -/
inductive CallProc (Γ : UnorderedProgram) :
    CState → List Core.Expression.Ident → ProcName → List Expr → MD →
      CState → Trace Core.Expression → Prop where
  /-- The callee returned normally. -/
  | normal {s lhs n args md p σ₀ evs sE outs σG σ'} :
      Γ.findProcedure? n = some p →
      p.isAbstract = false →
      CallFrame Γ s.env.factory s.env.store p args lhs σ₀ →
      StoreSafe s.env.factory s.heap σ₀ →
      (n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
        Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (eraseExpr Γ pre.cond) ≠
          some (HasBool.ffVal (P := Core.Expression) s.env.factory)) →
      RunBody Γ p (.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.returned sE) →
      lhs.Nodup →
      ReadValues s.env.factory sE.env.store (p.outputs.map Prod.fst) outs →
      GlobalsBack Γ s.env.factory p s.env.store sE.env.store σG →
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs →
      UpdateStates σG lhs outs σ' →
      CallProc Γ s lhs n args md { s with env := { s.env with store := σ' }, heap := sE.heap }
        (requiresEvents Γ p md s.env.factory (bindHeap σ₀ s.heap) ++
          checkEvents Γ (entryChecks Γ p) s.env.factory (heapStore σ₀ s.heap) ++ evs ++
            ensuresEvents Γ p.ensures (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ sE)
  /-- The callee ended with the exception `v`. The globals are copied back; every result,
  that of an output that is also an input included, keeps its value, as the Laurel and Core
  interpreters keep the targets of a call that raises. -/
  | raised {s lhs n args md p σ₀ evs sE v σG} :
      Γ.findProcedure? n = some p →
      p.isAbstract = false →
      CallFrame Γ s.env.factory s.env.store p args lhs σ₀ →
      StoreSafe s.env.factory s.heap σ₀ →
      (n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
        Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (eraseExpr Γ pre.cond) ≠
          some (HasBool.ffVal (P := Core.Expression) s.env.factory)) →
      RunBody Γ p (.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.raised sE v) →
      lhs.Nodup →
      GlobalsBack Γ s.env.factory p s.env.store sE.env.store σG →
      CallProc Γ s lhs n args md
        { s with env := { s.env with store := σG }, heap := sE.heap, exn := some v }
        (requiresEvents Γ p md s.env.factory (bindHeap σ₀ s.heap) ++
          checkEvents Γ (entryChecks Γ p) s.env.factory (heapStore σ₀ s.heap) ++ evs)

  /-- A call of an abstract procedure, without a body or with an opaque one, by its contract,
  as Core's `call_abstract_sem`: its preconditions asserted and the constraints of its inputs
  assumed, as for a call that runs a body, then the globals it may write (`writtenGlobals`)
  and the outputs havocked at the types of the values they hold (`Havoc`), then its
  postconditions assumed. The heap becomes any heap that the callee may return from the caller's
  (`CortexGrows`): well tagged, closed, with fields that meet their constraints, keeping the
  references the caller's heap allocates, whose lengths depend on the reference alone (`lengthT`):
  a `modifies` clause frames globals only, and the heap stays open whatever the clause, but the
  callee, library code, neither frees nor forges a reference. The callee's store after the
  havoc holds only safe references in the new heap (`StoreSafe`), so its results are `Ref.null` or
  allocated, and its objects allocated. As for a call that runs a body, the callee's entry store
  holds only safe references in the caller's heap. Each result written to a target has the type
  of the value the target holds (`valueOfStoredTy`). -/
  | abstract {s lhs n args md p σ₀ σ₁ outs σG σ' h'} :
      Γ.findProcedure? n = some p →
      p.isAbstract = true →
      CallFrame Γ s.env.factory s.env.store p args lhs σ₀ →
      StoreSafe s.env.factory s.heap σ₀ →
      Havoc Γ s.env.factory p σ₀ σ₁ →
      IsOfTy s.env.factory h' heapTy →
      CortexGrows Γ s.env.factory s.heap h' →
      StoreSafe s.env.factory h' σ₁ →
      lhs.Nodup →
      ReadValues s.env.factory σ₁ (p.outputs.map Prod.fst) outs →
      GlobalsBack Γ s.env.factory p s.env.store σ₁ σG →
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs →
      UpdateStates σG lhs outs σ' →
      CallProc Γ s lhs n args md { s with env := { s.env with store := σ' }, heap := h' }
        (requiresEvents Γ p md s.env.factory (bindHeap σ₀ s.heap) ++
          checkEvents Γ (entryChecks Γ p) s.env.factory (heapStore σ₀ s.heap) ++
          assumeEnsuresEvents Γ p s.env.factory σ₀ s.heap (bindHeap σ₁ h'))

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

/-- A write of a location of Cortex keeps the state or changes its heap. -/
theorem EvalCLoc.state_eq {Γ : UnorderedProgram} {f : Fac} {s : CState} {c : Cmd CortexExpression}
    {s' : CState} {evs : Trace CortexExpression} (h : EvalCLoc Γ f s c s' evs) :
    s' = s ∨ ∃ h', s' = { s with heap := h' } := by
  rcases h with hb | ⟨_, _, hw, _⟩ | ⟨_, hw, _⟩
  · exact .inl hb.noWrite_state
  · cases hw; exact .inr ⟨_, rfl⟩
  · cases hw; exact .inr ⟨_, rfl⟩

/-- The write of a location is the same in two programs that agree on evaluation, the lookup of
fields and the types of fields. -/
theorem EvalCLoc.congr {Γ₁ Γ₂ : UnorderedProgram} (hce : ceval Γ₁ = ceval Γ₂)
    (hf : Γ₁.findField? = Γ₂.findField?) (hfm : fieldMonoTy Γ₁ = fieldMonoTy Γ₂)
    (hcc : CheckedConstraint Γ₁ = CheckedConstraint Γ₂)
    {f : Fac} {s s' : CState} {loc : Location} {rhs : ExprOrNondet CortexExpression}
    {md : MetaData CortexExpression} (hn : CortexExpression.toIdent? loc = none)
    (h : EvalCLoc Γ₁ f s (.set loc rhs md) s' []) : EvalCLoc Γ₂ f s (.set loc rhs md) s' [] := by
  have hw : ∀ {v}, CState.WriteLoc Γ₁ f s loc v s' → CState.WriteLoc Γ₂ f s loc v s' := by
    intro v hw
    cases hw with
    | field a b c d e g k =>
      rw [hce] at a; rw [hf] at c; rw [hfm] at e g; rw [hcc] at k
      exact .field a b c d e g k
  rcases h with hb | ⟨_, hev, hwr, hwf⟩ | ⟨_, hwr, hwf⟩
  · exact (EvalCmdStateE.not_set_loc hn hb).elim
  · rw [hce] at hev
    exact .eval_set_loc hn hev (hw hwr) hwf
  · exact .eval_set_loc_nondet hn (hw hwr) hwf

/-- A base command, by `EvalCmdE` on its erasure, whose write is a safe reference and that is no
check whose erasure reads `$heap`; the heap is unchanged. -/
theorem EvalIRCmd.base {Γ : UnorderedProgram} {s : CState} {c : Cmd CortexExpression} {σ' : Store}
    {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression s.env.factory s.env.store (eraseCmd Γ c) σ' evs)
    (hsafe : ∀ x v, σ' x = some v → s.env.store x ≠ some v → SafeRef s.env.factory s.heap v)
    (hn : NoLocWrite c) (hrh : (eraseCmd Γ c).readsHeap = false)
    (hr : cmdHasRead c Γ.sfReads = false ∨ s.env.store heapIdent ≠ none := by
      first | exact .inl rfl | exact .inl (by decide)) :
    EvalIRCmd Γ s (.cmd c) { s with env := { s.env with store := σ' } } evs :=
  .baseState (evalCState_iff.2 ⟨σ', h, rfl⟩) hsafe hrh hn hr

end -- public section

end Cortex.Sem
