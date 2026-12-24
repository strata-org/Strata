/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.ToCore
public import Strata.Languages.Cortex.LowerDispatch
public import Strata.Languages.Cortex.LowerExceptions
public import Strata.Languages.Cortex.PruneUnreachable
public import Strata.Languages.Cortex.LowerCTE
public import Strata.Languages.Cortex.HeapDefaults
public import Strata.Languages.Cortex.LowerHeap
public import Strata.Languages.Cortex.LowerHeapPerField
public import Strata.Languages.Cortex.LowerDynamic
public import Strata.Languages.Cortex.LowerComposites
public import Strata.Languages.Cortex.ConcretizeRef
public import Strata.Languages.Cortex.HeapExplicit.HeapExplicit
public import Strata.Languages.Cortex.ExposeRef
public import Strata.Languages.Cortex.ConcretizeHeapApi
public import Strata.Transform.HeapLowering.ConcreteSource
public import Strata.Languages.Core.DDMTransform.ASTtoCST
public import Strata.Languages.Cortex.LowerGlobals
public import Strata.Languages.Cortex.FieldCasts
public import Strata.Languages.Cortex.InoutArgs
public import Strata.Languages.Cortex.Ordering
public import Strata.Languages.Cortex.CopyAssignedInputs
public import Strata.Languages.Cortex.Cleanup
public import Strata.Languages.Cortex.TypeCheck
public import Strata.Languages.Core.Options
public import Strata.Languages.Cortex.ProgTyped
public import Strata.Languages.Cortex.EntryReads
public import Strata.Languages.Cortex.LowerOld
import Strata.DL.Imperative.CFG

namespace Cortex

public section

def thrownType (prog : UnorderedProgram) (p : Procedure) (throwing : Std.HashMap String TypeName) :
    Option TypeName :=
  match p.body with
  | none => none
  | some b =>
    let declared : Std.HashMap String TypeName := b.cfg.blocks.foldl (init := {}) fun m (_, blk) =>
      blk.cmds.foldl (init := m) fun m c => match c with
        | .cmd (.init x t _ _) => match conTyName? t with
          | some n => m.insert x.name n
          | none => m
        | _ => m
    let escapes := fun (l : Label) (ty : TypeName) =>
      !b.handlers.any fun h => h.covered.contains l && h.catches prog (tcon ty)
    let raised : IRCmd → Option TypeName := fun c => match c with
      | .throw (.read _ (.var x) _) _ => some ((declared.get? x.name).getD LowerExceptions.anyExnName)
      | .throw _ _ => some LowerExceptions.anyExnName
      | .call _ q _ _ => throwing.get? q
      | _ => none
    let tys := b.cfg.blocks.flatMap fun (l, blk) => blk.cmds.filterMap fun c =>
      (raised c).filter (escapes l)
    match tys with
    | [] => none
    | _ => some ((tys.find? fun t => tys.all (prog.isSubtype · t)).getD LowerExceptions.anyExnName)

def inferThrows (prog : UnorderedProgram) : UnorderedProgram := Id.run do
  let mut procs := prog.procedures
  let declared := (prog.procedures.filter (·.throws.isSome)).map (·.name)
  for _ in [0:procs.length * (prog.composites.length + 2) + 1] do
    let throwing : Std.HashMap String TypeName := procs.foldl (init := {}) fun m p =>
      match p.throws with
      | some t => m.insert p.name t
      | none => m
    let next := procs.map fun p => if declared.contains p.name then p else { p with throws := thrownType prog p throwing }
    if next.all (fun p => procs.any fun q => q.name == p.name && q.throws == p.throws) then break
    procs := next
  return { prog with procedures := procs }

def inferThrowsPass : Pass := Pass.onUnordered "InferThrows" fun p => .ok (inferThrows p)

def entriesDoNotThrow : Pass := Pass.onUnordered "EntriesDoNotThrow" fun p =>
  .ok (p.mapProcedures fun q => if LowerGlobals.isEntry q then { q with throws := none } else q)

def entriesNotCalled : Pass := Pass.onUnordered "EntriesNotCalled" fun p =>
  let entries := (p.procedures.filter LowerGlobals.isEntry).map (·.name)
  let called := p.procedures.findSome? fun pr => pr.body.bind fun b =>
    b.cfg.blocks.findSome? fun (_, blk) => blk.cmds.findSome? fun c =>
      (c.callees p).find? entries.contains
  match called with
  | some q => .error s!"call of '{q}': entry procedures cannot be called"
  | none => .ok p

/-- The first of the passes that both the route to Core and the Cortex interpreter run: the
ones before the composite lowering. With `inferThrows`, the procedures that throw without
declaring it first get a `throws` type; only the interpreter does this. -/
def sharedFrontPasses (inferThrows : Bool) : List Pass :=
  [entriesNotCalled, LowerDispatch.pass] ++ (if inferThrows then [inferThrowsPass] else []) ++
  [entriesDoNotThrow, LowerExceptions.pass, PruneUnreachable.pass]

/-- The composite lowering that the Cortex interpreter runs (`sharedPasses`). -/
def sharedCompositePasses : List Pass := [LowerCompositesRef.pass, ConcretizeRef.pass]

/-- The passes that the Cortex interpreter runs first: they lower the Cortex features that Core
does not have to Core commands and calls. -/
def sharedPasses (inferThrows : Bool) : List Pass :=
  sharedFrontPasses inferThrows ++ sharedCompositePasses

/-- The passes the Cortex interpreter runs after `sharedPasses true`, before LowerCTE: a `new` with
initializers split into its allocation and its field writes (`splitNewPass`), the casts
after field and element reads, and the typed temporaries before writes (`FieldCasts`), the witnesses
of the constrained fields of a new object or array (`witnessWritesPass`), the admission of
`noObject` (`noObjectPass`), then the globals. The interpreter runs the heap commands on the heap in
its state. -/
def interpreterPasses : List Pass :=
  [splitNewPass, Pass.onUnordered "FieldCasts" FieldCasts.run, witnessWritesPass, noObjectPass,
    LowerGlobals.pass]

/-- The Cortex type checker as a pass, on Cortex before the composite lowering
(`TypeCheck.Form.source`): it refuses a variable declared at two types, and annotates each
operator with its type, in every expression of the program, the postconditions included. -/
def typeCheckPass : Pass := Pass.onUnordered "TypeCheck" (TypeCheck.run .source)

/-- The refusal of a program the type checker's proofs do not cover (`TypeCheck.inputsOk`): a
variable declared at a type with a type variable once the type checker reads it, a constant whose
sorts the type checker reads differently, or a function of the type checker's context with an
ill-formed signature. The pass returns its input otherwise. -/
def checkerInputsPass : Pass := Pass.onUnordered "CheckerInputs" fun p =>
  if TypeCheck.inputsOk p then .ok p
  else if !TypeCheck.frameTysClosed p then
    .error "a variable is declared at a type with a type variable"
  else if !TypeCheck.programConstSortsFixed p then
    .error "a constant states a sort with a constrained or reference type"
  else .error "a function has an ill-formed signature"

/-- The refusal of a program whose constrained types the relation does not read in one step
(`TypeCheck.constrainedOk`): a constrained type named `Composite`, `$AnyComposite` or `Array$…`, a
chain of constrained types longer than 32 or cyclic, or a base whose arguments name a constrained
type or an array type. The pass returns its input otherwise. It runs right before the type
checker, which reads types as the relation does. -/
def constrainedTypesPass : Pass := Pass.onUnordered "ConstrainedTypes" fun p =>
  if TypeCheck.constrainedOk p then .ok p
  else
    let bad := (p.constrained.find? (!TypeCheck.constrainedDeclOk p.constrained ·)).map (·.name)
    .error s!"the constrained type '{bad.getD "?"}' is named like a type the lowering \
      generates, has a chain of bases longer than 32 or cyclic, or has a base whose arguments \
      name a constrained type or an array type"

/-- The refusal of the internal reference vocabulary of `LowerCompositesRef`
(`LowerCompositesRef.refuseInternalNames`), as a pass that runs before the type checker, so that
a program that uses such a name is refused with that refusal's message. -/
def internalNamesPass : Pass := Pass.onUnordered "LowerCompositesRef" fun p =>
  (LowerCompositesRef.refuseInternalNames p).map fun _ => p

/-- The refusal of a variable name with the prefix `$copy$` (`CopyAssignedInputs.copyPrefix`),
which `CopyAssignedInputs` reserves for the local copies of assigned inputs: the pass refuses a
program in which a parameter of a procedure, a variable its body uses or declares or a handler
binds, or a variable its preconditions or postconditions read has the prefix
(`HeapExplicit.procVarNames`). A front end whose source language allows such a name (Java allows
`$` in identifiers) mangles it. -/
def copyNamesPass : Pass := Pass.onUnordered "CopyAssignedInputs" fun p =>
  match (p.procedures.flatMap HeapExplicit.procVarNames).find?
      (CopyAssignedInputs.copyPrefix.isPrefixOf ·) with
  | some n => .error s!"the program names the variable '{n}': names starting with \
      '{CopyAssignedInputs.copyPrefix}' are reserved for the local copies of assigned inputs"
  | none => .ok p

mutual
/-- The type names of the sorts a constant states and the names of its datatype values, in the
constant and in the constants it is built from. -/
private def constNames : Lambda.LConst → List String
  | .mapConst k v d ⟨es⟩ =>
    ProgramNames.ofMono k.toMonoTy ++ ProgramNames.ofMono v.toMonoTy ++ constNames d ++
      constNamesEntries es
  | .sequenceConst a ⟨es⟩ => ProgramNames.ofMono a.toMonoTy ++ constNamesElems es
  | .dataConst n as s ⟨es⟩ =>
    n :: as.flatMap (ProgramNames.ofMono ·.toMonoTy) ++ ProgramNames.ofMono s.toMonoTy ++
      constNamesElems es
  | _ => []

/-- `constNames` on the keys and values of map entries. -/
private def constNamesEntries : List (Lambda.LConst × Lambda.LConst) → List String
  | [] => []
  | (a, b) :: rest => constNames a ++ constNames b ++ constNamesEntries rest

/-- `constNames` on each constant of a list. -/
private def constNamesElems : List Lambda.LConst → List String
  | [] => []
  | a :: rest => constNames a ++ constNamesElems rest
end

mutual
/-- The names that the constants of an expression state (`constNames`). -/
private def exprConstNames : Expr → List String
  | .const _ c => constNames c
  | .read _ l _ => locConstNames l
  | .abs _ _ _ b => exprConstNames b
  | .quant _ _ _ _ tr b => exprConstNames tr ++ exprConstNames b
  | .app _ a b | .eq _ a b => exprConstNames a ++ exprConstNames b
  | .ite _ c t e => exprConstNames c ++ exprConstNames t ++ exprConstNames e
  | _ => []

/-- `exprConstNames` of the receiver, array and index of a location. -/
private def locConstNames : Location → List String
  | .var _ => []
  | .field r _ => exprConstNames r
  | .elem a i => exprConstNames a ++ exprConstNames i
  | .stateAt e _ => exprConstNames e
end

/-- The expressions of a program that `ProgramNames.used` reads: of its constrained types, its
global initialization, its functions, its contracts and its bodies. -/
private def programExprs (p : UnorderedProgram) : List Expr :=
  p.constrained.flatMap (fun c => c.constraint :: c.witness.toList) ++
    p.globalInit.flatMap (ProgramNames.cmdExprs ∘ .cmd) ++
    p.functions.flatMap (·.toFunc.exprs.map LocExpr.ofCore) ++
    p.procedures.flatMap fun pr =>
      pr.requires.map (·.cond) ++ pr.ensures.map (·.cond) ++
        ((pr.body.map fun b => b.cfg.blocks.flatMap fun (_, blk) =>
          blk.cmds.flatMap ProgramNames.cmdExprs ++ blk.md.exprs ++ match blk.transfer with
          | .condGoto c _ _ _ => [c]
          | .finish _ | .nondetGoto .. => []).getD [])

/-- The refusal of a program with an operator or binder that has no type annotation, or one
annotated with a type that has a type variable once the type checker reads it, in an expression
the type checker annotates (`TypeCheck.programAnnotsGround`): the type checker keeps every other
annotation, and the relation evaluates no expression with an unannotated operator or binder. The
Laurel translation annotates every operator and binder (`TypeCheck.annotateOps`). The pass
returns its input otherwise. An ill-typed program is left unannotated by the translation, so the
refusal reports the type checker's error when there is one. -/
def groundAnnotsPass : Pass := Pass.onUnordered "GroundAnnots" fun p =>
  if TypeCheck.programAnnotsGround p then .ok p
  else match TypeCheck.run .source p with
    | .error e => .error s!"the program does not type-check: {e}"
    | .ok _ =>
      let bad := (programExprs p).find? (!TypeCheck.annotsGround p ·)
      .error s!"the expression {(bad.map Std.format).getD "?"} has an operator or binder \
        without a type annotation or annotated with a type that has a type variable"

mutual
/-- The binder types of the quantifiers of `e`, those inside the locations it reads included. -/
private def quantBinderTys : Expr → List Lambda.LMonoTy
  | .quant _ _ _ ty tr b => ty.toList ++ quantBinderTys tr ++ quantBinderTys b
  | .read _ l _ => locQuantBinderTys l
  | .abs _ _ _ b => quantBinderTys b
  | .app _ a b => quantBinderTys a ++ quantBinderTys b
  | .ite _ c t e => quantBinderTys c ++ quantBinderTys t ++ quantBinderTys e
  | .eq _ a b => quantBinderTys a ++ quantBinderTys b
  | _ => []

/-- `quantBinderTys` on the expressions of a location. -/
private def locQuantBinderTys : Location → List Lambda.LMonoTy
  | .var _ => []
  | .field o _ => quantBinderTys o
  | .elem a i => quantBinderTys a ++ quantBinderTys i
  | .stateAt e _ => quantBinderTys e
end

/-- The base `b` of a constrained type is a nullable reference. -/
private def isNullableBase : Lambda.LMonoTy → Bool
  | .tcons n _ => n == Sem.nullableName
  | _ => false

/-- The quantifier binder type `t` has a range that the route to Core does not state exactly: an
array type, whose quantifier the type checker's elaboration does not type, or a constrained type
built on an array type or a nullable reference, whose range would lack the allocation of the array
or the null-or-allocated fact of the reference; a constrained type that
gets no range at all (`Sem.quantRange`), such as one whose constraint reads a variable other than
its binder and the heap, reads an element of an array, or has a quantifier over a nullable
reference or over its own type; or a nullable reference,
whose range `HeapExplicit` does not guard. A quantifier over a larger range than its
binder's values makes `assume forall` and `assert exists` too strong, and over a smaller one
`assert forall` and `assume exists`. -/
def inexactQuantTy (Γ : UnorderedProgram) : Lambda.LMonoTy → Bool
  | t@(Lambda.LMonoTy.tcons n _) =>
    (arrayElem? t).isSome || Sem.isArrayName n || n == Sem.nullableName ||
      (Γ.constrained.any (·.name == n) &&
        ((Sem.quantRange Γ (some t) .current).isNone ||
          match Sem.constrainedBase Γ.constrained n (Γ.constrained.length + 1) with
          | some b => (arrayElem? b).isSome || isNullableBase b
          | none => false))
  | _ => false

/-- The conditions of the loop invariants of the bodies of a program, which `programExprs`
leaves out. -/
private def invariantExprs (p : UnorderedProgram) : List Expr :=
  p.procedures.flatMap fun pr =>
    (pr.body.map fun b => b.invariants.flatMap fun inv => inv.invariants.map (·.2)).getD []

/-- The refusal of a quantifier whose binder type has no exact range (`inexactQuantTy`), in the
expressions of a program (`programExprs`), in its loop invariants (`invariantExprs`) or in the
bodies of its state-reading functions, before the type checker reads the program. The pass
returns its input otherwise. -/
def quantRangesPass : Pass := Pass.onUnordered "QuantifierRanges" fun p =>
  match ((programExprs p ++ invariantExprs p ++ p.stateFunctions.map (·.body)).flatMap
      quantBinderTys).find? (inexactQuantTy p) with
  | some t => .error s!"a quantifier over '{Std.format t}' is not supported: its range, the \
      values of that type, cannot be stated exactly"
  | none => .ok p

/-- The refusal of the names that `LowerDynamic` reserves: the pass refuses a program that names
the type of dynamic values `$Dynamic` or its lowering `$Box` (`LowerDynamic.dynamicTy`,
`LowerDynamic.boxTy`), as a declared composite, constrained, datatype or opaque type, a parent, or
a name in a type, an expression or the sort of a constant, and a program that names an operator,
a datatype constructor or tester, a function or a datatype value with the prefix `$Box$` of the
box constructors or `$Box..` of their destructors, and a program with a composite named with the
prefix `$Box$` or `$Box.`, whose tag `C$Tag` or field constants `C.f` would have such a prefix,
or with the prefix `Array$Tag` or `Array$elems`, whose tag or field constants could be named like
the tag of the arrays of an element type (`arrayTagName`) or their element field (`elemsName`). -/
def boxNamesPass : Pass := Pass.onUnordered "LowerDynamic" fun p =>
  let consts := (programExprs p).flatMap exprConstNames
  let types := p.composites.map (·.name) ++ p.constrained.map (·.name) ++
    p.datatypes.map (·.name) ++ p.opaqueTypes.map (·.name) ++ ProgramNames.used p ++ consts
  let ops := ProgramNames.declaredOps p ++ ProgramNames.usedOps p ++ consts
  match types.find? ([LowerDynamic.dynamicTy, LowerDynamic.boxTy].contains ·),
    ops.find? (fun n => "$Box$".isPrefixOf n || "$Box..".isPrefixOf n),
    p.composites.find? fun c => "$Box$".isPrefixOf c.name || "$Box.".isPrefixOf c.name ||
      "Array$Tag".isPrefixOf c.name || "Array$elems".isPrefixOf c.name with
  | some n, _, _ => .error s!"the program names '{n}': the names '{LowerDynamic.dynamicTy}' and \
      '{LowerDynamic.boxTy}' are reserved for the type of dynamic values and its lowering"
  | none, some n, _ => .error s!"the program names the operator '{n}': operator names starting \
      with '$Box$' or '$Box..' are reserved for the boxes of dynamic values"
  | none, none, some c => .error s!"the program names the composite '{c.name}': composite names \
      starting with '$Box$', '$Box.', 'Array$Tag' or 'Array$elems' are reserved, since their tags \
      and field constants would be named like the boxes of dynamic values, the tags of arrays or \
      their element fields"
  | none, none, none => .ok p

/-! ## Reserved names and early static checks

Every route to Core first refuses, in `reservedNamesPass`, a program that uses a name the passes
of the routes generate, and a program that fails one of the static facts that the passes and
their theorems read. -/

section EarlyChecks

open Imperative Lambda Sem

/-- The prefixes of the names that the passes of the routes to Core generate: the variables,
labels, types and operators of `LowerExceptions`, `LowerDispatch`, `InoutArgs`, `LowerCTE`,
`CopyAssignedInputs`, `HeapExplicit`, `LowerCompositesRef`, `LowerDynamic`, `LowerComposites`,
`LowerHeap` and `ConcretizeHeapApi`, the variable `$entryHeap` of the relation's entry heap, the
prefix `$Stamp` of the types that the type checker's elaboration of time binders declares
(`$Stamp`), and the prefix `@` of the
names under which the semantics binds the values at a snapshot label (`labelIdent`), with the `old`
forms `old @`, `old $copy$`, `old $inoutArg` and `old $dispatch` of the names with the prefixes
`@`, `$copy$`, `$inoutArg` and `$dispatch`, which the store of a check reads at the stamps
(`stampVar?`). The labels
that `LowerGlobals` and `InoutArgs` make fresh against the body's labels (`$globalsEntry`,
`$inoutDecl`) are not reserved.
The names the front ends generate (`$entry`, `$start`, `$region$…`, `$catch_dispatch$…`,
`$catch$…`, `$finally_exn…`, `$try_end…`, `$cN`, `$AnyComposite`, …) have none of them. -/
def reservedPrefixes : List String :=
  ["$exn", "$exv", "$exc", "$thrown", "$callThrown", "$callExc", "$callResult", "$raise",
    "$noThrow", "$catch$exn", "$catchTest", "$afterThrow", "$uncaught", "$dispatch",
    "$inoutArg", "$cteEntry", "$copy$", "$inputCopy", "$heap", "$entryHeap", "$Ref", "$Tag",
    "$Null", "$MkTypeTag", "$Box", "$Dynamic", "$NoBox", "$val$", "$toDynamic", "$fromDynamic",
    "$Heap", "$MkHeap", "$Field", "$NoField", "$field$", "$fieldValue", "$Composite",
    "$MkComposite", "$TypeTag", "$composite", "$tagOfRef", "$Stamp", "@", "old @", "old $copy$",
    "old $inoutArg", "old $dispatch"]

/-- The name `n` has a reserved prefix (`reservedPrefixes`). -/
def isReservedName (n : String) : Bool := reservedPrefixes.any (·.isPrefixOf n)

/-- A declared variable whose name has the prefix `old ` (`Core.CoreIdent.oldStr`): a parameter of
a procedure, a variable a body declares, a handler binder or a global. A check reads the entry value
of `x` under the name `old x` (`Core.CoreIdent.mkOld`), so such a variable would be read as the
entry value of another. -/
def oldDeclared? (p : UnorderedProgram) : Option String :=
  (((p.procedures.flatMap fun pr => (pr.inputs ++ pr.outputs).map (·.1) ++
      (pr.body.map fun b => b.declared ++ b.handlers.map (·.binder)).getD []) ++
    p.globals.map (·.1)).map (·.name)).find? Core.CoreIdent.oldStr.isPrefixOf

/-- The labels of a body: those of its blocks, and the covered blocks and targets of its
handlers. -/
@[expose] def _root_.Cortex.Body.labels (b : Body) : List Label :=
  b.cfg.blocks.map Prod.fst ++ b.handlers.flatMap fun h => h.target :: h.covered

/-- The variables a command of the global initialization reads, writes or declares. -/
private def globalInitNames (c : Cmd CortexExpression) : List String :=
  ((IRCmd.cmd c).exprs.flatMap (HasFvars.getFvars (P := CortexExpression)) ++
    (IRCmd.cmd c).updated ++ (IRCmd.cmd c).declared).map (·.name)

/-- The names of a program that `reservedNamesPass` reads: the variables of its procedures (their
parameters, the variables their bodies use or declare, their handler binders and the free
variables of their contracts), of its constraints and of its global initialization, its globals,
the labels of its bodies, the inputs of its functions, the names it declares, the type and
operator names it uses, and the names of the constants it states. -/
def programNames (p : UnorderedProgram) : List String :=
  p.procedures.flatMap HeapExplicit.procVarNames ++ HeapExplicit.constraintVarNames p ++
    HeapExplicit.witnessVarNames p ++
    p.globals.map (·.1.name) ++
    p.procedures.flatMap (fun pr => (pr.body.map Body.labels).getD []) ++
    p.globalInit.flatMap globalInitNames ++
    p.functions.flatMap (fun f => f.inputs.map (·.1.name)) ++ ProgramNames.declared p ++
    ProgramNames.used p ++ ProgramNames.usedOps p ++ (programExprs p).flatMap exprConstNames

/-- The commands of the bodies of a program's procedures, each with its procedure and its body. -/
@[expose] def bodyCmds (p : UnorderedProgram) : List (Procedure × Body × IRCmd) :=
  p.procedures.flatMap fun pr => (pr.body.map fun b =>
    b.cfg.blocks.flatMap fun lb => lb.2.cmds.map fun c => (pr, b, c)).getD []

/-- The overrides that differ from the method they override (R6): for each virtual call of a
body, each dispatch target whose constrained parameter types (`procConstrained`) or whose
summary of an uncaught exception (`raiseSummary.callSummary`, which reads its `throws` clause)
differ from those of the owner's method. -/
@[expose] def dispatchMismatches (p : UnorderedProgram) : List (ProcName × ProcName) :=
  let C := (Program.unordered p).ctx
  (bodyCmds p).flatMap fun (_, _, c) => match c with
    | .virtualCall _ owner meth _ _ => (p.dispatchTargets owner meth).filterMap fun (_, q) =>
      if procConstrained C q = procConstrained C (implName owner meth) ∧
          raiseSummary.callSummary C q = raiseSummary.callSummary C (implName owner meth)
      then none else some (q, implName owner meth)
    | _ => []

/-- The types that a virtual call of a body tests its receiver against, its owner and the types
of its dispatch targets, that are named like a constrained type. -/
@[expose] def constrainedTestTypes (p : UnorderedProgram) : List TypeName :=
  (bodyCmds p).flatMap fun (_, _, c) => match c with
    | .virtualCall _ owner meth _ _ =>
      (owner :: (p.dispatchTargets owner meth).map Prod.fst).filter fun d =>
        p.constrained.any (·.name == d)
    | _ => []

/-- The composites and constrained types named `bool`. -/
@[expose] def boolTypes (p : UnorderedProgram) : List TypeName :=
  (p.composites.map (·.name) ++ p.constrained.map (·.name)).filter (· == "bool")

/-- The inputs that the body of their procedure declares with an `init`. -/
@[expose] def redeclaredInputs (p : UnorderedProgram) : List String :=
  p.procedures.flatMap fun pr => (pr.body.map fun b =>
    (pr.inputs.filter fun xt => b.declared.contains xt.1).map (·.1.name)).getD []

/-- The variables the `init`s of a body declare, with their declared types. -/
@[expose] def _root_.Cortex.Body.initTypes (b : Body) : List (Core.Expression.Ident × LTy) :=
  b.cfg.blocks.flatMap fun lb => lb.2.cmds.filterMap fun
    | .cmd (.init x t _ _) => some (x, t)
    | _ => none

/-- The variables that the `init`s of a body declare at two types, its blocks that no run
reaches included. -/
@[expose] def retypedVars (p : UnorderedProgram) : List String :=
  p.procedures.flatMap fun pr => (pr.body.map fun b => (b.initTypes.filter fun a =>
    !b.initTypes.all fun a' => a'.1.name != a.1.name || decide (a'.2 = a.2)).map (·.1.name)).getD []

/-- The labels the entry of a body reaches: through the jumps of its blocks, and from a block to
the target of each handler that covers it. -/
def _root_.Cortex.Body.reachedLabels (b : Body) : Std.HashSet Label :=
  let succs := CFG.succMapWith id (b.cfg.blocks.map fun (l, blk) =>
    (l, blk.transfer.targets ++ (b.handlers.filter (·.covered.contains l)).map (·.target)))
  (CFG.reachableSetFromSuccsWith succs b.cfg.blocks.length b.cfg.entry).insert b.cfg.entry

/-- The variables that an `init` declares only in blocks the entry of their body does not reach
(`Body.reachedLabels`). -/
def unreachedInits (p : UnorderedProgram) : List String :=
  p.procedures.flatMap fun pr => (pr.body.map fun b =>
    let reached := b.reachedLabels
    let live := (b.cfg.blocks.filter (reached.contains ·.1)).flatMap fun lb =>
      lb.2.cmds.flatMap IRCmd.declared
    (b.declared.filter (!live.contains ·)).map (·.name)).getD []

/-- The block labels that a body has twice. -/
@[expose] def duplicateLabels (p : UnorderedProgram) : List Label :=
  p.procedures.flatMap fun pr => (pr.body.map fun b =>
    let ls := b.cfg.blocks.map Prod.fst
    if ls.Nodup then [] else ls.filter fun l => ls.count l > 1).getD []

/-- The virtual calls of the bodies that have no receiver: their owners' methods. -/
@[expose] def receiverlessCalls (p : UnorderedProgram) : List ProcName :=
  (bodyCmds p).flatMap fun (_, _, c) => match c with
    | .virtualCall _ owner meth [] _ => [implName owner meth]
    | _ => []

/-- The procedures named like the unwrap of a nullable reference (`Sem.nullableValueName`) that
have an in-out position, an input named like an output (`InoutArgs.inoutPositions`). The
relation stops at an unwrap whose precondition fails before it evaluates the call's argument
into a temporary, so `InoutArgs` relies on keeping every argument of an unwrap in place. -/
@[expose] def inoutUnwraps (p : UnorderedProgram) : List ProcName :=
  (p.procedures.filter fun q =>
    q.name == Sem.nullableValueName && !(InoutArgs.inoutPositions q).isEmpty).map (·.name)

/-- The targets of the calls and virtual calls of the bodies that are no global, no parameter
and no variable an `init` of the caller's body declares. -/
@[expose] def undeclaredTargets (p : UnorderedProgram) : List String :=
  (bodyCmds p).flatMap fun (pr, b, c) =>
    let declared (x : Core.Expression.Ident) : Bool :=
      (p.globals ++ pr.inputs ++ pr.outputs).any (·.1 == x) || b.declared.contains x
    match c with
    | .call lhs .. | .virtualCall lhs .. => (lhs.filter (!declared ·)).map (·.name)
    | _ => []

/-- The type `t` has a value given the datatypes `inh` that have one: it is no datatype of `p`
(a composite, `Null` among its values, a primitive, a map, a type variable, …), or a datatype of
`p` named in `inh`. -/
@[expose] def tyInhabited (p : UnorderedProgram) (inh : List String) : LMonoTy → Bool
  | .tcons n _ => !p.datatypes.any (·.name == n) || inh.contains n
  | _ => true

/-- One step of the fixpoint of `inhabitedDatatypes`: `inh`, then the datatypes of `p` not in
`inh` with a constructor all of whose arguments have types with a value given `inh`
(`tyInhabited`). -/
@[expose] def inhabitedStep (p : UnorderedProgram) (inh : List String) : List String :=
  inh ++ (p.datatypes.filter fun d => !inh.contains d.name &&
    d.constrs.any fun c => c.args.all fun a => tyInhabited p inh a.2).map (·.name)

/-- The datatypes of `p` with a value built from their constructors, `Null` and the values of the
types that are no datatype of `p`: the least fixpoint of `inhabitedStep` from no datatype,
reached within one step per datatype. -/
@[expose] def inhabitedDatatypes (p : UnorderedProgram) : List String :=
  Nat.repeat (inhabitedStep p) p.datatypes.length []

/-- Every datatype of the program has a value built from its constructors, `Null` and the values
of the types that are no datatype of the program (`inhabitedDatatypes`). `D = mk(D)` has none. -/
@[expose] def _root_.Cortex.UnorderedProgram.datatypesInhabited (p : UnorderedProgram) : Bool :=
  let inh := inhabitedDatatypes p
  p.datatypes.all fun d => inh.contains d.name

/-- The refusal of the names the passes of the routes to Core generate (`isReservedName`) and of
the programs that fail a static fact that the passes and their theorems read:
- no parameter, global, local or handler binder has the prefix `old ` (`oldDeclared?`);
- every dispatch target has the constrained parameter types and the `throws` summary of the
  method it overrides (`dispatchMismatches`);
- no type a virtual call tests its receiver against is named like a constrained type
  (`constrainedTestTypes`);
- no composite and no constrained type is named `bool` (`boolTypes`);
- no body declares an input of its procedure (`redeclaredInputs`);
- no body declares a variable at two types, its unreached blocks included (`retypedVars`);
- every variable an `init` declares is declared in a block the entry reaches
  (`unreachedInits`);
- the blocks of a body have distinct labels (`duplicateLabels`);
- every virtual call has a receiver (`receiverlessCalls`);
- every target of a call is a global, a parameter or a variable an `init` of the caller
  declares (`undeclaredTargets`);
- every datatype has a value built from its constructors and `Null`
  (`UnorderedProgram.datatypesInhabited`).
The front ends name no variable, label or declaration with a reserved prefix; a source language
that allows such a name (Java allows `$` in identifiers) mangles it. -/
def reservedNamesPass : Pass := Pass.onUnordered "ReservedNames" fun p =>
  if let some n := (programNames p).find? isReservedName then
    .error s!"the program names '{n}': names starting with \
      '{(reservedPrefixes.find? (·.isPrefixOf n)).getD ""}' are reserved for the names that the \
      lowering to Core generates"
  else if let some n := oldDeclared? p then
    .error s!"the program declares the variable '{n}': names starting with 'old ' are reserved \
      for the entry values that the checks read"
  else if let (q, m) :: _ := dispatchMismatches p then
    .error s!"the override '{q}' of '{m}' differs from the method in the constrained types of \
      its parameters or in its 'throws' clause"
  else if let d :: _ := constrainedTestTypes p then
    .error s!"a virtual call tests its receiver against the type '{d}', which is also the name \
      of a constrained type"
  else if let n :: _ := boolTypes p then
    .error s!"the program declares a type named '{n}', the name of the Boolean type"
  else if let x :: _ := redeclaredInputs p then
    .error s!"a body declares its procedure's input '{x}'"
  else if let x :: _ := retypedVars p then
    .error s!"a body declares the variable '{x}' at two types"
  else if let x :: _ := unreachedInits p then
    .error s!"a body declares the variable '{x}' only in blocks its entry does not reach"
  else if let l :: _ := duplicateLabels p then
    .error s!"a body has two blocks labelled '{l}'"
  else if let m :: _ := receiverlessCalls p then
    .error s!"a virtual call of '{m}' has no receiver"
  else if let x :: _ := undeclaredTargets p then
    .error s!"a call writes the variable '{x}', which is no global, no parameter and no \
      variable the caller declares"
  else if let q :: _ := inoutUnwraps p then
    .error s!"the unwrap '{q}' has an input named like one of its outputs"
  else if let some d := (let inh := inhabitedDatatypes p
      p.datatypes.find? fun d => !inh.contains d.name) then
    .error s!"the datatype '{d.name}' has no value built from its constructors"
  else .ok p

end EarlyChecks

/-- How the route to Core represents objects and the heap, after `HeapExplicit` has made the heap
explicit over the heap API. -/
inductive HeapRoute where
  /-- Make the heap API concrete over one boxed global heap (`ConcretizeHeapApi.monoPass`). -/
  | monolithic
  /-- Make the heap API concrete over one typed map per field
  (`ConcretizeHeapApi.perFieldPass`). -/
  | perField
  /-- Keep the heap API abstract, and make objects and nullable references Core's references. -/
  | heapApi
  deriving Repr

/-- The passes every route to Core runs before choosing how to lower the heap. The first refuses
the reserved names and checks the static facts the later passes read (`reservedNamesPass`). The
checks of names and the type checker run before the first pass that changes the program
(`EntryReads`), so that every later pass receives a program whose operators carry their types;
the type checker also checks the blocks no run reaches, which `PruneUnreachable` drops.
`EntryReads` turns each time binder of a postcondition over a read of a variable at `entry`, and of
a loop invariant over a read at `entry` of an in-out parameter or a global, into the read of its
`old` name, which the route lowers (`LowerGlobals` reads `old g` of a global it does not pass out
as `g`); `LowerDispatch` refuses every other time binder in a contract, a loop invariant or a
command. A program that declares or uses a name of the heap API is refused
(`ExposeRef.refuseApiNames`). `LowerCompositesRef` names the tags as Core's heap API does
(`LowerCompositesRef.heapApiPass`), and the heap is made explicit over objects (`HeapExplicit`),
which also lowers each call of a state-reading function `f` to its Core function `f$heap`
(`HeapExplicit.lowerStateFuncs`), and replaces each read of an element by its read in `$heap`
(`HeapExplicit.LocExpr.lowerElems`); `LowerOld` then replaces each time binder by the names of the
time stamps it reads (`LowerOld.LocExpr.renameStamps`), and each snapshot by assignments of ghost
variables (`LowerOld.lowerSnapshots`). Every route runs these passes; each then drops the array
types (`HeapExplicit.dropArrayTypes`, `dropArrayTypesToRef`). -/
private def loweringFrontPasses : List Pass :=
  [reservedNamesPass, internalNamesPass, ExposeRef.apiNamesPass, copyNamesPass, boxNamesPass,
    constrainedTypesPass, quantRangesPass, groundAnnotsPass, checkerInputsPass, typeCheckPass,
    EntryReads.pass] ++
    sharedFrontPasses false ++ [LowerCompositesRef.heapApiPass, HeapExplicit.pass,
      HeapExplicit.heapInitFirst, LowerOld.pass, LowerOld.snapshotsPass]

/-- The redex `(λ ($h : Heap). g) h` of the range of a binder whose constraint reads the heap
(`Sem.heapAbs`), contracted: `g` with the heap `h`, which reads no bound variable. -/
def contractRange : Expr → Expr
  | e@(.app _ (.abs _ n (some (.tcons "Heap" [])) b) a) =>
    if n == "$h" then Lambda.LExpr.betaReduceWith (fun _ => a) b else e
  | e => e

/-- The constraints of the output of `HeapExplicit` with their reads of fields and elements made
explicit in `$heap` (`HeapExplicit.readExplicit`, `HeapExplicit.LocExpr.lowerElems`), and their
quantifiers whose guards read the heap guarded (`HeapExplicit.quantGuard`), as `HeapExplicit` makes
the expressions of the bodies explicit; and the ranges that read the heap contracted to the heap
they read (`contractRange`) in every expression. `HeapExplicit` keeps the constraints as the
relation reads them, a read of a field in a constraint being a read in the heap at the check; the
route to Core inserts the checks of the constraints in the bodies (`LowerCTE`), where `$heap` is
the heap at the check. -/
def constraintReadsPass : Pass := Pass.onUnordered "ConstraintReads" fun Γ =>
  let g : Expr → Expr := fun e => HeapExplicit.LocExpr.lowerElems Γ
    (LocExpr.lowerReads (HeapExplicit.readExplicit Γ) (HeapExplicit.quantGuard Γ) e)
  let Γ' : UnorderedProgram := { Γ with constrained := Γ.constrained.map fun c =>
    { c with constraint := g c.constraint } }
  let contract := LowerCTE.bottomUp contractRange
  let Γ'' := Γ'.mapExprs contract
  .ok { Γ'' with functions := Γ''.functions.map (mapFunctionExprs (viaLoc contract)) }

/-- On the route over the heap API, the tag of each new array named as the heap API's vocabulary
names it (`LowerCompositesRef.heapApiVocab`). `HeapExplicit` gives a new array of `e` the tag
`Sem.arrayTagName e`, and the vocabulary declares the tag of the final element type
(`LowerCompositesRef.heapApiElemTy`): the arrays of `NullableRef` take the tag of the arrays of
`Ref`, as `ExposeRef`'s type tests, which run after `LowerNullable`, name it. -/
def heapApiArrayTagsPass : Pass := Pass.onUnordered "HeapApiArrayTags" fun p =>
  let ren : Std.HashMap String String := (LowerComposites.arrayTypes p).foldl (fun m a =>
    match arrayElem? a with
    | some e =>
      let n' := Sem.arrayTagName (LowerCompositesRef.heapApiElemTy p e)
      if n' == Sem.arrayTagName e then m else m.insert (Sem.arrayTagName e) n'
    | none => m) {}
  if ren.isEmpty then .ok p else
  .ok (ConcretizeRef.mapProgramExprs (mapExpr fun
    | .op md n ty => ren[n.name]?.map fun n' => .op md ⟨n', n.metadata⟩ ty
    | _ => none) p)

/-- `HeapExplicit.dropArrayTypes` after `ExposeRef`, which gives objects the sort `Ref`: every
array type becomes `Ref`. `ExposeRef` lowers the type tests over the array types of the program
(`ExposeRef.arrayTagsBelow`), so the route over the heap API drops them after it. -/
def dropArrayTypesToRef : Pass := Pass.onUnordered "DropArrayTypes" fun Γ =>
  .ok ({ Γ with procedures := Γ.procedures.filter (·.name != HeapExplicit.arrayTypesName) }
    |>.mapMonoTys
    fun t => mapMonoTy (fun n => if n == LowerComposites.compositeTy then
      some LowerCompositesRef.apiRefTy else none) (HeapExplicit.arrayToRef t))

/-- `LowerGlobals` on the route over the heap API: an entry procedure takes the heap `$heap` as an
in-out parameter, as Core's heap API has no heap local. -/
def heapApiGlobalsPass : Pass :=
  Pass.onUnordered "LowerGlobals" (LowerGlobals.run · [HeapExplicit.heapVar])

/-- The constrained-type lowering of the route over the heap API, whose classes stay declared until
the translation to Core skips them: `LowerCTE.runSkippingClasses` on the constraints the relation
checks (`Sem.semConstrained`), so the constraint of each class gets the conjunct that its value is
allocated in `$heap`; type tests read the constraints without that conjunct (`LowerCTE.testDecl`),
as the relation does. -/
def lowerCTEKeepingClasses : Pass := Pass.onUnordered "LowerCTE" fun Γ =>
  LowerCTE.runSkippingClasses { Γ with constrained := Sem.semConstrained Γ }

/-- The constrained-type lowering of a route that makes the heap concrete in Cortex: the
constraint of each class and array type gets the conjunct that its value is allocated in `$heap`,
made concrete (`ConcretizeHeapApi.allocTerm`), as on the route over the heap API
(`lowerCTEKeepingClasses`); type tests read the constraints without it. -/
def lowerCTEConcrete (v : ConcretizeHeapApi.Variant) : Pass := Pass.onUnordered "LowerCTE"
  (LowerCTE.runWithAlloc (ConcretizeHeapApi.allocTerm v))

/-- The refusal of a program that is not typed (`Sem.ProgTyped`): a body that declares a name at
two types once erased, makes a call whose arguments or targets do not have the callee's types, or
throws a value that is not a reference. The pass returns its input otherwise. The phase theorems
of `InoutArgs` and `CopyAssignedInputs` read that their input is typed, so every route to Core runs
this check right before each of them. -/
def progTypedCheck : Pass where
  name := "ProgTyped"
  run p :=
    if Sem.ProgTyped p.ctx then .ok p else
    let Γ := p.ctx
    let pm := HeapExplicit.procMap Γ
    let bad := Γ.procedures.find? fun q => !(q.body.all (Sem.bodyTypedBy Γ (fun n => pm[n]?) q))
    let what := match bad with
      | some q => s!"procedure '{q.name}'"
      | none => "a procedure"
    .error s!"{what} is not typed: a name declared at two types, a call whose arguments or \
      targets do not have the callee's types, or a thrown value that is not a reference"

/-- The route-specific passes for references and the heap, through constrained-type lowering and
then the in-out arguments passed in place (`InoutArgs`), after the reads of the constraints are
made explicit (`constraintReadsPass`). On every route the classes stay declared, and the
translation to Core skips them. -/
private def heapRoutePasses : HeapRoute → List Pass
  | .monolithic => [constraintReadsPass, HeapExplicit.dropArrayTypes, ConcretizeHeapApi.monoPass,
      LowerGlobals.pass, lowerCTEConcrete .monolithic, progTypedCheck, InoutArgs.pass]
  | .perField => [constraintReadsPass, HeapExplicit.dropArrayTypes, ConcretizeHeapApi.perFieldPass,
      LowerGlobals.pass, lowerCTEConcrete .perField, progTypedCheck, InoutArgs.pass]
  | .heapApi => [constraintReadsPass, heapApiArrayTagsPass, LowerCompositesRef.nullablePass,
      ExposeRef.pass, dropArrayTypesToRef, heapApiGlobalsPass, lowerCTEKeepingClasses,
      progTypedCheck, InoutArgs.pass]

/-- The dynamic-value lowering needed after each heap route. Per-field maps store values at their
field types, so that route introduces no dynamic values to lower. -/
private def dynamicLoweringPasses : HeapRoute → List Pass
  | .perField => []
  | .monolithic | .heapApi => [LowerDynamic.pass]

/-- The passes all routes to Core run after their route-specific constrained-type lowering. Each
route checks that the program is typed before `CopyAssignedInputs` (`progTypedCheck`). -/
private def loweringBackPasses (route : HeapRoute) : List Pass :=
  dynamicLoweringPasses route ++
    [Ordering.pass, progTypedCheck, CopyAssignedInputs.pass, LowerOld.inputsPass]

/-- Lower a Cortex program to the form `ToCore` translates, choosing the pass list for the heap.
The public entry points may preprocess their input differently: `toCoreProgram` removes external
procedure bodies, while `toCoreProgramHeapApi` keeps them. -/
def routeLoweringPasses (route : HeapRoute) : List Pass :=
  loweringFrontPasses ++ heapRoutePasses route ++ loweringBackPasses route

/-- The default route to Core, with references and the monolithic heap concretized in Cortex. -/
def loweringPasses : List Pass := routeLoweringPasses .monolithic

/-- The route to Core over the abstract heap API. `Ref`, `Tag`, `Heap` and the rest of the heap API
stay abstract: an encoding of the heap API gives them a representation. -/
def heapApiLoweringPasses : List Pass := routeLoweringPasses .heapApi

/-- The passes of the route to Core: the cleanup, then the lowering passes. -/
def passes : List Pass := Cleanup.pass :: loweringPasses

def runPasses (ps : List Pass) (prog : Program) : Except String Program :=
  ps.foldlM (fun prog p => match p.run prog with
    | .ok prog' => .ok prog'
    | .error e => .error s!"{p.name}: {e}") prog

/-- `prog` with the body of each external procedure removed. A call to an external procedure
means its contract (`Procedure.external`); its body, where it has one, is for a consumer that
runs the program. Without the body the passes take the procedure as any other that has none:
one that may write the heap and every global. -/
private def withoutExternalBodies (prog : UnorderedProgram) : UnorderedProgram :=
  prog.mapProcedures fun p => if p.external then { p with body := none } else p

/-- Lower a Cortex program and translate it to Core, with each non-external procedure body emitted
as a Core CFG body and the heap lowered by `route` (`monolithic` by default). External procedures
are abstract in Core (`withoutExternalBodies`). On the route over the heap API, the Core program is
a client of Core's heap API, as the one of `toCoreProgramHeapApi` (`ToCore.programToCore` with
`heapApi`). With `cleanup := false` the cleanup passes are skipped, for comparing the results. -/
def toCoreProgram (prog : UnorderedProgram) (cleanup : Bool := true)
    (route : HeapRoute := .monolithic) : Except String Core.Program := do
  let ps := routeLoweringPasses route
  ToCore.programToCore
    (← runPasses (if cleanup then Cleanup.pass :: ps else ps) (.unordered (withoutExternalBodies prog)))
    (heapApi := route matches .heapApi)

/-- Lower a Cortex program over the heap API (`heapApiLoweringPasses`), after the cleanup, and
translate it to Core as a client of Core's heap API: the program declares none of the names the
API installs (`ToCore.programToCore` with `heapApi`). Unlike `toCoreProgram`, this entry point
keeps the body of an external procedure. The heap's meaning is chosen on the Core side: Core's
concrete heap (`heapApiVerifyOptions`), or the axiomatic one (`toCoreProgramHeapApiAxiomatic`). -/
def toCoreProgramHeapApi (prog : UnorderedProgram) : Except String Core.Program := do
  ToCore.programToCore (← runPasses (Cleanup.pass :: heapApiLoweringPasses) (.unordered prog))
    (heapApi := true)

/-- The options to verify the Core program of `toCoreProgramHeapApi` with: `opts` with Core's heap
API on (`heapApi`), which installs the concrete meaning of the heap; the extensional encoding of
`Map` (`useArrayTheory`), as the heap's tables are `Map`s and a write followed by a read of
another location needs it to be decided; and, when the solver is cvc5 (`Core.isCvc5`), cvc5's
model-based quantifier instantiation (`mbqi`): the heap's definitions quantify over references
(`Heap.grows`) and every goal after a call assumes them, so without it cvc5 answers `unknown` on
such a goal that has a counterexample. -/
def heapApiVerifyOptions (opts : Core.VerifyOptions) : Core.VerifyOptions :=
  let opts := { opts with heapApi := true, useArrayTheory := true }
  if Core.isCvc5 opts.solver then
    { opts with solverOptions := opts.solverOptions.push ("mbqi", "true") }
  else opts

/-- The axiomatic meaning of Core's heap API, a Core prelude for a client program verified with
Core's heap API off: the API's sorts and functions without bodies (`Core.Heap.publicApiDecls`),
`Heap.new` without a body with the postconditions of `HeapExplicit.heapNewEnsures`, and the axioms
`Heap.nullNotAllocated` (`Ref.null` is never allocated) and `Heap.growsKeepsAllocated` (a heap
that grows keeps the allocated references). -/
def heapApiAxiomaticPrelude : List Core.Decl :=
  let toRef : Lambda.LMonoTy → Lambda.LMonoTy := mapMonoTy fun n =>
    if n == LowerComposites.compositeTy then some LowerCompositesRef.apiRefTy else none
  let refC := fun e => ExposeRef.renameTagExpr (mapExprMonoTys toRef e)
  let refE := viaLoc refC
  let refPs := fun (ps : List (Core.Expression.Ident × Lambda.LTy)) =>
    ps.map fun (x, t) => (x, Lambda.mapLTyTys toRef t)
  let hn := HeapExplicit.heapNew
  let hn : Procedure := { hn with
    inputs := refPs hn.inputs
    outputs := refPs hn.outputs
    ensures := hn.ensures.map fun e => { e with cond := refC e.cond } }
  let heapNew : List Core.Decl :=
    match ToCore.procedureToCore {} hn with
    | .ok p => [.proc p .empty]
    | .error _ => []
  let m := Core.coreLoc
  let alloc := Sem.apiCall "Heap.allocated" [Sem.heapTy, Sem.refTy] .bool
    [.bvar m 0, Sem.nullRef]
  let trigger : Core.CoreExpr := .app m (.app m Core.addTriggerGroupOp
    (.app m (.app m Core.addTriggerOp alloc) Core.emptyTriggerGroupOp)) Core.emptyTriggersOp
  let nullNotAllocated : Core.CoreExpr := .quant m .all "h" (some Sem.heapTy) trigger (Sem.notT alloc)
  Core.Heap.publicApiDecls.filter (!·.getProc?.any Core.Heap.isHeapNew) ++
    [.ax { name := "Heap.nullNotAllocated", e := nullNotAllocated } .empty,
     .ax { name := "Heap.growsKeepsAllocated", e := refE HeapExplicit.growsKeepsAllocated }
       .empty] ++
    heapNew

/-- The Core program of `toCoreProgramHeapApi` over the axiomatic heap: the same program after
`heapApiAxiomaticPrelude`, to verify with `heapApiAxiomaticVerifyOptions`. -/
def toCoreProgramHeapApiAxiomatic (prog : UnorderedProgram) : Except String Core.Program := do
  let core ← toCoreProgramHeapApi prog
  pure { core with decls := heapApiAxiomaticPrelude ++ core.decls }

/-- The options to verify the Core program of `toCoreProgramHeapApiAxiomatic` with: `opts` with
Core's heap API off, and, when the solver is cvc5 (`Core.isCvc5`), cvc5's finite model finding
(`finite-model-find`). The prelude's axioms quantify over the uninterpreted sorts `Heap` and
`Ref`, and every goal of the program gets them, so without it cvc5 answers `unknown` on a goal
that has a counterexample, also one that does not mention the heap. With it, cvc5 looks for a
model whose uninterpreted sorts are finite, which is a model, so a goal with one fails with a
counterexample. Other solvers get `opts` unchanged; under z3 such a goal is `unknown`. -/
def heapApiAxiomaticVerifyOptions (opts : Core.VerifyOptions) : Core.VerifyOptions :=
  let opts := { opts with heapApi := false }
  if Core.isCvc5 opts.solver then
    { opts with solverOptions := opts.solverOptions.push ("finite-model-find", "true") }
  else opts

/-- Check the public heap client, install its concrete definitions, and return
the Core checker's annotated program. -/
def typeCheckHeapApi (prog : Core.Program) : Except String Core.Program := do
  let p ← (Core.Heap.Concrete.assembleForPipeline prog).mapError (·.message)
  (Core.typeCheck .quiet p).mapError toString

/-- A program over Core's heap API, printed with the API's functions known to the printer. -/
def formatHeapApi (prog : Core.Program) : Std.Format :=
  Strata.Core.formatProgram prog
    (extraFreeVars := (Core.Heap.publicApiFuncs.map (·.name.name)).toArray)

end

end Cortex
