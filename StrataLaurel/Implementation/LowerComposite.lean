/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

import StrataLaurel.Implementation.HeapParameterizationConstants
import Strata.Util.Tactics
public import StrataLaurel.Implementation.LaurelPass
public import StrataLaurel.Implementation.Resolution
import StrataLaurel.Implementation.LaurelTypes
import StrataLaurel.Implementation.MapStmtExpr

public section

namespace Strata.Laurel

open Strata

private def mkMd (e : StmtExpr) (source : FileRange) : StmtExprMd := ⟨e, source⟩

/-- Synthetic source location for compiler-generated type hierarchy nodes. -/
private def syntheticSource : FileRange :=
  { file := .file "StrataLaurel/Implementation/LowerComposite.lean", range := SourceRange.none }

abbrev LCM := Except String

private def isComposite (model : SemanticModel) (name : Identifier) : Bool :=
  match model.get name with
  | .compositeType _ => true
  | _ => false

def resolveQualifiedFieldName (model : SemanticModel) (fieldName : Identifier) : Option Identifier :=
  match model.get fieldName with
  | .field owner _ => some { text := owner.text ++ "." ++ fieldName.text, source := fieldName.source }
  | _ => none

private def refOf (e : StmtExprMd) : StmtExprMd :=
  mkMd (.Call none compositeRefAccessor [e] []) e.source

def lowerNew (name : Identifier) (source : FileRange) : StmtExprMd :=
  mkMd (.Call none compositeCtorName
    [mkMd (.Call none allocateProcName [] []) source,
     mkMd (.Call none (name.text ++ "_TypeTag") [] []) source] []) source

private def rewriteReferenceEquality (model : SemanticModel) (e : StmtExprMd) : StmtExprMd :=
  match e.val with
  | .Call none callee [a, b] tyArgs =>
    -- For `==` and `!=` on Composite types, compare refs instead. These are
    -- calls to the built-in `$eq`/`$neq` wrappers (see `Operation.procName`);
    -- neither is overloaded, so `UniqueOverloadNames` leaves the names alone
    -- and matching on the text is safe.
    --
    -- The guard is `isComposite`, not `!isValueTypeName`. `.UserDefined` covers three
    -- things, not two: composites (heap references, where `ref!` is right),
    -- datatype values (where it is wrong), and type *parameters* — the `Val` of
    -- `Result<Val, Err>`, which is the type reported for `Result..value!(…)` and
    -- is an ordinary value, often an `int`. A parameter is not a datatype either,
    -- so excluding only datatypes would wrap it in `Composite..ref!` and fail to
    -- unify `(arrow Composite int)` against `(arrow int _)`. Ref-compare genuine
    -- composites and let everything else compare structurally.
    if callee.text == Operation.Eq.procName || callee.text == Operation.Neq.procName then
      match (computeExprType model a).val with
      | .UserDefined name =>
        if isComposite model name then ⟨.Call none callee [refOf a, refOf b] tyArgs, e.source⟩
        else e
      | _ => e
    else e
  | _ => e

private def lowerCompositeNode (model : SemanticModel) (e : StmtExprMd) : LCM StmtExprMd := do
  let source := e.source
  match e.val with
  | .Var (.Field target fieldName) =>
    match resolveQualifiedFieldName model fieldName with
    | some q => return ⟨.Var (.Field (refOf target) q), source⟩
    | none => return e
  | .Assign targets value =>
    let targets' := targets.map fun t => match t.val with
      | .Field target fieldName =>
        match resolveQualifiedFieldName model fieldName with
        | some q => ⟨.Field (refOf target) q, t.source⟩
        | none => t
      | _ => t
    return ⟨.Assign targets' value, source⟩
  | .PureFieldUpdate target fieldName value =>
    match resolveQualifiedFieldName model fieldName with
    | some q => return ⟨.PureFieldUpdate target q value, source⟩
    | none => return e
  -- Type args are already stripped by MonomorphizeComposites (`new C<τ>` → `new C$…`),
  -- so lowering keys off the concrete name and the residual `_` is safely ignored.
  | .New name _ => return lowerNew name source
  | _ => return e

/--
Rewrite a type so that every reference to a composite type (a name in
`composites`) becomes the flattened `Composite` datatype. After this pass every
composite value is a `Composite`, so its *static* type must follow suit; otherwise
re-resolution sees a `Pixel`-typed value flowing into a `Composite`-typed slot
(`Composite..ref!`, `Composite..typeTag!`, a `downcast$C` helper, …).

Recursion into structural type formers is handled by the generic `HighType.mapType`,
so this only needs to patch the `UserDefined` leaf — a nested reference (the `C` in
`Box<C>`) is flattened rather than falling through a catch-all. -/
def compositeRefToComposite (composites : Std.HashSet String) (ty : HighTypeMd) : HighTypeMd :=
  { ty with val := ty.val.mapType fun t =>
      match t with
      | .UserDefined name =>
        if composites.contains name.text then .UserDefined compositeTypeName else t
      | _ => t }

partial def compositeRefToConstrained (composites : Std.HashSet String)
    (datatypes : Std.HashSet String) (ty : HighTypeMd) : HighTypeMd :=
  match ty.val with
  | .UserDefined _ => ty
  | .Applied base args =>
    match base.val with
    | .UserDefined n =>
      if datatypes.contains n.text then
        { ty with val := .Applied base (args.map (compositeRefToConstrained composites datatypes)) }
      else compositeRefToComposite composites ty
    | _ => compositeRefToComposite composites ty
  | _ => compositeRefToComposite composites ty

private def flattenCallTypeArgs (composites : Std.HashSet String) (e : StmtExprMd) : StmtExprMd :=
  match e.val with
  | .Call none callee args tyArgs@(_ :: _) =>
    ⟨.Call none callee args (tyArgs.map (compositeRefToComposite composites)), e.source⟩
  | _ => e

def compositeConstrainedType (model : SemanticModel) (composites : List CompositeType)
    (ct : CompositeType) : Except String ConstrainedType := do
  let valueName : Identifier := mkId "$c"
  let src := ct.name.source
  let descendants ← composites.filterM fun d => do
    (← computeAncestors model d.name).anyM fun anc => anc.name.sameId ct.name
  let tag := mkMd (.Call none "Composite..typeTag!" [mkMd (.Var (.Local valueName)) src] []) src
  let tagIs (d : CompositeType) : StmtExprMd :=
    mkMd (.Call none (mkId Operation.Eq.procName)
      [tag, mkMd (.Call none (mkId $ d.name.text ++ "_TypeTag") [] []) src] []) src
  let constraint :=
    match descendants.map tagIs with
    | [] => mkMd (.LiteralBool false) src
    | c :: cs => cs.foldl (fun acc x => mkMd (.Call none (mkId Operation.Or.procName) [acc, x] []) src) c
  let witness := mkMd (.Call none compositeCtorName
    [mkMd (.LiteralInt 0) src, mkMd (.Call none (ct.name.text ++ "_TypeTag") [] []) src] []) src
  return { name := ct.name, base := ⟨.UserDefined compositeTypeName, src⟩, valueName,
           constraint, witness, free := true }

def generatedNameCollisionHint : String :=
  "this name collides with one introduced by an internal lowering \
   pass; rename the identifier — a reserved internal type name (e.g. `Heap`, \
   `Field`, `TypeTag`, `Composite`) or a name containing `$` / the \
   `$aN$` instantiation-tag shape can clash with a synthetic name"

private def reservedCompositeNames : List String :=
  [compositeTypeName.text, "TypeTag", "Field", heapTypeName.text]

def reservedCompositeNameCollisions (program : LaurelProgram) : List Message :=
  program.types.filterMap fun td =>
    match td with
    | .Composite ct =>
      if reservedCompositeNames.contains ct.name.text then
        some (diagnosticFromSource ct.name.source
          s!"Duplicate definition '{ct.name.text}' is already defined in this scope ({generatedNameCollisionHint})")
      else none
    | _ => none

def heapFieldLocationOwner (ct : CompositeType) : String :=
  match ct.extending.find? isGenericFamilyParent >>= (highBaseName? ·.val) with
  | some family => (family.text.drop genericFamilyPrefix.length).toString
  | none => ct.name.text

def lowerComposite (model : SemanticModel) (program : LaurelProgram) :
    Except String LaurelProgram := do
  let program := { program with types := program.types.filter fun td =>
    match td with
    | .Composite ct => !isGenericFamilyName ct.name.text
    | _ => true }
  let compositeNames := program.types.filterMap fun td =>
    match td with
    | .Composite ct => some ct.name.text
    | _ => none
  let typeTagTy : HighTypeMd := ⟨.UserDefined "TypeTag", syntheticSource⟩
  let typeTagDatatype : TypeDefinition :=
    .Datatype { name := "TypeTag", typeArgs := [], constructors := compositeNames.map fun n => { name := (mkId $ n ++ "_TypeTag"), args := [] } }
  let compositeDatatype : TypeDefinition :=
    .Datatype { name := compositeTypeName, typeArgs := [], constructors := [
      { name := mkId compositeCtorName,
        args := [{ name := "ref", type := ⟨.TInt, syntheticSource⟩ },
                 { name := "typeTag", type := typeTagTy }] }] }
  let allocateProc : List Procedure :=
    if compositeNames.isEmpty then []
    else [{ name := mkId allocateProcName, typeArgs := [], inputs := [],
            outputs := [{ name := "r", type := ⟨.TInt, syntheticSource⟩ }],
            preconditions := [], decreases := none, body := .External }]
  -- `$tagOf(r)`, the tag of the object allocated at reference `r`: an uninterpreted function,
  -- and not a procedure, so that the record `new` makes in a procedure body and the tests that read
  -- it (in quantifiers, contracts and function bodies) all apply the same function.
  let refTagFun : List Procedure :=
    if compositeNames.isEmpty then []
    else [{ name := mkId refTagProcName, typeArgs := [],
            inputs := [{ name := "r", type := ⟨.TInt, syntheticSource⟩ }],
            outputs := [{ name := "t", type := typeTagTy }],
            preconditions := [], decreases := none, body := .Opaque [] none [] }]
  -- Program-wide, because the composite-flattening sweep at the end of this pass is too: a
  -- position this missed would keep its `.IsType` node while losing the annotation that node
  -- needs, which the re-resolution after the pass reports as a `strata-bug`.
  let withHelpers := { program with staticProcedures := program.staticProcedures ++ allocateProc,
                                    staticFunctions := program.staticFunctions ++ refTagFun }
  let withRefEq := mapLaurelProgramStmtExpr (rewriteReferenceEquality model) withHelpers
  let lowered ← mapLaurelProgramStmtExprM (lowerCompositeNode model) withRefEq
  let heapFields := lowered.types.flatMap fun td =>
    match td with
    | .Composite ct => ct.fields.map fun f =>
        { toField := { f with name := { text := ct.name.text ++ "." ++ f.name.text, source := f.name.source } }
          location := { text := heapFieldLocationOwner ct ++ "." ++ f.name.text, source := f.name.source } }
    | _ => []
  let composites := lowered.types.filterMap fun td =>
    match td with
    | .Composite ct => some ct
    | _ => none
  let remainingTypes ← lowered.types.mapM fun td =>
    match td with
    | .Composite ct => return .Constrained (← compositeConstrainedType model composites ct)
    | _ => return td
  let transformed : LaurelProgram :=
    { lowered with
      types := [typeTagDatatype, compositeDatatype] ++ remainingTypes,
      heapFields := lowered.heapFields ++ heapFields }
  -- Now that `New`/`IsType` have been lowered (they needed the original
  -- composite names), flatten every remaining composite reference type to the
  -- `Composite` datatype so the program re-resolves consistently. The
  -- program-wide `HighType` traversal lives in `MapStmtExpr` so that every
  -- type position is covered uniformly.
  let compositeSet : Std.HashSet String :=
    compositeNames.foldl (init := {}) (·.insert ·)
  let datatypeLookup (n : String) : Option DatatypeDefinition :=
    lowered.types.findSome? fun td => match td with
      | .Datatype dt => if dt.name.text == n then some dt else none
      | _ => none
  let datatypeSet : Std.HashSet String := lowered.types.foldl (init := {}) fun acc td =>
    match td with
    | .Datatype dt => if dt.constrainedArgsSupported datatypeLookup then acc.insert dt.name.text else acc
    | _ => acc
  let flat := compositeRefToComposite compositeSet
  let keep := compositeRefToConstrained compositeSet datatypeSet
  let keepProc (p : Procedure) : Procedure :=
    mapProcedureM (m := Id) (mapStmtExpr (flattenCallTypeArgs compositeSet))
      (mapProcedureHighTypesM (m := Id) keep p)
  pure { transformed with
    staticProcedures := transformed.staticProcedures.map keepProc
    staticFunctions := transformed.staticFunctions.map keepProc
    staticFields := transformed.staticFields.map (mapFieldHighTypesM (m := Id) keep)
    heapFields := transformed.heapFields.map fun hf => { hf with toField := mapFieldHighTypesM (m := Id) keep hf.toField }
    types := transformed.types.map fun td => match td with
      | .Constrained ct =>
        match mapTypeDefinitionHighTypesM (m := Id) flat td with
        | .Constrained ct' => .Constrained { ct' with base := keep ct.base }
        | td' => td'
      | td => mapTypeDefinitionHighTypesM (m := Id) flat td
    constants := transformed.constants.map (mapConstantHighTypesM (m := Id) flat) }

/-- A quantifier over an array type ranges over the allocated arrays, and the translation to Core
    has no type test of arrays to guard it with, so the quantifier is refused, at its binder. A
    quantifier over a class keeps its binder typed by the class: `ConstrainedTypeElim` guards its
    body with the type test of the class and `HeapParameterization` with the allocation of the
    bound object, so it ranges over the allocated objects of the class. -/
def arrayQuantifierRefusals (program : LaurelProgram) : List Message :=
  (mapLaurelProgramProceduresM (m := StateM (List Message)) (fun proc => do
    foldProcedureExprsM (fun e => match e.val with
      | .Quantifier _ { name, type := ⟨.TArray _, tySrc⟩ } _ _ =>
        modify (· ++ [diagnosticFromSource tySrc
          s!"the quantifier over '{name.text}' ranges over the allocated arrays, which the \
            translation to Core cannot express: it has no type test of arrays"
          MessageKind.notYetImplemented])
      | _ => pure ()) proc
    pure proc) program |>.run []).2

/-- A quantifier over an instantiation at a witness of an uncalled generic procedure
    (`exists(o: Box<A>) => P` in `p<A>`) is refused, at its binder. The witness stands for every
    type `A`, so the objects of `Box<A>` may be those of any instantiation, and the tag `new`
    records says nothing of them: the guard by the recorded tag would drop objects a `forall`
    must cover, and the guard by the range alone would let `exists` pick an object of another
    class. -/
def witnessQuantifierRefusals (program : LaurelProgram) : List Message :=
  (mapLaurelProgramProceduresM (m := StateM (List Message)) (fun proc => do
    foldProcedureExprsM (fun e => match e.val with
      | .Quantifier _ { name, type := ⟨.UserDefined n, tySrc⟩ } _ _ =>
        if isWitnessName n.text && !n.text.startsWith "$Witness$" then
          modify (· ++ [diagnosticFromSource tySrc
            s!"the quantifier over '{name.text}' ranges over the objects of a generic type at \
              the type parameters of an uncalled generic procedure, which may be those of any \
              instantiation"
            MessageKind.notYetImplemented])
        else pure ()
      | _ => pure ()) proc
    pure proc) program |>.run []).2

public def lowerCompositePass : LaurelPass := .onUnordered {
  name := "LowerComposite"
  needsResolves := true
  creates := [
      NodeKind.StmtExpr.Call,
      NodeKind.Procedure.inputs.cons,
      NodeKind.Procedure.preconditions.cons,
      NodeKind.Pseudo.typeTag,
      NodeKind.LaurelProgram.heapFields.cons,
      NodeKind.TypeDefinition.Constrained
    ]
  unsupported := [
      NodeKind.CompositeType.typeArgs.cons,
      NodeKind.CompositeType.instanceProcedures.cons,
      NodeKind.LaurelProgram.staticFunctions.cons
    ]
  removes := [
      NodeKind.StmtExpr.New,
      NodeKind.TypeDefinition.Composite
    ]
  documentation := "Lowers composite types to the flat `Composite` datatype: every composite field becomes a heap field with a qualified name, accessed on the `int` reference of a `Composite`; allocation becomes `MkComposite($allocate(), C_TypeTag())`; each composite type becomes a free constrained type over `Composite` whose constraint is its tag being one of its descendants'; and reference equality compares the references."
  }
  fun _ p m =>
    match reservedCompositeNameCollisions p ++ arrayQuantifierRefusals p ++ witnessQuantifierRefusals p with
    | [] =>
      match lowerComposite m p with
      | .ok p' => (p', [], {})
      | .error e => (p, [Message.fromString e .strataBug], {})
    | collisions => (p, collisions, {})

end Strata.Laurel

end -- public section
