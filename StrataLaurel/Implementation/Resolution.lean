/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import StrataLaurel.Implementation.LaurelAST
public import StrataLaurel.Implementation.MapStmtExpr
public import StrataLaurel.Implementation.CoreWithLaurelTypes
public import StrataLaurel.Implementation.Grammar.AbstractToConcreteTreeTranslator
import Strata.Util.Tactics
public import StrataLaurel.Implementation.SemanticModel
public import StrataLaurel.Implementation.LaurelTypes
import StrataLaurel.Implementation.Grammar.AbstractToConcreteTreeTranslator
import StrataLaurel.Implementation.HeapAnalysis
import StrataLaurel.Implementation.GlobalVarAnalysis
import StrataLaurel.Implementation.MapStmtExpr
import StrataLaurel.Implementation.PushOldInward
import StrataLaurel.Implementation.StackShape
import StrataLaurel.Implementation.LabelledJumps

/-!
# Name Resolution Pass

Turns a freshly parsed Laurel `LaurelProgram` (where every `Identifier` has
`uniqueId := none`) into a program where every definition has a fresh numeric
ID and every reference points to the ID of the definition it names. The pass
also synthesizes a `HighType` for every `StmtExpr` and emits diagnostics for
unresolved names, duplicate definitions, kind mismatches (e.g. using a
constant where a type is expected), and type mismatches.

The entry point is `resolve`. It returns a `ResolutionResult` containing the
resolved program, a `SemanticModel` (the `refToDef` map and ID counters), and
the accumulated diagnostics.

## Design

The resolution pass operates in two phases.

### Phase 1: ID Assignment and Reference Resolution

Walks the AST under `ResolveM`, a state monad over `ResolveState`. Phase 1:
- assigns fresh unique IDs to all definition nodes via `defineNameCheckDup`,
- resolves references by looking up names in the current lexical scope via
  `resolveRef` (and `resolveFieldRef` for fields, which looks the field up in
  the field scope of the target's synthesized type),
- opens fresh nested scopes via `withScope` for blocks, quantifiers,
  procedure bodies, and constrained-type constraint/witness expressions,
- synthesizes a `HighType` for every `StmtExpr` and checks it (via
  `Check.resolveStmtExpr` for fresh subexpressions, or `checkSubtype` when a type is
  already in hand) on assignments, call arguments, condition positions,
  functional bodies, and constant initializers.

Before any bodies are walked, `preRegisterTopLevel` registers every top-level
name (types and their constructors / testers / destructors / instance
procedures / fields, constants, static procedures) into scope with a
placeholder `ResolvedNode`. The placeholders are overwritten with real nodes
as each definition is fully resolved. This is what allows declaration order to
not matter inside a Laurel program.

When a reference fails to resolve, or a `UserDefined` type reference resolves
to the wrong kind, Phase 1 records the name as `ResolvedNode.unresolved` (or
the type as `HighType.Unknown`) and continues. Both are treated as wildcards
by the type checker, so subsequent uses do not produce cascading errors.

After this phase, every definition and reference node has its `uniqueId`
field filled in.

### Phase 2: Build refToDef Map

Walks the *resolved* AST (where all definitions already have their UUIDs)
and builds a map from each definition's ID to its `ResolvedNode`. Because
this happens after Phase 1, the `ResolvedNode` values in the map contain the
fully resolved sub-trees (e.g. a procedure's parameters already have their
IDs).

### Scopes

Three forms of scope are maintained on `ResolveState`:
- `scope` — the current lexical scope, mapping name → `(uniqueId, ResolvedNode)`,
  restored by `withScope` on exit. Inserts go through `ResolveState.bindScope`, which
  logs the entry each insert shadows in `scopeUndo`, and `withScope` undoes the log of
  its own level. Saving the whole map instead would share it, and the first insert
  of every nested scope would copy it.
- `currentScopeNames` — names defined at the current nesting level only, used
  by `defineNameCheckDup` to detect duplicates.
- `typeScopes` — per-composite-type scopes mapping field names to scope
  entries, inherited ones included. Built by `preRegisterTopLevel` before any
  body is resolved, so that field references resolve whatever the declaration
  order.
- `instanceTypeName` — when resolving inside an instance procedure, the
  owning composite type's name.

### Definition nodes (introduce a name into scope)
- `Variable.Declare` — local variable declaration (in `Assign` targets or `Var`)
- `StmtExpr.Quantifier` — quantifier-bound variable
- `Parameter` — procedure parameter
- `Procedure` — procedure definition
- `Field` — field on a composite type
- `CompositeType` / `ConstrainedType` / `DatatypeDefinition` — type definitions
- `DatatypeConstructor` — datatype constructor
- `Constant` — named constant

### Reference nodes (use a name)
- `StmtExpr.Var (.Local ...)` — variable reference
- `StmtExpr.Call` — procedure call: static with no receiver, an instance method call with one
- `StmtExpr.Var (.Field ...)` — field access
- `StmtExpr.New` — object creation (references a type)
- `StmtExpr.Goto` — jump to the start or past the end of a labelled block
- `HighType.UserDefined` — type reference

Each of these nodes carries a `uniqueId : Option Nat` field (defaulting to
`none`). Phase 1 fills in unique values; Phase 2 then builds a map from
reference IDs to `ResolvedNode` values describing the definition each
reference resolves to.
-/

namespace Strata.Laurel

public section


/-! ## ResolvedNode — the target of a resolved reference -/

/-- The output of the resolution pass. -/
public structure ResolutionResult where
  /-- The program with unique IDs on all definition and reference nodes. -/
  program : LaurelProgram
  /-- Map from reference node ID to the definition it resolves to. -/
  model : SemanticModel
  /-- Diagnostics collected during resolution (e.g. unresolved references). -/
  errors : Array Message := #[]

/-! ## Phase 1: ID assignment and reference resolution -/

/-- A scope entry stores the definition-site ID and the ResolvedNode for type lookups. -/
abbrev ScopeEntry := Nat × ResolvedNode

/-- Scope maps a name to its definition-site ID and optional ResolvedNode. -/
abbrev Scope := Std.HashMap String ScopeEntry

/-- Per-composite-type scope mapping field names to their scope entries. -/
abbrev TypeScopes := Std.HashMap String Scope

/-- A call whose type parameters were open when it finished, each with its inference variable
    (`deferCannotInfer`). -/
structure PendingCannotInfer where
  callee : String
  openParams : List (String × String)
  hasExpected : Bool
  source : FileRange

/-- State threaded through the resolution pass. -/
structure ResolveState where
  /-- Next fresh ID to allocate. -/
  nextId : Nat := 1
  /-- Current lexical scope (name → definition ID). Insert only through
      `ResolveState.bindScope`, so that `withScope` can undo the insert. -/
  scope : Scope := {}
  /-- The inserts into `scope` at the current `withScope` level, most recent first,
      each with the entry it shadowed (`none` if the name was unbound). -/
  scopeUndo : List (String × Option ScopeEntry) := []
  /-- Map from definition uniqueId to its ResolvedNode. Populated alongside
      `scope` whenever a definition is registered. Unlike `scope`, this map is
      *not* saved/restored by `withScope` — uniqueIds are global. Used by
      `getVarType` to look up types for references whose `text` doesn't match
      a scope key (notably fields, which are scoped under qualified keys). -/
  idToNode : Std.HashMap Nat ResolvedNode := {}
  /-- Names defined at the current scope level (for duplicate detection). -/
  currentScopeNames : Std.HashSet String := {}
  /-- Per-composite-type field scopes (type name → field name → scope entry). -/
  typeScopes : TypeScopes := {}
  /-- Labels of enclosing labeled blocks, used by `Check.goto` to validate
      that an `exit l` targets an in-scope label. Maintained as a separate
      namespace (not part of `scope`) because labels are referenced by raw
      string, not by `uniqueId`. -/
  labelScope : Std.HashSet String := {}
  /-- Diagnostics collected during resolution. -/
  errors : Array Message := #[]
  /-- When resolving inside an instance procedure, the owning composite type name. -/
  instanceTypeName : Option String := none
  /-- The declared output types of the enclosing procedure body, in
      declaration order. `none` means we are not currently resolving
      inside any procedure body (e.g. while resolving a constant
      initializer); in that case `Return` cannot occur and is not
      type-checked. Bound by `resolveProcedure` /
      `resolveInstanceProcedure` on entry, restored on exit, and read
      only by `Check.return` to type-check the optional payload of
      `return e`. -/
  answerType : Option (List HighTypeMd) := none
  /-- The declared type of the enclosing coroutine's first `resumes` binding —
      the value a bare `yield` evaluates to when the coroutine is resumed.
      `none` outside a coroutine body or when no `resumes` is declared. Bound by
      `resolveProcedure` on entry, restored on exit, read only by `Synth.yield`. -/
  resumeType : Option HighTypeMd := none
  /-- Type-relation tables (alias/constrained unfolding + composite extending
      chains) used by the subtyping/consistency checks. Built once from
      `program.types` at the start of `resolve`. -/
  typeLattice : TypeLattice := {}
  usesStack : Bool := false
  /-- Whether the implicit casts a coercion needs are inserted. A program that touches the stack
      is checked with them but left as it is, markers included: the resolution after
      `EliminateStack` inserts them, once every stack value is a local a cast can wrap. -/
  realizeCasts : Bool := true
  stackTypes : List HighTypeMd := []
  stackWindow : Option (List HighTypeMd) := none
  exitStacks : List (String × List HighTypeMd × List (List Nat)) := []
  /-- How many blocks of the procedure body being resolved carry each label: a
      jump to a block that does not enclose it names it by a label unique here. -/
  procLabels : Std.HashMap String Nat := {}
  /-- The labels of the current procedure body that a non-enclosing jump targets. -/
  jumpTargets : Std.HashSet String := {}
  /-- Locals declared with neither a type nor an initializer and not yet assigned,
      by id, with the declaration's source: the first assignment gives the type. -/
  untypedDecls : Std.HashMap Nat (FileRange × String) := {}
  /-- The types such locals took at their first assignment, by id. -/
  inferredDecls : Std.HashMap Nat HighTypeMd := {}
  /-- The stacks carried by non-enclosing jumps to a block's start not yet reached. -/
  entryStacks : List (String × List HighTypeMd × List (List Nat)) := []
  /-- The stack typed at a jump target that has been passed, keyed by the label and
      whether it is the block's start, against which a later jump is checked. -/
  labelStacks : List ((String × Bool) × List HighTypeMd) := []
  /-- Whether the statement before the one being resolved ends abruptly, so a jump
      target there is not reached by falling through. -/
  prevAbrupt : Bool := false
  /-- The labels of the current procedure body whose end some `exit` reaches. -/
  exitedLabels : Std.HashSet String := {}
  /-- How many inference variables (`?T.n`) have been created, for fresh names. -/
  inferVarCount : Nat := 0
  /-- The solution of each solved inference variable, by name. -/
  inferSolutions : Std.HashMap String HighTypeMd := {}
  /-- For each unsolved inference variable, the solved ones whose solution mentions it, so that
      solving it rewrites only those (`recordInferSolutions`). -/
  inferMentions : Std.HashMap String (List String) := {}
  /-- The calls whose type arguments were still open when they finished, latest first. -/
  pendingCannotInfer : List PendingCannotInfer := []
  stackOrigins : List (List Nat) := []
  windowOrigins : Option (List (List Nat)) := none
  pushCount : Nat := 0
  pushJoins : Std.HashMap Nat HighTypeMd := {}
  pushHints : Std.HashMap Nat HighTypeMd := {}
  /-- Whether a type argument that cannot be inferred is reported with how to annotate the call:
      not for the calls OVERRIDE-TYPES synthesizes, which nobody wrote. -/
  inferHint : Bool := true
  /-- Whether `registerTypeScope` found, and reported, an inheritance cycle. -/
  inheritanceCycle : Bool := false
  /-- Overload table for static procedures: each name maps to the list of
      registered overloads as `(uniqueId, procedure)` pairs, in declaration
      order. A name with more than one entry is overloaded. The flat `scope`
      map only retains the *last* overload per name, so this table is what
      `defIdForProcedure` uses to recover each overload's own id and what
      `Synth.staticCall` uses to select the overload matching a call's
      argument types. Populated by `preRegisterStaticProcedure`. -/
  overloads : Std.HashMap String (List (Nat × Procedure)) := {}
  /-- UniqueIds of static procedures rejected as conflicting duplicates. -/
  conflictingOverloads : Std.HashSet Nat := {}
  /-- While resolving a `catch` clause's guard: the uniqueId of that clause's
      binding. `Synth.isType` reads it to accept a guard testing the caught
      exception against an unrelated type (always false); `none` everywhere else. -/
  catchGuardBinding : Option Nat := none

abbrev ResolveM := StateM ResolveState

/-- Insert `entry` under `name` into `scope`, logging the entry it shadows in `scopeUndo`. -/
@[inline] private def ResolveState.bindScope (s : ResolveState) (name : String)
    (entry : ScopeEntry) : ResolveState :=
  let old := s.scope.get? name
  { s with scope := s.scope.insert name entry, scopeUndo := (name, old) :: s.scopeUndo }

/-- Undo the inserts logged in `scopeUndo` and replace the log with `outer`. -/
private def ResolveState.undoScope (s : ResolveState)
    (outer : List (String × Option ScopeEntry)) : ResolveState :=
  let undo := s.scopeUndo
  let scope := s.scope
  -- Clear the field first so that `scope` is the only reference to the map.
  let s := { s with scope := {}, scopeUndo := outer }
  let scope := undo.foldl (init := scope) fun sc (name, old) =>
    match old with
    | some e => sc.insert name e
    | none => sc.erase name
  { s with scope }

/-- Allocate a fresh unique ID. -/
private def freshId : ResolveM Nat := do
  let s ← get
  let id := s.nextId
  set { s with nextId := id + 1 }
  return id

/-- Insert a definition into the current scope, allocating a fresh unique ID when
    the identifier doesn't already carry one. Does NOT check for duplicates — use
    `defineNameCheckDup` for the checked variant. -/
private def defineName (iden : Identifier) (node : ResolvedNode) (overrideResolutionName: Option String := none) : ResolveM Identifier := do
  let resolutionName := overrideResolutionName.getD iden.text
  -- A value binding (local/parameter/quantifier var) may not shadow a name RESERVED by the
  -- frontend's coercion machinery (see `TypeLattice.reservedNames`): the realizer synthesizes
  -- calls to those names by bare identifier and assumes they resolve to their prelude
  -- declarations, so a shadowing binding would silently break coercion insertion (the
  -- synthesized call would re-resolve to the local on a later pass). Reject at the binding
  -- site with a user diagnostic, like a keyword. Only value bindings are gated; the reserved
  -- names' own top-level declarations (static procedures / datatype constructors+destructors)
  -- are exempt so the prelude can define them.
  let isValueBinding := match node with
    | .var .. | .parameter .. | .quantifierVar .. => true
    | _ => false
  if isValueBinding && ((← get).typeLattice.reservedNames.contains resolutionName) then
    let diag := diagnosticFromSource iden.source
      s!"'{resolutionName}' is a reserved name and cannot be used as a local variable, parameter, or bound variable"
    modify fun s => { s with errors := s.errors.push diag }
  let (name', uniqueId) ← match iden.uniqueId with
    | some uid => pure (iden, uid)
    | none =>
      let id ← freshId
      pure ({ iden with uniqueId := some (id) }, id)
  modify (·.bindScope resolutionName (uniqueId, node))
  modify fun s => { s with
    idToNode := s.idToNode.insert uniqueId node,
    currentScopeNames := s.currentScopeNames.insert resolutionName }
  return name'

/-- Like `defineName`, but reports a diagnostic if the name already exists in the current scope.
    Inserts an `.unresolved` node so subsequent references still resolve without cascading errors. -/
def defineNameCheckDup (iden : Identifier) (node : ResolvedNode) (overrideResolutionName: Option String := none) : ResolveM Identifier := do
  let resolutionName := overrideResolutionName.getD iden.text
  if (← get).currentScopeNames.contains resolutionName then
    let diag := diagnosticFromSource iden.source s!"Duplicate definition '{resolutionName}' is already defined in this scope"
    modify fun s => { s with errors := s.errors.push diag }
    defineName iden (.unresolved iden.source) overrideResolutionName
  else
    defineName iden node overrideResolutionName


private def calleeEntry (name : Identifier) : ResolveM (Option ScopeEntry) := do
  let s ← get
  let callable : ResolvedNode → Bool := fun node =>
    #[ResolvedNodeKind.staticProcedure, .datatypeConstructor, .datatypeDestructor].contains node.kind
  match s.scope.get? name.text with
  | some (defId, node) =>
    if callable node then return some (defId, node)
    let shadowing := #[ResolvedNodeKind.var, .parameter, .quantifierVar].contains node.kind
    if let some uid := name.uniqueId then
      if shadowing then
        if let some recorded := s.idToNode.get? uid then
          if callable recorded then return some (uid, recorded)
    return some (defId, node)
  | none => return none

/-- Resolve a reference: look up the name in scope and assign the definition's ID.
    Returns the identifier with its ID filled in.
    When `expected` is provided, emits a diagnostic if the resolved node's kind is not
    in the list of expected kinds. -/
def resolveRef (name : Identifier) (source : FileRange := name.source)
    (expected : Array ResolvedNodeKind := #[]) : ResolveM Identifier := do
  match ← calleeEntry name with
  | some (defId, node) =>
    let name' := { name with uniqueId := some defId }
    if expected.size > 0 && node.kind != .unresolved && !expected.contains node.kind then
      let expectedStr := ", ".intercalate (expected.toList.map ResolvedNodeKind.name)
      let diag := diagnosticFromSource source
        s!"'{name}' resolves to {node.kind.name}, but expected {expectedStr}"
      modify fun s => { s with errors := s.errors.push diag }
    return name'
  | none =>
    -- Name not in scope: report it. Language frontends that reference unmodeled external
    -- names (e.g. the Python pipeline's imported/stdlib names) inject bodiless declarations
    -- for them so they resolve through the normal declaration path, rather than pre-registering
    -- them in the resolver.
    let diag := diagnosticFromSource source s!"Resolution failed: '{name}' is not defined"
    modify fun s => { s with errors := s.errors.push diag }
    return { name with uniqueId := none }

/-- Scope key for a name nested inside a container (composite, datatype),
    used to disambiguate members in the flat global scope. -/
private def containerScopedName (containerName memberName : Identifier) : Identifier :=
  mkId s!"{containerName.text}${memberName.text}"

/-- Declared type of `fieldName` in the scope of composite type `typeName`; `none` if
    unknown. Shared by `targetTypeName` and `incrDecrTargetType`. -/
private def fieldTypeInScope (typeName : String) (fieldName : Identifier) : ResolveM (Option HighType) := do
  let s ← get
  match s.typeScopes.get? typeName with
  | some typeScope =>
    match typeScope.get? fieldName.text with
    | some (_, node) => pure (some node.getType.val)
    | none => pure none
  | none => pure none

private def compositeCastsFrom (ctx : TypeLattice) (ty : HighTypeMd) :
    List (String × List HighTypeMd × HighTypeMd) :=
  (ctx.implicitCastsFrom ty).filter fun (_, _, out) =>
    match highBaseName? (ctx.unfold out).val with
    | some n => ctx.parentExprMap.contains n.text
    | none => false

private def castReceiverName? (ctx : TypeLattice) (t : HighType) : Option String :=
  (compositeCastsFrom ctx { val := t, source := .unknown }).head?.bind fun (_, _, out) =>
    (highBaseName? (ctx.unfold out).val).map (·.text)

private def receiverTypeName? (ctx : TypeLattice) (t : HighType) : Option String :=
  let base := match t with
    | .UserDefined typRef => some typRef.text
    | .Applied b _ => match b.val with
      | .UserDefined typRef => some typRef.text
      | _ => none
    | _ => none
  match base with
  | some n => if ctx.parentExprMap.contains n then some n else (castReceiverName? ctx t).orElse fun _ => some n
  | none => none

/-- UserDefined type name of a resolved target: a local directly, or a chained field
    access (`a#b#c`) by recursing on the inner target then `fieldTypeInScope`.
    Self-recursive on `.Var (.Field inner _)`; the `decreasing_by` proof below holds
    only because `inner` is a strict subterm of `target`, so recurse only on subterms. -/
private def targetTypeName (target : StmtExprMd) : ResolveM (Option String) := do
  let s ← get
  match _h : target.val with
  | .Var (.Local ref) =>
    match s.scope.get? ref.text with
    | some (_, node) =>
      -- Peel `Box<int>` to its base: field names don't depend on type args, so a
      -- generic instantiation resolves fields against the generic composite `Box`'s
      -- scope. Needed here because field resolution runs at the initial resolve, before
      -- monomorphization turns this into a plain `.UserDefined Box$int`.
      pure (receiverTypeName? s.typeLattice node.getType.val)
    | none => pure none
  | .Var (.Stack (some ty)) => pure (receiverTypeName? s.typeLattice ty.val)
  | .Call none callee [arg] _ =>
    if s.typeLattice.implicitCasts.any (·.name == callee.text) then targetTypeName arg else pure none
  | .Var (.Field inner fieldName) => do
    let innerIsRef := match inner.val with
      | .Call none callee [_] _ => callee.text == compositeRefAccessor
      | _ => false
    if innerIsRef then
      if let some (_, .field owner fld) := s.scope.get? fieldName.text then
        if owner.text == heapFieldOwner then
          return match fld.type.val with
            | .UserDefined typRef => some typRef.text
            | _ => none
    match (← targetTypeName inner) with
    | none => pure none
    | some innerTy =>
      match (← fieldTypeInScope innerTy fieldName) with
      | some (.UserDefined typRef) => pure (some typRef.text)
      | some t => pure ((receiverTypeName? s.typeLattice t).orElse fun _ => castReceiverName? s.typeLattice t)
      | _ => pure none
  | .AsType _ castTy =>
    -- A cast `(e as T)` fixes the static type to `T` for a following field
    -- access, e.g. `(e as IndexError)#index`. This lets a `catch` binding or a `throwsOn` case
    -- binding (typed at the least common ancestor of the thrown types) be
    -- narrowed to a more specific subtype before dereferencing its fields.
    match castTy.val with
    | .UserDefined typRef => pure (some typRef.text)
    | _ => pure none
  | _ => pure none
  termination_by sizeOf target
  decreasing_by
    all_goals have hlt := AstNode.sizeOf_val_lt target
    · have heq : sizeOf target.val = sizeOf (StmtExpr.Call none callee [arg] _) := congrArg sizeOf _h
      simp at heq
      omega
    · have heq : sizeOf target.val = sizeOf (StmtExpr.Var (Variable.Field inner fieldName)) := congrArg sizeOf _h
      simp at heq
      omega

/-- The name and kind of the procedure or type `target` names, if it names one. Such a name is
    `.Unknown` by itself (`ResolvedNode.getType`), never because of an earlier error. -/
private def nonValueName? (target : StmtExprMd) :
    ResolveM (Option (String × ResolvedNodeKind)) := do
  let .Var (.Local ref) := target.val | pure none
  let some (_, node) := (← get).scope.get? ref.text | pure none
  pure <| if node.kind matches .staticProcedure | .instanceProcedure | .compositeType
      | .constrainedType | .datatypeDefinition | .typeAlias | .coroutineType | .opaqueType
    then some (ref.text, node.kind) else none

/-- Resolve a field reference in the field scope of its holder's type.

    `holderTy` is the concrete type of the receiver, as synthesized by
    `Synth.resolveStmtExpr` at the call site. Its base composite name, after `unfold`
    (which substitutes an alias's arguments) and `highBaseName?`, keys the field-scope
    lookup. This is what makes a CHAINED access through a generic composite field
    resolve — e.g. `p#b#az` where `p : Pair<int,Z>` and field `b : B` (a type
    variable): the receiver `p#b` synthesizes to the concrete `Z` (via
    `concretizeFieldType`), so `#az` finds `Z`'s field. -/
def resolveFieldRef (fieldName : Identifier)
    (source : FileRange) (holderTy : HighTypeMd) : ResolveM Identifier := do
  match ((← get).typeLattice.unfold holderTy).val with
  | .TInt =>
    if let some (defId, .field owner _) := (← get).scope.get? fieldName.text then
      if owner.text == heapFieldOwner then
        return { fieldName with uniqueId := some defId }
  -- A type variable's name keys no composite, even one that shares it.
  | .TVar _ => pure ()
  | holder =>
    if let some baseName := highBaseName? holder then
      if let some (defId, _) := (← get).typeScopes.get? baseName.text >>= (·.get? fieldName.text) then
        return { fieldName with uniqueId := some defId }
  -- The field name (an attribute, not a variable) did not resolve in the holder's type scope.
  -- A missing field is a real bug (typo'd attribute), so fall through to `resolveRef` and
  -- preserve the "Resolution failed: 'field' is not defined" diagnostic.
  -- `resolveRef` also binds a variable of the field's name.
  resolveRef fieldName source


/-- `ty` with every inference variable solved so far replaced by its solution. One substitution
    is enough: no solution mentions a solved variable (see `recordInferSolutions`). -/
private def zonkType (ty : HighTypeMd) : ResolveM HighTypeMd := do
  pure (substTypeVars (← get).inferSolutions ty)

/-- `e` with every inference variable solved so far replaced in each of its type slots. -/
private def zonkExpr (e : StmtExprMd) : ResolveM StmtExprMd := do
  let sols := (← get).inferSolutions
  if sols.isEmpty then return e
  pure (mapStmtExprHighTypes (substTypeVars sols) e)

/-- Record `?n := τ` solutions, skipping one already solved or whose solution mentions it, and
    ignoring bindings of anything but an inference variable. Solutions are kept substituted into
    each other, so none mentions a solved variable. -/
private def recordInferSolutions (bindings : Std.HashMap String HighType) (source : FileRange)
    : ResolveM Unit := do
  for (n, t) in bindings.toList do
    let sols := (← get).inferSolutions
    if isInferVarName n && !sols.contains n then
      let t' := substTypeVars sols { val := t, source }
      unless mentionsTVarNamed n t'.val do
        let one : Std.HashMap String HighTypeMd := ({} : Std.HashMap String HighTypeMd).insert n t'
        -- Only the solutions that mention `n` are rewritten, so a chain of calls records in
        -- linear time; they and `n` now mention what `t'` mentions.
        modify fun s =>
          let users := s.inferMentions.getD n []
          let sols' := users.foldl (fun m k => match m.get? k with
            | some u => m.insert k (substTypeVars one u)
            | none => m) s.inferSolutions
          let vars := (((tvarIdents t'.val).filter isInferVar).map (·.text)).eraseDups
          let mentions := vars.foldl (fun m v => m.insert v (n :: users ++ m.getD v []))
            (s.inferMentions.erase n)
          { s with inferSolutions := sols'.insert n t', inferMentions := mentions }

/-- Run `action` in a nested lexical scope: on exit, undo the inserts it made into `scope`
    (`ResolveState.undoScope`) and restore `currentScopeNames`. -/
def withScope (action : ResolveM α) : ResolveM α := do
  let savedNames := (← get).currentScopeNames
  let savedUndo := (← get).scopeUndo
  modify fun s => { s with currentScopeNames := {}, scopeUndo := [] }
  let result ← action
  modify fun s => { s.undoScope savedUndo with currentScopeNames := savedNames }
  return result

/-- Run `action` with `label` (if any) added to `labelScope`, restoring the
    previous label scope on exit. Used by `Check.block` so that `Check.goto`
    can validate that `exit l` targets an enclosing labeled block. -/
def withLabel (label : Option String) (action : ResolveM α) : ResolveM α := do
  let savedLabels := (← get).labelScope
  if let some l := label then
    modify fun s => { s with labelScope := s.labelScope.insert l }
  let result ← action
  modify fun s => { s with labelScope := savedLabels }
  return result

/-! ## AST traversal (Phase 1) -/

/-- Report each pending call's type parameters that are still unsolved. -/
private def dischargeInferObligations : ResolveM Unit := do
  let st ← get
  for pending in st.pendingCannotInfer.reverse do
    let still := pending.openParams.filter fun (_, n) => !st.inferSolutions.contains n
    unless still.isEmpty do
      let names := String.intercalate ", " (still.map (fun (p, _) => s!"'{p}'"))
      let what := if still.length == 1 then "type argument" else "type arguments"
      let hint :=
        if pending.hasExpected then
          "the expected type does not determine it either; annotate with a concrete instantiation"
        else
          "annotate the variable or output it is assigned to with a concrete type"
      let msg := s!"cannot infer {what} {names} of '{pending.callee}'"
      let diag := diagnosticFromSource pending.source
        (if st.inferHint then s!"{msg}: {hint}" else msg)
      modify fun s => { s with errors := s.errors.push diag }

/-- Run `act` as a ROOT of inference: a statement, a procedure, an initializer, or a constrained
    type's constraint or witness. Nothing outside it can solve the inference variables it creates
    (a statement is resolved at `void`, and a local keeps the type it was given), so what it leaves
    open is reported here and its solutions do not outlive it. A nested root starts afresh. -/
def withInferScope (act : ResolveM α) : ResolveM α := do
  let outer ← get
  modify fun s => { s with pendingCannotInfer := [], inferSolutions := {}, inferMentions := {} }
  let result ← act
  dischargeInferObligations
  modify fun s =>
    { s with pendingCannotInfer := outer.pendingCannotInfer,
             inferSolutions := outer.inferSolutions, inferMentions := outer.inferMentions }
  return result

/-- Type-argument arity error when `numDeclared ≠ numProvided`; shared by `resolveHighType`'s
    `.Applied` arm and `Synth.new` for identical wording. -/
private def checkTypeArgArity (source : FileRange) (name : String)
    (numDeclared numProvided : Nat) : ResolveM Unit := do
  unless numDeclared == numProvided do
    modify fun st => { st with errors := st.errors.push (diagnosticFromSource source
      s!"'{name}' expects {numDeclared} type argument(s) but {numProvided} were provided") }

/-- Reject a constrained (subset) type used as a generic datatype *type argument*
    (e.g. `Option<int32>`), in *any* position — a variable / parameter / return
    type or a datatype constructor field type. Such a type is currently
    over-approximated away: the constrained type is reduced to its base and its
    refinement predicate is not enforced on the datatype's contents. Rather than
    silently accept a value outside the subset, we reject it at resolution time
    until subset types are properly supported under polymorphism.

    A type parameter of the enclosing datatype resolves to a `.typeParameter` (a
    type variable), not a `.constrainedType`, so it is naturally not flagged — no
    name-list bookkeeping is needed, and a parameter that shadows a constrained
    type is handled by ordinary scoping. Only the direct argument is inspected;
    nesting (e.g. `Box<Option<int32>>`) is covered by the caller recursing into
    each argument. -/
private def checkTypeArgNotConstrained (arg : HighTypeMd) : ResolveM Unit := do
  match _h : arg.val with
  | .UserDefined name =>
    match (← get).scope.get? name.text with
    | some (_, node) =>
      if node.kind == .constrainedType then
        modify fun s => { s with errors := s.errors.push (diagnosticFromSource arg.source
          s!"constrained (subset) type '{name.text}' is not yet supported as a generic datatype type argument") }
    | none => pure ()
  -- Recurse through compound types: a constrained type carried *inside* a type
  -- argument (`Option<TotalMap int int32>`) reaches the same refinement-dropping
  -- outcome this check exists to prevent — `resolveBaseType` over-approximates it
  -- and `ConstrainedTypeElim` never sees an enforcement point for it — so the
  -- whole argument has to be inspected, not just its head.
  | .TSet et => checkTypeArgNotConstrained et
  | .TMap kt vt => do
    checkTypeArgNotConstrained kt
    checkTypeArgNotConstrained vt
  | .Applied base args => do
    checkTypeArgNotConstrained base
    args.attach.forM fun ⟨a, _⟩ => checkTypeArgNotConstrained a
  | .Intersection tys => tys.attach.forM fun ⟨t, _⟩ => checkTypeArgNotConstrained t
  | _ => pure ()
  termination_by sizeOf arg
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt arg; rw [_h] at hsz)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

private def datatypeLookup : ResolveM (String → Option DatatypeDefinition) := do
  let scope := (← get).scope
  pure fun n => match scope.get? n with
    | some (_, .datatypeDefinition d) => some d
    | _ => none

private partial def checkCtorFieldTypeArgsNotConstrained (ty : HighTypeMd) : ResolveM Unit := do
  match ty.val with
  | .Applied base args =>
    let permitted ← match base.val with
      | .UserDefined name =>
        match (← get).scope.get? name.text with
        | some (_, .datatypeDefinition dt) => pure (dt.constrainedArgsSupported (← datatypeLookup))
        | _ => pure false
      | _ => pure false
    if permitted then args.forM checkTypeArgNotConstrained
  | .TSet et => checkCtorFieldTypeArgsNotConstrained et
  | .TMap kt vt => do
    checkCtorFieldTypeArgsNotConstrained kt
    checkCtorFieldTypeArgsNotConstrained vt
  | _ => pure ()

/-- Whether `ty` mentions one of `typeParams` anywhere, not just at its head.

    Used to decide whether a datatype constructor's declared field type is a
    *polymorphic slot*. A field typed exactly `T` is the obvious case, but a
    container over a parameter (`TotalMap int T`, `Set T`, `Option<T>`) is equally
    polymorphic: the parameter is erased, so checking an argument against the
    declared type would compare a concrete instantiation (`TotalMap int int`) with the
    phantom parameter and fail at every construction site.

    Each name is tested raw *and* unfolded: `unfold` is keyed on type-name text
    through the global constrained/alias map, so a global `constrained T` would
    rewrite a same-named parameter to its base and hide the slot.

    A parameter is spelled `.UserDefined` on a freshly parsed tree and `.TVar` on a
    re-resolved one, so both count: missing the second types a constructor argument
    or a destructor's result at the declared `T` on re-resolution (`MkBx(42)` as `T`,
    not `int`). -/
private def mentionsTypeParam (ctx : TypeLattice) (typeParams : List String)
    (ty : HighTypeMd) : Bool :=
  match _h : ty.val with
  | .UserDefined name =>
    typeParams.contains name.text ||
      (match (ctx.unfold ty).val with
       | .UserDefined u => typeParams.contains u.text
       | _ => false)
  | .TVar name => typeParams.contains name.text
  | .TSet et => mentionsTypeParam ctx typeParams et
  | .TArray et => mentionsTypeParam ctx typeParams et
  | .TMap kt vt =>
    mentionsTypeParam ctx typeParams kt || mentionsTypeParam ctx typeParams vt
  | .Applied base args =>
    mentionsTypeParam ctx typeParams base ||
      args.attach.any (fun ⟨a, _⟩ => mentionsTypeParam ctx typeParams a)
  | .Intersection tys => tys.attach.any (fun ⟨t, _⟩ => mentionsTypeParam ctx typeParams t)
  | _ => false
  termination_by sizeOf ty
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt ty; rw [_h] at hsz)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

private def valueTypeArity? (scope : Scope) (name : String) : Option (String × Nat) :=
  (scope.get? name).bind fun (_, node) => node.valueTypeArity?

private def isValueTypeName (scope : Scope) (name : Identifier) : Bool :=
  (valueTypeArity? scope name.text).isSome

/-- The declared type-parameter *names* of `name` when it resolves to a datatype
    definition; `[]` otherwise. Used to tell an erased (polymorphic) slot from a
    concrete one. -/
private def datatypeTypeParamNames (name : String) : ResolveM (List String) := do
  match (← get).scope.get? name with
  | some (_, .datatypeDefinition dt) => pure (dt.typeArgs.map (·.text))
  | _ => pure []

/-- Reject a bare (unapplied) reference to a *generic* value type in a user type
    position (e.g. `var w: Option` where `Option<T>` is declared, or `Set` for
    `opaque Set<T>`). Left unapplied its type arguments would be inferred by first
    use elsewhere in the program — order-dependent and surprising — so we require the
    arguments to be written explicitly (`Option<int>`). A non-generic value type,
    composite, alias, or constrained type is unaffected. (The erased
    constructor-result-type reference, e.g. `Nothing() : Option`, is produced
    internally via `getCallInfo` and never reaches here.)

    Reports `true` when it rejected the reference, so the caller can collapse the type
    to `Unknown` instead of letting a type it just refused go on to be used. -/
private def checkBareGenericValueType (name : Identifier) (source : FileRange) :
    ResolveM Bool := do
  match valueTypeArity? (← get).scope name.text with
  | some (noun, n) =>
    if n == 0 then return false
    modify fun s => { s with errors := s.errors.push (diagnosticFromSource source
      s!"generic {noun} '{name.text}' must be applied to {n} type argument(s)") }
    return true
  | none => return false

/-- Validate the base of a generic type application `base<args>`, keyed off what
    `base` resolves to:
    - a type *parameter* cannot be applied to arguments (`T<int>`);
    - a value type (datatype or `opaque`) must be applied at its declared arity —
      a non-generic one applied to arguments (`Plain<int>`) or an arity mismatch
      (`Option<int, string>`) is rejected here rather than deferred to Core;
    - a composite, constrained (subset), or alias type is not generic, so
      applying it to arguments (`C<int>`) is rejected here too — otherwise it
      reaches Core / `translateType` and surfaces as an internal-error
      `strata-bug` instead of a clean *type 'X' is not generic* diagnostic.
    An unresolved base is left alone (`resolveRef` already reported it). -/
private def checkTypeApplication (base : Identifier) (numArgs : Nat) (source : FileRange) : ResolveM Unit := do
  -- A datatype and an `opaque` type are both arity-fixed, so they get one check rather than
  -- letting a wrong-arity `declare-sort` or datatype application reach Core.
  if let some (noun, n) := valueTypeArity? (← get).scope base.text then
    if n != numArgs then
      let msg := if n == 0 then
          s!"type '{base.text}' is not generic and cannot be applied to type arguments"
        else
          s!"generic {noun} '{base.text}' expects {n} type argument(s) but {numArgs} were provided"
      modify fun s => { s with errors := s.errors.push (diagnosticFromSource source msg) }
    return
  match (← get).scope.get? base.text with
  | some (_, .typeParameter _) =>
    modify fun s => { s with errors := s.errors.push (diagnosticFromSource source
      s!"type parameter '{base.text}' cannot be applied to type arguments") }
  | some (_, .constrainedType _) =>
    -- A constrained type is never generic: applying it to type arguments is
    -- rejected here so the user gets a clean diagnostic rather than a downstream
    -- Core `strata-bug` (the `appliedType` grammar op accepts any identifier).
    modify fun s => { s with errors := s.errors.push (diagnosticFromSource source
      s!"type '{base.text}' is not generic and cannot be applied to type arguments") }
  | some (_, .compositeType _) | some (_, .typeAlias _) =>
    -- Generic composites (`Box<T>`) and generic aliases (`MyPair<A,B>`) ARE
    -- applicable (#1394). Arity is checked by the `.Applied` arm of
    -- `resolveHighType` against `parentExprMap`/`unfoldMap`; a genuinely
    -- non-generic composite/alias applied to args reaches Core as a dangling
    -- ref → fail-loud StrataBug (never a wrong-accept), so nothing to reject here.
    pure ()
  | _ => pure ()

/-- Resolve a `.UserDefined` type reference to `.UserDefined ref'` (resolved) or
    `.Unknown` (on failure / wrong kind — the diagnostic was already emitted by
    `resolveRef`). Collapsing a dangling reference to `Unknown` keeps later uses
    from being type-checked against a phantom type. Shared by the bare
    `.UserDefined` arm and an `.Applied` base; the bare-generic-reference
    rejection is applied only by the former (an `.Applied` base is not bare). -/
private def resolveTypeRef (ref : Identifier) (source : FileRange) : ResolveM HighType := do
  let ref' ← resolveRef ref source
    (expected := #[.compositeType, .constrainedType, .datatypeDefinition, .typeAlias, .opaqueType,
      .typeParameter, .coroutineType])
  let s ← get
  let kindOk : Bool := match s.scope.get? ref.text with
    | some (_, node) => node.kind == .unresolved ||
        (#[ResolvedNodeKind.compositeType, .constrainedType, .datatypeDefinition, .typeAlias,
          .opaqueType, .typeParameter, .coroutineType].contains node.kind)
    | none => false  -- name not defined: resolveRef already reported it
  if kindOk then pure (HighType.UserDefined ref') else pure HighType.Unknown

def resolveHighType (ty : HighTypeMd) : ResolveM HighTypeMd := do
  match ty with
  | AstNode.mk val _ =>
  let val' ← match val with
  | .UserDefined ref =>
    -- A bare name in type position may be (a) an in-scope type PARAMETER, (b) a
    -- concrete type, or (c) undefined / the wrong kind. Read its scope kind and branch:
    --   (a) `.typeParameter` → reclassify to `HighType.TVar` (#1394 polymorphism
    --       substrate).
    --   (b) composite/datatype/alias/constrained/coroutine, or still-`.unresolved` → keep
    --       `UserDefined` (real subtype checking applies downstream — #1121). A bare
    --       reference to a GENERIC value type is additionally rejected
    --       (`checkBareGenericValueType`): its type arguments must be explicit, and a
    --       rejected reference joins case (c) rather than staying `UserDefined`.
    --   (c) anything else (a value name used as a type, etc.) → collapse to
    --       `Unknown` so later uses aren't type-checked against a phantom type;
    --       the "is not defined"/"wrong kind" diagnostic was already emitted by
    --       `resolveRef` (#1121's cascade-prevention).
    let nodeKind? := ((← get).scope.get? ref.text).map (·.2.kind)
    if nodeKind? == some ResolvedNodeKind.typeParameter then
      let ref' ← resolveRef ref ty.source (expected := #[ResolvedNodeKind.typeParameter])
      pure (HighType.TVar ref')
    else
      let ref' ← resolveRef ref ty.source
        (expected := #[.compositeType, .constrainedType, .datatypeDefinition, .typeAlias,
          .opaqueType, .coroutineType])
      -- A rejected bare generic reference collapses to `Unknown` like any other refused name;
      -- keeping it would let every later use report against a type already refused, burying the
      -- one diagnostic that says what to fix.
      let bareGenericRejected ← checkBareGenericValueType ref ty.source
      let kindOk : Bool := !bareGenericRejected && match nodeKind? with
        | some k => k == .unresolved ||
            (#[ResolvedNodeKind.compositeType, .constrainedType, .datatypeDefinition,
              .typeAlias, .opaqueType, .coroutineType].contains k)
        | none => false  -- name not defined: resolveRef already reported it
      if kindOk then pure (HighType.UserDefined ref')
      else pure HighType.Unknown
  | .TVar ref =>
    -- A type-parameter reference that arrives ALREADY tvarized, which the `.UserDefined`
    -- branch above never sees. Two producers: a front end, whose Laurel AST names a type
    -- variable as `HighType.TVar` directly because it knows the binder from its own type
    -- system; and a pass that copies a tvarized signature type into a new annotation
    -- (`ContractPass` types a polymorphic callee's argument temp from the argument).
    -- Neither can supply a `uniqueId` — those are resolution-internal — so the reference
    -- arrives bare and nothing else would stamp it: the arm below passes `.TVar` through
    -- untouched.
    --
    -- Stamping it here is what makes the binder-identity scope test (`tvarInScope`) see a
    -- front end's type variable as in scope at all. Without it every generic call in a
    -- front-end generic body has its type argument reported as un-inferable, and since a
    -- pass-created annotation is only re-resolved after that pass, the report arrives as an
    -- internal error blaming the compiler.
    --
    -- Only a MISSING id is filled in. An id already present identifies its binder, and
    -- overwriting it with whatever the enclosing scope spells the same way would restore
    -- the text-matching this scope test replaced.
    if ref.uniqueId.isSome then pure (.TVar ref)
    else
      match ((← get).scope.get? ref.text) with
      | some (defId, .typeParameter _) => pure (.TVar { ref with uniqueId := some defId })
      -- Not an in-scope type parameter: leave it alone and stay silent. `resolveRef` would
      -- report "'T' is not defined", and a tvarized signature read out of its owner's scope
      -- is not an error — the reference is simply not this scope's to resolve.
      | _ => pure (.TVar ref)
  | .TSet et =>
    let et' ← resolveHighType et
    pure (.TSet et')
  | .TArray et =>
    let et' ← resolveHighType et
    pure (.TArray et')
  | .TMap kt vt =>
    let kt' ← resolveHighType kt
    let vt' ← resolveHighType vt
    pure (.TMap kt' vt')
  | .Applied base args =>
    -- Resolve the base as an *applied* (not bare) type reference and validate the
    -- type-argument arity here in Laurel rather than deferring to Core. `base` is
    -- a `.UserDefined` name by grammar; resolving it via `resolveTypeRef` skips
    -- the bare-generic rejection (which applies only to unapplied references).
    let base' ← match base.val with
      | .UserDefined name =>
        checkTypeApplication name args.length base.source
        pure { val := (← resolveTypeRef name base.source), source := base.source }
      | _ => resolveHighType base
    let args' ← args.mapM resolveHighType
    -- Reject constrained (subset) types used as type arguments (upstream guard).
    let constrainedArgsAllowed ← match base.val with
      | .UserDefined name =>
        match (← get).scope.get? name.text with
        | some (_, .datatypeDefinition dt) => pure (dt.constrainedArgsSupported (← datatypeLookup))
        | _ => pure false
      | _ => pure false
    if constrainedArgsAllowed then
      args'.forM fun a => match a.val with
        | .UserDefined _ | .Applied _ _ => pure ()
        | _ => checkTypeArgNotConstrained a
    else
      args'.forM checkTypeArgNotConstrained
    -- Type-argument arity check for a generic ALIAS (`unfoldMap`) or generic
    -- COMPOSITE (`parentExprMap`) — #1394 adds both, which upstream's
    -- `checkTypeApplication` (called on the base above) does not cover (it only
    -- arity-checks generic datatypes). Generic DATATYPES are handled there; a
    -- wrong-arity datatype use is caught by that path. This lives HERE
    -- (`.Applied`), not `.UserDefined`, because the base recurses through
    -- `resolveHighType`, reaching `.UserDefined` as a bare zero-arg name — a
    -- zero-args check there would reject `Box<int>` itself. A bare generic used
    -- as a COMPLETE type (`var m: MyPair`) reaches Core as a dangling ref →
    -- StrataBug — fail-loud, never a wrong-accept.
    (do
      let s ← get
      if let some name := highBaseName? base'.val then
        -- Skip constrained-type bases: `checkTypeApplication` already rejected
        -- them ("not generic") above, so arity-checking them here would emit a
        -- SECOND diagnostic for the same error (unstable ordering). Only generic
        -- aliases and composites — which `checkTypeApplication` lets through —
        -- need the arity check.
        let isConstrained := match s.scope.get? name.text with
          | some (_, .constrainedType _) => true
          | _ => false
        unless isConstrained do
          let ctx := s.typeLattice
          let declParams? := (ctx.unfoldMap.get? name.text).map (·.1)
            |>.orElse (fun _ => (ctx.parentExprMap.get? name.text).map (·.1))
          if let some declParams := declParams? then
            checkTypeArgArity ty.source name.text declParams.length args'.length)
    pure (.Applied base' args')
  | .Intersection tys =>
    let tys' ← tys.mapM resolveHighType
    pure (.Intersection tys')
  | .MultiValuedExpr tys =>
    let tys' ← tys.mapM resolveHighType
    pure (.MultiValuedExpr tys')
  | other => pure other
  return { val := val', source := ty.source }

/-- Format a type for use in diagnostics. -/
private def formatType (ty : HighTypeMd) : String :=
  -- An inference variable `?T.3` is shown as the type parameter it stands for.
  let shown : Std.HashMap String HighTypeMd := (tvarIdents ty.val).foldl (fun m r =>
    if isInferVar r then
      m.insert r.text { val := .TVar { r with text := inferVarParam r.text }, source := ty.source }
    else m) {}
  let ty := substTypeVars shown ty
  match ty.val with
  | .MultiValuedExpr tys =>
    let parts := tys.map (fun t => toString (formatHighTypeVal t.val))
    "(" ++ ", ".intercalate parts ++ ")"
  | other => toString (formatHighTypeVal other)

/-- Emit a type mismatch diagnostic. With a `construct`, the message is
    "'<construct.constrName>' <problem>, got '<actual>'"; without,
    "<problem>, got '<actual>'". When `actual` is `Unknown` the trailing
    `got '…'` is dropped — "we couldn't synthesize a type" is the
    statement, not "the type we got was Unknown". -/
private def typeMismatch (source : FileRange) (construct : Option StmtExpr)
    (problem : String) (actual : HighTypeMd) : ResolveM Unit := do
  let constructor := match construct with
    | some c => s!"'{c.constrName}' "
    | none   => ""
  let suffix := match actual.val with
    | .Unknown => ""
    | _        => s!", got '{formatType actual}'"
  let diag := diagnosticFromSource source s!"{constructor}{problem}{suffix}"
  modify fun s => { s with errors := s.errors.push diag }

/-- Collapse a proc-output type `(T, Error, ...)` to its value type `T` by dropping trailing
    `Error` outputs. The maybe-thrown exception is carried as an output but is not a value the
    caller binds, so single-output use sites compare against `T`, not the tuple. Shared by the
    resolver's subtyping checks and the imperative-expression lifter. -/
def stripTrailingErrors (actual : HighTypeMd) : HighTypeMd :=
  match actual.val with
  | .MultiValuedExpr (first :: rest) =>
    if rest.all (fun o => match o.val with | .UserDefined id => id.text == "Error" | _ => false)
    then first else actual
  | _ => actual

/-- `void` and `()` (unit) are mutually compatible — they both denote "no value." -/
private def isVoidLikeHT (t : HighType) : Bool := match t with
  | .TVoid | .MultiValuedExpr [] => true
  | .UserDefined id => id.text == "()"
  | _ => false

/-- Type-level subtype check: emits the standard "expected/got" diagnostic when
    `actual` is not a consistent subtype of `expected`. Used at sites where the
    actual type is already in hand (assignment, call args, body vs declared
    output) — equivalent to `Check.resolveStmtExpr e expected` but without re-synthesizing. -/
private def checkSubtype (source : FileRange) (expected : HighTypeMd) (actual : HighTypeMd) : ResolveM Unit := do
  let ctx := (← get).typeLattice
  let actual' := stripTrailingErrors actual
  -- Strip trailing `Error` from BOTH sides: an `.err`-grade body has actual type
  -- `(T, Error)` and an `.err`-grade declared output has expected type `(T, Error)`.
  -- Stripping only `actual` left `T` vs `(T, Error)` → a spurious mismatch whose
  -- diagnostic misleadingly printed identical tuples ("expected '(bool, Error)', got
  -- '(bool, Error)'"). Symmetric stripping compares the value types `T` vs `T`.
  let expected' := stripTrailingErrors expected
  let compatible :=
    (isVoidLikeHT actual'.val && isVoidLikeHT expected'.val) ||
    isConsistentSubtype ctx actual' expected'
  unless compatible do
    typeMismatch source none s!"expected '{formatType expected}'" actual

/-- PROOF-RELEVANT `[⇐] Sub`: check `actual ≤ expected` AND, on success, REALIZE the
    coercion witness onto the rewritten term `e` (returning the coerced term). This
    is `checkSubtype` plus term-rewriting; use it wherever the resolver holds the
    expression and rebuilds the AST (subsumption fallback, assignment RHS, …).

    The witness is the abstract `coerce` verdict; the concrete coercion is inserted
    by the frontend-supplied `ctx.realizeCoercion` (identity for native Laurel, so
    this is a no-op there). The decision and the realized coercion share the single
    `coerce` judgment, so they cannot disagree. On failure, emits the same diagnostic
    as `checkSubtype` and returns `e` unchanged. Void-like compatibility (statement
    position) inserts no coercion. -/
-- Stamp `uniqueId`s onto the static `Call` callees of a realizer-synthesized coercion
-- term, using ids already registered in `scope`. Only fills a callee whose `uniqueId`
-- is `none` and whose scope entry is a callable target (static procedure or datatype
-- constructor/destructor) — the kinds the realizer's bridge calls resolve to. A scope
-- miss, or a hit of any other kind (a user local/parameter/quantifier-var that happens
-- to share a bridge name), is left untouched (no diagnostic), so a genuinely-unresolved
-- synthesized name still fails loud in `heapParameterizationPass`. This mirrors the kind
-- gate `resolveRef` applies to user-written references. Recurses into arguments. Pure
-- (does not touch resolver state or push errors).
private partial def stampSynthesizedCallIds (scope : Scope) (e : StmtExprMd) : StmtExprMd :=
  match e.val with
  | .Call none callee args tyArgs =>
    let callee' :=
      match callee.uniqueId with
      | some _ => callee
      | none => match scope.get? callee.text with
        | some (uid, node) =>
          if #[ResolvedNodeKind.staticProcedure, .datatypeConstructor, .datatypeDestructor].contains node.kind
          then { callee with uniqueId := some uid }
          else callee
        | none => callee
    let args' := args.map (stampSynthesizedCallIds scope)
    { e with val := .Call none callee' args' tyArgs }
  | _ => e

private def reportAmbiguousCast (source : FileRange) (sub : HighTypeMd) (sup? : Option HighTypeMd)
    (names : List String) : ResolveM Unit := do
  let quoted := names.map fun n => s!"'{n}'"
  let verb := if names.length > 2 then "all apply" else "both apply"
  let target := match sup? with
    | some sup => s!" to '{formatType sup}'"
    | none => ""
  let diag := diagnosticFromSource source
    s!"ambiguous implicit conversion from '{formatType sub}'{target}: {String.intercalate " and " quoted} {verb}"
  modify fun s => { s with errors := s.errors.push diag }

private def implicitCastCall (proc : String) (tyArgs : List HighTypeMd) (e : StmtExprMd) :
    ResolveM StmtExprMd := do
  let s ← get
  if !s.realizeCasts then return e
  let callee : Identifier := match (s.overloads.getD proc []).find? (·.2.isImplicit) with
    | some (uid, _) => { text := proc, uniqueId := some uid }
    | none => { text := proc }
  pure (stampSynthesizedCallIds s.scope { val := .Call none callee [e] tyArgs, source := e.source })

private def receiverCasts (ctx : TypeLattice) (ty : HighTypeMd) :
    List (String × List HighTypeMd × HighTypeMd) :=
  let named := match highBaseName? (ctx.unfold ty).val with
    | some n => ctx.parentExprMap.contains n.text
    | none => false
  if named then [] else compositeCastsFrom ctx ty

/-- The type a receiver has once `castReceiver` has cast it, for a reader of an expression that is
    not rewritten (while the casts are deferred) or not yet cast. -/
private def castReceiverType (ctx : TypeLattice) (ty : HighTypeMd) : HighTypeMd :=
  match receiverCasts ctx ty with
  | [(_, _, out)] => out
  | _ => ty

private def castReceiver (resolved : StmtExprMd × HighTypeMd) :
    ResolveM (StmtExprMd × HighTypeMd) := do
  let (e, ty) := resolved
  let ctx := (← get).typeLattice
  match receiverCasts ctx ty with
  | [(proc, tyArgs, out)] => pure (← implicitCastCall proc tyArgs e, out)
  | [] => pure resolved
  | candidates =>
    reportAmbiguousCast e.source ty none (candidates.map (·.1))
    pure resolved

private partial def isPlainRead : StmtExpr → Bool
  | .Var (.Local _) => true
  | .Var (.Field recv _) => isPlainRead recv.val
  | _ => false

private def guardedCastIsType (target : StmtExprMd) (targetTy ty : HighTypeMd) :
    ResolveM (Option StmtExprMd) := do
  let ctx := (← get).typeLattice
  let native := { ctx with implicitCasts := [] }
  if native.mayBeBoth targetTy ty || !isPlainRead target.val then return none
  let found := (ctx.implicitCastsFrom targetTy).findSome? fun (proc, tyArgs, out) => do
    let c ← ctx.implicitCasts.find? (·.name == proc)
    let uid ← c.inputId
    guard (!c.preconditions.isEmpty && native.mayBeBoth out ty)
    pure (c, uid, tyArgs)
  match found with
  | none => pure none
  | some (c, uid, tyArgs) =>
    if !(← get).realizeCasts then return some { val := .IsType target ty, source := target.source }
    let cast ← implicitCastCall c.name tyArgs target
    let pres := c.preconditions.map (mapStmtExpr fun n => match n.val with
      | .Var (.Local id) => if id.uniqueId == some uid then target else n
      | _ => n)
    let andThen (a b : StmtExprMd) : StmtExprMd :=
      { val := .Call none { text := Operation.AndThen.procName } [a, b] [], source := a.source }
    pure (some (pres.foldr andThen { val := .IsType cast ty, source := target.source }))

/-- `checkSubtype`, then the implicit cast that makes `actual` fit `expected` (if one does) around
    `e`. Unlike `coerceTo` it realizes no other coercion, which the sites that use it have never
    realized. -/
private def castToExpected (source : FileRange) (expected : HighTypeMd) (actual : HighTypeMd)
    (e : StmtExprMd) : ResolveM StmtExprMd := do
  checkSubtype source expected actual
  match coerce (← get).typeLattice (stripTrailingErrors actual) (stripTrailingErrors expected) with
  | some (.implicitCast proc tyArgs) => implicitCastCall proc tyArgs e
  | _ => pure e

private def coerceTo (source : FileRange) (expected : HighTypeMd) (actual : HighTypeMd)
    (e : StmtExprMd) : ResolveM StmtExprMd := do
  let ctx := (← get).typeLattice
  let actual' := stripTrailingErrors actual
  let expected' := stripTrailingErrors expected
  if isVoidLikeHT actual'.val && isVoidLikeHT expected'.val then
    pure e
  else match coerce ctx actual' expected' with
    | some (.implicitCast proc tyArgs) => implicitCastCall proc tyArgs e
    | some verdict =>
      match ctx.realizeCoercion with
      | some realize =>
        -- The realizer synthesizes box/unbox bridge calls (e.g. `from_int`,
        -- `Any..as_Dict!`, `Any_sets!`) with `uniqueId = none`. Stamp each such call's
        -- callee with the uniqueId already registered in scope (they are declared prelude
        -- procedures / `Any` datatype constructors+accessors), so downstream passes —
        -- notably `heapParameterizationPass` — see resolved names and need no name-list
        -- allowlist. A scope miss leaves `uniqueId = none` untouched (no diagnostic pushed):
        -- a genuinely-unresolved synthesized name then fails loud in the heap pass, as intended.
        let s ← get
        pure (stampSynthesizedCallIds s.scope (realize verdict e))
      | none => pure e
    | none =>
      match ctx.ambiguousImplicitCast? actual' expected' with
      | some names => reportAmbiguousCast source actual (some expected) names
      | none => typeMismatch source none s!"expected '{formatType expected}'" actual
      pure e

/-- Test whether a type is in the set of numeric primitives
    (`TInt` / `TReal` / `TFloat64` / `TBv`). `Unknown` is
    accepted as a gradual escape hatch. Aliases and constrained types are
    unfolded first so e.g. `nat` (constrained over `int`) counts as numeric.
    Used by Op-Cmp / Op-Arith. -/
private def isNumeric (ctx : TypeLattice) (ty : HighTypeMd) : Bool :=
  match (ctx.unfold ty).val with
  | .TInt | .TReal | .TFloat64 | .TBv _ | .Unknown => true
  | _ => false

/-- Least upper bound of two types under the consistency relation
    (Siek–Taha). On Laurel's flat lattice the join collapses to the
    "more informative" side: `Unknown` and `T` yields `T`; equal
    types (after unfolding) yield themselves; everything else is
    inconsistent and yields `none`.

    Used by [⇒] Op-Arith to fold operand types into a single result
    type: a homogeneous arithmetic expression `1 + 2` yields `TInt`,
    `1 + <?>` yields `TInt` (Unknown promotes), `<?> + <?>` yields
    `Unknown`, and `1 + 2.0` is rejected. -/
private def join (ctx : TypeLattice)
    (a b : HighTypeMd) : Option HighTypeMd :=
  let a' := ctx.unfold a
  let b' := ctx.unfold b
  match a'.val, b'.val with
  | .Unknown, _ => some b
  | _, .Unknown => some a
  | .TVoid, _ | _, .TVoid => some { val := .TVoid, source := a.source }
  | _, _ => if highEq a' b' then some a else none

private def datatypeJoin (ctx : TypeLattice) (a b : HighTypeMd) : Option HighTypeMd :=
  match (ctx.unfold a).val, (ctx.unfold b).val with
  | .Applied baseA argsA, .Applied baseB argsB => do
    let na ← highBaseName? baseA.val
    let nb ← highBaseName? baseB.val
    let variance ← ctx.datatypeVariance.get? na.text
    guard (na.text == nb.text && argsA.length == argsB.length && variance.length == argsA.length)
    let args ← ((argsA.zip argsB).zip variance).mapM fun ((x, y), cov) =>
      if cov then (join ctx x y).orElse fun _ => ctx.commonAncestorType [x, y]
      else if highEq (ctx.unfold x) (ctx.unfold y) then some x else none
    pure { val := .Applied baseA args, source := a.source }
  | _, _ => none

private def castJoin (ctx : TypeLattice) (a b : HighTypeMd) : Option HighTypeMd :=
  let toward (x y : HighTypeMd) : Option HighTypeMd :=
    (ctx.implicitCastsFrom x).findSome? fun (proc, _, out) =>
      if !ctx.isTotalImplicitCast proc then none
      else if isConsistent ctx out y then some out
      else datatypeJoin ctx out y
  if (join ctx a b).isSome || isConsistent ctx a b then none
  else ((datatypeJoin ctx a b).orElse fun _ => toward a b).orElse fun _ => toward b a

private def castComparisonOperands (args : List StmtExprMd) (tys : List HighTypeMd) :
    ResolveM (List StmtExprMd × List HighTypeMd) := do
  let ctx := (← get).typeLattice
  let totalCast (sub sup : HighTypeMd) : Option (String × List HighTypeMd) :=
    match coerce ctx sub sup with
    | some (.implicitCast proc tyArgs) => if ctx.isTotalImplicitCast proc then some (proc, tyArgs) else none
    | _ => none
  let outputOf (proc : String) (tyArgs : List HighTypeMd) (fallback : HighTypeMd) : HighTypeMd :=
    match ctx.implicitCasts.find? (·.name == proc) with
    | some c =>
      substTypeVars ((c.typeParams.zip tyArgs).foldl (fun m (p, t) => m.insert p t) {}) c.output
    | none => fallback
  match args, tys with
  | [a, b], [ta, tb] =>
    match totalCast tb ta with
    | some (proc, tyArgs) => pure ([a, ← implicitCastCall proc tyArgs b], [ta, outputOf proc tyArgs ta])
    | none =>
      match totalCast ta tb with
      | some (proc, tyArgs) => pure ([← implicitCastCall proc tyArgs a, b], [outputOf proc tyArgs tb, tb])
      | none =>
        let toJoin (target ty : HighTypeMd) : Option (Option (String × List HighTypeMd)) :=
          match coerce ctx ty target with
          | some .refl | some .upcast => some none
          | _ => (totalCast ty target).map some
        match castJoin ctx ta tb with
        | some target =>
          match toJoin target ta, toJoin target tb with
          | some ca, some cb =>
            let castTo (c : Option (String × List HighTypeMd)) (e : StmtExprMd) : ResolveM StmtExprMd :=
              match c with
              | some (proc, tyArgs) => implicitCastCall proc tyArgs e
              | none => pure e
            pure ([← castTo ca a, ← castTo cb b], [target, target])
          | _, _ => pure (args, tys)
        | none => pure (args, tys)
  | _, _ => pure (args, tys)

/-- Test whether a type is a user-defined reference type. `Unknown` is accepted
    as a gradual escape hatch. Used by Fresh and ReferenceEquals, which only
    make sense on composite/datatype references. -/
private def isReference (ctx : TypeLattice) (ty : HighTypeMd) : Bool :=
  match (ctx.unfold ty).val with
  | .UserDefined _ | .Unknown | .TArray _ => true
  | _ => false

/-- A local declared without a type that is read, or that the body ends, before any
    assignment gave it one. -/
private def reportUninferred (source : FileRange) (name : String) : ResolveM Unit :=
  modify fun s => { s with errors := s.errors.push (diagnosticFromSource source
    s!"cannot infer a type for '{name}': a declaration with neither a type annotation nor an initializer takes the type of its first assignment, and '{name}' is read before it is assigned or never assigned; add an annotation (`var {name} : T`) or an initializer (`var {name} := e`)") }

/-- Get the type of a resolved reference. Prefers the resolved definition by
    `uniqueId` (the post-resolution ground truth, populated as definitions are
    registered and never shadowed): a field reference carries its field's
    `uniqueId`, but its bare `text` may collide with a same-named local in
    `scope`, so a name-keyed lookup would read the shadowing local's type
    instead of the field's. Falls back to a name lookup for references whose
    `uniqueId` is not filled in — notably local loads, which `Synth.varLocal`
    passes here unresolved and which are correctly keyed by `text` — and
    finally to `Unknown`. -/
private def getVarType (ref : Identifier) : ResolveM HighTypeMd := do
  let s ← get
  if let some (id, _) := s.scope.get? ref.text then
    if let some (source, name) := s.untypedDecls.get? id then
      modify fun s => { s with untypedDecls := s.untypedDecls.erase id }
      reportUninferred source name
  match ref.uniqueId.bind s.idToNode.get? with
  | some node => pure node.getType
  | none =>
    match s.scope.get? ref.text with
    | some (id, node) => pure ((s.inferredDecls.get? id).getD node.getType)
    | none => pure { val := .Unknown, source := ref.source }

/-- Whether `ty` is a generic composite without its type arguments (`raw: Box` for `Box<T>`),
    which determines none of its own type parameters. -/
private def isRawGeneric (ctx : TypeLattice) (ty : HighTypeMd) : Bool :=
  match (ctx.unfold ty).val with
  | .UserDefined n => (ctx.parentExprMap.get? n.text).any (!·.1.isEmpty)
  | _ => false

/-- A raw generic composite (`isRawGeneric`) at `Unknown` arguments, `Box<Unknown>` for a raw
    `Box`, so that an ancestor's parameter its `extends` clause fixes keeps that instantiation;
    any other type unchanged. -/
private def rawAtUnknown (ctx : TypeLattice) (ty : HighTypeMd) : HighTypeMd :=
  match (ctx.unfold ty).val with
  | .UserDefined n =>
    match ctx.parentExprMap.get? n.text with
    | some (params@(_ :: _), _) =>
      ⟨.Applied ⟨.UserDefined n, ty.source⟩ (params.map fun p => ⟨.Unknown, p.source⟩), ty.source⟩
    | _ => ty
  | _ => ty

/-- Whether `ty`, through aliases and constrained types at any depth, mentions `Unknown` or holds a
    generic composite written raw (`isRawGeneric`). `fuel` bounds an alias that holds itself, as
    `type A = Cell<A>` does, which counts as gradual. -/
private def mentionsGradual (ctx : TypeLattice) (ty : HighTypeMd) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    match (ctx.unfold ty).val with
    | .Unknown => true
    | .UserDefined _ => isRawGeneric ctx ty
    | .Applied _ ts | .Intersection ts | .MultiValuedExpr ts => ts.any (mentionsGradual ctx · fuel)
    | .TMap k v => mentionsGradual ctx k fuel || mentionsGradual ctx v fuel
    | .TSet e | .TArray e => mentionsGradual ctx e fuel
    | _ => false

/-- Concretize a field's declared type at an access site: substitute the field's DECLARING
    composite's params with the holder's args (`TypeLattice.fieldTypeAt`). Else the raw `T` is the
    composite's own type variable, which matches nothing at the access site. Only ever more
    concrete; identity on polymorphic accesses; raw-type fallback otherwise, with `Unknown`
    parameters for a holder of the wrong arity or a raw one (`isRawGeneric`). -/
private def concretizeFieldType (holderTy : HighTypeMd) (fieldName' : Identifier)
    : ResolveM HighTypeMd := do
  let s ← get
  let raw ← getVarType fieldName'
  -- Need the field's declaring composite + raw type.
  match fieldName'.uniqueId.bind s.idToNode.get? with
  | some (.field declType fld) =>
    match s.typeLattice.fieldTypeAt declType fld.type holderTy with
    | some t => pure t
    | none =>
      -- A holder that supplies arguments, but not as many as `declType` declares (the wrong arity
      -- is reported at the type), or none: nothing determines the parameters.
      let undetermined := (s.typeLattice.unfold holderTy).val matches .Applied _ (_ :: _) ||
        isRawGeneric s.typeLattice holderTy
      match s.typeLattice.parentExprMap.get? declType.text with
      | some (declParams, _) =>
        pure (if undetermined then substTypeVars (unknownSubst declParams) fld.type else raw)
      | none => pure raw
  | _ => pure raw

/-- Get the call return type and parameter types for a callee from scope. -/
private def getCallInfo (callee : Identifier) : ResolveM (HighTypeMd × List HighTypeMd) := do
  match ← calleeEntry callee with
  | some (_, .staticProcedure proc) | some (_, .instanceProcedure _ proc) =>
    pure (procResultType callee.source proc, proc.inputs.map (·.type))
  | some (_, .datatypeConstructor t ctor) =>
    -- Testers (e.g. "Color..isRed") return Bool; constructors return the type.
    -- A constructor's argument types ARE its parameter types: return them so the
    -- call rule checks + coerces each argument against them (e.g. `ListAny_cons(1,
    -- …)` coerces `1` into the `Any` head slot).
    if (callee.text.splitOn "..is").length > 1 then
      pure ({ val := .TBool, source := callee.source }, [])
    else
      pure ({ val := .UserDefined t, source := callee.source }, ctor.args.map (·.type))
  | some (_, .datatypeDestructor dtName p) =>
    -- A destructor's result is its field's declared type — except on a *generic*
    -- datatype, where that type may mention the datatype's type parameters:
    -- `Option..value(o)` is declared `T`. Reporting `T` from HERE would make every use of
    -- the result fail against a concrete type (`Option..value(o) == 42` → "cannot compare
    -- 'T' with 'int'"), because this function is given only the callee — the instantiation
    -- lives in the RECEIVER's type, which it cannot see. So the slot degrades to the
    -- gradual `Unknown`; a field type mentioning no parameter is precise as-is.
    --
    -- This arm serves `Synth.instanceCall` and any future caller. `Synth.staticCall` handles the
    -- generic case itself, pairing the datatype's parameters against the receiver's type
    -- arguments, and falls back to this same gradual `Unknown` when there is no instantiation to
    -- pair against.
    let params ← datatypeTypeParamNames dtName.text
    let ctx := (← get).typeLattice
    if mentionsTypeParam ctx params p.type then
      pure ({ val := .Unknown, source := callee.source },
            [{ val := .Unknown, source := callee.source }])
    else
      pure (p.type, [{ val := .Unknown, source := callee.source }])
  | some (_, .parameter p) => pure (p.type, [])
  | some (_, .constant c) => pure (c.type, [])
  | _ => pure ({ val := .Unknown, source := callee.source }, [])

/-- The number of positional arguments `callee` accepts, *only* when it
    genuinely resolves to a procedure with a known parameter count. Returns
    `none` for every other resolution kind — unresolved names (whose
    `getCallInfo` `paramTypes` is `[]` purely because the name was not found),
    datatype constructors/testers, parameters, and constants — so that the
    over-arity check in `Synth.staticCall` does not fire on those (which would
    duplicate the already-reported name-resolution error, or wrongly flag a
    constructor/parameter/constant call). -/
private def procArity (callee : Identifier) : ResolveM (Option Nat) := do
  match ← calleeEntry callee with
  | some (_, .staticProcedure proc) | some (_, .instanceProcedure _ proc) =>
    pure (some proc.inputs.length)
  | _ => pure none

/-! ## Overloaded static procedures

Multiple static procedures may share a name as long as no two have *conflicting*
signatures. Overloads are tracked in `ResolveState.overloads`; the flat `scope`
map only retains the last overload per name, so these helpers recover each
overload's own id (`defIdForProcedure`) and collect the overloads matching a
call's argument types (`selectOverloads`), from which `Synth.staticCall` picks
the unique match or reports an ambiguous / unresolved call. -/

/-- Two types *overlap* when some argument could satisfy both as a parameter —
    i.e. one is a consistent subtype of the other in either direction. This is
    exactly the negation of "no call can be ambiguous between them": `Unknown`
    (the dynamic type) overlaps everything, and a subtype overlaps its
    supertype. Built from `isConsistentSubtype`, the same relation
    `overloadAccepts` uses to select an overload, so "overlapping parameters"
    and "a single call both overloads accept" stay in agreement. -/
private def typesOverlap (ctx : TypeLattice) (a b : HighTypeMd) : Bool :=
  -- Realizer-independent: clear the realizer so numeric widening (int→real) does not make
  -- the built-in `$add(int,int)`/`$add(real,real)` pairs register as conflicting overloads.
  let ctxNoWiden := { ctx with realizeCoercion := none, implicitCasts := [] }
  isConsistentSubtype ctxNoWiden a b || isConsistentSubtype ctxNoWiden b a

/-- Two static-procedure signatures conflict — i.e. cannot coexist as overloads —
    when they have the same arity and every parameter pair's types overlap
    (`typesOverlap`). This is deliberately more aggressive than structural
    equality: if two overloads' parameters merely overlap (e.g. one takes a
    subtype of the other's, or either takes `Unknown`) then *every* call that
    matches one matches the other, so the pair is rejected at declaration time.
    This rules out the always-ambiguous pairs up front but is not a completeness
    guarantee: pairwise non-overlap does not preclude a common descendant in the
    lattice (the `Top1`/`Top2`/`C` diamond), so a specific call can still match
    two accepted overloads. That residual ambiguity is caught per call site by
    `selectOverloads` / `Synth.staticCall` rather than at declaration. -/
private def signaturesConflict (ctx : TypeLattice) (a b : Procedure) : Bool :=
  a.inputs.length == b.inputs.length &&
    (a.inputs.zip b.inputs).all (fun (pa, pb) => typesOverlap ctx pa.type pb.type)

/-- Structural (arity + per-parameter `highEq`) signature equality. Unlike
    `signaturesConflict` this does not consult the type lattice; it is used only
    to recover an overload's own id from the (already conflict-free) overload
    table, where an exact structural match is unique. -/
private def sameSignature (a b : Procedure) : Bool :=
  a.inputs.length == b.inputs.length &&
    (a.inputs.zip b.inputs).all (fun (pa, pb) => highEq pa.type pb.type)

/-- A candidate's parameter types with its own type parameters read as `Unknown`: overload
    selection asks only whether some instantiation accepts the arguments. -/
private def openInputTypes (proc : Procedure) : List HighTypeMd :=
  proc.inputs.map (substTypeVars (unknownSubst proc.typeArgs) ·.type)

/-- Whether `proc` accepts a call with the given argument types: the arity
    matches and every argument is a consistent subtype of the corresponding
    parameter. Uses the same relation (`isConsistentSubtype`) as ordinary
    argument checking, so overload selection agrees with type checking. -/
private def overloadAccepts (ctx : TypeLattice) (proc : Procedure)
    (argTys : List HighTypeMd) : Bool :=
  let ctx := { ctx with implicitCasts := [] }
  proc.inputs.length == argTys.length &&
    ((openInputTypes proc).zip argTys).all (fun (p, argTy) => isConsistentSubtype ctx argTy p)

/-- All overloads that accept a call's argument types. Registration only rejects
    *pairwise* parameter overlap (`signaturesConflict`), which is not enough to
    guarantee a unique match: with multiple inheritance a single argument type
    can be a consistent subtype of two otherwise non-overlapping parameter types
    (the diamond `C extends Top1, Top2` accepted by both `f(Top1)` and
    `f(Top2)`), and a gradual `Unknown` argument is a consistent subtype of every
    parameter. Both are genuine call-site ambiguities, so this returns *every*
    matching candidate and lets the caller decide: no match is an
    unresolved-overload error, exactly one is the resolved callee, and two or
    more is an ambiguous-call error. Returning a list (rather than the first
    match) is what lets `Synth.staticCall` report ambiguity instead of silently
    picking the first declaration. -/
private def selectOverloads (ctx : TypeLattice) (candidates : List (Nat × Procedure))
    (argTys : List HighTypeMd) : List (Nat × Procedure) :=
  -- Prefer overloads matching without numeric widening (an exact int match beats a
  -- widened int→real one); fall back to widened matches only when none match exactly.
  let accepted := candidates.filter (fun (_, p) => overloadAccepts ctx p argTys)
  let exact := accepted.filter (fun (_, p) => overloadAccepts { ctx with realizeCoercion := none } p argTys)
  if exact.isEmpty then accepted else exact

/-- Recover the uniqueId that `preRegisterStaticProcedure` assigned to *this*
    overload. The flat `scope` only remembers the last overload per name, so for
    an overloaded name we match on the structural signature (`sameSignature`),
    which is unique within the conflict-free overload table; for a non-overloaded
    name the single scope entry is used. -/
private def defIdForProcedure (proc : Procedure) : ResolveM (Option Nat) := do
  if let some uid := proc.name.uniqueId then return some uid
  let s ← get
  match s.overloads.get? proc.name.text with
  | some cands =>
    match cands.find? (fun (_, p) => sameSignature p proc) with
    | some (id, _) => pure (some id)
    | none => pure ((s.scope.get? proc.name.text).map (·.1))
  | none => pure ((s.scope.get? proc.name.text).map (·.1))

/-- Pre-register a static procedure, allowing overloads. A procedure may share
    its name with previously-registered overloads as long as none has a
    conflicting signature (`signaturesConflict`). A conflicting redeclaration —
    or a clash with a non-procedure definition already bound to the name — is
    reported as a duplicate (matching `defineNameCheckDup`) and an `unresolved`
    placeholder is bound so later references don't cascade. Otherwise the
    procedure is registered, appended to the overload table, and made the
    current scope entry for its name.

    The definition-site id is reused across resolution passes: if the
    procedure's name already carries a `uniqueId` (from an earlier `resolve`,
    e.g. a re-resolution triggered by `needsResolves`) that id is kept, exactly
    as `defineNameCheckDup.defineName` does for every other definition kind.
    Only a first-time (unstamped) declaration allocates a `freshId`. Keeping the
    id stable across passes preserves debuggability — a consumer holding a
    static procedure's id across `resolve` calls sees the same id — and stops
    `nextId` from growing every pass. -/
private def preRegisterStaticProcedure (proc : Procedure) : ResolveM Unit := do
  let name := proc.name.text
  let s ← get
  let ctx := s.typeLattice
  let existing := s.overloads.getD name []
  let nameTaken := s.currentScopeNames.contains name
  -- Reuse the already-stamped definition-site id when re-resolving; only a
  -- first-time declaration needs a fresh id.
  let id ← match proc.name.uniqueId with
    | some uid => pure uid
    | none => freshId
  -- A coroutine registers as a coroutine *type* (its name is dual: type `co: c`
  -- and spawn constructor `c(args)`), not a static procedure, and is not
  -- overloaded. It is later lowered to a `<c>State` composite + a spawn proc.
  if proc.is_coroutine then
    modify (·.bindScope name (id, .coroutineType proc))
    modify fun s => { s with
      idToNode := s.idToNode.insert id (.coroutineType proc),
      currentScopeNames := s.currentScopeNames.insert name }
    return
  -- External procedures cannot be overloaded.
  let allOverloads := existing ++ [(id, proc)]
  let externalConflict := allOverloads.length > 1 && allOverloads.any (fun (_, p) => p.body matches .External)
  if externalConflict then
    let diag := diagnosticFromSource proc.name.source
      s!"A set of procedure overloads must not have any external procedures"
    let existingIds := existing.map (·.1)
    modify (·.bindScope name (id, .unresolved proc.name.source))
    modify fun s => { s with
      errors := s.errors.push diag,
      idToNode := s.idToNode.insert id (.unresolved proc.name.source),
      currentScopeNames := s.currentScopeNames.insert name,
      conflictingOverloads := existingIds.foldl (·.insert ·) (s.conflictingOverloads.insert id) }
    return
  -- A clash with a non-procedure definition (name taken but not by an overload
  -- set), or with an existing overload whose signature conflicts (parameters
  -- overlap), is a duplicate.
  if (nameTaken && existing.isEmpty) || existing.any (fun (_, p) => signaturesConflict ctx p proc) then
    let diag := diagnosticFromSource proc.name.source
      s!"Duplicate definition '{name}' is already defined in this scope"
    let conflictIds := existing.filter (fun (_, p) => signaturesConflict ctx p proc)
      |>.map (·.1)
    modify (·.bindScope name (id, .unresolved proc.name.source))
    modify fun s => { s with
      errors := s.errors.push diag,
      idToNode := s.idToNode.insert id (.unresolved proc.name.source),
      currentScopeNames := s.currentScopeNames.insert name,
      conflictingOverloads := conflictIds.foldl (·.insert ·) (s.conflictingOverloads.insert id) }
  else
    modify (·.bindScope name (id, .staticProcedure proc))
    modify fun s => { s with
      idToNode := s.idToNode.insert id (.staticProcedure proc),
      currentScopeNames := s.currentScopeNames.insert name,
      overloads := s.overloads.insert name (existing ++ [(id, proc)]) }

/-- Unfold any constrained types down to their underlying base type
    (e.g. `nat` ⇒ `int`). `fuel` keeps the function total; chains longer than
    `fuel` simply stop unfolding (the conservative, no-false-positive direction). -/
private def underlyingBaseType (s : ResolveState) (fuel : Nat) (ty : HighType) : HighType :=
  match fuel with
  | 0 => ty
  | fuel + 1 =>
    match ty with
    | .UserDefined typRef =>
      match s.scope.get? typRef.text with
      | some (_, .constrainedType ct) => underlyingBaseType s fuel ct.base.val
      | _ => ty
    | _ => ty

/-- A short display name for a primitive/base `HighType`, for compound-assignment
    diagnostics. Shared by the target check and the RHS check so their wording
    cannot drift. -/
private def highTypeDisplayName : HighType → String
  | .TInt => "int" | .TReal => "real" | .TFloat64 => "float64"
  | .TString => "string" | .TBool => "bool" | .TBv n => s!"bv{n}"
  | .UserDefined r => r.text | _ => "<unknown>"

/-- Whether the (already base-peeled) element type `baseTy` is an acceptable target
    for compound-assignment operator `op`. Used by the resolution-time target check
    (`checkCompoundAssignTargetType`), driven by what the Laurel→Core lowering of
    `target op rhs` supports: `+= -= *= /=` accept `int`/`real`; `%=` is `int`-only
    (`.Mod` has no real lowering); `^=` is `string`-only. `Unknown` is accepted for
    every operator so an already-unresolved target is left alone rather than stacking a
    spurious operator-type error on top of its real resolution error (mirrors the
    `.Unknown` arm of `checkIncrDecrTargetType`). -/
private def compoundAssignAccepts (op : Operation) (baseTy : HighType) : Bool :=
  match baseTy with
  | .Unknown => true
  | _ =>
    match op with
    | .StrConcat => match baseTy with | .TString => true | _ => false
    | .Mod       => match baseTy with | .TInt => true | _ => false
    | _          => match baseTy with | .TInt | .TReal => true | _ => false

/-- Look up the declared type of an `IncrDecr` target during resolution.
    Handles `Local` (scope lookup) and `Field` (type-scope lookup); returns
    `none` when the type cannot be determined (e.g. an unresolved name). -/
private def stackNotUpdatable (source : FileRange) : ResolveM Unit :=
  let diag := diagnosticFromSource source "a stack value cannot be updated in place"
  modify fun s => { s with errors := s.errors.push diag }

private def pushStackType (ty : HighTypeMd) (origin : List Nat := []) : ResolveM Unit :=
  modify fun s => { s with stackTypes := ty :: s.stackTypes, stackOrigins := origin :: s.stackOrigins }

private def popStackEntry (source : FileRange) : ResolveM (HighTypeMd × List Nat) := do
  let s ← get
  match s.stackWindow with
  | some (ty :: rest) =>
    let (o, orest) := match s.windowOrigins with
      | some (o :: r) => (o, r)
      | _ => ([], [])
    set { s with stackWindow := some rest, windowOrigins := some orest }
    pure (ty, o)
  | _ =>
    match s.stackTypes with
    | ty :: rest =>
      set { s with stackTypes := rest, stackOrigins := s.stackOrigins.drop 1 }
      pure (ty, s.stackOrigins.headD [])
    | [] => pure ({ val := .Unknown, source := source }, [])

private def popStackType (source : FileRange) : ResolveM HighTypeMd := do
  pure (← popStackEntry source).1

private def openStackWindow (stmt : StmtExprMd) :
    ResolveM (Option (List HighTypeMd) × Option (List (List Nat))) := do
  let s ← get
  let saved := (s.stackWindow, s.windowOrigins)
  if !s.usesStack then return saved
  match s.stackWindow with
  | some (_ :: _) => return saved
  | _ =>
    let n := stackWindowReads stmt
    set { s with stackWindow := some (s.stackTypes.take n).reverse, stackTypes := s.stackTypes.drop n,
                 windowOrigins := some (s.stackOrigins.take n).reverse,
                 stackOrigins := s.stackOrigins.drop n }
    return saved

private def closeStackWindow (saved : Option (List HighTypeMd) × Option (List (List Nat))) :
    ResolveM Unit :=
  modify fun s => { s with stackWindow := saved.1, windowOrigins := saved.2 }

def withStackWindow (stmt : StmtExprMd) (act : ResolveM α) : ResolveM α := do
  let saved ← openStackWindow stmt
  let r ← act
  closeStackWindow saved
  pure r

private def currentStack : ResolveM (List HighTypeMd × List (List Nat)) := do
  let s ← get
  pure (s.stackTypes, s.stackOrigins)

private def resetStack (base : List HighTypeMd × List (List Nat)) :
    ResolveM (List HighTypeMd × List (List Nat)) := do
  let s ← get
  set { s with stackTypes := base.1, stackOrigins := base.2 }
  pure (s.stackTypes, s.stackOrigins)

private def stackTargetType (targets : List VariableMd) (inferInfo : Option (StmtExprMd × HighTypeMd))
    (compTy : Option HighTypeMd) (vs : FileRange) : HighTypeMd :=
  match compTy, targets, inferInfo with
  | some ty, _, _ => ty
  | none, [_], some (_, ty) => ty
  | _, _, _ => { val := .Unknown, source := vs }

private def pushStackTargets (targets : List VariableMd) (firstId : Nat) : ResolveM Unit := do
  let mut k := firstId
  for t in targets do
    if let .Stack (some ty) := t.val then
      if ty.val matches .TVoid then
        modify fun s => { s with errors := s.errors.push (diagnosticFromSource t.source "a stack push needs a value") }
      pushStackType ty [k]
      k := k + 1

private def assignNeedsInference (targets : List VariableMd) (pushHint? : Option HighTypeMd) : Bool :=
  targets.any fun t => t.val matches .Declare ⟨_, none⟩ || (t.val matches .Stack none && pushHint?.isNone)

private def reserveStackPushes (targets : List VariableMd) : ResolveM (Nat × Option HighTypeMd) := do
  let s ← get
  let first := s.pushCount
  set { s with pushCount := first + targets.countP isStackVar }
  let hint := match targets with
    | [⟨.Stack none, _⟩] => s.pushHints[first]?
    | _ => none
  pure (first, hint)

private def stackPushType (targets : List VariableMd) (source : FileRange) (r : StmtExpr × HighTypeMd) :
    StmtExpr × HighTypeMd :=
  if targets.all isStackVar then (r.1, { val := .TVoid, source := source }) else r

private def Synth.stackRead (source : FileRange) : ResolveM (StmtExpr × HighTypeMd) := do
  let ty ← popStackType source
  pure (.Var (.Stack (some ty)), ty)

private def Synth.stackPermute (targets : List VariableMd) (value : StmtExprMd) (order : List Nat)
    (source : FileRange) : ResolveM (StmtExpr × HighTypeMd) := do
  let (callee, args) := match value.val with
    | .Call none callee args _ => (callee, args)
    | _ => (mkId "$permute", [])
  let entries ← args.mapM fun a => popStackEntry a.source
  let tys := entries.map (·.1)
  let tyAt (i : Nat) : HighTypeMd := tys.getD i { val := .Unknown, source := source }
  for i in order do pushStackType (tyAt i) ((entries[i]?.map (·.2)).getD [])
  let args' := (args.zip tys).map fun (a, ty) => (⟨.Var (.Stack (some ty)), a.source⟩ : StmtExprMd)
  pure (.Assign ((targets.zip order).map fun (t, i) => ⟨.Stack (some (tyAt i)), t.source⟩)
      ⟨.Call none callee args' [], value.source⟩,
    { val := .TVoid, source := source })

private def underdeterminedJoin (ctx : TypeLattice) (a b : HighTypeMd) : Option HighTypeMd :=
  let sameHead (n : Identifier) (t : HighTypeMd) : Bool :=
    (highBaseName? t.val).any (·.text == n.text)
  match a.val, b.val with
  | .UserDefined n, .Applied .. => if sameHead n b then some b else none
  | .Applied .., .UserDefined n => if sameHead n a then some a else none
  | .Applied .., .Applied .. =>
    if !isConsistent ctx a b then none
    else if mentionsInferVar a.val && !mentionsInferVar b.val then some b
    else if mentionsInferVar b.val && !mentionsInferVar a.val then some a
    else none
  | _, _ => none

private def stackJoin (ctx : TypeLattice) (a b : HighTypeMd) : Option HighTypeMd :=
  (((join ctx a b).orElse fun _ => underdeterminedJoin ctx a b).orElse fun _ => castJoin ctx a b).orElse
    fun _ => ctx.commonAncestorType [a, b]

private def mergeStackArms (thenStack elseStack : List HighTypeMd × List (List Nat))
    (thenAbrupt elseAbrupt : Bool := false) : ResolveM Unit := do
  let s ← get
  if !s.usesStack then return
  let originsOf (snap : List HighTypeMd × List (List Nat)) : List (List Nat) :=
    (List.range snap.1.length).map fun i => snap.2.getD i []
  if thenAbrupt then
    set { s with stackTypes := elseStack.1, stackOrigins := originsOf elseStack }
  else if elseAbrupt then
    set { s with stackTypes := thenStack.1, stackOrigins := originsOf thenStack }
  else if thenStack.1.length == elseStack.1.length then
    let slots := (thenStack.1.zip elseStack.1).zip ((originsOf thenStack).zip (originsOf elseStack))
    let merged : List (Option HighTypeMd × List Nat × HighTypeMd × HighTypeMd) :=
      slots.map fun ((a, b), (oa, ob)) => (stackJoin s.typeLattice a b, oa ++ ob, a, b)
    let joins := merged.foldl (init := s.pushJoins) fun acc (j?, os, a, b) =>
      match j? with
      | some j => if highEq j a && highEq j b then acc else os.foldl (fun m o => m.insert o j) acc
      | none => acc
    let tys : List HighTypeMd := merged.map fun (j?, _, a, _) => j?.getD a
    let os : List (List Nat) := merged.map fun (_, o, _, _) => o
    set { s with stackTypes := tys, stackOrigins := os, pushJoins := joins }
  else
    set { s with stackTypes := thenStack.1, stackOrigins := originsOf thenStack }

def withStackJoins (act : ResolveM α) : ResolveM α := do
  modify fun s => { s with pushCount := 0, pushJoins := {}, pushHints := {} }
  let s0 ← get
  let r ← act
  let joins := (← get).pushJoins
  if joins.isEmpty then pure r
  else
    set { s0 with pushHints := joins }
    act

private def fixupUnderDeterminedCtor (e : StmtExprMd) (ty target : HighTypeMd) :
    Option (StmtExprMd × HighTypeMd) :=
  match e.val, ty.val, target.val with
  | .Call none callee args [], .UserDefined typName, .Applied base args' =>
    match base.val with
    | .UserDefined baseName =>
      if baseName.text == typName.text then
        some ({ e with val := .Call none callee args args' }, target)
      else none
    | _ => none
  | _, _, _ => none

private def dropCannotInferAt (before : Nat) (source : FileRange) : ResolveM Unit := do
  modify fun s =>
    let keptEnd := s.errors.extract before s.errors.size |>.filter fun d =>
      !(source.range.start ≤ d.fileRange.range.start
        && d.fileRange.range.stop ≤ source.range.stop
        && d.message.startsWith "cannot infer")
    { s with errors := s.errors.extract 0 before ++ keptEnd }

private def applyCastJoin (source : FileRange) (cond' : StmtExprMd)
    (thenBr thenBr' : StmtExprMd) (thenTy : HighTypeMd) (thenErrsBefore : Nat)
    (e e' : StmtExprMd) (elseTy : HighTypeMd) (elseErrsBefore : Nat)
    (target : HighTypeMd) : ResolveM (StmtExpr × HighTypeMd) := do
  let (thenBr'', thenTy') ← match fixupUnderDeterminedCtor thenBr' thenTy target with
    | some r => do dropCannotInferAt thenErrsBefore thenBr.source; pure r
    | none => pure (thenBr', thenTy)
  let (e'', elseTy') ← match fixupUnderDeterminedCtor e' elseTy target with
    | some r => do dropCannotInferAt elseErrsBefore e.source; pure r
    | none => pure (e', elseTy)
  let joinSols := solveInferVars thenTy'.val target.val (solveInferVars elseTy'.val target.val)
  recordInferSolutions joinSols source
  let (thenBr'', e'') ← if joinSols.isEmpty then pure (thenBr'', e'')
    else pure (← zonkExpr thenBr'', ← zonkExpr e'')
  let thenTy' ← zonkType thenTy'
  let elseTy' ← zonkType elseTy'
  let thenBr''' ← coerceTo thenBr.source target thenTy' thenBr''
  let e''' ← coerceTo e.source target elseTy' e''
  pure (.IfThenElse cond' thenBr''' (some e'''), target)

private def joinIfArms (source : FileRange) (cond' thenBr' e' : StmtExprMd)
    (thenTy elseTy : HighTypeMd) : ResolveM (StmtExpr × HighTypeMd) := do
  let ctx := (← get).typeLattice
  -- A branch ending in a heap-threading assign synthesizes the plumbing type `Heap`, while a
  -- sibling branch with no field-write stays `void`. These are not incompatible: in statement
  -- position both branches run for effect, and the `Heap` value is the threaded heap, not a
  -- user value. Treat `Heap` as void-like for this join only (not the shared `isVoidLikeHT`,
  -- which gates coercion).
  let isStmtBranchTy (t : HighType) : Bool :=
    isVoidLikeHT t || (match t with | .UserDefined id => id.text == "Heap" | _ => false)
  let ty ←
    -- Primary: the shared `join` (handles Unknown/TVoid/equal — e.g. an `int`/`void`
    -- branch pair joins to `void`). Fallback: the frontend tolerances an `.err`-grade
    -- `(T, Error)` body or a heap-threading branch needs (strip trailing Error; treat
    -- Heap as void-like for this join only).
    match join ctx thenTy elseTy with
    | some joined => pure joined
    | none =>
      if isConsistent ctx (stripTrailingErrors thenTy) (stripTrailingErrors elseTy) ||
          isVoidLikeHT (stripTrailingErrors thenTy).val && isVoidLikeHT (stripTrailingErrors elseTy).val ||
          isStmtBranchTy (stripTrailingErrors thenTy).val && isStmtBranchTy (stripTrailingErrors elseTy).val then
        pure ((join ctx (stripTrailingErrors thenTy) (stripTrailingErrors elseTy)).getD (stripTrailingErrors thenTy))
      else
        let diag := diagnosticFromSource source
          s!"'if' branches have incompatible types '{formatType thenTy}' and '{formatType elseTy}'"
        modify fun s => { s with errors := s.errors.push diag }
        pure { val := .Unknown, source := source }
  pure (.IfThenElse cond' thenBr' (some e'), ty)

private def withOwnStack (act : ResolveM α) : ResolveM α := do
  let s ← get
  let saved := (s.stackTypes, s.stackWindow, s.stackOrigins, s.windowOrigins)
  set { s with stackTypes := [], stackWindow := none, stackOrigins := [], windowOrigins := none }
  let r ← act
  modify fun st => { st with stackTypes := saved.1, stackWindow := saved.2.1,
                             stackOrigins := saved.2.2.1, windowOrigins := saved.2.2.2 }
  pure r

private def mergeExitStacks (label : String) (naturalAbrupt : Bool) : ResolveM Unit := do
  let s ← get
  if !s.usesStack then return
  let mine := (s.exitStacks.filter (·.1 == label)).map (·.2)
  set { s with exitStacks := s.exitStacks.filter (·.1 != label) }
  match (if naturalAbrupt then [] else [(s.stackTypes, s.stackOrigins)]) ++ mine.reverse with
  | [] => pure ()
  | first :: rest =>
    let _ ← resetStack first
    for other in rest do
      mergeStackArms (← currentStack) other

private def reportAt (source : FileRange) (msg : String) : ResolveM Unit :=
  modify fun s => { s with errors := s.errors.push (diagnosticFromSource source msg) }

private def checkJumpStack (label : String) (expected actual : List HighTypeMd) (source : FileRange) :
    ResolveM Unit := do
  if expected.length != actual.length then
    reportAt source s!"the jumps to '{label}' carry different numbers of stack values"

/-- The stack at the start of a jump target: the annotation if the block carries
    one, else the stacks of the jumps that reach it so far and of falling into it. -/
private def enterJumpTarget (label : Option String) (stmts : List StmtExprMd) (source : FileRange) :
    ResolveM Unit := do
  let s ← get
  let fallsIn := !s.prevAbrupt
  let some l := label | return
  modify fun st => { st with prevAbrupt := false }
  if !s.usesStack || !s.jumpTargets.contains l then return
  let incoming := (s.entryStacks.filter (·.1 == l)).reverse.map (·.2)
    ++ (if fallsIn then [(s.stackTypes, s.stackOrigins)] else [])
  modify fun st => { st with entryStacks := st.entryStacks.filter (·.1 != l) }
  let annotated ← match stmts.head? >>= stackAnnotation? with
    | some tys => do
      let errors := (← get).errors
      let resolved ← tys.reverse.mapM resolveHighType
      modify fun st => { st with errors }
      pure (some resolved)
    | none => pure none
  match annotated, incoming with
  | some tys, _ =>
    for other in incoming do checkJumpStack l tys other.1 source
    let _ ← resetStack (tys, [])
  | none, [] => let _ ← resetStack ([], [])
  | none, first :: rest =>
    let _ ← resetStack first
    for other in rest do
      checkJumpStack l first.1 other.1 source
      mergeStackArms (← currentStack) other
  modify fun st => { st with labelStacks := ((l, true), st.stackTypes) :: st.labelStacks }

private def leaveJumpTarget (label : Option String) (naturalAbrupt : Bool) : ResolveM Unit := do
  modify fun st => { st with prevAbrupt := false }
  let some l := label | return
  mergeExitStacks l naturalAbrupt
  if (← get).jumpTargets.contains l then
    modify fun st => { st with labelStacks := ((l, false), st.stackTypes) :: st.labelStacks }

private def recordJumpStack (label : String) (destination : GotoDestination) (source : FileRange) :
    ResolveM Unit := do
  let s ← get
  if !s.usesStack then return
  let start := destination matches .blockStart
  match s.labelStacks.find? (·.1 == (label, start)) with
  | some (_, expected) => checkJumpStack label expected s.stackTypes source
  | none =>
    if start then set { s with entryStacks := (label, s.stackTypes, s.stackOrigins) :: s.entryStacks }
    else set { s with exitStacks := (label, s.stackTypes, s.stackOrigins) :: s.exitStacks }

private def notePrevAbrupt (s : StmtExprMd) : ResolveM StmtExprMd := do
  modify fun st => { st with prevAbrupt := endsAbruptlyIn st.exitedLabels s }
  pure s

private def resolveStackAnnotation (s : StmtExprMd) (tys : List HighTypeMd) : ResolveM StmtExprMd := do
  let tys' ← tys.mapM resolveHighType
  match s.val with
  | .Call none callee _ _ => pure ⟨.Call none callee [] tys', s.source⟩
  | _ => pure s

/-- The binding type every clause of a `try` states, when they all state the same
    one: a front end's handler for whatever the body throws, such as a catch-all.
    When the body's thrown types cannot be determined, such clauses are discarded
    like any other, but without a warning: the front end placed them knowing the
    body may throw nothing. -/
private def statedCatchType (catches : List CatchClause) : Option HighTypeMd :=
  match catches with
  | [] => none
  | c :: rest =>
    if c.bindingType.val matches .Unknown then none
    else if rest.all (fun d => highEq d.bindingType c.bindingType) then some c.bindingType else none

/-- Report a statement after a terminator, unless a jump reaches it. -/
private def reportDeadCode (init' : List StmtExprMd) (last : Option StmtExprMd) (lastSource : FileRange) :
    ResolveM Unit := do
  let isTerminator (s : StmtExprMd) : Bool :=
    match s.val with
    | .Goto _ _ | .Return _ => true
    | _ => false
  let targets := (← get).jumpTargets
  let reached (s : StmtExprMd) : Bool := (blockLabels s).any targets.contains
  match init'.findIdx? isTerminator with
  | some i =>
    if (init'[i + 1]? <|> last).any reached then return
    let nextSource : FileRange := ((init'[i + 1]?).map (·.source)).getD lastSource
    let termName : String :=
      match init'[i]? with
      | some s => s.val.constrName
      | none   => "exit"
    reportAt nextSource s!"dead code after '{termName}'"
  | none => pure ()

private def incrDecrTargetType (target : VariableMd) : ResolveM (Option HighType) := do
  let s ← get
  match target.val with
  | .Local ref =>
    match s.scope.get? ref.text with
    | some (_, node) => pure (some node.getType.val)
    | none => pure none
  | .Field tgt fieldName =>
    match (← targetTypeName tgt) with
    | some typeName => fieldTypeInScope typeName fieldName
    | none => pure none
  | .Declare param => pure (param.type.map (·.val))
  | .Stack t => pure (t.map (·.val))
  | .ArrayElement .. => pure none

/-- Emit a diagnostic if `++`/`--` is applied to an unsupported element type.
    Only `int` and int-based constrained types (e.g. `nat`) are supported by the
    `EliminateIncrDecrAndCompoundAssign` lowering; `bv`, `real`, and `float64` are rejected here
    with a clear Laurel diagnostic (and a source range) rather than leaking a raw
    Core unification error from a later pass. Unknown/unresolved types are left
    alone so that resolution errors are not duplicated as spurious incr/decr
    errors. -/
private def checkIncrDecrTargetType (op : IncrDecrOp) (target : VariableMd)
    (source : FileRange) : ResolveM Unit := do
  match (← incrDecrTargetType target) with
  | none => pure ()
  | some ty =>
    let s ← get
    let baseTy := underlyingBaseType s 100 ty
    -- Allowlist: `++`/`--` lower to `x := x + 1` with an *int* literal, so only `int`
    -- (and int-based constrained types, which peel to `TInt`) are supported. `Unknown`
    -- is left alone so an unresolved target does not get a spurious incr/decr error on
    -- top of its real resolution error. Everything else (`real`, `float64`, `bv`,
    -- `string`, composites, …) is rejected here with a clear message rather than leaking
    -- a raw Core unification error from a later pass.
    match baseTy with
    | .TInt | .Unknown => pure ()
    | _ =>
      let opName := match op with
        | .Incr => "increment ('++')"
        | .Decr => "decrement ('--')"
      let tyName := highTypeDisplayName baseTy
      let diag := diagnosticFromSource source
        s!"The {opName} operator is only supported on 'int' and int-based \
           constrained types (e.g. 'nat'), but the operand has type '{tyName}'. \
           Use an explicit assignment instead, e.g. 'x := x + 1'."
      modify fun s => { s with errors := s.errors.push diag }

/-- Emit a diagnostic if a compound-assignment operator is applied to an unsupported
    target element type, per `compoundAssignAccepts`. Checks only the *target*; the RHS
    is type-checked by the `Check.resolveStmtExpr` call in `Synth.compoundAssign`. -/
private def checkCompoundAssignTargetType (op : Operation) (target : VariableMd)
    (source : FileRange) : ResolveM Unit := do
  match (← incrDecrTargetType target) with
  | none => pure ()
  | some ty =>
    let s ← get
    let baseTy := underlyingBaseType s 100 ty
    let opTok := match op with
      | .Add => "+=" | .Sub => "-=" | .Mul => "*=" | .Div => "/="
      | .Mod => "%=" | .StrConcat => "^=" | _ => "(compound assignment)"
    if !(compoundAssignAccepts op baseTy) then
      let allowed := match op with
        | .StrConcat => "'string'"
        | .Mod => "'int' and int-based constrained types (e.g. 'nat')"
        | _ => "'int', int-based constrained types (e.g. 'nat'), and 'real'"
      let tyName := highTypeDisplayName baseTy
      let diag := diagnosticFromSource source
        s!"The '{opTok}' operator is only supported on {allowed}, but the operand has \
           type '{tyName}'. Use an explicit assignment instead, e.g. 'x := x {opTok.dropEnd 1} e'."
      modify fun s => { s with errors := s.errors.push diag }

/-! ## Typing rules

The judgment is bidirectional:

```
Γ ⊢ e ⇒ A          (Synth.resolveStmtExpr)
Γ ⊢ e ⇐ A          (Check.resolveStmtExpr)
```

- `Γ` — lexical scope (variables, fields). Block labels live in a
  separate namespace `Γ_lbl` (`ResolveState.labelScope`), consulted
  only by `Check.goto`.
- `A` — *value type* of the term.

The `Return` rules additionally depend on the enclosing procedure's
declared output-type list, written `T_o-bar` in the rule statements.
That list is bound on entry to a procedure body (by
`resolveProcedure` / `resolveInstanceProcedure`, stored on
`ResolveState.answerType`) and consulted only by `Check.return`;
every other rule is independent of it.

Several constructs are *statements*: their job is to have an effect,
not to produce a value. They are handled by `Synth.resolveStmtExpr`
and synthesize `TVoid`:

- **Control-flow terminators** (`Exit`, `Return`): they jump somewhere
  else and never hand a value back.
- **Effect-only forms** (`Assert`, `Assume`, `While`, `Var-Declare`):
  they run and fall through without producing a value.

In either case, `Check.statement` (the `⋄` judgment) simply
synthesizes and discards the type, so any expression — including
value-producing ones like calls — is admitted in statement position.

`Assign` is the one statement that *does* produce a value: it
synthesizes the type of its right-hand side (so `x := e` can be used
where that type is expected), and its check rule skips the \[⇐\] Sub
boundary check only when the expected type is `TVoid` — i.e. when the
assignment is used purely for effect. `Block` routes the surrounding
expected type to its last statement (the block's value); non-last
statements are in effect position (`Check.statement`: an `if` or a
block is checked against `TVoid`, anything else is synthesized and its
type discarded).

Each typing rule is implemented as its own helper inside the mutual
block below. Helpers are grouped by section to mirror the *Typing
rules* index in `LaurelUserGuide.lean`:

- Literals — `Synth.litInt`, `Synth.litBool`, `Synth.litString`, `Synth.litDecimal`
- Variables — `Synth.varLocal`, `Synth.varField`, `Check.varDeclare`
- Control flow — `Check.while`, `Check.goto`, `Check.return`,
  `Check.block`, `Check.ifThenElse`
- Verification statements — `Check.assert`, `Check.assume`
- Assignment — `Synth.assign`, `Check.assign`
- Calls — `Synth.staticCall`, `Synth.instanceCall` (operators included: `x + y`
  is a call to the built-in `$add` wrapper, so it resolves as an overload)
- Object forms — `Synth.new`, `Synth.asType`, `Synth.isType`, `Synth.refEq`,
  `Synth.pureFieldUpdate`
- Verification expressions — `Synth.quantifier`, `Synth.assigned`,
  `Synth.fresh`, `Synth.old`/`Check.old`, `Synth.proveBy`/`Check.proveBy`
- Self reference — `Synth.this`
- Untyped forms — `Synth.abstract`, `Synth.all`
- ContractOf — `Synth.contractOf`
- Holes — `Check.holeSome`, `Check.holeNone`

The dispatch functions `Synth.resolveStmtExpr` and `Check.resolveStmtExpr`
pattern-match on the constructor and delegate to the corresponding helper. -/

/-- Diagnostics for `Declare` nodes at `n` whose type annotation is still
    `none`. Declarations occur in four positions: as a standalone `Var`
    statement, as an `Assign` target, and (per the AST, though not the
    surface syntax) as an `IncrDecr` or `CompoundAssign` target.
    Public so `ResolutionProps` can state per-node cleanliness lemmas. -/
def unannotatedDeclares (n : StmtExprMd) : List Message :=
  let bug (source : FileRange) (name : Identifier) : Message :=
    diagnosticFromSource source
      s!"declaration of '{name.text}' left resolution without a type annotation; resolution rewrites every declaration to carry an explicit type"
      .strataBug
  match n.val with
  | .Var (.Declare ⟨name, none⟩) => [bug n.source name]
  | .Assign targets _ => targets.filterMap fun
      | ⟨.Declare ⟨name, none⟩, src⟩ => some (bug src name)
      | _ => none
  | .IncrDecr _ _ ⟨.Declare ⟨name, none⟩, src⟩ => [bug src name]
  | .CompoundAssign _ ⟨.Declare ⟨name, none⟩, src⟩ _ => [bug src name]
  | _ => []

namespace Resolution

/-- Shared guard for Decl-Synth (`Synth.declInfer`/`Check.declInfer`): the
    initializer's synthesized type must be a *value* type to be adopted for
    the binding. `TVoid` (a void procedure call, a `while`, an `if` without
    `else`, …) and `MultiValuedExpr` (a multi-output call) carry no single
    value to bind, so they are diagnosed and the binding falls back to
    `Unknown`, suppressing cascades on later uses of the variable. -/
private def declInferValueType (name : Identifier) (initSource : FileRange)
    (valueTy : HighTypeMd) : ResolveM HighTypeMd := do
  match valueTy.val with
  | .TVoid =>
    let diag := diagnosticFromSource initSource
      s!"cannot infer a type for '{name.text}': the initializer yields no value (type 'void')"
    modify fun s => { s with errors := s.errors.push diag }
    pure { val := .Unknown, source := valueTy.source }
  | .MultiValuedExpr _ =>
    let diag := diagnosticFromSource initSource
      "multi-output call cannot be used as a value here; it returns multiple values. Unpack it into separate variables first"
    modify fun s => { s with errors := s.errors.push diag }
    pure { val := .Unknown, source := valueTy.source }
  | _ => pure valueTy

private def reportDuplicateTargets (targets : List VariableMd) : ResolveM Unit := do
  let mut seen : List Nat := []
  for target in targets do
    if let .Local ref := target.val then
      if let some id := ref.uniqueId then
        if seen.contains id then
          let diag := diagnosticFromSource target.source
            s!"'{ref.text}' is assigned more than once by this assignment"
          modify fun s => { s with errors := s.errors.push diag }
        else
          seen := id :: seen

/-- (Decl-Synth over multi-assign) Component types each target adopts from a
    synthesized multi-valued RHS; all `none` on a non-multi-valued RHS.
    Shared by `Synth.assign`/`Check.assign`. `inferInfo` is `some` only when
    at least one target is an unannotated `Declare`, so for a fully-annotated
    multi-assign this returns all `none` and never diagnoses — the ordinary
    push-in check reports any mismatch there.

    When the RHS *is* multi-valued but its arity doesn't match the target
    count, no component can be adopted. That mismatch is diagnosed here —
    "tried to unpack N values into M variables" — naming the actual cause,
    and `arityError = true` tells the caller to skip the tuple-level Sub
    check, which would only restate the same problem as an opaque
    `expected '(Unknown, …)'` tuple mismatch built from the fallback
    bindings. The targets still bind `Unknown`, suppressing cascades on
    later uses. -/
private def componentTypes (targets : List VariableMd)
    (inferInfo : Option (StmtExprMd × HighTypeMd))
    : ResolveM (List (Option HighTypeMd) × Bool) := do
  match inferInfo with
  | some (value', valueTy) =>
    match valueTy.val with
    | .MultiValuedExpr tys =>
      if tys.length == targets.length then
        pure (tys.map some, false)
      else
        let diag := diagnosticFromSource value'.source
          s!"tried to unpack {tys.length} values into {targets.length} variables"
        modify fun s => { s with errors := s.errors.push diag }
        pure (targets.map fun _ => none, true)
    | _ => pure (if targets.length == 1 then [some valueTy] else targets.map fun _ => none, false)
  | none => pure (targets.map fun _ => none, false)

/-- Whether `pred`, the guard of a `catch <binding> when pred`, provably holds
    for every value of type `ty` — i.e. that clause definitely catches `ty`.

    Conservative: it only reports an absorption it can prove, so an unknown guard
    keeps the type (a `catch` binding stays broad, never wrongly narrowed). -/
private def catchGuardCatches (lattice : TypeLattice) (binding : Identifier)
    (pred : StmtExprMd) (ty : HighTypeMd) : Bool :=
  -- `_h` names the discriminant equation so the termination proof can relate a
  -- disjunct's size back to `pred` (used only there, hence the `_` prefix).
  match _h : pred.val with
  | .LiteralBool true => true
  | .IsType target guardTy =>
    match target.val with
    | .Var (.Local n) => n.text == binding.text && isSubtype lattice ty guardTy
    | _ => false
  -- A disjunction of type tests catches a type when either side does. Both spellings
  -- count: `|` is `$or` and `||` is the short-circuiting `$orElse` (see
  -- `Operation.procName`). Neither wrapper is overloaded, and this runs during
  -- resolution — before `UniqueOverloadNames` — so matching on the callee text is safe.
  | .Call none callee [p1, p2] _ =>
    match Operation.ofProcName? callee.text with
    | some .Or | some .OrElse =>
      catchGuardCatches lattice binding p1 ty || catchGuardCatches lattice binding p2 ty
    | _ => false
  | _ => false
  termination_by sizeOf pred
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt pred; rw [_h] at hsz)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

/-- The types a `catch` guard `pred` tests the clause's binding against, if it is such a
    test or a disjunction of them, the shape of a Java multi-catch; `none` for any other
    guard (`false`, a conjunction, a test of something else).

    The binding is recognized by `uniqueId`, which is immune to shadowing. -/
private def catchGuardTestedTypes? (binding : Identifier) (pred : StmtExprMd) :
    Option (List HighTypeMd) :=
  match _h : pred.val with
  | .IsType target ty =>
    match target.val with
    | .Var (.Local id) =>
      if id.uniqueId.isSome && id.uniqueId == binding.uniqueId then some [ty] else none
    | _ => none
  | .Call none callee [p1, p2] _ =>
    match Operation.ofProcName? callee.text with
    | some .Or | some .OrElse =>
      (catchGuardTestedTypes? binding p1).bind fun t1 =>
        (catchGuardTestedTypes? binding p2).map (t1 ++ ·)
    | _ => none
  | _ => none
  termination_by sizeOf pred
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt pred; rw [_h] at hsz)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

/-- Whether a `catch` clause's guard can never hold for its binding, typed `bindTy`: each
    type it tests is unrelated to `bindTy` (`TypeLattice.unrelatedToCatchBinding`), as when
    none of a Java multi-catch's alternatives can be thrown by the `try` body. -/
private def catchGuardNeverHolds (lattice : TypeLattice) (binding : Identifier)
    (bindTy : HighTypeMd) (pred? : Option StmtExprMd) : Bool :=
  (pred?.bind (catchGuardTestedTypes? binding)).any fun (tys : List HighTypeMd) =>
    tys.all (lattice.unrelatedToCatchBinding bindTy ·)

/-- The type a `catch` clause's body sees its binding (typed `bindTy`) at: what its guard
    admits, the join of the types it tests, where that narrows `bindTy`, and `bindTy`
    otherwise. The clause runs only when its guard holds, and Java types a catch parameter
    so. A guard wider than the binding (`bindTy = A`, guard `c is Base`) does not widen it. -/
def catchClauseBindingType (lattice : TypeLattice) (binding : Identifier)
    (bindTy : HighTypeMd) (pred? : Option StmtExprMd) : HighTypeMd :=
  match pred?.bind (catchGuardTestedTypes? binding) with
  | some tys =>
    match lattice.commonAncestorType tys with
    | some j =>
      if isSubtype lattice j bindTy then j else bindTy
    | none => bindTy
  | none => bindTy

/-- Whether a `catch` clause definitely catches every value of type `ty`.
    An absent guard is a catch-all. -/
private def clauseCatches (lattice : TypeLattice) (c : CatchClause) (ty : HighTypeMd) : Bool :=
  match c.predicate with
  | none => true
  | some p => catchGuardCatches lattice c.binding p ty

/-- `ty`, from the signature of `p`, a method of `owner`, at a call on a receiver of type
    `receiverTy`: `owner`'s type parameters at the receiver's type arguments, and the method's own
    at `tyArgs`, the type arguments Resolution inferred for the call. Both at once: the receiver's
    arguments may name the caller's own type variables, spelled like the method's. -/
private def methodTypeAt (lattice : TypeLattice) (owner : Identifier) (p : Procedure)
    (receiverTy : HighTypeMd) (tyArgs : List HighTypeMd) (ty : HighTypeMd) :
    HighTypeMd :=
  let subst := (p.typeArgs.zip tyArgs).foldl (fun m (a, t) => m.insert a.text t)
    ((lattice.holderSubst? owner receiverTy).getD {})
  -- A type parameter that Resolution could not infer, or of `owner` that the receiver does not
  -- supply, as a bare `Holder` does, is not known here.
  if (tvarIdents ty.val).any (!subst.contains ·.text) then { ty with val := .Unknown }
  else substTypeVars subst ty

/-- `computeExprType`, with a generic composite's field or method result read at its holder's
    type arguments, and a method's result at its own as well. -/
private def exprTypeAt (model : SemanticModel) (lattice : TypeLattice) : StmtExprMd → HighTypeMd :=
  computeExprTypeWith (some lattice) model

/-- Whether `stmt` *definitely* completes abruptly — every path through it ends
    in a `return`, a `throw`, or an `exit` that leaves it — so a completion left
    pending by a `try` body or handler cannot survive past it (Java JLS §14.20.2 /
    C#: the `finally`'s own abrupt completion supersedes it, which is what
    `EliminateExceptions` lowers).

    A sound under-approximation: anything it cannot prove abrupt is `false`, so
    the caller stays conservative. `opened` carries the labels of blocks opened
    within `stmt`, which is what distinguishes an `exit` that leaves it from one
    that merely jumps ahead inside it; the top-level entry point starts empty. -/
private def alwaysCompletesAbruptlyIn (opened : List String) (stmt : StmtExprMd) : Bool :=
  match _h : stmt.val with
  | .Return _ => true
  | .Throw _ => true
  -- An `exit` completes the statement abruptly only when it *leaves* it: a jump
  -- to a label opened inside just skips ahead within it. (`EliminateExceptions`
  -- unwinds a leaving `exit` through the `finally` arms it crosses, dropping the
  -- pending completion exactly as a `return`/`throw` would.)
  | .Goto label _ => !opened.contains label
  -- Statements after an unconditional terminator are unreachable, so a block is
  -- abrupt as soon as any of its statements is, unless a jump reaches a later one.
  | .Block stmts label _ _ =>
    let inner := match label with | some l => l :: opened | none => opened
    stmts.attach.zipIdx.any (fun (⟨s, _⟩, i) => alwaysCompletesAbruptlyIn inner s
      && !(stmts.drop (i + 1)).any (fun t => !(statementLabels t).isEmpty))
  | .IfThenElse _ t (some e) =>
    alwaysCompletesAbruptlyIn opened t && alwaysCompletesAbruptlyIn opened e
  | _ => false
  termination_by sizeOf stmt
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt stmt; rw [_h] at hsz)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

private def alwaysCompletesAbruptly (stmt : StmtExprMd) : Bool :=
  alwaysCompletesAbruptlyIn (blockLabels stmt) stmt

/-- Over-approximate the exception types (each with a source location) that can escape the
    resolved `expr` uncaught: the types of the values it throws and the thrown types of the
    procedures it calls, both at the call: at the instantiation a static call records, and for a
    method, at its receiver's type arguments and at the type arguments it records. A generic
    thrower's `throws (e: S)` names its own `S`, which means nothing at a call to
    it.

    `throwsOf` gives a callee's thrown type: its declared `throwsType`, or for `inferThrows` the
    type inferred so far.

    Expression forms not matched below (casts, type tests, field reads, compound assignments, …)
    contribute every throwing call and `throw` nested in them, without regard to any `try` inside,
    which over-approximates. -/
private def thrownTypesWith (model : SemanticModel) (lattice : TypeLattice)
    (throwsOf : Procedure → Option HighTypeMd) (expr : StmtExprMd) :
    List (HighTypeMd × FileRange) :=
  let calleeThrows (callee : Identifier) (atCall : HighTypeMd → HighTypeMd) (src : FileRange) :
      List (HighTypeMd × FileRange) :=
    match model.get callee with
    | .staticProcedure p | .instanceProcedure _ p =>
      ((throwsOf p).map fun t => (atCall t, src)).toList
    | _ => []
  let thrownReceiverType (e : StmtExprMd) : HighTypeMd :=
    castReceiverType lattice (exprTypeAt model lattice e)
  let atMethodCall (target : StmtExprMd) (callee : Identifier) (tyArgs : List HighTypeMd)
      (ty : HighTypeMd) : HighTypeMd := match model.get callee with
    | .instanceProcedure owner p =>
      methodTypeAt lattice owner p (thrownReceiverType target) tyArgs ty
    | _ => ty
  -- Recursive descents go through `attach` (and named discriminant equations) so
  -- each child carries the membership/shape proof the termination argument needs.
  match _h : expr.val with
  | .Throw e =>
    -- Also recurse into the operand: a throwing call inside it (e.g. `throw f()`
    -- where `f` throws) escapes too.
    (thrownReceiverType e, expr.source) :: thrownTypesWith model lattice throwsOf e
  | .Call none callee args tyArgs =>
    calleeThrows callee (typeAtCall model callee tyArgs) expr.source
      ++ args.attach.flatMap (fun ⟨a, _⟩ => thrownTypesWith model lattice throwsOf a)
  | .Call (some target) callee args tyArgs =>
    calleeThrows callee (atMethodCall target callee tyArgs) expr.source
      ++ thrownTypesWith model lattice throwsOf target
      ++ args.attach.flatMap (fun ⟨a, _⟩ => thrownTypesWith model lattice throwsOf a)
  | .Try body catches finally? =>
    let bodyEsc := thrownTypesWith model lattice throwsOf body
    let uncaught := bodyEsc.filter (fun p => !catches.any (fun c => clauseCatches lattice c p.1))
    -- `EliminateExceptions` drops a handler whose binding is `Unknown`, so its throws never happen.
    let handlersEsc := catches.attach.flatMap fun ⟨c, _⟩ =>
      if c.bindingType.val matches .Unknown then []
      else thrownTypesWith model lattice throwsOf c.body
    let finallyEsc := match _hf : finally? with
      | some f => thrownTypesWith model lattice throwsOf f
      | none => []
    -- A `finally` that definitely completes abruptly *supersedes* whatever the
    -- body or a handler left pending, so nothing from them escapes through it
    -- (only the `finally`'s own throws do). Without this the check reports a
    -- spurious escape for e.g. `try { throw e } finally { return }`, whose
    -- `return` provably swallows the exception, and rejects a legal program.
    let finallyAbrupt := match finally? with
      | some f => alwaysCompletesAbruptly f
      | none => false
    if finallyAbrupt then finallyEsc
    else uncaught ++ handlersEsc ++ finallyEsc
  | .Block stmts _ _ _ =>
    stmts.attach.flatMap (fun ⟨s, _⟩ => thrownTypesWith model lattice throwsOf s)
  | .IfThenElse c t e =>
    thrownTypesWith model lattice throwsOf c ++ thrownTypesWith model lattice throwsOf t
      ++ (match _he : e with | some eb => thrownTypesWith model lattice throwsOf eb | none => [])
  | .While c _ _ b _ =>
    thrownTypesWith model lattice throwsOf c ++ thrownTypesWith model lattice throwsOf b
  | .Assign targets value =>
    -- A `Field` target's object expression (`mk()#x := 1`) can throw or call a
    -- throwing procedure, so it escapes exactly like the assigned value does.
    targets.attach.flatMap (fun ⟨t, _⟩ =>
      match _ht : t.val with
      | .Field obj _ => thrownTypesWith model lattice throwsOf obj
      | _ => [])
      ++ thrownTypesWith model lattice throwsOf value
  | .Return vs => vs.attach.flatMap (fun ⟨v, _⟩ => thrownTypesWith model lattice throwsOf v)
  | .ProveBy v pf =>
    thrownTypesWith model lattice throwsOf v ++ thrownTypesWith model lattice throwsOf pf
  | _ =>
    collectStmtExprList (fun n => match n.val with
      | .Call none callee _ tyArgs => calleeThrows callee (typeAtCall model callee tyArgs) n.source
      | .Call (some target) callee _ tyArgs =>
        calleeThrows callee (atMethodCall target callee tyArgs) n.source
      | .Throw e => [(thrownReceiverType e, n.source)]
      | _ => []) expr
  termination_by sizeOf expr
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt expr; rw [_h] at hsz)
    all_goals (try have hcatch := CatchClause.sizeOf_body_lt ‹_›)
    all_goals (try term_by_mem)
    -- Descent into a `Field` assignment target's object expression: the target is
    -- a member of `targets` and the object is smaller than the target.
    all_goals (try (
      have hobj := Variable.sizeOf_field_target_lt_of_eq _ht
      have hmem := List.sizeOf_lt_of_mem ‹_›
      simp at hsz
      omega))
    all_goals (try (simp_all; omega))

/-- `thrownTypesWith`, reading each callee's thrown type from its declared `throwsType`. -/
private def thrownTypes (model : SemanticModel) (lattice : TypeLattice) (expr : StmtExprMd) :
    List (HighTypeMd × FileRange) :=
  thrownTypesWith model lattice (·.throwsType) expr

/-- The `thrownTypesWith` that the escape checks see. A type that MENTIONS a type
    variable (a poly `throws (e:T)` or `throws Box<T>` called at the enclosing procedure's own
    `T`, via `mentionsTVar`) is dropped: at the initial resolution `T` is not concrete, so the
    escape is deferred to the post-mono re-resolution, where the clone's throws type is concrete
    and genuinely checkable (the un-gated `validateExceptionEscapes` in
    `resolve`). With `keepTVars`, such types are kept, so `inferThrows` can tell that it cannot
    infer them. -/
public def exceptionEscapesWith (model : SemanticModel) (lattice : TypeLattice)
    (throwsOf : Procedure → Option HighTypeMd) (expr : StmtExprMd) (keepTVars : Bool := false) :
    List (HighTypeMd × FileRange) :=
  (thrownTypesWith model lattice throwsOf expr).filter (keepTVars || !mentionsTVar ·.1.val)

/-- `exceptionEscapesWith`, reading each callee's thrown type from its declared `throwsType`. -/
private def exceptionEscapes (model : SemanticModel) (lattice : TypeLattice)
    (expr : StmtExprMd) : List (HighTypeMd × FileRange) :=
  exceptionEscapesWith model lattice (·.throwsType) expr

/-- Whether `n` is one of the enclosing entity's type parameters, by binder: matching on text would
    accept a callee's own parameter that happens to be spelled like one of ours. -/
private def tvarInScope (scope : Scope) (n : Identifier) : Bool :=
  match scope.get? n.text with
  | some (defId, .typeParameter _) => n.uniqueId == some defId
  | _ => false

/-- A call's instantiation: the callee's parameter and result types, each of its type
    parameters replaced by a fresh inference variable. -/
private structure CallInstance where
  /-- Each type parameter's inference variable, by parameter name. -/
  metas : Std.HashMap String HighTypeMd
  /-- The type parameters, in the callee's order. -/
  order : List String
  params : List HighTypeMd
  result : HighTypeMd
  /-- STOPGAP: the procedure called, which `bareTypeParameterStopgap` reads. -/
  stopgapCallee? : Option Procedure := none

/-- Instantiate a call: a fresh inference variable for each type parameter. A type parameter
    spelled `.UserDefined`, as in a datatype's stored constructor arguments, is replaced too.

    Unless two of `typeParams` share a name: a method's own `T` beside its composite's, which
    `LiftInstanceProcedures` puts in one list, where the re-resolution reports the clash as a
    duplicate definition. Such a call reads each type parameter as `Unknown` and so reports nothing
    of its own. -/
private def instantiateCall (typeParams : List Identifier) (params : List HighTypeMd)
    (result : HighTypeMd) (source : FileRange) (stopgapCallee? : Option Procedure := none)
    : ResolveM CallInstance := do
  let order := typeParams.map (·.text)
  let metas ← if order.eraseDups.length == order.length then
      typeParams.foldlM (fun vars tp => do
        let n := (← get).inferVarCount
        modify fun s => { s with inferVarCount := n + 1 }
        pure (vars.insert tp.text { val := .TVar { text := inferVarName tp.text n, source }, source }))
        {}
    else pure (unknownSubst typeParams)
  pure { metas, order, params := params.map (substTypeVars metas), result := substTypeVars metas result,
         stopgapCallee? }

/-- `byParam`, a type for each of some of `inst`'s type parameters, keyed by their inference
    variables instead. -/
private def CallInstance.atInferVars (inst : CallInstance) (byParam : Std.HashMap String HighTypeMd) :
    Std.HashMap String HighTypeMd :=
  byParam.fold (fun m p t => match inst.metas.get? p with
    | some ⟨.TVar v, _⟩ => m.insert v.text t
    | _ => m) {}

/-- STOPGAP: Java type variables stand for non-null types, which Laurel cannot state, so a type
    parameter `T` that a non-`external` procedure declares as a whole parameter type is never bound
    to `NullableRef<X>`: `ty`, offered as evidence for `T`, becomes `X`, and the argument is passed
    through `$nullableRefValue`, with its "the reference is not null" obligation. `external`
    procedures are exempt only because the prelude's `$eq`/`$neq` need `T := NullableRef<_>`;
    `external` is a proxy for "has no bound". TO REMOVE: once bounded type parameters exist
    (`procedure f<T extends B>`), have the Java front end write `T extends java.lang.Object` on
    every type parameter and make inference reject candidates outside the bound; then delete this
    function, its use sites, the `external` test and the `bareTypeParameterStopgap_*` tests. See
    /home/rwillems/repos/Laurel-bounded-type-parameters-agent-prompt.md. -/
private def bareTypeParameterStopgap (ctx : TypeLattice) (inst : CallInstance) (typeVar : String)
    (ty : HighTypeMd) : HighTypeMd :=
  match inst.stopgapCallee? with
  | none => ty
  | some proc =>
    let bare := inst.params.any fun p => match p.val with
      | .TVar r => r.text == typeVar
      | _ => false
    match (ctx.unfold ty).val with
    | .Applied base [payload] =>
      match base.val with
      | .UserDefined n => if bare && !proc.body.isExternal && n.text == "NullableRef" then payload else ty
      | _ => ty
    | _ => ty

/-- STOPGAP: see bareTypeParameterStopgap. -/
private def bareTypeParameterStopgapArg (ctx : TypeLattice) (inst : CallInstance)
    (param argTy : HighTypeMd) : HighTypeMd :=
  match param.val with
  | .TVar r => bareTypeParameterStopgap ctx inst r.text argTy
  | _ => argTy

/-- STAGE 1 of a call: what the expected type says about its inference variables, before the
    arguments are resolved, so they can be handed slots (`argSlot`). Hints only: `solveCall` ranks
    the arguments first.

    A hint may mention a type variable and must be kept: in `mapRemove`, `update(m, k,
    $MapAbsent())` learns `V2 := $MapEntry V` from it, which tells `$MapAbsent()` what it builds.
    Both sides are unfolded, since `mapEmpty` returns the alias `Map<K,V>`. -/
private def expectedHints (ctx : TypeLattice) (inst : CallInstance)
    (expected? : Option HighTypeMd) : Std.HashMap String HighTypeMd :=
  match expected? with
  | none => {}
  | some exp =>
    (solveInferVars (ctx.unfold inst.result).val (ctx.unfold exp).val).fold
      -- STOPGAP: see bareTypeParameterStopgap
      (fun m k v => m.insert k (bareTypeParameterStopgap ctx inst k { val := v, source := exp.source })) {}

/-- Which of `tyName` and its ancestors declares the method `callee`: the most specific one, unless
    unrelated ones do. -/
private def methodDeclarer (tyName : String) (callee : Identifier) : ResolveM MemberResolution := do
  let s ← get
  let declares := fun n => s.scope.contains (containerScopedName (mkId n) callee).text
  return s.typeLattice.resolveInheritedMember tyName declares

/-- The arguments' evidence about a call's inference variables, reconciled by `callSiteTypeSubst`,
    with the conflicts it found. -/
private def argEvidence (ctx : TypeLattice) (params argTys : List HighTypeMd)
    : ResolveM (Std.HashMap String HighTypeMd × List (String × HighTypeMd × HighTypeMd)) := do
  let (subst, conflicts) :=
    callSiteTypeSubst ctx (tvarInScope (← get).scope) (← params.mapM zonkType) argTys
  -- Only an inference variable is solved. A solution may put a type variable of the caller's in a
  -- parameter (a receiver's `Box<U>` fixes `self: Box<?T>` at `?T := U`), and that one is fixed.
  pure (subst.filter fun k _ => isInferVarName k, conflicts.filter (isInferVarName ·.1))

/-- STAGE 2 of a call: the slot an argument is handed, its parameter unfolded with what is known
    so far (`working`, over the expected type's `hints`), so a nested call can infer from it: in
    `mapConst(mapConst(false))` only the outer expected type fixes the inner call's `K`.

    A bare type variable is withheld: it solves nothing and perturbs how generated exceptional code
    resolves. So is a bare `Unknown`: as an expected type it silences the nested call's
    diagnostics. -/
private def argSlot (ctx : TypeLattice) (hints working : Std.HashMap String HighTypeMd)
    (param : HighTypeMd) : ResolveM (Option HighTypeMd) := do
  -- Only the parameter's own variables are looked up, so a call with many type parameters is
  -- linear here; `working` wins over `hints`.
  let param' := ctx.unfold param
  let known := (tvarIdents param'.val).foldl (init := ({} : Std.HashMap String HighTypeMd)) fun acc r =>
    match working.get? r.text <|> hints.get? r.text with
    | some t => acc.insert r.text t
    | none => acc
  let slot ← zonkType (substTypeVars known param')
  pure (if slot.val matches .TVar _ | .Unknown then none else some slot)

/-- The expected type as EXACT evidence, paired with the result, unless the result is `Unknown`,
    several outputs, or a bare type variable; for the last it is only an upper bound (see
    `solveCall`). -/
private def exactExpected (ctx : TypeLattice) (inst : CallInstance) (expected? : Option HighTypeMd)
    : List (HighTypeMd × HighTypeMd) :=
  match expected? with
  | some exp =>
    if (ctx.unfold inst.result).val matches .TVar _ | .Unknown | .MultiValuedExpr _ then []
    else [(inst.result, exp)]
  | none => []

private def castInferenceArgTy (ctx : TypeLattice) (pTy aTy : HighTypeMd) : HighTypeMd :=
  let fitsNatively := match coerce ctx aTy pTy with
    | some (.implicitCast ..) | none => false
    | some _ => true
  if !mentionsTVar pTy.val || fitsNatively then aTy else
  let d := (ctx.unfold pTy).val
  let a' := (ctx.unfold aTy).val
  let lifted := match callSiteAncestorLift? ctx d a' with
    | some anc => anc.val
    | none => a'
  if (matchTypeArg d lifted {}).isSome then aTy else
  match (ctx.implicitCastsFrom aTy).find? fun (_, _, out) =>
      (matchTypeArg d (ctx.unfold out).val {}).isSome with
  | some (_, _, out) => out
  | none => aTy

/-- `argEvidence` of the parameter-argument pairs `paired` with the exact expected type `exact`,
    and the conflicts of `alone`, `paired`'s own, that `exact` does not settle; one only `exact`
    adds is left to the mismatch against the expected type. An expected type that mentions a raw
    generic or `Unknown` (`mentionsGradual`), such as a `Cell<Box>` with `Box` raw, settles none,
    at any of its positions: a raw generic in a declared type stops `MonomorphizeComposites`. -/
private def evidenceWithExpected (ctx : TypeLattice) (paired exact : List (HighTypeMd × HighTypeMd))
    (alone : List (String × HighTypeMd × HighTypeMd))
    : ResolveM (Std.HashMap String HighTypeMd × List (String × HighTypeMd × HighTypeMd)) := do
  let all := paired ++ exact
  let (subst, conflicts) ← argEvidence ctx (all.map (·.1)) (all.map (·.2))
  if exact.any (mentionsGradual ctx ·.2) then return (subst, alone)
  pure (subst, conflicts.filter fun (n, _, _) => alone.any (·.1 == n))

/-- STAGE 3 of a call: solve its inference variables, first from the arguments (`argEvidence`: a
    `Dog` and an `Animal` give `Animal`, a `Dog` and a `Cat` conflict), then from the inference
    variables the arguments' own types carry, then from the expected type. Returns the conflicts.

    At a bare `T` the expected type is only an upper bound, so the arguments win: `var a: Animal :=
    identity(aDog)` keeps `T := Dog`. Under a type constructor the result must equal it, so it is
    evidence alongside the arguments: `var m: Map<int, Animal> := mapSet(m0, 1, aDog)` binds
    `V := Animal`. An expected type that conflicts with the arguments is set aside; the mismatch
    against it is reported instead.

    An argument that fits its parameter only through an implicit cast is evidence at the cast's
    output (`castInferenceArgTy`): a `C` at a `NullableRef<?T>` gives `?T := C`. `forced` solves
    what the arguments leave open before the expected type does: a constructor's explicit type
    arguments. -/
private def solveCall (inst : CallInstance) (argTys : List HighTypeMd)
    (expected? : Option HighTypeMd) (source : FileRange)
    (forced : Std.HashMap String HighTypeMd := {})
    : ResolveM (List (String × HighTypeMd × HighTypeMd)) := do
  let ctx := (← get).typeLattice
  let exact := exactExpected ctx inst expected?
  let params ← inst.params.mapM zonkType
  -- STOPGAP: see bareTypeParameterStopgap
  let argTys := ((inst.params.zip params).zip argTys).map (fun ((declared, p), a) =>
      castInferenceArgTy ctx p (bareTypeParameterStopgapArg ctx inst declared a)) ++
    argTys.drop params.length
  let paired := inst.params.zip argTys
  let alone ← argEvidence ctx (paired.map (·.1)) (paired.map (·.2))
  unless forced.isEmpty do
    recordInferSolutions (forced.fold (fun m k v => if alone.1.contains k then m else m.insert k v.val) {})
      source
  let (argSubst, conflicts) ← evidenceWithExpected ctx paired exact alone.2
  recordInferSolutions (argSubst.fold (fun m k v => m.insert k v.val) {}) source
  let mut sols : Std.HashMap String HighType := {}
  for (p, a) in paired do
    sols := solveInferVars (← zonkType p).val a.val sols
  if let some exp := expected? then
    -- STOPGAP: see bareTypeParameterStopgap
    sols := (solveInferVars (ctx.unfold (← zonkType inst.result)).val (ctx.unfold exp).val).fold
      (fun m k v => if m.contains k then m
        else m.insert k (bareTypeParameterStopgap ctx inst k { val := v, source := exp.source }).val) sols
  recordInferSolutions sols source
  pure (conflicts.map fun (n, a, b) => (inferVarParam n, a, b))

/-- Check each argument at a parameter that mentions an inference variable, which
    `Synth.callArgs` synthesized, against it, the solutions applied: a `Set<int>` for a `Box<T>`
    binds nothing and is rejected here. Not after a conflict, whose losing argument
    would only restate it ("cannot pass 'real' as the 'int' parameter of '$eq'" beside "cannot
    compare 'int' with 'real'"). An argument that fits only through an implicit cast is passed
    through it. Returns whether every argument passed, and the arguments. -/
private def checkCallArgs (callee : String) (args : List (StmtExprMd × HighTypeMd))
    (params : List HighTypeMd) : ResolveM (Bool × List (StmtExprMd × HighTypeMd)) := do
  let ctx := (← get).typeLattice
  let mut ok := true
  let mut checked : List (StmtExprMd × HighTypeMd) := []
  for ((a, aTy), p) in args.zip params do
    if mentionsInferVar p.val then
      let aTy' ← zonkType aTy
      let p ← zonkType p
      match coerce ctx aTy' p with
      | some (.implicitCast castProc castTyArgs) =>
        checked := checked ++ [(← implicitCastCall castProc castTyArgs a, aTy)]
      | _ =>
        unless isConsistentSubtype ctx aTy' p do
          match ctx.ambiguousImplicitCast? aTy' p with
          | some names => reportAmbiguousCast a.source aTy' (some p) names
          | none =>
            -- At the argument: a variable's type would point at its declaration.
            let diag := diagnosticFromSource a.source
              s!"cannot pass '{formatType aTy'}' as the '{formatType p}' parameter of '{callee}'"
            modify fun s => { s with errors := s.errors.push diag }
          ok := false
        checked := checked ++ [(a, aTy)]
    else
      checked := checked ++ [(a, aTy)]
  return (ok, checked ++ args.drop checked.length)

/-- The type parameters a call left open, each with its inference variable: not solved yet. One
    solved to another call's open variable is that call's to report. -/
private def openTypeParams (inst : CallInstance) : ResolveM (List (String × String)) := do
  let sols := (← get).inferSolutions
  pure (inst.order.filterMap fun p => match inst.metas.get? p with
    | some ⟨.TVar v, _⟩ => if sols.contains v.text then none else some (p, v.text)
    | _ => none)

/-- Report the type parameters a call left open (`openTypeParams`) when the root ends, unless a
    later argument, the enclosing call or the statement solves them first. -/
private def deferCannotInfer (callee : String) (openParams : List (String × String))
    (hasExpected : Bool) (source : FileRange) : ResolveM Unit := do
  unless openParams.isEmpty do
    modify fun s =>
      { s with pendingCannotInfer :=
          { callee, openParams, hasExpected, source } :: s.pendingCannotInfer }

/-- Report each type parameter that different arguments pinned to inconsistent types. This is
    what makes `1 == true` an error: `$eq<T>(x: T, y: T)` feeds both operands into the same `T`.
    Reported as the operator for `$eq`/`$neq`, whose reserved names the user never wrote. -/
private def reportConflicts (callee : String) (conflicts : List (String × HighTypeMd × HighTypeMd))
    (source : FileRange) : ResolveM Unit := do
  let opName? : Option String :=
    if callee == Operation.Eq.procName then some "=="
    else if callee == Operation.Neq.procName then some "!=" else none
  for (name, t1, t2) in conflicts.reverse do
    let msg := match opName? with
      | some op => s!"cannot compare '{formatType t1}' with '{formatType t2}' using '{op}'"
      | none =>
        s!"cannot infer type argument '{name}' of '{callee}': "
          ++ s!"'{formatType t1}' and '{formatType t2}' disagree"
    modify fun s => { s with errors := s.errors.push (diagnosticFromSource source msg) }

/-- The instantiation a call records, in its callee's parameter order: nothing while a parameter
    is missing or still `Unknown`, which slips through every consistency check but is missing
    information, not a type. `mapConst(<?>)` would record `Unknown` as its value type and leave the
    hole unresolved past hole elimination; the re-resolution after hole inference records it.

    Recorded so a downstream pass reads it off the node: `MonomorphizeComposites` clones the callee
    at it, `LaurelToCoreSchemaPass` needs it for the external generic primitives, and a pass that
    introduces a local for a call declares the local at it (`typeAtCall`). An open parameter is
    recorded as its inference variable, which the enclosing call's solution replaces; a type
    variable of the enclosing generic body is substituted on each clone. -/
private def recordedTypeArgs (subst : Std.HashMap String HighTypeMd) (params : List String) :
    List HighTypeMd :=
  match params.mapM (subst[·]?) with
  | some tys => if tys.any (mentionsUnknown ·.val) then [] else tys
  | none => []

/-- STAGE 3 and every check after it, for every call path; an instance call's receiver is the
    argument for `self`. `owner` names whose type parameters are inferred (a constructor's
    datatype). Returns the arguments, solutions applied, the instantiation to record over `record`
    (`recordedTypeArgs`; none where the arguments conflict, whose solutions carry an arbitrary
    winner) and the result type.

    "Cannot infer" is left out when the call already has a diagnostic (a conflict or a rejected
    argument), which it would only bury; once an error is reported, for a parameter that an
    `Unknown` argument's parameter mentions, or at an `Unknown` expected type, one that any input or
    output mentions; for an ambiguous diamond
    (`callSiteLiftAmbiguous`), which `MonomorphizeComposites.settleCallNode` reports; and when
    `quiet`. `forced` is `solveCall`'s. -/
private def finishCall (callee owner : String) (inst : CallInstance)
    (args : List (StmtExprMd × HighTypeMd))
    (expected? : Option HighTypeMd) (quiet : Bool) (source : FileRange)
    (record : List String := inst.order) (forced : Std.HashMap String HighTypeMd := {})
    : ResolveM (List StmtExprMd × List HighTypeMd × HighTypeMd) := do
  let argTys := args.map (·.2)
  let conflicts ← solveCall inst argTys expected? source forced
  reportConflicts owner conflicts source
  let (argsOk, args) ← if conflicts.isEmpty then checkCallArgs callee args inst.params
    else pure (false, args)
  let ctx := (← get).typeLattice
  let ambiguous := (inst.params.zip argTys).any fun (p, a) =>
    callSiteLiftAmbiguous ctx (ctx.unfold p).val (ctx.unfold a).val
  if argsOk && !quiet && !ambiguous then
    let openParams ← openTypeParams inst
    -- Once any error is reported, an `Unknown` is not reported against, as it may be that error's:
    -- a parameter that an `Unknown` argument's parameter mentions, as `T` of `same2<T>(a: Set<T>, b: Set<T>)` at
    -- `same2(nope, setEmpty())`, and at an `Unknown` expected type, as after `var x: Undeclared`,
    -- one that any input or output mentions. Otherwise every open parameter is reported, beside a
    -- hole too (`T` of `k4<T, U>(x: Opt<T>, y: U): T` at `k4(<?>, 1)`); unreported, it would reach
    -- Core undetermined.
    let errorReported := (← get).errors.any (·.kind != .warning)
    let atUnknown := errorReported && expected?.any (·.val matches .Unknown)
    let openParams := openParams.filter fun (_, v) =>
      !(errorReported && (inst.params.zip argTys).any (fun (p, a) => a.val matches .Unknown && mentionsTVarNamed v p.val)) &&
      !(atUnknown && (inst.result :: inst.params).any (mentionsTVarNamed v ·.val))
    deferCannotInfer owner openParams expected?.isSome source
  let subst ← inst.metas.toList.foldlM (fun acc (k, v) => do pure (acc.insert k (← zonkType v))) {}
  -- An argument whose type mentions no SOLVED inference variable has nothing to zonk: the calls
  -- inside it zonked their own arguments already, and what is still open there is still open.
  let sols := (← get).inferSolutions
  return (← args.mapM (fun (a, t) =>
      if (tvarIdents t.val).any (fun v => isInferVar v && sols.contains v.text) then zonkExpr a
      else pure a),
    if conflicts.isEmpty then recordedTypeArgs subst record else [],
    ← zonkType inst.result)

-- The `h : exprMd.val = .Foo args ...` parameters on the recursive helpers
-- look unused to the linter, but each one is referenced by that helper's
-- `decreasing_by` tactic to relate `sizeOf args` to `sizeOf exprMd`.

/-- A local declared without a type, not yet assigned: the id it resolved to. -/
private def untypedLocal? (target : VariableMd) : ResolveM (Option Nat) := do
  match target.val with
  | .Local ref =>
    let s ← get
    let id? := ref.uniqueId <|> (s.scope.get? ref.text).map (·.1)
    pure (id?.filter s.untypedDecls.contains)
  | _ => pure none

/-- Give a local declared without a type the type `ty` of its first assignment. -/
private def inferUntypedLocal (id : Nat) (ref : Identifier) (ty : HighTypeMd) : ResolveM Unit :=
  modify fun s =>
    let node : ResolvedNode := .var ref ty
    -- Through `bindScope`, so that leaving the scope this runs in restores the entry.
    let s := match s.scope.get? ref.text with
      | some (defId, _) => if defId == id then s.bindScope ref.text (id, node) else s
      | none => s
    { s with
      untypedDecls := s.untypedDecls.erase id
      inferredDecls := s.inferredDecls.insert id ty
      idToNode := s.idToNode.insert id node }

/-- (Var-Declare) without a type: the local takes the type of its first assignment
    (`finishUntypedDecls`). -/
private def declareLocal (param : Parameter?) (source : FileRange) : ResolveM StmtExprMd := do
  match param.type with
  | some ty =>
    let ty' ← resolveHighType ty
    let name' ← defineNameCheckDup param.name (.var param.name ty')
    pure { val := .Var (.Declare ⟨name', some ty'⟩), source := source }
  | none =>
    let unknown : HighTypeMd := { val := .Unknown, source := source }
    let name' ← defineNameCheckDup param.name (.var param.name unknown)
    modify fun s => match name'.uniqueId with
      | some id => { s with untypedDecls := s.untypedDecls.insert id (source, param.name.text) }
      | none => s
    pure { val := .Var (.Declare ⟨name', some unknown⟩), source := source }

/-- Whether an assignment synthesizes its value to type a target: an unannotated
    declaration, an untyped stack push without a joined type, or a local declared
    without a type and not yet assigned. -/
private def synthesizesValue (targets : List VariableMd) (pushHint? : Option HighTypeMd) : ResolveM Bool := do
  pure (assignNeedsInference targets pushHint? || (← targets.mapM untypedLocal?).any Option.isSome)

/-- Resolve an assigned local and give its type; a local declared without a type takes
    the type `compTy` of the value its first assignment stores. -/
private def resolveLocalTarget (ref : Identifier) (source : FileRange) (compTy : Option HighTypeMd) :
    ResolveM (Identifier × HighTypeMd) := do
  let ref' ← resolveRef ref source
  if let (some id, some t) := (← untypedLocal? ⟨.Local ref', source⟩, compTy) then
    inferUntypedLocal id ref' t
  pure (ref', ← getVarType ref')

/-- Write the types inferred for locals declared without one into their declarations,
    and report those never assigned. -/
private def finishUntypedDecls (body : StmtExprMd) : ResolveM StmtExprMd := do
  let s ← get
  for (_, (source, name)) in s.untypedDecls.toList do
    reportUninferred source name
  let inferred := s.inferredDecls
  modify fun s => { s with untypedDecls := {}, inferredDecls := {} }
  let patched := mapStmtExpr (fun n => match n.val with
    | .Var (.Declare ⟨name, _⟩) =>
      match name.uniqueId.bind inferred.get? with
      | some ty => ⟨.Var (.Declare ⟨name, some ty⟩), n.source⟩
      | none => n
    | _ => n) body
  pure (if (collectStmtExprList unannotatedDeclares patched).isEmpty then patched else body)

/-- `Γ ⊢ LiteralInt n ⇒ TInt` -/
def Synth.litInt (v : Int) (source : FileRange) : StmtExpr × HighTypeMd :=
  (.LiteralInt v, { val := .TInt, source := source })

/-- `Γ ⊢ LiteralBool b ⇒ TBool` -/
def Synth.litBool (v : Bool) (source : FileRange) : StmtExpr × HighTypeMd :=
  (.LiteralBool v, { val := .TBool, source := source })

/-- `Γ ⊢ LiteralString s ⇒ TString` -/
def Synth.litString (v : String) (source : FileRange) : StmtExpr × HighTypeMd :=
  (.LiteralString v, { val := .TString, source := source })

/-- `Γ ⊢ LiteralDecimal d ⇒ TReal` -/
def Synth.litDecimal (v : StrataDDM.Decimal) (source : FileRange) : StmtExpr × HighTypeMd :=
  (.LiteralDecimal v, { val := .TReal, source := source })

/-- `Γ ⊢ LiteralBv v (width := n) ⇒ TBv n` — a bitvector literal's type is
    fixed by its declared width. -/
def Synth.litBv (v : Nat) (width : Nat) (source : FileRange) : StmtExpr × HighTypeMd :=
  (.LiteralBv v width, { val := .TBv width, source := source })

-- ### Variables

/-- (Var-Local)
    ```
    Γ(x) = T
    ──────────────────────
    Γ ⊢ Var (.Local x) ⇒ T
    ```
    Resolves `ref` against the lexical scope and reads its declared type. -/
def Synth.varLocal (ref : Identifier) (source : FileRange) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let ref' ← resolveRef ref source
  let ty ← getVarType ref
  pure (.Var (.Local ref'), ty)

/-- (Var-Declare)
    ```
    x ∉ dom(Γ)                                       (annotated, type = some T_x)
    ────────────────────────────────────────────────────
    Γ ⊢ Var (.Declare x (some T_x)) ⇒ TVoid ⊣ Γ, x : T_x

    x ∉ dom(Γ)                                       (Var-Declare-Infer, type = none)
    ────────────────────────────────────────────────────
    Γ ⊢ Var (.Declare x none) ⇒ TVoid ⊣ Γ, x : Unknown
    ```
    `⊣ Γ, x : T_x` records that the surrounding scope is extended with
    the new binding for the remainder of the enclosing block. The
    declaration itself does no work other than registering `x : T_x`,
    and yields no value, so it synthesizes `TVoid`.

    When the annotation is absent (`type = none`, i.e. surface `var x`),
    there is *neither* an annotation *nor* an initializer to read a type
    from — `var x := e` is handled in `Synth.declInfer`/`Check.declInfer` by
    synthesizing `e` — so this rule emits a "cannot infer a type"
    diagnostic (binding `x : Unknown`, so that later uses of `x` do not
    cascade further type errors). Either way the node is rewritten to a
    fully-typed `Declare x (some T)`, so no `none` annotation survives
    resolution.

    `x ∉ dom(Γ)` is a soft side condition, not a hard premise: when `x`
    is already bound in the current scope, `defineNameCheckDup` emits a
    `"Duplicate definition '<x>' is already defined in this scope"`
    diagnostic and still extends the scope — but with an *unresolved*
    placeholder rather than `x : T_x`, so later uses of `x` do not
    cascade further type errors. -/
def Check.varDeclare (param : Parameter?) (source : FileRange) :
    ResolveM StmtExprMd := do
  declareLocal param source


-- ### Control flow

/-- (Goto)
    ```
    l ∈ Γ_lbl
    ───────────────────
    Γ ⊢ Goto l d ⇒ TVoid
    ```
    `exit l` and `goto l` are control-flow terminators — unconditional
    jumps past the end of, or back to the start of, the enclosing labeled
    block. Because they never fall through, they never deliver a value,
    so they synthesize `TVoid`.

    The premise `l ∈ Γ_lbl` requires the target label to name an
    enclosing labeled block; labels live in their own namespace
    (`ResolveState.labelScope`, populated by `Check.block` via
    `withLabel`). Failing that, `l` may name another block of the procedure
    body (`ResolveState.procLabels`): a jump to a block that does not enclose
    it, whose placement `validateJumps` checks. The stack such a jump carries is
    typed at its target (see `enterJumpTarget`). An unknown label is reported
    here as `"label '<l>' is not in scope"`. -/
def Check.goto (target : String) (destination : GotoDestination) (source : FileRange) :
    ResolveM StmtExprMd := do
  let st ← get
  if st.labelScope.contains target then
    if destination matches .blockEnd then
      modify fun s => if s.usesStack then { s with exitStacks := (target, s.stackTypes, s.stackOrigins) :: s.exitStacks } else s
  else if st.procLabels.contains target then
    recordJumpStack target destination source
  else
    let diag := diagnosticFromSource source
      s!"label '{target}' is not in scope"
    modify fun s => { s with errors := s.errors.push diag }
  modify fun s => if s.usesStack then { s with stackTypes := [], stackOrigins := [] } else s
  pure { val := .Goto target destination, source := source }

/-- Cases on whether `ref` resolves to a composite/datatype.
    ```
    ref is a composite or datatype,                (New-Ok)
      or is unresolved, or is absent from Γ
    ──────────────────────────────────────
    Γ ⊢ New ref ⇒ UserDefined ref

    ref resolves to a non-type kind               (New-Fallback)
    ──────────────────────────────────────
    Γ ⊢ New ref ⇒ Unknown
    ```
    When `ref` resolves to a composite or datatype, the type is
    `UserDefined ref` — or, for an explicit instantiation `new C<τ…>`, the
    applied type `Applied (UserDefined ref) [τ…]`, so the type checker and
    `MonomorphizeComposites` see the concrete instantiation (`allocatedType`).
    A bare `new C` carries no type args and
    keeps the plain `UserDefined` type. The `Unknown` fallback fires *only*
    when `ref` resolves to a present definition whose kind is neither
    composite nor datatype (e.g. a variable or procedure name); this
    suppresses cascading errors after the kind diagnostic has already fired.
    An *unresolved* `ref`, or one absent from scope, takes the `UserDefined`
    branch instead — `resolveRef` has already reported the name, so
    re-flagging it here would only duplicate that diagnostic. The explicit
    type args are resolved (so a `.TVar` inside is reclassified and a bad
    arg reported) and their count is checked against the composite's
    declared type-arg arity.

    A bare `new C` for a GENERIC `C` recovers its instantiation from
    `expected?` (`var b: Box<int> := new Box` ⇒ `typeArgs = [int]`), so the
    allocation site carries the concrete arguments the monomorphizer needs
    instead of leaving it to recover them from surrounding context. When
    nothing supplies them it is a resolution error, since an
    un-instantiated generic composite cannot be monomorphized. -/
def Synth.new (ref : Identifier) (typeArgs : List HighTypeMd) (source : FileRange)
    (expected? : Option HighTypeMd := none) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let ref' ← resolveRef ref source
    (expected := #[.compositeType, .datatypeDefinition])
  -- Resolve explicit instantiation arguments (`new Box<int>`) so their type names
  -- get uniqueIds, exactly as `appliedType` does in type position. Empty for a
  -- bare `new C` (the common, pre-existing case).
  let typeArgs' ← typeArgs.mapM resolveHighType
  let s ← get
  -- Arity-check explicit `new C<τ…>` against C's declared type params. `parentExprMap`
  -- holds only COMPOSITES, so this covers a composite `new`; a generic DATATYPE `new`
  -- (`new Bx<int,bool>`) hits the `none` branch and is instead caught downstream fail-loud
  -- (a re-resolution `.StrataBug` after monomorphization), never a wrong-accept. Bare `new C`
  -- carries no args (unchecked — the var's declared type drives it). Without this, surplus
  -- args are silently dropped by the
  -- monomorphizer's `zip`, so `new Box<int,bool>` for `Box<T>` would be over-accepted here.
  unless typeArgs'.isEmpty do
    match s.typeLattice.parentExprMap.get? ref.text with
    | some (declParams, _) =>
      checkTypeArgArity source ref.text declParams.length typeArgs'.length
    | none => pure ()  -- datatype/unresolved: arity deferred to Core
  let kindOk : Bool := match s.scope.get? ref.text with
    | some (_, node) => node.kind == .unresolved ||
        (#[ResolvedNodeKind.compositeType, .datatypeDefinition].contains node.kind)
    | none => true
  -- CHECK DIRECTION for a bare `new C` on a generic composite: take the instantiation from the
  -- expected type when it names the same head. Only when the arity matches, and only for a
  -- composite that actually declares type parameters — a bare `new C` on a non-generic `C` must
  -- stay the plain `UserDefined` it has always been.
  let declParams? := s.typeLattice.parentExprMap.get? ref.text |>.map (·.1)
  let typeArgs' ←
    if !typeArgs'.isEmpty then pure typeArgs'
    else match declParams?, expected? with
      | some declParams, some exp =>
        if declParams.isEmpty then pure typeArgs'
        else match (s.typeLattice.unfold exp).val with
          | .Applied ⟨.UserDefined expHead, _⟩ expArgs =>
            if expHead.text == ref.text && expArgs.length == declParams.length
            then pure expArgs else pure typeArgs'
          | _ => pure typeArgs'
      | _, _ => pure typeArgs'
  -- A generic composite with no instantiation from either source cannot be monomorphized: it
  -- would reach Core as an un-lowered generic application (`genericReachedCoreMsg`) or be boxed
  -- by HeapParameterization with no concrete arguments. Report it at the allocation.
  if typeArgs'.isEmpty && kindOk then
    if let some declParams := declParams? then
      unless declParams.isEmpty do
        let names := String.intercalate ", " (declParams.map (fun p => s!"'{p.text}'"))
        let what := if declParams.length == 1 then "type argument" else "type arguments"
        let diag := diagnosticFromSource source
          s!"cannot infer {what} {names} of '{ref.text}': write the instantiation explicitly \
             (`new {ref.text}<…>`) or annotate the variable it is assigned to"
        modify fun st => { st with errors := st.errors.push diag }
  let ty := if kindOk then allocatedType ref' typeArgs' source
    else { val := HighType.Unknown, source := source }
  pure (.New ref' typeArgs', ty)

/-- (Yield) A bare `yield` evaluates to the value the next `resume` sends back
    in — the enclosing coroutine's first `resumes` binding. `Γ_res` is that type
    (`ResolveState.resumeType`, set by `resolveProcedure`).
    ```
    Γ_res = ρ                    Γ_res = ⊥
    ──────────────────          ──────────────────
    Γ ⊢ Yield ⇒ ρ               Γ ⊢ Yield ⇒ TVoid
    ```
    With no `resumes` the coroutine receives nothing back, so `yield` is `TVoid`;
    a value use (`x := yield`) then correctly fails as "yields no value" rather
    than binding `Unknown`. Coroutine elaboration later replaces `yield` with a
    composite-field read, so this type is consumed only during resolution. -/
def Synth.yield (source : FileRange) : ResolveM (StmtExpr × HighTypeMd) := do
  let ty := ((← get).resumeType).getD { val := .TVoid, source := source }
  pure (.Yield, { ty with source := source })

/-- `Snapshot h` — a lowering artifact that never reaches a resolution pass
    (it is introduced only after resolution is disabled).
    Defined for match totality; it is a statement, so it types as `TVoid`. -/
def Synth.snapshot (label : Identifier) (source : FileRange) : StmtExpr × HighTypeMd :=
  (.Snapshot label, { val := .TVoid, source := source })

/-- Cases on whether `instanceTypeName` is set (i.e., we're inside an
    instance method).

    ```
    Γ.instanceTypeName = some T      (This-Inside)
    ───────────────────────────
    Γ ⊢ This ⇒ UserDefined T

    Γ.instanceTypeName = none        (This-Outside)
    ───────────────────────────
    Γ ⊢ This ⇒ Unknown               (emits "'this' is not allowed outside instance methods")
    ```
    When `instanceTypeName` is set (we're inside an instance method,
    populated on `ResolveState` by `resolveInstanceProcedure` for the
    duration of an instance method body), `This` synthesizes
    `UserDefined T`. With it, `this.field` and instance-method dispatch
    synthesize real types instead of being wildcarded through `Unknown`.
    Otherwise an error is emitted ("'this' is not allowed outside instance
    methods") and the type collapses to `Unknown` to suppress cascading
    errors. -/
def Synth.this (source : FileRange) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let s ← get
  match s.instanceTypeName with
  | some typeName =>
    let typeId : Identifier :=
      match s.scope.get? typeName with
      | some (uid, _) => { text := typeName, uniqueId := some uid, source := source }
      | none => { text := typeName, source := source }
    pure (.This, { val := .UserDefined typeId, source := source })
  | none =>
    let diag := diagnosticFromSource source "'this' is not allowed outside instance methods"
    modify fun s => { s with errors := s.errors.push diag }
    pure (.This, { val := .Unknown, source := source })

-- ### Untyped forms

/-- `Γ ⊢ Abstract ⇒ Unknown` -/
def Synth.abstract (source : FileRange) : StmtExpr × HighTypeMd :=
  (.Abstract, { val := .Unknown, source := source })

/-- `Γ ⊢ All ⇒ Unknown` -/
def Synth.all (source : FileRange) : StmtExpr × HighTypeMd :=
  (.All, { val := .Unknown, source := source })

-- ### ContractOf

/-- (Hole-Some)
    ```
    T_h <: T
    ────────────────────────────
    Γ ⊢ Hole d (some T_h) ⇐ T
    ```
    A typed hole carries the user's annotation `T_h`. The annotation is
    resolved and verified against the surrounding `expected` type via
    subsumption; the resolved annotation is preserved on the node so
    downstream passes (hole elimination) can generate correctly typed
    uninterpreted functions. -/
def Check.holeSome (det : Bool) (ty : HighTypeMd) (expected : HighTypeMd)
    (source : FileRange) : ResolveM StmtExprMd := do
  let ty' ← resolveHighType ty
  checkSubtype source expected ty'
  pure { val := .Hole det (some ty'), source := source }

/-- (Hole-None)
    ```
    ────────────────────────────────────────
    Γ ⊢ Hole d none ⇐ T  ↦  Γ ⊢ Hole d (some T)
    ```
    An untyped hole in check mode records the expected type on the node
    so downstream passes (hole elimination) don't have to infer it
    again. -/
def Check.holeNone (det : Bool) (expected : HighTypeMd) (source : FileRange) :
    StmtExprMd :=
  { val := .Hole det (some expected), source := source }

private def implicitForcedTypeArgs (proc : Procedure) (prior : List HighTypeMd) : Option (List HighTypeMd) :=
  if proc.isImplicit && prior.length == proc.typeArgs.length
      && !prior.any (·.val matches .Unknown) then some prior else none

private def ctorExpectedType (ctx : TypeLattice) (typeName : Identifier) (expected? : Option HighTypeMd) :
    Option HighTypeMd :=
  match expected? with
  | some exp =>
    let namesThis := match highBaseName? (ctx.unfold exp).val with
      | some n => n.text == typeName.text
      | none => false
    if namesThis then some exp
    else (ctx.implicitCastSourceInto typeName.text exp).orElse fun _ => some exp
  | none => none

private def forcedTypeSubst (typeParams : List String) (prior : List HighTypeMd) :
    Std.HashMap String HighTypeMd :=
  if typeParams.length > 0 && typeParams.length == prior.length
      && !prior.any (·.val matches .Unknown) then
    (typeParams.zip prior).foldl (fun m (p, t) => m.insert p t) (∅ : Std.HashMap String HighTypeMd)
  else ∅

private def addMissingBindings (base extra : Std.HashMap String HighTypeMd) : Std.HashMap String HighTypeMd :=
  extra.fold (fun acc name ty => if acc.contains name then acc else acc.insert name ty) base

set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
-- The match of `Synth.resolveStmtExpr` over every `StmtExpr` constructor, with the array arms, exceeds the default budget.
mutual

-- ### Dispatch

/-- Synth-mode resolution: resolve `e` and synthesize its `HighType`,
    written `Γ ⊢ e ⇒ T`. Each constructor with a synthesis rule delegates
    to its rule's helper. Statement-shaped constructs (`While`, `Exit`,
    `Return`, `Assert`, `Assume`, `Var-Declare`) synthesize `TVoid`.

    Synthesis returns a type inferred from the expression itself;
    checking (`Check.resolveStmtExpr`) verifies that the expression has
    a given expected type. The two functions are mutually recursive,
    with termination on a lexicographic measure `(exprMd, tag)` — tag
    `2` for synth, `3` for check, helpers smaller — so that subsumption
    (which calls synth on the *same* expression) can decrease via
    `Prod.Lex.right`.

    `expected?` is the type this expression is being checked against, when
    the caller has one. It is NOT a second checking mode: every rule below
    ignores it except the call rules, which need it to bind a type argument
    that the arguments alone leave undetermined (`setEmpty<T>()` fixes `T`
    from nowhere else), and the check-capable wrappers `IfThenElse`,
    `Block`, `Old`, `OldGuarantee`, `OldRelies` and `ProveBy`, which forward
    it to their value-producing children so a call nested in one sees the
    same slot a direct one would. Subsumption still happens in
    `Check.resolveStmtExpr`, which is the one place that verifies the
    synthesized type against `expected` — passing it here only sharpens
    inference, it never accepts anything extra. -/
def Synth.resolveStmtExpr (exprMd : StmtExprMd)
    (expected? : Option HighTypeMd := none) : ResolveM (StmtExprMd × HighTypeMd) := do
  match h_node: exprMd with
  | AstNode.mk expr source =>
  let (val', ty) ← match h_expr: expr with
  | .LiteralInt v => pure (Synth.litInt v source)
  | .LiteralBool v => pure (Synth.litBool v source)
  | .LiteralString v => pure (Synth.litString v source)
  | .LiteralDecimal v => pure (Synth.litDecimal v source)
  | .LiteralBv v width => pure (Synth.litBv v width source)
  | .Var (.Local ref) => Synth.varLocal ref source
  | .Var (.Stack _) => Synth.stackRead source
  | .IncrDecr mode op target =>
    Synth.incrDecr exprMd mode op target source (by rw [h_node, h_expr])
  | .CompoundAssign op target rhs =>
    Synth.compoundAssign exprMd op target rhs source (by rw [h_node, h_expr])
  | .Var (.Field target fieldName) =>
    Synth.varField exprMd target fieldName source (by rw [h_node, h_expr])
  | .Var (.ArrayElement ..) | .NewArray .. | .ArrayLength _ => Synth.array exprMd source
  -- (Decl-Synth) `var x := e`: a sole unannotated declaration target with an
  -- initializer is handled specially so the binding's type is recovered from
  -- the synthesized RHS. All other assignment shapes go to `Synth.assign`.
  | .Assign [⟨.Declare ⟨name, none⟩, vs⟩] value =>
    Synth.declInfer exprMd name vs value source (by rw [h_node, h_expr])
  | .Assign targets value =>
    if let some order := stackPermutation targets value then Synth.stackPermute targets value order source
    else stackPushType targets source <$> Synth.assign exprMd targets value source (by rw [h_node, h_expr])
  | .PureFieldUpdate target fieldName newVal =>
    Synth.pureFieldUpdate exprMd target fieldName newVal (by rw [h_node, h_expr])
  | .Call none callee args tyArgs =>
    Synth.staticCall exprMd callee args tyArgs source (by rw [h_node, h_expr]) expected?
  | .New ref typeArgs => Synth.new ref typeArgs source expected?
  | .This => Synth.this source
  | .ReferenceEquals lhs rhs =>
    Synth.refEq exprMd expr lhs rhs source h_expr (by rw [h_node, h_expr])
  | .AsType target ty =>
    Synth.asType exprMd target ty (by rw [h_node, h_expr])
  | .IsType target ty =>
    Synth.isType exprMd target ty source (by rw [h_node, h_expr])
  | .Call (some target) callee args tyArgs =>
    Synth.instanceCall exprMd target callee args tyArgs source (by rw [h_node, h_expr]) expected?
  | .Quantifier mode param trigger body =>
    Synth.quantifier exprMd mode param trigger body source (by rw [h_node, h_expr])
  | .Assigned name =>
    Synth.assigned exprMd name source (by rw [h_node, h_expr])
  | .Fresh val =>
    Synth.fresh exprMd expr val source h_expr (by rw [h_node, h_expr])
  | .Old val label? =>
    Synth.old exprMd val label? source (by rw [h_node, h_expr]) expected?
  | .OldGuarantee val =>
    Synth.oldGuarantee exprMd val source (by rw [h_node, h_expr]) expected?
  | .OldRelies val =>
    Synth.oldRelies exprMd val source (by rw [h_node, h_expr]) expected?
  | .Yield => Synth.yield source
  | .Resume target value =>
    Synth.resume exprMd target value source (by rw [h_node, h_expr])
  | .HasNext target =>
    Synth.hasNext exprMd target source (by rw [h_node, h_expr])
  | .Snapshot label => pure (Synth.snapshot label source)
  | .ProveBy val proof =>
    Synth.proveBy exprMd val proof source (by rw [h_node, h_expr]) expected?
  | .ContractOf ty fn =>
    Synth.contractOf exprMd ty fn source (by rw [h_node, h_expr])
  | .Abstract => pure (Synth.abstract source)
  | .All => pure (Synth.all source)
  | .IfThenElse cond thenBr elseBr =>
    Synth.ifThenElse exprMd cond thenBr elseBr source (by rw [h_node, h_expr]) expected?
  | .Block [] label [] none => pure (.Block [] label [] none, Synth.emptyBlock source)
  | .Block stmts label invs dec =>
    Synth.block exprMd stmts label invs dec source (by rw [h_node, h_expr]) expected?
  -- Holes in synth position are gradual: an annotated hole synthesizes its
  -- declared type; an unannotated one is `Unknown`. Without this carve-out,
  -- a hole appearing as the target of e.g. a field access (`<?>.f`) would
  -- emit "type cannot be synthesized" and abort, which over-reports against
  -- code where the hole's type is genuinely unknown to begin with.
  | .Hole det none =>
    pure (.Hole det none, { val := .Unknown, source := source })
  | .Hole det (some ty) =>
    let ty' ← resolveHighType ty
    pure (.Hole det (some ty'), ty')
  | .Var (.Declare param) => do
    let r ← Check.varDeclare param source
    return (r, ⟨ .TVoid, source ⟩)
  | .While cond invs dec body postTest => do
    let r ← Check.while exprMd cond invs dec body postTest source (by rw [h_node, h_expr])
    return (r, ⟨ .TVoid, source ⟩)
  | .Goto target destination => do
    let r ← Check.goto target destination source
    return (r, ⟨ .TVoid, source ⟩)
  | .Return val => do
    let r ← Check.return exprMd val source (by rw [h_node, h_expr])
    return (r, ⟨ .TVoid, source ⟩)
  | .Assert condExpr summary checkOnly => do
    let r ← Check.assert exprMd condExpr summary checkOnly source (by rw [h_node, h_expr])
    return (r, ⟨ .TVoid, source ⟩)
  | .Assume cond => do
    let r ← Check.assume exprMd cond source (by rw [h_node, h_expr])
    return (r, ⟨ .TVoid, source ⟩)
  | .Throw value => do
    let r ← Check.throw exprMd value source (by rw [h_node, h_expr])
    return (r, ⟨ .TVoid, source ⟩)
  | .Try body catches finally? => do
    let r ← Check.tryCatch exprMd body catches finally? source (by rw [h_node, h_expr])
    return (r, ⟨ .TVoid, source ⟩)
  return ({ val := val', source := source }, ty)
  termination_by sizeOf exprMd * 5 + 2
  decreasing_by all_goals first
    | (term_by_mem)
    | (try subst h_expr; try subst h_node; omega)
    | (omega)

/-- Check-mode resolution (rule **Sub** at the boundary): resolve `e` and
    verify its type is a consistent subtype of `expected`, written
    `Γ ⊢ e ⇐ T`. Bidirectional rules for individual constructs push
    `expected` into subexpressions rather than bouncing through
    synthesis, which keeps error messages localized and lets the
    expected type propagate through nested control flow. Constructs
    with a dedicated `Check.<construct>` rule:

    - bindings — `Var (.Declare …)`, `Assign`
    - control flow — `Block`, `IfThenElse`, `While`, `Exit`, `Return`
    - verification — `Assert`, `Assume`, `Old`, `ProveBy`
    - holes — `Hole` (typed and untyped)

    Everything else falls back to subsumption — synthesize, then verify
    `isConsistentSubtype actual expected`.

    The right principle for new call sites is: when the position has a
    known expected type (`TBool` for conditions, numeric for `decreases`,
    the declared output for a constant initializer or a functional body),
    use `Check.resolveStmtExpr`. When it doesn't, use `resolveStmtExpr`
    (a thin wrapper that calls `Synth.resolveStmtExpr` and discards the
    synthesized type, used at sites where typing is not enforced —
    verification annotations, modifies/reads clauses). -/
def Check.resolveStmtExpr (exprMd : StmtExprMd) (expected : HighTypeMd) : ResolveM StmtExprMd := do
  match h_node: exprMd with
  | AstNode.mk expr source =>
  match h_expr: expr with
  -- Empty block has a fixed type `TVoid` (Synth.emptyBlock); the wildcard
  -- arm below routes it through synth-then-Sub. Non-empty blocks have no
  -- synth rule and are typed structurally by Check.block.
  | .Block (head :: tail) label invs dec =>
    Check.block exprMd (head :: tail) label invs dec expected source (by rw [h_node, h_expr])
  | .IfThenElse cond thenBr elseBr =>
    Check.ifThenElse exprMd cond thenBr elseBr expected source (by rw [h_node, h_expr])
  -- (Decl-Synth, check mode) sole unannotated initialized declaration —
  -- see `Synth.resolveStmtExpr`.
  | .Assign [⟨.Declare ⟨name, none⟩, vs⟩] value =>
    Check.declInfer exprMd name vs value expected source (by rw [h_node, h_expr])
  | .Assign targets value =>
    if let some order := stackPermutation targets value then do
      let (e', _) ← Synth.stackPermute targets value order source
      pure { val := e', source := source }
    else Check.assign exprMd targets value expected source (by rw [h_node, h_expr])
  | .Hole det none => pure (Check.holeNone det expected source)
  | .Hole det (some ty) => Check.holeSome det ty expected source
  | .Old val label? =>
    Check.old exprMd val label? expected source (by rw [h_node, h_expr])
  | .OldGuarantee val =>
    Check.oldGuarantee exprMd val expected source (by rw [h_node, h_expr])
  | .OldRelies val =>
    Check.oldRelies exprMd val expected source (by rw [h_node, h_expr])
  | .ProveBy val proof =>
    Check.proveBy exprMd val proof expected source (by rw [h_node, h_expr])
  | _ =>
    -- Subsumption fallback `[⇐] Sub`: synth, then check `actual <: expected` AND
    -- realize the coercion witness onto the term. This chokepoint covers call
    -- arguments, return values, functional bodies, and primitive-op subsumption —
    -- every check-mode boundary without a bespoke rule funnels here.
    --
    -- `expected` is handed to synthesis as well as checked against afterwards. That is what
    -- gives the generic-call path its check direction: a type argument no argument determines
    -- (`setEmpty<T>()`, `mapConst<K,V>(v)`) is bound by matching the callee's declared RETURN
    -- type against `expected`. Synthesis only uses it to instantiate; the verdict below is
    -- unchanged, so nothing that was rejected before is accepted now.
    let (e', actual) ← Synth.resolveStmtExpr exprMd (some expected)
    -- Truthiness (bool context): when the slot expects `TBool` but the actual type is not
    -- bool-coercible by `coerce`, apply the caller's `toBool` hook. Truthiness is a
    -- boolean-context coercion, not subtyping, so it is deliberately not part of `coerce`; the
    -- hook fires only here, where the slot is known to be bool. Otherwise fall back to the
    -- normal subsumption.
    let ctx ← (do pure (← get).typeLattice)
    -- Refl-gate for the truthiness hook: fire `toBool` when the slot is `TBool`, the actual is
    -- not already bool, and `coerce` yields either no witness (there is no `int <: bool`) or only
    -- a gradual `refl` (a wildcard declared consistent-with-bool), which would otherwise let the
    -- raw value land in the bool slot. Any other witness flows through `coerceTo`. Truthiness is
    -- a boolean-context coercion, not subtyping.
    --
    -- The "not already bool" clause is load-bearing and tested against the UNFOLDED actual:
    -- `coerce TBool TBool` returns `some .refl` (via `highEq`), so without this guard an operand
    -- that is already `bool` (or a phantom `UserDefined "bool"` that `unfold` canonicalizes to
    -- `TBool`) would spuriously route through `toBool` and get wrapped in a redundant truthiness
    -- call whenever a frontend installs the hook. Native Laurel (`toBool = none`) is unaffected
    -- either way, but a frontend's truthiness call must not double-wrap native `bool`s.
    let actualStripped := stripTrailingErrors actual
    let fireToBool := expected.val == .TBool &&
      (ctx.unfold actualStripped).val != .TBool &&
      (match coerce ctx actualStripped expected with | none => true | some .refl => true | _ => false)
    if fireToBool then
      match ctx.toBool with
      | some mk => pure (mk actualStripped.val e')
      | none => coerceTo source expected actual e'
    else
      coerceTo source expected actual e'
  termination_by sizeOf exprMd * 5 + 3
  decreasing_by all_goals first
    | (term_by_mem)
    | (try subst_eqs; omega)
    | (try subst h_expr; try subst h_node; omega)
    | (omega)

-- ### Literals







/-- (Var-Field)
    ```
    Γ ⊢ e ⇒ _
    Γ(f) = T_f
    ───────────────────────────
    Γ ⊢ Var (.Field e f) ⇒ T_f
    ```
    `f` is looked up against the type of `e`. -/
def Synth.varField (exprMd : StmtExprMd)
    (target : StmtExprMd) (fieldName : Identifier) (source : FileRange)
    (h : exprMd.val = .Var (.Field target fieldName)) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let (target', holderTy) ← castReceiver (← Synth.resolveStmtExpr target)
  let fieldName' ← resolveFieldRef fieldName source holderTy
  -- Concretize the field's `.TVar` against the holder's instantiation. `holderTy` is
  -- the synthesized holder type — already concretized for a nested `g#inner` because
  -- that read came through this same rule — so chains concretize transitively.
  let ty ← concretizeFieldType holderTy fieldName'
  pure (.Var (.Field target' fieldName'), ty)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

def Synth.array (exprMd : StmtExprMd) (source : FileRange) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let unknown : HighTypeMd := { val := .Unknown, source := source }
  match h : exprMd.val with
  | .Var (.ArrayElement array index) =>
    let (array', arrayTy) ← Synth.resolveStmtExpr array
    let index' ← Check.resolveStmtExpr index { val := .TInt, source := index.source }
    let ty ← match ((← get).typeLattice.unfold arrayTy).val with
      | .TArray elem => pure elem
      | .Unknown => pure unknown
      | _ =>
        typeMismatch array'.source none "expected an array type" arrayTy
        pure unknown
    pure (.Var (.ArrayElement array' index'), ty)
  | .NewArray elementType length =>
    let elementType' ← resolveHighType elementType
    let length' ← Check.resolveStmtExpr length { val := .TInt, source := length.source }
    pure (.NewArray elementType' length', { val := .TArray elementType', source := source })
  | .ArrayLength array =>
    let (array', arrayTy) ← Synth.resolveStmtExpr array
    match ((← get).typeLattice.unfold arrayTy).val with
    | .TArray _ | .Unknown => pure ()
    | _ => typeMismatch array'.source none "expected an array type" arrayTy
    pure (.ArrayLength array', { val := .TInt, source := source })
  | other => pure (other, unknown)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem


/-- (While)
    ```
    Γ ⊢ cond ⇐ TBool
    Γ ⊢ invs_i ⇐ TBool
    Γ ⊢ decreases ⇒ U
    Numeric U
    Γ ⊢ body ⇐ Unknown
    ─────────────────────────────────────────────────
    Γ ⊢ While cond invs decreases body ⇒ TVoid
    ```
    `cond` is checked against `TBool`, and each invariant against
    `TBool`. The body's *value type* is discarded — control either
    re-enters the loop or falls through, so the body is checked at
    `Unknown` (the gradual wildcard) and any value the body's tail
    might produce is ignored. A loop is a statement: it yields no
    value, so it synthesizes `TVoid`.

    The optional `decreases` clause is synthesized and required to
    have a numeric type, via the same `Numeric U` predicate
    used by the arithmetic primitive ops. `Numeric` is a predicate,
    not a single type, so the clause runs in synth mode rather than
    check mode. -/
def Check.while (exprMd : StmtExprMd)
    (cond : StmtExprMd) (invs : List StmtExprMd)
    (dec : Option StmtExprMd) (body : StmtExprMd) (postTest : Bool)
    (source : FileRange)
    (h : exprMd.val = .While cond invs dec body postTest) :
    ResolveM StmtExprMd := do
  let cond' ← Check.resolveStmtExpr cond { val := .TBool, source := cond.source }
  let invs' ← invs.attach.mapM (fun a => have := a.property; do
    Check.resolveStmtExpr a.val { val := .TBool, source := a.val.source })
  let dec' ← dec.attach.mapM (fun a => have := a.property; do
    let (e', decTy) ← Synth.resolveStmtExpr a.val
    let ctx := (← get).typeLattice
    unless isNumeric ctx decTy do
      typeMismatch a.val.source none "expected a numeric type" decTy
    pure e')
  let body' ← Check.resolveStmtExpr body { val := .Unknown, source := body.source }
  -- `postTest` (the `do … while` variant) resolves identically and is carried
  -- through unchanged for the `EliminateDoWhile` pass to lower afterwards.
  pure { val := .While cond' invs' dec' body' postTest, source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem


/-- (Return)

    Below, `T_o-bar` denotes the enclosing procedure's declared
    output-type list (bound on entry to a procedure body, stored on
    `ResolveState.answerType`).

    ```
    T_o-bar = []                                           (Return-None-Void)
    ─────────────────────────
    Γ ⊢ Return [] ⇒ TVoid

    T_o-bar = [T]                                          (Return-None-Single)
    ──────────────────────────────────
    Γ ⊢ Return [] ⇒ TVoid

    T_o-bar = [T_1;…;T_n]  n ≥ 2                           (Return-None-Multi)
    ──────────────────────────────────
    Γ ⊢ Return [] ⇒ TVoid

    T_o-bar = [T_1;…;T_n]    Γ ⊢ e_i ⇐ T_i                 (Return-Values)
    ──────────────────────────────────
    Γ ⊢ Return [e_1;…;e_n] ⇒ TVoid

    T_o-bar = []                                           (Return-Void-Error)
    ───────────────────────────────────────────────────────────
    Γ ⊢ Return [e_1;…;e_m] ↝ "void procedure cannot return a value"

    T_o-bar = [T_1;…;T_n]  m ≠ n  m ≥ 1                    (Return-Arity-Error)
    ───────────────────────────────────────────────────────────
    Γ ⊢ Return [e_1;…;e_m] ↝ "procedure declares n outputs, so 'return' takes n values, not m"
    ```
    `return` is the *only* rule whose premises depend on the enclosing
    procedure's declared outputs. It is a control-flow terminator: it
    transfers control out of the enclosing procedure and never falls
    through, so it synthesizes `TVoid`. The returned value, if any, is
    checked against the procedure's declared output. Anything after
    `return` in the same block is dead code, flagged by
    `Resolution.Check.block`.

    When `answerType = none` we are not inside any procedure body (e.g.
    resolving a constant initializer), so all `Return` checks are
    skipped — `Return` should not occur there in well-formed input.

    `return;` (no payload) is unconditionally accepted in all cases:
    void-output procedures (Return-None-Void), single-output procedures
    (Return-None-Single), and multi-output procedures (Return-None-Multi).
    In the multi-output case it acts as an early-exit shorthand — each
    declared output retains whatever was last assigned to it via
    named-output assignment.

    A valued `return` supplies one value per declared output, left to
    right, each checked against the type of the output it fills. Every
    value is elaborated even when the count is wrong — synthesized rather
    than checked — so errors inside a value are reported in addition to
    the arity diagnostic. -/
def Check.return (exprMd : StmtExprMd)
    (vals : List StmtExprMd) (source : FileRange)
    (h : exprMd.val = .Return vals) :
    ResolveM StmtExprMd := do
  let expectedReturn := (← get).answerType
  let synthAll : ResolveM (List StmtExprMd) :=
    vals.attach.mapM (fun a => have := a.property; do
      let (e', _) ← Synth.resolveStmtExpr a.val; pure e')
  let vals' ←
    match expectedReturn with
    | some outs =>
      if outs.length == vals.length then
        (vals.attach.zip outs).mapM (fun (a, ty) =>
          have := a.property; Check.resolveStmtExpr a.val ty)
      else synthAll
    | none => synthAll
  match vals, expectedReturn with
  | [], _ => pure ()
  | _ :: _, some [] =>
    let diag := diagnosticFromSource source
      "void procedure cannot return a value"
    modify fun s => { s with errors := s.errors.push diag }
  | _ :: _, some outs =>
    if outs.length != vals.length then
      let diag := diagnosticFromSource source
        s!"procedure declares {outs.length} outputs, so 'return' takes {outs.length} values, not {vals.length}"
      modify fun s => { s with errors := s.errors.push diag }
  | _ :: _, none => pure ()
  -- `return` is a control-flow jump; it doesn't deliver a value to the
  -- enclosing block, so no TVoid-vs-expected subsumption is required.
  -- The returned values were already checked against the declared
  -- outputs above via `answerType`.
  pure { val := .Return vals', source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem

/-- (Empty-Block)
    ```
    ─────────────────────────────────
    Γ ⊢ Block [] label ⇒ TVoid
    ```
    The empty block has a fixed type `TVoid`. This is the only
    block-level rule that synthesizes unconditionally: non-empty blocks
    are typed structurally by `Resolution.Check.block` (last statement
    carries the value, non-last positions via `Check.statement`),
    which always splits off a last statement and so never reaches an
    empty list. When an empty block appears in check position,
    `Resolution.Check.resolveStmtExpr`'s wildcard arm synth-then-subsumes
    via the standard \[⇐\] Sub fallback. -/
def Synth.emptyBlock (source : FileRange) : HighTypeMd :=
  { val := .TVoid, source := source }

/-- (Stmt) Check a statement in *effect position*, written `Γ ⊢ s ⋄`.

    Laurel has no syntactic statement/expression split — everything is a
    `StmtExpr` — so "what may appear where its value is discarded" is
    defined by this rule rather than by the grammar. A statement's value is
    never consumed, so it is accepted whatever its type:

    ```
    Γ ⊢ s ⇐ TVoid            s is an `IfThenElse` or a non-empty `Block`
    ──────────────────────
    Γ ⊢ s ⋄

    Γ ⊢ s ⇒ _                otherwise
    ──────────────────────
    Γ ⊢ s ⋄
    ```

    The two check-capable compound forms are *checked* against `TVoid`, the
    file's marker for statement position (`Check.block` routes its last
    statement back through this rule under `TVoid`; `Check.ifThenElse` does the
    same for its arms; `Check.assign`/`Check.declInfer` skip their Sub check
    under it). So the whole statement chain — body → block → `if` → arm →
    block → last statement — ends here, and an `if` in statement position
    never has to *synthesize* a type: `Synth.ifThenElse`'s branch join is for
    an `if` whose value is used (`(if c then 1 else 2) + x`), and for a
    statement `if c then { go := false } else { steps := steps + 1 }` the join
    would only compare `bool` with `int` for nobody. `TVoid` rather than
    `Unknown` because the marker is never handed to synthesis as an expected
    type: a trailing generic call `mk()` is synthesized with `expected? =
    none` and still reports "cannot infer type argument", whereas `Unknown`
    would silently bind the type argument. Every other form is synthesized
    and its type discarded: statement-shaped forms (`Assert`, `Assume`,
    `While`, `Exit`, `Return`) synthesize `TVoid`, value-producing forms
    (calls, `Assign`, `IncrDecr`, literals, etc.) synthesize their natural
    type, which is then dropped. So any expression is accepted in statement
    position — the `f(x);` idiom works regardless of `f`'s return type, and
    `x++;` is admitted even though `++` synthesizes the target's type.

    This is the single definition of "what counts as a statement". It is
    used by `Check.block` for every non-last statement (and for the last one
    when the block itself sits in statement position, `expected = TVoid`), and
    by `resolveBody` for a procedure body. -/
def Check.statement (s : StmtExprMd) : ResolveM StmtExprMd := do
  withInferScope do
    match s.val with
    | .IfThenElse .. | .Block (_ :: _) .. =>
      withStackWindow s (Check.resolveStmtExpr s { val := .TVoid, source := s.source })
    | _ =>
      let (s', _) ← withStackWindow s (Synth.resolveStmtExpr s); pure s'
  termination_by sizeOf s * 5 + 4
  decreasing_by all_goals (omega)

/-- Resolve a block's invariants and measure, shared by `Check.block` and
    `Synth.block`: each invariant is checked against `TBool`, the measure must
    synthesize a numeric type, and a block carrying either without a label is
    rejected. Invariants and the measure are evaluated on entry to the block,
    before any of its statements, so they resolve in the enclosing scope. -/
def resolveBlockInvariantsAndMeasure (invs : List StmtExprMd) (dec : Option StmtExprMd)
    (label : Option String) (source : FileRange) :
    ResolveM (List StmtExprMd × Option StmtExprMd) := do
  let invs' ← invs.attach.mapM (fun a => have := a.property; do
    Check.resolveStmtExpr a.val { val := .TBool, source := a.val.source })
  let dec' ← dec.attach.mapM (fun a => have := a.property; do
    let (e', decTy) ← Synth.resolveStmtExpr a.val
    let ctx := (← get).typeLattice
    unless isNumeric ctx decTy do
      typeMismatch a.val.source none "expected a numeric type" decTy
    pure e')
  if label.isNone && (!invs.isEmpty || dec.isSome) then
    modify fun st => { st with errors := st.errors.push (diagnosticFromSource source
      "a block with invariants or a decreases clause needs a label") }
  pure (invs', dec')
  termination_by (sizeOf invs + sizeOf dec) * 5 + 4
  decreasing_by all_goals term_by_mem

/-- (Block) Check-mode typing rule for a non-empty block.

    A block's value is the value of its **last** statement; every
    earlier statement is run only for its effect. The rule splits the
    statement list into `[s₁; … ; sₙ]` (all but the last) and `last`,
    handling each part as follows:

    * **non-last — `Γ ⊢ s ⋄`.** A non-last statement is in effect
      position (see `Check.statement`): an `IfThenElse` or a non-empty
      `Block` is checked against `TVoid`, so its arms and its own last
      statement are statements in turn; every other form is synthesized
      and its type discarded. Any expression is accepted — statement-shaped
      forms synthesize `TVoid`, value-producing forms (calls,
      `IncrDecr`, etc.) synthesize their natural type which is then
      discarded.

    * **last — `Γ ⊢ last ⇐ T`.** The surrounding expected type `T` is
      routed to the last statement, so a check-only trailing form
      (`IfThenElse`, a nested `Block`, `Hole`, `Return`, …) still
      receives its expected type. When `T = TVoid` (the block is in
      statement position), the last statement is also in effect position
      and goes through `Check.statement`.

    A block most often occurs in check position (procedure bodies,
    branches, loop bodies, assignment RHS, and call arguments all supply
    an expected type). When one appears in synth-only operand position
    with no contextual type, `Resolution.Synth.block` handles it with the
    same structure, synthesizing the last statement instead.

    The block opens a fresh nested scope (declarations made inside
    don't leak), and emits a "dead code after `exit`/`return`"
    diagnostic when a terminator is followed by further statements.
    When `label` is `some l`, `l` is registered in
    `ResolveState.labelScope` (via `withLabel`) for the block's extent
    so nested `exit l` checks can see it. -/
def Check.block (exprMd : StmtExprMd)
    (stmts : List StmtExprMd) (label : Option String)
    (invs : List StmtExprMd) (dec : Option StmtExprMd)
    (expected : HighTypeMd) (source : FileRange)
    (h : exprMd.val = .Block stmts label invs dec) : ResolveM StmtExprMd := do
  let (invs', dec') ← resolveBlockInvariantsAndMeasure invs dec label source
  -- A non-last statement is in effect position: admitted by `Check.statement`
  -- (`Γ ⊢ s ⋄` — its value is never consumed).
  let checkNonLast (s : StmtExprMd) (_h_mem : s ∈ stmts) : ResolveM StmtExprMd :=
    match stackAnnotation? s with
    | some tys => resolveStackAnnotation s tys
    | none => do notePrevAbrupt (← Check.statement s)
  -- The last statement carries the block's value: push `expected` in (so
  -- check-only forms are reachable). When the block itself sits in statement
  -- position (`expected = TVoid`), the last statement is also in effect
  -- position and goes through `Check.statement`.
  let checkLast (s : StmtExprMd) (_h_mem : s ∈ stmts) : ResolveM StmtExprMd := do
    match stackAnnotation? s, expected.val with
    | some tys, _ => resolveStackAnnotation s tys
    | none, .TVoid => Check.statement s
    | none, _ => withStackWindow s (Check.resolveStmtExpr s expected)
  enterJumpTarget label stmts source
  withScope <| withLabel label do
    let init' ← stmts.dropLast.attach.mapM fun ⟨s, hMem⟩ => do
      have h_mem : s ∈ stmts := List.dropLast_subset stmts hMem
      checkNonLast s h_mem
    -- Dead-code diagnostic: a terminator (`Exit`/`Return`) among the
    -- non-last statements is followed by at least one more statement.
    -- Flag it once at the position of the next statement.
    reportDeadCode init' stmts.getLast? ((stmts.getLast?.map (·.source)).getD source)
    -- Check the last statement against `expected`. The dispatcher only
    -- calls `Check.block` on `head :: tail`, so the `none` (empty-list)
    -- arm is dead and kept only to remain total.
    match _lastResult: stmts.getLast? with
    | none =>
      checkSubtype source expected (Synth.emptyBlock source)
      pure { val := .Block init' label invs' dec', source := source }
    | some last =>
      have := List.mem_of_getLast? _lastResult
      let last' ← checkLast last ‹_›
      leaveJumpTarget label (endsAbruptly last')
      pure { val := .Block (init' ++ [last']) label invs' dec', source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem

/-- (If / If-NoElse)
    ```
    Γ ⊢ cond ⇐ TBool                                            (If)
    Γ ⊢ thenBr ⇐ T
    Γ ⊢ elseBr ⇐ T
    ──────────────────────────────────────────────────────────────────
    Γ ⊢ IfThenElse cond thenBr (some elseBr) ⇐ T

    Γ ⊢ cond ⇐ TBool                                            (If-NoElse)
    Γ ⊢ thenBr ⇐ T
    TVoid <: T
    ──────────────────────────────────────────────────────────────────
    Γ ⊢ IfThenElse cond thenBr none ⇐ T
    ```
    Pushes the surrounding `T` into both branches (rather than going
    through If-Synth + Sub at the boundary): errors fire at the
    offending branch instead of at the `if`, and the expectation
    propagates through nested `Block` / `IfThenElse` / `Hole`
    constructs that have their own check rules.

    When `T = TVoid` (the `if` is a statement, see `Check.statement`) each
    arm is a statement as well (`Γ ⊢ thenBr ⋄`, `Γ ⊢ elseBr ⋄`), exactly as
    `Check.block` treats the last statement of a block in statement position.

    Without an `else`, the implicit branch is an empty block of type
    `TVoid`, so the rule degenerates to require `TVoid <: T` — the
    standard \[⇐\] Sub boundary check that `Resolution.Synth.emptyBlock`
    composes with for an empty block. -/
def Check.ifThenElse (exprMd : StmtExprMd)
    (cond thenBr : StmtExprMd) (elseBr : Option StmtExprMd)
    (expected : HighTypeMd) (source : FileRange)
    (h : exprMd.val = .IfThenElse cond thenBr elseBr) : ResolveM StmtExprMd := do
  let cond' ← Check.resolveStmtExpr cond { val := .TBool, source := cond.source }
  -- Statement position (`TVoid`): each arm is a statement; otherwise the
  -- expectation is pushed into the arm.
  have hthen : sizeOf thenBr < sizeOf exprMd := by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    simp only [StmtExpr.IfThenElse.sizeOf_spec] at hsz
    omega
  have helse : ∀ e, e ∈ elseBr → sizeOf e < sizeOf exprMd := by
    intro e he
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    simp only [StmtExpr.IfThenElse.sizeOf_spec] at hsz
    cases elseBr with
    | none => exact absurd he (by simp)
    | some v =>
      simp only [Option.mem_def, Option.some.injEq] at he
      subst he
      simp only [Option.some.sizeOf_spec] at hsz
      omega
  let checkArm (e : StmtExprMd) (_h_lt : sizeOf e < sizeOf exprMd) : ResolveM StmtExprMd :=
    match expected.val with
    | .TVoid => Check.statement e
    | _ => Check.resolveStmtExpr e expected
  let base ← currentStack
  let thenBr' ← checkArm thenBr hthen
  let thenStack ← resetStack base
  let elseBr' ← elseBr.attach.mapM (fun ⟨e, he⟩ => checkArm e (helse e he))
  mergeStackArms thenStack (← currentStack) (endsAbruptly thenBr) (elseBr.any endsAbruptly)
  if elseBr.isNone then
    checkSubtype source expected { val := .TVoid, source := source }
  pure { val := .IfThenElse cond' thenBr' elseBr', source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem

/-- (If-Synth)
    ```
    Γ ⊢ cond ⇐ TBool   Γ ⊢ thenBr ⇒ T_t   Γ ⊢ elseBr ⇒ T_e
    T_t ~ T_e   T = T_t ⨆ T_e (consistency join)                (If-Synth)
    ──────────────────────────────────────────────────────────────────────────
    Γ ⊢ IfThenElse cond thenBr (some elseBr) ⇒ T

    Γ ⊢ cond ⇐ TBool   Γ ⊢ thenBr ⇒ _                          (If-Synth-NoElse)
    ──────────────────────────────────────────────────────────────────────────
    Γ ⊢ IfThenElse cond thenBr none ⇒ TVoid
    ```
    Synth-mode rule for an `if` used where no expected type is available
    (e.g. as an operand of `==`/`<`/`++`, whose operands are synthesized).
    `cond` is checked against `TBool`; both branches are *synthesized*.
    With an `else`, the two branch types must be mutually consistent
    (`isConsistent`, the symmetric gradual relation — `Unknown` flows
    freely either way); when consistent, the result is their symmetric
    `join` (`Unknown ⊔ T = T`), so a hole branch promotes to the other
    branch's concrete type and the synthesized type is independent of
    branch order. (`isConsistent` stays the accept/reject gate: it admits
    a gradual corner where `join` is `none`, for which the result
    falls back to the then-branch type, leaving that boundary unchanged.)
    Inconsistent branches (e.g. `if c then 1 else "x"`) emit a diagnostic
    and synthesize `Unknown` to suppress cascading errors. Without an
    `else`, the `if` cannot produce a value on the missing branch, so it
    synthesizes `TVoid`.

    This is the synth counterpart to `Check.ifThenElse`: when an expected
    type *is* available the dispatcher prefers the check rule (pushing the
    type into both branches); this rule fires only at the synth wildcard.

    `expected?` is the caller's slot, threaded into both branches exactly as
    `Check.ifThenElse` pushes its `expected`. An `if` is a check-capable
    wrapper, so a generic call inside a branch must see the slot that a
    direct one would (`identity(if c then setEmpty() else setEmpty())`).
    It only sharpens inference; the join below is still what types the `if`. -/
def Synth.ifThenElse (exprMd : StmtExprMd)
    (cond thenBr : StmtExprMd) (elseBr : Option StmtExprMd)
    (source : FileRange)
    (h : exprMd.val = .IfThenElse cond thenBr elseBr)
    (expected? : Option HighTypeMd := none) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let cond' ← Check.resolveStmtExpr cond { val := .TBool, source := cond.source }
  let base ← currentStack
  let thenErrsBefore := (← get).errors.size
  let (thenBr', thenTy) ← Synth.resolveStmtExpr thenBr expected?
  let thenStack ← resetStack base
  match (dependent := true) elseBr with
  | none =>
    mergeStackArms thenStack base (endsAbruptly thenBr)
    pure (.IfThenElse cond' thenBr' none, { val := .TVoid, source := source })
  | some e =>
    let elseErrsBefore := (← get).errors.size
    let (e', elseTy) ← Synth.resolveStmtExpr e expected?
    mergeStackArms thenStack (← currentStack) (endsAbruptly thenBr) (endsAbruptly e)
    -- An inference variable in one branch takes the other's type: the wildcard alone would accept
    -- `if c then mk() else true` as `mk`'s still-open `?T`, which a later argument could solve to
    -- something `true` is not.
    let joinSols := solveInferVars thenTy.val elseTy.val
    recordInferSolutions joinSols source
    -- Written back into the branches, as a call writes its solutions into its arguments.
    let thenBr' ← if joinSols.isEmpty then pure thenBr' else zonkExpr thenBr'
    let e' ← if joinSols.isEmpty then pure e' else zonkExpr e'
    let thenTy ← zonkType thenTy
    let elseTy ← zonkType elseTy
    let ctx := (← get).typeLattice
    match castJoin ctx thenTy elseTy with
    | some target => applyCastJoin source cond' thenBr thenBr' thenTy thenErrsBefore e e' elseTy elseErrsBefore target
    | none => joinIfArms source cond' thenBr' e' thenTy elseTy
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      simp only [StmtExpr.IfThenElse.sizeOf_spec, Option.some.sizeOf_spec] at hsz
      omega

/-- (Block-Synth)
    ```
    Γ ⊢ sᵢ ⋄ (1 ≤ i ≤ n)   Γ ⊢ last ⇒ T          (Block-Synth)
    ──────────────────────────────────────────────────────────────
    Γ ⊢ Block [s₁; … ; sₙ; last] label ⇒ T
    ```
    Synth-mode rule for a non-empty block used where no expected type is
    available (e.g. `{ x := 1; x } == y`). Mirrors `Check.block`'s
    structure — fresh scope, optional label, non-last statements in
    effect position (`Check.statement`), dead-code-after-terminator
    diagnostic — but *synthesizes* the last statement instead of checking
    it against an expected type, and returns that synthesized type as the
    block's value type. The empty block is handled by `Synth.emptyBlock`
    at the dispatch site; this rule only runs on a non-empty block.

    `expected?` is the caller's slot, threaded into the last statement only —
    the same statement `Check.block` pushes its `expected` into. A block is a
    check-capable wrapper, so a generic call in its value position must see
    the slot that a direct one would (`identity({ setEmpty() })`). -/
def Synth.block (exprMd : StmtExprMd)
    (stmts : List StmtExprMd) (label : Option String)
    (invs : List StmtExprMd) (dec : Option StmtExprMd)
    (source : FileRange)
    (h : exprMd.val = .Block stmts label invs dec)
    (expected? : Option HighTypeMd := none) : ResolveM (StmtExpr × HighTypeMd) := do
  let (invs', dec') ← resolveBlockInvariantsAndMeasure invs dec label source
  enterJumpTarget label stmts source
  withScope <| withLabel label do
    let init' ← stmts.dropLast.attach.mapM fun ⟨s, hMem⟩ => do
      have h_mem : s ∈ stmts := List.dropLast_subset stmts hMem
      match stackAnnotation? s with
      | some tys => resolveStackAnnotation s tys
      | none => do notePrevAbrupt (← Check.statement s)
    reportDeadCode init' stmts.getLast? ((stmts.getLast?.map (·.source)).getD source)
    match _lastResult: stmts.getLast? with
    | none =>
      pure (.Block init' label invs' dec', Synth.emptyBlock source)
    | some last =>
      have := List.mem_of_getLast? _lastResult
      let (last', lastTy) ← match stackAnnotation? last with
        | some tys => do pure ((← resolveStackAnnotation last tys), Synth.emptyBlock source)
        | none => withStackWindow last (Synth.resolveStmtExpr last expected?)
      leaveJumpTarget label (endsAbruptly last')
      pure (.Block (init' ++ [last']) label invs' dec', lastTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem

-- ### Verification statements

/-- (Assert)
    ```
    Γ ⊢ cond ⇐ TBool
    ──────────────────────────────────
    Γ ⊢ Assert cond ⇒ TVoid
    ```
    `cond` is checked against `TBool`. `assert` is a statement: it
    yields no value, so it synthesizes `TVoid`. -/
def Check.assert (exprMd : StmtExprMd)
    (condExpr : StmtExprMd) (summary : Option String) (checkOnly : Bool)
    (source : FileRange)
    (h : exprMd.val = .Assert condExpr summary checkOnly) :
    ResolveM StmtExprMd := do
  let cond' ← Check.resolveStmtExpr condExpr { val := .TBool, source := condExpr.source }
  pure { val := .Assert cond' summary checkOnly, source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- (Assume)
    ```
    Γ ⊢ cond ⇐ TBool
    ──────────────────────────────────
    Γ ⊢ Assume cond ⇒ TVoid
    ```
    `cond` is checked against `TBool`. `assume` is a statement: it
    yields no value, so it synthesizes `TVoid`. -/
def Check.assume (exprMd : StmtExprMd)
    (cond : StmtExprMd) (source : FileRange)
    (h : exprMd.val = .Assume cond) :
    ResolveM StmtExprMd := do
  let cond' ← Check.resolveStmtExpr cond { val := .TBool, source := cond.source }
  pure { val := .Assume cond', source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- (Throw)
    ```
    Γ ⊢ value ⇒ T
    ──────────────────────────────────
    Γ ⊢ Throw value ⇒ TVoid
    ```
    `throw`'s operand is synthesized, then cast to a composite when it is not one already (a
    `NullableRef<E>` is unwrapped, so throwing a possibly-null value requires it non-null). There
    is no synthesized exception root, so a `throw` places no upper bound on its operand's type. The
    thrown types are instead reconciled at each enclosing `catch` binding or a `throwsOn` case, whose
    binding is typed at the least common ancestor of everything that can reach
    it (see `Check.tryCatch`). `throw` is a statement: it yields no value, so it
    synthesizes `TVoid`. -/
def Check.throw (exprMd : StmtExprMd)
    (value : StmtExprMd) (source : FileRange)
    (h : exprMd.val = .Throw value) :
    ResolveM StmtExprMd := do
  -- There is no synthesized exception root, so `throw` places no upper bound on
  -- its operand's type; the thrown types are reconciled at each enclosing
  -- `catch` binding or a `throwsOn` case by typing the binding at their least common ancestor.
  -- `throw` is a statement (yields `TVoid`).
  let (value', valueTy) ← Synth.resolveStmtExpr value
  let (value'', _) ← castReceiver (value', valueTy)
  pure { val := .Throw value'', source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    simp only [StmtExpr.Throw.sizeOf_spec] at hsz
    omega

/-- (Try)
    The `try` body, each `catch` body, and the `finally` arm are statements
    (checked in statement position, against `Unknown`). Each `catch` clause
    opens a fresh scope in which its binding is bound to the caught value, typed
    at the least common ancestor of the exception types thrown in the body (see
    the body below); the optional guard predicate is checked against
    `TBool`. `try` is a statement: it synthesizes `TVoid`. See the
    Exceptions section of the Laurel User Guide. -/
def Check.tryCatch (exprMd : StmtExprMd)
    (body : StmtExprMd) (catches : List CatchClause) (finally? : Option StmtExprMd)
    (source : FileRange)
    (h : exprMd.val = .Try body catches finally?) :
    ResolveM StmtExprMd := do
  let errorsBefore := (← get).errors.size
  let body' ← Check.resolveStmtExpr body { val := .Unknown, source := body.source }
  -- Type each catch binding at the join of the exception types that can reach it
  -- (`thrownTypes`). `e#field` then type-checks against the shared
  -- supertype without a downcast, so a front end can use its own exception
  -- hierarchy directly. A non-empty set with no join (unrelated types, or an
  -- ambiguous least common ancestor under multiple inheritance) is a hard error;
  -- an empty set falls back to `Unknown` (gradual).
  --
  -- A type variable, which `exceptionEscapes` sets aside, is kept: `T` is the procedure's own
  -- bound parameter, and monomorphization, which clones only for generic composites, never makes
  -- it concrete. So a `T` alongside a concrete type has no join, as `T` could be instantiated at
  -- anything.
  let s ← get
  -- The model so far, of which `thrownTypes` reads only `refToDef`.
  let model : SemanticModel := { nextId := s.nextId, compositeCount := 0, refToDef := s.idToNode }
  let thrown := (thrownTypes model s.typeLattice body').map (·.1)
  let bodyFailed := (s.errors.extract errorsBefore).any (·.kind != .warning)
  -- A body that throws a value of no known type (a hole, a type name used as a value, a method
  -- whose type argument resolution could not infer) gives the binding no type: one that ignored
  -- the value would accept it as the others' type, and an `Unknown` binding would discard the
  -- handler. That is an error, unless the body already reported one.
  let untypeable : ResolveM HighTypeMd := do
    unless catches.isEmpty || bodyFailed do
      modify fun s => { s with errors := s.errors.push (diagnosticFromSource source
        "the `catch` binding of this `try` cannot be typed: the body throws a value of \
         unknown type") }
    pure { val := .Unknown, source := body.source }
  let bindTy : HighTypeMd ← if thrown.any (·.val matches .Unknown) then untypeable else
    match thrown with
    | [] =>
      -- An `Unknown` binding is how `EliminateExceptions` recognises a handler that
      -- cannot fire, and it DISCARDS such clauses (see `lowerTry`). That is a change
      -- of semantics, not an optimization: the `try` is then verified against a
      -- program in which the exception is never caught. So it must not be silent —
      -- this is the only place that knows *why* the type is undetermined, and
      -- `lowerTry` relies on the warning being emitted here.
      unless catches.isEmpty || (statedCatchType catches).isSome do
        modify fun s => { s with errors := s.errors.push (diagnosticFromSource source
          "the `catch` clause(s) of this `try` can never fire: no exception type could be \
           determined for the `try` body, so they are discarded and the body is verified as \
           if no handler were present" .warning) }
      pure { val := .Unknown, source := body.source }
    | _ =>
      match s.typeLattice.commonAncestorType thrown with
      | some joined => resolveHighType { joined with source := source }
      | none =>
        let names := ", ".intercalate (thrown.map formatType).eraseDups
        modify fun s => { s with errors := s.errors.push (diagnosticFromSource source
          s!"the exception types thrown in this `try` block ({names}) have no common \
             ancestor; a `catch` binding needs a single least-common-ancestor type") }
        pure { val := .Unknown, source := body.source }
  let catches' ← catches.attach.mapM fun ⟨c, _⟩ => withScope do
    let binding' ← defineNameCheckDup c.binding (.var c.binding bindTy)
    let savedGuard := (← get).catchGuardBinding
    modify fun s => { s with catchGuardBinding := binding'.uniqueId }
    let predicate' ← c.predicate.attach.mapM fun ⟨p, _⟩ =>
      Check.resolveStmtExpr p { val := .TBool, source := p.source }
    modify fun s => { s with catchGuardBinding := savedGuard }
    -- The body sees the binding at what the guard admits (`catchClauseBindingType`). A
    -- clause whose guard can never hold (e.g. a Java multi-catch for unchecked types the
    -- body never throws) is dead: its body is discarded unresolved. A front end may read
    -- the binding at the arm's type there (`c as T`), which would otherwise be rejected as
    -- a cast between unrelated types.
    let lattice := (← get).typeLattice
    let clauseTy := catchClauseBindingType lattice binding' bindTy predicate'
    let dead := catchGuardNeverHolds lattice binding' bindTy predicate'
    -- Both maps: a re-resolution types an already-stamped reference through `idToNode`.
    if let some bid := binding'.uniqueId then
      unless highEq clauseTy bindTy do
        let node := ResolvedNode.var c.binding clauseTy
        modify (·.bindScope c.binding.text (bid, node))
        modify fun s => { s with idToNode := s.idToNode.insert bid node }
    let cbody' ← if dead then
        pure { val := .Block [] none [] none, source := c.body.source }
      else Check.resolveStmtExpr c.body { val := .Unknown, source := c.body.source }
    pure ({ binding := binding', predicate := predicate', body := cbody', bindingType := bindTy } : CatchClause)
  let finally'? ← finally?.attach.mapM fun ⟨fexpr, _⟩ =>
    Check.resolveStmtExpr fexpr { val := .Unknown, source := fexpr.source }
  pure { val := .Try body' catches' finally'?, source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      simp only [StmtExpr.Try.sizeOf_spec] at hsz
      try (have := List.sizeOf_lt_of_mem ‹_ ∈ catches›)
      try (have := CatchClause.sizeOf_body_lt ‹_›)
      try (have hpr := CatchClause.sizeOf_predicate_lt ‹_›)
      try (rw [Option.mem_def.mp ‹_ ∈ c.predicate›, Option.some.sizeOf_spec] at hpr)
      try (rw [Option.mem_def.mp ‹_ ∈ finally?›, Option.some.sizeOf_spec] at hsz)
      omega

-- ### Assignment

/-- (Assign)
    ```
    Γ ⊢ targets_i ⇒ T_i
    Γ ⊢ e ⇐ ExpectedTy
    ─────────────────────────────────────────────────────────
    Γ ⊢ Assign targets e ⇒ ExpectedTy
    ```
    where `ExpectedTy = T_1` if `|targets| = 1` and otherwise
    `MultiValuedExpr [T_1; …; T_n]`. The target tuple type is pushed
    into the RHS via `Check.resolveStmtExpr`, so bidirectional rules
    in the RHS receive the assignment's type. The assignment
    synthesizes `ExpectedTy` — the LHS-derived target tuple type —
    so the surrounding context sees the type the RHS was checked
    against. -/
def Synth.assign (exprMd : StmtExprMd)
    (targets : List VariableMd) (value : StmtExprMd) (source : FileRange)
    (h : exprMd.val = .Assign targets value) :
    ResolveM (StmtExpr × HighTypeMd) := do
  -- (Decl-Synth over multi-assign) A sole unannotated initialized declaration
  -- (`var x := e`) is routed to `Synth.declInfer` by the dispatcher *before*
  -- reaching here, so an unannotated `Declare` here comes from a multi-target
  -- `assign var x, y, var z := call()`. In that case the RHS is synthesized
  -- *first* and each unannotated target adopts its corresponding component of
  -- the synthesized tuple (the callee's declared output); the RHS/target
  -- compatibility is then enforced by a tuple-level Sub check at the end
  -- instead of the usual push-in.
  let reserved ← reserveStackPushes targets
  let inferInfo ← if (← synthesizesValue targets reserved.2) then
      some <$> Synth.resolveStmtExpr value
    else pure none
  let (compTys, arityError) ← componentTypes targets inferInfo
  -- Resolve each target AND its type in one pass: a `.Field` target's holder type
  -- is the synth result of resolving its receiver (`Synth.resolveStmtExpr`, the
  -- authoritative synthesizer), so the field type is concretized against it directly
  -- rather than re-derived by a separate, weaker pass.
  --
  -- A `Declare` target yields its type but is *not* bound yet — the name enters
  -- scope only after the value is resolved. Binding first would put the declared
  -- name in scope for its own initializer, which makes resolution non-idempotent: a
  -- second resolve of an already-resolved `var x : T := <expr mentioning x>` rebinds
  -- that `x` to the declaration itself instead of the outer binding it named. Passes
  -- that re-resolve (`needsResolves`) then silently change the program's meaning.
  let pending ← (targets.attach.zip compTys).mapM fun (⟨v, hv⟩, compTy) => do
    have := hv
    match (dependent := true) v with
    | ⟨.Local ref, vs⟩ =>
      let (ref', ty) ← resolveLocalTarget ref source compTy
      pure (Sum.inl ((⟨.Local ref', vs⟩ : VariableMd), ty))
    | ⟨.Field target fieldName, vs⟩ =>
      let (target', holderTy) ← castReceiver (← Synth.resolveStmtExpr target)
      let fieldName' ← resolveFieldRef fieldName source holderTy
      pure (Sum.inl ((⟨.Field target' fieldName', vs⟩ : VariableMd),
        ← concretizeFieldType holderTy fieldName'))
    | ⟨.Stack t, vs⟩ => do
      let ty' ← match t with
        | some ty => resolveHighType ty
        | none => pure (reserved.2.getD (stackTargetType targets inferInfo compTy vs))
      pure (Sum.inl ((⟨.Stack (some ty'), vs⟩ : VariableMd), ty'))
    | ⟨.ArrayElement array index, vs⟩ =>
      let (array', arrayTy) ← Synth.resolveStmtExpr array
      let index' ← Check.resolveStmtExpr index { val := .TInt, source := index.source }
      let elemTy : HighTypeMd ← match ((← get).typeLattice.unfold arrayTy).val with
        | .TArray elem => pure elem
        | .Unknown => pure { val := .Unknown, source := vs }
        | _ =>
          typeMismatch array'.source none "expected an array type" arrayTy
          pure { val := .Unknown, source := vs }
      pure (Sum.inl ((⟨.ArrayElement array' index', vs⟩ : VariableMd), elemTy))
    | ⟨.Declare param, vs⟩ =>
      let ty' ← match param.type with
        | some ty => resolveHighType ty
        | none =>
          -- Unannotated multi-assign target: adopt the RHS component type.
          -- When the RHS provides no matching component (arity mismatch, or a
          -- non-multi-valued RHS), bind `Unknown` — `componentTypes` or the
          -- tuple check below reports the single mismatch diagnostic, and the
          -- gradual binding suppresses cascades on later uses.
          match compTy with
          | some t => declInferValueType param.name vs t
          | none => pure { val := .Unknown, source := vs }
      pure (Sum.inr ((param, ty', vs) : Parameter? × HighTypeMd × FileRange))
  let targetTys := pending.map fun p =>
    match p with
    | .inl (_, ty) => ty
    | .inr (_, ty', _) => ty'
  let expectedTy : HighTypeMd := match targetTys with
    | [single] => single
    | _        => { val := .MultiValuedExpr targetTys, source := source }
  -- The value is resolved while the declared names are still out of scope.
  let value' ← match inferInfo with
    | some (value', valueTy) =>
      -- RHS already synthesized for inference; enforce the boundary tuple-wise
      -- (unless `componentTypes` already reported an arity mismatch, which the
      -- tuple check would only restate against the `Unknown` fallback bindings).
      unless arityError do
        checkSubtype value'.source expectedTy valueTy
      pure value'
    | none => Check.resolveStmtExpr value expectedTy
  -- Only now do the declarations enter scope.
  let targets' ← pending.mapM fun p => do
    match p with
    | .inl (t, _) => pure t
    | .inr (param, ty', vs) =>
      let name' ← defineNameCheckDup param.name (.var param.name ty')
      pure (⟨.Declare ⟨name', some ty'⟩, vs⟩ : VariableMd)
  reportDuplicateTargets targets'
  pushStackTargets targets' reserved.1
  pure (.Assign targets' value', expectedTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem

/-- Check-mode rule for assignment. Synthesizes the assignment's type
    by inlining the same work as `Synth.assign` (resolving targets,
    pushing the LHS-derived `ExpectedTy` into the RHS via
    `Check.resolveStmtExpr`), then runs the standard \[⇐\] Sub
    boundary check `ExpectedTy <: T` against the surrounding `expected`
    — *unless* `T = TVoid`, the marker for statement position
    (e.g. last statement of a block whose value is being discarded).
    `Sub` against `TVoid` would only succeed when `ExpectedTy = TVoid`,
    which would reject every non-void assignment used as a statement,
    so the subsumption is skipped there. The synthesized value is
    discarded in statement position, exactly as for calls. -/
def Check.assign (exprMd : StmtExprMd)
    (targets : List VariableMd) (value : StmtExprMd)
    (expected : HighTypeMd) (source : FileRange)
    (h : exprMd.val = .Assign targets value) : ResolveM StmtExprMd := do
  -- Reuse `Synth.assign` for the target/value/expectedTy work (identical), then add the
  -- [⇐] Sub boundary check. The call is on the SAME `exprMd`, so termination is by the
  -- lexicographic tag (2 > 1 = Synth.assign's), not a subterm decrease.
  --
  -- Delegating also means the deferred-binding rule in `Synth.assign` (declared names
  -- enter scope only after the value is resolved) applies here with no duplication.
  let (synthExpr, expectedTy) ← Synth.assign exprMd targets value source h
  let assigned : StmtExprMd := { val := synthExpr, source := source }
  if expected.val matches .TVoid then pure assigned
  else castToExpected source expected expectedTy assigned
  termination_by sizeOf exprMd * 5 + 2
  decreasing_by
    all_goals (omega)

/-- (Decl-Synth, synth mode)
    ```
    x ∉ dom(Γ)    Γ ⊢ e ⇒ T
    ──────────────────────────────────────────────
    Γ ⊢ (var x := e) ⇒ T ⊣ Γ, x : T
    ```
    `var x := e`, an *unannotated* declaration (`Declare x none`) with an
    initializer. With no annotation to push into the RHS, we *synthesize* the
    initializer's type `T` and adopt it for the binding. The node is rewritten
    to `Assign [⟨.Declare x (some T)⟩] e`, so no `none` annotation survives
    resolution. This rule handles the sole-target form; unannotated declared
    targets of a *multi-target* `assign var x, y := call()` are recovered
    component-wise inside `Synth.assign`/`Check.assign`. The synthesized type
    is `T`, matching `Synth.assign`'s single-target case.

    Scoping: the initializer is synthesized *before* `defineNameCheckDup`
    introduces the binding, so `e` cannot see the `x` being declared — a
    self-referential `var x := x + 1` reports "'x' is not defined" (or reads
    an outer `x` if one is in scope).

    `Synth.assign`/`Check.assign` follow the *same* scoping for annotated declarations
    (`var x : int := x + 1`): they resolve the value while the declared names are still
    out of scope, and bind them afterwards. That symmetry is what keeps resolution
    idempotent — this function rewrites `var x := e` into the annotated form, so
    re-resolving an already-resolved declaration still binds its initializer in the
    enclosing scope rather than to the declaration itself. See the comment on
    `Synth.assign`.

    Pinned by `selfRefNoOuter`/`selfRefOuterShadow` for the unannotated form and
    `annotatedSelfRefOuterShadow` for the annotated form, in
    `ResolutionTypeCheckTests`. -/
def Synth.declInfer (exprMd : StmtExprMd)
    (name : Identifier) (vs : FileRange) (value : StmtExprMd)
    (source : FileRange)
    (h : exprMd.val = .Assign [⟨.Declare ⟨name, none⟩, vs⟩] value) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let (value', valueTy) ← Synth.resolveStmtExpr value
  let bindTy ← declInferValueType name value'.source valueTy
  let name' ← defineNameCheckDup name (.var name bindTy)
  pure (.Assign [⟨.Declare ⟨name', some bindTy⟩, vs⟩] value', bindTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    simp only [StmtExpr.Assign.sizeOf_spec] at hsz
    omega

/-- (Decl-Synth, check mode) `var x := e` (`Declare x none` with initializer)
    where a type `A` is expected (e.g. as the value-producing last statement of
    a checked block). Synthesizes the initializer's type and adopts it for the
    binding (see `Synth.declInfer`), then runs the standard \[⇐\] Sub boundary
    check `T <: A` against the surrounding `expected` — *unless* `A = TVoid`
    (statement position), exactly as in `Check.assign`. -/
def Check.declInfer (exprMd : StmtExprMd)
    (name : Identifier) (vs : FileRange) (value : StmtExprMd)
    (expected : HighTypeMd) (source : FileRange)
    (h : exprMd.val = .Assign [⟨.Declare ⟨name, none⟩, vs⟩] value) :
    ResolveM StmtExprMd := do
  let (value', valueTy) ← Synth.resolveStmtExpr value
  let bindTy ← declInferValueType name value'.source valueTy
  let name' ← defineNameCheckDup name (.var name bindTy)
  let declared : StmtExprMd := { val := .Assign [⟨.Declare ⟨name', some bindTy⟩, vs⟩] value', source := source }
  if expected.val matches .TVoid then pure declared
  else castToExpected source expected bindTy declared
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    simp only [StmtExpr.Assign.sizeOf_spec] at hsz
    omega

-- ### Increment / decrement

/-- (IncrDecr)
    ```
    Γ ⊢ target ⇒ T    T ∈ {int, int-based constrained}
    ─────────────────────────────────────────────────
    Γ ⊢ IncrDecr mode op target ⇒ T
    ```
    `++`/`--` reads and writes its target, so it synthesizes the target's
    own type. The target is resolved the same way as an `Assign` target (a
    `Local` is resolved against scope; a `Field` synthesizes its receiver
    and resolves the field against it; the `Declare` form should not occur —
    the translator rejects it — and is handled conservatively). The element
    type is then checked by `checkIncrDecrTargetType`, which emits a Laurel
    diagnostic when `++`/`--` is applied to an unsupported type (`bv`,
    `real`, `float64`) rather than letting a raw Core unification error leak
    from the later `EliminateIncrDecrAndCompoundAssign` lowering. Used in expression position
    (`var y := ++x`, `if x++ > 0`, `f(x++)`); in statement position the
    yielded value is discarded by `Check.statement`. -/
def Synth.incrDecr (exprMd : StmtExprMd)
    (mode : IncrDecrMode) (op : IncrDecrOp) (target : VariableMd)
    (source : FileRange)
    (h : exprMd.val = .IncrDecr mode op target) :
    ResolveM (StmtExpr × HighTypeMd) := do
  -- Resolve the target and compute its (concretized) type together, so a `.Field`
  -- target's holder type comes from the authoritative synthesizer.
  let (target', resultTy) ← match h_tgt : target.val with
    | .Local ref =>
      let ref' ← resolveRef ref source
      pure ((⟨.Local ref', target.source⟩ : VariableMd), ← getVarType ref)
    | .Field tgt fieldName =>
      let (tgt', holderTy) ← castReceiver (← Synth.resolveStmtExpr tgt)
      let fieldName' ← resolveFieldRef fieldName source holderTy
      pure ((⟨.Field tgt' fieldName', target.source⟩ : VariableMd), ← concretizeFieldType holderTy fieldName')
    | .Stack t => do
      stackNotUpdatable target.source
      pure ((⟨.Stack t, target.source⟩ : VariableMd), t.getD { val := .Unknown, source := target.source })
    | .ArrayElement a i => do
      typeMismatch target.source none "an array element cannot be incremented or decremented in place" { val := .Unknown, source := target.source }
      pure ((⟨.ArrayElement a i, target.source⟩ : VariableMd), { val := .Unknown, source := target.source })
    | .Declare param =>
      -- Should not occur — the translator rejects a declaration target;
      -- treat conservatively by resolving its type only.
      let ty' ← match param.type with
        | some ty => resolveHighType ty
        | none => pure { val := .Unknown, source := target.source }
      pure ((⟨.Declare ⟨param.name, some ty'⟩, target.source⟩ : VariableMd), ty')
  checkIncrDecrTargetType op target' source
  pure (.IncrDecr mode op target', resultTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    have hsz2 := target.sizeOf_val_lt
    rw [h_tgt] at hsz2
    term_by_mem

/-- (CompoundAssign)
    ```
    Γ ⊢ target ⇒ T    T accepts op    Γ ⊢ rhs ⇐ T
    ─────────────────────────────────────────────
    Γ ⊢ CompoundAssign op target rhs ⇒ T
    ```
    `x op= e` reads and writes its target, so it synthesizes the target's own type
    `T` and checks the RHS against it. Reviewable by analogy to two existing rules:
    target resolution is identical to `Synth.incrDecr` (including the conservative
    `.Declare` arm — unlike `Synth.assign`, the target is never *introduced*, so no
    `defineNameCheckDup`); the RHS is then checked against the single target type with
    `Check.resolveStmtExpr`, as `Synth.assign` does for its (here always single) target.
    The element type is checked by `checkCompoundAssignTargetType`. Used in expression
    position (`var y := (x += 2)`); in statement position the value is discarded by
    `Check.statement`. -/
def Synth.compoundAssign (exprMd : StmtExprMd)
    (op : Operation) (target : VariableMd) (rhs : StmtExprMd)
    (source : FileRange)
    (h : exprMd.val = .CompoundAssign op target rhs) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let target' ← match h_tgt : target.val with
    | .Local ref =>
      let ref' ← resolveRef ref source
      pure (⟨.Local ref', target.source⟩ : VariableMd)
    | .Field tgt fieldName =>
      let (tgt', holderTy) ← castReceiver (← Synth.resolveStmtExpr tgt)
      let fieldName' ← resolveFieldRef fieldName source holderTy
      pure (⟨.Field tgt' fieldName', target.source⟩ : VariableMd)
    | .Stack t => do
      stackNotUpdatable target.source
      pure (⟨.Stack t, target.source⟩ : VariableMd)
    | .ArrayElement a i => do
      typeMismatch target.source none "an array element cannot be the target of a compound assignment" { val := .Unknown, source := target.source }
      pure (⟨.ArrayElement a i, target.source⟩ : VariableMd)
    | .Declare param =>
      -- Should not occur — the translator rejects a declaration target;
      -- treat conservatively by resolving its type only.
      let ty' ← match param.type with
        | some ty => resolveHighType ty
        | none => pure { val := .Unknown, source := target.source }
      pure (⟨.Declare ⟨param.name, some ty'⟩, target.source⟩ : VariableMd)
  checkCompoundAssignTargetType op target' source
  let resultTy ← match target'.val with
    | .Local ref => getVarType ref
    | .Declare param => pure (param.type.getD { val := .Unknown, source := target.source })
    | .Stack t => pure (t.getD { val := .Unknown, source := target.source })
    | .Field _ fieldName => getVarType fieldName
    | .ArrayElement .. => pure { val := .Unknown, source := target.source }
  let rhs' ← Check.resolveStmtExpr rhs resultTy
  pure (.CompoundAssign op target' rhs', resultTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    -- Two recursive calls, two obligations. `Check rhs` (rhs is a direct subterm)
    -- needs only the CompoundAssign step; `Synth tgt` (the `.Field` arm, where `tgt`
    -- is nested inside `target`) also needs the `target` step — hence the `try`.
    -- This is `Synth.incrDecr`'s proof generalised with `all_goals` to also cover
    -- the rhs obligation, using mainline's `term_by_mem` to close.
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      try (have hsz2 := target.sizeOf_val_lt
           rw [h_tgt] at hsz2)
      term_by_mem

-- ### Calls

/-- Cases on the arity of the callee's declared outputs.
    ```
    Γ(callee) = static-procedure with inputs Ts                  (Static-Call)
      and output [T'] (single output)
    Γ ⊢ args_i ⇐ Ts_i (pairwise)
    ──────────────────────────────────────────────────────
    Γ ⊢ Call none callee args ⇒ T'

    Γ(callee) = static-procedure with inputs Ts                  (Static-Call-Multi)
      and outputs [T_1; …; T_n] (n ≥ 2)
    Γ ⊢ args_i ⇐ Ts_i (pairwise)
    ──────────────────────────────────────────────────────
    Γ ⊢ Call none callee args ⇒ MultiValuedExpr [T_1; …; T_n]
    ```
    A callee with *zero* outputs synthesizes `TVoid` (the n = 0 case).
    The two rules differ only in *output* arity — argument checking is
    identical. Callee is resolved against the expected kinds (parameter,
    static procedure, datatype constructor, datatype destructor, constant);
    each argument is *checked* against the corresponding parameter type. The
    bidirectional push lets impure-expression arguments (`{x := 1; x}`,
    `if c then …`, holes) flow through their own check rules instead of
    bottoming out at the synth wildcard.

    When the callee resolves to a static procedure with a known parameter
    count and the call supplies *more* arguments than it declares, an
    over-arity diagnostic is emitted (the surplus arguments are still
    resolved first, against `Unknown`, so errors inside them are reported
    too). The check fires *only* for genuine procedures (`procArity`); for an
    unresolved name (where `paramTypes = []` purely because the name was not
    found), a datatype constructor/tester, a parameter, or a constant, no
    arity diagnostic is emitted — surplus arguments are checked against
    `Unknown`, the gradual escape hatch, exactly as before, so no
    spurious/duplicate diagnostic is produced. Under-arity (too few
    arguments) is deliberately not flagged.

    The result type is the (possibly multi-valued) declared output type
    from `getCallInfo`.

    `priorTypeArgs` is whatever a PREVIOUS resolution stamped on this node. It is recomputed rather
    than trusted: the post-pass re-resolution (`LaurelCompilationPipeline`) re-runs this rule on an
    already-resolved tree, and the instantiation must be re-derived from the current types, since an
    intervening pass may have changed them. Two exceptions keep it: an `implicit` procedure's
    recorded arguments are its instantiation, since resolution inserted the call at exactly those
    arguments, and a generic datatype constructor's fill the parameters its arguments and slot leave
    undetermined. -/
def Synth.staticCall (exprMd : StmtExprMd)
    (callee : Identifier) (args : List StmtExprMd) (priorTypeArgs : List HighTypeMd)
    (source : FileRange)
    (h : exprMd.val = .Call none callee args priorTypeArgs)
    (expected? : Option HighTypeMd := none) :
    ResolveM (StmtExpr × HighTypeMd) := do

  -- Overload-failure marker: `UniqueOverloadNames` rewrites failed call sites to
  -- this reserved prefix. Resolve arguments (so errors inside them still surface),
  -- then return Unknown silently — the real diagnostic was already emitted.
  if callee.text.startsWith overloadFailurePrefix then
    let args' ← args.attach.mapM (fun ⟨a, hMem⟩ => do
      have := hMem
      Prod.fst <$> Synth.resolveStmtExpr a)
    return (.Call none { callee with uniqueId := none } args' [],
            { val := .Unknown, source := callee.source })

  -- Overloaded static procedure: more than one procedure is registered under
  -- this name. The flat `scope` only remembers the last one, so the normal
  -- single-definition path below can't pick the right one. Instead synthesize
  -- the argument types once and collect every overload whose parameters accept
  -- them (`selectOverloads`):
  --   * exactly one match  → the resolved callee, stamped with its own id;
  --   * no match           → "no overload matches" error;
  --   * two or more matches → an ambiguous call. Registration only rejects
  --     pairwise-overlapping signatures, which does not preclude a call that
  --     matches two non-overlapping overloads (a common descendant under
  --     multiple inheritance, or a gradual `Unknown` argument that matches
  --     all). Rather than silently pick the first declaration, this is
  --     reported so the ambiguity is visible at the call site.
  -- A non-overloaded name has at most one candidate and falls through.
  let candidates := (← get).overloads.getD callee.text []
  if candidates.length > 1 then
    let resolved ← args.attach.mapM (fun ⟨a, hMem⟩ => do
      have := hMem
      Synth.resolveStmtExpr a)
    let args' := resolved.map (·.1)
    let argTys := resolved.map (·.2)
    let ctx := (← get).typeLattice
    -- An argument may synthesize to `.Unknown` (an untyped hole `<?>`, an
    -- undefined identifier, an `if`-`then`-`else` whose branches are Unknown,
    -- …). `.Unknown` is a consistent subtype of every parameter type, so it
    -- cannot *discriminate* between overloads — but the other arguments still
    -- can. So we always run the selection and only treat an unresolved result as
    -- benign when an `Unknown` argument is what made it unresolved: reporting
    -- "no overload matches" / "ambiguous call" there would be a spurious error
    -- stacked on top of (or masking) the argument's own real error.
    --
    -- Selecting on the informative arguments alone is what lets `1 + <?>` still
    -- resolve to the `int` overload of `$add` — which in turn lets
    -- `InferHoleTypes` read that overload's parameter types and give the hole a
    -- type instead of leaving it `Unknown`.
    --
    -- Suppression has to ask whether the `Unknown` is *why* selection failed, not
    -- merely whether one is present. A concrete argument that no candidate accepts
    -- rules out every overload on its own, and it does so whether or not a hole
    -- sits beside it: blaming the hole there hides the operand that is actually
    -- wrong. `1 + <?>` stays silent because `1` is accepted by the `int` overload,
    -- so no argument is individually to blame; `<?> + "hello"` reports, because
    -- `"hello"` is rejected by every overload of `$add`.
    let hasUnknownArg := argTys.any (·.val matches .Unknown)
    let culpritArg : Bool :=
      (argTys.zipIdx.any fun (argTy, i) =>
        !(argTy.val matches .Unknown) &&
        candidates.all fun (_, proc) =>
          match (openInputTypes proc)[i]? with
          | some p => !isConsistentSubtype ctx argTy p
          -- An arity mismatch is not this argument's fault; leave the blame to
          -- another position (or to `hasUnknownArg` if there is none).
          | none => false)
    -- Stay quiet only when a hole is present *and* no concrete argument is to
    -- blame — then the argument's own diagnostic already covers the failure.
    let suppressDiagnostic := hasUnknownArg && !culpritArg
    match selectOverloads ctx candidates argTys with
    | [(id, proc)] =>
      let callee' := { callee with uniqueId := some id }
      -- A GENERIC selected overload joins the shared generic path below, so its type arguments are
      -- inferred and any left undetermined reported, exactly as for a non-overloaded generic. The
      -- lookup that path starts from cannot serve an overloaded name, hence the selected procedure
      -- is handed over directly. A monomorphic overload reports its declared result as is.
      if proc.typeArgs.isEmpty then
        return (.Call none callee' args' [], procResultType callee.source proc)
      -- STOPGAP: see bareTypeParameterStopgap
      let inst ← instantiateCall proc.typeArgs (proc.inputs.map (·.type))
        (procResultType callee.source proc) source (stopgapCallee? := some proc)
      let (args', typeArgs, ty) ← finishCall callee.text callee.text inst
        resolved expected? (quiet := false) source
      return (.Call none callee' args' typeArgs, ty)
    | [] =>
      unless suppressDiagnostic do
        let diag := diagnosticFromSource source
          s!"no overload of '{callee}' matches the argument types"
        modify fun s => { s with errors := s.errors.push diag }
      return (.Call none { callee with uniqueId := none } args' [],
              { val := .Unknown, source := callee.source })
    | _ =>
      -- Genuinely ambiguous. When an `Unknown` argument is the reason several
      -- overloads still match, that is not a user-visible ambiguity — it is
      -- missing information — so report nothing and degrade to `Unknown`, as
      -- the single-definition path does.
      unless suppressDiagnostic do
        let diag := diagnosticFromSource source
          s!"ambiguous call to '{callee}': the argument types match more than one overload"
        modify fun s => { s with errors := s.errors.push diag }
      return (.Call none { callee with uniqueId := none } args' [],
              { val := .Unknown, source := callee.source })

  -- GENERIC callee. Runs AFTER overload selection: `scope` keeps only the last definition of an
  -- overloaded name, so an overloaded generic must go through `selectOverloads` above.
  let genericProc? : Option Procedure := match ← calleeEntry callee with
    | some (_, .staticProcedure proc) | some (_, .instanceProcedure _ proc) =>
      if proc.typeArgs.isEmpty then none else some proc
    | _ => none
  if let some gproc := genericProc? then
    let forced? := implicitForcedTypeArgs gproc priorTypeArgs
    let callee' ← resolveRef callee source
      (expected := #[.parameter, .staticProcedure, .datatypeConstructor, .datatypeDestructor, .constant])
    -- STOPGAP: see bareTypeParameterStopgap
    let inst ← instantiateCall gproc.typeArgs
      (gproc.inputs.map (·.type)) (procResultType callee.source gproc) source (stopgapCallee? := some gproc)
    let forcedVars := match forced? with
      | some forced => inst.atInferVars ((gproc.typeArgs.map (·.text)).zip forced
          |>.foldl (fun m (p, t) => m.insert p t) {})
      | none => {}
    recordInferSolutions (forcedVars.fold (fun m k v => m.insert k v.val) {}) source
    let hints := addMissingBindings forcedVars (expectedHints (← get).typeLattice inst expected?)
    let resolved ← Synth.callArgs exprMd args (fun a hMem => by
        have hsz := exprMd.sizeOf_val_lt
        rw [h] at hsz
        term_by_mem) inst.params hints (exactExpected (← get).typeLattice inst expected?)
    let args' := resolved.map (·.1)
    let argTys := resolved.map (·.2)
    -- OPERAND SHAPE guards for the equality wrappers. These are not typing rules — no signature
    -- can express them — so they live here rather than in the inference: a `MultiValuedExpr`
    -- operand is a multi-output call used in value position, an internal pseudo-type with no
    -- Core lowering that crashes a later pass as a `StrataBug`; and a `TVoid` operand satisfies
    -- inference against another `TVoid` while carrying no value to compare. Reported per
    -- operand, then we stop — an inference diagnostic stacked on top would only cascade.
    let eqOpName? : Option String :=
      if callee.text == Operation.Eq.procName then some "=="
      else if callee.text == Operation.Neq.procName then some "!=" else none
    if let some eqOp := eqOpName? then
      let mut hasMulti := false
      for (a, aTy) in args'.zip argTys do
        if aTy.val matches .MultiValuedExpr _ then
          let diag := diagnosticFromSource a.source
            "multi-output call cannot be used as a value here; it returns multiple values. Unpack it into separate variables first"
          modify fun s => { s with errors := s.errors.push diag }
          hasMulti := true
      if hasMulti then
        return (.Call none callee' args' [], { val := .TBool, source := source })
      -- A void operand is reported with the SAME pairwise wording as a type disagreement, so the
      -- two read alike at a call site. Emitted once for the pair, not once per operand.
      match argTys with
      | [lhsTy, rhsTy] =>
        if lhsTy.val matches .TVoid || rhsTy.val matches .TVoid then
          let diag := diagnosticFromSource source
            s!"cannot compare '{formatType lhsTy}' with '{formatType rhsTy}' using '{eqOp}'"
          modify fun s => { s with errors := s.errors.push diag }
          return (.Call none callee' args' [], { val := .TBool, source := source })
      | _ => pure ()
    let resolved ← if eqOpName?.isSome then do
        let (cast, castTys) ← castComparisonOperands args' argTys
        pure (cast.zip castTys)
      else pure resolved
    let (args', typeArgs, ty) ← finishCall callee.text callee.text inst resolved expected?
      (quiet := false) source
    -- `zip` pairs only as far as the shorter list, so a surplus argument would otherwise reach Core
    -- and fail there as an arity mismatch with no source range and no callee name. Under-arity is
    -- deliberately not flagged.
    if args'.length > inst.params.length then
      let diag := diagnosticFromSource source
        s!"call to '{callee}' expects {inst.params.length} argument(s) but {args'.length} were provided"
      modify fun s => { s with errors := s.errors.push diag }
    return (.Call none callee' args' typeArgs, ty)

  -- GENERIC DATATYPE DESTRUCTOR: `Opt..v!(o)` is a generic call like any other
  -- (`instantiateCall`): its one parameter is the datatype at the call's inference variables,
  -- `Opt<?T>`, and its result the field's type at them, `?T`. So the receiver is checked against
  -- the datatype (`Opt..v!(rk)` with `rk: Rock` is rejected) and solves its type arguments, and
  -- one it leaves open (`Opt..v!(Non())`) is solved by the expected type or reported.
  --
  -- Only for a field type that actually mentions a parameter: a concrete field (`Pair..fst` at
  -- `first: int`) is already precise from `getCallInfo`, so it takes the ordinary path below and
  -- keeps its bidirectional argument check. Same for a non-generic datatype (`IntList..tail!`).
  let destructor? : Option (Identifier × Parameter) := match ← calleeEntry callee with
    | some (_, .datatypeDestructor dtName fld) => some (dtName, fld)
    | _ => none
  if let some (dtName, fld) := destructor? then
    let dtParams ← datatypeTypeParamNames dtName.text
    let ctx := (← get).typeLattice
    if !dtParams.isEmpty && mentionsTypeParam ctx dtParams fld.type then
      let callee' ← resolveRef callee source
        (expected := #[.parameter, .staticProcedure, .datatypeConstructor, .datatypeDestructor, .constant])
      let receiverShape : HighTypeMd :=
        { val := .Applied { val := .UserDefined dtName, source := source }
                          (dtParams.map (fun p => { val := HighType.TVar (mkId p), source := source })),
          source := source }
      let inst ← instantiateCall (dtParams.map mkId) [receiverShape]
        fld.type source
      let resolved ← Synth.callArgs exprMd args (fun a hMem => by
          have hsz := exprMd.sizeOf_val_lt
          rw [h] at hsz
          term_by_mem) inst.params (expectedHints ctx inst expected?) (exactExpected ctx inst expected?)
      let (args', typeArgs, ty) ← finishCall callee.text dtName.text inst resolved expected?
        (quiet := false) source
      -- An `Unknown` receiver (a hole, an undefined name) keeps the result gradual: a hole is typed
      -- later (`InferHoleTypes`), and an open variable for it would outlive its statement.
      if resolved.any (·.2.val matches .Unknown) then
        return (.Call none callee' args' [], { val := .Unknown, source := callee.source })
      return (.Call none callee' args' typeArgs, ty)

  let callee' ← resolveRef callee source
    (expected := #[.parameter, .staticProcedure, .datatypeConstructor, .datatypeDestructor, .constant, .coroutineType])
  let (retTy, paramTypes) ← getCallInfo callee
  -- A datatype constructor call is type-checked here, at resolution time, rather
  -- than deferred to Core: each argument is checked against its declared field
  -- type. `getCallInfo` reports no parameter types for a constructor (its result
  -- is the datatype itself), so the field types are read off the constructor's
  -- own node. The one slot that cannot be checked is a field whose type is one of
  -- the datatype's type parameters: that is a genuine (erased) type variable,
  -- satisfied by an argument of any type, so there is nothing to check against at
  -- the call site — the argument is synthesized but left unconstrained. Argument
  -- arity is checked in full. (A tester like `Foo..isBar` resolves to a
  -- `.staticProcedure`, never a `.datatypeConstructor`, so it takes the ordinary
  -- procedure path below.)
  let ctorNode? ← calleeEntry callee
  if let some (_, .datatypeConstructor typeName ctor) := ctorNode? then
    -- The datatype's own type parameters (empty for a non-generic datatype).
    let dtParams : List Identifier := match (← get).scope.get? typeName.text with
      | some (_, .datatypeDefinition dt) => dt.typeArgs
      | _ => []
    let typeParams := dtParams.map (·.text)
    if args.length != ctor.args.length then
      let diag := diagnosticFromSource source
        s!"constructor '{callee}' expects {ctor.args.length} argument(s) but {args.length} were provided"
      modify fun s => { s with errors := s.errors.push diag }
    let ctx := (← get).typeLattice
    -- Pad with `Unknown` so a surplus argument (arity already reported) is still
    -- resolved — surfacing any error inside it; a missing one is dropped by `zip`.
    -- Each pad carries the surplus argument's own source, so any diagnostic from
    -- resolving it points at that argument.
    let fieldTys : List HighTypeMd :=
      ctor.args.map (·.type)
        ++ (args.drop ctor.args.length).map (fun a => { val := .Unknown, source := a.source })
    -- CHECK DIRECTION for a generic constructor, mirroring the generic-procedure path above.
    -- A constructor's declared result is the bare datatype (`getCallInfo` reports
    -- `.UserDefined Opt`), which as a bare head is a wildcard every use would pass. Binding the
    -- parameters from the expected type first gives the call its own instantiation and lets each
    -- field slot be handed its concrete type, so `var o: Opt<bool> := Som(5)` is rejected.
    let ctorRetShape : HighTypeMd :=
      { val := .Applied { val := .UserDefined typeName, source := source }
                        (typeParams.map (fun p => { val := HighType.TVar (mkId p), source := source })),
        source := source }
    let ctorExpected? := ctorExpectedType ctx typeName expected?
    let inst ← instantiateCall dtParams fieldTys ctorRetShape source
    let forcedCtor := inst.atInferVars (forcedTypeSubst typeParams priorTypeArgs)
    let hints := addMissingBindings forcedCtor (expectedHints ctx inst ctorExpected?)
    let resolvedArgs ← Synth.callArgs exprMd args (fun a hMem => by
        have hsz := exprMd.sizeOf_val_lt
        rw [h] at hsz
        term_by_mem) inst.params hints (exactExpected (← get).typeLattice inst ctorExpected?)
    -- "Cannot infer" is left out when the expected type already NAMES this datatype. The user did
    -- annotate; if the annotation still leaves a parameter open it is malformed
    -- (`var o: Option := Nothing()` for `Option<T>`), and the type-argument arity diagnostic on the
    -- annotation is the message to act on. Adding "cannot infer T" on top would just restate it
    -- from the other side.
    let expectedAlreadyReported : Bool := match ctorExpected? with
      | some exp =>
        exp.val matches .Unknown ||
          (match (highBaseName? (ctx.unfold exp).val) with
           | some n => n.text == typeName.text
           | none => false)
      | none => false
    let (args', typeArgs, ctorTy) ← finishCall callee.text typeName.text inst resolvedArgs
      ctorExpected? (quiet := expectedAlreadyReported) source (forced := forcedCtor)
    -- The INSTANTIATED datatype, an open parameter as its inference variable, which a use of the
    -- result may still solve; recorded on the node in the datatype's parameter order too. An open
    -- parameter that is not reported (an `Unknown` expected type, or a malformed annotation with
    -- its own arity diagnostic) gets the bare head and records nothing.
    let bare := typeParams.isEmpty || (expectedAlreadyReported && !(← openTypeParams inst).isEmpty)
    return (.Call none callee' args' (if bare then [] else typeArgs), if bare then retTy else ctorTy)
  -- Surplus arguments (an arity error, reported below) have no declared
  -- parameter type. Pad with `.Unknown` carrying each surplus argument's own
  -- source, so diagnostics point at the offending argument.
  let expectedTys : List HighTypeMd :=
    paramTypes ++ (args.drop paramTypes.length).map (fun a => { val := .Unknown, source := a.source })
  -- The receiver of a non-generic datatype's destructor is synthesized at that datatype, so a
  -- generic call in it is solved: `D..ref!(mk())`, and `Composite..ref!(mk())`, which
  -- `LowerComposite` makes of `ct == mk()`, also when the receiver is a block or an `if`. The
  -- receiver is still not checked, as any destructor's is not (`getCallInfo`).
  let recvHint? : Option HighTypeMd ← match ctorNode? with
    | some (_, .datatypeDestructor dtName _) => do
      if (← datatypeTypeParamNames dtName.text).isEmpty then
        pure (some { val := .UserDefined dtName, source := callee.source })
      else pure none
    | _ => pure none
  let args' ← (args.attach.zip expectedTys).mapM (fun (⟨a, hMem⟩, paramTy) => do
    have := hMem
    match recvHint? with
    | some hint => Prod.fst <$> Synth.resolveStmtExpr a (some hint)
    | none => Check.resolveStmtExpr a paramTy)
  -- Over-arity check: reject calls that supply MORE arguments than the callee
  -- declares, but *only* when the callee genuinely resolves to a procedure with
  -- a known parameter count (`procArity`). For any other resolution kind —
  -- unresolved name, datatype constructor/tester, parameter, constant — we leave
  -- the Unknown-padding behavior above untouched, so no spurious/duplicate
  -- arity diagnostic is emitted (an unresolved name already reported "not
  -- defined"). Args are resolved above regardless, so errors inside surplus
  -- arguments are still reported. The return type is unchanged to suppress
  -- cascading errors. Under-arity (too few args) is deliberately not flagged.
  if let some arity ← procArity callee then
    if args.length > arity then
      let diag := diagnosticFromSource source
        s!"call to '{callee}' expects {arity} argument(s) but {args.length} were provided"
      modify fun s => { s with errors := s.errors.push diag }
  pure (.Call none callee' args' [], retTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals first
      | omega
      | (have hsz := exprMd.sizeOf_val_lt
         rw [h] at hsz
         term_by_mem)

/-- STAGE 2 of a call: resolve each argument once. One whose parameter mentions an inference
    variable is synthesized and handed its slot (`argSlot`), so its type can solve the variable;
    the others are checked, keeping the bidirectional push and coercions. Returns each argument
    with its type, its parameter where it was checked.

    Calls (instance calls too, which `LiftInstanceProcedures` makes static) and allocations go
    last, so their slots have the evidence of the other arguments and of `known` (a receiver at its
    `self`, the exact expected type): in `choose<T>(setEmpty(), known)` only `known` fixes `T`. A
    call inside an `.IfThenElse` or `.Block` is not deferred. -/
def Synth.callArgs (exprMd : StmtExprMd) (args : List StmtExprMd)
    (hArgs : ∀ a ∈ args, sizeOf a < sizeOf exprMd) (params : List HighTypeMd)
    (hints : Std.HashMap String HighTypeMd) (known : List (HighTypeMd × HighTypeMd))
    : ResolveM (List (StmtExprMd × HighTypeMd)) := do
  let ctx := (← get).typeLattice
  let (deferred, immediate) := args.attach.zipIdx.partition fun (⟨a, _⟩, _) =>
    a.val matches .Call .. | .New ..
  let mut evidence := known
  let mut resolved : List (Nat × StmtExprMd × HighTypeMd) := []
  -- `argEvidence` of `evidence`, kept as its candidates: one argument's are added as it is
  -- resolved, and all are found again only once a solution may have changed a parameter's zonk, so
  -- a call with many arguments costs linear, not cubic, time.
  -- `tvarInScope` is applied to the scope at each use rather than to a copy taken once: a
  -- closure holding the scope while the arguments are resolved would make every insert into
  -- it, by the arguments' own declarations, copy the whole map.
  -- Candidates by name, as `CandidatePool`s; only the slot's own variables are decided.
  let group := fun (m : Std.HashMap String CandidatePool) (cs : List (String × HighTypeMd)) =>
    cs.foldl (fun m (n, t) => m.insert n ((m.getD n {}).add ctx t)) m
  -- The inference variables the candidates' zonked parameters mention: a new solution changes a
  -- parameter's zonk, and so its candidates, only if it solves one of them.
  let openIn := fun (s : Std.HashSet String) (ps : List HighTypeMd) =>
    ps.foldl (fun s p => (tvarIdents p.val).foldl (fun s r => if isInferVar r then s.insert r.text else s) s) s
  let knownZ ← (known.map (·.1)).mapM zonkType
  let mut candidates :=
    group {} (callSiteCandidates ctx (tvarInScope (← get).scope) knownZ (known.map (·.2)))
  let mut watched := openIn {} knownZ
  let mut solvedAt := (← get).inferSolutions.size
  for (⟨a, hMem⟩, i) in immediate ++ deferred do
    have hLt := hArgs a hMem
    let p := params.getD i { val := .Unknown, source := a.source }
    if mentionsInferVar p.val then
      let sols := (← get).inferSolutions
      if sols.size != solvedAt then
        if watched.fold (fun b v => b || sols.contains v) false then
          let zs ← (evidence.map (·.1)).mapM zonkType
          let inScope := tvarInScope (← get).scope
          candidates := group {} (callSiteCandidates ctx inScope zs (evidence.map (·.2)))
          watched := openIn {} zs
        solvedAt := sols.size
      let working := (tvarIdents (ctx.unfold p).val).foldl (init := {}) fun m r =>
        if !isInferVar r || m.contains r.text then m else
        match (candidates.getD r.text {}).winner? ctx with
        | some t => m.insert r.text t
        | none => m
      let (a', aTy) ← Synth.resolveStmtExpr a (← argSlot ctx hints working p)
      evidence := evidence ++ [(p, aTy)]
      let zp ← zonkType p
      let inScope := tvarInScope (← get).scope
      candidates := group candidates (callSiteCandidates ctx inScope [zp] [aTy])
      watched := openIn watched [zp]
      resolved := resolved ++ [(i, a', aTy)]
    else
      resolved := resolved ++ [(i, ← Check.resolveStmtExpr a p, p)]
  return (List.range args.length).filterMap fun i =>
    (resolved.find? (·.1 == i)).map (·.2)
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by all_goals omega

/-- Cases on the arity of the callee's declared outputs.
    ```
    Γ ⊢ target ⇒ C                                            (Instance-Call)
    Γ(Owner$callee) = instance-procedure
      with inputs [self : S; Ts] and output [T'] (single output)
    C ≤ S (S's type parameters inferred as Ts's are)
    Γ ⊢ args_i ⇐ Ts_i (pairwise; self dropped)
    ─────────────────────────────────────────
    Γ ⊢ Call (some target) callee args ⇒ T'

    Γ ⊢ target ⇒ C                                            (Instance-Call-Multi)
    Γ(Owner$callee) = instance-procedure
      with inputs [self : S; Ts] and outputs [T_1; …; T_n] (n ≥ 2)
    C ≤ S (S's type parameters inferred as Ts's are)
    Γ ⊢ args_i ⇐ Ts_i (pairwise; self dropped)
    ─────────────────────────────────────────
    Γ ⊢ Call (some target) callee args ⇒ MultiValuedExpr [T_1; …; T_n]
    ```
    A callee with *zero* outputs synthesizes `TVoid` (the n = 0 case).
    The two rules differ only in *output* arity. Target synthesizes a composite
    `C`, and `Owner` is the most specific of `C` and its ancestors that declares
    `callee`; arguments are
    checked pairwise against the callee's parameter types after dropping
    `self`. As in `Synth.staticCall`, supplying *more* arguments than the
    callee declares (compared against the post-`self` parameter count) emits
    an over-arity diagnostic when the callee resolves to an instance
    procedure, while surplus arguments against any other resolution kind are
    still checked against `Unknown` with no arity diagnostic. Like
    `Synth.staticCall`, the push is bidirectional so block- and
    conditional-shaped arguments route through their own check rules.

    **Generic composites and methods.** The call is resolved the way `Synth.staticCall`'s
    generic path will resolve the static call `Owner$m(obj, args)` that
    `LiftInstanceProcedures` turns it into. Only its errors differ: where that call is
    rejected, what the receiver binds a type parameter to is kept, so that a mismatched
    argument is the one blamed. A method that redeclares a type parameter of its composite
    reads its type parameters as `Unknown`; the re-resolution after the lift reports the
    clash.

    **Ambiguity.** With no single most-specific declarer
    (`MemberResolution.ambiguous`) the call reports the ambiguity and stops, typed
    `Unknown`, binding no candidate: binding one would propagate a return type that
    contradicts the ambiguity. A call on a receiver that is not a composite stops the same
    way, and is reported unless an error already rejects the program: one for the receiver,
    or, for an `Unknown` receiver other than a hole or the name of a procedure or a type,
    any earlier one, which may be what typed it (`var x;` does). Arguments are still
    checked, against `Unknown`, so an error in one is not masked.

    `priorTypeArgs` is ignored and recomputed, as in `Synth.staticCall`. -/
def Synth.instanceCall (exprMd : StmtExprMd)
    (target : StmtExprMd) (callee : Identifier) (args : List StmtExprMd)
    (priorTypeArgs : List HighTypeMd) (source : FileRange)
    (h : exprMd.val = .Call (some target) callee args priorTypeArgs)
    (expected? : Option HighTypeMd := none) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let errorsBefore := (← get).errors.size
  let (target', targetTy) ← castReceiver (← Synth.resolveStmtExpr target)
  if callee.text == "length" && args.isEmpty then
    if let .TArray _ := ((← get).typeLattice.unfold targetTy).val then
      return (.ArrayLength target', { val := .TInt, source := source })
  let unbound : ResolveM (StmtExpr × HighTypeMd) := do
    let args' ← args.attach.mapM (fun ⟨a, hMem⟩ => do
      have := hMem
      Check.resolveStmtExpr a { val := .Unknown, source := a.source })
    return (.Call (some target') callee args' [], { val := .Unknown, source := callee.source })
  -- An instance procedure is registered under the container-scoped key
  -- `TypeName$method` (see `preRegisterTopLevel` / `resolveInstanceProcedure`),
  -- matching the lifted top-level static procedure that `LiftInstanceProcedures`
  -- produces, so the method is looked up under its composite's key.
  let receiverName? ← match (← targetTypeName target') with
    | some n => pure (some n)
    | none => pure (receiverTypeName? (← get).typeLattice targetTy.val)
  let lookupKey ← match receiverName? with
    | some tyName => do
      -- An instance procedure is registered ONLY under its DECLARING type's key, so an
      -- inherited call must find which ancestor of the receiver's static type declares
      -- `callee` -- by MOST-SPECIFIC
      -- declarer, rejecting an incomparable diamond rather than picking silently. The
      -- receiver reaches the winner's `self` parameter by the ordinary subtype check.
      --
      -- The DECLARED type selects the member DECLARER: `b : Base` binds the lifted key
      -- `Base$m`. Under dynamic dispatch,
      -- `LiftInstanceProcedures` generates `Base$m` as a runtime-tag DISPATCHER (with the
      -- real body at `Base$m$impl`), so for `b : Base` holding a `Sub` that overrides `m`,
      -- `b#m` binds Base.m's contract but the Sub override actually RUNS. This is sound
      -- because `CheckOverrideRefinement` (the Liskov pass, gated on the same
      -- `virtualDispatchFamilies` enumerator as dispatcher generation) proves every override
      -- refines its parent's contract (Parent.pre ⇒ Child.pre, Child.post ⇒ Parent.post), so
      -- the parent contract bound here holds for whatever override dispatch selects. (jverify
      -- enforces its own monomorphism check on its side.)
      match ← methodDeclarer tyName callee with
      | .resolved owner => pure (containerScopedName (mkId owner) callee)
      | .ambiguous candidates =>
        let names := String.intercalate ", " candidates
        let diag := diagnosticFromSource source
          s!"call to '{callee.text}' is ambiguous: '{tyName}' inherits it from the \
             unrelated types {names}; declare '{callee.text}' on '{tyName}' to say \
             which one is meant"
        modify fun st => { st with errors := st.errors.push diag }
        -- Exit before binding a candidate (see **Ambiguity** above); arguments
        -- are still checked so an error in one is not masked.
        return (← unbound)
      | .undeclared =>
        -- No ancestor declares it; use the receiver's own key so the standard
        -- "not defined" diagnostic names the receiver type.
        pure (containerScopedName (mkId tyName) callee)
    | none =>
      -- A receiver that is not a composite leaves nothing to bind; unreported, the call would
      -- reach Core translation unlifted. **Ambiguity** above says when the report is skipped.
      let named? ← nonValueName? target'
      let byItself := target'.val matches .Hole .. || named?.isSome
      let since := if targetTy.val matches .Unknown && !byItself then 0 else errorsBefore
      unless (← get).errors.any (·.kind != .warning) (start := since) do
        let receiver := match named? with
          | some (name, kind) => s!"the {kind.name} '{name}', which is not a value"
          | none =>
            if targetTy.val matches .Unknown then "a receiver of unknown type"
            else "a non-composite receiver"
        modify fun s => { s with errors := s.errors.push (diagnosticFromSource source
          s!"'{callee.text}' is called with '#' on {receiver}; instance-method calls require a composite receiver") }
      return (← unbound)
  let resolved ← resolveRef lookupKey source (expected := #[.instanceProcedure])
  -- Preserve the user-facing callee text for diagnostics; only stamp the
  -- resolved `uniqueId` from the container-scoped lookup.
  let callee' := { callee with uniqueId := resolved.uniqueId }
  -- A key that names no instance procedure, which `resolveRef` has reported, binds nothing.
  let some (_, .instanceProcedure owner proc) := (← get).scope.get? lookupKey.text
    | return (← unbound)
  -- INSTANTIATE the composite's type parameters and the method's own. A raw receiver is read at
  -- `Unknown` arguments (`rawAtUnknown`).
  let ownerParams := match (← get).scope.get? owner.text with
    | some (_, .compositeType ct) => ct.typeArgs
    | _ => []
  let recvTy := rawAtUnknown (← get).typeLattice targetTy
  -- STOPGAP: see bareTypeParameterStopgap
  let inst ← instantiateCall (ownerParams ++ proc.typeArgs) (proc.inputs.map (·.type))
    (procResultType lookupKey.source proc) source (stopgapCallee? := some proc)
  -- The first parameter is the implicit `self` receiver, which is not supplied positionally.
  let (selfParam?, callParamTypes) : Option HighTypeMd × List HighTypeMd :=
    match inst.params with
    | p :: rest => (some p, rest)
    | [] => (none, [])
  let hints := expectedHints (← get).typeLattice inst expected?
  let resolvedArgs ← Synth.callArgs exprMd args (fun a hMem => by
        have hsz := exprMd.sizeOf_val_lt
        rw [h] at hsz
        term_by_mem) callParamTypes hints
    ((selfParam?.map (fun p => (p, recvTy))).toList ++ exactExpected (← get).typeLattice inst expected?)
  -- Where the call would be rejected over what the receiver binds, or at the receiver itself, the
  -- receiver's non-gradual bindings win, so the argument is blamed: on a `Box<int>`,
  -- `mix(true, 5)` reports `true`, and `put(anAnimal)` on a `Box<Dog>` the `Animal`. The exact
  -- expected type can settle a conflict (`evidenceWithExpected`): for
  -- `m<V>(self: V, x: V): Cell<V>` on a `Sub` with a `Dog`, an expected `Cell<Obj>` makes `V` the
  -- `Obj` both are.
  if let some selfP := selfParam? then
    let ctx := (← get).typeLattice
    -- STOPGAP: see bareTypeParameterStopgap
    let argTys ← (callParamTypes.zip resolvedArgs).mapM fun (p, _, aTy) => do
      pure (castInferenceArgTy ctx (← zonkType p) (bareTypeParameterStopgapArg ctx inst p aTy))
    let pairs := (selfP, recvTy) :: callParamTypes.zip argTys
    let alone ← argEvidence ctx (pairs.map (·.1)) (pairs.map (·.2))
    let (lifted, conflicts) ←
      evidenceWithExpected ctx pairs (exactExpected ctx inst expected?) alone.2
    let selfTy ← zonkType selfP
    unless conflicts.isEmpty && isConsistentSubtype ctx recvTy (substTypeVars lifted selfTy) do
      let recv := (← argEvidence ctx [selfP] [recvTy]).1.filter fun _ ty => !ctx.isGradualTop ty
      recordInferSolutions (recv.fold (fun m k v => m.insert k v.val) {}) source
  -- The receiver is `self`'s argument.
  let receiver := (selfParam?.map (fun _ => (target', recvTy))).toList
  let (allArgs', tyArgs, retTy) ← finishCall callee.text callee.text inst (receiver ++ resolvedArgs)
    expected? (quiet := false) source (record := proc.typeArgs.map (·.text))
  if let some selfP := selfParam? then
    unless mentionsInferVar selfP.val || isConsistentSubtype (← get).typeLattice recvTy selfP do
      modify fun s => { s with errors := s.errors.push (diagnosticFromSource target.source
        s!"cannot pass '{formatType recvTy}' as the '{formatType selfP}' receiver of \
           '{callee.text}'") }
  let (target', args') := match receiver, allArgs' with
    | [_], r :: rest => (r, rest)
    | _, _ => (target', allArgs')
  -- Over-arity check (mirrors `Synth.staticCall`): reject calls supplying more
  -- arguments than the callee declares, comparing against the post-`self`
  -- parameter count. Args are resolved above regardless.
  if args.length > callParamTypes.length then
    let diag := diagnosticFromSource source
      s!"call to '{callee}' expects {callParamTypes.length} argument(s) but {args.length} were provided"
    modify fun s => { s with errors := s.errors.push diag }
  pure (.Call (some target') callee' args' tyArgs, retTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals first
      | omega
      | (have hsz := exprMd.sizeOf_val_lt
         rw [h] at hsz
         term_by_mem)


-- ### Object forms


/-- The user-facing reason the target type of an `is`/`as` cannot be accepted, or `none` if it can
    be. Shared by both operators, so their wording cannot drift and the reason is worded by the
    same match that decides the rejection.
    `is`/`as` are only implemented for composite types — lowering keys off a runtime type tag
    only composites carry, and only a composite target has a `downcast$T` helper (both
    `LowerComposite`). A non-composite target that slips through reaches lowering and fails
    as an internal error (dangling `downcast$T`, or a silently mis-verifying `.Hole`); rejecting it
    here turns that into a clean diagnostic. Rejected shapes:
    - datatype / primitive / collection: no type tag, no `downcast$T`.
    - `.TVar`: Laurel type parameters are unconstrained (no `<T extends C>`), so `x as T` can never
      be statically known to target a composite — which is why that arm's message names the missing
      bound rather than claiming the target is not a composite. Rejecting up front also pre-empts
      the case where monomorphization concretizes `T` to a non-composite and trips this check
      *after* resolution, where the user error would surface as a compiler bug.
    `unfold` first, so an alias/constrained type is judged by its base (an alias OF a composite is
    fine). That is why the type-parameter wording says the target *resolves to* one: `type I<T> = T`
    makes `x as I<T>` take that arm, and `I<T>` is an alias, not a type parameter.
    `.Unknown` (a prior error) passes through, stacking no cascading diagnostic. -/
def castTargetRejection? (op : String) (ctx : TypeLattice) (ty : HighTypeMd) : Option String :=
  let rule := s!"'{op}' is only supported for composite (class) types"
  match (ctx.unfold ty).val with
  | .Unknown => none
  | .TVar _ =>
    some s!"{rule}; '{formatType ty}' resolves to a type parameter, which has no declared bound \
            and so may be instantiated at a non-composite type"
  | u =>
    let loweredComposite := (highBaseName? u).any (·.text == compositeTypeName.text) && !highEq ⟨u, ty.source⟩ ty
    if loweredComposite || (highBaseName? u).any (fun name => ctx.parentExprMap.contains name.text) then none
    else some s!"{rule}; '{formatType ty}' is not a composite type"

/-- (AsType)
    ```
    Γ ⊢ target ⇒ U
    U ~ T  ∨  U <: T  ∨  T <: U  ∨  ∃ D. D <: U ∧ D <: T  (D a non-generic composite)
    ──────────────────────────────────────────────
    Γ ⊢ AsType target T ⇒ T
    ```
    `target` synthesizes some type `U`; the cast is allowed when `U` and
    `T` sit in the same lineage modulo gradual `Unknown` — either
    consistent after unfolding aliases/constrained types (e.g. `5 as Int`
    where `Int` is a wrapper over `int`), or a subtype in either
    direction (downcast `animal as Cat` when `Cat extends Animal`,
    upcast `cat as Animal`), or a non-generic composite descends from
    both (multiple inheritance, so an `A` may be a `B`). Sibling casts
    (`Dog as Cat`) and casts between unrelated primitives (`"hi" as int`)
    are rejected. The synthesized type is `T` — the user's claim is
    honored once the relation check passes.

    `is`/`as` are supported only for COMPOSITE targets (see
    `castTargetRejection?`); a target not known to be one is rejected up front. -/
def Synth.asType (exprMd : StmtExprMd)
    (target : StmtExprMd) (ty : HighTypeMd)
    (h : exprMd.val = .AsType target ty) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let (target', targetTy) ← castReceiver (← Synth.resolveStmtExpr target)
  let ty' ← resolveHighType ty
  let ctx := (← get).typeLattice
  if let some msg := castTargetRejection? "as" ctx ty' then
    let diag := diagnosticFromSource ty.source msg
    modify fun s => { s with errors := s.errors.push diag }
  else unless ctx.mayBeBoth targetTy ty' do
    let diag := diagnosticFromSource target.source
      s!"cannot cast unrelated type '{formatType targetTy}' to '{formatType ty'}'"
    modify fun s => { s with errors := s.errors.push diag }
  pure (.AsType target' ty', ty')
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- (IsType)
    ```
    Γ ⊢ target ⇒ U
    U ~ T  ∨  U <: T  ∨  T <: U  ∨  ∃ D. D <: U ∧ D <: T  (D a non-generic composite)
    ──────────────────────────────────────────────
    Γ ⊢ IsType target T ⇒ TBool
    ```
    Same lineage check as `AsType` — `is` only makes sense between types
    that share a lineage modulo gradual `Unknown`; testing `5 is Cat`
    is statically nonsense. The synthesized type is `TBool`. -/
def Synth.isType (exprMd : StmtExprMd)
    (target : StmtExprMd) (ty : HighTypeMd) (source : FileRange)
    (h : exprMd.val = .IsType target ty) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let (target', targetTy) ← Synth.resolveStmtExpr target
  let ty' ← resolveHighType ty
  let ctx := (← get).typeLattice
  if let some msg := castTargetRejection? "is" ctx ty' then
    let diag := diagnosticFromSource ty.source msg
    modify fun s => { s with errors := s.errors.push diag }
  else if let some guarded := (← guardedCastIsType target' targetTy ty') then
    return (guarded.val, { val := .TBool, source := source })
  else unless ctx.mayBeBoth targetTy ty' do
    -- In a `catch` guard, testing the caught exception against an unrelated type
    -- is legitimate (a Java multi-catch names an unchecked type the `try` body
    -- never throws): the test is simply never true, and `EliminateExceptions`
    -- lowers it to `false`. It is accepted silently: front ends emit such guards
    -- for valid source programs, so any diagnostic would surface to their users as
    -- a spurious report.
    let isCaughtBinding := match target'.val, (← get).catchGuardBinding with
      | .Var (.Local ref), some bid => ref.uniqueId == some bid
      | _, _ => false
    unless isCaughtBinding && ctx.unrelatedToCatchBinding targetTy ty' do
      let diag := diagnosticFromSource target.source
        s!"cannot test unrelated type '{formatType targetTy}' against '{formatType ty'}'"
      modify fun s => { s with errors := s.errors.push diag }
  pure (.IsType target' ty', { val := .TBool, source := source })
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- (RefEq)
    ```
    Γ ⊢ lhs ⇒ T_l
    Γ ⊢ rhs ⇒ T_r
    isReference T_l
    isReference T_r
    T_l ~ T_r
    ──────────────────────────────────────────────────
    Γ ⊢ ReferenceEquals lhs rhs ⇒ TBool
    ```
    Both operands must be reference types (`UserDefined` or `Unknown`) —
    reference equality is meaningless on primitives. They must also be
    mutually CONSISTENT (`isConsistent`, symmetric), which for two
    `UserDefined` types is NAME equality (not subtyping): `Cat` and `Dog`
    are rejected, and even `Cat`/`Animal` (subtype) is rejected — only an
    `Unknown` operand flows freely against the other via the gradual wildcard. -/
def Synth.refEq (exprMd : StmtExprMd) (expr : StmtExpr)
    (lhs rhs : StmtExprMd) (source : FileRange)
    (h_expr : expr = .ReferenceEquals lhs rhs)
    (h : exprMd.val = .ReferenceEquals lhs rhs) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let _ := h_expr
  let (lhs', lhsTy) ← Synth.resolveStmtExpr lhs
  let (rhs', rhsTy) ← Synth.resolveStmtExpr rhs
  let ctx := (← get).typeLattice
  unless isReference ctx lhsTy do
    typeMismatch lhs'.source (some expr) "expected a reference type" lhsTy
  unless isReference ctx rhsTy do
    typeMismatch rhs'.source (some expr) "expected a reference type" rhsTy
  unless isConsistent ctx lhsTy rhsTy do
    let diag := diagnosticFromSource source
      s!"'{expr.constrName}' operands have incompatible types '{formatType lhsTy}' and '{formatType rhsTy}'"
    modify fun s => { s with errors := s.errors.push diag }
  pure (.ReferenceEquals lhs' rhs', { val := .TBool, source := source })
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem

/-- (PureFieldUpdate)
    ```
    Γ ⊢ target ⇒ T_t
    Γ(f) = T_f
    Γ ⊢ newVal ⇐ T_f
    ─────────────────────────────────────────────────────
    Γ ⊢ PureFieldUpdate target f newVal ⇒ T_t
    ```
    `target` is synthesized, `f` resolved against `T_t`, and `newVal` checked
    against the field's declared type. The synthesized type is `T_t` — updating
    a field on a pure type produces a new value of the same type. -/
def Synth.pureFieldUpdate (exprMd : StmtExprMd)
    (target : StmtExprMd) (fieldName : Identifier) (newVal : StmtExprMd)
    (h : exprMd.val = .PureFieldUpdate target fieldName newVal) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let (target', targetTy) ← Synth.resolveStmtExpr target
  let fieldName' ← resolveFieldRef fieldName target.source targetTy
  -- Concretize against the holder's instantiation.
  let fieldTy ← concretizeFieldType targetTy fieldName'
  let newVal' ← Check.resolveStmtExpr newVal fieldTy
  pure (.PureFieldUpdate target' fieldName' newVal', targetTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem

-- ### Verification expressions

/-- (Quantifier)
    ```
    Γ, x : T ⊢ body ⇐ TBool
    ────────────────────────────────────────────
    Γ ⊢ Quantifier mode ⟨x, T⟩ trig body ⇒ TBool
    ```
    Opens a fresh scope, binds `x : T` (in scope only for the body and
    trigger), resolves the optional trigger, and checks the body against
    `TBool` since a quantifier is a proposition. Without that body check,
    `forall x: int :: x + 1` would be silently accepted. The construct
    itself synthesizes `TBool`. -/
def Synth.quantifier (exprMd : StmtExprMd)
    (mode : QuantifierMode) (param : Parameter)
    (trigger : Option StmtExprMd) (body : StmtExprMd) (source : FileRange)
    (h : exprMd.val = .Quantifier mode param trigger body) :
    ResolveM (StmtExpr × HighTypeMd) := do
  withScope do
    let paramTy' ← resolveHighType param.type
    let paramName' ← defineNameCheckDup param.name (.quantifierVar param.name paramTy')
    let trigger' ← trigger.attach.mapM (fun pv => have := pv.property; do
      let (e', _) ← Synth.resolveStmtExpr pv.val; pure e')
    let body' ← withOwnStack (Check.resolveStmtExpr body { val := .TBool, source := body.source })
    pure (.Quantifier mode ⟨paramName', paramTy'⟩ trigger' body', { val := .TBool, source := source })
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem

/-- (Assigned)
    ```
    Γ ⊢ name ⇒ _
    ────────────────────────────
    Γ ⊢ Assigned name ⇒ TBool
    ```
    `assigned x` is a verification predicate that holds when `x` has
    been definitely assigned. The construct unconditionally synthesizes
    `TBool`; the operand's synthesized type is discarded, and `Assigned`
    imposes no constraint on it.

    The operand is still resolved (via `Synth.resolveStmtExpr`) purely
    for its name-resolution side effects — its identifier must point at a
    definition so that downstream passes can reason about the binding —
    but the result type is thrown away. `Assigned` is meant to name a
    variable or field, yet its AST field is an arbitrary `StmtExpr`
    (`Assigned (name : StmtExprMd)`), so this rule does *not* enforce
    that shape: it is not correct-by-construction, and the type checker
    deliberately leaves the operand unconstrained rather than rejecting,
    say, `assigned (a + b)`. -/
def Synth.assigned (exprMd : StmtExprMd)
    (name : StmtExprMd) (source : FileRange)
    (h : exprMd.val = .Assigned name) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let (name', _) ← Synth.resolveStmtExpr name
  pure (.Assigned name', { val := .TBool, source := source })
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- (Old)
    ```
    Γ ⊢ v ⇐ T
    ───────────────
    Γ ⊢ Old v ⇐ T
    ```
    `old(v)` refers to the pre-state value of `v` in a postcondition.
    It has the same type as `v`, so the surrounding expectation
    propagates straight through: `v` is checked against the same `T`,
    and the result is wrapped back up as `Old v'`.

    The rule is type-transparent and deliberately does *not* restrict
    `v` to an identifier or lvalue. `old` wraps an arbitrary expression
    (`Old (value : StmtExprMd)`), matching Dafny, where `old(this.f +
    g())` is legal — the pre-state is taken of the whole expression.
    Whether `v` denotes something whose pre-state is meaningful is a
    well-formedness question for the verifier's heap model, not a typing
    one, so resolution only resolves names inside `v` and checks its
    type; it imposes no syntactic shape on `v`. -/
def Check.old (exprMd : StmtExprMd)
    (val : StmtExprMd) (label? : Option Identifier) (expected : HighTypeMd) (source : FileRange)
    (h : exprMd.val = .Old val label?) :
    ResolveM StmtExprMd := do
  let val' ← Check.resolveStmtExpr val expected
  pure { val := .Old val' label?, source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- `old@guarantee` — same checking shape as `old`. -/
def Check.oldGuarantee (exprMd : StmtExprMd)
    (val : StmtExprMd) (expected : HighTypeMd) (source : FileRange)
    (h : exprMd.val = .OldGuarantee val) :
    ResolveM StmtExprMd := do
  let val' ← Check.resolveStmtExpr val expected
  pure { val := .OldGuarantee val', source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- `oldRelies` — same checking shape as `old`. -/
def Check.oldRelies (exprMd : StmtExprMd)
    (val : StmtExprMd) (expected : HighTypeMd) (source : FileRange)
    (h : exprMd.val = .OldRelies val) :
    ResolveM StmtExprMd := do
  let val' ← Check.resolveStmtExpr val expected
  pure { val := .OldRelies val', source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- (Old-Synth)
    ```
    Γ ⊢ v ⇒ T
    ───────────────
    Γ ⊢ Old v ⇒ T
    ```
    `old` is a *universal morphism*: it is fully type-transparent, so
    `old(v)` has exactly the type of `v` and passes through every
    operation. When `old(...)` appears in a synthesis position (e.g. as
    an operand of `==`/`<`/`++`, which synthesize their operands — the
    documented postcondition pattern `ensures counter.value ==
    old(counter.value) + 1`), `v` is synthesized and its type `T` is
    returned unchanged, wrapped back up as `Old v'`. Without this rule the
    construct would fall into the synth wildcard and spuriously report
    that its type cannot be synthesized.

    `expected?` is the caller's slot, threaded into `v` exactly as
    `Check.old` pushes its `expected`. `old` is a check-capable wrapper, so
    a generic call inside it must see the slot that a direct one would
    (`identity(old(setEmpty()))`). Type direction only: the snapshot is
    unchanged. -/
def Synth.old (exprMd : StmtExprMd)
    (val : StmtExprMd) (label? : Option Identifier) (source : FileRange)
    (h : exprMd.val = .Old val label?)
    (expected? : Option HighTypeMd := none) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let _ := source
  let (val', valTy) ← Synth.resolveStmtExpr val expected?
  pure (.Old val' label?, valTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- `old@guarantee(v)` — same shape as `old(v)`, but the snapshot points
    at the previous yield's resume state. Resolution-wise it behaves
    identically: synthesize `v`'s type and return it, threading `expected?`
    into `v` as `Check.oldGuarantee` does. -/
def Synth.oldGuarantee (exprMd : StmtExprMd)
    (val : StmtExprMd) (source : FileRange)
    (h : exprMd.val = .OldGuarantee val)
    (expected? : Option HighTypeMd := none) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let _ := source
  let (val', valTy) ← Synth.resolveStmtExpr val expected?
  pure (.OldGuarantee val', valTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- `oldRelies(v)` — same shape as `old(v)`, but the snapshot points at the
    coroutine's most recent suspension. `expected?` is threaded into `v` as
    `Check.oldRelies` does. -/
def Synth.oldRelies (exprMd : StmtExprMd)
    (val : StmtExprMd) (source : FileRange)
    (h : exprMd.val = .OldRelies val)
    (expected? : Option HighTypeMd := none) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let _ := source
  let (val', valTy) ← Synth.resolveStmtExpr val expected?
  pure (.OldRelies val', valTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

/-- (Fresh)
    ```
    Γ ⊢ v ⇒ T
    isReference T
    ────────────────────────────
    Γ ⊢ Fresh v ⇒ TBool
    ```
    `v` is synthesized and must have a reference type (`UserDefined` or
    `Unknown`) — `Fresh` only makes sense on heap-allocated references, so
    `fresh(5)` is rejected. The construct itself synthesizes `TBool`. -/
def Synth.fresh (exprMd : StmtExprMd) (expr : StmtExpr)
    (val : StmtExprMd) (source : FileRange)
    (h_expr : expr = .Fresh val)
    (h : exprMd.val = .Fresh val) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let _ := h_expr
  let (val', valTy) ← Synth.resolveStmtExpr val
  unless isReference (← get).typeLattice valTy do
    typeMismatch val'.source (some expr) "expected a reference type" valTy
  pure (.Fresh val', { val := .TBool, source := source })
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem



/-- (Resume) `resume(target [, value])` hands back the target coroutine's
    most-recently-yielded value, so it synthesizes that coroutine's first
    `yields` binding type. The type comes from the *target* (contrast Yield,
    which reads the *enclosing* coroutine's `resumes`).
    ```
    Γ ⊢ target ⇒ UserDefined c    c ↦ coroutine, yields(c) = x:σ, …
    ──────────────────────────────────────────────────────────────
    Γ ⊢ Resume target value? ⇒ σ

    Γ ⊢ target ⇒ UserDefined c    c ↦ coroutine, yields(c) = ·
    ──────────────────────────────────────────────────────────
    Γ ⊢ Resume target value? ⇒ TVoid

    Γ ⊢ target ⇒ τ    τ not a resolvable coroutine
    ──────────────────────────────────────────────
    Γ ⊢ Resume target value? ⇒ Unknown
    ```
    A coroutine that yields nothing hands back no value → `TVoid` (a value use
    then correctly fails). `Unknown` only when the target does not resolve to a
    coroutine, to suppress cascades on that already-reported error. `value?` is
    resolved for its own effects but does not affect the result type. -/
def Synth.resume (exprMd : StmtExprMd)
    (target : StmtExprMd) (value : Option StmtExprMd) (source : FileRange)
    (h : exprMd.val = .Resume target value) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let (target', targetTy) ← Synth.resolveStmtExpr target
  -- The target types as `.UserDefined <coroutine>` before elaboration retargets
  -- it to `<c>State`; look that name up to recover the coroutine's channels. A
  -- target that resolves to a concrete non-coroutine kind is rejected here, so a
  -- non-coroutine target is impossible by the time `getResumeType` runs. An
  -- unresolved ref or a gradual `Unknown` stays quiet (already diagnosed / no
  -- static type to check against).
  let coro? : Option Procedure := ← do
    let s ← get
    match targetTy.val with
    | .Unknown => pure none
    | .UserDefined ref =>
      match ref.uniqueId.bind s.idToNode.get? <|> (s.scope.get? ref.text).map (·.2) with
      | some (.coroutineType proc) => pure (some proc)
      | some (.unresolved _) | none => pure none
      | some _ =>
        typeMismatch target.source none "resume target must be a coroutine" targetTy
        pure none
    | _ =>
      typeMismatch target.source none "resume target must be a coroutine" targetTy
      pure none
  -- Check the sent value against the target's `resumes` binding (its incoming
  -- channel). The same signature is enforced post-elaboration on the generated
  -- `resume` proc; doing it here gives a clean type error at the user's source
  -- instead of a StrataBug from the post-pass re-resolution.
  let value' ← value.attach.mapM (fun a => have := a.property; do
    let (v', vTy) ← Synth.resolveStmtExpr a.val
    match coro?.bind (·.resumes.head?) with
    | some binding => coerceTo a.val.source binding.type vTy v'
    | none =>
      -- A value sent to a coroutine that declares no `resumes` has nowhere to go.
      -- Pass `Unknown` as the actual so no misleading "got '…'" suffix is added.
      if coro?.isSome then
        typeMismatch a.val.source none "coroutine declares no `resumes` binding to receive a value"
          { val := .Unknown, source := a.val.source }
      pure v')
  -- Result is the target coroutine's first `yields` binding — the value it hands
  -- back. `TVoid` for a coroutine that yields nothing (so a value use fails);
  -- `Unknown` when the target is not a resolvable coroutine (suppress cascades).
  let yieldTy : HighTypeMd :=
    match coro? with
    | some proc => proc.yields.head?.map (·.type) |>.getD { val := .TVoid, source := source }
    | none => { val := .Unknown, source := source }
  pure (.Resume target' value', { yieldTy with source := source })
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      simp only [StmtExpr.Resume.sizeOf_spec] at hsz
      try rw [Option.mem_def.mp ‹_ ∈ value›, Option.some.sizeOf_spec] at hsz
      omega

/-- (HasNext) `has_next(target)` resolves its target and synthesizes
    `TBool`. -/
def Synth.hasNext (exprMd : StmtExprMd)
    (target : StmtExprMd) (source : FileRange)
    (h : exprMd.val = .HasNext target) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let (target', _) ← Synth.resolveStmtExpr target
  pure (.HasNext target', { val := .TBool, source := source })
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    simp only [StmtExpr.HasNext.sizeOf_spec] at hsz
    omega

/-- (ProveBy)
    ```
    Γ ⊢ v ⇐ T
    Γ ⊢ proof ⇒ _
    ────────────────────────────
    Γ ⊢ ProveBy v proof ⇐ T
    ```
    `ProveBy v proof` has the same type as `v` (the proof is just a hint
    for downstream verification), so the surrounding expectation
    propagates into `v`. The proof itself has no constraint on its type
    and is still synthesized. -/
def Check.proveBy (exprMd : StmtExprMd)
    (val proof : StmtExprMd) (expected : HighTypeMd) (source : FileRange)
    (h : exprMd.val = .ProveBy val proof) :
    ResolveM StmtExprMd := do
  let val' ← Check.resolveStmtExpr val expected
  let (proof', _) ← Synth.resolveStmtExpr proof
  pure { val := .ProveBy val' proof', source := source }
  termination_by sizeOf exprMd * 5 + 0
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem

/-- (ProveBy-Synth)
    ```
    Γ ⊢ v ⇒ T
    Γ ⊢ proof ⇒ _
    ────────────────────────────
    Γ ⊢ ProveBy v proof ⇒ T
    ```
    Like `old`, `ProveBy v proof` is type-transparent in `v` — the proof
    is just a hint for downstream verification and carries no typing
    constraint. In a synthesis position `v` is synthesized for its type
    `T`, `proof` is synthesized only for its name-resolution side effects
    (its type is discarded), and `T` is returned.

    `expected?` is the caller's slot, threaded into `v` only — the same
    subexpression `Check.proveBy` pushes its `expected` into. The proof is
    not value-producing, so it keeps its unconstrained synth position and
    the obligation it states is untouched. -/
def Synth.proveBy (exprMd : StmtExprMd)
    (val proof : StmtExprMd) (source : FileRange)
    (h : exprMd.val = .ProveBy val proof)
    (expected? : Option HighTypeMd := none) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let (val', valTy) ← Synth.resolveStmtExpr val expected?
  let (proof', _) ← Synth.resolveStmtExpr proof
  pure (.ProveBy val' proof', valTy)
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    all_goals
      have hsz := exprMd.sizeOf_val_lt
      rw [h] at hsz
      term_by_mem

-- ### Self reference




/-- Cases on the contract type `ty` and on whether `fn` is a procedure
    reference.

    ```
    fn = Var (.Local id)                                       (ContractOf-Bool)
    Γ(id) ∈ {staticProcedure, instanceProcedure, unresolved}
    ────────────────────────────────────────────
    Γ ⊢ ContractOf Precondition fn ⇒ TBool
    Γ ⊢ ContractOf PostCondition fn ⇒ TBool

    fn = Var (.Local id)                                       (ContractOf-Set)
    Γ(id) ∈ {staticProcedure, instanceProcedure, unresolved}
    ────────────────────────────────────────────
    Γ ⊢ ContractOf Reads fn ⇒ TSet Unknown
    Γ ⊢ ContractOf Modifies fn ⇒ TSet Unknown

    fn is not a Var (.Local) resolving to a procedure          (ContractOf-Error)
      or unresolved name
    ────────────────────────────────────────────
    Γ ⊢ ContractOf _ fn ↝ error: "'contractOf' expected a procedure reference"
    ```
    `ContractOf ty fn` extracts a procedure's contract clause as a value:
    its preconditions (`Precondition`), postconditions (`PostCondition`),
    reads set (`Reads`), or modifies set (`Modifies`). `fn` must be a
    direct identifier reference resolving to a procedure — a contract
    belongs to a *named* procedure, not an arbitrary expression. The
    diagnostic *"'contractOf' expected a procedure reference"* fires (and
    the construct synthesizes `Unknown` to suppress cascading errors) when
    `fn` is anything other than a `Var (.Local id)`, or resolves to a
    present definition that is not a procedure. An *unresolved* `id`, or
    one absent from scope, is accepted without firing the diagnostic —
    its name-resolution error was already reported.

    `Precondition` and `PostCondition` are propositions, hence `TBool`.
    `Reads` and `Modifies` are sets of heap-allocated locations —
    composite/datatype references and fields. The element type is left as
    `Unknown` for now since the rule doesn't yet recover it from `fn`'s
    declared modifies/reads clauses.

    The constructor is reserved for future use — Laurel's grammar has no
    `contractOf` production today, and the translator emits "not yet
    implemented" for it. The typing rule exists so resolution remains
    exhaustive over `StmtExpr`. -/
def Synth.contractOf (exprMd : StmtExprMd)
    (ty : ContractType) (fn : StmtExprMd) (source : FileRange)
    (h : exprMd.val = .ContractOf ty fn) :
    ResolveM (StmtExpr × HighTypeMd) := do
  let (fn', _) ← Synth.resolveStmtExpr fn
  let s ← get
  let fnIsProcRef : Bool := match fn'.val with
    | .Var (.Local ref) =>
      match s.scope.get? ref.text with
      | some (_, node) =>
        node.kind == .staticProcedure ||
        node.kind == .instanceProcedure ||
        node.kind == .unresolved
      | none => true  -- unresolved name already reported
    | .Call none .. | .Call (some _) .. => match ty with | .Precondition => true | _ => false
    | _ => false
  unless fnIsProcRef do
    let diag := diagnosticFromSource fn.source
      "'contractOf' expected a procedure reference"
    modify fun s => { s with errors := s.errors.push diag }
  let resultTy : HighType := match ty with
    | .Precondition | .PostCondition | .Relies | .Guarantees => .TBool
    | .Reads | .Modifies => .TSet { val := .Unknown, source := fn.source }
  pure (.ContractOf ty fn', { val := resultTy, source := source })
  termination_by sizeOf exprMd * 5 + 1
  decreasing_by
    have hsz := exprMd.sizeOf_val_lt
    rw [h] at hsz
    term_by_mem

-- ### Holes



end -- mutual
end Resolution

open Resolution

/-- Resolve a statement expression, discarding the synthesized type.
    Use when only the resolved expression is needed (invariants, decreases, etc.). -/
private def resolveStmtExpr (e : StmtExprMd) : ResolveM StmtExprMd := do
  let (e', _) ← Synth.resolveStmtExpr e; pure e'

/-- Whether `ty` may appear in a modifies clause. Uses `scope` to tell a value type from a
    heap reference. -/
private def isHeapRelevantModifiesTarget (scope : Scope) (ty : HighType) : Bool :=
  let isValue := fun n => n.text != compositeTypeName.text && isValueTypeName scope n
  (classifyModifiesHighType isValue ty).isSome ||
    (modifiesValueSetElem? ty).any fun e => (classifyModifiesHighType isValue e.val).isSome

private def isFrameOutput (scope : Scope) (outputs : List Parameter) : Bool :=
  match outputs with
  | [o] => isHeapRelevantModifiesTarget scope o.type.val ||
      (modifiesValueSetElem? o.type.val).any (·.val matches .TVar _)
  | _ => false

def frameCastEntry (e' : StmtExprMd) (ty : HighTypeMd) : ResolveM (Option StmtExprMd) := do
  let s ← get
  match s.typeLattice.frameCastFrom ty with
  | none => pure none
  | some (proc, tyArgs) =>
    if !s.realizeCasts then return some e'
    let callee : Identifier := match (s.overloads.getD proc []).find? (·.2.isFrame) with
      | some (uid, _) => { text := proc, uniqueId := some uid }
      | none => { text := proc }
    pure (some { val := .Call none callee [e'] tyArgs, source := e'.source })

/-- Report that a modifies entry was dropped — unless part of its type failed to resolve, in which
    case resolution already reported the real error and naming the type again only buries it. Any
    depth counts: `Sequence<Unknown>` is as unresolved as a bare `Unknown`. -/
private def reportDroppedModifies (ty : HighType) (source : FileRange) (msg : String) :
    ResolveM Unit := do
  if mentionsUnknown ty then return
  modify fun s => { s with errors := s.errors.push (diagnosticFromSource source msg) }

/-- Resolve a single modifies-clause entry, dropping it (with a diagnostic) when
    its type is not heap-relevant — the frame only applies to heap objects. For a
    field target `o#f` the *owner* must be heap-relevant; `*` (`.All`) is always
    kept. The type is unfolded through the `TypeLattice` so aliases/constrained
    types are classified by their underlying type. Replaces the former
    `FilterNonCompositeModifies` pass. -/
private def resolveModifiesEntry (e : StmtExprMd) : ResolveM (Option StmtExprMd) := do
  let st ← get
  let ctx := st.typeLattice
  match e.val with
  | .All =>
    -- `modifies *` wildcard: kept regardless of type.
    let e' ← resolveStmtExpr e
    return some e'
  | .Var (.Field target fieldName) =>
    -- Resolve the owner directly (as `Synth.varField` does) to gate on its type. The field
    -- is resolved BEFORE the heap-relevance gate below, so a non-composite owner passes
    -- through here first: its type holds no fields, so the field stays unresolved and the
    -- gate still reports "non-composite owner type". `NonCompositeModifies.lean`'s
    -- `fieldTargetOnValueOwner` pins that pair of diagnostics for `Box<int>`.
    let (target', ownerTy) ← Synth.resolveStmtExpr target
    let fieldName' ← resolveFieldRef fieldName e.source ownerTy
    let e' : StmtExprMd := { val := .Var (.Field target' fieldName'), source := e.source }
    let ownerTy' := (ctx.unfold ownerTy).val
    let isHeapField := match fieldName'.uniqueId.bind st.idToNode.get? with
      | some (.field owner _) => owner.text == heapFieldOwner
      | _ => false
    if isHeapField || isHeapRelevantModifiesTarget st.scope ownerTy' then
      return some e'
    else
      reportDroppedModifies ownerTy' e.source
        s!"modifies clause field target has non-composite owner type \
           '{formatHighTypeVal ownerTy'}'; only a heap object can be framed"
      return none
  | _ =>
    let (e', ty) ← Synth.resolveStmtExpr e
    let ty' := (ctx.unfold ty).val
    if isHeapRelevantModifiesTarget st.scope ty' then
      return some e'
    else
      match ← frameCastEntry e' ty with
      | some call => return some call
      | none =>
        reportDroppedModifies ty' e.source
          s!"modifies clause entry has non-composite type \
             '{formatHighTypeVal ty'}'; only a heap object can be framed"
        return none

/-- Resolve the modifies entries of an `Opaque` body, dropping the
    non-heap-relevant ones via `resolveModifiesEntry`. -/
private def resolveModifiesTargets (mods : List StmtExprMd) : ResolveM (List StmtExprMd) := do
  let resolved ← mods.mapM resolveModifiesEntry
  return resolved.filterMap id

/-- Resolve the modifies groups of an `Opaque` body: each group's targets go
    through `resolveModifiesTargets`, its guard (pass-generated; `none` for user
    syntax) is checked at `TBool`. Groups are never dropped: a group with no
    targets (authored, or emptied because none were heap-relevant) still claims
    "nothing changes" — under its guard, or unconditionally — which is a frame,
    not a no-op. Opaque procedures with no `modifies` clause rely on exactly
    that group for their default frame. -/
private def resolveModifies (mods : List ModifiesGroup) : ResolveM (List ModifiesGroup) := do
  mods.mapM fun g => do
    let targets' ← resolveModifiesTargets g.targets
    let guard' ← g.guard.mapM (fun c =>
      Check.resolveStmtExpr c { val := .TBool, source := c.source })
    pure ({ g with targets := targets', guard := guard' } : ModifiesGroup)

/-- Resolve a parameter: assign a fresh ID and add to scope. -/
def resolveParameter (param : Parameter) : ResolveM Parameter := do
  let ty' ← resolveHighType param.type
  let name' ← defineNameCheckDup param.name (.parameter ⟨param.name, ty'⟩)
  return ⟨name', ty'⟩

/-- Resolve a procedure's output params (inputs already in scope). FIRST output sharing an
    input's name = inout (e.g. `$heap`), resolved as a ref to that input; a SECOND is a real
    duplicate routed through `resolveParameter` so `defineNameCheckDup` flags it, else two
    Core outputs share a name and mis-verify. -/
private def resolveOutputParameters (inputNames : List String) (outputs : List Parameter)
    : ResolveM (List Parameter) := do
  let (outputsRev, _) ← outputs.foldlM
    (fun (acc : List Parameter × List String) param => do
      let seenOutputs := acc.2
      let p' ←
        if inputNames.contains param.name.text && !seenOutputs.contains param.name.text then do
          let ty' ← resolveHighType param.type
          let name' ← resolveRef param.name
          pure (⟨name', ty'⟩ : Parameter)
        else resolveParameter param
      pure (p' :: acc.1, param.name.text :: seenOutputs))
    ([], [])
  return outputsRev.reverse

/-- Scope a generic entity's type params as `.typeParameter`s so `T`→`.TVar` in
    its signature/fields/body. Run BEFORE resolving the signature. -/
private def scopeTypeParams (typeArgs : List Identifier) : ResolveM (List Identifier) :=
  typeArgs.mapM (fun tv => defineNameCheckDup tv (.typeParameter tv))

/-- The resolution state for resolving `body`: its labels, and the targets of its
    non-enclosing jumps. -/
def bodyLabelState (body : Body) (s : ResolveState) : ResolveState :=
  match body with
  | .Transparent b | .Opaque _ (some b) _ =>
    { s with procLabels := labelCounts b, jumpTargets := nonEnclosingTargets b,
             exitedLabels := exitedLabels b, entryStacks := [], labelStacks := [] }
  | _ => s

/-- Run `act` with the labels of `body` in scope for its jumps. -/
def withBodyLabels (body : Body) (act : ResolveM α) : ResolveM α := do
  let saved ← get
  modify (bodyLabelState body)
  let r ← act
  modify fun s => { s with procLabels := saved.procLabels, jumpTargets := saved.jumpTargets }
  pure r

/-- Resolve a procedure body (if any) in statement position (`Check.statement`:
    its value is never consumed, outputs flow only through `return` and
    named-output assignment). Bodies without an implementation (`Abstract`,
    `External`) resolve postconditions only. -/
def resolveBody (body : Body) : ResolveM Body := withBodyLabels body do
  match body with
  | .Transparent b =>
    return .Transparent (← finishUntypedDecls (← Check.statement b))
  | .Opaque posts impl mods =>
    -- Postconditions are boolean: check against `TBool` (like preconditions and loop
    -- invariants) so a non-bool `ensures` errors instead of silently synthesizing, and
    -- the frontend's truthiness coercion is inserted for a non-bool condition.
    let posts' ← posts.mapM (·.mapM (fun c =>
      Check.resolveStmtExpr c { val := .TBool, source := c.source }))
    let impl' ← impl.mapM fun b => do finishUntypedDecls (← Check.statement b)
    let mods' ← resolveModifies mods
    return .Opaque posts' impl' mods'
  | .Abstract posts =>
    let posts' ← posts.mapM (·.mapM (fun c =>
      Check.resolveStmtExpr c { val := .TBool, source := c.source }))
    return .Abstract posts'
  | .External => return .External

/-- Resolve a procedure's exceptional contract: the optional `throws` type (any
    type in the front end's own hierarchy), the name it binds for the thrown
    value, and the `throwsOn` behavior cases.

    Scoping follows the meaning of a case (`C ==> (isBad ∧ P)`). The guard `C` is
    a pre-state predicate, resolved at `bool` like a precondition and *without*
    the thrown value in scope — there is no exception yet when the guard is
    evaluated. Each postcondition `P` is resolved at `bool` with the thrown value
    bound at the declared `throws` type, so a case can state what it threw.

    Because the binding is scoped to the block postconditions, mentioning it in a
    `requires` or a top-level `ensures` resolves to "not defined" without needing
    a bespoke check. The declared type itself is not re-stated as a clause here:
    `EliminateExceptions` derives `isBad ==> err is T` straight from `throwsType`.
    See the Exceptions section of the Laurel User Guide. -/
-- Not `private`: `ResolutionProps.resolveExceptionalContract_clean` unfolds this to
-- prove the `throwsOn` half of `CleanProcFields`, and a private definition is not
-- visible from that module.
def resolveExceptionalContract (proc : Procedure)
    : ResolveM (Option HighTypeMd × Option Identifier × List ThrowsOnBlock) := do
  -- No upper-bound check: a front end may declare `throws T` for any type in its
  -- own hierarchy.
  let throwsType' ← proc.throwsType.mapM resolveHighType
  -- The thrown value is typed at the declared `throws` type when present, else
  -- left `Unknown` (gradual).
  let excBindTy : HighTypeMd := throwsType'.getD { val := .Unknown, source := .unknown }
  let throwsOn' ← proc.throwsOn.mapM fun blk => do
    let guard' ← Check.resolveStmtExpr blk.guard { val := .TBool, source := blk.guard.source }
    let postconditions' ← withScope do
      match proc.throwsBinding with
      | some b => do
        let _ ← defineNameCheckDup b (.var b excBindTy)
        blk.postconditions.mapM (·.mapM fun p =>
          Check.resolveStmtExpr p { val := .TBool, source := p.source })
      | none =>
        blk.postconditions.mapM (·.mapM fun p =>
          Check.resolveStmtExpr p { val := .TBool, source := p.source })
    -- A case's frame goes through the same modifies gate as a normal-path frame. Resolve it as a
    -- plain expression instead and an unframeable target reaches `EliminateExceptions`, whose
    -- re-resolve reports the gate's own message as a compiler bug.
    let modifies' ← resolveModifiesTargets blk.modifies
    pure ({ guard := guard', postconditions := postconditions',
            modifies := modifies' } : ThrowsOnBlock)
  pure (throwsType', proc.throwsBinding, throwsOn')

/-- (Procedure)
    ```
    T_o-bar = proc.outputs.types
    Γ_global, params(proc) ⊢ proc.body ⋄
    ──────────────────────────────────────────────────────────
    Γ_global ⊢ Procedure proc
    ```
    The body is resolved in statement position (`Check.statement`: its
    value is discarded) under a scope that includes the procedure's input
    and output parameters. Outputs are matched only via `return e` (checked against
    the declared output by `Check.return`) or via named-output
    assignment. The procedure's declared output list `T_o-bar` is stored
    on `ResolveState.answerType`, set on entry and restored on exit. -/
def resolveProcedure (proc : Procedure) : ResolveM Procedure := do
  -- Recover this overload's own id. `resolveRef` reads the flat `scope`, which
  -- for an overloaded name only remembers the last overload; `defIdForProcedure`
  -- matches on the signature to find the id `preRegisterStaticProcedure`
  -- assigned to *this* procedure. Falls back to `resolveRef` for names with no
  -- overload entry (e.g. datatype testers registered via `defineNameCheckDup`).
  let procName' ← match ← defIdForProcedure proc with
    | some id => pure { proc.name with uniqueId := some id }
    | none => resolveRef proc.name
  withScope <| withInferScope do
    modify fun s => { s with stackTypes := [], stackWindow := none, exitStacks := [] }
    -- Scope type params first, so `T` in inputs/outputs/body resolves to `.TVar`.
    let typeArgs' ← scopeTypeParams proc.typeArgs
    let inputs' ← proc.inputs.mapM resolveParameter
    let inputNames := inputs'.map (·.name.text)
    -- `f<T>(b: Box<T>)` is not pre-rejected: procedure
    -- monomorphization handles it, and an unsupported instantiation fails
    -- during the post-pass resolution.
    let outputs' ← resolveOutputParameters inputNames proc.outputs
    -- Coroutine channel bindings come into scope before the clauses that
    -- reference them: `yields (x: T)` is bound inside the body and halt
    -- `ensures`; `resumes (y: U)` is bound inside per-yield `relies`.
    let yields' ← proc.yields.mapM resolveParameter
    let resumes' ← proc.resumes.mapM resolveParameter
    -- Preconditions/relies/guarantees are boolean: check each against `TBool` so
    -- the frontend's truthiness coercion is inserted when the condition is not a `bool`.
    let resolveBoolCond := fun (c : StmtExprMd) =>
      Check.resolveStmtExpr c { val := .TBool, source := c.source }
    let pres' ← proc.preconditions.mapM (·.mapM resolveBoolCond)
    -- Per-yield rely sees `resumes` bindings; per-yield guarantee sees
    -- `yields` bindings.
    let relies' ← proc.relies.mapM (·.mapM resolveBoolCond)
    let guarantees' ← proc.guarantees.mapM (·.mapM resolveBoolCond)
    let dec' ← proc.decreases.mapM resolveStmtExpr
    let savedAnswer := (← get).answerType
    let savedResume := (← get).resumeType
    modify fun s => { s with answerType := some (outputs'.map (·.type))
                             resumeType := resumes'.head?.map (·.type) }
    let body' ← withStackJoins (resolveBody proc.body)
    modify fun s => { s with answerType := savedAnswer, resumeType := savedResume }
    -- Coroutine-only source validations (`relies`/`guarantees` are
    -- coroutine-only; coroutines carry no `ensures`) live in
    -- `validateCoroutineClauses`, run only at initial resolution. They
    -- cannot fire here: heap-parameterization synthesizes postconditions
    -- into a coroutine's `Opaque` body before `yieldElimPass` clears the
    -- coroutine kind, so a re-resolution mid-pipeline would otherwise
    -- misread those synthesized postconditions as illegal `ensures`.
    -- Transparent (static) procedure bodies are supported (#1215): the
    -- TransparencyPass derives a functional `$asFunction` copy, and the
    -- LaurelToCore translator rejects the genuinely-unsupported constructs
    -- (e.g. destructive assignments) inside a transparent body. So there is
    -- no transparent-body rejection here, unlike `resolveInstanceProcedure`.
    let invokeOn' ← proc.invokeOn.mapM resolveStmtExpr
    let axioms' ← proc.axioms.mapM resolveStmtExpr
    let (throwsType', throwsBinding', throwsOn') ← resolveExceptionalContract proc
    -- A declared global effect names a file-scope global. Resolve each name so it
    -- carries the global's `uniqueId`: `GlobalVarAnalysis` and
    -- `GlobalParameterization` both identify globals by id, not by text.
    let readsGlobals' ← proc.readsGlobals.mapM (resolveRef ·)
    let writesGlobals' ← proc.writesGlobals.mapM (resolveRef ·)
    -- `{ proc with … }` so a `Procedure` field added later survives a re-resolve instead of
    -- silently defaulting.
    return { proc with
             name := procName', typeArgs := typeArgs', inputs := inputs', outputs := outputs',
             preconditions := pres', decreases := dec',
             contracts := proc.contracts.withClauses relies' guarantees' yields' resumes',
             invokeOn := invokeOn', axioms := axioms',
             throwsType := throwsType', throwsBinding := throwsBinding',
             throwsOn := throwsOn',
             readsGlobals := readsGlobals', writesGlobals := writesGlobals',
             body := body' }

/-- Resolve a field: define its name under the qualified key (OwnerType.fieldName) and resolve its type. -/
def resolveField (ownerName : Identifier) (field : Field) : ResolveM Field := do
  let ty' ← resolveHighType field.type
  -- No `.Applied` field-type guard here: a generic COMPOSITE field (`Box<int>`) is monomorphized
  -- away by `MonomorphizeComposites` before HeapParam, and a generic DATATYPE field (`Bx<int>`) is
  -- boxed by HeapParam's `.Applied` arm per instantiation (#1394). A file-scope GLOBAL needs no
  -- guard either: the lowering passes traverse a global's initializer alongside its type, so a
  -- generic-typed global is monomorphized like any other field.
  let qualifiedName := ownerName.text ++ "." ++ field.name.text
  let resolved ← resolveRef qualifiedName
  -- Keep the original field name text; only take the uniqueId from resolution.
  -- resolveRef returns text = "Owner.field" (the qualified lookup key), but the
  -- field's own name should stay unqualified.
  let name' := { field.name with uniqueId := resolved.uniqueId }
  let init' ← field.initializer.mapM (fun e => withInferScope (Check.resolveStmtExpr e ty'))
  return { field with name := name', type := ty', initializer := init' }

def resolveHeapField (field : HeapField) : ResolveM HeapField := do
  let ty' ← resolveHighType field.type
  let resolved ← resolveRef field.name
  return { field with name := { field.name with uniqueId := resolved.uniqueId }, type := ty' }

/-- Resolve an instance procedure on a composite type. -/
def resolveInstanceProcedure (typeName : Identifier) (proc : Procedure) : ResolveM Procedure := do
  let scopedKey := containerScopedName typeName proc.name
  let resolved ← resolveRef scopedKey
  let procName' := { proc.name with uniqueId := resolved.uniqueId }
  withScope <| withInferScope do
    modify fun s => { s with stackTypes := [], stackWindow := none, exitStacks := [] }
    let savedInstType := (← get).instanceTypeName
    modify fun s => { s with instanceTypeName := some typeName.text }
    -- Scope the method's OWN type params (`id2<U>`); the composite's `T` is already in
    -- scope from `resolveTypeDefinition`'s `withScope`.
    let typeArgs' ← scopeTypeParams proc.typeArgs
    let inputs' ← proc.inputs.mapM resolveParameter
    let inputNames := inputs'.map (·.name.text)
    let outputs' ← resolveOutputParameters inputNames proc.outputs
    -- Preconditions are boolean: check the condition against `TBool` so the
    -- frontend's truthiness coercion is inserted when the condition is not a `bool`.
    let pres' ← proc.preconditions.mapM (·.mapM (fun c =>
      Check.resolveStmtExpr c { val := .TBool, source := c.source }))
    -- The coroutine clauses go through the same boolean check as the preconditions,
    -- rather than trusting that a method never has any. `withClauses` drops them on
    -- a `.Regular` contract, so this is a no-op for every method the grammar can
    -- write, and nothing downstream can see an unresolved condition if one appears.
    let relies' ← proc.relies.mapM (·.mapM (fun c =>
      Check.resolveStmtExpr c { val := .TBool, source := c.source }))
    let guarantees' ← proc.guarantees.mapM (·.mapM (fun c =>
      Check.resolveStmtExpr c { val := .TBool, source := c.source }))
    let dec' ← proc.decreases.mapM resolveStmtExpr
    let savedAnswer := (← get).answerType
    modify fun s => { s with answerType := some (outputs'.map (·.type)) }
    let body' ← withStackJoins (resolveBody proc.body)
    modify fun s => { s with answerType := savedAnswer }
    let invokeOn' ← proc.invokeOn.mapM resolveStmtExpr
    modify fun s => { s with instanceTypeName := savedInstType }
    let axioms' ← proc.axioms.mapM resolveStmtExpr
    let (throwsType', throwsBinding', throwsOn') ← resolveExceptionalContract proc
    -- A declared global effect names a file-scope global. Resolve each name so it
    -- carries the global's `uniqueId`: `GlobalVarAnalysis` and
    -- `GlobalParameterization` both identify globals by id, not by text.
    let readsGlobals' ← proc.readsGlobals.mapM (resolveRef ·)
    let writesGlobals' ← proc.writesGlobals.mapM (resolveRef ·)
    -- An instance procedure's contracts are always `.Regular` — a coroutine cannot be a
    -- method — so `withClauses` reduces to the value inherited from `proc`. Threading the
    -- resolved clauses through it keeps that an observation rather than an assumption; the
    -- channel bindings need no scope of their own for the same reason.
    return { proc with
             contracts := proc.contracts.withClauses relies' guarantees' proc.yields proc.resumes,
             name := procName', typeArgs := typeArgs', inputs := inputs', outputs := outputs',
             preconditions := pres', decreases := dec',
             invokeOn := invokeOn', axioms := axioms',
             throwsType := throwsType', throwsBinding := throwsBinding',
             throwsOn := throwsOn',
             readsGlobals := readsGlobals', writesGlobals := writesGlobals',
             body := body' }

/-- Resolve a type definition. -/
def resolveTypeDefinition (td : TypeDefinition) : ResolveM TypeDefinition := do
  match td with
  | .Composite ct =>
    let ctName' ← resolveRef ct.name
    -- Scope the type params; the monomorphizer later concretizes `Box<τ>`/`extends Base<T>`.
    let (extending', fields', instProcs') ← withScope do
      let _ ← scopeTypeParams ct.typeArgs
      let extending' ← ct.extending.mapM resolveHighType
      -- Kind-check parents: each peeled base must be composite (`extends T`/`extends int` rejected).
      -- `resolveHighType` accepts any type, so this re-check emits the "expected composite type" diagnostic.
      for parent in extending' do
        match highBaseName? parent.val with
        | some pbase =>
          let _ ← resolveRef pbase parent.source (expected := #[.compositeType])
        | none =>
          modify fun s => { s with errors := s.errors.push (diagnosticFromSource parent.source
            "a composite type can only extend another composite type") }
      let fields' ← ct.fields.mapM (resolveField ctName')
      let instProcs' ← ct.instanceProcedures.mapM (resolveInstanceProcedure ctName')
      pure (extending', fields', instProcs')
    return .Composite { ct with name := ctName', extending := extending',
                                fields := fields', instanceProcedures := instProcs' }
  | .Constrained ct =>
    let ctName' ← resolveRef ct.name
    let base' ← resolveHighType ct.base
    -- The valueName (e.g. `x` in `constrained nat = x: int where x >= 0`) must be
    -- in scope when resolving the constraint and witness expressions.
    let (valueName', constraint', witness') ← withScope do
      let valueName' ← defineNameCheckDup ct.valueName (.quantifierVar ct.valueName base')
      let (constraint', _) ← withInferScope (Synth.resolveStmtExpr ct.constraint)
      let (witness', _) ← withInferScope (Synth.resolveStmtExpr ct.witness)
      return (valueName', constraint', witness')
    return .Constrained { ct with name := ctName', base := base', valueName := valueName',
                                  constraint := constraint', witness := witness' }
  | .Datatype dt =>
    let dtName' ← resolveRef dt.name
    let typeParamNames := dt.typeArgs.map (·.text)
    -- Reject duplicate type parameters (e.g. `datatype Foo<T, T>`): both would
    -- otherwise enter the translation scope and Core would receive a repeated
    -- type variable.
    let dupParams := (typeParamNames.filter (fun n => typeParamNames.count n > 1)).eraseDups
    unless dupParams.isEmpty do
      let diag := diagnosticFromSource dt.name.source
        s!"duplicate type parameter(s): {", ".intercalate dupParams}"
      modify fun s => { s with errors := s.errors.push diag }
    -- Resolve the constructors with the datatype's type parameters registered in
    -- a fresh scope, so a reference to a parameter in a field type resolves to a
    -- `.typeParameter` (a type variable) through the normal path — like any other
    -- type name — instead of being reported "not defined". The scope is discarded
    -- afterwards, so parameters don't leak to sibling declarations, and a
    -- parameter shadows a same-named outer type while inside this datatype.
    -- Unlike composites, generic datatypes do NOT monomorphize — they map to
    -- native Core parametric datatypes, so the `.TVar`s survive `translateType`
    -- as sort args.
    let ctors' ← withScope do
      for tp in dt.typeArgs do
        let _ ← defineName tp (.typeParameter tp)
      dt.constructors.mapM fun ctor => do
        let ctorName' ← resolveRef ctor.name
        let args' ← ctor.args.mapM fun (p: Parameter) => do
          let ty' ← resolveHighType p.type
          checkCtorFieldTypeArgsNotConstrained ty'
          let resolved ← resolveRef (dt.destructorName p)
          -- Keep the original parameter name; only take the uniqueId from resolution.
          -- resolveRef returns text = "DtName..field" (the qualified lookup key), but the
          -- parameter's own name should stay unqualified.
          let destructorId := { p.name with uniqueId := resolved.uniqueId }
          return ⟨ destructorId, ty' ⟩
        -- Resolve the tester name so its uniqueId is set.
        let testerResolved ← resolveRef (dt.testerName ctor)
        let testerName' := { ctor.testerName with
          text := testerResolved.text
          uniqueId := testerResolved.uniqueId }
        return { ctor with name := ctorName', args := args', testerName := testerName' }
    return .Datatype { dt with name := dtName', constructors := ctors' }
  | .Alias ta =>
    -- Scope the alias's type params; `TypeAliasElim`/`unfold` later binds them to the instantiation args.
    let target' ← withScope do
      let _ ← scopeTypeParams ta.typeArgs
      resolveHighType ta.target
    let taName' ← resolveRef ta.name
    return .Alias { ta with name := taName', target := target' }
  | .Opaque ot =>
    -- An opaque type has no constructors and no target, so there is nothing inside it to
    -- resolve — only the name to bind. The params are still scoped, in a scope discarded
    -- immediately, purely so `defineNameCheckDup` reports `opaque Foo<T, T>` the same way
    -- it does for a datatype/composite/alias; leaving it out would silently accept a
    -- repeated type variable and hand Core a `declare-sort` with a duplicated parameter.
    let _ ← withScope do scopeTypeParams ot.typeArgs
    let otName' ← resolveRef ot.name
    return .Opaque { ot with name := otName' }

/-- Resolve a constant definition. -/
def resolveConstant (c : Constant) : ResolveM Constant := do
  let ty' ← resolveHighType c.type
  let init' ← c.initializer.mapM (fun e => withInferScope (Check.resolveStmtExpr e ty'))
  let name' ← resolveRef c.name
  return { c with name := name', type := ty', initializer := init' }

/-! ## Phase 2: Build refToDef map from the resolved program -/

/-- Generate a virtual tester procedure for a single constructor of a datatype.
    The tester takes a single argument of the datatype's type and returns `bool`.
    Used during resolution to synthesize the scope entry for tester calls
    (e.g. `IntList..isNil(x)`) without requiring a separate AST pass. -/
private def mkTesterProcedure (dt : DatatypeDefinition) (ctor : DatatypeConstructor) : Procedure :=
  let tName := dt.testerName ctor
  let src := dt.name.source
  let inputParam : Parameter := {
    name := mkId "value"
    type := { val := .UserDefined dt.name, source := src }
  }
  let outputParam : Parameter := {
    name := mkId "$result"
    type := { val := .TBool, source := src }
  }
  { name := mkId tName
    inputs := [inputParam]
    outputs := [outputParam]
    preconditions := []
    decreases := none
    body := .External }

/-- Insert a definition into the refToDef map using the ID already on the identifier. -/
private def register (map : Std.HashMap Nat ResolvedNode) (iden : Identifier) (node : ResolvedNode)
    : Std.HashMap Nat ResolvedNode :=
  match iden.uniqueId with
  | some uuid => map.insert uuid node
  | none => map  -- shouldn't happen after Phase 1

private def collectHighType (map : Std.HashMap Nat ResolvedNode) (ty : HighTypeMd)
    : Std.HashMap Nat ResolvedNode :=
  match ty with
  | AstNode.mk val _ =>
  match val with
  | .TSet et => collectHighType map et
  | .TArray et => collectHighType map et
  | .TMap kt vt =>
    let map := collectHighType map kt
    collectHighType map vt
  | .Applied base args =>
    let map := collectHighType map base
    args.foldl collectHighType map
  | .Intersection tys => tys.foldl collectHighType map
  | .MultiValuedExpr tys => tys.foldl collectHighType map
  | _ => map

private def collectStmtExpr (map : Std.HashMap Nat ResolvedNode) (expr : StmtExprMd)
    : Std.HashMap Nat ResolvedNode :=
  -- Mainline's generic `foldStmtExpr` auto-recurses into children; the visitor
  -- only registers name-introducing constructors (`Declare`, `Quantifier`). The
  -- coroutine constructors (`Yield`/`Resume`/`HasNext`/`OldGuarantee`)
  -- introduce no bindings, so the fold handles them without an explicit arm.
  foldStmtExpr (fun e map =>
    match e.val with
    | .Var (.Declare param) =>
      -- Post-resolution every `Declare` is annotated; default to `Unknown`.
      let ty := param.type.getD { val := .Unknown, source := param.name.source }
      let map := register map param.name (.var param.name ty)
      collectHighType map ty
    | .Assign targets _ =>
      targets.foldl (fun map t =>
        match t.val with
        | .Declare param =>
          let ty := param.type.getD { val := .Unknown, source := param.name.source }
          let map := register map param.name (.var param.name ty)
          collectHighType map ty
        | _ => map) map
    | .Quantifier _ param _ _ =>
      let map := register map param.name (.quantifierVar param.name param.type)
      collectHighType map param.type
    | .AsType _ ty => collectHighType map ty
    | .IsType _ ty => collectHighType map ty
    -- Register each `catch` binding so references to it in the guard/body
    -- resolve during Core translation. Its type is the join (least common
    -- ancestor of the `try` body's thrown types) computed by `Check.tryCatch`
    -- and carried on the clause as `bindingType`; the `EliminateExceptions` pass
    -- reads it to type the per-`try` `$exc_<i>` local. Recursion into the arms
    -- is handled by `foldStmtExpr`.
    | .Try _ catches _ =>
      catches.foldl (fun map c =>
        register map c.binding (.var c.binding c.bindingType)) map
    | _ => map) map expr

private def collectBody (map : Std.HashMap Nat ResolvedNode) (body : Body)
    : Std.HashMap Nat ResolvedNode :=
  match body with
  | .Transparent b => collectStmtExpr map b
  | .Opaque posts impl mods =>
    let map := posts.foldl (fun map c => collectStmtExpr map c.condition) map
    let map := match impl with | some i => collectStmtExpr map i | none => map
    mods.foldl (fun map g =>
      let map := g.targets.foldl collectStmtExpr map
      match g.guard with | some c => collectStmtExpr map c | none => map) map
  | .Abstract posts => posts.foldl (fun map c => collectStmtExpr map c.condition) map
  | .External => map

private def collectParameter (map : Std.HashMap Nat ResolvedNode) (param : Parameter)
    : Std.HashMap Nat ResolvedNode :=
  let map := register map param.name (.parameter param)
  collectHighType map param.type

private def collectProcedure (map : Std.HashMap Nat ResolvedNode) (proc : Procedure)
    (mkNode : Procedure → ResolvedNode) : Std.HashMap Nat ResolvedNode :=
  let map := register map proc.name (mkNode proc)
  let map := proc.inputs.foldl collectParameter map
  let map := proc.outputs.foldl collectParameter map
  -- Covers the `throwsOn` cases' guards, postconditions and frame targets, which
  -- `procedureSpecificationExprs` enumerates alongside the other specification fields.
  let map := procedureSpecificationExprs proc |>.foldl collectStmtExpr map
  -- The thrown-value binding is a *declaration*, not an expression, so the fold above
  -- cannot reach it. Register it here so references to it inside a `throwsOn`
  -- postcondition resolve during Core translation, typed at the declared `throws` type
  -- (else `Unknown`), matching `resolveExceptionalContract`.
  let excBindTy : HighTypeMd := proc.throwsType.getD ⟨.Unknown, .unknown⟩
  let map := match proc.throwsBinding with
    | some b => register map b (.var b excBindTy)
    | none => map
  collectBody map proc.body

private def collectField (map : Std.HashMap Nat ResolvedNode) (ownerName : Identifier) (field : Field)
    : Std.HashMap Nat ResolvedNode :=
  let map := register map field.name (.field ownerName field)
  collectHighType map field.type

private def collectTypeDefinition (map : Std.HashMap Nat ResolvedNode) (td : TypeDefinition)
    : Std.HashMap Nat ResolvedNode :=
  match td with
  | .Composite ct =>
    let map := register map ct.name (.compositeType ct)
    let map := ct.fields.foldl (collectField · ct.name ·) map
    ct.instanceProcedures.foldl (collectProcedure · · (.instanceProcedure ct.name ·)) map
  | .Constrained ct =>
    let map := register map ct.name (.constrainedType ct)
    let map := collectHighType map ct.base
    let map := collectStmtExpr map ct.constraint
    collectStmtExpr map ct.witness
  | .Datatype dt =>
    let map := register map dt.name (.datatypeDefinition dt)
    dt.constructors.foldl (fun map ctor =>
      let map := register map ctor.name (.datatypeConstructor dt.name ctor)
      -- Register the tester function in the refToDef map. Use `ctor.testerName`
      -- (which carries its resolution-assigned uniqueId) as the procedure name.
      let testerProc := { mkTesterProcedure dt ctor with name := ctor.testerName }
      let map := register map ctor.testerName (.staticProcedure testerProc)
      ctor.args.foldl (fun map p =>
        -- The constructor parameter's `uniqueId` (set by `resolveTypeDefinition`)
        -- is the shared uniqueId of the safe/unsafe destructor scope entries,
        -- so registering it here as `.datatypeDestructor` covers calls of the
        -- form `TypeName..fieldName` and `TypeName..fieldName!`.
        let map := register map p.name (.datatypeDestructor dt.name p)
        collectHighType map p.type
      ) map
    ) map
  | .Alias ta =>
    let map := register map ta.name (.typeAlias ta)
    collectHighType map ta.target
  | .Opaque ot => register map ot.name (.opaqueType ot)

private def collectConstant (map : Std.HashMap Nat ResolvedNode) (c : Constant)
    : Std.HashMap Nat ResolvedNode :=
  let map := register map c.name (.constant c)
  let map := collectHighType map c.type
  match c.initializer with
  | some init => collectStmtExpr map init
  | none => map

/-- Build the refToDef map by walking the fully-resolved program (Phase 2). -/
def buildRefToDef (program : LaurelProgram) : Std.HashMap Nat ResolvedNode :=
  let map : Std.HashMap Nat ResolvedNode := {}
  let map := program.types.foldl collectTypeDefinition map
  let map := program.constants.foldl collectConstant map
  let map := program.staticFields.foldl (collectField · "$static" ·) map
  let map := program.heapFields.foldl (collectField · heapFieldOwner ·.toField) map
  -- A coroutine's name resolves to a `coroutineType` (it names a type in
  -- `co: c` and a constructor in `c(args)`); regular procedures resolve to
  -- `staticProcedure`.
  let map := program.staticFunctions.foldl (collectProcedure · · .staticProcedure) map
  program.staticProcedures.foldl
    (collectProcedure · · (fun p => if p.is_coroutine then .coroutineType p else .staticProcedure p)) map

/-! Additional checks-/

/--
Check if a field can be reached through a given type (directly declared or inherited).
Returns true if the type or any of its ancestors declares the field.
-/
def canReachField (model : SemanticModel) (typeName : Identifier) (fieldName : Identifier) : Except String Bool := do
  match model.get fieldName with
  | .field owner _ =>
    let ancestors ← computeAncestors model typeName
    let found ← ancestors.anyM (fun t => owner.sameId t.name)
    pure found
  | _ => pure false -- recover from a resolution error

/--
Check if a field is inherited through multiple parent paths (diamond inheritance).
Returns true if more than one direct parent of the given type can reach the field.
-/
def isDiamondInheritedField (model : SemanticModel) (typeName : Identifier) (fieldName : Identifier) : Except String Bool := do
  match model.get typeName with
  | .compositeType ct =>
    -- If the field is directly declared on this type, it's not a diamond
    let directlyDeclared ← ct.fields.anyM (fun f => fieldName.sameId f.name)
    if directlyDeclared then pure false
    else do
      -- Count how many direct parents can reach this field. Peel each parent type to
      -- its base name; `extending` is `List HighTypeMd`.
      let parentNames := ct.extending.filterMap (fun e => highBaseName? e.val)
      let count ← parentNames.foldlM (init := 0) fun count parent => do
        let reaches ← canReachField model parent fieldName
        pure (if reaches then count + 1 else count)
      pure (count > 1)
  | _ => pure false

/--
Check whether accessing `fieldName` on `target` is a diamond-inherited field access,
and if so return a diagnostic error using the given `source` range.
-/
private def checkDiamondFieldAccess (model : SemanticModel) (lattice : TypeLattice) (target : StmtExprMd)
    (fieldName : Identifier) (source : FileRange) : List Message :=
  -- Peel the receiver to its base name so a generic receiver `D<int>` (`.Applied`) is
  -- checked too; otherwise it slips to mono and surfaces as a `.StrataBug`, not this diagnostic.
  match highBaseName? (castReceiverType lattice (computeExprType model target)).val with
  | some typeName =>
    match isDiamondInheritedField model typeName fieldName with
    | .ok true =>
      [Message.withRange source s!"fields that are inherited multiple times can not be accessed."]
    | .ok false => []
    | .error e => [Message.fromString e .strataBug]
  | _ => []

/-- Check `e` itself for a diamond-inherited field access; the caller's traversal supplies recursion. -/
private def collectDiamondFieldAt (model : SemanticModel) (lattice : TypeLattice) (e : StmtExprMd) :
    StateM (List Message) StmtExprMd := do
  match e.val with
  | .Var (.Field target fieldName) =>
    modify (· ++ checkDiamondFieldAccess model lattice target fieldName e.source)
  | .Assign targets _ =>
    for t in targets do
      match t.val with
      | .Field target fieldName =>
        modify (· ++ checkDiamondFieldAccess model lattice target fieldName t.source)
      | _ => pure ()
  | .IncrDecr _ _ target =>
    match target.val with
    | .Field tgt fieldName =>
      modify (· ++ checkDiamondFieldAccess model lattice tgt fieldName target.source)
    | _ => pure ()
  | .CompoundAssign _ target _ =>
    -- `CompoundAssign` is new on mainline; the caller's traversal visits `rhs` and any
    -- nested field subtree, so only the direct `.Field` target introduces a field access here.
    match target.val with
    | .Field tgt fieldName =>
      modify (· ++ checkDiamondFieldAccess model lattice tgt fieldName target.source)
    | _ => pure ()
  | .PureFieldUpdate target fieldName _ =>
    modify (· ++ checkDiamondFieldAccess model lattice target fieldName e.source)
  | _ => pure ()
  pure e

/-- One `Message` per diamond-inherited field access — a field reached via >1
    direct-parent path (see `isDiamondInheritedField`).
    The total `mapLaurelProgramProceduresM ∘ mapProcedureM ∘ mapStmtExprM` drives a `StateM`
    collector, so coverage can't silently regress: every procedure position (body,
    preconditions, decreases, invokeOn, axioms) across static AND instance procedures, and
    every sub-expression (quantifiers, `old`, `as`/`is`, ref-equality).
    Not covered: `constrained`-type constraint/witness and constant initializers —
    non-procedure positions that fail loud as `.strataBug` (no silent accept). Promoting to
    `.userError` needs bound-variable scoping verified first. -/
private def validateDiamondFieldAccesses (model : SemanticModel) (lattice : TypeLattice)
    (program : LaurelProgram) : List Message :=
  ((mapLaurelProgramProceduresM (mapProcedureM (mapStmtExprM (collectDiamondFieldAt model lattice))) program).run []).2

/-! ## Pre-registration: populate scope with all top-level names before resolving bodies -/



/-- A default ResolvedNode used as a placeholder during pre-registration.
    It will be overwritten with the real node when the definition is fully resolved. -/
private def placeholderNode : ResolvedNode :=
  .var "$placeholder" { val := .TVoid, source := { file := .file "StrataLaurel/Implementation/Resolution.lean", range := SourceRange.none } }

/-- Rewrite each `.UserDefined n` with `n ∈ params` to `.TVar n`, so a generic entity's STORED
    signature/fields match the `.TVar` form `resolveHighType` produces in scope. NEEDED: the #1121
    checker reads types from `preRegisterTopLevel`'s maps off RAW nodes, where a param is still
    `.UserDefined "T"` — else a call could not instantiate it (spurious mismatch). No-op if empty.

    The emitted `.TVar` carries the BINDER's identifier (only its source range is the use
    site's), so the stored type names the parameter by `uniqueId` and not just by spelling.
    A call site asks whether a type variable is one IT declares (`tvarInScope`), and text
    alone cannot tell a callee's own `V` from the caller's. `stampBinderIds` gives every
    binder an id before this runs, and `scopeTypeParams` reuses that same id. -/
private def tvarizeType (params : List Identifier) (ty : HighTypeMd) : HighTypeMd :=
  mapHighTypeNames (fun ctor n =>
    match params.find? (·.text == n.text) with
    | some binder => .TVar { binder with source := n.source }
    | none => ctor n) ty

/-- Tvarize a `Parameter`'s type over `params`. -/
private def tvarizeParam (params : List Identifier) (p : Parameter) : Parameter :=
  { p with type := tvarizeType params p.type }

/-- Tvarize the parts of a procedure's SIGNATURE that another procedure reads out
    of scope, over the given type params. Exactly the three fields a call site
    consults on a scope-resident callee:
    - `inputs`  — argument checking (`getCallInfo`/`overloadAccepts`);
    - `outputs` — the call's result type (`procResultType`);
    - `throwsType` — the `try`/`catch` binding type (`calleeThrowsName`, which
      matches `.UserDefined`, so a raw `.UserDefined "T"` here makes the CALLER
      collect the bare name `T` and fail to resolve it: "'T' is not defined").
    A callee's `throwsOn`/`throwsBinding`/`preconditions`/body are read only when
    resolving the callee's OWN body (in its own type-param scope), never
    cross-procedure, so they are deliberately left alone. Keeping this in one
    place means adding a signature field can't tvarize one caller-visible slot
    and forget another. No-op when `params` is empty (a monomorphic proc). -/
private def tvarizeProcSignature (params : List Identifier) (proc : Procedure) : Procedure :=
  { proc with
    inputs := proc.inputs.map (tvarizeParam params),
    outputs := proc.outputs.map (tvarizeParam params),
    throwsType := proc.throwsType.map (tvarizeType params) }

/-- Register `ct`'s field scope after its parents', inheriting theirs by base name (`Base<T>`
    shares `Base`'s fields); own fields override inherited ones of the same name. `path` holds
    the composites the walk went through to reach `ct`, so a parent among them closes an
    inheritance cycle; `fuel` only satisfies termination. -/
private def registerTypeScope (path : List String) : Nat → CompositeType → ResolveM Unit
  | 0, _ => pure ()
  | fuel + 1, ct => do
    if (← get).typeScopes.contains ct.name.text then return
    let path := ct.name.text :: path
    let mut typeScope : Scope := {}
    for parent in ct.extending do
      let some pname := highBaseName? parent.val | continue
      if path.contains pname.text then
        modify fun s => { s with inheritanceCycle := true }
        modify fun s => { s with errors := s.errors.push (diagnosticFromSource parent.source
          "a composite type can not inherit from itself") }
        continue
      if let some (_, .compositeType p) := (← get).scope.get? pname.text then
        registerTypeScope path fuel p
      if let some parentScope := (← get).typeScopes.get? pname.text then
        for (k, v) in parentScope do
          typeScope := typeScope.insert k v
    let s ← get
    for field in ct.fields do
      match s.scope.get? (ct.name.text ++ "." ++ field.name.text) with
      | some entry => typeScope := typeScope.insert field.name.text entry
      | none => pure ()
    modify fun s => { s with typeScopes := s.typeScopes.insert ct.name.text typeScope }

/-- Pre-register all top-level names into scope so that declaration order doesn't matter.
    This assigns fresh IDs and adds placeholder scope entries for:
    - Type names (composite, constrained, datatype) and their constructors/destructors/fields
    - Constant names
    - Static procedure names

    It also builds every composite's field scope (`registerTypeScope`). -/
private def preRegisterDefinitions (types : List TypeDefinition)
    (constants : List Constant) (staticFields : List Field) (heapFields : List HeapField)
    (procs : List Procedure) : ResolveM Unit := do
  for td in types do
    match td with
    | .Composite ct =>
      -- Tvarize field types over the composite's type params (see `tvarizeType`).
      let ctParams := ct.typeArgs
      let _ ← defineNameCheckDup ct.name (.compositeType ct)
      for field in ct.fields do
        let qualifiedName := ct.name.text ++ "." ++ field.name.text
        let field := { field with type := tvarizeType ctParams field.type }
        let _ ← defineNameCheckDup field.name (.field ct.name field) (some qualifiedName)
      for proc in ct.instanceProcedures do
        let scopedKey := (containerScopedName ct.name proc.name).text
        -- Tvarize over the composite's type params AND the method's own (`id2<U>` adds `U`),
        -- so the stored `.instanceProcedure` carries `.TVar` across its whole signature.
        let methodParams := ctParams ++ proc.typeArgs
        let proc := tvarizeProcSignature methodParams proc
        let _ ← defineNameCheckDup proc.name (.instanceProcedure ct.name proc)
                                   (some scopedKey)
    | .Constrained ct =>
      let _ ← defineNameCheckDup ct.name (.constrainedType ct)
    | .Datatype dt =>
      let _ ← defineNameCheckDup dt.name (.datatypeDefinition dt)
      for ctor in dt.constructors do
        let _ ← defineNameCheckDup ctor.name (.datatypeConstructor dt.name ctor)
        let testerProc := mkTesterProcedure dt ctor
        -- `ctor.testerName` carries the id an earlier resolution gave the tester.
        let _ ← defineNameCheckDup { ctor.testerName with text := dt.testerName ctor }
          (.staticProcedure testerProc) (some (dt.testerName ctor))
        for p in ctor.args do
          let pName ← defineNameCheckDup p.name (.datatypeDestructor dt.name p) (some (dt.destructorName p))
          let _ ← defineNameCheckDup pName (.datatypeDestructor dt.name p) (some (dt.unsafeDestructorName p))
    | .Alias ta =>
      let _ ← defineNameCheckDup ta.name (.typeAlias ta)
    | .Opaque ot =>
      let _ ← defineNameCheckDup ot.name (.opaqueType ot)
  for td in types do
    if let .Composite ct := td then registerTypeScope [] types.length ct
  for c in constants do
    let _ ← defineNameCheckDup c.name (.constant c)
  -- Register both lookup forms for each file-scope global with one definition ID.
  -- Only the user-facing bare name participates in duplicate diagnostics.
  for field in staticFields do
    let qualifiedName := "$static." ++ field.name.text
    let fieldName ← defineNameCheckDup field.name (.field "$static" field)
    if !(← get).currentScopeNames.contains qualifiedName then
      let _ ← defineNameCheckDup fieldName (.field "$static" field) (some qualifiedName)
  for field in heapFields do
    let _ ← defineNameCheckDup field.name (.field heapFieldOwner field.toField)
  -- Pre-register static procedures via upstream's overload-aware registration,
  -- but first tvarize each proc's signature over its own type params (#1394: `T`
  -- in `procedure f<T>` → `.TVar`; see `tvarizeProcSignature`). Monomorphic procs
  -- (empty `typeArgs`) are unchanged, so this is a no-op for them.
  for proc in procs do
    preRegisterStaticProcedure (tvarizeProcSignature proc.typeArgs proc)

/-- Give every type-parameter binder and `throws` binder a `uniqueId` before anything reads
    it, and return the program carrying them.

    Two places name a generic entity's parameters and must agree on their identity:
    pre-registration, which writes `.TVar`s into the stored field types and signatures a CALLER
    reads (`tvarizeType`), and `scopeTypeParams`, which brings the same parameters into scope
    while the declaration's own body is resolved. Assigning here, on the shared AST binder, makes
    them agree by construction — `defineName` keeps an id the identifier already carries, so
    `scopeTypeParams` adopts this one rather than allocating a second. Resolution itself does not
    write back the ids of a datatype's, alias's or opaque type's parameters, or of a `throws`
    binder (defined once per `throwsOn` case), so without this they would be renumbered on every
    re-resolution.

    Idempotent: a re-resolution (`existingModel`) sees binders that already carry ids and leaves
    them alone, which is also what lets a lifted instance procedure keep its composite's ids. -/
private def stampBinderIds (program : LaurelProgram) : ResolveM LaurelProgram := do
  let stampOne (b : Identifier) : ResolveM Identifier :=
    match b.uniqueId with
    | some _ => pure b
    | none => do
      let id ← freshId
      pure { b with uniqueId := some id }
  let stamp (tvs : List Identifier) : ResolveM (List Identifier) := tvs.mapM stampOne
  let stampProc (p : Procedure) : ResolveM Procedure := do
    let typeArgs ← stamp p.typeArgs
    let throwsBinding ← p.throwsBinding.mapM stampOne
    return { p with typeArgs, throwsBinding }
  let types ← program.types.mapM fun td =>
    match td with
    | .Composite ct => do
      let typeArgs ← stamp ct.typeArgs
      let instProcs ← ct.instanceProcedures.mapM stampProc
      return .Composite { ct with typeArgs := typeArgs, instanceProcedures := instProcs }
    | .Datatype dt => return .Datatype { dt with typeArgs := ← stamp dt.typeArgs }
    | .Alias ta => return .Alias { ta with typeArgs := ← stamp ta.typeArgs }
    | .Opaque ot => return .Opaque { ot with typeArgs := ← stamp ot.typeArgs }
    | other => pure other
  let staticFunctions ← program.staticFunctions.mapM stampProc
  let staticProcs ← program.staticProcedures.mapM stampProc
  return { program with types := types, staticFunctions, staticProcedures := staticProcs }

private def preRegisterTopLevel (program : LaurelProgram) : ResolveM Unit :=
  preRegisterDefinitions program.types program.constants program.staticFields
    program.heapFields (program.staticFunctions ++ program.staticProcedures)

/-! ## Exception-escape enforcement

/-- Collect a "nested `old(...)` has no effect" warning for every `Old` node
    inside `operand` (the operand of an enclosing `old`). An `old` nested
    directly inside another `old` is always redundant. -/
private def nestedOldWarnings (operand : StmtExprMd) : List Message :=
  (mapStmtExprM (m := StateM (List Message))
    (fun n => do
      match n.val with
      | .Old _ _ =>
        modify (· ++ [diagnosticFromSource n.source "nested `old(...)` has no effect" .warning])
        pure n
      | _ => pure n)
    operand |>.run []).2
Static "check, don't trust" analysis: a procedure
that declares `throws T` must only let exceptions whose type is a subtype of `T`
escape. (A procedure that declares no `throws` is not checked statically: an
exception escaping it is a verification obligation, asserted by
`EliminateExceptions` at the escape site.)

`exceptionEscapes` over-approximates the set of exception types that can leave a
statement uncaught. A `try` removes a body type only when some `catch` clause
*provably* handles it — a catch-all, or an `x is T` guard (or a disjunction of
such guards) with the type a subtype of `T`. Any other guard is treated as
catching nothing, so the analysis stays sound: it never claims an escape is
impossible when it might not be.

It runs from `resolve` on **every** resolution (NOT gated on
`existingModel.isNone`, unlike the sibling `validateException*` guards). The
initial resolution checks the program as the user wrote it, where `throw`
operands and concrete `throws` types carry their real types, and a call's `throws`
is read at the instantiation it records. A poly `throws (e:T)` called at the
enclosing procedure's own `T` is DEFERRED there (`exceptionEscapes` drops any
escaping type that mentions a type var, via `mentionsTVar`) because `T` is not
concrete yet — exactly as a poly RETURN flows gradually through `isConsistent`.
The deferred case is caught at the post-`MonomorphizeComposites` re-resolution,
where the clone's throws type is concrete (`g$a1$int` throws `int`) and a genuine
`int </: bool` escape is a real subtype violation. A concrete escape already
reported at the initial resolve is deduped by the caller's `newErrors` filter, so
it is reported once. Once
`EliminateExceptions` sets `throwsType := none` and erases `throw`/`try`, the
check is a no-op on later re-resolutions. Instance procedures are not lifted at
the initial resolve, so the check walks them inside their composites; a
method→method `throws` still resolves because `calleeThrows` reads
`.instanceProcedure` from the model as well as `.staticProcedure`. -/

/-- Guard: reject a `try` whose escaping exception cannot be copied into the region
    it propagates into.

    `EliminateExceptions` gives each `try` an exception variable typed at its
    least-common-ancestor type `ti`, and on the escaping edge copies it into the
    enclosing region's variable, typed `tp`: a widening when `ti <: tp`, an assumed
    checked cast when `tp <: ti` or the two `shareDescendant`. Otherwise the
    lowering emits no copy and the enclosing variable is left unassigned, which
    then fails the procedure's own `throwsOn` case with a misleading *postcondition
    could not be proved*.

    Only a common subtype of `ti` and `tp` can escape such an edge, and one that is
    not shared is generic: with `composite D<T> extends A, B`, a `try` whose types
    join at `B`, inside a `throws A` procedure, escapes a `D<int>`. `shareDescendant`
    cannot count `D`, so reject that shape here rather than risk an unassigned
    variable.

    `parentTy` is the type of the region the statement propagates into — the
    enclosing `try`'s binding type, or the procedure's declared `throws` type at the
    top level. A `finally`-only `try` introduces no variable of its own (it shares
    the enclosing one), so it passes `parentTy` through unchanged, mirroring the
    lowering. Only a `try` that something actually escapes is checked, so a fully
    handled `try` with an unrelated binding type stays legal. -/
private def checkPropagationEdges (model : SemanticModel) (lattice : TypeLattice)
    (parentTy : Option HighTypeMd) (stmt : StmtExprMd) : List Message :=
  match _h : stmt.val with
  | .Try body catches finally? =>
    let thisTy : Option HighTypeMd := catches.head?.map (fun c => c.bindingType)
    let edgeError : List Message :=
      match thisTy, parentTy with
      | some ti, some tp =>
        if !(exceptionEscapes model lattice stmt).isEmpty
            && !isSubtype lattice ti tp && !isSubtype lattice tp ti
            && !lattice.shareDescendant ti tp then
          [diagnosticFromSource stmt.source
            s!"an exception escaping this `try` is not yet supported here: the `try`'s exception type '{formatType ti}' is unrelated to '{formatType tp}', the type it must propagate into, so the lowering has no legal copy between the two (this can happen when only a generic composite extends both). Catch it inside the `try`, or relate the two types."
            MessageKind.notYetImplemented]
        else []
      | _, _ => []
    edgeError
      ++ checkPropagationEdges model lattice (match thisTy with
           | some _ => thisTy
           | none => parentTy) body
      ++ catches.attach.flatMap (fun ⟨c, _⟩ =>
           checkPropagationEdges model lattice parentTy c.body)
      ++ (match _hf : finally? with
          | some f => checkPropagationEdges model lattice parentTy f
          | none => [])
  | .Block stmts _ _ _ =>
    stmts.attach.flatMap (fun ⟨s, _⟩ => checkPropagationEdges model lattice parentTy s)
  | .IfThenElse _ t e =>
    checkPropagationEdges model lattice parentTy t
      ++ (match _he : e with
          | some eb => checkPropagationEdges model lattice parentTy eb
          | none => [])
  | .While _ _ _ b _ => checkPropagationEdges model lattice parentTy b
  | _ => []
  termination_by sizeOf stmt
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt stmt; rw [_h] at hsz)
    all_goals (try have hcatch := CatchClause.sizeOf_body_lt ‹_›)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

/-- Stable substring that identifies the `checkProcedureThrows` escape
    diagnostic. Referenced BOTH by the producer below (woven into the message)
    and by the pipeline's re-resolution classifier (`isExceptionContract` in
    `LaurelCompilationPipeline`), which must recognize a deferred poly-throws
    escape surfacing post-monomorphization and pass it through as the user error
    it is rather than wrapping it as an internal `strata-bug`. Sharing the
    literal makes that cross-module match a compile-time guarantee: rewording a
    message can't silently desync the classifier (the alternative — matching by
    `MessageKind` — can't work, since a genuine dangling-ref error is also a
    `.userError`). The fragment is interpolation-free, so it survives changes
    to the surrounding prose. -/
def escapeNotSubtypeMarker : String := "is not a subtype of its declared"

/-- Check one procedure's body against its `throws` declaration: the subtype
    upper-bound when `throws T` is declared. (Without one, `EliminateExceptions`
    asserts at each escape that it does not happen.) -/
private def checkProcedureThrows (model : SemanticModel) (lattice : TypeLattice)
    (displayName : String) (proc : Procedure) : List Message :=
  let body? := match proc.body with
    | .Transparent b => some b
    | .Opaque _ (some impl) _ => some impl
    | _ => none
  -- An inferred clause is checked once `inferThrows` has replaced it: until then
  -- its declared part is only a lower bound.
  if proc.throwsInferred then [] else
  match body? with
  | none => []
  | some body =>
    match proc.throwsType with
    | none => []
    | some declared =>
      let escs := exceptionEscapes model lattice body
      escs.filterMap (fun (ty, src) =>
        if isSubtype lattice ty declared then none
        else some (diagnosticFromSource src
          s!"procedure '{displayName}' may throw '{formatType ty}', which {escapeNotSubtypeMarker} `throws` type '{formatType declared}'"
          MessageKind.userError))

/-- Validate the whole program's exception contracts. `procs` pairs each procedure
    with the name to show the user: static procedures by their own name, and a
    composite's instance procedure as `Composite.method` (they are still un-lifted
    when this runs — from `resolve`, on the initial resolution — so the owning type
    has to be supplied here rather than read off a lifted `Composite$method`
    name). A method→method `throws` still resolves, because `calleeThrows` reads
    `.instanceProcedure` from the model as well as `.staticProcedure`. -/
private def validateExceptionEscapes (model : SemanticModel) (lattice : TypeLattice)
    (procs : List (String × Procedure)) : List Message :=
  procs.flatMap (fun (displayName, proc) =>
    checkProcedureThrows model lattice displayName proc)

/-! ## Exception-lowering guards

`EliminateExceptions` does not yet handle two source shapes; each would otherwise
surface downstream as an internal `strata-bug` or a silent miscompile, so they are
rejected here — from `resolve`, alongside the escape check, before the lowering —
with a clear "not yet supported" diagnostic.

(An `exit` leaving a `try`/`finally` needs no guard: the lowering unwinds it
through the crossed `finally` arms.) -/

/-- Whether `callee` names a procedure that declares `throws`. -/
private def procDeclaresThrows (model : SemanticModel) (callee : Identifier) : Bool :=
  match model.get callee with
  | .staticProcedure p | .instanceProcedure _ p => p.throwsType.isSome
  | _ => false

/-- Sources of every call to a `throws` procedure anywhere in `e`. The lowering
    only handles a throwing call as a whole statement or the whole RHS of an
    assignment/return; anywhere else (nested in an operator, a call argument, a
    condition, a `throw` operand) is unsupported, so those calls are flagged. -/
private def throwingCallSources (model : SemanticModel) (e : StmtExprMd) : List FileRange :=
  collectStmtExprList (fun n =>
    match n.val with
    | .Call _ callee _ _ =>
      if procDeclaresThrows model callee then [n.source] else []
    | _ => []) e

/-- Guard: flag a `throws` call in a disallowed (nested) expression
    position. A whole-statement call and a whole-RHS call (assignment or return
    payload — `EliminateValueInReturns` turns the latter into an assignment) are
    the only positions the lowering handles; their *arguments* are still nested. -/
private def checkThrowingCallPositions (model : SemanticModel) (stmt : StmtExprMd)
    : List FileRange :=
  -- A value expression bound whole (assignment RHS / return payload): a call at
  -- its head is fine, but its arguments are nested value expressions.
  let checkValue (v : StmtExprMd) : List FileRange :=
    match v.val with
    | .Call _ _ args _ => args.flatMap (throwingCallSources model)
    | _ => throwingCallSources model v
  match _h : stmt.val with
  | .Block stmts _ _ _ =>
    stmts.attach.flatMap (fun ⟨s, _⟩ => checkThrowingCallPositions model s)
  | .IfThenElse c t e =>
    throwingCallSources model c ++ checkThrowingCallPositions model t
      ++ (match _he : e with | some eb => checkThrowingCallPositions model eb | none => [])
  | .While c _ _ b _ => throwingCallSources model c ++ checkThrowingCallPositions model b
  | .Try body catches finally? =>
    checkThrowingCallPositions model body
      ++ catches.attach.flatMap (fun ⟨c, _⟩ =>
           (match c.predicate with | some p => throwingCallSources model p | none => [])
             ++ checkThrowingCallPositions model c.body)
      ++ (match _hf : finally? with | some f => checkThrowingCallPositions model f | none => [])
  | .Assign targets value =>
    -- Only the assigned *value* is a whole-RHS position. A `Field` target's object
    -- expression (`mk()#x := 1`) is nested, so a throwing call anywhere inside it
    -- is flagged — including at its head.
    targets.flatMap (fun t =>
      match t.val with
      | .Field obj _ => throwingCallSources model obj
      | _ => [])
      ++ checkValue value
  | .Return vs => vs.flatMap checkValue
  | .Throw op => throwingCallSources model op
  | .Call _ _ args _ => args.flatMap (throwingCallSources model)
  | _ => throwingCallSources model stmt
  termination_by sizeOf stmt
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt stmt; rw [_h] at hsz)
    all_goals (try have hcatch := CatchClause.sizeOf_body_lt ‹_›)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

/-- Guard: flag a `catch` handler that re-declares its own exception binding.
    The scope-aware substitution in `EliminateExceptions` would lower it, but
    re-declaring the caught name inside its handler is almost always a mistake,
    so reject it here. Returns each offending source paired with the binding name. -/
private def checkCatchBindingShadowing (stmt : StmtExprMd)
    : List (FileRange × String) :=
  match _h : stmt.val with
  | .Try body catches finally? =>
    let declaresBinding (binding : String) (b : StmtExprMd) : List (FileRange × String) :=
      collectStmtExprList (fun n =>
        match n.val with
        | .Var (.Declare p) => if p.name.text == binding then [(n.source, binding)] else []
        | .Assign targets _ =>
          targets.filterMap (fun t => match t.val with
            | .Declare p => if p.name.text == binding then some (n.source, binding) else none
            | _ => none)
        | _ => []) b
    (catches.attach.flatMap (fun ⟨c, _⟩ => declaresBinding c.binding.text c.body))
      ++ checkCatchBindingShadowing body
      ++ catches.attach.flatMap (fun ⟨c, _⟩ => checkCatchBindingShadowing c.body)
      ++ (match _hf : finally? with | some f => checkCatchBindingShadowing f | none => [])
  | .Block stmts _ _ _ => stmts.attach.flatMap (fun ⟨s, _⟩ => checkCatchBindingShadowing s)
  | .IfThenElse _ t e =>
    checkCatchBindingShadowing t
      ++ (match _he : e with | some eb => checkCatchBindingShadowing eb | none => [])
  | .While _ _ _ b _ => checkCatchBindingShadowing b
  | _ => []
  termination_by sizeOf stmt
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt stmt; rw [_h] at hsz)
    all_goals (try have hcatch := CatchClause.sizeOf_body_lt ‹_›)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

/-- Whether `proc` uses the exceptional channel in its authored form: it declares
    a `throws` type or any exceptional clause, or its body contains a `throw` or a
    `try`. This mirrors the condition `EliminateExceptions` uses to decide whether
    to inject the `Result` datatype. A program that only *calls* a throwing
    procedure is covered too, because that callee is itself a procedure of the
    program and declares `throws`. -/
private def procUsesExceptions (proc : Procedure) : Bool :=
  proc.throwsType.isSome
    || !proc.throwsOn.isEmpty
    || (match proc.body with
        | .Transparent b => bodyThrowsOrTries b
        | .Opaque _ (some impl) _ => bodyThrowsOrTries impl
        | _ => false)
where
  bodyThrowsOrTries (b : StmtExprMd) : Bool :=
    anyStmtExpr (fun n => match n.val with
      | .Throw _ | .Try .. => true
      | _ => false) b

/-- Reject a `throwsOn` behavior case on a procedure that declares no `throws`
    type, and reject a value output referenced from inside one.

    A case describes the throwing exit, and without a `throws` type there is none:
    the case cannot be honored, and it is not lowered either — `EliminateExceptions`
    only rewrites the cases of a procedure it gives a `Result` to, and
    `ModifiesClauses` only builds exceptional frames for such a procedure — so it
    would be silently ignored rather than checked.

    A value output does not exist on the throwing path either. The lowering
    replaces it with a single `Result` whose `Bad` arm carries only the exception,
    so a case mentioning it would read `Result..value($result)` off a `Bad` result:
    an underspecified postcondition rather than a diagnosable error. Inout
    parameters are exempt — they survive as outputs of the lowered procedure.

    Runs only on the initial resolution, like the other exception checks: the
    lowering clears `throws` while deliberately *keeping* the cases' frames for
    `ModifiesClauses`, so re-running this on lowered output would report every
    exceptional frame in the program. -/
private def validateExceptionalClausesNeedThrows
    (procs : List (String × Procedure)) : List Message :=
  procs.flatMap fun (displayName, proc) =>
    -- An inferred clause is not checked here: `inferThrows` reports a case left
    -- with no inferred type, and re-resolves the rest with the type filled in.
    let needsThrows :=
      if proc.throwsType.isSome || proc.throwsInferred then []
      else proc.throwsOn.map fun blk =>
        diagnosticFromSource blk.guard.source
          s!"a `throwsOn` case describes the exceptional exit, so procedure '{displayName}' must declare a `throws` type; without one it has no exceptional exit and the case would be silently ignored"
          MessageKind.userError
    let inputNames := proc.inputs.map (·.name.text)
    let valueOutputs := (proc.outputs.filter (fun o => !inputNames.contains o.name.text)).map (·.name.text)
    let valueOutputRefs := proc.throwsOn.flatMap fun blk =>
      blk.postconditions.flatMap fun c =>
        let referenced := foldStmtExpr (fun n acc => match n.val with
          | .Var (.Local id) => if valueOutputs.contains id.text then acc.insert id.text else acc
          | _ => acc) (∅ : Std.HashSet String) c.condition
        referenced.toList.map fun name =>
          diagnosticFromSource c.condition.source
            s!"a `throwsOn` case of procedure '{displayName}' refers to the value output '{name}', which does not exist on the throwing path: a throwing procedure returns a single result whose exceptional arm carries only the thrown value"
            MessageKind.userError
    needsThrows ++ valueOutputRefs

/-- Test membership by resolved procedure identity. -/
private def containsProcId (ids : Std.HashSet Nat) (name : Identifier) : Bool :=
  match name.uniqueId with
  | some id => ids.contains id
  | none => false

/-- True when `e` reads heap state, reusing the shared heap-effect analysis so
    this stays consistent with how `HeapParameterization` classifies expressions.
    An expression reads the heap when it accesses a composite field (`x#f`)
    directly, quantifies over objects (`exists(o: C) => ...`), or calls a procedure
    that (transitively) reads the heap.
    The latter uses the `heapReaders` set precomputed on the `SemanticModel`, so
    e.g. `old(f(x))` is recognized as meaningful when `f` reads the heap. -/
private def containsHeapRead (model : SemanticModel) (e : StmtExprMd) : Bool :=
  exprReadsHeap model.objectTypes model.heapReaders e

/-- Reject the exception source shapes `EliminateExceptions` does not yet handle
    (each would otherwise miscompile or hit a `strata-bug`). Run from `resolve` on
    the initial resolution, alongside `validateExceptionEscapes`; `procs` is every
    procedure in the program (static plus composite instance procedures, which are
    not yet lifted at that point), and `types` is every type it declares. -/
private def validateExceptionLowerability (model : SemanticModel)
    (types : List TypeDefinition) (procs : List Procedure) : List Message :=
  -- `EliminateExceptions` prepends the `Result` datatype to a program that uses
  -- exceptions, so the name is reserved for such a program. Without this check the
  -- collision surfaces only after the pass, as a *duplicate definition* reported
  -- by the re-resolution and then a cascade of type errors against the wrong
  -- `Result` — all of them internal-error diagnostics pointing at synthesized
  -- nodes, none of them naming the user's own declaration.
  let reservedTypeErrors :=
    if procs.any procUsesExceptions then
      types.filterMap fun td =>
        if td.name.text == exnResultDatatypeName then
          some (diagnosticFromSource td.name.source
            s!"a program that uses exceptions may not declare a type named '{exnResultDatatypeName}': exception lowering injects a datatype of that name to carry a throwing procedure's outcome, and the two would collide. Rename this type."
            MessageKind.notYetImplemented)
        else none
    else []
  reservedTypeErrors ++ procs.flatMap (fun proc =>
    -- A `throwsOn` guard is defined as a *pre-state* predicate, but the lowering
    -- reads it in the post-state: `EliminateExceptions` splices the guard verbatim
    -- into the forcing claim (`C ==> Result..isBad($result)`) and into each case
    -- postcondition's antecedent, and `ModifiesClauses` splices it into the
    -- exhaustiveness disjunct — all of them postconditions, none of them wrapped
    -- to capture the pre-state. A guard over parameters alone is unaffected,
    -- because an input binding holds the same value in both states, which is why
    -- the promise has held so far. A guard that reads the heap silently means
    -- "held on exit" instead, and that is wrong in both directions: a body that
    -- clears the guarded field before throwing fails exhaustiveness even though it
    -- throws exactly when the guard held on entry, and a body that lets the guard
    -- hold on entry and then clears it *without* throwing verifies — letting a
    -- caller prove from the contract that the call throws when it does not.
    -- Reject the shape until guards are captured in the pre-state; a caller of a
    -- bodiless procedure reasons from these cases too, so this is checked on the
    -- contract rather than only where there is an implementation.
    let heapGuardErrors := proc.throwsOn.filterMap (fun blk =>
      if containsHeapRead model blk.guard then
        some (diagnosticFromSource blk.guard.source
          "a `throwsOn` guard that reads the heap is not yet supported: a guard is evaluated in the pre-state by definition, but the lowering reads it in the post-state, so a guard naming a field (`x#f`) or calling a heap-reading procedure would silently mean \"held on exit\". Restrict the guard to parameters."
          MessageKind.notYetImplemented)
      else none)
    let body? := match proc.body with
      | .Transparent b => some b
      | .Opaque _ (some impl) _ => some impl
      | _ => none
    heapGuardErrors ++ match body? with
    | none => []
    | some body =>
      -- An inferred procedure's own `$exc` may be capped below what escapes into it
      -- (an override capped at its base's type): `EliminateExceptions` asserts
      -- that such an escape does not happen, so its top-level edges need no copy.
      checkPropagationEdges model (TypeLattice.ofTypes types)
        (if proc.throwsInferred then none else proc.throwsType) body
      ++ (checkThrowingCallPositions model body).map (fun src =>
        diagnosticFromSource src
          "a call to a procedure that `throws` is not yet supported in this expression position; bind it to a variable first (e.g. `var t := f(); … t …`)"
          MessageKind.notYetImplemented)
      ++ (checkCatchBindingShadowing body).map (fun (src, name) =>
        diagnosticFromSource src
          s!"re-declaring the `catch` binding '{name}' inside its handler is not allowed: it shadows the exception binding, which is almost always a mistake; rename the inner variable"))

/-! ## Entry point -/

/-- Collect a "nested `old(...)` has no effect" warning for every `Old` node
    inside `operand` (the operand of an enclosing `old`). An `old` nested
    directly inside another `old` is always redundant. -/
private def nestedOldWarnings (operand : StmtExprMd) : List Message :=
  (mapStmtExprM (m := StateM (List Message))
    (fun n => do
      match n.val with
      | .Old _ _ =>
        modify (· ++ [diagnosticFromSource n.source "nested `old(...)` has no effect" .warning])
        pure n
      | _ => pure n)
    operand |>.run []).2

/-- True when `e` references one of `inoutNames` (an inout parameter), in which
    case `old(e)` captures the parameter's distinct pre-state and is not a no-op. -/
private def mentionsInout (inoutNames : List String) (e : StmtExprMd) : Bool :=
  anyStmtExpr (fun n => match n.val with
    | .Var (.Local name) => inoutNames.contains name.text
    | _ => false) e

/-- UniqueIds of the inputs the body assigns to (`assignedLocalIds`, shared with
    `CopyMutatedInputs`). Inside the BODY, `x` then reads the live value (the
    pass redirects it to a mutable copy) while `old(x)` keeps the entry value, so
    a body `old` over such an input is meaningful even in a heap-free procedure. -/
private def bodyAssignedInputIds (proc : Procedure) : Std.HashSet Nat :=
  match proc.body.implementation with
  | none => {}
  | some body =>
    let assigned := assignedLocalIds body
    proc.inputs.foldl (fun acc p =>
      match p.name.uniqueId with
      | some uid => if assigned.contains uid then acc.insert uid else acc
      | none => acc) {}

/-- True when `e` references an input the body assigns (see
    `bodyAssignedInputIds`). -/
private def mentionsMutatedInput (mutatedIds : Std.HashSet Nat) (e : StmtExprMd) : Bool :=
  anyStmtExpr (fun n => match n.val with
    | .Var (.Local name) => name.uniqueId.any mutatedIds.contains
    | _ => false) e

/-- Collect no-op `old(...)` warnings for one procedure. `writesHeap` says
    whether the enclosing procedure (transitively) writes the heap.

    An `old(e)` is a no-op — and warned — when it captures no state that can
    differ between the pre- and post-state. That is the case when BOTH:
    - the enclosing procedure does not write the heap AND `e` references no inout
      parameter (so there is no pre/post distinction to capture), or
    - `e` reads no heap state AND references no inout parameter (so its value is
      identical pre and post).

    Inout parameters matter because their input value is the pre-state and their
    output value is the post-state (see the language definition), so `old(x)`
    over an inout `x` is meaningful regardless of heap effects.

    An input the body assigns matters for a BODY `old` only: there `x` reads the
    live value while `old(x)` keeps the entry value. In a specification a bare
    `x` already denotes the entry value, so `old(x)` is a no-op there and keeps
    its warning.

    Additionally, any `old` nested inside another `old` is redundant. These are
    the warnings `PushOldInward` used to emit; they live here so resolution is
    the single source of user-program diagnostics. The two notions stay in sync
    because both classify "writes the heap" / "reads the heap" via the shared
    `HeapAnalysis` and inout membership via the same input/output name match. -/
private def oldWarningsForProc (model : SemanticModel) (writesHeap : Bool)
    (proc : Procedure) : List Message :=
  match procInoutNames proc with
  | .error e => [Message.fromString e .strataBug]
  | .ok inoutNames =>
  let mutatedInputIds := bodyAssignedInputIds proc
  let visit (inBody : Bool) (n : StmtExprMd) : StateM (List Message) (Option StmtExprMd) := do
    match n.val with
    | .Old inner _ =>
      -- Warn on any `old` nested within this one's operand.
      modify (· ++ nestedOldWarnings inner)
      let refsInout := mentionsInout inoutNames inner
        || (inBody && mentionsMutatedInput mutatedInputIds inner)
        || countStackReads inner > 0
      if !writesHeap && !refsInout then
        modify (· ++ [diagnosticFromSource n.source
          "`old(...)` has no effect: the enclosing procedure does not modify the heap" .warning])
      else if !containsHeapRead model inner && !refsInout then
        modify (· ++ [diagnosticFromSource n.source
          "`old(...)` has no effect: expression contains no heap reads" .warning])
      -- Return the node unchanged and stop further descent (nested olds were
      -- already handled above), matching `PushOldInward`'s pre-order handling.
      pure (some n)
    | _ => pure none
  -- Body and specification fields only: deliberately *not* a coroutine's
  -- `relies`/`guarantees`. In those clauses `old` denotes the state at the previous
  -- suspension, which the caller may have changed between yields, so "the enclosing
  -- procedure does not modify the heap" is not a reason for it to have no effect. Nor
  -- is "no heap reads": without `verifyCoroutine` the coroutine's inputs and `yields`
  -- bindings are fields of its state, so an `old` over one reads that state.
  ((do
    -- Only the implementation is an in-body position; an opaque body's
    -- postconditions and modifies groups are specifications, even though
    -- `mapProcedureBodiesM` walks them together with the body.
    if let some impl := proc.body.implementation then
      let _ ← mapStmtExprPrePostM (visit true) pure impl
    for c in proc.body.postconditions do
      let _ ← mapStmtExprPrePostM (visit false) pure c.condition
    match proc.body with
    | .Opaque _ _ mods =>
      for g in mods do
        for t in g.targets do
          let _ ← mapStmtExprPrePostM (m := StateM (List Message)) (visit false) pure t
        if let some gd := g.guard then
          let _ ← mapStmtExprPrePostM (visit false) pure gd
    | _ => pure ()
    mapProcedureSpecificationsM (m := StateM (List Message))
      (fun e => mapStmtExprPrePostM (visit false) pure e)
      { proc with contracts := proc.contracts.withClauses (relies := []) (guarantees := []) })
    |>.run []).2

/-- Diagnose no-op `old(...)` usage across a program. This is a property of the
    user's *source* program (it does not depend on the heap-parameterized form),
    so `resolve` runs it only on the initial resolution. Heap read/write status
    comes from the `SemanticModel`, whose `heapReaders`/`heapWriters` sets are
    computed over all procedures (static plus composite instance procedures) so
    the call-graph analysis matches `HeapParameterization`, which runs after
    instance procedures have been lifted into the static list. -/
def validateOldUsage (model : SemanticModel) (program : LaurelProgram) : List Message :=
  let instanceProcs := program.types.flatMap fun
    | .Composite ct => ct.instanceProcedures
    | _ => []
  let allProcs := program.staticProcedures ++ instanceProcs
  allProcs.flatMap fun proc =>
    let writesHeap := match proc.name.uniqueId with
      | some id => model.heapWriters.contains id
      | none => false
    oldWarningsForProc model writesHeap proc

/-- Reject `old(...)` in a precondition. A precondition is evaluated on entry,
    where the current state already is the pre-state, so an `old` there is a
    specification mistake, and the lowering assumes it never occurs
    (preconditions become Core `requires`, where `old` is not allowed). A
    `throwsOn` guard is not covered: it is lowered into postconditions, where
    `old` is meaningful. A source-program check, so `resolve` runs it only on the
    initial resolution: passes generate labeled `old` forms in preconditions
    (e.g. coroutine relies). -/
def validatePreconditionOld (program : LaurelProgram) : List Message :=
  let instanceProcs := program.types.flatMap fun
    | .Composite ct => ct.instanceProcedures
    | _ => []
  (program.staticProcedures ++ instanceProcs).flatMap fun proc =>
    proc.preconditions.flatMap fun pre =>
      collectStmtExprList (fun n => match n.val with
        | .Old _ _ => [diagnosticFromSource n.source
            "`old(...)` is not allowed in a precondition: it is already evaluated in the pre-state"]
        | _ => []) pre.condition

private structure InitialEffectAnalysis where
  allProcs : List Procedure
  globals : GlobalEffectsByProcId

private def analyzeInitialEffects (model : SemanticModel)
    (program : LaurelProgram) : InitialEffectAnalysis :=
  let instanceProcs := program.types.flatMap fun
    | .Composite ct => ct.instanceProcedures
    | _ => []
  let allProcs := program.staticProcedures ++ instanceProcs
  { allProcs
    globals := computeGlobalEffectsByProcId model allProcs program.staticFields }

/-- Names containing `$` are reserved for compiler-generated variables used
    by later lowering passes. Reject them at the source boundary rather than
    risking capture or silent state corruption. -/
private def resolvedNodeName? : ResolvedNode → Option Identifier
  | .var name _ | .quantifierVar name _ | .typeParameter name => some name
  | .parameter parameter | .datatypeDestructor _ parameter => some parameter.name
  | .staticProcedure proc | .instanceProcedure _ proc | .coroutineType proc => some proc.name
  | .field _ field => some field.name
  | .compositeType type => some type.name
  | .constrainedType type => some type.name
  | .datatypeDefinition type => some type.name
  | .datatypeConstructor _ constructor => some constructor.name
  | .typeAlias alias => some alias.name
  | .opaqueType type => some type.name
  | .constant constant => some constant.name
  | .unresolved _ => none

/-- A file-scope global may not take a name in the compiler's namespace — one starting
    with `$` — because generated qualified global references (`$static.g`) are
    re-resolved after constrained-type lowering. -/
private def validateGlobalNames (program : LaurelProgram) : List Message :=
  let globalErrors := program.staticFields.filterMap fun field =>
    if field.name.text.startsWith "$" then
      some (diagnosticFromSource field.name.source
        s!"file-scope global name '{field.name.text}' is reserved for compiler-generated variables"
        MessageKind.userError)
    else none
  let staticOwnerErrors := program.types.filterMap fun type =>
    if type.name.text == "$static" then
      some (diagnosticFromSource type.name.source
        "type name '$static' is reserved for file-scope global variables"
        MessageKind.userError)
    else none
  let binderErrors := (buildRefToDef program).toList.filterMap fun (_, node) => do
    let name ← resolvedNodeName? node
    if !name.text.startsWith "$static." then none
    else if let .field owner _ := node then
      if owner.text == "$static" then none else some (diagnosticFromSource name.source
        s!"name '{name.text}' is reserved for compiler-generated variables"
        MessageKind.userError)
    else some (diagnosticFromSource name.source
      s!"name '{name.text}' is reserved for compiler-generated variables"
      MessageKind.userError)
  let constrainedBinderErrors := program.types.filterMap fun
    | .Constrained type =>
        if type.valueName.text.startsWith "$static." then
          some (diagnosticFromSource type.valueName.source
            s!"name '{type.valueName.text}' is reserved for compiler-generated variables"
            MessageKind.userError)
        else none
    | _ => none
  -- A user parameter named `$heap` would shadow the compiler-generated heap global, so
  -- the literal `$heap` that `ModifiesClauses` writes into its frames would bind to the
  -- user's variable instead. Runs only on the initial resolve of user source, so the
  -- synthesized `$heap` parameters added later are unaffected. Pinned by
  -- the `$heap` output case in EndToEndTests/Resolution/DollarNamesRejected.
  -- Instance procedures are inspected alongside the static list, as the sibling
  -- validators in this file do: an instance procedure's parameters are just as capable
  -- of colliding with `$heap`.
  let instanceProcs := program.types.flatMap fun
    | .Composite ct => ct.instanceProcedures
    | _ => []
  let heapParamErrors := (program.staticProcedures ++ instanceProcs).flatMap fun proc =>
    (proc.inputs ++ proc.outputs).filterMap fun param =>
      -- Spelled literally rather than via `heapVarName`: that constant lives in
      -- `HeapParameterizationConstants`, which imports this module.
      if param.name.text == "$heap" then
        some (diagnosticFromSource param.name.source
          s!"parameter name '{param.name.text}' is reserved for the compiler-generated heap \
             variable; rename it"
          MessageKind.userError)
      else none
  globalErrors ++ staticOwnerErrors ++ binderErrors ++ constrainedBinderErrors
    ++ heapParamErrors

/-- Every declared name in a program, as `(what it is, spelling, where)` triples.
    Covers the positions `buildRefToDef` cannot: that map is keyed by `uniqueId`,
    so it is empty before resolution has stamped any, and it structurally misses
    type parameters, a constrained type's `valueName`, block labels, and binders
    inside a field initializer. -/
def declaredNames (program : LaurelProgram) : List (String × String × FileRange) :=
  let ofId (kind : String) (name : Identifier) := (kind, name.text, name.source)
  -- Binders introduced *inside* an expression. Labels are the one name here that
  -- is a bare `String` rather than an `Identifier` (see `StmtExpr.Block`), so they
  -- borrow the block's own range.
  let inExpr (e : StmtExprMd) : List (String × String × FileRange) :=
    match e.val with
    | .Var (.Declare p) => [ofId "variable" p.name]
    | .Assign targets _ => targets.filterMap fun
      | ⟨.Declare p, _⟩ => some (ofId "variable" p.name)
      | _ => none
    | .IncrDecr _ _ ⟨.Declare p, _⟩ => [ofId "variable" p.name]
    | .CompoundAssign _ ⟨.Declare p, _⟩ _ => [ofId "variable" p.name]
    | .Quantifier _ param _ _ => [ofId "bound variable" param.name]
    | .Try _ catches _ => catches.map (ofId "catch binding" ·.binding)
    | .Block _ (some label) _ _ => [("block label", label, e.source)]
    | _ => []
  let inExprs (e : StmtExprMd) := collectStmtExprList inExpr e
  let procExprNames (proc : Procedure) : List (String × String × FileRange) :=
    let collect : StmtExprMd → StateM (List (String × String × FileRange)) StmtExprMd :=
      fun e => do modify (· ++ inExprs e); pure e
    ((mapProcedureM collect proc).run []).2
  let ofProc (proc : Procedure) : List (String × String × FileRange) :=
    -- See `resultOutputName` for why a sole output may be spelled `$result`.
    let soleResult := proc.outputs.length == 1
    ofId "procedure" proc.name
      :: proc.typeArgs.map (ofId "type parameter")
      ++ proc.inputs.map (ofId "parameter" ·.name)
      ++ (proc.outputs.filter (fun p => !(soleResult && p.name.text == resultOutputName))
            |>.map (ofId "output parameter" ·.name))
      ++ proc.throwsBinding.toList.map (ofId "throws binding")
      -- A coroutine's channel bindings are declarations too: `yields (x: T)` and
      -- `resumes (y: U)` are in scope in the body and in the guarantees/relies
      -- clauses, so they can shadow a generated name exactly as a parameter can.
      -- They hang off `contracts`, not `inputs`/`outputs`, so nothing above reaches them.
      ++ (match proc.contracts with
          | .Coroutine _ _ yields resumes =>
            yields.map (ofId "yields binding" ·.name)
              ++ resumes.map (ofId "resumes binding" ·.name)
          | .Regular => [])
      ++ procExprNames proc
  let ofField (kind : String) (f : Field) : List (String × String × FileRange) :=
    ofId kind f.name :: f.initializer.toList.flatMap inExprs
  program.types.flatMap (fun
    | .Composite ct =>
      ofId "type" ct.name
        :: ct.typeArgs.map (ofId "type parameter")
        ++ ct.fields.flatMap (ofField "field")
        ++ ct.instanceProcedures.flatMap ofProc
    | .Constrained ct =>
      [ofId "type" ct.name, ofId "value binding" ct.valueName]
        ++ inExprs ct.constraint ++ inExprs ct.witness
    | .Datatype dt =>
      ofId "type" dt.name
        :: dt.typeArgs.map (ofId "type parameter")
        ++ dt.constructors.flatMap (fun c =>
             ofId "constructor" c.name :: c.args.map (ofId "constructor argument" ·.name))
    | .Opaque ot =>
      ofId "type" ot.name :: ot.typeArgs.map (ofId "type parameter")
    | .Alias ta =>
      ofId "type" ta.name :: ta.typeArgs.map (ofId "type parameter"))
    ++ program.staticProcedures.flatMap ofProc
    ++ program.staticFields.flatMap (ofField "file-scope global")
    ++ program.constants.flatMap (fun c =>
         ofId "constant" c.name :: c.initializer.toList.flatMap inExprs)

/-- The spellings of every name a program declares. -/
def declaredNameSet (program : LaurelProgram) : Std.HashSet String :=
  (declaredNames program).foldl (fun s (_, text, _) => s.insert text) {}

/-- A leading `$` marks the compiler's own namespace, so a *source* program may not
    declare a name that starts with one. Everything in that namespace is generated
    deliberately: the prelude's operator delegates (`$add`, `$intAdd`), the parser's
    anonymous return output (`$result`), and what the lowering passes synthesize
    (`$heap`, `$thrown`, `$return`, `$static.g`). A source declaration starting with `$`
    would shadow one of those or be shadowed by it.

    Only the *first* character is reserved. A `$` further along (`Box$a1$int`,
    `Nat$constraint`, `tmp$3`) is legal in source, which also leaves the frontends free
    to namespace their generated Laurel as `py$…` / `java?…` without an exemption here.
    Whether such a name later collides with a generated one is a separate concern, and
    not what this check is for.

    Must run on the *raw* program — before the prelude is prepended and before the
    initial resolution — the only point at which a leading `$` can only have come from
    source. Nothing therefore needs exempting beyond the single case below, and a
    prelude declaration need not be told apart from a user one: the prelude is not
    present yet.

    The check reads the AST, after the lexer has unescaped the identifier, so the
    namespace cannot be entered by spelling a name `|$x|` or `«$x»`.

    The one exception is `$result` as a procedure's *sole* output; see
    `resultOutputName`. -/
def validateNoDollarNames (program : LaurelProgram) : List Message :=
  (declaredNames program).filterMap fun (kind, name, source) =>
    if !name.startsWith "$" then none
    else some (diagnosticFromSource source
      s!"{kind} name '{name}' may not start with '$': that namespace is reserved for compiler-generated names"
      MessageKind.userError)

private def globalEffectIdsFor (effects : Std.HashMap Nat (Std.HashSet Nat))
    (field : Field) : Std.HashSet Nat :=
  match field.name.uniqueId with
  | some id => effects.getD id {}
  | none => {}

private def globalReaderIds (program : LaurelProgram) (analysis : InitialEffectAnalysis)
    : Std.HashSet Nat :=
  program.staticFields.foldl (init := {}) fun ids field =>
    ids.union (globalEffectIdsFor analysis.globals.readers field)

private def globalWriterIds (program : LaurelProgram) (analysis : InitialEffectAnalysis)
    : Std.HashSet Nat :=
  program.staticFields.foldl (init := {}) fun ids field =>
    ids.union (globalEffectIdsFor analysis.globals.writers field)

private def calleeProcedure (model : SemanticModel) (callee : Identifier)
    : Option Procedure :=
  match model.get? callee with
  | some (.staticProcedure proc) | some (.instanceProcedure _ proc) => some proc
  | _ => none

private def parameterIsInout (proc : Procedure) (parameter : Parameter) : Bool :=
  parameter.name.uniqueId.isSome &&
    proc.inputs.any (·.name.uniqueId == parameter.name.uniqueId) &&
    proc.outputs.any (·.name.uniqueId == parameter.name.uniqueId)

private def hasExplicitInout (model : SemanticModel) (callee : Identifier) : Bool :=
  (calleeProcedure model callee).any fun proc => proc.inputs.any (parameterIsInout proc)

private def ordinaryOutputCount (model : SemanticModel) (callee : Identifier) : Nat :=
  (calleeProcedure model callee).map (fun proc =>
    proc.outputs.countP fun output => !parameterIsInout proc output) |>.getD 0

private def isGlobalRef (model : SemanticModel) (expr : StmtExprMd) : Bool :=
  match expr.val with
  | .Var (.Local name) => match model.get? name with
      | some (.field owner _) => owner.text == "$static"
      | _ => false
  | _ => false

private def containsGlobalRef (model : SemanticModel) (expr : StmtExprMd) : Bool :=
  anyStmtExpr (isGlobalRef model) expr

private def isGlobalTarget (model : SemanticModel) (target : VariableMd) : Bool :=
  match target.val with
  | .Local name => match model.get? name with
      | some (.field owner _) => owner.text == "$static"
      | _ => false
  | .Field _ _ | .Declare _ | .Stack _ | .ArrayElement .. => false


private def globalDependentIds (program : LaurelProgram) (analysis : InitialEffectAnalysis) : Std.HashSet Nat :=
  (globalReaderIds program analysis).union (globalWriterIds program analysis)

private def isGlobalUse (model : SemanticModel) (dependentIds : Std.HashSet Nat)
    (expr : StmtExprMd) : Bool :=
  match expr.val with
  | .Var _ => isGlobalRef model expr
  | .Assign targets _ => targets.any (isGlobalTarget model)
  | .IncrDecr _ _ target | .CompoundAssign _ target _ => isGlobalTarget model target
  | .Call _ callee _ _ => containsProcId dependentIds callee
  | _ => false

private def firstGlobalUseSource (model : SemanticModel) (dependentIds : Std.HashSet Nat)
    (expr : StmtExprMd) : Option FileRange :=
  (foldStmtExprM (m := StateM (Option FileRange)) (fun node => do
    if (← get).isNone && isGlobalUse model dependentIds node then
      set (some node.source)) expr |>.run none).2
/-- Constrained predicates and witnesses are compiled into helper procedures
    before global lowering; those helpers cannot acquire hidden global state. -/
private def validateConstrainedTypeGlobalUse (model : SemanticModel)
    (program : LaurelProgram) (analysis : InitialEffectAnalysis) : List Message :=
  let dependentIds := globalDependentIds program analysis
  let errorsIn (expr : StmtExprMd) : List Message :=
    match firstGlobalUseSource model dependentIds expr with
    | some source => [diagnosticFromSource source
        "file-scope globals are not yet supported in constrained type predicates or witnesses"
        MessageKind.userError]
    | none => []
  program.types.flatMap fun
    | .Constrained ct => errorsIn ct.constraint ++ errorsIn ct.witness
    | _ => []

/-- Constants have no procedure context through which global lowering can thread
    hidden state, so any direct or transitive global dependency is unsupported. -/
private def validateConstantInitializerGlobalUse (model : SemanticModel)
    (program : LaurelProgram) (analysis : InitialEffectAnalysis) : List Message :=
  let dependentIds := globalDependentIds program analysis
  program.constants.filterMap fun constant => do
    let initializer ← constant.initializer
    let source ← firstGlobalUseSource model dependentIds initializer
    some (diagnosticFromSource source
      s!"constant initializer '{constant.name.text}' cannot depend on file-scope globals"
      MessageKind.userError)


/-- Visit each expression node exactly once while tracking whether it occurs in
    a contract-like context. Loop conditions and annotations, quantifiers, and
    `old` operands become restricted; ordinary loop bodies retain their
    surrounding context. -/
private def foldRestrictedStmtExprM [Monad m]
    (f : Bool → StmtExprMd → m Unit) (restricted : Bool)
    (expr : StmtExprMd) : m Unit := do
  f restricted expr
  match _h : expr.val with
  | .IfThenElse cond th el =>
    foldRestrictedStmtExprM f restricted cond; foldRestrictedStmtExprM f restricted th
    el.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f restricted e
  | .Block stmts _ invs dec =>
    invs.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f true e
    dec.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f true e
    stmts.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f restricted e
  | .While cond invs dec body _ =>
    foldRestrictedStmtExprM f true cond
    invs.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f true e
    dec.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f true e
    foldRestrictedStmtExprM f restricted body
  | .Return value => value.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f restricted e
  | .Assign targets value =>
    targets.attach.forM fun ⟨target, _⟩ => match target with
      | ⟨.Field receiver _, _⟩ => foldRestrictedStmtExprM f restricted receiver
      | ⟨.ArrayElement a i, _⟩ => do
        foldRestrictedStmtExprM f restricted a; foldRestrictedStmtExprM f restricted i
      | ⟨.Local _, _⟩ | ⟨.Declare _, _⟩ | ⟨.Stack _, _⟩ => pure ()
    foldRestrictedStmtExprM f restricted value
  | .Var (.Field target _) => foldRestrictedStmtExprM f restricted target
  | .Var (.ArrayElement a i) =>
    foldRestrictedStmtExprM f restricted a; foldRestrictedStmtExprM f restricted i
  | .NewArray _ n => foldRestrictedStmtExprM f restricted n
  | .ArrayLength a => foldRestrictedStmtExprM f restricted a
  | .IncrDecr _ _ target => match (dependent := true) target with
    | ⟨.Field receiver _, _⟩ => foldRestrictedStmtExprM f restricted receiver
    | ⟨.ArrayElement a i, _⟩ => do
      foldRestrictedStmtExprM f restricted a; foldRestrictedStmtExprM f restricted i
    | ⟨.Local _, _⟩ | ⟨.Declare _, _⟩ | ⟨.Stack _, _⟩ => pure ()
  | .CompoundAssign _ target rhs =>
    match (dependent := true) target with
    | ⟨.Field receiver _, _⟩ => foldRestrictedStmtExprM f restricted receiver
    | ⟨.ArrayElement a i, _⟩ => do
      foldRestrictedStmtExprM f restricted a; foldRestrictedStmtExprM f restricted i
    | ⟨.Local _, _⟩ | ⟨.Declare _, _⟩ | ⟨.Stack _, _⟩ => pure ()
    foldRestrictedStmtExprM f restricted rhs
  | .PureFieldUpdate target _ value => foldRestrictedStmtExprM f restricted target; foldRestrictedStmtExprM f restricted value
  | .Call receiver? _ args _ =>
    receiver?.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f restricted e
    args.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f restricted e
  | .ReferenceEquals lhs rhs => foldRestrictedStmtExprM f restricted lhs; foldRestrictedStmtExprM f restricted rhs
  | .AsType target _ => foldRestrictedStmtExprM f restricted target
  | .IsType target _ => foldRestrictedStmtExprM f restricted target
  | .Quantifier _ _ trigger body =>
    trigger.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f true e
    foldRestrictedStmtExprM f true body
  | .Assigned name => foldRestrictedStmtExprM f restricted name
  | .Fresh name => foldRestrictedStmtExprM f restricted name
  | .Old value _ => foldRestrictedStmtExprM f true value
  | .Assert cond _ _ => foldRestrictedStmtExprM f restricted cond
  | .Assume cond => foldRestrictedStmtExprM f restricted cond
  | .Throw value => foldRestrictedStmtExprM f restricted value
  | .Try body catches finally? =>
    foldRestrictedStmtExprM f restricted body
    catches.attach.forM fun ⟨clause, _⟩ => do
      clause.predicate.attach.forM fun ⟨predicate, _⟩ =>
        foldRestrictedStmtExprM f true predicate
      foldRestrictedStmtExprM f restricted clause.body
    finally?.attach.forM fun ⟨body, _⟩ => foldRestrictedStmtExprM f restricted body
  | .ProveBy value proof =>
    foldRestrictedStmtExprM f restricted value
    foldRestrictedStmtExprM f true proof
  | .ContractOf _ func => foldRestrictedStmtExprM f restricted func
  -- Coroutine two-state `old` forms behave like `.Old` (restricted operand).
  | .OldGuarantee value | .OldRelies value => foldRestrictedStmtExprM f true value
  | .Resume target value =>
    foldRestrictedStmtExprM f restricted target
    value.attach.forM fun ⟨e, _⟩ => foldRestrictedStmtExprM f restricted e
  | .HasNext target => foldRestrictedStmtExprM f restricted target
  | .Goto _ _ | .LiteralInt _ | .LiteralBool _ | .LiteralString _
  | .LiteralDecimal _ | .LiteralBv _ _ | .Var (.Local _)
  | .Var (.Declare _) | .Var (.Stack _) | .New .. | .This | .Abstract | .All | .Hole ..
  | .Yield | .Snapshot _ => pure ()
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals (try have := AstNode.sizeOf_val_lt expr)
  all_goals (try have := Condition.sizeOf_condition_lt ‹_›)
  all_goals (try have := CatchClause.sizeOf_body_lt ‹_›)
  all_goals (try have := CatchClause.sizeOf_predicate_lt ‹_›)
  all_goals (try term_by_mem)
  all_goals (revert expr; intro x; cases x; simp_all; omega)

/-- Collect values from nodes on expression result paths. Discarded block
    prefixes, conditions, triggers, and proof expressions are not result paths. -/
private def collectResultPathStmtExprList {β : Type} (f : StmtExprMd → List β)
    (expr : StmtExprMd) : List β :=
  match _h : expr.val with
  | .Block stmts _ _ _ =>
      match stmts.attach.getLast? with
      | some ⟨result, _hmem⟩ => collectResultPathStmtExprList f result
      | none => []
  | .IfThenElse _ thenBranch elseBranch =>
      let thenResults := collectResultPathStmtExprList f thenBranch
      match elseBranch with
      | some elseExpr => thenResults ++ collectResultPathStmtExprList f elseExpr
      | none => thenResults
  | .ProveBy value _ => collectResultPathStmtExprList f value
  | .Old value _ => collectResultPathStmtExprList f value
  | .Fresh value => collectResultPathStmtExprList f value
  | .Assigned value => collectResultPathStmtExprList f value
  | .AsType value _ => collectResultPathStmtExprList f value
  | .Assign _ value | .CompoundAssign _ _ value | .Throw value =>
      collectResultPathStmtExprList f value
  | .Try body catches _ =>
      collectResultPathStmtExprList f body ++ catches.attach.flatMap fun ⟨clause, _⟩ =>
        collectResultPathStmtExprList f clause.body
  | _ => f expr
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals (try have := AstNode.sizeOf_val_lt expr)
  all_goals (try have := Condition.sizeOf_condition_lt ‹_›)
  all_goals (try have := CatchClause.sizeOf_body_lt ‹_›)
  all_goals (try have := CatchClause.sizeOf_predicate_lt ‹_›)
  all_goals (try term_by_mem)
  all_goals (revert expr; intro x; cases x; simp_all; omega)

private structure GlobalCallValidationContext where
  model : SemanticModel
  writerIds : Std.HashSet Nat
  dependentIds : Std.HashSet Nat

private def containsArgumentMutation (ctx : GlobalCallValidationContext)
    (expr : StmtExprMd) : Bool :=
  anyStmtExpr (fun node => match node.val with
    | .Assign _ _ | .IncrDecr _ _ _ | .CompoundAssign _ _ _ => true
    | .Call _ callee _ _ =>
        containsProcId ctx.writerIds callee || hasExplicitInout ctx.model callee
    | _ => false) expr

private def passesGlobalToInout (ctx : GlobalCallValidationContext)
    (callee : Identifier) (args : List StmtExprMd) : Bool :=
  (calleeProcedure ctx.model callee).any fun proc =>
    (proc.inputs.zip args).any fun (parameter, arg) =>
      parameterIsInout proc parameter && containsGlobalRef ctx.model arg

private def isVariableActual (expr : StmtExprMd) : Bool :=
  match expr.val with
  | .Var (.Local _) | .Block [⟨.Var (.Local _), _⟩] _ _ _ => true
  | _ => false

private def hasInvalidInoutActual (ctx : GlobalCallValidationContext)
    (callee : Identifier) (args : List StmtExprMd) : Bool :=
  (calleeProcedure ctx.model callee).any fun proc =>
    (proc.inputs.zip args).any fun (parameter, arg) =>
      parameterIsInout proc parameter && !isVariableActual arg

private abbrev GlobalValidationM := StateM (List Message)

private def validateGlobalCall (ctx : GlobalCallValidationContext) (restricted : Bool)
    (callee : Identifier) (args : List StmtExprMd) : GlobalValidationM Unit := do
  let dependsOnGlobal := containsProcId ctx.dependentIds callee
  let writesGlobal := containsProcId ctx.writerIds callee
  let explicitInout := hasExplicitInout ctx.model callee
  let mutatingGlobalInout :=
    !writesGlobal && dependsOnGlobal && explicitInout && args.any (containsArgumentMutation ctx)
  if dependsOnGlobal && hasInvalidInoutActual ctx callee args && !mutatingGlobalInout then
    modify (· ++ [diagnosticFromSource callee.source
      s!"explicit inout arguments to '{callee.text}' must be variable references"
      MessageKind.userError])
  if passesGlobalToInout ctx callee args then
    modify (· ++ [diagnosticFromSource callee.source
      s!"passing file-scope globals to explicit inout parameters of '{callee.text}' is not yet supported"
      MessageKind.userError])
  if writesGlobal then
    if restricted then
      modify (· ++ [diagnosticFromSource callee.source
        s!"calls to global-writing procedure '{callee.text}' are not yet supported in contracts, loop conditions, loop annotations, quantifiers, or old expressions"
        MessageKind.userError])
  if mutatingGlobalInout then
    modify (· ++ [diagnosticFromSource callee.source
      s!"mutating arguments to global-dependent procedure '{callee.text}' with explicit inout outputs are not yet supported"
      MessageKind.userError])

private def blockTupleCall (ctx : GlobalCallValidationContext)
    (expr : StmtExprMd) : Option Identifier :=
  match expr.val with
  | .Block _ _ _ _ | .IfThenElse _ _ _ | .ProveBy _ _ | .Old _ _ | .Fresh _
  | .Assigned _ | .AsType _ _ | .Assign _ _ | .CompoundAssign _ _ _ =>
      (collectResultPathStmtExprList (fun node => match node.val with
        | .Call _ callee _ _ => [callee]
        | _ => []) expr).find? fun callee =>
          containsProcId ctx.dependentIds callee &&
            ordinaryOutputCount ctx.model callee > 1
  | _ => none

private def globalCallErrors (ctx : GlobalCallValidationContext)
    (initialRestricted : Bool) (expr : StmtExprMd) : List Message :=
  let mutationError (source : FileRange) : GlobalValidationM Unit :=
    modify (· ++ [diagnosticFromSource source
      "global mutations are not yet supported in contracts, loop conditions, loop annotations, quantifiers, or old expressions"
      MessageKind.userError])
  (foldRestrictedStmtExprM (m := GlobalValidationM)
    (fun restricted node => do
      match node.val with
      | .Call receiver? callee args _ =>
          validateGlobalCall ctx restricted callee (receiver?.toList ++ args)
      | .Assign targets rhs => do
          if targets.length > 1 then
            -- Only a block-valued right-hand side needs a lowering that does not exist.
            -- A multi-output call whose arguments write globals or the heap is fine:
            -- `GlobalParameterization.transformAssignWithCall` binds every argument to a
            -- temporary, left to right, before it samples the hidden globals.
            if let some callee := blockTupleCall ctx rhs then
              modify (· ++ [diagnosticFromSource callee.source
                s!"multi-output calls to global-dependent procedure '{callee.text}' that require block-valued lowering are not yet supported"
                MessageKind.userError])
          if restricted && targets.any (isGlobalTarget ctx.model) then mutationError node.source
      | .IncrDecr _ _ target | .CompoundAssign _ target _ =>
          if restricted && isGlobalTarget ctx.model target then mutationError node.source
      | _ => pure ()) initialRestricted expr |>.run []).2

private def resultUseGlobalCallErrors (ctx : GlobalCallValidationContext)
    (expr : StmtExprMd) : List Message :=
  let tupleLocations := collectStmtExprList (fun node => match node.val with
    | .Assign targets rhs =>
        if targets.length > 1 then
          match rhs.val with
          | .Call _ callee _ _ =>
              if containsProcId ctx.writerIds callee then [callee.source] else []
          | _ => []
        else []
    | _ => []) expr
  (mapStmtExprUsedM (m := GlobalValidationM) (fun resultUsed node => do
    match node.val with
    | .Call _ callee _ _ =>
        if resultUsed then
          if containsProcId ctx.writerIds callee &&
              ordinaryOutputCount ctx.model callee > 1 &&
              !tupleLocations.contains callee.source then
            modify (· ++ [diagnosticFromSource callee.source
              s!"calls to global-writing procedure '{callee.text}' with more than one ordinary output are not yet supported"
              MessageKind.userError])
        else if containsProcId ctx.dependentIds callee && hasExplicitInout ctx.model callee then
          modify (· ++ [diagnosticFromSource callee.source
            s!"bare calls to global-dependent procedure '{callee.text}' with explicit inout outputs are not yet supported"
            MessageKind.userError])
    | _ => pure ()
    return node) false expr |>.run []).2

/-- Expressions with a pre/post reading; only these may contain
    `old(<global>)`. Guards belong here: they lower into postconditions. -/
private def postconditionExpressions (proc : Procedure) : List StmtExprMd :=
  (match proc.body with
    | .Opaque postconditions _ modifies =>
      postconditions.map (·.condition) ++ modifies.flatMap (·.guard.toList)
    | .Abstract postconditions => postconditions.map (·.condition)
    | .Transparent _ | .External => []) ++
  proc.throwsOn.flatMap fun blk =>
    blk.guard :: blk.postconditions.map (·.condition)

/-- Contract expressions with no pre/post reading. -/
private def contractExpressions (proc : Procedure) : List StmtExprMd :=
  proc.preconditions.map (·.condition) ++ proc.decreases.toList ++
    proc.invokeOn.toList ++ proc.axioms ++
    proc.throwsOn.flatMap (·.modifies) ++
    match proc.body with
    | .Opaque _ _ modifies => modifies.flatMap (·.targets)
    | .Abstract _ | .Transparent _ | .External => []

private def bodyExpressions (proc : Procedure) : List StmtExprMd :=
  proc.body.implementation.toList

/-- Reject globals under `old(...)`; `allowDirectReads` permits plain variable
    reads, while calls and writes are always blocked. -/
private def oldGlobalErrorsInExpr (model : SemanticModel)
    (dependentIds : Std.HashSet Nat) (allowDirectReads : Bool)
    (expr : StmtExprMd) : List Message :=
  let effectMessage :=
    "calls to global-dependent procedures and global writes are not yet supported inside `old(...)`"
  let blockedMessage (node : StmtExprMd) : Option String :=
    match node.val with
    | .Var _ =>
      if !allowDirectReads && isGlobalRef model node then
        some "file-scope globals inside `old(...)` are only supported in postconditions and guards"
      else none
    | .Call _ callee _ _ =>
      if containsProcId dependentIds callee then some effectMessage else none
    | .Assign targets _ =>
      if targets.any (isGlobalTarget model) then some effectMessage else none
    | .IncrDecr _ _ target | .CompoundAssign _ target _ =>
      if isGlobalTarget model target then some effectMessage else none
    | _ => none
  let firstBlocked (operand : StmtExprMd) : Option (FileRange × String) :=
    (foldStmtExprM (m := StateM (Option (FileRange × String))) (fun node => do
      if (← get).isNone then
        if let some message := blockedMessage node then
          set (some (node.source, message))) operand |>.run none).2
  let visit (node : StmtExprMd) : StateM (List Message) (Option StmtExprMd) := do
    if let .Old operand _ := node.val then
      if let some (source, message) := firstBlocked operand then
        modify (· ++ [diagnosticFromSource source message MessageKind.userError])
      return some node
    return none
  (mapStmtExprPrePostM (m := StateM (List Message)) visit pure expr |>.run []).2

/-- Reject call shapes that cannot preserve global state and source evaluation
    order during parameterization. -/
private def validateUnsupportedGlobalCalls (model : SemanticModel)
    (program : LaurelProgram) (analysis : InitialEffectAnalysis) : List Message :=
  -- The heap is a file-scope global too — `HeapParameterization` declares it and
  -- `GlobalParameterization` threads it like any other — so a heap writer is a global
  -- writer here, although `$heap` is not yet among the program's fields.
  let writerIds := (globalWriterIds program analysis).union model.heapWriters
  let dependentIds := writerIds.union (globalReaderIds program analysis)
  let ctx : GlobalCallValidationContext := { model, writerIds, dependentIds }
  let errorsIn (restricted checkUsedResults allowOldDirectReads : Bool)
      (expr : StmtExprMd) :=
    let oldErrors := oldGlobalErrorsInExpr model dependentIds allowOldDirectReads expr
    if !oldErrors.isEmpty then oldErrors
    else globalCallErrors ctx restricted expr ++
      if checkUsedResults then resultUseGlobalCallErrors ctx expr else []
  analysis.allProcs.flatMap fun proc =>
    (postconditionExpressions proc).flatMap
        (errorsIn (restricted := true) (checkUsedResults := false)
          (allowOldDirectReads := true)) ++
      (contractExpressions proc).flatMap
        (errorsIn (restricted := true) (checkUsedResults := false)
          (allowOldDirectReads := false)) ++
      (bodyExpressions proc).flatMap
        (errorsIn (restricted := false) (checkUsedResults := true)
          (allowOldDirectReads := false))


/-- Without an implementation there is no source statement from which to infer
    whether a postcondition's global denotes a write. Reject that ambiguous
    post-state contract instead of silently lowering it as an input-only read. -/
private def validateBodilessGlobalPostconditions (model : SemanticModel)
    (program : LaurelProgram) (analysis : InitialEffectAnalysis) : List Message :=
  let dependentIds := globalDependentIds program analysis
  let usesGlobal (expr : StmtExprMd) : Bool :=
    anyStmtExpr (fun node => match node.val with
      | .Var _ => isGlobalRef model node
      | .Call _ callee _ _ =>
          containsProcId dependentIds callee
      | _ => false) expr
  let isOutputRef (proc : Procedure) (expr : StmtExprMd) : Bool :=
    match expr.val with
    | .Var (.Local name) => proc.outputs.any (·.name.uniqueId == name.uniqueId)
    | _ => false
  let containsOutputRef (proc : Procedure) (expr : StmtExprMd) : Bool :=
    anyStmtExpr (fun node => isOutputRef proc node) expr
  let definesOutputFromGlobal (proc : Procedure) (expr : StmtExprMd) : Bool :=
    match expr.val with
    | .Call none callee [lhs, rhs] _ =>
        callee.text == Operation.Eq.procName &&
          ((isOutputRef proc lhs && usesGlobal rhs && !containsOutputRef proc rhs) ||
           (isOutputRef proc rhs && usesGlobal lhs && !containsOutputRef proc lhs))
    | _ => false
  let writerIds := program.staticFields.foldl (init := {}) fun ids field =>
    ids.union (globalEffectIdsFor analysis.globals.writers field)
  let hasWriterCall (expr : StmtExprMd) : Bool :=
    anyStmtExpr (fun node => match node.val with
      | .Call _ callee _ _ =>
          containsProcId writerIds callee
      | _ => false) expr
  analysis.allProcs.filterMap fun proc =>
    -- A spec that *declares* its global effects supplies the evidence this check
    -- exists for, so its postconditions may refer to globals: the declaration says
    -- which are written, and `GlobalParameterization` threads them accordingly.
    let declaresEffects := !(proc.readsGlobals.isEmpty && proc.writesGlobals.isEmpty)
    let postconditions := match proc.body with
      | .Opaque posts none _ => if declaresEffects then [] else posts
      | .Abstract posts => posts
      | .Opaque _ (some _) _ | .Transparent _ | .External => []
    postconditions.find? (fun post =>
      usesGlobal post.condition && !definesOutputFromGlobal proc post.condition &&
        !hasWriterCall post.condition) |>.map fun post =>
      diagnosticFromSource post.condition.source
        s!"global references in postconditions of procedure '{proc.name.text}' without an implementation are not yet supported: declare the effect with 'reads'/'writes'"
        MessageKind.userError

/-- Reject a declared global effect that cannot be honoured: a name that is not a
    file-scope global, or a declaration on a procedure that *has* an
    implementation (where the effects are inferred from its statements, so a
    declaration is either redundant or a lie). -/
private def validateDeclaredGlobalEffects (program : LaurelProgram)
    (analysis : InitialEffectAnalysis) : List Message :=
  let globalIds : Std.HashSet Nat :=
    program.staticFields.foldl (init := {}) fun ids f =>
      match f.name.uniqueId with | some id => ids.insert id | none => ids
  let hasImplementation (proc : Procedure) : Bool :=
    match proc.body with
    | .Opaque _ (some _) _ | .Transparent _ => true
    | _ => false
  analysis.allProcs.flatMap fun proc =>
    let declared := proc.readsGlobals ++ proc.writesGlobals
    if declared.isEmpty then [] else
    -- `Option.any` is `false` on `none`, so this keeps only names that resolved to a
    -- non-global definition; an unresolved name is already reported by `resolveRef`.
    let notGlobal := declared.filter fun n => n.uniqueId.any fun id => !globalIds.contains id
    (notGlobal.map fun n =>
      diagnosticFromSource n.source
        s!"'{n.text}' is not a file-scope global, so it cannot appear in a 'reads'/'writes' clause"
        MessageKind.userError) ++
    (if hasImplementation proc then
      [diagnosticFromSource proc.name.source
        s!"procedure '{proc.name.text}' has an implementation, so its global effects are inferred from its body: remove the 'reads'/'writes' clause"
        MessageKind.userError]
     else [])

private def firstInitializerEffectSource (model : SemanticModel)
    (expr : StmtExprMd) : Option FileRange :=
  let isEffect (node : StmtExprMd) : Bool :=
    match node.val with
    | .Assign _ _ | .IncrDecr _ _ _ | .CompoundAssign _ _ _
    | .Var (.Declare _) => true
    -- `new` lowers to an allocation that reads and increments `$heap`, and a
    -- file-scope initializer has no heap in scope. A composite-valued global is still declarable
    -- as `var c: C := <??>`. `..`, not `_`: `typeArgs` is a defaulted field, so `.New _` means
    -- `.New _ []` and would match `new C` alone, letting `new Box<int>` through.
    | .New .. => true
    | .Call _ callee _ _ =>
        containsProcId model.heapReaders callee || containsProcId model.heapWriters callee
    -- A field read is a heap read; every constructor `HeapAnalysis` flags as a heap effect needs an
    -- arm here.
    | .Var (.Field ..) | .Var (.ArrayElement ..) | .NewArray .. | .ArrayLength _ => true
    | .Quantifier _ param _ _ => isObjectType model.objectTypes param.type.val
    | _ => false
  (foldStmtExprM (m := StateM (Option FileRange)) (fun node => do
    if (← get).isNone && isEffect node then
      set (some node.source)) expr |>.run none).2

private def validateGlobalInitializers (model : SemanticModel)
    (program : LaurelProgram) (analysis : InitialEffectAnalysis) : List Message :=
  let dependentIds := globalDependentIds program analysis
  program.staticFields.flatMap fun field =>
    match field.initializer with
    | none => [diagnosticFromSource field.name.source
        s!"file-scope global '{field.name.text}' must declare an initializer: 'var {field.name.text}: <type> := <value>'"
        MessageKind.userError]
    | some initializer =>
      (match firstGlobalUseSource model dependentIds initializer with
        | some source => [diagnosticFromSource source
            s!"the initializer of file-scope global '{field.name.text}' cannot depend on file-scope globals"
            MessageKind.userError]
        | none => []) ++
      (match firstInitializerEffectSource model initializer with
        | some source => [diagnosticFromSource source
            s!"the initializer of file-scope global '{field.name.text}' must be effect-free (no assignments or declarations, no allocation with 'new', no field reads, and no calls to heap-reading or heap-writing procedures)"
            MessageKind.userError]
        | none => [])

private def entryUsedGlobals (program : LaurelProgram) (analysis : InitialEffectAnalysis)
    (proc : Procedure) : List Field :=
  program.staticFields.filter fun field =>
    containsProcId (globalEffectIdsFor analysis.globals.readers field) proc.name ||
    containsProcId (globalEffectIdsFor analysis.globals.writers field) proc.name

/-- All contract expressions; `postconditionExpressions` and
    `contractExpressions` must partition the full contract surface. -/
private def entryContractExpressions (proc : Procedure) : List StmtExprMd :=
  postconditionExpressions proc ++ contractExpressions proc

/-- An entry procedure may not carry `requires`/`ensures`, and if it touches the heap it
    must declare `modifies *`.

    Its globals are body locals (`GlobalParameterization`), which a contract cannot see.
    The `modifies` rule keeps `ModifiesClauses` free of any entry special case: that pass
    drops a wildcard group, so requiring the wildcard is what stops it building a frame
    over `old($heap)`/`$heap`. Requiring it is necessary because a procedure with no
    `modifies` still carries the always-present unguarded group, whose targets are empty
    rather than a wildcard, and that group yields the default "nothing changes" frame.

    Covers the complement of `validateEntryContractGlobalUse` below, which reports a
    contract that *names* a global, so each clause yields one diagnostic. -/
private def validateEntryProcedureContracts (model : SemanticModel)
    (program : LaurelProgram) (analysis : InitialEffectAnalysis) : List Message :=
  let dependentIds := globalDependentIds program analysis
  let instanceProcs := program.types.flatMap fun
    | .Composite ct => ct.instanceProcedures
    | _ => []
  -- A condition that *names* a global is reported by `validateEntryContractGlobalUse`
  -- below; reporting it here too would put two diagnostics on one clause. This rule
  -- covers the complement -- a contract that mentions no global -- which that check
  -- deliberately allows and which is still not expressible on an entry procedure.
  let namesGlobal (c : Condition) : Bool :=
    (firstGlobalUseSource model dependentIds c.condition).isSome
  (program.staticProcedures ++ instanceProcs).flatMap fun proc =>
    if !proc.isInterpretEntry then [] else
    let modifiesGroups := match proc.body with
      | .Opaque _ _ groups => groups
      | _ => []
    let postconditions := match proc.body with
      | .Opaque postconds _ _ => postconds
      | .Abstract postconds => postconds
      | _ => []
    let contractErrors :=
      (proc.preconditions.filter (!namesGlobal ·) |>.map fun c =>
        diagnosticFromSource c.condition.source
          s!"entry procedure '{proc.name.text}' cannot have a 'requires' clause: an entry \
             procedure initializes its globals as locals inside its body, which a contract \
             cannot see"
          MessageKind.userError) ++
      (postconditions.filter (!namesGlobal ·) |>.map fun c =>
        diagnosticFromSource c.condition.source
          s!"entry procedure '{proc.name.text}' cannot have an 'ensures' clause: an entry \
             procedure initializes its globals as locals inside its body, which a contract \
             cannot see"
          MessageKind.userError)
    let nonWildcardErrors := modifiesGroups.flatMap fun g =>
      if g.targets.isEmpty || hasModifiesWildcard g.targets then [] else
      g.targets.map fun t =>
        diagnosticFromSource t.source
          s!"entry procedure '{proc.name.text}' may only declare 'modifies *': a narrower \
             frame is stated in terms of the heap, which an entry procedure holds as a \
             body local rather than a parameter"
          MessageKind.userError
    let writesHeap := proc.name.uniqueId.any model.heapWriters.contains
    let declaresWildcard := modifiesGroups.any fun g => hasModifiesWildcard g.targets
    -- A narrow frame already draws a `nonWildcardErrors` diagnostic per target, and it
    -- is not a wildcard, so firing here too would report one mistake twice. A procedure
    -- with no `modifies` at all still reaches this: its always-present unguarded group
    -- has empty targets, which `nonWildcardErrors` skips.
    let missingWildcardErrors :=
      if writesHeap && !declaresWildcard && nonWildcardErrors.isEmpty then
        [diagnosticFromSource proc.name.source
          s!"entry procedure '{proc.name.text}' uses the heap, so it must declare \
             'modifies *': its heap is a body local, so no narrower frame can be stated \
             about it"
          MessageKind.userError]
      else []
    contractErrors ++ nonWildcardErrors ++ missingWildcardErrors

private def validateEntryContractGlobalUse (model : SemanticModel)
    (program : LaurelProgram) (analysis : InitialEffectAnalysis) : List Message :=
  let dependentIds := globalDependentIds program analysis
  analysis.allProcs.flatMap fun proc =>
    if !proc.isInterpretEntry then [] else
    (entryContractExpressions proc).filterMap fun expr => do
      let source ← firstGlobalUseSource model dependentIds expr
      some (diagnosticFromSource source
        s!"the contract of entry procedure '{proc.name.text}' cannot use file-scope globals: an entry procedure initializes its globals as locals inside its body, which contracts cannot see"
        MessageKind.userError)

private def validateCallsToEntryProcedures (analysis : InitialEffectAnalysis) : List Message :=
  let entryIds : Std.HashSet Nat :=
    analysis.allProcs.foldl (init := {}) fun ids proc =>
      if proc.isInterpretEntry then
        match proc.name.uniqueId with
        | some id => ids.insert id
        | none => ids
      else ids
  if entryIds.isEmpty then [] else
  let errorsIn (expr : StmtExprMd) : List Message :=
    collectStmtExprList (fun node => match node.val with
      | .Call _ callee _ _ =>
        if containsProcId entryIds callee then
          [diagnosticFromSource node.source
            s!"entry procedure '{callee.text}' cannot be called"
            MessageKind.userError]
        else []
      | _ => []) expr
  analysis.allProcs.flatMap fun proc =>
    (entryContractExpressions proc ++ bodyExpressions proc).flatMap errorsIn

private partial def typeCarriesConstraint (constrained : Std.HashSet String)
    (datatypes : Std.HashMap String DatatypeDefinition)
    (aliases : Std.HashMap String TypeAlias) (seen : List String) (ty : HighTypeMd) : Bool :=
  match ty.val with
  | .UserDefined name =>
    if constrained.contains name.text then true else
    match aliases.get? name.text with
    | some alias =>
      !seen.contains name.text && alias.typeArgs.isEmpty &&
        typeCarriesConstraint constrained datatypes aliases (name.text :: seen) alias.target
    | none => false
  | .Applied base args =>
    match base.val with
    | .UserDefined name =>
      match aliases.get? name.text with
      | some alias =>
        !seen.contains name.text &&
          match applyAliasArgs alias.typeArgs args alias.target with
          | some target => typeCarriesConstraint constrained datatypes aliases (name.text :: seen) target
          | none => false
      | none =>
        match datatypes.get? name.text with
        | some dt =>
          dt.constrainedArgsSupported datatypes.get? && dt.typeArgs.length == args.length &&
          let subst : Std.HashMap String HighTypeMd :=
            (dt.typeArgs.zip args).foldl (fun m (p, a) => m.insert p.text a) {}
          dt.constructors.any fun ctor =>
            ctor.args.any fun p =>
              p.type.val.mentionedNames.any (fun n => dt.typeArgs.any (·.text == n)) &&
              typeCarriesConstraint constrained datatypes aliases seen (substTypeVars subst p.type)
        | none => false
    | _ => false
  | _ => false

/-- Mirrors when `ConstrainedTypeElim` adds a constraint clause for a global that an entry
    procedure cannot satisfy: its type is a constrained type, or a datatype applied to
    arguments that carry such a constraint through a generic constructor field (a composite
    counts there, as `LowerComposite` turns each into one), looking through type aliases. A
    global whose type is a composite itself is accepted. -/
private def validateEntryConstrainedGlobalUse (program : LaurelProgram)
    (analysis : InitialEffectAnalysis) : List Message :=
  let constrainedNames : Std.HashSet String :=
    program.types.foldl (init := {}) fun names td =>
      match td with
      | .Constrained ct => names.insert ct.name.text
      | .Composite ct => names.insert ct.name.text
      | _ => names
  if constrainedNames.isEmpty then [] else
  let datatypes : Std.HashMap String DatatypeDefinition :=
    program.types.foldl (init := {}) fun m td =>
      match td with
      | .Datatype dt => m.insert dt.name.text dt
      | _ => m
  let aliases : Std.HashMap String TypeAlias :=
    program.types.foldl (init := {}) fun m td =>
      match td with
      | .Alias ta => m.insert ta.name.text ta
      | _ => m
  let compositeNames : Std.HashSet String :=
    program.types.foldl (init := {}) fun names td =>
      match td with
      | .Composite ct => names.insert ct.name.text
      | _ => names
  let isComposite (ty : HighTypeMd) : Bool :=
    match ty.val with
    | .UserDefined name => compositeNames.contains name.text
    | _ => false
  let isConstrained (field : Field) : Bool :=
    !isComposite field.type && typeCarriesConstraint constrainedNames datatypes aliases [] field.type
  analysis.allProcs.filterMap fun proc =>
    if !proc.isInterpretEntry then none else
    let constrained := (entryUsedGlobals program analysis proc).filter isConstrained
    constrained.head?.map fun field =>
      diagnosticFromSource proc.name.source
        s!"entry procedure '{proc.name.text}' cannot use constrained-typed global '{field.name.text}': the global's type constraint is enforced through hidden-parameter contracts, which entry procedures do not receive"
        MessageKind.userError

/-- An `invokeOn` procedure may not declare outputs: the auto-invocation axiom
    `ContractPass` generates is quantified over the procedure's inputs only, so an
    output would be unbound. Reported here so resolution stays the single source
    of user-program diagnostics. Composite instance procedures are included
    because this runs at initial resolution, before `LiftInstanceProcedures`
    moves them into the static list — the old post-lift `ContractPass` check saw
    them, so scanning static procedures only would miss an instance `invokeOn`
    procedure with an output. -/
def validateInvokeOnOutputRefs (program : LaurelProgram) : List Message :=
  let instanceProcs := program.types.flatMap fun
    | .Composite ct => ct.instanceProcedures
    | _ => []
  (program.staticProcedures ++ instanceProcs).filterMap fun proc =>
    if proc.invokeOn.isSome && !proc.outputs.isEmpty then
      some (diagnosticFromSource proc.name.source
        s!"'invokeOn' procedure '{proc.name.text}' may not have output parameters; the auto-invocation axiom is quantified over inputs only."
        MessageKind.userError)
    else none

/-- Coroutine-clause source validations. These constrain the *user's source*
    program, so `resolve` runs them only at initial resolution: heap
    parameterization synthesizes postconditions into a coroutine's `Opaque`
    body before `yieldElimPass` clears its `.Coroutine` kind, so a
    re-resolution mid-pipeline would otherwise misread those synthesized
    postconditions as an illegal `ensures`.

    * `relies` / `guarantees` are coroutine-only.
    * Coroutines carry no `ensures`: whole-coroutine facts go on `guarantees`
      (per-yield / final guarantee). A coroutine's halt postconditions live in
      its `Opaque` body, so reject a non-empty postcondition list there.
    * `oldGuarantee(...)` / `oldRelies(...)` are coroutine-only two-state forms.
      A use in a regular procedure would otherwise survive every pass
      (`YieldElim` only rewrites coroutine bodies) and surface as a `strataBug`
      at Core translation, so reject it here with a clean user error. Reported
      only for `.Regular` procedures, so legitimate uses inside a coroutine's
      clauses / body (kind `.Coroutine` at initial resolution) are exempt. -/
def validateCoroutineClauses (program : LaurelProgram) : List Message :=
  -- `oldGuarantee`/`oldRelies` markers anywhere in a regular procedure's
  -- expressions (body + specs), each pinned to its own source range.
  let oldMarkerErrors (proc : Procedure) : List Message :=
    if proc.kind != .Regular then [] else
    (foldProcedureExprsM (m := StateM (List Message)) (fun e => do
      match e.val with
      | .OldGuarantee _ => modify (· ++ [diagnosticFromSource e.source
          "'oldGuarantee' is only valid inside a coroutine body" MessageKind.userError])
      | .OldRelies _ => modify (· ++ [diagnosticFromSource e.source
          "'oldRelies' is only valid inside a coroutine body" MessageKind.userError])
      | _ => pure ()) proc |>.run []).2
  let instanceProcs := program.types.flatMap fun
    | .Composite ct => ct.instanceProcedures
    | _ => []
  (program.staticProcedures ++ instanceProcs).flatMap fun proc =>
    let reliesGuarError : List Message :=
      if proc.kind == .Regular && (!proc.relies.isEmpty || !proc.guarantees.isEmpty) then
        [diagnosticFromSource proc.name.source
          s!"`relies` / `guarantees` clauses are only allowed on coroutine declarations; \
             use 'coroutine {proc.name.text}(...)' instead of 'procedure'"
          MessageKind.userError]
      else []
    let ensuresError : List Message :=
      if proc.kind == .Coroutine then
        match proc.body with
        | .Opaque (_ :: _) _ _ =>
          [diagnosticFromSource proc.name.source
            "`ensures` is not supported on coroutines; use a `guarantees` clause instead"
            MessageKind.userError]
        | _ => []
      else []
    reliesGuarError ++ ensuresError ++ oldMarkerErrors proc

/-- Output count of a procedure as a call site sees it: its declared outputs. A procedure
    is "multi-output" when this is ≥ 2, and must then be called from a transparent body or
    a contract by assigning one target per output.

    Written globals, the heap among them, are not counted. `GlobalParameterization`
    threads each as an inout and adds its receiver to the call site itself, so a source
    program never binds one. -/
private def effectiveOutputCount (proc : Procedure) : Except String Nat := do
  let _ ← Identifier.getUniqueId proc.name
  pure proc.outputs.length

/-- Every callee referenced by a static `Call`/instance `Call` anywhere in `e`,
    in pre-order, paired with the source range of the whole call node (so a
    diagnostic points at the call site). Both call forms carry the callee's
    resolved `uniqueId` (an instance `Call`'s is stamped from the container-scoped
    lookup — see `Synth.instanceCall`), which `validateMultiOutputCallContexts`
    uses to resolve the callee to its correctly-scoped procedure. -/
private def calleesOf (e : StmtExprMd) : List (Identifier × FileRange) :=
  collectStmtExprList (fun n => match n.val with
    | .Call _ callee _ _ => [(callee, n.source)]
    | _ => []) e

/-- A procedure's transparent body, whose whole implementation is transparent — the
    `TransparencyPass` derives a pure `$asFunction` copy of it. An `.Opaque` body's
    implementation is deliberately excluded: it is ordinary imperative code, verified
    as a procedure. -/
private def transparentBodyExprs (proc : Procedure) : List StmtExprMd :=
  match proc.body with
  | .Transparent b => [b]
  | _ => []

/-- A procedure's contract expressions: preconditions, postconditions, the `decreases`
    measure, and the `invokeOn` trigger. The `ContractPass` translates pre/postconditions
    into `$pre`/`$post` helpers, and calls inside them are redirected to pure
    `$asFunction` twins.

    An `.Abstract` body has no implementation, only postconditions — those are contracts
    and are included. `.External` has neither, so nothing is collected. -/
private def contractExprs (proc : Procedure) : List StmtExprMd :=
  let postconditions := match proc.body with
    | .Opaque posts _impl _mods => posts.map (·.condition)
    | .Abstract posts => posts.map (·.condition)
    | .Transparent _ | .External => []
  procedureSpecificationExprs proc ++ postconditions

private def destructuredCallSources (outputCount : Identifier → Option Nat)
    (e : StmtExprMd) : Std.HashSet FileRange :=
  Std.HashSet.ofList (collectStmtExprList (fun n => match n.val with
    | .Assign targets value =>
      let callee? := match value.val with
        | .Call _ callee _ _ => some callee
        | _ => none
      match callee? with
      | some callee =>
        if targets.length ≥ 2 && outputCount callee == some targets.length then
          [value.source]
        else []
      | none => []
    | _ => []) e)

/-- Reject calling a multi-output procedure from a transparent procedure or a
    contract, unless the call fills one assignment target per output — the one form
    `PackageFunctionOutputs` can rewrite. A multi-output procedure is one declaring
    ≥ 2 outputs (see `effectiveOutputCount`).

    Only calls in a transparent body or a contract expression are flagged (see
    `transparentBodyExprs` and `contractExprs`); calls from ordinary opaque
    implementations are fine. Composite instance procedures are included because this runs at
    initial resolution, before `LiftInstanceProcedures` moves them into the
    static list.

    Callees are resolved through the `SemanticModel`'s `refToDef` map by their
    `uniqueId`, so `self#foo()` resolves to the `foo` of the receiver's
    composite — not whichever same-named `foo` a text keying happened to pick, so
    the check is composite-scope correct: no false positive from another
    composite's multi-output `foo`, and no false negative from another
    composite's single-output `foo`. -/
private def validateMultiOutputCallContexts (model : SemanticModel)
    (program : LaurelProgram) : List Message :=
  let instanceProcs := program.types.flatMap fun
    | .Composite ct => ct.instanceProcedures
    | _ => []
  let allProcs := program.staticProcedures ++ instanceProcs
  -- Must agree with `PackageFunctionOutputs.outputsToPackage`: a call is admitted only
  -- when that pass will actually declare a datatype for the callee's twin.
  let packagedOutputCount (callee : Identifier) : Option Nat :=
    match model.get? callee with
    | some (.staticProcedure callee')
    | some (.instanceProcedure _ callee') =>
      (effectiveOutputCount callee').toOption
    | _ => none
  let contexts := allProcs.flatMap fun proc =>
    transparentBodyExprs proc ++ contractExprs proc
  contexts.flatMap fun e =>
      let destructured := destructuredCallSources packagedOutputCount e
      (calleesOf e).filterMap fun (callee, callSource) =>
        -- Resolve the callee to its scoped procedure via `refToDef` (keyed by
        -- the `uniqueId` the resolved call site carries), not by name text.
        match model.get? callee with
        | some (.staticProcedure callee')
        | some (.instanceProcedure _ callee') =>
          match effectiveOutputCount callee' with
          | .error e => some (Message.fromString
              s!"Internal error: effectiveOutputCount: {e}" .strataBug)
          | .ok count =>
            if count ≥ 2 && !destructured.contains callSource then
              some (diagnosticFromSource callSource
                s!"calling multi-output procedure '{callee.text}' is not supported from a transparent procedure or contract: such a call must assign one target per output"
                MessageKind.userError)
            else none
        | _ => none


/-- Enforce the post-resolution invariant that every variable declaration
    carries a type annotation (see the Var-Declare and Decl-Synth rules:
    resolution fills in `some T` for every `Declare` it sees — synthesized
    from the initializer, or `Unknown` plus a user diagnostic for a bare
    `var x` — so no `none` annotation survives). A surviving `none` is a
    Strata bug, not a user error: downstream passes match on
    `Declare ⟨_, some ty⟩` (e.g. `ConstrainedTypeElim.elimNode`) and would
    silently skip an unannotated declaration. Runs on every resolution, so
    the pipeline's re-resolves after each lowering pass also catch a pass
    that constructs an unannotated declaration. -/
def validateFullyAnnotated (program : LaurelProgram) : List Message :=
  let instanceProcs := program.types.flatMap fun
    | .Composite ct => ct.instanceProcedures
    | _ => []
  -- `mapProcedureM` enumerates every expression tree in a procedure
  -- (preconditions, decreases, body, invokeOn, axioms).
  let procDiags (proc : Procedure) : List Message :=
    (mapProcedureM (m := StateM (List Message))
      (fun e => do modify (· ++ collectStmtExprList unannotatedDeclares e); pure e)
      proc |>.run []).2
  let typeDiags := program.types.flatMap fun
    | .Constrained ct =>
      collectStmtExprList unannotatedDeclares ct.constraint
        ++ collectStmtExprList unannotatedDeclares ct.witness
    | _ => []
  let constantDiags := program.constants.flatMap fun c =>
    c.initializer.toList.flatMap (collectStmtExprList unannotatedDeclares)
  let staticFieldDiags := program.staticFields.flatMap fun f =>
    f.initializer.toList.flatMap (collectStmtExprList unannotatedDeclares)
  (program.staticFunctions ++ program.staticProcedures ++ instanceProcs).flatMap procDiags
    ++ typeDiags ++ constantDiags ++ staticFieldDiags

/-- The parts of `ty` that survive its unfolding. Of a generic alias's arguments, only those at
    the positions `kept` marks for it do, and none if their number is wrong, which is reported
    separately. -/
private def keptParts (model : SemanticModel) (kept : Std.HashMap Nat (List Bool)) :
    HighType → List HighTypeMd
  | .Applied b args =>
    match (highBaseName? b.val).bind model.get? with
    | some (.typeAlias ta) => match ta.name.uniqueId.bind kept.get? with
      | some ks =>
        if args.length != ks.length then []
        else (args.zip ks).filterMap fun (a, k) => if k then some a else none
      | none => args
    | _ => args
  | .TMap k v => [k, v]
  | .TSet e => [e]
  | .TArray e => [e]
  | .Intersection ts => ts
  | _ => []

/-- Whether the type parameter `p` survives the unfolding of `ty`. -/
private partial def survives (model : SemanticModel) (kept : Std.HashMap Nat (List Bool))
    (p : Identifier) : HighType → Bool
  | .TVar n => n.text == p.text
  | ty => (keptParts model kept ty).any (survives model kept p ·.val)

/-- For each generic alias, which of its parameters survive its unfolding. The greatest fixpoint,
    so an alias whose unfolding reaches itself keeps them, as `TypeAliasElim` leaves such a use
    as written. -/
private def keptParams (model : SemanticModel) (aliases : List TypeAlias) :
    Std.HashMap Nat (List Bool) :=
  let step kept := aliases.foldl (init := kept) fun m ta => match ta.name.uniqueId with
    | some id => m.insert id (ta.typeArgs.map (survives model kept · ta.target.val))
    | none => m
  -- Each round that changes anything drops a parameter.
  (aliases.flatMap (·.typeArgs)).foldl (init := step {}) fun kept _ => step kept

/-- Whether unfolding the types `todo` reaches the declaration with id `self`. `seen` holds the
    aliases and constrained types already unfolded. -/
private partial def reachesType (model : SemanticModel) (kept : Std.HashMap Nat (List Bool))
    (self : Nat) (todo : List HighType) (seen : Std.HashSet Nat) : Bool :=
  match todo with
  | [] => false
  | ty :: rest =>
    let rest := (keptParts model kept ty).map (·.val) ++ rest
    let unfolded := (highBaseName? ty).bind model.get? |>.bind fun
      | .typeAlias ta => some (ta.name.uniqueId, ta.target)
      | .constrainedType ct => some (ct.name.uniqueId, ct.base)
      | _ => none
    match unfolded with
    | some (some id, target) =>
      id == self || if seen.contains id then reachesType model kept self rest seen
        else reachesType model kept self (target.val :: rest) (seen.insert id)
    | _ => reachesType model kept self rest seen

/-- An alias stands for its target and a constrained type for its base, which `TypeAliasElim`
    and `ConstrainedTypeElim` substitute for every use. One whose unfolding reaches itself never
    finishes unfolding. References are followed through the model, so a type parameter spelled
    like a type is not taken for it. -/
private def validateTypeCycles (model : SemanticModel) (types : List TypeDefinition) :
    List Message :=
  let kept := keptParams model (types.filterMap fun | .Alias ta => some ta | _ => none)
  types.filterMap fun td => do
    let (name, target) ← match td with
      | .Alias ta => some (ta.name, ta.target)
      | .Constrained ct => some (ct.name, ct.base)
      | _ => none
    let id ← name.uniqueId
    guard (reachesType model kept id [target.val] {})
    return diagnosticFromSource name.source
      s!"type '{name.text}' is defined in terms of itself" MessageKind.userError

/-- A global-writing `invokeOn` needs an unbound hidden output unless its trigger
    already invokes a writer, which source validation rejects separately. -/
private def validateInvokeOnGlobalWrites (program : LaurelProgram)
    (analysis : InitialEffectAnalysis) : List Message :=
  let writerIds := globalWriterIds program analysis
  let invokeOnCallsWriter (proc : Procedure) : Bool := proc.invokeOn.any fun trigger =>
    anyStmtExpr (fun node => match node.val with
      | .Call _ callee _ _ => containsProcId writerIds callee
      | _ => false) trigger
  analysis.allProcs.filterMap fun proc =>
    if proc.invokeOn.isNone || !proc.outputs.isEmpty || invokeOnCallsWriter proc then none
    else if containsProcId writerIds proc.name then
      some (diagnosticFromSource proc.name.source
        s!"global-writing 'invokeOn' procedure '{proc.name.text}' is not yet supported because its generated axiom cannot bind the hidden global output state"
        MessageKind.userError)
    else none

/-- Structural type match where a type VARIABLE on EITHER side matches ANY type (otherwise
    `highEq`). This is the parameter relation for deciding OVERRIDE vs OVERLOAD, and it is a
    deliberate SOUND OVER-APPROXIMATION of "same type under the inheritance substitution":
    a genuine override's parameter type is the base's with the base type params substituted
    (`IntBox extends Box<int>` ⇒ `Box<T>.put(x:T)` becomes `put(x:int)`; `SBox<U> extends
    Box<U>` ⇒ `put(x:U)`), and substitution only changes positions where the base held a
    type var — so treating type vars as wildcards NEVER rejects a genuine override, while
    two unrelated CONCRETE types (`BB` vs `AA`, or `Pair<int,int>` vs `Pair<int,bool>`) still
    fail to match. Wildcards only ever ADD matches, so this stays within the old name-only
    membership (which was sound): `genuine-overrides ⊆ this ⊆ same-name`, hence it can no
    more false-ACCEPT than name-only did, and it never drops a real override. A would-be
    overload it matches, such as `get(d: int)` for `Box<T>.get(d: T)` in a `Sub<T> extends Box<T>`,
    is typed as an override (OVERRIDE-TYPES) and rejected. -/
def typeMatchesModuloTVars (a b : HighTypeMd) : Bool :=
  match _a: a.val, _b: b.val with
  | .TVar _, _ => true
  | _, .TVar _ => true
  | .Applied ba aargs, .Applied bb bargs =>
      typeMatchesModuloTVars ba bb && aargs.length == bargs.length &&
        (aargs.attach.zip bargs |>.all (fun (x, y) => typeMatchesModuloTVars x.1 y))
  | .TSet ea, .TSet eb => typeMatchesModuloTVars ea eb
  | .TArray ea, .TArray eb => typeMatchesModuloTVars ea eb
  | .TMap ka va, .TMap kb vb => typeMatchesModuloTVars ka kb && typeMatchesModuloTVars va vb
  -- `.Intersection` has no surface grammar production (it is only synthesized internally, e.g.
  -- Resolution's multi-bound types), so no method parameter is ever intersection-typed and this
  -- arm is unexercised by any corpus case; kept structural for parity with the other arms.
  | .Intersection ta, .Intersection tb =>
      ta.length == tb.length &&
        (ta.attach.zip tb |>.all (fun (x, y) => typeMatchesModuloTVars x.1 y))
  | _, _ => highEq a b
  termination_by (SizeOf.sizeOf a)
  decreasing_by
    all_goals (cases a; cases b; try term_by_mem)
    . cases x; term_by_mem
    . cases x; term_by_mem

/-- Whether `baseM` and `ovM` share a non-`self` INPUT signature. Both must have a RECEIVER
    (a first input, `inputs[0]`, each declarer's own composite) to be a dispatch-family member:
    a receiver-less instance method can never be virtually dispatched (there is no value to
    `self is O` tag-test), so if either side has no first input this returns `false` — which
    also avoids the silent `[].drop 1 = []` truncation that would otherwise conflate two
    receiver-less same-named methods into a family and crash dispatcher generation. Given
    receivers, the rest of the inputs are compared by `typeMatchesModuloTVars`.

    This is only the SIGNATURE half of override detection — `isOverrideOf` adds the name
    check — and is what distinguishes a genuine OVERRIDE from a Java OVERLOAD (a same-named
    method with a different parameter list): a real override — concrete (`Box<int>`), type-param
    RENAMED (`SBox<U>`), or verbatim — matches and stays in the dispatch family (where the
    RENAMED-TYPE-PARAMS guard can still reject the shapes the dispatcher cannot lower), while
    an overload with an unrelated concrete parameter type (`val(b:BB)` vs `val(a:AA)`) does
    NOT match and is never conflated into a virtual family. Symmetric (`typeMatchesModuloTVars`
    is), so callers may pass the two methods in either order. (Outputs are NOT part of this
    membership signature — Java, like Laurel here, does not use the return type in the overload
    signature. OVERRIDE-TYPES types them, and `validateDispatchFamilies`' OUTPUT-SIGNATURE guard
    also requires each to match the base's up to type variables or be a subtype of it
    (`outputSignatureCompatible`).) -/
def sameNonSelfSignature (baseM ovM : Procedure) : Bool :=
  match baseM.inputs, ovM.inputs with
  | _ :: bt, _ :: ot =>
      let bts := bt.map (·.type)
      let ots := ot.map (·.type)
      bts.length == ots.length && (bts.zip ots).all (fun (a, b) => typeMatchesModuloTVars a b)
  | _, _ => false

/-- The dispatch-family membership atom: `ovM` overrides `baseM` iff same name and same
    non-`self` input signature (`sameNonSelfSignature`). All family-membership checks use this
    predicate (via `virtualDispatchFamilies`), and so does OVERRIDE-TYPES, keeping the dispatcher,
    the Liskov checker and the type checker in sync. Symmetric in its arguments. -/
def isOverrideOf (baseM ovM : Procedure) : Bool :=
  ovM.name.text == baseM.name.text && sameNonSelfSignature baseM ovM

/-- `ct`'s ancestors as `ct<P…>` sees them (`substitutedAncestors`): `Mid<T>` and `Box<int>` for
    `Sub<T> extends Mid<T>, Box<int>`. -/
def TypeLattice.ancestorViews (ctx : TypeLattice) (ct : CompositeType) : List HighTypeMd :=
  ctx.substitutedAncestors ct.name.text (ct.typeArgs.map fun p => ⟨.TVar p, p.source⟩)

/-- What a call through `baseM`, declared by `bt`, gives an override of it in `ct`: `baseM`'s own
    type parameters, renamed apart from `ct`'s, and its parameter and output types, with `bt`'s type
    parameters at `ct`'s view of `bt`, `inst`. -/
private def overrideCallTypes (ct bt : CompositeType) (inst : HighTypeMd) (baseM : Procedure) :
    List Identifier × List HighTypeMd × List HighTypeMd :=
  let own := baseM.typeArgs.map fun n =>
    if ct.typeArgs.any (·.text == n.text) then
      { n with text := s!"{bt.name.text}.{baseM.name.text}.{n.text}" }
    else n
  let args := match inst.val with | .Applied _ as => as | _ => []
  let ofBase := (bt.typeArgs.zip args).foldl (init := ({} : Std.HashMap String HighTypeMd))
    fun m (q, a) => m.insert q.text a
  let σ := (baseM.typeArgs.zip own).foldl (init := ofBase) fun m (n, n') =>
    m.insert n.text ⟨.TVar n', n'.source⟩
  (own, (baseM.inputs.drop 1).map (substTypeVars σ ·.type),
    baseM.outputs.map (substTypeVars σ ·.type))

/-- `self`'s type in a call of an override in `ct`: `ct` at its own type parameters. -/
private def overriderSelf (ct : CompositeType) (src : FileRange) : HighTypeMd :=
  allocatedType ct.name (ct.typeArgs.map fun p => ⟨.TVar p, src⟩) src

/-- OVERRIDE-TYPES for one call of `ct`'s override `ovM` through a base method: types
    `self#m(ins…)`, assigned to `outs`, with `self` a `ct<P…>`, as a call written in `ct` is typed,
    with `ct`'s type parameters `P…` and the base's own, `own`, fixed. Returns the first error the
    call reports. -/
private def overrideCallError (ct : CompositeType) (ovM : Procedure) (own : List Identifier)
    (ins outs : List HighTypeMd) : ResolveM (Option String) := do
  let saved := (← get).errors
  modify fun s => { s with errors := #[] }
  let src := ovM.name.source
  withScope do
    let _ ← scopeTypeParams (ct.typeArgs ++ own)
    let declare := fun (n : String) (ty : HighTypeMd) =>
      defineNameCheckDup { text := n, source := src } (.var { text := n, source := src } ty)
    let self ← declare "$self" (overriderSelf ct src)
    let insV ← ins.zipIdx.mapM fun (t, i) => declare s!"$in{i}" t
    let outsV ← outs.zipIdx.mapM fun (t, i) => declare s!"$out{i}" t
    let var := fun (x : Identifier) => (⟨.Var (.Local x), src⟩ : StmtExprMd)
    let callee : Identifier := { text := ovM.name.text, source := src }
    let call : StmtExprMd := ⟨.Call (some (var self)) callee (insV.map var) [], src⟩
    discard <| Check.statement (if outsV.isEmpty then call
      else ⟨.Assign (outsV.map fun o => ⟨.Local o, src⟩) call, src⟩)
  let errs := (← get).errors
  modify fun s => { s with errors := saved }
  return (errs.find? (·.kind != .warning)).map (·.message)

/-- A cost guard: the call `overrideCallError` types is well-typed where `ovM` has no type
    parameters of its own, takes `self` at `ct<P…>` and parameter types `ins`, and has output types
    `outs`, an output up to a composite extending the base's (`widens`). -/
private def typesTrivially (ct : CompositeType) (ovM : Procedure) (ins outs : List HighTypeMd)
    (widens : Nat → HighTypeMd → Bool) : Bool :=
  ovM.typeArgs.isEmpty && ovM.outputs.length == outs.length &&
    (match ovM.inputs with
     | s :: ps => highEq s.type (overriderSelf ct s.type.source) && ps.length == ins.length &&
         (ps.zip ins).all fun (p, t) => highEq p.type t
     | [] => false) &&
    (ovM.outputs.zipIdx.zip outs).all fun ((o, j), t) => highEq o.type t || widens j t

/-- OVERRIDE-TYPES (`overrideCallError`) for every override, against every ancestor declaring the
    method it overrides (`isOverrideOf`), through each view of it. An override is typed once per
    distinct parameter and output types (`overrideCallTypes`), which keeps a deep hierarchy of
    overrides from typing the same call once per ancestor, and reported once. -/
private def validateOverrideTypes (types : List TypeDefinition) : ResolveM (Array Message) := do
  -- An inheritance cycle, which resolution reports, gives its composites a view per unfolding.
  if (← get).inheritanceCycle then return #[]
  modify fun s => { s with inferHint := false }
  let comps := types.filterMap fun | .Composite ct => some ct | _ => none
  let byName : Std.HashMap String CompositeType :=
    comps.foldl (init := {}) fun m ct => m.insert ct.name.text ct
  let lattice := (← get).typeLattice
  -- A raw generic parent is viewed at `Unknown` arguments, as a raw type is (`rawAtUnknown`).
  let parentsAtUnknown : Std.HashMap String (List Identifier × List HighTypeMd) :=
    lattice.parentExprMap.fold (init := {}) fun m k (ps, parents) =>
      m.insert k (ps, parents.map (rawAtUnknown lattice))
  let viewLattice := { lattice with parentExprMap := parentsAtUnknown }
  let nonGenericName? := fun (ty : HighTypeMd) => match ty.val with
    | .UserDefined n => match byName[n.text]? with
      | some (c : CompositeType) => if c.typeArgs.isEmpty then some n.text else none
      | none => none
    | _ => none
  let mut out := #[]
  for ct in comps do
    let ancestors := ((lattice.ancestors ct.name.text).erase ct.name.text).toList
    let overrides := ct.instanceProcedures.filter fun ovM =>
      ancestors.any fun a =>
        (byName[a]?.map (·.instanceProcedures.any (isOverrideOf · ovM))).getD false
    if overrides.isEmpty then continue
    let views := (viewLattice.ancestorViews ct).filterMap fun inst =>
      (highBaseName? inst.val).bind fun b => byName[b.text]?.map fun bt => (inst, bt)
    for ovM in overrides do
      let outAncestors := ovM.outputs.map fun o => (nonGenericName? o.type).map lattice.ancestors
      let widens := fun (j : Nat) (t : HighTypeMd) =>
        match outAncestors[j]?.join, nonGenericName? t with
        | some a, some tn => a.contains tn
        | _, _ => false
      let mut typed : List (List HighTypeMd × List HighTypeMd) := []
      let mut reported := false
      for (inst, bt) in views do
        for baseM in bt.instanceProcedures.filter (isOverrideOf · ovM) do
          if reported then continue
          let (own, ins, outs) := overrideCallTypes ct bt inst baseM
          if typesTrivially ct ovM ins outs widens || typed.contains (ins, outs) then
            continue
          match ← overrideCallError ct ovM own ins outs with
          | some err =>
            out := out.push (diagnosticFromSource ovM.name.source
              s!"override '{ct.name.text}.{ovM.name.text}' is incompatible with the method it \
                 overrides on '{bt.name.text}': where a call of \
                 '{bt.name.text}.{baseM.name.text}' runs it, \
                 {err}{if err.endsWith "." then " " else ". "}An override must accept the \
                 arguments of the method it overrides and return values of its output types.")
            reported := true
          | none => typed := (ins, outs) :: typed
  return out

/-- Run the full resolution pass on a Laurel program.

    `entryConstrainedGlobals` allows an entry procedure to use a global of a constrained type
    (see `validateEntryConstrainedGlobalUse`). Set it only for a pipeline that checks a
    global's constraint inside the entry procedure's body; the Laurel pipeline does not.

    `deferWhileStack` leaves the implicit casts of a program that touches the stack, and its
    `implicit` and `frame` markers, to a later resolution of a program that no longer does: the
    Laurel pipeline's, after `EliminateStack`. -/
public def resolve (program : LaurelProgram) (existingModel: Option SemanticModel := none)
    (realizeCoercion : Option (Coercion → StmtExprMd → StmtExprMd) := none)
    (toBool : Option (HighType → StmtExprMd → StmtExprMd) := none)
    (reservedNames : Std.HashSet String := {})
    (entryConstrainedGlobals : Bool := false) (deferWhileStack : Bool := false) : ResolutionResult :=
  let usesStack := programTouchesStack program
  let realizeCasts := !(deferWhileStack && usesStack)
  -- Phase 1: pre-register all top-level names, then assign IDs and resolve references
  let phase1 : ResolveM LaurelProgram := do
    -- Binders get their ids first, so pre-registration and `scopeTypeParams` name the same
    -- type parameter with the same id, and a re-resolution keeps them (see `stampBinderIds`).
    let program ← stampBinderIds program
    preRegisterTopLevel program
    let types' ← program.types.mapM resolveTypeDefinition
    let constants' ← program.constants.mapM resolveConstant
    let staticFields' ← program.staticFields.mapM (resolveField "$static")
    let heapFields' ← program.heapFields.mapM resolveHeapField
    let staticFunctions' ← program.staticFunctions.mapM resolveProcedure
    let staticProcs' ← program.staticProcedures.mapM resolveProcedure
    for proc in program.staticProcedures do
      if proc.isImplicit && !(proc.inputs.length == 1 && proc.outputs.length == 1) then
        let diag := diagnosticFromSource proc.name.source
          s!"implicit procedure '{proc.name.text}' must take one input and return one output"
        modify fun s => { s with errors := s.errors.push diag }
    let implicitProcs := program.staticProcedures.filter (·.isImplicit)
    for (proc, i) in implicitProcs.zipIdx do
      if (implicitProcs.take i).any (·.name.text == proc.name.text) then
        let diag := diagnosticFromSource proc.name.source
          s!"implicit procedure '{proc.name.text}' is declared more than once; implicit procedures must have distinct names"
        modify fun s => { s with errors := s.errors.push diag }
    for proc in staticProcs' do
      if proc.isFrame && !(proc.inputs.length == 1 && isFrameOutput (← get).scope proc.outputs) then
        let diag := diagnosticFromSource proc.name.source
          s!"frame procedure '{proc.name.text}' must take one input and return one output whose type is a composite or a Set of composites"
        modify fun s => { s with errors := s.errors.push diag }
    for td in program.types do
      if let .Composite ct := td then
        for proc in ct.instanceProcedures do
          if proc.isImplicit then
            let diag := diagnosticFromSource proc.name.source
              s!"implicit procedure '{proc.name.text}' must be a static procedure, not a procedure of '{ct.name.text}'"
            modify fun s => { s with errors := s.errors.push diag }
          if proc.isFrame then
            let diag := diagnosticFromSource proc.name.source
              s!"frame procedure '{proc.name.text}' must be a static procedure, not a procedure of '{ct.name.text}'"
            modify fun s => { s with errors := s.errors.push diag }
    return { program with staticFunctions := staticFunctions',
                          staticProcedures := if realizeCasts then staticProcs'.map Procedure.clearCastMarkers else staticProcs',
                          staticFields := staticFields', heapFields := heapFields',
                          types := types', constants := constants' }
  let nextId := existingModel.elim 1 (fun m => m.nextId)
  let typeLattice0 := { TypeLattice.ofTypes program.types with
    realizeCoercion := realizeCoercion, toBool := toBool,
    reservedNames := reservedNames,
    implicitCasts := ImplicitCast.ofProcedures program.staticProcedures,
    frameCasts := ImplicitCast.ofFrameProcedures program.staticProcedures }
  let implicitPre : ResolveM (List ImplicitCast) := do
    let program ← stampBinderIds program
    preRegisterTopLevel program
    let resolvedCasts ← (program.staticProcedures.filter (·.isImplicit)).mapM resolveProcedure
    pure (ImplicitCast.withContracts (← get).typeLattice.implicitCasts resolvedCasts)
  let (implicitCasts, _) := implicitPre.run { nextId := nextId, typeLattice := typeLattice0 }
  let typeLattice := { typeLattice0 with implicitCasts := implicitCasts }
  let (program', finalState) := phase1.run { nextId := nextId, typeLattice, usesStack, realizeCasts }
  -- In the scope the program left, which every top-level name is in.
  let overrideTypeErrors :=
    if existingModel.isNone then ((validateOverrideTypes program'.types).run finalState).1 else #[]
  -- Phase 2: build refToDef from the resolved program (all definitions now have UUIDs)
  let refToDef := buildRefToDef program'
  -- Heap-effect classification over all procedures (static plus composite
  -- instance procedures), so the call-graph analysis matches
  -- `HeapParameterization`, which runs after instance procedures are lifted.
  let allProcs := program'.staticProcedures ++ program'.types.flatMap fun
    | .Composite ct => ct.instanceProcedures
    | _ => []
  let objectTypes := objectTypeIds program'.types
  let heapReadersResult := computeReadsHeap objectTypes allProcs
  let heapWritersResult := computeWritesHeap objectTypes allProcs
  let heapReaders := heapReadersResult.toOption.getD {}
  let heapWriters := heapWritersResult.toOption.getD {}
  -- Fails exactly when the two above do, and an empty `heapWriters` already builds no frames.
  let heapAllocators := (computeMayAllocate objectTypes allProcs).toOption.getD {}
  let semanticModel := {
    compositeCount := program.types.length,
    refToDef := refToDef,
    nextId := finalState.nextId,
    objectTypes := objectTypes
    heapReaders := heapReaders
    heapWriters := heapWriters
    heapAllocators := heapAllocators
    conflictingOverloads := finalState.conflictingOverloads
    implicitCasts := existingModel.elim implicitCasts (·.implicitCasts)
  }
  let heapAnalysisErrors : Array Message :=
    (match heapReadersResult with
      | .error e => #[Message.fromString s!"Internal error: computeReadsHeap: {e}" .strataBug]
      | .ok _ => #[]) ++
    (match heapWritersResult with
      | .error e => #[Message.fromString s!"Internal error: computeWritesHeap: {e}" .strataBug]
      | .ok _ => #[])
  let diamondErrors := validateDiamondFieldAccesses semanticModel typeLattice program'
  -- No pass introduces an alias or a constrained type; only authored ones can form a cycle.
  let typeCycleErrors :=
    if existingModel.isNone then validateTypeCycles semanticModel program'.types else []
  let initialAnalysis :=
    if existingModel.isNone then some (analyzeInitialEffects semanticModel program') else none
  -- No-op `old(...)` warnings only model heap and explicit inout state. Global
  -- dependencies are rejected separately by `validateUnsupportedGlobalCalls`.
  let oldUsageWarnings :=
    if existingModel.isNone && program'.staticFields.isEmpty then
      validateOldUsage semanticModel program'
    else []
  let preconditionOldErrors :=
    if existingModel.isNone then validatePreconditionOld program' else []
  let globalNameErrors :=
    if existingModel.isNone then validateGlobalNames program' else []
  let constrainedGlobalErrors :=
    initialAnalysis.map (validateConstrainedTypeGlobalUse semanticModel program') |>.getD []
  let constantGlobalErrors :=
    initialAnalysis.map (validateConstantInitializerGlobalUse semanticModel program') |>.getD []
  let globalCallErrors :=
    initialAnalysis.map (validateUnsupportedGlobalCalls semanticModel program') |>.getD []
  let bodilessGlobalErrors :=
    initialAnalysis.map (validateBodilessGlobalPostconditions semanticModel program') |>.getD []
  let declaredGlobalErrors :=
    initialAnalysis.map (validateDeclaredGlobalEffects program') |>.getD []
  let globalInitializerErrors :=
    initialAnalysis.map (validateGlobalInitializers semanticModel program') |>.getD []
  let entryGlobalErrors :=
    initialAnalysis.map (fun analysis =>
      validateEntryProcedureContracts semanticModel program' analysis ++
      validateEntryContractGlobalUse semanticModel program' analysis ++
      validateCallsToEntryProcedures analysis ++
      (if entryConstrainedGlobals then [] else validateEntryConstrainedGlobalUse program' analysis))
      |>.getD []
  -- `invokeOn` procedures may not declare outputs (see `validateInvokeOnOutputRefs`).
  -- Only on the initial resolution, since `ContractPass` clears `invokeOn`.
  let invokeOnErrors : Array Message :=
    match initialAnalysis with
    | some analysis => (validateInvokeOnOutputRefs program' ++
        validateInvokeOnGlobalWrites program' analysis).toArray
    | none => #[]
  -- Coroutine-clause validations are source-program checks (see
  -- `validateCoroutineClauses`): only on initial resolution, since later
  -- passes synthesize postconditions onto still-`.Coroutine` procedures.
  let coroutineErrors :=
    if existingModel.isNone then validateCoroutineClauses program' else []
  -- Multi-output procedures cannot (yet) be called from a transparent body or a
  -- contract (see `validateMultiOutputCallContexts`). This is a property of the
  -- user's *source* program, phrased against the pre-lowering shape (transparent
  -- bodies, contracts, and pre-heap-parameterization output arity augmented by
  -- the heap-writer set), so it runs only on the initial resolution — later
  -- passes rewrite these constructs into forms this check is not phrased against.
  let multiOutputCallErrors :=
    if existingModel.isNone then
      validateMultiOutputCallContexts semanticModel program'
    else []
  -- Every declaration must leave resolution annotated (see
  -- `validateFullyAnnotated`). Unconditional: re-resolutions check that
  -- lowering passes preserve the invariant too.
  let annotationBugs := validateFullyAnnotated program'
  -- Exception contract enforcement: the declared `throws` upper bound
  -- (`validateExceptionEscapes`) plus the "not yet lowerable" source-shape guards
  -- (`validateExceptionLowerability`).
  --
  -- The escape check (`validateExceptionEscapes`) runs on EVERY resolution, not
  -- just the initial one. A poly `throws (e:T)` cannot be checked at the initial
  -- resolution — `T` is not concrete, so `exceptionEscapes` defers it (see
  -- `mentionsTVar` there), exactly as a poly RETURN flows gradually. The real
  -- check happens at the post-`MonomorphizeComposites` re-resolution, where the
  -- clone carries a concrete throws type (`g$a1$int`) and a genuine `int </: bool`
  -- escape is caught. Re-running is safe: `EliminateExceptions` sets each proc's
  -- `throwsType := none` and erases `throw`/`try`, so after it runs the check is a
  -- no-op; and a CONCRETE escape already reported at the initial resolve is deduped
  -- away by the caller's `newErrors` filter (it is not a *new* error). Without this
  -- the escape guard would be a permanent no-op for every polymorphic throw — an
  -- unsound hole, since the check reads the callee's declared throws type and never
  -- the call-site type arguments.
  --
  -- The other two guards stay initial-resolution-ONLY: they are properties of the
  -- *authored* program, and `EliminateExceptions` erases the constructs they are
  -- phrased against, so a re-resolution of lowered output must not re-run them (it
  -- would report the same error once per re-resolve, and find nothing after the
  -- lowering). Instance procedures are still inside their composites here (lifting
  -- happens later), so both checks walk `allProcs`, which includes them.
  let namedProcs : List (String × Procedure) :=
    program'.staticProcedures.map (fun p => (p.name.text, p))
      ++ program'.types.flatMap fun
        | .Composite ct => ct.instanceProcedures.map (fun p => (s!"{ct.name.text}.{p.name.text}", p))
        | _ => []
  let jumpErrors :=
    if existingModel.isNone then
      (namedProcs.map (·.2) ++ program'.staticFunctions).flatMap fun p =>
        match p.body with
        | .Transparent b | .Opaque _ (some b) _ => validateJumps b p.is_coroutine
        | _ => []
    else []
  let exceptionErrors :=
    validateExceptionEscapes semanticModel typeLattice namedProcs
      ++ (if existingModel.isNone then
            validateExceptionalClausesNeedThrows namedProcs
              ++ validateExceptionLowerability semanticModel program'.types allProcs
          else [])
  { program := program',
    model := semanticModel,
    errors := finalState.errors ++ heapAnalysisErrors ++ diamondErrors ++ oldUsageWarnings ++
      typeCycleErrors ++
      preconditionOldErrors ++ globalNameErrors ++ constrainedGlobalErrors ++ constantGlobalErrors ++
      globalInitializerErrors ++
      globalCallErrors ++ bodilessGlobalErrors ++ declaredGlobalErrors ++
      entryGlobalErrors ++ invokeOnErrors ++
      coroutineErrors ++ multiOutputCallErrors ++ exceptionErrors ++ jumpErrors ++ annotationBugs ++
      overrideTypeErrors
  }

-- `resolve` establishes the invariant that every `Declare` in its output is
-- annotated: see `resolve_fullyAnnotated` in `ResolutionProps.lean`.

end -- public section
end Strata.Laurel
