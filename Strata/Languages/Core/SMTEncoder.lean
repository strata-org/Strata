/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import all Strata.DL.Lambda.LTyProps

public import Strata.DL.Imperative.PathConditionsFold
public import Strata.DL.Imperative.SMTUtils
public import Strata.Languages.SMT.Factory
public import Strata.Languages.SMT.DenoteDatatypes
public import Strata.Languages.Core.Env
public import Strata.Languages.Core.TriggerWF
public import Strata.Languages.Core.TriggerWFProps
public import Strata.Util.Name
public import Strata.Util.OrderedSet
public import Strata.Util.Statistics
public import Strata.Languages.Core.NameMangling
public import Strata.Languages.Core.CollectionOpIdent
public import Strata.Languages.Core.OnlySmtStrings
public import Strata.Languages.SMT.DDMTransform.Translate -- shake: keep
public import Strata.Util.PtrCache
import Strata.Util.Worklist
import Strata.Languages.Core.Statistics
import Strata.Util.Tactics

---------------------------------------------------------------------

namespace Core
open Std (ToFormat Format format)
open Lambda Strata.SMT Strata.SMT.Encoder
open Strata.Util (OrderedSet OrderedKeyedSet)
open Imperative (PathConditionEntry ExprOrNondet PathCondition PathConditions)
open Imperative.PathConditions (Fold FoldState)

public section

/-- Location of expressions this file builds itself. -/
abbrev smtEncodingLoc : ExprSourceLoc := ExprSourceLoc.synthesized "smt-encoding"

/-- Location of expressions decoded from an SMT model. -/
abbrev smtModelLoc : ExprSourceLoc := ExprSourceLoc.synthesized "smt-model"
/--
A factory function whose UF declaration has been emitted but whose
definition (interpreted body and/or axioms) has not been encoded as SMT.Term yet.

`fn`/`fnty` are the call-site identifier and function type. -/
structure SMT.PendingFnDef where
  fn : CoreIdent
  uf : UF
  fnty : LMonoTy
deriving Repr, Inhabited

/--
An insertion-ordered, `uf`-deduplicated queue of `PendingFnDef`s. -/
abbrev SMT.PendingFnQueue : Type := OrderedKeyedSet ((·.uf) : SMT.PendingFnDef → UF)

/--
A factory function whose body and axioms have been encoded to SMT `Term`s,
ready to be committed to the `SMT.Context`.
-/
structure SMT.EncodedFnDef where
  id : String
  args : List TermVar
  out : TermType
  body? : Option Term
  axioms : List Term
  /-- `body?` is a recursive definition to be emitted as `define-fun-rec`. -/
  isRec : Bool := false
deriving Repr, Inhabited

/--
The encoder's datatype registry: the env's `TypeFactory` (kept in topological,
mutual-block order for emission) paired with a name→datatype index for O(1)
lookup during encoding.
-/
structure SMT.Datatypes where
  private mk ::
  factory : @Lambda.TypeFactory CoreLParams.IDMeta
  private index : Std.HashMap String (LDatatype CoreLParams.IDMeta)
  /-- The datatypes with a constructor field that holds a string of a carrier other than
      `smt`, directly or through another datatype. `ofFactory`, the only builder, computes it
      with `index`; a builder that adds datatypes must recompute it. -/
  nonSmtString : Std.HashSet String
  /-- The datatypes with a constructor field that holds a set, directly or through another
      datatype. Computed with `nonSmtString`, under the same rule. -/
  setHolding : Std.HashSet String
deriving Repr, Inhabited

/-- Build a `Datatypes` from a `TypeFactory`, computing the name index in one
    pass, and the datatypes that hold a string of a carrier other than `smt` or a set. -/
def SMT.Datatypes.ofFactory (tf : @Lambda.TypeFactory CoreLParams.IDMeta) : SMT.Datatypes :=
  .mk tf (tf.allDatatypes.foldl (fun m d => m.insertIfNew d.name d) {})
    (datatypesHolding LMonoTy.isNonSmtString tf.allDatatypes)
    (datatypesHolding (· matches .tcons "Set" _) tf.allDatatypes)

/-- The empty registry (no datatypes). -/
def SMT.Datatypes.empty : SMT.Datatypes := .ofFactory #[]

/-- Lookup a datatype by name. -/
def SMT.Datatypes.getType (d : SMT.Datatypes) (name : String) :
    Option (LDatatype CoreLParams.IDMeta) :=
  d.index.get? name

/--
SMT.Context holds the list of created SMT sorts, declared/defined functions, axioms,
type substitutions and others while translating Imperative.ProofObligation Expression to
SMT. This is one of the objects in an `EncodeResult` (see `encodeObligationToSMT`).

SMT.Context also has fields that are invariant during translation; they are
explicitly marked as invariant in their comments.
-/
structure SMT.Context where
  /-- Declared SMT sorts, plus uninterpreted functions, defined functions, and
  axioms. Each keeps insertion order for emit while deduplicating in O(1) via a
  built-in membership index (the array and index cannot drift apart). -/
  sorts : OrderedSet Strata.SMT.Sort := .empty
  ufs : OrderedSet UF := .empty
  ifs : OrderedKeyedSet IF.toUF := .empty
  axms : OrderedSet Term := .empty
  /-- Unused by the encoder (all input is monomorphic); retained for type
      compatibility with shared utilities. -/
  tySubst: Map String TermType := []
  /-- The known datatypes: the `TypeFactory` (kept in topological order for
  emission) together with a name→datatype index for O(1) lookup. Seeded by the
  caller (from the env's datatype factory) before encoding, via
  `SMT.Datatypes.ofFactory`/`withTypeFactory`, and not modified afterwards — it
  holds *all* known datatypes, including ones never referenced by the encoded
  terms; `seenDatatypes` records which of them are actually used. -/
  datatypes : SMT.Datatypes := .empty
  seenDatatypes : Std.HashSet String := {}
  datatypeFuns : Std.HashMap String (Op.DatatypeFuncs × LConstr CoreLParams.IDMeta) := {}
  /-- When true, encode `Map` types/operations using the SMT Array theory
      (`select`/`store`) instead of an uninterpreted `Map` sort.
      Invariant during translation. -/
  useArrayTheory : Bool := false
  /-- When true, a recursive function with a body is encoded as a
      `define-fun-rec` definition instead of an uninterpreted function with
      per-constructor axioms (`VerifyOptions.recursiveFnsAsDefineFunRec`).
      Invariant during translation. -/
  recFnsAsDefineFunRec : Bool := false
  /-- What the trigger rules need to know about the factory's functions
      (`SMTTriggerContext.ofFactory`); `SMT.Context.filterTriggers` computes it when it is
      `none`. Invariant during translation. -/
  triggerCtx : Option SMTTriggerContext := none
deriving Repr, Inhabited

def SMT.Context.default : SMT.Context := {}

/-- The `SMTTriggerContext` of `ctx`, or that of `factory` when `ctx` has none, leaving out
    the functions the datatypes of `ctx` generate. -/
def SMT.Context.triggerCtxFor (ctx : SMT.Context) (factory : @Lambda.Factory CoreLParams) :
    SMTTriggerContext :=
  match ctx.triggerCtx with
  | some t => t
  | none => .ofFactory factory ctx.datatypes.factory

/-- `e` with its ill-formed trigger groups dropped (`Core.filterTriggers`), judged against the
    functions of `factory`, and the dropped groups with the metadata of their quantifiers. A
    solver either rejects such a group or never fires it; dropping one changes how the solver
    instantiates the quantifier, not what the formula means. -/
def SMT.Context.filterTriggersWithDrops (factory : @Lambda.Factory CoreLParams)
    (ctx : SMT.Context) (e : Core.CoreExpr) :
    Core.CoreExpr × List (ExpressionMetadata × TriggerProblem) × SMT.Context :=
  if !LExpr.hasQuant e then (e, [], ctx) else
  let tctx := ctx.triggerCtxFor factory
  let (e, drops) := Core.filterTriggers tctx e
  (e, drops, { ctx with triggerCtx := some tctx })

/-- `SMT.Context.filterTriggersWithDrops` without the dropped groups. -/
def SMT.Context.filterTriggers (factory : @Lambda.Factory CoreLParams) (ctx : SMT.Context)
    (e : Core.CoreExpr) : Core.CoreExpr × SMT.Context :=
  let (e, _, ctx) := ctx.filterTriggersWithDrops factory e
  (e, ctx)

/-- The debug line reporting a dropped trigger group: the location of its quantifier and what
    is wrong with it. -/
def droppedTriggerGroupLine (drop : ExpressionMetadata × TriggerProblem) : String :=
  s!"{format drop.1}: dropped a trigger group: {drop.2.format}"

/-- Sort names that cvc5 or z3 already define. A `declare-sort` or `declare-datatype` of one
    of them is not a fresh sort: z3 rejects it, and cvc5 can silently keep its own sort, with
    that sort's equality and cardinality (cvc5's `Array`, `Nullable`, `Set` and `Tuple` do
    this), so the solver could prove facts that do not hold for Strata's uninterpreted sort.
    `Scripts/scan_solver_sort_names.sh` checks this list against the solver binaries; re-run
    it whenever cvc5 or z3 is upgraded. -/
def solverBuiltinSortNames : Std.HashSet String := .ofList
  ["Array", "Bag", "BitVec", "Bool", "FiniteField", "Float128", "Float16", "Float32",
   "Float64", "FloatingPoint", "Int", "List", "Nullable", "Real", "RegEx", "RegLan",
   "Relation", "RoundingMode", "Seq", "Set", "String", "StringSequence", "Table", "Tuple",
   "Unicode", "UnitTuple", "bv",
   -- Symbols cvc5 rejects as a sort name.
   "abs", "as", "let", "match", "par", "select", "store"]

/-- Prefix that `smtSortName` adds to a sort name. -/
@[expose] def smtSortPrefix : String := "$__Strata_"

/-- The SMT-LIB name of the Core sort, datatype or datatype type parameter `id`: `id`
    with `smtSortPrefix` when the solvers already define a sort of that name or when `id`
    itself starts with `smtSortPrefix`, and `id` otherwise. Prefixing the names that
    already carry the prefix keeps the mapping injective: a user type named
    `$__Strata_Set` becomes `$__Strata_$__Strata_Set`, not Core's `Set`. -/
def smtSortName (id : String) : String :=
  if solverBuiltinSortNames.contains id || id.startsWith smtSortPrefix then smtSortPrefix ++ id
  else id

/-- The Core name of the SMT-LIB sort name `name`; the inverse of `smtSortName`. -/
def coreSortName (name : String) : String :=
  if name.startsWith smtSortPrefix then (name.drop smtSortPrefix.length).toString else name

/-- The run of consecutive copies of `p` that starts `cs`: how many, and what follows. -/
private def prefixRun (p : List Char) : Nat → List Char → Nat × List Char
  | 0, cs => (0, cs)
  | fuel + 1, cs =>
    if !p.isEmpty && p.isPrefixOf cs then
      let (k, rest) := prefixRun p fuel (cs.drop p.length)
      (k + 1, rest)
    else (0, cs)

private def coreSortNamesInAux (p : List Char) : Nat → Option Char → List Char → List Char
  | 0, _, cs => cs
  | fuel + 1, prev, cs =>
    -- `smtSortName` adds the prefix at the start of a name, so only a prefix there counts:
    -- at the start of the string, or after a delimiter of the solvers' value syntax.
    let atNameStart := prev.all (· ∈ ['(', ' ', '|', '@'])
    if atNameStart && !p.isEmpty && p.isPrefixOf cs then
      let (k, rest) := prefixRun p (cs.length + 1) cs
      (List.replicate (k - 1) p).flatten ++ coreSortNamesInAux p fuel (some '_') rest
    else
      match cs with
      | [] => []
      | c :: cs' => c :: coreSortNamesInAux p fuel (some c) cs'

/-- `s` with every SMT-LIB sort name in it mapped back by `coreSortName`. A solver names its
    abstract values after their sort (cvc5's `@($__Strata_Set Int)_0`, z3's
    `$__Strata_Set!val!0`); this shows them under the Core name (`@(Set Int)_0`). As
    `coreSortName` does for one name, it drops one `smtSortPrefix` from each run of
    consecutive prefixes that starts a name. -/
def coreSortNamesIn (s : String) : String :=
  String.ofList (coreSortNamesInAux smtSortPrefix.toList (s.length + 1) none s.toList)

/-- A model value name with the sort names in it mapped back by `coreSortNamesIn`, if it is
    an abstract value the solver made up (cvc5's `@(…)_n`, z3's `…!val!n`); any other
    name, such as a user's, as it is. -/
def coreValueName (id : String) : String :=
  if id.startsWith "@" || (id.splitOn "!val!").length > 1 then coreSortNamesIn id else id

def SMT.Context.addSort (ctx : SMT.Context) (sort : Strata.SMT.Sort) : SMT.Context :=
  { ctx with sorts := ctx.sorts.insert sort }

def SMT.Context.addUF (ctx : SMT.Context) (fn : UF) : SMT.Context :=
  { ctx with ufs := ctx.ufs.insert fn }

def SMT.Context.addIF (ctx : SMT.Context) (id : String) (args : List TermVar) (out : TermType) (body : Term)
    (isRec : Bool := false) : SMT.Context :=
  { ctx with ifs := ctx.ifs.insert { id, args, out, body, isRec } }

def SMT.Context.addAxiom (ctx : SMT.Context) (axm : Term) : SMT.Context :=
  { ctx with axms := ctx.axms.insert axm }

/-- Commit a resolved function definition: emit its interpreted body (`addIF`)
    or uninterpreted declaration (`addUF`), followed by its axioms (`addAxiom`). -/
def SMT.Context.addResolvedFnDef (ctx : SMT.Context) (rdef : SMT.EncodedFnDef) : SMT.Context :=
  let ctx := match rdef.body? with
    | some body =>
      ctx.addIF rdef.id rdef.args rdef.out body rdef.isRec
    | none =>
      let uf : UF := { id := rdef.id, args := rdef.args.map (·.ty), out := rdef.out }
      ctx.addUF uf
  rdef.axioms.foldl (init := ctx) (·.addAxiom ·)

/-- True if the function `uf`'s declaration has already been committed: it is
    in `ufs` (uninterpreted) or `ifs` (interpreted). -/
def SMT.Context.committedFn (ctx : SMT.Context) (uf : UF) : Bool :=
  ctx.ufs.contains uf || ctx.ifs.containsKey uf

def SMT.Context.hasDatatype (ctx : SMT.Context) (name : String) : Bool :=
  ctx.seenDatatypes.contains name

/-- Asserts the encoder invariant that all input is monomorphic. -/
def SMT.Context.checkMonomorphic (ctx : SMT.Context) : Except Format Unit :=
  if ctx.tySubst.isEmpty then .ok ()
  else .error f!"SMT encoding: non-empty tySubst reached the encoder \
                 ({ctx.tySubst.length} entries) — the input should be fully \
                 monomorphic post-`MonomorphizeFunctions`."

/-- Collect all sort, datatype, constructor, and selector names that have been
    pre-declared to the solver. Used to pre-populate the encoder's `usedNames`
    registry so that later UF/function encoding cannot collide with them. -/
def SMT.Context.preDeclaredNames (ctx : SMT.Context) : Std.HashSet String :=
  let sortNames := ctx.sorts.toArray.foldl (init := ({} : Std.HashSet String)) fun acc s => acc.insert s.name
  let dtNames := ctx.datatypes.factory.toList.foldl (init := sortNames) fun acc block =>
    block.foldl (init := acc) fun acc d =>
      if ctx.seenDatatypes.contains d.name then
        let acc := acc.insert (smtSortName d.name)
        -- Include constructor and selector names emitted by declareDatatype
        d.constrs.foldl (init := acc) fun acc c =>
          let acc := acc.insert c.name.name
          c.args.foldl (init := acc) fun acc (fieldName, _) =>
            acc.insert (Lambda.destructorFuncName d fieldName)
      else acc
  -- Built-in Option datatype names
  let acc := dtNames.insert "Option"
  let acc := acc.insert "none"
  let acc := acc.insert "some"
  acc.insert "val"

def SMT.Context.addDatatype (ctx : SMT.Context) (d : LDatatype CoreLParams.IDMeta) : SMT.Context :=
  if ctx.hasDatatype d.name then ctx
  else
    let (c, i, s, u) := d.genFunctionMaps
    -- First binding for a name wins (matching `Map.union` semantics), hence `insertIfNew`.
    let insertNew := fun (m : Std.HashMap String (Op.DatatypeFuncs × LConstr CoreLParams.IDMeta))
        (kind : Op.DatatypeFuncs) (entries : Map String (LDatatype CoreLParams.IDMeta × LConstr CoreLParams.IDMeta)) =>
      entries.toList.foldl (fun m (name, _, c) => m.insertIfNew name (kind, c)) m
    let m := insertNew ctx.datatypeFuns .constructor c
    let m := insertNew m .tester i
    let m := insertNew m .selector s
    let m := insertNew m .selector u
    { ctx with seenDatatypes := ctx.seenDatatypes.insert d.name, datatypeFuns := m }

def SMT.Context.withTypeFactory (ctx : SMT.Context) (tf : @Lambda.TypeFactory CoreLParams.IDMeta) : SMT.Context :=
  { ctx with datatypes := .ofFactory tf }

/--
Helper function to convert LMonoTy to TermType for datatype constructor fields.
Handles monomorphic types and type variables (as `.constr tv []`).
-/
def lMonoTyToTermType (useArrayTheory : Bool := false) (ty : LMonoTy) : TermType :=
  match ty with
  | .bitvec n => .bitvec n
  | .tcons "bool" [] => .bool
  | .tcons "int" [] => .int
  | .tcons "real" [] => .real
  | .tcons "string" [] => .string
  | .tcons "regex" [] => .regex
  | .tcons "Set" [elem] =>
    -- A set is its characteristic function: `Set τ` is the SMT array `Array τ Bool`.
    if useArrayTheory then
      .constr "Array" [lMonoTyToTermType useArrayTheory elem, .bool]
    else
      .constr (smtSortName "Set") [lMonoTyToTermType useArrayTheory elem]
  -- A function value is total and extensional, as is an SMT array.
  | .tcons "arrow" [dom, cod] =>
    .constr "Array" [lMonoTyToTermType useArrayTheory dom, lMonoTyToTermType useArrayTheory cod]
  | .tcons name args =>
    if name == "Map" && useArrayTheory then
      .constr "Array" (args.map $ lMonoTyToTermType useArrayTheory)
    else
      .constr (smtSortName name) (args.map $ lMonoTyToTermType useArrayTheory)
  | .ftvar tv => .constr (smtSortName tv) []

/-- Convert a datatype's constructors to typed SMT constructors: the one place that names
    constructors and selectors and lowers field types, for every solver interface. -/
def datatypeConstructorsToSMT (d : LDatatype CoreLParams.IDMeta) (useArrayTheory : Bool := false)
    : List SMTConstructor :=
  d.constrs.map fun c =>
    let fields := c.args.map fun (name, fieldTy) =>
      (Lambda.destructorFuncName d name, lMonoTyToTermType useArrayTheory fieldTy)
    { name := c.name.name, args := fields }

/-- The datatypes a query uses, as `Strata.Languages.SMT.Denote` declares them: name and
    constructors with selector symbols and field sorts, in factory order. The name is the
    sort name the terms have (`smtSortName`), as in the field sorts. `none` if a
    used datatype is parametric, which the denotation does not cover. The used datatypes
    are those of `seenDatatypes`: a caller that wants only the ones its query mentions
    takes the list from the context the query is declared from
    (`EncodeResult.declaredCtx`), so that a parametric datatype the query does not
    mention does not refuse it. -/
def SMT.Context.denotedDatatypes (ctx : SMT.Context) : Option Strata.SMT.DT.Decls := do
  let mut out : Array (String × List SMTConstructor) := #[]
  for block in ctx.datatypes.factory.toList do
    for d in block do
      if ctx.seenDatatypes.contains d.name then
        if !d.typeArgs.isEmpty then failure
        out := out.push (smtSortName d.name, datatypeConstructorsToSMT d ctx.useArrayTheory)
  return out.toList

/-- Does a datatype of `names` occur in the argument or the result of a function
    type within `ty`? Such a datatype, e.g. `Tree { Node(kids: int -> Tree) }` or
    `Tree { Node(f: Tree -> int) }`, recurses through an SMT array, which cvc5
    rejects as a nested-recursive datatype and z3 as not co-variant. -/
def recursesThroughFunction (names : List String) : LMonoTy → Bool
  | .tcons "arrow" [dom, cod] =>
    (Lambda.getTypeRefs dom ++ Lambda.getTypeRefs cod).any (names.contains ·) ||
      recursesThroughFunction names dom || recursesThroughFunction names cod
  | .tcons _ args => args.attach.any fun x => recursesThroughFunction names x.1
  | _ => false
termination_by ty => sizeOf ty
decreasing_by all_goals (try cases x); all_goals (simp_wf; try omega); all_goals term_by_mem

/-- Is `ty` a function type? -/
def isFunctionType : LMonoTy → Bool
  | .tcons "arrow" [_, _] => true
  | _ => false

/-- Is `ty` a map or a set, an SMT array under array theory? -/
def isMapOrSet : LMonoTy → Bool
  | .tcons "Map" [_, _] | .tcons "Set" [_] => true
  | _ => false

/-- Does `ty` contain an array sort indexed by an array sort: a function whose argument is a
    function, and under array theory a function whose argument is a map or a set, a map
    keyed by a function or a set of functions? Its
    SMT sort is an array indexed by an array, which cvc5 rejects. A map or a set keyed by a
    map or a set is left alone: programs with one verify today. -/
def hasArrayIndexedByArray (useArrayTheory : Bool) : LMonoTy → Bool
  | .tcons "arrow" [dom, cod] =>
    isFunctionType dom || (useArrayTheory && isMapOrSet dom) ||
      hasArrayIndexedByArray useArrayTheory dom ||
      hasArrayIndexedByArray useArrayTheory cod
  | .tcons "Map" [k, v] =>
    (useArrayTheory && isFunctionType k) || hasArrayIndexedByArray useArrayTheory k ||
      hasArrayIndexedByArray useArrayTheory v
  | .tcons "Set" [e] =>
    (useArrayTheory && isFunctionType e) || hasArrayIndexedByArray useArrayTheory e
  | .tcons _ args => args.attach.any fun x => hasArrayIndexedByArray useArrayTheory x.1
  | _ => false
termination_by ty => sizeOf ty
decreasing_by all_goals (try cases x); all_goals (simp_wf; try omega); all_goals term_by_mem

/-- Ensures that no datatype in the SMT encoding recurses through the argument or
    the result of a function-typed constructor argument. -/
def validateDatatypesForSMT (typeFactory : @Lambda.TypeFactory CoreLParams.IDMeta)
    (seenDatatypes : Std.HashSet String) (useArrayTheory : Bool := false) :
    Except Format Unit := do
  for block in typeFactory.toList do
    let names := block.map (·.name)
    for d in block do
      if !seenDatatypes.contains d.name then continue
      for c in d.constrs do
        for (fieldName, fieldTy) in c.args do
          if recursesThroughFunction names fieldTy then
            throw f!"Cannot encode datatype '{d.name}' to SMT: \
                     constructor '{c.name.name}' has field '{fieldName.name}' of type \
                     '{fieldTy}', which recurses through a function type."
          if hasArrayIndexedByArray useArrayTheory fieldTy then
            throw f!"Cannot encode datatype '{d.name}' to SMT: \
                     constructor '{c.name.name}' has field '{fieldName.name}' of type \
                     '{fieldTy}', whose SMT sort is an array indexed by an array, which \
                     cvc5 rejects."

/--
Emit datatype declarations to the solver.
Uses the TypeFactory ordering (already topologically sorted).
Only emits datatypes that have been seen (added via addDatatype).
Single-element blocks use declare-datatype, multi-element blocks use declare-datatypes.
-/
def SMT.Context.emitDatatypes (ctx : SMT.Context) : Strata.SMT.SolverEncodingM Unit := do
  match validateDatatypesForSMT ctx.datatypes.factory ctx.seenDatatypes ctx.useArrayTheory with
  | .error msg => throw (IO.userError (toString msg))
  | .ok () => pure ()
  for block in ctx.datatypes.factory.toList do
    let usedBlock := block.filter (fun d => ctx.seenDatatypes.contains d.name)
    match usedBlock with
    | [] => pure ()
    | [d] =>
      let constructors := datatypeConstructorsToSMT d ctx.useArrayTheory
      Strata.SMT.Solver.declareDatatype (smtSortName d.name) (d.typeArgs.map smtSortName)
        constructors
    | _ =>
      let dts := usedBlock.map fun d =>
        (smtSortName d.name, d.typeArgs.map smtSortName,
          datatypeConstructorsToSMT d ctx.useArrayTheory)
      Strata.SMT.Solver.declareDatatypes dts

/-- Emit a context's sort declarations, then its datatype declarations (whose
    constructors may mention the sorts). -/
def SMT.writeSortsAndDatatypes (ctx : SMT.Context) : Strata.SMT.SolverEncodingM Unit := do
  let _ ← ctx.sorts.toArray.mapM fun s => Strata.SMT.Solver.declareSort s.name s.arity
  ctx.emitDatatypes

abbrev BoundVars := List (String × TermType)

---------------------------------------------------------------------
/--
Returns true if the given type name is a built-in Core type whose SMT-LIB
encoding is handled specially and should not be declared via `declare-sort`.
-/
def isBuiltinCoreTy (id : String) : Bool :=
  id ∈ ["bool", "int", "real", "string", "regex"]

/-
Add a type to the context. Sorts are easy, but datatypes are tricky:
we must also ensure we add the types of all arguments in the constructors
to the context, recursively. This is very tricky to prove terminating, so
we leave as `partial` for now.
-/
partial def SMT.Context.addType (id: String) (args: List LMonoTy) (ctx: SMT.Context) :
  SMT.Context :=
  -- Always recurse into concrete args to register any type references
  let ctx := args.foldl (fun ctx arg =>
    match arg with
    | .tcons id1 args1 =>
      if isBuiltinCoreTy id1 then ctx
      else SMT.Context.addType id1 args1 ctx
    | _ => ctx) ctx
  -- Already registered: its constructors were recursed when first added, so
  -- there is nothing to do. `seenDatatypes` only ever holds factory datatype
  -- names (its sole writer is `addDatatype`, called below on a `getType`
  -- result), so this branch fires only for factory datatypes (emitted as
  -- declare-datatype), never for the opaque sorts (declare-sort) the `none`
  -- branch handles.
  if ctx.hasDatatype id then ctx
  -- A function type is the native SMT array sort; only its argument types
  -- (registered above) need declaring.
  else if id == "arrow" then ctx
  else match ctx.datatypes.getType id with
  | some d =>
    let ctx := ctx.addDatatype d
    d.constrs.foldl (fun (ctx : SMT.Context) c =>
      c.args.foldl (fun (ctx: SMT.Context) (_, t) =>
        match t with
        | .bool | .int | .real | .string | .tcons "regex" [] => ctx
        | .tcons id1 args1 => SMT.Context.addType id1 args1 ctx
        | _ => ctx
        ) ctx
      ) ctx
  | none =>
    ctx.addSort { name := smtSortName id, arity := args.length }

/-- The encoding error of a value of the string type `ty`, a type other than SMT-LIB's strings:
    the strings of the carriers other than `smt` have no SMT encoding yet. -/
def noStrEncoding (ty : LMonoTy) : Format :=
  f!"SMT encoding: the string type {ty} has no SMT encoding yet; only SMT-LIB's strings \
    (smtString) are encoded"

/-- Whether a value of type `ty` holds a string of a carrier other than `smt`: `ty` is one of
    those string types, or has one among its arguments, or is a datatype of `ctx` with one in a
    constructor field, directly or through another datatype. The datatypes that hold one are
    computed once, when `ctx.datatypes` is built (`SMT.Datatypes.ofFactory`), so this walks
    only `ty` itself. -/
def LMonoTy.holdsNonSmtString (ctx : SMT.Context) (ty : LMonoTy) : Bool :=
  LMonoTy.holdsIn LMonoTy.isNonSmtString ctx.datatypes.nonSmtString ty

mutual
/-- The error for a type whose SMT sort is an array indexed by an array. With
    `arrayTheory`, the array comes from array theory and the message says to run without
    it. -/
def arrayIndexedByArrayError (ty : LMonoTy) (arrayTheory : Bool := false) : Format :=
  let hint := if arrayTheory then "; run without --use-array-theory" else ""
  f!"Cannot encode the type '{ty}' to SMT: its sort is an array indexed by an array, \
    which cvc5 rejects{hint}."

def LMonoTy.toSMTType (ty : LMonoTy) (ctx : SMT.Context) :
  Except Format (TermType × SMT.Context) := do
  match ty with
  -- Only SMT-LIB's strings have an SMT encoding so far, so an obligation with a value of another
  -- string type is refused rather than given an uninterpreted sort.
  | .cpString | .u16String | .u8String | .u32String => .error (noStrEncoding ty)
  | .bitvec n => .ok (.bitvec n, ctx)
  | .tcons "bool" [] => .ok (.bool, ctx)
  | .tcons "int"  [] => .ok (.int, ctx)
  | .tcons "real" [] => .ok (.real, ctx)
  | .tcons "string"  [] => .ok (.string, ctx)
  | .tcons "regex" [] => .ok (.regex, ctx)
  | .tcons "Map" args =>
    if hasArrayIndexedByArray ctx.useArrayTheory ty then
      throw (arrayIndexedByArrayError ty (!hasArrayIndexedByArray false ty))
    -- When using Array theory, convert Map to Array
    let id := if ctx.useArrayTheory then "Array" else "Map"
    let ctx := if ctx.useArrayTheory then ctx
               else SMT.Context.addType id args ctx
    let (args', ctx) ← LMonoTys.toSMTType args ctx
    -- `id` is `Array` (the theory's own sort) or `Map`, which no solver defines.
    .ok ((.constr id args'), ctx)
  | .tcons "Set" [elem] =>
    if hasArrayIndexedByArray ctx.useArrayTheory ty then
      throw (arrayIndexedByArrayError ty (!hasArrayIndexedByArray false ty))
    -- Under array theory the sort is native, so it needs no `declare-sort` (and gains
    -- extensionality: two sets with equal membership are the same term). Without array
    -- theory it stays an uninterpreted sort constrained by the `Set.*` axioms.
    if ctx.useArrayTheory then
      let (elem', ctx) ← LMonoTy.toSMTType elem ctx
      .ok (.constr "Array" [elem', .bool], ctx)
    else
      let ctx := SMT.Context.addType "Set" [elem] ctx
      let (elem', ctx) ← LMonoTy.toSMTType elem ctx
      .ok (.constr (smtSortName "Set") [elem'], ctx)
  | .tcons "arrow" [dom, cod] =>
    if isFunctionType dom then
      throw (arrayIndexedByArrayError ty)
    if ctx.useArrayTheory && isMapOrSet dom then
      throw (arrayIndexedByArrayError ty true)
    let (dom', ctx) ← LMonoTy.toSMTType dom ctx
    let (cod', ctx) ← LMonoTy.toSMTType cod ctx
    .ok (.constr "Array" [dom', cod'], ctx)
  | .tcons id args =>
    -- A datatype with a field of another string type (`MkBox(v : cpString)`) is refused as the
    -- string type itself is, rather than declaring that field's type as an uninterpreted sort.
    if LMonoTy.holdsNonSmtString ctx ty then
      .error f!"SMT encoding: the type {ty} holds strings of a type with no SMT encoding yet; \
        only SMT-LIB's strings (smtString) are encoded"
    let ctx := SMT.Context.addType id args ctx
    let (args', ctx) ← LMonoTys.toSMTType args ctx
    .ok ((.constr (smtSortName id) args'), ctx)
  | .ftvar tyv =>
    -- If the encoder sees a type variable, that's a bug — either
    -- MonomorphizeFunctions failed to reach this reference, or something
    -- re-introduced polymorphism.
    .error f!"SMT encoding: unexpected type variable '{tyv}' — \
              the input to SMTEncoder should be fully monomorphic."

def LMonoTys.toSMTType (args : LMonoTys) (ctx : SMT.Context) :
    Except Format ((List TermType) × SMT.Context) := do
  match args with
  | [] => .ok ([], ctx)
  | t :: trest =>
    let (t', ctx) ← LMonoTy.toSMTType t ctx
    let (trest', ctx) ← LMonoTys.toSMTType trest ctx
    .ok ((t' :: trest'), ctx)
end

def convertQuantifierKind : Lambda.QuantifierKind -> Strata.SMT.QuantifierKind
  | .all => .all
  | .exist => .exist

/--
Encode a Core *predefined* operator (Booleans, arithmetic, bitvectors,
strings, regexes, triggers, and the overflow predicates) to the
corresponding SMT operator builder. The operators it emits as an `ite` or a Boolean
connective are the ones `Core.encodesAsConnective` lists, which the trigger rules drop
from patterns.
-/
def corePredefinedOpToSMTOp (op : CoreOp) (ctx : SMT.Context) :
    Option ((List Term → TermType → Term) × TermType × SMT.Context) :=
  match op with
  | .bool .And     => some (.app Op.and,        .bool,   ctx)
  | .bool .Or      => some (.app Op.or,         .bool,   ctx)
  | .bool .Not     => some (.app Op.not,        .bool,   ctx)
  | .bool .Implies => some (.app Op.implies,    .bool,   ctx)
  | .bool .Equiv   => some (.app Op.eq,         .bool,   ctx)

  | .numeric ⟨.int, .Neg⟩      => some (.app Op.neg,        .int ,   ctx)
  | .numeric ⟨.int, .Add⟩      => some (.app Op.add,        .int ,   ctx)
  | .numeric ⟨.int, .Sub⟩      => some (.app Op.sub,        .int ,   ctx)
  | .numeric ⟨.int, .Mul⟩      => some (.app Op.mul,        .int ,   ctx)
  | .numeric ⟨.int, .Div⟩ | .numeric ⟨.int, .SafeDiv⟩ =>
    -- Safe to encode as normal SMT div/mod: preconditions have already been
    -- checked and generated well-formedness conditions in the environment.
    some (.app Op.div,        .int ,   ctx)
  | .numeric ⟨.int, .Mod⟩ | .numeric ⟨.int, .SafeMod⟩ =>
    some (.app Op.mod,        .int ,   ctx)
  -- Truncating division: tdiv(a,b) = let q = ediv(abs(a), abs(b)) in ite(a*b >= 0, q, -q)
  | .numeric ⟨.int, .DivT⟩ | .numeric ⟨.int, .SafeDivT⟩ =>
    let divTApp := fun (args : List Term) (retTy : TermType) =>
      match args with
      | [a, b] =>
        let zero := Term.prim (.int 0)
        let ab := Term.app Op.mul [a, b] retTy
        let abGeZero := Term.app Op.ge [ab, zero] .bool
        let absA := Term.app Op.abs [a] retTy
        let absB := Term.app Op.abs [b] retTy
        let q := Term.app Op.div [absA, absB] retTy
        let negQ := Term.app Op.neg [q] retTy
        Factory.ite abGeZero q negQ
      | _ => Term.app Op.div args retTy
    some (divTApp, .int, ctx)
  -- Truncating modulo: tmod(a,b) = a - b * tdiv(a,b)
  -- tdiv(a,b) = let q = ediv(abs(a), abs(b)) in ite(a*b >= 0, q, -q)
  | .numeric ⟨.int, .ModT⟩ | .numeric ⟨.int, .SafeModT⟩ =>
    let modTApp := fun (args : List Term) (retTy : TermType) =>
      match args with
      | [a, b] =>
        let zero := Term.prim (.int 0)
        let ab := Term.app Op.mul [a, b] retTy
        let abGeZero := Term.app Op.ge [ab, zero] .bool
        let absA := Term.app Op.abs [a] retTy
        let absB := Term.app Op.abs [b] retTy
        let q := Term.app Op.div [absA, absB] retTy
        let negQ := Term.app Op.neg [q] retTy
        let tdivAB := Term.app Op.ite [abGeZero, q, negQ] retTy
        let bTimesTdiv := Term.app Op.mul [b, tdivAB] retTy
        Term.app Op.sub [a, bTimesTdiv] retTy
      | _ => Term.app Op.mod args retTy
    some (modTApp, .int, ctx)
  | .numeric ⟨.int, .Lt⟩       => some (.app Op.lt,         .bool,   ctx)
  | .numeric ⟨.int, .Le⟩       => some (.app Op.le,         .bool,   ctx)
  | .numeric ⟨.int, .Gt⟩       => some (.app Op.gt,         .bool,   ctx)
  | .numeric ⟨.int, .Ge⟩       => some (.app Op.ge,         .bool,   ctx)

  | .numeric ⟨.real, .Neg⟩     => some (.app Op.neg,        .real,   ctx)
  | .numeric ⟨.real, .Add⟩     => some (.app Op.add,        .real,   ctx)
  | .numeric ⟨.real, .Sub⟩     => some (.app Op.sub,        .real,   ctx)
  | .numeric ⟨.real, .Mul⟩     => some (.app Op.mul,        .real,   ctx)
  | .numeric ⟨.real, .Div⟩     => some (.app Op.rdiv,       .real,   ctx)
  | .numeric ⟨.real, .Lt⟩      => some (.app Op.lt,         .bool,   ctx)
  | .numeric ⟨.real, .Le⟩      => some (.app Op.le,         .bool,   ctx)
  | .numeric ⟨.real, .Gt⟩      => some (.app Op.gt,         .bool,   ctx)
  | .numeric ⟨.real, .Ge⟩      => some (.app Op.ge,         .bool,   ctx)

  -- Bitvector operations: size-generic via CoreOp
  | .bv ⟨n, .Neg⟩  => some (.app Op.bvneg,      .bitvec n, ctx)
  | .bv ⟨n, .Add⟩  => some (.app Op.bvadd,      .bitvec n, ctx)
  | .bv ⟨n, .Sub⟩  => some (.app Op.bvsub,      .bitvec n, ctx)
  | .bv ⟨n, .Mul⟩  => some (.app Op.bvmul,      .bitvec n, ctx)
  | .bv ⟨n, .UDiv⟩ => some (.app Op.bvudiv,     .bitvec n, ctx)
  | .bv ⟨n, .UMod⟩ => some (.app Op.bvurem,     .bitvec n, ctx)
  | .bv ⟨n, .SDiv⟩ => some (.app Op.bvsdiv,     .bitvec n, ctx)
  | .bv ⟨n, .SMod⟩ => some (.app Op.bvsrem,     .bitvec n, ctx)
  | .bv ⟨n, .Not⟩  => some (.app Op.bvnot,      .bitvec n, ctx)
  | .bv ⟨n, .And⟩  => some (.app Op.bvand,      .bitvec n, ctx)
  | .bv ⟨n, .Or⟩   => some (.app Op.bvor,       .bitvec n, ctx)
  | .bv ⟨n, .Xor⟩  => some (.app Op.bvxor,      .bitvec n, ctx)
  | .bv ⟨n, .Shl⟩  => some (.app Op.bvshl,      .bitvec n, ctx)
  | .bv ⟨n, .UShr⟩ => some (.app Op.bvlshr,     .bitvec n, ctx)
  | .bv ⟨n, .SShr⟩ => some (.app Op.bvashr,     .bitvec n, ctx)
  | .bv ⟨_, .ULt⟩  => some (.app Op.bvult,      .bool,   ctx)
  | .bv ⟨_, .ULe⟩  => some (.app Op.bvule,      .bool,   ctx)
  | .bv ⟨_, .UGt⟩  => some (.app Op.bvugt,      .bool,   ctx)
  | .bv ⟨_, .UGe⟩  => some (.app Op.bvuge,      .bool,   ctx)
  | .bv ⟨_, .SLt⟩  => some (.app Op.bvslt,      .bool,   ctx)
  | .bv ⟨_, .SLe⟩  => some (.app Op.bvsle,      .bool,   ctx)
  | .bv ⟨_, .SGt⟩  => some (.app Op.bvsgt,      .bool,   ctx)
  | .bv ⟨_, .SGe⟩  => some (.app Op.bvsge,      .bool,   ctx)
  | .bv ⟨n, .Concat⟩ => some (.app Op.bvconcat,    .bitvec (n * 2), ctx)
  | .bv ⟨_, .ToUInt⟩  => some (.app Op.ubv_to_int,  .int,            ctx)
  | .bv ⟨_, .ToInt⟩   => some (.app Op.sbv_to_int,  .int,            ctx)
  | .intToBv n        => some (.app (Op.int_to_bv n), .bitvec n,     ctx)
  | .bvExtract _ hi lo => some (.app (Op.extract hi lo), .bitvec (hi + 1 - lo), ctx)

  | .str .Length   => some (.app Op.str_length,    .int,    ctx)
  | .str .Concat   => some (.app Op.str_concat,    .string, ctx)
  | .str .Substr   => some (.app Op.str_substr,    .string, ctx)
  | .str .ToRegEx  => some (.app Op.str_to_re,     .regex,  ctx)
  | .str .InRegEx  => some (.app Op.str_in_re,     .bool,   ctx)
  | .str .PrefixOf => some (.app Op.str_prefixof,  .bool,   ctx)
  | .str .SuffixOf => some (.app Op.str_suffixof,  .bool,   ctx)
  | .str .Contains => some (.app Op.str_contains,  .bool,   ctx)
  | .str .IndexOf  => some (.app Op.str_indexof,   .int,    ctx)
  | .str .Replace  => some (.app Op.str_replace,   .string, ctx)
  | .str .At       => some (.app Op.str_at,        .string, ctx)
  | .str .Lt       => some (.app Op.str_lt,        .bool,   ctx)
  | .str .Le       => some (.app Op.str_le,        .bool,   ctx)
  | .str .ToCode   => some (.app Op.str_to_code,   .int,    ctx)
  | .str .FromCode => some (.app Op.str_from_code, .string, ctx)
  | .str .FromInt  => some (.app Op.str_from_int,  .string, ctx)
  | .str .ToInt    => some (.app Op.str_to_int,    .int,    ctx)
  | .re .All       => some (.app Op.re_all,        .regex,  ctx)
  | .re .AllChar   => some (.app Op.re_allchar,    .regex,  ctx)
  | .re .Range     => some (.app Op.re_range,      .regex,  ctx)
  | .re .Concat    => some (.app Op.re_concat,     .regex,  ctx)
  | .re .Star      => some (.app Op.re_star,       .regex,  ctx)
  | .re .Plus      => some (.app Op.re_plus,       .regex,  ctx)
  | .re .Union     => some (.app Op.re_union,      .regex,  ctx)
  | .re .Inter     => some (.app Op.re_inter,      .regex,  ctx)
  | .re .Comp      => some (.app Op.re_comp,       .regex,  ctx)
  | .re .None      => some (.app Op.re_none,       .regex,  ctx)

  -- Note: Core `Triggers`/`TriggerGroup` operators are not lowered here; the `.quant` case
  -- reads them with `Core.triggerGroups?`.

  -- Safe BV operations: same encoding as unsafe (preconditions already checked)
  | .bv ⟨n, .SafeAdd⟩ => some (.app Op.bvadd, .bitvec n, ctx)
  | .bv ⟨n, .SafeSub⟩ => some (.app Op.bvsub, .bitvec n, ctx)
  | .bv ⟨n, .SafeMul⟩ => some (.app Op.bvmul, .bitvec n, ctx)
  | .bv ⟨n, .SafeNeg⟩ => some (.app Op.bvneg, .bitvec n, ctx)
  | .bv ⟨n, .SafeUAdd⟩ => some (.app Op.bvadd, .bitvec n, ctx)
  | .bv ⟨n, .SafeUSub⟩ => some (.app Op.bvsub, .bitvec n, ctx)
  | .bv ⟨n, .SafeUMul⟩ => some (.app Op.bvmul, .bitvec n, ctx)
  | .bv ⟨n, .SafeUNeg⟩ => some (.app Op.bvneg, .bitvec n, ctx)
  | .bv ⟨n, .SafeSDiv⟩ => some (.app Op.bvsdiv, .bitvec n, ctx)
  | .bv ⟨n, .SafeSMod⟩ => some (.app Op.bvsrem, .bitvec n, ctx)
  -- Signed overflow predicates
  | .bv ⟨_, .SAddOverflow⟩ => some (.app Op.bvsaddo, .bool, ctx)
  | .bv ⟨_, .SSubOverflow⟩ => some (.app Op.bvssubo, .bool, ctx)
  | .bv ⟨_, .SMulOverflow⟩ => some (.app Op.bvsmulo, .bool, ctx)
  | .bv ⟨_, .SNegOverflow⟩ => some (.app Op.bvnego, .bool, ctx)
  -- SDivOverflow(x, y) = (x == INT_MIN) ∧ (y == -1)
  | .bv ⟨n, .SDivOverflow⟩ =>
    let app := fun (args : List Term) (_retTy : TermType) =>
      match args with
      | [x, y] =>
        let intMin := Term.prim (.bitvec (BitVec.intMin n))
        let negOne := Term.prim (.bitvec (BitVec.allOnes n))
        let xIsMin := Term.app Op.eq [x, intMin] .bool
        let yIsNegOne := Term.app Op.eq [y, negOne] .bool
        Term.app Op.and [xIsMin, yIsNegOne] .bool
      | _ => Term.app Op.and [] .bool
    some (app, .bool, ctx)
  -- Unsigned overflow predicates
  -- UAddOverflow(x, y) = bvult(bvadd(x, y), x) — wrapping add < operand means overflow
  | .bv ⟨_, .UAddOverflow⟩ =>
    let app := fun (args : List Term) (_retTy : TermType) =>
      match args with
      | [x, y] =>
        let bvTy := x.typeOf
        let sum := Term.app Op.bvadd [x, y] bvTy
        Term.app Op.bvult [sum, x] .bool
      | _ => Term.app Op.and [] .bool
    some (app, .bool, ctx)
  | .bv ⟨_, .USubOverflow⟩ => some (Term.app Op.bvult, .bool, ctx)
  -- UMulOverflow(x, y) = bvugt(zero_extend(N, x) * zero_extend(N, y), zero_extend(N, MAX))
  | .bv ⟨n, .UMulOverflow⟩ =>
    let app := fun (args : List Term) (_retTy : TermType) =>
      match args with
      | [x, y] =>
        let extTy := TermType.prim (.bitvec (n + n))
        let xe := Term.app (.zero_extend n) [x] extTy
        let ye := Term.app (.zero_extend n) [y] extTy
        let prod := Term.app Op.bvmul [xe, ye] extTy
        let maxVal := Term.prim (.bitvec (BitVec.allOnes n))
        let maxExt := Term.app (.zero_extend n) [maxVal] extTy
        Term.app Op.bvugt [prod, maxExt] .bool
      | _ => Term.app Op.and [] .bool
    some (app, .bool, ctx)
  -- UNegOverflow(x) = x != 0
  | .bv ⟨n, .UNegOverflow⟩ =>
    let app := fun (args : List Term) (_retTy : TermType) =>
      match args with
      | [x] =>
        let zero := Term.prim (.bitvec (BitVec.zero n))
        Term.app Op.not [Term.app Op.eq [x, zero] .bool] .bool
      | _ => Term.app Op.and [] .bool
    some (app, .bool, ctx)

  | _ => none

/-- The name `fn` is encoded as: for a monomorphized copy, the function its factory entry's
    mark records (`FuncAttr.monoCopyOf`), not one read off its name; otherwise `fn` itself.
    A copy that lost its mark is encoded as an uninterpreted function: weaker, never
    unsound. -/
def SMT.encodedOpName (factory : @Lambda.Factory CoreLParams) (fn : CoreIdent) : String :=
  ((factory[fn.name]?).bind (Strata.DL.Util.FuncAttr.findMonoCopyOf ·.attr)).getD fn.name

/-- The number of arguments the SMT encoding of operator `fn` takes. Arguments
    beyond it are applications of the function value it returns, encoded as
    array `select`s. Datatype constructors take one argument per field, testers
    and selectors take one; other operators take their declared inputs. -/
def SMT.Context.opArity (factory : @Lambda.Factory CoreLParams) (ctx : SMT.Context)
    (fn : CoreIdent) (fnty : LMonoTy) : Nat :=
  match ctx.datatypeFuns.get? (SMT.encodedOpName factory fn) with
  | some (.constructor, c) => c.args.length
  | some _ => 1
  | none =>
    match factory[fn.name]? with
    | some func => func.inputs.length
    | none => (LMonoTy.destructArrow fnty).length - 1

/-- Resolve a Core operator `fn` (of monomorphic type `fnty`) to its SMT builder.

    Returns the updated `SMT.Context` and pending-definition queue `pending`:
    for a user-defined factory function this only registers the `UF` and
    *schedules* a `PendingFnDef` (deferring body/axiom encoding); the queue is
    threaded through term encoding and drained later by `processPendingFnDefs`. -/
def toSMTOp (factory : @Lambda.Factory CoreLParams) (fn : CoreIdent) (fnty : LMonoTy) (ctx : SMT.Context)
  (pending : SMT.PendingFnQueue) :
  Except Format ((List Term → TermType → Term) × TermType × SMT.Context × SMT.PendingFnQueue) :=
  open LTy.Syntax in do
  -- Encode the type to ensure any datatypes are registered in the context
  let tys := LMonoTy.destructArrow fnty
  let outty := tys.getLast (by exact @LMonoTy.destructArrow_non_empty fnty)
  let intys := tys.take (tys.length - 1)
  -- Need to encode arg types also (e.g. for testers)
  let ctx := match LMonoTys.toSMTType intys ctx with
    | .ok (_, ctx') => ctx'
    | .error _ => ctx
  let (_, ctx) ← LMonoTy.toSMTType outty ctx
  -- The result after the operator's own arguments, which is a function value
  -- (an SMT array) when the operator returns one, e.g. a function-typed field.
  let (intys, outty) := LMonoTy.splitArrows (ctx.opArity factory fn fnty) fnty
  let (smt_outty, ctx) ← LMonoTy.toSMTType outty ctx

  let baseFn := SMT.encodedOpName factory fn
  match ctx.datatypeFuns.get? baseFn with
  | some (kind, c) =>
    let adtApp := fun (args : List Term) (retty : TermType) =>
        /-
        Note: testers use constructor, translated in `Op.mkName` to is-foo
        Selectors use full function name (Datatype..fieldName) for uniqueness.
        Unsafe selectors (e.g. List..head!) use the safe name (List..head).
        -/
        let name := match kind with
          | .selector => stripUnsafeDestructorSuffix baseFn
          | _ => c.name.name
        Term.app (.datatype_op kind name) args retty
    .ok (adtApp, smt_outty, ctx, pending)
  | none =>
    -- Not a constructor, tester, or destructor
    match factory[fn.name]? with
    | none => .error f!"Cannot find function {fn} in Strata Core's Factory!"
    | some func =>
      -- Built-in dispatch keys on the function a copy specializes (see above).
      let baseName := baseFn
      let coreOp := CoreOp.ofString baseName
      -- Only a function Core declares is a built-in operator: a user function whose name
      -- reads as one (`Bv7.Add`, `Bv08.Add`, `Bv8.Extract_7_0`) keeps its definition.
      let predefined :=
        if isNameInFactory baseName then corePredefinedOpToSMTOp coreOp ctx else none
      match predefined with
      | some (op, retty, ctx) => .ok (op, retty, ctx, pending)
      | none => do
      -- Under the array theory, a function marked as SMT-LIB's array operation
      -- (`FuncAttr.smtArrayOp`) is that operation on the array its map or set argument encodes
      -- as, so it goes to the theory instead of being declared and axiomatized. `storeBool b`
      -- takes two arguments where `store` takes three, so the stored Boolean is appended here.
      -- Only Core's factory sets the mark, on the five map and set operations of
      -- `AggregateTypesFactory`, and a monomorphized copy keeps it; the name of the function is
      -- not read.
      --
      -- The axioms for `Set.empty` and the binary set operations reference `Set.contains`,
      -- which is marked, so they remain consistent with the array encoding.
      match ctx.useArrayTheory, Strata.DL.Util.FuncAttr.findSmtArrayOp func.attr with
      | true, some .select => .ok (.app Op.select, smt_outty, ctx, pending)
      | true, some .store => .ok (.app Op.store, smt_outty, ctx, pending)
      | true, some (.storeBool b) =>
        .ok ((fun args ty => .app Op.store (args ++ [Term.bool b]) ty), smt_outty, ctx, pending)
      | _, _ =>
      if strExtraFuncNames.contains baseName then
        .error f!"SMT encoding: the string function {baseName} has no SMT encoding yet"
      else
        let formals := func.inputs.keys
        let formalStrs := formals.map (toString ∘ format)
        let (intys, outty) := LMonoTy.splitArrows func.inputs.length fnty
        let (smt_intys, ctx) ← LMonoTys.toSMTType intys ctx
        let bvs := formalStrs.zip smt_intys
        let (smt_outty, ctx) ← LMonoTy.toSMTType outty ctx
        let uf : UF := { id := (toString $ format fn), args := smt_intys, out := smt_outty }
        -- Lambda redexes (let-alias bindings such as Core's `have`; see
        -- `Strata/Transform/BetaReduce.lean`) are contracted by the
        -- `betaReduce` pipeline phase, and every other abstraction is lifted
        -- by `lambdaLift`, before encoding, so an abstraction here means a
        -- pipeline that skipped those phases.
        if func.body.any LExpr.hasAbs then
          .error f!"Cannot encode function '{func.name}' to SMT: \
                    its body contains a lambda expression. \
                    Lambda abstractions cannot be encoded to SMT. \
                    Consider marking the function as `inline`."
        else
          -- Defer encoding the function's definition (interpreted body and/or
          -- axioms). Those would require calling `toSMTTerm` on expressions
          -- drawn from the factory; schedule a `PendingFnDef` instead. Skip
          -- functions already committed.
          let pending := if ctx.committedFn uf then pending
            else pending.insert { fn := fn, uf := uf, fnty := fnty }
          .ok (.app (Op.uf uf), smt_outty, ctx, pending)

/-- Apply the function value `f` (an SMT array) to `args`, one `select` each. -/
def selectAll (f : Term) (args : List Term) : Term :=
  args.foldl (init := f) fun t a =>
    let codTy := match t.typeOf with
      | .constr "Array" [_, cod] => cod
      | ty => ty
    Term.app Op.select [t, a] codTy

/-- The uninterpreted function a free variable `f` of type `ty` denotes, with
    the argument types it takes: none for a first-order variable, every arrow
    argument for a function-typed one, which is applied as an SMT function. -/
def fvarToUF (f : CoreIdent) (ty : LMonoTy) (ctx : SMT.Context) :
    Except Format (UF × SMT.Context) := do
  let id := if (LMonoTy.destructArrow ty).length == 1 then f.name else toString (format f)
  if hasArrayIndexedByArray ctx.useArrayTheory ty then
    -- Its array sort would be indexed by an array, which cvc5 rejects: it is an
    -- uninterpreted function of its arguments instead, which can only be applied.
    let tys := LMonoTy.destructArrow ty
    let (smtIntys, ctx) ← LMonoTys.toSMTType tys.dropLast ctx
    let (smtOut, ctx) ← LMonoTy.toSMTType (tys.getLastD ty) ctx
    return ({ id, args := smtIntys, out := smtOut }, ctx)
  -- A function-typed free variable is one constant of its array sort: applied, partly or
  -- fully, it is `select`ed, and unapplied it is that array. So it needs no defining
  -- axiom, and a query that compares two of them has only arrays to reason about.
  let (smtTy, ctx) ← LMonoTy.toSMTType ty ctx
  return ({ id, args := [], out := smtTy }, ctx)

/-- Is `e` a free variable whose function value is an opaque constant (`fvarToUF`), or a
    conditional with such a branch? Decided from the types, without encoding `e`. -/
def hasOpaqueFunctionValue (useArrayTheory : Bool) : Core.CoreExpr → Bool
  | .read _ _ (some ty) => isFunctionType ty && hasArrayIndexedByArray useArrayTheory ty
  | .ite _ _ t f => hasOpaqueFunctionValue useArrayTheory t ||
      hasOpaqueFunctionValue useArrayTheory f
  | _ => false

/-- Encode operator `fn` used as a function value, i.e. not applied to the
    arguments `intys` it takes. `op` builds its application and `retty` is the
    type of that application. The value is a constant array `$__fn#<fn>`
    (`Core.NameMangling.fnValuePrefix`) that an axiom makes agree with `fn` at every
    argument. -/
def functionValueToSMT (fn : CoreIdent) (intys : LMonoTys) (op : List Term → TermType → Term)
    (retty : TermType) (ctx : SMT.Context) : Except Format (Term × SMT.Context) := do
  let (smtIntys, ctx) ← LMonoTys.toSMTType intys ctx
  let arrTy := smtIntys.foldr (fun dom cod => .constr "Array" [dom, cod]) retty
  let id := s!"{Core.NameMangling.fnValuePrefix}{Core.NameMangling.monoDelim}{toString $ format fn}"
  let uf : UF := { id, args := [], out := arrTy }
  let fnVal := Term.app (.uf uf) [] arrTy
  if ctx.ufs.contains uf then return (fnVal, ctx)
  let vars := smtIntys.mapIdx fun i ty => ({ id := s!"$__x{i}", ty } : TermVar)
  let varTerms := vars.map Term.var
  let lhs := selectAll fnVal varTerms
  let axm := Term.quant .all vars [[lhs]] (Factory.eq lhs (op varTerms retty))
  return (fnVal, (ctx.addUF uf).addAxiom axm)

mutual
/-- Encode a constant. A collection literal is encoded as the applications of the operators
    that build it (see `Core.litToOpExpr`): `mapConst` and `update` for a map, the first entry
    outermost, and `Sequence.empty` and `Sequence.build` for a sequence. A datatype value is
    encoded as its operator applied to its arguments. -/
def litToSMTTerm (factory : @Lambda.Factory CoreLParams) (c : LConst) (ctx : SMT.Context)
    (pending : SMT.PendingFnQueue) :
    Except Format (Term × SMT.Context × SMT.PendingFnQueue) :=
  match c with
  | .boolConst b => .ok (Term.bool b, ctx, pending)
  | .intConst i => .ok (Term.int i, ctx, pending)
  | .rationalConst r =>
    match StrataDDM.Decimal.fromRat r with
    | some d => .ok (Term.real d, ctx, pending)
    | none =>
      -- `r` has no terminating decimal expansion (e.g. `1/3`), so encode it as
      -- the exact real division `(/ num den)` rather than erroring.
      let num := Term.real (StrataDDM.Decimal.ofInt r.num)
      let den := Term.real (StrataDDM.Decimal.ofInt (Int.ofNat r.den))
      .ok (.app Op.rdiv [num, den] .real, ctx, pending)
  | .bitvecConst _ b => .ok (Term.bitvec b, ctx, pending)
  | .strConst .smt s => .ok (Term.string s, ctx, pending)
  | .strConst c _ => .error (noStrEncoding (.strOf c))
  | .mapConst k v d ⟨xs⟩ => do
    let kt := k.toMonoTy
    let vt := v.toMonoTy
    let (dT, ctx, pending) ← litToSMTTerm factory d ctx pending
    let (mk, mty, ctx, pending) ←
      toSMTOp factory (← collectionOpIdent factory "mapConst" [kt, vt])
        (.arrow vt (mapTy kt vt)) ctx pending
    -- The `update` operator depends only on the literal's types: resolve it once, and only
    -- when there is an entry.
    if xs.isEmpty then .ok (mk [dT] mty, ctx, pending) else
    litEntriesToSMTTerm factory kt vt (collectionOpIdent factory "update" [kt, vt]) (mk [dT] mty)
      xs ctx pending
  | .sequenceConst a ⟨xs⟩ => do
    let et := a.toMonoTy
    let (mk, sty, ctx, pending) ←
      toSMTOp factory (← collectionOpIdent factory "Sequence.empty" [et]) (seqTy et) ctx pending
    -- The `Sequence.build` operator depends only on the literal's types: resolve it once, and
    -- only when there is an element.
    if xs.isEmpty then .ok (mk [] sty, ctx, pending) else
    litElemsToSMTTerm factory et (collectionOpIdent factory "Sequence.build" [et]) (mk [] sty) xs
      ctx pending
  | .dataConst n as s ⟨xs⟩ => do
    let (argTs, ctx, pending) ← litArgsToSMTTerms factory xs ctx pending
    let (mk, rty, ctx, pending) ←
      toSMTOp factory ⟨n, ()⟩ (LMonoTy.mkArrow' s.toMonoTy (as.map (·.toMonoTy))) ctx pending
    .ok (mk argTs rty, ctx, pending)
/-- Encode the arguments of a datatype value, in order. -/
def litArgsToSMTTerms (factory : @Lambda.Factory CoreLParams) :
    List LConst → SMT.Context → SMT.PendingFnQueue →
    Except Format (List Term × SMT.Context × SMT.PendingFnQueue)
  | [], ctx, pending => .ok ([], ctx, pending)
  | x :: rest, ctx, pending => do
    let (xT, ctx, pending) ← litToSMTTerm factory x ctx pending
    let (restTs, ctx, pending) ← litArgsToSMTTerms factory rest ctx pending
    .ok (xT :: restTs, ctx, pending)
/-- Encode `base` updated with map entries, the first one outermost, with the `update`
    operator `upd` (`collectionOpIdent`), which fails only if an entry needs it. -/
def litEntriesToSMTTerm (factory : @Lambda.Factory CoreLParams) (kt vt : LMonoTy)
    (upd : Except Format CoreIdent) (base : Term) :
    List (LConst × LConst) → SMT.Context → SMT.PendingFnQueue →
    Except Format (Term × SMT.Context × SMT.PendingFnQueue)
  | [], ctx, pending => .ok (base, ctx, pending)
  | (key, x) :: rest, ctx, pending => do
    let (restT, ctx, pending) ← litEntriesToSMTTerm factory kt vt upd base rest ctx pending
    let (keyT, ctx, pending) ← litToSMTTerm factory key ctx pending
    let (xT, ctx, pending) ← litToSMTTerm factory x ctx pending
    let (updT, uty, ctx, pending) ←
      toSMTOp factory (← upd)
        (.arrow (mapTy kt vt) (.arrow kt (.arrow vt (mapTy kt vt)))) ctx pending
    .ok (updT [restT, keyT, xT] uty, ctx, pending)
/-- Encode `acc` with sequence elements appended in order, with the `Sequence.build` operator
    `bld` (`collectionOpIdent`), which fails only if an element needs it. -/
def litElemsToSMTTerm (factory : @Lambda.Factory CoreLParams) (et : LMonoTy)
    (bld : Except Format CoreIdent) (acc : Term) :
    List LConst → SMT.Context → SMT.PendingFnQueue →
    Except Format (Term × SMT.Context × SMT.PendingFnQueue)
  | [], ctx, pending => .ok (acc, ctx, pending)
  | x :: rest, ctx, pending => do
    let (xT, ctx, pending) ← litToSMTTerm factory x ctx pending
    let (bldT, bty, ctx, pending) ←
      toSMTOp factory (← bld)
        (.arrow (seqTy et) (.arrow et (seqTy et))) ctx pending
    litElemsToSMTTerm factory et bld (bldT [acc, xT] bty) rest ctx pending
end

mutual

@[expose]
def toSMTTerm (factory : @Lambda.Factory CoreLParams) (bvs : BoundVars) (e : Core.CoreExpr) (ctx : SMT.Context)
  (pending : SMT.PendingFnQueue)
  : Except Format (Term × SMT.Context × SMT.PendingFnQueue) := do
  match e with
  | .const _ c =>
    -- An ill-typed literal has type `bool` (`LConst.ty`), so its encoding would disagree
    -- with its type.
    if c.wt then litToSMTTerm factory c ctx pending
    else .error f!"Cannot encode the ill-typed literal {e}."
  | .op _ fn fnty =>
    match fnty with
    | none => .error f!"Cannot encode unannotated operation {fn}."
    | some fnty =>
      let (op, retty, ctx, pending) ← toSMTOp factory fn fnty ctx pending
      match LMonoTy.splitArrows (ctx.opArity factory fn fnty) fnty with
      | ([], _) => .ok (op [] retty, ctx, pending)
      | (intys, _) =>
        -- The value's array sort would be indexed by an array: refuse it here rather
        -- than emit a sort the solver rejects.
        if hasArrayIndexedByArray ctx.useArrayTheory fnty then
          throw (arrayIndexedByArrayError fnty (!hasArrayIndexedByArray false fnty))
        let (t, ctx) ← functionValueToSMT fn intys op retty ctx
        .ok (t, ctx, pending)

  | .bvar _ i =>
    if h: i < bvs.length
    then do
      let var := bvs[i]
      .ok ((TermVar.mk var.fst var.snd), ctx, pending)
    else .error f!"Bound variable index is out of bounds: {i}"

  | .read _ f ty =>
    match ty with
    | none => .error f!"Cannot encode unannotated free variable {e}"
    | some ty =>
      let (uf, ctx) ← fvarToUF f ty ctx
      if !uf.args.isEmpty then
        -- A variable whose array sort would be indexed by an array is applied as an
        -- uninterpreted function; used as a value, it is a constant of an opaque sort,
        -- unrelated to its applications. Every model of the program extends to one of
        -- the query, as when every function type was an opaque sort: comparing two such
        -- values gets a verdict, and an `unsat` answer stays sound.
        let sortName := "$__FunctionValue"
        let ctx := ctx.addSort { name := sortName, arity := 0 }
        let srt : TermType := .constr sortName []
        let cst : UF := { id := s!"{uf.id}$value", args := [], out := srt }
        return (.app (.uf cst) [] srt, ctx.addUF cst, pending)
      .ok (.app (.uf uf) [] uf.out, ctx.addUF uf, pending)

  | .abs _ _ _ _ =>
    .error f!"Cannot encode lambda expression to SMT. \
              Lambda abstractions must be eliminated (by the `lambdaLift` phase) \
              before SMT encoding.\n\
              Lambda: {e}"

  | .quant _ _ _ .none _ _ => .error f!"Cannot encode untyped quantifier {e}"
  | .quant _ qk name (.some ty) tr e =>
    let fvarNames := (e.collectFvarNames.map (·.name)).toArray
    -- Prefer the user-provided binder name; when absent, fall back to a
    -- depth-based `$__bv{N}` name (`N` = the binder's de Bruijn depth, i.e. the
    -- current binder-stack size). The `$__` prefix is reserved for internal use
    -- and cannot appear in user identifiers. `findUnique` (below) then resolves
    -- any residual clash against the names in scope, so the base need only be
    -- unique along a root-to-leaf binder path — which depth guarantees.
    let (baseName, startSuffix) :=
      if name.isEmpty then
        (s!"$__bv{bvs.length}", 1)
      else
        Strata.Name.breakDisambiguated name
    -- Check for clashes with existing bvars, fvars, sorts, datatypes, and fvars in body
    let usedNames := Std.HashSet.ofList (bvs.map (·.1) ++ ctx.ufs.toList.map (·.id) ++ fvarNames.toList
      ++ ctx.sorts.toList.map (·.name) ++ ctx.seenDatatypes.toList)
    let x := Strata.Name.findUnique baseName startSuffix usedNames
    let (ety, ctx) ← LMonoTy.toSMTType ty ctx
    -- Lower the Core trigger expression into `List (List Term)` pattern groups; leaf
    -- pattern terms are encoded with the binder `x` in scope.
    let trBvs := (x, ety) :: bvs
    let (trGroups, ctx, pending) ←
      match h : Core.triggerGroups? tr with
      | some gs =>
        encodeTriggerGroups factory trBvs (sizeOf tr) gs (Core.triggerGroups?_sizeOf_le h)
          [] [] ctx pending
      | none => .error f!"Unexpected trigger expression: {tr}"
    let (et, ctx, pending) ← toSMTTerm factory trBvs e ctx pending
    .ok (Factory.quant (convertQuantifierKind qk) x ety trGroups et, ctx, pending)
  | .eq _ e1 e2 =>
    let (e1t, ctx, pending) ← toSMTTerm factory bvs e1 ctx pending
    let (e2t, ctx, pending) ← toSMTTerm factory bvs e2 ctx pending
    .ok ((Factory.eq e1t e2t), ctx, pending)

  | .ite _ c t f =>
    let (ct, ctx, pending) ← toSMTTerm factory bvs c ctx pending
    let (tt, ctx, pending) ← toSMTTerm factory bvs t ctx pending
    let (ft, ctx, pending) ← toSMTTerm factory bvs f ctx pending
    .ok ((Factory.ite ct tt ft), ctx, pending)

  | .app _ fn arg =>
    appToSMTTerm factory bvs fn arg [] ctx pending
termination_by (sizeOf e, 1)
decreasing_by
  all_goals simp_wf
  all_goals (first | omega | term_by_mem)

/-- Encode an application `fn arg` (with already-encoded trailing arguments
    `acc`) to an SMT term.

    `fn`/`arg` are the two children of an `LExpr.app` node; splitting them out
    in the signature (rather than taking the whole `.app`) makes it a type-level
    invariant that this function is only ever called on applications, so there
    is no "not an application" fallthrough to handle. The head of the spine is
    reached by recursing on `fn`; `acc` accumulates the encoded arguments from
    right to left as the spine is peeled. -/
def appToSMTTerm (factory : @Lambda.Factory CoreLParams) (bvs : BoundVars) (fn arg : Core.CoreExpr)
  (acc : List Term) (ctx : SMT.Context)
  (pending : SMT.PendingFnQueue) :
  Except Format (Term × SMT.Context × SMT.PendingFnQueue) := do
  match fn, arg with
  -- Special case for indexed SMT operations. The loop bounds must be natural
  -- number literals. Partial evaluation reduces the index expressions to
  -- `.intConst` before SMT encoding *when the surrounding function is inlined*;
  -- a `re.loop` inside a non-inlined function body (encoded as a UF) can still
  -- carry symbolic indices, so we keep the explicit error for that case.
  | .app _ (.app _ (.op _ "Re.Loop" _) x) n1, n2 =>
    let (xt, ctx, pending) ← toSMTTerm factory bvs x ctx pending
    match n1, n2 with
    | .intConst _ n1i, .intConst _ n2i =>
      match Int.toNat? n1i, Int.toNat? n2i with
      | .some n1n, .some n2n =>
        .ok (.app (Op.re_loop n1n n2n) [xt] .regex, ctx, pending)
      | _, _ => .error f!"Natural numbers expected as indices for re.loop.\n\
                          Original expression: {(LExpr.app smtEncodingLoc fn arg).eraseTypes}"
    | _, _ => .error f!"Natural numbers expected as indices for re.loop.\n\
                        Original expression: {(LExpr.app smtEncodingLoc fn arg).eraseTypes}"

  | .app _ fn' e1, e2 => do
    let (e2t, ctx, pending) ← toSMTTerm factory bvs e2 ctx pending
    appToSMTTerm factory bvs fn' e1 (e2t :: acc) ctx pending

  | .op _ fn fnty, e1 => do
    match fnty with
    | none => .error f!"Cannot encode unannotated operation {fn}. \n\
                        Appears in expression: {LExpr.app smtEncodingLoc (LExpr.op smtEncodingLoc
                            fn fnty) e1}"
    | some fnty =>
      let (op, retty, ctx, pending) ← toSMTOp factory fn fnty ctx pending
      let (e1t, ctx, pending) ← toSMTTerm factory bvs e1 ctx pending
      let args := e1t :: acc
      let arity := ctx.opArity factory fn fnty
      if args.length < arity then
        .error f!"Cannot encode partial application of {fn} to SMT: \
                  it takes {arity} arguments but is applied to {args.length}. \n\
                  Appears in expression: \
                  {LExpr.app smtEncodingLoc (LExpr.op smtEncodingLoc fn fnty) e1}"
      else
        let (direct, extra) := args.splitAt arity
        .ok (selectAll (op direct retty) extra, ctx, pending)
  | .read _ fn (.some fnty), e1 => do
    let (uf, ctx) ← fvarToUF fn fnty ctx
    let (e1t, ctx, pending) ← toSMTTerm factory bvs e1 ctx pending
    let allArgs := e1t :: acc
    if allArgs.length < uf.args.length then
      -- Its function value is opaque (`fvarToUF`), so a partial application has no array to
      -- select from.
      throw f!"Cannot encode partial application of {fn} to SMT: its type '{fnty}' would be \
               an array indexed by an array, so it is encoded as an uninterpreted function \
               of its {uf.args.length} arguments, but is applied to {allArgs.length}."
    let (direct, extra) := allArgs.splitAt uf.args.length
    .ok (selectAll (Term.app (.uf uf) direct uf.out) extra, ctx.addUF uf, pending)
  -- A bound variable or a conditional of function type is a function value (an SMT
  -- array): apply it by `select`.
  | .bvar _ i, a => do
    let fnt ← if h : i < bvs.length then
        let var := bvs[i]
        pure (Term.var (TermVar.mk var.fst var.snd))
      else .error f!"Bound variable index is out of bounds: {i}"
    let (argt, ctx, pending) ← toSMTTerm factory bvs a ctx pending
    .ok (selectAll fnt (argt :: acc), ctx, pending)
  | .ite _ c t f, a => do
    let (ct, ctx, pending) ← toSMTTerm factory bvs c ctx pending
    if hasOpaqueFunctionValue ctx.useArrayTheory t ||
        hasOpaqueFunctionValue ctx.useArrayTheory f then
      -- A branch is a variable whose function value is an opaque constant, which can only
      -- be applied as its uninterpreted function: the application is pushed into the
      -- branches, `(if c then t else f)(a)` being `if c then t(a) else f(a)`.
      let (tt, ctx, pending) ← appToSMTTerm factory bvs t a acc ctx pending
      let (ft, ctx, pending) ← appToSMTTerm factory bvs f a acc ctx pending
      .ok (Factory.ite ct tt ft, ctx, pending)
    else
      -- Both branches are arrays: the conditional is one, applied once by `select`, with
      -- the argument encoded once.
      let (tt, ctx, pending) ← toSMTTerm factory bvs t ctx pending
      let (ft, ctx, pending) ← toSMTTerm factory bvs f ctx pending
      let (argt, ctx, pending) ← toSMTTerm factory bvs a ctx pending
      .ok (selectAll (Factory.ite ct tt ft) (argt :: acc), ctx, pending)
  | _, _ =>
    .error f!"Cannot encode .app expression {LExpr.app smtEncodingLoc fn arg}"
termination_by (sizeOf fn + sizeOf arg, 0)
decreasing_by
  all_goals simp_wf
  all_goals (first | omega | term_by_mem)

/-- Encode the pattern groups `gs` of a trigger, as `Core.triggerGroups?` reads them, in
    order. `cur` holds the encoded patterns of the group being encoded and `acc` the encoded
    groups, each last first. `bound` bounds the size of every pattern. -/
def encodeTriggerGroups (factory : @Lambda.Factory CoreLParams) (bvs : BoundVars)
    (bound : Nat) (gs : List (List Core.CoreExpr)) (h : ∀ g ∈ gs, ∀ t ∈ g, sizeOf t ≤ bound)
    (cur : List Term) (acc : List (List Term)) (ctx : SMT.Context)
    (pending : SMT.PendingFnQueue) :
    Except Format (List (List Term) × SMT.Context × SMT.PendingFnQueue) := do
  match gs, h with
  | [], _ => .ok (acc.reverse, ctx, pending)
  | [] :: gs', h =>
    encodeTriggerGroups factory bvs bound gs' (fun g hg => h g (List.mem_cons_of_mem _ hg))
      [] (cur.reverse :: acc) ctx pending
  | (t :: ts) :: gs', h =>
    have ht : sizeOf t ≤ bound := h (t :: ts) (.head _) t (.head _)
    let (tt, ctx, pending) ← toSMTTerm factory bvs t ctx pending
    encodeTriggerGroups factory bvs bound (ts :: gs')
      (fun g hg t' ht' => by
        rcases List.mem_cons.mp hg with hg | hg
        · subst hg; exact h (t :: _) (.head _) t' (List.mem_cons_of_mem _ ht')
        · exact h g (List.mem_cons_of_mem _ hg) t' ht')
      (tt :: cur) acc ctx pending
termination_by (bound, (gs.map (·.length + 1)).sum)
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [List.map_cons, List.sum_cons, List.length_cons])
  all_goals omega

end

/--
Encode a single deferred function `p`: encode its interpreted body (if any) and
its axioms to SMT `Term`s, returning the resolved
definition together with the (further) functions those terms reference.
`seen` holds the functions whose resolution is in progress or done.
-/
def resolveOnePendingFnDef (factory : @Lambda.Factory CoreLParams)
    (ctx : SMT.Context) (seen : Std.HashSet UF) (p : SMT.PendingFnDef) :
    Except Format (SMT.EncodedFnDef × SMT.Context × List SMT.PendingFnDef) :=
  open LTy.Syntax in do
  ctx.checkMonomorphic
  let some func := factory[p.fn.name]?
    | .error f!"Cannot find function {p.fn} in Strata Core's Factory!"

  let (intys, _) := LMonoTy.splitArrows func.inputs.length p.fnty
  let formals := func.inputs.keys
  let formalStrs := formals.map (toString ∘ format)

  -- Encode arg types (needed for both interpreted and uninterpreted paths).
  let (smt_intys, ctx) ← LMonoTys.toSMTType intys ctx
  let args := formalStrs.zip smt_intys |>.map fun (n, ty) => ({ id := n, ty } : TermVar)
  -- Encode the body (interpreted functions) or leave it uninterpreted.  A
  -- recursive function stays uninterpreted (its per-constructor axioms carry
  -- the definition) unless `recFnsAsDefineFunRec` is on, in which case its
  -- body is encoded like any other and emitted as `define-fun-rec`.
  let recAsDef := func.isRecursive && ctx.recFnsAsDefineFunRec && func.body.isSome
  let (body?, ctx, pending) ←
    if func.isRecursive && !recAsDef then
      .ok (none, ctx, ({} : SMT.PendingFnQueue))
    else match func.body with
    | none => .ok (none, ctx, ({} : SMT.PendingFnQueue))
    | some body =>
      -- Substitute the formals in the function body with appropriate `.bvar`s.
      -- Use substFvarsLifting to properly lift indices under binders.
      let bvs := args.map fun v => (v.id, v.ty)
      let bvars := (List.range formals.length).map (fun i => LExpr.bvar smtEncodingLoc i)
      let (body, ctx) := ctx.filterTriggers factory body
      let body := LExpr.substFvarsLifting body (formals.zip bvars)
      let (term, ctx, pending) ← toSMTTerm factory bvs body ctx {}
      .ok (some term, ctx, pending)

  -- A `define-fun-rec` may refer to itself and to functions emitted before it;
  -- a recursive callee that is not yet committed is resolved and committed
  -- before `p`. A recursive callee whose resolution is still in progress
  -- calls back into `p` (mutual recursion), which would need
  -- `define-funs-rec`. That is not supported yet: fail rather than emit an
  -- ill-formed query.
  if recAsDef then
    if let some d := pending.toList.find? (fun d =>
        d.uf != p.uf && seen.contains d.uf && !ctx.committedFn d.uf
        && (factory[d.fn.name]?.map (·.isRecursive)).getD false) then
      throw f!"recursiveFnsAsDefineFunRec: '{p.fn}' and '{d.fn}' are mutually \
               recursive; define-funs-rec is not supported yet."
  -- Encode the function's axioms (recursive-function axioms are pre-computed by
  -- `Core.generateRecursiveAxioms` and carried in `func.axioms`).  All types
  -- are monomorphic post-`MonomorphizeFunctions`, so no type-variable
  -- substitution is needed to encode them.
  let (axiomTermsRev, ctx, pending) ← func.axioms.foldlM
    (init := (([] : List Term), ctx, pending))
    (fun (axs, ctx, pending) (ax : Core.CoreExpr) => do
      let (ax, ctx) := ctx.filterTriggers factory ax
      let (axiom_term, ctx, pending) ← toSMTTerm factory [] ax ctx pending
      .ok (axiom_term :: axs, ctx, pending))
  .ok ({ id := p.uf.id, args, out := p.uf.out, body?, axioms := axiomTermsRev.reverse,
         isRec := recAsDef },
       ctx, pending.toList)

/--
Resolve and commit the transitive closure of deferred function definitions
to `SMT.Context`.
The fuel is set to factory.toArray.size + pending.length, which is enough to
visit all bodies and axioms. It is used to make the termination proof easier.
-/
def processPendingFnDefsAux (factory : @Lambda.Factory CoreLParams) (fuel : Nat)
    (ctx : SMT.Context) (seen : Std.HashSet UF)
    (pending : List SMT.PendingFnDef) :
    Except Format SMT.Context := do
  match pending with
  | [] => .ok ctx
  | p :: rest =>
    -- Skip functions already committed to `ctx` or already in progress.
    if ctx.committedFn p.uf || seen.contains p.uf then
      processPendingFnDefsAux factory fuel ctx seen rest
    else
      match fuel with
      | 0 => .error f!"Ran out of fuel resolving SMT function definitions \
                       (cycle or factory larger than expected) at '{p.fn}'."
      | fuel + 1 =>
        -- Mark `p` in progress *before* encoding so a self/mutual reference in
        -- its body or axioms does not re-schedule it.
        let seen := seen.insert p.uf
        let (rdef, ctx, deps) ← resolveOnePendingFnDef factory ctx seen p
        -- Commit the dependencies discovered while encoding `p` first, so they
        -- are committed before `p` (callee-before-caller), then commit `p`.
        let ctx ← processPendingFnDefsAux factory fuel ctx seen deps
        let ctx := ctx.addResolvedFnDef rdef
        processPendingFnDefsAux factory fuel ctx seen rest
termination_by (fuel, pending.length)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Resolve and commit all deferred function definitions in `pending` to `ctx`.
    The initial fuel covers the factory size (each function is committed at most
    once). -/
def processPendingFnDefs (factory : @Lambda.Factory CoreLParams)
    (ctx : SMT.Context) (pending : SMT.PendingFnQueue) : Except Format SMT.Context := do
  ctx.checkMonomorphic
  processPendingFnDefsAux factory (factory.toArray.size + pending.size) ctx {} pending.toList

/-- Encode `es` in order, each with its ill-formed trigger groups dropped, and return the
    dropped groups with the metadata of their quantifiers. -/
def toSMTTermsWithDrops (factory : @Lambda.Factory CoreLParams) (es : List (Core.CoreExpr))
    (ctx : SMT.Context) (pending : SMT.PendingFnQueue) :
    Except Format ((List Term) × SMT.Context × SMT.PendingFnQueue ×
      List (ExpressionMetadata × TriggerProblem)) := do
  ctx.checkMonomorphic
  go es ctx pending #[] []
where
  go (es : List (Core.CoreExpr)) (ctx : SMT.Context) (pending : SMT.PendingFnQueue)
     (acc : Array Term) (drops : List (ExpressionMetadata × TriggerProblem)) :
     Except Format ((List Term) × SMT.Context × SMT.PendingFnQueue ×
       List (ExpressionMetadata × TriggerProblem)) := do
    match es with
    | [] => return (acc.toList, ctx, pending, drops)
    | e :: erest =>
      let (e, ds, ctx) := ctx.filterTriggersWithDrops factory e
      let (et, ctx, pending) ← toSMTTerm factory [] e ctx pending
      go erest ctx pending (acc.push et) (drops ++ ds)

/-- `toSMTTermsWithDrops` without the dropped groups. -/
def toSMTTerms (factory : @Lambda.Factory CoreLParams) (es : List (Core.CoreExpr))
    (ctx : SMT.Context) (pending : SMT.PendingFnQueue) :
    Except Format ((List Term) × SMT.Context × SMT.PendingFnQueue) := do
  let (ts, ctx, pending, _) ← toSMTTermsWithDrops factory es ctx pending
  return (ts, ctx, pending)

/--
A variable definition to be emitted as `define-fun` in SMT-LIB.
Contains the variable name, its SMT type, and the encoded body term.
-/
structure VarDefinition where
  name : String
  ty : Strata.SMT.TermType
  body : Term

/--
A variable declaration to be emitted as `declare-fun` in SMT-LIB.
Contains the variable name and its SMT type.
-/
structure VarDeclaration where
  name : String
  ty : Strata.SMT.TermType

/-! ### Per-item encoding workers -/

/-- Encode one plain assumption entry. Lambda redexes in assumption/obligation
    terms (e.g. an argument-value precondition modelled as
    `(fun _ : string => true)(arg)`) are contracted by the `betaReduce`
    pipeline phase; a redex reaching `appToSMTTerm`'s catch-all here would
    fail with "Cannot encode .app expression". -/
def SMT.encodeAssumptionItem (factory : @Lambda.Factory CoreLParams)
    (e : Core.CoreExpr) (ctx : SMT.Context) (pending : SMT.PendingFnQueue) :
    Except Format
      (Term × SMT.Context × SMT.PendingFnQueue × List (ExpressionMetadata × TriggerProblem)) := do
  let (e, drops, ctx) := ctx.filterTriggersWithDrops factory e
  let (t, ctx, pending) ← Core.toSMTTerm factory [] e ctx pending
  .ok (t, ctx, pending, drops)

/-- Encode one distinctness group entry into a single `distinct` assertion. SMT-LIB's
    `distinct` takes two or more terms, so a group of fewer expressions, which holds
    trivially, is encoded as `true`. -/
def SMT.encodeDistinctItem (factory : @Lambda.Factory CoreLParams)
    (es : List (Core.CoreExpr)) (ctx : SMT.Context) (pending : SMT.PendingFnQueue) :
    Except Format
      (Term × SMT.Context × SMT.PendingFnQueue × List (ExpressionMetadata × TriggerProblem)) := do
  let (ts, ctx, pending, drops) ← Core.toSMTTermsWithDrops factory es ctx pending
  match ts with
  | _ :: _ :: _ => .ok (Term.app (.core .distinct) ts .bool, ctx, pending, drops)
  | _ => .ok (Term.bool true, ctx, pending, drops)

/-- Encode one variable-definition entry (`init name ty (.det e)`), emitted by
    callers as `define-fun`. -/
def SMT.encodeVarDefItem (factory : @Lambda.Factory CoreLParams)
    (item : CoreIdent × Expression.Ty × Core.CoreExpr)
    (ctx : SMT.Context) (pending : SMT.PendingFnQueue) :
    Except Format (VarDefinition × SMT.Context × SMT.PendingFnQueue ×
      List (ExpressionMetadata × TriggerProblem)) := do
  let (name, ty, rhs) := item
  if h : ty.isMonoType then
    let (smtTy, ctx) ← LMonoTy.toSMTType (ty.toMonoType h) ctx
    let (rhs, drops, ctx) := ctx.filterTriggersWithDrops factory rhs
    let (rhsTerm, ctx, pending) ← Core.toSMTTerm factory [] rhs ctx pending
    .ok ({ name := name.name, ty := smtTy, body := rhsTerm }, ctx, pending, drops)
  else
    .error f!"SMT encoding: variable definition '{name.name}' has non-monomorphic type"

/-- Encode one variable-declaration entry (`init name ty .nondet`), emitted by
    callers as `declare-fun`. Declarations have no body, so they schedule no
    deferred functions and need not thread the pending queue. -/
def SMT.encodeVarDeclItem (item : CoreIdent × Expression.Ty) (ctx : SMT.Context) :
    Except Format (VarDeclaration × SMT.Context) := do
  let (name, ty) := item
  if h : ty.isMonoType then
    let (smtTy, ctx) ← LMonoTy.toSMTType (ty.toMonoType h) ctx
    .ok ({ name := name.name, ty := smtTy }, ctx)
  else
    .error f!"SMT encoding: variable declaration '{name.name}' has non-monomorphic type"

---------------------------------------------------------------------

/-- Convert an expression of type LExpr to a String representation in SMT-Lib syntax, for testing.
    Outputs variable declarations followed by the assertion of the encoded term. -/
def toSMTCommandsWithAssert (e : Core.CoreExpr)
  (factory : @Lambda.Factory CoreLParams := Core.Factory) (ctx : SMT.Context := SMT.Context.default)
  : IO String := do
  let (e, ctx) := ctx.filterTriggers factory e
  let smtctx := toSMTTerm factory [] e ctx {}
  match smtctx with
  | .error e => return e.pretty
  | .ok (smt, _, _) =>
    let b ← IO.mkRef { : IO.FS.Stream.Buffer }
    let solver ← Solver.bufferWriter b
    let (encoded, _) ← (((Encoder.encodeTerm smt).run EncoderState.init).run).run solver
    match encoded with
    | .error err => return toString err
    | .ok (enc, _) =>
      let (asserted, _) ← ((Solver.assert enc).run).run solver
      match asserted with
      | .error err => return toString err
      | .ok () =>
        let contents ← b.get
        if h: contents.data.IsValidUTF8
        then return String.fromUTF8 contents.data h
        else return "Converting SMT Term to bytes produced an invalid UTF-8 sequence."

/-- Whether a term is a real literal (top-level only). -/
def smtTermIsReal : Strata.SMT.Term → Bool
  | .prim (.real _) => true
  | _               => false

/-- The rational a model term spells, if it is one: `(/ p q)` over numeric literals `p`
    and `q ≠ 0` (how a solver prints a non-integral real), or `(- r)` over such a
    rational. -/
def smtTermRational? : Strata.SMT.Term → Option Rat
  | .app (.core (.uf uf)) [p, q] _ =>
    if uf.id != "/" then none else do
      let q ← literal q
      if q == 0 then none else return (← literal p) / q
  | .app (.core (.uf uf)) [r] _ => if uf.id == "-" then (smtTermRational? r).map (- ·) else none
  | _ => none
where
  /-- The value of a numeric literal. -/
  literal : Strata.SMT.Term → Option Rat
    | .prim (.int i) => some i
    | .prim (.real d) => some d.toRat
    | _ => none

/--
Convert an `SMT.Term` back to a Core `LExpr` (best-effort, partial inverse of `toSMTTerm`).

Handles:
- Primitives: bool, int, real, bitvec, string
- Rationals `(/ p q)` (`smtTermRational?`), as real literals
- UF applications (free variables, constructors, uninterpreted functions)
- Datatype constructors/selectors/testers

Falls back to rendering the term as a free variable with its string representation
for any unsupported term shape.

`constructorNames` is the set of known datatype constructor names.  When a
bare `SMT.Term.var` matches a constructor name (zero-argument constructor
such as `Nil`), the result uses `.op` instead of `.read` so that the
counterexample formatter can distinguish constructors from plain variables
and render them with the correct Core data structure.
-/
def smtTermToLExpr (t : Strata.SMT.Term)
    (constructorNames : Std.HashSet String := {}) : Core.CoreExpr :=
  match t with
  | .prim (.bool b)       => .boolConst smtModelLoc b
  | .prim (.int i)        => .intConst smtModelLoc i
  | .prim (.real d)       => .rationalConst smtModelLoc d.toRat
  | .prim (.bitvec b)     => .bitvecConst smtModelLoc _ b
  | .prim (.string s)     => .strConst smtModelLoc s
  | .var v                =>
    -- Zero-arg constructors arrive as plain variables from the SMT solver.
    -- Mark them with `.op` so the formatter can emit `Name()`.
    if constructorNames.contains v.id then
      .op smtModelLoc v.id none
    else
      .read smtModelLoc (coreValueName v.id) none
  | .app (.core (.uf uf)) args _retTy =>
    match smtTermRational? t with
    | some r => .rationalConst smtModelLoc r
    | none =>
    -- Constructor names use `.op` so the formatter can distinguish them
    -- from plain variables (e.g., `Nil` constructor must not be .read).
    --
    -- The model parser folds `(- <literal>)` into a negative literal, so a
    -- unary `-` reaches here only over a non-literal argument. Core has no `-`
    -- production, so map it to `Int.Neg`/`Real.Neg` to keep models
    -- re-parseable; such a term is not a value (see `smtTermIsValue`).
    let fnExpr : Core.CoreExpr :=
      match uf.id, args with
      | "-", [arg] => .op smtModelLoc (if smtTermIsReal arg then "Real.Neg" else "Int.Neg") none
      | _, _ =>
        if constructorNames.contains uf.id then
          .op smtModelLoc uf.id none
        else
          -- An abstract value arrives as a zero-argument UF named after its sort.
          .read smtModelLoc (coreValueName uf.id) none
    args.foldl (fun acc arg => .app smtModelLoc acc (smtTermToLExpr arg constructorNames)) fnExpr
  | .app (.datatype_op _kind name) args _retTy =>
    let fnExpr : Core.CoreExpr := .op smtModelLoc name none
    args.foldl (fun acc arg => .app smtModelLoc acc (smtTermToLExpr arg constructorNames)) fnExpr
  | .app op args _ =>
    -- Generic fallback for other ops: render as op name applied to args
    let opName := op.mkName
    let fnExpr : Core.CoreExpr := .op smtModelLoc opName none
    args.foldl (fun acc arg => .app smtModelLoc acc (smtTermToLExpr arg constructorNames)) fnExpr
  | .none _ty             => .op smtModelLoc "none" none
  | .some inner           => .app smtModelLoc (.op smtModelLoc "some" none) (smtTermToLExpr inner
      constructorNames)
  | .quant _ _ _ _        =>
    -- Quantifiers in model values are unusual; fall back to string repr
    let s := match Strata.SMTDDM.termToString t with
             | .ok s => s | .error _ => repr t |>.pretty
    .read smtModelLoc s none

/--
Extract the set of datatype constructor names from an `SMT.Context`.
-/
def SMT.Context.getConstructorNames (ctx : SMT.Context) : Std.HashSet String :=
  ctx.datatypeFuns.fold (init := {}) fun acc name (kind, _) =>
    if kind == .constructor then acc.insert name else acc

/--
Decide whether an `SMT.Term` from a solver model is a *recognized value* — a
term whose lift to `LExpr` (via `smtTermToLExpr`) lands on an interpretable
value rather than one of that lift's lossy catch-alls.

`true` exactly when the term is either
- a primitive value (`.prim`: bool/int/real/bitvec/string), or
- a rational (`smtTermRational?`), or
- a datatype constructor application: `.app (.core (.uf {id})) args` with
  `id ∈ constructorNames` and every argument itself a value.

Everything else is `false`: a real (uninterpreted-function) value, an
uninterpreted-sort element, an array value, a `.some`/`.none` option wrapper, a
`.quant`, a `.var` (even a zero-arg constructor arrives as `.var`; the model
parser used here does not emit `.var`, so this is conservatively non-value), and
any UF application whose head is not a known constructor or whose arguments are
not all values.

This is the value discriminator the VC check uses to decide which model
bindings may enter the evaluation environment; it mirrors, term-for-term, where
`smtTermToLExpr` produces something the evaluator cannot soundly consume. -/
def smtTermIsValue (t : Strata.SMT.Term)
    (constructorNames : Std.HashSet String := {}) : Bool :=
  match t with
  | .prim _ => true
  | t@(.app (.core (.uf uf)) args _retTy) =>
    (smtTermRational? t).isSome || constructorNames.contains uf.id &&
      args.attach.all (fun ⟨a, _⟩ => smtTermIsValue a constructorNames)
  | _ => false
termination_by sizeOf t
decreasing_by all_goals (first | omega | term_by_mem)

/-- The largest model value, in term nodes, that `convertModelWithValues` translates. A solver
    shares a repeated subterm through `let`, and the model reader keeps that sharing
    (`translateFromDDMTermToUntyped`), so a short answer can denote a value whose tree is
    exponentially larger; translating or printing such a value walks the whole tree. -/
def modelValueNodeLimit : Nat := 10000

/-- The name `convertModelWithValues` gives a value larger than `modelValueNodeLimit`: an unbound
    variable, so the value is not liftable and prints as this name (`|<value too large>|`). -/
def modelValueTooLarge : String := "<value too large>"

/-- `n` minus the number of term nodes of `t`, or `none` when `t` has more than `n` nodes. It
    visits at most `n + 1` nodes, so it is fast on a term whose tree is exponentially larger
    than its shared representation. -/
def smtTermBudget (n : Nat) (t : Strata.SMT.Term) : Option Nat :=
  match n with
  | 0 => none
  | n + 1 =>
    match t with
    | .app _ args _ => args.attach.foldlM (fun k ⟨a, _⟩ => smtTermBudget k a) n
    | .some t => smtTermBudget n t
    | .quant _ _ tr body => do
      let n ← tr.attach.foldlM (fun k ⟨g, _⟩ =>
        g.attach.foldlM (fun k ⟨trm, _⟩ => smtTermBudget k trm) k) n
      smtTermBudget n body
    | _ => some n
termination_by sizeOf t
decreasing_by all_goals (first | omega | term_by_mem)

/-- Does `t` have at most `n` term nodes? -/
def smtTermFitsIn (n : Nat) (t : Strata.SMT.Term) : Bool := (smtTermBudget n t).isSome

/--
Convert a model map from `SMT.Term` values to `LExpr` values, together with a
per-binding `value?` flag (see `smtTermIsValue`).

The conversion is total: every entry yields an `LExpr` via `smtTermToLExpr`; under a node limit
`limit` (the lift passes `modelValueNodeLimit`), a value of more term nodes yields the variable
named `modelValueTooLarge`, flagged as no value. The `Bool` is `true` iff the source `SMT.Term`
is a recognized value, and is computed in the same traversal.

`constructorNames` allows zero-argument constructors (which the SMT solver
returns as plain variables) to be distinguished from ordinary variables (.read)
-/
def convertModelWithValues (model : Imperative.SMT.Model Expression.Ident)
    (constructorNames : Std.HashSet String := {}) (limit : Option Nat := none)
    : List (Expression.Ident × Core.CoreExpr × Bool) :=
  model.map fun (id, t) =>
    if limit.all (smtTermFitsIn · t) then
      (id, smtTermToLExpr t constructorNames, smtTermIsValue t constructorNames)
    else (id, .read smtModelLoc ⟨modelValueTooLarge, ()⟩ none, false)

/--
Convert a model map from `SMT.Term` values to `LExpr` values,
so that model values can be displayed using Core's expression formatter.

`constructorNames` allows zero-argument constructors (which the SMT solver
returns as plain variables) to be distinguished from ordinary variables (.read)
-/
def convertModel (model : Imperative.SMT.Model Expression.Ident)
    (constructorNames : Std.HashSet String := {})
    : List (Expression.Ident × Core.CoreExpr) :=
  model.map fun (id, t) => (id, smtTermToLExpr t constructorNames)

/-- The names the SMT context `ctx` declares as uninterpreted constants (functions with no
    argument). -/
def SMT.nullaryUFNames (ctx : SMT.Context) : Std.HashSet String :=
  ctx.ufs.toArray.foldl (fun s uf => if uf.args.isEmpty then s.insert uf.id else s) {}

/-- The type of the program constant `name` a counterexample reports: a function of `factory`
    with no argument, no type argument and no body, that is no datatype constructor, whose
    type is not a function type, and that
    is among `declared`, the names the solver query declares as uninterpreted constants
    (`SMT.nullaryUFNames`), so that the solver can be asked for its value. A built-in constant
    such as the empty sequence is encoded as a term of a theory, and is not one. A constant of
    a function type is left out, like a variable of a function type: SMT-LIB's `get-value`
    takes only terms of a value sort. -/
def SMT.uninterpretedConstantTy (factory : @Lambda.Factory CoreLParams)
    (declared : Std.HashSet String) (name : String) : Option LMonoTy :=
  if !declared.contains name then none else
  match factory[name]? with
  | some f =>
    if f.inputs.isEmpty && f.typeArgs.isEmpty && f.body.isNone && !f.isConstr &&
        (LMonoTy.isArrow f.output).isNone then
      some f.output
    else none
  | none => none

/-- Backward-compatible alias. -/
@[deprecated convertModel (since := "2026-04-03")] abbrev convertCounterEx := @convertModel

/-! ## Shared-prefix obligation encoder

Encodes an env's obligations in arrival order, encoding each
`PathConditionEntry` of their `assumptions` once, instead of re-encoding
every obligation's full `assumptions` from scratch.

The incremental machinery is the `Imperative.PathConditionsFold` fold; this
section instantiates it (`smtEncodingFold`): the checkpoint `σ` is an
`SMTCheckpoint` (the accumulated `SMT.Context`), the per-frame output `ω` is an
`SMTEncodedPathCondition` (each entry's encoded term or deferred error, plus the
factory-function definitions that term depends on), and the step is
`encodePathConditionEntry`. Per obligation, `encodeObligationToSMT` encodes
whichever of the obligation's `assumptions` the state has not already encoded,
then *snapshots* the obligation: it reads the obligation's complete
`EncodeResult` out of the shared state without writing anything back, so the
goal never enters the shared state.

The state holds the full, unpruned `assumptions`, so entries stay shared
across obligations that prune different irrelevant axioms or leave out
different unread definitions. An entry's term, any encoding error, its
definition dependencies and the trigger groups dropped from it are attributed to
that entry, so `snapshotObligation` selects only the entries an obligation keeps,
an assumption or distinctness fact by its label (`prunedLabels`) and a variable
definition by its variable's name (`unreadDefs`), two separate sets: a pruned
entry's term is never asserted or defined, its error is never surfaced, its
definitions are never drained, and its dropped trigger groups are never counted.
For these four mechanisms the result matches
a from-scratch encoding of the pruned obligation.

Declarations are the exception: encoding an entry registers the sorts and
free-variable UFs it mentions in the shared `SMT.Context` by side effect
(first mention wins), with no per-entry attribution. A pruned entry's
registrations therefore remain in the context and are emitted as `declare-sort`
/ `declare-fun` lines a pruned-first encoding would not contain. These are
semantically inert (solvers treat unused declarations as no-ops; verification
results are unaffected).

See `SMTEncoderProps.lean` for `encodeRun_eq_reference`: threading one
state across an env's obligations produces exactly the results of encoding
each obligation independently from scratch. -/

/-- The encoder's checkpoint: the accumulated `SMT.Context`. -/
structure SMTCheckpoint where
  ctx : SMT.Context

/-- One entry's complete, self-contained encoding contribution: either the
    encoded term together with the factory-function definitions it depends on
    (its own fresh `PendingFnQueue`), or the encoding error.

    Deferring the error into the output — rather than failing the fold — lets
    `snapshotObligation` surface it only for obligations that keep the entry's
    label; capturing the per-entry queue lets the drain be seeded from kept
    entries alone. -/
structure EncodedEntry where
  label : String
  result : Except Format (Term × SMT.PendingFnQueue)
  /-- The trigger groups the encoder dropped from the entry, with the metadata of their
      quantifiers. -/
  dropped : List (ExpressionMetadata × TriggerProblem) := []

/-- The encoded contributions of one frame, one list per `PathConditionEntry`
    kind, each reversed for O(1) accumulation.

    Assumptions and distincts are label-prunable, so each is stored as an
    `EncodedEntry` whose error is deferred. Variable definitions/declarations
    are program variables, so they are stored eagerly; a `varDef` additionally
    carries its definition dependencies. -/
structure SMTEncodedPathCondition where
  assumptionsRev : List EncodedEntry := []
  distinctsRev : List EncodedEntry := []
  varDefsRev : List (VarDefinition × SMT.PendingFnQueue) := []
  varDeclsRev : List VarDeclaration := []
  /-- The trigger groups the encoder dropped from each variable definition that has some, by
      variable name. -/
  varDefDroppedRev : List (String × List (ExpressionMetadata × TriggerProblem)) := []
  /-- The length of `varDefDroppedRev`. -/
  varDefDroppedCount : Nat := 0

/-- Encode one `PathConditionEntry` against the accumulated context
    (`current.ctx`), returning the updated `SMTCheckpoint` and `out` extended
    with the entry's contribution. Serves as the step function of the
    incremental fold.

    Each entry is encoded against a *fresh* PendingFnQueue, so the returned queue
    is exactly this entry's direct factory-function references.
    Assumption/distinct encoding errors are deferred into the output and leave
    the checkpoint unchanged; they become fatal only if a snapshot keeps
    the entry's label. -/
def encodePathConditionEntry (factory : @Lambda.Factory CoreLParams) (current : SMTCheckpoint)
    (out : SMTEncodedPathCondition) (e : PathConditionEntry Expression) :
    Except Format (SMTCheckpoint × SMTEncodedPathCondition) := do
  match e with
  | .assumption label expr _ =>
    match SMT.encodeAssumptionItem factory expr current.ctx {} with
    | .ok (t, ctx, pending, dropped) =>
      let entry : EncodedEntry := { label, result := .ok (t, pending), dropped }
      .ok ({ ctx }, { out with assumptionsRev := entry :: out.assumptionsRev })
    | .error err =>
      let entry : EncodedEntry := { label, result := .error err }
      .ok (current, { out with assumptionsRev := entry :: out.assumptionsRev })
  | .distinct label exprs =>
    match SMT.encodeDistinctItem factory exprs current.ctx {} with
    | .ok (t, ctx, pending, dropped) =>
      let entry : EncodedEntry := { label, result := .ok (t, pending), dropped }
      .ok ({ ctx }, { out with distinctsRev := entry :: out.distinctsRev })
    | .error err =>
      let entry : EncodedEntry := { label, result := .error err }
      .ok (current, { out with distinctsRev := entry :: out.distinctsRev })
  | .varDecl name ty (.det rhs) =>
    let (d, ctx, pending, dropped) ← SMT.encodeVarDefItem factory (name, ty, rhs) current.ctx {}
    let (varDefDroppedRev, varDefDroppedCount) :=
      if dropped.isEmpty then (out.varDefDroppedRev, out.varDefDroppedCount)
      else ((d.name, dropped) :: out.varDefDroppedRev, out.varDefDroppedCount + 1)
    .ok ({ ctx }, { out with varDefsRev := (d, pending) :: out.varDefsRev, varDefDroppedRev,
                             varDefDroppedCount })
  | .varDecl name ty .nondet =>
    let (d, ctx) ← SMT.encodeVarDeclItem (name, ty) current.ctx
    .ok ({ ctx }, { out with varDeclsRev := d :: out.varDeclsRev })

/-- The SMT instantiation of the `PathConditionsFold` backend: each
    `PathConditionEntry` is encoded to an SMT term against an `SMTCheckpoint`,
    accumulating per-frame `SMTEncodedPathCondition`s. -/
def smtEncodingFold (factory : @Lambda.Factory CoreLParams) :
    Fold Format SMTCheckpoint SMTEncodedPathCondition Expression where
  stepEntry := encodePathConditionEntry factory
  emptyOutput := {}

/-- The SMT encoder's fold state: the generic
    `Imperative.PathConditions.FoldState` instantiated at the SMT backend's
    checkpoint and output types. -/
abbrev SMTEncodeState := FoldState SMTCheckpoint SMTEncodedPathCondition Expression

/-! ## Per-obligation snapshots

The fold state holds entry encodings shared by many obligations. A *snapshot*
builds one obligation's SMT query from it. The state is left untouched for
the next obligation.

Snapshots are built in two stages. `EncodeResult.Assembly` is the
goal-independent part: the kept entries' terms and drain seed. It depends
only on the fold state's `frames`, so it is memoizable. `Assembly.finish`
then folds in the obligation's goal and drains its definition dependencies. -/

/-- One obligation's encoded SMT query. -/
structure EncodeResult where
  /-- Terms to assert: kept distincts, then kept assumptions. -/
  assumptions : List Term
  /-- Variable definitions (emitted as `define-fun`). -/
  varDefs : List VarDefinition
  /-- Variable declarations (emitted as `declare-fun`). -/
  varDecls : List VarDeclaration
  /-- The encoded goal term. -/
  goal : Term
  /-- The context after draining the definitions the terms depend on. -/
  ctx : SMT.Context
  /-- Encoding statistics for this obligation. -/
  stats : Statistics
  /-- The trigger groups the encoder dropped from the kept entries and the goal, with the
      metadata of their quantifiers. -/
  droppedTriggerGroups : List (ExpressionMetadata × TriggerProblem) := []

/-- The context `r`'s query is declared from. With `removeDatatypes`, it
    declares only the datatypes that the query's text mentions and the
    datatypes their constructor fields use. The text is the kept assumptions,
    the goal, the variable declarations and definitions, and the functions
    and axioms of the context, which every emitter declares in full.
    Emission relies on the kept set containing every datatype the emitted
    query mentions and every field type of each kept datatype, and on every
    datatype being declared when `reachable` gives up. -/
-- TODO: prove this closure property.
def EncodeResult.declaredCtx (r : EncodeResult) (removeDatatypes : Bool) :
    SMT.Context := Id.run do
  if !removeDatatypes then return r.ctx
  let ctx := r.ctx
  let mut used := r.assumptions.foldl (fun acc t => t.addSortNames acc)
    (r.goal.addSortNames {})
  for d in r.varDefs do
    used := d.body.addSortNames (d.ty.addSortNames used)
  for d in r.varDecls do
    used := d.ty.addSortNames used
  for uf in ctx.ufs.toArray do
    used := uf.out.addSortNames (uf.args.foldl TermType.addSortNames used)
  for f in ctx.ifs.toArray do
    used := f.args.foldl TermVar.addSortNames used
    used := f.body.addSortNames (f.out.addSortNames used)
  for ax in ctx.axms.toArray do
    used := ax.addSortNames used
  let seen := ctx.seenDatatypes
  let fieldTypes := fun d => match ctx.datatypes.getType d with
    | some dt => dt.fieldTypeRefs.filter seen.contains
    | none => []
  -- `used` holds SMT-LIB sort names; `seen` holds Core datatype names.
  match Strata.Worklist.reachable (seen.toList.filter (used.contains <| smtSortName ·))
      fieldTypes seen.size with
  | some kept => return { ctx with seenDatatypes := kept }
  | none => return ctx

/-- The goal-independent stage of an `EncodeResult`: the kept entries' terms
    and drain seed, assembled from the frame list. -/
structure EncodeResult.Assembly where
  distincts : List Term
  assumptions : List Term
  varDefs : List VarDefinition
  varDecls : List VarDeclaration
  /-- Seed queue from the kept entries and varDefs (goal's queue not yet folded in). -/
  keptSeed : SMT.PendingFnQueue
  /-- The trigger groups the encoder dropped from the kept entries. -/
  dropped : List (ExpressionMetadata × TriggerProblem)

/-- Assemble the entries kept: an assumption or distinctness fact when
    `keepLabel` holds of its label, a variable definition when `keepDef` holds of
    its variable's name. Their deferred results are forced (a kept entry's
    encoding error surfaces here; a dropped entry's never does). Emission order:
    newest frame first, in-frame program order. -/
def EncodeResult.Assembly.ofFramesKept (keepLabel keepDef : String → Bool)
    (frames : List (Imperative.PathConditions.PathConditionFrame
      SMTCheckpoint SMTEncodedPathCondition Expression)) :
    Except Format EncodeResult.Assembly := do
  let keptDistincts ← (frames.flatMap fun f =>
    f.output.distinctsRev.reverse.filterMap fun e =>
      if keepLabel e.label then some e.result else none).mapM id
  let keptAssumptions ← (frames.flatMap fun f =>
    f.output.assumptionsRev.reverse.filterMap fun e =>
      if keepLabel e.label then some e.result else none).mapM id
  let varDefsWithPending := frames.flatMap fun f =>
    f.output.varDefsRev.reverse.filter fun d => keepDef d.1.name
  -- Seed the drain from only the definitions the kept terms depend on;
  -- `processPendingFnDefs` rediscovers the transitive closure.
  let seedQueues : List SMT.PendingFnQueue :=
    keptAssumptions.map (·.2) ++ keptDistincts.map (·.2)
      ++ varDefsWithPending.map (·.2)
  let keptSeed : SMT.PendingFnQueue :=
    seedQueues.foldl (fun acc q => q.toList.foldl (·.insert ·) acc) ({} : SMT.PendingFnQueue)
  let dropped := frames.flatMap fun f =>
    (f.output.distinctsRev.reverse ++ f.output.assumptionsRev.reverse).flatMap
      (fun e => if keepLabel e.label then e.dropped else []) ++
    f.output.varDefDroppedRev.reverse.flatMap fun (x, ds) => if keepDef x then ds else []
  .ok { distincts := keptDistincts.map (·.1),
        assumptions := keptAssumptions.map (·.1),
        varDefs := varDefsWithPending.map (·.1),
        varDecls := frames.flatMap fun f => f.output.varDeclsRev.reverse,
        keptSeed, dropped }

/-! ## Withholding set extensionality

The extensionality axiom of `Set.contains` is triggered on its witness `Set#diff`, a term
only the axiom builds, so a query that carries it is usually `unknown` under e-matching where
it would otherwise be `sat`. It is withheld from a
query in which it cannot matter: one where every term of a `Set` sort occurs as an argument
of a `Set` operation whose axioms fix the membership of its result from the membership of
its set arguments (`setMembershipArgs`), or as a branch of an `ite` in such a position. A
term of a `Set` sort in such a position may be built by any symbol that takes no set, such
as a variable, and no term may have a sort that holds sets (a map of sets, a datatype with
a set field) without being a set. A model of such a query, quotiented by "same members", is a
model of the same query that is extensional: every symbol taking or returning a set
respects the quotient, and no equality between sets occurs. So a counterexample found
without the axiom is one with it. Any other occurrence of a set (an equality between sets,
an argument of another function, a map of sets, a datatype with a set field) keeps the
axiom. The test is syntactic and conservative: a query it rejects keeps the axiom. -/

/-- Whether `ty` is the SMT sort of a Core `Set` under the default encoding. -/
def isSetSort : TermType → Bool
  | .constr id [_] => id == smtSortName "Set"
  | _ => false

/-- Whether `ax` is the extensionality axiom of `Set.contains`: `∀ a b : Set T. _ ⇒ a = b`,
    triggered on a copy of `Set#diff`, which only that axiom mentions. A user axiom of the
    same shape is not triggered on `Set#diff`, so it is never taken for it. -/
def isSetExtensionalityAxiom (factory : @Lambda.Factory CoreLParams) : Term → Bool
  | .quant .all [a, b] [[.app (.core (.uf uf)) [.var a'', .var b''] _]]
      (.app (.core .implies) [_, .app (.core .eq) [.var a', .var b'] _] _) =>
    SMT.encodedOpName factory ⟨uf.id, ()⟩ == "Set#diff" &&
      isSetSort a.ty && a == a' && b == b' && a == a'' && b == b''
  | _ => false

/-- The number of leading arguments of `op` that are sets in a membership position: the set
    arguments of the `Set` operations whose axioms fix the membership of their result from
    the membership of their set arguments (both of `union`, `intersect` and `difference`,
    the first of `contains`, `insert` and `remove`, whose second is an element; `empty`
    takes none), and none for any other operation. -/
def setMembershipArgs (factory : @Lambda.Factory CoreLParams) (uf : UF) : Nat :=
  match SMT.encodedOpName factory ⟨uf.id, ()⟩ with
  | "Set.union" | "Set.intersect" | "Set.difference" => 2
  | "Set.contains" | "Set.insert" | "Set.remove" => 1
  | _ => 0

mutual
/-- Whether every term of a `Set` sort in `t` is in a membership position (see above), and
    no term has a sort that may hold sets without being a set of non-sets (`holdsSet`). `ok`
    says whether `t` itself is in a membership position; `setArgs` counts the membership
    positions among an operation's arguments (`setMembershipArgs`). -/
def setsOnlyInMembershipPositions (setArgs : UF → Nat) (holdsSet : TermType → Bool)
    (ok : Bool) : Term → Bool
  | .app op args ty =>
    (!isSetSort ty || ok) && !holdsSet ty &&
    match op, args with
    | .core (.uf uf), args =>
      setsOnlyInMembershipPositionsList setArgs holdsSet (setArgs uf) args
    | .core .ite, c :: rest =>
      setsOnlyInMembershipPositions setArgs holdsSet false c &&
        setsOnlyInMembershipPositionsList setArgs holdsSet (if ok then 2 else 0) rest
    | _, args => setsOnlyInMembershipPositionsList setArgs holdsSet 0 args
  | .quant _ vs _ body =>
    vs.all (fun v => !holdsSet v.ty) &&
      setsOnlyInMembershipPositions setArgs holdsSet false body
  | .some t => setsOnlyInMembershipPositions setArgs holdsSet false t
  | t => (!isSetSort t.typeOf || ok) && !holdsSet t.typeOf

/-- `setsOnlyInMembershipPositions` on every term of a list, the first `n` of which are in a
    membership position. -/
def setsOnlyInMembershipPositionsList (setArgs : UF → Nat) (holdsSet : TermType → Bool)
    (n : Nat) : List Term → Bool
  | [] => true
  | t :: ts =>
    setsOnlyInMembershipPositions setArgs holdsSet (n > 0) t &&
      setsOnlyInMembershipPositionsList setArgs holdsSet (n - 1) ts
end

/-- Whether a value of SMT sort `ty` may hold a set: `ty` has a set sort, or one that holds
    sets, among its arguments (a set of sets, a map of sets), or is a datatype with a field
    whose type mentions `Set` or, transitively, another such datatype (`holding`, computed
    once with the datatype registry, `SMT.Datatypes.setHolding`). Such a sort has its own equality, which the
    solver does not tie to the members of the sets it holds, so a query with a term of that
    sort keeps the axiom. -/
def sortHoldsSet (holding : Std.HashSet String) : TermType → Bool
  | .constr id args =>
    args.attach.any (fun ⟨a, _⟩ => isSetSort a || sortHoldsSet holding a) ||
    holding.contains (coreSortName id)
  | .option t => isSetSort t || sortHoldsSet holding t
  | .prim _ => false

mutual
/-- `t` with the variables `σ` maps replaced by their terms. Only for terms without binders
    that capture them, such as the body of the extensionality axiom. -/
def substVarsNoBinders (σ : List (TermVar × Term)) : Term → Term
  | .var v => ((σ.find? (·.1 == v)).map (·.2)).getD (.var v)
  | .app op args ty => .app op (substVarsNoBindersList σ args) ty
  | .some t => .some (substVarsNoBinders σ t)
  | t => t

/-- `substVarsNoBinders` on every term of a list. -/
def substVarsNoBindersList (σ : List (TermVar × Term)) : List Term → List Term
  | [] => []
  | t :: ts => substVarsNoBinders σ t :: substVarsNoBindersList σ ts
end

mutual
/-- The pairs of terms of a `Set` sort that `t` equates or distinguishes outside any
    quantifier, newest first onto `acc`. -/
def setComparisons (acc : List (Term × Term)) : Term → List (Term × Term)
  | .app (.core .eq) [a, b] _ =>
    let acc := if isSetSort a.typeOf then (a, b) :: acc else acc
    setComparisonsList (setComparisonsList acc [a]) [b]
  | .app (.core .distinct) args _ =>
    let acc := match args.head? with
      | some a => if isSetSort a.typeOf then
          (args.zipIdx.flatMap fun (x, i) => (args.drop (i + 1)).map ((x, ·))).reverse ++ acc
        else acc
      | none => acc
    setComparisonsList acc args
  | .app _ args _ => setComparisonsList acc args
  | .some t => setComparisons acc t
  | _ => acc

/-- `setComparisons` over a list of terms. -/
def setComparisonsList (acc : List (Term × Term)) : List Term → List (Term × Term)
  | [] => acc
  | t :: ts => setComparisonsList (setComparisons acc t) ts
end

/-- The instance of the extensionality axiom `ax` (`∀ a b. body`) at the sets `x` and `y`,
    when they have its set sort. -/
def setExtensionalityInstance (ax : Term) (x y : Term) : Option Term :=
  match ax with
  | .quant .all [a, b] _ body =>
    if x.typeOf == a.ty && y.typeOf == b.ty then
      some (substVarsNoBinders [(a, x), (b, y)] body)
    else none
  | _ => none

/-- `ctx` without the extensionality axiom of `Set.contains` when no term of `terms`, of the
    bodies of `ctx`'s interpreted functions, or of `ctx`'s other axioms uses a set outside
    a membership position (see above), and the bodies `defBodies` of the query's variable
    definitions do so only at their top. Otherwise `ctx` with, besides the axiom, its
    instances at each pair of sets that `terms` and `defBodies` equate or distinguish outside
    a quantifier.
    Each instance follows from the axiom, so it only adds a consequence; it puts in the
    query the `Set#diff` term the axiom is triggered on. An instance mentions the query's
    variables, so a solver must be told them before the axioms. -/
def SMT.Context.withholdSetExtensionality (factory : @Lambda.Factory CoreLParams)
    (ctx : SMT.Context) (terms : List Term) (defBodies : List Term := []) : SMT.Context :=
  if !ctx.axms.toList.any (isSetExtensionalityAxiom factory) then ctx else
  let others := ctx.axms.toList.filter (!isSetExtensionalityAxiom factory ·)
  let all := terms ++ others ++ ctx.ifs.toList.map (·.body)
  let holdsSet := sortHoldsSet ctx.datatypes.setHolding
  let check := setsOnlyInMembershipPositions (setMembershipArgs factory) holdsSet
  -- A variable definition is a macro: its body stands wherever the variable occurs, and
  -- every occurrence is checked where it occurs, so the body itself is checked in a
  -- membership position. `t := ite(b, s, u)` read only through `Set.contains` withholds.
  if all.all (check false) && defBodies.all (check true) then
    { ctx with axms := .ofArrayUnchecked others.toArray }
  else
    let exts := ctx.axms.toList.filter (isSetExtensionalityAxiom factory)
    let pairs := (setComparisonsList [] (terms ++ defBodies)).reverse
    pairs.foldl (init := ctx) fun ctx (x, y) =>
      exts.foldl (init := ctx) fun ctx ax =>
        match setExtensionalityInstance ax x y with
        | some inst => ctx.addAxiom inst
        | none => ctx

/-! ## Sending the extensionality of sets that are only compared

The extensionality axiom of `Set.contains` at `T` is an axiom of the copy of `Set.contains`
at `T`, which a query gets when one of its terms applies that copy. A query over sets of type
`Set T` that never asks for their members (two sets compared, a set given to a user function,
a datatype with a set field) would miss it, and the solver could give two sets with the same
members different values: five pairwise distinct sets of booleans would be consistent,
although only four exist. So a query that mentions the sort of `Set T` gets the copy at `T`,
which `MonomorphizeFunctions` makes for every `Set` type the program mentions, and with it
the axiom, which `withholdSetExtensionality` then drops where it cannot matter. Under the
array encoding a set is an array, extensional by itself, and `Set.contains` is `select`, so
nothing is added. -/

/-- The copies of `Set.contains` in `factory` (`FuncAttr.monoCopyOf`), with their types. -/
def setContainsCopies (factory : @Lambda.Factory CoreLParams) : List (CoreIdent × LMonoTy) :=
  factory.toArray.toList.filterMap fun f =>
    if Strata.DL.Util.FuncAttr.findMonoCopyOf f.attr == some "Set.contains" then
      some (f.name, f.inputs.values.foldr LMonoTy.arrow f.output)
    else none

/-- Whether `t` matches `ty`, a type variable of `ty` matching any type. -/
def lMonoTyMatches : LMonoTy → LMonoTy → Bool
  | _, .ftvar _ => true
  | .tcons n as, .tcons n' bs =>
    n == n' && as.length == bs.length &&
      (as.zip bs).attach.all fun ⟨(a, b), _⟩ => lMonoTyMatches a b
  | t, ty => t == ty
termination_by t _ => t
decreasing_by
  have hz := List.of_mem_zip ‹_›
  simp_wf
  have hlt := List.sizeOf_lt_of_mem hz.1
  omega

/-- Whether `t` matches `ty` or one of its arguments (`lMonoTyMatches`). A field type of a
    polymorphic datatype mentions its type parameters, which match any instance. -/
def lMonoTyContains (t : LMonoTy) : LMonoTy → Bool
  | ty@(.tcons _ args) => lMonoTyMatches t ty || args.attach.any fun ⟨a, _⟩ => lMonoTyContains t a
  | ty => lMonoTyMatches t ty

mutual
/-- `acc` with the set sorts (`isSetSort`) among `ty` and the sorts it is built from. -/
def setSortsOfType (acc : Std.HashSet TermType) : TermType → Std.HashSet TermType
  | .prim _ => acc
  | .option ty => setSortsOfType acc ty
  | .constr id args =>
    let acc := if isSetSort (.constr id args) then acc.insert (.constr id args) else acc
    setSortsOfTypes acc args

/-- `setSortsOfType` over a list of sorts. -/
def setSortsOfTypes (acc : Std.HashSet TermType) : List TermType → Std.HashSet TermType
  | [] => acc
  | ty :: tys => setSortsOfTypes (setSortsOfType acc ty) tys
end

mutual
/-- `acc` with the set sorts among the sorts of the subterms and bound variables of `t`
    (the sorts `Term.anyType` visits). -/
def setSortsOfTerm (acc : Std.HashSet TermType) : Term → Std.HashSet TermType
  | .prim x => setSortsOfType acc (Term.prim x).typeOf
  | .var v => setSortsOfType acc v.ty
  | .none ty => setSortsOfType acc (.option ty)
  | .some t => setSortsOfTerm (setSortsOfType acc (.option t.typeOf)) t
  | .app _ args ty => setSortsOfTerms (setSortsOfType acc ty) args
  | .quant _ vs trs body =>
    setSortsOfTermss (setSortsOfTerm (setSortsOfTypes acc (vs.map (·.ty))) body) trs

/-- `setSortsOfTerm` over a list of terms. -/
def setSortsOfTerms (acc : Std.HashSet TermType) : List Term → Std.HashSet TermType
  | [] => acc
  | t :: ts => setSortsOfTerms (setSortsOfTerm acc t) ts

/-- `setSortsOfTerms` over a list of lists of terms. -/
def setSortsOfTermss (acc : Std.HashSet TermType) : List (List Term) → Std.HashSet TermType
  | [] => acc
  | ts :: tss => setSortsOfTermss (setSortsOfTerms acc ts) tss
end

/-- The set sorts the query of `ctx` with the terms `terms` and the variables of sorts
    `varTys` mentions in a term, a declared or defined function or an axiom, collected in
    one pass. -/
def SMT.Context.querySetSorts (ctx : SMT.Context) (terms : List Term)
    (varTys : List TermType) : Std.HashSet TermType :=
  let acc := setSortsOfTerms (setSortsOfTypes {} varTys) terms
  let acc := ctx.ufs.toList.foldl (fun acc uf => setSortsOfTypes acc (uf.out :: uf.args)) acc
  let acc := ctx.ifs.toList.foldl (fun acc f =>
    setSortsOfTerm (setSortsOfTypes acc (f.out :: f.args.map (·.ty))) f.body) acc
  setSortsOfTerms acc ctx.axms.toList

/-- Whether a datatype the query of `ctx` uses has a field whose type mentions the Core type
    `ty`. -/
def SMT.Context.datatypeFieldsMention (ctx : SMT.Context) (ty : LMonoTy) : Bool :=
  ctx.seenDatatypes.toList.any fun d => match ctx.datatypes.getType d with
    | some dt => dt.constrs.any fun c => c.args.any fun (_, fty) => lMonoTyContains ty fty
    | none => false

/-- `ctx` with the copy of `Set.contains` at every `T` whose `Set T` sort the query of `ctx`
    with the terms `terms` and the variables of sorts `varTys` mentions (`querySetSorts`, or
    a field of a datatype it uses), and the definitions the copies need. The axiom of a copy
    at a set sort `T = Set U` mentions the sort of `Set U`, so this repeats while it adds a
    copy, at most once per copy. -/
def SMT.Context.addSetContainsCopies (factory : @Lambda.Factory CoreLParams)
    (ctx : SMT.Context) (terms : List Term) (varTys : List TermType) :
    Except Format SMT.Context :=
  if ctx.useArrayTheory then .ok ctx else
  let copies := setContainsCopies factory
  -- A program without sets has no copies, and its queries are not walked.
  if copies.isEmpty then .ok ctx else
  go copies (copies.length + 1) ctx
where
  /-- Add the copies of `copies` the query of `ctx` needs, `fuel` rounds at most. -/
  go (copies : List (CoreIdent × LMonoTy)) : Nat → SMT.Context → Except Format SMT.Context
    | 0, ctx => .ok ctx
    | fuel + 1, ctx => do
      let mentioned := ctx.querySetSorts terms varTys
      let (ctx', pending) ← copies.foldlM (init := (ctx, ({} : SMT.PendingFnQueue)))
        fun (ctx', pending) (fn, fnty) => do
          let sTy :: _ := LMonoTy.destructArrow fnty | .ok (ctx', pending)
          let .ok (s, c) := LMonoTy.toSMTType sTy ctx' | .ok (ctx', pending)
          if !(mentioned.contains s || ctx.datatypeFieldsMention sTy) then
            return (ctx', pending)
          let (_, _, c, pending) ← toSMTOp factory fn fnty c pending
          return (c, pending)
      if pending.toList.isEmpty then .ok ctx
      else go copies fuel (← processPendingFnDefs factory ctx' pending)

/-- Complete an assembly into an `EncodeResult`: fold the goal's definition
    dependencies onto the seed, drain, and package. `ctx` is the context the
    goal was encoded against. -/
def EncodeResult.Assembly.finish (factory : @Lambda.Factory CoreLParams)
    (asm : EncodeResult.Assembly) (goalTerm : Term) (goalPending : SMT.PendingFnQueue)
    (goalDropped : List (ExpressionMetadata × TriggerProblem))
    (ctx : SMT.Context) : Except Format EncodeResult := do
  let seed := goalPending.toList.foldl (·.insert ·) asm.keptSeed
  let ctx ← processPendingFnDefs factory ctx seed
  let terms := goalTerm :: asm.distincts ++ asm.assumptions ++ asm.varDefs.map (·.body)
  let ctx ← ctx.addSetContainsCopies factory terms
    (asm.varDefs.map (·.ty) ++ asm.varDecls.map (·.ty))
  let ctx := ctx.withholdSetExtensionality factory
    (goalTerm :: asm.distincts ++ asm.assumptions) (asm.varDefs.map (·.body))
  let stats : Statistics := ({} : Statistics)
    |>.increment s!"{Evaluator.Stats.smtProofObligation_numAssumptions}"
        (asm.distincts.length + asm.assumptions.length)
  let dropped := goalDropped ++ asm.dropped
  let stats := stats.increment s!"{Evaluator.Stats.smtDroppedTriggerGroups}" dropped.length
  .ok { assumptions := asm.distincts ++ asm.assumptions,
        varDefs := asm.varDefs, varDecls := asm.varDecls,
        goal := goalTerm, ctx, stats, droppedTriggerGroups := dropped }

/-- Build one obligation's `EncodeResult` from `st` without writing back:
    encode the goal against `st.current`, assemble the entries kept (those whose
    label is not in `prunedLabels`, the definitions whose variable is not in
    `unreadDefs`), finish. -/
def snapshotObligation (factory : @Lambda.Factory CoreLParams) (st : SMTEncodeState)
    (goal : Expression.Expr) (prunedLabels : List String) (unreadDefs : Std.HashSet String) :
    Except Format EncodeResult := do
  -- Obligation-specific fork: encode the goal against a fresh queue, capturing
  -- the goal's own definition dependencies.
  let (goal, goalDropped, ctx) := st.current.ctx.filterTriggersWithDrops factory goal
  let (goalTerm, ctx, goalPending) ← Core.toSMTTerm factory [] goal ctx {}
  -- Emission-time pruning: O(1) membership.
  let pruned : Std.HashSet String :=
    prunedLabels.foldl (fun acc l => acc.insert l) ∅
  let asm ← EncodeResult.Assembly.ofFramesKept (fun l => !pruned.contains l)
    (fun x => !unreadDefs.contains x) st.frames
  asm.finish factory goalTerm goalPending goalDropped ctx

/-! ## Assembling a growing frame

A state that only ever grows by `Fold.appendEntry`, as the incremental back end's sessions do,
has a single frame, whose outputs gain the new entries' contributions at their heads. Its
assembly keeping every entry is then the previous one with the new contributions appended, so
`EncodeResult.HeldAssembly` keeps it as the frame grows, and a snapshot of such a state assembles
only what the frame gained since the last one (`snapshotHeld`). -/

/-- `EncodeResult.Assembly.ofFramesKept` keeping every entry of one frame, kept as the frame
    grows (`extend`): the encoded terms and definitions of the frame's entries, newest first,
    the first encoding error among its distinctness facts and among its assumptions, the
    drain seeds of its assumptions, distinctness facts and definitions, each in entry order, and
    the trigger groups the encoder dropped from its distinctness facts, assumptions and
    definitions, newest entry first. -/
structure EncodeResult.HeldAssembly where
  distinctsRev : List Term := []
  assumptionsRev : List Term := []
  varDefsRev : List VarDefinition := []
  varDeclsRev : List VarDeclaration := []
  /-- How many entries of each kind the frame held when it was last added here. -/
  distinctCount : Nat := 0
  assumptionCount : Nat := 0
  varDefCount : Nat := 0
  varDeclCount : Nat := 0
  distinctError : Option Format := none
  assumptionError : Option Format := none
  assumptionSeed : SMT.PendingFnQueue := {}
  distinctSeed : SMT.PendingFnQueue := {}
  varDefSeed : SMT.PendingFnQueue := {}
  distinctDroppedRev : List (List (ExpressionMetadata × TriggerProblem)) := []
  assumptionDroppedRev : List (List (ExpressionMetadata × TriggerProblem)) := []
  varDefDroppedRev : List (List (ExpressionMetadata × TriggerProblem)) := []
  /-- The frame's `varDefDroppedCount` when it was last added here. -/
  varDefDroppedCount : Nat := 0

/-- Add the contributions of `added`, the entries the frame whose output is `out` gained since it
    was last added here, in order. They are the heads of `out`'s lists. -/
def EncodeResult.HeldAssembly.extend (h : EncodeResult.HeldAssembly)
    (out : SMTEncodedPathCondition) (added : List (PathConditionEntry Expression)) :
    EncodeResult.HeldAssembly := Id.run do
  let (nd, na, nv, nc) := added.foldl (init := (0, 0, 0, 0)) fun (nd, na, nv, nc) e =>
    match e with
    | .distinct .. => (nd + 1, na, nv, nc)
    | .assumption .. => (nd, na + 1, nv, nc)
    | .varDecl _ _ (.det _) => (nd, na, nv + 1, nc)
    | .varDecl _ _ .nondet => (nd, na, nv, nc + 1)
  let addEntries (terms : List Term) (err : Option Format) (seed : SMT.PendingFnQueue)
      (dropped : List (List (ExpressionMetadata × TriggerProblem)))
      (new : List EncodedEntry) : List Term × Option Format × SMT.PendingFnQueue ×
        List (List (ExpressionMetadata × TriggerProblem)) :=
    new.foldl (init := (terms, err, seed, dropped)) fun (terms, err, seed, dropped) e =>
      let dropped := if e.dropped.isEmpty then dropped else e.dropped :: dropped
      match e.result with
      | .ok (t, q) => (t :: terms, err, q.toList.foldl (·.insert ·) seed, dropped)
      | .error m => (terms, err <|> some m, seed, dropped)
  let (distinctsRev, distinctError, distinctSeed, distinctDroppedRev) := addEntries
    h.distinctsRev h.distinctError h.distinctSeed h.distinctDroppedRev
    (out.distinctsRev.take nd).reverse
  let (assumptionsRev, assumptionError, assumptionSeed, assumptionDroppedRev) := addEntries
    h.assumptionsRev h.assumptionError h.assumptionSeed h.assumptionDroppedRev
    (out.assumptionsRev.take na).reverse
  -- The definitions with dropped groups the frame gained are the heads of its
  -- `varDefDroppedRev`.
  let varDefDroppedRev := (out.varDefDroppedRev.take
    (out.varDefDroppedCount - h.varDefDroppedCount)).reverse.foldl
    (fun ds (_, d) => d :: ds) h.varDefDroppedRev
  let (varDefsRev, varDefSeed) := (out.varDefsRev.take nv).reverse.foldl
    (init := (h.varDefsRev, h.varDefSeed)) fun (defs, seed) (d, q) =>
      (d :: defs, q.toList.foldl (·.insert ·) seed)
  return { distinctsRev, assumptionsRev, varDefsRev,
           varDeclsRev := (out.varDeclsRev.take nc).reverse.foldl (fun ds d => d :: ds)
             h.varDeclsRev,
           distinctCount := h.distinctCount + nd, assumptionCount := h.assumptionCount + na,
           varDefCount := h.varDefCount + nv, varDeclCount := h.varDeclCount + nc,
           distinctError, assumptionError, assumptionSeed, distinctSeed, varDefSeed,
           distinctDroppedRev, assumptionDroppedRev, varDefDroppedRev,
           varDefDroppedCount := out.varDefDroppedCount }

/-- The assembly: `ofFramesKept` keeping every entry of the frame. A distinctness fact's
    encoding error is reported before an assumption's, as `ofFramesKept` forces the distinctness
    facts first. -/
def EncodeResult.HeldAssembly.toAssembly (h : EncodeResult.HeldAssembly) :
    Except Format EncodeResult.Assembly := do
  if let some e := h.distinctError then .error e
  if let some e := h.assumptionError then .error e
  -- The seed `ofFramesKept` builds inserts the assumptions' queues, then the distinctness
  -- facts', then the definitions', each element unless its key is in already.
  let keptSeed := h.varDefSeed.toList.foldl (·.insert ·)
    (h.distinctSeed.toList.foldl (·.insert ·) h.assumptionSeed)
  -- `ofFramesKept` lists the dropped groups of the distinctness facts, then of the
  -- assumptions, then of the definitions, each in entry order.
  let dropped := (h.distinctDroppedRev.reverse ++ h.assumptionDroppedRev.reverse ++
    h.varDefDroppedRev.reverse).flatten
  .ok { distincts := h.distinctsRev.reverse, assumptions := h.assumptionsRev.reverse,
        varDefs := h.varDefsRev.reverse, varDecls := h.varDeclsRev.reverse, keptSeed, dropped }

/-- `snapshotObligation` pruning nothing, for a state with one frame that `held` holds every entry
    of: the goal is encoded against the state as there, and the assembly is `held`'s. -/
def snapshotHeld (factory : @Lambda.Factory CoreLParams) (st : SMTEncodeState)
    (held : EncodeResult.HeldAssembly) (goal : Expression.Expr) : Except Format EncodeResult := do
  let (goal, goalDropped, ctx) := st.current.ctx.filterTriggersWithDrops factory goal
  let (goalTerm, ctx, goalPending) ← Core.toSMTTerm factory [] goal ctx {}
  let asm ← held.toAssembly
  asm.finish factory goalTerm goalPending goalDropped ctx

/-- Advance the fold over the obligation's `assumptions` (encoding only what
    the state has not already encoded), then `snapshotObligation` for its goal.
    Returns the result and the advanced state. -/
def encodeObligationToSMT (factory : @Lambda.Factory CoreLParams) (st : SMTEncodeState)
    (ob : Imperative.ProofObligation Expression) (prunedLabels : List String := [])
    (unreadDefs : Std.HashSet String := {}) :
    Except Format (EncodeResult × SMTEncodeState) := do
  -- `assumptions` lists its PathConditions newest first; the fold runs oldest first.
  let st ← ((smtEncodingFold factory).advance ob.assumptions.reverse).exec st
  let r ← snapshotObligation factory st ob.obligation prunedLabels unreadDefs
  .ok (r, st)

/-! ## Pointer-memoized snapshot assembly

Unpruned, the assembly depends only on the frame list, and adjacent
obligations usually share the identical list — so a single-slot
`Strata.PtrCache.PtrCache1` captures the reuse and a miss merely recomputes.
Pruning keeps a different entry subset per obligation, so pruned obligations
reassemble each time. -/

/-- Flatten the frames' per-kind outputs into one obligation's `Assembly`,
    keeping every entry. A named def so `PtrCache1` can memoize it. -/
def EncodeResult.Assembly.ofFrames
    (frames : List (Imperative.PathConditions.PathConditionFrame
      SMTCheckpoint SMTEncodedPathCondition Expression)) :
    Except Format EncodeResult.Assembly :=
  EncodeResult.Assembly.ofFramesKept (fun _ => true) (fun _ => true) frames

/-- `encodeObligationToSMT` with the assembly memoized by the frame list's
    pointer address. Pruned or sliced obligations delegate to `encodeObligationToSMT`,
    which is also available for callers without a cache to thread. -/
def encodeObligationToSMTCached (factory : @Lambda.Factory CoreLParams) (st : SMTEncodeState)
    (ob : Imperative.ProofObligation Expression) (prunedLabels : List String)
    (unreadDefs : Std.HashSet String)
    (cache : Strata.PtrCache.PtrCache1 EncodeResult.Assembly.ofFrames) :
    Except Format (EncodeResult × SMTEncodeState ×
      Strata.PtrCache.PtrCache1 EncodeResult.Assembly.ofFrames) := do
  if prunedLabels.isEmpty && unreadDefs.isEmpty then
    let st ← ((smtEncodingFold factory).advance ob.assumptions.reverse).exec st
    -- Encode the goal before assembling the entries: if both fail, the
    -- goal's error is reported.
    let (goal, goalDropped, ctx) := st.current.ctx.filterTriggersWithDrops factory ob.obligation
    let (goalTerm, ctx, goalPending) ← Core.toSMTTerm factory [] goal ctx {}
    -- Miss continuation as an explicit lambda so the assembly runs only on a
    -- miss.
    let k : Strata.PtrCache.PtrCache1M EncodeResult.Assembly.ofFrames st.frames :=
      fun c => (⟨EncodeResult.Assembly.ofFrames st.frames, rfl⟩, c)
    let (res, cache) := (Strata.PtrCache.evalPtrCache1 st.frames k).run cache
    let asm ← res.output
    let r ← asm.finish factory goalTerm goalPending goalDropped ctx
    .ok (r, st, cache)
  else
    let (r, st) ← encodeObligationToSMT factory st ob prunedLabels unreadDefs
    .ok (r, st, cache)

end -- public section

end Core
