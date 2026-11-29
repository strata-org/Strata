/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.Languages.Core.SMTEncoder
public import Strata.Languages.Core.DefinitionSlicing
public import Strata.Languages.Core.EvaluatorResults
public import Strata.Languages.Core.LeanExport
public import Strata.DL.Lambda.RecursiveAxioms
public import Strata.Languages.Core.PipelinePhase
public import Strata.Transform.CoreTypeCheck
public import Strata.Languages.Core.Counterexample.Model
public import Strata.Transform.SeparateVarNames
public import Strata.Transform.WP.WPCoreProgram
public import Strata.Transform.SSA.SSACoreProgram
public import Strata.Transform.DeadDefElim
public import Strata.Transform.GuardFwd
public import Strata.Transform.DefInline
public import Strata.Transform.WPLoop
public import Strata.Transform.GuardProp
public import Strata.Transform.CtorFold
public import Strata.Transform.WPRewriteLoop
import Strata.Transform.UnrollBoundedQuantifiers
import Strata.Transform.BetaReduce
import Strata.Transform.LambdaLift
import Strata.Transform.CallElim
import Strata.Transform.CFGLoopElim
import Strata.Transform.PassiveVCGenCoreProgram
import Strata.Transform.CommonSubexprElim
import Strata.Transform.ContextualRewrite
import Strata.Transform.FilterProcedures
import Strata.Transform.FunctionInlining
import Strata.Transform.InsertLoopInvariantAsserts
import Strata.Transform.LoopElim
import Strata.Transform.GenOpaqueTypeParams
import Strata.Transform.MonomorphizeFunctions
import Strata.Transform.NondetElim
import Strata.Transform.PrecondElim
import Strata.Transform.SeqTotalize
public import Strata.Transform.RecursiveFunctionAxiomsPhase
import Strata.Transform.TerminationCheckPhase
import Strata.Languages.Core.ObligationExtraction
import Strata.DL.SMT.StringLit
public import Strata.Languages.Core.SMTEmitter
public import Strata.Transform.IrrelevantAxioms
public import Std.Tactic.BVDecide.Normalize.BitVec
public import Strata.Languages.Core.DDMTransform.ASTtoCST -- shake: keep
public import Strata.Languages.Core.DDMTransform.Translate -- shake: keep
public import Strata.Languages.Core.Statistics -- shake: keep
public import Strata.Languages.Core.Env
public import Strata.Languages.Core.Options
public import Strata.Languages.Core.ProgramEval
public import Strata.Languages.Core.SymExecTree
import Strata.Languages.Core.ProgramType
import Strata.Util.Tactics

open Strata.Pipeline (PipelineContext)

/-- The names the obligation's variable definitions give a `define-fun`. -/
private def definedNameSet (varDefinitions : List Core.VarDefinition) : Std.HashSet String :=
  varDefinitions.foldl (fun s d => s.insert d.name) ∅

/-- The obligation's managed names — every define-fun/declare-fun name from its
    variable definitions and declarations — as a hash set for O(1) membership.
    Defined at the root namespace so it is visible unqualified from both the
    `Strata.SMT.Encoder` and `Core` namespaces. -/
private def managedNameSet (varDefinitions : List Core.VarDefinition)
    (varDeclarations : List Core.VarDeclaration) : Std.HashSet String :=
  varDeclarations.foldl (fun s d => s.insert d.name) (definedNameSet varDefinitions)

---------------------------------------------------------------------

namespace Strata.SMT.Encoder

open Strata.SMT.Encoder
open Strata

public section

/-- Encoder state for the abstract solver backend. Extends `EncoderState` with
    a cache of `τ` handles for declared variables, so that `encodeTerm` can
    look up handles by name instead of requiring a `mkVar` method on the solver. -/
structure AbstractEncoderState (τ : Type) where
  /-- The underlying encoder state (UF name mappings). -/
  base : EncoderState
  /-- Maps declared variable/function names to their solver handles.
      Populated by `encodeUF` / `declareFun`; looked up by `encodeTerm`. -/
  varHandles : Std.HashMap String τ := {}

/-- Encoder monad over an abstract solver backend.
    Parameterized by the underlying monad `m` and the solver's term type `τ`
    so the encoder is not tied to any particular solver backend. -/
abbrev AbstractEncoderM (τ : Type) (m : Type → Type) := StateT (AbstractEncoderState τ) m

namespace AbstractEncoder

variable {τ σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- Convert a `TermType` to the solver's sort type `σ` by dispatching on
    the sort primitives provided by the solver. This is the sort-level
    counterpart of `encodeTerm`: both convert a Strata representation to a
    solver-native handle by pattern-matching on constructors. Keeping this
    logic in the encoder (rather than in `AbstractSolver`) means backends
    only need to implement the one-liner sort primitives, not a full
    dispatching method. -/
def termTypeToSort (solver : AbstractSolver τ σ m) (ty : TermType) : m σ := do
  match ty with
  | .prim .bool => solver.boolSort
  | .prim .int => solver.intSort
  | .prim .real => solver.realSort
  | .prim .string => solver.stringSort
  | .prim .regex => solver.regexSort
  | .prim (.bitvec n) => solver.bitvecSort n
  | .option inner => do
    let s ← termTypeToSort solver inner
    solver.constrSort "Option" [s]
  | .constr name args => do
    if name == "Array" then
      match args with
      | [k, v] => do
        let ks ← termTypeToSort solver k
        let vs ← termTypeToSort solver v
        solver.arraySort ks vs
      | _ => solver.constrSort name []
    else
      let argSorts ← args.attach.mapM fun ⟨t, _⟩ => termTypeToSort solver t
      solver.constrSort name argSorts
termination_by sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals (try omega) <;> (have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- Allocate a globally unique SMT-LIB identifier within the abstract encoder.
    Mirrors `Encoder.uniquify` but operates on `AbstractEncoderState`. -/
private def uniquify (baseName : String) : AbstractEncoderM τ m String := do
  let id := findUniqueSMTName baseName (← get).base.usedNames
  modify fun st => { st with base.usedNames := st.base.usedNames.insert id }
  return id

def encodeUF (solver : AbstractSolver τ σ m) (uf : UF) : AbstractEncoderM τ m String := do
  if let .some enc := (← get).base.functions.get? uf then return enc
  let id ← uniquify uf.id
  liftM (solver.comment uf.id)
  let argSorts ← uf.args.mapM (fun ty => liftM (termTypeToSort solver ty))
  let outSort ← liftM (termTypeToSort solver uf.out)
  let handle ← liftM (solver.declareFun id argSorts outSort)
  modify fun st => { st with varHandles := st.varHandles.insert id handle }
  modifyGet fun state => (id, { state with
    base.functions := state.base.functions.insert uf id
    base.isFunUninterp := state.base.isFunUninterp.insert uf true })

private def defineApp (solver : AbstractSolver τ σ m) (retSort : σ) (op : Op) (tEncs : List τ) : AbstractEncoderM τ m τ := do
  -- Pattern: `liftM` lifts solver calls from `m` into `StateT`.
  match op, tEncs with
  -- Boolean operations
  | .and, _         => liftM (solver.mkAnd tEncs)
  | .or, _          => liftM (solver.mkOr tEncs)
  | .not, [t]       => liftM (solver.mkNot t)
  | .implies, [a,b] => liftM (solver.mkImplies a b)
  | .eq, _          => liftM (solver.mkEq tEncs)
  | .ite, [c,t,f]   => liftM (solver.mkIte c t f)
  -- Arithmetic operations
  | .add, _         => liftM (solver.mkAdd tEncs)
  | .sub, _         => liftM (solver.mkSub tEncs)
  | .mul, _         => liftM (solver.mkMul tEncs)
  | .div, [a, b]    => liftM (solver.mkDiv a b)
  | .mod, [a, b]    => liftM (solver.mkMod a b)
  | .neg, [t]       => liftM (solver.mkNeg t)
  | .abs, [t]       => liftM (solver.mkAbs t)
  -- Comparison operations
  | .lt, _          => liftM (solver.mkLt tEncs)
  | .le, _          => liftM (solver.mkLe tEncs)
  | .gt, _          => liftM (solver.mkGt tEncs)
  | .ge, _          => liftM (solver.mkGe tEncs)
  -- Array operations
  | .select, [a, i]  => liftM (solver.mkSelect a i)
  | .store, [a,i,v]  => liftM (solver.mkStore a i v)
  -- Uninterpreted functions: declare and apply
  | .uf f, _ =>
    let ufName ← encodeUF solver f
    let ufRef : UF := { id := ufName, args := f.args, out := f.out }
    let outSort ← liftM (termTypeToSort solver ufRef.out)
    let handle ← liftM (solver.mkAppOp (.uf ufRef) [] outSort)
    liftM (solver.mkApp handle tEncs)
  -- Datatype operations: build handle and apply
  | .datatype_op kind name, _ =>
    let handle ← liftM (solver.mkAppOp (.datatype_op kind name) [] retSort)
    liftM (solver.mkApp handle tEncs)
  -- All other operations (bitvectors, strings, etc.): route through mkAppOp
  | _, _ => liftM (solver.mkAppOp op tEncs retSort)

private def defineQuantifierHelper (solver : AbstractSolver τ σ m) (qk : QuantifierKind)
    (args : List TermVar)
    (encodeBody : AbstractEncoderM τ m τ)
    (encodeTriggers : AbstractEncoderM τ m (List (List τ)))
    : AbstractEncoderM τ m τ := do
  let bindings ← args.mapM fun v => do
    let s ← liftM (termTypeToSort solver v.ty)
    return (v.id, s)
  let mkQuant := match qk with
    | .all => solver.mkForall
    | .exist => solver.mkExists
  -- Capture the encoder state so the callback can encode the body and
  -- triggers with the bound variable handles in scope.  The inner state
  -- is intentionally not propagated back: bound variable handles are scoped
  -- to the quantifier, and free variables in the body are already declared
  -- before the quantifier is encoded.
  let st ← get
  liftM (mkQuant bindings (fun vars => do
    let stWithVars := { st with
      varHandles := args.zip vars |>.foldl
        (fun m (v, h) => m.insert v.id h) st.varHandles }
    let (bodyEnc, st') ← encodeBody.run stWithVars
    let (trEncs, _) ← encodeTriggers.run st'
    return (bodyEnc, trEncs)))

def encodeTerm (solver : AbstractSolver τ σ m) (t : Term) : AbstractEncoderM τ m τ := do
  match t with
  | .var v =>
    -- Look up the τ handle cached when the variable was declared via declareFun/declareNew
    match (← get).varHandles.get? v.id with
    | .some handle => return handle
    | .none =>
      -- Variable not yet declared — declare it now via declareNew
      let s ← liftM (termTypeToSort solver v.ty)
      let handle ← liftM (solver.declareNew v.id s)
      modify fun st => { st with varHandles := st.varHandles.insert v.id handle }
      return handle
  | .prim p => liftM (solver.mkPrim p)
  | .none ty =>
    -- Option none: use the datatype constructor via mkAppOp
    let retSort ← liftM (termTypeToSort solver (.option ty))
    liftM (solver.mkAppOp (.datatype_op .constructor "none") [] retSort)
  | .some t₁ =>
    -- Option some: encode the inner term and apply the constructor via mkAppOp
    let t₁Enc ← encodeTerm solver t₁
    let retSort ← liftM (termTypeToSort solver (.option t₁.typeOf))
    let handle ← liftM (solver.mkAppOp (.datatype_op .constructor "some") [] retSort)
    liftM (solver.mkApp handle [t₁Enc])
  | .app .re_allchar [] .regex =>
    let s ← liftM (termTypeToSort solver .regex)
    liftM (solver.mkAppOp .re_allchar [] s)
  | .app .re_all     [] .regex =>
    let s ← liftM (termTypeToSort solver .regex)
    liftM (solver.mkAppOp .re_all [] s)
  | .app .re_none    [] .regex =>
    let s ← liftM (termTypeToSort solver .regex)
    liftM (solver.mkAppOp .re_none [] s)
  | .app .bvnego [inner] .bool =>
    match inner.typeOf with
    | .bitvec n =>
      let innerEnc ← encodeTerm solver inner
      let minVal ← liftM (solver.mkPrim (.bitvec (BitVec.intMin n)))
      let retSort ← liftM (termTypeToSort solver .bool)
      defineApp solver retSort .eq [innerEnc, minVal]
    | _ => liftM (solver.mkBool false)
  | .app op ts _ =>
    let retSort ← liftM (termTypeToSort solver t.typeOf)
    defineApp solver retSort op (← mapM₁ ts (fun ⟨tᵢ, _⟩ => encodeTerm solver tᵢ))
  | .quant qk qargs tr body =>
    defineQuantifierHelper solver qk qargs
      (encodeTerm solver body)
      (mapM₁ tr (fun ⟨ts, _⟩ => mapM₁ ts (fun ⟨ti, _⟩ => encodeTerm solver ti)))
termination_by sizeOf t
decreasing_by
  all_goals first
    | term_by_mem
    | add_mem_size_lemmas
      have h1 := List.sizeOf_lt_of_mem ‹_ ∈ tr›
      have h2 := List.sizeOf_lt_of_mem ‹_ ∈ _›
      simp_all; omega

def encodeFunctionDef (solver : AbstractSolver τ σ m) (f : IF) : AbstractEncoderM τ m String := do
  let uf := f.toUF
  if let .some enc := (← get).base.functions.get? uf then
    -- See `Strata.SMT.Encoder.encodeFunctionDef`: a function already emitted as an
    -- uninterpreted `declare-fun` (because it was referenced before its
    -- definition was reached) would silently lose its `define-fun`. Fail loudly
    -- rather than emit an unsound query.
    if ((← get).base.isFunUninterp.get? uf).getD false then
      throw (IO.userError s!"encodeFunctionDef: function '{uf.id}' was already \
                declared as uninterpreted before its definition was encoded; \
                function definitions must be ordered callee-before-caller.")
    else
      return enc
  let id ← uniquify (ufId (← get).base.functions.size)
  liftM (solver.comment uf.id)
  let argPairs ← f.args.mapM fun v => do
    let s ← liftM (termTypeToSort solver v.ty)
    return (v.id, s)
  let outSort ← liftM (termTypeToSort solver uf.out)
  -- The body is written over the parameters themselves. Left to `encodeTerm`, a parameter
  -- would be declared as a global constant, which `declareNew` renames once the name is
  -- taken, by an earlier function's parameter for instance: the body would then read that
  -- constant in place of its argument. Bindings the parameters shadow are put back after.
  let outer := (← get).varHandles
  for (v, (n, s)) in f.args.zip argPairs do
    let h ← liftM (solver.mkParam n s)
    modify fun st => { st with varHandles := st.varHandles.insert v.id h }
  let restore (m : Std.HashMap String τ) (v : TermVar) : Std.HashMap String τ :=
    match outer.get? v.id with
    | some h => m.insert v.id h
    | none => m.erase v.id
  if f.isRec then
    -- Register the name before encoding the body, so the self-call inside it
    -- encodes to `id` instead of lazily declaring an uninterpreted twin.
    modify fun state => { state with
      base.functions := state.base.functions.insert uf id
      base.isFunUninterp := state.base.isFunUninterp.insert uf false }
    let bodyEnc ← encodeTerm solver f.body
    modify fun st => { st with varHandles := f.args.foldl restore st.varHandles }
    liftM (solver.defineFunRec id argPairs outSort bodyEnc)
    return id
  let bodyEnc ← encodeTerm solver f.body
  modify fun st => { st with varHandles := f.args.foldl restore st.varHandles }
  liftM (solver.defineFun id argPairs outSort bodyEnc)
  modifyGet fun state => (id, { state with
    base.functions := state.base.functions.insert uf id
    base.isFunUninterp := state.base.isFunUninterp.insert uf false })

end AbstractEncoder

/-- Build constructor declarations for a datatype, lowering field types as the batch path does
    (`datatypeConstructorsToSMT`) and converting them through the solver's `termTypeToSort`. -/
private def datatypeConstrsM [Monad m] [MonadExceptOf IO.Error m] (solver : AbstractSolver τ σ m)
    (useArrayTheory : Bool) (d : Lambda.LDatatype Core.CoreLParams.IDMeta)
    : m (List (String × List (String × σ))) :=
  (Core.datatypeConstructorsToSMT d useArrayTheory).mapM fun c => do
    let fields ← c.args.mapM fun (name, fieldTy) => do
      pure (name, ← AbstractEncoder.termTypeToSort solver fieldTy)
    pure (c.name, fields)

/-- Emit datatype declarations through the `AbstractSolver` API. -/
def emitDatatypesAbstract [Monad m] [MonadExceptOf IO.Error m]
    (solver : AbstractSolver τ σ m) (ctx : Core.SMT.Context) : m Unit := do
  -- Validate that no datatype has arrow-typed fields (same check as batch path)
  match Core.validateDatatypesForSMT ctx.datatypes.factory ctx.seenDatatypes ctx.useArrayTheory with
  | .error msg => throw (IO.userError (toString msg))
  | .ok () => pure ()
  for block in ctx.datatypes.factory.toList do
    let usedBlock := block.filter (fun d => ctx.seenDatatypes.contains d.name)
    match usedBlock with
    | [] => pure ()
    | [d] =>
      let constrs ← datatypeConstrsM solver ctx.useArrayTheory d
      let _ ← solver.declareDatatype (Core.smtSortName d.name) (d.typeArgs.map Core.smtSortName)
        fun _ _ => .ok constrs
    | _ =>
      let dtHeaders := usedBlock.map fun d =>
        (Core.smtSortName d.name, d.typeArgs.map Core.smtSortName)
      let allConstrs ← usedBlock.mapM (datatypeConstrsM solver ctx.useArrayTheory)
      let _ ← solver.declareDatatypes dtHeaders
        fun _ _ => .ok allConstrs

/-- Send part of an encoding context to a solver: the given sorts, datatypes, uninterpreted
    and defined functions, and axioms, in that order: sorts come first since a datatype's
    constructors may mention them (a heap holds a `Map`). A one-shot solve sends the whole context;
    a long-lived session sends only what it has not sent before.

    A sort that `ctx` declares as a datatype is left to the datatype declaration, since strict
    solver APIs (e.g. cvc5 FFI) reject a redefinition. A function named in `managed` is a
    program variable: it is only registered here, because the caller declares or defines it
    with the rest of its path. -/
def declareContextAbstract [Monad m] [MonadExceptOf IO.Error m]
    (solver : AbstractSolver τ σ m) (ctx : Core.SMT.Context)
    (sorts : List Strata.DL.SMT.Sort) (datatypes : Std.HashSet String)
    (ufs : List UF) (ifs : List IF) (axms : List Term) (managed : Std.HashSet String) :
    AbstractEncoderM τ m Unit := do
  for s in sorts do
    if !ctx.seenDatatypes.contains (Core.coreSortName s.name) then
      let _ ← liftM (solver.declareSort s.name s.arity)
  if !datatypes.isEmpty then
    liftM (emitDatatypesAbstract solver { ctx with seenDatatypes := datatypes })
  for uf in ufs do
    if !managed.contains uf.id then
      let _ ← AbstractEncoder.encodeUF solver uf
  -- Registering a variable lets `encodeTerm` recognize it without declaring it.
  for uf in ufs do
    if managed.contains uf.id then
      modify fun st => { st with base := seedManagedName st.base uf }
  for fn in ifs do
    let _ ← AbstractEncoder.encodeFunctionDef solver fn
  let axmIds ← axms.mapM (AbstractEncoder.encodeTerm solver)
  for id in axmIds do
    liftM (solver.assert id)

/-- Encode declarations and assertions through the `AbstractSolver` API.
    Replaces `encodeDeclarations` for the incremental path — all commands
    go through `AbstractSolver` methods instead of `SolverM`.

    Parameterized by the solver backend monad `m` and the solver's term/sort
    types `τ`/`σ` so any implementation of `AbstractSolver τ σ m` can be used
    (e.g. incremental SMT-LIB, cvc5 FFI).

    `prelude` is a deferred monadic action (e.g. solver option settings)
    executed after `setLogic` but before declarations. The caller constructs
    it inside the solver session and passes it in as a callback. -/
def encodeDeclarationsAbstract [Monad m] [MonadExceptOf IO.Error m]
    (solver : AbstractSolver τ σ m)
    (ctx : Core.SMT.Context)
    (prelude : m Unit)
    (assumptionTerms : List Term) (obligationTerm : Term)
    (varDefinitions : List Core.VarDefinition := [])
    (varDeclarations : List Core.VarDeclaration := [])
    : m (τ × List String × EncoderState) := do
  solver.setLogic "ALL"
  prelude
  -- Pre-populate usedNames with sort/datatype names already emitted to the solver
  let initState : AbstractEncoderState τ :=
    { base := EncoderState.initWithNames ctx.preDeclaredNames }
  let managedNames := managedNameSet varDefinitions varDeclarations
  let ((), estate) ← (declareContextAbstract solver ctx ctx.sorts.toArray.toList ctx.seenDatatypes
    ctx.ufs.toArray.toList ctx.ifs.toArray.toList ctx.axms.toArray.toList managedNames).run
      initState
  -- Emit variable declarations as declareFun
  for decl in varDeclarations do
    let sort ← AbstractEncoder.termTypeToSort solver decl.ty
    let _ ← solver.declareFun decl.name [] sort
  -- Emit variable definitions as defineFun
  let estate ← varDefinitions.foldlM (init := estate) fun estate def_ => do
    let (bodyEnc, estate) ← (AbstractEncoder.encodeTerm solver def_.body) |>.run estate
    let sort ← AbstractEncoder.termTypeToSort solver def_.ty
    solver.defineFun def_.name [] sort bodyEnc
    pure estate
  let (assumptionIds, estate) ← assumptionTerms.mapM (AbstractEncoder.encodeTerm solver) |>.run estate
  for id in assumptionIds do
    solver.assert id
  let (obligationId, estate) ← (AbstractEncoder.encodeTerm solver obligationTerm) |>.run estate
  let definedNames := definedNameSet varDefinitions
  let ids := estate.base.functions.toList.filterMap fun (uf, id) =>
    if uf.args.isEmpty && Core.SMT.isReportedName definedNames uf.id then some id else none
  return (obligationId, ids, estate.base)

/-- Encode a verification condition into SMT-LIB format, including check-sat
    commands. Used by the batch pipeline. -/
def encodeCore (ctx : Core.SMT.Context) (prelude : SolverM Unit)
    (assumptionTerms : List Term) (obligationTerm : Term)
    (md : Imperative.MetaData Core.Expression)
    (satisfiabilityCheck validityCheck : Bool)
    (label : String)
    (varDefinitions : List Core.VarDefinition := [])
    (varDeclarations : List Core.VarDeclaration := [])
    (pctx : PipelineContext) :
    SolverEncodingM (List String × EncoderState) := do
  -- Phase naming convention: `build*` is the Term-to-Term rewrite pass (no SMT
  -- text produced), `write*` renders terms to SMT-LIB text and writes them.
  -- Though a `write*` phase may also rewrite in the same loop.
  let phase {α} (name : String) (action : SolverEncodingM α) : SolverEncodingM α :=
    pctx.withRepeatedPhase name action
  Solver.setLogic "ALL"
  phase "prelude" do
    prelude

  phase "writeSorts" do
    Core.SMT.writeSortsAndDatatypes ctx
  let managedNames := managedNameSet varDefinitions varDeclarations

  -- Pre-populate usedNames with sort/datatype names already emitted to the solver
  let preDeclaredNames := ctx.preDeclaredNames

  let (_, estate) ← phase "writeDeclarations" do
    (Core.SMT.writeContextDeclarations ctx managedNames).run
      (EncoderState.initWithNames preDeclaredNames)

  let (_, estate) ← phase "writeAxioms" do
    (Strata.SMT.Encoder.encodeAxioms ctx.axms.toArray).run estate
  -- Emit variable declarations as declare-fun
  phase "writeVarDecls" do
    for decl in varDeclarations do
      Solver.declareFun decl.name [] decl.ty

  -- Emit variable definitions as define-fun (macro expansions, not constraints)
  let estate ← phase "writeVarDefs" do
    varDefinitions.foldlM (init := estate) fun estate def_ => do
      let (bodyEnc, estate) ← (encodeTerm def_.body) |>.run estate
      Solver.defineFunTerm def_.name [] def_.ty bodyEnc
      pure estate

  let (assumptionIds, estate) ← phase "buildAssumptions" do
    assumptionTerms.mapM (encodeTerm) |>.run estate

  phase "writeAssumptions" do
    for id in assumptionIds do
      Solver.assert id

  let (obligationId, estate) ← phase "buildObligation" do
    (encodeTerm obligationTerm) |>.run estate

  let ids ← phase "writeObligation" do
    Core.SMT.writeCheckSatBlock obligationId obligationTerm md satisfiabilityCheck validityCheck
      label (definedNameSet varDefinitions) |>.run' estate

  return (ids, estate)

end -- public section
end Strata.SMT.Encoder

---------------------------------------------------------------------

namespace Core.SMT
open Std (ToFormat Format format)
open Lambda Strata.SMT

public section

/-- Replace characters that are problematic on common filesystems
    (parens, quotes, spaces, path separators, and Windows-invalid characters
    such as `< > : | ? *`) with underscores or remove them.
    Single-pass over the string. -/
def sanitizeFilename (s : String) : String :=
  String.ofList <| s.toList.filterMap fun c =>
    if c == '"' || c == '\'' then none
    else if c == '(' || c == ')' || c == ' ' || c == '/' || c == '\\'
         || c == '<' || c == '>' || c == ':' || c == '|' || c == '?' || c == '*' then some '_'
    else some c

/-- Filesystem-safe filename component derived from an obligation label.
    First sanitizes illegal characters, then caps length: labels within
    `maxLen` pass through unchanged; longer ones are truncated to `maxLen`
    characters with a hex hash of the *full* label appended, so generated
    filenames stay within `NAME_MAX` while remaining unique and stable per
    label. Used only for filename derivation, never for report text. -/
def sanitizeFilenameCapped (s : String) (maxLen : Nat := 128) : String :=
  let sanitized := sanitizeFilename s
  if sanitized.length ≤ maxLen then sanitized
  else
    let hexHash := String.ofList (Nat.toDigits 16 (hash s).toNat)
    String.ofList (sanitized.toList.take maxLen) ++ "_" ++ hexHash

/-- Map a Core typed identifier to its SMT name and sort. -/
def typedVarToSMTFn (ctx : SMT.Context) (id : Core.Expression.Ident)
  (ty : Core.Expression.Ty) := do
    -- Type of identifier has to be monotye
    let some mty := LTy.toMonoType? ty | .error s!"not monotype: {id}"
    let (ty', _) ← LMonoTy.toSMTType mty ctx
    return (id.name, ty')

/-- The `set-option`s every solver starts from. -/
def solverPreludeOptions (solver : String) (solverOptions : Array (String × String)) :
    Array (String × String) :=
  -- These options are set by the standard Boogie implementation and are
  -- generally good for the Boogie dialect, too, though we may want to
  -- have more fine-grained criteria for when to use them.
  let tuning := match solver with
    | "z3" => #[("smt.mbqi", "false"), ("auto_config", "false")]
    | _ => #[]
  -- Apply caller-supplied `--set-option NAME=VALUE`s last, so they override the
  -- built-in prelude (e.g. `--set-option smt.mbqi=true` for quantified lemmas).
  tuning ++ solverOptions

def setSolverPrelude (solver : String) (solverOptions : Array (String × String)) :
    SolverM Unit := do
  (solverPreludeOptions solver solverOptions).forM fun (name, value) => Solver.setOption name value

@[deprecated setSolverPrelude (since := "2026-10-27")]
abbrev getSolverPrelude := @setSolverPrelude

/-- The cvc5 flag that `cvc5FullSaturateQuant` adds to every cvc5 run, the satisfiability check
    included (see `VerifyOptions.cvc5FullSaturateQuant`). -/
def cvc5FullSaturateFlags (options : VerifyOptions) : Array String :=
  if options.cvc5FullSaturateQuant then #["--full-saturate-quant"] else #[]

/-- The flags added to a cvc5 query rerun after an `unknown` for incompleteness
    (`cvc5RetryFullSaturateQuant`, with `cvc5RetryTimeout`); empty when there is no retry. Under
    `incremental` there is none, even when `alwaysGenerateSMT` sends the queries through files,
    so a run's verdicts do not depend on whether its SMT files are kept. The retry always has a
    finite limit: `cvc5RetryTimeout`, else the query's own `solverTimeout`, else (when the query
    has none) the default solver timeout, since enumerative instantiation may never stop on a
    false goal that the first run left `unknown` quickly. -/
def cvc5RetryFlags (options : VerifyOptions) : Array String :=
  if options.cvc5RetryFullSaturateQuant && options.solver == "cvc5" && !options.incremental then
    #["--full-saturate-quant"] ++
      (if options.cvc5RetryTimeout > 0 then #[s!"--tlimit={options.cvc5RetryTimeout * 1000}"]
       else if options.solverTimeout > 0 then #[]
       else #[s!"--tlimit={VerifyOptions.default.solverTimeout * 1000}"])
  else #[]

def getSolverFlags (options : VerifyOptions) : Array String :=
  let produceModels :=
    match options.solver with
    | "cvc5" => #["--produce-models"] ++ cvc5FullSaturateFlags options
    -- No need to specify -model for Z3 because we already have `get-value`
    -- in the generated SMT file.
    | _ => #[]
  let setTimeout :=
    match options.solver with
    | "cvc5" => #[s!"--tlimit={options.solverTimeout*1000}"]
    | "z3" => #[s!"-T:{options.solverTimeout}"]
    | _ => #[]
  produceModels ++ setTimeout

/-- How a live solver is started for `--incremental`, and what it is told once started. The tree
    walk and the one-shot incremental discharge both start their solvers from this, so a goal
    gets the same time limit, and an `unknown` at that limit the same reading, whichever of the two
    sends it. -/
structure IncrementalLaunch where
  /-- The command-line flags. -/
  flags : Array String
  /-- The `set-option`s sent after the solver starts, and again after every `(reset)`. -/
  prelude : Array (String × String)
  /-- The limit, in milliseconds, at which a check's `unknown` reads as a timeout; 0 for never. -/
  timeLimitMs : Nat

/-- Launch flags per backend for a live solver. Model generation is requested on the command line,
    because a session resets its solver to cross to a branch it cannot extend, and `(reset)`
    clears options while launch flags survive it. Without it cvc5 answers `(get-model)` with
    "cannot get model unless model generation is enabled"; z3 produces models by default.

    The timeout is per check: cvc5's `--tlimit` and z3's `-T` bound a whole run, which for a
    session shared by many checks would make a later check fail for having been preceded by others,
    so the verdict would depend on how many goals its worker happened to take. An obligation that
    asks both checks, satisfiability and validity, so gets up to twice `--solver-timeout` here,
    where the path that writes the query to a file gives both together one limit.

    A solver started with a per-check limit (cvc5 and z3) keeps that limit as a bound. The user's
    own time option for that solver replaces it, so only the last such value is sent, and only when
    it is a positive number below the limit; the limit is sent in its place otherwise. A smaller
    user limit makes the solver give up first, so its `unknown` stands as on the per-obligation
    path; otherwise an `unknown` at the limit is a timeout. Without a limit (`--solver-timeout 0`)
    the user's options are sent as given. -/
def incrementalLaunch (options : VerifyOptions) : IncrementalLaunch :=
  let limitMs := options.solverTimeout * 1000
  let flags := match options.solver with
    | "cvc5" =>
      #["--quiet", "--lang", "smt", "--incremental", "--produce-models", s!"--tlimit-per={limitMs}"] ++
        cvc5FullSaturateFlags options
    | "z3" => #["-in", s!"-t:{limitMs}"]
    | _ => #[]
  let timeKey : Option String := match options.solver with
    | "z3" => some "timeout" | "cvc5" => some "tlimit-per" | _ => none
  let (userOptions, ownLimit) := match timeKey with
    | some key =>
      if limitMs == 0 then (options.solverOptions, true) else
      let opts : Array (String × String) := options.solverOptions
      let given : Option (Option Nat) :=
        (opts.filter (fun (p : String × String) => p.1 == key)).back?.map
          fun (p : String × String) => p.2.trimAscii.toString.toNat?
      let mine : Option Nat := given.bind fun v => v.filter fun n => 0 < n && n < limitMs
      let rest := opts.filter (fun (p : String × String) => p.1 != key)
      match given, mine with
      | none, _ => (rest, false)
      | some _, some n => (rest.push (key, toString n), true)
      | some _, none => (rest.push (key, toString limitMs), false)
    | none => (options.solverOptions, true)
  { flags, prelude := solverPreludeOptions options.solver userOptions,
    timeLimitMs := if ownLimit then 0 else limitMs }

def dischargeObligation
  (options : VerifyOptions)
  (vars : List Expression.TypedIdent)
  (md : Imperative.MetaData Expression)
  (filename : String)
  (assumptionTerms : List Term)
  (obligationTerm : Term)
  (ctx : SMT.Context)
  (satisfiabilityCheck validityCheck : Bool)
  (label : String)
  (varDefinitions : List VarDefinition := [])
  (varDeclarations : List VarDeclaration := [])
  (termCache : Option (IO.Ref (Std.HashMap Term String)) := none)
  (captured : Option Core.SMT.Emitter.CapturedFile := none)
  (pctx : PipelineContext)
  : IO (Except Imperative.SMT.SolverError (SMT.Result × SMT.Result × EncoderState)) := do
  -- CVC5 requires --incremental for multiple (check-sat) commands
  let baseFlags := getSolverFlags options
  let needsIncremental := satisfiabilityCheck && validityCheck
  let solverFlags :=
    if needsIncremental && options.solver == "cvc5" && !baseFlags.contains "--incremental" then
      baseFlags ++ #["--incremental"]
    else
      baseFlags
  -- With a pre-assembled file (env-scoped capture), writing it is the
  -- encoding; its `ids`/`estate` keep result parsing unchanged.
  let encodeAct : SolverEncodingM (List String × EncoderState) :=
    match captured with
    | some cf => do
      Core.SMT.Emitter.emitPrerendered cf.pieces
      pure (cf.ids, cf.estate)
    | none =>
      Strata.SMT.Encoder.encodeCore ctx (setSolverPrelude options.solver options.solverOptions)
        assumptionTerms obligationTerm md satisfiabilityCheck validityCheck
        (label := label) (varDefinitions := varDefinitions) (varDeclarations := varDeclarations)
        (pctx := pctx)
  Imperative.SMT.dischargeObligationWithRetry
    (P := Core.Expression)
    encodeAct
    (typedVarToSMTFn ctx)
    vars
    options.solver
    filename
    solverFlags (options.verbose > .normal)
    satisfiabilityCheck validityCheck
    (skipSolver := options.skipSolver)
    (termCache := termCache)
    (pctx := pctx)
    (retryOnIncomplete := cvc5RetryFlags options)

/-- Discharge a proof obligation using the incremental solver backend.
    Spawns a live solver process, sends commands via stdin/stdout, and
    reads results interactively. Returns the same result triple as the
    batch `dischargeObligation`. -/
def dischargeObligationIncremental
  (options : VerifyOptions)
  (vars : List Expression.TypedIdent)
  (_md : Imperative.MetaData Expression)
  (assumptionTerms : List Term)
  (obligationTerm : Term)
  (ctx : SMT.Context)
  (satisfiabilityCheck validityCheck : Bool)
  (_label : String)
  (varDefinitions : List VarDefinition := [])
  (varDeclarations : List VarDeclaration := [])
  : IO (Except Imperative.SMT.SolverError (SMT.Result × SMT.Result × EncoderState)) := do
  let launch := incrementalLaunch options
  let encodeDecl (solver : Strata.SMT.AbstractSolver Term TermType
                            Strata.SMT.IncrementalEncodingM) :
      Strata.SMT.IncrementalEncodingM Imperative.SMT.EncodedObligation := do
    let prelude : Strata.SMT.IncrementalEncodingM Unit :=
      launch.prelude.forM fun (name, value) => solver.setOption name value
    let (obligationId, ids, estate) ←
      _root_.Strata.SMT.Encoder.encodeDeclarationsAbstract solver ctx prelude
        assumptionTerms obligationTerm
        (varDefinitions := varDefinitions) (varDeclarations := varDeclarations)
    return { obligationId, assumptionIds := ids, estate }
  Imperative.SMT.dischargeObligationIncremental (P := Core.Expression)
    encodeDecl (typedVarToSMTFn ctx) vars options.solver launch.flags
    satisfiabilityCheck validityCheck (timeLimitMs := launch.timeLimitMs)

end -- public section
end Core.SMT
---------------------------------------------------------------------

namespace Core
open Imperative Lambda Strata.SMT
open Std (ToFormat Format format)
open Strata

public section

/-- The listing of an obligation: its label, its property, its definitions not named in
    `unread` as `name := value` when `unread` is given, its assumptions and its goal. -/
def formatProofObligationWith (unread : Option (Std.HashSet String))
    (ob : Imperative.ProofObligation Expression) : Std.Format :=
  let flatEntries : List (PathConditionEntry Expression) := ob.assumptions.flatten
  let definitionLine := match unread with
    | none => f!""
    | some unread =>
      let definitionFmt := flatEntries.filterMap fun (entry : PathConditionEntry Expression) =>
        match entry with
        | .varDecl x _ (.det e) =>
          if unread.contains x.name then none else some f!"{x} := {Core.formatExprs [e]}"
        | _ => none
      if definitionFmt.isEmpty then f!""
      else f!"\nDefinitions:\n{Std.Format.joinSep definitionFmt "\n"}"
  let assumptionFmt := flatEntries.filterMap fun
    | .assumption label expr => some f!"{label}: {Core.formatExprs [expr]}"
    | _ => none
  let assumptionLine := if assumptionFmt.isEmpty then f!""
                        else f!"\nAssumptions:\n{Std.Format.joinSep assumptionFmt "\n"}"
  f!"Label: {ob.label}\n\
     Property: {ob.property}{definitionLine}{assumptionLine}\n\
     Obligation:\n{Core.formatExprs [ob.obligation]}\n"

def formatProofObligation (ob : Imperative.ProofObligation Expression) :
    Std.Format :=
  formatProofObligationWith none ob

def formatProofObligations (obs : Array (Imperative.ProofObligation Expression)) :
    Std.Format :=
  Std.Format.joinSep (obs.toList.map formatProofObligation) "\n"

/-- Build an evaluation environment from a program.
    Loads the factory, datatypes, and processes all declarations.
    When `registerCustomFunctions` is true, also loads function declarations
    and distinct constraints into the factory (needed for SMT encoding). -/
def buildEnv (options : VerifyOptions) (program : Program)
    (factory : Lambda.Factory CoreLParams)
    (registerCustomFunctions : Bool := false) :
    Except Message (Env × Statistics) := do
  let σ ← (Lambda.LState.init).addFactory factory
  let datatypes := program.decls.filterMap fun decl =>
    match decl with | .type (.data d) _ => some d | _ => none
  let mut E : Env := { Env.init with exprEnv := σ, program := program, pathCap := options.pathCap }
  E ← E.addDatatypes datatypes

  if registerCustomFunctions then
    for decl in program.decls do
      match decl with
      | .func func _ => E ← E.addFactoryFunc func.toLFunc
      | .recFuncBlock funcs _ =>
        validateCasesTypes funcs E.datatypes
        for func in funcs do E ← E.addFactoryFunc func.toLFunc
      | .distinct _ es _ => E := { E with distinct := es :: E.distinct }
      | _ => pure ()

  -- Collect declaration statistics
  let stats := program.decls.foldl (fun s d =>
    match d with
    | .type _ _          => s.increment s!"{Evaluator.Stats.typeDecls}"
    | .ax _ _            => s.increment s!"{Evaluator.Stats.axioms}"
    | .lemma _ _         => s.increment s!"{Evaluator.Stats.lemmas}"
    | .distinct _ _ _    => s.increment s!"{Evaluator.Stats.distincts}"
    | .proc _ _          => s.increment s!"{Evaluator.Stats.procedures}"
    | .func _ _          => s.increment s!"{Evaluator.Stats.functions}"
    | .recFuncBlock fs _ => s.increment s!"{Evaluator.Stats.recursiveFunctions}" fs.length)
    ({} : Statistics)
  let stats := stats.increment s!"{Evaluator.Stats.factoryOps}" factory.toArray.size
  return (E, stats)

/-- Symbolic evaluation of a program's declarations, as obligation generation runs it: the
    program and the factory `moreFns` extends, both without the unconditional `inline` attribute
    except on the functions whose expansion removes a lambda (`Core.Simplify.lambdaCarriers`),
    through `buildEnv` and `Program.eval`.  Returns the program-level declarations of the
    obligation program (the program's type declarations, the functions evaluation added with
    their recursive axioms), its `distinct` groups in declaration order, the obligations
    evaluation deferred, each recording among its assumptions the `distinct` groups declared
    before its lemma or procedure, the statistics, and the environment after evaluation. -/
private def evalProgramDeclsWithEnv (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except Message (List Decl × List (List Expression.Expr) ×
      Imperative.ProofObligations Expression × Statistics × Env) := do
  let factory ← Core.Factory.addFactory moreFns
  -- Symbolic evaluation gets both the factory and the program without the unconditional
  -- `inline` attribute, so expanding such a call is the Simplify phase's decision.
  --
  -- `inline` is kept on a function whose expansion is the only thing that removes a lambda,
  -- since SMT cannot encode one. Pruning the program matters as much as pruning the factory:
  -- `Program.eval` registers each function it walks, so a declaration's attribute would
  -- otherwise reach the evaluator untouched.
  let carriers := Core.Simplify.lambdaCarriers program
  let evalFactory := Core.Simplify.withoutInline carriers factory
  let evalProgram := Core.Simplify.withoutInlineProgramWith carriers program
  let (E, declStats) ← buildEnv options evalProgram evalFactory
  let (pEs, evalStats) ← Program.eval E
  -- Note: all .program fields in pEs will have identical values, because
  -- Program.eval does not modify the program. The Program field is
  -- kept for convenience.
  let stats := declStats.merge evalStats
  let stats := stats.increment s!"{Evaluator.Stats.verificationEnvironments}" pEs.length
  -- Program.eval accumulates all procedures into a single Env, so pEs
  -- is always a single-element list.
  -- Type/datatype declarations come from the original program.
  let typeDecls := program.decls.filter fun d =>
    match d with | .type _ _ => true | _ => false
  let postEvalEnv ← match pEs with
    | [e] => pure e
    | _ => throw (Message.fromString s!"toCoreProofObligationProgram: expected exactly 1 evaluation Env, got {pEs.length}")
  -- Include function declarations and distinct constraints from the
  -- evaluation environment so the obligations program is self-contained
  -- for downstream phases (CSE, SMT encoding).
  -- Get functions added during evaluation (not in the initial factory)
  let initialFactorySize := E.exprEnv.config.factory.toArray.size
  let evalFuncs := postEvalEnv.exprEnv.config.factory.toArray.toList.drop initialFactorySize
  -- Pre-compute per-constructor axioms for recursive `@[cases]` functions so
  -- the SMT encoder can consume them directly (via `func.axioms`) instead of
  -- regenerating them on the fly with an expression evaluator.
  -- With `recursiveFnsAsDefineFunRec` the definition itself is emitted, so
  -- the per-constructor axioms are not generated.
  let evalFuncs ← if options.recursiveFnsAsDefineFunRec then pure evalFuncs else
    evalFuncs.mapM (generateRecursiveAxioms postEvalEnv.datatypes postEvalEnv.exprEval)
  -- `.toFunc` drops only `concreteEval`; all other data survives into the
  -- obligation program and the SMT factory built by `buildEnv`.
  --
  -- Attributes come from the program as written, not from the pruned copy symbolic
  -- evaluation walked: withholding `inline` governs how this function evaluates, and
  -- a program it emits should still describe the declarations the input had.
  let declaredAttrs := program.funcAttrs
  let funcDecls := evalFuncs.map fun func =>
    let f := func.toFunc
    match declaredAttrs[f.name.name]? with
    | some attr => Decl.func { f with attr := attr } .empty
    | none => Decl.func f .empty
  return (typeDecls ++ funcDecls, postEvalEnv.distinct.reverse, postEvalEnv.deferred, stats,
    postEvalEnv)

/-- `evalProgramDeclsWithEnv` without the post-evaluation environment. -/
def evalProgramDecls (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except Message (List Decl × List (List Expression.Expr) ×
      Imperative.ProofObligations Expression × Statistics) := do
  let (decls, distincts, deferred, stats, _) ← evalProgramDeclsWithEnv options program moreFns
  return (decls, distincts, deferred, stats)

/-- The statements checking a deferred obligation `ob`: an `assume` per assumption, oldest
    first, then its `assert` or `cover`. -/
private def deferredBlock (ob : Imperative.ProofObligation Expression) : List Statement :=
  let assumes := ob.assumptions.reverse.flatten.filterMap fun
    | .assumption label e =>
      some (Imperative.Stmt.cmd (CmdExt.cmd (Imperative.Cmd.assume label e ob.metadata)))
    | _ => none
  assumes ++ [Imperative.Stmt.cmd (CmdExt.cmd ob.toCheckCmd)]

/-- The obligation procedure numbered `k` of an obligation program for `program`: its body has
    each of `blocks` as a branch of nested `if *`s. It is named after the first procedure of
    `program`, else its first lemma, with `$seg<k>` appended for `k > 0`. The name is only a
    label: obligation extraction and common-subexpression elimination read the body and use the
    name only in error messages, and an obligation program holds no user procedure, so the names
    need not be fresh against the input program's. No procedure when `program` has neither a
    procedure nor a lemma. -/
private def obligationProcs (program : Program) (k : Nat) (blocks : List (List Statement)) :
    List Decl :=
  let procName := program.decls.findSome? fun
    | .proc p _ => some p.header.name | _ => none
  let procName := procName <|> program.decls.findSome? fun
    | .lemma l _ => some (⟨l.name, ()⟩ : CoreIdent) | _ => none
  let body := match blocks with
    | [] => []
    | [b] => b
    | b :: rest => rest.foldl (fun acc block =>
        [Imperative.Stmt.ite .nondet acc block .empty]) b
  match procName with
  | some name =>
    [Decl.obligationProc (if k == 0 then name else ⟨s!"{name.name}$seg{k}", name.metadata⟩) body]
  | none => []

/-- The number of `distinct` groups obligation `ob` records among its assumptions, the groups it
    is checked under (`Program.eval` adds each group to the top-level path condition). -/
private def distinctScopeOf (ob : Imperative.ProofObligation Expression) : Nat :=
  ob.assumptions.flatten.countP fun | .distinct .. => true | _ => false

/-- The obligation program with `distinct` declarations scoped by position: `decls`, then the
    groups `distincts` (in declaration order) placed among the obligation procedures so that each
    block of `blocks`, tagged with the number `c` of groups it is checked under, follows exactly
    the first `c` groups. Blocks with one tag form one obligation procedure (`obligationProcs`),
    in their order in `blocks`; an empty one is left out. Without `distinct` groups this is
    `decls` and one obligation procedure holding every block. A block tagged with more groups
    than `distincts` holds is an internal error. -/
private def scopedObligationProgram (program : Program) (decls : List Decl)
    (distincts : List (List Expression.Expr)) (blocks : List (Nat × List Statement)) :
    Except Message Program := do
  let nd := distincts.length
  if blocks.any (·.1 > nd) then
    throw (Message.fromString
      "obligation program: an obligation records more distinct groups than the program declares")
  let segment (c : Nat) := (blocks.filter (·.1 == c)).map (·.2)
  -- `distinct_0` is the last declared.
  let (declsRev, k) := distincts.zipIdx.foldl (init := (([] : List Decl), 0))
    fun (acc, k) (es, i) =>
      let seg := segment i
      let acc := if seg.isEmpty then acc else (obligationProcs program k seg).reverse ++ acc
      let k := if seg.isEmpty then k else k + 1
      (Decl.distinct s!"distinct_{nd - 1 - i}" es .empty :: acc, k)
  return { decls := decls ++ declsRev.reverse ++ obligationProcs program k (segment nd) }

/-- Proof obligation program construction: Program → Program.
    Runs symbolic execution and converts obligations to a program
    suitable for downstream phases (CSE, SMT encoding). -/
def toCoreProofObligationProgram (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except Message (Program × Statistics) := do
  -- Preconditions: every procedure body is structured, and nondeterministic
  -- `if *` / `while *` guards have been eliminated (by `nondetElim`).
  -- Symbolic evaluation rejects a CFG body or such a guard only by setting
  -- `Env.error` for that procedure or path, and `Program.eval` keeps that error
  -- local, so the rejection would not surface here and the obligations would be
  -- dropped silently. Check the input structurally and fail loudly instead.
  match program.decls.findSome? (fun d => match d with
    | .proc proc _ => (match proc.body with
        | .structured ss _ =>
          if Imperative.Block.noNondetGuards ss then none
          else some s!"procedure '{proc.header.name.1}' contains a nondeterministic \
            if/loop guard; run nondetElim before symbolic evaluation."
        | .cfg _ _ =>
          some s!"procedure '{proc.header.name.1}' has a CFG body; symbolic \
            evaluation supports only structured bodies. To verify it, pass `--vcgen symexec`, \
            or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound)."
        | .abstract => none)
    | _ => none) with
  | some msg => throw (Message.fromString s!"toCoreProofObligationProgram: {msg}")
  | none => pure ()
  let (decls, distincts, deferred, stats) ← evalProgramDecls options program moreFns
  -- A `distinct` group is assumed only by the obligations of the declarations after it, as the
  -- language reference checks a lemma or a procedure under the declarations before it. Each
  -- obligation records those groups among its assumptions (`Program.eval`), and
  -- `ObligationExtraction` reads the placed declarations in order.
  let oblProgram ← scopedObligationProgram program decls distincts
    (deferred.toList.map fun ob => (distinctScopeOf ob, deferredBlock ob))

  if options.verbose >= .normal then do
    dbg_trace f!"{Std.Format.line}VCs:"
    dbg_trace f!"{formatProofObligations deferred}"
  return (oblProgram, stats)


/-- **The declaration phase of a program** (`Core.WP.declObligationsProgramWith`): the
    program-level declarations and the lemmas' obligations are those symbolic evaluation produces
    for the program without its procedures (`evalProgramDecls`, the evaluation symbolic mode
    runs, done once); the axioms, `distinct` declarations and procedures are kept in place, so
    the `distinct` groups `evalProgramDecls` returns are not used; each lemma becomes the
    obligation unit of its obligation.

    Also returns the `$__` prefixes (`Program.collectIdentPrefixes`) of the lemmas' obligation
    units: stating a lemma's obligation opens its outermost `forall`s into free variables named
    after their binders (`Program.eval`), and binder names are not internal names of the input
    (`Program.internalNames`). -/
private def declObligationsProgramWithPrefixes (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except Message (Program × Statistics × List String) := do
  let lemmaSource : Program :=
    { decls := program.decls.filter fun d => match d with | .proc _ _ => false | _ => true }
  let (decls, _, lemmaObls, stats) ← evalProgramDecls options lemmaSource moreFns
  match WP.declObligationsProgramWith { decls := decls } lemmaObls.toList program with
  | .ok p =>
    -- The obligation units are few and small next to the procedures, so collecting their
    -- prefixes costs little.
    let units : Program := { decls := lemmaObls.toList.map fun ob => WP.lemmaUnit ob.label ob }
    return (p, stats, units.collectIdentPrefixes)
  | .error e => throw (Message.fromString e)

/-- `declObligationsProgramWithPrefixes` without the prefixes of the obligation units. -/
def declObligationsProgram (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except Message (Program × Statistics) := do
  let (p, stats, _) ← declObligationsProgramWithPrefixes options program moreFns
  return (p, stats)

/-- The declaration phase of a program, then its WP phase, then its SSA phase. -/
def wpSSAProgram (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except Message (Program × Statistics) := do
  let (decl, stats) ← declObligationsProgram options program moreFns
  let mid ← wpProgram decl moreFns
  let out ← ssaProgramOf mid moreFns
  return (out, stats)

/-- The statements for one symbolic-execution obligation: `axAssumes` (an `assume` per axiom in
    scope, oldest first), the path condition and the definitions, oldest first
    (`SymExec.newEntries`), then the `assert` or `cover`. -/
private def symExecBlock (axAssumes : List Statement) (o : SymExec.Obl) : List Statement :=
  axAssumes ++ SymExec.newEntries o.pc 0 o.defs 0 ++ [SymExec.checkStmt o]

/-- Why a run is incomplete (`SymExec.Result.completeness`), if a path neither finished nor
    joined (it stopped, ran out of work, exited to an unmatched label, or is still running):
    obligations past that point are missing. The first reason, in node order. -/
private def symExecIncomplete (r : SymExec.Result) : Option String :=
  match r.completeness with
  | .complete => none
  | .notAnalyzed reasons => reasons.head?.orElse fun _ => some "the run is incomplete"

/-- Per-path step budget for `--vcgen symexec` (`exploreProc`'s `runFuel`). -/
private def symExecRunFuel : Nat := 1000000
/-- Bound on the explorer's worklist pops per procedure for `--vcgen symexec` (`exploreProc`'s
    `maxSteps`). -/
private def symExecMaxSteps : Nat := 100000000
/-- Path limit for `--vcgen symexec` in every merge mode (`ExploreCfg.maxPaths`): a procedure
    with more paths than this, finished or still to be explored, is not fully explored, and the
    run stops with an error (`toSymExecObligationProgram`). -/
private def symExecMaxPaths : Nat := 10000

/-- The metadata field marking a check that is the only one in the program with its label and
    metadata. The per-path results of a marked check are grouped together even without a source
    range (`vcResultGroupKey`); for an unmarked one, label and metadata name several checks, so
    each result is kept apart. -/
private def onlyCheckField : MetaDataElem.Field Expression := MetaData.onlyCheck

/-- Whether `md` carries the mark (`onlyCheckField`). -/
private def isOnlyCheck (md : MetaData Expression) : Bool :=
  (md.findElem onlyCheckField).isSome

/-- The checks (`assert`s and `cover`s) of `program`, by label and metadata: each procedure
    body's checks and the asserts its non-free postconditions become (an abstract procedure has
    neither: its postconditions are not checked), with how many checks share that label and
    metadata. -/
private def checkCounts (program : Program) : Std.HashMap String Nat :=
  let key (label : String) (md : MetaData Expression) := s!"{label}@{repr md}"
  let bodyKeys (body : Procedure.Body) : List String := match body with
    | .structured ss _ =>
      (Statement.Statements.collectAsserts ss ++
        Statement.Statements.collectCovers ss).map fun (l, md) => key l md
    | .cfg g _ => g.blocks.flatMap fun (_, b) => b.cmds.filterMap fun
        | .cmd (.assert label _ md) | .cmd (.cover label _ md) => some (key label md)
        | _ => none
    | .abstract => []
  let keys := program.decls.flatMap fun
    | .proc p _ => bodyKeys p.body ++
        if p.body.isAbstract then [] else
        p.spec.postconditions.toList.filterMap fun (label, c) => match c.attr with
          | .Free => none
          | _ => some (key label c.md)
    | _ => []
  keys.foldl (fun m k => m.insert k ((m.getD k 0) + 1)) {}

/-- Mark the checks of `p` that are the only ones in the program with their label and metadata
    (`onlyCheckField`, `checkCounts`), in the body and in the non-free postconditions, so the
    verifier can group the per-path results of such a check without a source range
    (`vcResultGroupKey`). -/
private def markOnlyChecks (counts : Std.HashMap String Nat) (p : Procedure) : Procedure :=
  let mark (label : String) (md : MetaData Expression) : MetaData Expression :=
    if counts.getD s!"{label}@{repr md}" 0 == 1 then md.pushElem onlyCheckField (.switch true)
    else md
  let markCmd : Imperative.Cmd Expression → Imperative.Cmd Expression
    | .assert label e md => .assert label e (mark label md)
    | .cover label e md => .cover label e (mark label md)
    | c => c
  let markCommand : Command → Command
    | .cmd c => .cmd (markCmd c)
    | c => c
  let body := match p.body with
    | .structured ss o => Procedure.Body.structured (Imperative.Block.mapExpr id markCommand ss) o
    | .cfg g o => Procedure.Body.cfg { g with blocks := g.blocks.map fun (l, b) =>
        (l, { b with cmds := b.cmds.map markCommand }) } o
    | .abstract => .abstract
  let post := p.spec.postconditions.toList.map fun (label, c) => match c.attr with
    | .Free => (label, c)
    | _ => (label, { c with md := mark label c.md })
  { p with body, spec := { p.spec with postconditions := post } }

/-- The proof obligation program by symbolic execution on the monadic interpreter
    (`--vcgen symexec`). Declarations (functions, axioms, lemmas, `distinct`) are processed as
    the symbolic evaluator processes them (`evalProgramDeclsWithEnv` on the program without its
    procedures). Each procedure is run by `SymExec.exploreProc` under the axioms declared before
    it and the evaluator's factory, merging where `policy` says (default: the preset
    `options.symExecMode` names), giving one tree-shaped block (`SymExec.Result.treeStmts`) plus
    one block per check no path reached. The lemma blocks and these become the `if *` branches
    of the obligation procedures, each block after exactly the `distinct` declarations before
    its lemma or procedure (`scopedObligationProgram`). Each
    run stops past `symExecMaxPaths` paths. The whole run stops with an error if the program
    fails a fact `SymExec.failedRequires` checks (a CFG body with a loop fails `noCFGCycles`), or,
    naming the procedure and the reason, if a procedure's run is incomplete
    (`symExecIncomplete`, such as the path limit or a path that stopped); no obligations are
    produced then.

    Also returns the `$__` prefixes (`Program.collectIdentPrefixes`) of the lemma blocks, the one
    part of the output that brings in term names neither the input nor `exploreProc` chose:
    stating a lemma's obligation opens its outermost `forall`s into free variables named after
    their binders (`Program.eval`), and binder names are not internal names of the input
    (`Program.internalNames`). Every other name of the output is the input's or a symbol
    `exploreProc` makes (`SymExec.mkSym`), and every other type variable the input's or one under
    `Lambda.callTyVarPrefix`, which the evaluator gives a type parameter a call does not determine
    when it unfolds a function's body (`LFunc.instanceSubst`). So these prefixes, the input's,
    `SymExec.defaultSymPrefix` and `Lambda.callTyVarPrefix` cover the output, given that no
    factory function brings in a `$__` name of its own.

    With `procNamesFree`, no name of the program starts with `SymExec.defaultSymPrefix`, so each
    procedure's symbol prefix is chosen against the factory's names alone (`exploreProc`). -/
private def symExecObligationProgramWithPrefixes (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default)
    (policy : Option SymExec.MergePolicy := none) (procNamesFree : Bool := false) :
    Except Message (Program × Statistics × List String) := do
  match SymExec.failedRequires program with
  | [] => pure ()
  | fs => throw (Message.fromString
      s!"symExec: the program does not satisfy {fs.map (·.name)}; run the pipeline phases \
        that establish them first.")
  let declProgram : Program :=
    { program with decls := program.decls.filter fun | .proc _ _ => false | _ => true }
  let (decls, distincts, deferred, stats, postEvalEnv) ←
    evalProgramDeclsWithEnv options declProgram moreFns
  let F := postEvalEnv.exprEnv.config.factory
  let fnNames := F.toArray.toList.map (·.name.name)
  -- Lemma obligations, as the symbolic evaluator states them, each tagged with the `distinct`
  -- groups it records.
  let lemmaBlocks := deferred.toList.map fun ob => (distinctScopeOf ob, deferredBlock ob)
  -- Procedures, in declaration order, each under the axioms declared before it, and tagged with
  -- the number of `distinct` groups declared before it. The tag is the procedure's position, not
  -- read from path conditions, and that is sound here: this fold walks the declarations in order
  -- and runs one procedure at a time, and a procedure's blocks are tagged when it is run, so how
  -- its paths are explored or merged cannot move them past a `distinct`
  -- (`exitReorderPgm` checks it with paths kept apart and merged).
  let counts := checkCounts program
  let (_, _, _, procBlocks, stats) ← program.decls.foldlM
    (fun (acc : Array (String × Expression.Expr) × Nat × Nat × Array (Nat × List Statement) ×
        Statistics) d =>
      let (axioms, nDistinct, idx, blocks, stats) := acc
      match d with
      | .ax a _ => pure (axioms.push (toString a.name, a.e), nDistinct, idx, blocks, stats)
      | .distinct .. => pure (axioms, nDistinct + 1, idx, blocks, stats)
      -- An abstract procedure has no body to check, and call elimination has removed every call
      -- to it, so it is skipped.
      | .proc p _ => if p.body.isAbstract then pure acc else
        let p := markOnlyChecks counts p
        let pol := policy.getD (SymExec.MergePolicy.ofMode options.symExecMode)
        let r := SymExec.exploreProc { simpFuel := postEvalEnv.exprEnv.config.fuel,
                                       maxPaths := some symExecMaxPaths }
          symExecMaxSteps symExecRunFuel F p fnNames s!"{idx}_" pol procNamesFree
        match symExecIncomplete r with
        | some why =>
          -- The hint names the merge modes that merge more paths than the one in use.
          let hint := match policy, options.symExecMode with
            | none, .never =>
              "; merge paths with --vcgen symexec:merge-above:N or --vcgen symexec:merged"
            | none, .pathsAbove _ => "; merge more paths with a smaller N or --vcgen symexec:merged"
            | _, _ => ""
          let limit := if r.countStatus (· matches .overPathLimit) == 0 then "" else
            s!" (more than {symExecMaxPaths} paths{hint})"
          throw (Message.fromString s!"symExec: procedure '{p.header.name}': {why}{limit}")
        | none =>
          let stats := (stats.increment "SymExec.paths" r.finished).increment
            "SymExec.steps" r.steps
          let stats := (stats.increment "SymExec.obligations" r.obligations.length).increment
            "SymExec.merges" r.merges
          let stats := stats.increment "SymExec.joinValuesUnnamed" r.joinValuesUnnamed
          let stats := stats.increment "SymExec.infeasible"
            (r.countStatus (· matches .infeasible _))
          -- One tree-shaped block per procedure (each assumption written once, on the tree
          -- edge that introduces it), plus one block per unreached check.
          let axAssumes := axioms.toList.map fun (l, e) => Statement.assume l e #[]
          let tree := if r.obligations.isEmpty then [] else [axAssumes ++ r.treeStmts]
          let procBlocks := tree ++ r.unreached.map (symExecBlock axAssumes)
          pure (axioms, nDistinct, idx + 1,
            blocks ++ (procBlocks.map (nDistinct, ·)).toArray, stats)
      | _ => pure (axioms, nDistinct, idx, blocks, stats))
    ((#[] : Array (String × Expression.Expr)), 0, 0, (#[] : Array (Nat × List Statement)), stats)
  let oblProgram ← scopedObligationProgram program decls distincts
    (lemmaBlocks ++ procBlocks.toList)
  -- Lemma blocks are few and small next to the procedures' trees, so collecting their prefixes
  -- costs little.
  let lemmaPrefixes :=
    ({ decls := obligationProcs program 0 (lemmaBlocks.map (·.2)) } : Program).collectIdentPrefixes
  return (oblProgram, stats, lemmaPrefixes)

/-- `symExecObligationProgramWithPrefixes` without the prefixes of the lemma blocks. -/
def toSymExecObligationProgram (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default)
    (policy : Option SymExec.MergePolicy := none) :
    Except Message (Program × Statistics) := do
  let (p, stats, _) ← symExecObligationProgramWithPrefixes options program moreFns policy
  return (p, stats)

/-- Convenience: type check then build obligation program. The program's lemmas keep their
    type parameters; the verification pipeline's opaque-type phase closes them. -/
def typeCheckAndBuildObligationProgram (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except Message (Program × Statistics) := do
  let program ← typeCheck options program (moreFns := moreFns)
  toCoreProofObligationProgram options program moreFns

/-- Convenience: type check then symbolic eval. Returns the list of
    evaluation environments and statistics. The program's lemmas keep their type parameters;
    the verification pipeline's opaque-type phase closes them. -/
def typeCheckAndEval (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except Message ((List Env) × Statistics) := do
  let factory ← Core.Factory.addFactory moreFns
  let program ← typeCheck options program (moreFns := moreFns)
  let (E, declStats) ← buildEnv options program factory
  let (pEs, evalStats) ← Program.eval E
  let stats := declStats.merge evalStats
  let stats := stats.increment s!"{Evaluator.Stats.verificationEnvironments}" pEs.length
  return (pEs, stats)

/-- A solver log entry recording the SMT result after a specific pipeline phase. -/
structure SolverPhaseLog where
  /-- Name of the pipeline phase that produced this entry. -/
  phase : String
  /-- The SMT result after this phase's validation. -/
  result : SMT.Result
  deriving Repr, BEq

/-- The fuel with which `modelFalsifies` evaluates a guard. -/
def markerGuardFuel : Nat := 1000

/-- The operators that `modelFalsifies` evaluates in a guard: Boolean connectives, and integer
    and real addition, subtraction, multiplication, negation and comparisons. On these, Core's
    evaluator and the solver agree on every value. Division and remainder are not among them:
    Core gives division by zero a value (`0` for reals), while SMT-LIB leaves it unconstrained. -/
def markerGuardOps : List String :=
  ["Bool.Not", "Bool.And", "Bool.Or", "Bool.Implies", "Bool.Equiv",
   "Int.Add", "Int.Sub", "Int.Mul", "Int.Neg", "Int.Lt", "Int.Le", "Int.Gt", "Int.Ge",
   "Real.Add", "Real.Sub", "Real.Mul", "Real.Neg", "Real.Lt", "Real.Le", "Real.Gt", "Real.Ge"]

/-- Whether `modelFalsifies` may evaluate `e`: it is built from literals, variables,
    conditionals, equalities and applications of the operators `markerGuardOps`. -/
def markerGuardEvaluable : Expression.Expr → Bool
  | .const _ _ | .fvar _ _ _ => true
  | .op _ o _ => markerGuardOps.contains o.name
  | .app _ f a => markerGuardEvaluable f && markerGuardEvaluable a
  | .ite _ c t f => markerGuardEvaluable c && markerGuardEvaluable t && markerGuardEvaluable f
  | .eq _ a b => markerGuardEvaluable a && markerGuardEvaluable b
  | _ => false

/-- The store under which `modelFalsifies` evaluates a guard: each variable bound to the value
    the solver model `m` gives it, where that value is a literal (`smtTermIsValue`). A variable
    that a deterministic declaration of `obligation` defines and that the model leaves without
    such a value is then bound, in the order of the declarations, to the value of its
    definition, when the definition is `markerGuardEvaluable` and evaluates (`evalBounded`, in the
    factory `Core.Factory`). Every other variable is unbound. -/
def markerGuardStore (m : Imperative.SMT.Model Expression.Ident)
    (obligation : ProofObligation Expression) : RStore Expression :=
  let modelStore : RStore Expression := fun x =>
    (m.toList.find? (·.1 == x)).bind fun (_, t) =>
      if smtTermIsValue t then some (smtTermToLExpr t) else none
  obligation.assumptions.foldl (fun store pc => pc.foldl (fun store entry =>
    match entry with
    | .varDecl x _ (.det e) =>
      if (store x).isSome || !markerGuardEvaluable e then store else
      match evalBounded markerGuardFuel Core.Factory store e with
      | some v => fun y => if y == x then some v else store y
      | none => store
    | _ => store) store) modelStore

/-- Whether the solver model `m` of `obligation` falsifies the branch guard `g`: `g` is
    `markerGuardEvaluable` and evaluates (`evalBounded`, in the factory `Core.Factory`) to `false`
    under `markerGuardStore`. A guard that reads an unbound variable does not evaluate, and is not
    falsified. -/
def modelFalsifies (m : Imperative.SMT.Model Expression.Ident)
    (obligation : ProofObligation Expression) (g : Expression.Expr) : Bool :=
  markerGuardEvaluable g &&
  match evalBounded markerGuardFuel Core.Factory (markerGuardStore m obligation) g with
  | some (.const _ (.boolConst false)) => true
  | _ => false

/-- Validate a model against all phases for a given obligation. Phases are
    recorded top-down, so we reverse them to validate from the last
    (innermost) phase first. Returns the adjusted result and a log of
    intermediate results per phase, ordered outermost-first (deepest phase
    closest to SMT at the end).

    Each phase independently validates the model when it has a validator.
    A phase with `modelToValidate` can demote `.sat m` to `.unknown (some m)`
    (when the model fails validation) or promote `.unknown (some m)` back to
    `.sat m` (when the model passes validation against the pre-phase
    semantics). This means phases are not cascading — each validating
    phase makes its own decision based on the model. A phase with `markersOnPath` demotes
    `.sat m` when `m` can reach one of its markers, that is when `m` falsifies
    (`modelFalsifies`) none of that marker's guards; it passes every other result through. -/
def AbstractedPhase.validateModel (phases : List AbstractedPhase)
    (result : SMT.Result)
    (obligation : ProofObligation Expression)
    (holds : Bool := false)
    : SMT.Result × List SolverPhaseLog :=
  -- Process phases innermost-first; accumulate log entries in reverse
  let (finalResult, revLog) := phases.reverse.foldl (init := (result, [])) fun (r, log) p =>
    let validation := p.getValidation obligation
    let r' := match r, validation with
      | .sat m, .modelToValidate f => match f holds m with
        | some m' => .sat m'
        | none => .unknown (some m)
      | .unknown (some m), .modelToValidate f => match f holds m with
        | some m' => .sat m'
        | none => .unknown (some m)
      | .sat m, .markersOnPath guards =>
        if guards.any (fun gs => !gs.any (modelFalsifies m obligation)) then .unknown (some m)
        else .sat m
      -- .unknown none or .modelPreserving: pass through unchanged
      | _, _ => r
    (r', { phase := p.name, result := r' } :: log)
  -- Reverse log so outermost is first, deepest is last
  (finalResult, revLog.reverse)

/--
Analysis outcome of a verification condition based on two SMT queries:
  - satisfiabilityProperty: result of checking P ∧ Q  (is the property satisfiable given the path condition?)
  - validityProperty:       result of checking P ∧ ¬Q (can the property be false given the path condition?)

The 9 possible outcomes and their interpretations.
For cover statements, any outcome where P ∧ Q is sat displays as ✅ (cover satisfied).
Unreachable covers display as ❌ (error) instead of ⛔ (warning).

  Emoji  Label                                          P ∧ Q    P ∧ ¬Q   Reachable  Deductive  BugFinding  BugFinding+Complete  Meaning
  -----  ---------------------------------------------  -------  -------  ---------  ---------  ----------  -------------------  -------
  ✅     always true and is reachable                   sat      unsat    yes        pass       pass        pass                 Property always true, reachable from declaration entry
  ❌     always false and is reachable                  unsat    sat      yes        error      error       error                Property always false, reachable from declaration entry
  🔶     can be both true and false and is reachable    sat      sat      yes        error      note        error                Reachable, solver found models for both the property and its negation
  ⛔     unreachable in this context                    unsat    unsat    no         warning    error       error                Dead code, unreachable in this context
  ➕     can be true and is reachable                   sat      unknown  yes        error      note        note                 Property can be true and is reachable, unknown if always true
  ✖️     always false if reached                        unsat    unknown  unknown    error      error       error                Property always false if reached, unknown if reachable
  ➖     can be false and is reachable                  unknown  sat      yes        error      note        error                Property can be false and is reachable, unknown if always false
  ✔️     always true if reached                         unknown  unsat    unknown    pass       pass        pass                 Property always true if reached, unknown if reachable
  ❓     unknown                                        unknown  unknown  unknown    error      note        note                 Both checks inconclusive
-/
structure VCOutcome where
  satisfiabilityProperty : SMT.Result
  validityProperty : SMT.Result
  /-- Ordered log of solver results. Each path contributes two inner arrays: the back end's raw
      answers (`solver.sat`, `solver.val`), then what each phase decided when the result was
      validated (e.g. sat→unknown when a phase cannot validate the model), which is empty when
      no phase read a model (both checks `unsat`). When outcomes from multiple paths are merged,
      each path's entries are kept in the outer array. Consumed by future diagnostic and
      traceability tooling. -/
  solverLog : Array (Array SolverPhaseLog) := #[]
  /-- When this outcome was produced by merging multiple paths, stores the
      pre-merge per-path outcomes. Empty for unmerged (single-path) results.
      Used by the rendering phase to compute per-path classification summaries
      without storing rendering-mode-dependent strings. -/
  mergedFrom : Array VCOutcome := #[]
  /-- Set when `directed` pruning dropped axioms from the query; a `sat` then
      reports as `unknown`, see `VCOutcome.withAxiomsDropped`. -/
  axiomsDropped : Bool := false
  deriving Repr

instance : Inhabited VCOutcome where
  default := { satisfiabilityProperty := .unknown, validityProperty := .unknown }

namespace VCOutcome

-- Nine base outcome cases (one per combination)

def passAndReachable (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty, o.validityProperty with
  | .sat _, .unsat => true
  | _, _ => false

def alwaysFalseAndReachable (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty, o.validityProperty with
  | .unsat, .sat _ => true
  | _, _ => false

def canBeTrueOrFalseAndIsReachable (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty, o.validityProperty with
  | .sat _, .sat _ => true
  | _, _ => false

def unreachable (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty, o.validityProperty with
  | .unsat, .unsat => true
  | _, _ => false

def satisfiableValidityUnknown (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty, o.validityProperty with
  | .sat _, .unknown _ => true
  | _, _ => false

def alwaysFalseReachabilityUnknown (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty, o.validityProperty with
  | .unsat, .unknown _ => true
  | _, _ => false

def canBeFalseAndIsReachable (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty, o.validityProperty with
  | .unknown _, .sat _ => true
  | _, _ => false

def passReachabilityUnknown (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty, o.validityProperty with
  | .unknown _, .unsat => true
  | _, _ => false

def unknown (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty, o.validityProperty with
  | .unknown _, .unknown _ => true
  | _, _ => false

/-- True when either SMT property is `.err` (solver returned an error on
    a specific check, as opposed to the outer `VCResult.outcome` being
    `.error` due to an encoding failure). -/
def hasSMTError (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty, o.validityProperty with
  | .err _, _ | _, .err _ => true
  | _,      _             => false

-- Derived predicates (cross-cutting, mode-agnostic building blocks)

/-- The assertion's validity is proven (validity = unsat). True for `passAndReachable`,
    `unreachable`, and `passReachabilityUnknown`. Note: this does NOT distinguish
    reachable passes from unreachable (dead-code) passes. -/
def isPass (o : VCOutcome) : Bool :=
  match o.validityProperty with
  | .unsat => true
  | _ => false

/-- The assertion can be true (satisfiability = sat). True for `passAndReachable`,
    `canBeTrueOrFalseAndIsReachable`, and `satisfiableValidityUnknown`. -/
def isSatisfiable (o : VCOutcome) : Bool :=
  match o.satisfiabilityProperty with
  | .sat _ => true
  | _ => false

def isAlwaysFalse (o : VCOutcome) : Bool :=
  o.alwaysFalseAndReachable || o.alwaysFalseReachabilityUnknown

def isAlwaysTrue (o : VCOutcome) : Bool :=
  o.isPass

def isReachable (o : VCOutcome) : Bool :=
  o.passAndReachable || o.alwaysFalseAndReachable || o.canBeTrueOrFalseAndIsReachable

-- Mode-specific success/failure predicates

/-- Success in bug-finding mode: the assertion is satisfiable (can be true on some
    reachable path), or provably always true with unknown reachability. Does NOT
    include unreachable paths — dead code in agent-generated code is worth flagging
    as a potential issue. -/
def bugFindingSuccess (o : VCOutcome) : Bool :=
  o.isSatisfiable || o.passReachabilityUnknown

/-- Whether a cover's outcome is reported as passed: some path reaches the cover with its
    condition true (`isSatisfiable`), or its validity is proven and no path is shown not to reach
    it (`isPass`, not `unreachable`), whatever the satisfiability check answered. A cover no path
    reaches does not pass. -/
def coverPasses (o : VCOutcome) : Bool :=
  o.isSatisfiable || (o.isPass && !o.unreachable)

/-- Failure in bug-finding mode: the assertion is always false (a definite bug),
    or the path is unreachable (dead code). -/
def bugFindingFailure (o : VCOutcome) : Bool :=
  o.alwaysFalseAndReachable || o.alwaysFalseReachabilityUnknown || o.unreachable

-- Backward compatibility aliases (old names with "is" prefix)
def isPassAndReachable := passAndReachable
def isRefutedAndReachable := alwaysFalseAndReachable
def isCanBeTrueOrFalseAndIsReachable := canBeTrueOrFalseAndIsReachable
def isUnreachable := unreachable
def isSatisfiableValidityUnknown := satisfiableValidityUnknown
def isAlwaysFalseReachabilityUnknown := alwaysFalseReachabilityUnknown
def isCanBeFalseAndReachable := canBeFalseAndIsReachable
def isPassReachabilityUnknown := passReachabilityUnknown
def isUnknown := unknown
def isRefuted := alwaysFalseAndReachable
def isRefutedIfReachable := alwaysFalseReachabilityUnknown
def isCanBeTrueOrFalse := canBeTrueOrFalseAndIsReachable
def isAlwaysTrueIfReachable := passReachabilityUnknown
def isPassIfReachable := passReachabilityUnknown
def isAlwaysFalseIfReachable := alwaysFalseReachabilityUnknown
def isReachableAndCanBeFalse := canBeFalseAndIsReachable

/-- Select the pass or fail message based on check mode and property type.
    In deductive mode, unreachable paths pass or fail depending on the property;
    in other modes, unreachable always fails. -/
private def unreachableMsg (checkMode : VerificationMode) (passWhenUnreachable : Bool)
    (passMsg failMsg : α) : α :=
  if checkMode.isDeductive && passWhenUnreachable then passMsg else failMsg

def label (o : VCOutcome) (property : Imperative.PropertyType)
    (checkLevel : CheckLevel) (checkMode : VerificationMode) : String :=
  -- Unreachable is detected when both checks ran (via fullCheck annotation or full level)
  if o.unreachable then
    unreachableMsg checkMode property.passWhenUnreachable
      "pass (❗unreachable in this context)" "fail (❗unreachable in this context)"
  -- Simplified labels for minimal check level
  else if checkLevel == .minimal then
    if property.passWhenUnreachable then
      -- Assert-like property (i.e. passes vacuously on unreachable paths).
      if checkMode.isDeductive then
        match o.validityProperty with
        | .unsat => "pass"
        | .sat _ => "fail"
        | .unknown _ | .err _ => "unknown"
      else
        match o.satisfiabilityProperty with
        | .sat _ => "satisfiable"
        | .unsat => "fail"
        | .unknown _ | .err _ => "unknown"
    else
      -- Cover property
      match o.satisfiabilityProperty with
      | .sat _ => "pass"
      | .unsat => "fail"
      | .unknown _ | .err _ => "unknown"
  else
    -- For cover: satisfiability sat means the cover is satisfied (pass)
    if property == .cover && o.isSatisfiable then "satisfiable and reachable from declaration entry"
    else if o.passAndReachable then "always true and is reachable from declaration entry"
    else if o.alwaysFalseAndReachable then "always false and is reachable from declaration entry"
    else if o.canBeTrueOrFalseAndIsReachable then "can be both true and false and is reachable from declaration entry"
    else if o.satisfiableValidityUnknown then "can be true and is reachable from declaration entry"
    else if o.alwaysFalseReachabilityUnknown then "always false if reached"
    else if o.canBeFalseAndIsReachable then "can be false and is reachable from declaration entry"
    else if o.passReachabilityUnknown then "always true if reached"
    else "unknown"

def emoji (o : VCOutcome) (property : Imperative.PropertyType)
    (checkLevel : CheckLevel) (checkMode : VerificationMode) : String :=
  -- Unreachable is detected when both checks ran
  if o.unreachable then
    unreachableMsg checkMode property.passWhenUnreachable "✅" "❌"
  -- Simplified emojis for minimal check level
  else if checkLevel == .minimal then
    if property.passWhenUnreachable then
      if checkMode.isDeductive then
        match o.validityProperty with
        | .unsat => "✅"
        | .sat _ => "❌"
        | .unknown _ | .err _ => "❓"
      else
        match o.satisfiabilityProperty with
        | .sat _ => "❓"
        | .unsat => "❌"
        | .unknown _ | .err _ => "❓"
    else
      match o.satisfiabilityProperty with
      | .sat _ => "✅"
      | .unsat => "❌"
      | .unknown _ | .err _ => "❓"
  -- MinimalVerbose and Full: detailed emojis
  else
    if property == .cover && o.isSatisfiable then "✅"
    else if o.passAndReachable then "✅"
    else if o.alwaysFalseAndReachable then "❌"
    else if o.canBeTrueOrFalseAndIsReachable then "🔶"
    else if o.satisfiableValidityUnknown then "➕"
    else if o.alwaysFalseReachabilityUnknown then "✖️"
    else if o.canBeFalseAndIsReachable then "➖"
    else if o.passReachabilityUnknown then "✔️"
    else "❓"

/-- Compute a per-path classification summary for a merged outcome.
    Returns a parenthesized string like "(always true if reached on 1 path,
    always false if reached on 1 path)" when the merged result differs from
    individual paths. Returns the empty string for unmerged results or when
    all paths have the same classification as the merged result. -/
def pathSummary (o : VCOutcome) (property : Imperative.PropertyType)
    (checkLevel : CheckLevel) (checkMode : VerificationMode) : String :=
  if o.mergedFrom.isEmpty then ""
  else
    let mergedLabel := o.label property checkLevel checkMode
    -- Count per-path classifications
    let counts := o.mergedFrom.foldl (init := Std.HashMap.emptyWithCapacity (α := String) (β := Nat))
      fun acc pathOutcome =>
        let pathLabel := pathOutcome.label property checkLevel checkMode
        acc.insert pathLabel ((acc.getD pathLabel 0) + 1)
    -- If all paths have the same label as the merged result, no extra info needed
    if counts.size == 1 && counts.contains mergedLabel then ""
    else
      let parts := counts.toList.mergeSort (fun a b => a.1 < b.1)
        |>.map fun (lbl, n) =>
          s!"{lbl} on {n} path{if n > 1 then "s" else ""}"
      s!" ({", ".intercalate parts})"

end VCOutcome

/-- Merge two SMT results, where `err` dominates `sat` dominates `unknown` dominates `unsat`.
    If either result is an error, the merged result is an error.
    If either result is `sat`, the merged result is `sat` (keeping the first model).
    If either is `unknown`, the merged result is `unknown`.
    Only if both are `unsat` is the merged result `unsat`. -/
def SMT.Result.merge (a b : SMT.Result) : SMT.Result :=
  match a, b with
  | .err e, _ => .err e
  | _, .err e => .err e
  | .sat m, _ => .sat m
  | _, .sat m => .sat m
  | .unknown (some m), .unknown _ => .unknown (some m)
  | .unknown _,        .unknown (some m) => .unknown (some m)
  | .unknown m, _ => .unknown m
  | _, .unknown m => .unknown m
  | .unsat, .unsat => .unsat

/-- Merge two `VCOutcome`s from different paths to the same assertion.
    For each SMT check (satisfiability and validity), `sat` dominates:
    if the assertion is satisfiable on any path, the merged result is sat.
    Each path's `solverLog` is preserved as a separate entry.
    Pre-merge per-path outcomes are stored in `mergedFrom` for rendering. -/
def VCOutcome.merge (a b : VCOutcome) : VCOutcome :=
  let aPaths := if a.mergedFrom.isEmpty then #[a] else a.mergedFrom
  let bPaths := if b.mergedFrom.isEmpty then #[b] else b.mergedFrom
  { satisfiabilityProperty := a.satisfiabilityProperty.merge b.satisfiabilityProperty
    validityProperty := a.validityProperty.merge b.validityProperty
    solverLog := a.solverLog ++ b.solverLog
    mergedFrom := aPaths ++ bPaths }

/-- Format a model value using the Core DDM formatter.
    Renders constructors, applications, and primitives with Core syntax
    (e.g. `Cons(0, Nil)`, `Right(true)`). -/
private def formatModelValue (e : LExpr CoreLParams.mono) : Format :=
  Core.formatExprs [e]

def LExprModel.format (model : LExprModel) : Format :=
  match model with
  | [] => ""
  | [(id, e)] => f!"({id}, {formatModelValue e})"
  | (id, e) :: rest =>
    let first := f!"({id}, {formatModelValue e}) "
    rest.foldl (fun acc (id', e') => acc ++ f!"({id'}, {formatModelValue e'}) ") first

instance : ToFormat LExprModel where
  format := LExprModel.format

/-- A model in the program's variables at the check whose metadata is `md`. The passive
    VC phase names, at each check, the incarnation each variable is at
    (`PassiveVCGen.varAtPrefix`); the model then gives each such variable the value of
    that incarnation, in place of the incarnations. A model of any other check is kept. -/
def LExprModel.atCheck (md : Imperative.MetaData Expression) (model : LExprModel) :
    LExprModel :=
  let pfx := Imperative.PassiveVCGen.varAtPrefix
  let at_ : List (String × String) := md.toList.filterMap fun e =>
    match e.fld, e.value with
    | .label l, .msg inc => (l.dropPrefix? pfx).map fun x => (x.toString, inc)
    | _, _ => none
  if at_.isEmpty then model else
  at_.filterMap fun (x, inc) =>
    (model.find? (·.1.name == inc)).map fun (_, v) => (⟨x, ()⟩, v)

/-- `names`, the missing variables of a model, in the program's variables as `atCheck`
    gives the model: each variable whose incarnation at the check (`md`'s `varAtPrefix`
    entries) is among `names`. Without such entries, `names` itself. -/
def LExprModel.missingAtCheck (md : Imperative.MetaData Expression) (names : List String) :
    List String :=
  let pfx := Imperative.PassiveVCGen.varAtPrefix
  let at_ : List (String × String) := md.toList.filterMap fun e =>
    match e.fld, e.value with
    | .label l, .msg inc => (l.dropPrefix? pfx).map fun x => (x.toString, inc)
    | _, _ => none
  if at_.isEmpty then names else
  at_.filterMap fun (x, inc) => if names.contains inc then some x else none

/-- Classifies errors that prevent a verification condition from being resolved. -/
inductive VCError where
  | encoding (msg : String)
  | solverTimeout (msg : String)
  | solverCrash (msg : String)
  deriving Repr, BEq

instance : ToString VCError where
  toString
    | .encoding msg      => s!"SMT Encoding Error! {msg}"
    | .solverTimeout msg => s!"Solver Timeout! {msg}"
    | .solverCrash msg   => s!"SMT Solver Crash! {msg}"

/-- What a per-obligation back end needs to read a counterexample in Core's terms: the solver's
    constructor names (to read datatype values), the names its definitions bind (left out of a
    counterexample), and the variables the solver was asked for. Kept on a result, so that a model
    a phase's validation refines after the back end returns is read the same way. -/
structure ModelReading where
  constructorNames : Std.HashSet String := {}
  definedNames : Std.HashSet String := {}
  requested : List String := []

/--
A collection of all information relevant to a verification condition's
analysis.
-/
structure VCResult where
  obligation : Imperative.ProofObligation Expression
  outcome : Except VCError VCOutcome
  estate : EncoderState := EncoderState.init
  verbose : VerboseMode := .normal
  checkLevel : CheckLevel := .minimal
  checkMode : VerificationMode := .deductive
  /-- model with values converted from `SMT.Term` to Core `LExpr`.
      The contents must be consistent with the outcome, if the outcome was a failure. -/
  lexprModel : LExprModel := []
  /-- The variables the solver was asked for that a non-empty `lexprModel` has no value for:
      the model is partial exactly when this is not empty. -/
  modelMissing : List String := []
  /-- The same as `modelMissing` for the satisfiability check's model and for the validity
      check's model, each the `sat` model or `unknown` candidate that check's result carries. -/
  checkModelMissing : List String × List String := ([], [])
  /-- The satisfiability check's model (`.1`) and the validity check's model (`.2`), each
      converted as `lexprModel` is and filtered as it is (a model filtered to nothing is empty):
      the models a SARIF message prints. A component is `none` when the result was built without
      that check's model (by a custom back end or by hand); the SARIF message then prints, for
      that check, the model the outcome's check carries (`Sarif.sarifMessage`). -/
  checkModels : Option LExprModel × Option LExprModel := (none, none)
  /-- Why the obligation was not asked, when a run stopped at an earlier one
      (`stopOnFirstError`, `VCResult.ofNotChecked`); its outcome is then `unknown` for both
      checks. `none`, the default, means the obligation was asked, which is right for every
      result a back end produces from an answer. -/
  notChecked : Option String := none
  /-- How the back end read this result's counterexample (`ModelReading`), so that a model a
      phase's validation refines is read again the same way. The per-obligation back end sets
      it (and so does the incremental walk for a goal it sends alone). `none` means the
      counterexample is not read again: a goal the walk checks in a shared session keeps the
      solver's counterexample even when a phase refines the model, though its verdict follows
      the phase. -/
  modelReading : Option ModelReading := none

/-- The marker of a partial counterexample model, ` (partial; no value for …)` naming the
    variables `missing` the model has no value for, or the empty string when `missing` is
    empty. -/
def partialModelMarkerOf (missing : List String) : String :=
  if missing.isEmpty then ""
  else s!" (partial; no value for {", ".intercalate missing})"

/-- The marker of a partial `lexprModel` (`partialModelMarkerOf`). -/
def VCResult.partialModelMarker (r : VCResult) : String :=
  partialModelMarkerOf r.modelMissing

/-- The heading of a printed counterexample model: `Model:`, followed, when the model is
    partial, by the variables it has no value for. -/
def VCResult.modelHeading (r : VCResult) : String :=
  s!"Model:{r.partialModelMarker}"

/-- Mask outcome properties that were not requested.
    When the evaluator resolves a check that wasn't requested by the
    check mode/level, we set it to `.unknown` so the label function displays
    the appropriate message for the checks that were actually requested.
    For example, in minimal deductive mode we only request validity, so if evaluator
    also determined satisfiability, we mask it to `.unknown`. -/
def maskOutcome (outcome : VCOutcome) (satisfiabilityCheck validityCheck : Bool) : VCOutcome :=
  if satisfiabilityCheck && validityCheck then
    outcome
  else if validityCheck && !satisfiabilityCheck then
    -- Mask to .unknown none — the solverLog preserves the original result
    { outcome with satisfiabilityProperty := .unknown }
  else if satisfiabilityCheck && !validityCheck then
    { outcome with validityProperty := .unknown }
  else
    { outcome with satisfiabilityProperty := .unknown, validityProperty := .unknown }

instance : ToFormat VCResult where
  format r :=
    match r.outcome with
    | .error e =>
      let prop := r.obligation.property
      f!"Obligation: {r.obligation.label}\nProperty: {prop}\nResult: 🚨 {toString e}"
    | .ok outcome =>
      let modelFmt :=
        if r.verbose >= .models && !r.lexprModel.isEmpty then
          f!"\n{r.modelHeading}\n{r.lexprModel}"
        else f!""
      let prop := r.obligation.property
      -- At `--verbose debug`, the condition checked, as the VC generator stated it.
      let condFmt :=
        if r.verbose >= .debug then f!"\nCondition: {r.obligation.obligation}" else f!""
      f!"Obligation: {r.obligation.label}\nProperty: {prop}{condFmt}\nResult: \
        {outcome.emoji prop r.checkLevel r.checkMode} \
        {outcome.label prop r.checkLevel r.checkMode}{modelFmt}"

/-- Compact single-line outcome string: emoji + label
    (e.g. "✅ pass", "❌ fail"). Uses the property, check level,
    and check mode stored in the result. -/
def VCResult.formatOutcome (r : VCResult) : String :=
  let prop := r.obligation.property
  if let some why := r.notChecked then s!"❓ not checked: {why}" else
  match r.outcome with
  | .ok o =>
    let suffix := o.pathSummary prop r.checkLevel r.checkMode
    s!"{o.emoji prop r.checkLevel r.checkMode} \
       {o.label prop r.checkLevel r.checkMode}{suffix}"
  | .error e => s!"🚨 {toString e}"

/-- Deductive-mode success: the assertion's validity is proven (`isPass`).
    Includes unreachable paths (vacuously true). For bug-finding mode,
    use `isBugFindingSuccess` instead. -/
def VCResult.isSuccess (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o => o.isPass
  | .error _ => false

/-- Deductive-mode failure: the assertion can be false on some reachable path.
    For bug-finding mode, use `isBugFindingFailure` instead. -/
def VCResult.isFailure (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o => o.alwaysFalseAndReachable || o.alwaysFalseReachabilityUnknown || o.canBeTrueOrFalseAndIsReachable || o.canBeFalseAndIsReachable
  | .error _ => false

def VCResult.isUnknown (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o => o.isUnknown
  | .error _ => false

def VCResult.isImplementationError (vr : VCResult) : Bool :=
  match vr.outcome with
  | .error (.encoding _) | .error (.solverCrash _) => true
  | _ => false

def VCResult.isTimeout (vr : VCResult) : Bool :=
  match vr.outcome with
  | .error (.solverTimeout _) => true
  | _ => false

def VCResult.isNotSuccess (vcResult : Core.VCResult) :=
  !Core.VCResult.isSuccess vcResult

/-- Whether `verify` reports the result as passed in deductive mode, in its summary, its exit
    code and its stop under `--stop-on-first-error` (which stops at the first result that does
    not pass). An assertion passes when its validity is proven (`isSuccess`), and a cover when
    its outcome passes (`VCOutcome.coverPasses`). In deductive mode a cover gets only the
    satisfiability check (`checksFor`), so a satisfied cover never has a proven validity. In
    bug-finding mode an assertion that can be true does not pass by this predicate, though its
    line, diagnostic and SARIF level read it as passing. This predicate is for reporting only:
    the deductive-verification verdicts read `isSuccess`, since a satisfied cover proves no
    property. -/
def VCResult.passes (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o =>
    if vr.obligation.property == .cover then o.coverPasses
    else o.isPass
  | .error _ => false

/-- An obligation a run stopped at its first error did not ask (`VCResult.notChecked`). -/
def VCResult.isNotChecked (vr : VCResult) : Bool :=
  vr.notChecked.isSome

/-- The result of an obligation a run did not ask because it stopped at an earlier one, `after`
    when it is known (`stopOnFirstError`): `unknown` for both checks, so neither a pass nor a
    failure, marked with the reason (`VCResult.notChecked`). -/
def VCResult.ofNotChecked (obligation : ProofObligation Expression) (options : VerifyOptions)
    (after : Option String) : VCResult :=
  let why := match after with
    | some l => s!"the run stopped after {l}"
    | none => "the run stopped at the first error"
  { obligation,
    outcome := .ok { satisfiabilityProperty := .unknown none, validityProperty := .unknown none },
    verbose := options.verbose, checkLevel := options.checkLevel, checkMode := options.checkMode,
    notChecked := some why }

def VCResult.isUnreachable (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o => o.unreachable
  | .error _ => false

def VCResult.isBugFindingSuccess (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o => o.bugFindingSuccess
  | .error _ => false

def VCResult.isBugFindingFailure (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o => o.bugFindingFailure
  | .error _ => false

/-- Weaker gate than `VCResult.isUnknown`: triggers when the *validity* component is
    unknown, regardless of satisfiability.  Used by `requeryDropAxioms` because nat
    VCs with bridge axioms land in `satisfiableValidityUnknown` (sat + unknown
    validity), which `VCResult.isUnknown` — requiring both components unknown — does
    not catch. -/
def VCResult.hasValidityUnknown (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o => match o.validityProperty with | .unknown _ => true | _ => false
  | .error _ => false

/-- True when either SMT property inside a successful outcome is `.err`.
    Complements `isImplementationError`, which covers the outer `.error` case. -/
def VCResult.hasSMTError (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o => o.hasSMTError
  | .error _ => false

abbrev VCResults := Array VCResult

def VCResults.format (rs : VCResults) : Format :=
  let rsf := rs.map (fun r => f!"{Format.line}{r}")
  Format.joinSep rsf.toList Format.line

instance : ToFormat VCResults where
  format := VCResults.format

instance : ToString VCResults where
  toString rs := toString (VCResults.format rs)

/-- Merge two `VCResult`s from different paths to the same assertion.
    Outcomes are merged at the `VCOutcome` level (sat dominates).
    The first result's obligation metadata is preserved.
    The model from the result with a sat outcome is preferred. -/
def VCResult.merge (a b : VCResult) : VCResult :=
  match a.outcome, b.outcome with
  | .error _, _ => a  -- preserve errors
  | _, .error _ => b
  | .ok oa, .ok ob =>
    let merged := oa.merge ob
    -- Keep the model from whichever result had a sat satisfiability or validity
    let src := if oa.satisfiabilityProperty.isSat || oa.validityProperty.isSat then a else b
    { a with outcome := .ok merged, lexprModel := src.lexprModel,
             modelMissing := src.modelMissing,
             -- Each check keeps the `checkModelMissing` and `checkModels` components of the
             -- result whose model `oa.merge ob` keeps for that check.
             checkModelMissing :=
               ((if oa.satisfiabilityProperty.isSat then a else b).checkModelMissing.1,
                (if oa.validityProperty.isSat then a else b).checkModelMissing.2),
             checkModels :=
               ((if oa.satisfiabilityProperty.isSat then a else b).checkModels.1,
                (if oa.validityProperty.isSat then a else b).checkModels.2),
             -- The line keeps the reason a piece was not checked when that is why it is
             -- undecided: every other piece passed.
             notChecked :=
               let explained (r : VCResult) (o : VCOutcome) :=
                 r.notChecked.isSome || o.validityProperty == .unsat
               -- A cover a checked path already satisfies is decided.
               let decided := a.obligation.property == .cover && merged.isSatisfiable
               if explained a oa && explained b ob && !decided then a.notChecked <|> b.notChecked
               else none }

/-- The grouping key of a `VCResult` (`mergeByAssertion`). A result with a source range is keyed
    by its display label (property summary, else label), its primary `FileRange` and the related
    `FileRange`s (from inlining). A range-less result is keyed by its check's label and metadata
    when the check is marked as the only one with them (`isOnlyCheck`), so its per-path results
    are grouped, and otherwise by a key of its own (`uid`, then incremented), so it is merged
    with no other result. -/
private def vcResultGroupKey (r : VCResult) (uid : Nat) : String × Nat :=
  let displayLabel := r.obligation.metadata.getPropertySummary.getD r.obligation.label
  let md := r.obligation.metadata
  let noRange : String × Nat :=
    if isOnlyCheck md then (s!"{r.obligation.label}@{repr md}", uid)
    else (s!"{displayLabel}@__unique_{uid}", uid + 1)
  match Imperative.getFileRange r.obligation.metadata with
  | some fr =>
    if fr.range.isNone then noRange
    else
      let related := Imperative.getRelatedFileRanges r.obligation.metadata
      let relatedKey := related.foldl (fun acc r => s!"{acc}+{repr r}") ""
      (s!"{displayLabel}@{repr fr}{relatedKey}", uid)
  | none => noRange

/-- Merge the `VCResults` of the same check (same key, `vcResultGroupKey`): its source location
    and related locations from inlining, or, for a range-less result of a check marked as the
    only one with its label and metadata (`isOnlyCheck`), those. Any other range-less result
    gets its own key and is merged with no other. Outcomes are merged at the `VCOutcome` level:
    if a proposition is sat on any path, the merged result is sat. Preserves first-occurrence
    order. -/
def VCResults.mergeByAssertion (rs : VCResults) : VCResults :=
  let (resultsByKey, order, _) := rs.foldl
    (init := (Std.HashMap.emptyWithCapacity (α := String) (β := VCResult),
              (#[] : Array String),
              (0 : Nat)))
    fun (resultsByKey, order, uid) r =>
      let (k, uid) := vcResultGroupKey r uid
      match resultsByKey.get? k with
      | some existing =>
        (resultsByKey.insert k (existing.merge r), order, uid)
      | none =>
        (resultsByKey.insert k r, order.push k, uid)
  order.filterMap fun k => resultsByKey.get? k

/-- The counterexample a pair of check results carries: the satisfiability check's model first,
    then the validity check's, a candidate model from `unknown` counting too. -/
def modelOfResultsWith (constructorNames : Std.HashSet String)
    (satResult validityResult : SMT.Result) : LExprModel :=
  match satResult, validityResult with
  | .sat m, _ | _, .sat m | .unknown (some m), _ | _, .unknown (some m) =>
    convertModel m constructorNames
  | _, _ => []

/-- `modelOfResultsWith` with the constructor names of `ctx`. -/
def modelOfResults (ctx : SMT.Context) (satResult validityResult : SMT.Result) : LExprModel :=
  modelOfResultsWith (SMT.Context.getConstructorNames ctx) satResult validityResult

/-- What a check reports about its counterexample beside the model reported: the variables
    asked for that the model reported has no value for (`VCResult.modelMissing`), the same for
    each check's own model (`VCResult.checkModelMissing`), and each check's own model
    (`VCResult.checkModels`). -/
structure ModelReport where
  missing : List String := []
  checkMissing : List String × List String := ([], [])
  checkModels : LExprModel × LExprModel := ([], [])

/-- The counterexample of the check results `satResult` and `validityResult`, keeping in every
    model only the variables `keep` accepts: the model reported (`modelOfResults`) and its
    `ModelReport`, whose lists of missing variables name, in `requested` order, the names in
    `requested` the model has no value for, and are empty for an empty model. -/
def reportModelsWith (constructorNames : Std.HashSet String)
    (satResult validityResult : SMT.Result)
    (requested : List String) (keep : String → Bool) : LExprModel × ModelReport :=
  let kept (m : LExprModel) : LExprModel := m.filter fun (name, _) => keep name.name
  let missingOf (m : LExprModel) : List String := if m.isEmpty then [] else
    requested.filter fun v => !m.any (·.1.name == v)
  let model := kept (modelOfResultsWith constructorNames satResult validityResult)
  let checkModels := (kept (modelOfResultsWith constructorNames satResult .unsat),
    kept (modelOfResultsWith constructorNames .unsat validityResult))
  (model, ⟨missingOf model, (missingOf checkModels.1, missingOf checkModels.2), checkModels⟩)

/-- `reportModelsWith` with the constructor names of `ctx`. -/
def reportModels (ctx : SMT.Context) (satResult validityResult : SMT.Result)
    (requested : List String) (keep : String → Bool) : LExprModel × ModelReport :=
  reportModelsWith (SMT.Context.getConstructorNames ctx) satResult validityResult requested keep

/-- `r` with its counterexample read from its outcome as `reading` says (`reportModelsWith`), in
    the program's variables (`LExprModel.atCheck`): what a per-obligation back end reports. -/
def VCResult.withModelsRead (r : VCResult) (reading : ModelReading) : VCResult :=
  match r.outcome with
  | .error _ => r
  | .ok o =>
    let isReported := Core.SMT.isReportedName reading.definedNames
    let (model, report) := reportModelsWith reading.constructorNames o.satisfiabilityProperty
      o.validityProperty (reading.requested.filter isReported) isReported
    let atCheck := LExprModel.atCheck r.obligation.metadata
    let missingAt := LExprModel.missingAtCheck r.obligation.metadata
    { r with lexprModel := atCheck model, modelMissing := missingAt report.missing,
             checkModelMissing :=
               (missingAt report.checkMissing.1, missingAt report.checkMissing.2),
             checkModels :=
               (some (atCheck report.checkModels.1), some (atCheck report.checkModels.2)),
             modelReading := some reading }

/-- Which of the two solver checks an obligation needs, shared by every back end so they agree on
    what a verdict means. It is asked per obligation: an obligation
    annotated for a full check always gets both, and in deductive mode a property that passes when
    unreachable is checked only for validity while one that does not is checked only for
    satisfiability. -/
def checksFor (property : Imperative.PropertyType)
    (md : Imperative.MetaData Expression) (options : VerifyOptions) : Bool × Bool :=
  if Imperative.MetaData.hasFullCheck md then (true, true)
  else
    match options.checkMode, options.checkLevel with
    | _, .full => (true, true)
    | .bugFindingAssumingCompleteSpec, _ => (true, true)
    | .deductive, _ | .deductiveAssumingSatisfiablePaths, _ =>
      if property.passWhenUnreachable then (false, true) else (true, false)
    | .bugFinding, _ => (true, false)

/-- The axiom-relevance cache that `mode` needs for `prog`, or `none` when
    pruning is off. -/
def axiomCacheFor (mode : IrrelevantAxiomsMode) (prog : Program) :
    Option IrrelevantAxioms.Cache :=
  if mode == .Off then none
  else some (IrrelevantAxioms.Cache.build prog
    (directed := mode == .Directed))

/-- The names under which the axiom-relevance query may know the function `op`: its own name,
    and its base name with any monomorphization mangling removed. An obligation is post-`MonomorphizeFunctions`,
    so its function references carry mangled names (`$__mono#f#int`), whereas the axiom
    program, cache and call graph the query runs against are the pre-pipeline program, which
    names the base `f`. Without demangling, a specialized function's axiom would be deemed
    irrelevant and pruned, turning a valid goal into a false alarm. An unmangled name gives
    only itself. Every seed name, the goal's and the path's, goes through this function.

    It decodes by name, under any prefix monomorphization can choose (`monoPrefix` followed by
    underscores, `choosePrefix`): copies of program functions are program declarations and
    carry no mark (`FuncAttr.monoCopyOf` marks factory copies only), and the prefix chosen
    for a program is not known here. A name that decodes seeds both itself and its base, so
    a user function named like a copy keeps its own axioms and only adds its look-alike
    base's, which are true. -/
def seedNames (op : CoreIdent) : List String :=
  let n := op.toPretty
  let b := Core.NameMangling.demangledBaseNameAnyPrefix n
  if b == n then [n] else [n, b]

/-- What the per-obligation steps read off one expression of a path condition. Consecutive
    obligations share most of their path, by pointer, so these are computed once per
    expression (`ExprFactsCache`) instead of once per expression per obligation.
    - `ops`: its function names, as the axiom-relevance seeds name them (`seedNames`);
    - `opsLast`: `List.uniqKeepLast ops`. `uniqKeepLast` of a concatenation is unchanged
      when each part is first replaced by its own `uniqKeepLast`: a name's last occurrence
      in the whole is its last occurrence in the last part that has it;
    - `vars`: its free variables, each one's first occurrence only. Symmetrically,
      `eraseDups` of a concatenation is unchanged when each part is deduplicated first. -/
structure ExprFacts where
  ops : Thunk (List String)
  opsLast : Thunk (List String)
  vars : Thunk (List (Lambda.IdentT Lambda.LMonoTy Unit))

def exprFacts (e : Expression.Expr) : ExprFacts :=
  let ops := Thunk.mk fun _ => (Lambda.LExpr.getOps e).flatMap seedNames
  { ops, opsLast := Thunk.mk fun _ => ops.get.uniqKeepLast,
    vars := Thunk.mk fun _ => Strata.Util.OrderedSet.eraseDups (Lambda.LExpr.freeVars e) }

/-- `exprFacts`, memoized by the expression's address (see `Strata.PtrCache`). -/
abbrev ExprFactsCache := Strata.PtrCache.PtrCache exprFacts

def ExprFactsCache.empty : ExprFactsCache := Strata.PtrCache.PtrCache.empty

def ExprFactsCache.facts (e : Expression.Expr) : StateM ExprFactsCache ExprFacts := do
  -- The miss continuation is an explicit lambda, so `exprFacts e` is built only on a miss.
  let k : Strata.PtrCache.PtrCacheM exprFacts e := fun c => (⟨exprFacts e, rfl⟩, c)
  return (← Strata.PtrCache.evalPtrCache e k).output

/-- Run `m` against the cache in `ref`. The cache is taken out of the reference while `m`
    runs, so its table stays unshared and is updated in place. -/
def ExprFactsCache.runIn {α : Type} (ref : IO.Ref ExprFactsCache) (m : StateM ExprFactsCache α) :
    BaseIO α :=
  ref.modifyGet fun c => m.run c

/-- The expressions of `assumptions` whose function names seed the relevance query, in order:
    every expression of every entry, except those of the assumptions labelled in `axiomSet`. -/
def seedExprs (assumptions : Imperative.PathConditions Expression)
    (axiomSet : Std.HashSet String) : Array Expression.Expr := Id.run do
  let mut acc : Array Expression.Expr := #[]
  for pc in assumptions do
    for entry in pc do
      match entry with
      | .assumption label e => if !axiomSet.contains label then acc := acc.push e
      | .varDecl _ _ (.det e) => acc := acc.push e
      | .varDecl _ _ .nondet => pure ()
      | .distinct _ exprs => for e in exprs do acc := acc.push e
  return acc

/-- The function names of `seedExprs`, demangled, concatenated in order. -/
def antecedentOpsCached (assumptions : Imperative.PathConditions Expression)
    (axiomSet : Std.HashSet String) : StateM ExprFactsCache (List String) := do
  let mut acc : Array (List String) := #[]
  for e in seedExprs assumptions axiomSet do
    acc := acc.push (← ExprFactsCache.facts e).ops.get
  return acc.toList.flatten

/-- `List.uniqKeepLast (consequentFns ++ ops)`, where `ops` is `antecedentOpsCached`, built
    from the back without concatenating: the `opsLast` of `seedExprs` from the last
    expression to the first, then `consequentFns`, each name kept the first time it is met
    (`List.keepLastStep`), which is its last occurrence in the whole (`ExprFacts`). -/
def seedsKeepLastCached (consequentFns : List String)
    (assumptions : Imperative.PathConditions Expression) (axiomSet : Std.HashSet String) :
    StateM ExprFactsCache (List String) := do
  let mut acc : Std.HashSet String × List String := ({}, [])
  for e in (seedExprs assumptions axiomSet).reverse do
    acc := (← ExprFactsCache.facts e).opsLast.get.reverse.foldl List.keepLastStep acc
  return (consequentFns.reverse.foldl List.keepLastStep acc).2

/-- `formatProofObligation` with the read definitions of the obligation listed after its
    property, as `name := value`. -/
def formatProofObligationWithReads (ob : Imperative.ProofObligation Expression) :
    Std.Format :=
  formatProofObligationWith (some (unreadDefinitions (readStateOf ob.assumptions.reverse) ob)) ob

/-- `formatProofObligations` with each obligation's read definitions, the read states computed
    incrementally along the obligations (`readFold`). -/
def formatProofObligationsWithReads (obs : Array (Imperative.ProofObligation Expression)) :
    Std.Format :=
  let init : Imperative.PathConditions.FoldState ReadState Unit Expression := .init {}
  let (fmts, _) := obs.foldl (init := (#[], init)) fun (fmts, st) ob =>
    match (readFold.advance ob.assumptions.reverse).exec st with
    | .ok st =>
      (fmts.push (formatProofObligationWith (some (unreadDefinitions st.current ob)) ob), st)
    | .error e => nomatch e
  Std.Format.joinSep fmts.toList "\n"

/-- `ps` without the assumptions and distinctness facts whose label is in `labels`; every
    variable declaration and definition is kept, whatever its name. -/
def removeLabeled (ps : PathConditions Expression) (labels : List String) :
    PathConditions Expression :=
  let labels : Std.HashSet String := Std.HashSet.ofList labels
  ps.map fun pc => pc.filter fun
    | .varDecl .. => true
    | e => !labels.contains e.name

/--
Preprocess a proof obligation using symbolic simulation.
Returns the symbolic results for satisfiability and validity independently
(`some r` if the evaluator can determine it, `none` if the solver is needed),
plus the labels of axiom assumptions found irrelevant to this obligation
(empty when pruning is off or inapplicable). The returned obligation has the
pruned axioms removed from its assumptions; the labels let a caller that
needs the *original* assumptions (e.g. for cross-obligation sharing) apply
the pruning at emission time instead. The removal keeps every definition,
whatever its name (`removeLabeled`).

`evaluated` is the caller's `evaluatorResults` for the obligation, computed
here when absent. The definitions named in `unread` (`unreadDefinitions`),
which the caller leaves out of the query, are left out of the axiom-relevance
seeds too.
-/
def preprocessObligation (obligation : ProofObligation Expression) (p : Program)
    (options : VerifyOptions) (satisfiabilityCheck validityCheck : Bool)
    (axiomCache : Option IrrelevantAxioms.Cache := .none)
    -- Names of axiom assumptions, excluded from the relevance seeds.
    (axiomNames : List String := [])
    -- The program the non-directed relevance query runs against; defaults
    -- to `p`.
    (axiomProgram : Option Program := .none)
    -- Per-expression function names, shared across a caller's obligations; a fresh cache
    -- for this obligation when absent. The seeds are the same either way.
    (exprCache : Option (IO.Ref ExprFactsCache) := .none)
    -- Each function's relevant axioms, shared across a caller's obligations, which must all
    -- be asked against the same `axiomCache` and axiom program; a fresh memo when absent.
    -- Same result.
    (relevanceMemo : Option (IO.Ref IrrelevantAxioms.RelevanceMemo) := .none)
    (evaluated : Option (Option SMT.Result × Option SMT.Result) := .none)
    (unread : Std.HashSet String := {})
    : EIO Message (ProofObligation Expression × Option SMT.Result × Option SMT.Result × List String) := do
  let (peSatResult, peValResult) := evaluated.getD
    (evaluatorResults obligation options.checkMode satisfiabilityCheck validityCheck)
  -- If evaluator resolved both, log for the assert(false) case
  if let (some _, some (.sat _)) := (peSatResult, peValResult) then
    if obligation.property == .assert then
      let prog := f!"\n\n[DEBUG] Evaluated program:\n{Core.formatProgram p}"
      dbg_trace f!"\n\nObligation {obligation.label}: failed!\
                   \n\nResult obtained during evaluation.\
                   {if options.verbose >= .debug then prog else ""}"
  -- Apply axiom pruning if needed.
  -- Axiom removal is unsound for cover obligations (removing axioms weakens
  -- path conditions, potentially making unreachable paths appear satisfiable).
  let (obligation, prunedAxiomLabels) ←
    match options.removeIrrelevantAxioms, axiomCache, obligation.property with
    | .Off, _, _ | _, .none, _ | _, _, .cover => pure (obligation, [])
    | mode, .some cache, _ => -- All property types except `.cover`.
      if peSatResult.isSome && peValResult.isSome then pure (obligation, [])
      else do
        -- Named as the path's seeds are (`seedNames`), so that a monomorphized
        -- function's axioms are not pruned.
        let consequentFns := obligation.obligation.getOps.flatMap seedNames
        -- Seeding from axioms would keep every axiom.
        let axiomSet := Std.HashSet.ofList axiomNames
        let exprCache ← match exprCache with
          | some ref => pure ref
          | none => (IO.mkRef ExprFactsCache.empty : BaseIO _)
        let relevanceMemo ← match relevanceMemo with
          | some ref => pure ref
          | none => (IO.mkRef ({} : IrrelevantAxioms.RelevanceMemo) : BaseIO _)
        -- The definitions named in `unread` are left out of the seeds.
        let seedAssumptions := (ProofObligation.withoutDefinitions obligation unread).assumptions
        let seeds ← match cache with
          | .directed _ =>
            (consequentFns ++ ·) <$>
              ExprFactsCache.runIn exprCache (antecedentOpsCached seedAssumptions axiomSet)
          | .callGraph .. =>
            if mode == .Precise then
              ExprFactsCache.runIn exprCache
                (seedsKeepLastCached consequentFns seedAssumptions axiomSet)
            else pure consequentFns
        let irrelevantAxioms ← (relevanceMemo.modifyGet fun memo =>
          IrrelevantAxioms.getIrrelevantAxiomsMemo (axiomProgram.getD p) cache seeds memo :
          BaseIO _)
        let newAssumptions := removeLabeled obligation.assumptions irrelevantAxioms
        pure ({ obligation with assumptions := newAssumptions }, irrelevantAxioms)
  return (obligation, peSatResult, peValResult, prunedAxiomLabels)

/-- The procedure filters of `--procedures`, as the default order and the passive
    VC order place them: one before call elimination, which keeps the named
    procedures and their transitive callees (whose contracts call elimination
    reads), and one after precondition elimination, which keeps only the named
    procedures and drops the lemmas not named. Both are empty without
    `--procedures`. -/
def procedureFilterPhases (options : VerifyOptions) : List PipelinePhase × List PipelinePhase :=
  match options.proceduresToVerify with
  | some ps => ([filterProceduresPipelinePhase ps],
                [filterProceduresPipelinePhase ps (keepUnlistedLemmas := false)])
  | none => ([], [])

/-- The Core verification pipeline phases. Each entry pairs a program
    transformation with its per-obligation model validation. The pipeline
    extracts transforms from this list, and the validation extracts phases,
    ensuring they stay in sync.

    Call elimination always runs as a standalone program-to-program pass.
    When `procs` is provided (targeted verification), `filterProcedures`
    appears twice, as an ordinary phase each time: a caller who does not
    filter simply leaves both out. All filter phases are model-preserving
    since they only remove information without introducing
    over-approximations.

    The two occurrences do different work. The first restricts the program to
    the requested procedures, keeping their transitive callees because
    `CallElim` still needs the callees' contracts. The second, after
    `CallElim`, `TermCheck` and `PrecondElim`, discards those callees now that
    their contracts have been inlined; it names the requested procedures and
    drops the lemmas no declaration lists. The well-formedness and termination lemmas of a
    requested procedure or function survive because it lists them in its
    `lemmas`; those of other functions are pruned.

    A single filter would suffice if the first pass kept each callee as its
    contract alone, with the body removed: `CallElim` would consume those
    declarations and they would fall away, leaving nothing for a second pass to
    collect. That requires changing what the filter produces.

    `loopElimPipelinePhase` is placed last because loop elimination happens
    during evaluation (not as a program-to-program pass), making it the
    closest phase to SMT.

    `typeCheck` comes first and checks the whole program as written, so an ill-typed
    procedure or ill-formed call is reported even when the filter then drops it. Every later
    phase relies on its annotations and on the well-formed calls it establishes. The filter
    follows. Without `--vcgen symexec`, `assertNoCFGBodies` comes next, so a CFG body is refused
    by a message naming the fact. Under `--vcgen symexec` CFG bodies go on to the path
    explorer: before type checking, `hoistNondetChoices` declares the choices of
    nondeterministic `goto`s in CFG loops at the entry; after the filter, `cfgLoopElim` cuts
    the loops of CFG bodies at their headers; call elimination and precondition elimination
    rewrite the commands of their blocks, and the other phases keep them as they are. -/
def transformPipelinePhases (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default) :
    List PipelinePhase :=
  let (filterPhases, postFilterPhases) := procedureFilterPhases options
  let symExecCFG := options.vcgen matches .symexec _
  let cfgCheck := if symExecCFG then [] else [ProgramFact.assertPhase .noCFGBodies]
  -- The filter runs before `assertNoCFGBodies`, so a caller naming structured
  -- procedures to verify is not refused for an excluded CFG body.
  -- Under `--vcgen symexec` the loops of CFG bodies are cut at their headers before call
  -- elimination, so every later phase sees acyclic CFG bodies. The choices of
  -- nondeterministic `goto`s in CFG loops are declared at the entry before type checking,
  -- which rejects a declaration on a cycle.
  let hoistChoices := if symExecCFG then [hoistNondetChoicesPipelinePhase] else []
  let cutCFGLoops := if symExecCFG then [cfgLoopElimPipelinePhase] else []
  hoistChoices ++ [typeCheckPipelinePhase options (moreFns := moreFns)] ++ filterPhases ++
    cfgCheck ++ cutCFGLoops ++
    [callElimPipelinePhase, termCheckPipelinePhase,
      precondElimPipelinePhase options.effectiveContractWF, seqTotalizePipelinePhase]
    ++ postFilterPhases ++ [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase]

/-- Symbolic-evaluation pipeline phase: partially evaluates the program into
    the passive proof-obligation form consumed by obligation extraction.

    Requires `noNondetGuards`, which `NondetElim.nondetElimPipelinePhase` establishes:
    `Core.Statement.eval` rejects a surviving nondeterministic guard. -/
def symbolicEvalPipelinePhase
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default) : PipelinePhase :=
  -- `noBetaRedexes` is the one fact this phase cannot claim: partial-evaluation
  -- inlining introduces redexes. It requires `noLoops`, so the loop facts it
  -- carries forward were established upstream; it preserves rather than
  -- re-establishes them. `noNondetGuards` is not preserved: the output separates
  -- obligations with `ite *`.
  modelPreservingPipelinePhase "symbolicEval" (maintainsIdentPrefixes := true)
    (requires := factSet![.noCFGBodies, .noLoops, .noNondetGuards, .typeAnnotated])
    (establishes := factSet![.noCalls, .staticSingleAssignment, .hasObligationForm,
                             .noProcedureContracts, .noInits])
    (preserves := factSet![.noCFGBodies, .noLoops, .noLoopInvariants, .noLoopMeasures,
                         .noPrecondsFromFuncs,
                         .noPolymorphicProcedures,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered])
    -- Its output carries names it does not choose, so the prefixes are collected again.
    fun prog => Transform.recollectIdentPrefixes prog do
      let (prog', stats) ← Transform.liftDiag (Core.toCoreProofObligationProgram options prog moreFns |>.mapError
        fun err => { err with message := s!"❌ Symbolic evaluation error.\n{err.message}" })
      modify fun σ => { σ with statistics := σ.statistics.merge stats }
      return (true, prog')

/-- The declaration pipeline phase, the first phase `--vcgen wp` runs: the program-level
    declarations symbolic evaluation produces for the program without its procedures (type
    declarations, functions, `distinct` declarations) replace the program's, every axiom and
    every procedure is kept unchanged, and each lemma becomes an obligation unit (a procedure
    asserting its obligation). It evaluates no procedure, so it requires of them only the
    annotations the back end reads; it keeps every procedure, emits obligation units without
    loops, calls, contracts, type parameters or nondeterministic guards, and its functions are
    those symbolic evaluation emits. -/
def declObligationsPipelinePhase
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default) : PipelinePhase :=
  modelPreservingPipelinePhase "declObligations" (maintainsIdentPrefixes := true)
    (requires := factSet![.typeAnnotated])
    (establishes := factSet![])
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants, .noLoopMeasures,
                         .noPrecondsFromFuncs, .noNondetGuards,
                         .noPolymorphicProcedures,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered, .noCFGCycles])
    -- The output keeps the input's record and adds the prefixes of the lemmas' obligation
    -- units and `Lambda.callTyVarPrefix`, the type variables evaluation gives a type parameter a
    -- call does not determine when it unfolds a function's body (`LFunc.instanceSubst`), as in
    -- the recursive axioms of the functions it emits.
    fun prog => do
      let (prog', stats, unitPrefixes) ← Transform.liftDiag
        (declObligationsProgramWithPrefixes options prog moreFns |>.mapError fun err =>
          { err with message := s!"❌ Declaration error.\n{err.message}" })
      modify fun σ => { σ with statistics := σ.statistics.merge stats }
      Transform.recordIdentPrefixes (Lambda.callTyVarPrefix :: unitPrefixes) prog
        (pure (true, prog'))

/-- The phases `--vcgen wp` runs in place of `symbolicEvalPipelinePhase`: the declaration phase,
    the WP phase, the SSA phase, then the loop that repeats beta reduction, guard forwarding, the
    inlining of single-use definitions, the erasure of unread definitions, guard propagation and
    the constructor fold until a round changes nothing (`wpRewriteLoopPipelinePhase`). -/
def wpVCGenPhases (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default) : List PipelinePhase :=
  [declObligationsPipelinePhase options moreFns, wpPipelinePhase moreFns, ssaPipelinePhase moreFns,
    wpRewriteLoopPipelinePhase moreFns]

/-- Experimental alternative to `symbolicEvalPipelinePhase` (`--vcgen symexec`): obligations by
    symbolic execution on the monadic interpreter (`toSymExecObligationProgram`). Requires the
    facts `SymExec.symExecRequires` lists (built from that list, so the two cannot drift). A
    `policy` (any Lean merge policy) replaces the preset `options.symExecMode` names.

    Its output declares by `init`s the symbols it names merged and assigned values with
    (`SymExec.newEntries`), so it does not establish `noInits`. -/
def symExecPipelinePhase
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default)
    (policy : Option SymExec.MergePolicy := none) : PipelinePhase :=
  -- Its output's only procedure is the obligation procedure, whose body is structured, so it
  -- establishes `noCFGBodies` for the CFG bodies it accepts.
  -- A phase list spells the phase with the merge mode it runs under, unless that is the
  -- default (`merged`), which the bare name selects.
  let spelling := match policy, options.vcgen with
    | none, .symexec .never => "symExec:per-path"
    | none, .symexec (.pathsAbove k) => s!"symExec:merge-above:{k}"
    | _, _ => "symExec"
  let p := modelPreservingPipelinePhase "symExec" (maintainsIdentPrefixes := true)
    (requires := ProgramFactSet.ofList SymExec.symExecRequires)
    (establishes := factSet![.noCFGBodies, .staticSingleAssignment, .hasObligationForm,
                             .noProcedureContracts])
    (preserves := factSet![.noCalls, .noLoops, .noLoopInvariants, .noLoopMeasures,
                         .noPrecondsFromFuncs,
                         .noPolymorphicProcedures,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered])
    -- It claims `SymExec.defaultSymPrefix`: when the program has no name with it, the explorer
    -- skips collecting each procedure's names. The output records the input's prefixes, that one,
    -- `Lambda.callTyVarPrefix` and the lemma blocks' (`symExecObligationProgramWithPrefixes` says
    -- why these cover it), with no walk over the output.
    fun prog => Transform.withClaimedPrefixes "symExec" [SymExec.defaultSymPrefix] prog
      fun free => do
        let (prog', stats, lemmaPrefixes) ← Transform.liftDiag
          (symExecObligationProgramWithPrefixes options prog moreFns policy free |>.mapError
            fun err => { err with message := s!"❌ Symbolic execution error.\n{err.message}" })
        modify fun σ => { σ with statistics := σ.statistics.merge stats }
        return (true, prog'.addIdentPrefixes (Lambda.callTyVarPrefix :: lemmaPrefixes))
  { p with spelling }

/-- The passive VC pipeline phase (`--vcgen uwp/usp`): each procedure that is not an
    obligation unit becomes an obligation procedure (`PassiveVC.passiveVCProgram`), whose
    body declares the variables and definitions of its verification conditions and has one
    branch per assertion or cover. Structured and CFG bodies are both lowered, so it
    establishes `noCFGBodies`. It requires a call-free program with no structured loop and
    no CFG cycle (`noLoops`, `noCFGCycles`: the phases that eliminate loops run earlier).
    Every other declaration is kept. `prefixes` are the validation prefixes of the
    phases before it (`AbstractedPhase.validationPrefixes`), whose labels it keeps
    on the obligations' paths. The names it introduces also avoid those of the functions
    in the transform state's factory, which holds the functions given outside the program
    (`moreFns`, which `verifyPipeline` seeds it with), so no pipeline can leave them out. -/
def passiveVCPipelinePhase (vcMode : VCGenMode) (prefixes : List String) : PipelinePhase where
  maintainsIdentPrefixes := true
  -- The names it introduces are incarnations `x@n` and renamed declarations `x$u…` of the
  -- program's names `x`, the lowering's labels (under
  -- `Imperative.StructuredToUnstructured.s2uPrefix`) and labels extending them or starting with
  -- a character other than `$__`'s (`$gT$…`, `$edge$…`, `$return`), and definitions under
  -- `PassiveVCGen.Naming.defPrefix` (`$__vc`, or a longer prefix without `$__`). An extension of a
  -- name starts with every prefix that name does, so the output records the input's prefixes
  -- and these two, with no walk over the output.
  transform prog := Transform.recordIdentPrefixes
      [Imperative.StructuredToUnstructured.s2uPrefix, ({} : PassiveVCGen.Naming).defPrefix] prog do
    let F ← Transform.getFactory
    let prog' ← Transform.liftDiag
      (PassiveVC.passiveVCProgram (PassiveVC.vcModeToMethod vcMode) prog
          (prefixes ++ [PassiveVCGen.joinResetLabel])
          (F.toArray.toList.map (·.name.name))
        |>.mapError fun err =>
        Strata.Message.fromString s!"❌ Passive VC generation error.\n{err}")
    return (true, prog')
  phase.name := "passiveVC"
  -- A phase list spells the phase with its generator, so that the order `--display-phases`
  -- prints under `--vcgen uwp`, given back to `--phases`, runs `uwp`.
  spelling := if vcMode == .uwp then "passiveVC:uwp" else "passiveVC:usp"
  phase.validationPrefixes := [PassiveVCGen.joinResetLabel]
  -- A result resting on a reset at a join (a variable written different lambdas
  -- on different paths) is not about the program, so it is not reported as definite.
  phase.getValidation obligation :=
    if obligationHasLabelPrefix obligation PassiveVCGen.joinResetLabel then
      .modelToValidate (fun _ _ => /- TODO -/ none)
    else .modelPreserving
  requires := factSet![.noCalls, .noLoops, .typeAnnotated, .noCFGCycles]
  establishes := factSet![.noCFGBodies, .noLoops, .staticSingleAssignment,
                          .hasObligationForm, .noProcedureContracts]
  preserves := factSet![.wellFormedCalls, .noCalls, .noPrecondsFromFuncs,
                        .noPolymorphicProcedures, .noPolymorphicFunctions, .typeAnnotated]

/-- The phases `--vcgen uwp/usp` runs, in place of the whole default order: type
    checking and the procedure filters of `transformPipelinePhases` (the second filter
    after precondition elimination); CFG loop elimination, which cuts the loops of CFG
    bodies at their headers; call elimination; the termination check,
    precondition elimination and the rewrite of checked sequence operations to their
    total twins; the invariant and measure assertions and loop
    elimination of structured bodies (a CFG body is left to the CFG phase); opaque
    type parameters and function monomorphization; simplification, which unfolds calls of
    recursive functions on values as in the default order (`simplifyPhase`);
    the declaration phase, which builds the lemmas' obligation units; the passive VC
    phase; and beta reduction. Structured and CFG bodies are both accepted. -/
def passiveVCGenPhases (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default) : List PipelinePhase :=
  let (filterPhases, postFilterPhases) := procedureFilterPhases options
  -- As in `transformPipelinePhases`, `typeCheck` comes first, and every later phase keeps
  -- the expressions it annotates annotated.
  -- The choices of nondeterministic `goto`s in CFG loops are declared at the entry first,
  -- since type checking rejects a declaration on a cycle.
  let before := [hoistNondetChoicesPipelinePhase,
      typeCheckPipelinePhase options (moreFns := moreFns)] ++ filterPhases ++
    -- CFG loop elimination comes before call elimination, so that the program its
    -- validation replays a model through still has its calls, whose callees replay runs.
    [cfgLoopElimPipelinePhase, callElimPipelinePhase, termCheckPipelinePhase,
     precondElimPipelinePhase options.effectiveContractWF, seqTotalizePipelinePhase] ++ postFilterPhases ++
    [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
     genOpaqueTypeParamsPipelinePhase,
     monomorphizeFunctionsPipelinePhase,
     simplifyPhase,
     declObligationsPipelinePhase options moreFns]
  before ++
    [passiveVCPipelinePhase options.vcgen (before.flatMap (·.phase.validationPrefixes)),
     betaReducePipelinePhase, lambdaLiftPipelinePhase]

/-- The phases that run between `transformPipelinePhases` and `symbolicEvalPipelinePhase`:
    replace procedure and lemma type parameters by opaque types, monomorphize functions,
    simplify, and eliminate nondeterminism. -/
def preSymbolicEvalPipelinePhases : List PipelinePhase :=
  [genOpaqueTypeParamsPipelinePhase,
   monomorphizeFunctionsPipelinePhase,
   simplifyPhase,
   NondetElim.nondetElimPipelinePhase]

/-- The full pipeline phases for program-to-program transforms: type checking, the transforms
    before VC generation, and the VC generation phases of `options.vcgen`. Under `--vcgen wp`,
    the default, these are the declaration, WP and SSA phases, the rewrite loop and beta
    reduction. Under `--vcgen symexec`, they are symbolic execution and beta reduction, with no
    common subexpression elimination: the explorer names large and merged values itself. Under
    `--vcgen symbolic`, they are symbolic evaluation, beta reduction and common subexpression
    elimination; CSE runs after symbolic evaluation to extract common subexpressions introduced
    by partial evaluation inlining; it is model-preserving (a pipeline that omits it is still
    sound, though solver outcomes may differ on individual obligations). Under `--vcgen symexec`
    and `--vcgen wp`, contextual rewriting (`contextualRewritePhase`) follows `betaReduce`;
    `--vcgen symbolic`, `usp` and `uwp` do not run it. -/
def corePipelinePhases
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default) : List PipelinePhase :=
  -- A variable may shadow a function, but obligation extraction and the SMT encoding put
  -- both in one namespace: the last phase renames such variables apart (`varsNotFunctions`).
  (match options.vcgen with
  | .usp | .uwp => passiveVCGenPhases options moreFns
  | .symbolic | .wp | .symexec _ =>
    transformPipelinePhases options moreFns
      ++ preSymbolicEvalPipelinePhases
      ++ (match options.vcgen with
          -- No CSE: the path explorer names merged values at joins and large assigned values
          -- at assignments (`SymExec.nameValue`), so its obligations share those values by
          -- name, and its output declares the names, which CSE's `noInits` excludes.
          | .symexec _ =>
            [symExecPipelinePhase options moreFns, betaReducePipelinePhase,
              contextualRewritePhase, lambdaLiftPipelinePhase]
          | .symbolic =>
            [symbolicEvalPipelinePhase options moreFns, betaReducePipelinePhase,
              commonSubexprElimPhase, lambdaLiftPipelinePhase]
          -- CSE requires `noInits`, which the SSA phase does not establish. The rewrite loop
          -- beta-reduces procedure bodies; `betaReducePipelinePhase` reduces the other
          -- declarations (function bodies, axioms).
          | .wp => wpVCGenPhases options moreFns ++ [betaReducePipelinePhase,
                                                     contextualRewritePhase,
                                                     lambdaLiftPipelinePhase]
          | .usp | .uwp => []))
    ++ [separateVarNamesPipelinePhase]

/-- What the back end needs of the program the pipeline hands it, as opposed to
    what one phase asks of another. A phase list that does not deliver these is
    rejected the same way as one whose phases do not fit.

    A CFG body is worse than an unsupported statement: obligation extraction
    returns *no obligations at all* for one, so every assertion in it would go
    unchecked and unreported.

    `noNondetGuards` is absent because obligation extraction accepts `ite *`;
    `hasObligationForm` states what it does require.

    `noLoopInvariants` and `noLoopMeasures` are absent because `noLoops` covers
    them; they are required by `LoopElim`, which is where they matter.

    `noLambdas` is required because the SMT encoder has no term for an
    abstraction: a function type is an array sort, and every lambda must have
    been lifted to a first-order function first. No required fact covers the
    spurious-model marker: a pipeline that meets `noLambdas` by asserting it, without
    `lambdaLift` or `lambdaLiftIfNeeded`, leaves an obligation that quantifies over a
    function type unmarked, and a possibly spurious model of it is reported as a
    counterexample.

    `varsNotFunctions` is absent although obligation extraction and the SMT encoding name a
    variable and a function alike: each back end renames such variables apart itself, with
    the run's factory, before it extracts (`ObligationExtraction.separated`), so a pipeline
    that does not end with `separateVarNames` gets the same verdicts. The default orders end
    with it all the same. Requiring the fact here would refuse every pipeline built outside
    this package until it adds the phase; that requirement is added once they have. -/
def backEndRequiredFacts : ProgramFactSet :=
  factSet![.noCFGBodies, .noCalls, .noLoops, .staticSingleAssignment,
           .noBetaRedexes, .noLambdas, .noPrecondsFromFuncs, .hasObligationForm,
           .noProcedureContracts,
           .noPolymorphicProcedures, .noPolymorphicFunctions,
           .typeAnnotated]

/-- The hint appended to a refusal that lists `varsNotFunctions` as missing: it says which
    phase to add to deliver the fact. -/
def separateVarNamesHint : String :=
  "; append the phase separateVarNames (separateVarNamesPipelinePhase) as the last phase"

/-- `err`, the refusal of the phase list `phases` run from facts `σ`, with
    `separateVarNamesHint` added when the phases compose but do not deliver `varsNotFunctions`
    and the back end requires it. It does not yet (`backEndRequiredFacts`), so for now the hint
    is never added; it takes effect when the requirement is. -/
def withSeparateVarNamesHint (σ : ProgramFactSet) (phases : List PipelinePhase) (err : String) :
    String :=
  match ValidatedPipeline.ofListFrom σ phases with
  | .ok vp =>
    if (Strata.Pipeline.missingFacts backEndRequiredFacts vp.establishes).contains
        .varsNotFunctions then err ++ separateVarNamesHint else err
  | .error _ => err

/-- The Core pipeline, checked as it is assembled: the phase list built from
    `options`, validated against the phases' contracts and against what the back
    end requires. A phase list that does not compose never becomes a pipeline, so
    callers cannot run one.

    A caller wanting a different order builds one with `Core.validatePipeline`
    (or `Core.validatePipelineFrom`) over a phase list of its own and passes the
    result to `verify`. -/
def coreValidatedPipeline
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except String (ValidatedPipeline ProgramFactSet.empty) :=
  (ValidatedPipeline.ofListDelivering "the verification back end" backEndRequiredFacts
    (corePipelinePhases options moreFns)).mapError
    (withSeparateVarNamesHint ProgramFactSet.empty (corePipelinePhases options moreFns))

/-- The model check of the markers that a front end places after a call to a procedure that
    models code Strata does not see (`externalAssumePrefix`). It is not a pipeline phase: the
    front end makes the markers before the pipeline runs. A counterexample on a path through such
    a call may come from the model of that code, not from an execution, so it is not reported as
    a failure. Where `--vcgen wp` keeps a marker under its reach condition (`markerGuards`), a
    counterexample that falsifies that condition does not pass the call, and stands. -/
def externalCallsAbstractedPhase : AbstractedPhase where
  name := "externalCalls"
  getValidation obligation :=
    markerValidation obligation [externalAssumePrefix] (guarded := [externalAssumePrefix])

/-- The abstracted phases derived from the Core pipeline phases, and the model check of a front
    end's external-call markers (`externalCallsAbstractedPhase`).

    Must be called with the same `options` as the corresponding
    `corePipelinePhases` run: the phase list's membership is
    options-dependent (`proceduresToVerify`), so a list computed
    with different options describes phases that did not actually run. -/
def coreAbstractedPhases
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default) : List AbstractedPhase :=
  (corePipelinePhases options moreFns).map (·.phase) ++ [externalCallsAbstractedPhase]

/-- Build the solver log entry of the back end's raw results. -/
private def buildSolverLog (satResult valResult : SMT.Result)
    (satisfiabilityCheck validityCheck : Bool) : Array SolverPhaseLog :=
  let sat : Array SolverPhaseLog :=
    if satisfiabilityCheck then #[{ phase := "solver.sat", result := satResult }] else #[]
  let val : Array SolverPhaseLog :=
    if validityCheck then #[{ phase := "solver.val", result := valResult }] else #[]
  sat ++ val

/-- Adjust an SMT result through pipeline phase validation. A `.sat` result
    may be demoted to `.unknown` if a phase cannot validate the model, and
    an `.unknown` result may be promoted back to `.sat` if a phase can
    validate the model. Returns the adjusted result and a log of
    intermediate results per phase. `holds` says whether `r` is the result of
    the satisfiability query (the check holding) rather than the validity query. -/
def SMT.Result.adjustForPhases (r : SMT.Result)
    (phases : List AbstractedPhase)
    (obligation : ProofObligation Expression) (holds : Bool := false) :
    SMT.Result × List SolverPhaseLog :=
  match r with
  | .sat _ | .unknown _ => AbstractedPhase.validateModel phases r obligation holds
  | other => (other, [])

/-- The outcome as reported. When `axiomsDropped` is set, a `sat` becomes
    `unknown`, keeping its model, because the model may violate a dropped
    axiom, so a real violation found this way also reports as `unknown`. An
    `unsat` stands: adding the dropped axioms back keeps the query
    unsatisfiable. -/
def VCOutcome.withAxiomsDropped (o : VCOutcome) : VCOutcome :=
  if !o.axiomsDropped then o else
  let demote : SMT.Result → SMT.Result
    | .sat m => .unknown (some m)
    | r => r
  { o with satisfiabilityProperty := demote o.satisfiabilityProperty,
           validityProperty := demote o.validityProperty }

/-- The outcome of a query from which pruning in `mode` dropped the axioms
    `dropped`. In `directed` mode it is marked and reported as
    `withAxiomsDropped` says; other modes keep the solver's answer. -/
def VCOutcome.afterPruning (mode : IrrelevantAxiomsMode)
    (dropped : List String) (o : VCOutcome) : VCOutcome :=
  let dropsHere := mode == .Directed && !dropped.isEmpty
  { o with axiomsDropped := o.axiomsDropped || dropsHere }.withAxiomsDropped

/-- Pass a result's two verdicts back through the phases' model validation and record what each
    phase decided. Back ends return answers unvalidated; this is the one step that validates them
    against the phases that produced the program. -/
def VCResult.validateModels (r : VCResult) (phases : List AbstractedPhase) : VCResult :=
  match r.outcome with
  | .error _ => r
  | .ok o =>
    let (sat, satLog) :=
      o.satisfiabilityProperty.adjustForPhases phases r.obligation (holds := true)
    let (valid, validLog) := o.validityProperty.adjustForPhases phases r.obligation
    -- A model a phase accepts may still violate an axiom pruning dropped.
    let r' := { r with outcome := .ok ({ o with
        satisfiabilityProperty := sat, validityProperty := valid,
        solverLog := o.solverLog.push (satLog ++ validLog).toArray }
        |>.withAxiomsDropped) }
    -- A phase that confirms a model may report a refined one: it is read as the back end read
    -- the solver's.
    match r.modelReading with
    | some reading =>
      if sat != o.satisfiabilityProperty || valid != o.validityProperty then
        r'.withModelsRead reading
      else r'
    | none => r'

/-- A discharge function encapsulates the solver backend. It takes assumption
    terms, the obligation term, the SMT context, and the satisfiability/validity
    check flags, and returns the solver results. The pipeline is parametrized
    by this function so it does not know about SMT-LIB or any specific solver. -/
abbrev DischargeFn :=
  List Term → Term → SMT.Context → Bool → Bool → List VarDefinition → List VarDeclaration →
  IO (Except Imperative.SMT.SolverError (SMT.Result × SMT.Result × EncoderState))

/-- A `CoreSMTSolver` encapsulates the strategy for discharging all proof
    obligations extracted from a CoreSMT program. The pipeline is parametrized
    by this function so that the solver backend can be swapped — e.g. for a
    parallel solver that dispatches obligations concurrently, or an incremental
    solver that shares path-condition state across assertions.

    The solver receives the fully-built factory (Core's built-ins plus any
    custom functions from external phases, e.g. `RuntimeFactory`, already
    threaded through the transformation pipeline) and the obligation program
    (in CoreSMT format after all pipeline transformations), and returns
    verification results together with statistics. Because the factory is
    already complete, a custom solver must pass it to `buildEnv` as-is and must
    NOT call `Core.Factory.addFactory` on it — doing so would re-add Core's
    built-ins and fail with duplicate-function errors. -/
abbrev CoreSMTSolver :=
  @Lambda.Factory CoreLParams → Program → EIO Message (VCResults × Statistics)

/-- Factory for discharge functions. Called once per obligation with the
    obligation's typed variables, metadata, and label. A custom implementation
    can replace the default (batch/incremental SMT-LIB) backend. -/
abbrev MkDischargeFn :=
  VerifyOptions → IO.Ref Nat → System.FilePath →
  List Expression.TypedIdent → Imperative.MetaData Expression → String →
  -- Term→SMT-LIB string cache; `none` on the parallel path.
  Option (IO.Ref (Std.HashMap Term String)) →
  -- Pre-assembled file from env-scoped capture; `none` selects
  -- per-obligation encoding. Ignored by the incremental backend.
  Option Core.SMT.Emitter.CapturedFile →
  PipelineContext → DischargeFn

/-- Construct a `DischargeFn` from verification options. Selects the incremental
    (abstract solver) backend or the batch (SMT-LIB file) backend based on
    `options.incremental` and `options.alwaysGenerateSMT`. -/
def mkDischargeFn : MkDischargeFn := fun (options : VerifyOptions) (counter : IO.Ref Nat)
    (tempDir : System.FilePath)
    (vars : List Expression.TypedIdent)
    (md : Imperative.MetaData Expression)
    (label : String)
    (termCache : Option (IO.Ref (Std.HashMap Term String)))
    (captured : Option Core.SMT.Emitter.CapturedFile)
    (pctx : PipelineContext) =>
  fun assumptionTerms obligationTerm ctx satisfiabilityCheck validityCheck
      varDefinitions varDeclarations => do
    if options.usesIncrementalBackend then
      -- `captured` does not apply: the incremental backend writes no files.
      SMT.dischargeObligationIncremental options vars md
        assumptionTerms obligationTerm ctx satisfiabilityCheck validityCheck label
        (varDefinitions := varDefinitions) (varDeclarations := varDeclarations)
    else
      -- Claim the number atomically: under `--parallel N` several worker tasks call this
      -- concurrently with the same `counter`, and a separate `get`/`set` lets two of them
      -- read the same value, write the same file and solve each other's query.
      let counterVal ← counter.modifyGet fun n => (n, n + 1)
      let filename := tempDir / s!"{SMT.sanitizeFilenameCapped label}_{counterVal}.smt2"
      SMT.dischargeObligation options vars md filename.toString
        assumptionTerms obligationTerm ctx satisfiabilityCheck validityCheck
        (label := label) (varDefinitions := varDefinitions) (varDeclarations := varDeclarations)
        (termCache := termCache)
        (captured := captured)
        (pctx := pctx)

open CSE (isCSEGeneratedName)

/-- The outcome `getObligationResult` reports for the solver's two answers: the answers as the
    solver gave them, the checks not asked for masked (`maskOutcome`), and pruning's effect
    applied (`VCOutcome.afterPruning`). The solver log holds the raw answers; the phases'
    model validation comes later (`VCResult.validateModels`). -/
def outcomeOfAnswers (satResult validityResult : SMT.Result)
    (satisfiabilityCheck validityCheck : Bool)
    (pruning : IrrelevantAxiomsMode) (prunedAxiomLabels : List String) : VCOutcome :=
  let smtLog := buildSolverLog satResult validityResult satisfiabilityCheck validityCheck
  let rawOutcome : VCOutcome := {
    satisfiabilityProperty := satResult,
    validityProperty := validityResult,
    solverLog := #[smtLog] }
  maskOutcome rawOutcome satisfiabilityCheck validityCheck
    |>.afterPruning pruning prunedAxiomLabels

/-- The solver's outcome with the evaluator's answers, where it has them, in place of the
    solver's. -/
def withEvaluator (peSat? peVal? : Option SMT.Result) (o : VCOutcome) : VCOutcome :=
  { o with satisfiabilityProperty := peSat?.getD o.satisfiabilityProperty,
           validityProperty := peVal?.getD o.validityProperty }

/-- The Lean export of one check (`ExportConfig.exportCheck`), when `options.leanExport` is set.
    A cover asks whether its condition is reachable, which a validity proof does not show, and a
    check that the backend reports as an encoding error has no solver query: neither is
    exported. -/
def exportObligation (ans : Except Imperative.SMT.SolverError (SMT.Result × SMT.Result × EncoderState))
    (assumptionTerms : List Term) (obligationTerm : Term) (ctx : SMT.Context)
    (obligation : ProofObligation Expression) (p : Program) (options : VerifyOptions)
    (validityCheck : Bool) (varDefinitions : List VarDefinition)
    (varDeclarations : List VarDeclaration) : EIO Message Unit := do
  if let some config := options.leanExport then
    if validityCheck && obligation.property != .cover then
      -- `skipSolver` is honoured by the batch backend only (`mkDischargeFn`): the incremental
      -- one asks its solver all the same. A custom discharge function is taken to do likewise.
      let asked := !options.skipSolver || options.usesIncrementalBackend
      let answer? : Option LeanExport.Answer := match ans with
        | .ok (_, valid, _) => some (.ofResult valid)
        | .error (.timeout _) => some .timeout
        | .error (.encoding _) => none
        | .error _ => some .error
      if let some answer := answer? then
        -- Asked only for a check in scope, so the set is not built for the others.
        let functionAmong (names : List String) : Option String :=
          names.find? (Std.HashSet.ofList p.funcNames).contains
        IO.toEIO (fun e => Message.fromFormat f!"{e}")
          (config.exportCheck functionAmong (if asked then answer else .notAsked)
            ctx assumptionTerms obligationTerm varDefinitions varDeclarations obligation.label)

/-- The error a backend's failure is reported as. -/
def vcErrorOf : Imperative.SMT.SolverError → VCError
  | .encoding e => .encoding (toString e)
  | .timeout d => .solverTimeout d
  | .crash d   => .solverCrash d

/-- The debug trace of a backend failure: always for a solver failure, in debug mode only for an
    encoding error, with the program in debug mode. -/
def traceSolverError
    (ans : Except Imperative.SMT.SolverError (SMT.Result × SMT.Result × EncoderState))
    (obligation : ProofObligation Expression) (p : Program) (options : VerifyOptions) :
    EIO Message Unit := do
  if let .error solverError := ans then
    let traceInQuiet := match solverError with
      | .encoding _ => false
      | _ => true
    if traceInQuiet || options.verbose >= VerboseMode.debug then
      -- Formatting the whole program is costly on a large one, so it is done only when the
      -- debug trace shows it.
      let prog : Unit → Format := fun _ => f!"\n\n[DEBUG] Evaluated program:\n{Core.formatProgram p}"
      dbg_trace f!"\n\nObligation {obligation.label}: {vcErrorOf solverError}\
                   {if options.verbose >= VerboseMode.debug then prog () else ""}"
      pure ()

/-- The result `getObligationResult` reports for the backend's answer `ans`: an error for a
    failure (`vcErrorOf`), and otherwise the outcome of the two answers (`outcomeOfAnswers`) with
    the model they offer. -/
@[expose] def obligationResultOf
    (ans : Except Imperative.SMT.SolverError (SMT.Result × SMT.Result × EncoderState))
    (ctx : SMT.Context) (obligation : ProofObligation Expression)
    (options : VerifyOptions) (satisfiabilityCheck validityCheck : Bool)
    (varDefinitions : List VarDefinition)
    (prunedAxiomLabels : List String) (requestedVars : List Expression.TypedIdent) : VCResult :=
  match ans with
  | .error solverError =>
    { obligation := obligation,
      outcome := Except.error (vcErrorOf solverError),
      verbose := options.verbose,
      checkLevel := options.checkLevel,
      checkMode := options.checkMode,
      lexprModel := [] }
  | .ok (satResult, validityResult, estate) =>
    let outcome := outcomeOfAnswers satResult validityResult
      satisfiabilityCheck validityCheck options.removeIrrelevantAxioms prunedAxiomLabels
    -- A counterexample is given in the program's variables (`atCheck`); the reading is kept,
    -- so a model a phase refines later is read the same way.
    let reading : ModelReading :=
      { constructorNames := SMT.Context.getConstructorNames ctx,
        definedNames := varDefinitions.foldl (fun s d => s.insert d.name) ∅,
        requested := requestedVars.map (·.1.name) }
    let r : VCResult :=
      { obligation := obligation
        outcome := .ok outcome
        estate := estate
        verbose := options.verbose
        checkLevel := options.checkLevel
        checkMode := options.checkMode }
    r.withModelsRead reading

/--
Invoke a backend engine and get the analysis result for a
given proof obligation. The result depends only on the backend's answer.
-/
@[expose] def getObligationResult (assumptionTerms : List Term) (obligationTerm : Term)
    (ctx : SMT.Context)
    (obligation : ProofObligation Expression) (p : Program)
    (options : VerifyOptions)
    (discharge : DischargeFn)
    (satisfiabilityCheck validityCheck : Bool)
    (varDefinitions : List VarDefinition := [])
    (varDeclarations : List VarDeclaration := [])
    -- Labels of the axioms pruning dropped from this query.
    (prunedAxiomLabels : List String := [])
    (requestedVars : List Expression.TypedIdent := [])
    : EIO Message VCResult := do
  let ans ← IO.toEIO
      (fun e => Message.fromFormat f!"{e}")
      (discharge assumptionTerms obligationTerm ctx satisfiabilityCheck validityCheck
        varDefinitions varDeclarations)
  exportObligation ans assumptionTerms obligationTerm ctx obligation p options validityCheck
    varDefinitions varDeclarations
  traceSolverError ans obligation p options
  return obligationResultOf ans ctx obligation options satisfiabilityCheck validityCheck
    varDefinitions prunedAxiomLabels requestedVars

/-- Data needed to dispatch a single obligation to the solver. Produced by the
    sequential preprocessing phase and consumed by the (potentially parallel)
    solver dispatch phase. -/
private structure SolverJob where
  obligation : ProofObligation Expression
  assumptionTerms : List Term
  obligationTerm : Term
  ctx : SMT.Context
  needSatCheck : Bool
  needValCheck : Bool
  peSatResult? : Option SMT.Result
  peValResult? : Option SMT.Result
  typedVarsInObligation : List Expression.TypedIdent
  varDefs : List VarDefinition := []
  varDecls : List VarDeclaration := []
  /-- Labels of the axioms irrelevant-axiom removal dropped from this query. -/
  prunedAxiomLabels : List String := []

/-- Disposition of one obligation coming out of the `smtDischarge` phase: either
    solved inline with a ready `VCResult` (`resolved` -- also used for encoding
    errors), or only prepared as a `SolverJob` that the parallel dispatch pass
    solves later (`deferred`). -/
private inductive ObligationDisposition where
  | resolved (result : VCResult)
  | deferred (job : SolverJob)

/-- Dispatch a single solver job. Spawns a solver process and reads the result. -/
private def dispatchSolverJob (job : SolverJob) (p : Program)
    (options : VerifyOptions) (counter : IO.Ref Nat) (tempDir : System.FilePath)
    (mkDischarge : MkDischargeFn := mkDischargeFn)
    (pctx : PipelineContext)
    : IO (Except Message VCResult) := do
  -- Parallel path: no shared term cache (workers must not share a mutable
  -- ref) and no captured file (see `useCapture` in `verifySingleEnv`).
  let discharge := mkDischarge options counter tempDir
    job.typedVarsInObligation job.obligation.metadata job.obligation.label none none pctx
  let resultOrErr ← (getObligationResult job.assumptionTerms job.obligationTerm job.ctx
    job.obligation p options discharge job.needSatCheck job.needValCheck
    (varDefinitions := job.varDefs) (varDeclarations := job.varDecls)
    (prunedAxiomLabels := job.prunedAxiomLabels)
    (requestedVars := job.typedVarsInObligation)).toBaseIO
  match resultOrErr with
  | .error diag => return .error diag
  | .ok result =>
    let result := match result.outcome with
      | .ok solverOutcome =>
        { result with outcome := .ok (withEvaluator job.peSatResult? job.peValResult? solverOutcome) }
      | .error _ => result
    return .ok result

/-- Dispatch solver jobs using a bounded worker pool. Workers pull from a shared
    queue; results returned in original order.

    Each worker task gets its own `PipelineContext.fork` of `pctx`: the context's
    phase-tracking refs are not thread-safe (see `Strata/Pipeline/Context.lean`),
    so sharing `pctx` itself lets concurrent `withPhase` calls corrupt its phase
    stack. A fork shares `pctx`'s messages and metrics handle, so diagnostics and
    JSONL metrics from discharge still reach the caller, tagged with the caller's
    phase path. Forks do not print phase lines, so per-obligation phases are not
    printed under `--profile` (a `--verbose` caller still sees worker diagnostics
    on stderr). After the pool finishes, `joinForks` credits the pool's
    wall-clock time to the caller's enclosing phase (`vcDischarge`), so its
    metrics have the same shape as a sequential run's. -/
private def dispatchJobsParallel (jobs : List SolverJob) (p : Program)
    (options : VerifyOptions) (counter : IO.Ref Nat) (tempDir : System.FilePath)
    (workers : Nat)
    (mkDischarge : MkDischargeFn := mkDischargeFn)
    (pctx : PipelineContext)
    : IO (List (Option (Except Message VCResult))) := do
  let queue ← IO.mkRef (jobs.zipIdx : List (SolverJob × Nat))
  let resultMap ← IO.mkRef ({} : Std.HashMap Nat (Except Message VCResult))
  let shouldStop ← IO.mkRef false
  let workerFn (workerCtx : PipelineContext) : IO Unit := do
    let mut running := true
    while running do
      if ← shouldStop.get then break
      let entry ← queue.modifyGet fun q =>
        match q with
        | [] => (none, [])
        | hd :: tl => (some hd, tl)
      match entry with
      | none => running := false
      | some (job, idx) =>
        let result ← dispatchSolverJob job p options counter tempDir mkDischarge workerCtx
        resultMap.modify (·.insert idx result)
        if options.stopOnFirstError then
          match result with
          | .ok r => if !r.passes then shouldStop.set true
          | .error _ => shouldStop.set true
  let numWorkers := min workers jobs.length
  -- Fork on this thread, before any worker starts, so the forks see a stable
  -- phase on `pctx`.
  let workerCtxs ← (List.range numWorkers).mapM fun _ => (pctx.fork : BaseIO _)
  let poolStartNs ← IO.monoNanosNow
  let workerTasks ← workerCtxs.mapM fun workerCtx =>
    IO.asTask (prio := .dedicated) (workerFn workerCtx)
  -- Join all tasks before throwing to prevent orphaned processes
  let mut firstError : Option IO.Error := none
  for task in workerTasks do
    match task.get with
    | .ok () => pure ()
    | .error e => if firstError.isNone then firstError := some e
  let poolElapsedNs := (← IO.monoNanosNow) - poolStartNs
  pctx.joinForks workerCtxs poolElapsedNs
  if let some e := firstError then throw e
  let rmap ← resultMap.get
  let mut results : List (Option (Except Message VCResult)) := []
  for idx in (List.range jobs.length).reverse do
    results := rmap[idx]? :: results
  return results

/-- Whether `name` is a variable common-subexpression elimination invented
    (`CSE.isCSEGeneratedName`). -/
def isCSEDefinitionName (name : String) : Bool := isCSEGeneratedName name

private
def addCSEReferences (refs : Std.HashSet String) (e : Expression.Expr)
    (generated : String → Bool := isCSEDefinitionName) : Std.HashSet String :=
  (Lambda.LExpr.freeVars e).foldl (fun refs (id, _) =>
    if generated id.name then refs.insert id.name else refs) refs

/-- The names `roots` reach through `definitions`: the least set that contains `roots` and, for
    every definition whose name it contains, the names `refs` returns for that definition's body.
    A worklist expands each defined name once, so the cost is linear in the size of the
    definitions, whatever their order and however long their chains. -/
private
def defClosure {β : Type} (refs : β → List String)
    (definitions : List (String × β)) (roots : Std.HashSet String) :
    Std.HashSet String :=
  let bodies : Std.HashMap String (List β) :=
    definitions.foldl (fun m (n, e) => m.insert n (e :: m.getD n [])) {}
  -- A name enters the worklist once, when it is first reached, and only if it is defined, so
  -- the fuel `definitions.length` never runs out.
  go bodies definitions.length (roots.toList.filter bodies.contains) roots
where
  go (bodies : Std.HashMap String (List β)) :
      Nat → List String → Std.HashSet String → Std.HashSet String
    | 0, _, reached | _, [], reached => reached
    | fuel + 1, n :: pending, reached =>
      let (pending, reached) := (bodies.getD n []).foldl (fun acc e =>
        (refs e).foldl (fun (pending, reached) v =>
          if reached.contains v then (pending, reached)
          else (if bodies.contains v then v :: pending else pending, reached.insert v)) acc)
        (pending, reached)
      go bodies fuel pending reached

/-- The variables a counterexample for `obligation` should report: those its goal and
    assumptions reach, through the managed definitions they use, that
    `Core.SMT.isReportedName` names. A variable the passive program declares (`var x`) is
    reported; one it defines (`init x := e`) is not, since its value follows from the others.
    A variable of a function type, such as one standing for a function in a generated lemma,
    is not reported: SMT-LIB's `get-value` takes only terms of a value sort, and a request
    naming it would lose the whole counterexample.

    Each expression's free variables are read from `ExprFactsCache`, so the expressions a
    caller's obligations share are walked once. The variables come in the order of
    `ProofObligation.getVars` (each one's first occurrence: the goal's, then each
    expression's in order); its `eraseDups` of the concatenation is unchanged when each
    expression's variables come deduplicated (`ExprFacts`). -/
def collectModelVarsCached
    (obligation : Imperative.ProofObligation Expression)
    (varDefinitions : List VarDefinition)
    (varDeclarations : List VarDeclaration) :
    StateM ExprFactsCache (List (Lambda.IdentT Lambda.LMonoTy Unit)) := do
  let managedNames := managedNameSet varDefinitions varDeclarations
  let insertNames := fun (refs : Std.HashSet String)
      (vs : List (Lambda.IdentT Lambda.LMonoTy Unit)) =>
    vs.foldl (fun refs (id, _) => refs.insert id.name) refs
  -- `ProofObligation.getVars`, built as the walk goes: each variable's first occurrence, the
  -- goal's first, then each expression's in order.
  let addVars := fun (acc : Std.HashSet (Lambda.IdentT Lambda.LMonoTy Unit) ×
        Array (Lambda.IdentT Lambda.LMonoTy Unit))
      (vs : List (Lambda.IdentT Lambda.LMonoTy Unit)) =>
    vs.foldl (fun (seen, out) v => if seen.contains v then (seen, out)
      else (seen.insert v, out.push v)) acc
  let goalVars := Lambda.LExpr.freeVars obligation.obligation
  let mut rootRefs : Std.HashSet String := insertNames {} goalVars
  let mut definitions : Array (String × List String) := #[]
  let mut vars := addVars ({}, #[]) goalVars
  for pc in obligation.assumptions do
    for entry in pc do
      match entry with
      | .assumption _ e =>
        let vs := (← ExprFactsCache.facts e).vars.get
        rootRefs := insertNames rootRefs vs; vars := addVars vars vs
      | .distinct _ es =>
        for e in es do
          let vs := (← ExprFactsCache.facts e).vars.get
          rootRefs := insertNames rootRefs vs; vars := addVars vars vs
      | .varDecl name _ (.det rhs) =>
        let vs := (← ExprFactsCache.facts rhs).vars.get
        vars := addVars vars vs
        if managedNames.contains name.name then
          definitions := definitions.push (name.name, vs.map (·.1.name))
        else rootRefs := insertNames rootRefs vs
      | .varDecl _ _ .nondet => pure ()
  let relevantNames := defClosure id definitions.toList rootRefs
  let definedNames := definedNameSet varDefinitions
  return vars.2.toList.filter fun (v, ty) =>
    relevantNames.contains v.name && Core.SMT.isReportedName definedNames v.name &&
      (ty.bind LMonoTy.isArrow).isNone

/-- `collectModelVarsCached` with a cache of its own, for a caller with one obligation. -/
def collectModelVars
    (obligation : Imperative.ProofObligation Expression)
    (varDefinitions : List VarDefinition)
    (varDeclarations : List VarDeclaration) :
    List (Lambda.IdentT Lambda.LMonoTy Unit) :=
  (collectModelVarsCached obligation varDefinitions varDeclarations).run' ExprFactsCache.empty

/-- The definitions on the path of `obligation` of the variables `generated` names, by
    default the CSE-generated ones, in order. -/
def cseDefinitions (obligation : Imperative.ProofObligation Expression)
    (generated : String → Bool := isCSEDefinitionName) : List (String × Expression.Expr) :=
  obligation.assumptions.flatMap fun pathCondition =>
    pathCondition.filterMap fun
      | .varDecl name _ (.det rhs) =>
        if generated name.name then some (name.name, rhs) else none
      | _ => none

/-- The names of the definitions of `definitions`, the definitions of `obligation` of the
    variables `generated` names (`cseDefinitions`), that `obligation` uses: those its goal and
    its other path-condition entries reference, closed over the definitions' bodies (see
    `pruneUnusedCSEDefinitions`). -/
def neededCSEDefinitions (obligation : Imperative.ProofObligation Expression)
    (definitions : List (String × Expression.Expr))
    (generated : String → Bool := isCSEDefinitionName) : Std.HashSet String :=
  let add (refs : Std.HashSet String) (e : Expression.Expr) := addCSEReferences refs e generated
  let rootRefs := obligation.assumptions.foldl (fun refs pathCondition =>
    pathCondition.foldl (fun refs entry =>
      match entry with
      | .assumption _ e => add refs e
      | .distinct _ es => es.foldl add refs
      | .varDecl name _ (.det rhs) =>
        if generated name.name then refs
        else add refs rhs
      | .varDecl _ _ .nondet => refs) refs)
    (add {} obligation.obligation)
  defClosure (fun e => (Lambda.LExpr.freeVars e).filterMap fun (id, _) =>
    if generated id.name then some id.name else none) definitions rootRefs

/-- Remove the definitions of the variables `generated` names (by default the CSE-generated ones)
that cannot affect this obligation.

Symbolic evaluation combines every deferred obligation into one synthetic
procedure before CSE runs. CSE may therefore hoist a repeated expression above
all obligation branches, making its `init $__cse.*` entry appear in every
obligation even when only one branch references it. Such a definition must not
reach an obligation that does not use it: it can mention a function the
obligation does not, and so bring that function's axioms into its context. A
recursive function's termination and well-formedness lemmas are stated
without the function, and must be checked without its axioms, which may be
contradictory when the function does not terminate. An unencodable literal in
such a definition would also prevent unrelated obligations from reaching the
solver.

Start from the generated variables referenced by the obligation and by the
other path-condition entries, close transitively over the generated
definitions' bodies, and retain only those definitions. The original entry ordering is preserved, so
every retained dependency is still emitted before its users.

`generated` names the variables whose definitions may be left out, by default
the CSE-generated ones. -/
def pruneUnusedCSEDefinitions
    (obligation : Imperative.ProofObligation Expression)
    (generated : String → Bool := isCSEDefinitionName) :
    Imperative.ProofObligation Expression :=
  let definitions := cseDefinitions obligation generated
  if definitions.isEmpty then
    obligation
  else
    let needed := neededCSEDefinitions obligation definitions generated
    let assumptions := obligation.assumptions.map fun pathCondition =>
      pathCondition.filter fun
        | .varDecl name _ (.det _) =>
          !generated name.name || needed.contains name.name
        | _ => true
    { obligation with assumptions }

/-- Whether `name` is a variable a phase invented and defined (`init x := e`) rather than one
    the program declares: a CSE-generated name. The path explorer's definitions
    (`SymExec.PathState.defs`) need no name test: the discharge leaves out of each obligation
    every definition it does not read (`unreadDefinitions`), whatever its name. -/
def isGeneratedDefinitionName (name : String) : Bool :=
  isCSEGeneratedName name

/-- `pruneUnusedCSEDefinitions` for the definitions of every generated variable
    (`isGeneratedDefinitionName`). -/
def pruneUnusedDefinitions (obligation : Imperative.ProofObligation Expression) :
    Imperative.ProofObligation Expression :=
  pruneUnusedCSEDefinitions obligation isGeneratedDefinitionName

/-- Discharge `obligations`, in order, against the environment `E` built for the program they
    come from: each is asked of the solver `mkDischarge` gives, after the evaluator and the
    pruning the options ask for. `verifySingleEnv` sends a whole program's obligations through
    here; a back end that has already read the obligations sends one at a time.

    Under `stopOnFirstError`, the run stops at the first obligation the solver or the evaluator
    does not prove, judged on the raw answer (no phase has validated it yet), and every obligation
    after it is reported as not checked (`VCResult.ofNotChecked`), so each obligation has a
    result. -/
def dischargeObligations (E : Env) (obligations : ProofObligations Expression)
    (options : VerifyOptions)
    (counter : IO.Ref Nat) (tempDir : System.FilePath)
    (axiomCache : Option IrrelevantAxioms.Cache := .none)
    (axiomNames : List String := [])
    (axiomProgram : Option Program := .none)
    (mkDischarge : MkDischargeFn := mkDischargeFn)
    (pctx : PipelineContext) :
    EIO Message (VCResults × Statistics) := do
  let p := E.program
  -- Note: the encoder below reuses shared path-condition prefixes only between
  -- consecutive obligations.
  let mut stats : Statistics := ({} : Statistics)
    |>.increment s!"{Evaluator.Stats.verify_numObligations}" obligations.size
  let mut results := (#[] : VCResults)
  let mut solverJobs : List SolverJob := []
  let mut solverJobIndices : List Nat := []
  let useParallel := options.parallelWorkers > 1
  let datatypes := SMT.Datatypes.ofFactory E.datatypes
  -- Term→SMT-LIB string cache shared across this procedure's obligations, which
  -- often share many assumption terms. Sequential path only; parallel passes `none`.
  let termCache ← IO.toEIO (fun e => Message.fromFormat f!"{e}")
    (IO.mkRef (∅ : Std.HashMap Term String))
  -- Per-expression function names and free variables, shared across this env's obligations,
  -- whose paths share most of their expressions (`ExprFacts`). Read on the sequential pass
  -- below on both paths, so never from two threads.
  let exprCache ← (IO.mkRef ExprFactsCache.empty : BaseIO _)
  -- Each function's relevant axioms, for this env's obligations, which all ask
  -- `axiomCache` about `axiomProgram`.
  let relevanceMemo ← (IO.mkRef ({} : IrrelevantAxioms.RelevanceMemo) : BaseIO _)
  -- The encoder, threaded across this env's obligations: shared
  -- path-condition history is encoded once and reused; each obligation's
  -- result is forked from the current position.
  -- Tracks the last SMT-encoded obligation, not the loop index: the evaluator
  -- fast-path and encoding failures leave it unchanged. `advance` recomputes
  -- reuse against whatever frames are present, so correctness
  -- (`PathConditions.Fold.advance_eq_reference`) is independent of which
  -- obligations advanced it; skipping only affects how much prefix is reused
  -- next.
  let smtCtx := { SMT.Context.default with
    datatypes,
    useArrayTheory := options.useArrayTheory,
    recFnsAsDefineFunRec := options.recursiveFnsAsDefineFunRec }
  let mut encState : SMTEncodeState := .init { ctx := smtCtx }
  -- Pointer-memoized snapshot assembly, threaded like `encState`
  -- (see `Strata.PtrCache`).
  let mut snapCache : Strata.PtrCache.PtrCache1 Core.EncodeResult.Assembly.ofFrames := .empty
  -- Env-scoped emission (`Core.SMT.Emitter`), for the sequential batch path
  -- only: the parallel path defers file writing to its dispatch phase, and
  -- the incremental backend does not write files.
  let useCapture := !useParallel && !options.usesIncrementalBackend
  let emStateInit : Option Core.SMT.Emitter.EmitterState ←
    if useCapture then
      IO.toEIO (fun e => Message.fromFormat f!"{e}")
        (some <$> Core.SMT.Emitter.EmitterState.init smtCtx
          (SMT.setSolverPrelude options.solver options.solverOptions))
    else pure none
  let mut emState := emStateInit
  -- What the path conditions read (`readFold`), threaded like `encState`, advanced only for
  -- the obligations that reach the solver.
  let mut readState : Imperative.PathConditions.FoldState ReadState Unit Expression := .init {}
  -- The assumptions of the obligations' entries (`EvalTrail`), advanced for every obligation.
  let mut evalTrail : EvalTrail := .init {}
  for obligation in obligations do
    -- `obligationsToVerify`: obligations not listed are skipped entirely.
    if let some labels := options.obligationsToVerify then
      if !labels.contains obligation.label then continue
    -- Determine which checks to perform based on metadata or check mode/amount
    let (satisfiabilityCheck, validityCheck) :=
      checksFor obligation.property obligation.metadata options
    -- The state encodes the *original* assumptions; `prunedAxiomLabels` applies
    -- the pruning as an emission-time label filter instead.
    let origObligation := obligation
    let (evaluated, trail) := evaluatorResultsTrail evalTrail obligation options.checkMode
      satisfiabilityCheck validityCheck
    evalTrail := trail
    -- The definitions the obligation does not read are left out of its query, and out of
    -- its axiom-relevance seeds. Only an obligation that reaches the solver needs them.
    let mut unread : Std.HashSet String := {}
    if options.alwaysGenerateSMT || evaluated.1.isNone || evaluated.2.isNone then
      match (readFold.advance obligation.assumptions.reverse).exec readState with
      | .ok st =>
        readState := st
        unread := unreadDefinitions st.current obligation
      | .error e => nomatch e
    let unreadNow := unread
    let (obligation, peSatResult?, peValResult?, prunedAxiomLabels) ← pctx.withRepeatedPhase "evalDischarge" do
      preprocessObligation obligation p options satisfiabilityCheck validityCheck axiomCache axiomNames axiomProgram
        (exprCache := some exprCache) (relevanceMemo := some relevanceMemo)
        (evaluated := some evaluated) (unread := unreadNow)
    let obligation := ProofObligation.withoutDefinitions obligation unreadNow
    -- If evaluator resolved both checks, we're done, unless we always want to generate SMT queries
    if not options.alwaysGenerateSMT then
      if let (some peSat, some peVal) := (peSatResult?, peValResult?) then
        let peLog := buildSolverLog peSat peVal satisfiabilityCheck validityCheck
        let outcome : VCOutcome := {
          satisfiabilityProperty := peSat,
          validityProperty := peVal,
          solverLog := #[peLog] }
        let result : VCResult := { obligation, outcome := .ok outcome, verbose := options.verbose,
                                    checkLevel := options.checkLevel, checkMode := options.checkMode, lexprModel := [] }
        results := results.push result
        if !result.passes then
          if options.verbose >= .debug then
            let prog := f!"\n\n[DEBUG] Evaluated program:\n{Core.formatProgram p}"
            dbg_trace f!"\n\nResult: {result}\n{prog}"
          if options.stopOnFirstError then break
        -- Evaluator resolved both checks: skip SMT, leaving `encState` unadvanced.
        continue
    -- Need the solver for at least one check
    let needSatCheck := satisfiabilityCheck && peSatResult?.isNone
    let needValCheck := validityCheck && peValResult?.isNone
    -- `smtDischarge`: the whole SMT path for one obligation.
    -- The action returns an `ObligationDisposition` plus the encoding statistics to merge;
    -- On the parallel path this phase wraps only `coreToSMT`/`collectVars`;
    -- the solver phases then run in the phase-2 dispatch and are recorded there.
    -- Snapshot the state for the phase closures (`mut` variables cannot be
    -- captured); the phase returns the advanced state to thread forward.
    let encState0 := encState
    let snapCache0 := snapCache
    let emState0 := emState
    let dischargeResult ←
      (pctx.withRepeatedPhase (m := EIO Message) "smtDischarge" do
      -- `encodeObligationToSMT` is pure, so it must go through the `*Pure` helper
      -- otherwise the compiler will evaluate it before the phase is entered.
      -- It advances over the obligation's history (encoding only the delta
      -- detection reports) and forks this obligation's result.
      let maybeTerms ← pctx.withRepeatedPhasePure "coreToSMT" fun _ =>
        encodeObligationToSMTCached E.factory encState0 origObligation prunedAxiomLabels unreadNow
          snapCache0
      match maybeTerms with
      | .error err =>
        let result := { obligation,
                        outcome := .error (.encoding (toString err)),
                        verbose := options.verbose,
                        checkLevel := options.checkLevel,
                        checkMode := options.checkMode,
                        lexprModel := [] }
        -- Encoding failed mid-advance; the surviving snapshot keeps the state
        -- at its last good position (the next obligation re-detects from there).
        pure (ObligationDisposition.resolved result, (default : Statistics), encState0,
              snapCache0, emState0)
      | .ok (encoded, encState', snapCache') =>
        let { assumptions := assumptionTerms, varDefs, varDecls,
              goal := obligationTerm, stats := encStats, .. } := encoded
        let ctx := encoded.declaredCtx options.removeIrrelevantDatatypes
        -- An unread definition's variable is not declared either: no kept term mentions it.
        let ctx := if unreadNow.isEmpty then ctx else
          let ufs := ctx.ufs.toArray.filter fun uf => !(uf.args.isEmpty && unreadNow.contains uf.id)
          { ctx with ufs := Strata.Util.OrderedSet.ofArray ufs }
        -- Shared managed definitions can mention variables from unrelated
        -- obligations. Follow only the definitions reachable from this
        -- obligation before deciding which user variables to request in a
        -- counterexample.
        let varsInObligation ← pctx.withRepeatedPhase (m := BaseIO) "collectVars" <|
          ExprFactsCache.runIn exprCache (collectModelVarsCached obligation varDefs varDecls)
        let typedVarsInObligation ← varsInObligation.mapM
          (fun (v,ty) => do
            match ty with
            | .some ty => return (v,LTy.forAll [] ty)
            | .none => throw (Message.fromString s!"{v} untyped"))
        if useParallel then
          -- Prepared only; the phase-2 dispatch solves it later.
          let job : SolverJob := {
            obligation, assumptionTerms, obligationTerm, ctx,
            needSatCheck, needValCheck, peSatResult?, peValResult?,
            typedVarsInObligation, varDefs, varDecls, prunedAxiomLabels }
          -- Capture is sequential-path only; `emState0` is left untouched.
          pure (ObligationDisposition.deferred job, encStats, encState', snapCache', emState0)
        else
          let (emState1, captured) ← pctx.withRepeatedPhase "renderSMTText" do
            match emState0 with
            | none => pure (none, none)
            | some es => IO.toEIO (fun e => Message.fromFormat f!"{e}") do
              let (es, cf) ← es.syncAndEmit E.factory encState'.frames
                encState'.current.ctx (pruned := !prunedAxiomLabels.isEmpty)
                ctx obligationTerm obligation.metadata obligation.label
                (managedNameSet varDefs varDecls)
                (unreadNow.fold (·.insert ·) (definedNameSet varDefs)) needSatCheck
                needValCheck (sliced := unreadNow)
              pure (some es, cf)
          let discharge := mkDischarge options counter tempDir
            typedVarsInObligation obligation.metadata obligation.label (some termCache)
            captured pctx
          let result ← getObligationResult assumptionTerms obligationTerm ctx obligation p options
                        discharge needSatCheck needValCheck
                        (varDefinitions := varDefs) (varDeclarations := varDecls)
                        (prunedAxiomLabels := prunedAxiomLabels)
                        (requestedVars := typedVarsInObligation)
          -- Merge evaluator results with solver results
          let result := match result.outcome with
            | .ok solverOutcome =>
              { result with
                outcome := .ok (withEvaluator peSatResult? peValResult? solverOutcome) }
            | .error _ => result
          pure (ObligationDisposition.resolved result, encStats, encState', snapCache', emState1)
      ).toBaseIO
    let (disposition, encStats, encStateNext, snapCacheNext, emStateNext) ←
      match dischargeResult with
      | .ok result => pure result
      | .error err => throw err
    encState := encStateNext
    snapCache := snapCacheNext
    emState := emStateNext
    stats := stats.merge encStats
    match disposition with
    | .resolved result =>
      results := results.push result
      if !result.passes then
        if options.verbose >= .debug then
          let prog := f!"\n\n[DEBUG] Evaluated program:\n{Core.formatProgram p}"
          dbg_trace f!"\n\nResult: {result}\n{prog}"
        if options.stopOnFirstError then break
    | .deferred job =>
      solverJobs := job :: solverJobs
      solverJobIndices := results.size :: solverJobIndices
      results := results.push { obligation, outcome := .error (.encoding "pending parallel dispatch"),
                                verbose := options.verbose, checkLevel := options.checkLevel,
                                checkMode := options.checkMode, lexprModel := [] }
  -- A run stopped at its first error reports each obligation it did not take up as not checked.
  -- Each obligation it took up has one result, and the last is the one it stopped at.
  if options.stopOnFirstError then
    let asked := match options.obligationsToVerify with
      | some labels => obligations.filter fun (ob : ProofObligation Expression) =>
          labels.contains ob.label
      | none => obligations
    let after := results.back?.map (·.obligation.label)
    results := results ++ (asked.extract results.size asked.size).map fun ob =>
      VCResult.ofNotChecked ob options after
  -- Phase 2: Parallel solver dispatch
  if useParallel && !solverJobs.isEmpty then
    let jobResults ← IO.toEIO (fun e => Message.fromFormat f!"{e}")
      (dispatchJobsParallel solverJobs.reverse p options counter tempDir options.parallelWorkers
        mkDischarge pctx)
    let mut firstError : Option Message := none
    for (jobResult?, jobIdx) in jobResults.zip solverJobIndices.reverse do
      match jobResult? with
      | some (.ok result) =>
        results := results.setIfInBounds jobIdx result
      | some (.error diag) =>
        if firstError.isNone then firstError := some diag
      | none => pure ()
    if let some diag := firstError then throw diag
    -- A job no worker took, in a run stopped at its first error, is reported as not checked.
    if options.stopOnFirstError then
      let unasked := (jobResults.zip solverJobIndices.reverse).filterMap fun (r?, i) =>
        if r?.isNone then some i else none
      -- The run stopped at the first dispatched job, in obligation order, that did not pass.
      let after := (solverJobIndices.reverse.filter (!unasked.contains ·)).findSome? fun i =>
        results[i]?.bind fun r => if !r.passes then some r.obligation.label else none
      results := unasked.foldl (init := results) fun rs i =>
        rs.modify i fun r => VCResult.ofNotChecked r.obligation options after
  return (results, stats)

/-- The obligations `extractObligations` reads from a program, each without the generated
    definitions it does not use (see `pruneUnusedDefinitions`). A program handed to this back
    end directly may still have a variable named like a function; such variables are renamed
    apart first, as the pipeline's last phase does, so no program is refused for it. -/
def obligationsOf (oblProgram : Program)
    (factory : @Lambda.Factory CoreLParams := Lambda.Factory.default) :
    Except Message (ProofObligations Expression) :=
  match Core.ObligationExtraction.extractObligations
      (Core.ObligationExtraction.separated oblProgram factory) with
  | .ok obs => .ok (obs.map pruneUnusedDefinitions)
  | .error e => .error (Message.fromFormat f!"ObligationExtraction error: {e}")

private
def verifySingleEnv (oblProgram : Program)
    (factory : @Lambda.Factory CoreLParams)
    (options : VerifyOptions)
    (counter : IO.Ref Nat) (tempDir : System.FilePath)
    (axiomCache : Option IrrelevantAxioms.Cache := .none)
    (axiomNames : List String := [])
    (axiomProgram : Option Program := .none)
    (mkDischarge : MkDischargeFn := mkDischargeFn)
    (pctx : PipelineContext) :
    EIO Message (VCResults × Statistics) := do
  -- Build SMT encoding context from the obligations program itself
  let E ← EIO.ofExcept
    (Core.buildEnv options oblProgram factory (registerCustomFunctions := true) |>.map (·.1))
  let obligations ← EIO.ofExcept (obligationsOf oblProgram factory)
  dischargeObligations E obligations options counter tempDir axiomCache axiomNames axiomProgram
    mkDischarge pctx

/-- Construct the default `CoreSMTSolver` that discharges obligations
    sequentially using the batch or incremental SMT-LIB backend (selected
    by `options.incremental`). This is the standard solver used by
    `verifyPipeline` when no custom solver is provided. -/
def mkDefaultCoreSMTSolver
    (options : VerifyOptions)
    (counter : IO.Ref Nat) (tempDir : System.FilePath)
    (axiomCache : Option IrrelevantAxioms.Cache := .none)
    (axiomNames : List String := [])
    (axiomProgram : Option Program := .none)
    (mkDischarge : MkDischargeFn := mkDischargeFn)
    (pctx : PipelineContext) :
    CoreSMTSolver :=
  fun factory oblProgram =>
    verifySingleEnv oblProgram factory options counter tempDir axiomCache
      axiomNames axiomProgram (mkDischarge := mkDischarge) pctx

/-- Run the Strata Core verification pipeline on a program: transform,
type-check, partially evaluate, and discharge proof obligations via SMT, on
`solver` when given and otherwise one obligation at a time. `Core.verify` chooses
`solver`, the obligation-tree walk under `--incremental`, and calls this.
All program-wide transformations that occur before any analyses
(including type inference) should be placed here.

When `options.keepAllFilesPrefix` is set, the program state after each pipeline
phase is written to `{prefix}.{n}.{phaseName}.core.st` (numbered from 1).

When `pipelineCtx` is provided, its `outputMode` — not `options.profile` —
drives all profiling output. Callers that want profiling should supply a context whose `outputMode`
`showsProfiling`; `options.profile` only decides the `outputMode` of the
context created internally when `pipelineCtx` is `none`. -/
def verifyPipeline (program : Program)
    (tempDir : System.FilePath)
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default)
    (externalPhases : List AbstractedPhase := [])
    (entryFacts : ProgramFactSet := ProgramFactSet.empty)
    (pipeline : Option (ValidatedPipeline entryFacts) := none)
    (entryFactsHold : entryFacts.holds program :=
      by exact _root_.Core.ProgramFactSet.empty_holds _)
    (solver : Option CoreSMTSolver := none)
    (mkDischarge : MkDischargeFn := mkDischargeFn)
    (pipelineCtx : Option PipelineContext := none)
    : EIO Message VCResults := do
  -- `entryFactsHold` is the caller's proof that `entryFacts` holds of `program`.
  -- It carries the soundness obligation for an assumed-facts pipeline and has no
  -- runtime role, so it is not referenced below.
  let _ := entryFactsHold
  let pctx ← match pipelineCtx with
    | some ctx => pure ctx
    | none =>
      let mode := if options.profile then Strata.Pipeline.OutputMode.profile else .quiet
      (PipelineContext.create (outputMode := mode) : BaseIO _)
  let profile := pctx.outputMode.showsProfiling

  -- Only monomorphization marks a function as a copy (`FuncAttr.monoCopyOf`), so a mark on a
  -- function the caller supplies is dropped, as `Env.addFactoryFunc` drops it from a program's.
  let moreFns := Lambda.Factory.ofArray (moreFns.toArray.map fun f =>
    { f with attr := Strata.DL.Util.FuncAttr.withoutMonoCopyOf f.attr })
  let factory ← EIO.ofExcept (Core.Factory.addFactory moreFns)
  -- The transforms that run and the phases that adjust solver results both come
  -- from the validated pipeline, so the two cannot drift apart. A pipeline's type
  -- carries only that its phases compose, not what they deliver, so what the back
  -- end needs is checked here for every pipeline, however it was built.
  let pipelinePhases ← match pipeline with
    | some vp =>
      match Strata.Pipeline.missingFacts backEndRequiredFacts vp.establishes with
      | [] => pure vp.phases
      | missing =>
        throw (Message.fromFormat f!"❌ This pipeline does not deliver what the \
          verification back end requires.\nMissing: \
          {", ".intercalate (missing.map (·.name))}\
          {if missing.contains .varsNotFunctions then separateVarNamesHint else ""}")
    | none =>
      match coreValidatedPipeline options moreFns with
      | .ok vp => pure vp.phases
      | .error err =>
        throw (Message.fromFormat f!"❌ Cannot assemble a verification pipeline.\n{err}")
  -- `recursiveAxioms` decides from `recursiveFnsAsDefineFunRec` whether the back end needs
  -- the axioms, so it must read the options the back end runs with, whatever options the
  -- caller built the phase with. Otherwise the solver could get neither the axioms nor a
  -- `define-fun-rec` definition. Its contract does not depend on the options, so the
  -- rebuilt phase composes exactly as the one it replaces.
  let pipelinePhases := pipelinePhases.map fun p =>
    if p.phase.name == (recursiveAxiomsPhase).phase.name then recursiveAxiomsPhase options
    else p
  let (oblProgram, factory, pipelineStats, inputs) ← pctx.withPhase "programTransformations" do
    let (prog, state, _, inputs) ← runTransformsRecording false program pipelinePhases
      (initState := { Transform.CoreTransformState.emp with factory := factory })
      (pipelineCtx := some pctx)
      (keepAllFilesPrefix := options.keepAllFilesPrefix)
    -- The warnings the phases report, such as a pass's prefix conflicting with the program's
    -- names (`Transform.withClaimedPrefixes`), unless the caller asked for quiet output.
    if options.verbose >= .normal then
      for w in state.warnings do
        IO.toEIO (fun e => Message.fromFormat f!"{e}") (IO.eprintln s!"[warning] {w.message}")
    pure (prog, state.factory, state.statistics, inputs)
  -- A phase that validates models against its input gets the input it was given.
  let phases := (pipelinePhases.zipIdx.map fun (p, i) =>
    match inputs.lookup i with
    | some input => p.phase.onInput input
    | none => p.phase) ++ [externalCallsAbstractedPhase]
  let allStats := pipelineStats
  let axiomNames := program.decls.filterMap fun decl =>
    match decl with | .ax a _ => some a.name | _ => none
  let axiomCache? ← pctx.withPhasePure "buildAxiomCache" fun _ =>
    axiomCacheFor options.removeIrrelevantAxioms program
  let counter ← IO.toEIO (fun e => Message.fromFormat f!"{e}") (IO.mkRef 0)
  let VCss ← pctx.withPhase "vcDischarge" do
    if options.checkOnly then
      pure []
    else
      -- Symbolic evaluation lists the obligations it builds (`toCoreProofObligationProgram`);
      -- the obligations of any other VC generator are listed here, at `debug` verbosity, with
      -- the definitions each reads, when the default back end discharges them.
      if options.verbose >= .debug && solver.isNone &&
          !(externalPhases ++ phases).any (·.name == "symbolicEval") then
        if let .ok obligations := obligationsOf oblProgram factory then
          dbg_trace f!"{Std.Format.line}VCs:"
          dbg_trace f!"{formatProofObligationsWithReads obligations}"
          pure ()
      -- A back end decides obligations and knows nothing of the phases that produced them.
      -- Its models are validated here, walking back through the phases, so a `sat` a phase
      -- cannot vouch for reports as `unknown`.
      let coreSMTSolver := solver.getD (mkDefaultCoreSMTSolver options counter tempDir
        axiomCache? axiomNames (axiomProgram := program) (mkDischarge := mkDischarge) pctx)
      let (results, stats) ← coreSMTSolver factory oblProgram
      pure [(results.map (·.validateModels (externalPhases ++ phases)), stats)]
  let allStats := VCss.foldl (fun acc (_, s) => acc.merge s) allStats
  if profile then
    let _ ← (IO.println allStats.format |>.toBaseIO)
  let results : VCResults := (VCss.map (·.fst)).toArray.flatten
  return results.mergeByAssertion

end -- public section
end Core
---------------------------------------------------------------------

namespace Strata

open Lean.Parser
open Strata (Message FileRange)
open StrataDDM (Program)

public section

def typeCheck (ictx : InputContext) (env : Program) (options : Core.VerifyOptions := Core.VerifyOptions.default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.Factory.default) :
  Except Message Core.Program := do
  let (program, errors) := TransM.run ictx (translateProgram env)
  if errors.isEmpty then
    Core.typeCheck options program (moreFns := moreFns)
  else
    .error <| Message.fromFormat s!"DDM Transform Error: {repr errors}"

def Core.getProgram
  (p : StrataDDM.Program)
  (ictx : InputContext := Inhabited.default) : Core.Program × Array String :=
  TransM.run ictx (translateProgram p)

def toMessage (vcr : Core.VCResult)
    (phases : List Core.AbstractedPhase := []) : Option Message :=
  let fileRange := (Imperative.getFileRange vcr.obligation.metadata).getD default
  -- A goal a stopped run did not ask is neither a failure nor an error of Strata.
  if let some why := vcr.notChecked then
    some { fileRange, message := s!"not checked: {why}", kind := MessageKind.warning } else
  match vcr.outcome with
  | .error err =>
    let diagType := match err with
      | .solverTimeout _ => MessageKind.warning
      | _ => MessageKind.strataBug
    some { fileRange, message := s!"analysis error: {err}", kind := diagType }
  | .ok outcome =>
    let message? : Option String :=
      if vcr.obligation.property == .cover then
        let description := vcr.obligation.metadata.getPropertySummary.getD "cover property"
        if outcome.coverPasses then none
        else if outcome.unreachable then some s!"{description} is unreachable in this context"
        else some s!"{description} is not satisfiable"
      else
        let phaseDescription := phases.findSome? (·.getAssertDescription vcr.obligation.label)
        let description := vcr.obligation.metadata.getPropertySummary.getD
          (phaseDescription.getD "assertion")
        if outcome.unreachable then some s!"{description} holds vacuously (unreachable in this context)"
        else if outcome.isPass || outcome.isSatisfiable || outcome.passReachabilityUnknown then none
        else if outcome.alwaysFalseAndReachable || outcome.canBeTrueOrFalseAndIsReachable || outcome.canBeFalseAndIsReachable then
          some s!"{description} does not hold"
        else some s!"{description} could not be proved"
    message?.map fun message => { fileRange, message, kind := MessageKind.userError }

structure Diagnostic where
  start : Lean.Position
  ending : Lean.Position
  message : String
  type : MessageKind
  deriving Repr, BEq, Lean.ToExpr

def Pipeline.Message.toDiagnostic (files: Map Strata.Uri Lean.FileMap) (dm: Message): Diagnostic :=
  let fileMap := (files.find? dm.fileRange.file).getD
    (dbg_trace s!"Could not find {repr dm.fileRange.file} in {repr files.keys} when converting model '{dm}' to a diagnostic"; default)
  let startPos := fileMap.toPosition dm.fileRange.range.start
  let endPos := fileMap.toPosition dm.fileRange.range.stop
  {
    start := { line := startPos.line, column := startPos.column }
    ending := { line := endPos.line, column := endPos.column }
    message := dm.message
    type := dm.kind
  }

end -- public section
end Strata

---------------------------------------------------------------------
