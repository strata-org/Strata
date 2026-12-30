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
public import Strata.Transform.DesugarAsserts
public import Strata.Languages.Core.Counterexample.Model
public import Strata.Languages.Core.ModelSearch.SeqRecordRewrite
public import Strata.Languages.Core.ModelSearch.ObligationEncoding
public import Strata.Transform.SeparateVarNames
public import Strata.Languages.Core.Counterexample.DivZero
public import Strata.Languages.Core.Counterexample.ProbeEncode
public import Strata.Languages.Core.Counterexample.ValuationToRun
public import Strata.Languages.Core.Counterexample.Probes
public import Strata.Transform.StringsToSmt
public import Strata.Transform.WP.WPCoreProgram
public import Strata.Transform.SSA.SSACoreProgram
public import Strata.Transform.DeadDefElim
public import Strata.Transform.GuardFwd
public import Strata.Transform.DefInline
public import Strata.Transform.WPLoop
public import Strata.Transform.GuardProp
public import Strata.Transform.CtorFold
public import Strata.Transform.WPRewriteLoop
public import Strata.Languages.Core.InitErasureBackLink
import Strata.Languages.Core.SeparationSpec
public import Strata.Languages.Core.SymExecReplay
import Strata.Transform.UnrollBoundedQuantifiers
public import Strata.Languages.Core.Counterexample.BackLinkCallElim
public import Strata.Languages.Core.Counterexample.BackLinkCallElimOrigin
public import Strata.Languages.Core.Counterexample.BackLinkPhases
public import Strata.Languages.Core.PipelineUnitChain
public import Strata.Languages.Core.Counterexample.BackLinkExactProps
public import Strata.Languages.Core.Counterexample.BackLinkExactNondet
public import Strata.Languages.Core.Counterexample.BackLinkExactInsert
public import Strata.Languages.Core.Counterexample.BackLinkTargetLinks
public import Strata.Languages.Core.WPBackLink
public import Strata.Languages.Core.PassiveVCBackLink
public import Strata.Languages.Core.PassiveVCCrossLink
public import Strata.Languages.Core.Counterexample.ValuationToRunProducer
public import Strata.Languages.Core.ObligationIds
public import Strata.Languages.Core.CFGLinks
public import Strata.DL.Imperative.Counterexample.Valuation
public import Strata.Transform.HeapLowering.ConcreteSource
import Strata.Transform.BetaReduce
import Strata.Transform.LambdaLift
import Strata.Transform.StringsToSmt
import Strata.Transform.CallElimPhase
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
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.RuntimeCompositionProof
import Strata.Languages.SMT.StringLit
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
import Strata.DL.Imperative.Counterexample.Tactics

open Imperative.StmtLift hiding CexValidity
open Core.StmtLift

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

/-- Allocate a globally unique SMT-LIB identifier within the abstract encoder
    (`EncoderState.uniquify` on `base`). -/
private def uniquify (baseName : String) (capturable : Bool := false) :
    AbstractEncoderM τ m String :=
  modifyGet fun st =>
    let (id, base) := st.base.uniquify baseName capturable
    (id, { st with base })

/-- Bring the bound variable `name` into scope and return its SMT-LIB name
    (`EncoderState.bindName` on `base`). Handles stay keyed by the input name in
    `varHandles`, so only the name given to the solver changes. -/
private def bindName (name : String) : AbstractEncoderM τ m String :=
  modifyGet fun st =>
    let (id, base) := st.base.bindName name
    (id, { st with base })

/-- The bound-variable scope of the encoder state (`EncoderState.inScope`, `boundRenames`). -/
private def saveScope : AbstractEncoderM τ m (Std.HashSet String × Std.HashMap String String) :=
  return ((← get).base.inScope, (← get).base.boundRenames)

/-- Ends the scope of bound variables brought in by `bindName` since `saveScope` returned
    `outer`. -/
private def restoreScope (outer : Std.HashSet String × Std.HashMap String String) :
    AbstractEncoderM τ m Unit :=
  modify fun st => { st with base.inScope := outer.1, base.boundRenames := outer.2 }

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
  let outer ← saveScope
  let bindings ← args.mapM fun v => do
    let s ← liftM (termTypeToSort solver v.ty)
    return (← bindName v.id, s)
  let mkQuant := match qk with
    | .all => solver.mkForall
    | .exist => solver.mkExists
  -- Capture the encoder state so the callback can encode the body and
  -- triggers with the bound variable handles in scope.  The inner state
  -- is intentionally not propagated back: bound variable handles are scoped
  -- to the quantifier, and free variables in the body are already declared
  -- before the quantifier is encoded.
  let st ← get
  let r ← liftM (mkQuant bindings (fun vars => do
    let stWithVars := { st with
      varHandles := args.zip vars |>.foldl
        (fun m (v, h) => m.insert v.id h) st.varHandles }
    let (bodyEnc, st') ← encodeBody.run stWithVars
    let (trEncs, _) ← encodeTriggers.run st'
    return (bodyEnc, trEncs)))
  restoreScope outer
  return r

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
  let id ← uniquify (ufId (← get).base.functions.size) (capturable := true)
  liftM (solver.comment uf.id)
  let scope ← saveScope
  -- The solver is given each formal's SMT-LIB name (`bindName`); its handle stays keyed by `v.id`.
  let argPairs ← f.args.mapM fun v => do
    let s ← liftM (termTypeToSort solver v.ty)
    return (← bindName v.id, s)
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
    restoreScope scope
    liftM (solver.defineFunRec id argPairs outSort bodyEnc)
    return id
  let bodyEnc ← encodeTerm solver f.body
  modify fun st => { st with varHandles := f.args.foldl restore st.varHandles }
  restoreScope scope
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
    (sorts : List Strata.SMT.Sort) (datatypes : Std.HashSet String)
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
  -- The axioms are asserted after the variables are declared and defined, since an axiom may
  -- mention them (the instances of `Set` extensionality do).
  let ((), estate) ← (declareContextAbstract solver ctx ctx.sorts.toArray.toList ctx.seenDatatypes
    ctx.ufs.toArray.toList ctx.ifs.toArray.toList [] managedNames).run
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
  let (axmIds, estate) ← ctx.axms.toArray.toList.mapM (AbstractEncoder.encodeTerm solver)
    |>.run estate
  for id in axmIds do
    solver.assert id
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
    (pctx : PipelineContext)
    -- Leave constants of sort `RegLan` out of the `get-value` request (`writeCheckSatBlock`).
    (omitRegex : Bool := false)
    -- Ask the reason for each check's answer (`writeCheckSatBlock`).
    (askReason : Bool := false) :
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

  -- The axioms come after the variables, as in `encodeDeclarationsAbstract`.
  let (_, estate) ← phase "writeAxioms" do
    (Strata.SMT.Encoder.encodeAxioms ctx.axms.toArray).run estate

  let (assumptionIds, estate) ← phase "buildAssumptions" do
    assumptionTerms.mapM (encodeTerm) |>.run estate

  phase "writeAssumptions" do
    for id in assumptionIds do
      Solver.assert id

  let (obligationId, estate) ← phase "buildObligation" do
    (encodeTerm obligationTerm) |>.run estate

  let ids ← phase "writeObligation" do
    Core.SMT.writeCheckSatBlock obligationId obligationTerm md satisfiabilityCheck validityCheck
      label (definedNameSet varDefinitions) omitRegex askReason |>.run' estate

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
    let some mty := Lambda.LTy.toMonoType? ty | .error s!"not monotype: {id}"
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
    false goal that the first run left `unknown` quickly. The limit is cvc5's per-check
    `--tlimit-per`, as in `getSolverFlags`. When these flags give a limit, the retry reruns the
    query text without its `tlimit-per` `set-option` (`Imperative.SMT.withoutTlimitPer`), which
    would otherwise override it, so `cvc5RetryTimeout` is the retry's limit whatever `tlimit-per`
    the user sets. When they give none, the query's own limit stands, a smaller user `tlimit-per`
    included. -/
def cvc5RetryFlags (options : VerifyOptions) : Array String :=
  if options.cvc5RetryFullSaturateQuant && isCvc5 options.solver && !options.incremental then
    #["--full-saturate-quant"] ++
      (if options.cvc5RetryTimeout > 0 then #[s!"--tlimit-per={options.cvc5RetryTimeout * 1000}"]
       else if options.solverTimeout > 0 then #[]
       else #[s!"--tlimit-per={VerifyOptions.default.solverTimeout * 1000}"])
  else #[]

/-- The solver's command-line flags. A cvc5 (`isCvc5`: the bare name `cvc5` or a path ending in
    `cvc5`) gets `--produce-models`, so that its `sat` results carry the model the counterexample
    lift reads, and its time limit; the bare name `z3` gets its time limit; any other solver gets
    no flag.

    cvc5's limit is per check (`--tlimit-per`), as on a live solver (`incrementalLaunch`). Its
    whole-run `--tlimit` is checked only at points of the search that nonlinear arithmetic can go
    long without reaching, so a query could run three times its limit before cvc5 stopped. A check
    stopped by `--tlimit-per` answers `unknown`, which `cvc5TimeLimitMs` lets the caller read as a
    timeout. An obligation that asks both checks so gets up to twice `solverTimeout`, and the
    run is stopped soon after that (`fileRunWallClockMs`) if cvc5 overruns. z3's `-T` is
    a wall-clock limit on the whole run, which z3 enforces from a timer, so it stays. -/
def getSolverFlags (options : VerifyOptions) : Array String :=
  let produceModels :=
    if isCvc5 options.solver then #["--produce-models"] ++ cvc5FullSaturateFlags options
    -- No need to specify -model for Z3 because we already have `get-value`
    -- in the generated SMT file.
    else #[]
  let setTimeout :=
    if isCvc5 options.solver then #[s!"--tlimit-per={options.solverTimeout*1000}"]
    else match options.solver with
    | "z3" => #[s!"-T:{options.solverTimeout}"]
    | _ => #[]
  produceModels ++ setTimeout

/-- Whether a query file asks the solver the reason for each check's answer
    (`writeCheckSatBlock`'s `askReason`): for cvc5 (`isCvc5`), the solver that answers it and
    whose time limit and retry flags this file's runs set. Its reply says whether an `unknown`
    came from the per-check limit, which is then a timeout (`Imperative.SMT.ranToLimit`), or from
    incompleteness, which is retried (`cvc5RetryFlags`). -/
def asksReasonUnknown (options : VerifyOptions) : Bool :=
  isCvc5 options.solver

/-- The user's solver options under a per-check limit of `solverTimeout` seconds set by the
    option `timeKey` (`tlimit-per` for cvc5, `timeout` for z3; `none` for a solver without one),
    and the limit, in milliseconds, at which a check's `unknown` reads as a timeout (0 for
    none). The user's own `timeKey` option replaces the limit, so only its last value is kept,
    and only when it is a positive number below the limit: then the solver gives up first, its
    `unknown` stands, and the returned limit is 0. Any other value of it is replaced by the
    limit. Without a limit (`solverTimeout` 0) the user's options are kept as given. -/
def perCheckTimeOptions (options : VerifyOptions) (timeKey : Option String) :
    Array (String × String) × Nat :=
  let limitMs := options.solverTimeout * 1000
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
  (userOptions, if ownLimit then 0 else limitMs)

/-- The solver options the path that writes the query to a file sets in the query: for cvc5,
    those of `perCheckTimeOptions` under its `--tlimit-per`, so that a `tlimit-per` the user
    sets cannot raise the limit `getSolverFlags` gives, as under `--incremental`; for any other
    solver, the user's options as given. -/
def fileSolverOptions (options : VerifyOptions) : Array (String × String) :=
  if isCvc5 options.solver then (perCheckTimeOptions options (some "tlimit-per")).1
  else options.solverOptions

/-- The per-check limit, in milliseconds, at which a cvc5 check's `unknown` on the path that
    writes the query to a file reads as a timeout (`perCheckTimeOptions`), for a cvc5 given by
    name or by path (`isCvc5`); 0 for another solver, `solverTimeout` 0, or a smaller
    `tlimit-per` the user set. -/
def cvc5TimeLimitMs (options : VerifyOptions) : Nat :=
  if isCvc5 options.solver then (perCheckTimeOptions options (some "tlimit-per")).2 else 0

/-- The wall-clock backstop, in milliseconds, of a cvc5 run whose checks each have the limit
    `limitMs` (`--tlimit-per`), with up to two checks: twice the limit, plus a slack of the limit
    itself and at least 10 s. The slack covers the time cvc5 spends outside its checks, which
    `--tlimit-per` does not count: reading and preprocessing a large query file can take seconds
    (about 4.5 s for an 11 MB file), so a backstop of twice the limit and one second could stop a
    run before its first answer, on a goal cvc5 then proves. The caller adds `cvc5ReadMsPerMB`
    per megabyte of the file (`Imperative.SMT.wallClockForSize`), since that time grows with the
    file. -/
def cvc5BackstopMs (limitMs : Nat) : Nat :=
  2 * limitMs + max 10000 limitMs

/-- The milliseconds the cvc5 backstop (`cvc5BackstopMs`) grows by per started megabyte of the
    query file, for the time cvc5 spends reading and preprocessing it, which `--tlimit-per` does
    not count. With cvc5 1.3.4 under a 1 s limit, generated queries of 4 to 18 MB took 1.4 to
    1.5 s per megabyte on a loaded host, and up to 2.0 s per megabyte with 48 copies run at
    once; 6 s per megabyte is three times the worst rate seen. `0` when `solverWallClockLimit`
    is set, which is the limit as given, except for a model-search query to cvc5
    (`VerifyOptions.modelSearchQuery`), whose limit is its time limit plus one second
    (`modelSearchOptions`) and so leaves no time for reading the file. -/
def cvc5ReadMsPerMB (options : VerifyOptions) : Nat :=
  if options.solverWallClockLimit > 0 && !(options.modelSearchQuery && isCvc5 options.solver)
  then 0 else 6000

/-- The wall-clock limit, in milliseconds, of a solver run of the path that writes the query to
    a file (`Imperative.SMT.dischargeObligationWithRetry`); `0` for none. `solverWallClockLimit`,
    when set, is the limit. Otherwise cvc5 (`isCvc5`), whose limit is per check (`getSolverFlags`),
    gets `cvc5BackstopMs` of `solverTimeout` when the run asks both checks (`bothChecks`), a
    backstop against a cvc5 that overruns its per-check limits. Such a run gets `solverTimeout`
    once per check, as under `--incremental`, so a cap at `solverTimeout` could stop the validity
    check, which decides the obligation, and turn its verdict into a timeout. A run that asks one
    check, any other solver (z3 enforces its `-T` on the whole run) and `solverTimeout` 0 get
    none. -/
def fileRunWallClockMs (options : VerifyOptions) (bothChecks : Bool) : Nat :=
  if options.solverWallClockLimit > 0 then options.solverWallClockLimit
  else if isCvc5 options.solver && bothChecks && options.solverTimeout > 0 then
    cvc5BackstopMs (options.solverTimeout * 1000)
  else 0

/-- The wall-clock limit, in milliseconds, of the cvc5 rerun after an `unknown` for
    incompleteness (`cvc5RetryFlags`); `0` for none. `solverWallClockLimit`, when set, is the
    limit. Otherwise, when there is a retry, it asks one check whose per-check limit is
    `cvc5RetryTimeout`, else `solverTimeout`, else the default solver timeout (a smaller user
    `tlimit-per` only lowers it), and the rerun gets `cvc5BackstopMs` of that limit, the same
    backstop as `fileRunWallClockMs`: a check that keeps to its limit is never stopped by it. -/
def retryWallClockMs (options : VerifyOptions) : Nat :=
  if options.solverWallClockLimit > 0 then options.solverWallClockLimit
  else if (cvc5RetryFlags options).isEmpty then 0
  else
    let t := if options.cvc5RetryTimeout > 0 then options.cvc5RetryTimeout
      else if options.solverTimeout > 0 then options.solverTimeout
      else VerifyOptions.default.solverTimeout
    cvc5BackstopMs (t * 1000)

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
    "cannot get model unless model generation is enabled"; z3 produces models by default. A cvc5
    (`isCvc5`), whether given by name or by path, gets the same flags; a solver that is neither
    a cvc5 nor the bare name `z3` gets no flag.

    The timeout is per check: cvc5's `--tlimit` and z3's `-T` bound a whole run, which for a
    session shared by many checks would make a later check fail for having been preceded by others,
    so the verdict would depend on how many goals its worker happened to take. An obligation that
    asks both checks, satisfiability and validity, so gets up to twice `--solver-timeout` here, as
    it does under cvc5 on the path that writes the query to a file (`getSolverFlags`); under z3
    that path gives both checks one limit.

    A solver started with a per-check limit (cvc5 and z3) keeps that limit as a bound against the
    user's own time option for that solver (`perCheckTimeOptions`). -/
def incrementalLaunch (options : VerifyOptions) : IncrementalLaunch :=
  let limitMs := options.solverTimeout * 1000
  let flags :=
    if isCvc5 options.solver then
      #["--quiet", "--lang", "smt", "--incremental", "--produce-models", s!"--tlimit-per={limitMs}"] ++
        cvc5FullSaturateFlags options
    else match options.solver with
    | "z3" => #["-in", s!"-t:{limitMs}"]
    | _ => #[]
  let timeKey : Option String :=
    if isCvc5 options.solver then some "tlimit-per"
    else match options.solver with
    | "z3" => some "timeout" | _ => none
  let (userOptions, timeLimitMs) := perCheckTimeOptions options timeKey
  { flags, prelude := solverPreludeOptions options.solver userOptions, timeLimitMs }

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
    if needsIncremental && isCvc5 options.solver && !baseFlags.contains "--incremental" then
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
      Strata.SMT.Encoder.encodeCore ctx (setSolverPrelude options.solver (fileSolverOptions options))
        assumptionTerms obligationTerm md satisfiabilityCheck validityCheck
        (label := label) (varDefinitions := varDefinitions) (varDeclarations := varDeclarations)
        (pctx := pctx)
        (omitRegex := isCvc5 options.solver)
        (askReason := asksReasonUnknown options)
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
    (wallClockMs := fileRunWallClockMs options needsIncremental)
    (retryWallClockMs := retryWallClockMs options)
    (wallClockPerMBMs := cvc5ReadMsPerMB options)
    (timeLimitMs := cvc5TimeLimitMs options)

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
  -- A datatype no solver can be told is this obligation's encoding error, checked before the
  -- solver starts, so it is not read as the solver's failure.
  if let .error msg := validateDatatypesForSMT ctx.datatypes.factory ctx.seenDatatypes
      ctx.useArrayTheory then
    return .error (.encoding (.datatypeDeclaration (toString msg)))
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
    | .assumption label expr _ => some f!"{label}: {Core.formatExprs [expr]}"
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
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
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
    evalFuncs.mapM (generateRecursiveAxioms postEvalEnv.datatypes
      postEvalEnv.exprEnv.config.factory postEvalEnv.exprEval)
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
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
    Except Message (List Decl × List (List Expression.Expr) ×
      Imperative.ProofObligations Expression × Statistics) := do
  let (decls, distincts, deferred, stats, _) ← evalProgramDeclsWithEnv options program moreFns
  return (decls, distincts, deferred, stats)

/-- The statements checking a deferred obligation `ob`: an `assume` per assumption, oldest
    first, then its check (`check`) or `cover`. -/
private def deferredBlock (ob : Imperative.ProofObligation Expression) : List Statement :=
  let assumes := ob.assumptions.reverse.flatten.filterMap fun
    | .assumption label e md =>
      some (Imperative.Stmt.cmd (CmdExt.cmd (Imperative.Cmd.assume label e md)))
    | _ => none
  assumes ++ [Imperative.Stmt.cmd (CmdExt.cmd ob.toCheckCmd)]

/-- The variables the statements `ss` read and do not declare themselves, each at its annotated
    type, in first-use order (`PassiveVC.obligationVars`); an error naming the procedure
    `procName` and the variable when some such variable has no type annotation. -/
def obligationBlockVars (procName : String) (ss : List Statement) :
    Except String (List (Expression.Ident × Lambda.LMonoTy)) :=
  PassiveVC.obligationVars procName (Imperative.Block.definedVars ss false)
    (stmtsCollect (fun e => [e]) (fun _ => []) ss)

/-- The blocks as the branches of nested `if *`s: the first in the innermost then branch, each
    later one the else branch of the next `if` out. -/
@[expose] def nestBranches : List (List Statement) → List Statement
  | [] => []
  | [b] => b
  | b :: rest => rest.foldl (fun acc block => [Imperative.Stmt.ite .nondet acc block .empty]) b

/-- The body of an obligation procedure whose blocks `bs` read the variables `vars` without
    declaring them: a declaration of each, unconstrained at its type (`PassiveVC.obVarDecl`),
    then the blocks as the branches of nested `if *`s (`nestBranches`). -/
@[expose] def obligationProcBody (vars : List (Expression.Ident × Lambda.LMonoTy))
    (bs : List (List Statement)) : List Statement :=
  vars.map PassiveVC.obVarDecl ++ nestBranches bs

/-- The obligation procedure numbered `k` of the untagged blocks `untagged` of an obligation
    program for `program` (those that check no procedure, such as a lemma's): the branches of
    nested `if *`s (`nestBranches`), named after the first procedure of `program`, else its first
    lemma, with `$seg<k>` appended for `k > 0`. When `named`, `$lemmas` is appended before
    `$seg<k>`, and the name is made to differ from every procedure name of `program`
    (`Strata.Name.freshName`), so it is never a procedure's name. None when there are no such
    blocks, or when `program` has neither a procedure nor a lemma. -/
private def untaggedObligationProcs (program : Program) (k : Nat) (named : Bool)
    (untagged : List (List Statement)) : List Decl :=
  let procName := program.decls.findSome? fun
    | .proc p _ => some p.header.name | _ => none
  let procName := procName <|> program.decls.findSome? fun
    | .lemma l _ => some (⟨l.name, ()⟩ : CoreIdent) | _ => none
  match procName, untagged with
  | _, [] => []
  | some name, _ =>
    let base := if named then s!"{name.name}$lemmas" else name.name
    let full := if k == 0 then base else s!"{base}$seg{k}"
    let full := if named then
        Strata.Name.freshName (.ofList (program.decls.filterMap fun
          | .proc p _ => some p.header.name.name | _ => none)) full
      else full
    [Decl.obligationProc ⟨full, name.metadata⟩ (nestBranches untagged)]
  | none, _ => []

/-- The obligation procedures numbered `k` of an obligation program for `program`, from
    `groups` of blocks, each tagged with the procedure whose blocks it holds (`none` for blocks
    that check no procedure, such as a lemma's):
    - the untagged blocks form the obligation procedure of `untaggedObligationProcs`;
    - each tagged group forms one obligation procedure named after its procedure, whose body
      (`obligationProcBody`) declares the variables the blocks read and do not declare
      (`obligationBlockVars`), each unconstrained at its type, then has each block as a branch
      of nested `if *`s. The variables are collected over the blocks together,
      so a name one block declares counts as declared in the others; the only names the blocks
      declare are the explorer's symbols, which the tree program defines and no other block
      reads.

    An error, naming the procedure and the variable, when such a variable has no type
    annotation.

    The path explorer's phase (`symExecPipelinePhase`) gives this the groups of one `distinct`
    segment, one group per procedure with blocks, so a procedure has one obligation procedure
    in the program. Two obligation procedures share a name only when two procedures do, which a
    well-typed program rules out (`TypeSpec.ProgramWellTyped`). -/
private def obligationProcs (program : Program) (k : Nat) (named : Bool)
    (groups : List (Option CoreIdent × List (List Statement))) : Except Message (List Decl) := do
  let untagged := groups.flatMap fun (n, bs) => if n.isNone then bs else []
  let tagged ← (groups.filterMap fun (n, bs) => n.map (·, bs)).mapM fun (n, bs) =>
    match obligationBlockVars n.name bs.flatten with
    | .ok vars => pure (Decl.obligationProc n (obligationProcBody vars bs))
    | .error e => throw (Message.fromString s!"symExec: {e}")
  return untaggedObligationProcs program k named untagged ++ tagged

/-- The number of `distinct` groups obligation `ob` records among its assumptions, the groups it
    is checked under (`Program.eval` adds each group to the top-level path condition). -/
private def distinctScopeOf (ob : Imperative.ProofObligation Expression) : Nat :=
  ob.assumptions.flatten.countP fun | .distinct .. => true | _ => false

/-- The obligation program with `distinct` declarations scoped by position: `decls`, then the
    groups `distincts` (in declaration order) placed among the obligation procedures so that each
    group of blocks of `blocks`, tagged with the number `c` of `distinct` groups it is checked
    under and the procedure whose blocks it holds, follows exactly the first `c` `distinct`
    groups. Block groups with one number form the obligation procedures `obligationProcs` gives,
    in their order in `blocks`, the untagged blocks' named with `$lemmas` when `named`
    (`untaggedObligationProcs`); an empty segment is left out. Without `distinct` groups this is
    `decls` and those obligation procedures. A block group tagged with more `distinct` groups
    than `distincts` holds is an internal error; an error of `obligationProcs` is passed on. -/
private def scopedObligationProgram (program : Program) (named : Bool) (decls : List Decl)
    (distincts : List (List Expression.Expr))
    (blocks : List (Nat × Option CoreIdent × List (List Statement))) :
    Except Message Program := do
  let nd := distincts.length
  if blocks.any (·.1 > nd) then
    throw (Message.fromString
      "obligation program: an obligation records more distinct groups than the program declares")
  let segment (c : Nat) := (blocks.filter (·.1 == c)).map (·.2)
  -- `distinct_0` is the last declared.
  let (declsRev, k) ← distincts.zipIdx.foldlM (init := (([] : List Decl), 0))
    fun (acc, k) (es, i) => do
      let seg := segment i
      let acc ← if seg.isEmpty then pure acc else
        (fun ps => ps.reverse ++ acc) <$> obligationProcs program k named seg
      let k := if seg.isEmpty then k else k + 1
      return (Decl.distinct s!"distinct_{nd - 1 - i}" es .empty :: acc, k)
  return { decls := decls ++ declsRev.reverse ++ (← obligationProcs program k named (segment nd)) }

/-- Proof obligation program construction: Program → Program.
    Runs symbolic execution and converts obligations to a program
    suitable for downstream phases (CSE, SMT encoding). -/
def toCoreProofObligationProgram (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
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
  let oblProgram ← scopedObligationProgram program false decls distincts
    (deferred.toList.map fun ob => (distinctScopeOf ob, none, [deferredBlock ob]))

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
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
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
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
    Except Message (Program × Statistics) := do
  let (p, stats, _) ← declObligationsProgramWithPrefixes options program moreFns
  return (p, stats)

/-- The declaration phase of a program, then its WP phase, then its SSA phase. -/
def wpSSAProgram (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
    Except Message (Program × Statistics) := do
  let (decl, stats) ← declObligationsProgram options program moreFns
  let mid ← wpProgram decl moreFns
  let out ← ssaProgramOf mid moreFns
  return (out, stats)

/-- The statements for one symbolic-execution obligation: `axAssumes` (an `assume` per axiom in
    scope, oldest first), the path condition and the definitions, oldest first
    (`SymExec.newEntries`), then the `check` or `cover` (`SymExec.checkStmt`). -/
@[expose] def symExecBlock (axAssumes : List Statement) (o : SymExec.Obl) : List Statement :=
  axAssumes ++ SymExec.newEntries o.pc 0 o.defs 0 ++ [SymExec.checkStmt o]

/-- The blocks of the checks the run `r` reached on no path, one per check (`symExecBlock`),
    each under an `assume` per axiom of `axioms` (by name and formula, oldest first). -/
@[expose] def symExecRestBlocks (axioms : List SymExec.PCEntry) (r : SymExec.Result) :
    List (List Statement) :=
  r.unreached.map (symExecBlock (axioms.map fun (l, e, md) => Statement.assume l e md))

/-- Why a run is incomplete (`SymExec.Result.completeness`), if a path neither finished nor
    joined (it stopped, ran out of work, exited to an unmatched label, or is still running):
    obligations past that point are missing. The first reason, in node order. -/
private def symExecIncomplete (r : SymExec.Result) : Option String :=
  match r.completeness with
  | .complete => none
  | .notAnalyzed reasons => reasons.head?.orElse fun _ => some "the run is incomplete"

/-- Per-path step budget for `--vcgen symexec` (`exploreProc`'s `runFuel`). -/
def symExecRunFuel : Nat := 1000000
/-- Bound on the explorer's worklist pops per procedure for `--vcgen symexec` (`exploreProc`'s
    `maxSteps`). -/
def symExecMaxSteps : Nat := 100000000
/-- Path limit for `--vcgen symexec` in every merge mode (`ExploreCfg.maxPaths`): a procedure
    with more paths than this, finished or still to be explored, is not fully explored, and the
    run stops with an error (`toSymExecObligationProgram`). -/
def symExecMaxPaths : Nat := 10000

/-- Whether the path explorer (`--vcgen symexec`) records each variable's symbol at a check
    (`Obl.varsAt`) under `options` by default: when a counterexample is shown (`options.verbose`
    includes models, or SARIF is written). -/
@[expose] def symExecRecordsVarsAt (options : VerifyOptions) : Bool :=
  options.verbose >= .models || options.outputSarif

/-- The configuration the path explorer runs a procedure with under `--vcgen symexec`: the
    evaluator's fuel `fuel`, the path limit `symExecMaxPaths`, and each variable's symbol at a
    check (`Obl.varsAt`) recorded when `recordVarsAt` holds, by default when
    `symExecRecordsVarsAt options` does. -/
@[expose] def symExecCfg (options : VerifyOptions) (fuel : Nat)
    (recordVarsAt : Bool := symExecRecordsVarsAt options) :
    SymExec.ExploreCfg :=
  { simpFuel := fuel, maxPaths := some symExecMaxPaths, recordVarsAt }

/-- The metadata field marking a check that is the only one in the program with its label and
    metadata. The per-path results of a marked check are grouped together even without a source
    range (`reportedCheck`); for an unmarked one, label and metadata name several checks, so
    each result is kept apart. -/
@[expose] def onlyCheckField : MetaDataElem.Field Expression := MetaData.onlyCheck

/-- Whether `md` carries the mark (`onlyCheckField`). -/
@[expose] def isOnlyCheck (md : MetaData Expression) : Bool :=
  (md.findElem onlyCheckField).isSome

/-- The checks (`assert`s, `check`s and `cover`s) of `program`, by label and metadata, in program
    order:
    each procedure body's checks, at every depth of a structured body and in every block of a
    CFG body, and the asserts its non-free postconditions become (an abstract procedure has
    neither: its postconditions are not checked). -/
@[expose] def programCheckIds (program : Program) : List (Imperative.AssertId Expression) :=
  let bodyIds (body : Procedure.Body) : List (Imperative.AssertId Expression) := match body with
    | .structured ss _ =>
      (Statement.Statements.collectAsserts ss ++
        Statement.Statements.collectCovers ss).map fun (l, md) => ⟨l, md⟩
    | .cfg g _ => ObligationIds.cfgObls g
    | .abstract => []
  program.decls.flatMap fun
    | .proc p _ => bodyIds p.body ++
        if p.body.isAbstract then [] else
        p.spec.postconditions.toList.filterMap fun (label, c) => match c.attr with
          | .Free => none
          | _ => some ⟨label, c.md⟩
    | _ => []

/-- The covers of `program`'s bodies, by label and metadata: the checks of `programCheckIds` that
    are covers rather than assertions. -/
def programCoverIds (program : Program) : List (Imperative.AssertId Expression) :=
  program.decls.flatMap fun
    | .proc p _ => match p.body with
      | .structured ss _ => (Statement.Statements.collectCovers ss).map fun (l, md) => ⟨l, md⟩
      | .cfg g _ => g.blocks.flatMap fun (_, b) => b.cmds.filterMap fun
          | .cmd (.cover label _ md) => some ⟨label, md⟩
          | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.assume ..) | .cmd (.init ..)
          | .cmd (.set ..) | .call .. => none
      | .abstract => []
    | _ => []

/-- The checks of `program`'s structured bodies that follow, in their list, a statement that never
    ends normally (`Statements.afterExitIds`): no execution reaches them. -/
def afterExitCheckIds (program : Program) :
    List (Imperative.AssertId Expression × Imperative.PropertyType) :=
  program.decls.flatMap fun
    | .proc p _ => match p.body with
      | .structured ss _ => Statement.Statements.afterExitIds ss
      | .cfg _ _ | .abstract => []
    | _ => []

instance : DecidableEq (Imperative.AssertId Expression) := fun a b =>
  decidable_of_iff (a.label = b.label ∧ a.md = b.md) (by cases a; cases b; simp)

/-- A hash of metadata from each element's field and value: expressions by their structure
    (`LExpr.hashExpr`, which leaves out their own metadata), synthesized origins alike. Equal
    metadata hash alike. -/
def metaDataHash (md : Imperative.MetaData Expression) : UInt64 :=
  md.foldl (init := hash md.size) fun h e =>
    let f : UInt64 := match e.fld with
      | .label l => hash l
      | .var v => hash v
    let v : UInt64 := match e.value with
      | .msg m => hash m
      | .switch b => hash b
      | .provenance (.loc uri range) => hash (Strata.FileRange.mk uri range)
      | .provenance (.synthesized _) => 1
      | .generatedBy p => hash p
      | .expr e => Lambda.LExpr.hashExpr e
    mixHash h (mixHash f v)

/-- An id hashed by its label and metadata (`metaDataHash`): equal ids hash alike, and ids that
    share a label but are written at different places land in different buckets. -/
instance : Hashable (Imperative.AssertId Expression) :=
  ⟨fun a => mixHash (hash a.label) (metaDataHash a.md)⟩

/-- How many of `ids` share each id under `key`. -/
private def countChecksBy (key : Imperative.AssertId Expression → Imperative.AssertId Expression)
    (ids : List (Imperative.AssertId Expression)) :
    Std.HashMap (Imperative.AssertId Expression) Nat :=
  ids.foldl (init := {}) fun m a => m.insert (key a) (m.getD (key a) 0 + 1)

/-- `as` with only the first element of each image under `key`, in order. -/
private def firstPerKey (key : Imperative.AssertId Expression → Imperative.AssertId Expression)
    (as : List (Imperative.AssertId Expression)) : List (Imperative.AssertId Expression) :=
  let noneSeen : Std.HashSet (Imperative.AssertId Expression) := {}
  (as.foldl (init := ([], noneSeen)) fun (acc, seen) a =>
    if seen.contains (key a) then (acc, seen) else (a :: acc, seen.insert (key a))).1.reverse

/-- The checks of `program` (`programCheckIds`), with how many share each label and
    metadata, up to message-only fields (`AssertId.sameCheck`): a check marked as the only one
    (`markOnlyMd`) is then the only one its results can be matched to. The checks no execution
    reaches are counted by another key (`symExecCheckKey`, in `deadCheckKeys`), the one a check's
    results are traced back with, so they do not read these counts. -/
def checkCounts (program : Program) : Std.HashMap (Imperative.AssertId Expression) Nat :=
  countChecksBy (·.eraseMessageOnly) (programCheckIds program)

/-- The metadata `md` of a check labelled `label`, marked (`onlyCheckField`) when the check is
    the only one in the program with that label and metadata (`checkCounts`). -/
def markOnlyMd (counts : Std.HashMap (Imperative.AssertId Expression) Nat) (label : String)
    (md : MetaData Expression) : MetaData Expression :=
  if counts.getD (⟨label, md⟩ : Imperative.AssertId Expression).eraseMessageOnly 0 == 1 then
    md.pushElem onlyCheckField (.switch true)
  else md

/-- The run `r` with the metadata of each obligation, in the tree and among the checks no path
    reached, marked when its check is the only one in the program with its label and metadata
    (`markOnlyMd`), so the verifier can group the per-path results of such a check without a
    source range (`reportedCheck`). -/
def markOnlyObls (counts : Std.HashMap (Imperative.AssertId Expression) Nat) (r : SymExec.Result) :
    SymExec.Result :=
  let markObl (o : SymExec.Obl) : SymExec.Obl := { o with md := markOnlyMd counts o.label o.md }
  { r with nodes := r.nodes.map fun n => { n with obls := n.obls.map markObl },
           unreached := r.unreached.map markObl }

/-- `program` without its procedures: the declarations the path explorer evaluates before it
    runs the procedures. -/
def symExecDeclProgram (program : Program) : Program :=
  { program with decls := program.decls.filter fun | .proc _ _ => false | _ => true }

/-- The path explorer's run of `p`, the `idx`-th procedure of a program, as
    `toSymExecObligationProgram` runs it before marking single checks: under the factory `F` and
    the configuration `symExecCfg` with the evaluator's fuel `fuel`, avoiding the names
    `fnNames`, merging where `policy` says (default: the preset `options.symExecMode` names),
    with `procNamesFree` as `exploreProc` takes it. Each variable's symbol at a check is recorded
    when `recordVarsAt` holds (`symExecCfg`). -/
def symExecExploreProc (options : VerifyOptions) (fuel : Nat) (F : Lambda.Factory CoreLParams)
    (fnNames : List String) (policy : Option SymExec.MergePolicy) (idx : Nat) (p : Procedure)
    (procNamesFree : Bool := false)
    (recordVarsAt : Bool := symExecRecordsVarsAt options) :
    SymExec.Result :=
  SymExec.exploreProc (symExecCfg options fuel recordVarsAt) symExecMaxSteps symExecRunFuel F p
    fnNames s!"{idx}_" (policy.getD (SymExec.MergePolicy.ofMode options.symExecMode))
    procNamesFree

/-- The path explorer's run of `p` as `toSymExecObligationProgram` runs it
    (`symExecExploreProc`), with each check that is the only one with its label and metadata in
    the program (`counts`) marked as such (`markOnlyObls`). -/
def symExecRunProc (options : VerifyOptions) (fuel : Nat) (F : Lambda.Factory CoreLParams)
    (fnNames : List String) (counts : Std.HashMap (Imperative.AssertId Expression) Nat)
    (policy : Option SymExec.MergePolicy) (idx : Nat) (p : Procedure)
    (procNamesFree : Bool := false)
    (recordVarsAt : Bool := symExecRecordsVarsAt options) :
    SymExec.Result :=
  markOnlyObls counts
    (symExecExploreProc options fuel F fnNames policy idx p procNamesFree recordVarsAt)

/-- The path explorer's run of each procedure of `program`, by name, as
    `toSymExecObligationProgram` runs them (abstract procedures skipped, the others indexed in
    declaration order), each computed when first read, with the factory they run under (the
    program's functions and `moreFns`), merging where `policy` says. Declarations are evaluated
    once. A name of several procedures maps to the first. Checks no facts and refuses no
    incomplete run. It records no variable's symbol at a check (`Obl.varsAt`), which only the
    display reads. Each procedure's symbols avoid its own names (`procNamesFree` off), which
    gives the symbols VC generation gives them whenever its claim that no program name starts
    with the explorer's prefix holds. -/
def symExecRuns (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default)
    (policy : Option SymExec.MergePolicy := none) :
    Except Message (Lambda.Factory CoreLParams × Std.HashMap String (Thunk SymExec.Result)) := do
  let declProgram := symExecDeclProgram program
  let (_, _, _, _, postEvalEnv) ← evalProgramDeclsWithEnv options declProgram moreFns
  let F := postEvalEnv.exprEnv.config.factory
  let fnNames := F.toArray.toList.map (·.name.name)
  let counts := checkCounts program
  -- Abstract procedures are skipped, and take no index, as `toSymExecObligationProgram` does.
  let procs := program.decls.filterMap fun
    | .proc p _ => if p.body.isAbstract then none else some p
    | _ => none
  let fuel := postEvalEnv.exprEnv.config.fuel
  return (F, (procs.mapIdx fun idx p => (idx, p)).foldl (init := {}) fun m (idx, p) =>
    m.insertIfNew p.header.name.name
      (Thunk.mk fun _ =>
        symExecRunProc options fuel F fnNames counts policy idx p (recordVarsAt := false)))

/-- The proof obligation program by symbolic execution on the monadic interpreter
    (`--vcgen symexec`). Declarations (functions, axioms, lemmas, `distinct`) are processed as
    the symbolic evaluator processes them (`evalProgramDeclsWithEnv` on the program without its
    procedures). Each procedure is run by `SymExec.exploreProc` under the axioms declared before
    it and the evaluator's factory, merging where `policy` says (default: the preset
    `options.symExecMode` names), giving one tree-shaped block (`SymExec.Result.treeStmts`) plus
    one block per check no path reached, with the obligations of each check that is the only one
    in the program with its label and metadata marked (`markOnlyObls`). The lemma blocks and
    these become the `if *` branches
    of the obligation procedures, each block after exactly the `distinct` declarations before
    its lemma or procedure (`scopedObligationProgram`); a procedure's blocks form the obligation
    procedure named after it, and the lemmas' blocks one named with `$lemmas`, which is no
    procedure's name (`untaggedObligationProcs`). Each
    run stops past `symExecMaxPaths` paths. The whole run stops with an error if the program
    fails a fact `SymExec.failedRequires` checks (a CFG body with a loop fails `noCFGCycles`), or,
    naming the procedure and the reason, if a procedure's run is incomplete
    (`symExecIncomplete`, such as the path limit or a path that stopped), or, naming the
    procedure and the variable, if its obligation procedure reads a variable without a type
    annotation (`obligationProcs`); no obligations are produced then.

    Also returns the `$__` prefixes (`Program.collectIdentPrefixes`) of the lemma blocks, the one
    part of the output that brings in term names neither the input nor `exploreProc` chose:
    stating a lemma's obligation opens its outermost `forall`s into free variables named after
    their binders (`Program.eval`), and binder names are not internal names of the input
    (`Program.internalNames`). Every other name of the output is the input's or a symbol
    `exploreProc` makes (`SymExec.mkSym`), and every other type variable the input's or one under
    `Lambda.callTyVarPrefix`, which the evaluator gives a type parameter a call does not determine
    when it unfolds a function's body (`LFuncG.instanceSubst`). So these prefixes, the input's,
    `SymExec.defaultSymPrefix` and `Lambda.callTyVarPrefix` cover the output, given that no
    factory function brings in a `$__` name of its own.

    With `procNamesFree`, no name of the program starts with `SymExec.defaultSymPrefix`, so each
    procedure's symbol prefix is chosen against the factory's names alone (`exploreProc`). -/
private def symExecObligationProgramWithPrefixes (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default)
    (policy : Option SymExec.MergePolicy := none) (procNamesFree : Bool := false) :
    Except Message (Program × Statistics × List String) := do
  match SymExec.failedRequires program with
  | [] => pure ()
  | fs => throw (Message.fromString
      s!"symExec: the program does not satisfy {fs.map (·.name)}; run the pipeline phases \
        that establish them first.")
  let declProgram := symExecDeclProgram program
  let (decls, distincts, deferred, stats, postEvalEnv) ←
    evalProgramDeclsWithEnv options declProgram moreFns
  let F := postEvalEnv.exprEnv.config.factory
  let fnNames := F.toArray.toList.map (·.name.name)
  -- Lemma obligations, as the symbolic evaluator states them, each tagged with the `distinct`
  -- groups it records.
  let lemmaBlocks := deferred.toList.map fun ob => (distinctScopeOf ob, none, [deferredBlock ob])
  -- Procedures, in declaration order, each under the axioms declared before it, and tagged with
  -- the number of `distinct` groups declared before it. The tag is the procedure's position, not
  -- read from path conditions, and that is sound here: this fold walks the declarations in order
  -- and runs one procedure at a time, and a procedure's blocks are tagged when it is run, so how
  -- its paths are explored or merged cannot move them past a `distinct`
  -- (`exitReorderPgm` checks it with paths kept apart and merged).
  let counts := checkCounts program
  let (_, _, _, procBlocks, stats) ← program.decls.foldlM
    (fun (acc : Array (String × Expression.Expr × MetaData Expression) × Nat × Nat ×
        Array (Nat × Option CoreIdent × List (List Statement)) × Statistics) d =>
      let (axioms, nDistinct, idx, blocks, stats) := acc
      match d with
      | .ax a md => pure (axioms.push (toString a.name, a.e, md), nDistinct, idx, blocks, stats)
      | .distinct .. => pure (axioms, nDistinct + 1, idx, blocks, stats)
      -- An abstract procedure has no body to check, and call elimination has removed every call
      -- to it, so it is skipped.
      | .proc p _ => if p.body.isAbstract then pure acc else
        let r := symExecRunProc options postEvalEnv.exprEnv.config.fuel F fnNames counts policy
          idx p procNamesFree
        match symExecIncomplete r with
        | some why =>
          -- The hint names the merge modes that merge more paths than the one in use.
          let hint := match policy, options.symExecMode with
            | none, .never =>
              "; merge paths with --vcgen symexec:merge-above:N or --vcgen symexec:merged"
            | none, .pathsAbove _ => "; merge more paths with a smaller N or --vcgen symexec:merged"
            | _, _ => ""
          let unmerged :=
            (if r.joinsNotOpened == 0 then "" else
              s!"; {r.joinsNotOpened} fork(s) opened no join (their path conditions did not \
                have the shape merging needs)") ++
            (if r.mergesRefused == 0 then "" else
              s!"; {r.mergesRefused} merge(s) refused")
          let limit := if r.countStatus (· matches .overPathLimit) == 0 then "" else
            s!" (more than {symExecMaxPaths} paths{hint}{unmerged})"
          throw (Message.fromString s!"symExec: procedure '{p.header.name}': {why}{limit}")
        | none =>
          let stats := (stats.increment "SymExec.paths" r.finished).increment
            "SymExec.steps" r.steps
          let stats := (stats.increment "SymExec.obligations" r.obligations.length).increment
            "SymExec.merges" r.merges
          let stats := stats.increment "SymExec.joinValuesUnnamed" r.joinValuesUnnamed
          let stats := stats.increment "SymExec.infeasible"
            (r.countStatus (· matches .infeasible _))
          let stats := (stats.increment "SymExec.joinsNotOpened" r.joinsNotOpened).increment
            "SymExec.mergesRefused" r.mergesRefused
          -- One tree-shaped block per procedure (each assumption written once, on the tree
          -- edge that introduces it), plus one block per unreached check.
          let axAssumes := axioms.toList.map fun (l, e, md) => Statement.assume l e md
          let tree := if r.obligations.isEmpty then [] else [axAssumes ++ r.treeStmts]
          let procBlocks := tree ++ symExecRestBlocks axioms.toList r
          pure (axioms, nDistinct, idx + 1,
            if procBlocks.isEmpty then blocks
            else blocks.push (nDistinct, some p.header.name, procBlocks), stats)
      | _ => pure (axioms, nDistinct, idx, blocks, stats))
    ((#[] : Array (String × Expression.Expr × MetaData Expression)), 0, 0,
      (#[] : Array (Nat × Option CoreIdent × List (List Statement))), stats)
  let oblProgram ← scopedObligationProgram program true decls distincts
    (lemmaBlocks ++ procBlocks.toList)
  -- Lemma blocks are few and small next to the procedures' trees, so collecting their prefixes
  -- costs little.
  let lemmaPrefixes :=
    ({ decls := untaggedObligationProcs program 0 true (lemmaBlocks.flatMap (·.2.2)) } :
      Program).collectIdentPrefixes
  return (oblProgram, stats, lemmaPrefixes)

/-- `symExecObligationProgramWithPrefixes` without the prefixes of the lemma blocks. -/
def toSymExecObligationProgram (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default)
    (policy : Option SymExec.MergePolicy := none) :
    Except Message (Program × Statistics) := do
  let (p, stats, _) ← symExecObligationProgramWithPrefixes options program moreFns policy
  return (p, stats)

/-- Convenience: type check then build obligation program. The program's lemmas keep their
    type parameters; the verification pipeline's opaque-type phase closes them. -/
def typeCheckAndBuildObligationProgram (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
    Except Message (Program × Statistics) := do
  let program ← typeCheck options (program.migrateDeclOrder options) (moreFns := moreFns)
  toCoreProofObligationProgram options program moreFns

/-- Convenience: type check then symbolic eval. Returns the list of
    evaluation environments and statistics. The program's lemmas keep their type parameters;
    the verification pipeline's opaque-type phase closes them. -/
def typeCheckAndEval (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
    Except Message ((List Env) × Statistics) := do
  let factory ← Core.Factory.addFactory moreFns
  let program ← typeCheck options (program.migrateDeclOrder options) (moreFns := moreFns)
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
  | .const _ _ | .read _ _ _ => true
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
    factory `Core.Factory`). Every other variable is unbound. The result is an `IStore`, not a
    store function, so the declarations are evaluated once per call, not once per lookup. -/
def markerGuardStore (m : Imperative.SMT.Model Expression.Ident)
    (obligation : ProofObligation Expression) : Imperative.IStore Expression :=
  let terms : Std.HashMap Expression.Ident _ :=
    m.toList.foldl (fun acc (x, t) => acc.insertIfNew x t) {}
  let modelStore : RStore Expression := fun x =>
    terms[x]?.bind fun t => if smtTermIsValue t then some (smtTermToLExpr t) else none
  obligation.assumptions.foldl (fun s pc => pc.foldl (fun s entry =>
    match entry with
    | .varDecl x _ (.det e) =>
      if (s.get x).isSome || !markerGuardEvaluable e then s else
      match evalBounded markerGuardFuel Core.Factory s.get e with
      | some v => s.update x v
      | none => s
    | _ => s) s) (.ofStore modelStore)

/-- Whether the store `σ` of a solver model (`markerGuardStore`) falsifies the branch guard `g`:
    `g` is `markerGuardEvaluable` and evaluates (`evalBounded`, in the factory `Core.Factory`) to
    `false` under `σ`. A guard that reads an unbound variable does not evaluate, and is not
    falsified. -/
def modelFalsifies (σ : RStore Expression) (g : Expression.Expr) : Bool :=
  markerGuardEvaluable g &&
  match evalBounded markerGuardFuel Core.Factory σ g with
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
    (`modelFalsifies`, under `markerGuardStore`) none of that marker's guards; it passes every
    other result through. A phase with `unknownFinal` makes the result unknown, and the phases
    outside it pass that through without reading the model. After a phase with `demoteOnly`,
    which passes the result through, a phase outside it may demote the result but not promote
    it. -/
def AbstractedPhase.validateModel (phases : List AbstractedPhase)
    (result : SMT.Result)
    (obligation : ProofObligation Expression)
    (holds : Bool := false)
    : SMT.Result × List SolverPhaseLog :=
  -- Process phases innermost-first; accumulate log entries in reverse
  -- A phase's validation (`getValidation`) is built only for a result that carries a model;
  -- any other result passes through unchanged.
  let check (p : AbstractedPhase) (m : Imperative.SMT.Model Expression.Ident) (r : SMT.Result) :
      SMT.Result × Bool :=
    match p.getValidation obligation, r with
    | .modelToValidate f, _ => match f holds m with
      | some m' => (.sat m', false)
      | none => (.unknown (some m), false)
    | .markersOnPath guards, .sat _ =>
      let σ := (markerGuardStore m obligation).get
      if guards.any (fun gs => !gs.any (modelFalsifies σ)) then
        (.unknown (some m), false)
      else (.sat m, false)
    | .unknownFinal, _ => (.unknown (some m), true)
    | .markersOnPath _, _ | .modelPreserving, _ | .demoteOnly, _ => (r, false)
  -- A result without a model passes every phase unchanged; no validation is built for it.
  match result with
  | .sat _ | .unknown (some _) =>
    -- `final`: a phase made the result final (`unknownFinal`); `noPromote`: a phase forbade the
    -- phases outside it to promote (`demoteOnly`).
    let (finalResult, revLog, _, _) := phases.reverse.foldl (init := (result, [], false, false))
      fun (r, log, final, noPromote) p =>
        let noPromote := noPromote || (p.getValidation obligation matches .demoteOnly)
        let (r', final') := if final then (r, true) else match r with
          | .sat m => check p m r
          | .unknown (some m) =>
            let (r', f) := check p m r
            (if noPromote && (r' matches .sat _) then r else r', f)
          | _ => (r, false)
        (r', { phase := p.name, result := r' } :: log, final', noPromote)
    -- Reverse log so outermost is first, deepest is last
    (finalResult, revLog.reverse)
  | _ => (result, phases.reverse.map fun p => { phase := p.name, result := result })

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
      answers (`solver.sat`, `solver.val`) followed by the VC-check entries (the result each
      check's model verdict adjusted it to), then what each phase decided when the result was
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
  /-- Set when pruning or heap lowering dropped assumptions from the query; a `sat` then
      reports as `unknown`, see `VCOutcome.withAxiomsDropped`. -/
  axiomsDropped : Bool := false
  /-- Set when `VCOutcome.withAxiomsDropped` turned a `sat` of this outcome into `unknown`: the
      answer refutes only the pruned query. -/
  prunedSat : Bool := false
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
    condition true (`isSatisfiable`). A proven validity alone does not pass a cover, since it
    holds as well when no path reaches the cover: a cover whose satisfiability check is not
    `sat` does not pass. -/
def coverPasses (o : VCOutcome) : Bool :=
  o.isSatisfiable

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
      else if checkMode == .bugFinding then
        -- `bugFinding` runs the satisfiability check only (see the check
        -- selection at `verifySingleEnv`), so matching on
        -- `satisfiabilityProperty` had no case that could report a
        -- non-bug: every goal came out `satisfiable` or `unknown` and was
        -- then counted as failed. Classify with the mode-aware predicates
        -- instead. `bugFindingAssumingCompleteSpec` runs both checks and
        -- keeps its existing labels, because `bugFindingSuccess` encodes
        -- only the `bugFinding` column of docs/VerificationModes.md.
        if o.bugFindingFailure then "fail"
        else if o.bugFindingSuccess then "no definite bug"
        else "unknown"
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
      else if checkMode == .bugFinding then
        -- See the matching comment in `label` above.
        if o.bugFindingFailure then "❌"
        else if o.bugFindingSuccess then "✅"
        else "❓"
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
private def formatModelValue (e : Core.CoreExpr) : Format :=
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
    that incarnation, in place of the incarnations, followed by the model's entries for keys
    that are no variable's incarnation at the check (the program's constants, which are never
    incarnated, a value a variable held earlier on the path, or an incarnation of a branch the
    run did not take), under their own names. A model of any other check is kept. -/
def LExprModel.atCheck (md : Imperative.MetaData Expression) (model : LExprModel) :
    LExprModel :=
  let pfx := Imperative.PassiveVCGen.varAtPrefix
  let at_ : List (String × String) := md.toList.filterMap fun e =>
    match e.fld, e.value with
    | .label l, .msg inc => (l.dropPrefix? pfx).map fun x => (x.toString, inc)
    | _, _ => none
  let mapped := at_.filterMap fun (x, inc) =>
    (model.find? (·.1.name == inc)).map fun (_, v) => ((⟨x, ()⟩ : CoreIdent), v)
  mapped ++ model.filter fun (k, _) => !at_.any (·.2 == k.name)

/-- `md` without the entries that name, at a check, the model key of each variable
    (`PassiveVCGen.varAtPrefix`): they say how to read a counterexample, not which check it
    is, and one check's obligations on different paths name different keys. -/
def MetaData.withoutVarsAt (md : Imperative.MetaData Expression) : Imperative.MetaData Expression :=
  md.filter fun e => match e.fld with
    | .label l => !l.startsWith Imperative.PassiveVCGen.varAtPrefix
    | _ => true

/-- `names`, the missing variables of a model, in the program's variables as `atCheck`
    gives the model: each variable whose incarnation at the check (`md`'s `varAtPrefix`
    entries) is among `names`, followed by the names that are no variable's incarnation at
    the check. Without such entries, `names` itself. A constant is never missing
    (`ModelReading.constants`), so `names` holds none. -/
def LExprModel.missingAtCheck (md : Imperative.MetaData Expression) (names : List String) :
    List String :=
  let pfx := Imperative.PassiveVCGen.varAtPrefix
  let at_ : List (String × String) := md.toList.filterMap fun e =>
    match e.fld, e.value with
    | .label l, .msg inc => (l.dropPrefix? pfx).map fun x => (x.toString, inc)
    | _, _ => none
  if at_.isEmpty then names else
  at_.filterMap (fun (x, inc) => if names.contains inc then some x else none) ++
    names.filter fun n => !at_.any (·.2 == n)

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
    counterexample), the variables the solver was asked for, and the program constants among
    them (`LExprModel.atCheck`), which are reported when they have a readable value and never
    count as missing. Kept on a result, so that a model
    a phase's validation refines after the back end returns is read the same way. -/
structure ModelReading where
  constructorNames : Std.HashSet String := {}
  definedNames : Std.HashSet String := {}
  requested : List String := []
  constants : Std.HashSet String := {}

/-- The reconstruction state carried by a `VCResult`, as a single field with three
    cases capturing the reconstruction lifecycle:

    * `pending` — the inputs the final lift still needs, or `none` when there is
      nothing to reconstruct.  When present, it is *all* of them together: the
      `(c) → (b)` valuation, its claimed verdict, the adjacent `(b) → (a)`
      extraction link, and the obligation the linked extraction pairs with that link, which
      the lift reads in place of the discharged obligation (discharged without some of its
      definitions, `obligationsOf`, `ProofObligation.withoutDefinitions`).  A cover obligation
      (no counterexample) and a path with no extraction link both carry `none`; the mixed states
      (a valuation without a link, or vice versa) are unrepresentable.
    * `reconstructed` — the level-`(a)` `BackLinkOutcome` the lift produced
      (`BackLinkOutcome.empty` when there was nothing to reconstruct).
    * `reconstructedCFG` — the outcome the lift produced at the bracketed CFG of a procedure
      with a CFG body, for a check that procedure holds (`VCResult.liftAcross?`).

    The back end emits `pending`; the lift turns it into `reconstructed` when the run lifts
    (`VerifyOptions.liftsCounterexamples`). Under `off`, and under `advisory` without SARIF
    output, a reported result keeps `pending`. -/
inductive Reconstruction where
  | pending
      (inputs : Option (RStore Expression ×
        Imperative.CEValidationVerdict String ×
        ObligationExtraction.ExtractBackLink × ProofObligation Expression))
  | reconstructed (outcome : BackLinkOutcome Expression Command)
  | reconstructedCFG (outcome : Imperative.CFGLift.BackLinkOutcome Expression Command)

/-- The fields of a result (`VCResult`) that a check of its obligation on the probed query
    determines (`VCResult.probeRequery`): its outcome, encoder state, models, reconstruction
    inputs, probe table and the steps its VC check leaves the lift's own stage. -/
structure ProbedCheck where
  outcome : Except VCError VCOutcome
  estate : EncoderState
  lexprModel : LExprModel
  modelMissing : List String
  checkModelMissing : List String × List String
  checkModels : Option LExprModel × Option LExprModel
  reconstruction : Reconstruction
  probeTable : ProbeTable
  liftStageWorkLeft : Nat

/-- A second check on a probed query (`VCResult.probeRequery`): given the pipeline context, the
    temporary directory to write its query under and its solver time limit in seconds, the
    fields of its result, or `none` when nothing is probed. -/
abbrev ProbeRequery := PipelineContext → System.FilePath → Nat → EIO Message (Option ProbedCheck)

/--
A collection of all information relevant to a verification condition's
analysis.
-/
structure VCResult where
  /-- The obligation the result answers: its label, metadata and goal are the obligation's. Its
      assumptions depend on the back end: the per-obligation back end stores the obligation its
      query was built from (without the definitions the goal does not read and the axioms pruning
      left out), the incremental back end the goal's full obligation. Under `.Aggressive` or
      `.Precise` axiom pruning a satisfiable answer stands, so the incremental back end's stored
      obligation can include an axiom the reported model violates: a statement relating the model
      to `obligation` holds only without pruning or under `.Directed`. -/
  obligation : Imperative.ProofObligation Expression
  outcome : Except VCError VCOutcome
  estate : EncoderState := EncoderState.init
  verbose : VerboseMode := .normal
  checkLevel : CheckLevel := .minimal
  checkMode : VerificationMode := .deductive
  /-- The steps of work left in the lift's own stage. The stage's runs share them in sequence:
      the VC check of the model starts from the stage's share, the lift from what the check
      leaves, and the checks of the lift's claim from what the lift leaves. -/
  liftStageWorkLeft : Nat := defaultLiftWorkBudget
  /-- The steps of work each stage of the lift starts from (`liftShare`), set by the verifier
      before it lifts a result with a gated model; `none` otherwise. -/
  liftStageShare : Option Nat := none
  /-- model with values converted from `SMT.Term` to Core `LExpr`, in the program's variables
      where the check names them (`LExprModel.atCheck`; under `--vcgen symexec`, only when a
      counterexample is shown).
      The contents must be consistent with the outcome, if the outcome was a failure. -/
  lexprModel : LExprModel := []
  /-- For a reported line that does not pass, the parts of its check whose results did not
      pass, the failing ones first. Message only: no verdict reads it. -/
  failedParts : List String := []
  /-- For a reported line that does not pass, each part of its check that did not pass, with that
      part's own outcome and counterexample, the failing ones first. Message only, like
      `failedParts`. -/
  failedPartResults : List (String × Except VCError VCOutcome × LExprModel) := []
  /-- For a reported line, the source ranges of its results that differ from the line's own: the
      call sites of an inlined check, which the line names by the callee's assertion. Message
      only, like `failedParts`. -/
  callSites : List Strata.FileRange := []
  /-- For a reported line, the checks its results are for, each once, in first-occurrence order:
      the line's own and those it stands for (an invariant's entry and maintenance checks, an
      inlined copy), so that a reader naming one of those checks finds the line it is
      reported on. Message only, like `failedParts`. -/
  memberIds : List (Imperative.AssertId Expression) := []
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
  /-- The optional per-field split (`heapLayoutApplied`) ran: a representation change
      whose failure-preservation theorem is open. `formatOutcome` marks passing
      verdicts for such runs. The default monolithic layout never sets this — its
      elaboration installs definitions rather than transforming them. -/
  outsideProvedFragment : Bool := false
  /-- The reconstruction state for this obligation (`Reconstruction`).  The
      `FlaggedLExprModel` carrier is internal to `(c) → (b)` and never appears here. -/
  reconstruction : Reconstruction := .pending none
  /-- The counterexample-lifting mode the result was reported under (`VerifyOptions.celMode`). -/
  celMode : CELMode := .off
  /-- Whether a `Fail` outcome of the lift confirms the counterexample
      (`liftConfirmsOf`): the replay runs the obligation's procedure body only and reads no
      fact, so it confirms only when the failing check's solver query contains no axiom or
      `distinct` fact (the facts declared before the obligation's declaration), or the model
      satisfies the whole extracted obligation, every fact included. A CFG lift
      (`VCResult.liftAcross?`) confirms only when the query contains no fact. Set by the lift;
      `false` until a lift confirms. -/
  liftConfirms : Bool := false
  /-- The VC check of the statement lift's extraction (`extractedFuel`): the fuel at which it
      finds the reconstruction inputs' valuation violating the extracted obligation, if any,
      and the steps it leaves. Set by the lift (`VCResult.liftCounterexample`) and read by its
      no-replay premise check (`VCResult.liftDemotion?`); `(none, 0)`, a check that ran out,
      until then. -/
  liftFuelCheck : Option Nat × Nat := (none, 0)
  /-- Why a `Fail` outcome of the lift is not reported as a confirmed counterexample, whatever
      confirms it (`VCResult.liftDemotion?`): set by the lift on every `Fail` outcome for which
      a premise of its soundness does not hold; `none` otherwise. Every stage that reports a
      failure or a genuine counterexample reads it (`reconstructionGate`,
      `VCResult.liftConfirmed`). -/
  liftDemotion : Option String := none
  /-- Why the lift of this result's own model confirms nothing (`liftReason`): set by the lift
      (`VCResult.liftCounterexample`, `VCResult.liftAcross?`) when its outcome claims no slice;
      `none` otherwise. -/
  liftUnconfirmed : Option CexLift.UnconfirmedReason := none
  /-- Whether, under `CELMode.advisory`, the front end's external phases reject the model of the
      check the lift gates (`VCResult.externallyRejected`), so that the SARIF counterexample
      status follows the reported verdict (`VCResult.liftConfirmed`). -/
  externalRejects : Bool := false
  /-- The values the gated check's model gives the applications probed for this result
      (`Core.Counterexample.ProbeEncode`), which the VC check and the lift evaluate those
      applications to (`extendProbes`, and `extendModelDivZero` first for an integer division
      by zero); empty when nothing was probed. -/
  probeTable : ProbeTable := []
  /-- Under `gating`, the check of this obligation once more, on its query with the
      applications the replay may not evaluate probed (`Core.Counterexample.ProbeEncode`): the
      fields of the result of that check (`ProbedCheck`), or `none` when nothing is probed.
      `verifyPipeline` runs it for a result with a gated model whose lift does not confirm a
      failure, in its own temporary directory (the second argument), since the back end's may
      be gone by then, and under its own time limit (the third), and reports the probed result
      only when its lift confirms one. -/
  probeRequery : Option ProbeRequery := none
  /-- The nanoseconds the check of this obligation took in an incremental session
      (`Core.IncrementalSolve.run`), which gives the second check of a goal the session walked
      the time that check left over (`probeLeftoverTimeout`); `none` for a result no session
      answered. -/
  sessionCheckNanos : Option Nat := none
  /-- The Lean export of this check (`exportObligation`), held back while the model search may
      still decide it: `verifyPipeline` runs it after the search, with the validity answer the
      result then reports when that one is decided (the argument), else with the first answer.
      `none` when no export is held back. -/
  leanExportLater : Option (Option LeanExport.Answer → IO Unit) := none

/-- The fields a check of the obligation determines, of `r` (`ProbedCheck`). -/
def VCResult.probedCheck (r : VCResult) : ProbedCheck :=
  { outcome := r.outcome, estate := r.estate, lexprModel := r.lexprModel,
    modelMissing := r.modelMissing, checkModelMissing := r.checkModelMissing,
    checkModels := r.checkModels, reconstruction := r.reconstruction,
    probeTable := r.probeTable, liftStageWorkLeft := r.liftStageWorkLeft }

/-- The property a reconstruction verdict gates: the satisfiability property for a cover, the
    validity property otherwise. -/
def gatedProperty (property : PropertyType) (o : VCOutcome) : SMT.Result :=
  if property == .cover then o.satisfiabilityProperty else o.validityProperty

/-- Whether the probed check `c` answered the gated check (`gatedProperty`) of an obligation of
    kind `property` with a model: `sat`, or `unknown` keeping the model of a `sat` that a later
    check of that model demoted. Such an answer is never `unsat`. -/
def ProbedCheck.gatedHasModel (c : ProbedCheck) (property : PropertyType) : Bool :=
  match c.outcome with
  | .ok o => (gatedProperty property o).model?.isSome
  | .error _ => false

/-- Whether `r` takes the answer of the probed check `c` (`VCResult.withProbedCheck`): both
    checks answered, `c` answered the gated check with a model (`ProbedCheck.gatedHasModel`), and
    `c` has a probe table. Neither of the last two conditions implies the other. The check builds
    a table only from a raw `sat` answer, which keeps its model even if a later check demotes
    it, but an `unknown` answer with a candidate model has no table. The table condition keeps
    candidate models out; the model condition is what makes the guarantee provable here, so
    neither can be dropped. -/
def VCResult.takesProbedCheck (r : VCResult) (c : ProbedCheck) : Bool :=
  r.outcome matches .ok _ && c.gatedHasModel r.obligation.property && !c.probeTable.isEmpty

/-- `r` with the answer of the check the reconstruction gates (the satisfiability check of a
    cover, the validity check otherwise) taken from the check `c`, with that check's model, and
    `c`'s reconstruction inputs, probe table and the steps its VC check leaves the lift's own
    stage; the other check's answer and model stay `r`'s. The probed check is used only when its
    gated answer carries a model, so under gating a reported outcome carries validity unsat only
    from the back end's own query. -/
def VCResult.withProbedCheck (r : VCResult) (c : ProbedCheck) : VCResult :=
  if !r.takesProbedCheck c then r else
  let isCover := r.obligation.property == .cover
  let outcome := match r.outcome, c.outcome with
    | .ok o, .ok o' =>
      .ok (if isCover then { o with satisfiabilityProperty := o'.satisfiabilityProperty }
        else { o with validityProperty := o'.validityProperty })
    -- Unreachable: `takesProbedCheck` requires both outcomes to be `.ok`.
    | o, _ => o
  let pick {α : Type} (orig probed : α × α) : α × α :=
    if isCover then (probed.1, orig.2) else (orig.1, probed.2)
  let checkModels := pick r.checkModels c.checkModels
  let checkModelMissing := pick r.checkModelMissing c.checkModelMissing
  let gatedModel := if isCover then checkModels.1 else checkModels.2
  let gatedMissing := if isCover then checkModelMissing.1 else checkModelMissing.2
  { r with outcome, estate := c.estate, lexprModel := gatedModel.getD c.lexprModel,
           modelMissing := gatedMissing, checkModelMissing, checkModels,
           reconstruction := c.reconstruction, probeTable := c.probeTable,
           liftStageWorkLeft := c.liftStageWorkLeft }

/-- The target a result's lift starts from: the assertion of its obligation. -/
@[expose] def VCResult.target (result : VCResult) : Target :=
  .assert { label := result.obligation.label, md := result.obligation.metadata }

/-- The obligation a result's lift reads: the extracted obligation its pending reconstruction
    inputs carry, and the result's own obligation when it carries none. -/
@[expose] def VCResult.liftObligation (result : VCResult) : ProofObligation Expression :=
  match result.reconstruction with
  | .pending (some (_, _, _, lob)) => lob
  | _ => result.obligation

/-- Whether the result's lift confirms its counterexample, gives no reason not to report it
    confirmed (`VCResult.liftConfirms`, `VCResult.liftDemotion`), no external phase demotes its
    gated check under `CELMode.advisory` (`VCResult.externalRejects`), and, under `CELMode.gating`,
    the result reports the failure: the property the lift gates (the satisfiability check of a
    cover, the validity check of any other property) is `sat`, which a stage after the lift
    (an external phase's model validation, `VCResult.applyGatingPhases`) may have demoted. -/
def VCResult.liftConfirmed (r : VCResult) : Bool :=
  r.liftConfirms && r.liftDemotion.isNone && !r.externalRejects &&
    (r.celMode != .gating || match r.outcome with
      | .ok o => (gatedProperty r.obligation.property o).isSat
      | .error _ => false)

/-- Whether the result reports its counterexample `genuine`
    (`VCResult.sourceCounterexampleProperties`): its lift ends in a `Fail` outcome
    (`BackLinkOutcome.isFail`) that it confirms (`VCResult.liftConfirmed`). A counterexample
    through a call to a front end's model of code Strata does not see is not confirmed: the
    external-call check (`externalCallsAbstractedPhase`) demotes its `sat`, which
    `VCResult.liftConfirmed` reads. -/
def VCResult.reportsGenuine (r : VCResult) : Bool :=
  match r.reconstruction with
  | .reconstructed o => o.isFail && r.liftConfirmed
  | .reconstructedCFG o => o.isFail && r.liftConfirmed
  | .pending _ => false

/-- Whether the result is a counterexample the reconstruction gate did not confirm, and its
    verdict reads the check the gate decides: under `CELMode.gating`, that check (the
    satisfiability check of a cover, the validity check of any other property) is `unknown`
    with a model. The gate makes a `sat` it does not confirm `unknown` with its model, and a
    model it confirms `sat`, so a solver `unknown` without a model is not such a result. A
    property other than a cover whose satisfiability check is `unsat` is not such a result
    either: its verdict is then a failure the satisfiability check shows, which the gate does
    not lift. The exception is a deductive mode at `CheckLevel.minimal`, whose verdict reads the
    validity check alone (`VCOutcome.label`). -/
def VCResult.counterexampleNotConfirmed (r : VCResult) : Bool :=
  let cover := r.obligation.property == .cover
  r.celMode == .gating && match r.outcome with
    | .ok o => (gatedProperty r.obligation.property o matches .unknown (some _)) &&
        (cover || !(o.satisfiabilityProperty matches .unsat) ||
          (r.checkLevel == .minimal && r.checkMode.isDeductive))
    | .error _ => false

/-- Why the result's counterexample is not confirmed (`VCResult.counterexampleNotConfirmed`):
    `counterexample not confirmed`, followed by the lift's reason (`VCResult.liftDemotion`) when
    it gives one. -/
def VCResult.notConfirmedText (r : VCResult) : String :=
  match r.liftDemotion with
  | some why => s!"counterexample not confirmed: {why}"
  | none => "counterexample not confirmed"

/-- The outcome `o` of the result `r` as its line, its diagnostic and its SARIF level read it.
    A cover whose validity is proven but whose satisfiability check is neither `sat` nor `unsat`
    is reported unknown: no path is shown to reach it, so it does not pass (`VCResult.passes`).
    Its validity check then reads `unknown` too. Every other outcome is `o`. -/
def VCResult.reportedOutcome (r : VCResult) (o : VCOutcome) : VCOutcome :=
  if r.obligation.property == .cover && o.isPass && !o.isSatisfiable &&
      !(o.satisfiabilityProperty matches .unsat) then
    { o with validityProperty := .unknown none }
  else o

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

/-- `": part, part"` for a line that names the parts of its check that did not pass, else `""`. -/
def VCResult.failedPartsSuffix (r : VCResult) : String :=
  if r.failedParts.isEmpty then "" else s!": {", ".intercalate r.failedParts}"

/-- Compact single-line outcome string: emoji + label
    (e.g. "✅ pass", "❌ fail"). Uses the property, check level,
    and check mode stored in the result. A counterexample the reconstruction gate did not
    confirm (`VCResult.counterexampleNotConfirmed`) is followed by why
    (`VCResult.notConfirmedText`), e.g. "❓ unknown (counterexample not confirmed)". The line shows
    the reported outcome (`VCResult.reportedOutcome`). An obligation
    a stopped run did not check (`VCResult.notChecked`) reads `❓ not checked: …` whatever its
    outcome. -/
def VCResult.formatOutcome (r : VCResult) : String :=
  let prop := r.obligation.property
  if let some why := r.notChecked then s!"❓ not checked: {why}" else
  match r.outcome with
  | .ok o =>
    let o := r.reportedOutcome o
    let suffix := o.pathSummary prop r.checkLevel r.checkMode
    let unconfirmed := if r.counterexampleNotConfirmed then s!" ({r.notConfirmedText})" else ""
    let scopeNote := if r.outsideProvedFragment && o.emoji prop r.checkLevel r.checkMode == "✅"
      then " (outside the proved fragment)" else ""
    s!"{o.emoji prop r.checkLevel r.checkMode} \
       {o.label prop r.checkLevel r.checkMode}{suffix}{r.failedPartsSuffix}{unconfirmed}{scopeNote}"
  | .error e => s!"🚨 {toString e}"

/-- The printed form of a result. A result not checked prints its `Result:` line with
    `formatOutcome`. -/
instance : ToFormat VCResult where
  format r :=
    let prop := r.obligation.property
    -- At `--verbose debug`, the condition checked, as the VC generator stated it.
    let condFmt :=
      if r.verbose >= .debug then f!"\nCondition: {r.obligation.obligation}" else f!""
    if r.notChecked.isSome then
      f!"Obligation: {r.obligation.label}\nProperty: {prop}{condFmt}\nResult: {r.formatOutcome}"
    else
    match r.outcome with
    | .error e =>
      f!"Obligation: {r.obligation.label}\nProperty: {prop}\nResult: 🚨 {toString e}"
    | .ok outcome =>
      let outcome := r.reportedOutcome outcome
      -- With models shown, a line whose parts did not pass lists each such part with its own
      -- outcome and counterexample, in place of the line's one model.
      let modelFmt :=
        if r.verbose >= .models && !r.failedPartResults.isEmpty then
          r.failedPartResults.foldl (init := f!"") fun acc (part, o, m) =>
            let oFmt := match o with
              | .ok o => f!"{o.emoji prop r.checkLevel r.checkMode} {o.label prop r.checkLevel r.checkMode}"
              | .error e => f!"🚨 {toString e}"
            let mFmt := if m.isEmpty then f!"" else f!"\n  Model:\n  {m}"
            acc ++ f!"\n  {part}: {oFmt}{mFmt}"
        else if r.verbose >= .models && !r.lexprModel.isEmpty then
          f!"\n{r.modelHeading}\n{r.lexprModel}"
        else f!""
      -- With models shown, the call sites of an inlined check follow.
      let modelFmt := if r.verbose >= .models && !r.callSites.isEmpty then
          modelFmt ++ f!"\n  Called at: {", ".intercalate (r.callSites.map (toString ∘ Std.format))}"
        else modelFmt
      f!"Obligation: {r.obligation.label}\nProperty: {prop}{condFmt}\nResult: \
        {outcome.emoji prop r.checkLevel r.checkMode} \
        {outcome.label prop r.checkLevel r.checkMode}{r.failedPartsSuffix}{modelFmt}"

/-- The closing line of a run whose goals all passed: the goal count and, when passing
    verdicts are outside the proved fragment (`outsideProvedFragment`, marked per verdict
    line by `formatOutcome`), how many are — so a reader of the last line alone can tell
    such passes from proved-fragment ones. -/
def passedSummaryLine (rs : Array VCResult) : String :=
  let outside := (rs.filter (·.outsideProvedFragment)).size
  if outside == 0 then s!"All {rs.size} goals passed."
  else s!"All {rs.size} goals passed ({outside} outside the proved fragment)."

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
    its outcome passes (`VCOutcome.coverPasses`): its satisfiability check is `sat`, so a cover
    whose validity alone is proven, or whose reaching counterexample the gate did not confirm,
    does not pass. In deductive mode a cover gets only the
    satisfiability check (`checksFor`), so a satisfied cover never has a proven validity. In
    bug-finding mode an assertion that can be true does not pass by this predicate, though its
    line, diagnostic and SARIF level read it as passing. In a bug-finding mode an unreachable
    assertion does not pass either: its line reads as failing (dead code, `bugFindingFailure`),
    and the summary agrees, though its validity is proven. This predicate is for reporting only:
    the deductive-verification verdicts read `isSuccess`, since a satisfied cover proves no
    property. -/
def VCResult.passes (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o =>
    if vr.obligation.property == .cover then o.coverPasses
    else o.isPass && (vr.checkMode.isDeductive || !o.unreachable)
  | .error _ => false

def VCResult.isUnreachable (vr : VCResult) : Bool :=
  match vr.outcome with
  | .ok o => o.unreachable
  | .error _ => false

/-- Whether a result stops a run under `stopOnFirstError`: it was checked (no
    `VCResult.notChecked` reason), and its reported outcome, the one after the VC check, does not
    pass (`VCResult.passes`). Every path decides the stop on that outcome, so the run stops at
    the first goal it reports as not passing: it goes on past a cover the VC check confirms (an
    `unknown` with a model it makes `sat`), and stops at a result that passed as answered and
    that the VC check demotes. The stop is decided on each path's result, before the paths of one
    check are merged, so an unreachable assertion does not stop a bug-finding run: it may be one
    dead path of a check another path reaches and passes. -/
def VCResult.stopsRun (vr : VCResult) : Bool :=
  vr.notChecked.isNone && !vr.passes &&
    !(vr.obligation.property != .cover && !vr.checkMode.isDeductive && vr.isUnreachable)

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

/-- The reason a check of the program reads not checked when the back end returned no result
    for it and the run did not stop (`VCResult.ofNoResult`). -/
def VCResult.noResultReason : String := "the verification back end returned no result"

/-- A check the back end returned no result for although the run did not stop: a gap of the back
    end, unlike an obligation a stopped run did not ask. -/
def VCResult.isMissingResult (vr : VCResult) : Bool :=
  vr.notChecked == some VCResult.noResultReason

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

/-- The time limit, in seconds, of the second check on a probed query (`VCResult.probeRequery`)
    under the solver time limit `t`: a fifth of `t`, at least 2 s and at most `t`, `t` being the
    default solver time limit when it is none (`0`), so the second check always has a limit. It
    is the least limit of every second check, which gets the time its obligation's first check
    left over when that is longer (`probeLeftoverTimeout`). A second check that
    runs out of time gives no probe table, so its result keeps the first check's outcome. -/
def probeSolverTimeout (t : Nat) : Nat :=
  let t := if t = 0 then VerifyOptions.default.solverTimeout else t
  min t (max 2 (t / 5))

/-- The time limit, in seconds, of the second check on a probed query (`VCResult.probeRequery`)
    of an obligation whose first check took `ns` nanoseconds under the solver time limit `t`: the
    whole seconds that check left of `t`, `t` being the default solver time limit when it is
    none (`0`), and at least the time limit `floor` the run gives every second check
    (`probeSolverTimeout`). -/
def probeLeftoverTimeout (t ns floor : Nat) : Nat :=
  let t := if t = 0 then VerifyOptions.default.solverTimeout else t
  max floor (t - (ns + 999999999) / 1000000000)

/-- The second check `q` of an obligation whose first check took `ns` nanoseconds under the
    solver time limit `t`, run under the time it is given or the time that first check left over,
    whichever is longer (`probeLeftoverTimeout`). -/
def ProbeRequery.afterCheck (q : ProbeRequery) (t ns : Nat) : ProbeRequery :=
  fun pctx dir floor => q pctx dir (probeLeftoverTimeout t ns floor)

/-- Whether the reported label of a result of `property` reads the property the reconstruction
    gates (`gatedProperty`). It does not for an assertion (a property that passes when
    unreachable) in a non-deductive check mode at the minimal check level, whose label reads the
    satisfiability check alone (`VCOutcome.label`). -/
def labelReadsGated (options : VerifyOptions) (property : PropertyType) : Bool :=
  !(options.checkLevel == .minimal && property.passWhenUnreachable &&
    !options.checkMode.isDeductive)

/-- The reason a lift reports when a replay runs out of its work budget (`liftWorkBudget`). -/
def replayOutOfWork [LiftWorkBudget] : String :=
  s!"the replay ran out of its work budget ({liftWorkBudget} steps)"

/-- The reason a check of a lift gives for not reporting its claim confirmed: its text, and
    whether the check ran out of its work budget. -/
structure LiftCheckReason where
  /-- The text of the reason. -/
  text : String
  /-- Whether the check ran out of its work budget (then `text` is `replayOutOfWork`). -/
  ranOut : Bool := false

/-- The reason of a check that ran out of its work budget (`liftWorkBudget`): `replayOutOfWork`.
-/
def LiftCheckReason.outOfWork [LiftWorkBudget] : LiftCheckReason :=
  { text := replayOutOfWork, ranOut := true }

/-- Merge two `VCResult`s from different paths to the same assertion.
    Outcomes are merged at the `VCOutcome` level (sat dominates), and the first result's
    obligation metadata is preserved.

    The *reported path* is the path whose gated check (`gatedProperty`) the merged result
    reports: a path whose gated check is sat, and when both are, under `CELMode.gating` (the
    first result's mode) the one whose lift confirms (`VCResult.reportsGenuine`), so that other
    modes report the path `off` reports; else a path whose gated check is unknown with a model;
    else the second. The first result is taken on a tie. The reconstruction, with the probe
    table it was computed with (`probeTable`), is the reported path's. When the reported path's
    gated check has a model, the merged gated check, its model (`lexprModel`) and its model
    components are the reported path's too, unless either path's gated check is a solver error,
    which the merged check keeps (`SMT.Result.merge`); otherwise the model is that of a result
    with a sat check. When the reported path's lift confirms nothing and does not run out of
    its work budget while the other path's lift does, the merged reason adds the other path's
    work budget (`VCResult.merge.withBudgetOf`), so a path that does not run out does not hide
    one that does. -/
def VCResult.merge (a b : VCResult) : VCResult :=
  -- Two lines can share a call site, so the merged list drops repeats. Their member ids cannot
  -- repeat: each check reaches exactly one line before the merge. These message fields combine
  -- whichever outcome the line keeps.
  let m := withBudgetOf (withBudgetOf (mergeOutcome a b) a) b
  { m with
    callSites := (a.callSites ++ b.callSites).eraseDups
    memberIds := a.memberIds ++ b.memberIds }
where
  /-- `m` with the work budget of `o`'s lift added to its reason, first (as in `budgetAnd`),
      when `m`'s lift confirms nothing and does not run out of it while `o`'s does. -/
  withBudgetOf (m o : VCResult) : VCResult :=
    match m.liftUnconfirmed, o.liftUnconfirmed.any (·.ranOut),
        o.liftStageShare.map fun n => @replayOutOfWork ⟨n⟩ with
    | some u, true, some t =>
      if u.ranOut then m else
      { m with
          liftUnconfirmed := some (u.above .outOfWork)
          liftDemotion := some (m.liftDemotion.elim t (s!"{t}, and {·}")) }
    | _, _, _ => m
  /-- The merged line before its call sites and member ids are combined. -/
  mergeOutcome (a b : VCResult) : VCResult :=
  match a.outcome, b.outcome with
  | .error _, _ => a  -- preserve errors
  | _, .error _ => b
  | .ok oa, .ok ob =>
    let cover := a.obligation.property == .cover
    let gA := gatedProperty a.obligation.property oa
    let gB := gatedProperty a.obligation.property ob
    let pickA :=
      if gA.isSat && gB.isSat then
        a.celMode != .gating || a.reportsGenuine || !b.reportsGenuine
      else gA.isSat || (!gB.isSat && gA matches .unknown (some _))
    let selected := if pickA then a else b
    let gS := if pickA then gA else gB
    let picked := gS.isSat || gS matches .unknown (some _)
    let merged := oa.merge ob
    -- A solver error on either path dominates the merged gated check (`SMT.Result.merge`).
    let mergedErr := gatedProperty a.obligation.property merged matches .err _
    let merged := if !picked || mergedErr then merged else if cover then
        { merged with satisfiabilityProperty := gS }
      else { merged with validityProperty := gS }
    -- A check keeps the `checkModelMissing` and `checkModels` components of the reported path
    -- when it is the gated check and the reported path has its model, and otherwise of the
    -- result whose model `oa.merge ob` keeps for it.
    let satSrc := if picked && cover then selected
      else if oa.satisfiabilityProperty.isSat then a else b
    let valSrc := if picked && !cover then selected
      else if oa.validityProperty.isSat then a else b
    let src := if picked then selected
      else if oa.satisfiabilityProperty.isSat || oa.validityProperty.isSat then a else b
    { a with outcome := .ok merged, lexprModel := src.lexprModel,
             modelMissing := src.modelMissing,
             checkModelMissing := (satSrc.checkModelMissing.1, valSrc.checkModelMissing.2),
             checkModels := (satSrc.checkModels.1, valSrc.checkModels.2),
             reconstruction := selected.reconstruction
             liftConfirms := selected.liftConfirms,
             liftDemotion := selected.liftDemotion,
             liftUnconfirmed := selected.liftUnconfirmed,
             externalRejects := selected.externalRejects,
             -- The line keeps the reason a piece was not checked when that is why it is
             -- undecided: every other piece passed. A piece with no result is undecided, so a
             -- line that includes one never passes.
             notChecked :=
               let explained (r : VCResult) (o : VCOutcome) :=
                 r.notChecked.isSome || o.validityProperty == .unsat
               -- A cover a checked path already satisfies is decided.
               let decided := a.obligation.property == .cover && merged.isSatisfiable
               if explained a oa && explained b ob && !decided then a.notChecked <|> b.notChecked
               else none
             probeTable := selected.probeTable }

/-- **The assertions of `p` as written, each by its label and metadata**, the ones a reported
    line can stand for (`reportedCheck`): the declared lemmas, then the assertions and loop
    invariants of each procedure's structured body (`Statements.collectAssertIds`), in program
    order. A CFG body gives none. -/
@[expose] def writtenCheckIds (p : Program) : List (String × Imperative.MetaData Expression) :=
  p.decls.flatMap fun
    | .lemma l md => [(l.name, md)]
    | .proc q _ => match q.body with
      | .structured ss _ => (Statements.collectAssertIds ss).map fun a => (a.label, a.md)
      | .cfg _ _ | .abstract => []
    | _ => []

/-- **The assertion of the input program a result is for**: the obligation's assertion traced
    back through the phases' `origin`s, last phase first (`.ok`), or, when a phase generated it,
    the check it is reported under (`.error`). -/
@[expose] def originalAssert (phases : List AbstractedPhase) (a : Imperative.AssertId Expression) :
    Except (Imperative.AssertId Expression) (Imperative.AssertId Expression) :=
  phases.foldr (init := .ok a) fun p acc =>
    match acc, p.origin with
    | .error c, _ => .error c
    | .ok b, none => .ok b
    | .ok b, some o =>
      match o b with
      | .same => .ok b
      | .of c => .ok c
      | .generated c => .error c

/-- `a` and each id that `originalAssert phases a` passes through on its way back to the check
    it comes from. A phase may map a check of its input to another check: Core's inlining maps any
    check carrying the inlining mark to the callee's check, a front end's inlined copy included,
    so the copy is only on the way to the check `originalAssert` returns. -/
def tracedIds (phases : List AbstractedPhase) (a : Imperative.AssertId Expression) :
    List (Imperative.AssertId Expression) :=
  (phases.foldr (init := ([a], some a)) fun p (acc, cur) =>
    match cur, p.origin with
    | none, _ => (acc, none)
    | some b, none => (acc, some b)
    | some b, some o =>
      match o b with
      | .same => (acc, some b)
      | .of c => (c :: acc, some c)
      | .generated _ => (acc, none)).1

/-- The assertion a result is for: its obligation's label and metadata, without the entries
    that name model keys (`MetaData.withoutVarsAt`), which differ between one check's paths. -/
@[expose] def VCResult.assertId (r : VCResult) : Imperative.AssertId Expression :=
  ⟨r.obligation.label, MetaData.withoutVarsAt r.obligation.metadata⟩

/-- An id without the metadata entries that name model keys, as a result's id has it
    (`VCResult.assertId`, `MetaData.withoutVarsAt`). -/
@[expose] def idWithoutVarsAt (a : Imperative.AssertId Expression) :
    Imperative.AssertId Expression :=
  ⟨a.label, MetaData.withoutVarsAt a.md⟩

/-- **What a reported line stands for**, by label and metadata:
    - `written a`: the assertion `a` of the input program, the only one there with that label and
      metadata. Every result traced back to it shares its line.
    - `generated a`: a check a phase generated (`AssertOrigin.generated`), under the label and
      metadata `a` the phase gives it, whatever its source range. Its results share a line only
      with results the phases generated under `a`, never with a check of the input. Two checks a
      phase generates under one `a` would share a line, which passes only if both do; the shipped
      maps give distinct checks distinct labels (a loop's number and an invariant's index, a call
      site's fresh label).
    - `own a`: a check with a source range, or marked as the only one with its label and metadata
      (`isOnlyCheck`), whose traced-back origin is not an assertion of the input or names several
      of its checks. Its results share a line with the other such results at that label and
      metadata, never with an assertion of the input.
    - `apart a i`: any other check, so its label and metadata need not name one check. The
      `i`-th result has a line of its own. -/
inductive ReportedCheck where
  | written (a : Imperative.AssertId Expression)
  | generated (a : Imperative.AssertId Expression)
  | own (a : Imperative.AssertId Expression)
  | apart (a : Imperative.AssertId Expression) (i : Nat)
  deriving DecidableEq

/-- Whether `md` carries a source range. -/
@[expose] def hasSourceRange (md : Imperative.MetaData Expression) : Bool :=
  match Imperative.getFileRange md with
  | some fr => !fr.range.isNone
  | none => false

/-- The line the `i`-th result `r` is reported on, given, for a result's id, the assertion of
    the input program it names (`written`, which `writtenMatch` defines).
    A result a map calls generated but that is, by its own label and metadata, an assertion of
    the input is reported on that assertion's line. -/
@[expose] def reportedCheckWith (phases : List AbstractedPhase)
    (written : Imperative.AssertId Expression → Option (Imperative.AssertId Expression))
    (isWritten writtenTwice : Imperative.AssertId Expression → Bool)
    (p : VCResult × Nat) : ReportedCheck :=
  let a : Imperative.AssertId Expression := p.1.assertId
  -- Here no written check matches the result alone. A check whose id is itself written (one
  -- written twice, or sharing its check with a marked twin) keeps one line for all its results
  -- (`own`), even without a source range, so a pass on one path never prints apart from a
  -- failure on another. A cover written twice (`writtenTwice`) does not: merging covers passes
  -- when any member is satisfied, so one copy could hide the other's failure. Each of its results
  -- keeps a line of its own (`apart`), which can only report a failure too many. A cover written
  -- once has only its own paths on its line, where passing when any path is satisfied is right.
  let notWritten (c : Imperative.AssertId Expression) : ReportedCheck :=
    if writtenTwice c && p.1.obligation.property == .cover then .apart c p.2
    else if hasSourceRange c.md || isOnlyCheck c.md || isWritten c then .own c
    else .apart c p.2
  match originalAssert phases a with
  | .ok b =>
    -- A copy of a cover under another label (an inlined copy, traced back to the callee's cover)
    -- keeps a line of its own, as a cover written twice does: merging covers passes when any
    -- member is satisfied, so the callee's own result could hide a copy failing at its call site.
    if p.1.obligation.property == .cover && b.label != a.label then
      match written a with
      | some w => .written w
      | none => notWritten a
    else match written b with
    | some w => .written w
    | none => notWritten b
  | .error c => match written a with
    | some w => .written w
    | none => .generated c

/-- **The written check an id names**: the one id of `ids` that names the same check
    (`AssertId.sameCheck`: its message-only metadata erased), and `none` when no id or more than
    one does. Two written ids with the same erasure (one carrying `MetaData.onlyCheck`, one not)
    are told apart by no result, so neither names a result's line: each such result keeps a line
    of its own, and no pass of one is filed on the other. -/
@[expose] def writtenMatch (ids : List (Imperative.AssertId Expression))
    (x : Imperative.AssertId Expression) : Option (Imperative.AssertId Expression) :=
  ObligationIds.uniqueUpTo (·.eraseMessageOnly) ids x

/-- Whether another id of `ids` names the same check as `a` (`writtenMatch` is then `none`). -/
@[expose] def sharesCheck (ids : List (Imperative.AssertId Expression))
    (a : Imperative.AssertId Expression) : Bool :=
  1 < (ids.filter (·.eraseMessageOnly == a.eraseMessageOnly)).length

/-- A result under the id `a`, of kind `property`, with `outcome`, for a check the back end gave
    no result of its own. -/
@[expose] def resultFor (a : Imperative.AssertId Expression) (property : Imperative.PropertyType)
    (outcome : VCOutcome) : VCResult :=
  { obligation := { label := a.label, property, assumptions := [],
                    obligation := .true (ExprSourceLoc.synthesized "verifier"), metadata := a.md }
    outcome := .ok outcome }

/-- An unknown result under the id `a`, of kind `property`: its line merges it with any other
    result of the same check, so such a line is never a pass. -/
@[expose] def unknownResultFor (a : Imperative.AssertId Expression)
    (property : Imperative.PropertyType := .assert) : VCResult :=
  resultFor a property { satisfiabilityProperty := .unknown none, validityProperty := .unknown none }

/-- The result of a check of the program the back end returned none for, under the id `a`, of
    kind `property`: not checked (`VCResult.ofNotChecked`), so neither a pass nor a failure. When
    the run stopped under `stopOnFirstError` after the goal `stoppedAt` (`some`), the reason is
    that stop; otherwise the reason is that the back end gave it no result
    (`VCResult.noResultReason`). -/
@[expose] def VCResult.ofNoResult (a : Imperative.AssertId Expression)
    (property : Imperative.PropertyType) (options : VerifyOptions) (stoppedAt : Option String) :
    VCResult :=
  let r := VCResult.ofNotChecked (unknownResultFor a property).obligation options stoppedAt
  if options.stopOnFirstError && stoppedAt.isSome then r
  else { r with notChecked := some VCResult.noResultReason }

/-- The result of a check no execution reaches (`afterExitCheckIds`), of kind `property`, the
    way symbolic evaluation reports a dead branch: each check the run asks for
    (`satisfiabilityCheck`, `validityCheck`, from `checksFor`) is unsatisfiable, and one it does
    not ask for is unknown. So an assertion passes, and reads unreachable only when the run also
    checks satisfiability; a cover fails. Deductive mode only: bug-finding mode reports no line
    for such a check. -/
@[expose] def unreachableResultFor (a : Imperative.AssertId Expression)
    (property : Imperative.PropertyType) (satisfiabilityCheck validityCheck : Bool) : VCResult :=
  resultFor a property
    { satisfiabilityProperty := if satisfiabilityCheck then .unsat else .unknown none
      validityProperty := if validityCheck then .unsat else .unknown none }

/-- **The result of an assertion a phase removed** (`AbstractedPhase.dropped`), under its id:
    proved. A phase's preservation theorem, where it has one, states that the input's assertions
    hold whenever the output's do, at every id, so it covers the assertions the phase removes; for
    a phase without one, the removal is trusted as its kept assertions are. No phase removes
    assertions this way yet. Its reachability is not checked. -/
@[expose] def droppedResult (a : Imperative.AssertId Expression) : VCResult :=
  resultFor a .assert { satisfiabilityProperty := .unknown none, validityProperty := .unsat }

/-- `reportedCheckWith` matching results to the written ids `ids` (`writtenMatch`). -/
@[expose] def reportedCheck (phases : List AbstractedPhase) (ids : List (Imperative.AssertId Expression))
    (p : VCResult × Nat) : ReportedCheck :=
  reportedCheckWith phases (writtenMatch ids) (ids.contains ·) (1 < ids.count ·) p

/-- The assertion a line names. -/
@[expose] def ReportedCheck.assertId : ReportedCheck → Imperative.AssertId Expression
  | .written a | .generated a | .own a | .apart a _ => a

/-- A line hashed by the id it names (`ReportedCheck.assertId`). -/
instance : Hashable ReportedCheck := ⟨fun k => hash k.assertId⟩

/-- Whether a line stands for a check of the input program or one a phase generated, as
    opposed to one no origin map accounts for (`own`, `apart`). -/
@[expose] def ReportedCheck.isAttributed : ReportedCheck → Bool
  | .written _ | .generated _ => Bool.true
  | .own _ | .apart _ _ => Bool.false

/-- **The checks a coverage check asks a result of**: the input program's lemmas and its
    procedures' checks (`programCheckIds`: asserts and covers at every depth, CFG blocks
    included, and non-free postconditions), by label and metadata. Loop invariants are not
    listed: their checks are generated (`InsertLoopInvariantAsserts`' origin map). -/
@[expose] def reportedCheckIds (p : Program) : List (Imperative.AssertId Expression) :=
  p.decls.filterMap (fun
    | .lemma l md => some ⟨l.name, md⟩
    | _ => none) ++ programCheckIds p

/-- **Every check of the program has a result, and every result is accounted for**, on the
    results before they are grouped: each id of `ids` has a result reported on its line
    (`reportedCheck` gives `written a`), and every result traces back to a check of the input
    or to one a phase generated (`ReportedCheck.isAttributed`).
    When two ids of `ids` name the same check (`sharesCheck`), `repeatsCovered` applies: an id
    the program writes twice exactly cannot be told apart from its copy, so it asks none of its
    results; an id written once but sharing its check with another (one carrying
    `MetaData.onlyCheck`) needs a result under its own id, on a line of its own. Every result is
    still reported, and a line merges only results of one id, so a pass of one never hides a
    failure of the other. -/
@[expose] def VCResults.coversOrigins (phases : List AbstractedPhase)
    (ids : List (Imperative.AssertId Expression)) (rs : VCResults) : Bool :=
  let keys := rs.toList.zipIdx.map (reportedCheck phases ids)
  if (ids.map (·.eraseMessageOnly)).Nodup then
    ids.all (fun a => keys.contains (.written a)) && keys.all (·.isAttributed)
  else repeatsCovered ids keys
where
  /-- Coverage when two ids of `ids` name the same check. -/
  repeatsCovered (ids : List (Imperative.AssertId Expression)) (keys : List ReportedCheck) :
      Bool :=
    ids.all (fun a => 1 < ids.count a || keys.contains (.written a) ||
        (sharesCheck ids a && keys.any (·.assertId == a))) &&
      keys.all (fun k => k.isAttributed || sharesCheck ids k.assertId)

/-- The written ids `ids`, indexed once for lookups in hash maps keyed by the ids themselves:
    `byCheck` maps the image of each id under `key` (by default the id with its message-only
    metadata erased) to how many ids of `ids` have that image and the first of them, and
    `byExact` maps each id to how many times `ids` lists it. The lookups agree with
    `ObligationIds.uniqueUpTo key`, and for the default key with `writtenMatch` and
    `sharesCheck`, and with `List.contains` and `List.count`, on `ids`. -/
structure WrittenIndex where
  key : Imperative.AssertId Expression → Imperative.AssertId Expression
  byCheck : Std.HashMap (Imperative.AssertId Expression) (Nat × Imperative.AssertId Expression)
  byExact : Std.HashMap (Imperative.AssertId Expression) Nat

/-- The index of `ids` under `key` (`WrittenIndex`). -/
def WrittenIndex.of (ids : List (Imperative.AssertId Expression))
    (key : Imperative.AssertId Expression → Imperative.AssertId Expression :=
      (·.eraseMessageOnly)) : WrittenIndex where
  key
  byCheck := ids.foldl (init := {}) fun m a =>
    let e := key a
    m.insert e (match m.get? e with | some (n, w) => (n + 1, w) | none => (1, a))
  byExact := ids.foldl (fun m a => m.insert a (m.getD a 0 + 1)) {}

/-- `ObligationIds.uniqueUpTo ix.key ids` (`writtenMatch ids` for the default key), by one
    lookup. -/
def WrittenIndex.written (ix : WrittenIndex) (x : Imperative.AssertId Expression) :
    Option (Imperative.AssertId Expression) :=
  match ix.byCheck.get? (ix.key x) with
  | some (1, w) => some w
  | _ => none

/-- How many times `ids` lists `a` (`List.count`). -/
def WrittenIndex.count (ix : WrittenIndex) (a : Imperative.AssertId Expression) : Nat :=
  ix.byExact.getD a 0

/-- `sharesCheck ids a`, by one lookup. -/
def WrittenIndex.sharesCheck (ix : WrittenIndex) (a : Imperative.AssertId Expression) : Bool :=
  1 < ((ix.byCheck.get? (ix.key a)).map (·.1)).getD 0

/-- `reportedCheck phases ids`, with the lookups of the index of `ids`. -/
def WrittenIndex.reportedCheck (ix : WrittenIndex) (phases : List AbstractedPhase)
    (p : VCResult × Nat) : ReportedCheck :=
  reportedCheckWith phases ix.written (ix.byExact.contains ·) (1 < ix.count ·) p

/-- **The checks of the program with no result traced back to them**: each id `ids` names once
    (an id written twice exactly is not checked, `coversOrigins`) with no result on its line, or,
    for an id that shares its check with another (`sharesCheck`), none under its own id. The ids
    and the results' lines are looked up in hash sets, so this is linear in the program's checks
    and the results. -/
@[expose] def VCResults.missingChecks (phases : List AbstractedPhase)
    (ids : List (Imperative.AssertId Expression)) (rs : VCResults) :
    List (Imperative.AssertId Expression) :=
  let ix := WrittenIndex.of ids
  let keys := rs.toList.zipIdx.map (ix.reportedCheck phases)
  let onLines : Std.HashSet (Imperative.AssertId Expression) :=
    keys.foldl (init := {}) fun s k => match k with
      | .written a => s.insert a
      | _ => s
  let underOwnId : Std.HashSet (Imperative.AssertId Expression) :=
    keys.foldl (init := {}) fun s k => s.insert k.assertId
  ids.filter fun a => ix.count a ≤ 1 && !onLines.contains a &&
    !(ix.sharesCheck a && underOwnId.contains a)

/-- What `coversOrigins` finds missing, for its failure message: the checks of the program with
    no result traced back to them, and the results no check of the input or of a phase accounts
    for, each by label. -/
def VCResults.originGaps (phases : List AbstractedPhase)
    (ids : List (Imperative.AssertId Expression)) (rs : VCResults) : List String :=
  let keys := rs.toList.zipIdx.map (reportedCheck phases ids)
  let copies (a : Imperative.AssertId Expression) := ids.count a
  (VCResults.missingChecks phases ids rs).map (s!"no result for {·.label}") ++
    (keys.filter (fun k => !k.isAttributed && copies k.assertId ≤ 1 && !sharesCheck ids k.assertId)).map
      (s!"unattributed result {·.assertId.label}")

/-- Whether the phases filter procedures: one is named as `filterProceduresPipelinePhase`'s
    (`filterProcedures`), the phase `Core.verify` adds for `proceduresToVerify` when it builds its
    own pipeline. -/
@[expose] def filtersProcedures (phases : List AbstractedPhase) : Bool :=
  phases.any (·.name == "filterProcedures")

/-- The parts (`AbstractedPhase.partOf`) of the members of a line that did not pass
    (`VCResult.passes`), the failing ones first, each once. -/
def failedPartsOf (phases : List AbstractedPhase) (members : List VCResult) : List String :=
  let part (r : VCResult) := phases.findSome? (·.partOf r.obligation.label)
  let notPassing := members.filter (!·.passes)
  ((notPassing.filter (·.isFailure)).filterMap part ++
    (notPassing.filter (!·.isFailure)).filterMap part).eraseDups

/-- The parts of the members of a line that did not pass (`VCResult.passes`), each with its own
    outcome and model, the failing ones first. -/
def failedPartResultsOf (phases : List AbstractedPhase) (members : List VCResult) :
    List (String × Except VCError VCOutcome × LExprModel) :=
  let part (r : VCResult) := phases.findSome? (·.partOf r.obligation.label)
  let notPassing := members.filter (!·.passes)
  ((notPassing.filter (·.isFailure)) ++ (notPassing.filter (!·.isFailure))).filterMap fun r =>
    (part r).map fun p => (p, r.outcome, r.lexprModel)

/-- `v`, the merge of the results `members` of distinct checks reported on one line, keeping in
    bug-finding mode a member that does not succeed. In deductive mode the merge already fails
    when a member fails (validity `sat` dominates). In bug-finding mode it succeeds when some
    member is satisfiable (`bugFindingSuccess`), so a member that is always false
    (`bugFindingFailure`), or one that is inconclusive, would be hidden by a satisfiable one: the
    line then reports that member's outcome and model instead, the first definite failure's, else
    the first other member's that does not succeed. -/
def VCResult.keepBugFindingFailure (v : VCResult) (members : List VCResult) : VCResult :=
  if v.checkMode matches .deductive | .deductiveAssumingSatisfiablePaths then v
  else if v.isBugFindingFailure then v
  else
    let kept := (members.find? (·.isBugFindingFailure)).orElse fun _ =>
      if v.isBugFindingSuccess then members.find? (!·.isBugFindingSuccess) else none
    match kept with
    | some m => { v with outcome := m.outcome, lexprModel := m.lexprModel,
                         modelMissing := m.modelMissing, checkModelMissing := m.checkModelMissing,
                         checkModels := m.checkModels, reconstruction := m.reconstruction }
    | none => v

/-- The results with the same displayed message (property summary, else label), the same kind
    (assert or cover) and the same place in the source (range and related ranges) merged into
    one, in first-occurrence order (`VCResult.merge`, which passes only if each does, and
    `keepBugFindingFailure`, so that in bug-finding mode a definite failure of one is kept). A
    front end's translation can emit one source check as several Core assertions, each with a
    label of its own, at the same place. That step runs before Core's pipeline, so no phase's
    origin map ties those assertions together, and the verifier reports each on its own line
    (`VCResults.groupByOrigin`); this reports them once, as their one diagnostic. Results with
    different messages, kinds or places stay apart, so a failing check never joins another's
    passing diagnostic, and a cover never joins an assertion; so do results with no source
    range. The results are indexed by message, kind and place in a hash map, so this is linear in
    the results. -/
def VCResults.mergeSameDisplay (rs : VCResults) : VCResults :=
  let key (r : VCResult) := (r.obligation.metadata.getPropertySummary.getD r.obligation.label,
    r.obligation.property == .cover)
  -- Where a result is in the source: its range and the related ranges inlining adds. Other
  -- metadata (the mark of a generated check, a property type) does not name another check.
  let place (r : VCResult) : Option Strata.FileRange × Array Strata.FileRange :=
    (Imperative.getFileRange r.obligation.metadata,
      Imperative.getRelatedFileRanges r.obligation.metadata)
  let (_, groups) := rs.foldl (init := (({} : Std.HashMap
        ((String × Bool) × (Option Strata.FileRange × Array Strata.FileRange)) Nat),
        (#[] : Array (Array VCResult))))
    fun (index, groups) r =>
      -- A result with no source range names no place in the source, so two of them are not
      -- known to be one source check: each keeps a line of its own.
      if !hasSourceRange r.obligation.metadata then (index, groups.push #[r]) else
      let k := (key r, place r)
      match index.get? k with
      | some i => (index, groups.modify i (·.push r))
      | none => (index.insert k groups.size, groups.push #[r])
  groups.filterMap fun ms => match ms.toList with
    | [] => none
    | r :: more => some ((more.foldl VCResult.merge r).keepBugFindingFailure (r :: more))

/-- The source ranges of the members of a line that differ from the line's own range (`md`'s),
    each once, in first-occurrence order: where an inlined copy of the line's check was called. -/
def callSitesOf (md : Imperative.MetaData Expression) (members : List VCResult) :
    List Strata.FileRange :=
  let own := Imperative.getFileRange md
  (members.filterMap fun r => Imperative.getFileRange r.obligation.metadata).eraseDups.filter
    (some · != own)

/-- **Results grouped by the line they are reported on** (`reportedCheck`), in first-occurrence
    order: each line is its members merged (`VCResult.merge`, which passes only if every member
    does), named by the line's assertion. -/
@[expose] def VCResults.groupByOrigin (phases : List AbstractedPhase)
    (ids : List (Imperative.AssertId Expression)) (rs : VCResults) : VCResults :=
  -- The ids are counted once (`WrittenIndex`) and the results are grouped in one pass. Both are
  -- keyed by the ids and lines themselves, so two different ones never share an entry.
  let ix := WrittenIndex.of ids
  let (_, groups) := rs.toList.zipIdx.foldl
    (init := ((({} : Std.HashMap ReportedCheck Nat)), (#[] : Array (ReportedCheck × Array VCResult))))
    fun (index, groups) p =>
      let k := ix.reportedCheck phases p
      match index.get? k with
      | some i => (index, groups.modify i fun (k, ms) => (k, ms.push p.1))
      | none => (index.insert k groups.size, groups.push (k, #[p.1]))
  (groups.toList.filterMap fun (k, ms) =>
    match ms.toList with
    | [] => none
    | r :: more =>
      -- Members reported under another id than the line's (an invariant's parts, inlined
      -- copies), and the members of an id the program writes more than once (two assertions with
      -- the same label and metadata), are distinct checks, so a definite failure of one is kept
      -- in bug-finding mode. The paths of one check written once are merged together. Symbolic
      -- execution marks each of its paths as the only check (`AssertId.sameCheck`): such a path
      -- is kept as a member when some execution reaches it, so a definite failure on it is kept,
      -- and merged when none does, since a path no execution takes is no finding about a check
      -- another path reaches.
      let distinct := (r :: more).filter fun m =>
        !m.assertId.sameCheck k.assertId || (m.assertId != k.assertId && !m.isUnreachable) ||
          1 < ix.count k.assertId
      let v := (more.foldl VCResult.merge r).keepBugFindingFailure distinct
      some { v with
        obligation := { v.obligation with label := k.assertId.label, metadata := k.assertId.md }
        -- Only a member reported under another id than its own is a part of the line's check:
        -- an assertion reported on its own line is not named as a part of it.
        failedParts := if v.passes then [] else
          failedPartsOf phases ((r :: more).filter (·.assertId != k.assertId))
        failedPartResults := if v.passes then [] else
          failedPartResultsOf phases ((r :: more).filter (·.assertId != k.assertId))
        callSites := callSitesOf k.assertId.md (r :: more)
        memberIds := ((r :: more).map (·.assertId)).eraseDups }).toArray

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
    each check's own model (`VCResult.checkModelMissing`), each check's own model
    (`VCResult.checkModels`), and the program constants among the variables asked for, which
    `LExprModel.atCheck` keeps as they are. -/
structure ModelReport where
  missing : List String := []
  checkMissing : List String × List String := ([], [])
  checkModels : LExprModel × LExprModel := ([], [])
  constants : Std.HashSet String := {}

/-- The counterexample `model` and the two checks' own models `checkModels` (satisfiability
    first), keeping in every model only the variables `keep` accepts: the kept `model` and its
    `ModelReport`, whose lists of missing variables name, in `requested` order, the names in
    `requested` the kept model has no value for, and are empty for an empty model. -/
def ModelReport.of (requested : List String) (keep : String → Bool) (model : LExprModel)
    (checkModels : LExprModel × LExprModel) : LExprModel × ModelReport :=
  let kept (m : LExprModel) : LExprModel := m.filter fun (name, _) => keep name.name
  let missingOf (m : LExprModel) : List String := if m.isEmpty then [] else
    requested.filter fun v => !m.any (·.1.name == v)
  let model := kept model
  let checkModels := (kept checkModels.1, kept checkModels.2)
  (model, { missing := missingOf model,
            checkMissing := (missingOf checkModels.1, missingOf checkModels.2), checkModels })

/-- The counterexample of the check results `satResult` and `validityResult`, reading datatype
    values by `constructorNames` and keeping in every model only the variables `keep` accepts: the
    model reported (`modelOfResultsWith`) and its `ModelReport` (`ModelReport.of`, with each
    check's own model). -/
def reportModelsWith (constructorNames : Std.HashSet String)
    (satResult validityResult : SMT.Result)
    (requested : List String) (keep : String → Bool) : LExprModel × ModelReport :=
  ModelReport.of requested keep (modelOfResultsWith constructorNames satResult validityResult)
    (modelOfResultsWith constructorNames satResult .unsat,
      modelOfResultsWith constructorNames .unsat validityResult)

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
      o.validityProperty
      (reading.requested.filter fun v => isReported v && !reading.constants.contains v)
      isReported
    let atCheck m := LExprModel.atCheck r.obligation.metadata m
    let missingAt := LExprModel.missingAtCheck r.obligation.metadata
    { r with lexprModel := atCheck model, modelMissing := missingAt report.missing,
             checkModelMissing :=
               (missingAt report.checkMissing.1, missingAt report.checkMissing.2),
             checkModels :=
               (some (atCheck report.checkModels.1), some (atCheck report.checkModels.2)),
             modelReading := some reading }

/-- `r` with its obligation set to `ob`, assumptions included. A back end that obtains a result
    away from its obligation (a parallel job, a goal sent alone or retried) stores it this way, so
    the result records the obligation it answers, as on the sequential path. -/
@[expose] def VCResult.withObligation (r : VCResult)
    (ob : Imperative.ProofObligation Expression) : VCResult :=
  { r with obligation := ob }

/-- Whether the run asks both solver checks of every obligation, whatever its property and
    metadata: under `--check-level full`, or in `bugFindingAssumingCompleteSpec` mode. -/
private def runAsksBothChecks (options : VerifyOptions) : Bool :=
  options.checkLevel == .full || options.checkMode == .bugFindingAssumingCompleteSpec

/-- Which of the two solver checks an obligation needs, shared by every back end so they agree on
    what a verdict means. It is asked per obligation: an obligation
    annotated for a full check always gets both, and in deductive mode a property that passes when
    unreachable is checked only for validity while one that does not is checked only for
    satisfiability. -/
def checksFor (property : Imperative.PropertyType)
    (md : Imperative.MetaData Expression) (options : VerifyOptions) : Bool × Bool :=
  if Imperative.MetaData.hasFullCheck md || runAsksBothChecks options then (true, true)
  else
    match options.checkMode with
    | .deductive | .deductiveAssumingSatisfiablePaths =>
      if property.passWhenUnreachable then (false, true) else (true, false)
    | .bugFinding => (true, false)
    -- Asks both checks through `runAsksBothChecks`; listed so that every mode is matched.
    | .bugFindingAssumingCompleteSpec => (true, true)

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
      | .assumption label e _ => if !axiomSet.contains label then acc := acc.push e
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

/-- Wire a phase to the direct link of its target (`directTargetBackLink`), the wiring of a
    phase with no back-link of its own: the top of the phase's input unit is rebuilt from the
    store and oracle of the incoming chain's head and the target is decided there by replay; it
    is claimed when the replay reaches it, and kept as an unconfirmed slice otherwise. -/
def withDirectCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun _ _ => .linked fun t _ π => directTargetBackLink π phase.phase.name t }

/-- Wire a phase to the replay-free back-link of its simulation certificate
    (`exactBackLink`, `BackLinkExact`; validity `exactBackLink_preserves`), guarded to
    lift nothing at an empty unit (`BackLink.guardEmptyUnit`: the phase's input has no
    unit for the obligation, e.g. a procedure the phase synthesized), and falling back to
    the direct link where the certificate translates nothing of the chain
    (`BackLink.orElseIfEmpty`).  A loop-VC or point-check target is carried by the same
    certificate's translation, its claim checked by the target's walk; a declaration check
    by the direct link on its derived unit (`exactTargetBackLink`).  `upstream` is the
    phase's target rewrite, read off its input and output programs and applied at the name
    of the obligation's procedure passed up from downstream.  The runtime lifts with
    one procedure table `π` for every level, so each certificate is instantiated between
    `π` and itself. -/
def exactCexLink (phase : PipelinePhase) (name : String)
    {T : List (Stmt Expression Command) → Option (List (Stmt Expression Command))}
    (cert : (π : String → Option Procedure) → ExactCert T (genuineFeasible π) (genuineFeasible π))
    (upstream : Program → Program → Target → Option String → Target := fun _ _ t _ => t) :
    PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      .linked (fun t _ π => exactTargetBackLink π name (cert π) t)
      (upstreamTarget := upstream input output) }

/-- `exactCexLink` with a second certificate over targets (`certT`), whose translation carries a
    loop-VC or point-check claim without running the target's walk
    (`exactTransportTargetLink`). -/
def exactCexLinkT (phase : PipelinePhase) (name : String)
    {T : List (Stmt Expression Command) → Option (List (Stmt Expression Command))}
    (cert : (π : String → Option Procedure) → ExactCert T (genuineFeasible π) (genuineFeasible π))
    (certT : (π : String → Option Procedure) →
      ExactCert T (genuineFeasibleT π) (genuineFeasibleT π))
    (upstream : Program → Program → Target → Option String → Target := fun _ _ t _ => t) :
    PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      .linked (fun t _ π => exactTransportTargetLink π name (cert π) (certT π) t)
      (upstreamTarget := upstream input output) }

/-- `filterProcedures`: the identity certificate of a sub-table simulation
    (`ExactCert.ofSubTable`), at one table (`π' = π`), and the identity certificate over targets
    (`ExactCert.idT`). -/
def filterProceduresCexLink (phase : PipelinePhase) : PipelinePhase :=
  exactCexLinkT phase "filterProcedures" (fun π =>
    ExactCert.ofSubTable (π' := π) (π := π) fun _ _ h => h) ExactCert.idT

/-- `termCheck`: the identity certificate (`ExactCert.ofSubTable`) on existing procedures, at one
    table (`π' = π`), and the identity certificate over targets (`ExactCert.idT`), with the
    phase's target rewrite (`termCheckUpstreamTarget`: the phase inserts no assertion, so every
    target is unchanged). -/
def termCheckCexLink (phase : PipelinePhase) : PipelinePhase :=
  exactCexLinkT phase "termCheck" (fun π => ExactCert.ofSubTable (π' := π) (π := π) fun _ _ h => h)
    ExactCert.idT termCheckUpstreamTarget

/-- The facts `mk` computes from the input and output units of every procedure name of a
    phase's input (`ProgramUnits`), the output unit being `[]` for a name the output lacks. -/
def unitFactsMap {α : Type} (mk : List Statement → List Statement → α) (input output : Program) :
    Std.HashMap String α :=
  let outs := ProgramUnits.of output
  (ProgramUnits.of input).units.fold (init := {}) fun m n sIn =>
    m.insert n (mk sIn (outs.units.getD n []))

/-- The facts (`NdUnitFacts`) of the input and output units of every procedure name of a
    `nondetElim` phase's input and output programs (`unitFactsMap`), the guards named under the
    guard base `gb` and numbered from `start`. -/
def nondetUnitFacts (gb : String) (start : Nat) (input output : Program) :
    Std.HashMap String (NdUnitFacts gb) :=
  unitFactsMap (NdUnitFacts.of gb start) input output

/-- `nondetElim`: the relational certificate `nondetElimCert` at the guard base the phase
    computes from `input` (`NondetElim.chosenPrefix`, a function of the program alone) and the
    number 0 the phase numbers the guards from, computed as `nondetElimCertWith` from the facts
    of the units of the obligation's procedure, computed once per phase (`nondetUnitFacts`). -/
def nondetElimCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      let gb := Thunk.mk fun _ => NondetElim.chosenPrefix input
      let facts := Thunk.mk fun _ => nondetUnitFacts gb.get 0 input output
      .linked fun t n π =>
        exactTargetBackLink π "nondetElim"
          (nondetElimCertWith gb.get (n.bind facts.get.get?) 0 π π) t }

/-- The back-link builder of a phase that only inserts asserts/assumes with the labels
    `ext` reserves (`precondElim`, `insertLoopInvariantAsserts`): the insertion
    certificate `insCert` (`insExactBackLink_backLinkPreserves`) for an assertion target
    whose label is not reserved, falling back to the direct link where the certificate
    translates nothing (a slice start it cannot classify, e.g. a unit with a measured loop
    that also draws elsewhere from the oracle); an assertion target the phase generated
    keeps the direct link; any other target is carried by the certificate's checked
    translation (`exactCheckedTargetLink`). -/
def insBuild [LiftWorkBudget] (name : String) (ext : String → Bool) :
    Target → (String → Option Procedure) →
      BackLink Expression Command Command :=
  fun t π =>
    match t with
    | .assert tgt =>
      let direct := directAssertionBackLink π tgt name
      if ext tgt.label then direct
      else ((exactBackLink name
          (insCert ext π π (fun st => some st))).guardEmptyUnit).orElseIfEmpty direct
    | t => exactCheckedTargetLink π name (insCert ext π π (fun st => some st)) t

/-- `insBuild` with the insertion certificate reading the facts `facts` of the units of the
    obligation's procedure (`insCertWith`). -/
def insBuildWith [LiftWorkBudget] (name : String) (ext : String → Bool) (facts : Option
    (InsUnitFacts ext)) :
    Target → (String → Option Procedure) →
      BackLink Expression Command Command :=
  fun t π =>
    match t with
    | .assert tgt =>
      let direct := directAssertionBackLink π tgt name
      if ext tgt.label then direct
      else ((exactBackLink name
          (insCertWith ext facts π π (fun st => some st))).guardEmptyUnit).orElseIfEmpty direct
    | t => exactCheckedTargetLink π name (insCertWith ext facts π π (fun st => some st)) t

/-- The facts (`InsUnitFacts`) of the input and output units of every procedure name of an
    insertion phase's input and output programs (`unitFactsMap`). -/
def insUnitFacts (ext : String → Bool) (input output : Program) :
    Std.HashMap String (InsUnitFacts ext) :=
  unitFactsMap (InsUnitFacts.of ext) input output

/-- Obligation ids grouped by label, each group in the order of `ids`: the ids
    `ObligationIds.sameId` can match with an id of that label. -/
def oblIdsByLabel (ids : List (AssertId Expression)) :
    Std.HashMap String (Array (AssertId Expression)) :=
  ids.foldl (fun m i => m.insert i.label ((m.getD i.label #[]).push i)) {}

/-- The ids of `byLabel` (`oblIdsByLabel ids`) that `ObligationIds.sameId` matches with `a`, in
    order: `ids.filter (ObligationIds.sameId a)`, read from `a`'s label group. -/
def oblIdsMatching (byLabel : Std.HashMap String (Array (AssertId Expression)))
    (a : AssertId Expression) : List (AssertId Expression) :=
  ((byLabel.getD a.label #[]).filter (ObligationIds.sameId a)).toList

/-- A phase that only inserts asserts/assumes with the labels `ext` reserves, with the target
    rewrite `upstream`, which reads the obligations of the phase's input grouped by label
    (`oblIdsByLabel`) and its input and output programs, applied at the name of the obligation's
    procedure passed up from downstream; the insertion certificate reads the facts of the units
    of the obligation's procedure (`insBuildWith`, `insUnitFacts`), both computed once per
    phase. -/
def insCexLinkIn (phase : PipelinePhase) (ext : String → Bool)
    (upstream : Thunk (Std.HashMap String (Array (AssertId Expression))) → Program → Program →
      Target → Option String → Target) :
    PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      let ids := Thunk.mk fun _ => oblIdsByLabel (ObligationIds.programObls input)
      let facts := Thunk.mk fun _ => insUnitFacts ext input output
      .linked (fun t n => insBuildWith phase.phase.name ext (n.bind facts.get.get?) t)
        (upstreamTarget := upstream ids input output) }

/-- The target rewrite `upstream` of an insertion phase, applied only to a target the phase
    inserted: an assertion target that matches an obligation of the phase's input (`ids`, the
    input's obligations grouped by label, `oblIdsByLabel`) is kept, whatever its label. The
    phases tell the labels they insert by their shape (`precondElimExt`, `loopInvExt`), which a
    label of the source can have. -/
def keepInputOblsIn (ids : Thunk (Std.HashMap String (Array (AssertId Expression))))
    (upstream : Target → Option String → Target) : Target → Option String → Target
  | .assert a, n =>
    if !(oblIdsMatching ids.get a).isEmpty then .assert a
    else upstream (.assert a) n
  | t, n => upstream t n

/-- `precondElim`: the insertion back-link (`insBuild`), with a check the phase inserted
    rewritten, for the phases upstream, to the point check it is
    (`precondElimUpstreamTarget`, read off the phase's input and output programs;
    `keepInputOblsIn`). -/
def precondElimCexLink (phase : PipelinePhase) : PipelinePhase :=
  insCexLinkIn phase precondElimExt fun ids input output =>
    keepInputOblsIn ids (precondElimUpstreamTarget input output)

/-- `insertLoopInvariantAsserts`: the insertion back-link (`insBuild`), with an inserted
    loop-VC assertion rewritten, for the phases upstream, to the loop VC it checks
    (`insertLoopInvUpstreamTarget`, read off the phase's output program; `keepInputOblsIn`). -/
def insertLoopInvCexLink (phase : PipelinePhase) : PipelinePhase :=
  insCexLinkIn phase loopInvExt fun ids input output =>
    keepInputOblsIn ids (insertLoopInvUpstreamTarget input output)

/-- The typed parameters of a procedure: its inputs, then its outputs. -/
def procParams (proc : Procedure) : List (CoreIdent × Lambda.LMonoTy) :=
  proc.header.inputs ++ proc.header.outputs

/-- The names symbolic evaluation generates for the source variable `x` (`x@k`,
    `Env.genVar'`) among `vars`, in increasing `k`. -/
def symEvalNamesFor (vars : List CoreIdent) (x : String) : List CoreIdent :=
  let ks := vars.filterMap fun v => match CoreIdent.splitVersion? v with
    | some (y, k) => if y == x then some (k, v) else none
    | none => none
  (ks.mergeSort (fun a b => a.1 ≤ b.1)).map (·.2)

/-- The values an obligation-program store `σ` binds to the names symbolic evaluation
    generated for the source variable `x` among `vars`, in generation order
    (`Env.genVar'`): `x` itself when `bare` (the first fresh name of a local; a parameter's
    own name is reserved), then `x@k` in increasing `k` (`symEvalNamesFor`). -/
def symEvalValuesFor (vars : List CoreIdent) (σ : RStore Expression) (bare : Bool)
    (x : CoreIdent) : List Expression.Expr :=
  (((if bare then [x] else []) ++ symEvalNamesFor vars x.name).eraseDups).filterMap σ

/-- The value an obligation-program store `σ` binds to `x@(k+1)`, the name symbolic evaluation
    generates for the nondeterministic value of index `k` (from 0) of the source variable `x`
    (`Env.genVar'`: a parameter's entry value has index 0, and each choice of `x` in
    evaluation order the next index), found among `vars`; else the value of index `k` among
    those `σ` binds to the names generated for `x` (`symEvalValuesFor`, `bare` for a
    local). -/
def symEvalValueAt (vars : List CoreIdent) (σ : RStore Expression) (bare : Bool)
    (x : CoreIdent) (k : Nat) : Option Expression.Expr :=
  ((vars.find? (·.name == s!"{x.name}@{k + 1}")).bind σ).orElse fun _ =>
    (symEvalValuesFor vars σ bare x)[k]?

/-- The entry values of the parameters of procedure `proc` read off an obligation-program
    store `σ`, in parameter order: a parameter `x` holds its value of index 0
    (`symEvalValueAt`), else the default value of its type in the factory `F`
    (`defaultValueIn`), else nothing. -/
def symEvalParamVals (F : @Lambda.Factory CoreLParams) (proc : Procedure) (vars : List CoreIdent)
    (σ : RStore Expression) : List (CoreIdent × Option Expression.Expr) :=
  (procParams proc).map fun (x, ty) =>
    (x, (symEvalValueAt vars σ false x 0).or (defaultValueIn F ty))

/-- The entry values `pv` of the parameters of `proc` (`symEvalParamVals`), with `old g` of each
    in-out parameter `g` holding `g`'s: a unit reads `old g` as `g`'s entry value. -/
def symEvalWithOlds (proc : Procedure) (pv : List (CoreIdent × Option Expression.Expr)) :
    List (CoreIdent × Option Expression.Expr) :=
  pv ++ proc.header.getInoutParams.keys.filterMap fun g =>
    (pv.lookup g).map (CoreIdent.mkOld g.name, ·)

/-- The entry store of a unit read off an obligation-program store `σ`, `pv` being the
    entry values of the procedure's parameters and of the `old` names of its in-out parameters
    (`symEvalWithOlds`) and `defs` the variables
    the unit's `init`s declare: a parameter holds its first value in `pv`; a variable of
    `defs` is unbound; any other name (a global) is read from `σ`. -/
def symEvalSeedStore (pv : List (CoreIdent × Option Expression.Expr)) (defs : List CoreIdent)
    (σ : RStore Expression) : RStore Expression := fun y =>
  match pv.lookup y with
  | some r => r
  | none => if defs.contains y then none else σ y

mutual
/-- The nondeterministic choices of a statement, in statement order: the target of each
    `init x : ty := *` with its declared type and of each `x := *` with none, through
    both branches of a conditional and a loop body once. -/
private def stmtChoices : Statement → List (CoreIdent × Option Expression.Ty)
  | .cmd (.cmd (.init x ty .nondet _)) => [(x, some ty)]
  | .cmd (.cmd (.set x .nondet _)) => [(x, none)]
  | .block _ ss _ => blockChoices ss
  | .ite _ tss ess _ => blockChoices tss ++ blockChoices ess
  | .loop _ _ _ body _ => blockChoices body
  | _ => []
/-- The nondeterministic choices of a statement list (`stmtChoices`), in statement order. -/
private def blockChoices : Statements → List (CoreIdent × Option Expression.Ty)
  | [] => []
  | s :: ss => stmtChoices s ++ blockChoices ss
end

/-- The oracle of the unit `st` of procedure `proc` read off an obligation-program store
    `σ`: for each nondeterministic choice of `st` (`blockChoices`), in statement order, the
    value of its target of the choice's index (`symEvalValueAt`: the number of the target's
    choices before it, after a parameter's entry value), else the default value in the
    factory `F` of the target's type: the type the choice declares, else the type of the
    target's first `init` in `st` (`Imperative.Block.declaredTypes`), else the parameter's
    type.  The oracle ends at the first choice with neither a value nor a type with a default
    value. -/
private def symEvalSeedOracle (F : @Lambda.Factory CoreLParams) (proc : Procedure) (st : Statements)
    (vars : List CoreIdent) (σ : RStore Expression) : List Expression.Expr :=
  go [] (blockChoices st)
where
  /-- The oracle of the choices `cs`, after the choices of the targets `seen`. -/
  go (seen : List CoreIdent) : List (CoreIdent × Option Expression.Ty) → List Expression.Expr
    | [] => []
    | (x, ty) :: cs =>
      let param := (procParams proc).any (·.1 == x)
      let k := seen.count x + if param then 1 else 0
      let declTy := (ty.orElse fun _ => (Imperative.Block.declaredTypes st).lookup x).bind
        Lambda.LTy.toMonoType?
      match (symEvalValueAt vars σ (!param) x k).orElse fun _ =>
          (declTy.orElse fun _ => (procParams proc).lookup x).bind (defaultValueIn F) with
      | some v => v :: go (x :: seen) cs
      | none => []

/-- The names of the outer universal binders of `e`, outermost first: the variables symbolic
    evaluation generates fresh names for when it opens a lemma's statement. -/
private def outerForallNames : Expression.Expr → List String
  | .quant _ .all name _ _ body => name :: outerForallNames body
  | _ => []

/-- The source variables symbolic evaluation generates fresh names for while evaluating the
    declaration `d` (`Program.eval`, which carries its name supply from one declaration to the
    next), each once per name: for a procedure, its parameters (an in-out parameter once) and
    the target of each nondeterministic choice in its body (`blockChoices`), none for a
    procedure without a body, which it skips; for a lemma, its outer universal binders. -/
private def symEvalDeclNames : Decl → List String
  | .proc q _ => if q.body.isAbstract then [] else
    let outs := q.header.outputs.filter fun (y, _) => !q.header.inputs.keys.contains y
    (q.header.inputs.keys ++ outs.map (·.1)).map (·.name) ++
      match q.body with
      | .structured b _ => (blockChoices b).map (·.1.name)
      | .cfg _ _ | .abstract => []
  | .lemma l _ => outerForallNames l.e
  | _ => []

/-- For every procedure of a program, the number of fresh names symbolic evaluation generates
    for each source variable in the declarations before it (the occurrences of the variable in
    `symEvalDeclNames` over that prefix), computed in one pass. -/
structure SymEvalOffsets where
  /-- The index of the first procedure declaration of each name. -/
  procIndex : Std.HashMap String Nat
  /-- The number of declarations. -/
  declCount : Nat
  /-- For each source variable, the declaration indices that generate names for it, increasing,
      each with the number generated by the declarations up to and including it. -/
  counts : Std.HashMap String (Array (Nat × Nat))

/-- The `SymEvalOffsets` of the declarations `ds`. -/
private def SymEvalOffsets.of (ds : List Decl) : SymEvalOffsets :=
  let r := ds.foldl (init := (({} : Std.HashMap String Nat), 0,
      ({} : Std.HashMap String Nat), ({} : Std.HashMap String (Array (Nat × Nat)))))
    fun (procIndex, i, total, counts) d =>
      let procIndex := match d with
        | .proc q _ =>
          if procIndex.contains q.header.name.name then procIndex
          else procIndex.insert q.header.name.name i
        | _ => procIndex
      let (total, counts) := (symEvalDeclNames d).foldl (init := (total, counts))
        fun (total, counts) x =>
          let n := total.getD x 0 + 1
          let arr := counts.getD x #[]
          let arr := match arr.back? with
            | some (j, _) => if j == i then arr.pop.push (i, n) else arr.push (i, n)
            | none => arr.push (i, n)
          (total.insert x n, counts.insert x arr)
      (procIndex, i + 1, total, counts)
  { procIndex := r.1, declCount := r.2.1, counts := r.2.2.2 }

/-- The number of names symbolic evaluation generates for the source variable `x` in the
    declarations before the first procedure named `proc` (all of them when there is none):
    the occurrences of `x` in `symEvalDeclNames` over that prefix, found by binary search. -/
private def SymEvalOffsets.off (o : SymEvalOffsets) (proc x : String) : Nat :=
  let p := o.procIndex.getD proc o.declCount
  match o.counts[x]? with
  | none => 0
  | some arr =>
    -- The first position `lo` in `arr` whose declaration index is at least `p`.
    let lo := go arr p 0 arr.size
    if lo == 0 then 0 else (arr[lo - 1]?.map (·.2)).getD 0
where
  /-- The first position in `[lo, hi)` whose index is at least `p`, `hi` when none is. -/
  go (arr : Array (Nat × Nat)) (p lo hi : Nat) : Nat :=
    if h : lo < hi then
      let mid := (lo + hi) / 2
      if (arr[mid]?.map (·.1)).getD 0 < p then go arr p (mid + 1) hi else go arr p lo mid
    else lo
  termination_by hi - lo

/-- The names symbolic evaluation generated for a procedure, renumbered from the procedure's
    own entry: evaluation numbers the names of each source variable `x` across the whole
    program, so the `k`-th name it generates for `x` within the procedure is `x@(n + k)`, `n`
    being `off x`, the number it generated for `x` in the declarations before the procedure
    (`SymEvalOffsets.off`). The variables `vars` lose that offset (a name below it, generated
    for an earlier declaration, is dropped), and the store `σ` is read through it, so that the
    `k`-th name within the procedure is `x@k`, as when it is the program's only
    declaration. -/
private def symEvalLocalNamesOff (off : String → Nat) (vars : List CoreIdent)
    (σ : RStore Expression) : List CoreIdent × RStore Expression :=
  (vars.filterMap fun v => match CoreIdent.splitVersion? v with
      | some (x, k) => if off x < k then some ⟨s!"{x}@{k - off x}", ()⟩ else none
      | none => some v,
    fun v => match CoreIdent.splitVersion? v with
      | some (x, k) => σ ⟨s!"{x}@{k + off x}", ()⟩
      | none => σ v)

/-- The incoming outcome with its head replaced by a lone slice holding only the head's
    environment, with the store and the oracle `seed` computes from that environment. -/
def seedHead (seed : IEnv Expression → RStore Expression × List Expression.Expr)
    (o : BackLinkOutcome Expression Command) : BackLinkOutcome Expression Command :=
  match o.chain.head? with
  | none => o
  | some h =>
    let env := h.cfg.getEnv
    ⟨[{ cfg := .stmts [] { env with store := .ofStore (seed env).1 }, oracle := (seed env).2 }],
      .unconfirmed o.reason⟩

/-- The link of a level whose outcome the level above reads only the head's environment of:
    the top of the phase's input `st` from the environment of the incoming head
    (`directSourceEnv`), with its oracle, as the lone unconfirmed slice, without replaying
    `st`.  It is what `directAssertionBackLink` returns when its replays confirm nothing, and
    its head is the one `directAssertionBackLink` returns in every case.  An empty `st` or an
    empty incoming chain gives the empty outcome. -/
def topSliceBackLink (name : String) : BackLink Expression Command Command where
  name := name
  lift := fun st incoming =>
    match incoming.chain.head? with
    | none => .empty
    | some inTop =>
      if st.isEmpty then .empty else
        ⟨[{ cfg := .stmts st (directSourceEnv st inTop.cfg.getEnv), oracle := inTop.oracle }],
          .unconfirmed incoming.reason⟩

/-! ### The VC-generation tail

The VC-generation phases (symbolic evaluation under `--vcgen symbolic`; the WP phase, the SSA
phase, the rewrite loop and the β-reduction after them under `--vcgen wp`) carry no
exactness proof: the obligation program's counterexample is confirmed by one replay, on the
unit at the input of the tail's first phase.  Every phase of the tail has the link
`vcTailBuild`, given by its *seed*, the phase's map of the incoming head to its input unit
(`seedHead` with the symbolic-evaluation store and oracle, `wpSeedHead`, `ssaSeedHead`,
`initErasureSeedHead`; the identity for a phase that keeps the head's store and oracle).  The tail's
first phase replays the seeded head; every other phase carries it up as the top of its input
unit, without replaying.  A tail is wired by listing its phases with their seeds: the first
with `replay`, the others without. -/

/-- The link of a phase of the VC-generation tail, built at its upstream target, given the
    phase's seed `seed`: at an assertion `a`, the incoming outcome seeded for the phase's input
    unit (`seed a`), then, when `replay` (the tail's first phase), replayed by the direct link,
    and otherwise carried up as the lone unconfirmed top of the input unit
    (`topSliceBackLink`); the direct link at any other target. The seed's evaluations run from
    the link's work (`liftWorkBudget`; `seed a st o w` is the seeded outcome and the steps it
    leaves) and the replay from the steps the seed leaves. When the seed leaves no step of a
    positive share, the outcome's reason is the work budget unless a lower level gives one
    (`Outcome.withLower`, `UnconfirmedReason.ofLeft`); a link given no share
    (`PhaseRecord.link`) runs no metered work, so it reports no budget reason. -/
@[irreducible] def vcTailBuild [LiftWorkBudget] (name : String) (replay : Bool)
    (seed : AssertId Expression → Statements → BackLinkOutcome Expression Command → Nat →
      BackLinkOutcome Expression Command × Nat) :
    Target → (String → Option Procedure) →
      BackLink Expression Command Command
  | .assert a, π =>
    { name := name
      lift := fun st o =>
        let (o', w) := seed a st o liftWorkBudget
        (if replay then (@directAssertionBackLink ⟨w⟩ π a name).lift st o'
        else (topSliceBackLink name).lift st o').withLower
          (if liftWorkBudget = 0 then .notGenuine else .ofLeft w) }
  | t, π => directTargetBackLink π name t

/-- What a statement's variables (`Stmt.getVars`) are read from: its expressions, whose free
    variables are read through `ExprFactsCache`, and the variables of the parts read directly. -/
abbrev VarSource := Expression.Expr ⊕ List CoreIdent

/-- The sources of a command's variables (`CmdExt.readVars`). -/
def cmdVarSources : Command → List VarSource
  | .cmd (.init _ _ (.det e) _) | .cmd (.set _ (.det e) _) | .cmd (.event _ _ e _) => [.inl e]
  | .cmd (.init _ _ .nondet _) | .cmd (.set _ .nondet _) => []
  | c => [.inr (Imperative.CmdExt.readVars (P := Expression) c)]

mutual
/-- The sources of a statement's variables (`Stmt.getVars`). -/
def stmtVarSources : Statement → List VarSource
  | .cmd c => cmdVarSources c
  | .block _ ss _ => blockVarSources ss
  | .ite c tss ess _ =>
    (match c with | .det e => [.inl e] | .nondet => []) ++ blockVarSources tss ++
      blockVarSources ess
  | s => [.inr (Imperative.Stmt.getVars s)]
/-- The sources of a statement list's variables (`Block.getVars`). -/
def blockVarSources : Statements → List VarSource
  | [] => []
  | s :: ss => stmtVarSources s ++ blockVarSources ss
end

/-- The variables read from the sources `sources`, each once: the free variables of each
    expression, read once per address (`ExprFactsCache`), and the variables given directly. -/
private def varSourcesToSet (sources : List VarSource) : List CoreIdent :=
  let step (acc : Std.HashSet CoreIdent) : VarSource → StateM ExprFactsCache (Std.HashSet CoreIdent)
    | .inl e => do return (← ExprFactsCache.facts e).vars.get.foldl (·.insert ·.1) acc
    | .inr xs => return xs.foldl (·.insert ·) acc
  ((sources.foldlM step {}).run' ExprFactsCache.empty).toList

/-- For each label, the `assert`/`cover` occurrences of an obligation program with that label:
    each one's id, the sources of the variables of the statements before it on its path (one
    list per statement, computed on first use), and its own sources. -/
abbrev PathSourcesIndex :=
  Std.HashMap String (Array (AssertId Expression × List (Thunk (List VarSource)) × List VarSource))

/-- `m` with the occurrence of the id `i` with path sources `pre` and own sources `own`. -/
private def PathSourcesIndex.add (m : PathSourcesIndex) (i : AssertId Expression)
    (pre : List (Thunk (List VarSource))) (own : List VarSource) : PathSourcesIndex :=
  m.insert i.label ((m.getD i.label #[]).push (i, pre, own))

mutual
/-- `m` with the occurrences of a statement, `pre` being the sources of the statements before
    it on its path: an `assert`/`check`/`cover` with its own sources, the occurrences of the
    statement lists of a block or a conditional, and every id of any other statement with the
    statement's sources; the guard of a conditional is not on the paths through it. -/
private def stmtPathIndex (pre : List (Thunk (List VarSource))) (m : PathSourcesIndex) :
    Statement → PathSourcesIndex
  | .cmd c =>
    match c with
    | .cmd (.assert l _ md) | .cmd (.check l _ md) | .cmd (.cover l _ md) =>
      m.add { label := l, md := md } pre (cmdVarSources c)
    | .cmd (.assume ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. => m
  | .block _ ss _ => blockPathIndex pre m ss
  | .ite _ tss ess _ => blockPathIndex pre (blockPathIndex pre m tss) ess
  | s => (ObligationIds.stmtObls s).foldl (fun m i => m.add i pre (stmtVarSources s)) m
/-- `m` with the occurrences of a statement list (`stmtPathIndex`), each statement after the
    sources of the statements before it in the list. -/
private def blockPathIndex (pre : List (Thunk (List VarSource))) (m : PathSourcesIndex) :
    Statements → PathSourcesIndex
  | [] => m
  | s :: ss =>
    blockPathIndex (Thunk.mk (fun _ => stmtVarSources s) :: pre) (stmtPathIndex pre m s) ss
end

/-- The `PathSourcesIndex` of the structured procedure bodies of an obligation program. -/
def PathSourcesIndex.of (output : Program) : PathSourcesIndex :=
  output.decls.foldl (init := {}) fun m d =>
    match d with
    | .proc p _ =>
      match p.body with
      | .structured ss _ => blockPathIndex [] m ss
      | .cfg _ _ | .abstract => m
    | _ => m

/-- The variables of an obligation program on the paths to its `assert`/`cover`s with the id
    `a` (`ObligationIds.sameId`), each once, read from the path sources of the occurrences of
    `a` (`index`, the program's `PathSourcesIndex.of`) in time independent of the rest of the
    program: for each occurrence, its own sources and those of the statements before it on its
    path. Symbolic evaluation merges the obligations of every procedure into one obligation
    procedure, so the program's other variables include the fresh names generated for other
    procedures' parameters and choices. An expression of symbolic evaluation's output shares
    subterms by pointer, and `Stmt.getVars` walks it as a tree, at a cost that can grow
    exponentially with the sharing; `varSourcesToSet` reads the free variables of each
    expression once per address. Symbolic evaluation's link reads the names only through
    `symEvalValueAt`, which gives the same result for every list holding the same names. -/
def obligationPathVarSetIn (index : PathSourcesIndex) (a : AssertId Expression) :
    List CoreIdent :=
  varSourcesToSet <| ((index.getD a.label #[]).toList.filter fun (i, _, _) =>
      ObligationIds.sameId a i).flatMap fun (_, pre, own) => own ++ pre.flatMap (·.get)

/-! ### Values a carrier computes once

A phase's carrier is built once per run and its link once per failed obligation.  The values
below depend only on the phase's input and output programs, or on one procedure of them, so the
carrier holds each of them as a `Thunk`: computed at most once, on first use, and read by the
link of every obligation. -/

/-- The unit (`WPObl.procPassive` of its structured body) of every structured procedure of `p`,
    in declaration order, with the procedure and the value `r` gives on them, each computed on
    first use. -/
def unitEntries {α : Type} (p : Program) (r : Procedure → Statements → α) :
    Thunk (List (Statements × Procedure × Thunk α)) :=
  Thunk.mk fun _ => p.decls.filterMap fun d => match d with
    | .proc q _ =>
      match q.body with
      | .structured b _ =>
        let st := WPObl.procPassive q b
        some (st, q, Thunk.mk fun _ => r q st)
      | .cfg _ _ | .abstract => none
    | _ => none

/-- The procedure and value of the first entry of `es` whose unit is `st`: on
    `unitEntries p r`, the first procedure of `p` with a structured body whose passive form
    is `st`. -/
def unitEntryOf? {α : Type} (es : Thunk (List (Statements × Procedure × Thunk α)))
    (st : Statements) : Option (Procedure × Thunk α) :=
  (es.get.find? fun e => decide (e.1 = st)).map (·.2)

/-- The labels of the `assert`s and `cover`s of a unit, in order: equal units have equal
    labels, so they group the units `unitEntryIn?` compares a unit with. -/
def unitLabels (st : Statements) : List String :=
  (ObligationIds.stmtsObls st).map (·.label)

/-- The entries of `es` (`unitEntries`) grouped by the labels of their units (`unitLabels`), each
    group in the order of `es`. -/
def unitEntriesByLabels {α : Type} (es : Thunk (List (Statements × Procedure × Thunk α))) :
    Thunk (Std.HashMap (List String) (Array (Statements × Procedure × Thunk α))) :=
  Thunk.mk fun _ => es.get.foldl (init := {}) fun m e =>
    let k := unitLabels e.1
    m.insert k ((m.getD k #[]).push e)

/-- `unitEntryOf?` read from the entries grouped by the labels of their units
    (`unitEntriesByLabels`): only the entries whose unit has the labels of `st` are compared
    with it. -/
def unitEntryIn? {α : Type}
    (es : Thunk (Std.HashMap (List String) (Array (Statements × Procedure × Thunk α))))
    (st : Statements) : Option (Procedure × Thunk α) :=
  ((es.get.getD (unitLabels st) #[]).find? fun e => decide (e.1 = st)).map (·.2)

/-- `unitEntryOf?` comparing the units by pointer first (`ptrFastEq`). -/
def unitEntryOfPtr? {α : Type} (es : Thunk (List (Statements × Procedure × Thunk α)))
    (st : Statements) : Option (Procedure × Thunk α) :=
  (es.get.find? fun e => ptrFastEq e.1 st).map (·.2)

/-- `unitEntryOf?` is `unitEntryOfPtr?`, which the compiler runs in its place. -/
@[csimp] theorem unitEntryOf?_eq_ptr : @unitEntryOf? = @unitEntryOfPtr? := by
  funext α es st
  simp only [unitEntryOf?, unitEntryOfPtr?, ptrFastEq_eq_decide]

/-- `unitEntryIn?` comparing the units by pointer first (`ptrFastEq`). -/
def unitEntryInPtr? {α : Type}
    (es : Thunk (Std.HashMap (List String) (Array (Statements × Procedure × Thunk α))))
    (st : Statements) : Option (Procedure × Thunk α) :=
  ((es.get.getD (unitLabels st) #[]).find? fun e => ptrFastEq e.1 st).map (·.2)

/-- `unitEntryIn?` is `unitEntryInPtr?`, which the compiler runs in its place. -/
@[csimp] theorem unitEntryIn?_eq_ptr : @unitEntryIn? = @unitEntryInPtr? := by
  funext α es st
  simp only [unitEntryIn?, unitEntryInPtr?, ptrFastEq_eq_decide]

/-- symbolicEval's seed, the first phase of its VC-generation tail (`vcTailBuild` with
    replay), at an assertion target `a` of its input: partial evaluation rewrites an
    obligation's expression but keeps its label and metadata, so `a` is the input's id of the
    obligation, which the replay matches by id (`ObligationIds.sameId`). In a unit `st` of a
    procedure of the
    input (looked up in `units`, the input's units grouped by their labels,
    `unitEntriesByLabels`), the incoming head's store and oracle are mapped to the source
    procedure (`symEvalSeedStore`, `symEvalSeedOracle`) through the variables on the obligation
    program's paths to the target, read from `paths` (the path sources of every obligation of
    the output, `PathSourcesIndex.of`), since those are the fresh names symbolic evaluation
    generated for that procedure's entry values and nondeterministic choices, renumbered with
    the offsets `offsets` computed once for all of the input's procedures (`SymEvalOffsets`);
    elsewhere the outcome is kept. -/
def symbolicEvalSeedWith (offsets : Thunk SymEvalOffsets)
    (units : Thunk (Std.HashMap (List String) (Array (Statements × Procedure × Thunk Unit))))
    (paths : Thunk PathSourcesIndex) (a : AssertId Expression) (st : Statements)
    (o : BackLinkOutcome Expression Command) : BackLinkOutcome Expression Command :=
  match unitEntryIn? units st with
  | some (proc, _) =>
    let pathVars := obligationPathVarSetIn paths.get a
    let off := offsets.get.off proc.header.name.name
    seedHead (fun env =>
      let r := symEvalLocalNamesOff off pathVars env.store.get
      (symEvalSeedStore (symEvalWithOlds proc (symEvalParamVals env.factory proc r.1 r.2))
          (Imperative.Block.definedVars st false) r.2,
        symEvalSeedOracle env.factory proc st r.1 r.2)) o
  | none => o

mutual
/-- The `assert`, `check` and `cover` commands of a statement list, in order. -/
def stmtsCheckCmds : Statements → List (Imperative.Cmd Expression)
  | [] => []
  | s :: rest => stmtCheckCmds s ++ stmtsCheckCmds rest
/-- The `assert`, `check` and `cover` commands of a statement, in order. -/
def stmtCheckCmds : Statement → List (Imperative.Cmd Expression)
  | .cmd (.cmd (.assert l e md)) => [.assert l e md]
  | .cmd (.cmd (.check l e md)) => [.check l e md]
  | .cmd (.cmd (.cover l e md)) => [.cover l e md]
  | .block _ ss _ => stmtsCheckCmds ss
  | .ite _ tss ess _ => stmtsCheckCmds tss ++ stmtsCheckCmds ess
  | .loop _ _ _ body _ => stmtsCheckCmds body
  | .cmd (.cmd (.assume ..)) | .cmd (.cmd (.init ..)) | .cmd (.cmd (.set ..)) | .cmd (.call ..)
  | .exit .. => []
end

/-- The `assert`, `check` and `cover` commands of the structured procedure bodies of `p`, grouped
    by label, each group in program order. -/
def checkCmdsByLabel (p : Program) : Std.HashMap String (Array (Imperative.Cmd Expression)) :=
  p.decls.foldl (init := {}) fun m d =>
    match d with
    | .proc q _ =>
      match q.body with
      | .structured ss _ => (stmtsCheckCmds ss).foldl (init := m) fun m c =>
        match c with
        | .assert l _ _ | .check l _ _ | .cover l _ _ => m.insert l ((m.getD l #[]).push c)
        | .assume .. | .init .. | .set .. => m
      | .cfg _ _ | .abstract => m
    | _ => m

/-- The declaration check of the lemma whose obligation is the assertion target `t` of symbolic
    evaluation's output, given the names of the lemmas the phase's input declares (`lemmas`),
    the obligation ids of the input's procedures grouped by label (`holders`,
    `symbolicEvalCexLink.holdersByLabel`) and the output's `assert`s and `cover`s grouped by
    label (`checks`, `checkCmdsByLabel`): when `t` is an assertion `a`, the input declares a
    lemma named `a.label`, no procedure of the input holds an assertion or cover with the id of
    `a`, and the output has one (the first, `c`), the check of the lemma whose unit is `c` alone
    and whose check is `a`, of kind `DeclCheckKind.lemma`, as the declaration phase's link builds
    it from the lemma's obligation unit (`wpLemmaCheck?`); none otherwise. Symbolic evaluation
    states a lemma's obligation with the label of the lemma's name, as the declaration phase
    does. -/
def symbolicEvalLemmaCheck? (lemmas : Thunk (Std.HashSet String))
    (holders : Thunk (Std.HashMap String (Array (Nat × String × AssertId Expression))))
    (checks : Thunk (Std.HashMap String (Array (Imperative.Cmd Expression)))) :
    Target → Option DeclCheckId
  | .assert a =>
    if !lemmas.get.contains a.label ||
        (holders.get.getD a.label #[]).any fun (_, _, i) => ObligationIds.sameId a i then none
    else
      ((checks.get.getD a.label #[]).find? fun c => match c with
        | .assert l _ md | .check l _ md | .cover l _ md =>
          ObligationIds.sameId a { label := l, md := md }
        | .assume .. | .init .. | .set .. => false).map fun c =>
        { decl := a.label, kind := .lemma, unit := [.cmd (.cmd c)], check := a }
  | _ => none

/-- symbolicEval's back-link: the replaying link of its VC-generation tail with
    `symbolicEvalSeedWith`, built at the obligation's id, which the pass keeps. The pass merges
    every obligation into one obligation procedure,
    named after the program's first procedure, so the name passed up from downstream does not
    identify the obligation's procedure: the carrier (`RuntimeBackLink.linkedRenaming`) maps it
    to the procedure of the phase's input whose unit holds the target's id, when only one does
    (`sourceProcIn`), and the link lifts at that procedure's unit. The obligation of a lemma of
    the input is mapped to the lemma's declaration check (`symbolicEvalLemmaCheck?`), at which
    the link is the direct link (`vcTailBuild`), lifting at the lemma's obligation unit the check
    carries, as under `--vcgen wp` (`declObligationsCexLink`). The input's units (grouped by
    their labels), the renumbering offsets of its procedures, the path sources of the output's
    obligations (`symbolicEvalSeedWith`), the obligation ids of each unit, the input's lemma
    names and the output's `assert`s and `cover`s are computed once per phase. The pass itself
    is unchanged. -/
def symbolicEvalCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      let units := unitEntries input fun _ _ => ()
      let offsets := Thunk.mk fun _ => SymEvalOffsets.of input.decls
      let paths := Thunk.mk fun _ => PathSourcesIndex.of output
      let byLabels := unitEntriesByLabels units
      let holders := Thunk.mk fun _ => holdersByLabel (unitObligationIds input)
      let lemmas := Thunk.mk fun _ => Std.HashSet.ofList (input.decls.filterMap fun d =>
        match d with | .lemma l _ => some l.name | _ => none)
      let checks := Thunk.mk fun _ => checkCmdsByLabel output
      let lemmaCheck := symbolicEvalLemmaCheck? lemmas holders checks
      .linkedRenaming
        (fun t _ =>
          vcTailBuild phase.phase.name true
            (fun a st o w => (symbolicEvalSeedWith offsets byLabels paths a st o, w)) t)
        (fun t _ => match lemmaCheck t with | some id => id.unit | none => [])
        (fun t _ => match lemmaCheck t with | some id => .declCheck id | none => t)
        (fun t _ => sourceProcIn holders t) }
where
  /-- The name of every structured procedure of `input` with the obligation ids of its unit
      (`WPObl.procPassive` of its structured body), in declaration order. -/
  unitObligationIds (input : Program) : List (String × List (AssertId Expression)) :=
    input.decls.filterMap fun d =>
      match d with
      | .proc q _ =>
        match q.body with
        | .structured b _ => some (q.header.name.1, ObligationIds.stmtsObls (WPObl.procPassive q b))
        | .cfg _ _ | .abstract => none
      | _ => none
  /-- The obligation ids of the procedures `holders` (`unitObligationIds`) grouped by label, each
      with the position and the name of its procedure. -/
  holdersByLabel (holders : List (String × List (AssertId Expression))) :
      Std.HashMap String (Array (Nat × String × AssertId Expression)) :=
    (holders.foldl (fun (m, k) (n, ids) =>
      (ids.foldl (fun m i => m.insert i.label ((m.getD i.label #[]).push (k, n, i))) m, k + 1))
      ({}, 0)).1
  /-- The procedure, among the procedures grouped in `holders` (`holdersByLabel`), whose unit
      holds an assertion or cover with the id (label and metadata) of the assertion target, when
      exactly one does; no procedure otherwise, and for any other target. -/
  sourceProcIn (holders : Thunk (Std.HashMap String (Array (Nat × String × AssertId Expression)))) :
      Target → Option String
    | .assert a =>
      match ((holders.get.getD a.label #[]).filter fun (_, _, i) => ObligationIds.sameId a i).toList
        with
      | (k, n, _) :: rest => if rest.all (·.1 == k) then some n else none
      | [] => none
    | _ => none

/-- The key a check of the path explorer's output and its check in the explorer's input share:
    the id without the entries that name model keys (`MetaData.withoutVarsAt`) and without its
    message-only fields (`AssertId.eraseMessageOnly`: every `MetaData.onlyCheck`, the
    verifier's mark, `markOnlyObls`, and one the program's text writes). -/
def symExecCheckKey (a : AssertId Expression) : AssertId Expression :=
  ({ a with md := MetaData.withoutVarsAt a.md } : AssertId Expression).eraseMessageOnly

/-- The checks of `program` no execution reaches, syntactically, by the key a check and its
    results share (`symExecCheckKey`): those every check of the program with that key follows,
    in its list, a statement that never ends normally (`afterExitCheckIds`). Second, the checks of
    `program` (`programCheckIds`) whose key is not among them. -/
def deadCheckKeys (program : Program) :
    List (Imperative.AssertId Expression) × List (Imperative.AssertId Expression) :=
  let all := countChecksBy symExecCheckKey (programCheckIds program)
  let afterExit := countChecksBy symExecCheckKey ((afterExitCheckIds program).map (·.1))
  let dead := afterExit.toList.filterMap fun (a, n) => if all.getD a 0 ≤ n then some a else none
  let deadSet : Std.HashSet (Imperative.AssertId Expression) := .ofList dead
  (dead, (programCheckIds program).filter fun a => !deadSet.contains (symExecCheckKey a))

/-- The checks of the path explorer's input `p` (`programCheckIds`), indexed by
    `symExecCheckKey`. -/
def symExecInputIndex (p : Program) : WrittenIndex :=
  WrittenIndex.of (programCheckIds p) symExecCheckKey

/-- **The id in the path explorer's input of the check `a` of its output**, with `ix` the index
    of the input's checks (`symExecInputIndex`): the input's check with `a`'s key
    (`symExecCheckKey`) when exactly one has it, and otherwise `a` without the entries that name
    model keys. The verifier marks a check only when its id without message-only fields is
    unique in the input (`checkCounts`, `markOnlyMd`), so the id is exact either way, also when
    the input's metadata already carries the mark, as long as no two of the input's checks
    differ only by entries that name model keys (`MetaData.withoutVarsAt`), which program text
    does not write. -/
def symExecInputId (ix : WrittenIndex) (a : AssertId Expression) : AssertId Expression :=
  (ix.written a).getD { a with md := MetaData.withoutVarsAt a.md }

/-- The id in the path explorer's input of the assertion target `t` of its output
    (`symExecInputId`, with `ix` the index of the input's checks); every other target is
    kept. -/
def symExecUpstream (ix : WrittenIndex) : Target → Target
  | .assert a => .assert (symExecInputId ix a)
  | t => t

/-- `σ` with only its closed values (`StoreClosed`). -/
def closedPart (σ : RStore Expression) : RStore Expression := fun y =>
  (σ y).filter fun v => (Lambda.LExpr.LExpr.getVars v).isEmpty

/-- The statements a replay configuration starts with: a list's, a block's body, a single
    statement, through block and sequence contexts. -/
private def cfgStartStmts : Imperative.IConfig Expression Command → List Statement
  | .stmts ss _ => ss
  | .stmt (.block _ ss _) _ => ss
  | .stmt s _ => [s]
  | .block _ _ c | .seq c _ | .seqs c _ => cfgStartStmts c
  | _ => []

/-- The names the nondeterministic declarations (`init x : T := *`) that `ss` starts with
    declare, in order. `InitErasure.keptWalk` does not fit: it goes on past the leading
    declarations, through other commands and into the branch each nondeterministic `if`'s choice
    selects, binding the declarations there too, while only the leading ones (those
    `obligationProcBody` writes) are read here. -/
private def leadingNondetInits : List Statement → List CoreIdent
  | .cmd (.cmd (.init x _ .nondet _)) :: rest => x :: leadingNondetInits rest
  | _ => []

/-- The store of the head `h` of an incoming outcome, with each nondeterministic declaration its
    statements start with bound to the value the head's oracle gives it, in order, the first
    binding of a name winning. An obligation procedure of the explorer declares the names its
    blocks read this way (`obligationProcs`), so their values are in the oracle, not in the entry
    store (`PassiveUnit.forObligation`). The result is an `IStore`, not a store function, so the
    bindings are written once per call, not once per lookup. -/
private def headStoreWithDecls (h : Imperative.CexA Expression Command) :
    Imperative.IStore Expression :=
  ((leadingNondetInits (cfgStartStmts h.cfg)).zip h.oracle).reverse.foldl
    (fun s (x, v) => s.update x v) h.cfg.getEnv.store

/-- The environment of the head `h` of an outcome at the path explorer's output, where the
    solver's model is, with each nondeterministic declaration its statements start with bound
    to the value its oracle gives (`headStoreWithDecls`): the store the explorer's runs are read
    in, as for the seed (`symExecSeedWith`). -/
def symExecHeadEnv (h : Imperative.CexA Expression Command) : Imperative.IEnv Expression :=
  { h.cfg.getEnv with store := headStoreWithDecls h }

/-- The path explorer's seed, the first phase of its VC-generation tail (`vcTailBuild` with
    replay), at an assertion target `a` of its input. In a unit `st` of a procedure of the input
    (looked up in `units`, `unitEntriesByLabels`) whose run `runs` holds (the explorer rerun on
    the input as VC generation runs it, `symExecRuns`, with its obligations by check,
    `SymExec.checkIndex`), the obligations of the check `a` (its id in the input,
    `symExecInputId`) are the run's paths to it. The seed takes one whose path
    condition holds under the incoming head's store, with the values its oracle gives the
    declarations it starts with (`headStoreWithDecls`), completed by its definitions
    (`PcTrie.pickW`, `CompletedModel.pathHoldsW`): the paths to one check have disjoint path
    conditions, so a model of one of them picks that one (or one of another check with the
    same label and metadata). If none holds (a condition does not evaluate under the model),
    the outcome is empty and nothing is confirmed. The seed maps the head to the start of the
    unit: each formal (and `old` name) takes the value of its entry symbol and the oracle is the
    choices of the path (`CompletedModel.seedW`, under the same completed store); the unit's
    other variables are unbound, any other name is read from the head's store
    (`symEvalSeedStore`), and the store keeps only its closed values (`closedPart`). Elsewhere
    the outcome is kept. The evaluations of the search and of the seed are metered from `work`
    steps (`PcTrie.pickW`, `CompletedModel.seedW`); the seed also returns the steps left. -/
def symExecSeedWith (runs : Thunk (Std.HashMap String
      (Thunk (SymExec.Result × Std.HashMap String
        (Array (Imperative.MetaData Expression × SymExec.PcTrie))))))
    (units : Thunk (Std.HashMap (List String) (Array (Statements × Procedure × Thunk Unit))))
    (a : AssertId Expression) (st : Statements) (o : BackLinkOutcome Expression Command)
    (work : Nat) : BackLinkOutcome Expression Command × Nat :=
  match unitEntryIn? units st with
  | some (proc, _) =>
    match runs.get[proc.header.name.name]? with
    | some r =>
      match o.chain.head? with
      | none => (o, work)
      | some h =>
        let env := h.cfg.getEnv
        let search : StateM Nat (Option (SymExec.Obl × SymExec.CompletedModel)) :=
          match (r.get.2.getD a.label #[]).find? (fun g => decide (g.1 = a.md)) with
          | some g => g.2.pickW env.factory (symExecHeadEnv h).store.get
          | none => pure none
        match search.run work with
        | (some (ob, cm), w) =>
          let (s, w) := (cm.seedW env.factory r.get.1 ob).run w
          (seedHead (fun env =>
            (closedPart (symEvalSeedStore s.1 (Imperative.Block.definedVars st false)
              env.store.get), s.2.getD [])) o, w)
        | (none, w) => (.empty, w)
    | none => (o, work)
  | none => (o, work)

/-- The metadata of each lemma of `p`, by the lemma's name. -/
def lemmaIdsByName (p : Program) : Std.HashMap String (Array (Imperative.MetaData Expression)) :=
  p.decls.foldl (init := {}) fun m d =>
    match d with
    | .lemma l md => m.insert l.name ((m.getD l.name #[]).push md)
    | _ => m

/-- Whether a lemma of the path explorer's input has the label and exactly the metadata of the
    assertion id `a` of its output (`lemmaIds`), as the explorer states a lemma's obligation:
    `a` is the lemma's obligation, or a check with the same id. -/
def symExecLemmaId
    (lemmaIds : Thunk (Std.HashMap String (Array (Imperative.MetaData Expression))))
    (a : AssertId Expression) : Bool :=
  (lemmaIds.get.getD a.label #[]).any fun m => decide (m = a.md)

/-- The declaration check of the lemma whose obligation is the assertion target `t` of the path
    explorer's output. The explorer states a lemma's obligation with the lemma's name and the
    metadata of its declaration, as the symbolic evaluator does, so `t` is a lemma's obligation
    when the input declares a lemma with `t`'s label and exactly `t`'s metadata
    (`symExecLemmaId`),
    no unit of the input holds `t`'s id in the input (`symExecInputId` with the index
    `inputIds` of the input's checks, `holders`), and the
    output has exactly one check with `t`'s id (`checks`), which is the lemma's. Any other
    target, a procedure's check (structured or CFG) included, is none. -/
def symExecLemmaCheck?
    (lemmaIds : Thunk (Std.HashMap String (Array (Imperative.MetaData Expression))))
    (holders : Thunk (Std.HashMap String (Array (Nat × String × AssertId Expression))))
    (checks : Thunk (Std.HashMap String (Array (Imperative.Cmd Expression))))
    (inputIds : Thunk WrittenIndex) (t : Target) :
    Option DeclCheckId :=
  match t with
  | .assert a =>
    if !symExecLemmaId lemmaIds a then none else
    let up := symExecInputId inputIds.get a
    if (holders.get.getD a.label #[]).any (fun (_, _, i) => ObligationIds.sameId up i) then
      none
    else
    let same := (checks.get.getD a.label #[]).filter fun c => match c with
      | .assert l _ md | .check l _ md | .cover l _ md =>
        ObligationIds.sameId a { label := l, md := md }
      | .assume .. | .init .. | .set .. => false
    match same.toList with
    | [c] => some { decl := a.label, kind := .lemma, unit := [.cmd (.cmd c)], check := a }
    | _ => none
  | _ => none

/-- The obligation id in a phase's input of the assertion id `a` in its output, for a phase
    that keeps every obligation's label and metadata but may rewrite its expression: the
    `assert`/`cover` with that id in the body of the obligation's procedure `n` in the input,
    when exactly one has it; `a` itself otherwise. Every other target, and a target with no
    procedure, is kept. -/
def labelUpstream (input : Program) : Target → Option String → Target
  | .assert a, some n =>
    match (ObligationIds.stmtsObls (input.bodyOf n)).filter (ObligationIds.sameId a) with
    | [i] => .assert i
    | _ => .assert a
  | t, _ => t

/-- The names of the procedures whose unit (of the first structured procedure of the name,
    `ProgramUnits.units`) is not the same in `input` and `output`, a procedure missing from one
    of them included: the phase leaves the unit of every other name unchanged. -/
def changedUnitNames (input output : Program) : Std.HashSet String :=
  let a := (ProgramUnits.of input).units
  let b := (ProgramUnits.of output).units
  let changed := a.fold (fun s n u => if decide (b.get? n = some u) then s else s.insert n) {}
  b.fold (fun s n _ => if a.contains n then s else s.insert n) changed

/-- Does the phase leave the unit of the procedure `n` unchanged, read off the names of the
    procedures whose unit it changed (`changedUnitNames`), computed once per phase? -/
def unchangedIn (changed : Thunk (Std.HashSet String)) (n : String) : Bool :=
  !changed.get.contains n

/-- The link of a phase that left the unit unchanged, at the target `t`: the unchanged-unit
    certificates (with the direct link as fallback, `exactTransportTargetLink`). -/
@[expose] def unchangedUnitTargetLink [LiftWorkBudget] (π : String → Option Procedure)
    (name : String)
    (t : Target) :
    BackLink Expression Command Command :=
  exactTransportTargetLink π name (ExactCert.ofUnchangedUnit (π' := π) (π := π)
    (isReplaySimulation_of_sub fun _ _ h => h) (fun st => some st))
    (ExactCert.ofUnchangedUnitT π fun st => some st) t

/-- The runtime link of `unchangedLabelCexLink`, built at the upstream id `u` and the name
    `n` of the obligation's procedure, given which procedures' units the phase leaves unchanged
    (`unch`): the unchanged-unit certificates (with the direct link as fallback,
    `exactTransportTargetLink`) where the phase left the unit of `n` unchanged (or no procedure
    is named), the direct link alone at an assertion whose procedure's unit it rewrote.  At a
    loop VC or a point check the translated claim is the incoming one, kept without running the
    target's walk. At an assertion of a unit the phase left unchanged the certificate translates
    the chain, so the link is given no steps (`ReplaysAt.unlessUnchanged` counts no share for
    it): its direct fallback, which such a unit does not need, cannot run metered work. -/
def unchangedLabelBuild [LiftWorkBudget] (unch : String → Bool) (name : String) :
    Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command
  | .assert a, n, π =>
    if n.all unch then
      @unchangedUnitTargetLink ⟨0⟩ π name (.assert a)
    else directTargetBackLink π name (.assert a)
  | t, _, π => unchangedUnitTargetLink π name t


/-- The wiring of a phase whose counterexamples are not lifted: its link lifts every outcome to
    the empty outcome and passes the target and its procedure up unchanged, so no phase before
    it receives a counterexample. It wires type checking under `--vcgen usp` and `--vcgen uwp`
    (`coreTypeCheckPhases`), which runs before the lift's chain begins. -/
def noLiftCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun _ _ =>
      .linked fun _ _ _ => { name := phase.phase.name, lift := fun _ _ => .empty }
    replaysAt := fun _ _ => .never }

/-- A phase that keeps every obligation's label and metadata and may rewrite expressions (of the
    default orders: type checking, which annotates expressions with types and writes every
    call's type arguments, `assertNoCFGBodies`, `seqTotalize` and `separateVarNames`): exact on
    units it leaves unchanged, and on a rewritten unit the direct link at the obligation's id,
    which replays the input unit.  Which units the phase changed is computed once per phase
    (`changedUnitNames`), for the link and for where it replays (`ReplaysAt.unlessUnchanged`). -/
def unchangedLabelCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      let changed := Thunk.mk fun _ => changedUnitNames input output
      .linked (unchangedLabelBuild (unchangedIn changed) phase.phase.name)
        (upstreamTarget := fun t _ => t)
    replaysAt := fun input output =>
      .unlessUnchanged (Thunk.mk fun _ => changedUnitNames input output) }

/-- The runtime link of `headOnlyCexLink`: the link of a phase of the VC-generation tail that
    keeps the head's store and oracle (`vcTailBuild` without replay, the identity seed):
    `topSliceBackLink` at an assertion, the direct link at any other target. -/
def headOnlyBuild [LiftWorkBudget] (name : String) :
    Target → (String → Option Procedure) →
      BackLink Expression Command Command :=
  vcTailBuild name false fun _ _ o w => (o, w)

/-- The back-link of a label-keeping phase of a VC-generation tail other than its first
    (`betaReduce`, common-subexpression elimination and `lambdaLift` under `--vcgen symbolic`,
    `betaReduce`, contextual rewriting and `lambdaLift` after the rewrite loop `wpLoop` under
    `--vcgen wp`).  The links
    above it read only the
    head's environment and oracle of the outcome it hands up (`vcTailBuild` through the
    phases' seeds), so a claim this level confirmed would never be used: at an assertion it
    returns the top of its input unit as the lone unconfirmed slice (`topSliceBackLink`),
    without replaying the unit and without comparing it with the phase's output, which on the
    obligation program can cost more than the solver.  The phases keep every obligation's
    label and metadata, so a target is its own upstream id. It runs no metered work at an
    assertion; at any other target its direct link replays. -/
@[expose] def headOnlyCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun _ _ => .linked fun t _ π => headOnlyBuild phase.phase.name t π
    replaysAt := fun _ _ => .notAtAssert }

/-- The functions replay may add to a factory: no constructor, no evaluation hook, and the
    fields of `Lambda.LFuncWF` that such a function must meet, all decidable. -/
@[expose] def ReplayFuncOK (f : Lambda.LFunc CoreLParams) : Prop :=
  f.isConstr = false ∧ f.concreteEval = none ∧ (f.inputs.map (·.1.name)).Nodup ∧
    f.typeArgs.Nodup ∧ (∀ ty ∈ f.inputs.values, ty.freeVars ⊆ f.typeArgs) ∧
    f.output.freeVars ⊆ f.typeArgs ∧
    (∀ b ∈ f.body, (b.freeVars.map (·.1.name)) ⊆ f.inputs.map (·.1.name)) ∧
    (∀ p ∈ f.preconditions, (p.expr.freeVars.map (·.1.name)) ⊆ f.inputs.map (·.1.name)) ∧
    ∀ ta ∈ f.typeArgs, ¬ ("$__ty".toList.isPrefixOf ta.toList = true)

instance : DecidablePred ReplayFuncOK := fun _ => by unfold ReplayFuncOK; infer_instance

/-- The factory `F` extended by each function of `fs` that `F` does not name and that meets
    `ReplayFuncOK`. -/
@[expose] def extendReplayFactory (fs : List (Lambda.LFunc CoreLParams))
    (F : @Lambda.Factory CoreLParams) : @Lambda.Factory CoreLParams :=
  fs.foldl (fun F f => if ReplayFuncOK f then F.pushIfNew f else F) F

/-- The configuration with the factory `F` in every environment it holds. -/
@[expose] def cfgWithFactory {CmdT : Type} (F : @Lambda.Factory CoreLParams) :
    IConfig Expression CmdT → IConfig Expression CmdT
  | .stmt s ρ => .stmt s { ρ with factory := F }
  | .stmts ss ρ => .stmts ss { ρ with factory := F }
  | .terminal ρ => .terminal { ρ with factory := F }
  | .exiting l ρ => .exiting l { ρ with factory := F }
  | .block l σ inner => .block l σ (cfgWithFactory F inner)
  | .seq inner ss => .seq (cfgWithFactory F inner) ss
  | .seqs inner k => .seqs (cfgWithFactory F inner) k

/-- The outcome with the factory of its head `h` (the first slice, or the claim when there
    is no slice) replaced by `g` of it. -/
@[expose] def withHeadFactory (g : @Lambda.Factory CoreLParams → @Lambda.Factory CoreLParams)
    (o : BackLinkOutcome Expression Command) : BackLinkOutcome Expression Command :=
  let set (h : CexA Expression Command) : CexA Expression Command :=
    { h with cfg := cfgWithFactory (g h.cfg.getEnv.factory) h.cfg }
  match o.slices, o.claim with
  | h :: rest, cl => ⟨set h :: rest, cl⟩
  | [], .confirmed c f => ⟨[], .confirmed (set c) f⟩
  | [], .unconfirmed _ => o

/-! ### The segment from `genOpaqueTypeParams` to `simplify`

`genOpaqueTypeParams`, `monomorphizeFunctions` and `simplify` carry no exactness proof between
them: a counterexample of the program after `simplify` is confirmed by one replay, at the input
of `genOpaqueTypeParams`. `monomorphizeFunctions` and `simplify` hand up the top of their input
unit as the lone unconfirmed slice (`segmentInnerCexLink`), without replaying;
`genOpaqueTypeParams` replays it (`segmentTopCexLink`). -/

/-- The back-link of `monomorphizeFunctions` and `simplify`, `headOnlyCexLink`: at an
    assertion, the top of the phase's input unit as the lone unconfirmed slice
    (`topSliceBackLink`, through `headOnlyBuild`), without replaying; the direct link at any
    other target. The phase keeps every obligation's id, so a target is its own upstream id. -/
abbrev segmentInnerCexLink : PipelinePhase → PipelinePhase := headOnlyCexLink

/-- The runtime link of `segmentTopCexLink`, built at the upstream id and the name `n` of the
    obligation's procedure, given which procedures' units the phase leaves unchanged (`unch`)
    and the functions of the phase's input (`fns`, `Program.replayFunctions`). At an assertion:
    when the phase left the unit of `n` unchanged (or no procedure is named) and the incoming
    outcome has a claim, `unchangedLabelBuild`, which translates the claim; otherwise the
    direct link, which replays the incoming head at the phase's input with the head's factory
    extended by `fns` and by Core's built-in functions (`Core.Factory`), since the factory
    below holds the specialized functions and not the generic ones the input calls (its own,
    and the polymorphic built-ins such as `select` and `update`), with the map and sequence
    operations extended to datatype values (`extendDataLits`). At any other target,
    `unchangedLabelBuild`. -/
@[expose] def segmentTopBuild [LiftWorkBudget] (unch : String → Bool)
    (fns : Thunk (List (Lambda.LFunc CoreLParams))) (name : String) :
    Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command
  | .assert a, n, π =>
    { name := name
      lift := fun st o =>
        if n.all unch && o.claim.isSome then
          (unchangedLabelBuild unch name (.assert a) n π).lift st o
        else
          (directAssertionBackLink π a name).lift st
            (withHeadFactory (fun F =>
              extendDataLits ((extendReplayFactory fns.get F).append Core.Factory.toArray)) o) }
  | t, n, π => unchangedLabelBuild unch name t n π

/-- The back-link of `genOpaqueTypeParams`, the top of the segment: `segmentTopBuild`, with
    which units the phase changed and the input's functions computed once per phase. -/
@[expose] def segmentTopCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      let changed := Thunk.mk fun _ => changedUnitNames input output
      let fns := Thunk.mk fun _ => input.replayFunctions
      .linked (segmentTopBuild (unchangedIn changed) fns phase.phase.name)
        (upstreamTarget := fun t _ => t) }

/-- The expression of the `assert`/`check`/`cover` labelled `label` in the unit of the procedure
    `n` of `p`, the first one in the unit; none when the unit has none. -/
private def unitCheckExpr? (p : Program) (n label : String) : Option Expression.Expr :=
  (p.unitBodyOf n).findSome? fun s => match s with
    | .cmd (.cmd (.assert l e _)) | .cmd (.cmd (.check l e _)) | .cmd (.cmd (.cover l e _)) =>
      if l == label then some e else none
    | .cmd (.cmd (.assume ..)) | .cmd (.cmd (.init ..)) | .cmd (.cmd (.set ..)) | .cmd (.call ..)
    | .block .. | .ite .. | .loop .. | .exit .. => none

/-- The declaration check of the lemma whose obligation is the assertion `a` of a
    phase's output `output`, when the phase's input `input` declares a lemma named `a.label`, no
    procedure of `input` holds an assertion or cover with the id of `a`, and the unit of the
    lemma's procedure in `output` checks (or covers) an expression `e` under that label; none
    otherwise.  Its unit is the lemma's obligation unit as `WP.lemmaUnit` states it: the one
    statement checking `e` (`check`; covering it, for a lemma whose metadata marks a cover) with the
    metadata of `a`; its check is `a`; its kind is `DeclCheckKind.lemma`. -/
private def wpLemmaCheck? (input output : Program) (a : AssertId Expression) :
    Option DeclCheckId :=
  let procHolds := (unitEntries input fun _ _ => ()).get.any fun (st, _, _) =>
    (ObligationIds.stmtsObls st).any (ObligationIds.sameId a)
  if procHolds then none
  else input.decls.findSome? fun d => match d with
    | .lemma l md =>
      if l.name == a.label then
        (unitCheckExpr? output l.name a.label).map fun e =>
          let cmd := if Imperative.convertMetaDataPropertyType md == .cover
            then Imperative.Cmd.cover a.label e a.md
            else Imperative.Cmd.check a.label e a.md
          { decl := l.name, kind := .lemma, unit := [.cmd (.cmd cmd)], check := a }
      else none
    | _ => none

/-- The obligation id in the input of the declaration phase or the WP phase of the id `t` in its
    output, the obligation's procedure being `n`: the obligation of a lemma of the input is the
    lemma's declaration check (`wpLemmaCheck?`), which carries the lemma's obligation unit to the
    phases upstream, where the input has no procedure of the lemma's name, and whose direct link
    (`directTargetBackLink`) claims a counterexample only when replaying that unit, i.e. evaluating
    the lemma's obligation in the incoming store and factory, shows it false; every other target
    is kept, the phase keeping labels and metadata. -/
def wpUpstreamT (input output : Program) : Target → Option String → Target
  | .assert a, n =>
    match wpLemmaCheck? input output a, n with
    | some id, _ => .declCheck id
    | none, _ => .assert a
  | t, _ => t

/-- The names the WP and SSA phases' fresh names avoid besides those a program declares: the
    functions of the factory `Core.Factory.addFactory moreFns`, as `wpProgram` and
    `ssaProgramOf` compute them. -/
def wpReserved (moreFns : @Lambda.Factory CoreLParams) : List Expression.Ident :=
  ((Core.Factory.addFactory moreFns).toOption.getD Core.Factory).toArray.toList.map (·.name)

/-- The units of the procedures of the WP phase's input with the WP phase recomputed on each
    (`WP.wpLoopFree`, fresh names avoiding the names the phase itself avoids,
    `WP.programGlobals reserved input`, as `WP.wpProcsProgram` computes them), each computed
    once per phase, on first use. -/
def wpSeedUnits (reserved : List Expression.Ident) (input : Program) :
    Thunk (List (Statements × Procedure × Thunk (Except String (Imperative.WP.WOut Expression)))) :=
  let avoid := Thunk.mk fun _ => Imperative.WP.IdSet.ofList (WP.programGlobals reserved input)
  unitEntries input fun q st => WP.wpLoopFree avoid.get q st

/-- The incoming outcome prepared for the WP phase's input unit `st`, given the input's units
    with the WP phase recomputed on each (`wpSeedUnits`): when the head of `o` is at the top of
    the phase's output unit and the recomputation on the procedure of `st` gives that unit,
    the head is replaced by a lone slice with its environment and the loop-free oracle read
    off the guarded run (`WP.wpSeedOracleOfW` at `replayFuelGuess`, its evaluations metered
    from `work` steps); otherwise `o` itself. Also returns the steps left. -/
def wpSeedHead
    (units : Thunk (List (Statements × Procedure ×
      Thunk (Except String (Imperative.WP.WOut Expression)))))
    (st : Statements) (o : BackLinkOutcome Expression Command) (work : Nat) :
    BackLinkOutcome Expression Command × Nat :=
  match o.chain.head?, unitEntryOf? units st with
  | some h, some (_, w) =>
    match h.cfg with
    | .stmts lay env =>
      match WP.wpSeedOracleOfW replayFuelGuess w.get st lay env h.oracle work with
      | (some oracle, left) => (seedHead (fun env => (env.store.get, oracle)) o, left)
      | (none, left) => (o, left)
    | _ => (o, work)
  | _, _ => (o, work)

/-- The WP phase's back-link (`--vcgen wp`), the first phase of the `--vcgen wp`
    VC-generation tail: the replaying link (`vcTailBuild`) with the seed `wpSeedHead`, built at
    the obligation's id in the phase's input (`wpUpstreamT`). -/
def wpCexLink (phase : PipelinePhase)
    (reserved : List Expression.Ident) : PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      let units := wpSeedUnits reserved input
      .linked (fun t _ π => vcTailBuild phase.phase.name true (fun _ => wpSeedHead units) t π)
        (upstreamTarget := wpUpstreamT input output) }

/-- The declaration phase's back-link (`--vcgen wp`): `unchangedLabelBuild`, built at the
    obligation's id in the phase's input (`wpUpstreamT`: the obligation unit of a lemma maps
    to the lemma's declaration check).

    The phase keeps every procedure unchanged, so at an assertion of a procedure the
    certificate carries the chain with the target fixed: the rewrite is the identity there
    (`wpUpstreamT_assert_of_not_lemma`).  A declaration check is the one target the rewrite
    reaches from a *different* target class — it is what an assertion of a lemma's obligation
    unit becomes — and there the link is the direct link, which claims a counterexample from the
    lemma's unit the check itself carries rather than transporting the incoming chain. -/
def declObligationsCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      let changed := Thunk.mk fun _ => changedUnitNames input output
      .linked (unchangedLabelBuild (unchangedIn changed) phase.phase.name)
        (upstreamTarget := wpUpstreamT input output) }

/-- The units of the procedures of the SSA phase's input with the SSA phase recomputed on each
    as `ssaProgramOf` runs it: under the factory `wpFactory moreFns input`, fresh names avoiding
    that factory's functions and the names `input` declares (`WP.ssaLoopFree`); each computed
    once per phase, on first use, and none when the factory fails. -/
def ssaSeedUnits (moreFns : @Lambda.Factory CoreLParams) (input : Program) :
    Thunk (List (Statements × Procedure ×
      Thunk (Except String (Imperative.WP.Ren Expression × Imperative.WP.SOut Expression)))) :=
  Thunk.mk fun _ => match wpFactory moreFns input with
    | .ok fac =>
      let avoid := Imperative.WP.IdSet.ofList
        (WP.avoidOf [] (fac.toArray.toList.map (·.name) ++ WP.declNames input))
      (unitEntries input fun q st => WP.ssaLoopFree fac avoid q st).get
    | .error _ => []

/-- The incoming outcome prepared for the SSA phase's input unit `st` (a guarded unit), for the
    obligation `a`, given the input's units with the SSA phase recomputed on each
    (`ssaSeedUnits`): when the head of `o` is at the top of the phase's output unit and the
    recomputation on the procedure of `st` gives that unit, the head is replaced by a lone
    slice with the guarded entry store (`WP.ssaEntryStore`) and the guarded oracle along the
    path to the obligation (`WP.ssaWalk`, through the SSA phase's record of values; its
    evaluations metered from `work` steps, `WP.ssaSeedOfW` at `replayFuelGuess`); otherwise `o`
    itself. Also returns the steps left. -/
def ssaSeedHead
    (units : Thunk (List (Statements × Procedure ×
      Thunk (Except String (Imperative.WP.Ren Expression × Imperative.WP.SOut Expression)))))
    (a : Imperative.AssertId Expression)
    (st : Statements) (o : BackLinkOutcome Expression Command) (work : Nat) :
    BackLinkOutcome Expression Command × Nat :=
  match o.chain.head?, unitEntryOf? units st with
  | some h, some (q, r) =>
    match h.cfg with
    | .stmts lay env =>
      match WP.ssaSeedOfW replayFuelGuess r.get a st lay env h.oracle work with
      | (some (ρ0, oracle), left) =>
        (seedHead (fun env => (WP.ssaEntryStore env.factory q.paramTys ρ0
          (Imperative.Block.definedVars st false) env.store.get, oracle)) o, left)
      | (none, left) => (o, left)
    | _ => (o, work)
  | _, _ => (o, work)

/-- The SSA phase's back-link (`--vcgen wp`), a phase of the `--vcgen wp` VC-generation tail
    after its first: the carrying link (`vcTailBuild` without replay) with the seed
    `ssaSeedHead`, built at the obligation's id in the phase's input, found in the obligation's
    procedure (`labelUpstream`: the phase keeps labels and metadata and renames
    expressions). -/
def ssaCexLink (phase : PipelinePhase) (moreFns : @Lambda.Factory CoreLParams) :
    PipelinePhase :=
  { phase with
    buildBackLink := fun input _ =>
      let units := ssaSeedUnits moreFns input
      .linked (fun t _ π => vcTailBuild phase.phase.name false (ssaSeedHead units) t π)
        (upstreamTarget := labelUpstream input) }

/-- The names the `init`s of the body of the first structured procedure of `output` named like
    `q` define (`Program.bodyOf`), as a hash set (empty when `output` has none). -/
def keptInitNames (output : Program) (q : Procedure) : Std.HashSet CoreIdent :=
  Std.HashSet.ofList (Imperative.Block.definedVars (output.bodyOf q.header.name.1) false)

/-- The units of the procedures of the input of a phase that erases `init`s, each with the names
    the `init`s of its procedure in the phase's output define (`keptInitNames`), each computed
    on first use. -/
def initErasureSeedUnits (input output : Program) :
    Thunk (List (Statements × Procedure × Thunk (Std.HashSet CoreIdent))) :=
  unitEntries input fun q _ => keptInitNames output q

/-- The incoming outcome prepared for the input unit `st` of a phase that erases `init`s, given
    the input's units with the names their procedures' `init`s define in the output
    (`initErasureSeedUnits`): when `st` is a unit of the input, the head is replaced by a lone
    slice with the head's environment gap-filled (`InitErasure.fillDefaults`) and the input's
    oracle (`InitErasure.keptOracleW`: the head's choices, with a value at each erased
    nondeterministic `init`, its evaluations metered from `work` steps); otherwise `o` itself.
    Also returns the steps left. -/
def initErasureSeedHead
    (units : Thunk (List (Statements × Procedure × Thunk (Std.HashSet CoreIdent))))
    (st : Statements) (o : BackLinkOutcome Expression Command) (work : Nat) :
    BackLinkOutcome Expression Command × Nat :=
  match o.chain.head?, unitEntryOf? units st with
  | some h, some (_, kept) =>
    let env := InitErasure.fillDefaults st h.cfg.getEnv
    let (oracle, left) :=
      InitErasure.keptOracleW env.factory kept.get env.store.get st h.oracle work
    (⟨[{ cfg := .stmts [] env, oracle }], .unconfirmed o.reason⟩, left)
  | _, _ => (o, work)

/-- The back-link of a phase of the `--vcgen wp` VC-generation tail after its first that erases
    `init`s and keeps every other statement (the rewrite loop `wpRewriteLoopPipelinePhase`, and
    each of its passes run alone): the carrying link (`vcTailBuild` without replay) with the
    seed `initErasureSeedHead`.  The phase keeps every obligation's label and metadata, so a
    target is its own upstream id. -/
def initErasureCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      let units := initErasureSeedUnits input output
      .linked fun t _ π => vcTailBuild phase.phase.name false (fun _ st o w =>
        initErasureSeedHead units st o w) t π }

/-- Wire the loop-elimination phase to its transform-specific back-link
    `loopElimBackLink` (proved `loopElimBackLink_preserves`, `BackLinkPhases`)
    instead of the shared `directAssertionBackLink`.  The back-link is parameterized by
    the phase's loop origins (each eliminated loop's arbitrary-iteration label paired
    with its source loop), recovered by walking the phase's input and output programs in
    parallel (`loopOriginsProgram`), once per phase.  Any other target (only produced upstream
    of this phase) takes the direct link. -/
def loopElimCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      let origins := Thunk.mk fun _ => loopOriginsProgram input output
      let lp := Thunk.mk fun _ => LoopElim.chosenPrefix input
      .linked (fun t _ π =>
        match t with
        | .assert tgt => loopElimBackLink π tgt lp.get origins.get
        | t => directTargetBackLink π "loopElim" t) }

/-- The runtime link of `callElimCexLink`: `callElimBackLinkT` at an assertion; at a loop VC or
    a point check the unchanged-unit certificates (`exactTransportTargetLink`), which carry the
    incoming claim on a unit the phase left unchanged without running the target's walk, with
    the target's direct link where the phase rewrote the unit; the direct link at a declaration
    check. -/
def callElimBuild [LiftWorkBudget] (π : String → Option Procedure)
    (origins : List CallElim.CallOrigin) :
    Target → BackLink Expression Command Command
  | .assert a => callElimBackLinkT π origins (.assert a)
  | t => unchangedUnitTargetLink π "callElim" t

/-- Wire the call-elimination phase to its transform-specific back-link
    (`callElimBuild`: `callElimBackLink` for an assertion, the unchanged-unit certificates at a
    loop VC or a point check, the direct link at a declaration check).  Call elimination
    discards per-call-site provenance, so the back-link is parameterized by the `CallOrigin`
    list recovered by the deterministic sibling extractor `callElimOrigin'` run on the phase's
    input program, and a precondition check the phase generated is rewritten for the phases
    upstream (`callElimUpstreamTarget`); an obligation of the phase's input keeps its id, whatever
    its label (`keepInputOblsIn`), so only the checks the phase inserted are rewritten.  If
    extraction fails the phase falls back to the direct link (`directTargetBackLink`). -/
def callElimCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun input _ =>
      match (Transform.runWith input Core.CallElim.callElimOrigin'
              Transform.CoreTransformState.emp).1 with
      | .ok origins => .linked (fun t _ π => callElimBuild π origins t)
          (upstreamTarget := keepInputOblsIn
            (Thunk.mk fun _ => oblIdsByLabel (ObligationIds.programObls input))
            fun t _ => Target.mapAssert (callElimUpstreamTarget origins) t)
      | .error _ => .linked (fun t _ π => directTargetBackLink π phase.phase.name t) }

/-! ### Validity of each wiring at a unit pair

Each wiring's recorded carrier (`withPrograms`), read as a targeted link, at the unit pair
`(a, b)` (its input unit, and the next level's input unit; `LinkPreservesAt`): the
wirings valid for any forward map are valid at every pair; the certificate wirings stated
at the phase's own unit map need the pair related by it (an empty input unit always
qualifies, the link being guarded by `BackLink.guardEmptyUnit`).  A wiring that rewrites
a target is valid because at a rewritten target its link is built for the new target
from the incoming outcome's shape and well-formedness alone. -/

/-- A phase list split after its type-checking phase (`typeCheckPipelinePhase`, by name) when
    that phase comes first: type checking, which the verifier runs without a back-link carrier,
    and the rest, whose carriers the lift composes, so the lift's chain ends at the program type
    checking returns. Any other list is linked whole, so no phase loses its back-link. -/
def splitAfterTypeCheck (phases : List PipelinePhase) : List PipelinePhase × List PipelinePhase :=
  match phases with
  | p :: rest =>
    if p.phase.name == (typeCheckPipelinePhase).phase.name then ([p], rest) else ([], phases)
  | [] => ([], [])


/-- The phases before the linked phases of `transformLinkedPhases`, up to and including type
    checking: type checking alone. The verifier runs it without recording a back-link carrier
    (`splitAfterTypeCheck`), so the lift's chain ends at the program type checking returns,
    whose expressions are annotated and whose overloads are resolved, and a counterexample is
    confirmed on that program. The soundness theorems are about the type-checked program. -/
@[nospecialize]
def transformTypeCheckPhases (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
    List PipelinePhase :=
  [unchangedLabelCexLink (typeCheckPipelinePhase options (moreFns := moreFns))]

/-- The Core verification pipeline phases that follow the leading phases up to type checking
    (`transformTypeCheckPhases`), whose counterexample back-links the lift composes. Each entry
    pairs a program transformation with its per-obligation model validation. The pipeline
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
    `lemmas`. So do the termination lemmas of every recursive function the kept declarations
    reach (`FilterProcedures.reachedRecFunctions`), whose definitional axioms the kept goals can
    use; the well-formedness lemmas of other functions are pruned.

    A single filter would suffice if the first pass kept each callee as its
    contract alone, with the body removed: `CallElim` would consume those
    declarations and they would fall away, leaving nothing for a second pass to
    collect. That requires changing what the filter produces.

    `loopElimPipelinePhase` is placed last because loop elimination happens
    during evaluation (not as a program-to-program pass), making it the
    closest phase to SMT.

    These phases run on the program type checking returns, which covers the whole program as
    written, so an ill-typed procedure or ill-formed call is reported even when the filter then
    drops it. Every phase relies on its annotations and on the well-formed calls it establishes.
    Without `--vcgen symexec`, `assertNoCFGBodies` follows the filter, so a CFG body is refused
    by a message naming the fact. Under `--vcgen symexec` CFG bodies go on to the path explorer:
    after the filter, `cfgLoopElim` cuts the loops of CFG bodies at their headers; call
    elimination and precondition elimination rewrite the commands of their blocks, and the
    other phases keep them as they are. -/
@[nospecialize]
def transformLinkedPhases (options : VerifyOptions := VerifyOptions.default) :
    List PipelinePhase :=
  let (filterPhases, postFilterPhases) := procedureFilterPhases options
  let filterPhases := filterPhases.map filterProceduresCexLink
  let postFilterPhases := postFilterPhases.map filterProceduresCexLink
  let symExecCFG := options.vcgen matches .symexec _
  let cfgCheck := if symExecCFG then [] else [ProgramFact.assertPhase .noCFGBodies]
  -- The filter runs before `assertNoCFGBodies`, so a caller naming structured
  -- procedures to verify is not refused for an excluded CFG body.
  -- Under `--vcgen symexec` the loops of CFG bodies are cut at their headers before call
  -- elimination, so every later phase sees acyclic CFG bodies. The cut rewrites only CFG
  -- bodies, so a structured procedure's unit passes it unchanged.
  let cutCFGLoops := if symExecCFG then [unchangedLabelCexLink cfgLoopElimPipelinePhase] else []
  -- Type checking keeps the type ascriptions, which every later phase sees erased. Every
  -- `assert` is desugared into a `check` and an `assume` right after type checking; no later
  -- phase emits one, so no later phase sees one.
  [unchangedLabelCexLink desugarAssertsPipelinePhase,
    unchangedLabelCexLink eraseAscriptionsPipelinePhase] ++ filterPhases ++
    cfgCheck.map unchangedLabelCexLink ++ cutCFGLoops ++
    [callElimCexLink callElimPipelinePhase,
      termCheckCexLink termCheckPipelinePhase,
      precondElimCexLink (precondElimPipelinePhase options.effectiveContractWF),
      unchangedLabelCexLink seqTotalizePipelinePhase]
    ++ postFilterPhases ++
      [insertLoopInvCexLink insertLoopInvariantAssertsPipelinePhase,
       loopElimCexLink loopElimPipelinePhase]

/-- The program-to-program transform phases that start the verification pipeline, through
    loop elimination: the phases up to type checking (`transformTypeCheckPhases`), then
    `transformLinkedPhases`.

    With `heapApi` enabled, the source elaborator has already supplied the concrete heap
    datatype and operation bodies. They go through ordinary Core type checking. -/
def transformPipelinePhases (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
    List PipelinePhase :=
  transformTypeCheckPhases options moreFns ++ transformLinkedPhases options

/-- Symbolic-evaluation pipeline phase: partially evaluates the program into
    the passive proof-obligation form consumed by obligation extraction.

    Requires `noNondetGuards`, which `NondetElim.nondetElimPipelinePhase` establishes:
    `Core.Statement.eval` rejects a surviving nondeterministic guard. Requires
    `noPrecondsFromFuncs`, so it runs after `precondElim`: it derives the per-constructor axioms
    of recursive functions from their bodies (`generateRecursiveAxioms`), which only
    `precondElim` guards by the functions' preconditions (`PrecondElim.guardRecBody`). Requires
    `noAssertOnlyCheckAssume`, as every VC generator does, so it runs after `desugarAsserts`. -/
def symbolicEvalPipelinePhase
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : PipelinePhase :=
  -- `noBetaRedexes` is the one fact this phase cannot claim: partial-evaluation
  -- inlining introduces redexes. It requires `noLoops`, so the loop facts it
  -- carries forward were established upstream; it preserves rather than
  -- re-establishes them. `noNondetGuards` is not preserved: the output separates
  -- obligations with `ite *`.
  modelPreservingPipelinePhase "symbolicEval" (maintainsIdentPrefixes := true)
    (requires := factSet![.noCFGBodies, .noLoops, .noPrecondsFromFuncs, .noNondetGuards,
                          .typeAnnotated, .noAssertOnlyCheckAssume])
    (establishes := factSet![.noCalls, .staticSingleAssignment, .hasObligationForm,
                             .noProcedureContracts, .noInits])
    -- `closedFunctionBodies`, `groundFunctionBodies`, `typesWellKindedAtDeclared`,
    -- `opsCoreOrMonotyped` and `triggerOpsInTriggers`, which `stringsToSmt` requires after it,
    -- are declared, not proved, like every fact of this phase (`unproved` is all of them).
    -- Believed true: the functions it emits are the program's, with the per-constructor axioms
    -- of recursive functions (`generateRecursiveAxioms`), whose free variables are their
    -- quantified formals and whose constructors are annotated at the `@[cases]` parameter's
    -- datatype instance, so their types are ground and at the declared arities and each
    -- constructor resolves at its annotation; it builds no trigger outside a trigger. Not
    -- `typesWellKinded`: the output keeps the variables of a type a procedure declared locally,
    -- but not the declaration.
    (preserves := factSet![.noCFGBodies, .noLoops, .noLoopInvariants, .noLoopMeasures,
                         .noPrecondsFromFuncs,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered, .onlySmtStrings,
                         .closedFunctionBodies, .groundFunctionBodies, .typesWellKindedAtDeclared, .opsCoreOrMonotyped, .triggerOpsInTriggers])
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
    those symbolic evaluation emits. Like `symbolicEvalPipelinePhase`, it derives recursive
    functions' axioms from their bodies, so it requires `noPrecondsFromFuncs`. -/
def declObligationsPipelinePhase
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : PipelinePhase :=
  modelPreservingPipelinePhase "declObligations" (maintainsIdentPrefixes := true)
    (requires := factSet![.noPrecondsFromFuncs, .typeAnnotated])
    (establishes := factSet![])
    -- `closedFunctionBodies`, `groundFunctionBodies`, `typesWellKindedAtDeclared`,
    -- `opsCoreOrMonotyped` and `triggerOpsInTriggers` are declared for the reason given at
    -- `symbolicEvalPipelinePhase`, whose functions this phase emits the same way; not
    -- `typesWellKinded`, for the same reason. `noAssertOnlyCheckAssume` is declared too: it
    -- keeps every procedure, and each obligation unit it adds is one `check` or `cover`; proved
    -- outside the contract (`declObligations_keeps_noAsserts`).
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants, .noLoopMeasures,
                         .noPrecondsFromFuncs, .noNondetGuards,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered,
                         .noCFGCycles, .onlySmtStrings, .closedFunctionBodies,
                         .groundFunctionBodies, .typesWellKindedAtDeclared, .opsCoreOrMonotyped,
                         .triggerOpsInTriggers, .noAssertOnlyCheckAssume])
    -- The output keeps the input's record and adds the prefixes of the lemmas' obligation
    -- units and `Lambda.callTyVarPrefix`, the type variables evaluation gives a type parameter a
    -- call does not determine when it unfolds a function's body (`LFuncG.instanceSubst`), as in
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
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : List PipelinePhase :=
  [declObligationsPipelinePhase options moreFns, wpPipelinePhase moreFns, ssaPipelinePhase moreFns,
    wpRewriteLoopPipelinePhase moreFns]

/-- Experimental alternative to `symbolicEvalPipelinePhase` (`--vcgen symexec`): obligations by
    symbolic execution on the monadic interpreter (`toSymExecObligationProgram`). Requires the
    facts `SymExec.symExecRequires` lists (built from that list, so the two cannot drift) and,
    as `symbolicEvalPipelinePhase` does, `noPrecondsFromFuncs`, since it derives recursive
    functions' axioms from their bodies (`symExecRuns`), and `noAssertOnlyCheckAssume`, as every
    VC generator does.
    A `policy` (any Lean merge policy) replaces the preset `options.symExecMode` names.

    Its output declares by `init`s the symbols it names merged and assigned values with
    (`SymExec.newEntries`), so it does not establish `noInits`. -/
def symExecPipelinePhase
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default)
    (policy : Option SymExec.MergePolicy := none) : PipelinePhase :=
  -- Its output's procedures are obligation procedures, whose bodies are structured, so it
  -- establishes `noCFGBodies` for the CFG bodies it accepts.
  -- A phase list spells the phase with the merge mode it runs under, unless that is the
  -- default (`merged`), which the bare name selects.
  let spelling := match policy, options.vcgen with
    | none, .symexec .never => "symExec:per-path"
    | none, .symexec (.pathsAbove k) => s!"symExec:merge-above:{k}"
    | _, _ => "symExec"
  let p := modelPreservingPipelinePhase "symExec" (maintainsIdentPrefixes := true)
    (requires := ProgramFactSet.ofList
      (.noPrecondsFromFuncs :: .noAssertOnlyCheckAssume :: SymExec.symExecRequires))
    (establishes := factSet![.noCFGBodies, .staticSingleAssignment, .hasObligationForm,
                             .noProcedureContracts])
    -- `closedFunctionBodies`, `groundFunctionBodies`, `typesWellKindedAtDeclared`,
    -- `opsCoreOrMonotyped` and `triggerOpsInTriggers` are declared for the reason given at
    -- `symbolicEvalPipelinePhase`, whose functions this phase emits the same way; not
    -- `typesWellKinded`, for the same reason.
    (preserves := factSet![.noCalls, .noLoops, .noLoopInvariants, .noLoopMeasures,
                         .noPrecondsFromFuncs,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered, .onlySmtStrings,
                         .closedFunctionBodies, .groundFunctionBodies, .typesWellKindedAtDeclared, .opsCoreOrMonotyped, .triggerOpsInTriggers])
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

/-- What the path explorer's back-links read about one run of its phase from `input` to
    `output`. Each part is computed when first read, and each procedure's run is its own part,
    computed only when a lift reads it. -/
structure SymExecLinkCtx where
  /-- The phase's input. -/
  input : Program
  /-- The input's units, one per structured procedure. -/
  units : Thunk (List (Statements × Procedure × Thunk Unit))
  /-- The input's units grouped by their labels. -/
  byLabels : Thunk (Std.HashMap (List String) (Array (Statements × Procedure × Thunk Unit)))
  /-- The obligation ids of each structured procedure's unit, grouped by label. -/
  holders : Thunk (Std.HashMap String (Array (Nat × String × AssertId Expression)))
  /-- The explorer's run of each procedure, by name, with the run's obligations by check. -/
  runs : Thunk (Std.HashMap String
    (Thunk (SymExec.Result × Std.HashMap String
      (Array (Imperative.MetaData Expression × SymExec.PcTrie)))))
  /-- The metadata of each lemma of the input, by name. -/
  lemmaIds : Thunk (Std.HashMap String (Array (Imperative.MetaData Expression)))
  /-- The output's `assert`s and `cover`s, by label. -/
  checks : Thunk (Std.HashMap String (Array (Imperative.Cmd Expression)))
  /-- The input's checks, indexed to name the input's check of each output check
      (`symExecInputIndex`, `symExecInputId`). -/
  inputIds : Thunk WrittenIndex

/-- The context of the path explorer's back-links for the phase run from `input` to `output`
    (`SymExecLinkCtx`). The runs are the explorer's under the phase's `options`, `moreFns` and
    `policy`; a rerun that fails gives no run. -/
def SymExecLinkCtx.of (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (policy : Option SymExec.MergePolicy) (input output : Program) : SymExecLinkCtx :=
  let units := unitEntries input fun _ _ => ()
  let inputIds := Thunk.mk fun _ => symExecInputIndex input
  { input, units, inputIds
    byLabels := unitEntriesByLabels units
    holders := Thunk.mk fun _ => symbolicEvalCexLink.holdersByLabel
      (symbolicEvalCexLink.unitObligationIds input)
    runs := Thunk.mk fun _ => match symExecRuns options input moreFns policy with
      | .ok (_, rs) => rs.map fun _ r =>
          Thunk.mk fun _ => (r.get,
            SymExec.checkIndex (fun o => (symExecInputId inputIds.get ⟨o.label, o.md⟩).md) r.get)
      | .error _ => {}
    lemmaIds := Thunk.mk fun _ => lemmaIdsByName input
    checks := Thunk.mk fun _ => checkCmdsByLabel output }

/-- The path explorer's phase (`symExecPipelinePhase` at `options`, `moreFns` and `policy`)
    with its back-link: the replaying link of its VC-generation tail with
    `symExecSeedWith`, built at the obligation's id in the explorer's input
    (`symExecUpstream`). The explorer's output gathers every procedure's obligations in the
    obligation procedures, so, as for symbolic evaluation (`symbolicEvalCexLink`), the carrier
    (`RuntimeBackLink.linkedRenaming`) passes up the procedure of the input whose unit holds the
    target's id, when only one does, and the link lifts at that procedure's unit. The explorer
    states a lemma's obligation as the symbolic evaluator does, so the obligation of a lemma of
    the input is mapped to the lemma's declaration check (`symExecLemmaCheck?`), at which the
    link is the direct link, as under `--vcgen symbolic`. What the link reads about the phase's
    run is its context (`SymExecLinkCtx.of`), each part computed once per phase and the
    explorer's run of a procedure only when a lift reads it. The rerun evaluates the same
    declarations of the same input as the phase, so it succeeds whenever the phase does.

    A check of a procedure with a CFG body lifts across the phase to that procedure's bracketed
    CFG instead, by the phase's cross carrier (`CFGSymExecLink.crossLink`, with
    `CFGSymExecLink.crossModelRun` and `CFGSymExecLink.crossRerun`). It reads the solver's model
    at the head of the outcome with the obligation procedure's declarations bound to the
    head's oracle (`symExecHeadEnv`), as the seed does. It reads a context of its
    own (`SymExecLinkCtx.of`) and names a check at the explorer's input by its id there
    (`symExecInputId`). It takes no check with a lemma's id (`symExecLemmaId`, `Holders.isLemma`):
    such a check, a lemma's obligation or one that shares its id, takes the statement lift. -/
def symExecCexLink (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default)
    (policy : Option SymExec.MergePolicy := none) : PipelinePhase :=
  let phase := symExecPipelinePhase options moreFns policy
  { phase with
    buildBackLink := fun input output =>
      let ctx := SymExecLinkCtx.of options moreFns policy input output
      let lemmaCheck := symExecLemmaCheck? ctx.lemmaIds ctx.holders ctx.checks ctx.inputIds
      .linkedRenaming
        (fun t _ => vcTailBuild phase.phase.name true (symExecSeedWith ctx.runs ctx.byLabels) t)
        (fun t _ => match lemmaCheck t with | some id => id.unit | none => [])
        (fun t _ => match lemmaCheck t with
          | some id => .declCheck id
          | none => symExecUpstream ctx.inputIds.get t)
        (fun t _ => symbolicEvalCexLink.sourceProcIn ctx.holders
          (symExecUpstream ctx.inputIds.get t))
    buildCrossLink := some fun input output =>
      let ctx := SymExecLinkCtx.of options moreFns policy input output
      let holders := Thunk.mk fun _ =>
        CFGSymExecLink.Holders.of input (CFGSymExecLink.inIndex ctx.holders)
          (symExecLemmaId ctx.lemmaIds)
      { link := CFGSymExecLink.crossLink phase.phase.name
          (symExecInputId ctx.inputIds.get) holders ctx.runs symExecHeadEnv
        headEnv := symExecHeadEnv
        modelRun := CFGSymExecLink.crossModelRun holders ctx.runs
        rerun := CFGSymExecLink.crossRerun
        lift_eq := fun _ _ _ _ _ _ => rfl } }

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
  -- Each check of its output is a check of its input with entries added for counterexamples
  -- (the incarnation of each variable, `PassiveVCGen.varAtPrefix`, and the source procedure,
  -- `PassiveVC.sourceProcKey`): with those erased, it is the check of the input.
  phase.origin := some fun a =>
    if a.md.any PassiveVC.isCexMdEntry then .of ⟨a.label, PassiveVC.inputMd a.md⟩ else .same
  -- A result resting on a reset at a join (a variable written different lambdas
  -- on different paths) is not about the program, so it is not reported as definite.
  phase.getValidation obligation :=
    if obligationHasLabelPrefix obligation PassiveVCGen.joinResetLabel then
      .modelToValidate (fun _ _ => /- TODO -/ none)
    else .modelPreserving
  -- `noAssertOnlyCheckAssume`, as every VC generator.
  requires := factSet![.noCalls, .noLoops, .typeAnnotated, .noCFGCycles, .noAssertOnlyCheckAssume]
  establishes := factSet![.noCFGBodies, .noLoops, .staticSingleAssignment,
                          .hasObligationForm, .noProcedureContracts]
  -- The obligation procedures declare variables at the types of the program's variables and
  -- state the program's expressions, with Boolean definitions and `assume true`: they write no
  -- string of another carrier, so `onlySmtStrings` is kept.
  -- `closedFunctionBodies`, `groundFunctionBodies`, `typesWellKindedAtDeclared`,
  -- `opsCoreOrMonotyped`, `triggerOpsInTriggers`, which `stringsToSmt` requires after it, are
  -- declared, not proved, like every fact of this phase (`unproved` is all of them). Believed
  -- true: it leaves functions as they are, and its obligation procedures write the types of the
  -- program's variables and `bool`, and its expressions, with no trigger operator outside a
  -- trigger. It does not keep `typesWellKinded`: an obligation procedure keeps the variables of
  -- a type its procedure declared locally, but not the declaration.
  preserves := factSet![.wellFormedCalls, .noCalls, .noPrecondsFromFuncs,
                        .noPolymorphicProcedures, .noPolymorphicLemmas, .noPolymorphicFunctions, .typeAnnotated,
                        .onlySmtStrings, .closedFunctionBodies, .groundFunctionBodies,
                        .typesWellKindedAtDeclared, .opsCoreOrMonotyped, .triggerOpsInTriggers]

/-- The error a run reports when it combines `CELMode.gating` with a phase list whose passive VC
    phase has no counterexample back-link (`celGatingIssue?`). It speaks to the CLI, where
    `--phases` excludes `--vcgen` (`vcgenConflict`), so a run naming `passiveVC` is under
    `--vcgen wp`. A caller of the API with its own phase list may instead set `vcgen` to `usp`
    or `uwp` and take the phase from `Core.nameablePhases`, or wire one it builds with
    `passiveVCGenLink`. -/
def celModeGatingNoBackLinkMessage : String :=
  "--cel-mode gating cannot be used with a --phases list that names passiveVC: a --phases run \
    takes the default --vcgen wp, whose phases do not lift the passive VC phase's \
    counterexamples, so every failure would be reported unknown. Use --vcgen usp or uwp \
    without --phases, or --cel-mode advisory or off."

/-- `celModeGatingNoBackLinkMessage` when `o` asks for `CELMode.gating` on the phase list
    `phases` and a passive VC phase of `phases` has no back-link: one without the passive VC
    phase's cross carrier (`passiveVCCexLink`), such as the bare `passiveVCPipelinePhase` or one
    wired with `noLiftCexLink`, or any passive VC phase outside `--vcgen usp` and `uwp`. A phase
    list resolved by name gets the phase wired (`Core.passiveVCWired`), but under another mode
    the phases around it have that mode's links: its beta reduction does not hand the model to
    the phase's cross carrier (`passiveModelCexLink`), and under `wp` and `symbolic` the phases
    before it have no CFG back-links, so nothing it lifts would be confirmed. `none` for the
    default order of `o` (`phases` is `none`). -/
def VerifyOptions.celGatingIssue? (o : VerifyOptions) (phases : Option (List PipelinePhase)) :
    Option String :=
  let passive := o.vcgen == .usp || o.vcgen == .uwp
  let unlinked (p : PipelinePhase) : Bool :=
    p.phase.name == (passiveVCPipelinePhase .usp []).phase.name &&
      (!passive || p.buildCrossLink.isNone ||
        @PipelinePhase.buildBackLink p ⟨0⟩ { decls := [] } { decls := [] } matches .unavailable _)
  match phases with
  | some ps => if o.celMode == .gating && ps.any unlinked then
      some celModeGatingNoBackLinkMessage else none
  | none => none

/-- The metadata of a check of the passive VC phase's input, read off the check in the phase's
    output: without the entries the phase adds for counterexamples (the incarnation of each
    variable, `PassiveVCGen.varAtPrefix`, and the source procedure, `PassiveVC.sourceProcKey`),
    as the phase's `origin` erases them. -/
def passiveVCInputMd (md : Imperative.MetaData Expression) : Imperative.MetaData Expression :=
  PassiveVC.inputMd md

/-- The id in the passive VC phase's input of the assertion target `t` of its output
    (`passiveVCInputMd` of its metadata); every other target is kept. -/
def passiveVCUpstream : Target → Option String → Target
  | .assert a, _ => .assert { a with md := passiveVCInputMd a.md }
  | t, _ => t

/-- The units of the structured procedures of the passive VC phase's input, each with the
    phase's passification recomputed on its procedure (`PassiveVC.seedPlan`, avoiding the names
    the phase avoids: those of the input, `PassiveVC.programNames`, and `reserved`), each
    computed once per phase, on first use. An obligation unit, which the phase keeps as it is,
    has none. -/
def passiveSeedUnits (reserved : List String) (input : Program) :
    Thunk (List (Statements × Procedure × Thunk (Option PassiveVC.SeedPlan))) :=
  let avoid := Thunk.mk fun _ => PassiveVC.programNames input ++ reserved
  unitEntries input fun q _ =>
    if WP.isObligationUnit q then none else PassiveVC.seedPlan avoid.get q

/-- The incoming outcome prepared for the passive VC phase's input unit `st`, for the
    obligation `a`, given the input's units with the phase's passification recomputed on each
    (`passiveSeedUnits`): when the head of `o` is a run of statements (`.stmts`), which the
    phase's output gives at an obligation procedure's unit, and the phase's passification of
    the procedure of `st` is known, the head is replaced by a
    lone slice whose store holds the parameters' values on entry, and the `old` copies of the
    in-out ones (`symEvalWithOlds`), and whose oracle holds the values of the procedure's
    nondeterministic steps along the model's path to the check (`PassiveVC.passiveSeedW`). The
    model is the head's run of its unit: the values its `init`s bind (`WP.initValsW`), else its
    store. The store keeps only closed values (`closedPart`). Otherwise `o` itself. The
    evaluations are metered from `work` steps; also returns the steps left.

    A procedure with a CFG body has no unit here (`unitEntries`): a check it holds lifts across
    the phase to its bracketed CFG instead, by the phase's cross carrier (`PassiveVC.crossLink`). -/
def passiveSeedHead
    (units : Thunk (List (Statements × Procedure × Thunk (Option PassiveVC.SeedPlan))))
    (a : Imperative.AssertId Expression) (st : Statements)
    (o : BackLinkOutcome Expression Command) (work : Nat) :
    BackLinkOutcome Expression Command × Nat :=
  match o.chain.head?, unitEntryOf? units st with
  | some h, some (proc, plan) =>
    match h.cfg, plan.get with
    | .stmts lay env, some plan =>
      let (vals, work) :=
        (WP.initValsW replayFuelGuess env.factory lay env.store.get h.oracle).run work
      let val : CoreIdent → Option Expression.Expr := fun x =>
        (vals.lookup x).orElse fun _ => env.store.get x
      match (PassiveVC.passiveSeedW replayFuelGuess plan env.factory proc a val).run work with
      | (some (pv, oracle), left) =>
        (seedHead (fun _ => (closedPart fun y => (symEvalWithOlds proc pv).lookup y |>.join,
          oracle)) o, left)
      | (none, left) => (o, left)
    | _, _ => (o, work)
  | _, _ => (o, work)

/-- The statement back-link of the passive VC phase named `name` (`passiveVCCexLink`), from its
    input: the replaying link (`vcTailBuild`) with the seed `passiveSeedHead`, built at the
    obligation's id in the phase's input (`passiveVCUpstream`). The seed and the replay share
    the phase's share of the lift's work budget, in sequence. -/
def passiveVCBuild [LiftWorkBudget] (name : String) (reserved : List String)
    (input _output : Program) : RuntimeBackLink :=
  let units := passiveSeedUnits reserved input
  .linked (fun t _ π => vcTailBuild name true (passiveSeedHead units) t π)
    (upstreamTarget := passiveVCUpstream)

/-- The passive VC phase's back-link (`--vcgen usp/uwp`), the first phase of their
    VC-generation tail: `passiveVCBuild` for a check of a structured procedure. The phase keeps each
    procedure's name, so the name passed up from downstream is the obligation's procedure.
    `reserved` are the names of the functions given outside the program, which the phase's
    names avoid (`wpReserved`). It replays at every target (`ReplaysAt.always`).

    A check of a procedure with a CFG body lifts across the phase to that procedure's bracketed
    CFG instead, by the phase's cross carrier (`PassiveVC.crossLink`): the run the solver's model
    gives along its path through the phase's passive form of the procedure
    (`PassiveVC.modelRun`, from the model the phase after it puts in the head's store,
    `passiveModelCexLink`), rerun at that CFG (`CFGSymExecLink.crossRerun`). It reads a context
    of its own (`PassiveVC.CrossCtx.of`), and names a check at the phase's input by
    `passiveVCInputMd` of its metadata. Reading the run off the model and the rerun share the
    crossing's share of the lift's work budget, in sequence. -/
def passiveVCCexLink (phase : PipelinePhase) (reserved : List String) : PipelinePhase :=
  { phase with
    buildBackLink := passiveVCBuild phase.phase.name reserved
    buildCrossLink := some fun input _ =>
      let index := Thunk.mk fun _ =>
        symbolicEvalCexLink.holdersByLabel (symbolicEvalCexLink.unitObligationIds input)
      let ctx := PassiveVC.CrossCtx.of input (CFGSymExecLink.inIndex index)
        (Thunk.mk fun _ => PassiveVC.programNames input ++ reserved)
      { link := PassiveVC.crossLink phase.phase.name
          (fun a => { a with md := passiveVCInputMd a.md }) ctx
        modelRun := PassiveVC.modelRun ctx
        rerun := CFGSymExecLink.crossRerun
        lift_eq := fun _ _ _ _ _ _ => rfl }
    replaysAt := fun _ _ => .always }

/-- The incoming outcome with the store of its head's environment holding the values the
    `init`s of the head's unit bind along the head's oracle (`WP.initValsW`, metered from `work`
    steps), else the store's own, keeping only closed values (`closedPart`), and the head's
    oracle kept; also the steps left. Under passive VC generation those `init`s declare the
    obligation's incarnations, so the store then holds the solver's model, as the passive VC
    phase's cross carrier reads it (`CFGCross.modelRun`). -/
def passiveModelHead (_ : Imperative.AssertId Expression) (_ : Statements)
    (o : BackLinkOutcome Expression Command) (work : Nat) :
    BackLinkOutcome Expression Command × Nat :=
  match o.chain.head? with
  | some h =>
    match h.cfg with
    | .stmts lay env =>
      let (vals, left) :=
        (WP.initValsW replayFuelGuess env.factory lay env.store.get h.oracle).run work
      (seedHead (fun env => (closedPart fun y => (vals.lookup y).orElse fun _ => env.store.get y,
        h.oracle)) o, left)
    | _ => (o, work)
  | none => (o, work)

/-- The back-link of the phase right after the passive VC phase (`betaReduce`): the carrying
    link of the VC-generation tail (`vcTailBuild` without replay, as `headOnlyCexLink`), with
    the seed `passiveModelHead`, which puts the model in the head's store for the passive VC
    phase's cross carrier. Its seed evaluates at an assertion, so unlike `headOnlyCexLink` it
    runs metered work at every target (`ReplaysAt.always`). -/
def passiveModelCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun _ _ =>
      .linked (fun t _ π => vcTailBuild phase.phase.name false passiveModelHead t π)
    replaysAt := fun _ _ => .always }

/-- The phases of `passiveVCGenPhases` after type checking and before the passive VC phase: the
    erasure of type ascriptions, the procedure filters, CFG loop elimination, call elimination, the termination check,
    precondition elimination, the rewrite of checked sequence operations, the invariant and
    measure assertions, loop elimination, opaque type parameters, monomorphization,
    simplification and the declaration phase. -/
def passiveVCGenMiddle (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : List PipelinePhase :=
  let (filterPhases, postFilterPhases) := procedureFilterPhases options
  -- Every `assert` is desugared into a `check` and an `assume` right after type checking, as in
  -- the default order (`transformLinkedPhases`).
  [desugarAssertsPipelinePhase, eraseAscriptionsPipelinePhase] ++ filterPhases ++
    -- CFG loop elimination comes before call elimination, so that the program its
    -- validation replays a model through still has its calls, whose callees replay runs.
    [cfgLoopElimPipelinePhase, callElimPipelinePhase, termCheckPipelinePhase,
     precondElimPipelinePhase options.effectiveContractWF, seqTotalizePipelinePhase] ++
    postFilterPhases ++
    [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
     genOpaqueTypeParamsPipelinePhase,
     monomorphizeFunctionsPipelinePhase,
     simplifyPhase,
     declObligationsPipelinePhase options moreFns]

/-- The phases `--vcgen uwp/usp` runs, in place of the whole default order: type
    checking, the desugaring of `assert`s and the procedure filters of `transformPipelinePhases`
    (the second filter
    after precondition elimination); CFG loop elimination, which cuts the loops of CFG
    bodies at their headers; call elimination; the termination check,
    precondition elimination and the rewrite of checked sequence operations to their
    total twins; the invariant and measure assertions and loop
    elimination of structured bodies (a CFG body is left to the CFG phase); opaque
    type parameters and function monomorphization; simplification, which unfolds calls of
    recursive functions on values as in the default order (`simplifyPhase`);
    the declaration phase, which builds the lemmas' obligation units; the passive VC
    phase; beta reduction and lambda lifting. Structured and CFG bodies are both accepted. -/
def passiveVCGenPhases (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : List PipelinePhase :=
  -- Every phase after `typeCheck` keeps the expressions it annotates annotated.
  let before := [typeCheckPipelinePhase options (moreFns := moreFns)] ++
    passiveVCGenMiddle options moreFns
  before ++
    [passiveVCPipelinePhase options.vcgen (before.flatMap (·.phase.validationPrefixes)),
     betaReducePipelinePhase, lambdaLiftPipelinePhase moreFns]

/-- The back-link wiring of a phase of `wpVCGenPhases` under the factory extension `moreFns`, by
    its name: `declObligationsCexLink` for the declaration phase, `wpCexLink` for the WP phase,
    `ssaCexLink` for the SSA phase, `initErasureCexLink` for the rewrite loop, the direct link for
    any other phase. -/
def wpVCGenLink (moreFns : @Lambda.Factory CoreLParams)
    (phase : PipelinePhase) : PipelinePhase :=
  if phase.phase.name == declObligationsPipelinePhase.phase.name then
    declObligationsCexLink phase
  else if phase.phase.name == wpPipelinePhase.phase.name then wpCexLink phase (wpReserved moreFns)
  else if phase.phase.name == ssaPipelinePhase.phase.name then ssaCexLink phase moreFns
  else if phase.phase.name == wpRewriteLoopPipelinePhase.phase.name then initErasureCexLink phase
  else withDirectCexLink phase

/-- The back-link wiring of a phase of `passiveVCGenPhases` after type checking, under the
    factory extension `moreFns`, by its name, as under `--vcgen wp` (`wpVCGenLink`):
    `declObligationsCexLink` for the declaration phase, `passiveVCCexLink` for the passive VC
    phase, `passiveModelCexLink` for the phase after it (beta reduction, which puts the model in
    the head's store for the passive VC phase's cross carrier), `headOnlyCexLink` for lambda
    lifting. Before VC generation each phase has its link in the default orders
    (`transformLinkedPhases`, then the segment of `preSymbolicEvalPipelinePhases`): the phases
    that insert or rewrite checks map an inserted check back to what it checks
    (`callElimCexLink`, a callee's precondition at a call; `precondElimCexLink`, an operator's
    precondition; `insertLoopInvCexLink` and `loopElimCexLink`, a loop invariant);
    `unchangedLabelCexLink` for the desugaring of `assert`s, ascription erasure, CFG loop
    elimination and the rewrite to total sequence operations; `segmentTopCexLink` for opaque
    type parameters, which replays at the input with its generic functions, and
    `segmentInnerCexLink` for monomorphization and simplification, which pass the head up to
    it. The procedure filters and the termination
    check have the direct link (`withDirectCexLink`), not their certificates'
    (`filterProceduresCexLink`, `termCheckCexLink`): those are valid only at a level whose
    phase keeps the unit (`level_filter`, `level_termCheck`), and the direct link is valid at
    every unit pair, which is what the proof of this order uses (`levelsOKT_ofAny`). -/
def passiveVCGenLink (moreFns : @Lambda.Factory CoreLParams) (phase : PipelinePhase) :
    PipelinePhase :=
  if phase.phase.name == desugarAssertsPipelinePhase.phase.name then unchangedLabelCexLink phase
  else if phase.phase.name == eraseAscriptionsPipelinePhase.phase.name then
    unchangedLabelCexLink phase
  else if phase.phase.name == cfgLoopElimPipelinePhase.phase.name then unchangedLabelCexLink phase
  else if phase.phase.name == seqTotalizePipelinePhase.phase.name then unchangedLabelCexLink phase
  else if phase.phase.name == genOpaqueTypeParamsPipelinePhase.phase.name then
    segmentTopCexLink phase
  else if phase.phase.name == monomorphizeFunctionsPipelinePhase.phase.name then
    segmentInnerCexLink phase
  else if phase.phase.name == simplifyPhase.phase.name then segmentInnerCexLink phase
  else if phase.phase.name == callElimPipelinePhase.phase.name then callElimCexLink phase
  else if phase.phase.name == (precondElimPipelinePhase).phase.name then precondElimCexLink phase
  else if phase.phase.name == insertLoopInvariantAssertsPipelinePhase.phase.name then
    insertLoopInvCexLink phase
  else if phase.phase.name == loopElimPipelinePhase.phase.name then loopElimCexLink phase
  else if phase.phase.name == declObligationsPipelinePhase.phase.name then
    declObligationsCexLink phase
  else if phase.phase.name == (passiveVCPipelinePhase .usp []).phase.name then
    passiveVCCexLink phase ((wpReserved moreFns).map (·.name))
  else if phase.phase.name == betaReducePipelinePhase.phase.name then passiveModelCexLink phase
  else if phase.phase.name == (lambdaLiftPipelinePhase moreFns).phase.name then
    headOnlyCexLink phase
  else withDirectCexLink phase

/-- The phases that run between `transformPipelinePhases` and `symbolicEvalPipelinePhase`:
    replace procedure and lemma type parameters by opaque types, monomorphize functions,
    simplify, and eliminate nondeterminism. -/
def preSymbolicEvalPipelinePhases : List PipelinePhase :=
  [genOpaqueTypeParamsPipelinePhase,
   monomorphizeFunctionsPipelinePhase,
   simplifyPhase,
   NondetElim.nondetElimPipelinePhase]

/-- The runtime link of `stringsToSmtCexLink`, at a target of the procedure `n`: the
    unchanged-unit certificates where `unch` reports the unit of `n` unchanged, and otherwise the
    empty outcome. -/
def stringsToSmtBuild [LiftWorkBudget] (unch : Option String → Bool) (name : String) :
    Target → Option String → (String → Option Procedure) → BackLink Expression Command Command
  | t, n, π =>
    if !unch n then { name, lift := fun _ _ => .empty } else unchangedUnitTargetLink π name t

/-- The wiring of `stringsToSmt`. On a program with no string of another carrier
    (`Program.onlySmtStrings`) the phase returns its input, so the unchanged-unit certificates
    transfer every claim (`unchangedUnitTargetLink`). On any other program they transfer the
    claims of a procedure whose unit the phase left unchanged (one with no non-SMT string and no
    check flagged possibly unconstrained, which the phase keeps as it is), and the link lifts
    nothing elsewhere: there the model is over the output, where a string of another carrier is
    an SMT-LIB string, and the store would have to be decoded (each value mapped back through
    the encoding, a value outside its image refused) before a replay of the input were a run of
    the source. The link implements no such decoding, so a counterexample of a rewritten unit
    stops here and its obligation reads unknown under gating, never a wrong fail, in every
    `--vcgen` mode. Which units the phase changed is computed once (`changedUnitNames`).

    A unit is a procedure's body only, so a replay of an unchanged unit still reads the values
    of bodiless functions and constants from the model, which satisfies the translated axioms.
    The link rests on the phase changing no axiom's models except where it flags every check of
    the program possibly unconstrained (an axiom that reaches a value the range constraints do
    not, `Core.StringsToSmt.programUnconstrained`): then no procedure is kept as it is, and no
    claim is confirmed. -/
def stringsToSmtCexLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with
    buildBackLink := fun input output =>
      if input.onlySmtStrings then
        .linked (stringsToSmtBuild (fun _ => true) phase.phase.name)
      else
        let changed := Thunk.mk fun _ => changedUnitNames input output
        .linked (stringsToSmtBuild (·.any (unchangedIn changed)) phase.phase.name)
    replaysAt := fun _ _ => .notAtAssert }

/-- The phases of the default order under `options` up to and including type checking, which
    run before `coreLinkedPhases` without back-link carriers (`splitAfterTypeCheck`): under `usp`
    and `uwp`, the first passive phase (type checking), otherwise `transformTypeCheckPhases`. -/
def coreTypeCheckPhases
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : List PipelinePhase :=
  match options.vcgen with
  | .usp | .uwp => ((passiveVCGenPhases options moreFns).take 1).map noLiftCexLink
  | .symbolic | .wp | .symexec _ | .leanComp | .leanStep => transformTypeCheckPhases options moreFns

/-- The pipeline phases that follow the leading phases up to type checking
    (`coreTypeCheckPhases`), with the statement back-links the lift composes, and no back-link
    for CFG bodies (`coreLinkedPhases` adds those): the program-to-program transforms, the
    transforms before VC generation, and the VC generation phases of `options.vcgen`. Under
    `--vcgen wp`, the default, these are the declaration, WP and SSA phases, the rewrite loop and
    beta reduction. Under `--vcgen symexec`, they are symbolic execution and beta reduction,
    with no common subexpression elimination: the explorer names large and merged values itself.
    Under `--vcgen symbolic`, they are symbolic evaluation, beta reduction and common
    subexpression elimination; CSE runs after symbolic evaluation to extract common
    subexpressions introduced by partial evaluation inlining; it is model-preserving (a pipeline
    that omits it is still sound, though solver outcomes may differ on individual obligations).
    Under `--vcgen symexec` and `--vcgen wp`, contextual rewriting (`contextualRewritePhase`)
    follows `betaReduce`; `--vcgen symbolic`, `usp` and `uwp` do not run it. Under `--vcgen usp`
    and `uwp`, they are the passive VC order after type checking (`passiveVCGenPhases`), wired by
    `passiveVCGenLink`: the passive VC phase replays the model's run at its input
    (`passiveVCCexLink`), and each phase before it has its link in the other orders, but for
    the procedure filters and the termination check, which have the direct link
    (`withDirectCexLink`). Every order ends with `stringsToSmt`, after
    `separateVarNames`. -/
@[nospecialize]
def coreStatementLinkedPhases
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : List PipelinePhase :=
  -- A variable may shadow a function, but obligation extraction and the SMT encoding put
  -- both in one namespace: the last phase renames such variables apart (`varsNotFunctions`).
  match options.vcgen with
  | .usp | .uwp =>
    ((passiveVCGenPhases options moreFns).drop 1).map (passiveVCGenLink moreFns)
      ++ [unchangedLabelCexLink separateVarNamesPipelinePhase,
          stringsToSmtCexLink stringsToSmtPipelinePhase]
  -- The Lean modes run no VC generation phase (`Strata.Core.verifyProgram`).
  | .symbolic | .wp | .symexec _ | .leanComp | .leanStep =>
    transformLinkedPhases options
      ++ preSymbolicEvalPipelinePhases.map (fun phase =>
          if phase.phase.name == NondetElim.nondetElimPipelinePhase.phase.name then
            nondetElimCexLink phase
          else if phase.phase.name == genOpaqueTypeParamsPipelinePhase.phase.name then
            segmentTopCexLink phase
          else if phase.phase.name == monomorphizeFunctionsPipelinePhase.phase.name then
            segmentInnerCexLink phase
          else if phase.phase.name == simplifyPhase.phase.name then segmentInnerCexLink phase
          else withDirectCexLink phase)
      ++ (match options.vcgen with
          -- No CSE: the path explorer names merged values at joins and large assigned values
          -- at assignments (`SymExec.nameValue`), so its obligations share those values by
          -- name, and its output declares the names, which CSE's `noInits` excludes.
          | .symexec _ =>
            [symExecCexLink options moreFns,
              headOnlyCexLink betaReducePipelinePhase,
              headOnlyCexLink contextualRewritePhase,
              headOnlyCexLink (lambdaLiftPipelinePhase moreFns)]
          | .symbolic =>
            [symbolicEvalCexLink (symbolicEvalPipelinePhase options moreFns),
              headOnlyCexLink betaReducePipelinePhase,
              headOnlyCexLink commonSubexprElimPhase,
              headOnlyCexLink (lambdaLiftPipelinePhase moreFns)]
          -- CSE requires `noInits`, which the SSA phase does not establish. The rewrite loop
          -- beta-reduces procedure bodies; `betaReducePipelinePhase` reduces the other
          -- declarations (function bodies, axioms).
          | .wp => (wpVCGenPhases options moreFns).map (wpVCGenLink moreFns)
                     ++ [headOnlyCexLink betaReducePipelinePhase,
                         headOnlyCexLink contextualRewritePhase,
                         headOnlyCexLink (lambdaLiftPipelinePhase moreFns)]
          | .usp | .uwp | .leanComp | .leanStep => [])
      -- The renaming keeps every label: the certificate on a unit it leaves unchanged, the
      -- direct link on a unit it renamed.
      ++ [unchangedLabelCexLink separateVarNamesPipelinePhase,
          -- Every string of a carrier other than SMT-LIB's written as an SMT-LIB string, last, so
          -- that no phase rewrites the strings it writes or the uninterpreted functions it reads
          -- terms through. On a program with no such string it changes nothing.
          stringsToSmtCexLink stringsToSmtPipelinePhase]

/-- The factory a CFG rerun uses for the incoming head's factory `F`: `F` extended by the
    functions `fns` (`extendReplayFactory`) and by Core's built-in functions it does not name,
    as the statement lane extends it at the input of `genOpaqueTypeParams` (`segmentTopBuild`).
    It keeps `F`'s definition for a name `F` has, and adds a function of `fns` only for a name
    `F` lacks. The soundness theorems do not relate it to the type-checked program's functions:
    a claim's factory is the one its reruns used. -/
def cfgReplayFactory (fns : Thunk (List (Lambda.LFunc CoreLParams)))
    (F : @Lambda.Factory CoreLParams) : @Lambda.Factory CoreLParams :=
  (extendReplayFactory fns.get F).append Core.Factory.toArray

/-- The factory a CFG rerun at the input `input` of a phase uses for the incoming head's factory,
    when the phase's link extends it: `cfgReplayFactory` with the input's functions. -/
def cfgInputReplayFactory (input : Program) :
    @Lambda.Factory CoreLParams → @Lambda.Factory CoreLParams :=
  cfgReplayFactory (Thunk.mk fun _ => input.replayFunctions)

/-- The CFG back-link, under `--vcgen symexec`, of the phase named `name` (`CFGLinks`). A phase
    before symbolic execution keeps a CFG procedure a CFG procedure: the procedure filters, loop
    elimination, the invariant assertions, nondeterminism elimination and the termination check
    get the identity where they left the procedure's bracketed CFG unchanged and the direct link
    elsewhere (`CFGLinks.unchangedOrDirectCexLink`); precondition
    elimination, CFG loop elimination and call elimination get their own links
    (`CFGLinks.precondElimCexLink`, `CFGLinks.loopElimCexLink`, `CFGLinks.callElimCexLink`);
    any other phase gets the direct link with the head's factory extended by its input's
    functions and Core's built-in functions (`CFGLinks.directCexLinkWith`,
    `cfgInputReplayFactory`), since its input may call functions the factory below it lacks,
    such as the generic functions monomorphization specializes. Symbolic execution lifts across
    to CFG bodies with its cross carrier, and the phases after it lift statement outcomes only,
    so these phases get no CFG back-link (`unavailable`). Each rerun of a link runs within the
    work budget of the `LiftWorkBudget` instance. -/
@[nospecialize]
def symExecCFGLinkOf [LiftWorkBudget] (name : String) : Program → Program → CFGBackLink :=
  let after := [(symExecPipelinePhase).phase.name, betaReducePipelinePhase.phase.name,
    contextualRewritePhase.phase.name, (lambdaLiftPipelinePhase).phase.name,
    separateVarNamesPipelinePhase.phase.name, stringsToSmtPipelinePhase.phase.name]
  let unchanged := [(filterProceduresPipelinePhase []).phase.name,
    loopElimPipelinePhase.phase.name, insertLoopInvariantAssertsPipelinePhase.phase.name,
    NondetElim.nondetElimPipelinePhase.phase.name, termCheckPipelinePhase.phase.name]
  if after.contains name then fun _ _ => CexLift.RuntimeLink.unavailable name
  else if unchanged.contains name then CFGLinks.unchangedOrDirectCexLink name
  else if name == (precondElimPipelinePhase).phase.name then CFGLinks.precondElimCexLink name
  else if name == cfgLoopElimPipelinePhase.phase.name then CFGLinks.loopElimCexLink name
  else if name == callElimPipelinePhase.phase.name then CFGLinks.callElimCexLink name
  else fun input _ => CFGLinks.directCexLinkWith (cfgInputReplayFactory input) name input

/-- The phase with its CFG back-link under `--vcgen symexec`, `usp` and `uwp`
    (`symExecCFGLinkOf`). Its statement back-link and its transform are the phase's. Under `usp`
    and `uwp`, the passive VC phase takes the place of symbolic execution: its cross carrier is
    the one the lift crosses at (`splitAtCross`), so its own CFG back-link, and those of the
    phases after it, are never used. -/
def withSymExecCFGLink (phase : PipelinePhase) : PipelinePhase :=
  { phase with buildCFGBackLink := symExecCFGLinkOf phase.phase.name }

/-- The pipeline phases that follow the leading phases up to type checking
    (`coreTypeCheckPhases`), whose counterexample back-links the lift composes
    (`coreStatementLinkedPhases`). Under `--vcgen symexec`, each also has its back-link for CFG
    bodies (`withSymExecCFGLink`), so a check of a procedure with a CFG body lifts to that
    procedure: symbolic execution's cross carrier takes it across to the procedure's bracketed
    CFG, and the CFG back-links of the phases before it take it up to the program type checking
    returns. Under `--vcgen usp` and `uwp` the phases have the same CFG back-links, and the
    passive VC phase's cross carrier (`passiveVCCexLink`, `PassiveVC.crossLink`) takes a check of
    a procedure with a CFG body across instead. Under any other VC generator no phase has a CFG
    back-link. -/
def coreLinkedPhases
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : List PipelinePhase :=
  match options.vcgen with
  | .symexec _ | .usp | .uwp => (coreStatementLinkedPhases options moreFns).map withSymExecCFGLink
  | _ => coreStatementLinkedPhases options moreFns

/-- The steps the VC check of a model of the obligation labelled `label` starts from, the share
    of its lift's own stage: `liftShare options.liftWorkBudget k`, `k` the number of linked phases
    that lift replays at (`VerifyOptions.liftStageCounts`). For options without those counts (those
    of a back end a caller builds before the verifier runs the pipeline, `verifyPipeline`'s
    `solver`) and for a label the counts miss, `k` is the number of linked phases of the default
    order (`coreLinkedPhases`), which no lift through that order exceeds. -/
abbrev VerifyOptions.vcCheckWork (options : VerifyOptions) (label : String) : LiftWorkBudget :=
  liftShare options.liftWorkBudget <| match options.liftStageCounts.bind (·.get[label]?) with
    | some k => k.get
    | none => (coreLinkedPhases options).length

/-- The full pipeline phases for program-to-program transforms, including
    type checking, symbolic evaluation, and common subexpression elim: the phases up to
    type checking (`coreTypeCheckPhases`), then the linked phases (`coreLinkedPhases`). -/
def corePipelinePhases
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : List PipelinePhase :=
  coreTypeCheckPhases options moreFns ++ coreLinkedPhases options moreFns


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
    this package until it adds the phase; that requirement is added once they have.

    `onlySmtStrings` is absent although the SMT encoder encodes only SMT-LIB's strings: every
    default order ends with `stringsToSmt`, which writes the strings of the other carriers as
    SMT-LIB strings (`corePipelinePhases`), and on a pipeline that does not run it the encoder
    refuses each obligation over another carrier's string (`noStrEncoding`), among them those
    holding a term the phase keeps as it is, so such an obligation gets an encoding error, never
    a verdict. Requiring the fact would refuse every pipeline that does not end with the
    phase, those built outside this package included. -/
def backEndRequiredFacts : ProgramFactSet :=
  factSet![.noCFGBodies, .noCalls, .noLoops, .staticSingleAssignment,
           .noBetaRedexes, .noLambdas, .noPrecondsFromFuncs, .hasObligationForm,
           .noProcedureContracts,
           .noPolymorphicProcedures, .noPolymorphicFunctions,
           .typeAnnotated]

/-- The first procedure of `p` with a clause generated from a `spec separation(h)` block
    (`Core.SeparationSpec.isSeparationSpecMd`), among the procedures `targets` names and their
    transitive callees when `targets` is given (`proceduresToVerify`, read only with the default
    phase list, whose filter keeps exactly those procedures, as `FilterProcedures` does). Such a
    contract is proved in Lean: the SMT back end does not decide it, and a caller would assume
    it unchecked. -/
def separationSpecProc? (p : Program) (targets : Option (List String) := none) :
    Option String :=
  let selected : String → Bool := match targets with
    | none => fun _ => true
    | some ps =>
      let kept := ps ++ p.toProcedureCG.getAllCalleesClosure ps
      fun n => kept.contains n
  p.decls.findSome? fun d => match d with
    | .proc proc _ =>
      let name := CoreIdent.toPretty proc.header.name
      if selected name && (proc.spec.preconditions.toList ++ proc.spec.postconditions.toList).any
          (SeparationSpec.isSeparationSpecMd ·.2.md) then some name else none
    | _ => none

/-- The refusal of a program whose procedure `proc` has a `spec separation(h)` contract. -/
def separationUnsupported (proc : String) : String :=
  s!"❌ Unsupported: procedure '{proc}' has a `spec separation(h)` contract. The SMT verifier \
    does not support separation logic; prove such contracts in Lean \
    (`Core.Logic.Separation`)."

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
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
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
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : List AbstractedPhase :=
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
  let isSat : SMT.Result → Bool
    | .sat _ => true
    | _ => false
  { o with satisfiabilityProperty := demote o.satisfiabilityProperty,
           validityProperty := demote o.validityProperty,
           prunedSat := o.prunedSat || isSat o.satisfiabilityProperty ||
             isSat o.validityProperty }

/-- Whether the solver answered `sat` to a query pruning dropped axioms from: the answer refutes
    only the pruned query. Read from `prunedSat`, which an incremental session's outcome carries,
    and from the solver log, where a check that adjusted the answer before pruning's demotion
    (the VC check) leaves the raw `sat`. -/
def VCOutcome.isPrunedSat (o : VCOutcome) : Bool :=
  o.axiomsDropped && (o.prunedSat || o.solverLog.any (·.any fun l =>
    (l.phase == "solver.sat" || l.phase == "solver.val") && l.result matches .sat _))

/-- The outcome of a query from which pruning dropped the axioms `dropped`.
    When any were dropped, whatever the pruning mode, it is marked and
    reported as `withAxiomsDropped` says. -/
def VCOutcome.afterPruning (dropped : List String) (o : VCOutcome) : VCOutcome :=
  { o with axiomsDropped := o.axiomsDropped || !dropped.isEmpty }.withAxiomsDropped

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

/-! ## VC-level model validation (the "VC check")

Checks whether a solver model satisfies the obligation's own path condition and goal,
evaluated at the `LExpr` level by the fuel-bounded evaluator `evalBounded`
(`runVCCheck`). It runs before the reconstruction gate (`applyReconstructionVerdict`). -/

/-- Apply a VC verdict to the SMT result for one check.

    Only a model confirmed satisfying is reported as sat:
    - `genuine` → keep `.sat m`, or promote `.unknown (some m)` → `.sat m`;
    - `spurious` / `cantValidate` → demote `.sat m` → `.unknown (some m)`; a
      candidate `.unknown (some m)` stays as it is.
    Any other result (`.unsat`, `.unknown none`, `.err`) is returned unchanged —
    there is no model to validate. -/
def applyVCVerdict (verdict : CEValidationVerdict String) (r : SMT.Result) : SMT.Result :=
  match verdict, r with
  | .genuine, .sat m => .sat m
  | .genuine, .unknown (some m) => .sat m
  | .spurious, .sat m => .unknown (some m)
  | .cantValidate _, .sat m => .unknown (some m)
  | _, other => other

/-- The reconstruction gate on one solver result, given whether the lift's outcome is `Fail`
    (`fail`, of a statement or a CFG outcome): a confirmed `Fail` with no reason to demote it
    keeps `.sat m` and promotes `.unknown (some m)` to `.sat m`; anything else demotes `.sat m`
    to `.unknown (some m)`. Results without a model are unchanged. -/
def failGate (fail confirms : Bool) (r : SMT.Result) (demotion : Option String := none) :
    SMT.Result :=
  if fail && confirms && demotion.isNone then
    match r with
    | .sat m => .sat m
    | .unknown (some m) => .sat m
    | other => other
  else
    match r with
    | .sat m => .unknown (some m)
    | other => other

/-- The reconstruction gate on one solver result: only a `Fail` outcome licenses
    `sat`.

    The runtime `Fail` verdict is `BackLinkOutcome.isFail` — a claim with no
    unconfirmed slices before it — which on a valid outcome is exactly the `Fail`
    predicate "the claimed slice starts at the top of the source unit"
    (`ValidOutcome.fail_iff_isFail`).  A `Fail` outcome whose replay `confirms` the
    counterexample (`liftConfirmsOf`) keeps `.sat m` and promotes `.unknown (some m)` to
    `.sat m` (a witness replayed at the source is stronger evidence than whatever made an earlier
    gate unsure), unless the lift gives a reason not to report it confirmed (`demotion`,
    `VCResult.liftDemotion`).  Every other outcome, an unconfirmed or demoted `Fail` included,
    demotes `.sat m` to `.unknown (some m)`, keeping the model for display.  Results without a
    model (`.unsat`, `.unknown none`, `.err`) are unchanged. -/
def reconstructionGate (outcome : BackLinkOutcome Expression Command) (confirms : Bool)
    (r : SMT.Result) (demotion : Option String := none) : SMT.Result :=
  failGate outcome.isFail confirms r demotion

/-- The reconstruction gate (`failGate`) applied to the property of an obligation whose `sat`
    the replay witnesses, given whether the lift's outcome is `Fail` (`fail`): the
    satisfiability check of a cover, the validity check of any other property. -/
def applyFailVerdict (property : PropertyType) (fail confirms : Bool) (o : VCOutcome)
    (demotion : Option String := none) : VCOutcome :=
  if property == .cover then
    { o with satisfiabilityProperty := failGate fail confirms o.satisfiabilityProperty demotion }
  else
    { o with validityProperty := failGate fail confirms o.validityProperty demotion }

/-- Apply the counterexample-**reconstruction** outcome to an obligation's verdict.

    A solver `sat` reaches the user as a failing assert (`Fail`) or a satisfied cover
    (`✅`) only when the counterexample reconstructed and replayed to the source
    obligation (a `Fail` outcome).  The gate (`reconstructionGate`) is applied to the one
    property whose `sat` the replay witnesses:

    * an **assert** (every property other than `.cover`): the replay witnesses the
      assertion *failing*, i.e. a model of `P ∧ ¬Q`, so only `validityProperty` is
      gated;
    * a **cover**: the replay witnesses the cover being *reached with its condition
      true*, i.e. a model of `P ∧ Q`, so only `satisfiabilityProperty` is gated.  A
      cover's `validityProperty` is never touched: a satisfying witness is no evidence
      that the condition can be false.

    It runs after `applyVCVerdict`, so the gates ask successively stronger questions
    about the same model: does the solver claim a model (`SMT.Result`), does that
    model satisfy the obligation's own VC (`applyVCVerdict`), and is it reproducible in
    the source program (here).  An obligation with no reconstruction inputs gets the
    empty outcome, so its `sat` is demoted. `confirms` is whether a replay confirms the
    counterexample (`liftConfirmsOf`), and `demotion` the reason, if any, not to
    report it confirmed (`VCResult.liftDemotion`). -/
def applyReconstructionVerdict (property : PropertyType)
    (outcome : BackLinkOutcome Expression Command) (confirms : Bool) (o : VCOutcome)
    (demotion : Option String := none) : VCOutcome :=
  applyFailVerdict property outcome.isFail confirms o demotion

/-- Default fuel for the VC check's `LExpr` evaluation. Exposed as a parameter so
    tests can override.

    It serves two roles: the budget `runVCCheck` evaluates the obligation under, and
    the fuel `resolveCexValuationFuelW` checks the valuation at and returns when the check is
    genuine. Both are guesses, not derived from the obligation. -/
def vcCheckDefaultFuel : Nat := 20000

/-- A result's model (if present) as the VC check and the lift read it: flagged, a value of more
    than `modelValueNodeLimit` term nodes replaced by an unbound name (`convertModelWithValues`).
    Returns `none` when the result carries no model. -/
def SMT.Result.liftModel? (r : SMT.Result) (constructorNames : Std.HashSet String)
    : Option (List (Expression.Ident × Core.CoreExpr × Bool)) :=
  r.model?.map fun m =>
    convertModelWithValues m constructorNames (limit := some modelValueNodeLimit)

/-- The model the result `shown` reports, with no node limit, as every mode reports it. -/
def SMT.Result.shownModel? (shown : SMT.Result) (constructorNames : Std.HashSet String) :
    Option (List (Expression.Ident × Core.CoreExpr × Bool)) :=
  shown.model?.map fun m => convertModelWithValues m constructorNames

/-- The `(c) → (b)` back-link: convert a level-`(c)` solver result into the
    level-`(b)` counterexample it claims — a *valuation* (`SemanticStore
    Expression`) together with the claimed verdict about that valuation
    (`CEValidationVerdict`).  This mirrors a `(b) → (a)`/`(a) → (a)` back-link, which
    likewise emits reconstructed counterexample data plus a claim about it.

    The valuation is `modelValuation` of the lifted model as the VC check reads it
    (`checkedModel`: annotated, then type-gated, so that only a value of the type the
    obligation reads its variable at keeps its flag; the empty valuation when the result
    carries no model); the verdict is `runModelVCCheck` on the validity query (`A ∧ ¬Q`), which
    reports `genuine` when the valuation makes `A` true and `Q` false under the
    fuel-bounded evaluator, `spurious`/`cantValidate` otherwise.

    `lifted` is the result's lifted model (`liftModel?`). `checked?` is a VC check
    `runVCCheckForResult` already ran on that model under `F`, `fuel`, `obligation` and
    `isValidityCheck`: the model it evaluated and its verdict. When that model is the
    checked model, its verdict is the verdict, and the obligation is not evaluated
    again. -/
def SMT.Result.toValuation [LiftWorkBudget] (r : SMT.Result) (constructorNames : Std.HashSet String)
    (F : @Lambda.Factory CoreLParams) (fuel : Nat) (obligation : ProofObligation Expression)
    (isValidityCheck : Bool := true)
    (lifted : Option FlaggedLExprModel := r.liftModel? constructorNames)
    (checked? : Option (FlaggedLExprModel × CEValidationVerdict String) := none)
    : RStore Expression × CEValidationVerdict String :=
  match lifted with
  | some flagged =>
    let flagged := checkedModel F obligation flagged
    (modelValuation (valuationDefaults F obligation) flagged,
     match checked?.filter fun (m, _) => decide (m = flagged) with
     | some (_, verdict) => verdict
     | none =>
       runModelVCCheck (extendDataLits (extendAnon F (flagged.map (·.2.1)))) fuel flagged
         obligation (isValidityCheck := isValidityCheck))
  | none => (fun _ => none, .cantValidate "no model")

/-- Result of validating one SMT check's model against the obligation's P/Q. -/
structure VCCheckOutcome where
  /-- The (possibly demoted/promoted) result after applying the VC verdict. -/
  adjusted : SMT.Result
  /-- A solver-log entry recording the verdict (encoded in the phase name), with
      the adjusted result. `none` when the check carried no model to validate. -/
  logEntry : Option SolverPhaseLog
  /-- The model the check evaluated and its verdict. `none` when the check carried no
      model to validate. -/
  checked : Option (FlaggedLExprModel × CEValidationVerdict String) := none
  /-- The steps of work the check leaves of the `liftWorkBudget` steps it starts from, from which
      the lift's own stage continues; `none` when no check ran. -/
  workLeft : Option Nat := none

/-- The steps of work the lift's own stage of a result starts from: those the VC check `vc` of
    its model leaves, else, when the lift has a model (`hasModel`), the stage's share. -/
def VCResult.ownStageStart (vc : Option VCCheckOutcome) (hasModel : Bool)
    (share : Unit → LiftWorkBudget) : Nat :=
  match vc.bind (·.workLeft) with
  | some w => w
  | none =>
    -- With no model no lift runs, so nothing reads this placeholder.
    if hasModel then (share ()).steps else defaultLiftWorkBudget

/-- Run the VC check for one SMT check (satisfiability or validity).

    `checkName` labels the log entry (`"vc.sat"` / `"vc.val"`). `isValidityCheck`
    selects the satisfying condition. `liftedModel` is the check's own model,
    lifted once by the caller (`none` when the result carries no model, e.g.
    `.unsat`); the check evaluates it as `checkedModel` prepares it. Returns the adjusted
    result, the log entry, the evaluated model with its verdict, and the steps of work the check
    leaves of the `liftWorkBudget` steps it starts from. -/
def runVCCheckForResult [LiftWorkBudget] (F : @Lambda.Factory CoreLParams) (fuel : Nat)
    (obligation : ProofObligation Expression) (checkName : String)
    (isValidityCheck : Bool) (r : SMT.Result)
    (liftedModel : Option (List (Expression.Ident × Core.CoreExpr × Bool)))
    : VCCheckOutcome :=
  match liftedModel with
  | none => { adjusted := r, logEntry := none }
  | some lm =>
    let lm := checkedModel F obligation lm
    let F := extendDataLits (extendAnon F (lm.map (·.2.1)))
    let (verdict, left) := runModelVCCheckW F fuel lm obligation isValidityCheck
    let adjusted := applyVCVerdict verdict r
    { adjusted,
      logEntry := some { phase := s!"{checkName}: {verdict.describe}", result := adjusted },
      checked := some (lm, verdict)
      workLeft := some left }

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
      -- A model-search query is not the check its label names, so its file says so.
      let kind := if options.modelSearchQuery then ".model-search" else ""
      let filename := tempDir / s!"{SMT.sanitizeFilenameCapped label}_{counterVal}{kind}.smt2"
      SMT.dischargeObligation options vars md filename.toString
        assumptionTerms obligationTerm ctx satisfiabilityCheck validityCheck
        (label := label) (varDefinitions := varDefinitions) (varDeclarations := varDeclarations)
        (termCache := termCache)
        (captured := captured)
        (pctx := pctx)

open CSE (isCSEGeneratedName)

/-- The `(c) → (b)` back-link output plus the adjacent `(b) → (a)` link, retained
    together for assertion reconstruction: the level-`(b)` valuation, its claimed
    verdict, the link, and the extracted obligation the link is paired with
    (`extractionLink?` gives both; `obligation`, the discharged one, may lack some of its
    definitions).  `none` when there is nothing to reconstruct — an
    obligation with no extraction link (custom solvers).
    The satisfiability/display model is deliberately not an input to this choice.
    `satLifted`/`valLifted` are the checks' lifted models and `satChecked`/`valChecked`
    the VC checks already run on them (`SMT.Result.toValuation`). -/
def selectReconstructionInputs [LiftWorkBudget] (property : PropertyType)
    (satResult validityResult : SMT.Result) (constructorNames : Std.HashSet String)
    (F : @Lambda.Factory CoreLParams) (obligation : ProofObligation Expression)
    (extractionLink? : Option ObligationExtraction.LinkedObligation)
    (satLifted : Option FlaggedLExprModel := satResult.liftModel? constructorNames)
    (valLifted : Option FlaggedLExprModel := validityResult.liftModel? constructorNames)
    (satChecked valChecked : Option (FlaggedLExprModel × CEValidationVerdict String) := none)
    : Option (RStore Expression × Imperative.CEValidationVerdict String ×
        ObligationExtraction.ExtractBackLink × ProofObligation Expression) :=
  match extractionLink? with
  | none => none
  | some (lob, link) =>
    -- A cover is discharged by *satisfiability* (a model where the goal is true), so its
    -- level-`(b)` counterexample is reconstructed from the SAT model under the cover
    -- polarity (`isValidityCheck := false`); an assert reconstructs from the validity
    -- model (`A ∧ ¬Q`) under `isValidityCheck := true`.
    let isCover := property == .cover
    let (source, lifted, checked?) := if isCover then (satResult, satLifted, satChecked)
      else (validityResult, valLifted, valChecked)
    let (valuation, verdict) :=
      source.toValuation constructorNames F vcCheckDefaultFuel obligation
        (isValidityCheck := !isCover) lifted checked?
    some (valuation, verdict, link, lob)

/-- The outcome `getObligationResult` reports for the solver's two answers: `checkedSat` and
    `checkedVal`, the answers after the VC check (the answers themselves when it does not run),
    the checks not asked for masked (`maskOutcome`), and pruning's effect applied
    (`VCOutcome.afterPruning`). The solver log holds the raw answers, then the VC check's entries
    `vcLog`; the phases' model validation comes later (`VCResult.validateModels`). -/
def outcomeOfAnswers (satResult validityResult : SMT.Result)
    (satisfiabilityCheck validityCheck : Bool)
    (prunedAxiomLabels : List String)
    (checkedSat : SMT.Result := satResult) (checkedVal : SMT.Result := validityResult)
    (vcLog : Array SolverPhaseLog := #[]) : VCOutcome :=
  let smtLog := buildSolverLog satResult validityResult satisfiabilityCheck validityCheck ++ vcLog
  let rawOutcome : VCOutcome := {
    satisfiabilityProperty := checkedSat,
    validityProperty := checkedVal,
    solverLog := #[smtLog] }
  maskOutcome rawOutcome satisfiabilityCheck validityCheck
    |>.afterPruning prunedAxiomLabels

/-- The solver's outcome with the evaluator's answers, where it has them, in place of the
    solver's. -/
def withEvaluator (peSat? peVal? : Option SMT.Result) (o : VCOutcome) : VCOutcome :=
  { o with satisfiabilityProperty := peSat?.getD o.satisfiabilityProperty,
           validityProperty := peVal?.getD o.validityProperty }

/-- The Lean export of one check (`ExportConfig.exportCheck`), when `options.leanExport` is set.
    A cover asks whether its condition is reachable, which a validity proof does not show, and a
    check that the backend reports as an encoding error has no solver query: neither is
    exported. With the model search on, the export of an undecided check is returned instead of
    run (`VCResult.leanExportLater`). -/
def exportObligation (ans : Except Imperative.SMT.SolverError (SMT.Result × SMT.Result × EncoderState))
    (assumptionTerms : List Term) (obligationTerm : Term) (ctx : SMT.Context)
    (obligation : ProofObligation Expression) (p : Program) (options : VerifyOptions)
    (validityCheck : Bool) (varDefinitions : List VarDefinition)
    (varDeclarations : List VarDeclaration) :
    EIO Message (Option (Option LeanExport.Answer → IO Unit)) := do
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
        let write (final? : Option LeanExport.Answer) : IO Unit :=
          config.exportCheck functionAmong (final?.getD (if asked then answer else .notAsked))
            ctx assumptionTerms obligationTerm varDefinitions varDeclarations obligation.label
        -- The model search may decide an undecided check (`VCResult.leanExportLater`).
        if options.modelSearch != .off && answer.undecided then return some write
        IO.toEIO (fun e => Message.fromFormat f!"{e}") (write none)
  return none

/-- The error a backend's failure is reported as. -/
def vcErrorOf : Imperative.SMT.SolverError → VCError
  | .encoding e => .encoding (toString e)
  | .timeout d => .solverTimeout d
  | .crash d   => .solverCrash d

/-- The debug trace of a backend failure: always for a solver failure, in debug mode only for an
    encoding error or a failure of a model-search query (whose check keeps its first answer),
    with the program in debug mode. -/
def traceSolverError
    (ans : Except Imperative.SMT.SolverError (SMT.Result × SMT.Result × EncoderState))
    (obligation : ProofObligation Expression) (p : Program) (options : VerifyOptions) :
    EIO Message Unit := do
  if let .error solverError := ans then
    let traceInQuiet := !options.modelSearchQuery && match solverError with
      | .encoding _ => false
      | _ => true
    if traceInQuiet || options.verbose >= VerboseMode.debug then
      -- Formatting the whole program is costly on a large one, so it is done only when the
      -- debug trace shows it.
      let prog : Unit → Format := fun _ => f!"\n\n[DEBUG] Evaluated program:\n{Core.formatProgram p}"
      let query := if options.modelSearchQuery then " (model search)" else ""
      dbg_trace f!"\n\nObligation {obligation.label}{query}: {vcErrorOf solverError}\
                   {if options.verbose >= VerboseMode.debug then prog () else ""}"
      pure ()

/-- The models a result reports for the solver's two answers, from their conversions
    `satLifted` and `valLifted` (`SMT.Result.shownModel?`): the one a `sat`
    answer offers, the satisfiability check's first, else the one an `unknown` answer offers
    (`unknown (some m)` arises when the solver returns a candidate model it cannot certify,
    e.g. cvc5 with quantified bridge axioms; the VC check, the phases or the reconstruction gate
    may promote it to `sat`, and the model stays available for display), restricted to the
    variables `Core.SMT.isReportedName` names other than the probe constants `probeNames` of the
    query, with the requested variables each model misses (`ModelReport.of`, with each check's own
    model, which a SARIF message prints), leaving out of those the program's `constants`. -/
def reportedModels (satLifted valLifted : Option FlaggedLExprModel)
    (satResult validityResult : SMT.Result)
    (varDefinitions : List VarDefinition) (requestedVars : List Expression.TypedIdent)
    (constants : Std.HashSet String := {}) (probeNames : Std.HashSet String := {}) :
    LExprModel × ModelReport :=
  let shown : FlaggedLExprModel := match satResult, validityResult with
    | .sat _, _            => satLifted.getD []
    | _, .sat _            => valLifted.getD []
    | .unknown (some _), _ => satLifted.getD []
    | _, .unknown (some _) => valLifted.getD []
    | _, _                 => []
  let unflag (m : FlaggedLExprModel) : LExprModel := m.map fun (id, e, _) => (id, e)
  let definedNames := definedNameSet varDefinitions
  let isReported (n : String) :=
    Core.SMT.isReportedName definedNames n && !probeNames.contains n
  -- A constant is never missing: the model is partial only for want of a variable's value.
  ModelReport.of ((requestedVars.map (·.1.name)).filter fun v =>
      isReported v && !constants.contains v) isReported (unflag shown)
    (unflag (satLifted.getD []), unflag (valLifted.getD []))

/-- The result `getObligationResult` reports for the backend's answer `ans`: an error for a
    failure (`vcErrorOf`), and otherwise the outcome of the two answers (`outcomeOfAnswers`) with
    the model they offer. -/
@[expose] def obligationResultOf
    (ans : Except Imperative.SMT.SolverError (SMT.Result × SMT.Result × EncoderState))
    (ctx : SMT.Context) (obligation : ProofObligation Expression)
    (options : VerifyOptions) (satisfiabilityCheck validityCheck : Bool)
    (varDefinitions : List VarDefinition)
    (prunedAxiomLabels : List String) (requestedVars : List Expression.TypedIdent)
    (factory : Thunk (@Lambda.Factory CoreLParams))
    (extractionLink? : Thunk (Option ObligationExtraction.LinkedObligation))
    (gatedByEvaluator : Bool)
    (requestedConstants : Std.HashSet String := {}) (probes : List Probe := []) : VCResult :=
  match ans with
  | .error solverError =>
    { obligation := obligation,
      outcome := Except.error (vcErrorOf solverError),
      verbose := options.verbose,
      checkLevel := options.checkLevel,
      checkMode := options.checkMode,
      lexprModel := [] }
  | .ok (satResult, validityResult, estate) =>
    -- The share of the lift's own stage, computed only where a VC check runs or a model is lifted.
    let share (_ : Unit) : LiftWorkBudget := options.vcCheckWork obligation.label
    let constructorNames := SMT.Context.getConstructorNames ctx
    let satLifted := satResult.liftModel? constructorNames
    let valLifted := validityResult.liftModel? constructorNames
    -- The values each check's model gives the probed applications, which the VC check of that
    -- check and the reconstruction read through the factory (`extendProbes`, and
    -- `extendModelDivZero` first for an integer division by zero). Only a model of a
    -- `sat` answer gives values: the candidate model of an `unknown` answer need not satisfy the
    -- axioms that constrain the probed functions.
    let tableOf (r : SMT.Result) (lifted : Option FlaggedLExprModel) : ProbeTable :=
      if probes.isEmpty || !r.isSat then []
      else (lifted.map (probeTableOf factory.get probes ·)).getD []
    let satTable := tableOf satResult satLifted
    let valTable := tableOf validityResult valLifted
    let gatedTable := if obligation.property == .cover then satTable else valTable
    -- The VC check runs on the check the reconstruction gate reads: not under `off`; under
    -- `advisory` with SARIF output, logging its verdict only; under `gating`, adjusting it.
    let vcCheck (checkName : String) (isValidityCheck : Bool) (r : SMT.Result)
        (lifted : Option (List (Expression.Ident × Core.CoreExpr × Bool))) :
        VCCheckOutcome :=
      let gated := isValidityCheck == (obligation.property != .cover)
      match options.celMode, lifted with
      | .off, _ | _, none => { adjusted := r, logEntry := none }
      | _, some _ => if !gated then { adjusted := r, logEntry := none } else
      match options.celMode with
      | .advisory =>
        if !options.outputSarif then { adjusted := r, logEntry := none } else
        letI := share ()
        let vc := runVCCheckForResult factory.get vcCheckDefaultFuel obligation
          checkName isValidityCheck r lifted
        { vc with adjusted := r, logEntry := vc.logEntry.map ({ · with result := r }) }
      | _ =>
        letI := share ()
        let table := if isValidityCheck then valTable else satTable
        runVCCheckForResult (extendModelDivZero table (extendProbes table factory.get))
          vcCheckDefaultFuel obligation checkName isValidityCheck r lifted
    let satVC := vcCheck "vc.sat" (isValidityCheck := false) satResult satLifted
    let valVC := vcCheck "vc.val" (isValidityCheck := true) validityResult valLifted
    let vcLog : Array SolverPhaseLog :=
      (if satisfiabilityCheck then satVC.logEntry.toArray else #[]) ++
      (if validityCheck then valVC.logEntry.toArray else #[])
    let outcome := outcomeOfAnswers satResult validityResult
      satisfiabilityCheck validityCheck prunedAxiomLabels
      satVC.adjusted valVC.adjusted vcLog
    let reading : ModelReading :=
      { constructorNames := constructorNames,
        definedNames := varDefinitions.foldl (fun s d => s.insert d.name) ∅,
        requested := requestedVars.map (·.1.name),
        constants := requestedConstants }
    let satShown := outcome.satisfiabilityProperty
    let valShown := outcome.validityProperty
    let (model, report) := reportedModels
      (satShown.shownModel? constructorNames) (valShown.shownModel? constructorNames)
      satShown valShown varDefinitions requestedVars requestedConstants
      (probes.foldl (fun acc p => p.vars.foldl (·.insert ·.1.name) acc) {})
    let atCheck m := LExprModel.atCheck obligation.metadata m
    let missingAt := LExprModel.missingAtCheck obligation.metadata
    { obligation,
      outcome := .ok outcome,
      estate,
      verbose := options.verbose,
      checkLevel := options.checkLevel,
      checkMode := options.checkMode,
      lexprModel := atCheck model, modelMissing := missingAt report.missing,
      checkModelMissing := (missingAt report.checkMissing.1, missingAt report.checkMissing.2),
      checkModels := (some (atCheck report.checkModels.1), some (atCheck report.checkModels.2)),
      modelReading := some reading,
      reconstruction :=
        .pending
          (if !options.liftsCounterexamples || (!gatedByEvaluator &&
              (if obligation.property == .cover then satLifted else valLifted).isNone)
           then none else
            letI := share ()
            selectReconstructionInputs obligation.property satResult validityResult
              constructorNames
              (extendModelDivZero gatedTable (extendProbes gatedTable factory.get)) obligation
              extractionLink?.get satLifted valLifted satVC.checked valVC.checked)
      probeTable := gatedTable
      liftStageWorkLeft := VCResult.ownStageStart
        (some (if obligation.property == .cover then satVC else valVC))
        ((gatedProperty obligation.property outcome).model?.isSome || gatedByEvaluator) share }

/--
Invoke a backend engine and get the analysis result for a
given proof obligation. The result depends only on the backend's answer and the lift inputs.
-/
@[expose] def getObligationResult (assumptionTerms : List Term) (obligationTerm : Term)
    (ctx : SMT.Context)
    (obligation : ProofObligation Expression) (p : Program)
    (options : VerifyOptions)
    (discharge : DischargeFn)
    (satisfiabilityCheck validityCheck : Bool)
    (factory : Thunk (@Lambda.Factory CoreLParams))
    (varDefinitions : List VarDefinition := [])
    (varDeclarations : List VarDeclaration := [])
    -- Labels of the axioms pruning dropped from this query.
    (prunedAxiomLabels : List String := [])
    (requestedVars : List Expression.TypedIdent := [])
    (extractionLink? : Thunk (Option ObligationExtraction.LinkedObligation) := Thunk.pure none)
    -- Whether the evaluator decided the check the reconstruction gate reads with a model, so
    -- that the result's gated property is the evaluator's, which the caller merges in
    -- afterwards, and carries a model.
    (gatedByEvaluator : Bool := false)
    -- The program constants among `requestedVars` (`collectModelVarsCached`).
    (requestedConstants : Std.HashSet String := {})
    : EIO Message VCResult := do
  let ans ← IO.toEIO
      (fun e => Message.fromFormat f!"{e}")
      (discharge assumptionTerms obligationTerm ctx satisfiabilityCheck validityCheck
        varDefinitions varDeclarations)
  let leanExportLater ← exportObligation ans assumptionTerms obligationTerm ctx obligation p
    options validityCheck varDefinitions varDeclarations
  traceSolverError ans obligation p options
  return { obligationResultOf ans ctx obligation options satisfiabilityCheck validityCheck
    varDefinitions prunedAxiomLabels requestedVars factory extractionLink? gatedByEvaluator
    requestedConstants with leanExportLater }

/-- Whether the check a result's reconstruction gates (`gatedProperty`) carries a model: a result
    that can be checked again on its probed query (`VCResult.probeRequery`). -/
private def VCResult.gatedModelPresent (r : VCResult) : Bool :=
  match r.outcome with
  | .ok o => (gatedProperty r.obligation.property o).model?.isSome
  | .error _ => false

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
  /-- The program's expression factory, under which a solver model is checked: the
      obligation's assumptions and goal are evaluated at the model. Built on first use. -/
  factory : Thunk (@Lambda.Factory CoreLParams)
  /-- The program constants among `typedVarsInObligation`. -/
  constantsInObligation : Std.HashSet String := {}
  varDefs : List VarDefinition := []
  varDecls : List VarDeclaration := []
  /-- Labels of the axioms irrelevant-axiom removal dropped from this query. -/
  prunedAxiomLabels : List String := []
  /-- The adjacent `(b) → (a)` extraction link for this obligation with the extracted
      obligation it is paired with, threaded so discharge can build the combined
      reconstruction `pending` inputs. -/
  extractionLink? : Thunk (Option ObligationExtraction.LinkedObligation) := Thunk.pure none
  /-- The second check of the result on the probed query (`VCResult.probeRequery`). -/
  probeRequery : Option ProbeRequery := none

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
  let startNs ← IO.monoNanosNow
  let resultOrErr ← (getObligationResult job.assumptionTerms job.obligationTerm job.ctx
    job.obligation p options discharge job.needSatCheck job.needValCheck
    job.factory
    (varDefinitions := job.varDefs) (varDeclarations := job.varDecls)
    (prunedAxiomLabels := job.prunedAxiomLabels)
    (requestedVars := job.typedVarsInObligation)
    (extractionLink? := job.extractionLink?)
    (gatedByEvaluator := ((if job.obligation.property == .cover then job.peSatResult?
      else job.peValResult?).bind Imperative.SMT.Result.model?).isSome)
    (requestedConstants := job.constantsInObligation)).toBaseIO
  match resultOrErr with
  | .error diag => return .error diag
  | .ok result =>
    let result := match result.outcome with
      | .ok solverOutcome =>
        { result with
          outcome := .ok (withEvaluator job.peSatResult? job.peValResult? solverOutcome) }
      | .error _ => result
    -- Only a result with a gated model can be checked again (`VCResult.probeRequery`), with at
    -- least the time its first check left over (`ProbeRequery.afterCheck`).
    let ns := (← IO.monoNanosNow) - startNs
    let probeRequery := job.probeRequery.map (·.afterCheck options.solverTimeout ns)
    return .ok { result with
      probeRequery := if result.gatedModelPresent then probeRequery else none }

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
          | .ok r => if r.stopsRun then shouldStop.set true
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
    expression's variables come deduplicated (`ExprFacts`).

    With `constantTy?`, the counterexample also reports the program's constants those
    expressions reach, each with the type `constantTy?` gives it (see
    `Core.SMT.uninterpretedConstantTy`): a constant is no free variable, but its value is as
    much part of a counterexample as a variable's. The constants come after every variable.
    A caller leaves out, through `constantTy?`, a constant a variable of the program shares a
    name with (`modelConstantTy`), so a name in the model never stands for both. -/
def collectModelVarsCached
    (obligation : Imperative.ProofObligation Expression)
    (varDefinitions : List VarDefinition)
    (varDeclarations : List VarDeclaration)
    (constantTy? : Option (String → Option LMonoTy) := none) :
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
  -- The constants of an expression, in order, each with the definition whose body it is in
  -- (`none` for an expression the goal depends on directly). Read only when asked for.
  let constantsOf (e : Expression.Expr) (owner : Option String) :
      StateM ExprFactsCache (Array (Option String × String × LMonoTy)) := do
    match constantTy? with
    | none => return #[]
    | some tyOf =>
      return ((← ExprFactsCache.facts e).ops.get.filterMap fun n =>
        (tyOf n).map fun ty => (owner, n, ty)).toArray
  let goalVars := Lambda.LExpr.freeVars obligation.obligation
  let mut rootRefs : Std.HashSet String := insertNames {} goalVars
  let mut definitions : Array (String × List String) := #[]
  let mut vars := addVars ({}, #[]) goalVars
  let mut constants ← constantsOf obligation.obligation none
  for pc in obligation.assumptions do
    for entry in pc do
      match entry with
      | .assumption _ e _ =>
        let vs := (← ExprFactsCache.facts e).vars.get
        rootRefs := insertNames rootRefs vs; vars := addVars vars vs
        constants := constants ++ (← constantsOf e none)
      | .distinct _ es =>
        for e in es do
          let vs := (← ExprFactsCache.facts e).vars.get
          rootRefs := insertNames rootRefs vs; vars := addVars vars vs
          constants := constants ++ (← constantsOf e none)
      | .varDecl name _ (.det rhs) =>
        let vs := (← ExprFactsCache.facts rhs).vars.get
        vars := addVars vars vs
        if managedNames.contains name.name then
          definitions := definitions.push (name.name, vs.map (·.1.name))
          constants := constants ++ (← constantsOf rhs (some name.name))
        else
          rootRefs := insertNames rootRefs vs
          constants := constants ++ (← constantsOf rhs none)
      | .varDecl _ _ .nondet => pure ()
  let relevantNames := defClosure id definitions.toList rootRefs
  let definedNames := definedNameSet varDefinitions
  let reportedVars := vars.2.toList.filter fun (v, ty) =>
    relevantNames.contains v.name && Core.SMT.isReportedName definedNames v.name &&
      (ty.bind LMonoTy.isArrow).isNone
  -- Each relevant constant once, at its first occurrence, unless a variable has its name.
  let varNames := insertNames {} reportedVars
  let (_, reportedConstants) := constants.foldl (init := (varNames, #[]))
    fun (seen, out) (owner, n, ty) =>
      if seen.contains n || !(owner.all relevantNames.contains) then (seen, out)
      else (seen.insert n, out.push ((⟨n, ()⟩ : Expression.Ident), some ty))
  return reportedVars ++ reportedConstants.toList

/-- The type of the constant `name` a counterexample reports (`Core.SMT.uninterpretedConstantTy`
    over `declared`, the names the query declares as constants), unless a variable of the
    program has its name (`shadowed`, `Program.varNames`): the model names a variable by its
    version or not at all, so the bare name would read as the variable. -/
def modelConstantTy (factory : @Lambda.Factory CoreLParams)
    (declared shadowed : Std.HashSet String) (name : String) : Option LMonoTy :=
  if shadowed.contains name then none
  else Core.SMT.uninterpretedConstantTy factory declared name

/-- `collectModelVarsCached` with a cache of its own, for a caller with one obligation. -/
def collectModelVars
    (obligation : Imperative.ProofObligation Expression)
    (varDefinitions : List VarDefinition)
    (varDeclarations : List VarDeclaration)
    (constantTy? : Option (String → Option LMonoTy) := none) :
    List (Lambda.IdentT Lambda.LMonoTy Unit) :=
  (collectModelVarsCached obligation varDefinitions varDeclarations constantTy?).run'
    ExprFactsCache.empty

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
      | .assumption _ e _ => add refs e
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

/-- `dischargeObligations` without its second query for a pruned `sat`: the results, the
    statistics, and the index of each result whose query pruning dropped axioms from, with its
    obligation as it was before the pruning. -/
private def dischargeObligationsOnce (E : Env) (obligations : ProofObligations Expression)
    (options : VerifyOptions)
    (counter : IO.Ref Nat) (tempDir : System.FilePath)
    (axiomCache : Option IrrelevantAxioms.Cache := .none)
    (axiomNames : List String := [])
    (axiomProgram : Option Program := .none)
    (mkDischarge : MkDischargeFn := mkDischargeFn)
    (vcCheckFactory : Option (Thunk (@Lambda.Factory CoreLParams)) := none)
    (extractionLinks : Thunk (Array (Option ObligationExtraction.LinkedObligation)) :=
      Thunk.pure #[])
    (pctx : PipelineContext) :
    EIO Message (VCResults × Statistics × Array (Nat × ProofObligation Expression)) := do
  let p := E.program
  let vcCheckFactory := vcCheckFactory.getD (Thunk.pure E.factory)
  -- Each obligation's back-link is read from `extractionLinks` only when its result carries
  -- a model, so the links are computed only when some obligation fails.
  let linkedObligations := obligations.mapIdx fun i ob =>
    (ob, (Thunk.mk fun _ => (extractionLinks.get[i]?).join :
      Thunk (Option ObligationExtraction.LinkedObligation)))
  -- A constant a variable of the program shares a name with is left out of counterexamples.
  let shadowed := Program.varNames (axiomProgram.getD p)
  -- Note: the encoder below reuses shared path-condition prefixes only between
  -- consecutive obligations.
  let mut stats : Statistics := ({} : Statistics)
    |>.increment s!"{Evaluator.Stats.verify_numObligations}" obligations.size
  let mut results := (#[] : VCResults)
  let mut solverJobs : List SolverJob := []
  let mut solverJobIndices : List Nat := []
  let mut pruned : Array (Nat × ProofObligation Expression) := #[]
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
  -- The probe candidates of each expression the obligations share, walked once
  -- (`Core.Counterexample.ProbeEncode`).
  -- Whether the discharged obligations read the extracted obligations' variable names: the
  -- back end renames apart a variable named like a function of the factory (`obligationsOf`),
  -- which the pipeline's last phase (`separateVarNames`) has done unless a custom pipeline
  -- leaves it out. Otherwise the probes are read from the discharged obligation, under the
  -- query's names (`probeRequery`). `E.factory` extends the factory `obligationsOf` renames
  -- against, so a program it renames nothing in is one `obligationsOf` renames nothing in.
  let namesKept : Thunk Bool := Thunk.mk fun _ =>
    (p.renameShadowingBinders (fun n => decide (n ∈ E.factory)) E.factory.toArray.size).isNone
  let probeCache ← (IO.mkRef
    (Strata.PtrCache.PtrCache.empty (f := exprProbeCandidates E.factory)) : BaseIO _)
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
  -- What the trigger rules need to know about the functions, computed once for the run.
  let smtCtx := { smtCtx with triggerCtx := some (smtCtx.triggerCtxFor E.factory) }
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
          (SMT.setSolverPrelude options.solver (SMT.fileSolverOptions options)))
    else pure none
  let mut emState := emStateInit
  -- What the path conditions read (`readFold`), threaded like `encState`, advanced only for
  -- the obligations that reach the solver.
  let mut readState : Imperative.PathConditions.FoldState ReadState Unit Expression := .init {}
  -- The assumptions of the obligations' entries (`EvalTrail`), advanced for every obligation.
  let mut evalTrail : EvalTrail := .init {}
  for (obligation, extractionLink?) in linkedObligations do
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
        -- The evaluator's results carry the empty model, from which the counterexample is
        -- reconstructed and lifted as from a solver's. The VC check of the gated answer's model
        -- starts the lift's own stage, which the lift continues from the steps it leaves.
        let isCover := obligation.property == .cover
        let gated := if isCover then peSat else peVal
        let gatedVC? : Option VCCheckOutcome :=
          if !options.liftsCounterexamples || gated.model?.isNone then none else
            letI : LiftWorkBudget := options.vcCheckWork obligation.label
            some (runVCCheckForResult vcCheckFactory.get vcCheckDefaultFuel obligation "vc"
              (!isCover) gated (gated.liftModel? {}))
        let result : VCResult := { obligation, outcome := .ok outcome, verbose := options.verbose,
                                    checkLevel := options.checkLevel,
                                    checkMode := options.checkMode, lexprModel := [],
                                    reconstruction := .pending (gatedVC?.bind fun vc =>
                                      letI : LiftWorkBudget :=
                                        options.vcCheckWork obligation.label
                                      selectReconstructionInputs obligation.property peSat
                                        peVal {} vcCheckFactory.get obligation
                                        extractionLink?.get
                                        (satChecked := if isCover then vc.checked else none)
                                        (valChecked := if isCover then none else vc.checked)),
                                    liftStageWorkLeft := VCResult.ownStageStart gatedVC?
                                      gated.model?.isSome
                                      fun _ => options.vcCheckWork obligation.label }
        results := results.push result
        if result.stopsRun then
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
        -- One line per trigger group the encoder dropped from this obligation's formulas, for
        -- debugging: a group a phase rewrote is not one the user can fix.
        if options.verbose >= .debug then
          for drop in encoded.droppedTriggerGroups do
            IO.toEIO (fun e => Message.fromFormat f!"{e}")
              (IO.eprintln (droppedTriggerGroupLine drop))
        let ctx := encoded.declaredCtx options.removeIrrelevantDatatypes
        -- An unread definition's variable is not declared either: no kept term mentions it.
        let ctx := if unreadNow.isEmpty then ctx else
          let ufs := ctx.ufs.toArray.filter fun uf => !(uf.args.isEmpty && unreadNow.contains uf.id)
          { ctx with ufs := Strata.Util.OrderedSet.ofArray ufs }
        let declared := Core.SMT.nullaryUFNames ctx
        let constantTy := modelConstantTy E.factory declared shadowed
        -- Shared managed definitions can mention variables from unrelated
        -- obligations. Follow only the definitions reachable from this
        -- obligation before deciding which user variables to request in a
        -- counterexample.
        let varsInObligation ← pctx.withRepeatedPhase (m := BaseIO) "collectVars" <|
          ExprFactsCache.runIn exprCache (collectModelVarsCached obligation varDefs varDecls
            (some constantTy))
        let constantsInObligation := varsInObligation.foldl (init := {}) fun s (v, _) =>
          if (constantTy v.name).isSome then s.insert v.name else s
        let typedVarsInObligation ← varsInObligation.mapM
          (fun (v,ty) => do
            match ty with
            | .some ty => return (v,Lambda.LTy.forAll [] ty)
            | .none => throw (Message.fromString s!"{v} untyped"))
        -- Under `gating`, a result whose lift does not confirm its counterexample is checked once
        -- more, on the query with the applications the replay may not evaluate probed
        -- (`Core.Counterexample.ProbeEncode`): each gets a fresh constant, equated to it, that
        -- the counterexample model reports. They are taken from every expression of the
        -- extracted obligation the lift replays (the definitions and axioms the query leaves out
        -- included, since the replay evaluates every definition), with the definitions the
        -- query leaves out inlined (`probeAssertions`); from the discharged obligation, under the
        -- query's names, when the back end renamed variables apart (`namesKept`). The probe
        -- table is keyed by values, so either reads the replay's applications. The check is
        -- built here and run by `verifyPipeline` (`VCResult.probeRequery`); it gives no result
        -- when nothing is probed. It is not built when the result's label does not read the
        -- gated check (`labelReadsGated`), since the probed check replaces that check only.
        let probeRequery : Option ProbeRequery :=
          if options.celMode != .gating || !labelReadsGated options obligation.property
          then none else some fun rpctx rdir rto => do
          let ob := if namesKept.get then (extractionLink?.get.map (·.1)).getD origObligation
            else origObligation
          let entries := ob.assumptions.flatten
          let exprs := ob.obligation :: entries.filterMap (fun
            | .varDecl _ _ (.det e) => some e
            | _ => none) ++ entries.filterMap fun
            | .assumption _ e _ => some e
            | _ => none
          let defs : Std.HashMap String Expression.Expr :=
            entries.foldl (fun m entry => match entry with
              | .varDecl x _ (.det e) => m.insert x.name e
              | _ => m) {}
          let cands ← probeCache.modifyGet fun c => (probeCandidates E.factory exprs).run c
          let first := probeAssertions E.factory ctx defs cands
          if first.2.2.1.isEmpty then return none
          -- The probed query holds every axiom irrelevant-axiom removal left out of the query
          -- that can constrain a probed function, directly, through function bodies or through
          -- other such axioms (`readdedAxioms`), so that its model satisfies them and its failure
          -- can pass the whole-obligation check of `liftConfirmsOf`, which is what
          -- keeps a probe table that violates a pruned axiom from being confirmed.
          let probedFns := Std.HashSet.ofList (first.2.2.1.map (·.fn))
          let pruned := Std.HashSet.ofList prunedAxiomLabels
          let prunedAxioms := (p.decls ++ (axiomProgram.map (·.decls)).getD []).filterMap (fun
            | .ax a _ => if pruned.contains a.name then some (a.name, a.e) else none
            | _ => none) ++ origObligation.assumptions.flatten.filterMap fun
            | .assumption l e _ => if pruned.contains l then some (l, e) else none
            | _ => none
          let readded := readdedAxioms E.factory probedFns prunedAxioms
          let stillPruned := prunedAxiomLabels.filter (!readded.contains ·)
          let query : Option (List Term × SMT.Context × List Probe × List (Expression.Ident × LTy) ×
              List Term × Term × List VarDefinition × List VarDeclaration) :=
            if readded.isEmpty then
              let (probeTerms, queryCtx, probes, probeVars) := first
              some (probeTerms, queryCtx, probes, probeVars, assumptionTerms, obligationTerm,
                varDefs, varDecls)
            else
              let goal := origObligation.obligation
              match snapshotObligation E.factory encState' goal stillPruned unreadNow with
              | .error _ => none
              | .ok r =>
                let c := r.declaredCtx options.removeIrrelevantDatatypes
                let c := if unreadNow.isEmpty then c else
                  { c with ufs := Strata.Util.OrderedSet.ofArray (c.ufs.toArray.filter fun uf =>
                      !(uf.args.isEmpty && unreadNow.contains uf.id)) }
                -- Only the probes the first encoding kept, so the probed functions are those
                -- whose axioms were re-added.
                let kept := Std.HashSet.ofList (first.2.2.1.map (·.name))
                let (probeTerms, queryCtx, probes, probeVars) :=
                  probeAssertions E.factory c defs (cands.filter (kept.contains ·.name))
                some (probeTerms, queryCtx, probes, probeVars, r.assumptions, r.goal, r.varDefs,
                  r.varDecls)
          let some (probeTerms, queryCtx, probes, probeVars, qAssumptions, qGoal, qDefs, qDecls) :=
            query | return none
          if probes.isEmpty then return none
          let vars := typedVarsInObligation ++ probeVars
          -- Only the gated check (`gatedProperty`) is run: the reported result takes only its
          -- answer and model from the probed check (`VCResult.withProbedCheck`), and the
          -- reconstruction reads only its model (`selectReconstructionInputs`).
          let (probeSat, probeVal) :=
            if obligation.property == .cover then (needSatCheck, false) else (false, needValCheck)
          let discharge := mkDischarge
            { options with solverTimeout := rto } counter
            rdir vars obligation.metadata obligation.label none none rpctx
          let ans ← IO.toEIO (fun e => Message.fromFormat f!"{e}")
            (discharge (qAssumptions ++ probeTerms) qGoal queryCtx probeSat probeVal qDefs
              qDecls)
          let r := obligationResultOf ans queryCtx obligation options probeSat probeVal
            qDefs stillPruned vars vcCheckFactory
            extractionLink? (((if obligation.property == .cover then peSatResult?
              else peValResult?).bind SMT.Result.model?).isSome) constantsInObligation probes
          return some (match r.outcome with
            | .ok solverOutcome =>
              { r with outcome := .ok (withEvaluator peSatResult? peValResult? solverOutcome) }
            | .error _ => r).probedCheck
        if useParallel then
          -- Prepared only; the phase-2 dispatch solves it later.
          let job : SolverJob := {
            obligation, assumptionTerms, obligationTerm, ctx,
            needSatCheck, needValCheck, peSatResult?, peValResult?,
            typedVarsInObligation, constantsInObligation, factory := vcCheckFactory, varDefs,
            varDecls, prunedAxiomLabels, extractionLink?, probeRequery }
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
                (omitRegex := Core.isCvc5 options.solver)
                (askReason := Core.SMT.asksReasonUnknown options)
              pure (some es, cf)
          let discharge := mkDischarge options counter tempDir
            typedVarsInObligation obligation.metadata obligation.label (some termCache)
            captured pctx
          let startNs ← IO.monoNanosNow
          let result ← getObligationResult assumptionTerms obligationTerm ctx obligation p options
                        discharge needSatCheck needValCheck
                        vcCheckFactory
                        (varDefinitions := varDefs) (varDeclarations := varDecls)
                        (prunedAxiomLabels := prunedAxiomLabels)
                        (requestedVars := typedVarsInObligation)
                        (extractionLink? := extractionLink?)
                        (gatedByEvaluator := ((if obligation.property == .cover then peSatResult?
                          else peValResult?).bind Imperative.SMT.Result.model?).isSome)
                        (requestedConstants := constantsInObligation)
          -- Merge evaluator results with solver results
          let result := match result.outcome with
            | .ok solverOutcome =>
              { result with
                outcome := .ok (withEvaluator peSatResult? peValResult? solverOutcome) }
            | .error _ => result
          -- Only a result with a gated model can be checked again (`VCResult.probeRequery`),
          -- with at least the time its first check left over (`ProbeRequery.afterCheck`).
          let ns := (← IO.monoNanosNow) - startNs
          let probeRequery := probeRequery.map (·.afterCheck options.solverTimeout ns)
          let result := { result with
            probeRequery := if result.gatedModelPresent then probeRequery else none }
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
    if !prunedAxiomLabels.isEmpty then pruned := pruned.push (results.size, origObligation)
    match disposition with
    | .resolved result =>
      results := results.push result
      if result.stopsRun then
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
        results := results.modify jobIdx (result.withObligation ·.obligation)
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
        results[i]?.bind fun r => if r.stopsRun then some r.obligation.label else none
      results := unasked.foldl (init := results) fun rs i =>
        rs.modify i fun r => VCResult.ofNotChecked r.obligation options after
  return (results, stats, pruned)

/-- Whether the solver answered `sat` to a query pruning dropped axioms from
    (`VCOutcome.axiomsDropped`): its model may break a dropped axiom, so the answer refutes
    only the pruned query. -/
def VCResult.isPrunedSat (r : VCResult) : Bool :=
  match r.outcome with
  | .ok o => o.isPrunedSat
  | .error _ => false

/-- Whether a check's answer carries a model (`Imperative.SMT.Result.model?`): `sat`, or
    `unknown` with a candidate model. -/
def SMT.Result.hasModel (r : SMT.Result) : Bool := r.model?.isSome

/-- Whether a check's answer decides it: `sat` or `unsat`, not `unknown` or a solver error. -/
def SMT.Result.isDecided : SMT.Result → Bool
  | .sat _ | .unsat => true
  | _ => false

/-- The function names of `e` as written, no name read as a copy's. -/
def exprOpNames (e : Expression.Expr) : List String := (Lambda.LExpr.getOps e).map (·.name)

/-- `exprOpNames`, memoized by the expression's address (see `Strata.PtrCache`). -/
abbrev OpNamesCache := Strata.PtrCache.PtrCache exprOpNames

/-- `exprOpNames e`, from the cache. -/
def OpNamesCache.names (e : Expression.Expr) : StateM OpNamesCache (List String) := do
  let k : Strata.PtrCache.PtrCacheM exprOpNames e := fun c => (⟨exprOpNames e, rfl⟩, c)
  return (← Strata.PtrCache.evalPtrCache e k).output

/-- The names of the functions of `fns` whose definitions an obligation reading the functions
    `seeds` reaches: `seeds`, and every function of `fns` mentioned by the body or the own axioms
    of a function reached, as the SMT encoder encodes them. Names are matched as written: the
    encoded program names each copy of a polymorphic function by its own name, and a function
    named like a copy reaches no other function. -/
def reachedFunctions (fns : Std.HashMap String Function) (seeds : List String) :
    Std.HashSet String := Id.run do
  let mut reached : Std.HashSet String := Std.HashSet.ofList seeds
  let mut frontier := reached.toList
  -- Each round reaches at least one more function of `fns`, or ends; a name enters `frontier`
  -- only when it enters `reached`, so each function is expanded once.
  for _ in [0:fns.size + 1] do
    if frontier.isEmpty then break
    let mut next := []
    for n in frontier do
      let some f := fns.get? n | continue
      for e in f.body.toList ++ f.axioms do
        for m in exprOpNames e do
          let (known, r) := reached.containsThenInsert m
          reached := r
          unless known do next := m :: next
    frontier := next
  return reached
/-- The functions of the program `p`, by name. -/
def Program.functionMap (p : Program) : Std.HashMap String Function :=
  p.decls.foldl (fun m d => d.funcs.foldl (fun m f => m.insert f.name.name f) m) {}

/-- The functions of `fns` the obligation of `r` reaches, through its assumptions and the
    definitions of the functions it mentions (`reachedFunctions`). The function names of each
    expression of the obligation are read from `OpNamesCache`, so the expressions consecutive
    obligations share are read once. -/
def VCResult.reachedInCached (fns : Std.HashMap String Function) (r : VCResult) :
    StateM OpNamesCache (Std.HashSet String) := do
  let ob := r.obligation
  let mut seeds : Std.HashSet String := Std.HashSet.ofList (← OpNamesCache.names ob.obligation)
  for pc in ob.assumptions do
    for entry in pc do
      match entry with
      | .assumption _ e _ | .varDecl _ _ (.det e) =>
        seeds := seeds.insertMany (← OpNamesCache.names e)
      | .varDecl _ _ .nondet => pure ()
      | .distinct _ es => for e in es do seeds := seeds.insertMany (← OpNamesCache.names e)
  return reachedFunctions fns seeds.toList

/-- Whether the types `ty` names are all built in (`Core.KnownTypes`, at the arity used); a type
    variable is not. -/
def builtinTy : LMonoTy → Bool
  | .ftvar _ => false
  | .bitvec _ => true
  | .tcons n args => Core.KnownTypes.contains { name := n, metadata := args.length } &&
      builtinTys args
where
  /-- `builtinTy` of each of `tys`. -/
  builtinTys : List LMonoTy → Bool
    | [] => true
    | t :: ts => builtinTy t && builtinTys ts

/-- Whether the annotations of `e` name only built-in types (`builtinTy`), with a quantifier
    somewhere in `e`, as the pair (built-in only, has a quantifier). An operator or binder without
    a type, or a read of a location, counts as not built in. -/
def builtinQuantified : Expression.Expr → Bool × Bool
  | .const .. | .bvar .. => (true, false)
  | .op _ _ ty => (ty.any builtinTy, false)
  | .read .. => (false, false)
  | .abs _ _ ty e => let (b, q) := builtinQuantified e; (ty.any builtinTy && b, q)
  | .quant _ _ _ ty tr e =>
    let (b, _) := builtinQuantified tr
    let (b', _) := builtinQuantified e
    (ty.any builtinTy && b && b', true)
  | .app _ f e | .eq _ f e =>
    let (b, q) := builtinQuantified f
    let (b', q') := builtinQuantified e
    (b && b', q || q')
  | .ite _ c t e =>
    let (b, q) := builtinQuantified c
    let (b', q') := builtinQuantified t
    let (b'', q'') := builtinQuantified e
    (b && b' && b'', q || q' || q'')

/-- Whether an own axiom `a` that reaches no function may change a query that reads nothing of
    it. Sharing no function with the query, it shares only types: it may bound the size of a type
    the query reads, and it contradicts every query when it is false. So it counts when it names a
    type that is not built in (`builtinTy`), such as `forall a, b : T :: a == b`, and when it has
    no quantifier, such as `false`, unless it is `true`. An axiom over built-in types alone with a
    quantifier, such as `forall y : int :: y + 0 == y`, is taken to hold: false, it would
    contradict the built-in theories by itself. -/
def axiomConstrainsAlone (a : Expression.Expr) : Bool :=
  match a with
  | .const _ (.boolConst true) => false
  | _ => let (b, q) := builtinQuantified a; !(b && q)

/-- The prefixes of copies' names (`NameMangling.copyPrefixOf?`) that a name the program `p`
    declares starts with, followed by `#`. -/
def Program.copyPrefixesTaken (p : Program) : Std.HashSet String :=
  p.decls.foldl (init := {}) fun s d =>
    (d.name.name :: d.funcs.map (·.name.name)).foldl (init := s) fun s n =>
      (NameMangling.copyPrefixOf? n).elim s s.insert

/-- The function of the input program that the function named `n` of the encoded program is a
    copy of, or `n` itself; `taken` is `Program.copyPrefixesTaken` of the input program.
    Monomorphization marks only the copies it adds to the factory (`FuncAttr.monoCopyOf`): a copy
    of a function the program declares is a declaration of the encoded program and carries no
    mark, and a mark on a declared function does not make it a copy (`Env.addFactoryFunc`,
    `ContextualRewrite.withoutCopyMarks`). So `n` is read as a copy by its name, and only under a
    prefix that no name of the input program starts with, as monomorphization chooses its copies'
    prefix (`NameMangling.choosePrefix_fresh`). A function the program declares named like a
    copy, such as `$__mono#f#int`, and a name built from one by a suffix, start with a prefix of
    `taken`, so each is read as itself. -/
def copyBase (taken : Std.HashSet String) (n : String) : String :=
  match NameMangling.copyPrefixOf? n with
  | some q => if taken.contains q then n else NameMangling.demangledBaseName q n
  | none => n

/-- The functions of the program `p` with own axioms (`Function.axioms`), by name. -/
def Program.ownAxiomFns (p : Program) : Std.HashMap String Function :=
  p.decls.foldl (init := {}) fun m d =>
    (d.funcs.filter (!·.axioms.isEmpty)).foldl (fun m f => m.insert f.name.name f) m

/-- The functions whose own axioms (`Function.axioms`) the SMT encoder emits only with them, each
    with the functions of `fns` its axioms reach, directly or through the definitions of the
    functions they mention (`reachedFunctions`), and whether one of its axioms reaches no function
    and may change any query (`axiomConstrainsAlone`): each function of `fns` with axioms that is a
    function of `own` (`Program.ownAxiomFns` of the input program) or a copy of one (`copyBase`
    under `taken`), under its own name, since each copy of a polymorphic function is encoded with
    its own copy of the axioms; and each function of `own` of which `fns` has no copy, with its
    axioms as the input program gives them. The per-constructor axioms of a recursive function are
    generated into the encoded program `fns` comes from, not into the input; they define only the
    function, so they do not count. -/
def ownAxiomReach (own : Std.HashMap String Function) (taken : Std.HashSet String)
    (fns : Std.HashMap String Function) : List (String × List String × Bool) :=
  if own.isEmpty then [] else
  let reach (axs : List Expression.Expr) : List String :=
    (reachedFunctions fns (axs.flatMap exprOpNames)).toList.filter fns.contains
  let entry (axs : List Expression.Expr) : List String × Bool :=
    (reach axs, axs.any fun a => (reach [a]).isEmpty && axiomConstrainsAlone a)
  let (copies, covered) := fns.fold (init := (([] : List (String × List String × Bool)),
      (∅ : Std.HashSet String))) fun (acc, covered) n f =>
    let o := copyBase taken n
    if !own.contains o || f.axioms.isEmpty then (acc, covered)
    else ((n, entry f.axioms) :: acc, covered.insert o)
  own.fold (init := copies) fun acc n f =>
    if covered.contains n then acc else (n, entry f.axioms) :: acc

/-- Whether a query reaching the functions `reached` omits axioms that could change its answer,
    for the functions with own axioms `attached` (`ownAxiomReach`): it reaches no
    definition of some function of `attached`, matched by its name in the encoded program (a
    copy of a polymorphic function by its own name), and it reaches a function that function's
    axioms reach, or one of those axioms reaches no function and may change any query
    (`axiomConstrainsAlone`). The SMT encoder emits a function's own axioms only with the
    function, so such a query omits them, and a satisfiable answer to it refutes only that
    query. Axioms that reach functions, none of which the query reads, constrain only symbols it
    does not mention, so omitting them leaves its answer unchanged. -/
def omitsOwnAxioms (attached : List (String × List String × Bool))
    (reached : Std.HashSet String) : Bool :=
  attached.any fun (f, mentioned, alone) =>
    !reached.contains f && (alone || mentioned.any reached.contains)

/-- The recursive functions of `fns` the SMT encoder declares uninterpreted though they have a
    body: those without the per-constructor axioms that carry the definition of a `@[cases]`
    function, when recursive functions are not emitted as `define-fun-rec` (`defineFunRec`,
    from `VerifyOptions.recursiveFnsAsDefineFunRec`). A function without axioms has none, as
    when `recursiveAxioms` did not run or the function has no `@[cases]`; so has one with own
    axioms, to which `generateRecursiveAxioms` adds none: one of `own`, the functions with own
    axioms by name, or a copy of one (`copyBase` under `taken`). A model may give such a function
    values its body rules out. -/
def undefinedRecursiveFunctions (fns own : Std.HashMap String Function)
    (taken : Std.HashSet String) (defineFunRec : Bool) : List String :=
  if defineFunRec then [] else
  fns.fold (init := []) fun acc n f =>
    if f.isRecursive && f.body.isSome && (f.axioms.isEmpty || own.contains (copyBase taken n))
    then n :: acc else acc

/-- The reason a lift gives for not confirming a counterexample to a query that omits own axioms
    of a function (`omitsOwnAxioms`): the replay does not read them either. The marking
    (`VCResult.markUnencodedFunctionAxioms`) records it on the result before the lift, and the
    report stage demotes the lift's `sat` of a result that carries it (`VCResult.demoteSat`). -/
def unencodedAxiomsDemotion : String :=
  "the query leaves out axioms of a function, which the replay does not read"

/-- `results` with the outcome of each result whose query may be satisfiable only by a model
    Core rules out marked as dropping axioms (`VCOutcome.withAxiomsDropped`), as pruning marks a
    query it drops axioms from, so its `sat` is reported `unknown` with its model. The query
    either omits own axioms of a function of the program `input` that could change its answer
    (`omitsOwnAxioms`), and then the result also gets the lift reason `unencodedAxiomsDemotion`;
    or it reaches a recursive function of `encoded`, the program it is encoded from, that the
    encoder declares without its definition (`undefinedRecursiveFunctions`, under
    `defineFunRec`), and then the index of the result is returned too, with the names of those
    functions it reaches and of every recursive function with a body it reaches, when a check
    came back with a model (`SMT.Result.hasModel`), so that the caller can ask it again with those definitions
    (`VCResult.reaskWithRecDefs`). A result whose query reaches neither keeps its verdict. What
    each test reads is collected once per program, and each result's reached functions once
    (`VCResult.reachedInCached`). -/
def VCResult.markUnencodedFunctionAxioms (input encoded : Program) (defineFunRec : Bool)
    (results : VCResults) : VCResults × Array (Nat × List String × List String) :=
  let fns := encoded.functionMap
  let own := input.ownAxiomFns
  let taken := input.copyPrefixesTaken
  let attached := ownAxiomReach own taken fns
  let undefined := undefinedRecursiveFunctions fns own taken defineFunRec
  if attached.isEmpty && undefined.isEmpty then (results, #[]) else
  let mark (r : VCResult) : VCResult :=
    { r with outcome := r.outcome.map fun o => { o with axiomsDropped := true }.withAxiomsDropped }
  let go : StateM OpNamesCache (VCResults × Array (Nat × List String × List String)) :=
    results.zipIdx.foldlM (init := (#[], #[])) fun (out, again) (r, i) => do
      let reached ← r.reachedInCached fns
      if omitsOwnAxioms attached reached then
        return (out.push { mark r with liftDemotion := r.liftDemotion <|> some unencodedAxiomsDemotion },
          again)
      let undefinedReached := undefined.filter reached.contains
      if undefinedReached.isEmpty then return (out.push r, again)
      let sat := match r.outcome with
        | .ok o => o.satisfiabilityProperty.hasModel || o.validityProperty.hasModel
        | .error _ => false
      let recReached := reached.toList.filter fun n =>
        (fns.get? n).any fun f => f.isRecursive && f.body.isSome
      return (out.push (mark r),
        if sat then again.push (i, undefinedReached, recReached) else again)
  go.run' Strata.PtrCache.PtrCache.empty

/-- Whether `r` decides every check `options` asks of its obligation: each came back `sat` or
    `unsat`. -/
def VCResult.decides (options : VerifyOptions) (r : VCResult) : Bool :=
  match r.outcome with
  | .ok o =>
    let (satCheck, validCheck) := checksFor r.obligation.property r.obligation.metadata options
    (!satCheck || o.satisfiabilityProperty.isDecided) &&
      (!validCheck || o.validityProperty.isDecided)
  | .error _ => false

/-- Discharge `obligations`, in order, against the environment `E` built for the program they
    come from: each is asked of the solver `mkDischarge` gives, after the evaluator and the
    pruning the options ask for. `verifySingleEnv` sends a whole program's obligations through
    here; a back end that has already read the obligations sends one at a time. The VC check
    evaluates under `vcCheckFactory` (by default `E`'s factory), and the `i`-th obligation's
    counterexample is reconstructed through `extractionLinks[i]` when it is `some`: the
    back-link and the extracted obligation it is paired with, which the `i`-th obligation is
    without some of its definitions.

    Under aggressive or precise pruning, a goal whose pruned query the solver answers `sat`
    (`VCResult.isPrunedSat`) is asked again with no axiom pruned. That query still leaves out
    the definitions the goal does not read (`unreadDefinitions`), which cannot change its
    answer, so it is the goal's query with every axiom rather than the whole program. When that
    query decides the goal (`VCResult.decides`), the goal reports its answer, on the unpruned
    obligation it asked, with the solver log of both queries, the pruned one's first: a `sat`
    then refutes the goal itself, and an `unsat` proves it. Otherwise the pruned query's result
    stands, which reports its `sat` as unknown (`VCOutcome.withAxiomsDropped`). Only such goals
    pay for a second query. Directed pruning asks none, which keeps its cost: its pruned `sat`
    reports unknown.

    Under `stopOnFirstError`, the run stops at the first obligation the solver or the evaluator
    does not prove, judged on its result after the VC check, as the run reports it
    (`VCResult.stopsRun`; no phase has validated it yet), and every obligation after it is
    reported as not checked (`VCResult.ofNotChecked`), so each obligation has a result. Under
    aggressive or precise pruning, the goal the run would stop at is first asked its second
    query; when that proves it, the run goes on with the goals after it, so it stops at the
    first goal whose final result is not a proof. -/
def dischargeObligations (E : Env) (obligations : ProofObligations Expression)
    (options : VerifyOptions)
    (counter : IO.Ref Nat) (tempDir : System.FilePath)
    (axiomCache : Option IrrelevantAxioms.Cache := .none)
    (axiomNames : List String := [])
    (axiomProgram : Option Program := .none)
    (mkDischarge : MkDischargeFn := mkDischargeFn)
    (vcCheckFactory : Option (Thunk (@Lambda.Factory CoreLParams)) := none)
    (extractionLinks : Thunk (Array (Option ObligationExtraction.LinkedObligation)) :=
      Thunk.pure #[])
    (pctx : PipelineContext) :
    EIO Message (VCResults × Statistics) := do
  let asksAgain := (options.removeIrrelevantAxioms == .Aggressive ||
    options.removeIrrelevantAxioms == .Precise) && axiomCache.isSome
  if !asksAgain then
    let (results, stats, _) ← dischargeObligationsOnce E obligations options counter tempDir
      axiomCache axiomNames axiomProgram mkDischarge vcCheckFactory extractionLinks pctx
    return (results, stats)
  -- The obligations asked for, each with its back-link, so that a result's index is its
  -- obligation's.
  let kept := obligations.zipIdx.filter fun (ob, _) => match options.obligationsToVerify with
    | some labels => labels.contains ob.label
    | none => true
  let obs := kept.map (·.1)
  let links : Thunk (Array (Option ObligationExtraction.LinkedObligation)) :=
    Thunk.mk fun _ => kept.map fun (_, i) => (extractionLinks.get[i]?).join
  let options := { options with obligationsToVerify := none }
  -- `results`, the results of the obligations from `start` on, with each pruned `sat` among them
  -- asked again with every axiom; `pruned` gives their pre-pruning obligations.
  let askAgain (start : Nat) (results : VCResults)
      (pruned : Array (Nat × ProofObligation Expression)) :
      EIO Message (VCResults × Nat) := do
    let again := pruned.filter fun (i, _) => (results[i]?.map (·.isPrunedSat)).getD false
    if again.isEmpty then return (results, 0)
    -- Its statistics are left out: they would count these goals as obligations a second time.
    let (unpruned, _, _) ← dischargeObligationsOnce E (again.map (·.2))
      { options with removeIrrelevantAxioms := .Off, stopOnFirstError := false } counter tempDir
      (mkDischarge := mkDischarge) (vcCheckFactory := vcCheckFactory)
      (extractionLinks := Thunk.mk fun _ => again.map fun (i, _) => (links.get[start + i]?).join)
      (pctx := pctx)
    -- A second answer that decides nothing leaves the pruned result, with the Lean export the
    -- second check held back (`VCResult.leanExportLater`).
    let results := (again.zip unpruned).foldl (init := results) fun rs ((i, _), r) =>
      if !r.decides options then
        rs.modify i fun pr =>
          { pr with leanExportLater := r.leanExportLater.orElse fun _ => pr.leanExportLater }
      else
      rs.modify i fun prunedResult => match prunedResult.outcome, r.outcome with
        | .ok po, .ok o =>
          { r with outcome := .ok { o with solverLog := po.solverLog ++ o.solverLog } }
        | _, _ => r
    return (results, again.size)
  -- One segment per stop under `stopOnFirstError`; a single segment without it.
  let mut results : VCResults := #[]
  let mut stats : Statistics := {}
  let mut asked := 0
  let mut start := 0
  repeat
    let segment := obs.extract start obs.size
    let segmentLinks := Thunk.mk fun _ => links.get.extract start obs.size
    let (rs, st, pruned) ← dischargeObligationsOnce E segment options counter tempDir
      axiomCache axiomNames axiomProgram mkDischarge vcCheckFactory segmentLinks pctx
    stats := stats.merge st
    let (rs, n) ← askAgain start rs pruned
    asked := asked + n
    -- The first goal the segment did not ask (`unasked`), and the first asked goal whose final
    -- result stops the run (`stops`). With parallel workers, goals after the one the segment
    -- stopped at may have been asked too.
    let unasked := if options.stopOnFirstError then rs.findIdx? (·.isNotChecked) else none
    let stops := rs.findIdx? fun r => !r.isNotChecked && r.stopsRun
    match unasked, stops with
    | some n, none => results := results ++ rs.extract 0 n; start := start + n
    | some n, some f =>
      -- A goal before the unasked ones stops the run: the run stops there.
      if f < n then results := results ++ rs; break
      -- The second query proved the goal the segment stopped at: go on from the unasked goals.
      results := results ++ rs.extract 0 n; start := start + n
    | none, _ => results := results ++ rs; break
    if start ≥ obs.size then break
  -- Each obligation counted once, however many segments asked it, and the ones
  -- `obligationsToVerify` leaves out too, as without a second query.
  let numKey := s!"{Evaluator.Stats.verify_numObligations}"
  let counted : Statistics := { data := stats.data.insert numKey (obligations.size : Int) }
  return (results, counted.increment "verify_prunedSatAskedAgain" asked)

/-- The obligations of `p` as `extractObligations` extracts them, each with the back-link of
    its linked extraction (`extractLinkedObligations`) when the linked obligation is the same
    obligation, field by field; one that differs carries no link, so its counterexample is not
    lifted. -/
def extractVerifiedObligations (p : Program) :
    Except String
      (Array (ProofObligation Expression × Option ObligationExtraction.ExtractBackLink)) := do
  let obs ← ObligationExtraction.extractObligations p
  match ObligationExtraction.extractLinkedObligations p with
  | .ok linked =>
    if linked.size = obs.size then
      pure (obs.zipWith (fun ob (lob, link) =>
        if lob.label = ob.label ∧ lob.property = ob.property ∧ lob.assumptions = ob.assumptions ∧
            lob.obligation = ob.obligation ∧ lob.metadata = ob.metadata then (lob, some link)
        else (ob, none)) linked)
    else pure (obs.map (·, none))
  | .error _ => pure (obs.map (·, none))

/-- What selecting reconstruction inputs after the fact needs of the obligation program,
    each part built on first use: the constructor names its models' terms are lifted with,
    the factory the VC check evaluates under, and the obligations of
    `extractVerifiedObligations` with their back-links. -/
structure CELInputs where
  /-- The names of the constructors of the obligation program's datatypes. -/
  constructorNames : Thunk (Std.HashSet String)
  /-- The VC check's factory: the program's functions unfolded (`inlineBodiedFunctions`), with
      a division by zero evaluated as the lift evaluates it where the probe table gives no value
      (`extendDivZero`). -/
  factory : Thunk (@Lambda.Factory CoreLParams)
  /-- `factory` without Lean's value at an integer zero divisor
      (`extendDivZero (ints := false)`), so that every value a replay under it reads at one is
      the model's: the lift replays with it to tell whether a stop at an assumption comes only
      from Lean's value. -/
  modelOnlyDivZeroFactory : Thunk (@Lambda.Factory CoreLParams)
  /-- The program's obligations, each with its extraction back-link when it has one. -/
  linked : Thunk (Array (ProofObligation Expression × Option ObligationExtraction.ExtractBackLink))

/-- The `CELInputs` of the obligation program `oblProgram` under the pipeline's `factory`: the
    default back end's (`verifySingleEnv`). -/
def CELInputs.of (options : VerifyOptions) (oblProgram : Program)
    (factory : @Lambda.Factory CoreLParams) : CELInputs :=
  -- The program's functions unfolded. Building fails only where building `oblProgram` itself
  -- fails: `inlineBodiedFunctions` only adds the `inline` attribute, which `buildEnv` does not
  -- read.
  let unfolded : Thunk (@Lambda.Factory CoreLParams) := Thunk.mk fun _ =>
    match Core.buildEnv options (Core.Program.inlineBodiedFunctions oblProgram)
        factory (registerCustomFunctions := true) with
    | .ok (E, _) => E.factory
    | .error _ => factory
  { constructorNames := Thunk.mk fun _ =>
      match Core.buildEnv options oblProgram factory (registerCustomFunctions := true) with
      | .ok (E, _) =>
        (E.datatypes.allDatatypes.foldl SMT.Context.addDatatype SMT.Context.default
          ).getConstructorNames
      | .error _ => {}
    factory := Thunk.mk fun _ => extendDivZero (unfolded.get)
    modelOnlyDivZeroFactory := Thunk.mk fun _ => extendDivZero (unfolded.get) (ints := false)
    linked := Thunk.mk fun _ => (extractVerifiedObligations oblProgram).toOption.getD #[] }

/-- The obligations `extractObligations` reads from a program, each without the generated
    definitions it does not use (see `pruneUnusedDefinitions`). A program handed to this back
    end directly may still have a variable named like a function; such variables are renamed
    apart first, as the pipeline's last phase does, so no program is refused for it. -/
def obligationsOf (oblProgram : Program)
    (factory : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
    Except Message (ProofObligations Expression) :=
  match Core.ObligationExtraction.extractObligations
      (Core.ObligationExtraction.separated oblProgram factory) with
  | .ok obs => .ok (obs.map pruneUnusedDefinitions)
  | .error e => .error (Message.fromFormat f!"ObligationExtraction error: {e}")

/-- What the default back end builds for an obligation program, kept for the model search: the
    environment, the obligations it discharged, and the VC check's inputs. -/
structure FirstPass where
  env : Env
  obligations : ProofObligations Expression
  cel : CELInputs

/-- What the default back end builds for the obligation program `oblProgram` (`FirstPass`). -/
private def FirstPass.of (options : VerifyOptions) (oblProgram : Program)
    (factory : @Lambda.Factory CoreLParams) : Except Message FirstPass := do
  let E ← Core.buildEnv options oblProgram factory (registerCustomFunctions := true) |>.map (·.1)
  let obligations ← obligationsOf oblProgram factory
  pure { env := E, obligations, cel := CELInputs.of options oblProgram factory }

private
def verifySingleEnv (oblProgram : Program)
    (factory : @Lambda.Factory CoreLParams)
    (options : VerifyOptions)
    (counter : IO.Ref Nat) (tempDir : System.FilePath)
    (axiomCache : Option IrrelevantAxioms.Cache := .none)
    (axiomNames : List String := [])
    (axiomProgram : Option Program := .none)
    (mkDischarge : MkDischargeFn := mkDischargeFn)
    (firstPass? : Option (IO.Ref (Option FirstPass)) := none)
    (pctx : PipelineContext) :
    EIO Message (VCResults × Statistics) := do
  -- The SMT encoding context, from the obligations program itself.
  let fp ← EIO.ofExcept (FirstPass.of options oblProgram factory)
  let E := fp.env
  -- The VC check evaluates each obligation with the program's own functions unfolded and a
  -- bitvector division by zero evaluated as the lift does (`CELInputs.factory`); the SMT
  -- encoding keeps using `E`, so the solver sees the functions exactly as before. That factory
  -- and the obligations' back-links are built on first use, by a result with a model. The links
  -- are those of `extractVerifiedObligations`, index for index with the discharged obligations
  -- (`extractVerifiedObligations_fst`).
  let cel := fp.cel
  let extractionLinks : Thunk (Array (Option ObligationExtraction.LinkedObligation)) :=
    Thunk.mk fun _ => cel.linked.get.map fun (lob, link?) => link?.map (lob, ·)
  let obligations := fp.obligations
  if let some ref := firstPass? then ref.set (some fp)
  dischargeObligations E obligations options counter tempDir axiomCache axiomNames axiomProgram
    mkDischarge (some cel.factory) extractionLinks pctx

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
    (firstPass? : Option (IO.Ref (Option FirstPass)) := none)
    (pctx : PipelineContext) :
    CoreSMTSolver :=
  fun factory oblProgram =>
    verifySingleEnv oblProgram factory options counter tempDir axiomCache
      axiomNames axiomProgram (mkDischarge := mkDischarge) (firstPass? := firstPass?) pctx

/-! ### The model search

Under `--model-search after-unknown` (`ModelSearchMode`), a check the solver leaves undecided is
asked again on its own, on its obligation under each encoding of `modelSearchEncodings` in turn,
with the solver's model finding on. Each encoding (`ObligationEncoding`) says what its answers
count for (`AnswerUse`), and `attemptAnswer` keeps only those. The one encoding, sequences as
records (`seqRecordEncoding`), is for finding models: a `sat` counts once the VC check of the
original obligation passes on its model, and an `unsat` does not count. -/

/-- The options the model search asks its encoded obligations under, from the run's `options`:
    - the array theory, so that a record's elements are an SMT array a solver can build;
    - the batch back end, every axiom (no pruning), and no stop at the first error;
    - no Lean export: an encoded obligation is not the check its label names;
    - no VC check or lift of the encoded obligations themselves (`celMode := .off`);
    - the model search's solver options (`modelSearchSolverOptions`), and no cvc5 retry with
      `--full-saturate-quant`;
    - the time limit `VerifyOptions.modelSearchTimeout`, by default the run's.
    cvc5's `mbqi` may run past its time limit, so when the run asks one check per query
    (`runAsksBothChecks` is false) and the time limit is not `0` (none), each
    run is also stopped one second after the time limit (`VerifyOptions.solverWallClockLimit`).
    A run whose queries may ask two checks, each with the time limit, gets no such stop. An
    obligation whose own metadata asks both checks in a run that asks one may have its second
    check stopped; it then keeps its first answer. -/
private def modelSearchOptions (options : VerifyOptions) : VerifyOptions :=
  let timeout := options.modelSearchTimeout.getD options.solverTimeout
  let oneCheck := !runAsksBothChecks options
  { options with modelSearchQuery := true, leanExport := none, useArrayTheory := true,
                 incremental := false,
                 removeIrrelevantAxioms := .Off, stopOnFirstError := false,
                 obligationsToVerify := none, celMode := .off,
                 solverOptions := options.solverOptions ++ modelSearchSolverOptions options.solver,
                 cvc5RetryFullSaturateQuant := false, cvc5FullSaturateQuant := false,
                 solverTimeout := timeout,
                 solverWallClockLimit :=
                   if timeout == 0 || !oneCheck then 0 else (timeout + 1) * 1000 }

/-- Whether an encoding asks `r` again: the run asked it (`VCResult.notChecked` is `none`), and
    some check `options` asks of its obligation is undecided (`VCResult.decides`), or the solver
    ran out of time on it. -/
private def VCResult.isUndecidedIn (options : VerifyOptions) (r : VCResult) : Bool :=
  if r.notChecked.isSome then false else
  match r.outcome with
  | .ok _ => !r.decides options
  | .error (.solverTimeout _) => true
  | .error _ => false

/-- Whether pruning may have dropped axioms from `r`'s obligation: its outcome says so
    (`VCOutcome.axiomsDropped`), or it is an error, which carries no such mark, in a run that
    prunes (pruning leaves covers whole). -/
private def VCResult.mayLackAxioms (options : VerifyOptions) (r : VCResult) : Bool :=
  match r.outcome with
  | .ok o => o.axiomsDropped
  | .error _ => options.removeIrrelevantAxioms != .Off && r.obligation.property != .cover

/-- The answer kept for one check of the obligation `ob` (`isValidityCheck` selects which), whose
    first query answered `first` and whose encoded obligation answered `second` under an encoding
    whose answers count for `uses`:
    - a decided `first` stands;
    - a `sat`, or an `unknown` with a candidate model, counts as `sat` when `uses` finds models and
      the model, `lifted`, passes the VC check of `ob` (`runVCCheckForResult` under `F`);
    - an `unsat` counts when `uses` proves;
    - otherwise `first` stands. -/
private def attemptAnswer [LiftWorkBudget] (uses : AnswerUse) (F : @Lambda.Factory CoreLParams)
    (ob : ProofObligation Expression) (isValidityCheck : Bool) (first second : SMT.Result)
    (lifted : Option FlaggedLExprModel) : SMT.Result × Option VCCheckOutcome :=
  if first.isDecided then (first, none) else
  match second with
  | .sat _ | .unknown (some _) =>
    if !uses.findsModels then (first, none) else
    let name := if isValidityCheck then "vc.val" else "vc.sat"
    let vc := runVCCheckForResult F vcCheckDefaultFuel ob name isValidityCheck second lifted
    if vc.adjusted matches .sat _ then (vc.adjusted, some vc) else (first, none)
  | .unsat => (if uses.proves then .unsat else first, none)
  | _ => (first, none)

/-- The result reported for `first` once its obligation, under the encoding `oe`, answered
    `second`. When the encoded obligation decides a check `first` leaves undecided, it is `first`
    with:
    - each check's kept answer (`attemptAnswer`), with the encoded obligation's model lifted with
      the constructor names `cn`, without the names `oe` owns;
    - an `oe.name` entry in the solver log;
    - that model as the counterexample, and each check's own model (`VCResult.checkModels`, which
      a SARIF message prints), read at the types of `first`'s obligation
      (`annotateFlaggedModel`), without a value that still holds a name `oe` owns, with the
      variables each lacks;
    - when the run lifts counterexamples, the model's replay on the original obligation through
      its back-link `link?`;
    - when `full?` gives the obligation as extracted, which holds every axiom of `first`'s, that
      obligation, which the encoding and the VC check read, and the outcome not marked as
      pruned (`VCOutcome.axiomsDropped`); without it, the mark when `first`'s obligation may lack
      axioms (`VCResult.mayLackAxioms`).
    Otherwise it is `first`. -/
private def VCResult.withAttempt (oe : ObligationEncoding) (F : @Lambda.Factory CoreLParams)
    (cn : Std.HashSet String) (options : VerifyOptions)
    (link? : Option ObligationExtraction.LinkedObligation) (first second : VCResult)
    (full? : Option (ProofObligation Expression) := none) : VCResult :=
  let undecided : VCOutcome := { satisfiabilityProperty := .unknown none,
                                 validityProperty := .unknown none }
  let o1 := match first.outcome with | .ok o => o | .error _ => undecided
  match second.outcome with
  | .error _ => first
  | .ok o2 =>
    let ob := full?.getD first.obligation
    -- The VC check of a kept model starts the lift's own stage, as in the back end.
    letI : LiftWorkBudget := options.vcCheckWork ob.label
    let (satCheck, valCheck) := checksFor ob.property ob.metadata options
    let lifted (r : SMT.Result) : Option FlaggedLExprModel := (r.liftModel? cn).map
      (·.filter fun (id, _, _) => !oe.ownsName id.name)
    let answer (check isVal : Bool) (a b : SMT.Result) : SMT.Result × Option VCCheckOutcome :=
      if check then attemptAnswer oe.uses F ob isVal a b (lifted b) else (a, none)
    let (sat, satVC) := answer satCheck false o1.satisfiabilityProperty o2.satisfiabilityProperty
    let (val, valVC) := answer valCheck true o1.validityProperty o2.validityProperty
    let decidedMore := (satCheck && !o1.satisfiabilityProperty.isDecided && sat.isDecided) ||
      (valCheck && !o1.validityProperty.isDecided && val.isDecided)
    if !decidedMore then first else
    let log : Array SolverPhaseLog :=
      (if satCheck then #[{ phase := s!"{oe.name}.sat", result := sat }] else #[]) ++
      (if valCheck then #[{ phase := s!"{oe.name}.val", result := val }] else #[])
    -- The VC check and the replay read the model as they read any model (`checkedModel`), at the
    -- types of `ob`.
    let satLifted := lifted sat
    let valLifted := lifted val
    -- A value that does not read back as a value of the program (such as a record longer than
    -- the read-back takes, `modelSeqElems?`) still holds a name of the encoding: its variable is
    -- left out of the model and reported missing.
    let ownsAny (e : Expression.Expr) : Bool :=
      (e.getOps.map (·.name) ++ e.freeVars.map (·.1.name)).any oe.ownsName
    let shown (m : Option FlaggedLExprModel) : LExprModel :=
      (annotateFlaggedModel F ob (m.getD [])).filterMap fun (id, e, _) =>
        if ownsAny e then none else some (id, e)
    -- The counterexample reported, each check's own model, and the variables each lacks, as a
    -- back end reports them (`VCResult.withModelsRead`, with the variables `first`'s reading
    -- asks for), from the models read back here.
    let (requested, keep) := match first.modelReading with
      | some rd =>
        let isReported := Core.SMT.isReportedName rd.definedNames
        (rd.requested.filter fun v => isReported v && !rd.constants.contains v, isReported)
      | none => ((obligationReadVars ob).map (·.1.name), fun _ => true)
    let (shownSat, shownVal) := (shown satLifted, shown valLifted)
    -- The model reported: a cover's from its satisfiability check (a model where the goal
    -- holds), an assertion's from its validity check (a counterexample), as the reconstruction
    -- reads them (`selectReconstructionInputs`); the other check's when that one has none.
    let (model, report) := ModelReport.of requested keep
      (if first.obligation.property matches .cover then
        (if sat matches .sat _ then shownSat else if val matches .sat _ then shownVal
          else shownSat)
      else
        (if val matches .sat _ then shownVal else if sat matches .sat _ then shownSat
          else shownVal))
      (shownSat, shownVal)
    let atCheck m := LExprModel.atCheck ob.metadata m
    let missingAt := LExprModel.missingAtCheck ob.metadata
    let reconstruction : Reconstruction :=
      if !options.liftsCounterexamples then first.reconstruction else
      .pending (selectReconstructionInputs ob.property sat val cn F ob link?
        satLifted valLifted)
    -- Without `full?`, an obligation that may lack axioms keeps the mark, so that its `sat`
    -- reports as `unknown` (`VCOutcome.withAxiomsDropped`).
    let mayLackAxioms := full?.isNone && first.mayLackAxioms options
    { first with
      obligation := ob
      outcome := .ok { o1 with satisfiabilityProperty := sat, validityProperty := val,
                               solverLog := o1.solverLog ++ o2.solverLog ++ #[log],
                               axiomsDropped := mayLackAxioms,
                               prunedSat := o1.prunedSat && full?.isNone }
      lexprModel := atCheck model, modelMissing := missingAt report.missing,
      checkModelMissing := (missingAt report.checkMissing.1, missingAt report.checkMissing.2),
      checkModels := (some (atCheck report.checkModels.1), some (atCheck report.checkModels.2)),
      -- The model stays the one read back here: the solver's holds the encoded values.
      modelReading := none,
      reconstruction, probeTable := [], probeRequery := none,
      liftStageWorkLeft :=
        match (if ob.property matches .cover then satVC else valVC) with
        | some vc => VCResult.ownStageStart (some vc) true fun _ => options.vcCheckWork ob.label
        | none => first.liftStageWorkLeft }

/-- The obligations `obs` of the obligation program `oblProgram` under the encoding `enc`
    (`ModelSearchEncoding.encodeAll`), with the program the encoded obligations are asked in and
    its factory.
    - An operator is read as the function it names, a monomorphized copy's original
      (`SMT.encodedOpName`), in the factory of the obligation program's environment
      (`envFactory`); a function of the factory
      the program does not declare whose type mentions an encoded type is `foreign`.
    - The factory gains Core's map `select` and `update`, which a monomorphized factory may hold
      only as copies.
    - Only z3 is asked an obligation whose encoding quantifies over a value that holds an array:
      its model finding builds models of such a quantifier without constant arrays. With another
      solver, a program whose declarations have such a quantifier gets `none` before it reads
      `envFactory`.
    - When the encoding's answers `uses` count for models only, a declaration that does not
      rewrite is weakened (`ModelSearchEncoding.rewriteDecls`).
    `none` when no obligation is encoded or the declarations do not rewrite. -/
private def encodeObligations (enc : ModelSearchEncoding) (uses : AnswerUse)
    (options : VerifyOptions)
    (oblProgram : Program) (factory : @Lambda.Factory CoreLParams)
    (envFactory : Thunk (Option (@Lambda.Factory CoreLParams)))
    (obs : Array (ProofObligation Expression)) : Option EncodedObligations := do
  let datatypes := ContextualRewrite.programDatatypes oblProgram
  let askArrays := solverFileName options.solver == "z3"
  if !askArrays &&
      (ModelSearchEncoding.declExprs oblProgram.decls).any (enc.overArrays datatypes) then
    none
  let F0 ← envFactory.get
  let base (n : String) : String := SMT.encodedOpName F0 ⟨n, ()⟩
  -- A function of `factory` (Core's and the caller's, which the program does not declare) whose
  -- declared type mentions an encoded type: the encoding does not know its meaning.
  let foreign (n : String) : Bool := match factory[base n]? with
    | some f => (f.output :: f.inputs.map (·.2)).any enc.mentions
    | none => false
  let info : ModelSearchEncoding.ProgramInfo := { base, foreign, datatypes, wf := enc.wf datatypes }
  let (decls, encoded) ← ModelSearchEncoding.encodeAll enc info oblProgram.decls
    askArrays obs (weaken := !uses.proves)
  let mapOps := #[mapSelectFunc.func, mapUpdateFunc.func].filter fun f =>
    (factory[f.name.name]?).isNone
  pure { program := { decls }, factory := factory.append mapOps, encoded }

/-- What the answers of the sequence-record encoding count for: models only. -/
private def seqRecordUses : AnswerUse := .models

/-- Sequences as records (`SeqRecordRewrite.encoding`), for finding models: a solver can build
    every finite list as a record, which the factory's axioms of `Sequence` do not allow. Its
    `unsat` does not count: the encoded obligation need not be equivalent to the original. -/
def seqRecordEncoding : ObligationEncoding where
  name := "seqRecord"
  uses := seqRecordUses
  options := modelSearchOptions
  encode := encodeObligations SeqRecordRewrite.encoding seqRecordUses
  ownsName n := ModelSearchEncoding.isValueName n || SeqRecordRewrite.encoding.ownsName n

/-- The encodings the model search asks an undecided check under, in order. -/
def modelSearchEncodings : List ObligationEncoding := [seqRecordEncoding]

/-- The assumptions and distinct facts of an obligation, in order: its path-condition entries
    other than definitions, which a back end may keep or drop. -/
private def obligationFacts (ob : ProofObligation Expression) :
    List (Imperative.PathConditionEntry Expression) :=
  ob.assumptions.flatten.filter fun e => !(e matches .varDecl ..)

/-- The indices of the obligations `obs`, by label. -/
private def obligationsByLabel (obs : Array (ProofObligation Expression)) :
    Std.HashMap String (Array Nat) :=
  obs.zipIdx.foldl (init := {}) fun m (ob, j) =>
    m.alter ob.label fun js? => some ((js?.getD #[]).push j)

/-- Whether the extracted obligation `c` can be the one the discharged obligation `ob` comes
    from: the same label, metadata and goal, and the facts of `ob` among those of `c`, in order
    (pruning only takes assumptions out; `obligationFacts`). -/
private def extractedFits (ob c : ProofObligation Expression) : Bool :=
  c.label == ob.label && c.metadata == ob.metadata && c.obligation == ob.obligation &&
    (obligationFacts ob).isSublist (obligationFacts c)

/-- The index, among the extracted obligations `obs` (with `byLabel`, `obligationsByLabel`), of
    the one the discharged obligation `ob` comes from: the one of its label, metadata and goal,
    when one obligation has them; when several do (the paths of one check, or two checks with
    the same label and metadata), the one that fits it (`extractedFits`), when exactly one
    does. -/
private def extractedIndex (obs : Array (ProofObligation Expression))
    (byLabel : Std.HashMap String (Array Nat)) (ob : ProofObligation Expression) : Option Nat :=
  let same := ((byLabel[ob.label]?).getD #[]).filter fun j => match obs[j]? with
    | some c => c.metadata == ob.metadata && c.obligation == ob.obligation
    | none => false
  let fits := if same.size ≤ 1 then same else
    same.filter fun j => (obs[j]?).any (extractedFits ob)
  if fits.size == 1 then fits[0]? else none

/-- The results `results` of the obligation program `oblProgram` under `factory`, each one still
    undecided (`VCResult.isUndecidedIn`) asked again on its obligation under the encoding `oe`,
    under `oe.options` with `mkDischarge`, and reported as `VCResult.withAttempt` decides. The VC
    check evaluates under the factory of `CELInputs.of`, as the first query's does. A
    counterexample replays through the back-link of the result's obligation as extracted (the one
    of its label, metadata and goal, and of its assumptions when several share those), when
    exactly one is. A result whose obligation `oe` does not encode stays as it is. -/
private def askUnder (oe : ObligationEncoding) (options : VerifyOptions) (counter : IO.Ref Nat)
    (tempDir : System.FilePath) (mkDischarge : MkDischargeFn)
    (factory : @Lambda.Factory CoreLParams) (oblProgram : Program) (results : VCResults)
    (firstPass? : Option FirstPass) (pctx : PipelineContext) : EIO Message VCResults := do
  let undecided := results.zipIdx.filter (·.1.isUndecidedIn options)
  if undecided.isEmpty then return results
  -- What the default back end built, when it ran (`FirstPass`); else each built on first use.
  let cel := match firstPass? with
    | some fp => fp.cel
    | none => CELInputs.of options oblProgram factory
  let envFactory : Thunk (Option (@Lambda.Factory CoreLParams)) := match firstPass? with
    | some fp => Thunk.pure (some fp.env.factory)
    | none => Thunk.mk fun _ =>
      (Core.buildEnv options oblProgram factory (registerCustomFunctions := true)).toOption.map
        (·.1.factory)
  -- The program's obligations and the indices of each label's.
  let allObs : Thunk (Array (ProofObligation Expression)) := match firstPass? with
    | some fp => Thunk.pure fp.obligations
    | none => Thunk.mk fun _ => (obligationsOf oblProgram factory).toOption.getD #[]
  let byLabel : Thunk (Std.HashMap String (Array Nat)) :=
    Thunk.mk fun _ => obligationsByLabel allObs.get
  -- The extracted obligation a result's discharged obligation comes from (`extractedIndex`).
  let extracted (ob : ProofObligation Expression) : Option Nat :=
    extractedIndex allObs.get byLabel.get ob
  -- Each undecided result's extracted obligation, found once, for the results that read it:
  -- those whose counterexample is lifted, and those whose obligation may lack axioms.
  let extractedAt : Std.HashMap Nat (Option Nat) := undecided.foldl (init := {}) fun m (r, i) =>
    if options.liftsCounterexamples || r.mayLackAxioms options then
      m.insert i (extracted r.obligation)
    else m
  -- The back-link is read only when the run lifts counterexamples.
  let linkAt (i : Nat) : Option ObligationExtraction.LinkedObligation :=
    if !options.liftsCounterexamples then none else
    ((extractedAt[i]?).join.bind fun j => cel.linked.get[j]?).bind fun (lob, link?) =>
      link?.map (lob, ·)
  -- A result whose obligation may lack axioms pruning dropped is asked on its obligation as
  -- extracted, which holds them all, so that its VC check reads them.
  let fullAt (r : VCResult) (i : Nat) : Option (ProofObligation Expression) :=
    if !r.mayLackAxioms options then none else (extractedAt[i]?).join.bind (allObs.get[·]?)
  let some eo := oe.encode options oblProgram factory envFactory
      (undecided.map fun (r, i) => (fullAt r i).getD r.obligation)
    | return results
  let asked := (undecided.zip eo.encoded).filterMap fun ((_, i), c) => c.map (i, ·)
  if asked.isEmpty then return results
  let encOptions := oe.options options
  let .ok (E, _) := Core.buildEnv encOptions eo.program eo.factory
    (registerCustomFunctions := true)
    | return results
  let (second, _, _) ← pctx.withPhase oe.name do
    dischargeObligationsOnce E (asked.map (·.2)) encOptions counter tempDir
      (mkDischarge := mkDischarge) (pctx := pctx)
  let cn := (E.datatypes.allDatatypes.foldl SMT.Context.addDatatype SMT.Context.default
    ).getConstructorNames
  return (asked.zip second).foldl (init := results) fun rs ((i, _), r2) =>
    rs.modify i fun r1 =>
      r1.withAttempt oe cel.factory.get cn options (linkAt i) r2 (fullAt r1 i)

/-- The model search over the results `results` of the obligation program `oblProgram`: under
    `ModelSearchMode.afterUnknown`, each undecided result asked again under each of
    `modelSearchEncodings` in turn, until one decides it (`askUnder`). -/
private def modelSearchPass (options : VerifyOptions) (counter : IO.Ref Nat)
    (tempDir : System.FilePath)
    (mkDischarge : MkDischargeFn) (factory : @Lambda.Factory CoreLParams) (oblProgram : Program)
    (results : VCResults) (firstPass? : Option FirstPass) (pctx : PipelineContext) :
    EIO Message VCResults := do
  if options.modelSearch == .off then return results
  modelSearchEncodings.foldlM (init := results) fun rs oe =>
    askUnder oe options counter tempDir mkDischarge factory oblProgram rs firstPass? pctx

/-- Under `stopOnFirstError` with the model search on, the results `results` with the reason of
    each obligation the run did not ask (`VCResult.notChecked`, other than one the back end
    returned no result for) stated from the results as they stand after the model
    search: the first result that stops the run (`VCResult.stopsRun`), or, when the search
    decided every one that did, that the search decided the check the run stopped at. -/
private def VCResult.restateNotChecked (options : VerifyOptions) (results : VCResults) :
    VCResults :=
  if !options.stopOnFirstError || options.modelSearch == .off then results else
  let why := match results.find? (·.stopsRun) with
    | some r => s!"the run stopped after {r.obligation.label}"
    | none => "the run stopped at a check the model search decided after the run"
  results.map fun r =>
    if r.isNotChecked && !r.isMissingResult then { r with notChecked := some why } else r

/-- Under `stopOnFirstError`, the results `results` after the model search, with the obligations
    the run did not ask (`VCResult.isNotChecked`) asked once no asked result stops the run
    (`VCResult.stopsRun`): the model search decided the check the run stopped at. Each is asked
    on the program's obligation it stands for (`FirstPass.obligations`): the one at its position
    when that one fits, else the one `extractedIndex` finds; a result with neither stays not
    checked. They are discharged as the default back end discharges them (`dischargeObligations`)
    and searched (`modelSearchPass`), in rounds, until a result stops the run or every
    obligation found is asked, so the run reports what it reports without `stopOnFirstError` up
    to its first error.
    The statistics `stats` gain each round's, except its count of obligations. -/
private def resumeAfterSearch (options : VerifyOptions) (counter : IO.Ref Nat)
    (tempDir : System.FilePath) (axiomCache : Option IrrelevantAxioms.Cache)
    (axiomNames : List String) (axiomProgram : Option Program) (mkDischarge : MkDischargeFn)
    (factory : @Lambda.Factory CoreLParams) (oblProgram : Program) (fp : FirstPass)
    (results : VCResults) (stats : Statistics) (pctx : PipelineContext) :
    EIO Message (VCResults × Statistics) := do
  if !options.stopOnFirstError || options.modelSearch == .off then return (results, stats)
  -- The obligations the run asks, in the order of its results, with their indices among the
  -- program's (`FirstPass.obligations`), for their back-links.
  let kept := fp.obligations.zipIdx.filter fun (ob, _) => match options.obligationsToVerify with
    | some labels => labels.contains ob.label
    | none => true
  let byLabel := obligationsByLabel fp.obligations
  -- The program's obligation a result `r` at position `i` stands for: the one at its position
  -- when it fits `r`'s (`extractedFits`), as on the default back end, else the one
  -- `extractedIndex` finds, else none.
  let source (r : VCResult) (i : Nat) : Option Nat :=
    match kept[i]? with
    | some (c, j) => if extractedFits r.obligation c then some j else
        extractedIndex fp.obligations byLabel r.obligation
    | none => extractedIndex fp.obligations byLabel r.obligation
  let numKey := s!"{Evaluator.Stats.verify_numObligations}"
  let mut results := results
  let mut stats := stats
  -- Each round asks at least one obligation, so `results.size` rounds are enough.
  for _ in [0:results.size] do
    if results.any (·.stopsRun) then break
    -- A result whose obligation is not found stays not checked: the obligation it holds may lack
    -- the assumptions pruning took out.
    let unasked := (results.zipIdx.filter (·.1.isNotChecked)).filterMap fun (r, i) =>
      (source r i).bind fun j => (fp.obligations[j]?).map fun ob => (ob, i, j)
    if unasked.isEmpty then break
    let links : Thunk (Array (Option ObligationExtraction.LinkedObligation)) :=
      Thunk.mk fun _ => unasked.map fun (_, _, j) =>
        (fp.cel.linked.get[j]?).bind fun (lob, link?) => link?.map (lob, ·)
    let obs := unasked.map (·.1)
    let (rs, st) ← dischargeObligations fp.env obs
      { options with obligationsToVerify := none } counter tempDir axiomCache axiomNames
      axiomProgram mkDischarge (some fp.cel.factory) links pctx
    let rs ← modelSearchPass options counter tempDir mkDischarge factory oblProgram rs
      (some fp) pctx
    stats := stats.merge { data := st.data.erase numKey }
    results := (unasked.zip rs).foldl (init := results) fun acc ((_, i, _), r) =>
      acc.modify i fun _ => r
  return (results, stats)

/-- The results `results` once the Lean export each holds back (`VCResult.leanExportLater`) is
    run, with the validity answer the result reports when that one is decided, after the model
    validation and the reconstruction. -/
private def VCResult.releaseLeanExports (results : VCResults) : EIO Message VCResults :=
  results.mapM fun r => do
    let some write := r.leanExportLater | return r
    let final? := match r.outcome with
      | .ok o => if o.validityProperty.isDecided then
          some (LeanExport.Answer.ofResult o.validityProperty) else none
      | .error _ => none
    IO.toEIO (fun e => Message.fromFormat f!"{e}") (write final?)
    return { r with leanExportLater := none }

/-- Whether the property the reconstruction gates (`gatedProperty`) carries a model.
    Without one, `applyReconstructionVerdict` gives the same verdict for every
    reconstruction outcome. -/
def VCResult.hasGatedModel (result : VCResult) : Bool :=
  match result.outcome with
  | .ok o => (gatedProperty result.obligation.property o).model?.isSome
  | .error _ => false

/-- The factory a result's counterexample is lifted with: `F` extended with the
    anonymous values (`Core.Counterexample.ModelAnonymous`) its valuation gives the obligation's
    inputs (those of the extracted obligation the lift reads) and nondeterministic writes. -/
def VCResult.anonFactory (result : VCResult) (F : @Lambda.Factory CoreLParams) :
    @Lambda.Factory CoreLParams :=
  match result.reconstruction with
  | .pending (some (valuation, _, link, lob)) =>
    let unit := PassiveUnit.forObligation link lob
    let names := unit.inputs.map (·.1) ++ link.events.filterMap fun
      | .nondetWrite name _ => some name
      | _ => none
    extendAnon F (names.filterMap valuation)
  | _ => F

/-- The labels of the program-level facts the obligation `ob` assumes: each `distinct` entry of
    its assumptions, and each assumption labeled by a fact in `labels`. The obligations of a
    declaration assume the axioms and `distinct` facts declared before it, under their names,
    and the solver query contains them. -/
def _root_.Imperative.ProofObligation.factsIn (ob : ProofObligation Expression)
    (labels : Std.HashSet String) : Std.HashSet String :=
  ob.assumptions.flatten.foldl (init := {}) fun s e => match e with
    | .assumption l _ _ => if labels.contains l then s.insert l else s
    | .distinct l _ => s.insert l
    | .varDecl .. => s

/-- Whether some fact counts against confirming a lift of the extracted obligation `lob`
    (`liftConfirmsOf`): `lob` assumes an axiom or `distinct` fact (`ProofObligation.factsIn`),
    axioms recognized by the labels `oblProgram` (`Program.factLabels`) and the source program
    (`facts`) declare. -/
def liftFactsCount (oblProgram : Program) (lob : ProofObligation Expression)
    (facts : Std.HashSet String) : Bool :=
  !(lob.factsIn (facts.insertMany oblProgram.factLabels)).isEmpty

/-- Whether a `Fail` outcome of the lift confirms its counterexample (`VCResult.liftConfirms`).
    The replay runs the body of the obligation's procedure: it reads no axiom or `distinct` fact
    of the program and evaluates functions by their bodies and concrete evaluators, so a model
    the solver found may violate a fact the replay never checks. The facts that count are those
    the failing check's solver query contains: the axioms and `distinct` facts the extracted
    obligation `lob` assumes (`ProofObligation.factsIn`), an axiom recognized by its label among
    those `oblProgram` and the source program (`facts`) declare (`Program.factLabels`). The
    obligation assumes the facts declared before its declaration; a fact declared after it is not
    in the query and does not count, even when it constrains the same symbols. A front end's
    prelude's facts count like any other. The lift confirms only when
    - (a) no fact counts (`liftFactsCount`); or
    - (b) the model satisfies the whole of the extracted obligation, every fact included,
      dropped ones too: the VC check's `verdict` is `genuine` and the bounded check of the
      extracted obligation itself is genuine (`fullGenuine`). -/
def liftConfirmsOf (oblProgram : Program) (lob : ProofObligation Expression)
    (facts : Std.HashSet String) (verdict : CEValidationVerdict String) (fullGenuine : Bool) :
    Bool :=
  !liftFactsCount oblProgram lob facts || (verdict matches .genuine) && fullGenuine

/-- The diagnostic for a second check (`VCResult.probeRequery`) that failed with `msg`, whose
    result keeps the first check's outcome. -/
def probeRequeryFailedMessage (msg : String) : String :=
  s!"the second check on the probed query failed ({msg}); its result keeps the first \
    check's outcome"

/-- Run the second checks `requeries` (each with the index of its result,
    `VCResult.probeRequery`), on `workers` workers when there are more than one, each with a fork
    of `pctx`, writing their queries under `tempDir`, each under the solver time limit `timeout`;
    the checks' results by index. The checks are taken off one work list, which holds the only
    reference to each, so a check and what it captures are released once it has run. A check
    that throws (an IO error writing or discharging its query) gives no result, so its result
    keeps the first check's outcome, and is reported as an internal warning of category
    `counterexampleLift` (`probeRequeryFailedMessage`). -/
def runProbeRequeries
    (requeries : List (Nat × ProbeRequery))
    (workers : Nat) (tempDir : System.FilePath) (timeout : Nat) (pctx : PipelineContext) :
    EIO Message (Std.HashMap Nat (Option ProbedCheck)) := do
  let kept (r : Except Message (Option ProbedCheck)) : BaseIO (Option ProbedCheck) := do
    match r with
    | .ok c => return c
    | .error e =>
      let kind : Strata.Pipeline.MessageKind :=
        { category := "counterexampleLift", impact := .internalWarning }
      let _ ← ((Strata.Pipeline.emitMessage kind (probeRequeryFailedMessage (toString e))).run
        pctx).toBaseIO
      return none
  let count := requeries.length
  let queue ← IO.mkRef requeries
  let results ← IO.mkRef ({} : Std.HashMap Nat (Except Message (Option ProbedCheck)))
  let workerFn (wctx : PipelineContext) : BaseIO Unit := do
    let mut running := true
    while running do
      let next ← queue.modifyGet fun q => match q with
        | [] => (none, [])
        | e :: t => (some e, t)
      match next with
      | none => running := false
      | some (i, q) =>
        let r ← (q wctx tempDir timeout).toBaseIO
        results.modify (·.insert i r)
  if workers ≤ 1 || count ≤ 1 then
    workerFn pctx
  else
    let ctxs ← (List.range (min workers count)).mapM fun _ => (pctx.fork : BaseIO _)
    let startNs ← IO.monoNanosNow
    let tasks ← ctxs.mapM fun c => (IO.asTask (prio := .dedicated) (workerFn c) : BaseIO _)
    for t in tasks do
      let _ ← IO.wait t
    pctx.joinForks ctxs ((← IO.monoNanosNow) - startNs)
  (← results.get).foldM (fun m i r => return m.insert i (← kept r)) {}

/-- Whether the lift confirms a failure of a reported result: its reconstruction is a lone
    claim at the top of the source unit (`BackLinkOutcome.isFail`), the replay confirms the
    counterexample (`VCResult.liftConfirms`, by `liftConfirmsOf`), and the property the
    reconstruction gates (`gatedProperty`) is reported `sat`. -/
def VCResult.liftConfirmsFail (r : VCResult) : Bool :=
  r.liftConfirms &&
  (match r.reconstruction with
    | .reconstructed o => o.isFail
    | .reconstructedCFG o => o.isFail
    | .pending _ => false) &&
  (match r.outcome with
    | .ok o => (gatedProperty r.obligation.property o).isSat
    | .error _ => false)

/-- The procedures of `decls` the procedure named `root` reaches by calls, `root` included,
    each once, looked up in `byName` (the procedures of `decls` by name); `none` when `decls`
    declares no procedure named `root`. -/
def reachedProcs (byName : Std.HashMap String (List Decl)) (root : String) :
    Option (List Decl) :=
  let named (n : String) := byName.getD n []
  if (named root).isEmpty then none else
  let calls (d : Decl) : List String := match d with
    | .proc q _ => q.callSites.map (·.procName)
    | _ => []
  -- Each name dequeued is the root or a call site of a procedure visited once, so this fuel
  -- always suffices.
  let callSites := byName.fold (init := 0) fun acc _ ds =>
    ds.foldl (init := acc) fun acc d => acc + (calls d).length
  let rec go (fuel : Nat) (todo : List String) (seen : Std.HashSet String) (out : List Decl) :
      List Decl :=
    match fuel, todo with
    | 0, _ | _, [] => out
    | f + 1, n :: rest =>
      if seen.contains n then go f rest seen out else
      let ds := named n
      go f (ds.flatMap calls ++ rest) (seen.insert n) (ds ++ out)
  some (go (callSites + 1) [root] {} [])

/-- The text of the reason `r` a lift's outcome carries for confirming nothing: the work budget
    with the share of a lift stage (`VCResult.liftStageShare`) when a back-link runs out of it,
    the phase without a back-link, the label a replay stops at, an expression a replay stops at
    and cannot evaluate, both the work budget and the stop when both happened; `none` when the
    claim is not genuine. -/
def VCResult.unconfirmedText (result : VCResult) :
    CexLift.UnconfirmedReason → Option String
  | .outOfWork => result.liftStageShare.map fun n => @replayOutOfWork ⟨n⟩
  | .notGenuine => none
  | .stopsAt l => some s!"its replay stops at the assumption '{l}', which the counterexample breaks"
  | .cannotEvaluate l => some s!"its replay cannot evaluate the assumption '{l}'"
  | .cannotEvaluateExpr => some "its replay cannot evaluate an expression it reaches"
  | .noBackLink p => some s!"the phase {p} has no counterexample link"
  | .outOfWorkAnd s =>
    match result.liftStageShare.map (fun n => @replayOutOfWork ⟨n⟩), result.unconfirmedText s with
    | some b, some t => some s!"{b}, and {t}"
    | b, t => b <|> t

/-- The outcome of `composeRuntimeBackLinks`, paired with whether a level ran out of its work: the
    same fold of `composeRuntimeBackLinks.step` over the carriers `links` in lift order, which also
    records whether `initial` or the outcome of some step ran out of its work
    (`UnconfirmedReason.ranOut`). -/
def composeRuntimeBackLinksRanOut (target : Target) (π : String → Option Procedure)
    (links : List RuntimeBackLink) (initial : BackLinkOutcome Expression Command)
    (procName : Option String := none) :
    BackLinkOutcome Expression Command × Bool :=
  let r := links.reverse.foldl
    (init := ((initial, target, procName), initial.reason.ranOut))
    fun (acc, ranOut) runtimeLink =>
      let acc' := composeRuntimeBackLinks.step π acc runtimeLink
      (acc', ranOut || acc'.1.reason.ranOut)
  (r.1.1, r.2)

/-- What the lift of a probed check (`VCResult.probeRequery`) that confirms nothing tells the
    result reported instead: the work budget (`VCResult.unconfirmedText`) when the probed lift ran
    out of it; its other reason (`liftDemotion`, without the work budget, and none when
    `liftDemotion` is that work budget alone), labelled as the probed model's, since the reported
    result shows another model; and the stop the lift's reason names (`UnconfirmedReason.stop?`)
    when `liftDemotion` is that reason's own text, else `none`. -/
def VCResult.probedReasons (r : VCResult) :
    Option String × Option String × Option CexLift.UnconfirmedReason :=
  let budget := if r.liftUnconfirmed.any (·.ranOut) then r.unconfirmedText .outOfWork else none
  let (other, stop) := match r.liftUnconfirmed with
    | some u =>
      if r.liftDemotion == r.unconfirmedText u then (u.stop?.bind r.unconfirmedText, u.stop?)
      else
        let other := r.liftDemotion.bind fun (d : String) => match budget with
          | some b =>
            if d == b then none else
            let p := s!"{b}, and "
            some (if d.startsWith p then String.ofList (d.toList.drop p.length) else d)
          | none => some d
        (other, none)
    | none => (r.liftDemotion, none)
  (budget, other.map (s!"with the probed model, {·}"), stop)

/-- The reason a lift reports for its outcome `o` when some level ran out of its work (`ranOut`):
    where `o` claims nothing, `o`'s reason combined with that level's `outOfWork`
    (`UnconfirmedReason.above`): the work budget, with the stop `o`'s reason names, if any. -/
def liftReason {C : Type} (o : CexLift.Outcome C) (ranOut : Bool) : CexLift.UnconfirmedReason :=
  if ranOut && o.claim.isNone then o.reason.above .outOfWork else o.reason

/-- The text `t` of a reason that is not a `CexLift.UnconfirmedReason`, after the work budget
    when some level ran out of its work (`ranOut`); `text` gives a reason its text
    (`VCResult.unconfirmedText`). -/
def budgetAnd (text : CexLift.UnconfirmedReason → Option String) (ranOut : Bool) (t : String) :
    String :=
  match ranOut, text .outOfWork with
  | true, some b => s!"{b}, and {t}"
  | _, _ => t

/-- The result `r`, given the other reason `other` of a probed lift and the stop `otherStop` it
    is the text of (`VCResult.probedReasons`). Where `r` is not a CFG lift's
    (`Reconstruction.reconstructedCFG`), `other` is some text, `r`'s stop is `cannotEvaluateExpr`,
    which names no assumption, `r`'s `liftDemotion` is its reason's text
    (`VCResult.unconfirmedText`, after the work budget when it ran out), and `otherStop` is not
    `cannotEvaluateExpr` too, `other`, which is more specific, takes the place of that stop.
    Then `r` is not genuine with no text, which `other` fills, or, when it ran out, out of work
    with the work budget's text and then `other` (`budgetAnd`). A lemma, contract or other
    demotion text is kept, and so is the reason of a CFG lift (`VCResult.liftAcross?`), whose
    text is its rerun's own reason at the CFG (`cfgRerunText`). -/
def VCResult.yieldGenericStop (r : VCResult) (other : Option String)
    (otherStop : Option CexLift.UnconfirmedReason) : VCResult :=
  match r.reconstruction, r.liftUnconfirmed, other with
  | .reconstructedCFG _, _, _ => r
  | _, some u, some o =>
    if u.stop? == some CexLift.UnconfirmedReason.cannotEvaluateExpr &&
        r.liftDemotion == r.unconfirmedText u &&
        otherStop != some CexLift.UnconfirmedReason.cannotEvaluateExpr then
      if u.ranOut then
        { r with liftUnconfirmed := some .outOfWork,
                 liftDemotion := some (budgetAnd r.unconfirmedText true o) }
      else { r with liftUnconfirmed := some .notGenuine, liftDemotion := none }
    else r
  | _, _, _ => r

/-- The text of a CFG lift whose rerun confirms nothing, from the crossed outcome `crossed` and
    the rerun's own reason `why`, when some level ran out of its work (`ranOut`): the stop
    `crossed` names, with the work budget (`liftReason`); else `why`, after the work budget
    (`budgetAnd`); else the work budget. `text` gives a reason its text
    (`VCResult.unconfirmedText`). -/
def cfgRerunText {C : Type} (text : CexLift.UnconfirmedReason → Option String)
    (crossed : CexLift.Outcome C) (ranOut : Bool) (why : Option String) : Option String :=
  (if crossed.reason.stop?.isSome then text (liftReason crossed ranOut) else none) <|>
    why.map (budgetAnd text ranOut) <|> text (liftReason crossed ranOut)

/-- The validation fuel of a lift from its reconstruction inputs (the valuation `valuation`, its
    verdict `verdict` and the extracted obligation `lob`), in the factory `factory`: the VC
    check's fuel when the verdict is `genuine` and the valuation violates the obligation there
    (`resolveCexValuationFuelW`), else `none`; with the steps left of the `liftWorkBudget` steps
    the check starts from (all of them when the verdict is not `genuine`, which runs no check). -/
def extractedFuel [LiftWorkBudget] (factory : @Lambda.Factory CoreLParams)
    (valuation : RStore Expression) (verdict : CEValidationVerdict String)
    (lob : ProofObligation Expression) : Option Nat × Nat :=
  match verdict with
  | .genuine => resolveCexValuationFuelW factory lob valuation vcCheckDefaultFuel
      (lob.property != .cover) liftWorkBudget
  | _ => (none, liftWorkBudget)

/-- The outcome the extraction gives a lift from its reconstruction inputs (the valuation
    `valuation`, its verdict `verdict`, the extraction link and the extracted obligation `lob`),
    in the factory `factory` with the callees `π` (`reconstructAssertionFromCexValuationW`), with
    the validation fuel (`extractedFuel`), with which the producer claims without replay, and
    otherwise replays with a guessed fuel. The VC check of `extractedFuel` starts from the
    `liftWorkBudget` steps, the producer's replay from the steps the check leaves; also returns
    the check's result (the fuel and the steps it leaves) and the steps the replay leaves. -/
def extractedOutcome [LiftWorkBudget] (factory : @Lambda.Factory CoreLParams)
    (π : String → Option Procedure)
    (valuation : RStore Expression) (verdict : CEValidationVerdict String)
    (extractionLink : ObligationExtraction.ExtractBackLink) (lob : ProofObligation Expression) :
    (Option Nat × Nat) × BackLinkOutcome Expression Command × Nat :=
  let fw := extractedFuel factory valuation verdict lob
  let r := reconstructAssertionFromCexValuationW factory
    (PassiveUnit.forObligation extractionLink lob) lob extractionLink π replayFuelGuess
    { valuation := valuation, fuel := fw.1 } fw.2
  (fw, r.1, r.2)

/-- Reconstruct one assertion result through the back-link path: form the target
    assertion id from the failed obligation, mint the `(b) → (a)` outcome from the extracted
    obligation the pending inputs carry (the failed one with all its definitions), then thread it
    back through the exact runtime `(a) → (a)` phase carriers (`links`), instantiated at
    that `target` and the procedure environment `π` (resolving callees for `.call`
    replay), with `composeRuntimeBackLinks`. Without a claim, the reason it reports is the phase
    without a back-link the outcome names, or else the reason the outcome carries
    (`VCResult.unconfirmedText`): the assumption a replay stops at, or the work budget when a
    replay runs out of it, also when a level below the one that gave up ran out of it
    (`composeRuntimeBackLinksRanOut`, `liftReason`).
    The lift's own runs (the VC check and the replay of `extractedOutcome`) share the steps of
    the lift's own stage (`VCResult.liftStageWorkLeft`), each starting from the steps the one before
    it left; the lifted result has the steps they leave (`VCResult.liftStageWorkLeft`), and the
    result of the VC check (`VCResult.liftFuelCheck`).
    Its whole-pipeline validity is `composeRuntimeBackLinks_sound`. -/
def VCResult.liftCounterexample (result : VCResult)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (links : List RuntimeBackLink) (oblProgram : Program)
    (facts : Std.HashSet String := {}) : VCResult :=
  letI : LiftWorkBudget := ⟨result.liftStageWorkLeft⟩
  match result.reconstruction with
  | .reconstructed _ | .reconstructedCFG _ => result   -- already lifted
  | .pending none =>
    { result with
        reconstruction := .reconstructed .empty
        outcome := result.outcome.map
          (applyReconstructionVerdict result.obligation.property .empty false) }
  | .pending (some (valuation, verdict, extractionLink, lob)) =>
    if !result.hasGatedModel then
      { result with
          reconstruction := .reconstructed .empty
          outcome := result.outcome.map
            (applyReconstructionVerdict result.obligation.property .empty false) }
    else
    -- The lift reads the extracted obligation `lob`, of which `result.obligation` is the
    -- discharged form without some definitions: the fuel check of `extractedOutcome` evaluates
    -- every definition, so the no-replay shortcut is taken only when they all evaluate.
    let e := extractedOutcome factory π valuation verdict extractionLink lob
    let fb := e.1.1
    let extracted := e.2.1
    let target : Imperative.AssertId Expression :=
      { label := result.obligation.label, md := result.obligation.metadata }
    -- The units are chosen by procedure: the lift starts at the obligation procedure the
    -- obligation was extracted from, which the link names.
    let (outcome, ranOut) := composeRuntimeBackLinksRanOut (.assert target) π links extracted
      (some extractionLink.procName)
    let confirms := liftConfirmsOf oblProgram lob facts verdict fb.isSome
    { result with
        reconstruction := .reconstructed outcome
        liftDemotion := result.liftDemotion <|> result.unconfirmedText (liftReason outcome ranOut)
        liftUnconfirmed := if outcome.claim.isNone then some (liftReason outcome ranOut) else none
        liftConfirms := confirms
        liftFuelCheck := e.1
        liftStageWorkLeft := e.2.2
        outcome := result.outcome.map
          (applyReconstructionVerdict result.obligation.property outcome confirms) }

/-- The lemma named `name` that the program `p` declares, with its metadata: the first one. -/
def Program.lemmaNamed? (p : Program) (name : String) : Option (Lemma × MetaData Expression) :=
  p.decls.findSome? fun d => match d with
    | .lemma l md => if l.name == name then some (l, md) else none
    | _ => none

/-- Each lemma, by name, with its metadata, as one program of a run declares it, and the
    position of that program among the run's declaring programs (`LemmaRecord.versions?`). -/
abbrev LemmaVersions := Std.HashMap String (Lemma × MetaData Expression × Nat)

/-- What a lemma counterexample is checked against, from a run's `LemmaRecord`: each lemma with
    its metadata as the first declaring program that declares a lemma of its name declares it
    (type checking's output for a lemma of the run's input, the output of the phase that
    generates it for any other), with the position of that program among the declaring
    programs; the input of the record's phase; and the declaring programs, in run order.
    `none` when the run did not reach the record's phase. -/
def LemmaRecord.versions? (r : LemmaRecord) : Option (LemmaVersions × Program × Array Program) :=
  r.declInput.map fun declInput =>
    let first := r.declaring.zipIdx.foldl (init := ({} : LemmaVersions)) fun m (p, k) =>
      p.decls.foldl (init := m) fun m d => match d with
        | .lemma l md => if m.contains l.name then m else m.insert l.name (l, md, k)
        | _ => m
    (first, declInput, r.declaring)

/-- The source variable a name symbolic evaluation introduces (`x@k`) is based on
    (`CoreIdent.splitVersion?`); the name itself when it is not versioned. -/
def freshBase (n : String) : String := ((CoreIdent.splitVersion? ⟨n, ()⟩).map (·.1)).getD n

/-- The valuation of the variables the obligation `declared` reads, mapped from the valuation
    `σ` of the obligation `rewritten`: a variable of `declared` takes the value `σ` gives the
    only variable `rewritten` reads with the same base name (`freshBase`), when that value has
    the variable's type in `declared` (`valueHasMonoType` under `F`); it is unbound otherwise,
    and so is every name `declared` does not read. No unbound variable is given a default. The
    result is an `IStore`, not a store function, so the read variables are computed once per
    call, not once per lookup. -/
def mapLemmaValuation (F : @Lambda.Factory CoreLParams)
    (declared rewritten : ProofObligation Expression) (σ : RStore Expression) :
    Imperative.IStore Expression :=
  let rvars := ((obligationReadVars rewritten).map (·.1)).eraseDups
  -- Folded last to first, so a name's first entry decides its value.
  (obligationReadVars declared).reverse.foldl (init := .ofStore fun _ => none) fun s (n, ty) =>
    let v := match rvars.filter fun r => freshBase r.name == freshBase n.name with
      | [r] => (σ r).filter fun v => valueHasMonoType F v ty
      | _ => none
    match v with
    | some v => s.update n v
    | none => s.drop [n]

/-- What evaluating a lemma as a program declares it needs: the obligation of each lemma of the
    program, by name, and the factory it is evaluated in. -/
abbrev DeclaredLemmas := Std.HashMap String (ProofObligation Expression) ×
  @Lambda.Factory CoreLParams

/-- The `DeclaredLemmas` of the program `p`: the obligations symbolic evaluation gives the
    lemmas of `p` without its procedures (`evalProgramDecls`, as the declaration phase computes
    lemma obligations), and the factory of `p` with its bodied functions inlined, built on
    `factory` and extended at a zero divisor; `none` when either fails. A block of recursive
    functions with a type parameter is left out too, since `p` is not yet monomorphized and the
    environment refuses such a function: a lemma that does not use one is checked as declared,
    and one that uses one does not evaluate, so it is not shown false (`declaredLemmaFalse`). -/
def declaredLemmasOf (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (factory : @Lambda.Factory CoreLParams) (p : Program) : Option DeclaredLemmas :=
  let quiet := { options with verbose := .quiet }
  let src : Program :=
    { decls := p.decls.filter fun d => match d with
        | .proc _ _ => false
        | .recFuncBlock fs _ => fs.all (·.typeArgs.isEmpty)
        | _ => true }
  match evalProgramDecls quiet src moreFns,
      buildEnv quiet (Program.inlineBodiedFunctions src) factory
        (registerCustomFunctions := true) with
  | .ok (_, _, obls, _), .ok (E, _) =>
    some (obls.toList.foldr (fun ob m => m.insert ob.label ob) {},
      extendDivZero E.exprEnv.config.factory)
  | _, _ => none

/-- Whether the lemma named `name`, as the program of `d` declares it, is false under the
    valuation `σ` of the rewritten lemma's obligation `rewritten`: the bounded check the VC
    check runs (`valuationObligationCheck'` under `evalBounded`, in the factory of `d`) reports
    its obligation `genuine` under `σ` mapped to its variables (`mapLemmaValuation`). `false`
    when `d` has no obligation of that name. -/
def declaredLemmaFalse (d : DeclaredLemmas) (name : String) (σ : RStore Expression)
    (rewritten : ProofObligation Expression) : Bool :=
  match d.1[name]? with
  | none => false
  | some ob =>
    Imperative.valuationObligationCheck' (P := Expression)
        (.runtime (evalBounded vcCheckDefaultFuel)) d.2 (mapLemmaValuation d.2 ob rewritten σ).get
        ob
        (isValidityCheck := ob.property != .cover) matches .genuine

/-- How the lift checks a lemma's counterexample against the lemma as declared, computed on
    first use, once per run: the lemma versions and the input of the phase that states the
    lemmas' obligations (the declaration phase, or symbolic evaluation)
    (`LemmaRecord.versions?`), and for each declaring program its `DeclaredLemmas`, each computed
    on first use (`declaredLemmasOf`). -/
structure LemmaCheck where
  /-- The lemma versions, the input of the phase that states the lemmas' obligations, and the
      `DeclaredLemmas` of each declaring program, by position. -/
  versions : Thunk (Option (LemmaVersions × Program × Array (Thunk (Option DeclaredLemmas))))

/-- The lemma check that knows no version of any lemma. -/
def LemmaCheck.none : LemmaCheck := { versions := Thunk.pure .none }

/-- Why a `Fail` outcome of the lift of `result` (`VCResult.liftCounterexample`, through
    `links`) is not reported as a confirmed counterexample; `none`
    when no reason applies. Each reason is a premise the run checks rather than proves, of the
    end-to-end soundness theorem (`verify_counterexample_sound_pipeline`) or of the claim made
    without replay; the run checks no other premise (of `ModelBinds` only its goal-variable
    half, and not `WellScopedObl`):
    - **no-replay claim:** the producer claims the counterexample without replaying it (the
      obligation program has the good shape, `checkObligationProgram`, and the bounded check
      finds the valuation genuine at a fuel, `resolveCexValuationFuelW`) while some free
      variable of the goal is unbound in the valuation (`modelBindsReplayAdequateB`), so the
      claim's premise `ModelBindsReplayAdequate` fails;
    - **rewritten lemma:** the lift ends at the declaration check of a lemma (`runtimeState`,
      `DeclCheckKind.lemma`), the lemma of that name with its metadata in the program the phase
      stating the lemma's obligation reads (the declaration phase, or symbolic evaluation) is not
      the lemma as it was first declared (type checking's output for a lemma of the source program;
      `LemmaCheck.versions`), and the lemma as declared is not shown false under the
      counterexample's valuation (`declaredLemmaFalse`, in the declaring program's factory with the
      valuation's anonymous values, `VCResult.anonFactory`), or the versions are not available: the
      counterexample is then one of the lemma as the pipeline rewrote it (for example with its type
      parameters replaced by opaque types, `genOpaqueTypeParams`), not of the lemma as declared.
    The no-replay claim's bounded check is the VC check of the lift's extraction, `checked`
    (`VCResult.liftFuelCheck`, `extractedFuel`, which ran from the result's `liftStageWorkLeft`
    steps): the fuel it found and the steps it left. When that reason's two other conditions
    hold and the verdict is `.genuine`, a found fuel gives the reason; otherwise, when the check
    left no step, it may have run out, so it decided nothing and the reason is the work budget
    (`replayOutOfWork`): a run that runs out supports no claim. -/
def VCResult.liftDemotion? (result : VCResult) (links : List RuntimeBackLink)
    (lemmas : LemmaCheck) (checked : Option Nat × Nat) : Option LiftCheckReason :=
  match result.reconstruction with
  | .pending (some (valuation, verdict, extractionLink, lob)) =>
    let n := extractionLink.procName
    let applies := !modelBindsReplayAdequateB lob valuation &&
      (checkObligationProgram
        ((PassiveUnit.forObligation extractionLink lob).inputs.map (·.1))
        extractionLink.entryStatements).isSome && verdict matches .genuine
    if applies && checked.1.isSome then
      some { text := "a claim without replay leaves a free variable of the goal unbound" }
    else if applies && checked.2 == 0 then
      some (@LiftCheckReason.outOfWork ⟨result.liftStageWorkLeft⟩)
    else
    let target : Imperative.AssertId Expression :=
      { label := result.obligation.label, md := result.obligation.metadata }
    let why : Option String := match (runtimeState (.assert target) (some n) links).1 with
      | .declCheck id =>
        if id.kind != .lemma then none else
        match lemmas.versions.get with
        | some (first, declInput, declared) =>
          match first[id.decl]? with
          | some (l, md, k) =>
            if some (l, md) == declInput.lemmaNamed? id.decl ||
                ((declared[k]?.bind (·.get)).any fun d => declaredLemmaFalse
                  (d.1, result.anonFactory d.2) id.decl valuation lob) then none
            else some s!"the lemma {id.decl} as declared is not shown false"
          | none => some s!"the declaration of the lemma {id.decl} is not available"
        | none => some s!"the declaration of the lemma {id.decl} is not available"
      | _ => none
    why.map ({ text := · })
  | _ => none

/-! ## The contract guard

The replay runs a bodied callee from its entry frame and takes the store its body ends in. A
call asserts each non-free precondition at the call, then assumes it, and only assumes a free
one (`Calls.preconditionEvents`, in `EvalCmdExtE.call_sem` and `EvalCmdExtE.call_abstract_sem`).
The verification condition of a call (call elimination) likewise asserts each non-free
precondition at the call, then assumes it, assumes each free one, and assumes every
postcondition, free ones included, at return; the callee's own verification condition, which
covers a target inside the callee's activation, assumes its preconditions at entry. A
counterexample the replay confirms through a call that the encoding excludes is no
counterexample of what was verified. The guard replays the claim again with each bodied callee
wrapped (`Procedure.withContractGuards`): the callee's body runs as it is only when every
precondition, free ones included, holds at entry, and otherwise runs with no target firing in
it; every postcondition is assumed at return. A claim whose wrapped replay is not genuine and
path-feasible is not reported confirmed (`VCResult.contractDemotion?`).

A callee the replay runs as its contract (an abstract or opaque one, `call_abstract_sem`)
asserts and assumes its preconditions at the call as a bodied callee does, then havocs its
outputs and assumes its postconditions; it has no activation to turn off, so the guard leaves it
as it is. A target after a call is thus replayed under the callee's preconditions whether the
callee has a body or not, and its verdict is the same for both kinds of callee. -/

/-- The metadata marker of the statements of an activation entered with a non-free precondition
    false (`Procedure.withContractGuards`): no target's metadata carries it, so no target fires
    in such an activation. -/
def contractGuardOff : Imperative.MetaDataElem Expression :=
  { fld := .label "contractGuardOff", value := .switch true }

/-- The primary provenance of a call in an activation the guard turns off: a site no source
    has. The replay gives the callee's precondition checks at a call the call's provenance
    (`Imperative.Calls.checksAtCall`), not its other metadata, so with this provenance those
    checks carry metadata no target has, and do not fire. -/
def contractGuardOffSite : Imperative.MetaDataElem Expression :=
  { fld := Imperative.MetaData.provenanceField,
    value := .provenance (.loc (.file "$__contractGuardOff") Strata.SourceRange.none) }

/-- The command `c` with its metadata marked `contractGuardOff`, and, for a call, its primary
    provenance replaced by `contractGuardOffSite`. -/
def Command.markedOff : Command → Command
  | .cmd (.init n ty e md) => .cmd (.init n ty e (md.push contractGuardOff))
  | .cmd (.set n e md) => .cmd (.set n e (md.push contractGuardOff))
  | .cmd (.assert l e md) => .cmd (.assert l e (md.push contractGuardOff))
  | .cmd (.check l e md) => .cmd (.check l e (md.push contractGuardOff))
  | .cmd (.assume l e md) => .cmd (.assume l e (md.push contractGuardOff))
  | .cmd (.cover l e md) => .cmd (.cover l e (md.push contractGuardOff))
  | .call n tys args md => .call n tys args
    (((md.eraseElem Imperative.MetaData.provenanceField).push contractGuardOffSite).push
      contractGuardOff)

/-- The statement `s` with the metadata of it and of every statement and command in it marked
    `contractGuardOff`. -/
partial def Statement.markedOff : Statement → Statement
  | .cmd c => .cmd (Command.markedOff c)
  | .block l b md => .block l (b.map Statement.markedOff) (md.push contractGuardOff)
  | .ite c t e md =>
    .ite c (t.map Statement.markedOff) (e.map Statement.markedOff) (md.push contractGuardOff)
  | .loop g m invs b md => .loop g m invs (b.map Statement.markedOff) (md.push contractGuardOff)
  | .exit l md => .exit l (md.push contractGuardOff)

/-! ## Statement tags

A point check and the contract guard's turned-off activations find a statement by its metadata.
Front ends and lowerings give several statements the same metadata (both arms of a lifted
if-expression, the temporaries of a call or a return, statements written with one
`@[provenance]`), so before the pipeline runs, every statement of a structured procedure body
except an `assert` and a `cover`, whose metadata is the check's identifier, gets a tag no other
statement has (`Program.tagStatements`). The same pass removes, from every statement and every
command of a CFG body, the metadata only the contract guard and the pass write (`contractGuardOff`,
`contractGuardOffSite`, a tag), so a program cannot write them. -/

/-- The metadata field of a statement's tag (`Program.tagStatements`). -/
def stmtTagField : Imperative.MetaDataElem.Field Expression := .label "$__stmtTag"

/-- Whether a metadata element is one only the contract guard or the tagging pass writes: a
    statement tag (`stmtTagField`), the mark `contractGuardOff`, or a provenance in the file of
    `contractGuardOffSite`. -/
def MetaData.isReservedElem (e : Imperative.MetaDataElem Expression) : Bool :=
  e.fld.beq stmtTagField || e.fld.beq contractGuardOff.fld ||
    match e.value, contractGuardOffSite.value with
    | .provenance (.loc u _), .provenance (.loc u' _) => u == u'
    | _, _ => false

/-- `md` without the elements only the contract guard or the tagging pass writes
    (`MetaData.isReservedElem`), with the tag `k` when `tag` holds. -/
def MetaData.tagged (tag : Bool) (k : Nat) (md : Imperative.MetaData Expression) :
    Imperative.MetaData Expression :=
  let md := md.filter (!MetaData.isReservedElem ·)
  if tag then Imperative.MetaData.pushElem md stmtTagField (.msg (toString k)) else md

/-- The command `c` with its metadata cleared of the reserved elements and, when `tag` holds
    and `c` is not an `assert`, a `check` or a `cover`, tagged `k` (`MetaData.tagged`). -/
def Command.tagged (tag : Bool) (k : Nat) : Command → Command
  | .cmd (.init n ty e md) => .cmd (.init n ty e (MetaData.tagged tag k md))
  | .cmd (.set n e md) => .cmd (.set n e (MetaData.tagged tag k md))
  | .cmd (.assert l e md) => .cmd (.assert l e (MetaData.tagged false k md))
  | .cmd (.check l e md) => .cmd (.check l e (MetaData.tagged false k md))
  | .cmd (.assume l e md) => .cmd (.assume l e (MetaData.tagged tag k md))
  | .cmd (.cover l e md) => .cmd (.cover l e (MetaData.tagged false k md))
  | .call n tys args md => .call n tys args (MetaData.tagged tag k md)

/-- The statement `s` and every statement in it tagged (`MetaData.tagged`), with the tags from
    the counter on, each used once. -/
def Statement.tagged (s : Statement) : StateM Nat Statement := do
  let k ← modifyGet fun k => (k, k + 1)
  match s with
  | .cmd c => pure (.cmd (Command.tagged true k c))
  | .block l b md => return .block l (← b.mapM Statement.tagged) (MetaData.tagged true k md)
  | .ite c t e md =>
    return .ite c (← t.mapM Statement.tagged) (← e.mapM Statement.tagged)
      (MetaData.tagged true k md)
  | .loop g m invs b md =>
    return .loop g m invs (← b.mapM Statement.tagged) (MetaData.tagged true k md)
  | .exit l md => pure (.exit l (MetaData.tagged true k md))
termination_by s

/-- The declaration `d` with every statement of its structured procedure body tagged
    (`Statement.tagged`), with the tags from the counter on, and every command of its CFG body
    cleared of the reserved elements (`Command.tagged`). -/
def Decl.tagged (d : Decl) : StateM Nat Decl :=
  match d with
  | .proc q md => match q.body with
    | .structured ss o => do
      return .proc { q with body := .structured (← ss.mapM Statement.tagged) o } md
    | .cfg g o =>
      let blocks := g.blocks.map fun (l, (b : Imperative.BasicBlock _ Command Expression)) =>
        (l, ({ b with cmds := b.cmds.map (Command.tagged false 0) } :
          Imperative.BasicBlock _ Command Expression))
      pure (.proc { q with body := .cfg { g with blocks } o } md)
    | .abstract => pure d
  | _ => pure d

/-- The program `p` with every statement of its structured procedure bodies tagged
    (`Decl.tagged`): each such statement other than an `assert` and a `cover` carries a tag
    no other statement of `p` has. No statement of a structured body and no command of a CFG
    body carries an element only the contract guard or this pass writes. Only statement metadata
    changes; every command, expression and statement structure stays as it is
    (`Program.eraseStatementMetaData_tagStatements`). -/
def Program.tagStatements (p : Program) : Program :=
  { p with decls := (p.decls.mapM Decl.tagged).run' 0 }

/-! ### Tagging changes only metadata

`Program.tagStatements p` is `p` up to the metadata of statements and commands: both erase to the
same program (`Program.eraseStatementMetaData_tagStatements`). -/

/-- The command `c` with no metadata. -/
def Command.eraseMetaData : Command → Command
  | .cmd (.init n ty e _) => .cmd (.init n ty e .empty)
  | .cmd (.set n e _) => .cmd (.set n e .empty)
  | .cmd (.assert l e _) => .cmd (.assert l e .empty)
  | .cmd (.check l e _) => .cmd (.check l e .empty)
  | .cmd (.assume l e _) => .cmd (.assume l e .empty)
  | .cmd (.cover l e _) => .cmd (.cover l e .empty)
  | .call n tys args _ => .call n tys args .empty

/-- The statement `s` with no metadata, neither on it nor on a statement or a command in it. -/
def Statement.eraseMetaData (s : Statement) : Statement :=
  match s with
  | .cmd c => .cmd (Command.eraseMetaData c)
  | .block l b _ => .block l (b.map Statement.eraseMetaData) .empty
  | .ite c t e _ => .ite c (t.map Statement.eraseMetaData) (e.map Statement.eraseMetaData) .empty
  | .loop g m invs b _ => .loop g m invs (b.map Statement.eraseMetaData) .empty
  | .exit l _ => .exit l .empty
termination_by s

/-- The declaration `d` with no metadata on the statements of its structured procedure body and
    on the commands of its CFG body (`Statement.eraseMetaData`, `Command.eraseMetaData`). -/
def Decl.eraseStatementMetaData (d : Decl) : Decl :=
  match d with
  | .proc q md => match q.body with
    | .structured ss o =>
      .proc { q with body := .structured (ss.map Statement.eraseMetaData) o } md
    | .cfg g o =>
      let blocks := g.blocks.map fun (l, (b : Imperative.BasicBlock _ Command Expression)) =>
        (l, ({ b with cmds := b.cmds.map Command.eraseMetaData } :
          Imperative.BasicBlock _ Command Expression))
      .proc { q with body := .cfg { g with blocks } o } md
    | .abstract => d
  | _ => d

/-- The program `p` with no metadata on the statements and commands of its procedure bodies
    (`Decl.eraseStatementMetaData`). -/
def Program.eraseStatementMetaData (p : Program) : Program :=
  { p with decls := p.decls.map Decl.eraseStatementMetaData }

/-- The procedure `p` as the guard runs it: its structured body run as it is when every
    precondition, free ones included, holds at entry, and otherwise with every statement marked
    `contractGuardOff`, so that no target fires in it; and every
    postcondition, free ones included, assumed after the body (the body in a block, so that an
    `exit` of the body ends that block and reaches them). A procedure with an abstract or opaque
    body, which the replay runs as its contract (`runAbstractCallee`, as
    `EvalCmdExtE.call_abstract_sem` runs it), is unchanged. So is one with a CFG body that is not
    opaque, which the replay runs as it is; a replay that runs one with a contract is not
    confirmed (`Procedure.hasCFGContract`, `VCResult.contractDemotion?`).

    A contract condition that does not evaluate to a Boolean stops the guarded replay, so the
    guard does not hold and the counterexample is not confirmed (`contractGuardHolds`): the run
    fails closed on a condition it cannot decide, which is intended.

    The marked-off run changes no verdict: the call assumes every precondition at the callee's
    entry store before its body runs (`Calls.callBody`), and both of the guard's checks accept
    only a trace whose every assumption holds (`PathFeasibleB`), so neither accepts a run that
    enters the body with a precondition false. -/
def Procedure.withContractGuards (p : Procedure) : Procedure :=
  match p.body with
  | .structured ss false =>
    let pres := p.spec.preconditions.toList
    let assumes (checks : List (String × Procedure.Check)) : List Statement :=
      checks.map fun (l, c) => Statement.assume s!"$__contractGuard_{l}" c.expr c.md
    let body := [Imperative.Stmt.block "$__contractGuard_body" ss .empty]
    let off := body.map Statement.markedOff
    let gated := pres.foldr
      (fun (_, c) rest => [Imperative.Stmt.ite (.det c.expr) rest off .empty]) body
    { p with body := .structured (gated ++ assumes p.spec.postconditions.toList) false }
  | _ => p

/-- Whether the procedure `p` has a CFG body and a contract, which the contract guard
    (`Procedure.withContractGuards`) does not cover. The default orders refuse a CFG body before
    the back end (`assertNoCFGBodies`), but an order that removes a procedure before that check,
    such as a procedure filter after call elimination, verifies a caller whose replay still
    reaches the source's CFG callee. -/
def Procedure.hasCFGContract (p : Procedure) : Bool :=
  p.body matches .cfg _ _ &&
    !(p.spec.preconditions.isEmpty && p.spec.postconditions.isEmpty)

/-- The fuel of the guard's replay of a claim at fuel `f`: enough for the statements the guard
    adds to each call (`Procedure.withContractGuards`) on top of the claim's own. -/
def contractGuardFuel (f : Nat) : Nat := 2 * f + 1000

/-- **The guarded replay semantics**: the procedure table `π` as the contract guard replays it.
    Each callee runs as the verification condition's encoding of a call allows, under both
    `--vcgen wp` and `--vcgen symbolic`, whose encodings of a call agree:

    | step | `--vcgen wp` and `symbolic` encoding | guarded replay |
    |---|---|---|
    | call | the callee's contract at the call site | the callee wrapped (`withContractGuards`) |
    | entry | every precondition assumed, a non-free one after its check | the same |
    | return | every postcondition assumed, free ones too | every postcondition assumed |
    | preconditions | non-free checked at the call; all assumed in the callee's VC | all required in it |
    | bodied callee | its body is verified on its own | its body runs inside the activation |
    | CFG callee with a contract | as a bodied callee | left out: a call of it stops the replay |

    A callee with no structured body, or an opaque one, runs as its contract, unchanged. -/
def guardedReplay (π : String → Option Procedure) : String → Option Procedure :=
  fun n => (π n).bind fun q => if q.hasCFGContract then none else some q.withContractGuards

/-- The run of the contract guard (`contractGuardHolds`) on the claim `c` at fuel `f` for the
    target `t`: whether the claim is genuine and path-feasible when every
    bodied callee of `π` runs as the guard runs it (`Procedure.withContractGuards`), at the guard's
    fuel (`contractGuardFuel`), each callee with a CFG body and a contract left out (a call of
    it stops the replay, `guardedReplay`): for an assertion or a declaration check, the strict
    replay reaches the target's failure with every assumption on its trace true (`genuineFeasible`);
    for a loop VC or a point check, its target walk fires (`loopVCRun`, `pointRun`).

    A confirmation this check accepts stands on its own: accepts ⇒ the replay calls no CFG
    callee that has a contract, and every other callee runs under the contract rule. Compared
    with also checking the replay with CFG callees run, it demotes at most the claims the two
    checks demoted together; that it demotes every one of them (a replay that holds with CFG
    callees left out also holds with them run) is not proved.

    Each replay is metered (`ReplayWM`) with a budget of `liftWorkBudget` steps, which also pays
    for the checks of its trace, each from what the one before leaves (the failure scan, then
    the feasibility check; `loopVCRunW`, `pointRunW` for a loop VC or a point check); `none`
    when it runs out. -/
def contractGuardRun [LiftWorkBudget] (π : String → Option Procedure) (t : Target) (f : Nat)
    (c : CexA Expression Command) : Option Bool :=
  let π' := guardedReplay π
  let F := contractGuardFuel f
  let assertHolds (a : Imperative.AssertId Expression) : Option Bool :=
    let (res, st, left) := Imperative.replayRunW
      (Imperative.Calls.runCallInterp (m := Imperative.ReplayWM Expression) π' .contract F c.cfg)
      (liftReplayWCfg a F .strict) { remaining := c.oracle } liftWorkBudget
    match res with
    | .error .outOfWork => none
    | _ =>
      match Imperative.anyCountedLeft (Imperative.Calls.assertFailureHaltW a F) st.traceRev
          left with
      | some (true, w) => (Imperative.Calls.PathFeasibleBW F st.traceRev w).map (·.1)
      | r => r.map (·.1)
  match t with
  | .assert a => assertHolds a
  | .declCheck id => assertHolds id.check
  | .loopVC id => loopVCRunW π' id F c
  | .atPoint id => pointRunW π' id F c

/-- Whether the contract guard accepts the claim `c` at fuel `f` for the target `t`: its run
    (`contractGuardRun`) finishes within its work budget and holds. -/
def contractGuardHolds [LiftWorkBudget] (π : String → Option Procedure) (t : Target) (f : Nat)
    (c : CexA Expression Command) : Bool :=
  contractGuardRun π t f c == some true

/-- The reason the contract guard gives for not reporting a claim confirmed
    (`VCResult.contractDemotion?`, `cfgContractDemotion?`). -/
private def contractGuardDemotion : String :=
  "the replay runs a call outside its callee's contract or a CFG-bodied callee, " ++
    "or meets a contract condition it cannot evaluate"

/-- Why the claim of a `Fail` outcome `o` of `result`'s lift (through `links`, from the procedure
    the extraction link names, callees resolved by `π`) is not
    reported confirmed because of a call: some callee of `π` has a contract, and the claim is not
    genuine and path-feasible when each bodied callee runs as the guard runs it
    (`contractGuardHolds`: every postcondition assumed at return, every precondition required
    only for a target inside the callee's activation, a callee with a CFG body and a contract
    left out), so the replay ran a call that the verification condition's encoding of the call
    excludes or that the guard does not cover, or a condition of the contract did not evaluate;
    `none` otherwise. The guard's run is metered from `work` steps; when it runs out, the reason
    is the work budget (`replayOutOfWork`, which names the steps the guard started from). -/
def VCResult.contractDemotion? (result : VCResult) (π : String → Option Procedure)
    (hasContracts : Bool) (links : List RuntimeBackLink)
    (o : BackLinkOutcome Expression Command) (work : Nat := result.liftStageWorkLeft) :
    Option LiftCheckReason :=
  letI : LiftWorkBudget := ⟨work⟩
  if !hasContracts then none else
  match result.reconstruction, o.claim with
  | .pending (some (_, _, extractionLink, _)), .confirmed c f =>
    let target : Imperative.AssertId Expression :=
      { label := result.obligation.label, md := result.obligation.metadata }
    let t := (runtimeState (.assert target) (some extractionLink.procName) links).1
    match contractGuardRun π t f c with
    | some true => none
    | some false => some { text := contractGuardDemotion }
    | none => some .outOfWork
  | _, _ => none

/-- `VCResult.liftCounterexample`, with the reason `VCResult.liftDemotion?` or the contract guard
    (`VCResult.contractDemotion?`, which runs only when `hasContracts`) gives recorded on its
    `Fail` outcome (`VCResult.liftDemotion`): the lift `VCResult.liftCounterexampleChecked`
    runs. `VCResult.liftDemotion?` reads the VC check the lift ran (`VCResult.liftFuelCheck`),
    and the contract guard starts from the steps the lift leaves, so the lift stage's runs share
    its one share in sequence. -/
def VCResult.liftCheckedWithin (result : VCResult)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (links : List RuntimeBackLink) (oblProgram : Program) (facts : Std.HashSet String)
    (lemmas : LemmaCheck) (hasContracts : Bool := true) : VCResult :=
  let l := result.liftCounterexample factory π links oblProgram facts
  match l.reconstruction with
  | .reconstructed o =>
    if !o.isFail then l else
    -- The soundness theorem (`verify_counterexample_sound`) assumes the obligation program
    -- contract-free (`Program.ContractFree`). A result carries reconstruction inputs only from a
    -- successful extraction, which gives it (`extractLinkedObligations_contractFree`).
    match result.liftDemotion? links lemmas l.liftFuelCheck <|>
        result.contractDemotion? π hasContracts links o l.liftStageWorkLeft with
    | none => l
    | some why =>
      { l with
          liftDemotion := some why.text
          -- A check that ran out gives the work budget as the lift's reason.
          liftUnconfirmed := if why.ranOut then some .outOfWork else l.liftUnconfirmed
          outcome := result.outcome.map fun v =>
            applyReconstructionVerdict result.obligation.property o l.liftConfirms v
              (some why.text) }
  -- The statement lift gives no CFG outcome.
  | .reconstructedCFG _ => l
  | .pending _ => l

/-- A CFG lift (`VCResult.liftAcross?`) that is not run, for the reason `why`: the empty CFG
    outcome, with that reason. -/
def VCResult.notLiftedCFG (result : VCResult) (why : String) : VCResult :=
  { result with
      reconstruction := .reconstructedCFG .empty
      liftDemotion := some why
      outcome := result.outcome.map fun v =>
        applyFailVerdict result.obligation.property false false v (some why) }

/-- `VCResult.liftCounterexample`, with the reason `VCResult.liftDemotion?` or the contract guard
    (`VCResult.contractDemotion?`, which runs only when `hasContracts`) gives recorded on
    its `Fail` outcome (`VCResult.liftDemotion`) and read by the reconstruction gate
    (`reconstructionGate`: a solver `sat` becomes `unknown`). The reconstruction is the
    lift's (`VCResult.liftCheckedWithin`). -/
def VCResult.liftCounterexampleChecked (result : VCResult)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (links : List RuntimeBackLink) (oblProgram : Program) (facts : Std.HashSet String)
    (lemmas : LemmaCheck) (hasContracts : Bool := true) : VCResult :=
  result.liftCheckedWithin factory π links oblProgram facts lemmas hasContracts

/-- The carriers `links` of a run (in execution order) split at the first phase with a cross
    carrier (symbolic execution): the CFG back-links of the phases before it, its cross carrier,
    and the statement back-links of the phases after it. `none` when no phase has one. -/
def splitAtCross : List (RuntimeBackLink × CFGCarriers) →
    Option (List CFGBackLink × CFGCross × List RuntimeBackLink)
  | [] => none
  | (_, c) :: rest =>
    match c.cross with
    | some x => some ([], x, rest.map (·.1))
    | none => (splitAtCross rest).map fun (upper, x, lower) => (c.link :: upper, x, lower)

/-- The number of the statement back-links `links` (in execution order, each with whether its
    phase replays at a target and procedure, `PipelinePhase.replaysAt`) a lift from `target` in
    the procedure `procName` replays at: the fold of `runtimeState` from the last link upward,
    counting each link whose phase replays at the target and procedure it is built at, up to the
    first link without a back-link, where the lift stops. -/
def replayingLinkCount (target : Target) (procName : Option String)
    (links : List (RuntimeBackLink × ReplaysAt)) : Nat :=
  let r := links.reverse.foldl (init := (target, procName, 0, false))
    fun (t, n, k, stopped) (l, replays) =>
      if stopped then (t, n, k, true) else
      match l with
      | .unavailable _ => (t, n, k, true)
      | .linked _ su up =>
        let t' := up t n
        let n' := if Imperative.CexLift.LiftUnit.isEmpty (su t n) then none else n
        (t', n', (if replays.test t' n then k + 1 else k), false)
      | .linkedRenaming _ _ up rn =>
        let t' := up t n
        (t', rn t n, (if replays.test t' n then k + 1 else k), false)
  r.2.2.1

/-- The number of linked phases a lift of a counterexample of `obligation`, extracted with the
    back-link `extractionLink`, replays at through the carriers `links` of
    the run, `replays` giving for each phase whether it replays at a target and procedure
    (`PipelinePhase.replaysAt`): where the lift goes across to a procedure with a CFG body (the
    cross carrier applies, as in `VCResult.liftAcross?`), the statement back-links after the
    cross that replay (`replayingLinkCount`), the cross, and the CFG back-links before it up to
    the first without one; otherwise the statement back-links that replay. The count reads the
    links' targets, units and names only, not the share they are built with, and no model. -/
def obligationStageCount (replays : List ReplaysAt)
    (links : List (RuntimeBackLink × CFGCarriers))
    (obligation : ProofObligation Expression)
    (extractionLink : ObligationExtraction.ExtractBackLink) : Nat :=
  let target : Target := .assert { label := obligation.label, md := obligation.metadata }
  let procName0 := some extractionLink.procName
  let statement := replayingLinkCount target procName0 ((links.map (·.1)).zip replays)
  match splitAtCross links with
  | some (upper, x, lower) =>
    let st := runtimeState target procName0 lower
    if (x.link (obligation.property == .cover)).applies st.1 st.2 then
      replayingLinkCount target procName0 (lower.zip (replays.drop (upper.length + 1))) + 1 +
        (upper.reverse.takeWhile (!· matches .unavailable _)).length
    else statement
  | none => statement

/-- The number of linked phases the lift of `result` replays at (`obligationStageCount`), 0 for
    a result whose lift replays nothing (no reconstruction inputs or no gated model). -/
def VCResult.liftStageCount (result : VCResult) (replays : List ReplaysAt)
    (links : List (RuntimeBackLink × CFGCarriers)) : Nat :=
  match result.reconstruction with
  | .pending (some (_, _, extractionLink, _)) =>
    if !result.hasGatedModel then 0 else
    obligationStageCount replays links result.obligation extractionLink
  | _ => 0

/-- The outcome of `CexLift.composeRuntime` through the CFG back-links `links` (in execution
    order) from `initial`, with what stopped the lift: the phase of the first carrier the fold
    reaches with a non-empty outcome that has no back-link (`.unavailable`), and the name of the
    first link the fold reaches with a claim that gives none (its rerun lost the claim), `"?"`
    for a carrier without a link. Each is `none` when no carrier does so. Also whether the
    outcome of some step has the reason `outOfWork` (a level ran out of its work). -/
def composeCFGLinksNoLink (target : CFGSourceReplay.CFGTarget) (π : String → Option Procedure)
    (links : List CFGBackLink) (initial : Imperative.CFGLift.BackLinkOutcome Expression Command)
    (procName : Option String) :
    Imperative.CFGLift.BackLinkOutcome Expression Command × Option String × Option String × Bool :=
  let r := links.reverse.foldl
    (init := ((initial, target, procName), (none : Option String), (none : Option String), false))
    fun (acc, noLink, lost, ranOut) l =>
      let acc' := CexLift.composeRuntime.step π acc l
      (acc',
       noLink <|> (match acc.1, l with
        | ⟨[], .unconfirmed _⟩, _ => none
        | _, .unavailable p => some p
        | _, _ => none),
       lost <|> (if acc.1.claim.isSome && acc'.1.claim.isNone then
          some (match l with
            | .linked build _ up | .linkedRenaming build _ up _ =>
              (build (up acc.2.1 acc.2.2) acc.2.2 π).name
            | .unavailable _ => "?")
        else none),
       ranOut || acc'.1.reason.ranOut)
  (r.1.1, r.2.1, r.2.2.1, r.2.2.2)

/-- Why a CFG lift whose claim reaches the top (a `Fail` outcome) is not reported confirmed
    because of a call: some callee of `π` has a contract, and the claim `c` at fuel `f` for the
    target `t` at the top is not valid when each bodied callee runs as the contract guard runs
    it (`guardedReplay`, at `contractGuardFuel f`), as for a statement lift
    (`VCResult.contractDemotion?`); the work budget (`replayOutOfWork`) when that replay, metered
    from the `liftWorkBudget` steps, runs out; `none` otherwise. -/
private def cfgContractDemotion? [LiftWorkBudget] (π : String → Option Procedure)
    (hasContracts : Bool) (t : CFGSourceReplay.CFGTarget) (c : Core.CFGLift.CFGCex) (f : Nat) :
    Option LiftCheckReason :=
  if !hasContracts then none else
  match t.validBW (guardedReplay π) (contractGuardFuel f) c with
  | some true => none
  | some false => some { text := contractGuardDemotion }
  | none => some .outOfWork

/-- Why a CFG lift's `Fail` outcome is not confirmed when some fact counts (`liftFactsCount`):
    the rerun at the CFG can run callees and evaluate functions the extracted obligation does
    not mention, and the values it reads there are not checked against the facts. -/
def cfgFactsDemotion : String :=
  "the program has axioms or facts, and the CFG rerun's reads are not checked against them"

/-- **The lift of a check that a procedure with a CFG body holds.** It applies to a result with
    reconstruction inputs and a gated model when the run's carriers have a cross carrier
    (`splitAtCross`) whose link for the check's kind applies to the check as the statement
    back-links after it pass it up (`CexLift.RuntimeCrossLink.applies`); `none` otherwise, and
    the statement lift takes the result. The outcome extracted from the obligation
    (`extractedOutcome`) is lifted through those statement back-links, across, and through the
    CFG back-links before it (`CexLift.composeAcrossRuntime`), to the holder's bracketed CFG in
    the run's input; the cross is computed from one rerun at that CFG (`CFGCross.rerunOf`). The
    reconstruction gate decides the gated property on whether that outcome is `Fail`
    (`applyFailVerdict`).

    The lift confirms only when no fact counts (`liftFactsCount`); otherwise a `Fail` outcome
    gets the reason `cfgFactsDemotion`, and else the contract guard's reason, if any
    (`cfgContractDemotion?`). The other case of `liftConfirmsOf` checks the values the
    extracted obligation's replay reads, not those the rerun reads, so it does not apply.

    An outcome that is not `Fail` gets a reason when the lift can tell it: the phase without a
    counterexample link that emptied the outcome (the outcome's reason, `noBackLink`), why the
    model gives no run of the CFG, why the rerun at the holder's CFG gives no claim (its
    reason, and the text `CFGCross.rerun` gives of what the reason does not say), the phase
    whose rerun lost the claim, or else the outcome's reason, the work budget where it says
    nothing of the cause and a level ran out of its work (`liftReason`). A reason is reported by
    its text (`VCResult.unconfirmedText`), as the statement lift reports it.

    The statement lift's other checks (`VCResult.liftDemotion?`) do not apply: its
    claim-without-replay check is a premise of the extraction's claim, while the rerun decides
    the CFG claim anew, and the cross carrier applies to no check with a lemma's id
    (`symExecLemmaId`), so a lemma's obligation, and any check that shares its id, takes the
    statement lift. -/
def VCResult.liftAcross? (result : VCResult) (factory : @Lambda.Factory CoreLParams)
    (π : String → Option Procedure) (links : List (RuntimeBackLink × CFGCarriers))
    (oblProgram : Program) (facts : Std.HashSet String := {}) (hasContracts : Bool := true) :
    Option VCResult :=
  letI : LiftWorkBudget := ⟨result.liftStageWorkLeft⟩
  do
  let .pending (some (valuation, verdict, extractionLink, lob)) := result.reconstruction | none
  guard result.hasGatedModel
  let (upper, x, lower) ← splitAtCross links
  let isCover := result.obligation.property == .cover
  let xl := x.link isCover
  let target : Imperative.AssertId Expression :=
    { label := result.obligation.label, md := result.obligation.metadata }
  let procName0 := some extractionLink.procName
  let st := runtimeState (.assert target) procName0 lower
  guard (xl.applies st.1 st.2)
  let e := extractedOutcome factory π valuation verdict extractionLink lob
  let (lowered, lowRanOut) := composeRuntimeBackLinksRanOut (.assert target) π lower e.2.1
    procName0
  let tC := xl.upstreamTarget st.1 st.2
  let g := xl.sourceUnit st.1 st.2
  let name := xl.rename st.1 st.2
  let run := x.runAt isCover tC lowered
  -- `crossed` and `outcome` are `CexLift.composeAcrossRuntime π (.assert target) procName0 lower
  -- xl upper e.2.1` computed in its steps (`composeRuntimeBackLinksRanOut`, `CFGCross.crossAt_eq`,
  -- `composeCFGLinksNoLink_fst`).
  let rerun := x.rerunOf π g tC run
  let crossed := CFGCross.crossAt lowered rerun
  let (outcome, _, lostAt, upRanOut) := composeCFGLinksNoLink tC π upper crossed name
  let ranOut := lowRanOut || crossed.reason.ranOut || upRanOut
  let factsCount := liftFactsCount oblProgram lob facts
  let confirms := !factsCount
  -- A reason that is not a `CexLift.UnconfirmedReason` names the work budget too when a level
  -- ran out of it.
  let withBudget := budgetAnd result.unconfirmedText ranOut
  -- The contract guard runs on a `Fail` outcome only where no fact counts.
  let guard : Option LiftCheckReason :=
    if outcome.isFail && !factsCount then
      outcome.claim.get?.bind fun (c, f) =>
        @cfgContractDemotion? ⟨e.2.2⟩ π hasContracts (CexLift.runtimeState tC name upper).1 c f
    else none
  let demotion : Option String :=
    if outcome.isFail then
      (if factsCount then some cfgFactsDemotion else none) <|> guard.map (·.text)
    else
      (if outcome.reason.stop? matches some (.noBackLink _) then
        result.unconfirmedText (liftReason outcome ranOut) else none) <|>
      (if outcome.claim.isNone && outcome.slices.isEmpty then
        match run with
        | some (_, .error why, w) =>
          if w = 0 then result.unconfirmedText .outOfWork else some (withBudget why)
        | _ => none
      else
        match crossed.claim.get?, rerun with
        | none, some (_, why) => cfgRerunText result.unconfirmedText crossed ranOut why
        | some _, _ => lostAt.map fun n =>
            withBudget s!"its replay at the input of the phase {n} does not confirm it"
        | _, _ => none) <|>
      result.unconfirmedText (liftReason outcome ranOut)
  return { result with
    reconstruction := .reconstructedCFG outcome
    liftConfirms := confirms
    liftDemotion := result.liftDemotion <|> demotion
    -- A contract guard that ran out gives the work budget as the reason.
    liftUnconfirmed := if outcome.claim.isNone then some (liftReason outcome ranOut)
      else if guard.any (·.ranOut) then some .outOfWork else none
    liftStageWorkLeft := e.2.2
    outcome := result.outcome.map fun v =>
      applyFailVerdict result.obligation.property outcome.isFail confirms v demotion }

/-- The lift of `result` through the carriers `links` of the run: across to a procedure with a
    CFG body when such a procedure holds the check (`VCResult.liftAcross?`), otherwise through
    the statement back-links (`VCResult.liftCounterexampleChecked`). -/
def VCResult.liftWithCarriers (result : VCResult) (factory : @Lambda.Factory CoreLParams)
    (π : String → Option Procedure) (links : List (RuntimeBackLink × CFGCarriers))
    (oblProgram : Program) (facts : Std.HashSet String) (lemmas : LemmaCheck)
    (hasContracts : Bool := true) : VCResult :=
  match result.liftAcross? factory π links oblProgram facts hasContracts with
  | some l => l
  | none => result.liftCounterexampleChecked factory π (links.map (·.1)) oblProgram facts lemmas
      hasContracts

/-- Whether the external phases `ext` reject the model the solver gives the check the lift gates
    (`gatedProperty`): the check is `sat`, or `unknown` with a model (as directed axiom pruning
    leaves a `sat`, `VCOutcome.withAxiomsDropped`), and their model validation of that model as a
    `sat` does not keep it `sat`. -/
def VCResult.externallyRejected (r : VCResult) (ext : List AbstractedPhase) : Bool :=
  match r.outcome with
  | .ok o =>
    match gatedProperty r.obligation.property o with
    | .sat m | .unknown (some m) =>
      !(SMT.Result.adjustForPhases (.sat m) ext r.obligation).1.isSat
    | _ => false
  | .error _ => false

/-- A result's checks under `CELMode.gating`, after the lift: the check the reconstruction gate
    decides (`gatedProperty`) with the external phases' model validation when the gate left it
    `.sat` (a phase that accepts the model keeps it, one that rejects it demotes it to unknown),
    and unchanged otherwise, so that no external phase promotes a result the gate left unknown;
    and the other check with the model validation of the external phases and then of the Core
    phases, as under `CELMode.advisory` (`validateModels`), since the gate does not vouch for
    its model. -/
def VCResult.applyGatingPhases (externalPhases corePhases : List AbstractedPhase)
    (r : VCResult) : VCResult :=
  { r with outcome := r.outcome.map fun o =>
      let ext (s : SMT.Result) := match s with
        | .sat _ => (s.adjustForPhases externalPhases r.obligation).1
        | other => other
      let all (s : SMT.Result) := (s.adjustForPhases (externalPhases ++ corePhases) r.obligation).1
      if r.obligation.property == .cover then
        { o with satisfiabilityProperty := ext o.satisfiabilityProperty
                 validityProperty := all o.validityProperty }
      else
        { o with satisfiabilityProperty := all o.satisfiabilityProperty
                 validityProperty := ext o.validityProperty } }

/-- Whether the model of the check of `r` its reconstruction gates (`gatedProperty`) is a
    counterexample Core confirms: evaluated under `F`, which evaluates each function by its body,
    with the constructor names `cn`, the VC check (`runVCCheckForResult`) finds it `genuine`. A
    result marked for a recursive function without its definition (`undefinedRecursiveFunctions`)
    whose model passes it keeps its answer without a second query: its model respects the body
    wherever the obligation reads the function. -/
def VCResult.modelGenuine (options : VerifyOptions) (F : @Lambda.Factory CoreLParams)
    (cn : Std.HashSet String) (r : VCResult) : Bool :=
  match r.outcome with
  | .error _ => false
  | .ok o =>
    let isCover := r.obligation.property == .cover
    let res := gatedProperty r.obligation.property o
    match res.liftModel? cn with
    | none => false
    | some lifted =>
      letI := options.vcCheckWork r.obligation.label
      (runVCCheckForResult F vcCheckDefaultFuel r.obligation "vc.recDefs" (!isCover) res
        (some lifted)).checked matches some (_, .genuine)

/-- What a second query (`VCResult.reaskWithRecDefs`) gave: `failed` when the solver run gave no
    result, and `answered` with the result of the second query otherwise. Only `failed` counts
    toward `recDefsMaxUndecided`. -/
inductive RecDefsAnswer where
  | failed
  | answered (r : VCResult)

/-- The second query of the result `r`, for a result marked because its query reaches a recursive
    function the encoder declares without its definition (`undefinedRecursiveFunctions`,
    `VCResult.markUnencodedFunctionAxioms`): `r`'s obligation encoded from scratch with the
    encoding factory `encF` in the context `smtCtx` with `recFnsAsDefineFunRec` set. It is `none`
    when no check of `pre`, the result before the marking, came back with a model (`sat`, or
    `unknown` with a model, as the VC check under `CELMode.gating` leaves a model it does not
    vouch for; `SMT.Result.hasModel`), or when the encoder refuses the query: it refuses mutually
    recursive functions, since `define-funs-rec` is not supported. Under `define-fun-rec` the
    encoder emits each reached recursive function that has a body in `encF` by that body
    (`recAsDef` in `resolveOnePendingFnDef`); the caller builds `encF` from the program without
    the bodies of the recursive functions whose definition need not be their meaning
    (`Program.withoutRecBodies`, `Program.definedRecFns`), which stay uninterpreted. -/
def VCResult.recDefsEncoding (pre : VCResult) (encF : @Lambda.Factory CoreLParams)
    (smtCtx : SMT.Context) : Option Core.EncodeResult := do
  let .ok o := pre.outcome | none
  if !o.satisfiabilityProperty.hasModel && !o.validityProperty.hasModel then none
  let .ok (e, _) := encodeObligationToSMT encF
      (.init { ctx := { smtCtx with recFnsAsDefineFunRec := true } }) pre.obligation | none
  some e

/-- The time limit, in seconds, of a second query (`VCResult.reaskWithRecDefs`): 1 s, the
    smallest limit the solver flags take (`--tlimit-per` is set from whole seconds). -/
def recDefsTimeout : Nat := 1

/-- The solver options a second query (`VCResult.reaskWithRecDefs`) adds after the caller's
    (`VerifyOptions.solverOptions`), with which a solver can answer `sat` on a query whose
    axioms are quantified: z3's model-based quantifier instantiation (`smt.mbqi`), which the
    verification prelude (`solverPreludeOptions`) turns off, and cvc5's finite model finding
    (`finite-model-find`). Not cvc5's `mbqi`, which does not stop at the time limit. Other
    solvers: none. The solver is named by its file name (`solverFileName`: `/usr/bin/cvc5` is
    cvc5). A `sat` answer only supplies a model (`VCResult.afterRecDefs`); under `gating` a
    counterexample from it is confirmed only by its replay, as any other. -/
def recDefsSolverOptions (solver : String) : Array (String × String) :=
  match solverFileName solver with
  | "z3" => #[("smt.mbqi", "true")]
  | "cvc5" => #[("finite-model-find", "true")]
  | _ => #[]

/-- The options of a second query (`VCResult.reaskWithRecDefs`), from the run's `options`: the
    batch back end (`incremental := false`), the time limit `recDefsTimeout` and a wall-clock
    limit one second more, `recDefsSolverOptions` after the caller's solver options, and no
    cvc5 retry with `--full-saturate-quant` (`cvc5RetryFlags`), whose own time limit would
    outlast the second query's. -/
def recDefsOptions (options : VerifyOptions) : VerifyOptions :=
  { options with incremental := false,
                 solverTimeout := recDefsTimeout,
                 solverWallClockLimit := (recDefsTimeout + 1) * 1000,
                 solverOptions := options.solverOptions ++ recDefsSolverOptions options.solver,
                 cvc5RetryFullSaturateQuant := false }

/-- The answer to the second query `e` of the result `pre` (`VCResult.recDefsEncoding`): the
    checks of `pre` that came back with a model, discharged on `e` with `recDefsOptions`, so the
    time limit is `recDefsTimeout`; a solver run that gives no result answers `failed`.
    `factory` is the factory the solver's models are checked under; the caller passes the VC
    check's (`CELInputs.factory`), which the first query's models are checked under. The second
    answer's reconstruction inputs pair its model with `pre`'s extraction link, and its model
    reading keeps `pre`'s program constants, so the counterexample lift reads the second model as
    it would have read the first. -/
def VCResult.reaskWithRecDefs (pre : VCResult) (e : Core.EncodeResult)
    (factory : Thunk (@Lambda.Factory CoreLParams)) (p : Program)
    (options : VerifyOptions) (counter : IO.Ref Nat) (tempDir : System.FilePath)
    (mkDischarge : MkDischargeFn) (pctx : PipelineContext) : BaseIO RecDefsAnswer := do
  let .ok o := pre.outcome | return .failed
  let satCheck := o.satisfiabilityProperty.hasModel
  let validCheck := o.validityProperty.hasModel
  let ob := pre.obligation
  let ctx := e.declaredCtx options.removeIrrelevantDatatypes
  let vars := (collectModelVars ob e.varDefs e.varDecls).filterMap fun (v, ty) =>
    ty.map fun ty => (v, Lambda.LTy.forAll [] ty)
  let opts := recDefsOptions options
  let discharge := mkDischarge opts counter tempDir vars ob.metadata s!"{ob.label}_recDefs"
    none none pctx
  let link : Option ObligationExtraction.LinkedObligation := match pre.reconstruction with
    | .pending (some (_, _, link, lob)) => some (lob, link)
    | _ => none
  match ← (getObligationResult e.assumptions e.goal ctx ob p opts discharge satCheck validCheck
      factory e.varDefs e.varDecls (requestedVars := vars) (extractionLink? := Thunk.pure link)
      (requestedConstants := (pre.modelReading.map (·.constants)).getD {})).toBaseIO with
  | .ok r => return .answered r
  | .error _ => return .failed

/-- The result `pre`, before the marking dropped axioms from it, once its query was asked again
    with recursive definitions (`VCResult.reaskWithRecDefs`) and answered `again`: each check
    `pre` had with a model takes the second answer when every such check is decided, without the
    mark; `none` otherwise, and the marked result stands. A `sat` counts only when the second
    query is `exact`: every recursive function with a body it reaches is emitted by its body
    (`Program.definedRecFns`); a `sat` to a query that still leaves some such function
    uninterpreted may come from a model its body rules out. An `unsat` counts in every case: the
    second query holds only definitions Core gives, so a query with more of them stays
    unsatisfiable. A `sat` does not count either when `pre`'s query dropped axioms
    (`VCOutcome.axiomsDropped`): the second query encodes the same obligation. The result is
    `pre` with the fields a check of the obligation determines taken from `again` (`ProbedCheck`,
    and the model reading): its model, read off the second query, is the one shown and the one
    the counterexample lift replays, with `pre`'s checks that had no model; `pre`'s other fields
    (the lift's shares, the probed re-check, the session time, the held-back export) stay. The
    solver log holds both queries, the first one's first. -/
def VCResult.afterRecDefs (exact : Bool) (pre again : VCResult) : Option VCResult :=
  match pre.outcome, again.outcome with
  | .ok o, .ok a =>
    let take (first second : SMT.Result) : Option SMT.Result :=
      if !first.hasModel then some first
      else match second with
        | .sat _ => if exact && !o.axiomsDropped then some second else none
        | .unsat => some .unsat
        | _ => none
    match take o.satisfiabilityProperty a.satisfiabilityProperty,
        take o.validityProperty a.validityProperty with
    | some s, some v =>
      some { pre with
        outcome := .ok { o with satisfiabilityProperty := s, validityProperty := v,
                                solverLog := o.solverLog ++ a.solverLog }
        estate := again.estate, lexprModel := again.lexprModel,
        modelMissing := again.modelMissing, checkModelMissing := again.checkModelMissing,
        checkModels := again.checkModels, reconstruction := again.reconstruction,
        probeTable := again.probeTable, liftStageWorkLeft := again.liftStageWorkLeft,
        modelReading := again.modelReading }
    | _, _ => none
  | _, _ => none

/-- Whether the second query (`VCResult.reaskWithRecDefs`) answered `again` decides every check
    the result `pre` had with a model (`SMT.Result.isDecided`), whether or not its answer is
    taken (`VCResult.afterRecDefs`): only a second query that decides nothing within its time
    limit counts toward `recDefsMaxUndecided`, so a `sat` the result cannot take does not
    keep later results from being asked. -/
def VCResult.recDefsDecided (pre again : VCResult) : Bool :=
  match pre.outcome, again.outcome with
  | .ok o, .ok a =>
    (!o.satisfiabilityProperty.hasModel || a.satisfiabilityProperty.isDecided) &&
      (!o.validityProperty.hasModel || a.validityProperty.isDecided)
  | _, _ => false

/-- The program `p` with the body of every recursive function that `keep` does not accept
    removed, so that the encoder declares it uninterpreted even when recursive functions are
    emitted as `define-fun-rec` (`VCResult.reaskWithRecDefs`); its axioms stay. -/
def Program.withoutRecBodies (p : Program) (keep : String → Bool) : Program :=
  let strip (f : Function) : Function :=
    if f.isRecursive && f.body.isSome && !keep f.name.name then { f with body := none } else f
  { p with decls := p.decls.map (·.mapFuncs strip) }

/-- Whether the body of `f` calls no function named in `block`. -/
def Function.callsNoneOf (block : Std.HashSet String) (f : Function) : Bool :=
  f.body.all fun b => !b.getOps.any (block.contains ·.name)

/-- The members `f` of the `recFuncBlock`s of the program `p` for which `keep block f` holds,
    `block` being the names of the members of `f`'s block, by name. -/
def Program.recMembersWhere (p : Program) (keep : Std.HashSet String → Function → Bool) :
    Std.HashSet String :=
  Std.HashSet.ofList <| p.decls.flatMap fun
    | .recFuncBlock fs _ =>
      let block := Std.HashSet.ofList (fs.map (·.name.name))
      (fs.filter (keep block)).map (·.name.name)
    | _ => []

/-- The members of the `recFuncBlock`s of the program `p` whose body calls no member of their
    block, itself included (`Function.callsNoneOf`), by name: their body defines them without
    recursion. -/
def Program.nonRecursiveMembers (p : Program) : Std.HashSet String :=
  p.recMembersWhere Function.callsNoneOf

/-- The program `p` with every recursive function that `nonRec` accepts marked not recursive, so
    that the encoder emits it by `define-fun` even when recursive functions are emitted as
    `define-fun-rec` (`VCResult.recDefsEncoding`). The caller passes the functions whose body
    calls no member of their block (`Program.nonRecursiveMembers`), whose definition stays the
    same: cvc5 under `finite-model-find` answers unknown to a query whose `define-fun-rec` calls
    such a function emitted by `define-fun-rec`, and decides it when it is a `define-fun`. -/
def Program.withNonRecursive (p : Program) (nonRec : String → Bool) : Program :=
  let demote (f : Function) : Function :=
    if f.isRecursive && nonRec f.name.name then { f with isRecursive := false } else f
  { p with decls := p.decls.map (·.mapFuncs demote) }

/-- The functions of the program `p` that the encoder emits by `define-fun-rec` under
    `recFnsAsDefineFunRec` (recursive, with a body) and that lie on a cycle of two or more of them
    calling each other directly from their bodies, by name. The encoder refuses every query whose
    encoding reaches one of them: it emits a function after the functions its body calls, so on
    such a cycle it meets a call back to a function whose definition it is still encoding, which
    would need `define-funs-rec` (`resolveOnePendingFnDef`). -/
def Program.mutualDefineFunRec (p : Program) : Std.HashSet String := Id.run do
  let fns := p.decls.flatMap fun d => (d.funcs.filter fun f => f.isRecursive && f.body.isSome)
  let nodes := Std.HashSet.ofList (fns.map (·.name.name))
  let succ : Std.HashMap String (List String) := fns.foldl (init := {}) fun m f =>
    m.insert f.name.name ((f.body.toList.flatMap exprOpNames).filter fun n =>
      n != f.name.name && nodes.contains n)
  -- The functions each function reaches through such calls, itself excluded unless on a cycle.
  let reachFrom (v : String) : Std.HashSet String := Id.run do
    let mut seen : Std.HashSet String := {}
    let mut frontier := succ.getD v []
    for _ in [0:nodes.size + 1] do
      if frontier.isEmpty then break
      let mut next := []
      for n in frontier do
        let (known, s) := seen.containsThenInsert n
        seen := s
        unless known do next := succ.getD n [] ++ next
      frontier := next
    return seen
  let mut out : Std.HashSet String := {}
  for f in fns do
    if reachFrom f.name.name |>.contains f.name.name then out := out.insert f.name.name
  return out

/-- The most second queries (`VCResult.reaskWithRecDefs`) one run asks, whatever they answer.
    Each takes at most `recDefsTimeout`; with `recDefsMaxUndecided`, which stops after
    the second queries that decide nothing, it bounds the time they add to a run. A marked
    result beyond it stays unknown. -/
def recDefsReaskMax : Nat := 16

/-- The number of second queries (`VCResult.reaskWithRecDefs`) that decide nothing after which a
    run asks no further one: the facts of one program are what makes a query hard, and every
    second query of the run holds all of them. -/
private def recDefsMaxUndecided : Nat := 2

/-- Do two obligations agree field by field (label, property, assumptions, goal, metadata)? -/
def sameObligation (a b : ProofObligation Expression) : Bool :=
  decide (a.label = b.label ∧ a.property = b.property ∧ a.assumptions = b.assumptions ∧
    a.obligation = b.obligation ∧ a.metadata = b.metadata)

/-- A result with the reconstruction inputs the default back end would have selected for it
    (`getObligationResult`), for a result from a back end that selected none (`.pending none`) and
    that carries a model: the check the gate reads passes the VC check (`runVCCheckForResult`), as
    there, which under `gating` adjusts its result, and under `advisory` only feeds the
    selection; the other check is not VC-checked. The back-link, recorded with it, is that of
    the extracted obligation the result's obligation is, as extracted, without its unused CSE
    definitions (`pruneUnusedCSEDefinitions`), or without its unused generated definitions
    (`pruneUnusedDefinitions`, as `obligationsOf` and the incremental back end send it). Any
    other result is returned unchanged. The VC check runs from the result's
    `liftStageWorkLeft` steps, and the result keeps the steps it leaves. -/
def VCResult.withReconstructionInputs (mode : CELMode) (cel : CELInputs) (r : VCResult) :
    VCResult :=
  letI : LiftWorkBudget := ⟨r.liftStageWorkLeft⟩
  match r.reconstruction, r.outcome with
  | .pending none, .ok o =>
    let sat := o.satisfiabilityProperty
    let val := o.validityProperty
    let isCover := r.obligation.property == .cover
    -- Only the check the gate reads matters (as in `getObligationResult`).
    if (gatedProperty r.obligation.property o).model?.isNone then r else
    let cn := cel.constructorNames.get
    let F := cel.factory.get
    let satLifted := sat.liftModel? cn
    let valLifted := val.liftModel? cn
    let satVC := runVCCheckForResult F vcCheckDefaultFuel r.obligation "vc.sat" false sat
      (if isCover then satLifted else none)
    let valVC := runVCCheckForResult F vcCheckDefaultFuel r.obligation "vc.val" true val
      (if !isCover then valLifted else none)
    let link? := (cel.linked.get.find? fun (lob, _) =>
      sameObligation lob r.obligation ||
        sameObligation (pruneUnusedDefinitions lob) r.obligation).bind
      fun (lob, link?) => link?.map (lob, ·)
    let o' := if mode == .gating then
        ({ o with satisfiabilityProperty := satVC.adjusted,
                  validityProperty := valVC.adjusted } : VCOutcome).withAxiomsDropped
      else o
    { r with
        outcome := .ok o'
        reconstruction := .pending (selectReconstructionInputs r.obligation.property sat val cn F
          r.obligation link? satLifted valLifted satVC.checked valVC.checked)
        liftStageWorkLeft := ((if isCover then satVC else valVC).workLeft).getD r.liftStageWorkLeft }
  | _, _ => r

/-- The reason `VCResults.demoteUnprovedTermination` gives for a failure it does not report
    confirmed: a recursive definition declared before it has a precondition or a termination
    not proved in the run. -/
def recTerminationDemotion : String :=
  "a recursive definition's termination is not proved in this run"

/-- `r` with the check its lift gates (`gatedProperty`) demoted from `sat` to `unknown` with its
    model, for the reason `why` (`VCResult.liftDemotion`). Any other result is unchanged. -/
def VCResult.demoteSat (r : VCResult) (why : String) : VCResult :=
  match r.outcome with
  | .ok o =>
    match gatedProperty r.obligation.property o with
    | .sat m =>
      { r with
          liftDemotion := some why
          outcome := .ok (if r.obligation.property == .cover then
              { o with satisfiabilityProperty := .unknown (some m) }
            else { o with validityProperty := .unknown (some m) }) }
    | _ => r
  | .error _ => r

/-- Whether the run whose results are `rs` proves the termination of the recursive function
    named `f`: termination checking generated `n > 0` lemmas for it (`terminationMark`), the
    obligation of each of them has a result in `rs`, and every result of an obligation marked
    as one of them passes (`VCResult.isSuccess`). A function with no marked result, such as
    one whose obligations a filter dropped or a run stopped before, is not proved terminating. -/
def VCResults.provesTermination (rs : VCResults) (f : String) : Bool :=
  let marks := rs.filterMap fun r => r.obligation.metadata.terminationObligation?.bind
    fun (g, i, n) => if g == f then some (i, n, r.isSuccess) else none
  match marks[0]? with
  | none => false
  | some (_, n, _) =>
    n > 0 && marks.all (fun (_, n', ok) => n' == n && ok) &&
      (List.range n).all fun i => marks.any (·.1 == i)

/-- The recursive functions of the program `p` whose `define-fun-rec` definition is their meaning
    in the run whose results are `rs`, by name: the members of a `recFuncBlock` without a
    precondition whose termination the run proves (`VCResults.provesTermination`), or whose body
    calls no member of its block (`Function.callsNoneOf`). A definition by a body that need not
    terminate, such as `g(x) = g(x) + 1`, is contradictory as an SMT definition, and would
    prove anything; such a function is left out, and a query reaching it is not asked again
    (`VCResult.reaskWithRecDefs`). -/
def Program.definedRecFns (p : Program) (rs : VCResults) : Std.HashSet String :=
  p.recMembersWhere fun block f =>
    f.preconditions.isEmpty && (rs.provesTermination f.name.name || f.callsNoneOf block)

/-- The names of the recursive functions of the program `p` (members of a `recFuncBlock`) that
    have a precondition or whose termination the run whose results are `rs` does not prove
    (`VCResults.provesTermination`). -/
def Program.unprovedRecFns (p : Program) (rs : VCResults) : Std.HashSet String :=
  Std.HashSet.ofList <| p.decls.flatMap fun d => match d with
    | .recFuncBlock fs _ => (fs.filter fun f =>
        !(f.preconditions.isEmpty && rs.provesTermination f.name.name)).map (·.name.name)
    | _ => []

/-- The position, among the declarations of the program `p`, of the declaration the obligation
    `ob` belongs to: for a termination check of a recursive function `f`
    (`MetaData.terminationObligation?`), the block that declares `f`; for any other check, the
    procedure whose structured body holds an `assert` or `cover` with its label and metadata,
    else the procedure whose source range contains its source range (a check a phase generates
    in the procedure, such as a loop invariant's check, a postcondition's check or a call's
    precondition check, whatever its label), else the lemma named by its label (a lemma's check,
    which no procedure's range contains). `none` when no declaration is found. -/
def Program.obligationDeclIndex? (p : Program) (ob : ProofObligation Expression) : Option Nat :=
  match ob.metadata.terminationObligation? with
  | some (f, _, _) => p.decls.findIdx? fun d => match d with
    | .recFuncBlock fs _ => fs.any (·.name.name == f)
    | _ => false
  | none =>
    let a : AssertId Expression := { label := ob.label, md := ob.metadata }
    let inRange (md : MetaData Expression) : Bool :=
      match Imperative.getFileRange ob.metadata, Imperative.getFileRange md with
      | some r, some q => r.file == q.file && q.range.start.byteIdx ≤ r.range.start.byteIdx &&
          r.range.stop.byteIdx ≤ q.range.stop.byteIdx
      | _, _ => false
    ((p.decls.findIdx? fun d => match d with
      | .proc q _ => match q.body with
        | .structured ss _ => (ObligationIds.stmtsObls ss).any (ObligationIds.sameId a)
        | _ => false
      | _ => false).orElse fun _ => p.decls.findIdx? fun d => match d with
        | .proc _ md => inRange md
        | _ => false).orElse fun _ => p.decls.findIdx? fun d => match d with
        | .lemma l _ => l.name == ob.label
        | _ => false

/-- Whether the obligation `ob` counts a member of `unproved`, a set of names of recursive
    functions of the program `p` (for a run's results `rs`, `Program.unprovedRecFns rs`: those
    that have a precondition or whose termination the run does not prove): one declared in a
    block before the declaration of `ob` (`Program.obligationDeclIndex?`), whether or not the
    solver query of `ob` includes it; for a termination check of `f`, in a block before the one
    that declares `f`; in any block when no declaration of `ob` is found. -/
def Program.hasUnprovedRecFnIn (p : Program) (unproved : Std.HashSet String)
    (ob : ProofObligation Expression) : Bool :=
  !unproved.isEmpty &&
    ((p.obligationDeclIndex? ob).elim p.decls p.decls.take).any fun d => match d with
      | .recFuncBlock fs _ => fs.any (unproved.contains ·.name.name)
      | _ => false

/-- Under `CELMode.gating`, the results `rs` of one run of the program `p`, each confirmed
    failure (the check its lift gates is `sat`) demoted to `unknown` with its model
    (`VCResult.demoteSat`, reason `recTerminationDemotion`) when a recursive function (a member
    of a `recFuncBlock`) declared in a block before the failure's declaration has a precondition
    or has a termination the run does not prove (`Program.hasUnprovedRecFnIn`): the solver reads a
    recursive definition as an equation, which only a terminating function satisfies, so without
    termination the facts of the program declared before the check may be inconsistent and a
    counterexample may satisfy none of them. Such a function counts whether or not the check's
    solver query includes it; one declared after the check's declaration does not count. A
    function with a precondition counts as unproved whatever its termination verdicts, since its
    termination obligations assume the precondition (`requires false` makes them hold). A
    termination check of `f` counts the functions of the blocks before the one that declares
    `f`. A termination lemma removed by `--procedures`, or not run under
    `--stop-on-first-error`, counts as not proved. Under any other mode, `rs` is unchanged. -/
def VCResults.demoteUnprovedTermination (mode : CELMode) (p : Program) (rs : VCResults) :
    VCResults :=
  if mode != .gating then rs else
  let unproved := p.unprovedRecFns rs
  if unproved.isEmpty then rs else
  rs.map fun r =>
    if p.hasUnprovedRecFnIn unproved r.obligation then r.demoteSat recTerminationDemotion else r

/-- Under `CELMode.advisory`, the results `rs` of one run of the program `p`, each one that
    counts a recursive function that has a precondition or whose termination the run does not
    prove (`Program.hasUnprovedRecFnIn`, the condition under which
    `VCResults.demoteUnprovedTermination` demotes under `gating`) given the reason
    `recTerminationDemotion` not to report its counterexample confirmed
    (`VCResult.liftDemotion`), its outcome unchanged: so SARIF reports no such counterexample
    `genuine`. Under any other mode, `rs` is unchanged. -/
def VCResults.flagUnprovedTermination (mode : CELMode) (p : Program) (rs : VCResults) :
    VCResults :=
  if mode != .advisory then rs else
  let unproved := p.unprovedRecFns rs
  if unproved.isEmpty then rs else
  rs.map fun r =>
    if p.hasUnprovedRecFnIn unproved r.obligation then
      { r with liftDemotion := some recTerminationDemotion }
    else r

/-- The labels of the obligations among `obligations` that `labels` asks for, as the back end
    filters them (`VerifyOptions.obligationsToVerify`): every obligation reported on a line
    (`groupByOrigin`) that `labels` names, by the line's label or by the label of one of its
    obligations. A line is reported only with all its obligations, so a line that stands for an
    invariant's entry and maintenance checks, or for a callee's inlined copies, is not reported
    from one of them. -/
def reportedLabelFilter (phases : List AbstractedPhase)
    (ids : List (String × Imperative.MetaData Expression)) (options : VerifyOptions)
    (labels : List String) (obligations : ProofObligations Expression) : List String :=
  let ix := WrittenIndex.of (ids.map fun (l, md) => ⟨l, md⟩)
  let lines := obligations.toList.zipIdx.map fun (ob, i) =>
    (ob.label, (ix.reportedCheck phases (VCResult.ofNotChecked ob options none, i)).assertId)
  let asked : Std.HashSet (Imperative.AssertId Expression) := lines.foldl (init := {})
    fun s (l, line) => if labels.contains l || labels.contains line.label then s.insert line else s
  labels ++ (lines.filterMap fun (l, line) =>
    if asked.contains line && !labels.contains l then some l else none)

/-- Under `CELMode.gating`, the raw and reported results of an obligation (`raw`, and `r`, `raw`
    as reported by `report`) once its probed check `c` has run, and the reasons a probed lift
    that confirms nothing gives (`VCResult.probedReasons`). The probed pair replaces them only
    when its lift confirms a failure. -/
def VCResult.afterProbedCheck (report : VCResult → VCResult) (raw r : VCResult)
    (c : ProbedCheck) :
    VCResult × VCResult ×
      Option (Option String × Option String × Option CexLift.UnconfirmedReason) :=
  if !raw.takesProbedCheck c then (raw, r, none) else
  let raw' := raw.withProbedCheck c
  let r' := report raw'
  if r'.liftConfirmsFail then (raw', r', none)
  else (raw, r, some r'.probedReasons)

/-- Report the warnings of a migration (`Program.blockForwardCalls`): each is a diagnostic of
    `pctx` when given, and is written to stderr with its source position, read in `fileMap`
    when given (`migrationWarningLine`), unless `pctx` is `.verbose`, which already echoes it. -/
def reportMigrationWarnings (pctx : Option PipelineContext) (fileMap : Option Lean.FileMap)
    (warnings : List Message) : BaseIO Unit := do
  for w in warnings do
    if let some pctx := pctx then
      let .file file := w.fileRange.file
      let _ ← ((Strata.Pipeline.emitMessage w.kind w.message file w.fileRange.range).run
        pctx).toBaseIO
    unless pctx.any (·.outputMode == .verbose) do
      let _ ← (IO.eprintln (migrationWarningLine fileMap w)).toBaseIO

/-- `results`, marked by `VCResult.markUnencodedFunctionAxioms` from `unmarked`, the results of
    the back end for the program `program` encoded as `oblProgram`, with each marked result in
    `again` decided where it can be. Such a result keeps its answer when Core confirms its model
    (`VCResult.modelGenuine`); otherwise, when every undefined recursive function its query reaches
    is defined by its body (`Program.definedRecFns`, a copy by the function it copies, `copyBase`),
    it is asked again with recursive definitions (`VCResult.reaskWithRecDefs`,
    `VCResult.afterRecDefs`), within the bounds `recDefsReaskMax` and `recDefsMaxUndecided`.
    - Under `stopOnFirstError` the run's termination proofs are not passed to
      `Program.definedRecFns`: which termination checks a stopped run asks depends on the back
      end's schedule. The result the run stops at, the first in the obligations' order that does
      not pass before any second query (`VCResult.stopsRun`), is not asked again: the back end
      chose the stop on it, so a second answer that passes it would leave the goals after it
      unchecked on one back end and checked on another.
    - The second query is encoded from `oblProgram` with the bodies of the recursive functions
      outside `Program.definedRecFns` removed (`Program.withoutRecBodies`), and the members of a
      block whose body calls no member of their block emitted by `define-fun`
      (`Program.withNonRecursive`).
    - The second queries are encoded as they are asked, in the results' order
      (`VCResult.recDefsEncoding`), until `recDefsReaskMax` of them are asked. A query the encoder
      refuses, such as one that reaches two mutually recursive functions, is not asked and takes
      no slot. A query the encoder is known to refuse is not encoded at all: one whose recursive
      functions with a body are all defined and that reaches a function of
      `Program.mutualDefineFunRec`, or one that reaches every defined recursive function a refused
      one reaches. So a block of mutually recursive functions costs no encoding, and a refusal for
      another reason costs one encoding of one obligation.
    - The VC checks run as parallel tasks and the second queries on `parallelWorkers` workers, a
      batch at a time; once a second query decided nothing, a batch holds at most the queries
      `recDefsMaxUndecided` still lets count. The answers are read in the results' order with
      the same stops, so the verdicts do not depend on the number of workers. -/
def VCResults.decideUndefinedRecursive (options : VerifyOptions) (program oblProgram : Program)
    (factory : @Lambda.Factory CoreLParams) (unmarked results : VCResults)
    (again : Array (Nat × List String × List String)) (counter : IO.Ref Nat)
    (tempDir : System.FilePath) (mkDischarge : MkDischargeFn) (pctx : PipelineContext) :
    BaseIO VCResults := do
  let cel := CELInputs.of options oblProgram factory
  let celF := cel.factory.get
  let cn := cel.constructorNames.get
  let checks := again.map fun (i, _) => Task.spawn fun _ =>
    (unmarked[i]?.map fun (r : VCResult) => r.modelGenuine options celF cn).getD false
  let taken := program.copyPrefixesTaken
  let defined := program.definedRecFns (if options.stopOnFirstError then #[] else unmarked)
  let isDefined (n : String) : Bool := defined.contains (copyBase taken n)
  let stopAt := if options.stopOnFirstError then unmarked.findIdx? (·.stopsRun) else none
  let mut results := results
  let mut eligible : Array (Nat × VCResult × Bool × Std.HashSet String) := #[]
  for ((i, undefinedReached, recReached), check) in again.zip checks do
    let some pre := unmarked[i]? | continue
    if check.get then
      results := results.set! i pre
      continue
    if stopAt == some i then continue
    if undefinedReached.all isDefined then
      eligible := eligible.push (i, pre, recReached.all isDefined,
        Std.HashSet.ofList (recReached.filter isDefined))
  if eligible.isEmpty then return results
  let nonRec := program.nonRecursiveMembers
  let recDefsProgram := (oblProgram.withoutRecBodies isDefined).withNonRecursive fun n =>
    nonRec.contains (copyBase taken n)
  let .ok (recE, _) := Core.buildEnv options recDefsProgram factory (registerCustomFunctions := true)
    | return results
  let smtCtx := { SMT.Context.default with
    datatypes := SMT.Datatypes.ofFactory recE.datatypes,
    useArrayTheory := options.useArrayTheory }
  let cyclic := recDefsProgram.mutualDefineFunRec
  let ask (c : PipelineContext) (pre : VCResult) (e : Core.EncodeResult) : BaseIO RecDefsAnswer :=
    pre.reaskWithRecDefs e cel.factory oblProgram options counter tempDir mkDischarge c
  let workers := max 1 options.parallelWorkers
  let mut undecided := 0
  let mut asked := 0
  let mut refusedSets : Array (Std.HashSet String) := #[]
  let mut rest := eligible.toList
  while !rest.isEmpty && undecided < recDefsMaxUndecided && asked < recDefsReaskMax do
    let mut batch : Array (Nat × VCResult × Bool × Core.EncodeResult) := #[]
    let room := if undecided == 0 then workers else recDefsMaxUndecided - undecided
    while batch.size < min room (recDefsReaskMax - asked) do
      let some ((i, pre, exact, reached), tl) := rest.head?.map (·, rest.tail) | break
      rest := tl
      if (exact && reached.fold (fun b n => b || cyclic.contains n) false) ||
          refusedSets.any (·.fold (fun ok n => ok && reached.contains n) true) then
        continue
      match pre.recDefsEncoding recE.factory smtCtx with
      | some e => batch := batch.push (i, pre, exact, e)
      | none => refusedSets := refusedSets.push reached
    if batch.isEmpty then break
    asked := asked + batch.size
    let picked := batch.toList
    let answers ← if picked.length ≤ 1 then picked.mapM fun (_, pre, _, e) => ask pctx pre e
      else do
        let ctxs ← picked.mapM fun _ => (pctx.fork : BaseIO _)
        let startNs ← IO.monoNanosNow
        let tasks ← (picked.zip ctxs).mapM fun ((_, pre, _, e), c) =>
          (IO.asTask (prio := .dedicated) (ask c pre e) : BaseIO _)
        let answers ← tasks.mapM fun t => do
          match ← IO.wait t with
          | .ok a => pure a
          | .error _ => pure .failed
        pctx.joinForks ctxs ((← IO.monoNanosNow) - startNs)
        pure answers
    for ((i, pre, exact, _), answer) in picked.zip answers do
      if undecided ≥ recDefsMaxUndecided then break
      match answer with
      | .failed => undecided := undecided + 1
      | .answered second =>
        match VCResult.afterRecDefs exact pre second with
        | some r => results := results.set! i r
        | none => if !pre.recDefsDecided second then undecided := undecided + 1
  return results

/-- Whether `program` still needs heap preparation, or is already the result of
    `Heap.Concrete.elaborateForPipeline` with the factory `moreFns`, so that
    `verifyPipeline` skips that step. The evidence is about `program` as passed in:
    under `options.splitFuncBlocks` or `options.migrateDeclOrder` the pipeline splits or
    migrates it first and still skips. -/
inductive HeapPreparation (program : Program) (moreFns : Lambda.Factory CoreLParams) where
  | needed
  | prepared (result : ∃ source, Heap.Concrete.elaborateForPipeline source moreFns = .ok program)

/-- Run the Strata Core verification pipeline on a program: transform,
type-check, partially evaluate, and discharge proof obligations via SMT, on
`solver` when given, else on the back end `solverOf` builds from the options the run
discharges with (which carry each lift's stage count, `VerifyOptions.liftStageCounts`), and
otherwise one obligation at a time. `Core.verify` chooses `solverOf`, the obligation-tree walk
under `--incremental`, and calls this.
All program-wide transformations that occur before any analyses
(including type inference) should be placed here.

When `options.keepAllFilesPrefix` is set, the program state after each pipeline
phase is written to `{prefix}.{n}.{phaseName}.core.st` (numbered from 1).

When `pipelineCtx` is provided, its `outputMode` — not `options.profile` —
drives all profiling output. Callers that want profiling should supply a context whose `outputMode`
`showsProfiling`; `options.profile` only decides the `outputMode` of the
context created internally when `pipelineCtx` is `none`.

Under `options.heapApi`, the pipeline receives the checked concrete heap. A direct
API caller that supplies the private `$__heap.MkHeap` constructor is trusted to
supply genuine elaboration output. This skips surface admission and still checks
the concrete declarations. The file boundary refuses that constructor.
Entry facts must hold of the program the pipeline runs: with entry facts, pass
`Heap.Concrete.elaborateForPipeline` output with `.prepared` evidence, as `Core.verify` does.
Under `.needed` the program is prepared again, and the call is refused when that changes its
declarations, so raw `Heap.Concrete.elaborate` output of a heap client, which is not type
checked, is refused.

Under `options.splitFuncBlocks` (`--split-func-blocks`) the recursive function blocks of the
program are first split (`Program.splitFuncBlocks`), which is refused if that changes the program
and `entryFacts` are given about it. Under `options.migrateDeclOrder` the program is then
migrated (`Program.blockForwardCalls`). Each warning of the migration is a diagnostic of the pipeline context, and is written to stderr
at every verbosity with its source position, read in `fileMap` when given
(`reportMigrationWarnings`). -/
def verifyPipeline (program : Program)
    (tempDir : System.FilePath)
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default)
    (externalPhases : List AbstractedPhase := [])
    (entryFacts : ProgramFactSet := ProgramFactSet.empty)
    (pipeline : Option (ValidatedPipeline entryFacts) := none)
    (entryFactsHold : entryFacts.holds program :=
      by exact _root_.Core.ProgramFactSet.empty_holds _)
    (solver : Option CoreSMTSolver := none)
    (mkDischarge : MkDischargeFn := mkDischargeFn)
    (pipelineCtx : Option PipelineContext := none)
    (solverOf : Option (VerifyOptions → CoreSMTSolver) := none)
    (fileMap : Option Lean.FileMap := none)
    (heapPreparation : HeapPreparation program moreFns := .needed)
    : EIO Message VCResults := do
  let pctx ← match pipelineCtx with
    | some ctx => pure ctx
    | none =>
      let mode := if options.profile then Strata.Pipeline.OutputMode.profile else .quiet
      (PipelineContext.create (outputMode := mode) : BaseIO _)
  let program ← if options.splitFuncBlocks then do
    let split := program.splitFuncBlocksIf options
    if !(Strata.Pipeline.factsOf entryFacts).isEmpty && split.decls != program.decls then
      throw (Message.fromString
        "Split the function blocks (--split-func-blocks) before supplying pipeline entry facts \
         about the program.")
    pure split
    else pure program
  let program ← if options.migrateDeclOrder then do
    let (migrated, warnings) := program.blockForwardCalls
    reportMigrationWarnings (some pctx) fileMap warnings
    if !(Strata.Pipeline.factsOf entryFacts).isEmpty && migrated.decls != program.decls then
      throw (Message.fromString
        "Migrate the program (--migrate-decl-order) before supplying pipeline entry facts about it.")
    pure migrated
    else pure program
  -- Direct callers may supply the same surface program a frontend would elaborate.
  -- A pipeline assuming facts about its input must already hold them on the concrete AST.
  let program ← match options.heapApi, heapPreparation with
  | true, .needed => do
    let concrete ← EIO.ofExcept (Heap.Concrete.elaborateForPipeline program moreFns)
    if !(Strata.Pipeline.factsOf entryFacts).isEmpty && concrete.decls != program.decls then
      throw (Message.fromString
        "Pass `Heap.Concrete.elaborateForPipeline` output with `.prepared` evidence when \
          supplying pipeline entry facts about a heap program.")
    pure concrete
  | _, _ => pure program
  -- `entryFactsHold` is the caller's proof that `entryFacts` holds of `program`.
  -- It carries the soundness obligation for an assumed-facts pipeline and has no
  -- runtime role, so it is not referenced below.
  let _ := entryFactsHold
  -- `spec separation(h)` contracts are proved in Lean. The solver does not decide them, and a
  -- caller would assume one unchecked, so a program that has one is refused. The default phase
  -- list filters the program by `proceduresToVerify` (`procedureFilterPhases`), so then the
  -- check is narrowed to the procedures it keeps. A pipeline the caller gives may filter by
  -- another list, which its phases do not expose, or not at all, so then the whole program is
  -- checked: this can refuse a targeted run that the pipeline's own filter would make safe.
  if let some proc := separationSpecProc? program
      (if pipeline.isSome then none else options.proceduresToVerify) then
    throw (Message.fromString (separationUnsupported proc))
  -- A run that lifts counterexamples (`VerifyOptions.liftsCounterexamples`) tags the program's
  -- statements (`Program.tagStatements`), so that a point check and the contract guard find
  -- exactly the statement they name.
  let program := if options.liftsCounterexamples then program.tagStatements else program
  let profile := pctx.outputMode.showsProfiling

  -- Only monomorphization marks a function as a copy (`FuncAttr.monoCopyOf`), and only Core's
  -- factory marks a function as an SMT-LIB array operation (`FuncAttr.smtArrayOp`), so these
  -- marks on a function the caller supplies are dropped, as `Env.addFactoryFunc` drops them
  -- from a program's.
  let moreFns := Lambda.FactoryG.ofArray (moreFns.toArray.map fun f =>
    { f with attr := Strata.DL.Util.FuncAttr.withoutFactoryMarks f.attr })
  let factory ← EIO.ofExcept (Core.Factory.addFactory moreFns)
  -- The transforms that run, the phases that adjust solver results and the
  -- back-links that reconstruct counterexamples all come from the validated
  -- pipeline, so they cannot drift apart. A pipeline's type carries only that its
  -- phases compose, not what they deliver, so what the back end needs is checked
  -- here for every pipeline, however it was built.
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
    -- A wired passive VC phase avoids the names of the functions given outside the program,
    -- as the phase's transform does (`Transform.getFactory`), whatever factory it was wired
    -- under (`Core.passiveVCWired` wires it under the default one). Every passive VC phase
    -- with the phase's cross carrier is re-wired, so a statement link a caller put on such a
    -- phase (`noLiftCexLink`, say) is replaced; to lift nothing, use the bare phase.
    else if p.phase.name == (passiveVCPipelinePhase .usp []).phase.name && p.buildCrossLink.isSome
    then passiveVCCexLink p ((wpReserved moreFns).map (·.name))
    else p
  if let some msg := options.celGatingIssue? (some pipelinePhases) then
    throw (Message.fromString s!"❌ {msg}")
  -- The lift does not map a counterexample through a front end's model of unseen code, so the
  -- external-call check is an external phase under `gating`, the innermost phase otherwise.
  let gatingExternalPhases := externalPhases ++ [externalCallsAbstractedPhase]
  let initFactory := factory
  -- The run records the back-link carriers only when it lifts counterexamples
  -- (`VerifyOptions.liftsCounterexamples`): a carrier holds its phase's input, which the phase
  -- then cannot update in place, so a run that never lifts records none.
  -- The phases up to type checking run without carriers, so the lift's chain ends at the
  -- program type checking returns (`tcProgram`), on which a counterexample is confirmed.
  -- A run that lifts also records the programs a lemma counterexample is checked against
  -- (`LemmaRecord`), from the program type checking returns up to the phase that states the
  -- lemmas' obligations: the declaration phase, or, in a pipeline without it, symbolic
  -- execution or symbolic evaluation.
  let declPhase := (declObligationsPipelinePhase options moreFns).phase.name
  let symExecPhase := (symExecPipelinePhase options moreFns).phase.name
  let symbolicEvalPhase := (symbolicEvalPipelinePhase options moreFns).phase.name
  -- The first phase that states obligations: the checks no execution reaches in its input
  -- (`deadCheckKeys`) are those bug-finding mode reports no line for, whatever VC generator
  -- states them, generated checks included (an invariant's maintenance at the end of a loop body
  -- that always exits).
  let passiveVCPhase := (passiveVCPipelinePhase .uwp []).phase.name
  let vcPhase? := (pipelinePhases.find? fun p =>
    [declPhase, symExecPhase, symbolicEvalPhase, passiveVCPhase].contains p.phase.name).map
      (·.phase.name)
  let declPhase := if pipelinePhases.any (·.phase.name == declPhase) then declPhase
    else if pipelinePhases.any (·.phase.name == symExecPhase) then symExecPhase
    else (symbolicEvalPipelinePhase options moreFns).phase.name
  let (tcPhases, linkedPhases) := splitAfterTypeCheck pipelinePhases
  let linkedCount := linkedPhases.length
  let (oblProgram, factory, pipelineStats, firstLinks, inputs, tcProgram, dropped,
      unchangedSteps, heapLayoutApplied, lemmaRecord, deadChecksAt) ←
      pctx.withPhase "programTransformations" do
    let (tcProg, tcState, _, tcInputs, tcDropped, _) ←
      runTransformsRecording false program tcPhases
        (initState := { Transform.CoreTransformState.emp with factory := initFactory })
        (pipelineCtx := some pctx)
        (keepAllFilesPrefix := options.keepAllFilesPrefix)
    -- The record starts at the program type checking returns, so a lemma of the source is
    -- checked as type checking annotates it; a phase list linked whole is recorded from its
    -- first phase's output.
    let lemmaRecord : Option LemmaRecord := if options.liftsCounterexamples then
        some (if tcPhases.isEmpty then { phase := declPhase }
          else ({ phase := declPhase } : LemmaRecord).afterPhase tcProg)
      else none
    let (prog, state, links, inputs, dropped, lemmaRecord) ←
      runTransformsRecording options.liftsCounterexamples tcProg linkedPhases
        (initState := { tcState with
          deadAt := vcPhase?.map fun name => (name, deadCheckKeys) })
        (pipelineCtx := some pctx)
        (keepAllFilesPrefix := options.keepAllFilesPrefix) (firstStep := tcPhases.length)
        (lemmaRecord := lemmaRecord)
        (recordUnchanged := options.heapApi)
    -- An input recorded by the second run is the one its phase was given unless a phase of
    -- the first may have left abstractions unmarked (`runTransformsRecording`).
    let inputs := if tcPhases.any (·.phase.leavesUnmarkedAbstractions) then []
      else inputs.map fun (i, q) => (i + tcPhases.length, q)
    -- The warnings the phases report, such as a pass's prefix conflicting with the program's
    -- names (`Transform.withClaimedPrefixes`), unless the caller asked for quiet output.
    if options.verbose >= .normal then
      for w in state.warnings do
        IO.toEIO (fun e => Message.fromFormat f!"{e}") (IO.eprintln s!"[warning] {w.message}")
    pure (prog, state.factory, state.statistics, links, tcInputs ++ inputs, tcProg,
      tcDropped ++ dropped, state.unchangedSteps.map (· + tcPhases.length),
      state.heapLayoutApplied, lemmaRecord, state.deadChecksAt)
  -- The trigger groups the SMT encoder drops from the program as type checking returns it, once
  -- per run, with the location of each group's quantifier. The groups dropped from what later
  -- phases produce are reported per obligation at `--verbose debug`.
  if options.verbose >= .normal then
    for (md, problem) in tcProgram.droppedTriggerGroups do
      let fileRange : Strata.FileRange := match md.uri with
        | some uri => ⟨uri, md.range⟩
        | none => { (default : Strata.FileRange) with range := md.range }
      let msg : Message := { fileRange,
                             message := s!"dropped a trigger group: {problem.format}",
                             kind := .warning }
      IO.toEIO (fun e => Message.fromFormat f!"{e}") (IO.eprintln s!"[warning] {msg.format fileMap}")
  -- A phase that validates models against its input gets the input it was given.
  -- A layout that introduced no storage has no new abstraction to validate
  -- (`validateOnlyOnChange`); other validators may enforce a caller's model policy or
  -- inspect markers already present on entry.
  let phases := (pipelinePhases.zipIdx.filter fun (p, i) =>
    !(p.validateOnlyOnChange && unchangedSteps.contains i)).map fun (p, i) =>
    match inputs.lookup i with
    | some input => p.phase.onInput input
    | none => p.phase
  let allStats := pipelineStats
  let axiomNames := program.decls.filterMap fun decl =>
    match decl with | .ax a _ => some a.name | _ => none
  let axiomCache? ← pctx.withPhasePure "buildAxiomCache" fun _ =>
    axiomCacheFor options.removeIrrelevantAxioms program
  let counter ← IO.toEIO (fun e => Message.fromFormat f!"{e}") (IO.mkRef 0)
  -- Replay evaluates datatype constructors, selectors and testers, which the pipeline's factory
  -- does not hold, and the program's own functions: the lift's factory is the VC check's
  -- (`CELInputs.factory`). The lift reads its factory only for a result with a gated model
  -- (`liftCounterexample_factory_irrelevant`), so it is built on first use. Its map and
  -- sequence operations also compute on literals holding datatype values (`extendDataLits`).
  let cel := CELInputs.of options oblProgram factory
  -- The carriers of the run with their links built under the share of a lift that replays at
  -- `k` linked phases, computed once for each `k` some lift needs.
  let budget := options.liftWorkBudget
  let carriersAt (k : Nat) : List (RuntimeBackLink × CFGCarriers) :=
    firstLinks.map (@PhaseRecord.carriers (liftShare budget k))
  let carrierSets := (List.range (linkedCount + 1)).toArray.map fun k =>
    Thunk.mk fun _ => carriersAt k
  let carriers (k : Nat) := match carrierSets[k]? with
    | some c => c.get
    | none => carriersAt k
  -- The number of linked phases the lift of each obligation replays at (`obligationStageCount`),
  -- which reads no share and no model, so it is known before the back end runs: the VC check of
  -- a model starts from the lift's own share (`VerifyOptions.vcCheckWork`). The obligations are
  -- grouped by label on first use, by a result with a model, and each label's count is computed
  -- when a result of that label first asks for it.
  let replays := firstLinks.map (·.replaysAt)
  let stageCounts : Thunk (Std.HashMap String (Thunk Nat)) := Thunk.mk fun _ =>
    let byLabel := cel.linked.get.foldl (init := ({} : Std.HashMap String (List _)))
      fun groups entry => groups.alter entry.1.label fun g? => some (entry :: g?.getD [])
    byLabel.map fun _ group => Thunk.mk fun _ =>
      group.foldl (init := 0) fun k (obligation, link?) =>
        max k ((link?.map (obligationStageCount replays (carriers 0) obligation)).getD 0)
  let options := { options with liftStageCounts := some stageCounts }
  let VCss ← pctx.withPhase "vcDischarge" do
    if options.checkOnly then
      pure []
    else
      -- Symbolic evaluation lists the obligations it builds (`toCoreProofObligationProgram`);
      -- the obligations of any other VC generator are listed here, at `debug` verbosity, with
      -- the definitions each reads, when the default back end discharges them. Symbolic
      -- execution lists them at `normal` verbosity, as symbolic evaluation does.
      let listAt : VerboseMode := if options.vcgen matches .symexec _ then .normal else .debug
      if options.verbose >= listAt && solver.isNone && solverOf.isNone &&
          !(externalPhases ++ phases).any (·.name == "symbolicEval") then
        if let .ok obligations := obligationsOf oblProgram factory then
          dbg_trace f!"{Std.Format.line}VCs:"
          dbg_trace f!"{formatProofObligationsWithReads obligations}"
          pure ()
      -- A back end decides obligations and knows nothing of the phases that produced them.
      -- Under `CELMode.off` and `CELMode.advisory` its models are validated here, walking back
      -- through every phase, external and Core, so a `sat` a phase cannot vouch for reports as
      -- `unknown`; under `gating` by none here (the phases' validation is applied after the
      -- lift, below: `VCResult.applyGatingPhases`).
      let validating := options.celMode != .gating
      -- `obligationsToVerify` names lines as they are reported: an obligation is discharged when
      -- the filter lists its own label or the label of the line it is reported on.
      let options := match options.obligationsToVerify with
        | none => options
        | some labels =>
          { options with obligationsToVerify := some (reportedLabelFilter
              (externalPhases ++ phases) (writtenCheckIds program) options labels
              ((obligationsOf oblProgram factory).toOption.getD #[])) }
      -- The default back end's environment, obligations and VC-check inputs, for the model
      -- search (`FirstPass`).
      let firstPass ← IO.mkRef (none : Option FirstPass)
      let coreSMTSolver := match solver, solverOf with
        | some s, _ => s
        | none, some build => build options
        | none, none => mkDefaultCoreSMTSolver options counter tempDir
            axiomCache? axiomNames (axiomProgram := program) (mkDischarge := mkDischarge)
            (firstPass? := if options.modelSearch == ModelSearchMode.off then none else some firstPass) pctx
      let (results, stats) ← coreSMTSolver factory oblProgram
      let fp? ← firstPass.get
      let results ← modelSearchPass options counter tempDir mkDischarge factory oblProgram results
        fp? pctx
      -- The incremental back end hands over no `FirstPass`; the obligations its walk did not ask
      -- are then asked as the default back end asks them. Another back end's results need not
      -- follow the program's obligations, so they are left as they are.
      let fp? := fp?.orElse fun _ =>
        if options.stopOnFirstError && options.modelSearch != ModelSearchMode.off &&
            options.usesIncrementalBackend &&
            results.any (·.isNotChecked) then
          (FirstPass.of options oblProgram factory).toOption
        else none
      let (results, stats) ← match fp? with
        | some fp =>
          resumeAfterSearch options counter tempDir axiomCache? axiomNames program mkDischarge
            factory oblProgram fp results stats pctx
        | none => pure (results, stats)
      let results := VCResult.restateNotChecked options results
      -- A query that leaves out own axioms of a function of the program that could change its
      -- answer, or that reaches a recursive function encoded without its definition, refutes
      -- only itself, as a query with pruned axioms does; it is marked before the models are
      -- validated and lifted, so that the lift reads the mark, and then
      -- decided where it can be (`VCResults.decideUndefinedRecursive`).
      let unmarked := results
      let (results, again) := VCResult.markUnencodedFunctionAxioms program oblProgram
        options.recursiveFnsAsDefineFunRec results
      let results ← if again.isEmpty then pure results else
        VCResults.decideUndefinedRecursive options program oblProgram factory unmarked results again
          counter tempDir mkDischarge pctx
      pure [(if validating then
          results.map fun r =>
            { r.validateModels (externalPhases ++ phases ++ [externalCallsAbstractedPhase]) with
              externalRejects := r.externallyRejected gatingExternalPhases }
        else results, stats)]
  let allStats := VCss.foldl (fun acc (_, s) => acc.merge s) allStats
  if profile then
    let _ ← (IO.println allStats.format |>.toBaseIO)
  -- An assertion a phase removed has no result of its own: it is reported from the phase's
  -- entry (`AbstractedPhase.dropped`, `droppedResult`).
  -- A result the verifier makes for a check is read in the run's mode and level, as the back
  -- end's are.
  let ofRun (r : VCResult) : VCResult :=
    { r with verbose := options.verbose, checkLevel := options.checkLevel,
             checkMode := options.checkMode }
  -- A check after a statement that never ends normally is reached by no execution
  -- (`afterExitCheckIds`). Bug-finding mode reports no line for it, in every VC generator: it
  -- flags no bug, and no run reaches it. Deductive mode reports it as passing (below).
  let unreached := afterExitCheckIds program
  let reportsDead := options.checkMode.isDeductive
  let results : VCResults :=
    (VCss.map (·.fst)).toArray.flatten ++ (dropped.map (ofRun ∘ droppedResult)).toArray
  -- Symbolic evaluation gives a check after an `exit` a result on a path assuming `false` with
  -- `Statement.deadAfterExitMark`, generated checks (an invariant's maintenance at the end of a
  -- body that always exits) included; those are the results bug-finding mode drops.
  -- A back end that is given such a check (one written once, after a statement that never ends
  -- normally) answers on a path no execution takes; that result is dropped too. A result is
  -- matched to a dead check by the key a check and its results share (`symExecCheckKey`: without
  -- the entries that name model keys and the message-only fields), so a result is dropped by its
  -- id only when every check of the program with that key is reached by no execution: a check
  -- that some execution may reach keeps its results, however many dead copies share its key.
  -- Whether every check of the program with `a`'s id under `key` (`symExecCheckKey`, or the id as
  -- a result's id has it, `idWithoutVarsAt`) is reached by no execution.
  let allDead (key : Imperative.AssertId Expression → Imperative.AssertId Expression)
      (counts : Std.HashMap (Imperative.AssertId Expression) Nat) :=
    let deadCounts := countChecksBy key (unreached.map (·.1))
    fun a => 0 < deadCounts.getD (key a) 0 && counts.getD (key a) 0 ≤ deadCounts.getD (key a) 0
  let deadByCheck :=
    allDead symExecCheckKey (countChecksBy symExecCheckKey (programCheckIds program))
  let deadExactly :=
    allDead idWithoutVarsAt (countChecksBy idWithoutVarsAt (programCheckIds program))
  let deadAsWritten :=
    allDead (·.eraseMessageOnly) (countChecksBy (·.eraseMessageOnly) (programCheckIds program))
  -- The check of the input of the first phase that states obligations that `r` is for, when no
  -- execution reaches it there (`deadChecksAt`, `deadCheckKeys`): `r`'s id traced back through
  -- that phase and the ones after it. A check a phase before it generated (an invariant's
  -- maintenance at the end of a loop body that always exits) is in that input, and a guard an earlier phase folds to a
  -- literal (`1 < 2`) is read there as the literal (`Statement.alwaysExitsTo`).
  let deadAtVCInput : VCResult → Option (Imperative.AssertId Expression) :=
    match deadChecksAt with
    | none => fun _ => none
    | some (k, keys, _) =>
      let keys : Std.HashSet (Imperative.AssertId Expression) := .ofList keys
      let after := (pipelinePhases.drop k).map (·.phase)
      fun r => match originalAssert after r.assertId with
        | .ok b => if keys.contains (symExecCheckKey b) then some b else none
        | .error _ => none
  let deadAtVC (r : VCResult) : Bool := (deadAtVCInput r).isSome
  -- The keys (`symExecCheckKey`) of the checks of the input program that a check of the input of
  -- the first phase that states obligations comes from: its id traced back through the phases
  -- before that one, with each id on the way (`tracedIds`), so a front end's inlined copy that
  -- Core's inlining maps to its callee's check is among them.
  let toInput : Imperative.AssertId Expression → List (Imperative.AssertId Expression) :=
    match deadChecksAt with
    | none => fun _ => []
    | some (k, _) =>
      let before := (pipelinePhases.take k).map (·.phase)
      fun a => match originalAssert before a with
        | .ok _ => (tracedIds before a).map symExecCheckKey
        | .error _ => []
  let results := if reportsDead then results
    else results.filter fun r =>
      -- A result's id is traced back through the Core phases' origin maps, which undo what a
      -- phase adds to a check's metadata (the passive VC phase's counterexample entries), and
      -- matched by `symExecCheckKey`, which also drops the message-only fields (symbolic
      -- execution's `MetaData.onlyCheck`). The front end's phases are not traced through:
      -- `program` is their output, so its dead checks are named as they ran (an inlined copy, not its callee's
      -- live check).
      let traced := match originalAssert phases r.assertId with
        | .ok b => b
        | .error _ => r.assertId
      -- The dead-after-exit assumption is recognized by its mark and its expression, `false`
      -- (`Statement.isDeadAfterExitAssumption`), never by its label: an assumption a program
      -- writes does not carry the mark, and a path assuming `false` is taken by no execution.
      -- Symbolic execution states a check that no path reaches under an assumption of `false`
      -- carrying a mark no program writes (`SymExec.isUnreachedAssumption`). Such a result is
      -- dropped when every check with its id, as a result's id has it (`idWithoutVarsAt`, which
      -- keeps the message-only fields), is reached by no execution, even when a reachable check
      -- shares its id up to message-only fields: that id tells the two apart. A check after an
      -- `assume false` a program writes is reached by no path too, but it is not dead code, so a
      -- result whose id it shares keeps its line.
      -- A result's id drops the entries that name model keys, so it cannot tell a dead check from a
      -- reachable one that differs from it only by such an entry. The result is then also traced
      -- with its obligation's own metadata, which keeps them, and matched with the checks as
      -- written up to message-only fields. Only a result already on a path no execution takes
      -- (`unreachedPath`) is a candidate; the keys only decide which written check it belongs to,
      -- so a key collision never drops a result of a check that some execution may reach.
      let tracedWritten :=
        let a : Imperative.AssertId Expression := ⟨r.obligation.label, r.obligation.metadata⟩
        match originalAssert phases a with
        | .ok b => b
        | .error _ => a
      let unreachedPath := r.obligation.assumptions.any (·.any SymExec.isUnreachedAssumption)
      !deadByCheck traced &&
        !(unreachedPath && (deadExactly traced || deadAsWritten tracedWritten)) &&
        !r.obligation.assumptions.any (·.any Statement.isDeadAfterExitAssumption) &&
        !deadAtVC r
  -- The keys (`symExecCheckKey`) of the checks of the input program that a check some execution
  -- may reach in the input of the first phase that states obligations comes from (`toInput`).
  let liveAtVCChecks : Std.HashSet (Imperative.AssertId Expression) := match deadChecksAt with
    | none => {}
    | some (_, _, live) => .ofList (live.flatMap toInput)
  -- The keys (`symExecCheckKey`) of the checks of the input program whose results `deadAtVC`
  -- dropped and no copy of which some execution may reach in the input of the first phase that
  -- states obligations: like a check after an `exit` of the input program, they are not gaps of
  -- the back end. A copy that execution may reach (an inlined call's assertion at a call no `exit`
  -- skips) keeps the check a gap when it has no result.
  let deadAtVCChecks : Std.HashSet (Imperative.AssertId Expression) := if reportsDead then {}
    else .ofList <| (VCss.flatMap (·.fst.toList)).flatMap fun r =>
      (((deadAtVCInput r).map toInput).getD []).filter (!liveAtVCChecks.contains ·)
  -- The keys (`symExecCheckKey`) of the checks of the input program that the first phase that
  -- states obligations finds reached by no execution (`deadChecksAt`), whether or not a result
  -- came back for them, without those a copy that some execution may reach shares
  -- (`liveAtVCChecks`).
  let deadCopyKeys : Std.HashSet (Imperative.AssertId Expression) := match deadChecksAt with
    | none => {}
    | some (_, keys, _) => .ofList ((keys.flatMap toInput).filter (!liveAtVCChecks.contains ·))
  -- Every check of the input program gets a result, so `coversOrigins` holds of what is
  -- reported. This is skipped where some checks are expected to have none: `checkOnly` and
  -- filtered obligations or procedures. A run stopped at its first error reports the checks it
  -- did not ask as not checked, so it is covered too.
  let results ←
    if !options.checkOnly && options.obligationsToVerify.isNone &&
        !filtersProcedures (externalPhases ++ phases) then
      -- A check a front end's phase copied from another (an inlined copy) is reported on the
      -- line of the check it comes from, so it asks no line of its own.
      let isWritten (a : Imperative.AssertId Expression) : Bool :=
        match originalAssert externalPhases a with
        | .ok b => b == a
        | .error _ => true
      let ids := (reportedCheckIds program).filter isWritten
      let missing := VCResults.missingChecks (externalPhases ++ phases) ids results
      -- Every check of `program`, a front end's copy included, asks a result of its own, traced
      -- back through the Core phases and matched by the key a check and its results share
      -- (`symExecCheckKey`). A check that some execution reaches and no result answers adds a
      -- not-checked result to its line, which `reportedCheck` files on the line of the check it
      -- comes from, so a pass of another copy, or of an unreachable copy after an `exit`, never
      -- stands for it (`VCResult.merge`). That covers a check written more than once, which
      -- `missingChecks` does not list. A key is unreachable only when every check of `program`
      -- with it is after a statement that never ends normally.
      -- A result answers the first check of `program` on its way back through the Core phases
      -- (`tracedIds`, read from the result's end): a front end's copy, when Core's inlining maps
      -- the copy on to its callee's check, whatever a later phase adds to the copy's metadata,
      -- and never that callee's check, which asks a result of its own. A copy a Core phase makes
      -- is no check of `program`, so its result answers the check it comes from.
      let checks := reportedCheckIds program
      let checkKeys : Std.HashSet (Imperative.AssertId Expression) :=
        .ofList (checks.map symExecCheckKey)
      let answered : Std.HashSet (Imperative.AssertId Expression) :=
        results.foldl (init := {}) fun s r =>
          let onWay := (tracedIds phases r.assertId).reverse.map symExecCheckKey
          s.insert ((onWay.find? checkKeys.contains).getD (symExecCheckKey r.assertId))
      let checkCounts := countChecksBy symExecCheckKey checks
      let unreachedCounts := countChecksBy symExecCheckKey (unreached.map (·.1))
      -- A check no execution reaches gets no result under `--vcgen wp`; it is not a gap of the
      -- back end.
      let missingGaps := missing.filter fun a =>
        !unreached.any (·.1 == a) && !deadAtVCChecks.contains (symExecCheckKey a)
      let listed : Std.HashSet (Imperative.AssertId Expression) :=
        .ofList (missingGaps.map symExecCheckKey)
      -- A front end's copy that no execution reaches where obligations are stated
      -- (`deadCopyKeys`) is no gap, whether or not it got a result, in either check mode.
      let unanswered := firstPerKey symExecCheckKey (checks.filter fun c =>
        let k := symExecCheckKey c
        !answered.contains k && !listed.contains k &&
          unreachedCounts.getD k 0 < checkCounts.getD k 0 && !deadAtVCChecks.contains k &&
          !(deadCopyKeys.contains k && !isWritten c))
      -- A written check every copy of which no execution reaches, and that `missingChecks` does
      -- not list (one written more than once), gets the result of a check no execution reaches, as a
      -- listed one does, so it keeps a line in deductive mode.
      let listedAll : Std.HashSet (Imperative.AssertId Expression) :=
        .ofList (missing.map symExecCheckKey)
      let unansweredDead := firstPerKey symExecCheckKey (ids.filter fun c =>
        let k := symExecCheckKey c
        !answered.contains k && !listedAll.contains k &&
          checkCounts.getD k 0 ≤ unreachedCounts.getD k 0 && !deadAtVCChecks.contains k)
      let gaps := missingGaps ++ unanswered
      -- A front end's copy is named with the check it comes from.
      let gapName (a : Imperative.AssertId Expression) : String :=
        match originalAssert externalPhases a with
        | .ok b => if b != a then s!"{a.label} (a copy of {b.label})" else a.label
        | .error _ => a.label
      -- Under `strictCoverage`, a check with no result that some execution reaches fails the run.
      if options.strictCoverage && !gaps.isEmpty then
        throw (Message.fromFormat f!"❌ The verification back end did not return a result for \
          each check of the program: \
          {"; ".intercalate ((gaps.take 5).map (s!"no result for {gapName ·}"))}")
      -- Otherwise each such check gets a result after the back end's, which keep their own: a
      -- check no execution reaches reads as symbolic evaluation reports a dead branch, and any
      -- other is not checked (`VCResult.ofNoResult`), so no written check reads as a pass without
      -- a result.
      let covers := programCoverIds program
      let stoppedAt := results.toList.find? (·.stopsRun) |>.map (·.obligation.label)
      -- The result of a check no execution reaches, in deductive mode only, and of a check the
      -- back end gave none.
      let unreachedResult? (c : Imperative.AssertId Expression) (property : Imperative.PropertyType) :
          Option VCResult :=
        if !reportsDead then none else
        let (satisfiabilityCheck, validityCheck) := checksFor property c.md options
        some (ofRun (unreachableResultFor c property satisfiabilityCheck validityCheck))
      let noResult (c : Imperative.AssertId Expression) : VCResult :=
        VCResult.ofNoResult c (if covers.contains c then .cover else .assert) options stoppedAt
      pure (results ++ (missing.filterMap fun a =>
        if deadAtVCChecks.contains (symExecCheckKey a) then none else
        match unreached.find? (·.1 == a) with
        | some (_, property) => unreachedResult? a property
        | none => some (noResult a)).toArray ++
        -- A check of `unansweredDead` has every check with its key in `unreached`, so the lookup
        -- by key finds one; a check it would not find gets a not-checked result, never no line.
        (unansweredDead.filterMap fun c =>
          match unreached.find? (symExecCheckKey ·.1 == symExecCheckKey c) with
          | some (_, property) => unreachedResult? c property
          | none => some (noResult c)).toArray ++
        (unanswered.map noResult).toArray)
    else pure results
  -- `π` resolves callees for `.call` replay from the type-checked program, the one the lift's
  -- chain ends at, whose procedures survive `callElim` and whose bodies are annotated.
  let π : String → Option Procedure := tcProgram.findProcByString?
  -- The contract guard (`VCResult.contractDemotion?`) runs only for a program with a bodied
  -- procedure that has a contract.
  let hasContracts := program.decls.any fun d => match d with
    | .proc q _ => (q.body matches .structured _ false || q.body matches .cfg _ _) &&
        !(q.spec.preconditions.isEmpty && q.spec.postconditions.isEmpty)
    | _ => false
  -- The labels of the source program's axioms and `distinct` facts, under which the obligations
  -- assume those declared before their declaration, and which the replay does not read
  -- (`liftConfirmsOf`).
  let sourceFacts := program.factLabels
  -- A lemma counterexample is confirmed only against the lemma as first declared
  -- (`VCResult.liftDemotion?`), from the programs the run recorded (`lemmaRecord`): the
  -- versions it is compared with are computed on first use, and the lemma as declared is
  -- evaluated only when the pipeline rewrote it.
  let lemmas : LemmaCheck :=
    { versions := Thunk.mk fun _ =>
        (lemmaRecord.bind LemmaRecord.versions?).map fun (first, declInput, declaring) =>
          (first, declInput,
            declaring.map fun p => Thunk.mk fun _ => declaredLemmasOf options moreFns initFactory p) }
  -- The factory a result is lifted with.
  let liftFactoryOf (r : VCResult) : @Lambda.Factory CoreLParams :=
    if r.hasGatedModel then
      extendDataLits (r.anonFactory
        (extendModelDivZero r.probeTable (extendProbes r.probeTable cel.factory.get)))
    else factory
  -- `liftFactoryOf`'s factory without Lean's value at an integer zero divisor, so that every
  -- value its replay reads at one is the model's, a probed application's: the lift below replays
  -- with it to tell whether a stop at an assumption comes only from Lean's value.
  let modelOnlyDivZeroFactoryOf (r : VCResult) : @Lambda.Factory CoreLParams :=
    if r.hasGatedModel then
      extendDataLits (r.anonFactory
        (extendModelDivZero r.probeTable
          (extendProbes r.probeTable cel.modelOnlyDivZeroFactory.get)))
    else factory
  -- The steps the VC check of a model of `r`'s obligation starts from.
  let vcShare (r : VCResult) := (options.vcCheckWork r.obligation.label).steps
  -- A lift that replays at `k` linked phases (`VCResult.liftStageCount`) runs each stage with
  -- `liftShare budget k`: the links with that share, and its own runs continue from that share
  -- less the steps the VC check of the model spent from its own start.
  let liftAt (factoryOf : VCResult → @Lambda.Factory CoreLParams) (r : VCResult) : VCResult :=
    let k := r.liftStageCount replays (carriers 0)
    { r with
        liftStageWorkLeft := if !r.hasGatedModel then r.liftStageWorkLeft
          else (liftShare budget k).steps - (vcShare r - r.liftStageWorkLeft)
        liftStageShare := if r.hasGatedModel then some (liftShare budget k).steps else none }
      |>.liftWithCarriers (factoryOf r) π (carriers k) oblProgram sourceFacts lemmas
        hasContracts
  -- Whether the replay of a result may divide an integer by zero (`mayDivideIntByZero`): any
  -- expression of its procedure or of one it reaches by calls, in the source program or the
  -- obligation program. The source counts because the replay runs back through the phases to it,
  -- and a phase such as call elimination drops a body the replay still runs. A procedure found in
  -- neither counts the whole program, axioms aside, which the replay does not read. A program
  -- that cannot divide by zero anywhere answers without a walk of the procedures reached.
  let procExprs (d : Decl) : List Expression.Expr :=
    Statements.allExprs d.statements ++ match d with
      | .ax .. | .distinct .. | .lemma .. => []
      | _ => d.ownExprs
  let decls := program.decls ++ oblProgram.decls
  let programMayDivide : Thunk Bool := Thunk.mk fun _ =>
    mayDivideIntByZero cel.factory.get (decls.flatMap procExprs)
  let procsByName : Thunk (Std.HashMap String (List Decl)) := Thunk.mk fun _ =>
    decls.foldr (init := {}) fun d m => match d with
      | .proc q _ => m.alter q.header.name.name fun ds => some (d :: ds.getD [])
      | _ => m
  -- The procedures holding a check of each label (`Decl.checkLabels`). The link's procedure need
  -- not hold the check: under `--vcgen symbolic` it is the merged obligation procedure, named
  -- after the program's first procedure. So the walk starts from the link's procedure and from
  -- every procedure holding the obligation's label, and a label a transform made or no procedure
  -- holds counts the whole program.
  let labelHolders : Thunk (Std.HashMap String (List String)) := Thunk.mk fun _ =>
    decls.foldl (init := {}) fun m d => match d with
      | .proc q _ => d.checkLabels.foldl (init := m) fun m l =>
          m.alter l fun ns => some (q.header.name.name :: ns.getD [])
      | _ => m
  let replayMayDivideByZero (r : VCResult) : Bool :=
    programMayDivide.get && match r.reconstruction with
    | .pending (some (_, _, link, _)) =>
      -- A label a transform made (`$__`, such as call elimination's checks of a callee's
      -- precondition) need not belong to the procedure whose body the replay runs.
      if r.obligation.label.startsWith "$__" then true else
      match labelHolders.get[r.obligation.label]? with
      | none | some [] => true
      | some holders => (link.procName :: holders).any fun n =>
        match reachedProcs procsByName.get n with
        | some ds => mayDivideIntByZero cel.factory.get (ds.flatMap procExprs)
        | none => true
    | _ => true
  let lift (r : VCResult) : VCResult :=
    if !r.hasGatedModel then liftAt liftFactoryOf r else
    -- A replay with the fallback that stops at an assumption may stop only because a value it
    -- read is Lean's at a zero divisor, which the model need not share. Where the replay may
    -- divide an integer by zero (`replayMayDivideByZero`), the result is lifted again without
    -- the fallback: the reason that the counterexample breaks the assumption is kept only when
    -- that lift stops at the same assumption, and dropped otherwise, leaving no reason but the
    -- work budget when a replay also ran out of it (`UnconfirmedReason.outOfWorkAnd`).
    let lifted := liftAt liftFactoryOf r
    match lifted.liftUnconfirmed.bind (·.stop?) with
    | some (.stopsAt l) =>
      if !replayMayDivideByZero r then lifted else
      let withoutFallback := liftAt modelOnlyDivZeroFactoryOf r
      if withoutFallback.liftUnconfirmed.bind (·.stop?) == some (.stopsAt l) then lifted
      else if lifted.liftUnconfirmed.any (·.ranOut) then
        { lifted with
            liftDemotion := r.liftDemotion <|> lifted.unconfirmedText .outOfWork
            liftUnconfirmed := some .outOfWork }
      else { lifted with liftDemotion := r.liftDemotion }
    | _ => lifted
  -- A back end passed in need not select reconstruction inputs (the tree walk selects none for
  -- a goal it checks in a shared session); they are selected here for each of its results that
  -- carries a model and has none (`VCResult.withReconstructionInputs`), as the default back end
  -- selects them, so that its failures are lifted too. Its VC check starts the lift's own stage.
  let results := if (solver.isSome || solverOf.isSome) && options.liftsCounterexamples then
      results.map fun r =>
        if r.reconstruction matches .pending none then
          VCResult.withReconstructionInputs options.celMode cel
            { r with liftStageWorkLeft := vcShare r }
        else r
    else results
  -- A lift of a result whose query omits own axioms of a function (`omitsOwnAxioms`) confirms
  -- nothing: the replay reads none of them, so its `sat` stays `unknown`. The marking gave such a
  -- result the reason `unencodedAxiomsDemotion`.
  let report (r : VCResult) : VCResult :=
    let r' := match options.celMode with
      | .off => r
      | .advisory => if options.outputSarif then { lift r with outcome := r.outcome } else r
      | .gating => (lift r).applyGatingPhases gatingExternalPhases phases
    let r' := if options.celMode == .off || r.liftDemotion != some unencodedAxiomsDemotion then r'
      else
        let d := r'.demoteSat unencodedAxiomsDemotion
        { d with liftDemotion := d.liftDemotion <|> some unencodedAxiomsDemotion }
    { r' with celMode := options.celMode }
  let reported : VCResults ←
    if !options.liftsCounterexamples || !results.any (·.hasGatedModel) then
      pure (results.map report)
    else pctx.withPhasePure "counterexampleLift" fun _ =>
      results.map report
  -- Under `gating`, a result with a gated model whose lift confirms no failure is checked once
  -- more on its probed query (`VCResult.probeRequery`); the probed result is reported instead
  -- only when the solver answers that query `sat` and the lift confirms a failure from that
  -- model, so every failure the first lift confirms stays. A probed lift that confirms nothing
  -- gives its reasons (`VCResult.probedReasons`) to the reported result (`probedReason`), unless
  -- that result confirms: the work budget always, the other reason only where the reported
  -- result gives none, or where a lift other than a CFG lift's gives only `cannotEvaluateExpr`
  -- and the probed one says more (`VCResult.yieldGenericStop`); a probed lift whose reason is the
  -- work budget alone gives no other reason (`VCResult.probedReasons`). Only the reported results
  -- are read after it.
  let (_, reported, probedReason) ←
    if options.celMode != .gating ||
        !results.any (fun r => r.hasGatedModel && r.probeRequery.isSome) then
      pure (results, reported, (#[] : Array (Option (Option String × Option String ×
        Option CexLift.UnconfirmedReason))))
    else pctx.withPhase "probeRequery" do
      let pending := (results.zip reported).toList.zipIdx.filterMap fun ((raw, r), i) =>
        match raw.probeRequery with
        | some requery =>
          if raw.hasGatedModel && !r.liftConfirmsFail then some (i, requery) else none
        | none => none
      -- The work list holds the only reference to each second check, so a check, and what it
      -- captures (encoder state, context, terms), is released once it has run.
      let results := results.map ({ · with probeRequery := none })
      let reported := reported.map ({ · with probeRequery := none })
      let probed ← runProbeRequeries pending options.parallelWorkers tempDir
        (probeSolverTimeout options.solverTimeout) pctx
      let out := (results.zip reported).zipIdx.map fun ((raw, r), i) =>
        match probed[i]? with
        -- A probed check is reported only when `raw` takes it (`VCResult.takesProbedCheck`).
        | some (some c) => VCResult.afterProbedCheck report raw r c
        | _ => (raw, r, none)
      pure (out.map (·.1), out.map (·.2.1), out.map (·.2.2))
  let reported := reported.zipIdx.map fun (r, i) =>
    match probedReason[i]?.join with
    | some (budget, other, otherStop) =>
      if r.liftConfirmsFail then r else
      let r := r.yieldGenericStop other otherStop
      -- The result's reason records the probed lift's work budget too, first (`VCResult.merge`).
      let ranOut := some ((r.liftUnconfirmed.getD .notGenuine).above .outOfWork)
      match r.liftDemotion, budget with
      | some d, some b =>
        if r.liftUnconfirmed.any (·.ranOut) then r
        else { r with liftDemotion := some s!"{b}, and {d}", liftUnconfirmed := ranOut }
      | some _, none => r
      | none, some b =>
        { r with liftDemotion := some (other.elim b (s!"{b}, and {·}")), liftUnconfirmed := ranOut }
      | none, none => { r with liftDemotion := other }
    | none => r
  -- The Lean exports the model search held back, with the answers the checks report.
  let reported ← VCResult.releaseLeanExports reported
  -- No result keeps a second check, nor what it captures.
  -- One line per assertion of the input program, traced back through the phases' origin maps
  -- (`groupByOrigin`).
  let grouped := VCResults.groupByOrigin (externalPhases ++ phases)
    ((writtenCheckIds program).map fun (l, md) => ⟨l, md⟩)
    (reported.map ({ · with probeRequery := none }))
  let final := (grouped.demoteUnprovedTermination options.celMode
    program).flagUnprovedTermination options.celMode program
  if !heapLayoutApplied then return final
  return final.map ({ · with outsideProvedFragment := true })

/-- Quality point of a reconstructed imperative counterexample entry. -/
def counterexampleQuality (cex : CexA Expression Command) : String :=
  match cex.cfg with
  | .stmts _ _ => "whole-verification-unit"
  | .stmt _ _ => "direct-source-statement"
  | .seq _ _ | .seqs _ _ | .block _ _ _ => "contextual-subunit"
  | .terminal _ | .exiting _ _ => "terminal-state"

/-- Quality point of a reconstructed CFG counterexample entry, in the terms of
    `counterexampleQuality`: a run from the CFG's entry block is of the whole unit, a run from
    another block or from inside one of a part of it, and a finished run a terminal state. -/
def cfgCounterexampleQuality (cex : Core.CFGLift.CFGCex) : String :=
  match cex.cfg with
  | .atBlock g l _ => if l == g.entry then "whole-verification-unit" else "contextual-subunit"
  | .inBlock .. => "contextual-subunit"
  | .terminal _ => "terminal-state"

/-- The variables a run of the CFG `g` from its entry block draws first, in order: those its
    entry block declares without a value. The entry block of a procedure's bracketed CFG
    (`CFGLoopElim.bracketed`) declares the procedure's inputs and then its output-only
    parameters this way, so the rerun draws their entry values first
    (`CFGSourceReplay.oracleOf`). -/
private def cfgEntryDraws (g : DetCFG) : List String :=
  match g.blocks.lookup g.entry with
  | some b => b.cmds.filterMap fun
    | .cmd (.init n _ .nondet _) => some n.name
    | _ => none
  | none => []

/-- Structured source-counterexample verdict for diagnostics and SARIF. Only a `Fail` outcome
    (`BackLinkOutcome.isFail`: a lone claim on a top-level slice) is user-level `genuine`; every
    other non-empty outcome is `unknown`, with the quality of its claimed slice if it has a claim,
    else of its chain head. A claim the
    replay does not confirm, that the lift gives a reason not to report confirmed, or, under
    `gating`, whose result does not report the failure (`VCResult.liftConfirmed`), is `unknown`. A
    claim on a path through a front end's model of code Strata does not see (`externalAssumePrefix`)
    is `unknown` too: the external-call check (`externalCallsAbstractedPhase`) demotes it, since the
    claim is a counterexample of the model, which the lift does not map back to that code. The empty
    outcome of a failure (a result whose gated check carries a model: `VCResult.hasGatedModel`) is
    `unknown` with no quality; that of any other result reports nothing. A CFG outcome
    (`Reconstruction.reconstructedCFG`) is reported in the same way, with the quality of a CFG
    counterexample (`cfgCounterexampleQuality`). -/
def VCResult.sourceCounterexampleProperties (result : VCResult) :
    Option (String × Option String) :=
  match result.reconstruction with
  | .pending _ => none
  | .reconstructed outcome =>
    match outcome.claim.get?, outcome.slices with
    | some (c, _), [] =>
        some (if result.reportsGenuine then "genuine" else "unknown",
          some (counterexampleQuality c))
    | some (c, _), _ :: _ => some ("unknown", some (counterexampleQuality c))
    | none, t :: _ => some ("unknown", some (counterexampleQuality t))
    | none, [] => if result.hasGatedModel then some ("unknown", none) else none
  | .reconstructedCFG outcome =>
    match outcome.claim.get?, outcome.slices with
    | some (c, _), [] =>
        some (if result.reportsGenuine then "genuine" else "unknown",
          some (cfgCounterexampleQuality c))
    | some (c, _), _ :: _ => some ("unknown", some (cfgCounterexampleQuality c))
    | none, t :: _ => some ("unknown", some (cfgCounterexampleQuality t))
    | none, [] => if result.hasGatedModel then some ("unknown", none) else none

/-- One rendered chain element for SARIF: the slice's entry quality, its rendered
    oracle choices, and — only for the claimed (last) slice — the fuel of the claim. -/
structure SourceCounterexampleSlice where
  quality : String
  oracle : List String
  claimFuel : Option Nat

/-- The whole reconstructed chain for SARIF `properties`, in execution order with
    the claim (if any) last: every unconfirmed slice, then the claimed slice with
    its fuel.  `none` before reconstruction; `some []` for the empty outcome.  A slice of a CFG
    outcome renders the values its run draws for the CFG's parameters (`cfgEntryDraws`) as
    `name = value`, then its other choices. The user-level `Fail`/`Unknown` verdict is
    unchanged; this only enriches the machine-readable output. -/
def VCResult.sourceCounterexampleChain (result : VCResult) :
    Option (List SourceCounterexampleSlice) :=
  let render (cex : CexA Expression Command) (fuel : Option Nat) : SourceCounterexampleSlice :=
    { quality := counterexampleQuality cex
      oracle := cex.oracle.map fun e => (formatModelValue e).pretty
      claimFuel := fuel }
  match result.reconstruction with
  | .pending _ => none
  | .reconstructed outcome =>
    some (outcome.slices.map (render · none) ++
      outcome.claim.get?.toList.map fun (c, f) => render c (some f))
  | .reconstructedCFG outcome =>
    let renderCFG (c : Core.CFGLift.CFGCex) (fuel : Option Nat) : SourceCounterexampleSlice :=
      let names := match c.cfg with
        | .atBlock g l _ => if l == g.entry then cfgEntryDraws g else []
        | _ => []
      let values := c.oracle.map fun e => (formatModelValue e).pretty
      { quality := cfgCounterexampleQuality c
        oracle := (names.zip values).map (fun (n, v) => s!"{n} = {v}") ++
          values.drop names.length
        claimFuel := fuel }
    some (outcome.slices.map (renderCFG · none) ++
      outcome.claim.get?.toList.map fun (c, f) => renderCFG c (some f))

/-- Human-readable suffix added only when source reconstruction was attempted. -/
def VCResult.sourceCounterexampleSuffix (result : VCResult) : String :=
  match result.sourceCounterexampleProperties with
  | none => ""
  | some (status, quality) =>
    let qualityText := (quality.map fun q => s!"; quality={q}").getD ""
    s!" [source counterexample: {status}{qualityText}]"

end -- public section
end Core
---------------------------------------------------------------------

namespace Strata

open Lean.Parser
open Strata (Message FileRange)
open StrataDDM (Program)

public section

/-- Keep DDM diagnostics distinct from located Core source diagnostics. The partial
    program remains available to clients of `getProgram` reporting multiple DDM errors.
    With `heapApi` the program is elaborated, which type checks the client, so its recursive
    function blocks are first split under `options.splitFuncBlocks`
    (`Program.splitFuncBlocksIf`) and it is then migrated under `options.migrateDeclOrder` (`Program.blockForwardCalls`, its warnings
    positioned in `ictx`); without `heapApi` it is returned unsplit and unmigrated, for
    the caller's type check to split and migrate. The migration warnings are returned, not printed
    (`Core.translateSource` prints them). -/
def Core.translateSourceWithWarnings (p : StrataDDM.Program) (ictx : InputContext)
    (heapApi : Bool) (moreFns : Lambda.Factory Core.CoreLParams)
    (options : Core.VerifyOptions := .default) :
    Core.Program × Except (Sum (Array String) Message) Core.Program × List Message :=
  let (program, errors) := TransM.run ictx (translateProgram p) (heapApi := heapApi)
  if !errors.isEmpty then (program, .error (.inl errors), [])
    else if !heapApi then (program, .ok program, [])
    else if Core.Heap.Concrete.isConcreteProgram program then
      -- A DDM author can spell the private Heap constructor, standing in for the
      -- generated definitions — the heap's meaning — which a file cannot be trusted
      -- to carry. The in-process paths (the pipeline's own elaboration, the per-field
      -- phase's authenticated client view) never cross this boundary.
      (program, .error (.inr (Message.fromString "heap source: the file already contains the \
        generated heap definitions — feed the surface program instead, or verify the \
        file without --heap-api, which treats it as ordinary Core")), [])
    else
      let split := program.splitFuncBlocksIf options
      let (migrated, warnings) :=
        if options.migrateDeclOrder then split.blockForwardCalls else (split, [])
      (program, (Core.Heap.Concrete.elaborateForPipeline migrated moreFns).mapError Sum.inr,
        warnings)

/-- `Core.translateSourceWithWarnings`, printing each migration warning
    (`migrationWarningLine`). -/
def Core.translateSource (p : StrataDDM.Program) (ictx : InputContext) (heapApi : Bool)
    (moreFns : Lambda.Factory Core.CoreLParams) (options : Core.VerifyOptions := .default) :
    Core.Program × Except (Sum (Array String) Message) Core.Program :=
  let (program, result, warnings) := Core.translateSourceWithWarnings p ictx heapApi moreFns options
  warnings.foldl (fun r w => dbg_trace Core.migrationWarningLine ictx.fileMap w; r)
    (program, result)

/-- The heap-enabled translation can only return a program prepared with the
    same external factory. -/
theorem Core.translateSourceWithWarnings_heapPrepared {input : StrataDDM.Program}
    {ctx : InputContext} {extra} {options : Core.VerifyOptions} {p : Core.Program}
    (h : (Core.translateSourceWithWarnings input ctx true extra options).2.1 = .ok p) :
    ∃ raw, Core.Heap.Concrete.elaborateForPipeline raw extra = .ok p := by
  unfold Core.translateSourceWithWarnings at h
  generalize TransM.run ctx (translateProgram input) (heapApi := true) = parsed at h
  obtain ⟨raw, errors⟩ := parsed
  dsimp only at h
  repeat' first | split at h | contradiction
  all_goals exact ⟨_, Except.mapError_ok_h' h⟩

/-- Translate a generic Strata program to Core, collecting translation errors as
    strings. With `heapApi` the opt-in heap is also elaborated to ordinary Core
    datatype and function definitions; `moreFns` extends the type-checking
    factory. -/
def Core.getProgram
    (p : StrataDDM.Program) (ictx : InputContext := Inhabited.default) (heapApi : Bool := false)
    (moreFns : Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Core.Program × Array String :=
  let (raw, source) := Core.translateSource p ictx heapApi moreFns
  match source with
  | .ok concrete => (concrete, #[])
  | .error (.inl errors) => (raw, errors)
  | .error (.inr msg) => (raw, #[toString (msg.format (some ictx.fileMap))])

def typeCheck (ictx : InputContext) (env : Program)
    (options : Core.VerifyOptions := Core.VerifyOptions.default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Except Message Core.Program := do
  let program ← (Core.translateSource env ictx options.heapApi moreFns options).2.mapError fun
    | .inl errors => Message.fromFormat s!"DDM Transform Error: {repr errors}"
    | .inr msg => msg
  -- `translateSource` migrates a heap source before elaborating it.
  let program := if options.heapApi then program
    else program.migrateDeclOrder options ictx.fileMap
  (Core.typeCheck options program (moreFns := moreFns)).mapError fun e =>
    if options.heapApi then e else Core.Heap.Hosting.withHostedHint program e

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
    let outcome := vcr.reportedOutcome outcome
    let message? : Option String :=
      if vcr.obligation.property == .cover then
        let description := vcr.obligation.metadata.getPropertySummary.getD "cover property"
        if outcome.coverPasses then none
        else if outcome.unreachable then some s!"{description} is unreachable in this context"
        else if outcome.satisfiabilityProperty matches .unsat then
          some s!"{description} is not satisfiable"
        else some s!"{description} could not be shown reachable"
      else
        let phaseDescription := phases.findSome? (·.getAssertDescription vcr.obligation.label)
        let description := vcr.obligation.metadata.getPropertySummary.getD
          (phaseDescription.getD "assertion")
        if outcome.unreachable then some s!"{description} holds vacuously (unreachable in this context)"
        else if outcome.isPass || outcome.isSatisfiable || outcome.passReachabilityUnknown then none
        else if outcome.alwaysFalseAndReachable || outcome.canBeTrueOrFalseAndIsReachable || outcome.canBeFalseAndIsReachable then
          some s!"{description} does not hold"
        else some s!"{description} could not be proved"
    message?.map fun message =>
      { fileRange,
        message := message ++
          (if vcr.celMode == .gating then vcr.sourceCounterexampleSuffix else ""),
        kind := MessageKind.userError }

/-- The messages for a reported line: one for each part of its check that did not pass, with that
    part's own outcome and its name after the message (an invariant's entry and maintenance each
    say whether they hold), or the line's own message when it names no parts. -/
def toMessages (vcr : Core.VCResult)
    (phases : List Core.AbstractedPhase := []) : List Message :=
  match vcr.failedPartResults with
  | [] => (toMessage vcr phases).toList
  | ps => ps.filterMap fun (part, outcome, lexprModel) =>
    (toMessage { vcr with outcome, lexprModel, failedParts := [], failedPartResults := [] }
      phases).map fun m => { m with message := s!"{m.message} ({part})" }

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
