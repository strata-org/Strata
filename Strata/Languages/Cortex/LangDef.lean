/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Semantics
public import Strata.Languages.Core.Logic.LangDef

/-! # Cortex as an event-trace language

`EventLang.cortex prog` packages the Cortex relation of a program as a
`Strata.Logic.EventLang Core.Expression CEvent`, gated by `CortexInitEnvWF`, so that the
transform-specification framework (`OverapproximatesTracesUptoWhen` and its composition
lemmas) relates a Cortex pass's input and output programs.

The framework's validity notions are stated over `Event Core.Expression`. A Cortex trace
is read through the erasure `CEvent.erase`, which reads an `uncaught` event as the failing
assertion and the assumption `LowerExceptions` emits for it; `EventLang.eraseEvents` is a
Cortex language with its traces erased, and `EventLang.liftStd` a Core language with its
events lifted to `CEvent`.

## Key definitions

- `Frame`, `EventLang.cortex`, `CortexInitEnvWF`.
- `SafeStart`: a run that starts with safe references.
- `TrivSort`, `constrAnn`, `destrAnn`, `safeOp`, `exprSafeOps`, `Body.safeOps`,
  `UnorderedProgram.safeOps`: the check that expressions keep references safe, and `DataModel`,
  the law of destructors it relies on.
- `CEvent.erase`, `CEvent.liftRel`, `EventLang.eraseEvents`, `EventLang.liftStd`.
- `liftCFG`, `eraseCFG`: a CFG of base commands as a Cortex CFG, and as the relation runs
  it, with its constraint checks inserted and its types erased.
-/

namespace Cortex.Sem

open Imperative Lambda Strata.Logic

public section

/-! ## Variables of a body -/

/-- The expressions a command evaluates. -/
@[expose] def _root_.Cortex.IRCmd.exprs : IRCmd → List Expr
  | .cmd (.init _ _ (.det e) _) | .cmd (.set _ (.det e) _) => [e]
  | .cmd (.assert _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) => [e]
  | .cmd _ | .new .. => []
  | .readField _ o _ _ | .instanceOf _ o _ _ | .throw o _ => [o]
  | .writeField o _ v _ => [o, v]
  | .cast _ _ e _ _ => [e]
  | .newArray _ _ len _ => [len]
  | .readElem _ a i _ _ => [a, i]
  | .writeElem a i v _ _ => [a, i, v]
  | .arrayLength _ a _ => [a]
  | .instanceOfComponent _ o a _ => [o, a]
  | .call _ _ args _ | .virtualCall _ _ _ args _ => args
  | .opaque _ _ _ keys _ => keys.map (·.1)

/-- The variables a command updates, which must be defined before it runs. -/
@[expose] def _root_.Cortex.IRCmd.updated : IRCmd → List Core.Expression.Ident
  | .cmd (.set x _ _) | .new x _ _ | .readField x _ _ _ | .instanceOf x _ _ _ => [x]
  | .cast x _ _ _ _ | .newArray x _ _ _ | .readElem x _ _ _ _ | .arrayLength x _ _ => [x]
  | .instanceOfComponent x _ _ _ | .opaque x .. => [x]
  | .call lhs .. | .virtualCall lhs .. => lhs
  | _ => []

/-- The variables a command declares. -/
@[expose] def _root_.Cortex.IRCmd.declared : IRCmd → List Core.Expression.Ident
  | .cmd (.init x ..) => [x]
  | _ => []

/-- The variables a body reads or updates. -/
@[expose] def _root_.Cortex.Body.used (b : Body) : List Core.Expression.Ident :=
  b.cfg.blocks.flatMap fun (_, blk) =>
    blk.cmds.flatMap (fun c => c.exprs.flatMap (HasFvars.getFvars (P := Core.Expression)) ++
      c.updated) ++
    match blk.transfer with
    | .condGoto e _ _ _ => HasFvars.getFvars (P := Core.Expression) e
    | .finish _ => []

/-- The variables a body declares. -/
@[expose] def _root_.Cortex.Body.declared (b : Body) : List Core.Expression.Ident :=
  b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap IRCmd.declared

/-! ## Initial-environment well-formedness -/

/-- The entry of a run: a procedure body with its `throws` clause, its postconditions and
the names of its inputs and outputs. -/
structure Frame where
  body : Body
  throws : Option TypeName
  ensures : List Postcondition
  inputs : List Core.Expression.Ident
  outputs : List Core.Expression.Ident

/-- The running frame of an entry in the program context `Γ`, with the entry values `old`
its postconditions read. Its body checks the writes of the variables its `init`s give a
constrained type; a frame names its parameters without their types, so their constraints
are not checked. -/
@[expose] def Frame.toFr (Γ : UnorderedProgram) (st : Frame) (old : Store) : Fr :=
  ⟨st.body, st.throws, st.ensures, old, constrainedVars Γ [] (some st.body), []⟩

/-- Well-formedness of a Cortex run of the entry frame `fr` from `ρ` in the program
context `Γ`: the evaluator is well formed, the store holds only values, the factory is a
lawful model of the references and of the heap API, every procedure body has distinct
inputs, distinct outputs and a well-formed handler table, the entry body's handler table is
well formed, every variable the entry body uses and does not declare is defined, every
variable it declares is undefined, the store binds each global and each parameter of a procedure whose body is the entry body only to a
value of its declared type, the store binds the heap the run starts from, a well-tagged heap,
under `$entryHeap`, every reference input of the entry frame holds a reference, and the store
binds no other name with a reserved prefix. -/
structure CortexInitEnvWF (Γ : UnorderedProgram) (params : Core.Logic.InitEnvWFParams)
    (fr : Frame) (ρ : Imperative.Env Core.Expression) : Prop
    extends WellFormedSemanticEval (P := Core.Expression) ρ.factory where
  /-- The store holds only values. -/
  storeWellDefined : WellFormedStore ρ.store ρ.factory
  /-- The factory models `Ref` and `Tag`. -/
  refTag : RefTagModel Γ ρ.factory
  /-- The factory is a lawful model of the heap API. -/
  heapApi : HeapApiModel Γ ρ.factory
  /-- Every procedure body has distinct inputs, distinct outputs and a well-formed handler
  table. A name may be both an input and an output: it holds the argument at entry and is
  passed back. -/
  procsWF : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b →
    (p.inputs.map Prod.fst).Nodup ∧ (p.outputs.map Prod.fst).Nodup ∧ b.checkHandlers Γ = .ok ()
  /-- The entry body's handler table is well formed. -/
  entryHandlers : fr.body.checkHandlers Γ = .ok ()
  /-- Every variable the entry body uses and does not declare is defined. -/
  entryReadsDefined : ∀ x ∈ fr.body.used, x ∉ fr.body.declared → (ρ.store x).isSome
  /-- Every variable the entry body declares is undefined, as Core's `defsUndefined`
  requires of a body's declarations. -/
  entryDeclaredUndefined : ∀ x ∈ fr.body.declared, ρ.store x = none
  /-- The store binds each global only to a value of its declared type, read as the relation
  reads types (`eraseTy`). -/
  globalsTyped : ∀ xt ∈ Γ.globals, ∀ v, ρ.store xt.1 = some v →
    HasVal.valueOfTy (P := Core.Expression) ρ.factory v (eraseTy Γ xt.2)
  /-- The store binds each input and output of a procedure whose body is the entry body only
  to a value of its declared type, read as the relation reads types (`eraseTy`). -/
  paramsTyped : ∀ p ∈ Γ.procedures, p.body = some fr.body → ∀ xt ∈ p.inputs ++ p.outputs,
    ∀ v, ρ.store xt.1 = some v →
      HasVal.valueOfTy (P := Core.Expression) ρ.factory v (eraseTy Γ xt.2)
  /-- The store binds the heap the run starts from: any heap whose allocated objects have the
  tag of a composite. -/
  entryHeap : ∃ h, ρ.store entryHeapVar = some h ∧ IsOfTy ρ.factory h heapTy ∧
    WellTagged Γ ρ.factory h
  /-- Every reference input of the entry frame, an input of a reference type of a procedure
  whose body and inputs are the frame's, holds a reference. -/
  entryRefsBound : ∀ p ∈ Γ.procedures, p.body = some fr.body → p.inputs.map Prod.fst = fr.inputs →
    ∀ x ∈ refInputs Γ p, ∃ v, ρ.store x = some v ∧ IsOfTy ρ.factory v refTy
  /-- The store binds no name but `$entryHeap` with a reserved prefix. -/
  reservedFresh : ∀ n, n ≠ entryHeapVar → (ρ.store n).isSome →
    ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf n.name.toList

/-! ## The event language -/

/-- The Cortex event-trace language of `prog`. A run starts at the entry block of an entry
frame, with the heap the initial store binds to `$entryHeap` (`entryHeap`) and the entry
values of the initial store as the frame's `old` store. -/
@[expose] def EventLang.cortex (prog : Program) : EventLang Core.Expression CEvent where
  StmtT := Frame
  CfgT := CConfig
  step := StepCortex prog.ctx (EvalIRCmd prog.ctx)
  stmtCfg st ρ :=
    .atBlock (st.toFr prog.ctx (entryOld prog.ctx st.inputs st.outputs ρ.store))
    st.body.cfg.entry
    ⟨ρ, entryHeap ρ.factory ρ.store⟩
  terminalCfg := .terminal
  exitingCfg _ := .terminal
  terminal_no_step _ _ _ h := by cases h with | base h => cases h
  exiting_no_step _ _ _ _ h := by cases h with | base h => cases h
  getEnv := CConfig.getEnv
  InitEnvWFParamsTy := Core.Logic.InitEnvWFParams
  initEnvWF := CortexInitEnvWF prog.ctx

/-! ## Event adapters -/

/-- A Cortex event as Core events: a Core event is itself, and an `uncaught` event is the
failing assertion and the assumption that `LowerExceptions` emits for it. -/
@[expose] def CEvent.erase : CEvent → Trace Core.Expression
  | .std e => [e]
  | .uncaught f σ md summary =>
    [.assert { factory := f, store := σ, label := "uncaught_exception", expr := ff,
               metadata := LowerExceptions.uncaughtMd summary md },
     .assume { factory := f, store := σ, label := "uncaught_exception", expr := ff,
               metadata := md }]

/-- A relation between Core traces as a relation between Cortex traces, through their
erasures. -/
@[expose] def CEvent.liftRel (R : Relation (Trace Core.Expression)) : Relation (List CEvent) :=
  fun τ τ' => R (τ.flatMap CEvent.erase) (τ'.flatMap CEvent.erase)

/-- A Cortex language with its traces erased to Core events. -/
@[expose] def EventLang.eraseEvents (L : EventLang Core.Expression CEvent) :
    EventLang Core.Expression (Event Core.Expression) where
  StmtT := L.StmtT
  CfgT := L.CfgT
  step c evs c' := ∃ evs', L.step c evs' c' ∧ evs = evs'.flatMap CEvent.erase
  stmtCfg := L.stmtCfg
  terminalCfg := L.terminalCfg
  exitingCfg := L.exitingCfg
  terminal_no_step ρ _ c' := fun ⟨_, h, _⟩ => L.terminal_no_step ρ _ c' h
  exiting_no_step l ρ _ c' := fun ⟨_, h, _⟩ => L.exiting_no_step l ρ _ c' h
  getEnv := L.getEnv
  InitEnvWFParamsTy := L.InitEnvWFParamsTy
  initEnvWF := L.initEnvWF

/-- A Core language with its events lifted to Cortex events by `CEvent.std`. -/
@[expose] def EventLang.liftStd (L : EventLang Core.Expression (Event Core.Expression)) :
    EventLang Core.Expression CEvent where
  StmtT := L.StmtT
  CfgT := L.CfgT
  step c evs c' := ∃ evs₀, L.step c evs₀ c' ∧ evs = evs₀.map .std
  stmtCfg := L.stmtCfg
  terminalCfg := L.terminalCfg
  exitingCfg := L.exitingCfg
  terminal_no_step ρ _ c' := fun ⟨_, h, _⟩ => L.terminal_no_step ρ _ c' h
  exiting_no_step l ρ _ c' := fun ⟨_, h, _⟩ => L.exiting_no_step l ρ _ c' h
  getEnv := L.getEnv
  InitEnvWFParamsTy := L.InitEnvWFParamsTy
  initEnvWF := L.initEnvWF

/-! ## Runs that start with safe references

`cortex_reachable_safe` (`SafeRefsProps.lean`) proves that every reference of a run, nested ones
in datatype values included, is `Null` or allocated, for a run that starts with such references
(`SafeStart`). The invariant follows from the premises of the relation's writes, which step only
with such values. `eval_safe` (`SafeRefsProps.lean`) proves that those premises cut no
evaluation of an expression that passes `exprSafeOps`, in a model whose destructors project
(`DataModel`): such an expression evaluates, from a store of safe values, to a safe value. The
check reads the factory's declarations, since evaluation types an operator by its annotation
only. It refuses the operators that may build a reference out of nothing: `Obj`, every other
function whose result sort is `Ref` or a datatype sort and that is no constructor or destructor
it admits, the destructors of datatypes with several constructors, and the datatype literals.
A destructor applied to a value built by another constructor has no value fixed by the
model. -/

/-- The sort `s` holds no reference that `SafeRef` checks, nor do the results of a function of
sort `s`: after its arrows, it is neither `Ref` nor a datatype sort (`IsDataSort`). -/
@[expose] def TrivSort : LSort → Bool
  | .tcons "arrow" [_, b] => TrivSort b
  | s => !IsDataSort s && decide (s.toMonoTy ≠ refTy)

/-- The constructor `c` annotated `ty`: `c` is a constructor whose result is a datatype sort, and
`ty` is `c`'s type at the instance that maps `c`'s type parameters to the arguments of the result
type of `ty`. -/
@[expose] def constrAnn (c : LFunc Core.CoreLParams) (ty : LMonoTy) : Bool :=
  c.isConstr && (match c.output with | .tcons n _ => IsDataSort (.tcons n []) | _ => false) &&
    decide (ty = c.instTy (Subst.ofZip c.typeArgs
      (match (ty.destructArrow).getLastD ty with | .tcons _ as => as | _ => [])))

/-- The operator `o` annotated `ty` is the destructor `d..x` of a field `x` of the one constructor
`c` of the datatype `d` among the declarations `F`, at an instance of `c`'s types: `ty` is
`tin → t`, where `tin` is `c`'s result and `t` the type of `c`'s argument `x` under the instance
that maps `c`'s type parameters to the arguments of `tin`, and `t` is no function type. -/
@[expose] def destrAnn (F : Array (LFunc Core.CoreLParams)) (o : String) (ty : LMonoTy) : Bool :=
  match ty with
  | .tcons "arrow" [tin@(.tcons d as), t] =>
    match o.splitOn destructorSeparator, (F.filter fun c => c.isConstr &&
        match c.output with | .tcons n _ => n == d | _ => false).toList with
    | [d', x], [c] =>
      d' == d && decide (tin = c.output.subst (Subst.ofZip c.typeArgs as)) &&
        ((List.find? (fun q : Core.Expression.Ident × LMonoTy => q.1.name == x) c.inputs).any
          fun q => decide (t = q.2.subst (Subst.ofZip c.typeArgs as))) &&
        match t with | .tcons "arrow" _ => false | _ => true
    | _, _ => false
  | _ => false

/-- The operator `o` annotated `ty` keeps references safe, given the function declarations `F`:
it is `Null` at `Ref`, a constructor of `F` (`constrAnn`), or, at a ground annotation, a
destructor of a datatype with one constructor (`destrAnn`) or an operator whose results hold no
reference (`TrivSort`). -/
@[expose] def safeOp (F : Array (LFunc Core.CoreLParams)) (o : String) (ty : LMonoTy) : Bool :=
  (o == "Null" && decide (ty = refTy)) ||
    ((F.find? (·.name.name == o)).any fun c => constrAnn c ty) ||
    (decide (ty.IsGround) && (destrAnn F o ty || TrivSort (ty.substTyVars refTyVarVal)))

/-- Every operator of the expression `e` keeps references safe (`safeOp`), and every literal is
of a sort that holds no reference (`TrivSort`). An operator without an annotation has no
value. -/
@[expose] def exprSafeOps (F : Array (LFunc Core.CoreLParams)) : Expr → Bool
  | .op _ o (some ty) => safeOp F o.name ty
  | .op _ _ none => true
  | .const _ c => TrivSort (c.ty.substTyVars refTyVarVal)
  | .abs _ _ _ e => exprSafeOps F e
  | .quant _ _ _ _ tr e => exprSafeOps F tr && exprSafeOps F e
  | .app _ fn a => exprSafeOps F fn && exprSafeOps F a
  | .ite _ c t e => exprSafeOps F c && exprSafeOps F t && exprSafeOps F e
  | .eq _ a b => exprSafeOps F a && exprSafeOps F b
  | .bvar .. | .fvar .. => true

/-- Every expression that a command of the body `b` evaluates, and every jump condition, as the
relation reads it in `Γ` (`eraseExpr`), passes `exprSafeOps`. -/
@[expose] def _root_.Cortex.Body.safeOps (F : Array (LFunc Core.CoreLParams))
    (Γ : UnorderedProgram) (b : Body) : Bool :=
  b.cfg.blocks.all fun (_, blk) =>
    blk.cmds.all (fun c => c.exprs.all fun e => exprSafeOps F (eraseExpr Γ e)) &&
      match blk.transfer with
      | .condGoto e _ _ _ => exprSafeOps F (eraseExpr Γ e)
      | .finish _ => true

/-- Every procedure body of `Γ` passes `Body.safeOps`. -/
@[expose] def _root_.Cortex.UnorderedProgram.safeOps (F : Array (LFunc Core.CoreLParams))
    (Γ : UnorderedProgram) : Bool :=
  Γ.procedures.all fun p => p.body.all (Body.safeOps F Γ)

/-- The model of the factory `f` lets the destructors that `safeOp` admits project: at a ground
annotation `d → t` that `destrAnn` admits, every value of `d` is a constructor application
(`ConstrOf`), and the destructor returns one of its arguments, whatever constructor application
it is read as. For example, `dataModel_holder` (`StrataTest/Languages/Cortex/DataModelExamples`)
proves it of a model of a datatype `Holder` with one constructor and its destructor. -/
structure DataModel (f : Fac) : Prop where
  /-- The law at the sorts of a ground annotation `tin → tout`. -/
  proj : ∀ o tin tout, destrAnn f.factory.toArray o (.arrow tin tout) = true →
    (LMonoTy.arrow tin tout).IsGround →
    ∀ x : SortDenote f.model.tcInterp (tin.substTyVars refTyVarVal),
      (∃ as, ConstrOf f ⟨f.model.tcInterp, _, x⟩ as) ∧
      ∀ as, ConstrOf f ⟨f.model.tcInterp, _, x⟩ as →
        (⟨f.model.tcInterp, tout.substTyVars refTyVarVal,
          (f.model.opInterp o (.tcons "arrow" [tin.substTyVars refTyVarVal,
            tout.substTyVars refTyVarVal]) : SortDenote _ _ → SortDenote _ _) x⟩ : SemValue) ∈ as

/-- A run of the entry frame `st` of `prog` from `ρ` starts with safe references: every value
the store binds, but the heap, holds only references, nested ones in datatype values included,
that are `Null` or allocated in the heap the run starts from (`SafeRef`); and that heap is
closed. -/
structure SafeStart (prog : Program) (st : Frame) (ρ : Imperative.Env Core.Expression) :
    Prop where
  /-- The store holds only safe references in the heap the run starts from, but the heap. -/
  storeSafe : ∀ x v, x ≠ entryHeapVar → ρ.store x = some v →
    SafeRef ρ.factory (entryHeap ρ.factory ρ.store) v
  /-- The heap the run starts from is closed. -/
  heapClosed : HeapClosed prog.ctx ρ.factory (entryHeap ρ.factory ρ.store)

/-! ## CFGs of base commands -/

/-- A block of base commands as a Cortex block. -/
@[expose] def liftBlock (b : DetBlock Label (Cmd Core.Expression) Core.Expression) :
    DetBlock Label IRCmd Core.Expression :=
  { cmds := b.cmds.map .cmd, transfer := b.transfer }

/-- A block of base commands as the Cortex relation runs it, with the constrained
variables `vars`: each command followed by its constraint check, and the types erased. -/
@[expose] def eraseBlock (Γ : UnorderedProgram) (vars : List (String × String))
    (b : DetBlock Label (Cmd Core.Expression) Core.Expression) :
    DetBlock Label (Cmd Core.Expression) Core.Expression :=
  { cmds := (b.cmds.flatMap (checkedBaseCmd Γ vars)).map (eraseCmd Γ)
    transfer := mapTransfer (eraseExpr Γ) b.transfer }

/-- A CFG of base commands as a Cortex CFG. -/
@[expose] def liftCFG (g : DetCFG Core.Expression (Cmd Core.Expression)) :
    DetCFG Core.Expression IRCmd :=
  { entry := g.entry, blocks := g.blocks.map fun (l, b) => (l, liftBlock b) }

/-- A CFG of base commands as the Cortex relation runs it as an entry body: the checks of
the constraints of the variables its `init`s give a constrained type inserted, and the
types erased. -/
@[expose] def eraseCFG (Γ : UnorderedProgram) (g : DetCFG Core.Expression (Cmd Core.Expression)) :
    DetCFG Core.Expression (Cmd Core.Expression) :=
  { entry := g.entry
    blocks := g.blocks.map fun (l, b) =>
      (l, eraseBlock Γ (constrainedVars Γ [] (some ⟨liftCFG g, [], false, []⟩)) b) }

end -- public section

end Cortex.Sem
