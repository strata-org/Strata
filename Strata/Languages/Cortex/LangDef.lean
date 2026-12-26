/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Semantics
public import Strata.Languages.Core.Logic.LangDef

/-! # Cortex as an event-trace language

`EventLang.cortex prog` packages the Cortex relation of a program as a
`Strata.Logic.EventLang Core.Expression (Event Core.Expression)`, gated by `CortexInitEnvWF`,
so that the transform-specification framework (`OverapproximatesTracesUptoWhen` and its
composition lemmas) relates a Cortex pass's input and output programs. A Cortex run emits
Core events, so the framework's validity notions apply to its traces directly.

## Key definitions

- `Frame`, `Entry`, `EventLang.cortex`, `CortexInitEnvWF`.
- `SafeStart`: a run that starts with safe references.
- `TrivSort`, `constrAnn`, `destrAnn`, `safeOp`, `exprSafeOps`, `Body.safeOps`,
  `UnorderedProgram.safeOps`: the check that expressions keep references safe, and `DataModel`,
  the law of destructors it relies on.
- `liftCFG`, `eraseCFG`: a CFG of base commands as a Cortex CFG, and as the relation runs
  it, with its constraint checks inserted and its types erased.
-/

namespace Cortex.Sem

open Imperative Lambda Strata.Logic

public section

/-! ## Variables of a body -/

/-- The variables a command declares. -/
@[expose] def _root_.Cortex.IRCmd.declared : IRCmd → List Core.Expression.Ident
  | .cmd (.init x ..) => [x]
  | _ => []

/-- The variables a command reads: those its expressions read, and the heap variable for each read
of a location that is not a variable, except in an expression of a base command that assigns a
variable, whose reads name the heap implicitly. -/
@[expose] def _root_.Cortex.IRCmd.usedVars (c : IRCmd) : List Core.Expression.Ident :=
  match c with
  | .cmd (.set (.var _) _ _) | .cmd (.init ..) | .cmd (.assert ..) | .cmd (.check ..)
  | .cmd (.assume ..) | .cmd (.cover ..) => c.exprs.flatMap LocExpr.fvs
  | _ => c.exprs.flatMap LocExpr.hfvs

/-- The variables a body reads or updates. -/
@[expose] def _root_.Cortex.Body.used (b : Body) : List CortexExpression.Ident :=
  b.cfg.blocks.flatMap fun (_, blk) =>
    blk.cmds.flatMap (fun c => c.usedVars ++ c.updated) ++
    match blk.transfer with
    | .condGoto e _ _ _ => LocExpr.hfvs e
    | .finish _ | .nondetGoto .. => []

/-- The variables a body declares. -/
@[expose] def _root_.Cortex.Body.declared (b : Body) : List Core.Expression.Ident :=
  b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap IRCmd.declared

/-! ## Initial-environment well-formedness -/

/-- The frame that runs a procedure body: the body with its `throws` clause, the names of the
procedure's inputs and outputs, and the name of the procedure it runs. The postconditions of the
procedure are not the body's: they are asserted after the body returns (`Entry`, `StepProc`). -/
structure Frame where
  body : Body
  throws : Option TypeName
  inputs : List Core.Expression.Ident
  outputs : List Core.Expression.Ident
  proc : ProcName

/-- The procedure that the frame `st` runs in the program context `Γ`: the procedure of its
name (`findProcedure?`) with the frame's body, or a procedure of that name without parameters
when `Γ` has none. -/
@[expose] def Frame.procOf (Γ : UnorderedProgram) (st : Frame) : Procedure :=
  match Γ.findProcedure? st.proc with
  | some p => { p with body := some st.body }
  | none => { name := st.proc, inputs := [], outputs := [], throws := st.throws,
              body := some st.body }

/-- The running frame of an entry in the program context `Γ`. As for a callee (`procFrame`), its
body checks the writes of the constrained variables of its procedure (`procVars`), the
parameters that are not outputs and the variables its `init`s declare, and a normal return
checks the constraints of the outputs (`exitChecks`). -/
@[expose] def Frame.toFr (Γ : UnorderedProgram) (st : Frame) : Fr :=
  ⟨st.body, st.throws, procVars Γ (st.procOf Γ), exitChecks Γ (st.procOf Γ)⟩

/-- The entry of a procedure execution: the frame that runs the body, and the postconditions
asserted after the body returns. -/
structure Entry where
  frame : Frame
  ensures : List Postcondition

/-- The configuration that starts the body of the frame `st` in the program context `Γ`, in the
environment `ρ`: the assumptions of the constraints of its procedure's inputs (`entryChecks`), as
a call makes them, then the jump to the entry block of the body, with the heap the store binds
to `$entryHeap` (`entryHeap`). -/
@[expose] def Frame.entryCfg (Γ : UnorderedProgram) (st : Frame)
    (ρ : Imperative.Env Core.Expression) : CConfig :=
  .inBlock ((st.toFr Γ).cfg Γ) st.body.cfg.entry ((entryChecks Γ (st.procOf Γ)).map .cmd)
    (.jump st.body.cfg.entry) (.init ρ (entryHeap ρ.factory ρ.store))

/-- Well-formedness of a Cortex run of the entry frame `fr` from `ρ` in the program
context `Γ`: the evaluator is well formed, the store holds only values, the factory is a
lawful model of the references and of the heap API, every procedure body has distinct
inputs, distinct outputs and a well-formed handler table, the entry body's handler table is
well formed, every variable the entry body uses and does not declare is defined, every
variable it declares is undefined, the store binds each global and each parameter of the entry
frame's procedure only to a value of its declared type, the store binds every input of that
procedure, the store binds the heap the run starts from, a well-tagged heap that allocates
finitely many objects (`FiniteAlloc`), under `$entryHeap`, every reference input of the entry
frame holds a reference, and the store binds no other name with a reserved prefix. -/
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
  /-- The store binds each input and output of the entry frame's procedure only to a value of
  its declared type, read as the relation reads types (`eraseTy`). -/
  paramsTyped : ∀ p, Γ.findProcedure? fr.proc = some p → ∀ xt ∈ p.inputs ++ p.outputs,
    ∀ v, ρ.store xt.1 = some v →
      HasVal.valueOfTy (P := Core.Expression) ρ.factory v (eraseTy Γ xt.2)
  /-- The store binds every input of the entry frame's procedure (`Frame.procOf`), as Core's
  entry state binds every input of the procedure it runs. -/
  inputsBound : ∀ xt ∈ (fr.procOf Γ).inputs, (ρ.store xt.1).isSome
  /-- The store binds the heap the run starts from: any heap that allocates finitely many
  objects, each with the tag of a composite. -/
  entryHeap : ∃ h, ρ.store entryHeapVar = some h ∧ IsOfTy ρ.factory h heapTy ∧
    WellTagged Γ ρ.factory h ∧ FiniteAlloc ρ.factory h
  /-- Every input of the entry frame whose type has a safety fact, an input of the frame's
  procedure of such an erased type `t` when its inputs are the frame's (`refInputs`), holds a value
  of `t`. -/
  entryRefsBound : ∀ p, Γ.findProcedure? fr.proc = some p → p.inputs.map Prod.fst = fr.inputs →
    ∀ xt ∈ refInputs Γ p, ∃ v, ρ.store xt.1 = some v ∧ IsOfTy ρ.factory v xt.2
  /-- The store binds no name but `$entryHeap` with a reserved prefix. -/
  reservedFresh : ∀ n, n ≠ entryHeapVar → (ρ.store n).isSome →
    ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf n.name.toList

/-! ## The event language -/

/-- The Cortex event-trace language of `prog`. A run is the execution of a procedure from an
entry (`StepProc`): its body runs from the entry configuration of the entry's frame
(`Frame.entryCfg`), which assumes the constraints of its procedure's inputs and jumps to the
body's entry block, with the heap the initial store binds to `$entryHeap` (`entryHeap`), and
after a normal return the entry's postconditions are asserted, reading the initial store for
`old`. -/
@[expose] def EventLang.cortex (prog : Program) :
    EventLang Core.Expression (Event Core.Expression) where
  StmtT := Entry
  CfgT := ProcConfig
  step := StepProc prog.ctx (EvalIRCmd prog.ctx)
  stmtCfg e ρ :=
    .running e.ensures e.frame.inputs e.frame.outputs ρ.store (e.frame.entryCfg prog.ctx ρ)
  terminalCfg := .done
  exitingCfg _ := .done
  terminal_no_step _ _ _ h := nomatch h
  exiting_no_step _ _ _ _ h := nomatch h
  getEnv := ProcConfig.getEnv
  InitEnvWFParamsTy := Core.Logic.InitEnvWFParams
  initEnvWF params e ρ := CortexInitEnvWF prog.ctx params e.frame ρ

/-! ## Runs that start with safe references

`cortex_reachable_safe` (`SafeRefsProps.lean`) proves that every object of a run, nested ones in
datatype values and those nullable references hold included, is allocated (`SafeRef`), for a run
that starts with such values (`SafeStart`). The invariant follows from the premises of the
relation's writes, which step only with such values (`WriteSafe`). `eval_safe`
(`SafeRefsProps.lean`) proves that those premises cut no evaluation of an expression that passes
`exprSafeOps`, in a model whose destructors project (`DataModel`): such an expression evaluates,
from a store of safe values, to a safe value. The check reads the factory's declarations, since
evaluation types an operator by its annotation only. It refuses the operators that may build an
object or a nullable reference out of nothing: every function whose result sort is `$Composite`,
a nullable reference or a datatype sort and that is no constructor or destructor it admits, the
destructors of datatypes with several constructors, and the datatype literals. A destructor
applied to a value built by another constructor has no value fixed by the model. -/

/-- The sort `s` holds no value that `SafeRef` checks, nor do the results of a function of sort
`s`: after its arrows, it is neither `$Composite` nor a nullable reference (`isNullableTy`) nor a
datatype sort (`IsDataSort`). -/
@[expose] def TrivSort : LSort → Bool
  | .tcons "arrow" [_, b] => TrivSort b
  | s => !IsDataSort s && decide (s.toMonoTy ≠ compositeTy) && !isNullableTy s.toMonoTy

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
it is `Ref.null` at `Ref`, a constructor of `F` (`constrAnn`), or, at a ground annotation, a
destructor of a datatype with one constructor (`destrAnn`) or an operator whose results hold no
object and no nullable reference (`TrivSort`). -/
@[expose] def safeOp (F : Array (LFunc Core.CoreLParams)) (o : String) (ty : LMonoTy) : Bool :=
  (o == "Ref.null" && decide (ty = refTy)) ||
    ((F.find? (·.name.name == o)).any fun c => constrAnn c ty) ||
    (decide (ty.IsGround) && (destrAnn F o ty || TrivSort (ty.substTyVars refTyVarVal)))

/-- Every operator of the expression `e` keeps references safe (`safeOp`), and every literal is
of a sort that holds no reference (`TrivSort`). An operator without an annotation has no
value. -/
@[expose] def exprSafeOps (F : Array (LFunc Core.CoreLParams)) : Core.Expression.Expr → Bool
  | .op _ o (some ty) => safeOp F o.name ty
  | .op _ _ none => true
  | .const _ c => TrivSort (c.ty.substTyVars refTyVarVal)
  | .abs _ _ _ e => exprSafeOps F e
  | .quant _ _ _ _ tr e => exprSafeOps F tr && exprSafeOps F e
  | .app _ fn a => exprSafeOps F fn && exprSafeOps F a
  | .ite _ c t e => exprSafeOps F c && exprSafeOps F t && exprSafeOps F e
  | .eq _ a b => exprSafeOps F a && exprSafeOps F b
  | .bvar .. | .read .. => true

/-- Every expression that a command of the body `b` evaluates, and every jump condition, as the
relation reads it in `Γ` (`eraseExpr`), passes `exprSafeOps`. -/
@[expose] def _root_.Cortex.Body.safeOps (F : Array (LFunc Core.CoreLParams))
    (Γ : UnorderedProgram) (b : Body) : Bool :=
  b.cfg.blocks.all fun (_, blk) =>
    blk.cmds.all (fun c => c.exprs.all fun e => exprSafeOps F (eraseExpr Γ e)) &&
      match blk.transfer with
      | .condGoto e _ _ _ => exprSafeOps F (eraseExpr Γ e)
      | .finish _ | .nondetGoto .. => true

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
that are `Ref.null` or allocated in the heap the run starts from (`SafeRef`); and that heap is
closed and its objects have fields that meet their constraints. The heap is no `CortexGrows` from
an empty heap: the model of the heap API need not have a heap that allocates no object. -/
structure SafeStart (prog : Program) (st : Frame) (ρ : Imperative.Env Core.Expression) :
    Prop where
  /-- The store holds only safe references in the heap the run starts from, but the heap. -/
  storeSafe : ∀ x v, x ≠ entryHeapVar → ρ.store x = some v →
    SafeRef ρ.factory (entryHeap ρ.factory ρ.store) v
  /-- The heap the run starts from is closed. -/
  heapClosed : HeapClosed prog.ctx ρ.factory (entryHeap ρ.factory ρ.store)
  /-- The fields of the objects of the heap the run starts from meet their constraints. -/
  heapConstrained : HeapConstrained prog.ctx ρ.factory (entryHeap ρ.factory ρ.store)

/-! ## CFGs of base commands -/

/-- A block of base commands as a Cortex block. -/
@[expose] def liftBlock (b : BasicBlock Label (Cmd CortexExpression) CortexExpression) :
    BasicBlock Label IRCmd CortexExpression :=
  { cmds := b.cmds.map .cmd, transfer := b.transfer }

/-- A transfer with its condition erased, as a Core transfer. -/
@[expose] def eraseTransfer (Γ : UnorderedProgram) : TransferCmd Label CortexExpression →
    TransferCmd Label Core.Expression
  | .condGoto c lt lf md => .condGoto (eraseExpr Γ c) lt lf (MetaData.toCore md)
  | .nondetGoto lt lf md => .nondetGoto lt lf (MetaData.toCore md)
  | .finish md => .finish (MetaData.toCore md)

/-- A block of base commands as the Cortex relation runs it, with the constrained
variables `vars`: each command followed by its constraint check, and the types erased. -/
@[expose] def eraseBlock (Γ : UnorderedProgram) (vars : List (String × String))
    (b : BasicBlock Label (Cmd CortexExpression) CortexExpression) :
    BasicBlock Label (Cmd Core.Expression) Core.Expression :=
  { cmds := (b.cmds.flatMap (checkedBaseCmd Γ vars)).map (eraseCmd Γ)
    transfer := eraseTransfer Γ b.transfer }

/-- A CFG of base commands as a Cortex CFG. -/
@[expose] def liftCFG (g : DetCFG CortexExpression (Cmd CortexExpression)) :
    DetCFG CortexExpression IRCmd :=
  { entry := g.entry, blocks := g.blocks.map fun (l, b) => (l, liftBlock b) }

/-- A CFG of base commands as the Cortex relation runs it as an entry body: the checks of
the constraints of the variables its `init`s give a constrained type inserted, and the
types erased. -/
@[expose] def eraseCFG (Γ : UnorderedProgram) (g : DetCFG CortexExpression (Cmd CortexExpression)) :
    DetCFG Core.Expression (Cmd Core.Expression) :=
  { entry := g.entry
    blocks := g.blocks.map fun (l, b) =>
      (l, eraseBlock Γ (constrainedVars Γ [] (some ⟨liftCFG g, [], false, []⟩)) b) }

end -- public section

end Cortex.Sem
