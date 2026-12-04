/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CallElim
public import Strata.Languages.Core.Logic.HoareCall
public import Strata.DL.Imperative.Logic.TraceRelations
public import Strata.Languages.Core.Logic.TraceInterpUsingDenote
public import Strata.Transform.CoreTransformProps
public import Strata.Languages.Core.InstExprTyping
public import Strata.Languages.Core.StatementSemantics
public import Strata.Languages.Core.Typing.Spec.TypingSpec
import Strata.Languages.Core.Typing.Props.TypingSpecProps
public import Strata.Transform.SpecificationProps
public import Strata.Transform.SpecHoareConnection
public import Strata.Languages.Core.Logic.LangDef
import all Strata.Transform.CallElim
import Strata.DL.Imperative.Logic.TraceRelationsProps
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.DL.Imperative.CmdProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import Strata.DL.Imperative.InterpreterCallProps
import Strata.Languages.Core.StatementSemanticsProps
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.ProcedureTypeProps
import Strata.Languages.Core.CallWFProps
import Strata.Util.ListMapProps
import Strata.DL.Lambda.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprDenoteEvalSubst
import Strata.DL.Lambda.LExprWFProps
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.Procedure
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.Util.ListMap
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.StmtProps
import Strata.Util.ListUtilsProps
import Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.CallWF
import all Strata.Languages.Core.CoreGen
import all Strata.DL.Util.StringGen
import Strata.Languages.Core.ExpressionsProps
import Strata.Languages.Core.WFProps
import Strata.Languages.Core.IdentifiersProps
import Strata.DL.Lambda.LExprTypeEnvProps
import all Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import Strata.DL.Imperative.PureExprProps
import Strata.Languages.Core.Logic.ContractToHoareTripleProps
import all Strata.DL.Lambda.LTy
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Program
import Strata.Languages.Core.NameSetsProps
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.DL.Lambda.FactoryProps

/-! # Properties of call elimination

Lemmas the correctness proof of call elimination (`CallElimCorrect`) rests on, about stores,
about a generic simulation for replacing calls, about the structure of a run of the pass, about
the typing of calls along runs, about the gate of the output, and their combination for one
procedure body.

* *Stores.*  The output of call elimination runs in a store that holds, besides the source's
  variables, the temporaries the pass introduces, whose names start with `callElimPrefix`
  (`CallElim.isReserved`).  `CallElim.StoreRel σs σt` relates a source store to such a target
  store: they agree on every other name, and the source binds no temporary.  A source command, whose
  variables are not temporaries, runs alike in related stores (`evalCmdE_replay`), with events
  of the same values (`Event.SameValue`), which are related by
  `Trace.ImpliesReachabilityAndAssertValidityPerWorld`
  (`Core.Logic.impliesReachabilityAndAssertValidityPerWorld_of_sameEval`, through
  `Core.Logic.Event.SameValue.sameEval`).
* *Replacing calls by command lists: a forward simulation.*  `BlockRel R ss ss'` says the
  statement list `ss'` is `ss` with some commands `c` replaced by command lists `cs` with
  `R c cs`, the rest of the statements kept as they are.  `callReplace_simulation` shows that
  the target `ss'`, run under the procedures `π'`, overapproximates the traces of the source
  `ss` run under `π`, when each replacement replays the command it replaces from related stores
  (`StoreRel`), the source statements mention no temporary (`BlockNoTmp`), and the temporaries
  the target defines are distinct and start unbound; `Sim.step` matches one source step.
* *The structure of a run of call elimination.*  What a successful run of
  `CallElim.callElim' p avoid` returns, for any `avoid`, from a well-formed generator
  (`callElim'_decls`, `callElim'_body_blockRel`): the declarations of `p`, after the opaque
  types the run declares, each alike the original (only procedure bodies change, keeping their
  opacity), where a structured body `ss` that defines no temporary becomes a body `ss'` with
  each call replaced by its callee's contract (`BlockRel (CallReplaces p tv) ss ss'`, with
  temporaries outside the names `tv` the pass avoids) and with distinct temporaries
  (`(tmpsOf ss').Nodup`).  These are the premises of
  `callReplace_simulation` about the bodies.  `callElimCall` reads its callee from the current
  program of the transform state, which `runProgramTyped` updates after each changed procedure.
  `Inv p` is the invariant of the state that makes such a callee a procedure of `p` with another
  body of the same opacity; `Good (Inv p) m` says `m` keeps it and the generator's names.
  `callElimCall_spec` describes one call, `runStmts_spec` a structured body,
  `runProgramTyped_spec` the loop over the declarations (where CFG bodies, rewritten command by
  command, only keep the invariant).
* *Uniform typings.*  A uniform typing `TyOf` gives each variable of a body one monotype; a body
  typed by the typing relation has one (`exists_uniformTyping_of_statementsWellTyped`).  Along a
  run of a body whose `init`s declare their variables at their `TyOf` types, every store
  conforms to `TyOf` (`storeConforms_star`).  The parts of uniform typings that do not depend
  on call elimination live with Core: `Expression.liftTy` (`Expressions`),
  `Command.InitUniform` and `Statements.InitsUniform` (`Statement`), `StoreConforms`
  (`StatementSemantics`) and their lemmas in the matching `*Props` files.
* *Typed calls.*  A call that passes arguments of its callee instance's
  formal types and writes its results to variables of the output types (`CallTyped`) then enters
  a callee frame that types the formals (`callEntry_typed`), as `contractCall_replay` asks.
* *The gate of the output.*  `blockInitEnvWF_target`: the output `ss'` of call elimination
  (`BlockRel (CallReplaces p tv) ss ss'`, distinct temporaries) satisfies `BlockInitEnvWF base`
  wherever `ss` satisfies `BlockInitEnvWF (base.extend [callElimPrefix])`, given a uniform
  typing `TyOf` of `ss` (conforming entry store, `Statements.InitsUniform`, annotations
  agreeing with `TyOf`) and, for each callee instance that may replace a call, a well-formed callee
  (`WF.WFProcedureProp`), a contract that can be written at the call site
  (`Procedure.ContractEmbeddable`) and `CallTyped`.  The generic parts are walks over
  `BlockRel` (`BlockRel.labels`, `.measures`, `.mem_definedVars`, `.mem_initTypes`,
  `.defUseWellFormed`, `.fvarTypesWellAnnotated`) that take what they need of each replacement
  as a hypothesis (`ReplacementDefUse`, `ReplacementFvars`); the replacement-specific parts are
  `replaces_defUse`, `replaces_fvars` and `replaces_initTypes`, which rest on what the
  substituted contract expressions read (`preSubst_repOcc`, `postSubst_repOcc`) and on the shape
  of the `init`s of the temporaries (`initCmds_shape`).
* *Callee instances.*  A call runs the instance of its callee at its type arguments
  (`Calls.typeInstantiatedCallee`); call elimination replaces it by the contract of an instance
  of the callee with an abstract body (`calleeInstance`).  When the type arguments are
  determined (`Lambda.LTys.undetermined` is false, as in a ground body:
  `Statements.Ground.undetermined`), the two are the same procedure up to its body
  (`calleeInstance_eq`), and the replacement, which reads only the header and the contract, is
  the replacement of the instance the call runs.
  The temporaries are named apart from the callees' formals (`formals_avoided`): with `avoid`
  set, by the pass; otherwise, by the caller's knowledge that no callee formal is a reserved name
  (`CalleeFormalsNotReserved`).
* *The gate of a callee's body.*  `initEnvWFHoldsAtEntry_of_wellTyped`: in a well-typed
  program, the gate of the body of a callee instance holds at the entry frames calls
  build over the callee's factory (`Procedure.InitEnvWFHoldsAtEntry`), when the gate's parameters
  declare Core's built-ins and the functions of that factory and reserve no prefix of the
  callee's names (`CalleeNamesNotReserved`): the callee's typing context has only functions of
  its factory (`TypeSpec.ProgramWellTyped.procWellTyped_functions`).  The frame binds exactly
  the names of the scopes of the callee's body (`storeHasTyping_procBodyScopes`,
  `TypeSpec.callEntry_storeFresh`), so the typing of the body gives its def-use and
  annotation checks (`TypeSpec.StatementsWellTyped.entry_wf`), or, for a CFG body, bounds the
  names its graph reads, writes and declares (`TypeSpec.CFGWellTypedWith.vars_in_scope`), and
  the call's ground type arguments make its declared types ground.
* *The replay of a call.*  `callReplaces_replay`: from the premises on the callees of a body
  (their contracts, as `Procedure.contractStep_of_contract` asks; their frames
  follow from their well-formedness, `Procedure.bodyFrameFrom_of_writesAllowed`) and on its
  calls (well-formed callees, arguments without temporaries), a run of a call of the body is
  replayed by the commands that replace it, which is the premise `hreplay` of
  `callReplace_simulation`, with the invariant that the stores conform to a typing of the body
  (`StoreConforms`).  The steps of the replay: the `init`s of the temporaries bind them to the
  values of the callee's entry frame (`createInitCmds_run'` in `CoreTransformProps`,
  `initCmds_run`), the output formals of that frame hold the values of the result variables
  (`callEntry_output_slot` in `ProcedureProps`), and the
  substituted preconditions and postconditions evaluate as the callee's do in its entry and
  final frames (`eval_preSubst`, `eval_postSubst`).
* *A body and its output.*  `overapproximatesTraces_of_callReplaces` puts these together for
  one body: the output over-approximates the source's traces
  (`Trace.ImpliesReachabilityAndAssertValidityPerWorld`), completed runs end in related stores
  (`StoreRel`), and the output satisfies the gate.  That the source mentions no temporary
  (`BlockNoTmp`), and neither do the arguments and results of its calls, comes from its gate
  (`vars_not_tmp_of_gate`).  The typing of the body comes from the
  typing relation (`exists_uniformTyping_of_statementsWellTyped`), from an entry store
  conforming to the body's scopes; an entry store holding the formals of a procedure at their types
  conforms to the scopes of its body (`storeHasTyping_procBodyScopes`). -/

public section

namespace Core.CallElim

open Core Core.Logic Core.Transform Imperative Imperative.Logic

/-! ## Temporaries and related stores -/

/-- `x` is a reserved name: a name with call elimination's reserved prefix `callElimPrefix`,
    which every temporary the pass introduces has. -/
abbrev isReserved (x : Expression.Ident) : Prop :=
  callElimPrefix.toList.isPrefixOf x.name.toList = Bool.true

/-- The target store `σt` runs the output of call elimination where the source runs in `σs`:
    they agree on every name that is not a temporary, and `σs` binds no temporary. -/
@[expose] def StoreRel (σs σt : CoreStore) : Prop :=
  ∀ x, (¬ isReserved x → σt x = σs x) ∧ (isReserved x → σs x = none)

/-- Related stores evaluate alike every expression with no temporary among its free
    variables. -/
theorem StoreRel.eval_eq {σs σt : CoreStore} (h : StoreRel σs σt) (F : Expression.Factory)
    {e : Expression.Expr} (he : ∀ x ∈ HasFvars.getFvars (P := Expression) e, ¬ isReserved x) :
    Expression.eval F σt e = Expression.eval F σs e :=
  Lambda.LExpr.denoteEval_congr e fun x _ hx =>
    (h x).1 (he x (Lambda.LExpr.mem_getVars_of_mem_freeVars hx))

/-- Related stores are a store and its extension by temporaries (`StoreExtendsWith`). -/
theorem StoreRel.extendsWith {σs σt : CoreStore} (h : StoreRel σs σt) :
    StoreExtendsWith isReserved σs σt :=
  StoreExtendsWith.of_agree_off (fun x => (h x).1) (fun x => (h x).2)

/-- **A source command runs alike in a related store.**  A base command none of whose variables
    is a temporary, run from `σs`, has a run from a related `σt` to a store related to the
    source's, with events of the same values. -/
theorem evalCmdE_replay {fac : Expression.Factory} {σs σt σs' : CoreStore}
    {c : Imperative.Cmd Expression} {evs : Trace Expression} (hrel : StoreRel σs σt)
    (hc : ∀ x ∈ Cmd.vars c, ¬ isReserved x) (hfac : fac.factory = F)
    (h : EvalCmdE Expression fac σs c σs' evs) :
    ∃ σt' evs', EvalCmdE Expression fac σt c σt' evs' ∧ StoreRel σs' σt' ∧
      List.Rel₂ (Event.SameValue (P := Expression) (fun f => f.factory = F)) evs evs' := by
  -- Updating a name that is not a temporary keeps the stores related.
  have hupd : ∀ {x : Expression.Ident} {v : Expression.Val} {σs' : CoreStore},
      ¬ isReserved x → σs' x = some v → (∀ y, x ≠ y → σs' y = σs y) →
      StoreRel σs' (fun y => if y = x then some v else σt y) := by
    intro x v σs' hx hv hfr y
    by_cases hy : y = x
    · subst hy; exact ⟨fun _ => by simp [hv], fun h => absurd h hx⟩
    · simp only [hy, ↓reduceIte]
      rw [hfr y (Ne.symm hy)]
      exact hrel y
  have hev : ∀ e, (∀ x ∈ HasFvars.getFvars (P := Expression) e, ¬ isReserved x) →
      Expression.eval fac σt e = Expression.eval fac σs e := fun e he => hrel.eval_eq fac he
  have hsv : ∀ (l : String) (e : Expression.Expr) (md : Imperative.MetaData Expression),
      (∀ x ∈ HasFvars.getFvars (P := Expression) e, ¬ isReserved x) →
      EventArg.SameValue (P := Expression) (fun f => f.factory = F)
        ⟨fac, σs, l, e, md⟩ ⟨fac, σt, l, e, md⟩ :=
    fun _ e _ he => ⟨hfac, rfl, rfl, hev e he⟩
  cases h with
  | eval_init heval hinit hty hwf =>
    rename_i e v x ty md
    obtain ⟨hnone, hsome, hfr⟩ := hinit
    have hx : ¬ isReserved x := hc x (by simp [Cmd.vars, Imperative.Cmd.definedVars])
    refine ⟨_, [], .eval_init (by rw [hev e fun y hy => hc y (by
        simp [Cmd.vars, Imperative.Cmd.getVars, Imperative.ExprOrNondet.getVars, hy])]; exact heval)
      (.init (by rw [(hrel x).1 hx]; exact hnone) (by simp) fun y hy => by simp [Ne.symm hy])
      hty hwf, hupd hx hsome hfr, .nil⟩
  | eval_init_unconstrained hinit hty hwf =>
    rename_i x v ty md
    obtain ⟨hnone, hsome, hfr⟩ := hinit
    have hx : ¬ isReserved x := hc x (by simp [Cmd.vars, Imperative.Cmd.definedVars])
    refine ⟨_, [], .eval_init_unconstrained
      (.init (by rw [(hrel x).1 hx]; exact hnone) (by simp) fun y hy => by simp [Ne.symm hy])
      hty hwf, hupd hx hsome hfr, .nil⟩
  | eval_set heval hupdate hty hwf =>
    rename_i e v x md
    obtain ⟨hprev, hsome, hfr⟩ := hupdate
    have hx : ¬ isReserved x := hc x (by simp [Cmd.vars, Imperative.Cmd.modifiedVars])
    refine ⟨_, [], .eval_set (by rw [hev e fun y hy => hc y (by
        simp [Cmd.vars, Imperative.Cmd.getVars, Imperative.ExprOrNondet.getVars, hy])]; exact heval)
      (.update (by rw [(hrel x).1 hx]; exact hprev) (by simp) fun y hy => by simp [Ne.symm hy])
      (by simpa [HasVal.valueOfStoredTy, (hrel x).1 hx] using hty) hwf, hupd hx hsome hfr, .nil⟩
  | eval_set_nondet hupdate hty hwf =>
    rename_i x v md
    obtain ⟨hprev, hsome, hfr⟩ := hupdate
    have hx : ¬ isReserved x := hc x (by simp [Cmd.vars, Imperative.Cmd.modifiedVars])
    refine ⟨fun y => if y = x then some v else σt y, [], .eval_set_nondet (v := v)
      (.update (by rw [(hrel x).1 hx]; exact hprev) (by simp) fun y hy => by simp [Ne.symm hy])
      (by simpa [HasVal.valueOfStoredTy, (hrel x).1 hx] using hty) hwf, hupd hx hsome hfr, .nil⟩
  | eval_assert =>
    rename_i l e md
    exact ⟨_, _, .eval_assert, hrel, .cons ⟨rfl, rfl, hsv l e md fun y hy => hc y (by
      simp [Cmd.vars, Imperative.Cmd.getVars, hy])⟩ .nil⟩
  | eval_assume =>
    rename_i l e md
    exact ⟨_, _, .eval_assume, hrel, .cons ⟨rfl, rfl, hsv l e md fun y hy => hc y (by
      simp [Cmd.vars, Imperative.Cmd.getVars, hy])⟩ .nil⟩
  | eval_cover =>
    rename_i l e md
    exact ⟨_, _, .eval_cover, hrel, .cons ⟨rfl, rfl, hsv l e md fun y hy => hc y (by
      simp [Cmd.vars, Imperative.Cmd.getVars, hy])⟩ .nil⟩

/-! ## Uniform typings of a body

A *uniform typing* `TyOf` gives each variable of a body one monotype.  Call elimination reads
one off the typing relation (`TypeSpec.StatementsWellTyped`) of the body whose calls it
replaces (`exists_uniformTyping_of_statementsWellTyped`): the entry store conforms to `TyOf`
(`StoreConforms`), every `init` of the body declares its variable at its `TyOf` type
(`Statements.InitsUniform`), the annotations of the body agree with `Expression.liftTy TyOf`,
and every call is typed by `TyOf` at the callee instance it runs (`InstancesTyped`,
`CallTyped`).

* *Runs.*  Since `set`s and calls write back values of the type a variable holds, every store a
  run of such a body reaches from a store conforming to `TyOf` conforms to it
  (`storeConforms_star`), so the arguments of each call it runs have the types of its callee's
  formals (`InstancesTyped.callTyped`).  A conforming store holds only values
  (`StoreConforms.wellFormed`) and evaluates an expression typed under its own annotations,
  which agree with `TyOf`, to a value of its type (`StoreConforms.valueOfTy_of_eval`); these
  are in Core `StatementSemanticsProps`.
* *Construction.*  The typing relation types a body in nested scopes, where a nested block may
  redeclare a name at another type, while a uniform typing gives each name one type.  The
  construction therefore asks the body to declare each name once (as
  `WF.WFProcedureProp.wfloclnd` gives) and only names the entry store does not bind (the gate's
  `defsUndefined`).  The uniform typing is the scopes' type of a name the scopes declare, the
  declared type of its `init` for a name the body declares, and the sort of the value the entry
  store holds otherwise.  An expression `ExprWellTyped` types at a ground type has that type
  under its own annotations (`ExprWellTyped.hasType_annotationTyping`), whose annotations agree
  with any typing extending the scopes (`ScopesAnnotAgree.annotates`), both in Core
  `TypingSpecProps`. -/

section UniformTyping

open Lambda Core.TypeSpec

/-! ### Uniform typings -/

/-! ### Typed calls -/

/-- A call with arguments `args` to the callee instance `q` is typed by `TyOf`: the input
    argument at the position of an input formal of type `T` is an unannotated variable of type
    `T`, an expression of type `T` under its own annotations, which agree with `TyOf`, or an
    in-out variable of type `T`; the result variable at the position of an output formal of type
    `T` has type `T`. -/
@[expose] def CallTyped (TyOf : Expression.Ident → Option Lambda.LMonoTy) (q : Procedure)
    (args : List (CallArg Expression)) : Prop :=
  (∀ (i : Nat) x T e, q.header.inputs.toList[i]? = some (x, T) →
    (CallArg.inputArgs args)[i]? = some (CallArg.inArg e) →
    (∃ m y, e = .fvar m y none ∧ TyOf y = some T) ∨
      (Expression.HasType (Expression.annotationTyping e) e (.forAll [] T) ∧
        (Expression.liftTy TyOf).annotates (HasFvars.getTypedFvars (P := Expression) e))) ∧
  (∀ (i : Nat) x T y, q.header.inputs.toList[i]? = some (x, T) →
    (CallArg.inputArgs args)[i]? = some (CallArg.inoutArg y) → TyOf y = some T) ∧
  (∀ (k : Nat) z T y, q.header.outputs.toList[k]? = some (z, T) →
    (CallArg.getLhs args)[k]? = some y → TyOf y = some T)

/-- Every call of `ss`, at any depth, to a procedure `proc` of the procedures `π` is typed by
    `TyOf` (`CallTyped`) at the instance of `proc`, with an abstract body, at the call's type
    arguments, which exists.  The instance a call runs has the same header
    (`Procedure.instantiateTypes_with_abstract`). -/
@[expose] def InstancesTyped (π : String → Option Procedure)
    (TyOf : Expression.Ident → Option Lambda.LMonoTy) (ss : Statements) : Prop :=
  ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss → ∀ proc, π n = some proc →
    ∃ q, Procedure.instantiateTypes { proc with body := .abstract } (tyArgs.getD []) = some q ∧
      CallTyped TyOf q args

/-! ### Typed instances -/

/-- The instance a call of `ss` runs under `π` is typed by `TyOf` when the calls of `ss` are
    (`InstancesTyped`): it has the header of the instance with an abstract body. -/
theorem InstancesTyped.callTyped {π : String → Option Procedure}
    {TyOf : Expression.Ident → Option Lambda.LMonoTy} {ss : Statements}
    (h : InstancesTyped π TyOf ss) {n : String} {tyArgs : Option (List Expression.Ty)}
    {args : List (CallArg Expression)} {md : MetaData Expression}
    (hc : CmdExt.call n tyArgs args md ∈ stmtsCmds ss) {q : Procedure}
    (hq : Calls.typeInstantiatedCallee π n tyArgs = some q) : CallTyped TyOf q args := by
  simp only [Calls.typeInstantiatedCallee, Option.bind_eq_some_iff] at hq
  obtain ⟨proc, hp, hi⟩ := hq
  obtain ⟨q', hq', ht⟩ := h n tyArgs args md hc proc hp
  rw [Procedure.instantiateTypes_with_abstract hi, Option.some.injEq] at hq'
  subst hq'
  exact ht

/-! ### Typed commands -/

/-- Scopes equivalent to scopes agreeing with `Expression.liftTy TyOf` agree with it. -/
private theorem agree_of_equiv {TyOf : Expression.Ident → Option LMonoTy} {ts ts' : TypeScopes}
    (heq : Strata.Util.HMaps.Equiv ts' ts)
    (hag : ∀ x ty, ts.find? x = some ty → Expression.liftTy TyOf x = some ty) :
    ∀ x ty, ts'.find? x = some ty → Expression.liftTy TyOf x = some ty := fun x ty h =>
  hag x ty ((Strata.Util.HMaps.Equiv.find? heq x).symm.trans h)

/-- A typed command keeps the scopes agreeing with `Expression.liftTy TyOf` when it declares its
    variable at its `TyOf` type, and its annotations agree with `Expression.liftTy TyOf`. -/
private theorem CmdWellTyped.uniform {TyOf : Expression.Ident → Option LMonoTy}
    {C : LContext CoreLParams} {ts ts' : TypeScopes} {c : Cmd Expression}
    (h : CmdWellTyped C ts c ts')
    (hag : ∀ x ty, ts.find? x = some ty → Expression.liftTy TyOf x = some ty)
    (hinit : Command.InitUniform TyOf (.cmd c)) :
    (∀ x ty, ts'.find? x = some ty → Expression.liftTy TyOf x = some ty) ∧
      (Expression.liftTy TyOf).annotates (Cmd.getTypedVars c) := by
  have hins : ∀ x mty, TyOf x = some mty →
      ∀ y ty, (ts.insert x (.forAll [] mty)).find? y = some ty →
        Expression.liftTy TyOf y = some ty := by
    intro x mty hx y ty hy
    by_cases hyx : y = x
    · subst hyx
      rw [Strata.Util.HMaps.find?_insert_self] at hy
      cases hy
      simp [Expression.liftTy, hx]
    · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hyx] at hy
      exact hag y ty hy
  have hTy : ∀ x xty mty e md, xty = LTy.forAll [] mty →
      Command.InitUniform TyOf (.cmd (.init x xty e md)) → TyOf x = some mty := by
    intro x xty mty e md hxty hu
    obtain ⟨T, hT, hTx⟩ := hu
    rw [hxty] at hT
    cases hT
    exact hTx
  cases h with
  | init_det x xty e mty md _ _ _ hxty _ he heq =>
    refine ⟨agree_of_equiv heq (hins x mty (hTy _ _ _ _ _ hxty hinit)), ?_⟩
    simpa only [Cmd.getTypedVars, ExprOrNondet.getTypedVars] using
      ScopesAnnotAgree.annotates he.2.2 hag
  | init_nondet x xty mty md _ _ hxty _ heq =>
    refine ⟨agree_of_equiv heq (hins x mty (hTy _ _ _ _ _ hxty hinit)), ?_⟩
    intro y ty hy
    simp [Cmd.getTypedVars, ExprOrNondet.getTypedVars] at hy
  | set_det x mty e md _ _ he heq =>
    refine ⟨agree_of_equiv heq hag, ?_⟩
    simpa only [Cmd.getTypedVars, ExprOrNondet.getTypedVars] using
      ScopesAnnotAgree.annotates he.2.2 hag
  | set_nondet x mty md _ _ heq =>
    refine ⟨agree_of_equiv heq hag, ?_⟩
    intro y ty hy
    simp [Cmd.getTypedVars, ExprOrNondet.getTypedVars] at hy
  | assert l e md _ he heq =>
    exact ⟨agree_of_equiv heq hag,
      by simpa only [Cmd.getTypedVars] using ScopesAnnotAgree.annotates he.2.2 hag⟩
  | assume l e md _ he heq =>
    exact ⟨agree_of_equiv heq hag,
      by simpa only [Cmd.getTypedVars] using ScopesAnnotAgree.annotates he.2.2 hag⟩
  | cover l e md _ he heq =>
    exact ⟨agree_of_equiv heq hag,
      by simpa only [Cmd.getTypedVars] using ScopesAnnotAgree.annotates he.2.2 hag⟩

/-- What `exists_uniformTyping_of_statementsWellTyped` asks of a call besides its typing: ground
    type arguments, and a callee with distinct type parameters covering the type variables of its
    formals. -/
private def CallOk (P : Program) (n : String) (tyArgs : Option (List Expression.Ty)) : Prop :=
  (∀ tys, tyArgs = some tys → ∀ ty ∈ tys, LTy.GroundMono ty) ∧
  (∀ proc, Program.Procedure.find? P ⟨n, ()⟩ = some proc → proc.header.typeArgs.Nodup ∧
    ∀ v ∈ LMonoTys.freeVars proc.header.inputs.values ++
      LMonoTys.freeVars proc.header.outputs.values, v ∈ proc.header.typeArgs)

/-- The input expression at a position of a typed call: an unannotated variable that the scopes
    type at the input type, or an expression `ExprWellTyped` types at it. -/
private theorem inputCase {C : LContext CoreLParams} {ts : TypeScopes} {e : Expression.Expr}
    {T : LMonoTy}
    (h : match e with
      | .fvar _ x none => ts.find? x = some (.forAll [] T)
      | e => ExprWellTyped C ts e T) :
    (∃ m x, e = .fvar m x none ∧ ts.find? x = some (.forAll [] T)) ∨
      ((∀ m x, e ≠ .fvar m x none) ∧ ExprWellTyped C ts e T) := by
  split at h
  · exact .inl ⟨_, _, rfl, h⟩
  · rename_i hne
    exact .inr ⟨fun m x heq => hne m x heq, h⟩

/-- **A typed call is typed by a typing extending the scopes.**  A call typed by the typing
    relation, in scopes agreeing with `Expression.liftTy TyOf`, keeps them agreeing; its
    annotations agree with `Expression.liftTy TyOf`; and it is typed by `TyOf` at every instance it
    runs (`CallTyped`), when it meets `CallOk`. -/
private theorem CmdExtWellTyped.call_uniform {TyOf : Expression.Ident → Option LMonoTy}
    {C : LContext CoreLParams} {P : Program} {ts ts' : TypeScopes} {n : String}
    {tyArgs : Option (List Expression.Ty)} {args : List (CallArg Expression)}
    {md : MetaData Expression}
    (h : CmdExtWellTyped C P ts (.call n tyArgs args md) ts')
    (hag : ∀ x ty, ts.find? x = some ty → Expression.liftTy TyOf x = some ty)
    (hok : CallOk P n tyArgs) :
    (∀ x ty, ts'.find? x = some ty → Expression.liftTy TyOf x = some ty) ∧
      (Expression.liftTy TyOf).annotates ((Calls.getInputExprs args).flatMap
        (HasFvars.getTypedFvars (P := Expression))) ∧
      ∀ proc, P.findProcByString? n = some proc → ∃ q, Procedure.instantiateTypes
        { proc with body := .abstract } (tyArgs.getD []) = some q ∧ CallTyped TyOf q args := by
  cases h with
  | call _ _ _ proc _ σ _ hfind hwf _ hin hout htyArgs _ heq =>
  obtain ⟨hground, hcallee⟩ := hok
  have hfind' : Program.Procedure.find? P ⟨n, ()⟩ = some proc := hfind
  obtain ⟨hnd, hfv⟩ := hcallee proc hfind'
  have hm := hwf.argsMatch hfind
  have hinLen : (Calls.getInputExprs args).length = proc.header.inputs.values.length := by
    rw [hm.inputCount, ListMap.values_eq_map_snd]
    exact (List.length_map _).symm
  have hlift : ∀ y T, Expression.liftTy TyOf y = some (.forAll [] T) → TyOf y = some T := by
    intro y T hy
    simp only [Expression.liftTy, Option.map_eq_some_iff] at hy
    obtain ⟨T', hT', hT⟩ := hy
    cases hT
    exact hT'
  refine ⟨agree_of_equiv heq hag, ?_, ?_⟩
  · -- The annotations of the input expressions.
    intro x ty hx
    obtain ⟨e, hmem, hxe⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    rcases inputCase (hin i hi (hinLen ▸ hi)) with ⟨m, y, he, -⟩ | ⟨-, hwt⟩
    · rw [he] at hxe
      simp [HasFvars.getTypedFvars, Expression.typedFvars, LExpr.freeVars] at hxe
    · exact ScopesAnnotAgree.annotates hwt.2.2 hag x ty hxe
  · intro proc' hproc'
    have hpp : proc' = proc := Option.some.inj
      ((Program.Procedure.find?_iff_findProcByString?.2 hproc').symm.trans hfind')
    subst hpp
    rw [htyArgs, Option.getD_some]
    obtain ⟨inst, hinst, hvi, hvo⟩ := Procedure.instantiateTypes_abstract_formalTypes
      (S := Strata.Util.HMaps.ofScopes [σ]) hnd hfv
    refine ⟨inst, hinst, ?_⟩
    have hgr : ∀ t ∈ proc'.header.inputs.values ++ proc'.header.outputs.values,
        (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ]) t).IsGround := by
      intro t ht
      refine LMonoTy.subst_isGround fun a ha => ?_
      have haT : a ∈ proc'.header.typeArgs := by
        apply hfv
        rcases List.mem_append.1 ht with ht | ht
        · exact List.mem_append_left _ (LMonoTys.freeVars_mem_subset ht ha)
        · exact List.mem_append_right _ (LMonoTys.freeVars_mem_subset ht ha)
      obtain ⟨τ, hτ, hτg⟩ := hground _ htyArgs _ (List.mem_map_of_mem haT)
      cases hτ
      exact hτg
    refine ⟨fun i x T e hT he => ?_, fun i x T y hT hy => ?_, fun k z T y hT hy => ?_⟩
    · -- An `in` argument.
      have hT' := (ListMap.keys_values_getElem?_of_toList hT).2
      rw [hvi] at hT'
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hT'
      rw [List.length_map] at hj
      have hge : (Calls.getInputExprs args)[i]? = some e := by
        rw [Calls.getInputExprs_getElem?, he]; rfl
      obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.1 hge
      have h1 := hin i hi hj
      rw [hei] at h1
      simp only [List.getElem_map]
      rcases inputCase h1 with ⟨m, y, rfl, hy⟩ | ⟨-, hwt⟩
      · exact .inl ⟨m, y, rfl, hlift y _ (hag _ _ hy)⟩
      · exact .inr ⟨ExprWellTyped.hasType_annotationTyping hwt (hgr _ (by simp)),
          ScopesAnnotAgree.annotates hwt.2.2 hag⟩
    · -- An `inout` argument.
      have hT' := (ListMap.keys_values_getElem?_of_toList hT).2
      rw [hvi] at hT'
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hT'
      rw [List.length_map] at hj
      have hge := Calls.getInputExprs_getElem?_of_inputArgs args hy
      obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.1 hge
      have h1 : ts.find? y = some (.forAll []
          (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ]) proc'.header.inputs.values[i])) := by
        have h1 := hin i hi hj
        rw [hei] at h1
        exact h1
      simpa only [List.getElem_map] using hlift _ _ (hag _ _ h1)
    · -- A result variable.
      have hT' := (ListMap.keys_values_getElem?_of_toList hT).2
      rw [hvo] at hT'
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hT'
      rw [List.length_map] at hj
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hy
      simpa only [List.getElem_map] using hlift _ _ (hag _ _ (hout k hk hj))

/-! ### Typed statements -/

mutual

/-- A typed statement whose `init`s declare their variables at their `TyOf` types and whose calls
    meet `CallOk`, in scopes agreeing with `Expression.liftTy TyOf`, keeps them agreeing, has
    annotations agreeing with `Expression.liftTy TyOf`, and has its calls typed by `TyOf`. -/
private theorem StatementWellTyped.uniform {TyOf : Expression.Ident → Option LMonoTy}
    {P : Program} {C C' : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
    {s : Statement} (h : StatementWellTyped P C ts L s C' ts')
    (hag : ∀ x ty, ts.find? x = some ty → Expression.liftTy TyOf x = some ty)
    (hinit : ∀ c ∈ stmtCmds s, Command.InitUniform TyOf c)
    (hok : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtCmds s →
      CallOk P n tyArgs) :
    (∀ x ty, ts'.find? x = some ty → Expression.liftTy TyOf x = some ty) ∧
      Stmt.fvarTypesWellAnnotated (Expression.liftTy TyOf) s ∧
      InstancesTyped P.findProcByString? TyOf [s] :=
  match h with
  | .cmd _ _ _ c _ hc => by
    cases c with
    | cmd c0 =>
      cases hc with
      | cmd _ _ hc0 =>
        obtain ⟨hag', hann⟩ := CmdWellTyped.uniform hc0 hag (hinit _ (by simp))
        refine ⟨hag', hann, fun n tyArgs args md hmem => ?_⟩
        simp at hmem
    | call n tyArgs args md =>
      obtain ⟨hag', hann, hcall⟩ := CmdExtWellTyped.call_uniform hc hag
        (hok n tyArgs args md (by simp))
      refine ⟨hag', hann, fun n' tyArgs' args' md' hmem => ?_⟩
      simp only [stmtsCmds_cons, stmtCmds_cmd, stmtsCmds_nil, List.append_nil,
        List.mem_singleton, CmdExt.call.injEq] at hmem
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hmem
      exact hcall
  | .block _ _ _ _ _ _ _ _ _ _ hb heq => by
    obtain ⟨-, hann, hcalls⟩ := StatementsWellTyped.uniform hb hag
      (fun c hc => hinit c (by simpa using hc))
      (fun n tyArgs args md hc => hok n tyArgs args md (by simpa using hc))
    exact ⟨agree_of_equiv heq hag, hann,
      fun n tyArgs args md hc => hcalls n tyArgs args md (by simpa using hc)⟩
  | .ite_det _ _ _ _ _ _ _ _ _ _ _ _ hcond ht he heq => by
    obtain ⟨-, hannt, hcallst⟩ := StatementsWellTyped.uniform ht hag
      (fun c hc => hinit c (by simp [hc]))
      (fun n tyArgs args md hc => hok n tyArgs args md (by simp [hc]))
    obtain ⟨-, hanne, hcallse⟩ := StatementsWellTyped.uniform he hag
      (fun c hc => hinit c (by simp [hc]))
      (fun n tyArgs args md hc => hok n tyArgs args md (by simp [hc]))
    refine ⟨agree_of_equiv heq hag, ⟨ScopesAnnotAgree.annotates hcond.2.2 hag, hannt, hanne⟩,
      fun n tyArgs args md hc => ?_⟩
    simp only [stmtsCmds_cons, stmtCmds_ite, stmtsCmds_nil, List.append_nil,
      List.mem_append] at hc
    exact hc.elim (hcallst n tyArgs args md) (hcallse n tyArgs args md)
  | .ite_nondet _ _ _ _ _ _ _ _ _ _ _ ht he heq => by
    obtain ⟨-, hannt, hcallst⟩ := StatementsWellTyped.uniform ht hag
      (fun c hc => hinit c (by simp [hc]))
      (fun n tyArgs args md hc => hok n tyArgs args md (by simp [hc]))
    obtain ⟨-, hanne, hcallse⟩ := StatementsWellTyped.uniform he hag
      (fun c hc => hinit c (by simp [hc]))
      (fun n tyArgs args md hc => hok n tyArgs args md (by simp [hc]))
    refine ⟨agree_of_equiv heq hag,
      ⟨fun x ty hx => by simp [ExprOrNondet.getTypedVars] at hx, hannt, hanne⟩,
      fun n tyArgs args md hc => ?_⟩
    simp only [stmtsCmds_cons, stmtCmds_ite, stmtsCmds_nil, List.append_nil,
      List.mem_append] at hc
    exact hc.elim (hcallst n tyArgs args md) (hcallse n tyArgs args md)
  | .loop _ _ _ _ _ guard measure _ _ _ _ hg hm hinv hb heq => by
    obtain ⟨-, hann, hcalls⟩ := StatementsWellTyped.uniform hb hag
      (fun c hc => hinit c (by simpa using hc))
      (fun n tyArgs args md hc => hok n tyArgs args md (by simpa using hc))
    refine ⟨agree_of_equiv heq hag, ⟨?_, ?_, ?_, hann⟩,
      fun n tyArgs args md hc => hcalls n tyArgs args md (by simpa using hc)⟩
    · cases guard with
      | det g => exact ScopesAnnotAgree.annotates (hg g rfl).2.2 hag
      | nondet => intro x ty hx; simp [ExprOrNondet.getTypedVars] at hx
    · cases measure with
      | some m => exact ScopesAnnotAgree.annotates (hm m rfl).2.2 hag
      | none => intro x ty hx; simp at hx
    · intro x ty hx
      obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
      exact ScopesAnnotAgree.annotates (hinv p hp).2.2 hag x ty hxp
  | .exit _ _ _ _ _ _ _ heq => by
    exact ⟨agree_of_equiv heq hag, trivial, fun n tyArgs args md hc => by simp at hc⟩
  | .typeDecl _ _ _ _ _ _ _ _ _ heq => by
    exact ⟨agree_of_equiv heq hag, trivial, fun n tyArgs args md hc => by simp at hc⟩

/-- A typed statement list whose `init`s declare their variables at their `TyOf` types and whose
    calls meet `CallOk`, in scopes agreeing with `Expression.liftTy TyOf`, keeps them agreeing, has
    annotations agreeing with `Expression.liftTy TyOf`, and has its calls typed by `TyOf`. -/
private theorem StatementsWellTyped.uniform {TyOf : Expression.Ident → Option LMonoTy}
    {P : Program} {C C' : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
    {ss : Statements} (h : StatementsWellTyped P C ts L ss C' ts')
    (hag : ∀ x ty, ts.find? x = some ty → Expression.liftTy TyOf x = some ty)
    (hinit : ∀ c ∈ stmtsCmds ss, Command.InitUniform TyOf c)
    (hok : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      CallOk P n tyArgs) :
    (∀ x ty, ts'.find? x = some ty → Expression.liftTy TyOf x = some ty) ∧
      Block.fvarTypesWellAnnotated (Expression.liftTy TyOf) ss ∧
      InstancesTyped P.findProcByString? TyOf ss :=
  match h with
  | .nil _ _ _ _ heq => by
    exact ⟨agree_of_equiv heq hag, trivial, fun n tyArgs args md hc => by simp at hc⟩
  | .cons _ _ _ _ _ _ _ s _ hs hss => by
    have hinits : ∀ c ∈ stmtCmds s, Command.InitUniform TyOf c :=
      fun c hc => hinit c (by simp [hc])
    obtain ⟨hag', hann, hcalls⟩ := StatementWellTyped.uniform hs hag hinits
      (fun n tyArgs args md hc => hok n tyArgs args md (by simp [hc]))
    obtain ⟨hag'', hanns, hcallss⟩ := StatementsWellTyped.uniform hss hag'
      (fun c hc => hinit c (by simp [hc]))
      (fun n tyArgs args md hc => hok n tyArgs args md (by simp [hc]))
    refine ⟨hag'', ⟨hann, ?_⟩, fun n tyArgs args md hc => ?_⟩
    · rw [Expression.liftTy_extend (Statement.typedDefinedVars_uniform hinits)]
      exact hanns
    · simp only [stmtsCmds_cons, List.mem_append] at hc
      exact hc.elim (fun hc => hcalls n tyArgs args md (by simp [hc]))
        (hcallss n tyArgs args md)

end

/-! ### The uniform typing of a typed body -/

/-- The monotype an `init` declares its variable at. -/
private def cmdInitTy : Command → Option LMonoTy
  | .cmd (.init _ ty _ _) => ty.toMonoType?
  | _ => none

/-- The monotype the first `init` of `x` among the commands `cs` declares it at. -/
private def firstInitTy (x : Expression.Ident) : List Command → Option LMonoTy
  | [] => none
  | c :: cs => if x ∈ CmdExt.definedVars c then cmdInitTy c else firstInitTy x cs

/-- If `firstInitTy` finds a type for `x` in `cs`, then some command of `cs` defines `x`. -/
private theorem firstInitTy_mem {x : Expression.Ident} {T : LMonoTy} :
    ∀ {cs : List Command}, firstInitTy x cs = some T → x ∈ cs.flatMap CmdExt.definedVars
  | [], h => by simp [firstInitTy] at h
  | c :: cs, h => by
    simp only [firstInitTy] at h
    split at h
    · exact List.mem_flatMap.2 ⟨c, List.mem_cons_self, ‹_›⟩
    · exact List.mem_flatMap.2 (by
        obtain ⟨c', hc', hx⟩ := List.mem_flatMap.1 (firstInitTy_mem h)
        exact ⟨c', List.mem_cons_of_mem _ hc', hx⟩)

/-- When the commands `cs` define each variable at most once, the first `init` of `x` in `cs`
    is the given `init x ty e md`, so `firstInitTy` returns the monotype of `ty`. -/
private theorem firstInitTy_of_mem {x : Expression.Ident} {ty : Expression.Ty}
    {e : ExprOrNondet Expression} {md : MetaData Expression} :
    ∀ {cs : List Command}, (cs.flatMap CmdExt.definedVars).Nodup →
      CmdExt.cmd (.init x ty e md) ∈ cs → firstInitTy x cs = ty.toMonoType?
  | [], _, h => absurd h List.not_mem_nil
  | c :: cs, hnd, h => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    simp only [firstInitTy]
    rcases List.mem_cons.1 h with rfl | h
    · simp [CmdExt.definedVars, Cmd.definedVars, cmdInitTy]
    · have hx : x ∈ cs.flatMap CmdExt.definedVars :=
        List.mem_flatMap.2 ⟨_, h, by simp [CmdExt.definedVars, Cmd.definedVars]⟩
      have hnx : x ∉ CmdExt.definedVars c := fun hc => hnd.2.2 x hc x hx rfl
      simp only [hnx, ↓reduceIte]
      exact firstInitTy_of_mem hnd.2.1 h

/-- The uniform typing of a body `ss` typed in scopes `ts`, run from the store `σ`: the scopes'
    type of a variable they declare, the type of its first `init` otherwise, and the sort of the
    value `σ` holds for any other variable. -/
private def uniformTyping (σ : CoreStore) (ts : TypeScopes) (ss : Statements)
    (x : Expression.Ident) : Option LMonoTy :=
  match ts.find? x with
  | some ty => ty.toMonoType?
  | none => (firstInitTy x (stmtsCmds ss)).or ((σ x).map (·.sort.toMonoTy))

/-- **The typing relation types a body uniformly.**  A body `ss` typed by the typing relation in
    scopes `ts`, run from an entry store of values (`hwfs`) that conforms to `ts`, has a uniform
    typing `TyOf` that the entry store conforms to (`StoreConforms`), at whose types its `init`s
    declare their variables (`Statements.InitsUniform`), with which its annotations agree, and
    which types each of its calls at the instances of its callees (`InstancesTyped`), polymorphic
    callees included.

    The premises beyond the typing:
    * `hground`: the body's `init`s and the type arguments of its calls are at ground
      monotypes (`Statements.Ground`, as `reachable_configs_wellTyped_of_typed_empty` asks);
    * `hnodup`, `hundef`: the body declares each variable once and only variables the entry
      store does not bind (`WF.WFProcedureProp.wfloclnd` and the gate's `defsUndefined`), so
      no nested scope redeclares a variable at another type;
    * `hcallees`: each callee has distinct type parameters that cover the type variables of
      its formals (`ProcWellTyped.typeArgsNodup`, `ProcWellTyped.noUndeclaredVars`). -/
theorem exists_uniformTyping_of_statementsWellTyped {P : Program} {C C' : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : Statements} {ρ : Imperative.Env Expression}
    (hss : StatementsWellTyped P C ts L ss C' ts')
    (hρ : StoreHasTyping ρ.factory ρ.store ts.find?)
    (hwfs : WellFormedStore ρ.store ρ.factory)
    (hground : Statements.Ground ss)
    (hnodup : (Block.definedVars ss false).Nodup)
    (hundef : ∀ x ∈ Block.definedVars ss false, (ρ.store x).isNone = Bool.true)
    (hcallees : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ proc, Program.Procedure.find? P ⟨n, ()⟩ = some proc → proc.header.typeArgs.Nodup ∧
        ∀ v ∈ LMonoTys.freeVars proc.header.inputs.values ++
          LMonoTys.freeVars proc.header.outputs.values, v ∈ proc.header.typeArgs) :
    ∃ TyOf : Expression.Ident → Option LMonoTy, StoreConforms ρ.factory TyOf ρ.store ∧
      Statements.InitsUniform TyOf ss ∧ Block.fvarTypesWellAnnotated (Expression.liftTy TyOf) ss ∧
      InstancesTyped P.findProcByString? TyOf ss := by
  have hdefs := Statements.definedVars_eq_flatMap_stmtsCmds ss
  have hnotin : ∀ x ∈ Block.definedVars ss false, ts.find? x = none := by
    intro x hx
    cases hf : ts.find? x with
    | none => rfl
    | some ty =>
      obtain ⟨v, hv, -⟩ := hρ x ty hf
      have hu := hundef x hx
      simp [hv] at hu
  have hag : ∀ x ty, ts.find? x = some ty →
      Expression.liftTy (uniformTyping ρ.store ts ss) x = some ty := by
    intro x ty hf
    obtain ⟨v, -, -, hmono⟩ := hρ x ty hf
    match ty, hf, hmono with
    | .forAll [] T, hf, _ => simp [Expression.liftTy, uniformTyping, hf, LTy.toMonoType?]
    | .forAll (_ :: _) T, _, hmono => simp [LTy.toMonoType?] at hmono
  have hinit : Statements.InitsUniform (uniformTyping ρ.store ts ss) ss := by
    intro c hc
    match c, hc with
    | .cmd (.init x ty e md), hc =>
      have hx : x ∈ Block.definedVars ss false := by
        rw [hdefs]
        exact List.mem_flatMap.2 ⟨_, hc, by simp [CmdExt.definedVars, Cmd.definedVars]⟩
      obtain ⟨τ, rfl, -⟩ := Statements.AllDeclTys.of_mem_stmtsCmds hground hc
      refine ⟨τ, rfl, ?_⟩
      simp only [uniformTyping, hnotin x hx]
      rw [firstInitTy_of_mem (hdefs ▸ hnodup) hc]
      rfl
    | .cmd (.set ..), _ | .cmd (.assert ..), _ | .cmd (.assume ..), _ | .cmd (.cover ..), _
    | .call .., _ => trivial
  have hconf : StoreConforms ρ.factory (uniformTyping ρ.store ts ss) ρ.store := by
    intro x v hv
    cases hf : ts.find? x with
    | none =>
      cases hfi : firstInitTy x (stmtsCmds ss) with
      | some T =>
        have hu := hundef x (hdefs ▸ firstInitTy_mem hfi)
        simp [hv] at hu
      | none =>
        refine ⟨v.sort.toMonoTy, ?_, hwfs x v hv, rfl⟩
        simp only [uniformTyping, hf, hfi, hv, Option.none_or, Option.map_some]
    | some ty =>
      obtain ⟨v', hv', hvt⟩ := hρ x ty hf
      rw [hv] at hv'
      cases hv'
      have hty := hag x ty hf
      simp only [Expression.liftTy, Option.map_eq_some_iff] at hty
      obtain ⟨T, hT, rfl⟩ := hty
      exact ⟨T, hT, hvt⟩
  obtain ⟨-, hann, hcalls⟩ := StatementsWellTyped.uniform hss hag hinit
    fun n tyArgs args md hc =>
      ⟨Statements.AllDeclTys.of_mem_stmtsCmds hground hc, hcallees n tyArgs args md hc⟩
  exact ⟨uniformTyping ρ.store ts ss, hconf, hinit, hann, hcalls⟩

end UniformTyping

/-! ## The commands that replace a call

`Replaces q callArgs md as os ds cs` says what `callElimCall` makes of the call `call n(callArgs)`
with metadata `md` to the callee instance `q`, with the argument, output and `old` temporaries `as`,
`os` and `ds`: the commands `cs` are, in order, the `init`s of the temporaries, for each
precondition in order its assertion, when it is not `free`, and then its assumption, the havocs of
the call's result variables, and the assumptions of the postconditions (or, for a call with results
to a callee that is not opaque and has no postcondition, one assumption of `true`).  The definitions
below spell out its parts as `callElimCall` builds them. -/

/-- The postcondition expressions of `q`. -/
@[expose] def postExprs (q : Procedure) : List Expression.Expr :=
  q.spec.postconditions.values.map Imperative.Check.expr

/-- Whether `old x` is free in some postcondition of `q`. -/
@[expose] def oldInPosts (q : Procedure) (x : Expression.Ident) : Bool :=
  (postExprs q).any fun e => Lambda.LExpr.freeVars e |>.any
    fun (id, _) => id == CoreIdent.mkOld x.name

/-- The in-out arguments whose `old` value a postcondition of `q` reads, each with its
    formal. -/
@[expose] def oldPairs (q : Procedure) (callArgs : List (CallArg Expression)) :
    List (Expression.Ident × Expression.Ident) :=
  (q.header.inputs.keys.zip (CallArg.inputArgs callArgs)).filterMap
    fun (param, arg) => match arg with
      | .inoutArg v =>
        if q.header.outputs.keys.contains param && oldInPosts q param then some (v, param)
        else none
      | _ => none

/-- The `init`s of the argument, output and `old` temporaries. -/
@[expose] def initCmds (q : Procedure) (callArgs : List (CallArg Expression))
    (md : Imperative.MetaData Expression) (as os ds : List Expression.Ident)
    (oldTys : List Expression.Ty) : List Command :=
  createInitCmds ((as.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2).zip
      (typedInputExprs q.header.inputs callArgs)) md ++
    createInitVarCmds ((os.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.outputs).unzip.2).zip
      (CallArg.getLhs callArgs)) md ++
    createInitVarCmds ((ds.zip oldTys).zip ((oldPairs q callArgs).map (·.1))) md

/-- The substitution of the formals in the preconditions: each input formal by its argument
    temporary, each output formal by its result variable. -/
@[expose] def preSubst (q : Procedure) (callArgs : List (CallArg Expression))
    (as : List Expression.Ident) : Map Expression.Ident Expression.Expr :=
  (q.header.inputs.keys.zip (createTypedFvars
      (as.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2))) ++
    (q.header.outputs.keys.zip (createTypedFvars
      ((CallArg.getLhs callArgs).zip
        (Lambda.LMonoTySignature.toTrivialLTy q.header.outputs).unzip.2)))

/-- The substitution of the formals in the postconditions: each output formal by its result
    variable, each input-only formal by its argument temporary. -/
@[expose] def postSubst (q : Procedure) (callArgs : List (CallArg Expression))
    (as : List Expression.Ident) : Map Expression.Ident Expression.Expr :=
  (q.header.outputs.keys.zip (createTypedFvars
      ((CallArg.getLhs callArgs).zip
        (Lambda.LMonoTySignature.toTrivialLTy q.header.outputs).unzip.2))) ++
    ((q.header.inputs.keys.zip (createTypedFvars
      (as.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2))).filter
        fun (id, _) => !q.header.outputs.keys.contains id)

/-- The substitution of `old x` in the postconditions, for each in-out formal `x` whose `old`
    value they read, by its `old` temporary, and, for an input-only formal `x`, by its
    argument. -/
@[expose] def oldSubst (q : Procedure) (callArgs : List (CallArg Expression))
    (ds : List Expression.Ident) (oldTys : List Expression.Ty) :
    Map Expression.Ident Expression.Expr :=
  createOldVarsSubst ((ds.zip oldTys).zip
      ((oldPairs q callArgs).map fun p => CoreIdent.mkOld p.2.name)) ++
    Map.ofList ((q.header.inputs.keys.zip (typedInputExprs q.header.inputs callArgs)).filterMap
      fun (paramId, argExpr) =>
        if !q.header.outputs.keys.contains paramId && oldInPosts q paramId then
          some (CoreIdent.mkOld paramId.name, argExpr)
        else none)

/-- `cs` replaces the call `call n(callArgs)`, with metadata `md`, to the callee instance `q`,
    opaque when `opq`, with the argument, output and `old` temporaries `as`, `os` and `ds` (see
    the section header). The assumptions of the postconditions carry some metadata `amd`: the
    postconditions' metadata at the call site, possibly naming the checks they stand for. -/
@[expose] def Replaces (q : Procedure) (opq : Bool) (callArgs : List (CallArg Expression))
    (md : Imperative.MetaData Expression) (as os ds : List Expression.Ident)
    (cs : List Command) : Prop :=
  ∃ (oldTys : List Expression.Ty) (asserts : List (List Command)) (assumes : List Command)
      (amd : CoreLabel × Procedure.Check → Imperative.MetaData Expression),
    List.Rel₂ (fun param ty => ∃ m, q.header.inputs.find? param = some m ∧
      ty = Lambda.LTy.forAll [] m) ((oldPairs q callArgs).map (·.2)) oldTys ∧
    as.length = (typedInputExprs q.header.inputs callArgs).length ∧
    os.length = (CallArg.getLhs callArgs).length ∧
    ds.length = (oldPairs q callArgs).length ∧
    List.Rel₂ (fun (lc : CoreLabel × Procedure.Check) cs => ∃ l l' amd',
        cs = (if lc.2.attr = .Default then
            [.cmd (.assert l (Lambda.LExpr.substFvars lc.2.expr (preSubst q callArgs as))
              ((lc.2.md.setCallSiteFileRange md).markGenerated CallElim.generatedMark))] else []) ++
          [.cmd (.assume l' (Lambda.LExpr.substFvars lc.2.expr (preSubst q callArgs as)) amd')])
      q.spec.preconditions.toList asserts ∧
    (List.Rel₂ (fun (lc : CoreLabel × Procedure.Check) c => ∃ l, c = .cmd (.assume l
        (Lambda.LExpr.substFvars (Lambda.LExpr.substFvars lc.2.expr (oldSubst q callArgs ds oldTys))
          (postSubst q callArgs as))
        (amd lc)))
      q.spec.postconditions.toList assumes ∨
      (q.spec.postconditions.toList = [] ∧ opq = Bool.false ∧ CallArg.getLhs callArgs ≠ [] ∧
        ∃ l, assumes = [.cmd (.assume l (Lambda.LExpr.true default) md)])) ∧
    cs = initCmds q callArgs md as os ds oldTys ++ asserts.flatten ++
      createHavocCmds (CallArg.getLhs callArgs) md ++ assumes

/-! ## The replacement reproduces a contract call -/

/-- **The preconditions, at the call.**  A precondition whose free variables are formals of `q`
    evaluates, with each input formal replaced by its argument temporary and each output formal
    by its result variable, at a store where those hold the values the formals hold in the
    callee's entry frame `σAO`, as it does at `σAO`. -/
theorem eval_preSubst {fac : Expression.Factory} {q : Procedure}
    {callArgs : List (CallArg Expression)} {as : List Expression.Ident} {τ σAO : CoreStore}
    (hσAO : WellFormedStore σAO fac)
    (hinNd : q.header.inputs.keys.Nodup) (houtNd : q.header.outputs.keys.Nodup)
    (haslen : q.header.inputs.length ≤ as.length)
    (hlhslen : q.header.outputs.length ≤ (CallArg.getLhs callArgs).length)
    (hasv : ∀ (i : Nat) x a, q.header.inputs.keys[i]? = some x → as[i]? = some a → τ a = σAO x)
    (hlhs : ∀ (k : Nat) z y, q.header.outputs.keys[k]? = some z →
      (CallArg.getLhs callArgs)[k]? = some y → τ y = σAO z)
    (hdef : ∀ x ∈ q.header.inputs.keys ++ q.header.outputs.keys, (σAO x).isSome)
    (e : Expression.Expr)
    (hscope : ∀ x ∈ HasFvars.getFvars (P := Expression) e,
      x ∈ q.header.inputs.keys ++ q.header.outputs.keys) :
    Expression.eval fac τ (Lambda.LExpr.substFvars e (preSubst q callArgs as)) =
      Expression.eval fac σAO e := by
  have hl1 : q.header.inputs.keys.length ≤ (createTypedFvars
      (as.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2)).length := by
    rw [createTypedFvars_length, List.length_zip,
      Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length,
      ListMap.keys.length]; omega
  have hl2 : q.header.outputs.keys.length ≤ (createTypedFvars ((CallArg.getLhs callArgs).zip
      (Lambda.LMonoTySignature.toTrivialLTy q.header.outputs).unzip.2)).length := by
    rw [createTypedFvars_length, List.length_zip,
      Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length,
      ListMap.keys.length]; omega
  -- Every formal is found, at the reference the substitution makes for it.
  have hfound : ∀ x ∈ q.header.inputs.keys ++ q.header.outputs.keys,
      ∃ r, Map.find? (preSubst q callArgs as) x = some r ∧
        Expression.eval fac τ r = σAO x := by
    intro x hx
    simp only [preSubst]
    rw [Map.find?_append]
    by_cases hxi : x ∈ q.header.inputs.keys
    · obtain ⟨i, r, hi, hr, hf⟩ := Map.find?_zip_of_mem hinNd hl1 hxi
      refine ⟨r, by rw [hf], ?_⟩
      have hilt : i < as.length := by
        have hlt := (List.getElem?_eq_some_iff.1 hi).1; simp at hlt; omega
      obtain ⟨a, ha⟩ : ∃ a, as[i]? = some a := ⟨_, List.getElem?_eq_getElem hilt⟩
      obtain ⟨ty, hty⟩ : ∃ ty, (ListMap.values q.header.inputs)[i]? = some ty := by
        have : i < (ListMap.values q.header.inputs).length := by
          have hlt := (List.getElem?_eq_some_iff.1 hi).1; simpa [ListMap.values_length] using hlt
        exact ⟨_, List.getElem?_eq_getElem this⟩
      rw [createTypedFvars_zip_getElem? ha
        (by rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?, hty]; rfl)] at hr
      cases hr
      exact eval_createFvar_of_eq hσAO (hasv i x a hi ha) (hdef x hx) _
    · have hxo : x ∈ q.header.outputs.keys := by
        rcases List.mem_append.1 hx with h | h
        · exact absurd h hxi
        · exact h
      rw [Map.find?_zip_of_not_mem _ _ hxi]
      obtain ⟨k, r, hk, hr, hf⟩ := Map.find?_zip_of_mem houtNd hl2 hxo
      refine ⟨r, by rw [hf], ?_⟩
      have hklt : k < (CallArg.getLhs callArgs).length := by
        have hlt := (List.getElem?_eq_some_iff.1 hk).1; simp at hlt; omega
      obtain ⟨y, hy⟩ : ∃ y, (CallArg.getLhs callArgs)[k]? = some y :=
        ⟨_, List.getElem?_eq_getElem hklt⟩
      obtain ⟨ty, hty⟩ : ∃ ty, (ListMap.values q.header.outputs)[k]? = some ty := by
        have : k < (ListMap.values q.header.outputs).length := by
          have hlt := (List.getElem?_eq_some_iff.1 hk).1; simpa [ListMap.values_length] using hlt
        exact ⟨_, List.getElem?_eq_getElem this⟩
      rw [createTypedFvars_zip_getElem? hy
        (by rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?, hty]; rfl)] at hr
      cases hr
      exact eval_createFvar_of_eq hσAO (hlhs k x y hk hy) (hdef x hx) _
  refine Core.Expression.eval_substFvars_of_lookup e _ (fun x hx r hr => ?_) (fun x hx hn => ?_)
  · obtain ⟨r', hf, hev⟩ := hfound x (hscope x hx)
    cases hr.symm.trans hf
    exact ⟨hdef x (hscope x hx), hev⟩
  · obtain ⟨r', hf, -⟩ := hfound x (hscope x hx)
    simp [hn] at hf

/-! ### The `old` values a postcondition reads -/

/-- The in-out arguments whose `old` value a postcondition of `q` reads, and their formals: the
    formal `g` at position `i` is an output and its argument there is `inout v`. -/
theorem mem_oldPairs {q : Procedure} {callArgs : List (CallArg Expression)}
    {v g : Expression.Ident} :
    (v, g) ∈ oldPairs q callArgs ↔ ∃ i : Nat, q.header.inputs.keys[i]? = some g ∧
      (CallArg.inputArgs callArgs)[i]? = some (CallArg.inoutArg v) ∧
      q.header.outputs.keys.contains g = Bool.true ∧ oldInPosts q g = Bool.true := by
  simp only [oldPairs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨param, arg⟩, hmem, hf⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
    obtain ⟨hk, ha⟩ := List.getElem?_zip_eq_some.1 hi
    cases arg with
    | inArg => simp at hf
    | outArg => simp at hf
    | inoutArg w =>
      simp only at hf
      split at hf
      · rename_i hc
        cases hf
        simp only [Bool.and_eq_true] at hc
        exact ⟨i, hk, ha, hc.1, hc.2⟩
      · cases hf
  · rintro ⟨i, hk, ha, hc, ho⟩
    refine ⟨(g, .inoutArg v), List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨hk, ha⟩⟩,
      ?_⟩
    simp only [hc, ho, Bool.and_self, ↓reduceIte]

/-- The formals of `oldPairs` are distinct when the input formals are. -/
theorem oldPairs_params_nodup {q : Procedure} {callArgs : List (CallArg Expression)}
    (hnd : q.header.inputs.keys.Nodup) : ((oldPairs q callArgs).map (·.2)).Nodup := by
  simp only [oldPairs]
  generalize CallArg.inputArgs callArgs = args
  generalize q.header.inputs.keys = ks at hnd ⊢
  induction ks generalizing args with
  | nil => simp
  | cons k ks ih =>
    cases args with
    | nil => simp
    | cons a args =>
      rw [List.nodup_cons] at hnd
      rw [List.zip_cons_cons, List.filterMap_cons]
      have hrest := ih args hnd.2
      have hsub : ∀ p ∈ ((ks.zip args).filterMap fun (param, arg) => match arg with
          | .inoutArg v => if q.header.outputs.keys.contains param && oldInPosts q param then
              some (v, param) else none
          | _ => none), p.2 ∈ ks := by
        intro p hp
        obtain ⟨⟨param, arg⟩, hmem, hf⟩ := List.mem_filterMap.1 hp
        cases arg with
        | inArg => simp at hf
        | outArg => simp at hf
        | inoutArg w =>
          simp only at hf
          split at hf
          · cases hf; exact (List.of_mem_zip hmem).1
          · cases hf
      cases a with
      | inArg => exact hrest
      | outArg => exact hrest
      | inoutArg w =>
        by_cases hc : (q.header.outputs.keys.contains k && oldInPosts q k) = Bool.true
        · simp only [hc, ↓reduceIte, List.map_cons, List.nodup_cons]
          refine ⟨fun hk => ?_, hrest⟩
          obtain ⟨p, hp, hpk⟩ := List.mem_map.1 hk
          exact hnd.1 (hpk ▸ hsub p hp)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact hrest

/-- The formals of a procedure: its input and output formals. -/
abbrev formals (q : Procedure) : List Expression.Ident :=
  q.header.inputs.keys ++ q.header.outputs.keys

/-- **No formal of a procedure that `ss` calls in `p` is a reserved name** (`isReserved`).

    The replacement of a call substitutes temporaries, which are reserved names, for the `old`
    names in the callee's postconditions, and then the call's arguments for the callee's
    formals: a temporary named like a formal would be substituted again.  When `callElim'` runs
    with `avoid` set, it names its temporaries apart from every name of the program, formals
    included (`formals_avoided`); without `avoid`, the caller must know this property, as it
    does when the program has no reserved name. -/
@[expose] def CalleeFormalsNotReserved (p : Program) (ss : Statements) : Prop :=
  ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss → ∀ proc,
    Program.Procedure.find? p ⟨n, ()⟩ = some proc → ∀ x ∈ formals proc, ¬ isReserved x

/-- The free variables the postconditions of a callee `q` with a well-formed contract read: its
    formals, and `old g` for each in-out formal `g` (`WF.WFPostProp.fvarsFormalsOrOld`). -/
theorem postExprs_fvars {p : Program} {q : Procedure} (hspec : WF.WFSpecProp p q.spec q) :
    ∀ e ∈ postExprs q, ∀ x ∈ HasFvars.getFvars (P := Expression) e,
      x ∈ formals q ∨ ∃ g ∈ q.header.getInoutParams.keys, x = CoreIdent.mkOld g.name := by
  intro e he x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  obtain ⟨l, hl⟩ := ListMap.mem_values _ c hc
  exact hspec.post_fvars (l, c) hl x hx

/-- `old g` is read by a postcondition when it is a free variable of one. -/
theorem oldInPosts_of_mem {q : Procedure} {e : Expression.Expr} (he : e ∈ postExprs q)
    {g : Expression.Ident}
    (hx : CoreIdent.mkOld g.name ∈ HasFvars.getFvars (P := Expression) e) :
    oldInPosts q g = Bool.true := by
  obtain ⟨ty, hm⟩ := Core.Expression.exists_mem_freeVars hx
  simp only [oldInPosts, List.any_eq_true]
  exact ⟨e, he, (CoreIdent.mkOld g.name, ty), hm, by simp⟩

/-- When the postconditions of `q` read `old` only of in-out formals, call elimination
    substitutes no input-only formal's `old` value. -/
theorem inputOnlyOldSubst_nil {p : Program} {q : Procedure} (hspec : WF.WFSpecProp p q.spec q)
    (hfOld : ∀ x ∈ formals q, ∀ s, x ≠ CoreIdent.mkOld s) (args : List Expression.Expr) :
    ((q.header.inputs.keys.zip args).filterMap fun (paramId, argExpr) =>
        if !q.header.outputs.keys.contains paramId && oldInPosts q paramId then
          some (CoreIdent.mkOld paramId.name, argExpr)
        else none) = [] := by
  have hscope := postExprs_fvars hspec
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨p, a⟩ hmem
  simp only
  split
  · rename_i hc
    exfalso
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    obtain ⟨hno, hin⟩ := hc
    simp only [oldInPosts, List.any_eq_true] at hin
    obtain ⟨e, he, ⟨x, ty⟩, hxm, hxe⟩ := hin
    have hxe' : x = CoreIdent.mkOld p.name := by simpa using hxe
    subst hxe'
    have hfv : CoreIdent.mkOld p.name ∈ HasFvars.getFvars (P := Expression) e := by
      show _ ∈ Lambda.LExpr.LExpr.getVars e
      rw [Lambda.getVars_eq_freeVars_idents]
      exact List.mem_map.2 ⟨_, hxm, rfl⟩
    rcases hscope e he _ hfv with hf | ⟨g, hg, hgx⟩
    · exact hfOld _ hf p.name rfl
    · have hpg : p = g := coreIdent_eq_of_name (CoreIdent.mkOld_injective hgx)
      subst hpg
      have hin := ((Procedure.Header.mem_keys_getInoutParams q.header p).1 hg).2
      simp [hin] at hno
  · rfl

/-- **The postconditions, after the call.**  For a callee `q` whose postconditions read only its
    formals and the `old` values of its in-out formals, a postcondition evaluates, with each
    `old g` replaced by its `old` temporary, each output formal by its result variable and each
    input-only formal by its argument temporary, at a store where those hold the values the
    formals and `old` names hold in the callee's final frame `σO`, as it does at `σO`. -/
theorem eval_postSubst {p : Program} {fac : Expression.Factory} {q : Procedure}
    {callArgs : List (CallArg Expression)} {as ds : List Expression.Ident}
    {oldTys : List Expression.Ty} {τ σO : CoreStore}
    (hσO : WellFormedStore σO fac)
    (hinNd : q.header.inputs.keys.Nodup) (houtNd : q.header.outputs.keys.Nodup)
    (hm : WF.ArgsMatchSignature q callArgs) (hspec : WF.WFSpecProp p q.spec q)
    (hfOld : ∀ x ∈ formals q, ∀ s, x ≠ CoreIdent.mkOld s)
    (hdsF : ∀ d ∈ ds, d ∉ formals q)
    (haslen : q.header.inputs.length ≤ as.length)
    (hlhslen : q.header.outputs.length ≤ (CallArg.getLhs callArgs).length)
    (hdslen : (oldPairs q callArgs).length ≤ ds.length)
    (htylen : (oldPairs q callArgs).length ≤ oldTys.length)
    (hlhs : ∀ (k : Nat) z y, q.header.outputs.keys[k]? = some z →
      (CallArg.getLhs callArgs)[k]? = some y → τ y = σO z)
    (hasv : ∀ (i : Nat) x a, q.header.inputs.keys[i]? = some x → x ∉ q.header.outputs.keys →
      as[i]? = some a → τ a = σO x)
    (hdsv : ∀ (k : Nat) g d, ((oldPairs q callArgs).map (·.2))[k]? = some g → ds[k]? = some d →
      τ d = σO (CoreIdent.mkOld g.name))
    (hdef : ∀ x ∈ formals q, (σO x).isSome)
    (hdefOld : ∀ g ∈ (oldPairs q callArgs).map (·.2), (σO (CoreIdent.mkOld g.name)).isSome)
    (e : Expression.Expr) (he : e ∈ postExprs q) :
    Expression.eval fac τ (Lambda.LExpr.substFvars
        (Lambda.LExpr.substFvars e (oldSubst q callArgs ds oldTys)) (postSubst q callArgs as)) =
      Expression.eval fac σO e := by
  have hscope := postExprs_fvars hspec
  -- The store the postconditions see with their formals substituted but their `old` names not.
  let σm : CoreStore := fun y => if y ∈ formals q then σO y else τ y
  have hl1 : q.header.inputs.keys.length ≤ (createTypedFvars
      (as.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2)).length := by
    rw [createTypedFvars_length, List.length_zip,
      Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length,
      ListMap.keys.length]; omega
  have hl2 : q.header.outputs.keys.length ≤ (createTypedFvars ((CallArg.getLhs callArgs).zip
      (Lambda.LMonoTySignature.toTrivialLTy q.header.outputs).unzip.2)).length := by
    rw [createTypedFvars_length, List.length_zip,
      Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length,
      ListMap.keys.length]; omega
  -- Every formal is found in the substitution of the formals, at a reference to its value.
  have hfoundPost : ∀ x ∈ formals q, ∃ r, Map.find? (postSubst q callArgs as) x = some r ∧
      Expression.eval fac τ r = σO x := by
    intro x hx
    simp only [postSubst]
    rw [Map.find?_append]
    by_cases hxo : x ∈ q.header.outputs.keys
    · obtain ⟨k, r, hk, hr, hf⟩ := Map.find?_zip_of_mem houtNd hl2 hxo
      refine ⟨r, by rw [hf], ?_⟩
      have hklt : k < (CallArg.getLhs callArgs).length := by
        have hlt := (List.getElem?_eq_some_iff.1 hk).1; simp at hlt; omega
      obtain ⟨y, hy⟩ : ∃ y, (CallArg.getLhs callArgs)[k]? = some y :=
        ⟨_, List.getElem?_eq_getElem hklt⟩
      obtain ⟨ty, hty⟩ : ∃ ty, (ListMap.values q.header.outputs)[k]? = some ty := by
        have : k < (ListMap.values q.header.outputs).length := by
          have hlt := (List.getElem?_eq_some_iff.1 hk).1; simpa [ListMap.values_length] using hlt
        exact ⟨_, List.getElem?_eq_getElem this⟩
      rw [createTypedFvars_zip_getElem? hy
        (by rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?, hty]; rfl)] at hr
      cases hr
      exact eval_createFvar_of_eq hσO (hlhs k x y hk hy) (hdef x hx) _
    · have hxi : x ∈ q.header.inputs.keys := by
        rcases List.mem_append.1 hx with h | h
        · exact h
        · exact absurd h hxo
      rw [Map.find?_zip_of_not_mem _ _ hxo]
      obtain ⟨i, r, hi, hr, hf⟩ := Map.find?_zip_of_mem hinNd hl1 hxi
      have hc : (!(ListMap.keys q.header.outputs).contains x) = Bool.true := by
        simpa [List.contains_iff_mem] using hxo
      refine ⟨r, (Map.find?_filter_key _ (fun id => !q.header.outputs.keys.contains id)
        x).trans ?_, ?_⟩
      · simp only [hc, ↓reduceIte]
        exact hf
      have hilt : i < as.length := by
        have hlt := (List.getElem?_eq_some_iff.1 hi).1; simp at hlt; omega
      obtain ⟨a, ha⟩ : ∃ a, as[i]? = some a := ⟨_, List.getElem?_eq_getElem hilt⟩
      obtain ⟨ty, hty⟩ : ∃ ty, (ListMap.values q.header.inputs)[i]? = some ty := by
        have : i < (ListMap.values q.header.inputs).length := by
          have hlt := (List.getElem?_eq_some_iff.1 hi).1; simpa [ListMap.values_length] using hlt
        exact ⟨_, List.getElem?_eq_getElem this⟩
      rw [createTypedFvars_zip_getElem? ha
        (by rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?, hty]; rfl)] at hr
      cases hr
      exact eval_createFvar_of_eq hσO (hasv i x a hi hxo ha) (hdef x hx) _
  -- Only formals are found in it.
  have hkeysPost : ∀ x r, Map.find? (postSubst q callArgs as) x = some r → x ∈ formals q := by
    intro x r h
    simp only [postSubst] at h
    rw [Map.find?_append] at h
    cases h1 : Map.find? (q.header.outputs.keys.zip (createTypedFvars ((CallArg.getLhs callArgs).zip
        (Lambda.LMonoTySignature.toTrivialLTy q.header.outputs).unzip.2))) x with
    | some r' =>
      have hmem := Map.keys_eq_map_fst _ ▸ Map.find?_mem_keys _ h1
      rw [List.map_fst_zip (by omega)] at hmem
      exact List.mem_append_right _ hmem
    | none =>
      rw [h1] at h
      have hmem := Map.keys_eq_map_fst _ ▸ Map.find?_mem_keys _ h
      have hsub := List.mem_map.1 hmem
      obtain ⟨⟨k, v⟩, hkv, rfl⟩ := hsub
      have hfst := (List.of_mem_zip (List.mem_filter.1 hkv).1).1
      exact List.mem_append_left _ hfst
  -- Substituting the formals: the result evaluates at `τ` as the expression does at `σm`.
  have step1 : ∀ e1 : Expression.Expr,
      Expression.eval fac τ (Lambda.LExpr.substFvars e1 (postSubst q callArgs as)) =
        Expression.eval fac σm e1 := by
    intro e1
    refine Core.Expression.eval_substFvars_of_lookup e1 _ (fun x _ r hr => ?_) (fun x _ hn => ?_)
    · have hxf := hkeysPost x r hr
      obtain ⟨r', hf, hev⟩ := hfoundPost x hxf
      cases hr.symm.trans hf
      simp only [σm, hxf, ↓reduceIte]
      exact ⟨hdef x hxf, hev⟩
    · have hxf : x ∉ formals q := fun hxf => by
        obtain ⟨r', hf, -⟩ := hfoundPost x hxf
        rw [hn] at hf; cases hf
      simp only [σm, hxf, ↓reduceIte]
  -- The substitution of the `old` names.
  have hold0 := inputOnlyOldSubst_nil hspec hfOld (typedInputExprs q.header.inputs callArgs)
  let oldKeys := (oldPairs q callArgs).map fun p => CoreIdent.mkOld p.2.name
  have hfindOld : ∀ x, Map.find? (oldSubst q callArgs ds oldTys) x =
      Map.find? (oldKeys.zip (createTypedFvars (ds.zip oldTys))) x := by
    intro x
    simp only [oldSubst, hold0]
    rw [createOldVarsSubst_eq]
    refine (Map.find?_append _ _ x).trans ?_
    cases Map.find? (oldKeys.zip (createTypedFvars (ds.zip oldTys))) x <;> rfl
  have hparamsNd := oldPairs_params_nodup (callArgs := callArgs) hinNd
  have hkeysNd : oldKeys.Nodup := by
    have : oldKeys = ((oldPairs q callArgs).map (·.2)).map fun g => CoreIdent.mkOld g.name := by
      simp [oldKeys, List.map_map]
    rw [this]
    exact List.pairwise_map.2 (hparamsNd.imp fun hne heq =>
      hne (coreIdent_eq_of_name (CoreIdent.mkOld_injective heq)))
  have hl3 : oldKeys.length ≤ (createTypedFvars (ds.zip oldTys)).length := by
    rw [createTypedFvars_length, List.length_zip]; simp [oldKeys]; omega
  -- Each `old` name of an in-out formal whose `old` value is read is found, at a reference to
  -- its temporary.
  have hfoundOld : ∀ (k : Nat) g, ((oldPairs q callArgs).map (·.2))[k]? = some g →
      ∃ r, Map.find? (oldSubst q callArgs ds oldTys) (CoreIdent.mkOld g.name) = some r ∧
        Expression.eval fac σm r = σO (CoreIdent.mkOld g.name) := by
    intro k g hk
    have hkk : oldKeys[k]? = some (CoreIdent.mkOld g.name) := by
      simp only [oldKeys]
      rw [List.getElem?_map]
      rw [List.getElem?_map] at hk
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hk
      simp [hp]
    obtain ⟨r, hr, hf⟩ := Map.find?_zip_getElem? _ _ hkeysNd hl3 hkk
    refine ⟨r, (hfindOld _).trans hf, ?_⟩
    have hklt : k < ds.length := by
      have hlt := (List.getElem?_eq_some_iff.1 hk).1; simp at hlt; omega
    have hklt' : k < oldTys.length := by
      have hlt := (List.getElem?_eq_some_iff.1 hk).1; simp at hlt; omega
    obtain ⟨d, hd⟩ : ∃ d, ds[k]? = some d := ⟨_, List.getElem?_eq_getElem hklt⟩
    obtain ⟨ty, hty⟩ : ∃ ty, oldTys[k]? = some ty := ⟨_, List.getElem?_eq_getElem hklt'⟩
    rw [createTypedFvars_zip_getElem? hd hty] at hr
    cases hr
    have hgm : g ∈ (oldPairs q callArgs).map (·.2) := List.mem_of_getElem? hk
    refine eval_createFvar_of_eq hσO ?_ (hdefOld g hgm) _
    have hdf : d ∉ formals q := hdsF d (List.mem_of_getElem? hd)
    simp only [σm, hdf, ↓reduceIte]
    exact hdsv k g d hk hd
  -- Only `old` names of such formals are found.
  have hkeysOld : ∀ x r, Map.find? (oldSubst q callArgs ds oldTys) x = some r →
      ∃ (k : Nat) (g : Expression.Ident), ((oldPairs q callArgs).map (·.2))[k]? = some g ∧
        x = CoreIdent.mkOld g.name := by
    intro x r h
    rw [hfindOld] at h
    have hm' := Map.keys_eq_map_fst _ ▸ Map.find?_mem_keys _ h
    rw [List.map_fst_zip hl3] at hm'
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm'
    simp only [oldKeys, List.getElem?_map] at hk
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact ⟨k, p.2, by simp [List.getElem?_map, hp], rfl⟩
  -- Substituting the `old` names: the result evaluates at `σm` as `e` does at `σO`.
  have step2 : Expression.eval fac σm (Lambda.LExpr.substFvars e (oldSubst q callArgs ds oldTys)) =
      Expression.eval fac σO e := by
    refine Core.Expression.eval_substFvars_of_lookup e _ (fun x _ r hr => ?_) (fun x hx hn => ?_)
    · obtain ⟨k, g, hk, rfl⟩ := hkeysOld x r hr
      obtain ⟨r', hf, hev⟩ := hfoundOld k g hk
      cases hr.symm.trans hf
      exact ⟨hdefOld g (List.mem_of_getElem? hk), hev⟩
    · rcases hscope e he x hx with hxf | ⟨g, hg, rfl⟩
      · show (if x ∈ formals q then σO x else τ x) = σO x
        simp only [hxf, ↓reduceIte]
      · exfalso
        -- `g` is an in-out formal whose `old` value `e` reads, so its `old` name is found.
        obtain ⟨hgi, hgo⟩ := (Procedure.Header.mem_keys_getInoutParams q.header g).1 hg
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hgi
        have hilt : i < (CallArg.inputArgs callArgs).length := by
          rw [Calls.inputArgs_length_eq]
          have : (CallArg.getInputExprs callArgs).length = q.header.inputs.keys.length := by
            rw [hm.inputCount, ListMap.keys.length]
          exact this ▸ (List.getElem?_eq_some_iff.1 hi).1
        obtain ⟨a, ha⟩ : ∃ a, (CallArg.inputArgs callArgs)[i]? = some a :=
          ⟨_, List.getElem?_eq_getElem hilt⟩
        have hia := hm.inputsMatch (g, a)
          (List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨hi, ha⟩⟩)
        obtain ⟨k, hidx⟩ : ∃ k, q.header.outputs.keys.idxOf? g = some k := by
          cases h : q.header.outputs.keys.idxOf? g with
          | none => exact absurd hgo (List.idxOf?_eq_none_iff.1 h)
          | some k => exact ⟨k, rfl⟩
        simp only [WF.inputArgMatches, hidx] at hia
        cases a with
        | inArg _ => simp at hia
        | outArg _ => simp at hia
        | inoutArg v =>
          have hmem : (v, g) ∈ oldPairs q callArgs := mem_oldPairs.2 ⟨i, hi, ha,
            by simpa [List.contains_iff_mem] using hgo, oldInPosts_of_mem he hx⟩
          obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.1
            (List.mem_map.2 ⟨_, hmem, rfl⟩ : g ∈ (oldPairs q callArgs).map (·.2))
          obtain ⟨r, hf, -⟩ := hfoundOld k' g hk'
          rw [hn] at hf
          cases hf
  rw [step1, step2]

/-! ### The `init`s of the temporaries -/

/-- **The `init`s of the temporaries.**  From a target store `σt` related to the caller's store
    `σs`, where the temporaries are unbound, the `init`s of the argument, output and `old`
    temporaries of a call run, binding each argument temporary to the value its input formal
    holds in the callee's entry frame `σAO` and each `old` temporary to the value its in-out
    formal holds there, and changing nothing but the temporaries. -/
theorem initCmds_run (π : String → Option Procedure) {fac : Expression.Factory}
    (hvar : WellFormedSemanticEvalVar (P := Expression) fac)
    {q : Procedure} {callArgs : List (CallArg Expression)} {md : Imperative.MetaData Expression}
    {as os ds : List Expression.Ident} {oldTys : List Expression.Ty}
    (holdTys : List.Rel₂ (fun param ty => ∃ m, q.header.inputs.find? param = some m ∧
      ty = Lambda.LTy.forAll [] m) ((oldPairs q callArgs).map (·.2)) oldTys)
    (haslen : as.length = (typedInputExprs q.header.inputs callArgs).length)
    (hoslen : os.length = (CallArg.getLhs callArgs).length)
    (hdslen : ds.length = (oldPairs q callArgs).length)
    {σs σt σAO : CoreStore} (hentry : CallEntry fac σs q callArgs σAO)
    (hσs : WellFormedStore σs fac) (hσt : WellFormedStore σt fac)
    (hσAO : WellFormedStore σAO fac) (hrel : StoreRel σs σt)
    (hnd : (as ++ os ++ ds).Nodup) (htmp : ∀ t ∈ as ++ os ++ ds, isReserved t ∧ σt t = none)
    (hargs : ∀ x ∈ (Calls.getInputExprs callArgs).flatMap (HasFvars.getFvars (P := Expression)) ++
      CallArg.getLhs callArgs, ¬ isReserved x)
    (hm : WF.ArgsMatchSignature q callArgs) (houtNd : q.header.outputs.keys.Nodup)
    (hold : q.header.oldNamesFresh)
    (hin : Hoare.Procedure.inputAsPredicate q ⟨σAO, fac⟩)
    (hout : Hoare.Procedure.outputAsPredicate q ⟨σAO, fac⟩) :
    ∃ τ, CmdsRun (EvalCommandE π) fac σt (initCmds q callArgs md as os ds oldTys) [] τ [] ∧
      (∀ y, y ∉ as ++ os ++ ds → τ y = σt y) ∧
      (∀ (i : Nat) x a, q.header.inputs.keys[i]? = some x → as[i]? = some a → τ a = σAO x) ∧
      (∀ (k : Nat) g d, ((oldPairs q callArgs).map (·.2))[k]? = some g → ds[k]? = some d →
        τ d = σAO g) := by
  -- Lengths.
  have htyLen := typedInputExprs_length hm
  have hTin := Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length q.header.inputs
  have hTout := Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length q.header.outputs
  have hlhsLen := hm.resultCount
  have holdLen : oldTys.length = (oldPairs q callArgs).length := by
    have hlen := holdTys.length_eq; simp only [List.length_map] at hlen; omega
  -- The variables the call reads are not temporaries.
  have hinTmp : ∀ ge ∈ Calls.getInputExprs callArgs, ∀ y ∈ HasFvars.getFvars (P := Expression) ge,
      ¬ isReserved y := fun ge hge y hy =>
    hargs y (List.mem_append_left _ (List.mem_flatMap.2 ⟨ge, hge, hy⟩))
  have hlhsTmp : ∀ y ∈ CallArg.getLhs callArgs, ¬ isReserved y := fun y hy =>
    hargs y (List.mem_append_right _ hy)
  let ref : (Expression.Ident × Expression.Ty) × Expression.Ident →
      (Expression.Ident × Expression.Ty) × Expression.Expr :=
    fun t => (t.1, createFvar t.2 t.1.2.toMonoType?)
  let argT := (as.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2).zip
    (typedInputExprs q.header.inputs callArgs)
  let outT := ((os.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.outputs).unzip.2).zip
    (CallArg.getLhs callArgs)).map ref
  let oldT := ((ds.zip oldTys).zip ((oldPairs q callArgs).map (·.1))).map ref
  have hcmds : initCmds q callArgs md as os ds oldTys =
      createInitCmds (argT ++ outT ++ oldT) md := by
    simp only [initCmds, createInitVarCmds_eq, createInitCmds, List.map_append]
    rfl
  have hzz : ∀ {γ δ : Type} (xs : List Expression.Ident) (ys : List γ) (zs : List δ),
      xs.length ≤ ys.length → xs.length ≤ zs.length →
      ((xs.zip ys).zip zs).map (fun t => t.1.1) = xs := by
    intro _ _ xs ys zs h1 h2
    show List.map (Prod.fst ∘ Prod.fst) _ = xs
    rw [← List.map_map, List.map_fst_zip (by simp; omega),
      List.map_fst_zip h1]
  have hnames : (argT ++ outT ++ oldT).map (fun t => t.1.1) = as ++ os ++ ds := by
    simp only [List.map_append, argT, outT, oldT, List.map_map]
    rw [show ((fun t : (Expression.Ident × Expression.Ty) × Expression.Expr => t.1.1) ∘ ref) =
      fun t => t.1.1 from rfl, hzz _ _ _ (by omega) (by omega), hzz _ _ _ (by omega) (by omega),
      hzz _ _ _ (by omega) (by simp only [List.length_map]; omega)]
  -- The argument temporaries: the input formal at their position holds their expression's value.
  have hArg : ∀ (i : Nat) (t : (Expression.Ident × Expression.Ty) × Expression.Expr),
      argT[i]? = some t → ∃ x v, q.header.inputs.keys[i]? = some x ∧ σAO x = some v ∧
        Expression.eval fac σt t.2 = some v ∧ HasVal.valueOfTy fac v t.1.2 ∧
        ∀ y ∈ HasFvars.getFvars (P := Expression) t.2, ¬ isReserved y := by
    rintro i ⟨⟨a, ty⟩, e⟩ ht
    obtain ⟨h1, he⟩ := List.getElem?_zip_eq_some.1 ht
    obtain ⟨-, hty⟩ := List.getElem?_zip_eq_some.1 h1
    rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?] at hty
    obtain ⟨ity, hity, rfl⟩ := Option.map_eq_some_iff.1 hty
    rw [Transform.typedInputExprs_getElem?] at he
    obtain ⟨⟨arg, ity'⟩, hz, harg⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨harg_i, hity'⟩ := List.getElem?_zip_eq_some.1 hz
    obtain rfl : ity = ity' := Option.some.inj (hity.symm.trans hity')
    obtain ⟨x, hx⟩ := ListMap.toList_getElem?_of_values hity
    obtain ⟨e', v, he', hσx, hev⟩ := callEntry_input_slot hentry hold hσs hx harg_i
    rw [harg] at he'
    cases he'
    have hfv : ∀ y ∈ HasFvars.getFvars (P := Expression) e, ¬ isReserved y := by
      obtain ⟨ge, hge, hfe⟩ := Transform.typedInputArgExpr_fvars harg
      have hgi : (Calls.getInputExprs callArgs)[i]? = some ge := by
        rw [Calls.getInputExprs_getElem?, harg_i]; exact hge
      rw [hfe]
      exact hinTmp ge (List.mem_of_getElem? hgi)
    obtain ⟨v', hv', hvt⟩ := hin x ity (List.mem_of_getElem? hx)
    have hv'' : σAO x = some v' := hv'
    rw [hσx] at hv''
    cases hv''
    exact ⟨x, v, (ListMap.keys_values_getElem?_of_toList hx).1, hσx,
      by rw [hrel.eval_eq fac hfv]; exact hev,
      Hoare.Procedure.valueOfTy_of_valueHasType (hσAO x v hσx) hvt, hfv⟩
  -- The output temporaries: their expression evaluates to a value of their type.
  have hOut : ∀ (j : Nat) (t : (Expression.Ident × Expression.Ty) × Expression.Expr),
      outT[j]? = some t → ∃ v, Expression.eval fac σt t.2 = some v ∧
        HasVal.valueOfTy fac v t.1.2 ∧
        ∀ y ∈ HasFvars.getFvars (P := Expression) t.2, ¬ isReserved y := by
    intro j t ht
    rw [List.getElem?_map] at ht
    obtain ⟨⟨⟨o, ty⟩, y⟩, h0, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨h1, hy⟩ := List.getElem?_zip_eq_some.1 h0
    obtain ⟨-, hty⟩ := List.getElem?_zip_eq_some.1 h1
    rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?] at hty
    obtain ⟨oty, hoty, rfl⟩ := Option.map_eq_some_iff.1 hty
    obtain ⟨z, hz⟩ := ListMap.toList_getElem?_of_values hoty
    have hzk := (ListMap.keys_values_getElem?_of_toList hz).1
    have hσz := callEntry_output_slot hentry hold hσs hm houtNd hzk hy
    obtain ⟨v, hv, hvt⟩ := hout z oty (List.mem_of_getElem? hz)
    have hv' : σAO z = some v := hv
    have hyT := hlhsTmp y (List.mem_of_getElem? hy)
    refine ⟨v, ?_, Hoare.Procedure.valueOfTy_of_valueHasType (hσAO z v hv') hvt, ?_⟩
    · show Expression.eval fac σt (createFvar y _) = some v
      unfold createFvar
      rw [Core.eval_fvar_of_wellFormedStore hσt, (hrel y).1 hyT, ← hσz, hv']
    · intro w hw
      have hw' : w ∈ [y] := hw
      rw [List.mem_singleton] at hw'
      exact hw' ▸ hyT
  -- The `old` temporaries: the in-out formal at their position holds their expression's value.
  have hOld : ∀ (k : Nat) (t : (Expression.Ident × Expression.Ty) × Expression.Expr),
      oldT[k]? = some t → ∃ g v, ((oldPairs q callArgs).map (·.2))[k]? = some g ∧
        σAO g = some v ∧ Expression.eval fac σt t.2 = some v ∧ HasVal.valueOfTy fac v t.1.2 ∧
        ∀ y ∈ HasFvars.getFvars (P := Expression) t.2, ¬ isReserved y := by
    intro k t ht
    rw [List.getElem?_map] at ht
    obtain ⟨⟨⟨d, ty⟩, vk⟩, h0, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨h1, hvk⟩ := List.getElem?_zip_eq_some.1 h0
    obtain ⟨-, hty⟩ := List.getElem?_zip_eq_some.1 h1
    rw [List.getElem?_map] at hvk
    obtain ⟨⟨vk', g⟩, hp, hpv⟩ := Option.map_eq_some_iff.1 hvk
    simp only at hpv
    subst hpv
    have hg : ((oldPairs q callArgs).map (·.2))[k]? = some g := by
      rw [List.getElem?_map, hp]; rfl
    obtain ⟨m, hfm, rfl⟩ := holdTys.get? k hg hty
    obtain ⟨i, hgi, hai, -, -⟩ := mem_oldPairs.1 (List.mem_of_getElem? hp)
    obtain ⟨ity, hx⟩ := ListMap.toList_getElem?_of_keys hgi
    obtain ⟨e, v, he, hσg, hev⟩ := callEntry_input_slot hentry hold hσs hx hai
    simp only [typedInputArgExpr, Option.some.injEq] at he
    subst he
    obtain ⟨v', hv', hvt⟩ := hin g m (ListMap.mem_toList_of_find? hfm)
    have hv'' : σAO g = some v' := hv'
    rw [hσg] at hv''
    cases hv''
    have hvkT : ¬ isReserved vk' := by
      have hgi' : (Calls.getInputExprs callArgs)[i]? = some (HasFvar.mkFvar vk') := by
        rw [Calls.getInputExprs_getElem?, hai]; rfl
      exact hinTmp _ (List.mem_of_getElem? hgi') vk' (by show vk' ∈ [vk']; simp)
    refine ⟨g, v, hg, hσg, ?_, Hoare.Procedure.valueOfTy_of_valueHasType (hσAO g v hσg) hvt, ?_⟩
    · show Expression.eval fac σt (createFvar vk' _) = some v
      unfold createFvar at hev ⊢
      rw [Core.eval_fvar_of_wellFormedStore hσt, (hrel vk').1 hvkT]
      rw [Core.eval_fvar_of_wellFormedStore hσs] at hev
      exact hev
    · intro w hw
      have hw' : w ∈ [vk'] := hw
      rw [List.mem_singleton] at hw'
      exact hw' ▸ hvkT
  -- Run the `init`s.
  have hnamesTmp : ∀ y, ¬ isReserved y → y ∉ (argT ++ outT ++ oldT).map (fun t => t.1.1) := by
    intro y hy hm'
    rw [hnames] at hm'
    exact hy (htmp y hm').1
  have hval : ∀ t ∈ argT ++ outT ++ oldT, ∃ v, Expression.eval fac σt t.2 = some v ∧
      HasVal.valueOfTy fac v t.1.2 ∧ ∀ y ∈ HasFvars.getFvars (P := Expression) t.2,
        y ∉ (argT ++ outT ++ oldT).map (fun t => t.1.1) := by
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
      obtain ⟨_, v, -, -, hev, hty, hfv⟩ := hArg i t hi
      exact ⟨v, hev, hty, fun y hy => hnamesTmp y (hfv y hy)⟩
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
      obtain ⟨v, hev, hty, hfv⟩ := hOut j t hj
      exact ⟨v, hev, hty, fun y hy => hnamesTmp y (hfv y hy)⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ht
      obtain ⟨_, v, -, -, hev, hty, hfv⟩ := hOld k t hk
      exact ⟨v, hev, hty, fun y hy => hnamesTmp y (hfv y hy)⟩
  obtain ⟨τ, hrun, hfr, hvals⟩ := createInitCmds_run' π hvar md (argT ++ outT ++ oldT) σt
    (by rw [hnames]; exact hnd) (fun x hx => (htmp x (by rw [hnames] at hx; exact hx)).2) hval
  refine ⟨τ, hcmds ▸ hrun, fun y hy => hfr y (by rw [hnames]; exact hy), ?_, ?_⟩
  · intro i x a hx ha
    have hilt : i < as.length := (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨ty, hty⟩ : ∃ ty,
        (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2[i]? = some ty :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨e, he⟩ : ∃ e, (typedInputExprs q.header.inputs callArgs)[i]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hat : argT[i]? = some ((a, ty), e) :=
      List.getElem?_zip_eq_some.2 ⟨List.getElem?_zip_eq_some.2 ⟨ha, hty⟩, he⟩
    obtain ⟨x', v, hx', hσx, hev, -, -⟩ := hArg i _ hat
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    rw [hvals _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? hat))),
      hσx]
    exact hev
  · intro k g d hg hd
    have hklt : k < ds.length := (List.getElem?_eq_some_iff.1 hd).1
    obtain ⟨ty, hty⟩ : ∃ ty, oldTys[k]? = some ty := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨vk, hvk⟩ : ∃ vk, ((oldPairs q callArgs).map (·.1))[k]? = some vk :=
      ⟨_, List.getElem?_eq_getElem (by simp only [List.length_map]; omega)⟩
    have hot : oldT[k]? = some (ref ((d, ty), vk)) := by
      have h1 : (ds.zip oldTys)[k]? = some (d, ty) := List.getElem?_zip_eq_some.2 ⟨hd, hty⟩
      have h2 : ((ds.zip oldTys).zip ((oldPairs q callArgs).map (·.1)))[k]? =
          some ((d, ty), vk) := List.getElem?_zip_eq_some.2 ⟨h1, hvk⟩
      simp only [oldT]
      rw [List.getElem?_map, h2]
      rfl
    obtain ⟨g', v, hg', hσg, hev, -, -⟩ := hOld k _ hot
    obtain rfl : g' = g := Option.some.inj (hg'.symm.trans hg)
    rw [hvals _ (List.mem_append_right _ (List.mem_of_getElem? hot)), hσg]
    exact hev

/-- The expression of a postcondition of `q` is among its postcondition expressions. -/
theorem mem_postExprs {q : Procedure} {lc : CoreLabel × Procedure.Check}
    (h : lc ∈ q.spec.postconditions.toList) : lc.2.expr ∈ postExprs q := by
  have hv : lc.2 ∈ q.spec.postconditions.values := by
    rw [ListMap.values_eq_map_snd]
    exact List.mem_map.2 ⟨lc, h, rfl⟩
  exact List.mem_map.2 ⟨lc.2, hv, rfl⟩

/-- A postcondition expression of `q` is the expression of a postcondition of `q`. -/
theorem exists_of_mem_postExprs {q : Procedure} {e : Expression.Expr} (h : e ∈ postExprs q) :
    ∃ lc ∈ q.spec.postconditions.toList, lc.2.expr = e := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  rw [ListMap.values_eq_map_snd] at hc
  obtain ⟨lc, hlc, rfl⟩ := List.mem_map.1 hc
  exact ⟨lc, hlc, rfl⟩

/-- A formal of `q` holds a value in an entry frame typing the formals. -/
theorem formals_isSome {q : Procedure} {ρ : Imperative.Env Expression}
    (hin : Hoare.Procedure.inputAsPredicate q ρ) (hout : Hoare.Procedure.outputAsPredicate q ρ) :
    ∀ x ∈ formals q, (ρ.store x).isSome := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨ty, hty⟩ := ListMap.toList_getElem?_of_keys hi
    obtain ⟨v, hv, -⟩ := hin x ty (List.mem_of_getElem? hty)
    rw [hv]; rfl
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨ty, hty⟩ := ListMap.toList_getElem?_of_keys hi
    obtain ⟨v, hv, -⟩ := hout x ty (List.mem_of_getElem? hty)
    rw [hv]; rfl

/-- **The preconditions, replayed.**  Events that give, for each precondition of `pre` in order,
    an assertion, when it is not `free`, and then an assumption, at `τ`, of an expression of the
    value the precondition has at `σ`, are related to a call's precondition events at `σ`
    (`Calls.preconditionEvents`), which have the same shape, by
    `Trace.ImpliesReachabilityAndAssertValidityPerWorld`. -/
theorem preconditionEvents_replay {F : Lambda.Factory CoreLParams} {fac : Expression.Factory}
    (hF : fac.factory = F) {τ σ : CoreStore} (md : Imperative.MetaData Expression)
    {f : CoreLabel × Procedure.Check → Expression.Expr}
    {g : CoreLabel × Procedure.Check → Imperative.MetaData Expression}
    (pre : ListMap CoreLabel Procedure.Check) {evss : List (Trace Expression)}
    (h : List.Rel₂ (fun a (evs : Trace Expression) => ∃ l l' m,
        evs = (if a.2.attr = .Default then [.assert ⟨fac, τ, l, f a, g a⟩] else []) ++
          [.assume ⟨fac, τ, l', f a, m⟩]) pre evss)
    (heq : ∀ a ∈ pre.toList, Expression.eval fac τ (f a) = Expression.eval fac σ a.2.expr) :
    Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F)
      (Calls.preconditionEvents fac σ md pre) evss.flatten := by
  induction pre generalizing evss with
  | nil =>
    cases h
    exact Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _
  | cons lc pre ih =>
    obtain ⟨l, c⟩ := lc
    obtain _ | ⟨⟨l₁, l₁', m, rfl⟩, hrest⟩ := h
    have h₁ := heq (l, c) List.mem_cons_self
    have hcons : Calls.preconditionEvents fac σ md ((l, c) :: pre) =
        ((if c.attr = .Default then
            [Event.assert ⟨fac, σ, l, c.expr, c.md.setCallSiteFileRange md⟩] else []) ++
          [Event.assume ⟨fac, σ, l, c.expr, c.md⟩]) ++
          Calls.preconditionEvents fac σ md pre := rfl
    rw [hcons, List.flatten_cons]
    refine Trace.ImpliesReachabilityAndAssertValidityPerWorld.append
      (impliesReachabilityAndAssertValidityPerWorld_of_sameEval ?_)
      (ih hrest fun a ha => heq a (List.mem_cons_of_mem _ ha))
    by_cases hattr : c.attr = .Default
    · rw [ite_eq_left hattr, ite_eq_left (show (l, c).2.attr = .Default from hattr)]
      exact .cons ⟨hF, rfl, h₁⟩ (.cons ⟨hF, rfl, h₁⟩ .nil)
    · rw [ite_eq_right hattr, ite_eq_right (show ¬ (l, c).2.attr = .Default from hattr)]
      exact .cons ⟨hF, rfl, h₁⟩ .nil

/-- **The replacement replays a contract call.**  A run of the call `call n(callArgs)` with
    metadata `md` to the callee instance `q` under the contract semantics, from the caller's
    store `σs` through the callee's entry frame `σAO` and its havoc `σO` of the outputs to `σs'`,
    is replayed by the commands `cs` call elimination replaces the call with, from a target
    store `σt` related to `σs`: the run ends in a store related to `σs'`, and the contract's
    precondition events at `σAO` (`Calls.preconditionEvents`) followed by its assumptions of the
    postconditions at `σO` are related to its events by
    `Trace.ImpliesReachabilityAndAssertValidityPerWorld`: the replacement asserts each non-`free`
    precondition and assumes each precondition, in order, as the call does
    (`preconditionEvents_replay`).

    The premises: the temporaries `as`, `os`, `ds` are distinct temporaries unbound in `σt`;
    neither the call's arguments nor its result variables are temporaries, the temporaries `ds`
    that hold the `old` values are not formals, and no formal is an `old` name; the call matches
    the callee's signature, whose input and output formals are each distinct and whose `old`
    names are fresh; the contract is well formed (`WF.WFSpecProp`: the preconditions read only
    formals, and the postconditions only formals and the `old` names of in-out formals); the
    entry frame types the formals (as the contract semantics' entry condition provides). -/
theorem contractCall_replay (π : String → Option Procedure) {F : Lambda.Factory CoreLParams}
    {fac : Expression.Factory} (hF : fac.factory = F)
    (hwf : WellFormedSemanticEval (P := Expression) fac)
    {q : Procedure} {opq : Bool} {callArgs : List (CallArg Expression)}
    {md : Imperative.MetaData Expression} {as os ds : List Expression.Ident} {cs : List Command}
    (hrep : Replaces q opq callArgs md as os ds cs)
    {σs σt σs' σAO σO : CoreStore}
    (hentry : CallEntry fac σs q callArgs σAO)
    (hhavoc : HavocVars fac σAO (ProcedureHeader.outputParams (P := Expression) q.header) σO)
    (hexit : CallExit fac σs q callArgs σO σs')
    (hσs : WellFormedStore σs fac) (hσt : WellFormedStore σt fac) (hrel : StoreRel σs σt)
    (hnd : (as ++ os ++ ds).Nodup) (htmp : ∀ t ∈ as ++ os ++ ds, isReserved t ∧ σt t = none)
    (hargs : ∀ x ∈ (Calls.getInputExprs callArgs).flatMap (HasFvars.getFvars (P := Expression)) ++
      CallArg.getLhs callArgs, ¬ isReserved x)
    (hm : WF.ArgsMatchSignature q callArgs) (hinNd : q.header.inputs.keys.Nodup)
    (houtNd : q.header.outputs.keys.Nodup) (hold : q.header.oldNamesFresh)
    (hdsF : ∀ d ∈ ds, d ∉ formals q) (hfOld : ∀ x ∈ formals q, ∀ s, x ≠ CoreIdent.mkOld s)
    {p : Program} (hspec : WF.WFSpecProp p q.spec q)
    (hin : Hoare.Procedure.inputAsPredicate q ⟨σAO, fac⟩)
    (hout : Hoare.Procedure.outputAsPredicate q ⟨σAO, fac⟩) :
    ∃ σt' evs', CmdsRun (EvalCommandE π) fac σt cs evs' σt' [] ∧ StoreRel σs' σt' ∧
      Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F)
        (Calls.preconditionEvents fac σAO md q.spec.preconditions ++
          Calls.assumeEvents fac σO (Calls.checksAtCall md q.spec.postconditions)) evs' := by
  obtain ⟨oldTys, asserts, assumes, amd, holdTys, haslen, hoslen, hdslen, hasserts, hassumes,
    rfl⟩ := hrep
  -- The callee's entry frame and its havoc hold only values.
  have hσAO : WellFormedStore σAO fac := by
    obtain ⟨ins, outs, hev, hrd, hfr⟩ := hentry
    obtain ⟨-, -, rfl⟩ := Imperative.Calls.callEntryStore_of_initCallFrame q ins outs _ hfr
    exact Imperative.Calls.wellFormedStore_callEntryStore q ins outs
      (evalExpressions_values hwf.val hσs hev) (readValues_values hrd)
  have hσO := HavocVars.wellFormedStore hhavoc hσAO
  -- Lengths.
  have htyLen := typedInputExprs_length hm
  have hlhsLen := hm.resultCount
  have holdLen : oldTys.length = (oldPairs q callArgs).length := by
    have hlen := holdTys.length_eq; simp only [List.length_map] at hlen; omega
  -- Names.
  have hlhsTmp : ∀ y ∈ CallArg.getLhs callArgs, ¬ isReserved y := fun y hy =>
    hargs y (List.mem_append_right _ hy)
  have hasTmp : ∀ a ∈ as, isReserved a := fun a ha =>
    (htmp a (List.mem_append_left _ (List.mem_append_left _ ha))).1
  have hdsTmp : ∀ d ∈ ds, isReserved d := fun d hd => (htmp d (List.mem_append_right _ hd)).1
  have hnotTmp : ∀ y, ¬ isReserved y → y ∉ as ++ os ++ ds := fun y hy h => hy (htmp y h).1
  have hdefAO := formals_isSome hin hout
  -- 1. The `init`s.
  obtain ⟨τ1, hrun1, hfr1, hargv, holdv⟩ := initCmds_run π (md := md) hwf.var holdTys haslen
    hoslen hdslen hentry hσs hσt hσAO hrel hnd htmp hargs hm houtNd hold hin hout
  have hτ1lhs : ∀ y ∈ CallArg.getLhs callArgs, τ1 y = σs y := fun y hy => by
    rw [hfr1 y (hnotTmp y (hlhsTmp y hy))]
    exact (hrel y).1 (hlhsTmp y hy)
  -- 2. The assertions of the non-`free` preconditions and the assumptions of all of them.
  obtain ⟨aevss, hrunA, haevs⟩ := cmdsRun_assertAssumes π fac τ1
    (fun lc : CoreLabel × Procedure.Check => lc.2.attr = .Default)
    (fun lc : CoreLabel × Procedure.Check =>
      Lambda.LExpr.substFvars lc.2.expr (preSubst q callArgs as))
    (fun lc => (lc.2.md.setCallSiteFileRange md).markGenerated CallElim.generatedMark) hasserts
  have hApre := preconditionEvents_replay hF (σ := σAO) md q.spec.preconditions haevs
    (fun lc hlc => eval_preSubst hσAO hinNd houtNd (by omega) (by omega) hargv
      (fun k z y hz hy => by
        rw [hτ1lhs y (List.mem_of_getElem? hy)]
        exact (callEntry_output_slot hentry hold hσs hm houtNd hz hy).symm)
      hdefAO lc.2.expr (hspec.pre_fvars lc hlc))
  -- 3. The havocs.
  obtain ⟨hlhsNd, outVals, hread, hups, htys⟩ := hexit
  obtain ⟨τ3, hrunH, hfrH, hlhsH⟩ := createHavocCmds_run π hwf.var md hups τ1 htys hlhsNd hτ1lhs
  have hrel' : StoreRel σs' τ3 := by
    intro x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_cases hxl : x ∈ CallArg.getLhs callArgs
      · exact hlhsH x hxl
      · rw [(hfrH x hxl).1, (hfrH x hxl).2, hfr1 x (hnotTmp x hx), (hrel x).1 hx]
    · have hxl : x ∉ CallArg.getLhs callArgs := fun h => hlhsTmp x h hx
      rw [(hfrH x hxl).2]
      exact (hrel x).2 hx
  have hτ3 : ∀ t, isReserved t → τ3 t = τ1 t := fun t ht =>
    (hfrH t fun h => hlhsTmp t h ht).1
  -- 4. The assumptions.
  have hrunIAH := (hrun1.append hrunA).append hrunH
  rcases hassumes with hassumes | ⟨hposts, -, -, l, rfl⟩
  · obtain ⟨uevs, hrunU, huevs⟩ := cmdsRun_assumes π fac τ3
      (fun lc : CoreLabel × Procedure.Check => Lambda.LExpr.substFvars
        (Lambda.LExpr.substFvars lc.2.expr (oldSubst q callArgs ds oldTys))
        (postSubst q callArgs as))
      amd hassumes
    -- The `old` values the postconditions read, in `σO`.
    have hσOold : ∀ g ∈ (oldPairs q callArgs).map (·.2),
        σO (CoreIdent.mkOld g.name) = σAO g := by
      intro g hg
      obtain ⟨⟨v, g'⟩, hp, rfl⟩ := List.mem_map.1 hg
      obtain ⟨i, hgi, -, hgo, -⟩ := mem_oldPairs.1 hp
      have hgi' := List.mem_of_getElem? hgi
      have hgo' : g' ∈ q.header.outputs.keys := by simpa [List.contains_iff_mem] using hgo
      have hio : g' ∈ q.header.getInoutParams.keys :=
        (Procedure.Header.mem_keys_getInoutParams q.header g').2 ⟨hgi', hgo'⟩
      obtain ⟨-, -, σIO, -, -, hAO, -, hsnap⟩ := callEntry_frame hentry hold
      rw [HavocVars.eq_of_not_mem hhavoc _ fun h => hfOld _ (List.mem_append_right _ h) _ rfl,
        hsnap g' hio, hAO g' (List.mem_append_left _ hgi')]
    have hUsame := rel₂_sameEval_assumes hF (σ := σO) (f' := fun lc => lc.2.expr)
      (g' := fun lc => lc.2.md.setCallSiteFileRange md) (l' := fun lc => lc.1) huevs
      (fun lc hlc => eval_postSubst hσO hinNd houtNd hm hspec hfOld
        hdsF (by omega) (by omega) (by omega) (by omega)
        (fun k z y hz hy => by
          rw [hlhsH y (List.mem_of_getElem? hy), ((UpdateStates_spec hups hlhsNd).2 k y hy)]
          obtain ⟨v, hv, hσz, -⟩ := ReadValues.getElem?_store hread hz
          rw [hv, hσz])
        (fun i x a hx hxo ha => by
          rw [hτ3 a (hasTmp a (List.mem_of_getElem? ha)), hargv i x a hx ha,
            HavocVars.eq_of_not_mem hhavoc x hxo])
        (fun k g d hg hd => by
          rw [hτ3 d (hdsTmp d (List.mem_of_getElem? hd)), holdv k g d hg hd,
            hσOold g (List.mem_of_getElem? hg)])
        (fun x hx => HavocVars.isSome hhavoc x (hdefAO x hx))
        (fun g hg => by rw [hσOold g hg]; exact hdefAO g (by
          obtain ⟨⟨v, g'⟩, hp, rfl⟩ := List.mem_map.1 hg
          obtain ⟨i, hgi, -, -, -⟩ := mem_oldPairs.1 hp
          exact List.mem_append_left _ (List.mem_of_getElem? hgi)))
        lc.2.expr (mem_postExprs hlc))
    refine ⟨τ3, _, hrunIAH.append hrunU, hrel', ?_⟩
    rw [Calls.assumeEvents_checksAtCall]
    simp only [List.nil_append, List.append_nil]
    exact hApre.append (impliesReachabilityAndAssertValidityPerWorld_of_sameEval hUsame)
  · have hrunU : CmdsRun (EvalCommandE π) fac τ3 [.cmd (.assume l (Lambda.LExpr.true default) md)]
        ([.assume ⟨fac, τ3, l, Lambda.LExpr.true default, md⟩] ++ []) τ3 [] :=
      .step (EvalCmdExtE.cmd_sem .eval_assume) (.stop τ3 [])
    refine ⟨τ3, _, hrunIAH.append hrunU, hrel', ?_⟩
    have hnil : Calls.assumeEvents fac σO (Calls.checksAtCall md q.spec.postconditions) = [] := by
      rw [Calls.assumeEvents_checksAtCall, hposts]; rfl
    rw [hnil]
    simp only [List.nil_append, List.append_nil]
    have h := hApre.append
      (Trace.ImpliesReachabilityAndAssertValidityPerWorld.nil_of_assumes (I := DenoteBasedInterp F)
        (t := [.assume ⟨fac, τ3, l, Lambda.LExpr.true default, md⟩]) fun e he => by
          rw [List.mem_singleton] at he
          subst he
          exact ⟨_, rfl, fun w => (denoteBasedInterp_holds_iff_of_factory hF w).2
            Lambda.LExpr.denoteEval_boolConst⟩)
    rw [List.append_nil] at h
    exact h

end Core.CallElim

end -- public section

public section

namespace Core.CallElim

open Core Core.Logic Imperative Imperative.Logic

/-! ## The statement relation -/

mutual
/-- The target statement `s'` is the source statement `s` with some of the commands in its
    bodies replaced by command lists as `R` allows. -/
inductive StmtRel (R : Command → List Command → Prop) : Statement → Statement → Prop where
  /-- A base command is kept. -/
  | cmd (c : Imperative.Cmd Expression) : StmtRel R (.cmd (.cmd c)) (.cmd (.cmd c))
  | block {l : String} {b b' : Statements} {md : Imperative.MetaData Expression} :
      BlockRel R b b' → StmtRel R (.block l b md) (.block l b' md)
  | ite {g : Imperative.ExprOrNondet Expression} {t t' e e' : Statements}
      {md : Imperative.MetaData Expression} :
      BlockRel R t t' → BlockRel R e e' → StmtRel R (.ite g t e md) (.ite g t' e' md)
  | loop {g : Imperative.ExprOrNondet Expression} {m : Option Expression.Expr}
      {inv : List (String × Expression.Expr)} {b b' : Statements}
      {md : Imperative.MetaData Expression} :
      BlockRel R b b' → StmtRel R (.loop g m inv b md) (.loop g m inv b' md)
  | exit {l : String} {md : Imperative.MetaData Expression} :
      StmtRel R (.exit l md) (.exit l md)
  | typeDecl {tc : TypeConstructor} {md : Imperative.MetaData Expression} :
      StmtRel R (.typeDecl tc md) (.typeDecl tc md)

/-- The target list `ss'` is the source list `ss` with some commands replaced by command
    lists as `R` allows, statement by statement. -/
inductive BlockRel (R : Command → List Command → Prop) : Statements → Statements → Prop where
  | nil : BlockRel R [] []
  | cons {s s' : Statement} {rest rest' : Statements} :
      StmtRel R s s' → BlockRel R rest rest' → BlockRel R (s :: rest) (s' :: rest')
  /-- The command `c` is replaced by the commands `cs`. -/
  | call {c : Command} {cs : List Command} {rest rest' : Statements} :
      R c cs → BlockRel R rest rest' → BlockRel R (.cmd c :: rest) (cs.map .cmd ++ rest')
end

/-! ## Source statements mention no temporary -/

mutual
/-- No base command of `s` mentions a temporary (`Cmd.vars`), and no guard of `s` reads one.
    Calls are unconstrained: the replacement hypothesis deals with them. -/
@[expose] def StmtNoTmp : Statement → Prop
  | .cmd (.cmd c) => ∀ x ∈ Cmd.vars c, ¬ isReserved x
  | .cmd (.call ..) => True
  | .block _ b _ => BlockNoTmp b
  | .ite g t e _ =>
    (∀ x ∈ Imperative.ExprOrNondet.getVars g, ¬ isReserved x) ∧ BlockNoTmp t ∧ BlockNoTmp e
  | .loop g _ _ b _ => (∀ x ∈ Imperative.ExprOrNondet.getVars g, ¬ isReserved x) ∧ BlockNoTmp b
  | .exit .. => True
  | .typeDecl .. => True

/-- No statement of `ss` mentions a temporary (`StmtNoTmp`). -/
@[expose] def BlockNoTmp : Statements → Prop
  | [] => True
  | s :: ss => StmtNoTmp s ∧ BlockNoTmp ss
end

mutual
/-- A statement none of whose variables (`Stmt.modifiedVars`, `Stmt.getVars`, `Stmt.definedVars`)
    is a temporary mentions no temporary. -/
theorem stmtNoTmp_of_vars : ∀ {s : Statement},
    (∀ x ∈ Stmt.modifiedVars s ++ Stmt.getVars s ++ Stmt.definedVars s false, ¬ isReserved x) →
      StmtNoTmp s
  | .cmd (.cmd c), h => fun x hx => h x (by
    simp only [Cmd.vars, List.mem_append] at hx
    simp only [Stmt.modifiedVars, Stmt.getVars, Stmt.definedVars, HasVarsImp.modifiedVars,
      HasVarsImp.readVars, HasVarsImp.definedVars, CmdExt.modifiedVars, CmdExt.readVars,
      CmdExt.definedVars, List.mem_append]
    grind)
  | .cmd (.call ..), _ => trivial
  | .block _ b _, h => blockNoTmp_of_vars fun x hx => h x (by
    simp only [Stmt.modifiedVars, Stmt.getVars, Stmt.definedVars, Bool.false_eq_true,
      ↓reduceIte]
    exact hx)
  | .ite g t e _, h => by
    refine ⟨fun x hx => h x ?_, blockNoTmp_of_vars fun x hx => h x ?_,
      blockNoTmp_of_vars fun x hx => h x ?_⟩ <;>
    simp only [Stmt.modifiedVars, Stmt.getVars, Stmt.definedVars, Bool.false_eq_true,
      ↓reduceIte, List.mem_append] at hx ⊢ <;> grind
  | .loop g _ _ b _, h => by
    refine ⟨fun x hx => h x ?_, blockNoTmp_of_vars fun x hx => h x ?_⟩ <;>
    simp only [Stmt.modifiedVars, Stmt.getVars, Stmt.definedVars, Bool.false_eq_true,
      ↓reduceIte, List.mem_append] at hx ⊢ <;> grind
  | .exit .., _ => trivial
  | .typeDecl .., _ => trivial

/-- `stmtNoTmp_of_vars` for lists. -/
theorem blockNoTmp_of_vars : ∀ {ss : Statements},
    (∀ x ∈ Block.modifiedVars ss ++ Block.getVars ss ++ Block.definedVars ss false,
      ¬ isReserved x) →
      BlockNoTmp ss
  | [], _ => trivial
  | _ :: _, h => by
    refine ⟨stmtNoTmp_of_vars fun x hx => h x ?_, blockNoTmp_of_vars fun x hx => h x ?_⟩ <;>
    simp only [Block.modifiedVars, Block.getVars, Block.definedVars, List.mem_append] at hx ⊢ <;>
    grind
end

/-! ## Temporaries of target statements -/

/-- The temporaries the statements `ss` define, at any depth. -/
@[expose] def tmpsOf (ss : Statements) : List Expression.Ident :=
  (Block.definedVars ss false).filter fun x => callElimPrefix.toList.isPrefixOf x.name.toList

/-- A temporary of `ss` is a reserved name that `ss` defines. -/
theorem mem_tmpsOf {ss : Statements} {x : Expression.Ident} :
    x ∈ tmpsOf ss ↔ x ∈ Block.definedVars ss false ∧ isReserved x := by
  simp [tmpsOf, List.mem_filter]

/-- The temporaries of `a ++ b` are those of `a` followed by those of `b`. -/
theorem tmpsOf_append (a b : Statements) : tmpsOf (a ++ b) = tmpsOf a ++ tmpsOf b := by
  simp [tmpsOf, Block.definedVars_append, List.filter_append]

/-- The temporaries of `s :: ss` are those of `s` followed by those of `ss`. -/
theorem tmpsOf_cons (s : Statement) (ss : Statements) :
    tmpsOf (s :: ss) = tmpsOf [s] ++ tmpsOf ss := tmpsOf_append [s] ss

/-- The temporaries of a block statement are those of its body. -/
theorem tmpsOf_block {l : String} {b : Statements} {md : Imperative.MetaData Expression} :
    tmpsOf [.block l b md] = tmpsOf b := by
  simp [tmpsOf]

/-- The temporaries of a conditional are those of its then-branch followed by those of its
    else-branch. -/
theorem tmpsOf_ite {g : Imperative.ExprOrNondet Expression} {t e : Statements}
    {md : Imperative.MetaData Expression} :
    tmpsOf [.ite g t e md] = tmpsOf t ++ tmpsOf e := by
  simp [tmpsOf, List.filter_append]

/-- The temporaries of a loop are those of its body. -/
theorem tmpsOf_loop {g : Imperative.ExprOrNondet Expression} {m : Option Expression.Expr}
    {inv : List (String × Expression.Expr)} {b : Statements}
    {md : Imperative.MetaData Expression} :
    tmpsOf [.loop g m inv b md] = tmpsOf b := by
  simp [tmpsOf]

/-- A temporary a statement defines at its top level is one of its temporaries. -/
theorem mem_tmpsOf_of_definedVars {s : Statement} {x : Expression.Ident}
    (hx : x ∈ Stmt.definedVars (P := Expression) (C := Command) s true) (ht : isReserved x) :
    x ∈ tmpsOf [s] := by
  refine mem_tmpsOf.2 ⟨?_, ht⟩
  cases s with
  | cmd c =>
    simp only [Stmt.definedVars, Block.definedVars, List.append_nil] at hx ⊢
    simpa [HasVarsImp.definedVars, Command.definedVars, CmdExt.definedVars] using hx
  | _ => simp_all [Stmt.definedVars]

/-! ## Stores -/

/-- A source store related to a store holding only values holds only values. -/
theorem StoreRel.wellFormed {σs σt : CoreStore} {fac : Expression.Factory} (h : StoreRel σs σt)
    (ht : WellFormedStore σt fac) : WellFormedStore σs fac := by
  intro x v hx
  by_cases htmp : isReserved x
  · rw [(h x).2 htmp] at hx; cases hx
  · exact ht x v (by rw [(h x).1 htmp]; exact hx)

/-- Projecting related stores through related parents keeps them related. -/
theorem StoreRel.project {σps σpt σs σt : CoreStore} (hp : StoreRel σps σpt)
    (h : StoreRel σs σt) : StoreRel (projectStore σps σs) (projectStore σpt σt) := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · simp [projectStore, (hp x).1 hx, (h x).1 hx]
  · simp [projectStore, (hp x).2 hx]

/-! ## The simulation relation -/

/-- The simulation relation between source and target configurations at the factory `fac`.
    Related environments are at `fac`, have related stores (`StoreRel`), and the target store
    holds only values.  Each pending target statement list carries the freshness of its
    temporaries: they are distinct and unbound in the operative target store; for a sequence
    frame, the temporaries of the pending tail stay unbound while its head runs
    (`Config.varsUndefined true`). -/
inductive Sim (R : Command → List Command → Prop) (fac : Expression.Factory) :
    CoreConfig → CoreConfig → Prop where
  | stmts {ss ss' : Statements} {σs σt : CoreStore} :
      BlockRel R ss ss' → BlockNoTmp ss → (tmpsOf ss').Nodup →
      (∀ x ∈ tmpsOf ss', σt x = none) → StoreRel σs σt → WellFormedStore σt fac →
      Sim R fac (.stmts ss ⟨σs, fac⟩) (.stmts ss' ⟨σt, fac⟩)
  | stmt {s s' : Statement} {σs σt : CoreStore} :
      StmtRel R s s' → StmtNoTmp s → (tmpsOf [s']).Nodup →
      (∀ x ∈ tmpsOf [s'], σt x = none) → StoreRel σs σt → WellFormedStore σt fac →
      Sim R fac (.stmt s ⟨σs, fac⟩) (.stmt s' ⟨σt, fac⟩)
  /-- A command about to run, which the target replaces by `cs`. -/
  | call {c : Command} {cs : List Command} {rest rest' : Statements} {σs σt : CoreStore} :
      R c cs → BlockRel R rest rest' → BlockNoTmp rest → (tmpsOf (cs.map .cmd ++ rest')).Nodup →
      (∀ x ∈ tmpsOf (cs.map .cmd ++ rest'), σt x = none) → StoreRel σs σt →
      WellFormedStore σt fac →
      Sim R fac (.seq (.stmt (.cmd c) ⟨σs, fac⟩) rest) (.stmts (cs.map .cmd ++ rest') ⟨σt, fac⟩)
  /-- A replaced command has run. -/
  | done {rest rest' : Statements} {σs σt : CoreStore} :
      BlockRel R rest rest' → BlockNoTmp rest → (tmpsOf rest').Nodup →
      (∀ x ∈ tmpsOf rest', σt x = none) → StoreRel σs σt → WellFormedStore σt fac →
      Sim R fac (.seq (.terminal ⟨σs, fac⟩) rest) (.stmts rest' ⟨σt, fac⟩)
  | seq {inner inner' : CoreConfig} {rest rest' : Statements} :
      Sim R fac inner inner' → BlockRel R rest rest' → BlockNoTmp rest → (tmpsOf rest').Nodup →
      Config.varsUndefined true (· ∈ tmpsOf rest') inner' →
      Sim R fac (.seq inner rest) (.seq inner' rest')
  | block {l : Option String} {σps σpt : CoreStore} {inner inner' : CoreConfig} :
      Sim R fac inner inner' → StoreRel σps σpt →
      Sim R fac (.block l σps inner) (.block l σpt inner')
  | terminal {σs σt : CoreStore} :
      StoreRel σs σt → WellFormedStore σt fac →
      Sim R fac (.terminal ⟨σs, fac⟩) (.terminal ⟨σt, fac⟩)
  | exiting {l : String} {σs σt : CoreStore} :
      StoreRel σs σt → WellFormedStore σt fac →
      Sim R fac (.exiting l ⟨σs, fac⟩) (.exiting l ⟨σt, fac⟩)

/-! ## One step -/

/-- The freshness of the temporaries of a tail `rest'` while the statement `s'` runs before
    it, from the distinctness of the temporaries of `s' :: rest'`. -/
theorem varsUndefined_stmt {s' : Statement} {rest' : Statements} {σt : CoreStore}
    {fac : Expression.Factory} (hnd : (tmpsOf (s' :: rest')).Nodup)
    (hfr : ∀ x ∈ tmpsOf (s' :: rest'), σt x = none) :
    Config.varsUndefined true (· ∈ tmpsOf rest') (.stmt s' ⟨σt, fac⟩ : CoreConfig) := by
  rw [tmpsOf_cons] at hnd hfr
  intro y hy
  refine ⟨hfr y (List.mem_append_right _ hy), fun hd => ?_⟩
  exact List.false_of_nodup_append_mem hnd (mem_tmpsOf_of_definedVars hd (mem_tmpsOf.1 hy).2) hy

/-- **One step.**  A source step from a configuration related to `ct`, whose operative store
    satisfies `SInv`, is matched by a target run from `ct` to a related configuration, whose
    events the source step's are related to by
    `Trace.ImpliesReachabilityAndAssertValidityPerWorld`. -/
theorem Sim.step {π π' : String → Option Procedure} {F : Lambda.Factory CoreLParams}
    {R : Command → List Command → Prop} {SInv : CoreStore → Prop} {fac : Expression.Factory}
    (hF : fac.factory = F) (hwfe : WellFormedSemanticEval (P := Expression) fac)
    (hreplay : ∀ {c : Command} {cs : List Command}, R c cs →
      ∀ {σs σt σs' : CoreStore} {evs : Trace Expression}, StoreRel σs σt → SInv σs →
        WellFormedStore σs fac → WellFormedStore σt fac →
        (∀ x ∈ tmpsOf (cs.map .cmd), σt x = none) → EvalCommandE π fac σs c σs' evs →
        ∃ σt' evs', CmdsRun (EvalCommandE π') fac σt cs evs' σt' [] ∧ StoreRel σs' σt' ∧
          WellFormedStore σt' fac ∧
          Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) evs evs')
    {cs cs' : CoreConfig} {e : Trace Expression}
    (hstep : StepStmtE Expression (EvalCommandE π) cs e cs') :
    ∀ {ct : CoreConfig}, Sim R fac cs ct → SInv cs.getEnv.store →
      ∃ ct' e', StepStmtStarE Expression (EvalCommandE π') ct e' ct' ∧ Sim R fac cs' ct' ∧
        Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) e e' := by
  induction hstep with
  | step_cmd heval =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | cmd c =>
        cases heval with
        | cmd_sem h =>
          obtain ⟨σt', evs', h', hst', hsame⟩ := evalCmdE_replay hst hnt hF h
          exact ⟨_, evs', StepStmtStarE.single (.step_cmd (EvalCmdExtE.cmd_sem h')),
            .terminal hst' (evalCmdE_storeWellDefined hwfe.val h' hwf),
            impliesReachabilityAndAssertValidityPerWorld_of_sameEval
              (hsame.imp fun _ _ h => Event.SameValue.sameEval h)⟩
  | step_block =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | block hb =>
        rw [tmpsOf_block] at hnd hfr
        exact ⟨_, [], StepStmtStarE.single .step_block,
          .block (.stmts hb hnt hnd hfr hst hwf) hst,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_ite_true hc =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | ite ht he =>
        rw [tmpsOf_ite] at hnd hfr
        have hc' := (hst.eval_eq fac hnt.1).trans hc
        exact ⟨_, [], StepStmtStarE.single (.step_ite_true hc'),
          .block (.stmts ht hnt.2.1 (List.nodup_append.1 hnd).1
            (fun x hx => hfr x (List.mem_append_left _ hx)) hst hwf) hst,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_ite_false hc =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | ite ht he =>
        rw [tmpsOf_ite] at hnd hfr
        have hc' := (hst.eval_eq fac hnt.1).trans hc
        exact ⟨_, [], StepStmtStarE.single (.step_ite_false hc'),
          .block (.stmts he hnt.2.2 (List.nodup_append.1 hnd).2.1
            (fun x hx => hfr x (List.mem_append_right _ hx)) hst hwf) hst,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_ite_nondet_true =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | ite ht he =>
        rw [tmpsOf_ite] at hnd hfr
        exact ⟨_, [], StepStmtStarE.single .step_ite_nondet_true,
          .block (.stmts ht hnt.2.1 (List.nodup_append.1 hnd).1
            (fun x hx => hfr x (List.mem_append_left _ hx)) hst hwf) hst,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_ite_nondet_false =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | ite ht he =>
        rw [tmpsOf_ite] at hnd hfr
        exact ⟨_, [], StepStmtStarE.single .step_ite_nondet_false,
          .block (.stmts he hnt.2.2 (List.nodup_append.1 hnd).2.1
            (fun x hx => hfr x (List.mem_append_right _ hx)) hst hwf) hst,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_loop_enter hg =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | loop hb =>
        have hg' := (hst.eval_eq fac hnt.1).trans hg
        have hnd' := hnd
        have hfr' := hfr
        rw [tmpsOf_loop] at hnd' hfr'
        exact ⟨_, [], StepStmtStarE.single (.step_loop_enter hg'),
          .seq (.block (.stmts hb hnt.2 hnd' hfr' hst hwf) hst) (.cons (.loop hb) .nil)
            ⟨hnt, trivial⟩ hnd hfr,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_loop_exit hg =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | loop hb =>
        have hg' := (hst.eval_eq fac hnt.1).trans hg
        exact ⟨_, [], StepStmtStarE.single (.step_loop_exit hg'), .terminal hst hwf,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_loop_nondet_enter =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | loop hb =>
        have hnd' := hnd
        have hfr' := hfr
        rw [tmpsOf_loop] at hnd' hfr'
        exact ⟨_, [], StepStmtStarE.single .step_loop_nondet_enter,
          .seq (.block (.stmts hb hnt.2 hnd' hfr' hst hwf) hst) (.cons (.loop hb) .nil)
            ⟨hnt, trivial⟩ hnd hfr,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_loop_nondet_exit =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | loop hb =>
        exact ⟨_, [], StepStmtStarE.single .step_loop_nondet_exit, .terminal hst hwf,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_exit =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | exit =>
        exact ⟨_, [], StepStmtStarE.single .step_exit, .exiting hst hwf,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_typeDecl =>
    intro ct hsim _
    cases hsim with
    | stmt hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | typeDecl =>
        exact ⟨_, [], StepStmtStarE.single .step_typeDecl, .terminal hst hwf,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_stmts_nil =>
    intro ct hsim _
    cases hsim with
    | stmts hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | nil =>
        exact ⟨_, [], StepStmtStarE.single .step_stmts_nil, .terminal hst hwf,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_stmts_cons =>
    intro ct hsim _
    cases hsim with
    | stmts hrel hnt hnd hfr hst hwf =>
      cases hrel with
      | cons hs hrest =>
        have hnd₁ := hnd
        have hfr₁ := hfr
        rw [tmpsOf_cons] at hnd₁ hfr₁
        exact ⟨_, [], StepStmtStarE.single .step_stmts_cons,
          .seq (.stmt hs hnt.1 (List.nodup_append.1 hnd₁).1
              (fun x hx => hfr₁ x (List.mem_append_left _ hx)) hst hwf)
            hrest hnt.2 (List.nodup_append.1 hnd₁).2.1 (varsUndefined_stmt hnd hfr),
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
      | call hR hrest =>
        exact ⟨_, [], .refl _, .call hR hrest hnt.2 hnd hfr hst hwf,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_seq_inner hinner ih =>
    intro ct hsim hS
    cases hsim with
    | seq hsim' hrest hnt hnd hvu =>
      obtain ⟨ct', e', hrun, hsim'', hrefl⟩ := ih hsim' hS
      exact ⟨_, e', seq_inner_starE _ hrun, .seq hsim'' hrest hnt hnd
        (Config.varsUndefinedScoped_star_ofE
          (fun he hn hnd => evalCommandE_preserves_none_of_not_def π' he hn hnd) hrun hvu),
        hrefl⟩
    | call hR hrest hnt hnd hfr hst hwf =>
      cases hinner with
      | step_cmd heval =>
        rw [tmpsOf_append] at hnd hfr
        obtain ⟨σt', evs', hrun, hst', hwf', hrefl⟩ := hreplay hR hst hS (hst.wellFormed hwf)
          hwf (fun x hx => hfr x (List.mem_append_left _ hx)) heval
        refine ⟨_, evs', cmdsRun_stmts hrun _, .done hrest hnt (List.nodup_append.1 hnd).2.1
          (fun x hx => cmdsRun_preserves_none hrun (hfr x (List.mem_append_right _ hx)) fun hd =>
            List.false_of_nodup_append_mem hnd (mem_tmpsOf.2 ⟨hd, (mem_tmpsOf.1 hx).2⟩) hx)
            hst' hwf',
          hrefl⟩
    | done => cases hinner
  | step_seq_done =>
    intro ct hsim _
    cases hsim with
    | seq hsim' hrest hnt hnd hvu =>
      cases hsim' with
      | terminal hst hwf =>
        exact ⟨_, [], StepStmtStarE.single .step_seq_done, .stmts hrest hnt hnd hvu hst hwf,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
    | done hrest hnt hnd hfr hst hwf =>
      exact ⟨_, [], .refl _, .stmts hrest hnt hnd hfr hst hwf,
        Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_seq_exit =>
    intro ct hsim _
    cases hsim with
    | seq hsim' hrest hnt hnd hvu =>
      cases hsim' with
      | exiting hst hwf =>
        exact ⟨_, [], StepStmtStarE.single .step_seq_exit, .exiting hst hwf,
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_block_body hinner ih =>
    intro ct hsim hS
    cases hsim with
    | block hsim' hp =>
      obtain ⟨ct', e', hrun, hsim'', hrefl⟩ := ih hsim' hS
      exact ⟨_, e', block_inner_starE hrun, .block hsim'' hp, hrefl⟩
  | step_block_done =>
    intro ct hsim _
    cases hsim with
    | block hsim' hp =>
      cases hsim' with
      | terminal hst hwf =>
        exact ⟨_, [], StepStmtStarE.single .step_block_done,
          .terminal (hp.project hst) (WellFormedStore.projectStore hwf),
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_block_exit_match hl =>
    intro ct hsim _
    cases hsim with
    | block hsim' hp =>
      cases hsim' with
      | exiting hst hwf =>
        exact ⟨_, [], StepStmtStarE.single (.step_block_exit_match hl),
          .terminal (hp.project hst) (WellFormedStore.projectStore hwf),
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step_block_exit_mismatch hl =>
    intro ct hsim _
    cases hsim with
    | block hsim' hp =>
      cases hsim' with
      | exiting hst hwf =>
        exact ⟨_, [], StepStmtStarE.single (.step_block_exit_mismatch hl),
          .exiting (hp.project hst) (WellFormedStore.projectStore hwf),
          Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩

/-! ## Runs -/

/-- **Runs.**  A source run from a configuration related to `ct`, along which every
    configuration's operative store satisfies `SInv`, is matched by a target run from `ct` to a
    related configuration, whose trace the source's is related to by
    `Trace.ImpliesReachabilityAndAssertValidityPerWorld`. -/
theorem Sim.run {π π' : String → Option Procedure} {F : Lambda.Factory CoreLParams}
    {R : Command → List Command → Prop} {SInv : CoreStore → Prop} {fac : Expression.Factory}
    (hF : fac.factory = F) (hwfe : WellFormedSemanticEval (P := Expression) fac)
    (hreplay : ∀ {c : Command} {cs : List Command}, R c cs →
      ∀ {σs σt σs' : CoreStore} {evs : Trace Expression}, StoreRel σs σt → SInv σs →
        WellFormedStore σs fac → WellFormedStore σt fac →
        (∀ x ∈ tmpsOf (cs.map .cmd), σt x = none) → EvalCommandE π fac σs c σs' evs →
        ∃ σt' evs', CmdsRun (EvalCommandE π') fac σt cs evs' σt' [] ∧ StoreRel σs' σt' ∧
          WellFormedStore σt' fac ∧
          Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) evs evs')
    {cs cs' : CoreConfig} {tr : Trace Expression}
    (hrun : StepStmtStarE Expression (EvalCommandE π) cs tr cs') :
    ∀ {ct : CoreConfig}, Sim R fac cs ct →
      (∀ tr₁ c₁, StepStmtStarE Expression (EvalCommandE π) cs tr₁ c₁ → SInv c₁.getEnv.store) →
      ∃ ct' tr', StepStmtStarE Expression (EvalCommandE π') ct tr' ct' ∧ Sim R fac cs' ct' ∧
        Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) tr tr' := by
  induction hrun with
  | refl =>
    exact fun hsim _ =>
      ⟨_, [], .refl _, hsim, Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | step c e c₁ rest c₂ hstep _ ih =>
    intro ct hsim hinv
    obtain ⟨ct₁, e', hrun₁, hsim₁, hrefl₁⟩ :=
      Sim.step hF hwfe hreplay hstep hsim (hinv [] c (.refl _))
    obtain ⟨ct₂, tr', hrun₂, hsim₂, hrefl₂⟩ :=
      ih hsim₁ fun tr₁ c' h => hinv (e ++ tr₁) c' (.step _ _ _ _ _ hstep h)
    exact ⟨ct₂, e' ++ tr', ReflTransTrace.trans _ hrun₁ hrun₂, hsim₂, hrefl₁.append hrefl₂⟩

/-! ## The simulation theorem -/

/-- **Replacing commands by command lists overapproximates traces.**  Let `ss'` be `ss` with
    some commands `c` replaced by command lists `cs` with `R c cs` (`BlockRel R ss ss'`), and
    run `ss` under the procedures `π` and `ss'` under `π'`, both from `ρ₀`.  Every source run is
    matched by a target run whose trace the source's is related to by
    `Trace.ImpliesReachabilityAndAssertValidityPerWorld` under `DenoteBasedInterp F`; a terminating
    or exiting source run is matched by a target run of the same outcome (and exit label) to an
    environment of the same factory with a related store (`StoreRel`).

    The premises:
    * `hreplay`: each replacement replays the command it replaces at the entry factory: from a
      target store related to the source's, holding only values, in which the temporaries the
      replacement defines are unbound, it runs to a store related to the source's, holding only
      values, with events the source's are related to by
      `Trace.ImpliesReachabilityAndAssertValidityPerWorld`; the source store satisfies the invariant
      `SInv` and holds only values;
    * `hinv`: every configuration the source reaches has an operative store satisfying `SInv`;
    * the source statements mention no temporary (`BlockNoTmp`), the temporaries the target
      defines, at any depth, are distinct, and the entry store binds no temporary;
    * the entry factory is over `F`, its evaluator is well formed, and the entry store holds
      only values. -/
theorem callReplace_simulation {π π' : String → Option Procedure}
    {F : Lambda.Factory CoreLParams} {R : Command → List Command → Prop}
    {SInv : CoreStore → Prop} {ρ₀ : Imperative.Env Expression}
    (hreplay : ∀ (c : Command) (cs : List Command), R c cs →
      ∀ (σs σt σs' : CoreStore) (evs : Trace Expression), StoreRel σs σt → SInv σs →
        WellFormedStore σs ρ₀.factory → WellFormedStore σt ρ₀.factory →
        (∀ x ∈ tmpsOf (cs.map .cmd), σt x = none) → EvalCommandE π ρ₀.factory σs c σs' evs →
        ∃ σt' evs', CmdsRun (EvalCommandE π') ρ₀.factory σt cs evs' σt' [] ∧ StoreRel σs' σt' ∧
          WellFormedStore σt' ρ₀.factory ∧
          Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) evs evs')
    {ss ss' : Statements} (hrel : BlockRel R ss ss') (hnt : BlockNoTmp ss)
    (hnd : (tmpsOf ss').Nodup)
    (hfresh : ∀ x, isReserved x → ρ₀.store x = none)
    (hF : ρ₀.factory.factory = F) (hwfe : WellFormedSemanticEval (P := Expression) ρ₀.factory)
    (hσ₀ : WellFormedStore ρ₀.store ρ₀.factory)
    (hinv : ∀ tr cfg, StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ₀) tr cfg →
      SInv cfg.getEnv.store) :
    (∀ tr cfg, StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ₀) tr cfg →
      ∃ cfg' tr', StepStmtStarE Expression (EvalCommandE π') (.stmts ss' ρ₀) tr' cfg' ∧
        Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) tr tr') ∧
    (∀ tr ρ', StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ₀) tr (.terminal ρ') →
      ∃ ρ'' tr', StepStmtStarE Expression (EvalCommandE π') (.stmts ss' ρ₀) tr' (.terminal ρ'') ∧
        ρ''.factory = ρ'.factory ∧ StoreRel ρ'.store ρ''.store ∧
        Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) tr tr') ∧
    (∀ tr l ρ', StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ₀) tr (.exiting l ρ') →
      ∃ ρ'' tr',
        StepStmtStarE Expression (EvalCommandE π') (.stmts ss' ρ₀) tr' (.exiting l ρ'') ∧
        ρ''.factory = ρ'.factory ∧ StoreRel ρ'.store ρ''.store ∧
        Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) tr tr') := by
  obtain ⟨σ₀, fac⟩ := ρ₀
  have hsim : Sim R fac (.stmts ss ⟨σ₀, fac⟩) (.stmts ss' ⟨σ₀, fac⟩) :=
    .stmts hrel hnt hnd (fun x hx => hfresh x (mem_tmpsOf.1 hx).2)
      (fun x => ⟨fun _ => rfl, hfresh x⟩) hσ₀
  have hrun : ∀ {tr cfg}, StepStmtStarE Expression (EvalCommandE π) (.stmts ss ⟨σ₀, fac⟩) tr cfg →
      ∃ ct' tr', StepStmtStarE Expression (EvalCommandE π') (.stmts ss' ⟨σ₀, fac⟩) tr' ct' ∧
        Sim R fac cfg ct' ∧
        Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) tr tr' := fun h =>
    Sim.run (π := π) (SInv := SInv) hF hwfe
      (fun {c cs} hR {σs σt σs' evs} => hreplay c cs hR σs σt σs' evs) h hsim
      fun tr₁ c₁ h₁ => hinv tr₁ c₁ h₁
  refine ⟨fun tr cfg h => ?_, fun tr ρ' h => ?_, fun tr l ρ' h => ?_⟩
  · obtain ⟨ct', tr', hrun', -, hrefl⟩ := hrun h
    exact ⟨ct', tr', hrun', hrefl⟩
  · obtain ⟨ct', tr', hrun', hsim', hrefl⟩ := hrun h
    cases hsim' with
    | terminal hst hwf => exact ⟨_, tr', hrun', rfl, hst, hrefl⟩
  · obtain ⟨ct', tr', hrun', hsim', hrefl⟩ := hrun h
    cases hsim' with
    | exiting hst hwf => exact ⟨_, tr', hrun', rfl, hst, hrefl⟩

end Core.CallElim

end -- public section

public section

namespace Core.CallElim

open Core Core.Transform Imperative

/-! ## The invariant of a run -/

/-- The invariant of the transform state during a run of call elimination on `p`: the
    generator is well formed, and the current program is `p` with some procedure bodies
    replaced by bodies of the same opacity. -/
@[expose] def Inv (p : Program) (σ : CoreTransformState) : Prop :=
  σ.genState.WF ∧ ∃ ds, σ.currentProgram = some { p with decls := ds } ∧ Decls.Alike p.decls ds

/-- A state with `Inv p` has a well-formed generator, and replacing it by another well-formed
    generator keeps `Inv p`. -/
theorem Inv.setGen {p : Program} : ∀ σ, Inv p σ →
    σ.genState.WF ∧ ∀ γ : CoreGenState, γ.WF → Inv p { σ with genState := γ } :=
  fun _ ⟨hw, ds, hc, hd⟩ => ⟨hw, fun _ hγ => ⟨hγ, ds, hc, hd⟩⟩

/-- Computing a call's type instance keeps the invariant. -/
theorem Good.callTypeSubstOrBreach {p : Program} (pass : String)
    (md : Imperative.MetaData Expression) (prefixStr : String) (taken : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (proc : Procedure) (callArgs : List (CallArg Expression))
    (tyArgs : Option (List Expression.Ty)) :
    Good (Inv p) (callTypeSubstOrBreach pass md prefixStr taken vt proc callArgs tyArgs) := by
  unfold Transform.callTypeSubstOrBreach
  refine .bind (.lift (GenOK.callTypeSubst _ _ _ _ _ _) Inv.setGen) fun r => ?_
  split
  · exact .pure _
  · exact .throw _

/-- Counting a statistic keeps the invariant. -/
theorem Good.incrementStat {p : Program} (key : String) (n : Nat) :
    Good (Inv p) (incrementStat key n) :=
  Good.modify (fun _ => rfl) fun _ h => h

/-- Building the assertions of a call keeps the invariant. -/
theorem Good.createAssertCmds {p : Program} (conds : ListMap CoreLabel Procedure.Check)
    (subst : Map Expression.Ident Expression.Expr) (md : Imperative.MetaData Expression)
    (pre : String) : Good (Inv p) (createAssertCmds conds subst md pre) :=
  Good.mapM (fun _ => .bind (.lift (GenOK.genIdent _ _) Inv.setGen) fun _ => .pure _) _

/-- Building the assumptions of a call keeps the invariant. -/
theorem Good.createAssumeCmds {p : Program} (conds : ListMap CoreLabel Procedure.Check)
    (subst : Map Expression.Ident Expression.Expr) (md : Imperative.MetaData Expression)
    (pre : String) (namesCheck : Procedure.Check → Bool) :
    Good (Inv p) (createAssumeCmds conds subst md pre namesCheck) :=
  Good.mapM (fun _ => .bind (.lift (GenOK.genIdent _ _) Inv.setGen) fun _ => .pure _) _

/-! ## What replaces one call -/

/-- When the type arguments are determined and instantiate the callee, the callee instance is
    that instantiation. -/
theorem calleeInstance_of_instantiate {proc q : Procedure} {tys : List Expression.Ty}
    (S : Lambda.Subst) (h : Procedure.instantiateTypes { proc with body := .abstract } tys = some q)
    (hu : Lambda.LTys.undetermined tys = Bool.false) : calleeInstance proc tys S = q := by
  simp [calleeInstance, h, hu]

/-- The commands `cs` replace the command `c` in a run of call elimination on `p`: `c` is a call
    to a procedure `proc` of `p` whose arguments are well formed, and `cs` is the contract of an
    instance of `proc` (`calleeInstance`) at the call (`Replaces`), with distinct temporaries
    named with call elimination's reserved prefix (`isReserved`) and outside `tv`. -/
@[expose] def CallReplaces (p : Program) (tv : Std.HashSet String) (c : Command)
    (cs : List Command) : Prop :=
  ∃ n tyArgs args md, c = .call n tyArgs args md ∧
    ∃ proc S as os ds, Program.Procedure.find? p ⟨n, ()⟩ = some proc ∧
      callArgsError? n proc args = none ∧
      Replaces (calleeInstance proc (tyArgs.getD []) S) proc.body.isOpaque args md as os ds cs ∧
      (as ++ os ++ ds).Nodup ∧ ∀ t ∈ as ++ os ++ ds, isReserved t ∧ t.name ∉ tv

/-! ### Temporaries -/

/-- A name that starts with call elimination's prefix is reserved. -/
private theorem isReserved_of_eq {x : Expression.Ident} {t : String}
    (h : x.name = callElimPrefix ++ t) :
    isReserved x := by
  unfold isReserved
  rw [h, String.toList_append]
  exact List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)

/-- A temporary named after `pf ident`, where `pf` puts call elimination's prefix first, is a
    temporary of call elimination, and its name is not in `taken`. -/
theorem genTempIdent_tmp (taken : Std.HashSet String) (ident : Expression.Ident)
    {pf : String → String} (hpf : ∀ s, ∃ t, pf s = callElimPrefix ++ t) {γ γ' : CoreGenState}
    {x : Expression.Ident} (hwf : γ.WF) (h : genTempIdent taken ident pf γ = (x, γ')) :
    γ'.WF ∧ x ∈ γ'.generated ∧ x ∉ γ.generated ∧ γ.generated ⊆ γ'.generated ∧
      (isReserved x ∧ x.name ∉ taken) := by
  obtain ⟨hwf', hmem, hnot, hsub, htk, γ₀, hγ₀⟩ := CoreGenState.genAvoiding_spec taken _ hwf h
  refine ⟨hwf', hmem, hnot, hsub, ?_, htk⟩
  obtain ⟨t, ht⟩ := hpf ident.name
  apply isReserved_of_eq (t := t ++ "_" ++ toString (Counter.genCounter γ₀.cs.cs).1)
  rw [← hγ₀]
  simp only [CoreGenState.gen, StringGenState.gen, ht, String.append_assoc]

/-- The name `tmpVarPrefix` builds puts call elimination's prefix first. -/
private theorem tmpPrefix_arg :
    ∀ s : String, ∃ t, tmpVarPrefix callElimPrefix s = callElimPrefix ++ t :=
  fun s => ⟨"Tmp_" ++ s, rfl⟩

/-- The name `oldVarPrefix` builds puts call elimination's prefix first. -/
private theorem oldPrefix_arg :
    ∀ s : String, ∃ t, oldVarPrefix callElimPrefix s = callElimPrefix ++ t :=
  fun s => ⟨"Old_" ++ s, rfl⟩

/-- The temporaries of one call (`callElimTemps_spec`) are distinct, new, in the final
    generator, temporaries of call elimination, and named outside `taken`. -/
theorem callTemps_spec (taken : Std.HashSet String) (k : Nat) (outs olds : List Expression.Ident)
    {γ γ1 γ2 γ3 : CoreGenState} {as os ds : List Expression.Ident} (hwf : γ.WF)
    (ha : genArgExprIdents callElimPrefix taken k γ = (as, γ1))
    (ho : genOutExprIdents callElimPrefix taken outs γ1 = (os, γ2))
    (hd : genOldExprIdents callElimPrefix taken olds γ2 = (ds, γ3)) :
    γ3.WF ∧ γ.generated ⊆ γ3.generated ∧ (as ++ os ++ ds).Nodup ∧
      ∀ n ∈ as ++ os ++ ds, n ∈ γ3.generated ∧ n ∉ γ.generated ∧ isReserved n ∧ n.name ∉ taken := by
  obtain ⟨w1, s1, nd1, h1⟩ := mapM_fresh_spec (fun n => isReserved n ∧ n.name ∉ taken) _
    (fun _ _ _ _ hwf h => genTempIdent_tmp taken _ tmpPrefix_arg hwf h) _ hwf ha
  obtain ⟨w2, s2, nd2, h2⟩ := mapM_fresh_spec (fun n => isReserved n ∧ n.name ∉ taken) _
    (fun _ _ _ _ hwf h => genTempIdent_tmp taken _ tmpPrefix_arg hwf h) _ w1 ho
  obtain ⟨w3, s3, nd3, h3⟩ := mapM_fresh_spec (fun n => isReserved n ∧ n.name ∉ taken) _
    (fun _ _ _ _ hwf h => genTempIdent_tmp taken _ oldPrefix_arg hwf h) _ w2 hd
  obtain ⟨nd12, h12⟩ := fresh_names_append s1 s2 nd1 (fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.1⟩)
    nd2 (fun n hn => ⟨(h2 n hn).1, (h2 n hn).2.1⟩)
  obtain ⟨nd, h⟩ := fresh_names_append (fun _ hx => s2 (s1 hx)) s3 nd12 h12
    nd3 (fun n hn => ⟨(h3 n hn).1, (h3 n hn).2.1⟩)
  refine ⟨w3, fun _ hx => s3 (s2 (s1 hx)), nd, fun n hn => ⟨(h n hn).1, (h n hn).2, ?_⟩⟩
  rcases List.mem_append.mp hn with hn | hn
  · rcases List.mem_append.mp hn with hn | hn
    · exact (h1 n hn).2.2
    · exact (h2 n hn).2.2
  · exact (h3 n hn).2.2

/-! ### The variables a replacement defines -/

/-- Commands that each define no variable together define no variable. -/
private theorem flatMap_definedVars_nil {cs : List Command}
    (h : ∀ c ∈ cs, CmdExt.definedVars c = []) : cs.flatMap CmdExt.definedVars = [] := by
  simp only [List.flatMap_eq_nil_iff]
  exact h

/-- Commands that are pointwise instances of a command builder `F` that defines no variable
    together define no variable. -/
private theorem definedVars_of_rel₂ {α : Type} {xs : List α} {cs : List Command}
    {F : α → String → Imperative.Cmd Expression} (hF : ∀ a l, (F a l).definedVars = [])
    (h : List.Rel₂ (fun a c => ∃ l, c = .cmd (F a l)) xs cs) :
    cs.flatMap CmdExt.definedVars = [] := by
  induction h with
  | nil => rfl
  | cons hc _ ih =>
    obtain ⟨l, rfl⟩ := hc
    rw [List.flatMap_cons, ih, List.append_nil]
    exact hF _ _

/-- A command of the assumptions, one for each member of `L`, each preceded by an assertion of the
    same expression when `chk` holds of the member, is the assertion or the assumption of a
    member's expression. -/
theorem mem_flatten_of_rel₂_assertAssume {α : Type _} {chk : α → Prop} [DecidablePred chk]
    {f : α → Expression.Expr} {g : α → Imperative.MetaData Expression} {L : List α}
    {css : List (List Command)}
    (h : List.Rel₂ (fun a cs => ∃ l l' m,
      cs = (if chk a then [.cmd (.assert l (f a) (g a))] else []) ++
        [.cmd (.assume l' (f a) m)]) L css)
    {c : Command} (hc : c ∈ css.flatten) :
    ∃ a ∈ L, (∃ l, c = .cmd (.assert l (f a) (g a))) ∨ ∃ l m, c = .cmd (.assume l (f a) m) := by
  obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.1 hc
  obtain ⟨a, ha, l, l', m, rfl⟩ := List.Rel₂.mem_right h hcs
  rcases List.mem_append.1 hc with hc | hc
  · by_cases hk : chk a
    · rw [ite_eq_left hk, List.mem_singleton] at hc
      exact ⟨a, ha, .inl ⟨l, hc⟩⟩
    · rw [ite_eq_right hk] at hc
      cases hc
  · rw [List.mem_singleton] at hc
    exact ⟨a, ha, .inr ⟨l', m, hc⟩⟩

/-- The commands that replace a call define only the call's temporaries. -/
theorem Replaces.definedVars_sublist {q : Procedure} {opq : Bool}
    {callArgs : List (CallArg Expression)} {md : Imperative.MetaData Expression}
    {as os ds : List Expression.Ident} {cs : List Command}
    (h : Replaces q opq callArgs md as os ds cs) :
    (Block.definedVars (P := Expression) (cs.map .cmd) false).Sublist (as ++ os ++ ds) := by
  obtain ⟨oldTys, asserts, assumes, _, -, -, -, -, hAs, hAm, rfl⟩ := h
  have has : asserts.flatten.flatMap CmdExt.definedVars = [] :=
    flatMap_definedVars_nil fun c hc => by
      obtain ⟨_, -, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := mem_flatten_of_rel₂_assertAssume hAs hc <;> rfl
  have ham : assumes.flatMap CmdExt.definedVars = [] := by
    rcases hAm with hAm | ⟨-, -, -, l, rfl⟩
    · exact definedVars_of_rel₂ (fun _ _ => rfl) hAm
    · rfl
  have hhv : (createHavocCmds (CallArg.getLhs callArgs) md).flatMap CmdExt.definedVars = [] :=
    flatMap_definedVars_nil fun c hc => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc; rfl
  rw [Block.definedVars_map_cmd]
  simp only [initCmds, List.flatMap_append, has, ham, hhv, List.append_nil]
  rw [createInitCmds_definedVars, createInitVarCmds_definedVars, createInitVarCmds_definedVars]
  exact ((List.map_fst_fst_sublist _ _ _).append (List.map_fst_fst_sublist _ _ _)).append
    (List.map_fst_fst_sublist _ _ _)

/-- The temporaries the commands replacing a call define are among the call's temporaries
    `as ++ os ++ ds`, so they are distinct when those are and share their properties. -/
theorem Replaces.tmps {q : Procedure} {opq : Bool} {callArgs : List (CallArg Expression)}
    {md : Imperative.MetaData Expression} {as os ds : List Expression.Ident} {cs : List Command}
    (h : Replaces q opq callArgs md as os ds cs) {P : Expression.Ident → Prop}
    (hnd : (as ++ os ++ ds).Nodup) (hP : ∀ x ∈ as ++ os ++ ds, P x) :
    (tmpsOf (cs.map .cmd)).Nodup ∧ ∀ x ∈ tmpsOf (cs.map .cmd), P x := by
  have hsub : (tmpsOf (cs.map .cmd)).Sublist (as ++ os ++ ds) :=
    List.filter_sublist.trans h.definedVars_sublist
  exact ⟨hnd.sublist hsub, fun x hx => hP x (hsub.subset hx)⟩

/-- **One call.**  A successful run of `callElimCall` on the call `call n(args)` from a state
    with the invariant `Inv p` keeps it, keeps the generator's names, and returns commands that
    replace the call (`CallReplaces p takenVars`), whose temporaries are distinct and new to the
    generator. -/
theorem callElimCall_spec {p : Program} {taken takenVars : Std.HashSet String}
    {vt : TypeSpec.TypeScopes} {n : String} {tyArgs : Option (List Expression.Ty)}
    {args : List (CallArg Expression)} {md : Imperative.MetaData Expression}
    {σ σ' : CoreTransformState} {cs : List Command} (hinv : Inv p σ)
    (h : callElimCall taken takenVars vt n tyArgs args md σ = (.ok cs, σ')) :
    Inv p σ' ∧ σ.genState.generated ⊆ σ'.genState.generated ∧
      CallReplaces p takenVars (.call n tyArgs args md) cs ∧ (tmpsOf (cs.map .cmd)).Nodup ∧
      ∀ x ∈ tmpsOf (cs.map .cmd), x ∈ σ'.genState.generated ∧ x ∉ σ.genState.generated := by
  unfold callElimCall at h
  replace h := bind_ok_inv _ _ h
  obtain ⟨_, σ1, h1, h⟩ := h
  have ⟨i1, s1⟩ := Good.incrementStat _ _ _ _ _ hinv h1
  replace h := bind_ok_inv _ _ h
  obtain ⟨_, σ2, h2, h⟩ := h
  rw [get_apply] at h2
  obtain ⟨rfl, rfl⟩ := ok_pair_inj h2
  obtain ⟨w1, ds, hcp, hds⟩ := i1
  rw [hcp] at h
  dsimp (config := { zeta := false }) only at h
  generalize hf : Program.Procedure.find? { p with decls := ds } ⟨n, ()⟩ = r at h
  obtain _ | proc₁ := r
  · cases h
  obtain ⟨proc, b, hproc, rfl, hop⟩ := Program.Procedure.find?_alike hds hf
  dsimp (config := { zeta := false }) only at h
  generalize herr : callArgsError? n { proc with body := b } args = r at h
  obtain _ | msg := r
  rotate_left
  · cases h
  dsimp only at h
  replace h := bind_ok_inv _ _ h
  obtain ⟨S, σ2, h2, h⟩ := h
  have ⟨i2, s2⟩ := Good.callTypeSubstOrBreach _ _ _ _ _ _ _ _ _ _ _ ⟨w1, ds, hcp, hds⟩ h2
  generalize hci : calleeInstance _ (tyArgs.getD []) S = cproc at h
  replace hci : cproc = calleeInstance proc (tyArgs.getD []) S := hci.symm.trans rfl
  replace h := bind_ok_inv _ _ h
  obtain ⟨argTrips, σ3, h3, h⟩ := h
  obtain ⟨hlenA, as, γ3, hgA, rfl, haslen, rfl⟩ := genArgExprIdentsTrip_run h3
  replace h := bind_ok_inv _ _ h
  obtain ⟨outTrips, σ4, h4, h⟩ := h
  obtain ⟨hlenO, os, γ4, hgO, rfl, hoslen, rfl⟩ := genOutExprIdentsTrip_run h4
  replace h := bind_ok_inv _ _ h
  obtain ⟨ds', σ5, h5, h⟩ := h
  obtain ⟨γ5, hgD, rfl⟩ := liftM_run h5
  obtain ⟨w5, s5, hnd, htmp⟩ := callTemps_spec takenVars _ _ _ i2.1 hgA hgO hgD
  have i5 : Inv p { σ2 with genState := γ5 } := ⟨w5, i2.2⟩
  replace h := bind_ok_inv _ _ h
  obtain ⟨oldTys, σ6, h6, h⟩ := h
  have hTys := Post.mapM (fun (param : Expression.Ident) (ty : Expression.Ty) =>
      ∃ m, cproc.header.inputs.find? param = some m ∧ ty = Lambda.LTy.forAll [] m)
    (fun param => ?_) _ _ _ _ h6
  rotate_left
  · split
    · exact Post.pure ⟨_, ‹_›, rfl⟩
    · exact Post.throw
  have ⟨i6, s6⟩ := Good.mapM (I := Inv p) (fun param => ?_) _ _ _ _ i5 h6
  rotate_left
  · split
    · exact .pure _
    · exact .throw _
  replace h := bind_ok_inv _ _ h
  obtain ⟨asserts, σ7, h7, h⟩ := h
  -- The preconditions, clause by clause: a non-`free` one asserted and then assumed, a `free`
  -- one only assumed.
  have hfree : ∀ c : Procedure.Check, (c.attr == .Free) = Bool.true ↔ ¬ c.attr = .Default :=
    fun c => by cases c.attr <;> decide
  have ⟨i7, s7⟩ := Good.flatMapM (I := Inv p) (fun lc => ?_) _ _ _ _ i6 h7
  rotate_left
  · obtain ⟨l, c⟩ := lc
    dsimp only
    split
    · exact .bind (.lift (GenOK.genIdent _ _) Inv.setGen) fun _ => .pure _
    · exact .bind (Good.createAssertCmds _ _ _ _) fun _ => .pure _
  have hAs := Post.flatMapM (fun (lc : CoreLabel × Procedure.Check) (cs : List Command) =>
      ∃ l l' m, cs = (if lc.2.attr = .Default then
          [.cmd (.assert l (Lambda.LExpr.substFvars lc.2.expr (preSubst cproc args as))
            ((lc.2.md.setCallSiteFileRange md).markGenerated CallElim.generatedMark))] else []) ++
        [.cmd (.assume l' (Lambda.LExpr.substFvars lc.2.expr (preSubst cproc args as)) m)])
    (fun lc => ?_) _ _ _ _ h7
  rotate_left
  · obtain ⟨l, c⟩ := lc
    dsimp only
    split
    · rename_i hc
      simp only [(hfree c).1 hc, ↓reduceIte]
      exact Post.bind (Post.true _) fun _ _ => Post.pure ⟨l, _, _, by
        rw [preSubst, List.zip_zip_unzip_fst _ _ _ (by omega), List.zip_zip_swap _ _ _ hoslen]
        rfl⟩
    · rename_i hc
      simp only [Classical.not_not.1 (mt (hfree c).2 hc), ↓reduceIte]
      refine Post.bind (Post.mapM (fun (lc : CoreLabel × Procedure.Check) (c : Command) => ∃ l,
          c = .cmd (.assert l (Lambda.LExpr.substFvars lc.2.expr
            (preSubst cproc args as)) (lc.2.md.setCallSiteFileRange md)))
        (fun lc => ?_) _) fun cs hcs => ?_
      · obtain ⟨l, c⟩ := lc
        exact Post.bind (Post.true _) fun _ _ => Post.pure ⟨_, by
          rw [preSubst, List.zip_zip_unzip_fst _ _ _ (by omega), List.zip_zip_swap _ _ _ hoslen]⟩
      · obtain _ | ⟨⟨l', rfl⟩, hnil⟩ := hcs
        cases hnil
        exact Post.pure ⟨l', _, _, rfl⟩
  obtain ⟨asserts, hAs, rfl⟩ := hAs
  replace h := bind_ok_inv _ _ h
  obtain ⟨assumes, σ8, h8, h⟩ := h
  have ⟨i8, s8⟩ := Good.createAssumeCmds (p := p) _ _ _ _ _ _ _ _ i7 h8
  unfold createAssumeCmds at h8
  rw [Procedure.Spec.updateCheckExprs_map] at h8
  simp only [List.map_map] at h8
  have hAm := List.Rel₂.of_map <| Post.mapM (fun (lc : CoreLabel × Procedure.Check) (c : Command) =>
      ∃ l, c = .cmd (.assume l (Lambda.LExpr.substFvars lc.2.expr
        (postSubst cproc args as))
        (if Procedure.postconditionIsChecked { proc with body := b } lc.2 then
          (lc.2.md.setCallSiteFileRange md).withAssumedChecks
            [Imperative.AssumedCheck.of lc.1 lc.2.md]
        else lc.2.md.setCallSiteFileRange md)))
    (fun lc => ?_) _ _ _ _ h8
  rotate_left
  · obtain ⟨l, c⟩ := lc
    exact Post.bind (Post.true _) fun _ _ => Post.pure ⟨_, by
      rw [postSubst, List.zip_zip_unzip_fst _ _ _ (by omega), List.zip_zip_swap _ _ _ hoslen]⟩
  clear h1 h2 h3 h4 h5 h6 h7 h8 hf
  have hdslen : ds'.length = (oldPairs cproc args).length := by
    have h0 := List.mapM_stateM_length (genOldExprIdent callElimPrefix takenVars)
      ((oldPairs cproc args).map (·.1)) γ4
    have h1 : genOldExprIdents callElimPrefix takenVars ((oldPairs cproc args).map (·.1)) γ4 =
      (ds', γ5) := hgD
    unfold genOldExprIdents at h1
    rw [h1] at h0
    simpa using h0
  subst hci
  replace h := bind_ok_inv _ _ h
  obtain ⟨σ9, σ9', h9, h⟩ := h
  rw [get_apply] at h9
  obtain ⟨h9a, h9b⟩ := ok_pair_inj h9
  subst h9a h9b
  have hsub8 : σ.genState.generated ⊆ σ8.genState.generated := fun _ hx =>
    s8 (s7 (s6 (s5 (s2 (s1 hx)))))
  have hfresh : ∀ x ∈ as ++ os ++ ds', x ∈ σ8.genState.generated ∧ x ∉ σ.genState.generated ∧
      (isReserved x ∧ x.name ∉ takenVars) := fun x hx =>
    ⟨s8 (s7 (s6 (htmp x hx).1)), fun h' => (htmp x hx).2.1 (s2 (s1 h')), (htmp x hx).2.2⟩
  generalize σ8.cachedAnalyses.callGraph = cgo at h
  generalize σ8.currentProcedureName = cpn at h
  rcases cgo with _ | cg <;> rcases cpn with _ | cn <;> dsimp only at h
  case' some.some =>
    replace h := bind_ok_inv _ _ h
    obtain ⟨cg', σ10, h10, h⟩ := h
    obtain rfl := liftExcept_run h10
  all_goals
    replace h := bind_ok_inv _ _ h
    obtain ⟨_, σ11, h11, h⟩ := h
    rw [set_apply] at h11
    obtain ⟨-, rfl⟩ := ok_pair_inj h11
  all_goals
    split at h
    · rename_i hcond
      replace h := bind_ok_inv _ _ h
      obtain ⟨hm, σ12, h12, h⟩ := h
      obtain ⟨γ12, hg12, rfl⟩ := liftM_run h12
      obtain ⟨w12, s12⟩ := GenOK.genIdent _ _ _ i8.1
      rw [hg12] at w12 s12
      obtain ⟨rfl, rfl⟩ := ok_pair_inj h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hcond
      obtain ⟨⟨hae, hbo⟩, hlhs⟩ := hcond
      subst hae
      have hR : Replaces (calleeInstance proc (tyArgs.getD []) S) proc.body.isOpaque args md
          as os ds' (initCmds (calleeInstance proc (tyArgs.getD []) S) args md as os ds' oldTys ++
            asserts.flatten ++ createHavocCmds (CallArg.getLhs args) md ++
            [.cmd (.assume hm.toPretty (Lambda.LExpr.true default) md)]) :=
        ⟨oldTys, asserts, _, fun _ => md, hTys, haslen, hoslen, hdslen, hAs,
        .inr ⟨by
          have h0 := hAm.length_eq
          exact List.length_eq_zero_iff.mp h0, by rw [← hop]; exact hbo,
          by simpa [List.isEmpty_iff] using hlhs, _, rfl⟩, rfl⟩
      obtain ⟨hnd', hP⟩ := hR.tmps hnd hfresh
      exact ⟨⟨w12, i8.2⟩, fun _ hx => s12 (hsub8 hx),
        ⟨n, tyArgs, args, md, rfl, proc, S, as, os, ds', hproc, herr, hR, hnd,
          fun t ht => (hfresh t ht).2.2⟩, hnd', fun x hx => ⟨s12 (hP x hx).1, (hP x hx).2.1⟩⟩
    · replace h := bind_ok_inv _ _ h
      obtain ⟨_, σ12, h12, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_pair_inj h12
      obtain ⟨rfl, rfl⟩ := ok_pair_inj h
      have hR : Replaces (calleeInstance proc (tyArgs.getD []) S) proc.body.isOpaque args md
          as os ds' (initCmds (calleeInstance proc (tyArgs.getD []) S) args md as os ds' oldTys ++
            asserts.flatten ++ createHavocCmds (CallArg.getLhs args) md ++ assumes) :=
        ⟨oldTys, asserts, _, _, hTys, haslen, hoslen, hdslen, hAs, .inl hAm, rfl⟩
      obtain ⟨hnd', hP⟩ := hR.tmps hnd hfresh
      exact ⟨i8, hsub8,
        ⟨n, tyArgs, args, md, rfl, proc, S, as, os, ds', hproc, herr, hR, hnd,
          fun t ht => (hfresh t ht).2.2⟩, hnd', fun x hx => ⟨(hP x hx).1, (hP x hx).2.1⟩⟩

/-- `callElimCall` keeps the invariant of the run. -/
theorem Good.callElimCall {p : Program} (taken takenVars : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (n : String) (tyArgs : Option (List Expression.Ty))
    (args : List (CallArg Expression)) (md : Imperative.MetaData Expression) :
    Good (Inv p) (callElimCall taken takenVars vt n tyArgs args md) := fun _ _ _ hi h =>
  have ⟨h1, h2, _⟩ := callElimCall_spec hi h
  ⟨h1, h2⟩

/-- Call elimination on one command keeps the invariant. -/
theorem Good.callElimCommand {p : Program} (taken takenVars : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (c : Command) :
    Good (Inv p) (callElimCommand taken takenVars vt c) := by
  unfold CallElim.callElimCommand
  split
  · exact .map _ (Good.callElimCall _ _ _ _ _ _ _)
  · exact .pure _

/-! ## Structured bodies -/

/-- What a successful run of call elimination on the statements `ss` from `σ` to `σ'` returns
    as `r`: the invariant holds at `σ'`, the generator kept its names, `r.2` is `ss` with calls
    replaced (`CallReplaces p tv`), its temporaries are distinct and new names of the generator,
    and `r.2` is `ss` when no change is reported. -/
@[expose] def BodyOut (p : Program) (tv : Std.HashSet String) (ss : Statements)
    (σ : CoreTransformState) (r : Bool × Statements) (σ' : CoreTransformState) : Prop :=
  Inv p σ' ∧ σ.genState.generated ⊆ σ'.genState.generated ∧
    BlockRel (CallReplaces p tv) ss r.2 ∧
    (tmpsOf r.2).Nodup ∧
    (∀ x ∈ tmpsOf r.2, x ∈ σ'.genState.generated ∧ x ∉ σ.genState.generated) ∧
    (r.1 = Bool.false → r.2 = ss)

/-- The temporaries of two statement lists drawn one after the other are distinct and new. -/
theorem tmpsOf_append_fresh {σ σ1 σ2 : CoreTransformState} {a b : Statements}
    (hs1 : σ.genState.generated ⊆ σ1.genState.generated)
    (hs2 : σ1.genState.generated ⊆ σ2.genState.generated) (hnda : (tmpsOf a).Nodup)
    (ha : ∀ x ∈ tmpsOf a, x ∈ σ1.genState.generated ∧ x ∉ σ.genState.generated)
    (hndb : (tmpsOf b).Nodup)
    (hb : ∀ x ∈ tmpsOf b, x ∈ σ2.genState.generated ∧ x ∉ σ1.genState.generated) :
    (tmpsOf (a ++ b)).Nodup ∧
      ∀ x ∈ tmpsOf (a ++ b), x ∈ σ2.genState.generated ∧ x ∉ σ.genState.generated := by
  rw [tmpsOf_append]
  exact fresh_names_append hs1 hs2 hnda ha hndb hb

/-- One step of a run: `sres` is what the statement `s` becomes, a related statement or the
    commands that replace a call. -/
@[expose] def HeadRel (R : Command → List Command → Prop) (s : Statement) (sres : Statements) :
    Prop :=
  (∃ s', sres = [s'] ∧ StmtRel R s s') ∨ (∃ c cs, s = .cmd c ∧ sres = cs.map .cmd ∧ R c cs)

/-- A statement and what it becomes, followed by related lists, are related lists. -/
theorem HeadRel.cons {R : Command → List Command → Prop} {s : Statement}
    {sres rest rest' : Statements} (h : HeadRel R s sres) (hr : BlockRel R rest rest') :
    BlockRel R (s :: rest) (sres ++ rest') := by
  rcases h with ⟨s', rfl, hs⟩ | ⟨c, cs, rfl, rfl, hc⟩
  · exact .cons hs hr
  · exact .call hc hr

/-- A successful `callElimCmd` either leaves a non-call statement unchanged with the state
    unchanged, or turns a call into the commands `callElimCall` produces for it. -/
private theorem callElimCmd_run {taken takenVars : Std.HashSet String} {vt : TypeSpec.TypeScopes}
    {s : Statement} {σ σ1 : CoreTransformState} {o : Option (List Statement)}
    (h : callElimCmd taken takenVars vt s σ = (.ok o, σ1)) :
    (o = none ∧ σ1 = σ ∧ ∀ n ty args md, s ≠ .cmd (.call n ty args md)) ∨
      ∃ n ty args md cs, s = .cmd (.call n ty args md) ∧ o = some (cs.map .cmd) ∧
        CallElim.callElimCall taken takenVars vt n ty args md σ = (.ok cs, σ1) := by
  unfold callElimCmd at h
  split at h
  · rename_i c
    replace h := bind_ok_inv _ _ h
    obtain ⟨oc, σ0, h0, h⟩ := h
    obtain ⟨rfl, rfl⟩ := ok_pair_inj h
    unfold CallElim.callElimCommand at h0
    split at h0
    · rename_i n ty args md
      replace h0 := bind_ok_inv _ _ h0
      obtain ⟨cs, σ2, h2, h0⟩ := h0
      obtain ⟨rfl, rfl⟩ := ok_pair_inj h0
      exact .inr ⟨n, ty, args, md, cs, rfl, rfl, h2⟩
    · rename_i hnc
      obtain ⟨rfl, rfl⟩ := ok_pair_inj h0
      refine .inl ⟨rfl, rfl, fun n ty args md he => ?_⟩
      cases he
      exact hnc n ty args md rfl
  · rename_i hnc
    obtain ⟨rfl, rfl⟩ := ok_pair_inj h
    exact .inl ⟨rfl, rfl, fun n ty args md he => by subst he; exact hnc _ rfl⟩

/-- **Structured bodies.**  A successful run of call elimination on statements `ss` that
    define no temporary, from a state with the invariant, ends as `BodyOut` says. -/
theorem runStmts_spec {p : Program} (taken takenVars : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (ss : Statements) :
    ∀ σ r σ', Inv p σ → tmpsOf ss = [] →
      runStmtsRecTyped (callElimCmd taken takenVars) vt ss σ = (.ok r, σ') →
      BodyOut p takenVars ss σ r σ' := by
  induction vt, ss using runStmtsRecTyped.induct with
  | case1 vt =>
    intro σ r σ' hi _ h
    rw [runStmtsRecTyped] at h
    obtain ⟨rfl, rfl⟩ := ok_pair_inj h
    exact ⟨hi, fun _ hx => hx, .nil, by simp [tmpsOf], by simp [tmpsOf], fun _ => rfl⟩
  | case2 vt s ss' hsub htail =>
    intro σ r σ' hi hnt h
    rw [tmpsOf_cons, List.append_eq_nil_iff] at hnt
    obtain ⟨hnts, hntt⟩ := hnt
    rw [runStmtsRecTyped.eq_def] at h
    dsimp only at h
    replace h := bind_ok_inv _ _ h
    obtain ⟨⟨c, sres⟩, σ1, h1, h⟩ := h
    have hhead : Inv p σ1 ∧ σ.genState.generated ⊆ σ1.genState.generated ∧
        HeadRel (CallReplaces p takenVars) s sres ∧ (tmpsOf sres).Nodup ∧
        (∀ x ∈ tmpsOf sres, x ∈ σ1.genState.generated ∧ x ∉ σ.genState.generated) ∧
        (c = Bool.false → sres = [s]) := by
      replace h1 := bind_ok_inv _ _ h1
      obtain ⟨o, σ0, h0, h1⟩ := h1
      rcases callElimCmd_run h0 with ⟨rfl, rfl, hnc⟩ | ⟨n, ty, args, md, cs, rfl, rfl, hc⟩
      · cases s with
        | cmd cmd =>
          cases cmd with
          | call n ty args md => exact absurd rfl (hnc n ty args md)
          | cmd c =>
            obtain ⟨h1a, rfl⟩ := ok_pair_inj h1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1a
            rw [hnts]
            exact ⟨hi, fun _ hx => hx, .inl ⟨_, rfl, .cmd c⟩, List.nodup_nil, nofun,
              fun _ => rfl⟩
        | block lbl b md =>
          replace h1 := bind_ok_inv _ _ h1
          obtain ⟨⟨cb, b'⟩, σb, hb, h1⟩ := h1
          obtain ⟨h1a, rfl⟩ := ok_pair_inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1a
          obtain ⟨ib, sb, hrb, hndb, hmb, hcb⟩ := hsub σ0 _ σb hi (tmpsOf_block ▸ hnts) hb
          rw [tmpsOf_block]
          exact ⟨ib, sb, .inl ⟨_, rfl, .block hrb⟩, hndb, hmb,
            fun hc => by rw [hcb hc]⟩
        | ite g t e md =>
          replace h1 := bind_ok_inv _ _ h1
          obtain ⟨⟨ct, t'⟩, σt, ht, h1⟩ := h1
          replace h1 := bind_ok_inv _ _ h1
          obtain ⟨⟨ce, e'⟩, σe, he, h1⟩ := h1
          obtain ⟨h1a, rfl⟩ := ok_pair_inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1a
          rw [tmpsOf_ite, List.append_eq_nil_iff] at hnts
          obtain ⟨it, st, hrt, hndt, hmt, hct⟩ := hsub.1 σ0 _ σt hi hnts.1 ht
          obtain ⟨ie, se, hre, hnde, hme, hce⟩ := hsub.2 σt _ σe it hnts.2 he
          obtain ⟨hnd, hm⟩ := tmpsOf_append_fresh st se hndt hmt hnde hme
          rw [tmpsOf_append] at hnd hm
          rw [tmpsOf_ite]
          refine ⟨ie, fun _ hx => se (st hx), .inl ⟨_, rfl, .ite hrt hre⟩, hnd, hm, fun hc => ?_⟩
          simp only [Bool.or_eq_false_iff] at hc
          dsimp only at hct hce
          rw [hct hc.1, hce hc.2]
        | loop g m inv body md =>
          replace h1 := bind_ok_inv _ _ h1
          obtain ⟨⟨cb, b'⟩, σb, hb, h1⟩ := h1
          obtain ⟨h1a, rfl⟩ := ok_pair_inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1a
          obtain ⟨ib, sb, hrb, hndb, hmb, hcb⟩ := hsub σ0 _ σb hi (tmpsOf_loop ▸ hnts) hb
          rw [tmpsOf_loop]
          exact ⟨ib, sb, .inl ⟨_, rfl, .loop hrb⟩, hndb, hmb,
            fun hc => by rw [hcb hc]⟩
        | typeDecl tc md =>
          obtain ⟨h1a, rfl⟩ := ok_pair_inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1a
          exact ⟨hi, fun _ hx => hx, .inl ⟨_, rfl, .typeDecl⟩,
            by simp [tmpsOf, Stmt.definedVars], by simp [tmpsOf, Stmt.definedVars], fun _ => rfl⟩
        | exit l md =>
          obtain ⟨h1a, rfl⟩ := ok_pair_inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1a
          exact ⟨hi, fun _ hx => hx, .inl ⟨_, rfl, .exit⟩,
            by simp [tmpsOf, Stmt.definedVars], by simp [tmpsOf, Stmt.definedVars], fun _ => rfl⟩
      · obtain ⟨h1a, rfl⟩ := ok_pair_inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1a
        obtain ⟨i1, s1, hR, hnd, hm⟩ := callElimCall_spec hi hc
        exact ⟨i1, s1, .inr ⟨_, cs, rfl, rfl, hR⟩, hnd, hm, nofun⟩
    obtain ⟨i1, s1, hr1, hnd1, hm1, hc1⟩ := hhead
    replace h := bind_ok_inv _ _ h
    obtain ⟨⟨c0, ss''⟩, σ2, h2, h⟩ := h
    obtain ⟨rfl, rfl⟩ := ok_pair_inj h
    obtain ⟨i2, s2, hr2, hnd2, hm2, hc2⟩ := htail sres σ1 _ σ2 i1 hntt h2
    obtain ⟨hnd, hm⟩ := tmpsOf_append_fresh s1 s2 hnd1 hm1 hnd2 hm2
    refine ⟨i2, fun _ hx => s2 (s1 hx), hr1.cons hr2, hnd, hm, fun hc => ?_⟩
    simp only [Bool.or_eq_false_iff] at hc
    dsimp only at hc2 ⊢
    rw [hc1 hc.1, hc2 hc.2]; rfl

/-- Call elimination on one statement keeps the invariant. -/
theorem Good.callElimCmd {p : Program} (taken takenVars : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (s : Statement) : Good (Inv p) (callElimCmd taken takenVars vt s) :=
  fun _ _ _ hi h => by
    rcases callElimCmd_run h with ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, -, -, hc⟩
    · exact ⟨hi, fun _ hx => hx⟩
    · exact Good.callElimCall _ _ _ _ _ _ _ _ _ _ hi hc

/-- Call elimination on any statement list keeps the invariant of the run. -/
theorem Good.runStmtsRecTyped {p : Program} (taken takenVars : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (ss : Statements) :
    Good (Inv p) (Transform.runStmtsRecTyped (CallElim.callElimCmd taken takenVars) vt ss) := by
  induction vt, ss using Transform.runStmtsRecTyped.induct with
  | case1 vt =>
    rw [Transform.runStmtsRecTyped.eq_def]
    exact .pure _
  | case2 vt s ss' hsub htail =>
    rw [Transform.runStmtsRecTyped.eq_def]
    dsimp only
    refine .bind (.bind (Good.callElimCmd _ _ _ _) fun o => ?_) fun r => ?_
    · cases o with
      | some _ => exact .pure _
      | none =>
        cases s with
        | cmd => exact .pure _
        | block => exact .bind hsub fun _ => .pure _
        | ite => exact .bind hsub.1 fun _ => .bind hsub.2 fun _ => .pure _
        | loop => exact .bind hsub fun _ => .pure _
        | typeDecl => exact .pure _
        | exit => exact .pure _
    · exact .bind (htail _) fun _ => .pure _

/-! ## CFG bodies -/

/-- Call elimination on the commands of a CFG keeps the invariant of the run. -/
theorem Good.runCFGCmdsTyped {p : Program} (taken takenVars : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (g : DetCFG) :
    Good (Inv p) (Transform.runCFGCmdsTyped (CallElim.callElimCommand taken takenVars) vt g) := by
  unfold Transform.runCFGCmdsTyped
  refine .bind (Good.forIn (fun x b => ?_) _ _) fun _ => .pure _
  dsimp only
  refine .bind (Good.forIn (fun c b => ?_) _ _) fun _ => .pure _
  refine .bind (Good.callElimCommand _ _ _ _) fun o => ?_
  split <;> exact .pure _

/-! ## The run over the program -/

/-- What call elimination makes of the declaration `d` of `p`: a declaration alike it
    (`Decl.Alike`), and, for a procedure with a structured body, the procedure with another
    structured body, which, when the body defines no temporary, is the body with its calls
    replaced, with distinct temporaries named outside `tv`. -/
@[expose] def DeclDone (p : Program) (tv : Std.HashSet String) (d d' : Decl) : Prop :=
  Decl.Alike d d' ∧ ∀ proc md ss opq, d = .proc proc md → proc.body = .structured ss opq →
    ∃ ss', d' = .proc { proc with body := .structured ss' opq } md ∧
      (tmpsOf ss = [] → BlockRel (CallReplaces p tv) ss ss' ∧ (tmpsOf ss').Nodup)

/-- The declarations `ds` of the loop of `runProgramTyped` over `p` after `k` steps: those
    before `k` are done (`DeclDone`), the others are those of `p`. -/
@[expose] def DeclsInv (p : Program) (tv : Std.HashSet String) (k : Nat) (ds : Decls) : Prop :=
  ds.length = p.decls.length ∧ (∀ j, k ≤ j → ds[j]? = p.decls[j]?) ∧
    ∀ j, j < k → ∀ d, p.decls[j]? = some d → ∃ d', ds[j]? = some d' ∧ DeclDone p tv d d'

/-- The declarations of the loop are alike those of `p`. -/
theorem DeclsInv.alike {p : Program} {tv : Std.HashSet String} {k : Nat} {ds : Decls}
    (h : DeclsInv p tv k ds) :
    Decls.Alike p.decls ds := by
  refine ⟨h.1.symm, fun j d d' hd hd' => ?_⟩
  by_cases hj : k ≤ j
  · rw [h.2.1 j hj, hd] at hd'
    exact .inl (Option.some.inj hd').symm
  · obtain ⟨d'', h1, h2⟩ := h.2.2 j (by omega) d hd
    rw [h1] at hd'
    exact (Option.some.inj hd') ▸ h2.1

/-- Replacing the `k`-th declaration by a done one advances the loop. -/
theorem DeclsInv.set {p : Program} {tv : Std.HashSet String} {k : Nat} {ds : Decls}
    {d d' : Decl} (h : DeclsInv p tv k ds)
    (hd : p.decls[k]? = some d) (hdone : DeclDone p tv d d') :
    DeclsInv p tv (k + 1) (ds.set k d') := by
  refine ⟨by simp [h.1], fun j hj => ?_, fun j hj e he => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]
    exact h.2.1 j (by omega)
  · by_cases hjk : j = k
    · subst hjk
      rw [hd] at he
      cases he
      refine ⟨d', ?_, hdone⟩
      have : j < p.decls.length := (List.getElem?_eq_some_iff.mp hd).1
      simp [h.1, this]
    · rw [List.getElem?_set_ne (Ne.symm hjk)]
      exact h.2.2 j (by omega) e he

/-- Keeping the `k`-th declaration, when it is done as it is, advances the loop. -/
theorem DeclsInv.keep {p : Program} {tv : Std.HashSet String} {k : Nat} {ds : Decls}
    {d : Decl} (h : DeclsInv p tv k ds)
    (hd : p.decls[k]? = some d) (hdone : DeclDone p tv d d) : DeclsInv p tv (k + 1) ds := by
  refine ⟨h.1, fun j hj => h.2.1 j (by omega), fun j hj e he => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    rw [hd] at he
    cases he
    exact ⟨_, (h.2.1 j (Nat.le_refl _)).trans hd, hdone⟩
  · exact h.2.2 j (by omega) e he

/-- A declaration that is not a procedure with a structured body is done when it is kept. -/
theorem DeclDone.of_not_structured {p : Program} {tv : Std.HashSet String} {d : Decl}
    (h : ∀ proc md ss opq, d = .proc proc md → proc.body ≠ .structured ss opq) :
    DeclDone p tv d d :=
  ⟨.inl rfl, fun proc md ss opq hd hb => absurd hb (h proc md ss opq hd)⟩

/-- **The run over the procedures.**  A successful run of `runProgramTyped` with call
    elimination's statement and command rewrites, from a well-formed generator, ends with the
    invariant, keeps the generator's names, and returns `p` with each declaration done
    (`DeclDone`). -/
theorem runProgramTyped_spec {p : Program} {taken takenVars : Std.HashSet String}
    {σ σ' : CoreTransformState} {r : Bool × Program} (hwf : σ.genState.WF)
    (h : runProgramTyped (callElimCmd taken takenVars) p none
      (some (callElimCommand taken takenVars)) none σ = (.ok r, σ')) :
    Inv p σ' ∧ σ.genState.generated ⊆ σ'.genState.generated ∧
      r.2 = { p with decls := r.2.decls } ∧ r.2.decls.length = p.decls.length ∧
      ∀ (j : Nat) d, p.decls[j]? = some d → ∃ d', r.2.decls[j]? = some d' ∧
        DeclDone p takenVars d d' := by
  unfold runProgramTyped at h
  replace h := bind_ok_inv _ _ h
  obtain ⟨_, σ1, h1, h⟩ := h
  obtain ⟨-, rfl⟩ := ok_pair_inj h1
  replace h := bind_ok_inv _ _ h
  obtain ⟨st, σ2, h2, h⟩ := h
  have hloop := forIn_inv (fun rest (st : Bool × Decls) σa => Inv p σa ∧
      σ.genState.generated ⊆ σa.genState.generated ∧
      ∃ k, rest = p.decls.zipIdx.drop k ∧ DeclsInv p takenVars k st.2) ?_ _ _ _ _ _ ?_ h2
  rotate_left
  · intro x rest st0 σa rr σb ⟨ia, sa, k, hrest, hinv⟩ hf
    have hk : k < p.decls.length := by
      have hlen := congrArg List.length hrest
      simp only [List.length_cons, List.length_drop, List.length_zipIdx] at hlen
      omega
    rw [List.drop_eq_getElem_cons (by simpa using hk)] at hrest
    obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
    simp only [List.getElem_zipIdx, Nat.zero_add] at hf
    have hdk : p.decls[k]? = some p.decls[k] := List.getElem?_eq_getElem hk
    generalize p.decls[k] = d at hf hdk
    cases d
    case proc proc md =>
      simp only [↓reduceIte] at hf
      replace hf := bind_ok_inv _ _ hf
      obtain ⟨_, σc, hc, hf⟩ := hf
      have ic : Inv p σc := by rw [modify_run hc]; exact ia
      have sc : σa.genState.generated ⊆ σc.genState.generated := by
        rw [modify_run hc]; exact fun _ hx => hx
      -- A changed body `nb` of the same opacity: the declaration is replaced.
      have hset : ∀ (nb : Procedure.Body) (σd : CoreTransformState)
          (g : CoreTransformState → CoreTransformState), Inv p σd →
          σ.genState.generated ⊆ σd.genState.generated →
          (∀ s, (g s).genState = s.genState ∧ (g s).currentProgram =
            some { p with decls := st0.2.set k (.proc { proc with body := nb } md) }) →
          nb.isOpaque = proc.body.isOpaque →
          DeclDone p takenVars (.proc proc md) (.proc { proc with body := nb } md) →
          ∀ rr σb, (modify g >>= fun _ => pure (ForInStep.yield
            (Bool.true, st0.2.set k (.proc { proc with body := nb } md))) :
              CoreTransformM (ForInStep (Bool × Decls))) σd = (.ok rr, σb) →
          ∃ b', rr = .yield b' ∧ Inv p σb ∧ σ.genState.generated ⊆ σb.genState.generated ∧
            ∃ k', List.drop (k + 1) p.decls.zipIdx = p.decls.zipIdx.drop k' ∧
              DeclsInv p takenVars k' b'.2 := by
        intro nb σd g id sd hg hop hdone rr σb hf
        replace hf := bind_ok_inv _ _ hf
        obtain ⟨_, σe, he, hf⟩ := hf
        rw [modify_run he] at hf
        obtain ⟨rfl, rfl⟩ := ok_pair_inj hf
        refine ⟨_, rfl, ⟨(hg σd).1 ▸ id.1, _, (hg σd).2, hinv.alike.set fun d0 hd0 => ?_⟩,
          (hg σd).1 ▸ sd, k + 1, rfl, hinv.set hdk hdone⟩
        rw [hdk] at hd0
        cases hd0
        exact .inr ⟨proc, md, nb, rfl, rfl, hop⟩
      cases hb : proc.body with
      | structured ss o =>
        rw [hb] at hf
        dsimp only at hf
        replace hf := bind_ok_inv _ _ hf
        obtain ⟨⟨c, ss'⟩, σd, hd, hf⟩ := hf
        have ⟨id, sd⟩ := Good.runStmtsRecTyped _ _ _ _ _ _ _ ic hd
        replace hf := bind_ok_inv _ _ hf
        obtain ⟨_, _, hp, hf⟩ := hf
        obtain ⟨rfl, rfl⟩ := ok_pair_inj hp
        dsimp only at hf
        have hdone : ∀ proc' md' ss0 opq0, Decl.proc proc md = .proc proc' md' →
            proc'.body = .structured ss0 opq0 →
            ss0 = ss ∧ opq0 = o ∧ proc' = proc ∧ md' = md ∧ (tmpsOf ss = [] →
              BlockRel (CallReplaces p takenVars) ss ss' ∧ (tmpsOf ss').Nodup ∧
                (c = Bool.false → ss' = ss)) := by
          intro proc' md' ss0 opq0 he hb'
          cases he
          rw [hb] at hb'
          cases hb'
          refine ⟨rfl, rfl, rfl, rfl, fun hnt => ?_⟩
          obtain ⟨-, -, hr, hnd, -, hc⟩ := runStmts_spec _ _ _ _ _ _ _ ic hnt hd
          exact ⟨hr, hnd, hc⟩
        cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hf
        · obtain ⟨rfl, rfl⟩ := ok_pair_inj hf
          refine ⟨_, rfl, id, fun _ hx => sd (sc (sa hx)), k + 1, rfl, hinv.keep hdk
            ⟨.inl rfl, fun proc' md' ss0 opq0 he hb' => ?_⟩⟩
          obtain ⟨rfl, rfl, rfl, rfl, himp⟩ := hdone proc' md' ss0 opq0 he hb'
          refine ⟨ss0, by rw [← hb], fun hnt => ?_⟩
          obtain ⟨hr, hnd, hc⟩ := himp hnt
          rw [hc rfl] at hr hnd
          exact ⟨hr, hnd⟩
        · obtain ⟨b', hb', h1, h2, h3⟩ := hset (.structured ss' o) σd _ id
            (fun _ hx => sd (sc (sa hx))) (by exact fun _ => ⟨rfl, rfl⟩) (by rw [hb]; rfl)
            ⟨.inr ⟨proc, md, _, rfl, rfl, by rw [hb]; rfl⟩,
              fun proc' md' ss0 opq0 he hb' => by
                obtain ⟨rfl, rfl, rfl, rfl, himp⟩ := hdone proc' md' ss0 opq0 he hb'
                exact ⟨ss', rfl, fun hnt => ⟨(himp hnt).1, (himp hnt).2.1⟩⟩⟩ _ _ hf
          exact ⟨b', hb', h1, h2, h3⟩
      | cfg g o =>
        rw [hb] at hf
        dsimp only at hf
        replace hf := bind_ok_inv _ _ hf
        obtain ⟨⟨c, g'⟩, σd, hd, hf⟩ := hf
        have ⟨id, sd⟩ := Good.runCFGCmdsTyped _ _ _ _ _ _ _ ic hd
        replace hf := bind_ok_inv _ _ hf
        obtain ⟨_, _, hp, hf⟩ := hf
        obtain ⟨rfl, rfl⟩ := ok_pair_inj hp
        dsimp only at hf
        have hns : ∀ proc' md' ss0 opq0, Decl.proc proc md = .proc proc' md' →
            proc'.body ≠ .structured ss0 opq0 := by
          intro proc' md' ss0 opq0 he hb'
          cases he
          rw [hb] at hb'
          cases hb'
        cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hf
        · obtain ⟨rfl, rfl⟩ := ok_pair_inj hf
          exact ⟨_, rfl, id, fun _ hx => sd (sc (sa hx)), k + 1, rfl,
            hinv.keep hdk (.of_not_structured hns)⟩
        · obtain ⟨b', hb', h1, h2, h3⟩ := hset (.cfg g' o) σd _ id
            (fun _ hx => sd (sc (sa hx))) (by exact fun _ => ⟨rfl, rfl⟩) (by rw [hb]; rfl)
            ⟨.inr ⟨proc, md, _, rfl, rfl, by rw [hb]; rfl⟩,
              fun proc' md' ss0 opq0 he hb' => absurd hb' (by
                cases he
                rw [hb] at hb'
                simp at hb')⟩ _ _ hf
          exact ⟨b', hb', h1, h2, h3⟩
      | abstract =>
        rw [hb] at hf
        dsimp only at hf
        replace hf := bind_ok_inv _ _ hf
        obtain ⟨_, _, hp, hf⟩ := hf
        obtain ⟨rfl, rfl⟩ := ok_pair_inj hp
        obtain ⟨rfl, rfl⟩ := ok_pair_inj hf
        refine ⟨_, rfl, ic, fun _ hx => sc (sa hx), k + 1, rfl, hinv.keep hdk
          (.of_not_structured fun proc' md' ss0 opq0 he hb' => ?_)⟩
        cases he
        rw [hb] at hb'
        cases hb'
    all_goals
      obtain ⟨rfl, rfl⟩ := ok_pair_inj hf
      exact ⟨_, rfl, ia, sa, k + 1, rfl, hinv.keep hdk (.of_not_structured nofun)⟩
  · exact ⟨⟨hwf, p.decls, rfl, Decls.Alike.refl _⟩, fun _ hx => hx, 0, rfl, rfl, fun _ _ => rfl,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨i2, s2, k, hrest, hinv⟩ := hloop
  have hk : p.decls.length ≤ k := by
    have hlen := congrArg List.length hrest
    simp only [List.length_nil, List.length_drop, List.length_zipIdx] at hlen
    omega
  replace h := bind_ok_inv _ _ h
  obtain ⟨_, σ3, h3, h⟩ := h
  obtain ⟨-, rfl⟩ := ok_pair_inj h3
  obtain ⟨rfl, rfl⟩ := ok_pair_inj h
  refine ⟨i2, s2, rfl, hinv.1, fun j d hd => hinv.2.2 j ?_ d hd⟩
  have hlt := (List.getElem?_eq_some_iff.mp hd).1
  omega

/-! ## The pass -/

/-- **What a successful run of call elimination makes of a program.**  From a well-formed
    generator, `callElim' p avoid` returns a program whose declarations are some opaque type
    declarations (the generated types, `declareGeneratedTypes`) followed by declarations `ds`
    made of those of `p` one by one (`DeclDone`): each is alike the original (only procedure
    bodies change, keeping their opacity), and a procedure whose structured body `ss` defines no
    temporary gets a body `ss'` with its calls replaced (`CallReplaces`), whose temporaries are
    distinct and avoid the names the pass collects when `avoid` is set. -/
theorem callElim'_decls {p p' : Program} {avoid c : Bool} {σ σ' : CoreTransformState}
    (h : CallElim.callElim' p avoid σ = (.ok (c, p'), σ')) (hwf : σ.genState.WF) :
    σ'.genState.WF ∧ p'.usedIdentPrefixes = p.usedIdentPrefixes ∧
      ∃ (names : List String) (ds : Decls), p'.decls = names.map Decl.opaqueType ++ ds ∧
        ds.length = p.decls.length ∧
        ∀ (j : Nat) d, p.decls[j]? = some d → ∃ d', ds[j]? = some d' ∧
          DeclDone p (if avoid then p.varNames.insertMany (p.declaredNames ++ p.funcNames) else ∅)
            d d' := by
  unfold CallElim.callElim' declareGeneratedTypes at h
  generalize p.takenWithPrefix avoid callElimTyPrefix = tk at h
  generalize (if avoid = Bool.true then p.varNames.insertMany (p.declaredNames ++ p.funcNames)
    else ∅) = tv at h ⊢
  replace h := bind_ok_inv _ _ h
  obtain ⟨_, σ1, h1, h⟩ := h
  rw [get_apply] at h1
  obtain ⟨-, rfl⟩ := ok_pair_inj h1
  replace h := bind_ok_inv _ _ h
  obtain ⟨⟨c0, q⟩, σ2, h2, h⟩ := h
  obtain ⟨i2, -, hq, hlen, hdone⟩ := runProgramTyped_spec hwf h2
  have hu : q.usedIdentPrefixes = p.usedIdentPrefixes :=
    (congrArg Program.usedIdentPrefixes hq).trans rfl
  replace h := bind_ok_inv _ _ h
  obtain ⟨_, σ3, h3, h⟩ := h
  rw [get_apply] at h3
  obtain ⟨-, rfl⟩ := ok_pair_inj h3
  dsimp only at h
  split at h
  · obtain ⟨h4, rfl⟩ := ok_pair_inj h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h4
    exact ⟨i2.1, hu, [], q.decls, rfl, hlen, hdone⟩
  · replace h := bind_ok_inv _ _ h
    obtain ⟨_, σ4, h4, h⟩ := h
    rw [modify_run h4] at h
    obtain ⟨h5, rfl⟩ := ok_pair_inj h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h5
    exact ⟨i2.1, hu, _, q.decls, by rw [List.map_map]; rfl, hlen, hdone⟩

/-- **The structure of a successful run of call elimination, for one procedure.**  A procedure
    of `p` at position `i` with a structured body `ss` is, in the output, at position `k + i`,
    where `k` is the number of opaque type declarations the run prepends, with a body `ss'`
    which, when `ss` defines no temporary, is `ss` with each call replaced by the contract of
    its callee (`BlockRel (CallReplaces p tv)`, where the temporaries avoid the names `tv` the
    pass collects when `avoid` is set), and whose temporaries are distinct. -/
theorem callElim'_body_blockRel {p p' : Program} {avoid c : Bool} {σ σ' : CoreTransformState}
    (h : CallElim.callElim' p avoid σ = (.ok (c, p'), σ')) (hwf : σ.genState.WF) :
    ∃ k, p'.decls.length = k + p.decls.length ∧
      ∀ (i : Nat) (proc : Procedure) (md : Imperative.MetaData Expression) (ss : Statements)
        (opq : Bool), p.decls[i]? = some (.proc proc md) → proc.body = .structured ss opq →
        ∃ ss', p'.decls[k + i]? = some (.proc { proc with body := .structured ss' opq } md) ∧
          (tmpsOf ss = [] → BlockRel (CallReplaces p
            (if avoid then p.varNames.insertMany (p.declaredNames ++ p.funcNames) else ∅))
            ss ss' ∧ (tmpsOf ss').Nodup) := by
  obtain ⟨-, -, names, ds, hdecls, hlen, hdone⟩ := callElim'_decls h hwf
  refine ⟨names.length, by simp [hdecls, hlen], fun i proc md ss opq hproc hbody => ?_⟩
  obtain ⟨d', hd', -, hd⟩ := hdone i _ hproc
  obtain ⟨ss', rfl, himp⟩ := hd proc md ss opq rfl hbody
  refine ⟨ss', ?_, himp⟩
  rw [hdecls, List.getElem?_append_right (by simp)]
  simpa using hd'

end Core.CallElim

end

public section

namespace Core.CallElim

open Core Core.Logic Core.Transform Imperative Imperative.Logic

attribute [local simp] Lambda.LTy.toMonoType?_forAll_nil

/-! ## Typed call entries -/

/-- **The callee's entry frame types its formals.**  The entry frame `σAO` of a call typed by
    `TyOf` (`CallTyped`) from a store conforming to `TyOf` binds each input and output formal
    to a value of its declared type, given that the call matches the callee's signature, whose
    output formals are distinct and whose `old` names are fresh. -/
theorem callEntry_typed {fac : Expression.Factory}
    {TyOf : Expression.Ident → Option Lambda.LMonoTy} {σ σAO : CoreStore} {q : Procedure}
    {args : List (CallArg Expression)} (hentry : CallEntry fac σ q args σAO)
    (hold : q.header.oldNamesFresh) (hm : WF.ArgsMatchSignature q args)
    (houtNd : q.header.outputs.keys.Nodup) (hσ : StoreConforms fac TyOf σ)
    (hty : CallTyped TyOf q args) :
    Hoare.Procedure.inputAsPredicate q ⟨σAO, fac⟩ ∧
      Hoare.Procedure.outputAsPredicate q ⟨σAO, fac⟩ := by
  have hwf := hσ.wellFormed
  have hinLen : (CallArg.inputArgs args).length = q.header.inputs.length :=
    WF.ArgsMatchSignature.inputArgs_length hm
  have hin : Hoare.Procedure.inputAsPredicate q ⟨σAO, fac⟩ := by
    intro x T hxT
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hxT
    have hilt : i < (CallArg.inputArgs args).length := by
      rw [hinLen]; exact (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨a, ha⟩ : ∃ a, (CallArg.inputArgs args)[i]? = some a :=
      ⟨_, List.getElem?_eq_getElem hilt⟩
    obtain ⟨e, v, he, hσAO, hev⟩ := callEntry_input_slot hentry hold hwf hi ha
    refine ⟨v, hσAO, ?_⟩
    cases a with
    | inArg e0 =>
      simp only [typedInputArgExpr, Option.some.injEq] at he
      subst he
      rcases hty.1 i x T e0 hi ha with ⟨m, y, rfl, hyT⟩ | ⟨hT, hann⟩
      · rw [Core.eval_fvar_of_wellFormedStore hwf] at hev
        obtain ⟨T', hT', hvT'⟩ := hσ y v hev
        rw [hyT, Option.some.injEq] at hT'
        subst hT'
        exact Hoare.Procedure.valueHasType_of_valueOfTy hvT'
      · exact Hoare.Procedure.valueHasType_of_valueOfTy
          (StoreConforms.valueOfTy_of_eval hσ hev hann hT)
    | inoutArg y =>
      cases he
      have hy : σ y = some v := by
        unfold createFvar at hev
        rwa [Core.eval_fvar_of_wellFormedStore hwf] at hev
      obtain ⟨T', hT', hvT'⟩ := hσ y v hy
      rw [hty.2.1 i x T y hi ha, Option.some.injEq] at hT'
      subst hT'
      exact Hoare.Procedure.valueHasType_of_valueOfTy hvT'
    | outArg w => exact absurd rfl (CallArg.inputArgs_not_outArg args _ (List.mem_of_getElem? ha) w)
  refine ⟨hin, ?_⟩
  intro z T hzT
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hzT
  have hzk : q.header.outputs.keys[k]? = some z := (ListMap.keys_values_getElem?_of_toList hk).1
  have hklt : k < (CallArg.getLhs args).length := by
    rw [hm.resultCount]; exact (List.getElem?_eq_some_iff.1 hk).1
  obtain ⟨y, hy⟩ : ∃ y, (CallArg.getLhs args)[k]? = some y :=
    ⟨_, List.getElem?_eq_getElem hklt⟩
  have heq := callEntry_output_slot hentry hold hwf hm houtNd hzk hy
  -- The output formal is bound in the frame.
  have hbound : (σAO z).isSome := by
    have hzo : z ∈ q.header.outputs.keys := List.mem_of_getElem? hzk
    obtain ⟨_, _, -, -, σA, σIO, hinitA, hinitIO, hAO⟩ := hentry
    rw [hAO, Procedure.withOldSnapshots_inoutParams_eq hold (List.mem_append_right _ hzo)]
    by_cases hoo : z ∈ Calls.outputOnlyParams (P := Expression) q.header
    · obtain ⟨w, hw, -⟩ := InitStates.exists_slot (Q := fun _ => True) hinitIO
        (fun _ _ => trivial) hoo
      rw [hw]; rfl
    · rw [InitStates.eq_of_not_mem hinitIO hoo]
      have hzi : z ∈ q.header.inputs.keys := by
        have : ¬ (z ∈ q.header.outputs.keys.filter
            (fun z => !q.header.inputs.keys.contains z)) := hoo
        simpa [List.mem_filter, hzo] using this
      obtain ⟨w, hw, -⟩ := InitStates.exists_slot (Q := fun _ => True) hinitA
        (fun _ _ => trivial) hzi
      rw [hw]; rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hbound
  refine ⟨v, hv, ?_⟩
  obtain ⟨T', hT', hvT'⟩ := hσ y v (heq ▸ hv)
  rw [hty.2.2 k z T y hk hy, Option.some.injEq] at hT'
  subst hT'
  exact Hoare.Procedure.valueHasType_of_valueOfTy hvT'

/-! ## Replacements: the parts of a target list -/

mutual
/-- A relation between statements whose replaced commands are among `K` relates them under
    the replacement relation restricted to `K`. -/
theorem StmtRel.restrict {R : Command → List Command → Prop} {K : List Command}
    {s s' : Statement} (h : StmtRel R s s') (hK : ∀ c ∈ stmtCmds s, c ∈ K) :
    StmtRel (fun c cs => R c cs ∧ c ∈ K) s s' := by
  match h with
  | .cmd c => exact .cmd c
  | .block hb => exact .block (hb.restrict hK)
  | .ite ht he =>
    exact .ite (ht.restrict fun c hc => hK c (List.mem_append_left _ hc))
      (he.restrict fun c hc => hK c (List.mem_append_right _ hc))
  | .loop hb => exact .loop (hb.restrict hK)
  | .exit => exact .exit
  | .typeDecl => exact .typeDecl

/-- `StmtRel.restrict` for lists. -/
theorem BlockRel.restrict {R : Command → List Command → Prop} {K : List Command}
    {ss ss' : Statements} (h : BlockRel R ss ss') (hK : ∀ c ∈ stmtsCmds ss, c ∈ K) :
    BlockRel (fun c cs => R c cs ∧ c ∈ K) ss ss' := by
  match h with
  | .nil => exact .nil
  | .cons hs hr =>
    exact .cons (hs.restrict fun c hc => hK c (List.mem_append_left _ hc))
      (hr.restrict fun c hc => hK c (List.mem_append_right _ hc))
  | .call hR hr =>
    refine .call ⟨hR, hK _ (List.mem_append_left _ (by simp [stmtCmds]))⟩
      (hr.restrict fun c hc => hK c (List.mem_append_right _ hc))
end

mutual
/-- A statement and its target have the same `exit` targets. -/
theorem StmtRel.labels {R : Command → List Command → Prop} {s s' : Statement}
    (h : StmtRel R s s') : Stmt.labels s' = Stmt.labels s := by
  match h with
  | .cmd _ | .exit | .typeDecl => rfl
  | .block hb => simp [Stmt.labels, hb.labels]
  | .ite ht he => simp [Stmt.labels, ht.labels, he.labels]
  | .loop hb => simp [Stmt.labels, hb.labels]

/-- A list and its target have the same `exit` targets. -/
theorem BlockRel.labels {R : Command → List Command → Prop} {ss ss' : Statements}
    (h : BlockRel R ss ss') : Block.labels ss' = Block.labels ss := by
  match h with
  | .nil => rfl
  | .cons hs hr => simp [Block.labels, hs.labels, hr.labels]
  | .call _ hr =>
    rw [Block.labels_append, Block.labels_map_cmd (fun c => c)]
    simp [hr.labels, Block.labels, Stmt.labels]
end

mutual
/-- A statement and its target have the same loop measures. -/
theorem StmtRel.measures {R : Command → List Command → Prop} {s s' : Statement}
    (h : StmtRel R s s') : Stmt.measures s' = Stmt.measures s := by
  match h with
  | .cmd _ | .exit | .typeDecl => rfl
  | .block hb => simp [Stmt.measures, hb.measures]
  | .ite ht he => simp [Stmt.measures, ht.measures, he.measures]
  | .loop hb => simp [Stmt.measures, hb.measures]

/-- A list and its target have the same loop measures. -/
theorem BlockRel.measures {R : Command → List Command → Prop} {ss ss' : Statements}
    (h : BlockRel R ss ss') : Block.measures ss' = Block.measures ss := by
  match h with
  | .nil => rfl
  | .cons hs hr => simp [Block.measures, hs.measures, hr.measures]
  | .call _ hr =>
    rw [Block.measures_append, Block.measures_map_cmd (fun c => c)]
    simp [hr.measures, Block.measures, Stmt.measures]
end

mutual
/-- A variable the target of a statement defines is one the statement defines, or one a
    replacement defines. -/
theorem StmtRel.mem_definedVars {R : Command → List Command → Prop} {Q : Expression.Ident → Prop}
    (hR : ∀ c cs, R c cs → ∀ b, ∀ x ∈ Block.definedVars (P := Expression) (cs.map .cmd) b, Q x)
    {s s' : Statement} (h : StmtRel R s s') (b : Bool) (x : Expression.Ident)
    (hx : x ∈ Stmt.definedVars (P := Expression) s' b) :
    x ∈ Stmt.definedVars (P := Expression) s b ∨ Q x := by
  match h with
  | .cmd _ | .exit | .typeDecl => exact .inl hx
  | .block hb =>
    cases b
    · simpa [Stmt.definedVars] using hb.mem_definedVars hR false x (by simpa using hx)
    · simp at hx
  | .ite ht he =>
    cases b
    · simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact (ht.mem_definedVars hR false x hx).imp_left .inl
      · exact (he.mem_definedVars hR false x hx).imp_left .inr
    · simp at hx
  | .loop hb =>
    cases b
    · simpa [Stmt.definedVars] using hb.mem_definedVars hR false x (by simpa using hx)
    · simp at hx

/-- `StmtRel.mem_definedVars` for lists. -/
theorem BlockRel.mem_definedVars {R : Command → List Command → Prop}
    {Q : Expression.Ident → Prop}
    (hR : ∀ c cs, R c cs → ∀ b, ∀ x ∈ Block.definedVars (P := Expression) (cs.map .cmd) b, Q x)
    {ss ss' : Statements} (h : BlockRel R ss ss') (b : Bool) (x : Expression.Ident)
    (hx : x ∈ Block.definedVars (P := Expression) ss' b) :
    x ∈ Block.definedVars (P := Expression) ss b ∨ Q x := by
  match h with
  | .nil => exact .inl hx
  | .cons hs hr =>
    simp only [Block.definedVars, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (hs.mem_definedVars hR b x hx).imp_left .inl
    · exact (hr.mem_definedVars hR b x hx).imp_left .inr
  | .call hc hr =>
    rw [Block.definedVars_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact .inr (hR _ _ hc b x hx)
    · simp only [Block.definedVars, List.mem_append]
      exact (hr.mem_definedVars hR b x hx).imp_left .inr
end

mutual
/-- A type the target of a statement declares is one the statement declares, or one a
    replacement declares. -/
theorem StmtRel.mem_initTypes {R : Command → List Command → Prop} {Q : Expression.Ty → Prop}
    (hR : ∀ c cs, R c cs →
      ∀ ty ∈ Block.initTypes (P := Expression) (C := Command) (cs.map .cmd), Q ty)
    {s s' : Statement} (h : StmtRel R s s') (ty : Expression.Ty)
    (hx : ty ∈ Stmt.initTypes (P := Expression) (C := Command) s') :
    ty ∈ Stmt.initTypes (P := Expression) (C := Command) s ∨ Q ty := by
  match h with
  | .cmd _ | .exit | .typeDecl => exact .inl hx
  | .block hb => exact hb.mem_initTypes hR ty hx
  | .ite ht he =>
    simp only [Stmt.initTypes, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (ht.mem_initTypes hR ty hx).imp_left .inl
    · exact (he.mem_initTypes hR ty hx).imp_left .inr
  | .loop hb => exact hb.mem_initTypes hR ty hx

/-- `StmtRel.mem_initTypes` for lists. -/
theorem BlockRel.mem_initTypes {R : Command → List Command → Prop} {Q : Expression.Ty → Prop}
    (hR : ∀ c cs, R c cs →
      ∀ ty ∈ Block.initTypes (P := Expression) (C := Command) (cs.map .cmd), Q ty)
    {ss ss' : Statements} (h : BlockRel R ss ss') (ty : Expression.Ty)
    (hx : ty ∈ Block.initTypes (P := Expression) (C := Command) ss') :
    ty ∈ Block.initTypes (P := Expression) (C := Command) ss ∨ Q ty := by
  match h with
  | .nil => exact .inl hx
  | .cons hs hr =>
    simp only [Block.initTypes, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (hs.mem_initTypes hR ty hx).imp_left .inl
    · exact (hr.mem_initTypes hR ty hx).imp_left .inr
  | .call hc hr =>
    rw [Block.initTypes_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact .inr (hR _ _ hc ty hx)
    · simp only [Block.initTypes, List.mem_append]
      exact (hr.mem_initTypes hR ty hx).imp_left .inr
end

/-! ## Def-use well-formedness of the target -/

/-- A statement and its target define the same variables in their enclosing scope. -/
theorem StmtRel.definedVars_true {R : Command → List Command → Prop} {s s' : Statement}
    (h : StmtRel R s s') :
    Stmt.definedVars (P := Expression) s' true = Stmt.definedVars (P := Expression) s true := by
  cases h <;> rfl

/-- What call elimination's def-use argument needs of a replacement `cs` of a command `c`:
    `c` is a call, `cs` defines only temporaries, and `cs` is def-use well formed wherever `c`
    is and no temporary is defined. -/
@[expose] def ReplacementDefUse (df : Expression.Ident → Bool) (c : Command)
    (cs : List Command) : Prop :=
  (∃ n tyArgs args md, c = .call n tyArgs args md) ∧
  (∀ b, ∀ x ∈ Block.definedVars (P := Expression) (cs.map .cmd) b, isReserved x) ∧
  ((Block.definedVars (P := Expression) (cs.map .cmd) Bool.false).Nodup →
    ∀ D : Expression.Ident → Bool, (∀ x, isReserved x → D x = Bool.false) →
    Stmt.defUseWellFormed D df (.cmd c) = Bool.true →
    Block.defUseWellFormed D df (cs.map .cmd) = Bool.true)

mutual
/-- **The target of a def-use well-formed statement is def-use well formed**, when each
    replacement is where its command is (`ReplacementDefUse`), the temporaries of the target are
    distinct, and no temporary is defined. -/
theorem StmtRel.defUseWellFormed {R : Command → List Command → Prop}
    {df : Expression.Ident → Bool} (hR : ∀ c cs, R c cs → ReplacementDefUse df c cs)
    {s s' : Statement} (h : StmtRel R s s') (hnd : (tmpsOf [s']).Nodup)
    (hsrc : ∀ x ∈ Stmt.definedVars (P := Expression) s Bool.false, ¬ isReserved x)
    {D : Expression.Ident → Bool} (hD : ∀ x, isReserved x → D x = Bool.false)
    (hdu : Stmt.defUseWellFormed D df s = Bool.true) :
    Stmt.defUseWellFormed D df s' = Bool.true := by
  match h with
  | .cmd _ | .exit | .typeDecl => exact hdu
  | .block hb =>
    rw [tmpsOf_block] at hnd
    exact hb.defUseWellFormed hR hnd (by simpa [Stmt.definedVars] using hsrc) hD hdu
  | .ite ht he =>
    rw [tmpsOf_ite, List.nodup_append] at hnd
    simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hsrc
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    exact ⟨⟨hdu.1.1, ht.defUseWellFormed hR hnd.1 (fun x hx => hsrc x (.inl hx)) hD hdu.1.2⟩,
      he.defUseWellFormed hR hnd.2.1 (fun x hx => hsrc x (.inr hx)) hD hdu.2⟩
  | .loop hb =>
    rw [tmpsOf_loop] at hnd
    simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte] at hsrc
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    exact ⟨hdu.1, hb.defUseWellFormed hR hnd hsrc hD hdu.2⟩

/-- `StmtRel.defUseWellFormed` for lists. -/
theorem BlockRel.defUseWellFormed {R : Command → List Command → Prop}
    {df : Expression.Ident → Bool} (hR : ∀ c cs, R c cs → ReplacementDefUse df c cs)
    {ss ss' : Statements} (h : BlockRel R ss ss') (hnd : (tmpsOf ss').Nodup)
    (hsrc : ∀ x ∈ Block.definedVars (P := Expression) ss Bool.false, ¬ isReserved x)
    {D : Expression.Ident → Bool} (hD : ∀ x, isReserved x → D x = Bool.false)
    (hdu : Block.defUseWellFormed D df ss = Bool.true) :
    Block.defUseWellFormed D df ss' = Bool.true := by
  match h with
  | .nil => exact hdu
  | .cons (s := s) (s' := s') hs hr =>
    rw [tmpsOf_cons, List.nodup_append] at hnd
    simp only [Block.definedVars, List.mem_append] at hsrc
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    rw [hs.definedVars_true]
    refine ⟨hs.defUseWellFormed hR hnd.1 (fun x hx => hsrc x (.inl hx)) hD hdu.1,
      hr.defUseWellFormed hR hnd.2.1 (fun x hx => hsrc x (.inr hx)) (fun x hx => ?_) hdu.2⟩
    simp only [hD x hx, Bool.false_or, decide_eq_false_iff_not]
    exact fun hm => hsrc x (.inl (Stmt.definedVars_true_subset_false (fun _ _ h => h) hm)) hx
  | .call (c := c) (cs := cs) (rest' := rest') hc hr =>
    obtain ⟨⟨n, tyArgs, args, md, rfl⟩, htmp, hrep⟩ := hR _ _ hc
    have hnd' := hnd
    rw [tmpsOf_append] at hnd'
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu
    have hfresh : (fun x => D x || decide (x ∈ Stmt.definedVars (P := Expression)
        (Stmt.cmd (CmdExt.call n tyArgs args md) : Statement) true)) = D := by
      funext x; simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars]
    rw [hfresh] at hdu
    have hsrc' : ∀ x ∈ Block.definedVars (P := Expression) _ Bool.false, ¬ isReserved x :=
      fun x hx => hsrc x (by simpa [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars,
        CmdExt.definedVars] using hx)
    rw [Block.defUseWellFormed_append, Bool.and_eq_true]
    have hndc : (Block.definedVars (P := Expression) (cs.map .cmd) Bool.false).Nodup := by
      have h1 := (List.nodup_append.1 hnd').1
      rwa [tmpsOf, List.filter_eq_self.2 fun x hx => by
        simpa using htmp Bool.false x hx] at h1
    refine ⟨hrep hndc D hD hdu.1, Block.defUse_grow rest' D _ df ⟨fun x hx => by simp [hx],
      fun x hx => ?_⟩ (hr.defUseWellFormed hR (List.nodup_append.1 hnd').2.1 hsrc' hD hdu.2)⟩
    simp only [Bool.or_eq_left_iff_imp, decide_eq_true_eq]
    intro hm
    rw [Block.definedVars_map_cmd_flag] at hm
    have ht := htmp false x hm
    exact absurd (List.false_of_nodup_append_mem hnd' (mem_tmpsOf.2 ⟨hm, ht⟩)
      (mem_tmpsOf.2 ⟨hx, ht⟩))
      id
end

/-! ## Annotations of the target -/

/-- The invariant of the typing `Γ` along the target, where the source has the defined names
    `D`: every defined name is not a temporary and is typed, and `Γ` types every name that is
    not a temporary as `TyOf` does. -/
@[expose] def TypingInv (TyOf : Expression.Ident → Option Lambda.LMonoTy)
    (D : Expression.Ident → Bool) (Γ : VarTyping Expression) : Prop :=
  (∀ x, D x = Bool.true → ¬ isReserved x ∧ (Γ x).isSome) ∧
  (∀ x t, ¬ isReserved x → Γ x = some t → Expression.liftTy TyOf x = some t)

/-- Under the invariant, occurrences of defined names annotated as `TyOf` types them are
    annotated as `Γ` types them. -/
theorem TypingInv.annotates {TyOf : Expression.Ident → Option Lambda.LMonoTy}
    {D : Expression.Ident → Bool} {Γ : VarTyping Expression} (hI : TypingInv TyOf D Γ)
    {occs : List (Expression.Ident × Expression.Ty)} (hG : (Expression.liftTy TyOf).annotates occs)
    (hD : ∀ x t, (x, t) ∈ occs → D x = Bool.true) : Γ.annotates occs := by
  intro x t hx
  obtain ⟨hnt, hs⟩ := hI.1 x (hD x t hx)
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hs
  rw [ht', ← hG x t hx, hI.2 x t' hnt ht']

/-- Extending a typing by definitions of temporaries keeps the invariant. -/
theorem TypingInv.extend_tmps {TyOf : Expression.Ident → Option Lambda.LMonoTy}
    {D : Expression.Ident → Bool} {Γ : VarTyping Expression} (hI : TypingInv TyOf D Γ)
    {d : List (Expression.Ident × Expression.Ty)} (hd : ∀ p ∈ d, isReserved p.1) :
    TypingInv TyOf D (Γ.extend d) := by
  refine ⟨fun x hx => ⟨(hI.1 x hx).1, VarTyping.extend_isSome d (hI.1 x hx).2⟩,
    fun x t hnt hx => ?_⟩
  rw [VarTyping.extend_of_not_mem fun hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    exact hnt (hd p hp)] at hx
  exact hI.2 x t hnt hx

/-- `TypingInv.extend_tmps` through a list of statements. -/
theorem TypingInv.extendTyping_tmps {TyOf : Expression.Ident → Option Lambda.LMonoTy}
    {D : Expression.Ident → Bool} {Γ : VarTyping Expression} {ss : Statements}
    (hI : TypingInv TyOf D Γ)
    (hd : ∀ s ∈ ss, ∀ p ∈ Stmt.typedDefinedVars (P := Expression) (C := Command) s,
      isReserved p.1) :
    TypingInv TyOf D (Block.extendTyping Γ ss) := by
  induction ss generalizing Γ with
  | nil => exact hI
  | cons s ss ih =>
    exact ih (hI.extend_tmps (hd s (List.mem_cons_self ..)))
      fun s' hs' => hd s' (List.mem_cons_of_mem _ hs')

/-- A statement and its target give the same typed definitions in their scope. -/
theorem StmtRel.typedDefinedVars {R : Command → List Command → Prop} {s s' : Statement}
    (h : StmtRel R s s') :
    Stmt.typedDefinedVars (P := Expression) (C := Command) s' =
      Stmt.typedDefinedVars (P := Expression) (C := Command) s := by
  cases h <;> rfl

/-- What call elimination's annotation argument needs of a replacement `cs` of a command `c`:
    `c` is a call, `cs` gives typed definitions only of temporaries, and `cs` is annotated as
    `Γ` types its names wherever the invariant holds, `c` is def-use well formed and annotated
    as `TyOf` types its names. -/
@[expose] def ReplacementFvars (TyOf : Expression.Ident → Option Lambda.LMonoTy)
    (df : Expression.Ident → Bool) (c : Command) (cs : List Command) : Prop :=
  (∃ n tyArgs args md, c = .call n tyArgs args md) ∧
  (∀ s ∈ cs.map Stmt.cmd, ∀ p ∈ Stmt.typedDefinedVars (P := Expression) (C := Command) s,
    isReserved p.1) ∧
  (∀ x ∈ Block.definedVars (P := Expression) (cs.map .cmd) Bool.false, isReserved x) ∧
  ((Block.definedVars (P := Expression) (cs.map .cmd) Bool.false).Nodup →
    ∀ (D : Expression.Ident → Bool) (Γ : VarTyping Expression), TypingInv TyOf D Γ →
    Stmt.defUseWellFormed D df (.cmd c) = Bool.true →
    Stmt.fvarTypesWellAnnotated (Expression.liftTy TyOf) (.cmd c) →
    Block.fvarTypesWellAnnotated Γ (cs.map .cmd))

mutual
/-- **The target of a statement is annotated as the target's typing walk types its names**,
    when the source is annotated as `TyOf` types them, declares at `TyOf` types, is def-use
    well formed, defines no temporary, and each replacement is annotated
    (`ReplacementFvars`). -/
theorem StmtRel.fvarTypesWellAnnotated {R : Command → List Command → Prop}
    {TyOf : Expression.Ident → Option Lambda.LMonoTy} {df : Expression.Ident → Bool}
    (hR : ∀ c cs, R c cs → ReplacementFvars TyOf df c cs)
    {s s' : Statement} (h : StmtRel R s s') (hnd : (tmpsOf [s']).Nodup)
    (hinit : ∀ c ∈ stmtCmds s, Command.InitUniform TyOf c)
    (hsrc : ∀ x ∈ Stmt.definedVars (P := Expression) s Bool.false, ¬ isReserved x)
    (hG : Stmt.fvarTypesWellAnnotated (Expression.liftTy TyOf) s)
    {D : Expression.Ident → Bool} {Γ : VarTyping Expression} (hI : TypingInv TyOf D Γ)
    (hdu : Stmt.defUseWellFormed D df s = Bool.true) :
    Stmt.fvarTypesWellAnnotated Γ s' := by
  match h with
  | .cmd c =>
    refine hI.annotates hG fun x t hx => ?_
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at hdu
    exact hdu.1.1.1 x (Cmd.mem_getVars_of_typed c hx)
  | .exit | .typeDecl => trivial
  | .block hb =>
    rw [tmpsOf_block] at hnd
    exact hb.fvarTypesWellAnnotated hR hnd hinit (by simpa [Stmt.definedVars] using hsrc) hG hI hdu
  | .ite (g := g) ht he =>
    rw [tmpsOf_ite, List.nodup_append] at hnd
    simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hsrc
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at hdu
    obtain ⟨hgG, htG, heG⟩ := hG
    refine ⟨hI.annotates hgG fun x t hx => hdu.1.1.1 x (ExprOrNondet.mem_getVars_of_typed g hx),
      ht.fvarTypesWellAnnotated hR hnd.1 (fun c hc => hinit c (List.mem_append_left _ hc))
        (fun x hx => hsrc x (.inl hx)) htG hI hdu.1.2,
      he.fvarTypesWellAnnotated hR hnd.2.1 (fun c hc => hinit c (List.mem_append_right _ hc))
        (fun x hx => hsrc x (.inr hx)) heG hI hdu.2⟩
  | .loop (g := g) (m := m) (inv := inv) hb =>
    rw [tmpsOf_loop] at hnd
    simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte] at hsrc
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at hdu
    obtain ⟨hgG, hmG, hiG, hbG⟩ := hG
    obtain ⟨⟨⟨⟨⟨⟨hgv, -⟩, hmv⟩, -⟩, hiv⟩, -⟩, hbdu⟩ := hdu
    refine ⟨hI.annotates hgG fun x t hx => hgv x (ExprOrNondet.mem_getVars_of_typed g hx),
      hI.annotates hmG fun x t hx => ?_, hI.annotates hiG fun x t hx => ?_,
      hb.fvarTypesWellAnnotated hR hnd hinit hsrc hbG hI hbdu⟩
    · cases m with
      | none => simp at hx
      | some m =>
        exact hmv x (by simpa using LawfulHasFvars.mem_getFvars_of_typed _ _ _ (by simpa using hx))
    · obtain ⟨lp, hlp, hx⟩ := List.mem_flatMap.1 hx
      exact hiv x (List.mem_flatMap.2 ⟨lp, hlp, LawfulHasFvars.mem_getFvars_of_typed _ _ _ hx⟩)

/-- `StmtRel.fvarTypesWellAnnotated` for lists. -/
theorem BlockRel.fvarTypesWellAnnotated {R : Command → List Command → Prop}
    {TyOf : Expression.Ident → Option Lambda.LMonoTy} {df : Expression.Ident → Bool}
    (hR : ∀ c cs, R c cs → ReplacementFvars TyOf df c cs)
    {ss ss' : Statements} (h : BlockRel R ss ss') (hnd : (tmpsOf ss').Nodup)
    (hinit : Statements.InitsUniform TyOf ss)
    (hsrc : ∀ x ∈ Block.definedVars (P := Expression) ss Bool.false, ¬ isReserved x)
    (hG : Block.fvarTypesWellAnnotated (Expression.liftTy TyOf) ss)
    {D : Expression.Ident → Bool} {Γ : VarTyping Expression} (hI : TypingInv TyOf D Γ)
    (hdu : Block.defUseWellFormed D df ss = Bool.true) :
    Block.fvarTypesWellAnnotated Γ ss' := by
  match h with
  | .nil => trivial
  | .cons (s := s) (s' := s') hs hr =>
    rw [tmpsOf_cons, List.nodup_append] at hnd
    simp only [Block.definedVars, List.mem_append] at hsrc
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu
    have hinit₁ : ∀ c ∈ stmtCmds s, Command.InitUniform TyOf c := fun c hc =>
      hinit c (List.mem_append_left _ hc)
    have hext := Expression.liftTy_extend (Statement.typedDefinedVars_uniform hinit₁)
    obtain ⟨hsG, hrG⟩ := hG
    rw [hext] at hrG
    refine ⟨hs.fvarTypesWellAnnotated hR hnd.1 hinit₁ (fun x hx => hsrc x (.inl hx)) hsG hI
      hdu.1, ?_⟩
    rw [hs.typedDefinedVars]
    refine hr.fvarTypesWellAnnotated hR hnd.2.1 (fun c hc => hinit c (List.mem_append_right _ hc))
      (fun x hx => hsrc x (.inr hx)) hrG ⟨fun x hx => ?_, fun x t hnt hx => ?_⟩ hdu.2
    · rcases Bool.or_eq_true _ _ ▸ hx with hx | hx
      · exact ⟨(hI.1 x hx).1, VarTyping.extend_isSome _ (hI.1 x hx).2⟩
      · have hm := of_decide_eq_true hx
        refine ⟨fun ht =>
          hsrc x (.inl (Stmt.definedVars_true_subset_false (fun _ _ h => h) hm)) ht, ?_⟩
        rw [Stmt.definedVars_true_eq_typed] at hm
        simp only [VarTyping.extend]
        split
        · rfl
        · rename_i hnone
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
          exact absurd (List.find?_eq_none.1 hnone p hp) (by simp)
    · simp only [VarTyping.extend] at hx
      split at hx
      · rename_i p hp
        cases hx
        have hpy : p.1 = x := by simpa using List.find?_some hp
        rw [← hpy]
        exact Statement.typedDefinedVars_uniform hinit₁ p (List.mem_of_find?_eq_some hp)
      · exact hI.2 x t hnt hx
  | .call (c := c) (cs := cs) hc hr =>
    obtain ⟨⟨n, tyArgs, args, md, rfl⟩, htmp, htmpd, hrep⟩ := hR _ _ hc
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu
    have hfresh : (fun x => D x || decide (x ∈ Stmt.definedVars (P := Expression)
        (Stmt.cmd (CmdExt.call n tyArgs args md) : Statement) true)) = D := by
      funext x; simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars]
    rw [hfresh] at hdu
    obtain ⟨hcG, hrG⟩ := hG
    have hnil : (Expression.liftTy TyOf).extend
        (Stmt.typedDefinedVars (P := Expression) (C := Command)
          (.cmd (CmdExt.call n tyArgs args md))) = Expression.liftTy TyOf := rfl
    rw [hnil] at hrG
    have hnd' := hnd
    rw [tmpsOf_append] at hnd'
    have hndc : (Block.definedVars (P := Expression) (cs.map .cmd) Bool.false).Nodup := by
      have h1 := (List.nodup_append.1 hnd').1
      rwa [tmpsOf, List.filter_eq_self.2 fun x hx => by
        simpa using htmpd x hx] at h1
    rw [Block.fvarTypesWellAnnotated_append]
    exact ⟨hrep hndc D Γ hI hdu.1 hcG, hr.fvarTypesWellAnnotated hR (List.nodup_append.1 hnd').2.1
      (fun c' hc' => hinit c' (List.mem_append_right _ hc'))
      (fun x hx => hsrc x (by simpa [Block.definedVars, Stmt.definedVars,
        HasVarsImp.definedVars, CmdExt.definedVars] using hx))
      hrG (hI.extendTyping_tmps htmp) hdu.2⟩
end

/-! ## The variables the replacement of a call reads -/

/-- What a free-variable occurrence `(x, τ)` of a substituted contract expression of the
    replacement of a call to `q` with arguments `args` and temporaries `as`, `ds` is: an
    argument temporary at its input formal's type, a result variable at its output formal's
    type, or an `old` temporary at its type in `oldTys`. -/
@[expose] def RepOcc (q : Procedure) (args : List (CallArg Expression))
    (as ds : List Expression.Ident) (oldTys : List Expression.Ty) (x : Expression.Ident)
    (τ : Option Lambda.LMonoTy) : Prop :=
  (∃ (i : Nat) (T : Lambda.LMonoTy), as[i]? = some x ∧
    (ListMap.values q.header.inputs)[i]? = some T ∧ τ = some T) ∨
  (∃ (j : Nat) (T : Lambda.LMonoTy), (CallArg.getLhs args)[j]? = some x ∧
    (ListMap.values q.header.outputs)[j]? = some T ∧ τ = some T) ∨
  (∃ (k : Nat) (ty : Expression.Ty), ds[k]? = some x ∧ oldTys[k]? = some ty ∧
    τ = ty.toMonoType?)

/-- A free-variable occurrence of an image of the substitution of the formals in the
    preconditions or postconditions is an argument temporary or a result variable. -/
theorem repOcc_of_formalImage {q : Procedure} {args : List (CallArg Expression)}
    {as ds : List Expression.Ident} {oldTys : List Expression.Ty} {r : Expression.Expr}
    (hr : r ∈ createTypedFvars (as.zip (Lambda.LMonoTySignature.toTrivialLTy
        q.header.inputs).unzip.2) ∨
      r ∈ createTypedFvars ((CallArg.getLhs args).zip (Lambda.LMonoTySignature.toTrivialLTy
        q.header.outputs).unzip.2))
    {x : Expression.Ident} {τ : Option Lambda.LMonoTy} (hx : (x, τ) ∈ Lambda.LExpr.freeVars r) :
    RepOcc q args as ds oldTys x τ := by
  rcases hr with hr | hr
  · obtain ⟨i, ty, hxi, hty, rfl⟩ := mem_freeVars_createTypedFvars hr hx
    rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?] at hty
    obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.1 hty
    exact Or.inl ⟨i, T, hxi, hT, rfl⟩
  · obtain ⟨j, ty, hxj, hty, rfl⟩ := mem_freeVars_createTypedFvars hr hx
    rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?] at hty
    obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.1 hty
    exact Or.inr (Or.inl ⟨j, T, hxj, hT, rfl⟩)

/-- The substitution of the formals in the preconditions finds every formal. -/
theorem preSubst_isSome {q : Procedure} {args : List (CallArg Expression)}
    {as : List Expression.Ident} (hinNd : q.header.inputs.keys.Nodup)
    (houtNd : q.header.outputs.keys.Nodup) (haslen : q.header.inputs.length ≤ as.length)
    (hlhslen : q.header.outputs.length ≤ (CallArg.getLhs args).length) {x : Expression.Ident}
    (hx : x ∈ formals q) : (Map.find? (preSubst q args as) x).isSome := by
  have hl1 : q.header.inputs.keys.length ≤ (createTypedFvars
      (as.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2)).length := by
    rw [createTypedFvars_length, List.length_zip,
      Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length,
      ListMap.keys.length]; omega
  have hl2 : q.header.outputs.keys.length ≤ (createTypedFvars ((CallArg.getLhs args).zip
      (Lambda.LMonoTySignature.toTrivialLTy q.header.outputs).unzip.2)).length := by
    rw [createTypedFvars_length, List.length_zip,
      Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length,
      ListMap.keys.length]; omega
  simp only [preSubst]
  rw [Map.find?_append]
  by_cases hxi : x ∈ q.header.inputs.keys
  · obtain ⟨_, _, _, _, hf⟩ := Map.find?_zip_of_mem hinNd hl1 hxi
    rw [hf]; rfl
  · have hxo : x ∈ q.header.outputs.keys := by
      rcases List.mem_append.1 hx with h | h
      · exact absurd h hxi
      · exact h
    rw [Map.find?_zip_of_not_mem _ _ hxi]
    obtain ⟨_, _, _, _, hf⟩ := Map.find?_zip_of_mem houtNd hl2 hxo
    rw [hf]; rfl

/-- **What the assertions of the preconditions read.**  A free-variable occurrence of a
    precondition whose free variables are formals, with the formals substituted, is an argument
    temporary or a result variable at its formal's type. -/
theorem preSubst_repOcc {q : Procedure} {args : List (CallArg Expression)}
    {as ds : List Expression.Ident} {oldTys : List Expression.Ty}
    (hinNd : q.header.inputs.keys.Nodup) (houtNd : q.header.outputs.keys.Nodup)
    (haslen : q.header.inputs.length ≤ as.length)
    (hlhslen : q.header.outputs.length ≤ (CallArg.getLhs args).length) {e : Expression.Expr}
    (hscope : ∀ x ∈ HasFvars.getFvars (P := Expression) e, x ∈ formals q)
    {x : Expression.Ident} {τ : Option Lambda.LMonoTy}
    (hx : (x, τ) ∈ Lambda.LExpr.freeVars (Lambda.LExpr.substFvars e (preSubst q args as))) :
    RepOcc q args as ds oldTys x τ := by
  rw [Lambda.LExpr.substFvars_eq_substFvarsBy (T := CoreLParams)] at hx
  rcases Lambda.LExpr.mem_freeVars_substFvarsBy hx with ⟨hm, hn⟩ | ⟨y, tyy, r, -, hr, hxr⟩
  · have hsome := preSubst_isSome hinNd houtNd haslen hlhslen (hscope x
      (Lambda.LExpr.mem_getVars_of_mem_freeVars hm))
    rw [hn] at hsome; cases hsome
  · have hmem : (_ : _ × _) ∈ (_ : List _) := Map.find?_mem _ _ _ hr
    simp only [preSubst, List.mem_append] at hmem
    exact repOcc_of_formalImage (hmem.imp (fun h => (List.of_mem_zip h).2)
      (fun h => (List.of_mem_zip h).2)) hxr

/-- The substitution of the formals in the postconditions finds every formal. -/
theorem postSubst_isSome {q : Procedure} {args : List (CallArg Expression)}
    {as : List Expression.Ident} (hinNd : q.header.inputs.keys.Nodup)
    (houtNd : q.header.outputs.keys.Nodup) (haslen : q.header.inputs.length ≤ as.length)
    (hlhslen : q.header.outputs.length ≤ (CallArg.getLhs args).length) {x : Expression.Ident}
    (hx : x ∈ formals q) : (Map.find? (postSubst q args as) x).isSome := by
  have hl1 : q.header.inputs.keys.length ≤ (createTypedFvars
      (as.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2)).length := by
    rw [createTypedFvars_length, List.length_zip,
      Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length,
      ListMap.keys.length]; omega
  have hl2 : q.header.outputs.keys.length ≤ (createTypedFvars ((CallArg.getLhs args).zip
      (Lambda.LMonoTySignature.toTrivialLTy q.header.outputs).unzip.2)).length := by
    rw [createTypedFvars_length, List.length_zip,
      Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length,
      ListMap.keys.length]; omega
  simp only [postSubst]
  rw [Map.find?_append]
  by_cases hxo : x ∈ q.header.outputs.keys
  · obtain ⟨_, _, _, _, hf⟩ := Map.find?_zip_of_mem houtNd hl2 hxo
    rw [hf]; rfl
  · have hxi : x ∈ q.header.inputs.keys := by
      rcases List.mem_append.1 hx with h | h
      · exact h
      · exact absurd h hxo
    rw [Map.find?_zip_of_not_mem _ _ hxo]
    have hc : (!(ListMap.keys q.header.outputs).contains x) = Bool.true := by
      simpa [List.contains_iff_mem] using hxo
    obtain ⟨_, _, _, _, hf⟩ := Map.find?_zip_of_mem hinNd hl1 hxi
    have key := (Map.find?_filter_key ((ListMap.keys q.header.inputs).zip
      (createTypedFvars (as.zip (List.unzip q.header.inputs.toTrivialLTy).snd)))
      (fun id => !q.header.outputs.keys.contains id) x).trans
      (by simp only [hc, ↓reduceIte]; exact hf)
    exact Option.isSome_iff_exists.2 ⟨_, key⟩

/-- When the postconditions read `old` only of in-out formals, the substitution of `old` names
    is that of the `old` names of the in-out formals in `oldPairs` by their temporaries. -/
theorem oldSubst_find? {p : Program} {q : Procedure} {args : List (CallArg Expression)}
    {ds : List Expression.Ident} {oldTys : List Expression.Ty} (hspec : WF.WFSpecProp p q.spec q)
    (hfOld : ∀ x ∈ formals q, ∀ s, x ≠ CoreIdent.mkOld s) (x : Expression.Ident) :
    Map.find? (oldSubst q args ds oldTys) x =
      Map.find? (((oldPairs q args).map fun p => CoreIdent.mkOld p.2.name).zip
        (createTypedFvars (ds.zip oldTys))) x := by
  have hscope := postExprs_fvars hspec
  have hold0 := inputOnlyOldSubst_nil hspec hfOld (typedInputExprs q.header.inputs args)
  simp only [oldSubst, hold0]
  rw [createOldVarsSubst_eq]
  refine (Map.find?_append _ _ x).trans ?_
  cases Map.find? (((oldPairs q args).map fun p => CoreIdent.mkOld p.2.name).zip
    (createTypedFvars (ds.zip oldTys))) x <;> rfl

/-- The substitution of `old` names in the postconditions finds `old g` for each in-out formal
    `g` whose `old` value a postcondition reads. -/
theorem oldSubst_isSome {p : Program} {q : Procedure} {args : List (CallArg Expression)}
    {ds : List Expression.Ident} {oldTys : List Expression.Ty}
    (hm : WF.ArgsMatchSignature q args) (hspec : WF.WFSpecProp p q.spec q)
    (hfOld : ∀ x ∈ formals q, ∀ s, x ≠ CoreIdent.mkOld s)
    (hdslen : (oldPairs q args).length ≤ ds.length)
    (htylen : (oldPairs q args).length ≤ oldTys.length)
    {e : Expression.Expr} (he : e ∈ postExprs q) {g : Expression.Ident}
    (hg : g ∈ q.header.getInoutParams.keys)
    (hx : CoreIdent.mkOld g.name ∈ HasFvars.getFvars (P := Expression) e) :
    (Map.find? (oldSubst q args ds oldTys) (CoreIdent.mkOld g.name)).isSome := by
  have hscope := postExprs_fvars hspec
  obtain ⟨hgi, hgo⟩ := (Procedure.Header.mem_keys_getInoutParams q.header g).1 hg
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hgi
  obtain ⟨v, hv⟩ := WF.ArgsMatchSignature.inoutArg_of_inout hm hi hgo
  have hmem : (v, g) ∈ oldPairs q args := mem_oldPairs.2
    ⟨i, hi, hv, by simpa [List.contains_iff_mem] using hgo, oldInPosts_of_mem he hx⟩
  have hk : CoreIdent.mkOld g.name ∈ (oldPairs q args).map fun p => CoreIdent.mkOld p.2.name :=
    List.mem_map.2 ⟨_, hmem, rfl⟩
  rw [oldSubst_find? hspec hfOld]
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hk
  have hjlt : j < (createTypedFvars (ds.zip oldTys)).length := by
    have hlen := (List.getElem?_eq_some_iff.1 hj).1
    rw [createTypedFvars_length, List.length_zip]; simp at hlen; omega
  exact Map.find?_isSome_of_mem _ (List.mem_iff_getElem?.2
    ⟨j, List.getElem?_zip_eq_some.2 ⟨hj, List.getElem?_eq_getElem hjlt⟩⟩)

/-- **What the assumptions of the postconditions read.**  A free-variable occurrence of a
    postcondition, with its `old` names and then its formals substituted, is an argument
    temporary or a result variable at its formal's type, or an `old` temporary at its type. -/
theorem postSubst_repOcc {p : Program} {q : Procedure} {args : List (CallArg Expression)}
    {as ds : List Expression.Ident} {oldTys : List Expression.Ty}
    (hm : WF.ArgsMatchSignature q args) (hspec : WF.WFSpecProp p q.spec q)
    (hfOld : ∀ x ∈ formals q, ∀ s, x ≠ CoreIdent.mkOld s)
    (hinNd : q.header.inputs.keys.Nodup) (houtNd : q.header.outputs.keys.Nodup)
    (haslen : q.header.inputs.length ≤ as.length)
    (hlhslen : q.header.outputs.length ≤ (CallArg.getLhs args).length)
    (hdslen : (oldPairs q args).length ≤ ds.length)
    (htylen : (oldPairs q args).length ≤ oldTys.length)
    {e : Expression.Expr} (he : e ∈ postExprs q) {x : Expression.Ident}
    {τ : Option Lambda.LMonoTy}
    (hx : (x, τ) ∈ Lambda.LExpr.freeVars (Lambda.LExpr.substFvars
      (Lambda.LExpr.substFvars e (oldSubst q args ds oldTys)) (postSubst q args as))) :
    RepOcc q args as ds oldTys x τ := by
  have hscope := postExprs_fvars hspec
  rw [Lambda.LExpr.substFvars_eq_substFvarsBy (T := CoreLParams)] at hx
  rcases Lambda.LExpr.mem_freeVars_substFvarsBy hx with ⟨hm1, hn1⟩ | ⟨y, tyy, r, -, hr, hxr⟩
  · rw [Lambda.LExpr.substFvars_eq_substFvarsBy (T := CoreLParams)] at hm1
    rcases Lambda.LExpr.mem_freeVars_substFvarsBy hm1 with ⟨hm2, hn2⟩ | ⟨y, tyy, r, -, hr, hxr⟩
    · exfalso
      rcases hscope e he x (Lambda.LExpr.mem_getVars_of_mem_freeVars hm2) with hxf | ⟨g, hg, rfl⟩
      · have hsome := postSubst_isSome (args := args) hinNd houtNd haslen hlhslen hxf
        rw [hn1] at hsome; cases hsome
      · have hsome := oldSubst_isSome hm hspec hfOld hdslen htylen he hg
          (Lambda.LExpr.mem_getVars_of_mem_freeVars hm2)
        rw [hn2] at hsome; cases hsome
    · rw [oldSubst_find? hspec hfOld] at hr
      have hmem := (List.of_mem_zip (Map.find?_mem _ _ _ hr)).2
      obtain ⟨k, ty, hxk, hty, rfl⟩ := mem_freeVars_createTypedFvars hmem hxr
      exact Or.inr (Or.inr ⟨k, ty, hxk, hty, rfl⟩)
  · have hmem : (_ : _ × _) ∈ (_ : List _) := Map.find?_mem _ _ _ hr
    simp only [postSubst, List.mem_append] at hmem
    exact repOcc_of_formalImage (hmem.symm.imp (fun h => (List.of_mem_zip
      (List.mem_filter.1 h).1).2) (fun h => (List.of_mem_zip h).2)) hxr

/-! ## Lists of `init`s followed by commands that define nothing -/

/-- A list of `init`s of temporaries, each reading defined names annotated as `TyOf` types
    them, is annotated as any typing with the invariant types its names. -/
theorem fvarTypes_inits {TyOf : Expression.Ident → Option Lambda.LMonoTy}
    {D : Expression.Ident → Bool} :
    ∀ (inits : List Command) (Γ : VarTyping Expression), TypingInv TyOf D Γ →
      (∀ c ∈ inits, ∃ t ty e md, c = .cmd (.init t ty (.det e) md) ∧ isReserved t ∧
        ∀ x t', (x, t') ∈ HasFvars.getTypedFvars (P := Expression) e →
          D x = Bool.true ∧ Expression.liftTy TyOf x = some t') →
      Block.fvarTypesWellAnnotated Γ (inits.map .cmd)
  | [], _, _, _ => trivial
  | c :: cs, Γ, hI, h => by
    obtain ⟨t, ty, e, md, rfl, ht, he⟩ := h c (List.mem_cons_self ..)
    refine ⟨hI.annotates (fun x t' hx => (he x t' hx).2) (fun x t' hx => (he x t' hx).1),
      fvarTypes_inits cs _ (hI.extend_tmps ?_) fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩
    intro p hp
    simp only [Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
      Cmd.typedDefinedVars, List.mem_singleton] at hp
    subst hp
    exact ht

/-! ## The commands that replace a call -/

/-- **The `init`s of a call's temporaries.**  Each declares a temporary of `as ++ os ++ ds`
    at the type of a formal, and initializes it with an expression that reads only variables
    the call reads or writes, refers only to operators the call's arguments refer to, and has
    only annotations the call's arguments have or that `TyOf` gives, for a call typed by
    `TyOf`. -/
theorem initCmds_shape {q : Procedure} {args : List (CallArg Expression)}
    {md : Imperative.MetaData Expression} {as os ds : List Expression.Ident}
    {oldTys : List Expression.Ty} {TyOf : Expression.Ident → Option Lambda.LMonoTy}
    (hinNd : q.header.inputs.keys.Nodup)
    (holdTys : List.Rel₂ (fun param ty => ∃ m, q.header.inputs.find? param = some m ∧
      ty = Lambda.LTy.forAll [] m) ((oldPairs q args).map (·.2)) oldTys)
    (hty : CallTyped TyOf q args) {c : Command} (hc : c ∈ initCmds q args md as os ds oldTys) :
    ∃ t ty e, c = .cmd (.init t ty (.det e) md) ∧ t ∈ as ++ os ++ ds ∧
      (∃ T, ty = .forAll [] T ∧ (T ∈ ListMap.values q.header.inputs ∨
        T ∈ ListMap.values q.header.outputs)) ∧
      (∀ x ∈ HasFvars.getFvars (P := Expression) e,
        x ∈ (Calls.getInputExprs args).flatMap (HasFvars.getFvars (P := Expression)) ∨
          x ∈ CallArg.getLhs args) ∧
      (∀ o ∈ HasOps.getOps (P := Expression) e,
        o ∈ (Calls.getInputExprs args).flatMap (HasOps.getOps (P := Expression))) ∧
      (∀ x t', (x, t') ∈ HasFvars.getTypedFvars (P := Expression) e →
        (x, t') ∈ (Calls.getInputExprs args).flatMap
          (HasFvars.getTypedFvars (P := Expression)) ∨ Expression.liftTy TyOf x = some t') := by
  simp only [initCmds, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · -- An argument temporary.
    obtain ⟨⟨⟨t, ty⟩, e⟩, hp, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    obtain ⟨hti, hei⟩ := List.getElem?_zip_eq_some.1 hi
    obtain ⟨ht, htyi⟩ := List.getElem?_zip_eq_some.1 hti
    rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?] at htyi
    obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.1 htyi
    rw [Transform.typedInputExprs_getElem?] at hei
    obtain ⟨⟨a, T'⟩, hz, he⟩ := Option.bind_eq_some_iff.1 hei
    obtain ⟨ha, hT'⟩ := List.getElem?_zip_eq_some.1 hz
    have hTT : T = T' := Option.some.inj (hT.symm.trans hT')
    subst hTT
    obtain ⟨x0, hx0⟩ := ListMap.toList_getElem?_of_values hT
    refine ⟨t, _, e, rfl, by simp [List.mem_of_getElem? ht],
      ⟨T, rfl, .inl (List.mem_of_getElem? hT)⟩, ?_⟩
    cases a with
    | inArg e0 =>
      simp only [typedInputArgExpr, Option.some.injEq] at he
      subst he
      have hmem := Calls.getInputExprs_mem ha (ge := e0) rfl
      exact ⟨fun x hx => .inl (List.mem_flatMap.2 ⟨e0, hmem, hx⟩),
        fun o ho => List.mem_flatMap.2 ⟨e0, hmem, ho⟩,
        fun x t' hx => .inl (List.mem_flatMap.2 ⟨e0, hmem, hx⟩)⟩
    | inoutArg y =>
      simp only [typedInputArgExpr, Option.some.injEq] at he
      subst he
      have hmem := Calls.getInputExprs_mem ha (ge := HasFvar.mkFvar y) rfl
      have hyT := hty.2.1 i x0 T y hx0 ha
      refine ⟨fun x hx => .inl (List.mem_flatMap.2 ⟨_, hmem, ?_⟩), fun o ho => by
        simp [createFvar, HasOps.getOps, Lambda.LExpr.getOps] at ho, fun x t' hx => .inr ?_⟩
      · simpa [createFvar, HasFvars.getFvars, HasFvar.mkFvar, Lambda.LExpr.LExpr.getVars]
          using hx
      · simp only [HasFvars.getTypedFvars, Expression.typedFvars, createFvar,
          Lambda.LExpr.freeVars, Option.map_some, Option.some.injEq, List.filterMap_cons_some,
          List.filterMap_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
        obtain ⟨rfl, rfl⟩ := hx
        simp [Expression.liftTy, hyT]
    | outArg w => exact absurd rfl (CallArg.inputArgs_not_outArg args _ (List.mem_of_getElem? ha) w)
  · -- An output temporary.
    obtain ⟨⟨⟨t, ty⟩, y⟩, hp, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
    obtain ⟨htj, hyj⟩ := List.getElem?_zip_eq_some.1 hj
    obtain ⟨ht, htyj⟩ := List.getElem?_zip_eq_some.1 htj
    rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?] at htyj
    obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.1 htyj
    obtain ⟨z0, hz0⟩ := ListMap.toList_getElem?_of_values hT
    have hyT := hty.2.2 j z0 T y hz0 hyj
    refine ⟨t, _, _, rfl, by simp [List.mem_of_getElem? ht],
      ⟨T, rfl, .inr (List.mem_of_getElem? hT)⟩, fun x hx => .inr ?_, fun o ho => by
        simp [createFvar, HasOps.getOps, Lambda.LExpr.getOps] at ho, fun x t' hx => .inr ?_⟩
    · simp only [HasFvars.getFvars, createFvar, Lambda.LTy.toMonoType?_forAll_nil,
        Lambda.LExpr.LExpr.getVars, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact List.mem_of_getElem? hyj
    · simp only [HasFvars.getTypedFvars, Expression.typedFvars, createFvar,
        Lambda.LTy.toMonoType?_forAll_nil, Lambda.LExpr.freeVars, Option.map_some,
        Option.some.injEq,
        List.filterMap_cons_some, List.filterMap_nil, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hx
      obtain ⟨rfl, rfl⟩ := hx
      simp [Expression.liftTy, hyT]
  · -- An `old` temporary.
    obtain ⟨⟨⟨t, ty⟩, v⟩, hp, rfl⟩ := List.mem_map.1 hc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hp
    obtain ⟨htk, hvk⟩ := List.getElem?_zip_eq_some.1 hk
    obtain ⟨ht, htyk⟩ := List.getElem?_zip_eq_some.1 htk
    rw [List.getElem?_map] at hvk
    obtain ⟨⟨v', g⟩, hpk, hv⟩ := Option.map_eq_some_iff.1 hvk
    cases hv
    have hg : ((oldPairs q args).map (·.2))[k]? = some g := by simp [hpk]
    obtain ⟨m, hfm, rfl⟩ := holdTys.get? _ hg htyk
    obtain ⟨i, hgi, hvi, -, -⟩ := mem_oldPairs.1 (List.mem_of_getElem? hpk)
    have hmem := Calls.getInputExprs_mem hvi (ge := HasFvar.mkFvar v) rfl
    obtain ⟨T, hgT⟩ := ListMap.toList_getElem?_of_keys hgi
    obtain rfl : T = m := Option.some.inj
      ((ListMap.find?_of_toList_getElem? hinNd hgT).symm.trans hfm)
    have hvT := hty.2.1 i g T v hgT hvi
    refine ⟨t, _, _, rfl, by simp [List.mem_of_getElem? ht],
      ⟨T, rfl, .inl (ListMap.find?_mem_values _ hfm)⟩,
      fun x hx => .inl (List.mem_flatMap.2 ⟨_, hmem, ?_⟩), fun o ho => by
        simp [createFvar, HasOps.getOps, Lambda.LExpr.getOps] at ho, fun x t' hx => .inr ?_⟩
    · simpa [createFvar, HasFvars.getFvars, HasFvar.mkFvar, Lambda.LExpr.LExpr.getVars]
        using hx
    · simp only [HasFvars.getTypedFvars, Expression.typedFvars, createFvar,
        Lambda.LTy.toMonoType?_forAll_nil, Lambda.LExpr.freeVars, Option.map_some,
        Option.some.injEq,
        List.filterMap_cons_some, List.filterMap_nil, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hx
      obtain ⟨rfl, rfl⟩ := hx
      simp [Expression.liftTy, hvT]

/-- The argument temporary of an input formal is declared, at the formal's type, by an `init`
    of the replacement. -/
theorem as_init_mem {q : Procedure} {args : List (CallArg Expression)}
    {md : Imperative.MetaData Expression} {as os ds : List Expression.Ident}
    {oldTys : List Expression.Ty}
    (haslen : as.length = (typedInputExprs q.header.inputs args).length) {i : Nat}
    {a : Expression.Ident} {T : Lambda.LMonoTy} (ha : as[i]? = some a)
    (hT : (ListMap.values q.header.inputs)[i]? = some T) :
    ∃ e, CmdExt.cmd (Cmd.init a (.forAll [] T) (.det e) md) ∈
      initCmds q args md as os ds oldTys := by
  have hilt : i < (typedInputExprs q.header.inputs args).length := by
    rw [← haslen]; exact (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨e, he⟩ : ∃ e, (typedInputExprs q.header.inputs args)[i]? = some e :=
    ⟨_, List.getElem?_eq_getElem hilt⟩
  have hty : (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2[i]? =
      some (.forAll [] T) := by
    rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_getElem?, hT]; rfl
  have hz : ((as.zip (Lambda.LMonoTySignature.toTrivialLTy q.header.inputs).unzip.2).zip
      (typedInputExprs q.header.inputs args))[i]? = some ((a, .forAll [] T), e) :=
    List.getElem?_zip_eq_some.2 ⟨List.getElem?_zip_eq_some.2 ⟨ha, hty⟩, he⟩
  refine ⟨e, ?_⟩
  simp only [initCmds, List.mem_append]
  exact .inl (.inl (List.mem_map.2 ⟨_, List.mem_of_getElem? hz, rfl⟩))

/-- The `old` temporary at a position is declared, at its type in `oldTys`, by an `init` of the
    replacement. -/
theorem ds_init_mem {q : Procedure} {args : List (CallArg Expression)}
    {md : Imperative.MetaData Expression} {as os ds : List Expression.Ident}
    {oldTys : List Expression.Ty}
    (hdslen : ds.length = (oldPairs q args).length) {k : Nat} {d : Expression.Ident}
    {ty : Expression.Ty} (hd : ds[k]? = some d) (hty : oldTys[k]? = some ty) :
    ∃ e, CmdExt.cmd (Cmd.init d ty (.det e) md) ∈ initCmds q args md as os ds oldTys := by
  have hklt : k < ((oldPairs q args).map (·.1)).length := by
    rw [List.length_map, ← hdslen]; exact (List.getElem?_eq_some_iff.1 hd).1
  obtain ⟨v, hv⟩ : ∃ v, ((oldPairs q args).map (·.1))[k]? = some v :=
    ⟨_, List.getElem?_eq_getElem hklt⟩
  have hz : ((ds.zip oldTys).zip ((oldPairs q args).map (·.1)))[k]? = some ((d, ty), v) :=
    List.getElem?_zip_eq_some.2 ⟨List.getElem?_zip_eq_some.2 ⟨hd, hty⟩, hv⟩
  refine ⟨createFvar v ty.toMonoType?, ?_⟩
  simp only [initCmds, List.mem_append]
  exact .inr (List.mem_map.2 ⟨_, List.mem_of_getElem? hz, rfl⟩)

/-- The commands of a replacement after its `init`s: the assertions and assumptions of the
    preconditions, the havocs of the results, and the assumptions of the postconditions or of
    `true`. -/
theorem replaces_rest_shape {q : Procedure} {opq : Bool} {args : List (CallArg Expression)}
    {md : Imperative.MetaData Expression} {as ds : List Expression.Ident}
    {oldTys : List Expression.Ty} {asserts : List (List Command)} {assumes : List Command}
    {amd : CoreLabel × Procedure.Check → Imperative.MetaData Expression}
    (hasserts : List.Rel₂ (fun (lc : CoreLabel × Procedure.Check) cs => ∃ l l' amd',
        cs = (if lc.2.attr = .Default then
            [.cmd (.assert l (Lambda.LExpr.substFvars lc.2.expr (preSubst q args as))
              ((lc.2.md.setCallSiteFileRange md).markGenerated CallElim.generatedMark))] else []) ++
          [.cmd (.assume l' (Lambda.LExpr.substFvars lc.2.expr (preSubst q args as)) amd')])
      q.spec.preconditions.toList asserts)
    (hassumes : List.Rel₂ (fun (lc : CoreLabel × Procedure.Check) c => ∃ l, c = .cmd (.assume l
        (Lambda.LExpr.substFvars (Lambda.LExpr.substFvars lc.2.expr (oldSubst q args ds oldTys))
          (postSubst q args as))
        (amd lc)))
      q.spec.postconditions.toList assumes ∨
      (q.spec.postconditions.toList = [] ∧ opq = Bool.false ∧ CallArg.getLhs args ≠ [] ∧
        ∃ l, assumes = [.cmd (.assume l (Lambda.LExpr.true default) md)]))
    {c : Command}
    (hc : c ∈ asserts.flatten ++ createHavocCmds (CallArg.getLhs args) md ++ assumes) :
    (∃ lc ∈ q.spec.preconditions.toList, ∃ l md',
      c = .cmd (.assert l (Lambda.LExpr.substFvars lc.2.expr (preSubst q args as)) md')) ∨
    (∃ lc ∈ q.spec.preconditions.toList, ∃ l md',
      c = .cmd (.assume l (Lambda.LExpr.substFvars lc.2.expr (preSubst q args as)) md')) ∨
    (∃ y ∈ CallArg.getLhs args, c = .cmd (.set y .nondet md)) ∨
    (∃ e ∈ postExprs q, ∃ l md', c = .cmd (.assume l (Lambda.LExpr.substFvars
      (Lambda.LExpr.substFvars e (oldSubst q args ds oldTys)) (postSubst q args as)) md')) ∨
    (∃ l, c = .cmd (.assume l (Lambda.LExpr.true default) md)) := by
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨lc, hlc, ⟨l, rfl⟩ | ⟨l, m, rfl⟩⟩ := mem_flatten_of_rel₂_assertAssume hasserts hc
    · exact .inl ⟨lc, hlc, l, _, rfl⟩
    · exact .inr (.inl ⟨lc, hlc, l, _, rfl⟩)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    exact .inr (.inr (.inl ⟨y, hy, rfl⟩))
  · rcases hassumes with hassumes | ⟨-, -, -, l, rfl⟩
    · obtain ⟨lc, hlc, l, rfl⟩ := List.Rel₂.mem_right hassumes hc
      exact .inr (.inr (.inr (.inl ⟨lc.2.expr, mem_postExprs hlc, l, _, rfl⟩)))
    · rw [List.mem_singleton] at hc
      exact .inr (.inr (.inr (.inr ⟨l, hc⟩)))

/-- The images of the substitution of the formals in the preconditions refer to no
    operator. -/
theorem preSubst_image_ops {q : Procedure} {args : List (CallArg Expression)}
    {as : List Expression.Ident} :
    ∀ y r, Map.find? (preSubst q args as) y = some r → Lambda.LExpr.getOps r = [] := by
  intro y r hr
  have hmem : (_ : _ × _) ∈ (_ : List _) := Map.find?_mem _ _ _ hr
  simp only [preSubst, List.mem_append] at hmem
  rcases hmem with h | h
  · exact getOps_createTypedFvars (List.of_mem_zip h).2
  · exact getOps_createTypedFvars (List.of_mem_zip h).2

/-- The images of the substitution of the formals in the postconditions refer to no
    operator. -/
theorem postSubst_image_ops {q : Procedure} {args : List (CallArg Expression)}
    {as : List Expression.Ident} :
    ∀ y r, Map.find? (postSubst q args as) y = some r → Lambda.LExpr.getOps r = [] := by
  intro y r hr
  have hmem : (_ : _ × _) ∈ (_ : List _) := Map.find?_mem _ _ _ hr
  simp only [postSubst, List.mem_append] at hmem
  rcases hmem with h | h
  · exact getOps_createTypedFvars (List.of_mem_zip h).2
  · exact getOps_createTypedFvars (List.of_mem_zip (List.mem_filter.1 h).1).2

/-- **A replacement is def-use well formed where its call is.**  The commands replacing a call
    with arguments `args` matching its signature, to a well-formed callee instance meeting
    `Procedure.ContractEmbeddable`, with temporaries
    `as ++ os ++ ds`, are a replacement as `BlockRel.defUseWellFormed` needs
    (`ReplacementDefUse`). -/
theorem replaces_defUse {p : Program} {df : Expression.Ident → Bool}
    {TyOf : Expression.Ident → Option Lambda.LMonoTy} {q : Procedure} {opq : Bool}
    {args : List (CallArg Expression)} {md : Imperative.MetaData Expression}
    {as os ds : List Expression.Ident} {cs : List Command}
    (hrep : Replaces q opq args md as os ds cs) (hw : WF.WFProcedureProp p q)
    (hm : WF.ArgsMatchSignature q args) (hg : Procedure.ContractEmbeddable df q)
    (hty : CallTyped TyOf q args)
    (htmp : ∀ t ∈ as ++ os ++ ds, isReserved t) (n : String)
    (tyArgs : Option (List Expression.Ty)) :
    ReplacementDefUse df (.call n tyArgs args md) cs := by
  have hdefs : ∀ b, ∀ x ∈ Block.definedVars (P := Expression) (cs.map .cmd) b, isReserved x :=
    fun b x hx => by
      rw [Block.definedVars_map_cmd_flag] at hx
      exact htmp x (hrep.definedVars_sublist.subset hx)
  refine ⟨⟨n, tyArgs, args, md, rfl⟩, hdefs, fun hnd D hD hdu => ?_⟩
  obtain ⟨oldTys, asserts, assumes, _, holdTys, haslen, hoslen, hdslen, hasserts, hassumes,
    rfl⟩ := hrep
  -- What the call reads and writes is defined.
  simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at hdu
  have hR : ∀ x ∈ (Calls.getInputExprs args).flatMap (HasFvars.getFvars (P := Expression)),
      D x = Bool.true := hdu.1.1.1
  have hM : ∀ y ∈ CallArg.getLhs args, D y = Bool.true := hdu.1.1.2
  have hO : ∀ o ∈ (Calls.getInputExprs args).flatMap (HasOps.getOps (P := Expression)),
      df o = Bool.true := hdu.2
  -- Lengths.
  have htyLen := typedInputExprs_length hm
  have hlhsLen := hm.resultCount
  have holdLen : oldTys.length = (oldPairs q args).length := by
    have hlen := holdTys.length_eq; simp only [List.length_map] at hlen; omega
  have hcs : initCmds q args md as os ds oldTys ++ asserts.flatten ++
      createHavocCmds (CallArg.getLhs args) md ++ assumes =
      initCmds q args md as os ds oldTys ++
        (asserts.flatten ++ createHavocCmds (CallArg.getLhs args) md ++ assumes) := by
    simp [List.append_assoc]
  rw [hcs] at hnd hdefs ⊢
  rw [List.map_append, Block.definedVars_append] at hnd
  rw [List.map_append, Block.defUseWellFormed_append, Bool.and_eq_true]
  have hdefsI : ∀ x ∈ Block.definedVars (P := Expression)
      ((initCmds q args md as os ds oldTys).map .cmd) Bool.false, isReserved x := fun x hx =>
    hdefs Bool.false x (by
      rw [List.map_append, Block.definedVars_append]; exact List.mem_append_left _ hx)
  refine ⟨Statements.defUseWellFormed_inits _ D (fun c hc => ?_) (List.nodup_append.1 hnd).1
    (fun x hx => hD x (hdefsI x hx)), Statements.defUseWellFormed_noDefs _ fun c hc => ?_⟩
  · obtain ⟨t, ty, e, rfl, -, -, hrd, hop, -⟩ := initCmds_shape hw.inputsNodup holdTys hty hc
    exact ⟨t, ty, e, md, rfl, fun x hx => (hrd x hx).elim (hR x) (hM x),
      fun o ho => hO o (hop o ho)⟩
  · -- The names the commands after the `init`s read.
    have hRep : ∀ x τ, RepOcc q args as ds oldTys x τ →
        (D x || decide (x ∈ Block.definedVars (P := Expression)
          ((initCmds q args md as os ds oldTys).map .cmd) Bool.true)) = Bool.true := by
      intro x τ hx
      rcases hx with ⟨i, T, hxi, hT, -⟩ | ⟨j, T, hxj, -, -⟩ | ⟨k, ty, hxk, hty, -⟩
      · obtain ⟨e, he⟩ := as_init_mem (os := os) (ds := ds) (oldTys := oldTys) (md := md)
          haslen hxi hT
        simp [Block.mem_definedVars_map_cmd_of_init he]
      · simp [hM x (List.mem_of_getElem? hxj)]
      · obtain ⟨e, he⟩ := ds_init_mem (as := as) (os := os) (md := md) hdslen hxk hty
        simp [Block.mem_definedVars_map_cmd_of_init he]
    have haslen' : q.header.inputs.length ≤ as.length := by omega
    have hlhslen' : q.header.outputs.length ≤ (CallArg.getLhs args).length := by omega
    have hdslen' : (oldPairs q args).length ≤ ds.length := by omega
    have htylen' : (oldPairs q args).length ≤ oldTys.length := by omega
    rcases replaces_rest_shape hasserts hassumes hc with
      ⟨lc, hlc, l, md', rfl⟩ | ⟨lc, hlc, l, md', rfl⟩ | ⟨y, hy, rfl⟩ | ⟨e, he, l, md', rfl⟩ |
        ⟨l, rfl⟩
    · refine ⟨rfl, (Statement.defUseWellFormed_check (fun x hx => ?_) (fun o ho => ?_) l md').1⟩
      · obtain ⟨τ, hxτ⟩ := Core.Expression.exists_mem_freeVars hx
        exact hRep x τ (preSubst_repOcc hw.inputsNodup hw.outputsNodup haslen' hlhslen'
          (hw.wfspec.pre_fvars lc hlc) hxτ)
      · exact hg.preOps lc hlc o (Core.Expression.getOps_substFvars_of_fvars preSubst_image_ops ho)
    · refine ⟨rfl, (Statement.defUseWellFormed_check (fun x hx => ?_) (fun o ho => ?_) l md').2⟩
      · obtain ⟨τ, hxτ⟩ := Core.Expression.exists_mem_freeVars hx
        exact hRep x τ (preSubst_repOcc hw.inputsNodup hw.outputsNodup haslen' hlhslen'
          (hw.wfspec.pre_fvars lc hlc) hxτ)
      · exact hg.preOps lc hlc o (Core.Expression.getOps_substFvars_of_fvars preSubst_image_ops ho)
    · refine ⟨rfl, ?_⟩
      simp [Stmt.defUseWellFormed, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        ExprOrNondet.getVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars,
        HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, HasOpsImp.getOps,
        CmdExt.getOps, Cmd.getOps, hM y hy]
    · refine ⟨rfl, (Statement.defUseWellFormed_check (fun x hx => ?_) (fun o ho => ?_) l md').2⟩
      · obtain ⟨τ, hxτ⟩ := Core.Expression.exists_mem_freeVars hx
        exact hRep x τ (postSubst_repOcc hm hw.wfspec hw.ioNotOld hw.inputsNodup
          hw.outputsNodup haslen' hlhslen' hdslen' htylen' he hxτ)
      · obtain ⟨lc, hlc, rfl⟩ := exists_of_mem_postExprs he
        refine hg.postOps lc hlc o (Core.Expression.getOps_substFvars_of_fvars
          (fun y r hr => ?_) (Core.Expression.getOps_substFvars_of_fvars postSubst_image_ops ho))
        rw [oldSubst_find? hw.wfspec hw.ioNotOld] at hr
        exact getOps_createTypedFvars (List.of_mem_zip (Map.find?_mem _ _ _ hr)).2
    · refine ⟨rfl, ?_⟩
      simp [Stmt.defUseWellFormed, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars,
        HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, HasOpsImp.getOps,
        CmdExt.getOps, Cmd.getOps, HasFvars.getFvars, HasOps.getOps,
        Lambda.LExpr.getOps, Lambda.LExpr.LExpr.getVars]

/-- **A replacement is annotated as the target's typing types its names.**  The commands
    replacing a call with arguments `args` matching its signature, to a well-formed callee
    instance, with temporaries `as ++ os ++ ds`, are a replacement as
    `BlockRel.fvarTypesWellAnnotated` needs
    (`ReplacementFvars`). -/
theorem replaces_fvars {p : Program} {df : Expression.Ident → Bool}
    {TyOf : Expression.Ident → Option Lambda.LMonoTy} {q : Procedure} {opq : Bool}
    {args : List (CallArg Expression)} {md : Imperative.MetaData Expression}
    {as os ds : List Expression.Ident} {cs : List Command}
    (hrep : Replaces q opq args md as os ds cs) (hw : WF.WFProcedureProp p q)
    (hm : WF.ArgsMatchSignature q args) (hty : CallTyped TyOf q args)
    (htmp : ∀ t ∈ as ++ os ++ ds, isReserved t) (n : String)
    (tyArgs : Option (List Expression.Ty)) :
    ReplacementFvars TyOf df (.call n tyArgs args md) cs := by
  have hdefs : ∀ x ∈ Block.definedVars (P := Expression) (cs.map .cmd) Bool.false, isReserved x :=
    fun x hx => htmp x (hrep.definedVars_sublist.subset hx)
  have htyped : ∀ s ∈ cs.map Stmt.cmd, ∀ p ∈ Stmt.typedDefinedVars (P := Expression)
      (C := Command) s, isReserved p.1 := by
    intro s hs p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
    have hp1 : p.1 ∈ Stmt.definedVars (P := Expression) (.cmd c : Statement) Bool.true := by
      rw [Stmt.definedVars_true_eq_typed]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    refine hdefs p.1 ?_
    rw [Block.definedVars_map_cmd]
    exact List.mem_flatMap.2 ⟨c, hc, by simpa [Stmt.definedVars, HasVarsImp.definedVars] using hp1⟩
  refine ⟨⟨n, tyArgs, args, md, rfl⟩, htyped, hdefs, fun hnd D Γ hI hdu hG => ?_⟩
  obtain ⟨oldTys, asserts, assumes, _, holdTys, haslen, hoslen, hdslen, hasserts, hassumes,
    rfl⟩ := hrep
  simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at hdu
  have hR : ∀ x ∈ (Calls.getInputExprs args).flatMap (HasFvars.getFvars (P := Expression)),
      D x = Bool.true := hdu.1.1.1
  have hM : ∀ y ∈ CallArg.getLhs args, D y = Bool.true := hdu.1.1.2
  have hG' : (Expression.liftTy TyOf).annotates
      ((Calls.getInputExprs args).flatMap (HasFvars.getTypedFvars (P := Expression))) := hG
  have htyLen := typedInputExprs_length hm
  have hlhsLen := hm.resultCount
  have holdLen : oldTys.length = (oldPairs q args).length := by
    have hlen := holdTys.length_eq; simp only [List.length_map] at hlen; omega
  have hcs : initCmds q args md as os ds oldTys ++ asserts.flatten ++
      createHavocCmds (CallArg.getLhs args) md ++ assumes =
      initCmds q args md as os ds oldTys ++
        (asserts.flatten ++ createHavocCmds (CallArg.getLhs args) md ++ assumes) := by
    simp [List.append_assoc]
  rw [hcs] at hnd htyped ⊢
  rw [List.map_append, Block.definedVars_append] at hnd
  have hndI := (List.nodup_append.1 hnd).1
  rw [List.map_append, Block.fvarTypesWellAnnotated_append]
  have hinitsForm : ∀ c ∈ initCmds q args md as os ds oldTys,
      ∃ t ty e md', c = .cmd (.init t ty e md') := fun c hc => by
    obtain ⟨t, ty, e, rfl, -⟩ := initCmds_shape hw.inputsNodup holdTys hty hc
    exact ⟨t, ty, _, md, rfl⟩
  refine ⟨fvarTypes_inits _ Γ hI fun c hc => ?_, ?_⟩
  · obtain ⟨t, ty, e, rfl, ht, -, hrd, -, hty⟩ := initCmds_shape hw.inputsNodup holdTys hty hc
    refine ⟨t, ty, e, md, rfl, htmp t ht, fun x t' hx => ⟨?_, ?_⟩⟩
    · exact (hrd x (LawfulHasFvars.mem_getFvars_of_typed _ _ _ hx)).elim (hR x) (hM x)
    · exact (hty x t' hx).elim (hG' x t') id
  · -- The typing after the `init`s.
    have hI' : TypingInv TyOf D
        (Block.extendTyping Γ ((initCmds q args md as os ds oldTys).map .cmd)) :=
      hI.extendTyping_tmps fun s hs => htyped s (by
        rw [List.map_append]; exact List.mem_append_left _ hs)
    have hΓ : ∀ x T, RepOcc q args as ds oldTys x (some T) →
        Block.extendTyping Γ ((initCmds q args md as os ds oldTys).map .cmd) x =
          some (.forAll [] T) := by
      intro x T hx
      rcases hx with ⟨i, T', hxi, hT', hTT⟩ | ⟨j, T', hxj, hT', hTT⟩ | ⟨k, ty, hxk, hty, hTT⟩
      · cases hTT
        obtain ⟨e, he⟩ := as_init_mem (os := os) (ds := ds) (oldTys := oldTys) (md := md)
          haslen hxi hT'
        exact Statements.extendTyping_inits _ Γ hinitsForm hndI x _ _ md he
      · cases hTT
        obtain ⟨z, hz⟩ := ListMap.toList_getElem?_of_values hT'
        have hyT := hty.2.2 j z T x hz hxj
        obtain ⟨-, hs⟩ := hI'.1 x (hM x (List.mem_of_getElem? hxj))
        obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp hs
        have hyty := hI'.2 x t0 (hI'.1 x (hM x (List.mem_of_getElem? hxj))).1 ht0
        simp only [Expression.liftTy, hyT, Option.map_some, Option.some.injEq] at hyty
        rw [ht0, hyty]
      · obtain ⟨e, he⟩ := ds_init_mem (as := as) (os := os) (md := md) hdslen hxk hty
        rw [Statements.extendTyping_inits _ Γ hinitsForm hndI x _ _ md he]
        have hklt : k < ((oldPairs q args).map (·.2)).length := by
          rw [List.length_map, ← hdslen]; exact (List.getElem?_eq_some_iff.1 hxk).1
        obtain ⟨g, hg'⟩ : ∃ g, ((oldPairs q args).map (·.2))[k]? = some g :=
          ⟨_, List.getElem?_eq_getElem hklt⟩
        obtain ⟨m, -, rfl⟩ := holdTys.get? _ hg' hty
        simp only [Lambda.LTy.toMonoType?_forAll_nil, Option.some.injEq] at hTT
        rw [hTT]
    have hann : ∀ e', (∀ x τ, (x, τ) ∈ Lambda.LExpr.freeVars e' →
        RepOcc q args as ds oldTys x τ) →
        (Block.extendTyping Γ ((initCmds q args md as os ds oldTys).map .cmd)).annotates
          (HasFvars.getTypedFvars (P := Expression) e') := by
      intro e' h x t hx
      obtain ⟨T, hT, rfl⟩ := Core.Expression.mem_typedFvars hx
      exact hΓ x T (h x _ hT)
    have haslen' : q.header.inputs.length ≤ as.length := by omega
    have hlhslen' : q.header.outputs.length ≤ (CallArg.getLhs args).length := by omega
    have hdslen' : (oldPairs q args).length ≤ ds.length := by omega
    have htylen' : (oldPairs q args).length ≤ oldTys.length := by omega
    refine Statements.fvarTypesWellAnnotated_noDefs _ fun c hc => ?_
    rcases replaces_rest_shape hasserts hassumes hc with
      ⟨lc, hlc, l, md', rfl⟩ | ⟨lc, hlc, l, md', rfl⟩ | ⟨y, hy, rfl⟩ | ⟨e, he, l, md', rfl⟩ |
        ⟨l, rfl⟩
    · exact ⟨rfl, hann _ fun x τ hx => preSubst_repOcc hw.inputsNodup hw.outputsNodup haslen'
        hlhslen' (hw.wfspec.pre_fvars lc hlc) hx⟩
    · exact ⟨rfl, hann _ fun x τ hx => preSubst_repOcc hw.inputsNodup hw.outputsNodup haslen'
        hlhslen' (hw.wfspec.pre_fvars lc hlc) hx⟩
    · refine ⟨rfl, fun x t hx => ?_⟩
      simp [HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
        ExprOrNondet.getTypedVars] at hx
    · exact ⟨rfl, hann _ fun x τ hx => postSubst_repOcc hm hw.wfspec hw.ioNotOld
        hw.inputsNodup hw.outputsNodup haslen' hlhslen' hdslen' htylen' he hx⟩
    · refine ⟨rfl, fun x t hx => ?_⟩
      simp [HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
        HasFvars.getTypedFvars, Expression.typedFvars, Lambda.LExpr.freeVars] at hx

/-- **A replacement declares inhabited types.**  Every type the commands replacing a call to a
    callee instance with ground formal types declare has a value. -/
theorem replaces_initTypes {q : Procedure} {opq : Bool} {args : List (CallArg Expression)}
    {md : Imperative.MetaData Expression} {as os ds : List Expression.Ident} {cs : List Command}
    (hrep : Replaces q opq args md as os ds cs) (hinNd : q.header.inputs.keys.Nodup)
    {TyOf : Expression.Ident → Option Lambda.LMonoTy} (htyped : CallTyped TyOf q args)
    (hground : ∀ T, T ∈ ListMap.values q.header.inputs ∨ T ∈ ListMap.values q.header.outputs →
      T.IsGround)
    (F : Expression.Factory) :
    ∀ ty ∈ Block.initTypes (P := Expression) (C := Command) (cs.map .cmd),
      ∃ v, HasVal.valueOfTy F v ty := by
  intro ty hty
  obtain ⟨t, e, md', hm⟩ := Block.mem_initTypes_map_cmd hty
  obtain ⟨oldTys, asserts, assumes, _, holdTys, -, -, -, hasserts, hassumes, rfl⟩ := hrep
  rw [List.append_assoc, List.append_assoc, List.mem_append, ← List.append_assoc] at hm
  rcases hm with hm | hm
  · obtain ⟨t', ty', e', heq, -, ⟨T, hT, hTv⟩, -⟩ := initCmds_shape hinNd holdTys htyped hm
    simp only [CmdExt.cmd.injEq, Cmd.init.injEq] at heq
    obtain ⟨-, rfl, -, -⟩ := heq
    subst hT
    exact exists_valueOfTy_of_ground F (hground T hTv)
  · exfalso
    rcases replaces_rest_shape hasserts hassumes hm with
      ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, h⟩
    all_goals simp_all

/-! ## What the source gate gives -/

/-- No variable a list read or writes or defines is a temporary when the list meets its gate with
    call elimination's prefix reserved: its definitions avoid the prefix, and what it reads or
    writes without defining it is bound at entry, whose names avoid the prefix. -/
theorem vars_not_tmp_of_gate {base : InitEnvWFParams} {ss : Statements}
    {ρ : Imperative.Env Expression}
    (hwf : Core.Logic.BlockInitEnvWF (base.extend [callElimPrefix]) ss ρ) :
    ∀ x ∈ Block.modifiedVars ss ++ Block.getVars ss ++ Block.definedVars ss false,
      ¬ isReserved x := by
  have hmem : callElimPrefix ∈ (base.extend [callElimPrefix]).prefixIdents := by
    simp [InitEnvWFParams.extend]
  intro x hx
  by_cases hd : x ∈ Block.definedVars ss false
  · exact hwf.definedVarsNotReserved x hd x.name rfl callElimPrefix hmem
  · have ht : x ∈ Block.touchedVars ss := by
      simp only [Block.touchedVars, Block.modifiedOrDefinedVars, List.mem_append] at hx ⊢
      grind
    exact hwf.reservedFresh x (hwf.readWritesDefined x ht hd) x.name rfl callElimPrefix hmem

/-- A list that meets its gate with call elimination's prefix reserved defines no temporary. -/
theorem tmpsOf_eq_nil_of_gate {base : InitEnvWFParams} {ss : Statements}
    {ρ : Imperative.Env Expression}
    (hwf : Core.Logic.BlockInitEnvWF (base.extend [callElimPrefix]) ss ρ) : tmpsOf ss = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x hx =>
    vars_not_tmp_of_gate hwf x (List.mem_append_right _ (mem_tmpsOf.1 hx).1) (mem_tmpsOf.1 hx).2

/-! ## The callee instance of a call -/

/-- The callee instance whose contract replaces a call has the formals of the callee. -/
theorem calleeInstance_keys (proc : Procedure) (tys : List Expression.Ty) (S : Lambda.Subst) :
    (calleeInstance proc tys S).header.inputs.keys = proc.header.inputs.keys ∧
      (calleeInstance proc tys S).header.outputs.keys = proc.header.outputs.keys := by
  unfold calleeInstance
  split
  · exact Procedure.instantiateTypes_keys (proc := { proc with body := .abstract }) ‹_›
  · exact ⟨ListMap.keys_map_values _ _, ListMap.keys_map_values _ _⟩

/-- The callee instance of a well-formed callee is well formed. -/
theorem calleeInstance_wf {p : Program} {proc : Procedure} (tys : List Expression.Ty)
    (S : Lambda.Subst) (h : WF.WFProcedureProp p proc) :
    WF.WFProcedureProp p (calleeInstance proc tys S) := by
  unfold calleeInstance
  split
  · exact h.withAbstractBody.instantiateTypes rfl ‹_›
  · exact h.withAbstractBody.mapTys rfl _ _

/-- The temporaries of call elimination are named apart from the formals of the callees: a formal
    of a procedure of `p` is not a temporary, as the program is known to have no name with the
    prefix of the temporaries when `avoid` is clear, or is among the names the temporaries avoid
    when `avoid` is set, which include the program's variable names (`Program.varNames`). -/
theorem formals_avoided {p : Program} {avoid : Bool} {proc : Procedure} {n : String}
    (hf : Program.Procedure.find? p ⟨n, ()⟩ = some proc)
    (hformalsNotReserved : avoid = Bool.false → ∀ x ∈ formals proc, ¬ isReserved x) :
    ∀ x ∈ formals proc, ¬ isReserved x ∨
      x.name ∈ (if avoid then p.varNames.insertMany (p.declaredNames ++ p.funcNames) else ∅) := by
  intro x hx
  cases avoid with
  | false => exact .inl (hformalsNotReserved rfl x hx)
  | true =>
    refine .inr ?_
    simp only [↓reduceIte]
    exact Std.HashSet.mem_insertMany_list.2 (.inl (Program.mem_varNames_of_find? hf hx))

/-! ## The gate of the target -/

/-- **The gate of call elimination's output.**  The list `ss'`, which is `ss` with each call
    replaced by its callee's contract (`BlockRel (CallReplaces p) ss ss'`), with distinct
    temporaries, satisfies the gate `BlockInitEnvWF` at `base` wherever `ss` satisfies it at
    `base` with call elimination's prefix reserved, when:
    * no name with `callElimPrefix` starts with a prefix of `base` (`prefixesDisjoint`);
    * `TyOf` is a uniform typing of `ss`: the entry store conforms to it, every `init` of `ss`
      declares its variable at its `TyOf` type, and every annotation of `ss` agrees with it;
    * the callee of every call of `ss` is well formed (`WF.WFProcedureProp`), and every callee
      instance that may replace the call has a contract that can be written at the call site
      (`Procedure.ContractEmbeddable`) and types the call by `TyOf` (`CallTyped`). -/
theorem blockInitEnvWF_target {p : Program} {base : InitEnvWFParams}
    {TyOf : Expression.Ident → Option Lambda.LMonoTy} {ss ss' : Statements}
    {ρ : Imperative.Env Expression}
    {tv : Std.HashSet String}
    (hwf : Core.Logic.BlockInitEnvWF (base.extend [callElimPrefix]) ss ρ)
    (hrel : BlockRel (CallReplaces p tv) ss ss') (hnd : (tmpsOf ss').Nodup)
    (hpre : prefixesDisjoint base.prefixIdents
      (fun s => callElimPrefix.toList.isPrefixOf s.toList = Bool.true))
    (hσ : StoreConforms ρ.factory TyOf ρ.store) (hinit : Statements.InitsUniform TyOf ss)
    (hG : Block.fvarTypesWellAnnotated (Expression.liftTy TyOf) ss)
    (hwfc : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ proc, Program.Procedure.find? p ⟨n, ()⟩ = some proc → WF.WFProcedureProp p proc)
    (hcalls : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ proc S, Program.Procedure.find? p ⟨n, ()⟩ = some proc →
        Procedure.ContractEmbeddable base.declaredFuncs
          (calleeInstance proc (tyArgs.getD []) S) ∧
        CallTyped TyOf (calleeInstance proc (tyArgs.getD []) S) args) :
    Core.Logic.BlockInitEnvWF base ss' ρ := by
  have hrel' := hrel.restrict (K := stmtsCmds ss) fun _ h => h
  -- What a replacement is.
  have hR : ∀ c cs, CallReplaces p tv c cs ∧ c ∈ stmtsCmds ss →
      ∃ n tyArgs args md q opq as os ds, c = .call n tyArgs args md ∧
        Replaces q opq args md as os ds cs ∧ WF.WFProcedureProp p q ∧
        WF.ArgsMatchSignature q args ∧ Procedure.ContractEmbeddable base.declaredFuncs q ∧
        CallTyped TyOf q args ∧ ∀ t ∈ as ++ os ++ ds, isReserved t := by
    rintro c cs ⟨⟨n, tyArgs, args, md, rfl, proc, S, as, os, ds, hf, herr, hrep, -, ht⟩, hc⟩
    obtain ⟨hg, hty⟩ := hcalls n tyArgs args md hc proc S hf
    have hk := calleeInstance_keys proc (tyArgs.getD []) S
    exact ⟨n, tyArgs, args, md, _, _, as, os, ds, rfl, hrep,
      calleeInstance_wf _ S (hwfc n tyArgs args md hc proc hf),
      ((callArgsError?_eq_none_iff _ _ _).1 herr).1.of_keys hk.1 hk.2, hg, hty,
      fun t h => (ht t h).1⟩
  have hRdefs : ∀ c cs, CallReplaces p tv c cs ∧ c ∈ stmtsCmds ss →
      ∀ b, ∀ x ∈ Block.definedVars (P := Expression) (cs.map .cmd) b, isReserved x := by
    intro c cs hc b x hx
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hrep, _, _, _, _, htmp⟩ := hR c cs hc
    rw [Block.definedVars_map_cmd_flag] at hx
    exact htmp x (hrep.definedVars_sublist.subset hx)
  -- The entry store binds no temporary, and `ss` defines none.
  have hmem : callElimPrefix ∈ (base.extend [callElimPrefix]).prefixIdents := by
    simp [InitEnvWFParams.extend]
  have hρtmp : ∀ x, isReserved x → ρ.store x = none := by
    intro x hx
    cases hs : ρ.store x with
    | none => rfl
    | some _ =>
      exact absurd hx (hwf.reservedFresh x (by simp [hs]) x.name rfl callElimPrefix hmem)
  have hsrc : ∀ x ∈ Block.definedVars (P := Expression) ss Bool.false, ¬ isReserved x :=
    fun x hx => hwf.definedVarsNotReserved x hx x.name rfl callElimPrefix hmem
  let D : Expression.Ident → Bool := fun x => (ρ.store x).isSome
  have hD : ∀ x, isReserved x → D x = Bool.false := fun x hx => by simp [D, hρtmp x hx]
  have hdu' : Block.defUseWellFormed D base.declaredFuncs ss' = Bool.true :=
    hrel'.defUseWellFormed (fun c cs hc => by
      obtain ⟨n, tyArgs, args, md, q, opq, as, os, ds, rfl, hrep, hw, hm, hg, hty, htmp⟩ :=
        hR c cs hc
      exact replaces_defUse hrep hw hm hg hty htmp n tyArgs) hnd hsrc hD hwf.defUseOk
  exact { hwf with
    readWritesDefined := fun _ hn hnd =>
      Imperative.Block.defined_of_mem_touchedVars (fun _ _ h => h) hdu' hn hnd
    defsUndefined := fun x hx => by
      rcases hrel'.mem_definedVars hRdefs Bool.false x hx with hx | hx
      · exact hwf.defsUndefined x hx
      · simp [hρtmp x hx]
    definedVarsNotReserved := fun x hx name hname pfx hpfx => by
      have hpfx' : pfx ∈ (base.extend [callElimPrefix]).prefixIdents := by
        simp [InitEnvWFParams.extend, hpfx]
      rcases hrel'.mem_definedVars hRdefs Bool.false x hx with hx | ht
      · exact hwf.definedVarsNotReserved x hx name hname pfx hpfx'
      · subst hname
        exact hpre pfx hpfx name ht
    reservedFresh := fun x hx name hname pfx hpfx =>
      hwf.reservedFresh x hx name hname pfx (by simp [InitEnvWFParams.extend, hpfx])
    exitsNotReserved := fun l hl pfx hpfx =>
      hwf.exitsNotReserved l (hrel.labels ▸ hl) pfx hpfx
    defUseOk := hdu'
    initTypesInhabited := fun ty hty => by
      rcases hrel'.mem_initTypes (Q := fun ty => ∃ v, HasVal.valueOfTy ρ.factory v ty)
          (fun c cs hc => by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hrep, hw, _, hg, hty', _⟩ := hR c cs hc
            exact replaces_initTypes hrep hw.inputsNodup hty' hg.ground ρ.factory) ty hty with
        h | h
      · exact hwf.initTypesInhabited ty h
      · exact h
    fvarTypesOk := by
      refine ⟨_, StoreConforms.storeHasTyping_restrict hσ,
        hrel'.fvarTypesWellAnnotated (df := base.declaredFuncs)
        (fun c cs hc => by
          obtain ⟨n, tyArgs, args, md, q, opq, as, os, ds, rfl, hrep, hw, hm, -, hty, htmp⟩ :=
            hR c cs hc
          exact replaces_fvars hrep hw hm hty htmp n tyArgs) hnd hinit hsrc hG (D := D)
          ⟨?_, ?_⟩
        hwf.defUseOk⟩
      · intro x hx
        refine ⟨fun ht => by simp [D, hρtmp x ht] at hx, ?_⟩
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
        obtain ⟨T, hT, -⟩ := hσ x v hv
        simp [hv, Expression.liftTy, hT]
      · intro x t _ hx
        simp only at hx
        split at hx
        · exact hx
        · cases hx
    measuresTyped := fun m hm => hwf.measuresTyped m (hrel.measures ▸ hm) }

end Core.CallElim

end -- public section

public section

namespace Core.CallElim

open Core Core.Logic Core.Transform Imperative Imperative.Logic

/-! ## Callee instances -/

/-- When the type arguments of a call are determined, the callee instance whose contract
    replaces the call is the instance the call runs, with an abstract body. -/
theorem calleeInstance_eq {p : Program} {n : String} {tyArgs : Option (List Expression.Ty)}
    {proc q : Procedure} (S : Lambda.Subst)
    (hf : Program.Procedure.find? p ⟨n, ()⟩ = some proc)
    (hq : Calls.typeInstantiatedCallee p.findProcByString? n tyArgs = some q)
    (hu : Lambda.LTys.undetermined (tyArgs.getD []) = Bool.false) :
    calleeInstance proc (tyArgs.getD []) S = { q with body := .abstract } := by
  simp only [Calls.typeInstantiatedCallee, Program.Procedure.find?_iff_findProcByString?.1 hf,
    Option.bind_some] at hq
  exact calleeInstance_of_instantiate S (Procedure.instantiateTypes_with_abstract hq) hu

/-! ## The commands that replace a call -/

/-- The commands that replace a call matching its callee's signature define exactly the call's
    temporaries. -/
theorem Replaces.definedVars_eq {q : Procedure} {opq : Bool}
    {callArgs : List (CallArg Expression)} {md : Imperative.MetaData Expression}
    {as os ds : List Expression.Ident} {cs : List Command}
    (h : Replaces q opq callArgs md as os ds cs) (hm : WF.ArgsMatchSignature q callArgs) :
    Block.definedVars (P := Expression) (cs.map .cmd) false = as ++ os ++ ds := by
  obtain ⟨oldTys, asserts, assumes, _, holdTys, haslen, hoslen, hdslen, hAs, hAm, rfl⟩ := h
  have has : asserts.flatten.flatMap CmdExt.definedVars = [] :=
    flatMap_definedVars_nil fun c hc => by
      obtain ⟨_, -, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := mem_flatten_of_rel₂_assertAssume hAs hc <;> rfl
  have ham : assumes.flatMap CmdExt.definedVars = [] := by
    rcases hAm with hAm | ⟨-, -, -, l, rfl⟩
    · exact definedVars_of_rel₂ (fun _ _ => rfl) hAm
    · rfl
  have hhv : (createHavocCmds (CallArg.getLhs callArgs) md).flatMap CmdExt.definedVars = [] :=
    flatMap_definedVars_nil fun c hc => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc; rfl
  have holdLen : oldTys.length = (oldPairs q callArgs).length := by
    have hlen := holdTys.length_eq; simp only [List.length_map] at hlen; omega
  have htyLen := typedInputExprs_length hm
  rw [Block.definedVars_map_cmd]
  simp only [initCmds, List.flatMap_append, has, ham, hhv, List.append_nil]
  rw [createInitCmds_definedVars, createInitVarCmds_definedVars, createInitVarCmds_definedVars,
    List.map_fst_fst_eq _ _ _
      (by rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length]; omega) (by omega),
    List.map_fst_fst_eq _ _ _
      (by rw [Lambda.LMonoTySignature.toTrivialLTy_unzip_snd_length, ← hm.resultCount]; omega)
      (by omega),
    List.map_fst_fst_eq _ _ _ (by omega) (by simp only [List.length_map]; omega)]

/-! ## The replay of a call -/

/-- **The commands that replace a call replay it.**  Under the procedures `π` of `p`, at a
    runtime factory `fac` over `F`, a run of a call `c` of the list `ss` replaced by `cs`
    (`CallReplaces p`), from a store `σs` conforming to `TyOf`, is replayed by `cs` from a target
    store related to `σs` (`StoreRel`) in which the temporaries of `cs` are unbound: the run ends
    in a store related to the source's, holding only values, and the call's events are related
    to its events by `Trace.ImpliesReachabilityAndAssertValidityPerWorld` under
    `DenoteBasedInterp F`.  The call runs as its callee's contract
    (`Procedure.contractStep_of_contract`), which `cs` replays (`contractCall_replay`).

    The premises on every callee instance `q` a call may run (`Calls.typeInstantiatedCallee`):
    the callee meets its `contractTriple` at `cparams`, and the gate of its body at `cparams`
    holds at every entry frame a call builds over the callee's factory
    (`Procedure.InitEnvWFHoldsAtEntry`), to which the proof restricts the runtime factory;
    the factory `fac` satisfies the axioms before every callee of `ss` (`hax`).  The premises
    on each call of `ss`: its callee is well formed (`WF.WFProcedureProp`, which gives the frame
    of the instances it runs, `Procedure.bodyFrameFrom_of_writesAllowed`), and each of its
    formals is not a temporary or is named in the names `tv` the temporaries avoid; `F` extends
    the factory before its callee (`Lambda.Factory.Extends`), its type arguments are determined
    (as `ss` is ground, `Statements.Ground.undetermined`), its arguments and result variables are
    not temporaries, and the instance it runs is typed by `TyOf` (`InstancesTyped`). -/
theorem callReplaces_replay {p : Program} {tv : Std.HashSet String}
    (π' : String → Option Procedure)
    {F : Lambda.Factory CoreLParams} (cparams : InitEnvWFParams)
    {TyOf : Expression.Ident → Option Lambda.LMonoTy}
    {ss : Statements} {fac : Expression.Factory} (hF : fac.factory = F)
    (hwfe : WellFormedSemanticEval (P := Expression) fac)
    (hcontract : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      Hoare.Procedure.contractTriple p cparams n)
    (hwfc : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ proc, Program.Procedure.find? p ⟨n, ()⟩ = some proc → WF.WFProcedureProp p proc)
    (htv : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ proc, Program.Procedure.find? p ⟨n, ()⟩ = some proc →
        ∀ x ∈ formals proc, ¬ isReserved x ∨ x.name ∈ tv)
    -- The gate of a callee's body holds at every entry frame a call builds over the callee's
    -- factory.
    (hcentry : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss → ∀ q,
      Calls.typeInstantiatedCallee p.findProcByString? n tyArgs = some q →
      Hoare.Procedure.InitEnvWFHoldsAtEntry cparams (p.factoryBeforeProcedure n) q)
    (hax : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ σ, Core.Specification.AxiomsBeforeProcedureDecl n p ⟨σ, fac⟩)
    (hground : Statements.Ground ss)
    (hcalls : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      (p.factoryBeforeProcedure n).Extends F ∧
      ∀ x ∈ (Calls.getInputExprs args).flatMap (HasFvars.getFvars (P := Expression)) ++
        CallArg.getLhs args, ¬ isReserved x)
    (htyped : InstancesTyped p.findProcByString? TyOf ss) :
    ∀ (c : Command) (cs : List Command), (CallReplaces p tv c cs ∧ c ∈ stmtsCmds ss) →
      ∀ (σs σt σs' : CoreStore) (evs : Trace Expression), StoreRel σs σt →
        StoreConforms fac TyOf σs → WellFormedStore σs fac → WellFormedStore σt fac →
        (∀ x ∈ tmpsOf (cs.map .cmd), σt x = none) →
        EvalCommandE p.findProcByString? fac σs c σs' evs →
        ∃ σt' evs', CmdsRun (EvalCommandE π') fac σt cs evs' σt' [] ∧ StoreRel σs' σt' ∧
          WellFormedStore σt' fac ∧
          Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) evs evs' := by
  rintro c cs ⟨⟨n, tyArgs, args, md, rfl, proc, S, as, os, ds, hf, herr, hrep, hnd, htmpT⟩, hc⟩
    σs σt σs' evs hrel hσc hσs hσt hfr hstep
  obtain ⟨hFn, hargs⟩ := hcalls n tyArgs args md hc
  have hu := Statements.Ground.undetermined hground hc
  have hm₀ := ((callArgsError?_eq_none_iff _ _ _).1 herr).1
  -- What the instance a call runs satisfies: it is the callee instance, which has the callee's
  -- formals and is well formed.
  have hinst : ∀ q, Calls.typeInstantiatedCallee p.findProcByString? n tyArgs = some q →
      WF.WFProcedureProp p { q with body := .abstract } ∧ WF.ArgsMatchSignature q args ∧
        formals q = formals proc := fun q hq => by
    have he := calleeInstance_eq S hf hq hu
    have hk := calleeInstance_keys proc (tyArgs.getD []) S
    have hw := calleeInstance_wf (tyArgs.getD []) S (hwfc n tyArgs args md hc proc hf)
    rw [he] at hk hw
    exact ⟨hw, hm₀.of_keys hk.1 hk.2, by
      show q.header.inputs.keys ++ q.header.outputs.keys =
        proc.header.inputs.keys ++ proc.header.outputs.keys
      exact congr (congrArg (· ++ ·) hk.1) hk.2⟩
  -- The instance a call runs writes only its outputs and locals, as the callee does, so it
  -- respects its frame from the entries its gate admits.
  have hframe : ∀ q, Calls.typeInstantiatedCallee p.findProcByString? n tyArgs = some q →
      Hoare.Procedure.bodyFrameFrom cparams p.findProcByString? q := fun q hq => by
    have hi := hq
    simp only [Calls.typeInstantiatedCallee, Program.Procedure.find?_iff_findProcByString?.1 hf,
      Option.bind_some] at hi
    obtain ⟨hm, hd⟩ := Procedure.instantiateTypes_body_vars hi
    refine Hoare.Procedure.bodyFrameFrom_of_writesAllowed cparams _ fun v hv => ?_
    rw [(Procedure.instantiateTypes_keys hi).2, hd]
    exact (hwfc n tyArgs args md hc proc hf).writesAllowed v (hm ▸ hv)
  obtain ⟨evsC, hcstep, hrefl₁⟩ := Hoare.Procedure.contractStep_of_contract p cparams n args md
    (hcontract n tyArgs args md hc) hframe hFn hF hwfe.val hσs
    (fun q σAO hq hent => by
      obtain ⟨hw, hm, -⟩ := hinst q hq
      have ht := callEntry_typed hent hw.oldNamesFresh hm hw.outputsNodup hσc
        (htyped.callTyped hc hq)
      -- The gate holds at the call's runtime factory restricted to the callee's.
      have hφ := factoryMapPreservesSemantics_restrictTo (p.factoryBeforeProcedure n)
      have hext : (p.factoryBeforeProcedure n).Extends fac.factory := hF ▸ hFn
      have hgw := hcentry n tyArgs args md hc q hq (fac.restrictTo (p.factoryBeforeProcedure n))
        σs σAO args (by rw [Lambda.ModeledFactory.restrictTo_of_extends hext]; rfl)
        (wellFormedSemanticEval_restrictTo _ hwfe) ((hφ.wellFormedStore σs fac).2 hσs)
        (hent.mapFactory hφ) ht.1 ht.2
      exact ⟨Hoare.Procedure.oldInoutAsPredicate_of_callEntry hent hw.oldNamesFresh, ht.1, ht.2,
        hgw, hax n tyArgs args md hc σAO⟩)
    hstep
  cases hcstep with
  | call_sem hq hent hhav hexit =>
    rename_i q _
    obtain ⟨hw, hm, hfq⟩ := hinst q hq
    have hrep' : Replaces q proc.body.isOpaque args md as os ds cs := by
      rw [calleeInstance_eq S hf hq hu] at hrep; exact hrep
    have ht := callEntry_typed hent hw.oldNamesFresh hm hw.outputsNodup hσc
      (htyped.callTyped hc hq)
    have hdef := hrep'.definedVars_eq hm
    -- The temporaries holding `old` values are not formals: they are temporaries named outside
    -- `tv`.
    have hdsF : ∀ d ∈ ds, d ∉ formals q := fun d hd hdf => by
      have ht' := htmpT d (List.mem_append_right _ hd)
      rw [hfq] at hdf
      rcases htv n tyArgs args md hc proc hf d hdf with h | h
      · exact h ht'.1
      · exact ht'.2 h
    obtain ⟨σt', evs', hrun, hrel', hrefl₂⟩ := contractCall_replay π' hF hwfe hrep' hent hhav
      hexit hσs hσt hrel hnd
      (fun t ht' => ⟨(htmpT t ht').1, hfr t (mem_tmpsOf.2 ⟨hdef ▸ ht', (htmpT t ht').1⟩)⟩) hargs
      hm hw.inputsNodup hw.outputsNodup hw.oldNamesFresh hdsF hw.ioNotOld
      (WF.WFSpecProp.of_header_eq (s := q.spec) (d := { q with body := .abstract }) rfl
        hw.wfspec) ht.1 ht.2
    exact ⟨σt', evs', hrun, hrel', cmdsRun_wellFormed hrun hσt, hrefl₁.trans hrefl₂⟩

/-! ## The entry store of a procedure body -/

/-- An entry store of values that binds each formal of `proc` to a value of its type and the
    `old` copy of each in-out formal to the formal's value, as `Procedure.contractPre` asks,
    conforms to the scopes of the body of `proc` over global scopes that bind nothing. -/
theorem storeHasTyping_procBodyScopes {ts0 : TypeSpec.TypeScopes} {proc : Procedure}
    {ρ : Imperative.Env Expression} (hts0 : ∀ x, ts0.find? x = none)
    (hin : proc.header.inputs.keys.Nodup) (hout : proc.header.outputs.keys.Nodup)
    (hwfs : WellFormedStore ρ.store ρ.factory)
    (hI : Hoare.Procedure.inputAsPredicate proc ρ)
    (hO : Hoare.Procedure.outputAsPredicate proc ρ)
    (hOld : Hoare.Procedure.oldInoutAsPredicate proc ρ) :
    StoreHasTyping ρ.factory ρ.store (TypeSpec.procBodyScopes ts0 proc).find? := by
  intro x ty hx
  have hval : ∀ (y : Expression.Ident) t, ρ.store x = ρ.store y →
      (∃ v, ρ.store y = some v ∧ Hoare.Procedure.valueHasType t v) →
      ∃ v, ρ.store x = some v ∧ HasVal.valueOfTy ρ.factory v (.forAll [] t) := by
    rintro y t hxy ⟨v, hv, hvt⟩
    rw [← hxy] at hv
    refine ⟨v, hv, hwfs x v hv, ?_⟩
    simp only [Lambda.LTy.toMonoType?_forAll_nil, Option.some.injEq]
    exact hvt.symm
  rcases TypeSpec.procBodyScopes_find?_some (hts0 x) hin hout hx with
    ⟨t, hm, rfl⟩ | ⟨-, t, hm, rfl⟩ | ⟨-, -, g, t, hg, rfl, rfl⟩
  · exact hval x t rfl (hI x t hm)
  · exact hval x t rfl (hO x t hm)
  · -- The `old` copy of an in-out formal holds the formal's value.
    have hgin : (g, t) ∈ proc.header.inputs.toList :=
      (List.filter_sublist (l := proc.header.inputs.toList)).subset hg
    have hgk : g ∈ ListMap.keys proc.header.getInoutParams := by
      rw [ListMap.keys_eq_map_fst]
      exact List.mem_map_of_mem hg
    exact hval g t (hOld g hgk) (hI g t hgin)

/-! ## The gate of a callee's body from the typing relation -/

section CalleeGate

open Lambda

/-- **No name of a callee of `ss` starts with a prefix `params` reserves.**  The entry frame
    of a call binds the callee's formals and the `old` copies of its in-out formals, and the
    callee's body defines its locals and, if structured, exits to its labels; the gate of the
    body at `params` (`Procedure.Body.GateHolds`) asks that none of these names start with a
    prefix `params` reserves.  It holds when `params` reserves no prefix. -/
@[expose] def CalleeNamesNotReserved (params : InitEnvWFParams) (p : Program)
    (ss : Statements) : Prop :=
  ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss → ∀ proc,
    Program.Procedure.find? p ⟨n, ()⟩ = some proc →
      (∀ x, (x ∈ formals proc ∨
          (∃ g ∈ proc.header.getInoutParams.keys, x = CoreIdent.mkOld g.name) ∨
          x ∈ HasVarsImp.definedVars (P := Expression) proc.body false) →
        ∀ pfx ∈ params.prefixIdents, ¬ pfx.toList.isPrefixOf x.name.toList) ∧
      ∀ bss opq, proc.body = .structured bss opq →
        ∀ l ∈ Block.labels bss, ∀ pfx ∈ params.prefixBlockLabels,
          ¬ pfx.toList.isPrefixOf l.toList

/-- **The typing relation gives the gate of a callee's body at the entry frames calls build.**
    In a program well typed over global scopes that bind nothing, from a context whose functions
    are Core's built-ins, the gate at `cparams` of the body of every callee instance a call of the
    ground body `ss` runs holds at every entry frame the call builds over the callee's factory
    (`Procedure.InitEnvWFHoldsAtEntry`), when `cparams` declares Core's built-ins and the
    functions of that factory, and reserves no prefix of a name of a callee
    (`CalleeNamesNotReserved`).  A typed body mentions only functions of its procedure's typing
    context, which are those of its factory (`TypeSpec.ProgramWellTyped.procWellTyped_functions`).
    A CFG body's gate reads only the names its graph reads, writes and declares, which its typing
    bounds (`TypeSpec.CFGWellTypedWith.vars_in_scope`), and the types it declares, which the
    call's ground type arguments make ground. -/
theorem initEnvWFHoldsAtEntry_of_wellTyped {p : Program} {C0 : LContext CoreLParams}
    {ts0 : TypeSpec.TypeScopes} (cparams : InitEnvWFParams) {ss : Statements}
    (hwtp : TypeSpec.ProgramWellTyped C0 ts0 p) (hC0 : ∀ nm ∈ C0.functions, nm ∈ Core.Factory)
    (hts0 : ∀ x, ts0.find? x = none)
    (hdecl : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ f : Expression.Ident, (Core.isNameInFactory f.name = Bool.true ∨
        f.name ∈ p.factoryBeforeProcedure n) → cparams.declaredFuncs f = Bool.true)
    (hnr : CalleeNamesNotReserved cparams p ss) (hground : Statements.Ground ss) :
    ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss → ∀ q,
      Calls.typeInstantiatedCallee p.findProcByString? n tyArgs = some q →
      Hoare.Procedure.InitEnvWFHoldsAtEntry cparams (p.factoryBeforeProcedure n) q := by
  intro n tyArgs args md hc q hq
  have hq' := hq
  simp only [Calls.typeInstantiatedCallee, Option.bind_eq_some_iff] at hq'
  obtain ⟨proc, hp, hi⟩ := hq'
  have hf : Program.Procedure.find? p ⟨n, ()⟩ = some proc :=
    Program.Procedure.find?_iff_findProcByString?.2 hp
  obtain ⟨C1, hpt, hfun⟩ := hwtp.procWellTyped_functions hC0 hf
  obtain ⟨hnames, hlabels⟩ := hnr n tyArgs args md hc proc hf
  obtain ⟨ms, hms, -, -, hbody⟩ := Procedure.instantiateTypes_spec hi
  -- The substitution of the call's type arguments sends each type parameter to a ground type.
  have htys : ∀ ty ∈ tyArgs.getD [], LTy.GroundMono ty := by
    have h := Statements.AllDeclTys.of_mem_stmtsCmds hground hc
    cases tyArgs with
    | none => intro ty hty; simp at hty
    | some tys => exact h tys rfl
  have hS1 : ∀ a ∈ proc.header.typeArgs, (LMonoTy.subst
      (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms]) (.ftvar a)).IsGround := by
    intro a ha
    obtain ⟨hlen, hmem⟩ := mapM_toMonoType?_spec hms
    rcases Procedure.instantiateTypes_length hi with hnil | hl
    · rw [hnil] at ha; cases ha
    · obtain ⟨m, hm, heq⟩ := LMonoTy.subst_ofScopes_zip_ftvar_mem (ms := ms) (by omega)
        hpt.typeArgsNodup ha
      rw [heq]
      obtain ⟨t, ht, htm⟩ := hmem m hm
      obtain ⟨τ, rfl, hτ⟩ := htys t ht
      simp only [LTy.toMonoType?_forAll_nil, Option.some.injEq] at htm
      exact htm ▸ hτ
  -- The frame a call builds binds exactly the callee's formals and `old` copies, at their types.
  have hframe : ∀ (fac : Expression.Factory) (σ σAO : CoreStore)
      (args' : List (Imperative.CallArg Expression)),
      WellFormedSemanticEval (P := Expression) fac → WellFormedStore σ fac →
      CallEntry fac σ q args' σAO →
      Hoare.Procedure.inputAsPredicate q { store := σAO, factory := fac } →
      Hoare.Procedure.outputAsPredicate q { store := σAO, factory := fac } →
      WellFormedStore σAO fac ∧
      StoreHasTyping fac σAO ((TypeSpec.procBodyScopes ts0 proc).instVarTyping
        (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms])) ∧
      StoreFresh σAO (TypeSpec.procBodyScopes ts0 proc).find? ∧
      (∀ x, (σAO x).isSome = ((TypeSpec.procBodyScopes ts0 proc).find? x).isSome) ∧
      (∀ x, (σAO x).isSome → x ∈ formals proc ∨
        ∃ g ∈ proc.header.getInoutParams.keys, x = CoreIdent.mkOld g.name) := by
    intro fac σ σAO args' hwfe hσ hent hin hout
    have hσAO : WellFormedStore σAO fac := by
      obtain ⟨ins, outs, hev, hrd, hfr⟩ := hent
      obtain ⟨-, -, rfl⟩ := Imperative.Calls.callEntryStore_of_initCallFrame q ins outs _ hfr
      exact Imperative.Calls.wellFormedStore_callEntryStore q ins outs
        (Imperative.evalExpressions_values hwfe.val hσ hev) (Imperative.readValues_values hrd)
    have hkeys := Procedure.instantiateTypes_keys hi
    have hold := Procedure.instantiateTypes_oldNamesFresh hi hpt.oldNamesFresh
    have hT : StoreHasTyping fac σAO (TypeSpec.procBodyScopes ts0 q).find? :=
      storeHasTyping_procBodyScopes (ρ := ⟨σAO, fac⟩) hts0 (hkeys.1 ▸ hpt.inputsNodup)
        (hkeys.2 ▸ hpt.outputsNodup) hσAO hin hout
        (Hoare.Procedure.oldInoutAsPredicate_of_callEntry hent hold)
    have hF := TypeSpec.callEntry_storeFresh ts0 hent
    obtain ⟨ms', hms', hvt⟩ := TypeSpec.procBodyScopes_inst hts0 hi
    obtain rfl : ms' = ms := Option.some.inj (hms'.symm.trans hms)
    rw [hvt] at hT hF
    have hFp := TypeSpec.TypeScopes.storeFresh_instVarTyping.1 hF
    have hD : ∀ x, (σAO x).isSome = ((TypeSpec.procBodyScopes ts0 proc).find? x).isSome := by
      intro x
      cases hx : (TypeSpec.procBodyScopes ts0 proc).find? x with
      | none => simp [hFp x hx]
      | some ty =>
        obtain ⟨v, hv, -⟩ := hT x _ (TypeSpec.TypeScopes.instVarTyping_of_find? hx)
        simp [hv]
    refine ⟨hσAO, hT, hFp, hD, fun x hx => ?_⟩
    rw [hD x] at hx
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 hx
    rcases TypeSpec.procBodyScopes_find?_some (hts0 x) hpt.inputsNodup hpt.outputsNodup hty with
      ⟨t, hm, -⟩ | ⟨-, t, hm, -⟩ | ⟨-, -, g, t, hg, rfl, -⟩
    · exact .inl (List.mem_append_left _ (ListMap.mem_keys_of_mem_toList hm))
    · exact .inl (List.mem_append_right _ (ListMap.mem_keys_of_mem_toList hm))
    · exact .inr ⟨g, ListMap.mem_keys_of_mem_toList hg, rfl⟩
  cases hb : proc.body with
  | abstract =>
    intro _ _ _ _ _ _ _ _ _ _
    rw [Procedure.instantiateTypes_body_abstract hi hb]
    trivial
  | cfg g opq =>
    have hqb := Procedure.instantiateTypes_body_cfg_eq hi hms hb
    have hbt := hpt.bodyTyped
    rw [hb] at hbt
    cases hbt with
    | cfg _ R Γ _ hw =>
    intro fac σ σAO args' hfac hwfe hσ hent hin hout
    obtain ⟨hσAO, -, hFp, hD, hbound⟩ := hframe fac σ σAO args' hwfe hσ hent hin hout
    rw [hqb]
    generalize Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms] = S1 at hS1 ⊢
    -- Mapping the types of the graph keeps the names it reads, writes and declares.
    obtain ⟨hrv, hmv, hdv⟩ := DetCFG.vars_mapCmdsGuards_mapCmdWith g
      (fe := mapExprTys (LMonoTy.subst S1)) (LMonoTy.subst S1) (getFvars_mapExprTys _)
    have hmc := mapCmdTys_eq_mapCmdWith (LMonoTy.subst S1)
    refine ⟨⟨hwfe, hσAO, ?_, ?_, ?_, ?_, ?_⟩,
      fun s hs => hdecl n tyArgs args md hc ⟨s, ()⟩ (.inl hs),
      fun f hfm => hdecl n tyArgs args md hc f (.inr (hfac ▸ hfm))⟩
    · rw [hmc, hrv, hmv, hdv]
      exact hw.readWritesDefined fun x hx => (hD x).trans hx
    · rw [hmc, hdv]
      exact hw.defsUndefined hFp
    · intro x hx name hname pfx hpfx
      rw [hmc, hdv] at hx
      subst hname
      exact hnames _ (.inr (.inr (by rw [hb]; exact hx))) pfx hpfx
    · intro x hx name hname pfx hpfx
      subst hname
      exact hnames _ ((hbound _ hx).elim .inl fun h => .inr (.inl h)) pfx hpfx
    · -- The types the instance declares are ground, as the call's type arguments are.
      intro ty hty
      rw [DetCFG.initTypes_mapCmdsGuards_mapCmdTys] at hty
      obtain ⟨ty0, hty0, rfl⟩ := List.mem_map.1 hty
      obtain ⟨τ, rfl⟩ := LTy.eq_forAll_nil_of_isMonoType (hw.initTypes_mono ty0 hty0)
      have hsc := hpt.cfgInitTysScoped hb _ hty0
      simp only [LTy.toMonoTypeUnsafe] at hsc
      simp only [mapLTyTys]
      exact exists_valueOfTy_of_ground fac (LMonoTy.subst_isGround fun a ha => hS1 a (hsc a ha))
  | structured ss0 opq =>
  have hqb := hbody ss0 opq hb
  have hbt := hpt.bodyTyped
  rw [hb] at hbt
  cases hbt with
  | structured _ C' ts' _ htyped =>
  -- The instance's body is ground.
  have hgb : Statements.Ground (mapStmtsTys (LMonoTy.subst
      (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms])) ss0) := by
    refine Statements.ground_mapStmtsTys hS1 ss0 ?_
    refine Statements.AllDeclTys.and_imp (fun ty hscope hm => ?_) ss0 (hpt.declTysScoped hb)
      (TypeSpec.StatementsWellTyped.allDeclTys_mono htyped)
    obtain ⟨τ, rfl⟩ := hm
    exact ⟨τ, rfl, hscope τ rfl⟩
  intro fac σ σAO args' hfac hwfe hσ hent hin hout
  obtain ⟨hσAO, hT, hFp, hD, hbound⟩ := hframe fac σ σAO args' hwfe hσ hent hin hout
  rw [hqb]
  generalize Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms] = S1 at hT hgb ⊢
  obtain ⟨d1, d2, d3, d4⟩ := TypeSpec.StatementsWellTyped.entry_wf htyped (LMonoTy.subst S1)
    (D := fun x => (σAO x).isSome) (df := cparams.declaredFuncs)
    (Γ := (TypeSpec.procBodyScopes ts0 proc).instVarTyping S1) hD
    (fun o ho => hdecl n tyArgs args md hc o
      (.inr (hfun o.name ((Lambda.Factory.mem_iff_getElem?_isSome _ _).2 ho))))
    (fun x ty h => by simp [TypeSpec.TypeScopes.instVarTyping, h])
  have hdv := mapStmtsTys_definedVars (LMonoTy.subst S1) ss0 false
  refine BlockInitEnvWF.of_defUseOk hwfe hσAO ?_ ?_ ?_ ?_ ?_
    (fun s hs => hdecl n tyArgs args md hc ⟨s, ()⟩ (.inl hs))
    (fun f hfm => hdecl n tyArgs args md hc f (.inr (hfac ▸ hfm))) ?_ ?_ ?_
  · intro x hx
    simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ite_false,
      List.append_nil, hdv] at hx
    simp [hFp x (d3 x hx)]
  · intro x hx pfx hpfx
    simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ite_false,
      List.append_nil, hdv] at hx
    exact hnames x (.inr (.inr (by rw [hb]; exact hx))) pfx hpfx
  · intro x hx pfx hpfx
    exact hnames x ((hbound x hx).elim .inl fun h => .inr (.inl h)) pfx hpfx
  · intro l hl pfx hpfx
    simp only [Block.labels, Stmt.labels, List.append_nil, mapStmtsTys_labels] at hl
    exact hlabels ss0 opq hb l hl pfx hpfx
  · simp only [Block.defUseWellFormed, Stmt.defUseWellFormed, d1, Bool.and_true]
  · intro ty hty
    have hty' : ty ∈ Stmt.initTypes (.block "" (mapStmtsTys (LMonoTy.subst S1) ss0) #[] :
        Statement) := by
      simpa [Block.initTypes] using hty
    obtain ⟨τ, rfl, hτ⟩ := Statement.AllDeclTys.of_mem_initTypes (p := LTy.GroundMono) _
      (show Statement.AllDeclTys LTy.GroundMono (.block "" _ #[]) from hgb) ty hty'
    exact exists_valueOfTy_of_ground fac hτ
  · exact ⟨_, hT, by simpa [Block.fvarTypesWellAnnotated, Stmt.fvarTypesWellAnnotated] using d2⟩
  · intro m hm
    simp only [Block.measures, Stmt.measures, List.append_nil] at hm
    obtain ⟨_, _, m0, rfl, hm0⟩ := d4 m hm
    have hint : LMonoTy.subst S1 LMonoTy.int = LMonoTy.int := by
      simp [LMonoTy.int, LMonoTy.subst_unfold]
    have h := TypeSpec.ExprWellTyped.hasType_annotationTyping_inst hm0 S1 (by rw [hint]; rfl)
    rw [hint] at h
    exact h

end CalleeGate

/-- **Replacing the calls of a body by their contracts over-approximates its traces.**  For a
    Core statement list `ss` of the program `p`, typed by the typing relation in the scopes `ts`,
    and `ss'` that is, when `ss` defines no temporary, `ss` with each call replaced by its
    callee's contract (`BlockRel (CallReplaces p tv)`) with distinct temporaries, run under the
    procedures of `p` and `π'`, from an entry environment over `F` whose factory satisfies the
    axioms before each callee of `ss`, whose store conforms to `ts`, and which satisfies the gate of
    `ss` at `base` with `callElimPrefix` reserved:
    * every finite trace of `ss` is related to a trace of `ss'` by
      `Trace.ImpliesReachabilityAndAssertValidityPerWorld` under `DenoteBasedInterp F`;
    * every terminating or exiting run of `ss` has a run of `ss'` ending the same way, with a
      trace the source's is related to, in an environment of the same factory with a related store
      (`StoreRel`);
    * `ss'` satisfies the gate at `base`.

    The premises are on the callees (contracts, as in `callReplaces_replay`; the gates of their
    bodies come from the typing of the program, `initEnvWFHoldsAtEntry_of_wellTyped`), on `ss'`
    replacing the calls of `ss` by contracts, and on the typing of `ss`,
    which types its calls (`exists_uniformTyping_of_statementsWellTyped`). -/
theorem overapproximatesTraces_of_callReplaces {p : Program} (π' : String → Option Procedure)
    {F : Lambda.Factory CoreLParams} (base cparams : InitEnvWFParams)
    {tv : Std.HashSet String} {ss ss' : Statements}
    {C C' C0 : Lambda.LContext CoreLParams} {ts ts' ts0 : TypeSpec.TypeScopes}
    -- When `ss` defines no temporary (the gate gives this: `vars_not_tmp_of_gate`), `ss'` is
    -- `ss` with each call replaced by its callee's contract, with distinct temporaries.
    (hrel : tmpsOf ss = [] → BlockRel (CallReplaces p tv) ss ss' ∧ (tmpsOf ss').Nodup)
    -- No name with `callElimPrefix` starts with a prefix `base` reserves.
    (hpre : prefixesDisjoint base.prefixIdents
      (fun s => callElimPrefix.toList.isPrefixOf s.toList = Bool.true))
    -- Every callee instance a call may run meets its `contractTriple` at `cparams`.
    (hcontract : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      Hoare.Procedure.contractTriple p cparams n)
    -- Every callee a call may run is well formed.
    (hwfc : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ proc, Program.Procedure.find? p ⟨n, ()⟩ = some proc → WF.WFProcedureProp p proc)
    -- Every formal of a callee is either not reserved or a name in `tv`.
    (htv : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ proc, Program.Procedure.find? p ⟨n, ()⟩ = some proc →
        ∀ x ∈ formals proc, ¬ isReserved x ∨ x.name ∈ tv)
    -- `p` is well typed in the scopes `ts0`.
    (hwtp : TypeSpec.ProgramWellTyped C0 ts0 p)
    -- The functions of `C0` are Core's built-ins.
    (hC0 : ∀ nm ∈ C0.functions, nm ∈ Core.Factory)
    -- The scopes `ts0` bind no variable.
    (hts0 : ∀ x, ts0.find? x = none)
    -- `cparams` declares Core's built-ins and the functions declared before each callee.
    (hdecl : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      ∀ f : Expression.Ident, (Core.isNameInFactory f.name = Bool.true ∨
        f.name ∈ p.factoryBeforeProcedure n) → cparams.declaredFuncs f = Bool.true)
    -- `cparams` reserves no prefix of a name of a callee of `ss`.
    (hnr : CalleeNamesNotReserved cparams p ss)
    -- `ss` is typed by the typing relation in the scopes `ts`, declares its variables at ground
    -- monotypes, and declares each variable once.
    (htyped : TypeSpec.StatementsWellTyped p C ts [] ss C' ts')
    (hground : Statements.Ground ss)
    (hnodup : (Block.definedVars ss false).Nodup)
    -- Each call of `ss` has a callee whose preceding factory `F` extends, a callee with distinct
    -- type parameters covering the type variables of its formals, and callee instances whose
    -- contracts can be written at the call site (`Procedure.ContractEmbeddable`, for
    -- `blockInitEnvWF_target`).
    (hcalls : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
      (p.factoryBeforeProcedure n).Extends F ∧
      ∀ proc, Program.Procedure.find? p ⟨n, ()⟩ = some proc →
        (proc.header.typeArgs.Nodup ∧ ∀ v ∈ Lambda.LMonoTys.freeVars proc.header.inputs.values ++
          Lambda.LMonoTys.freeVars proc.header.outputs.values, v ∈ proc.header.typeArgs) ∧
        ∀ S, Procedure.ContractEmbeddable base.declaredFuncs
          (calleeInstance proc (tyArgs.getD []) S)) :
    Imperative.Specification.Transform.OverapproximatesTracesUptoWhen
      (Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F))
      (fun (ρ ρ' : Imperative.Env Expression) => ρ = ρ' ∧ ρ.factory.factory = F ∧
        (∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds ss →
          ∀ σ, Core.Specification.AxiomsBeforeProcedureDecl n p ⟨σ, ρ.factory⟩) ∧
        StoreHasTyping ρ.factory ρ.store ts.find?)
      (fun (ρ ρ' : Imperative.Env Expression) => ρ'.factory = ρ.factory ∧ StoreRel ρ.store ρ'.store)
      (EventLang.coreBlock p.findProcByString?) (EventLang.coreBlock π')
      (fun (s : Statements) => if s = ss then some ss' else none)
      (fun _ => True) (base.extend [callElimPrefix]) base := by
  intro s s'' ht _ ρ₀ ρ₀' ⟨hEq, hF, hax, hσty⟩ hwf
  subst hEq
  have hs : s = ss ∧ s'' = ss' := by
    dsimp only at ht
    split at ht
    · exact ⟨‹_›, (Option.some.inj ht).symm⟩
    · cases ht
  obtain ⟨rfl, rfl⟩ := hs
  -- The source mentions no temporary, and defines none.
  have hvars := vars_not_tmp_of_gate hwf
  have hnt : BlockNoTmp s := blockNoTmp_of_vars hvars
  obtain ⟨hrel, hnd⟩ := hrel (tmpsOf_eq_nil_of_gate hwf)
  have hargs : ∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ stmtsCmds s →
      ∀ x ∈ (Calls.getInputExprs args).flatMap (HasFvars.getFvars (P := Expression)) ++
        CallArg.getLhs args, ¬ isReserved x := fun n tyArgs args md hcm x hx =>
    hvars x (List.mem_append_left _ (Core.mem_vars_of_mem_stmtsCmds hcm x (by
      simp only [Stmt.modifiedVars, Stmt.getVars, HasVarsImp.modifiedVars, HasVarsImp.readVars,
        CmdExt.modifiedVars, CmdExt.readVars, List.mem_append] at hx ⊢
      exact hx.symm)))  -- The entry store binds no temporary.
  have hmem : callElimPrefix ∈ (base.extend [callElimPrefix]).prefixIdents := by
    simp [InitEnvWFParams.extend]
  have hfresh : ∀ x, isReserved x → ρ₀.store x = none := by
    intro x hx
    cases hs : ρ₀.store x with
    | none => rfl
    | some _ =>
      exact absurd hx (hwf.reservedFresh x (by simp [hs]) x.name rfl callElimPrefix hmem)
  have hwfe : WellFormedSemanticEval (P := Expression) ρ₀.factory := hwf.toWellFormedSemanticEval
  have hrel' := hrel.restrict (K := stmtsCmds s) fun _ h => h
  -- A uniform typing of the body the entry store conforms to types its calls.
  obtain ⟨TyOf, hσ, hinit, hG, hityped⟩ :=
    exists_uniformTyping_of_statementsWellTyped htyped hσty hwf.storeWellDefined hground
      hnodup hwf.defsUndefined fun n tyArgs args md hcm => fun proc hf =>
        ((hcalls n tyArgs args md hcm).2 proc hf).1
  -- The simulation, and the gate of the output.
  obtain ⟨h1, h2, h3⟩ := callReplace_simulation (π := p.findProcByString?) (π' := π')
    (F := F) (SInv := StoreConforms ρ₀.factory TyOf) (ρ₀ := ρ₀)
    (callReplaces_replay π' cparams hF hwfe hcontract hwfc htv
      (initEnvWFHoldsAtEntry_of_wellTyped cparams hwtp hC0 hts0 hdecl hnr hground) hax
      hground
      (fun n tyArgs args md hcm =>
        ⟨(hcalls n tyArgs args md hcm).1, hargs n tyArgs args md hcm⟩)
      hityped)
    hrel' hnt hnd hfresh hF hwfe hwf.storeWellDefined
    (fun _ _ h => cfgStores_getEnv (storeConforms_star h hσ hinit).2.1)
  have h4 : Core.Logic.BlockInitEnvWF base s'' ρ₀ :=
    blockInitEnvWF_target hwf hrel hnd hpre hσ hinit hG hwfc
      fun n tyArgs args md hcm proc S hf => by
        refine ⟨((hcalls n tyArgs args md hcm).2 proc hf).2 S, ?_⟩
        obtain ⟨q, hq, hty⟩ := hityped n tyArgs args md hcm proc
          (Program.Procedure.find?_iff_findProcByString?.1 hf)
        rw [calleeInstance_of_instantiate S hq (Statements.Ground.undetermined hground hcm)]
        exact hty
  refine ⟨fun cfg tr h => h1 tr cfg h, fun ρ' tr h => ?_, fun l ρ' tr h => ?_, h4⟩
  · obtain ⟨ρ'', tr', hr, hf, hs, hrf⟩ := h2 tr ρ' h
    exact ⟨ρ'', tr', hr, ⟨hf, hs⟩, hrf⟩
  · obtain ⟨ρ'', tr', hr, hf, hs, hrf⟩ := h3 tr l ρ' h
    exact ⟨ρ'', tr', hr, ⟨hf, hs⟩, hrf⟩

end Core.CallElim

end -- public section
