/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.GenOpaqueTypeParams
import all Strata.Transform.GenOpaqueTypeParams
public import Strata.Transform.GenOpaqueTypeParamsPreconditions
import Strata.Languages.Core.Typing.Props.FactoryBeforeProcedureProps
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.LTyUnify
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.LSortProps
import all Strata.Languages.Core.StatementType
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Statement
import Strata.Languages.Core.StatementProps
import all Strata.Languages.Core.Typing.Props.StatementTypeProps
import Strata.Util.ListUtilsProps
public import Strata.Languages.Core.InstExprTyping
public import Strata.Languages.Core.Logic.LangDef
public import Strata.DL.Imperative.BigStep.Sem
public import Strata.DL.Imperative.Logic.TraceRelations
public import Strata.Transform.Passive.WellTyped
import Strata.DL.Imperative.BigStep.SemProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.Transform.DefInlineCorrect
public import Strata.Transform.CoreTransformProps
import all Strata.Transform.CloseLemmaTypeVars
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.Program
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalSubstOpaque
import all Strata.DL.Lambda.ConcreteEvalSubstOpaque
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.IdentifiersProps
import Strata.Util.ListMapProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCall
public import Strata.DL.Lambda.Denote.InterpSubstOpaque
import Strata.DL.Lambda.ConcreteEvalSubstOpaqueProps
import Strata.Util.StringProps
import all Strata.Languages.Core.NameMangling
import Strata.Languages.Core.CoreGenProps
import all Strata.Languages.Core.CoreGen
import all Strata.Transform.CoreTransform
import all Strata.DL.Util.StringGen
import Strata.DL.Imperative.BigStep.Adequacy
import all Strata.Languages.Core.FactoryInterp
import all Strata.Languages.Core.FactoryEvalSoundWF
import Strata.Languages.Core.FactoryProps
import Strata.Transform.DeadDefElimProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.Logic.TraceRelationsProps
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.Languages.Core.StmtExtendCallBridgeProps
public import Strata.Languages.Core.Logic.Hoare
public import Strata.Languages.Core.Logic.ContractToHoareTriple
public import Strata.Languages.Core.Typing.Props.TypingSpecSubstProps
public import Strata.Languages.Core.Typing.Props.TypingSpecExtraTypesProps
import all Strata.DL.Lambda.LExprTypeEnv
import Strata.DL.Lambda.KnownTypesProps
import all Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.Transform.CloseLemmaTypeVarsProps
import all Strata.Languages.Core.TypeDecl
import all Strata.DL.Lambda.TypeConstructor
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.Languages.Core.Procedure
import all Strata.DL.Imperative.BasicBlock
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.Typing.Props.TypeSkolemProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.Util.HMapsProps
import Strata.Languages.Core.ProcedureTypeProps
import Strata.DL.Lambda.LExprEvalFuelProps

/-! # Properties of `GenOpaqueTypeParams`

Lemmas behind `Core.GenOpaqueTypeParams.overapproximatesTraces_coreProgram`,
`Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesContractTriple` and
`Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesWellTyped`
(`GenOpaqueTypeParamsCorrect.lean`). The pass applies a substitution `S` sending each type
parameter of a procedure to a fresh nullary type constructor, its opaque type, to the
procedure's body (`Core.Statement.Statement.subst S`).

- `Core.GenOpaqueTypeParams.blockInitEnvWF_subst` — the substituted list satisfies the gate
  wherever the source does
- `Core.GenOpaqueTypeParams.subst_run_rel`, `subst_reach_rel` — a big-step run or reach of a
  list whose conditions are typed under their own annotations is replayed on the substituted
  list, with corresponding events
- `Core.GenOpaqueTypeParams.pipelinePhase_procSubstituted` — a successful run of the pipeline
  phase from a well-formed generator state keeps each procedure with a structured body, under
  its name, with the body substituted by a substitution of opaque types the output declares for
  the procedure's type parameters; it rests on the structure of the declarations the run
  returns (`DeclsOf`)
- `Core.GenOpaqueTypeParams.factoryHasNoOpaquePrefix_core` — `Core.Factory` meets
  `FactoryHasNoOpaquePrefix`. A well-typed program's factory before a procedure that meets
  `FactoryHasNoOpaquePrefix` meets the conditions under which a model read through a
  substitution of opaque types is a model (`Lambda.Factory.SubstOpaqueOK`;
  `Core.TypeSpec.factoryBeforeProcedure_constr` and its companions)
- `Core.GenOpaqueTypeParams.pipelinePhase_wellTyped` — a run of the pipeline phase keeps
  programs well typed (section *`GenOpaqueTypeParams` keeps programs well typed*), from what
  `runAvoiding` makes of each declaration (the private `runAvoiding_postWT`, `BlockWT`,
  `DeclsWT`), from which `DeclsOf` also follows

The generic facts these rest on live with their definitions: the shape of `Statement.subst` and
what it keeps (`Core.Statement_subst_*`, `Core.Statements_subst_*` in `StatementTypeProps`),
values and typings under a type substitution (`Lambda.LExpr.denoteEval_applyTypeSubst` in
`LExprDenoteEvalProps`, `Core.subst_eq_of_valueOfTy` and
`Core.Expression.hasType_annotationTyping_applyTypeSubst` in `InstExprTyping`), and the stores of
a run (`Imperative.BigStep.brun_storeHasTyping` in `BigStep/SemProps`). -/

public section

namespace Core
namespace GenOpaqueTypeParams

open Lambda Imperative

/-! ## The initial-environment gate of the substituted statements -/

/-- **The substituted statements are well formed from every environment the source is**: the
    gate `BlockInitEnvWF` of a statement list gives that of its substitution. -/
theorem blockInitEnvWF_subst {S : Subst} {params : Core.Logic.InitEnvWFParams}
    {ss : List Statement} {ρ : Imperative.Env Expression}
    (h : Core.Logic.BlockInitEnvWF params ss ρ) :
    Core.Logic.BlockInitEnvWF params (ss.map (Core.Statement.Statement.subst S)) ρ := by
  have hd := Statements_subst_definedVars (S := S) ss
  have hm := Statements_subst_modifiedVars (S := S) ss
  have hr := Statements_subst_getVars (S := S) ss
  have hl := Statements_subst_labels (S := S) ss
  have hu := Statements_subst_defUseWellFormed (S := S) ss
  have hme := Statements_subst_measures (S := S) ss
  have hi := Statements_subst_initTypes (S := S) ss
  obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
  exact { h with
    readWritesDefined := fun x hx hnd => h.readWritesDefined x
      (by simpa [Block.touchedVars, Block.modifiedOrDefinedVars, hd, hm, hr] using hx)
      (by rwa [hd] at hnd)
    defsUndefined := fun x hx => h.defsUndefined x (by rwa [hd] at hx)
    definedVarsNotReserved := fun x hx => h.definedVarsNotReserved x (by rwa [hd] at hx)
    exitsNotReserved := fun l hl' => h.exitsNotReserved l (by rwa [hl] at hl')
    defUseOk := by rw [hu]; exact h.defUseOk
    initTypesInhabited := fun ty hty => by
      rw [hi] at hty
      obtain ⟨ty₀, h₀, rfl⟩ := List.mem_map.mp hty
      obtain ⟨v, hv⟩ := h.initTypesInhabited ty₀ h₀
      exact ⟨v, (subst_eq_of_valueOfTy hv).symm ▸ hv⟩
    fvarTypesOk := ⟨substTyping S Γ, fun x ty hx => by
        simp only [substTyping, Option.map_eq_some_iff] at hx
        obtain ⟨ty₀, h₀, rfl⟩ := hx
        obtain ⟨v, hv, hvt⟩ := hσ x ty₀ h₀
        exact ⟨v, hv, (subst_eq_of_valueOfTy hvt).symm ▸ hvt⟩,
      Statements_subst_fvarTypesWellAnnotated ss Γ hw⟩
    measuresTyped := fun m hm' => by
      rw [hme] at hm'
      obtain ⟨m₀, h₀, rfl⟩ := List.mem_map.mp hm'
      exact Expression.hasType_annotationTyping_applyTypeSubst (h.measuresTyped m₀ h₀) }

/-! ## Runs of the substituted statements -/

section Sim

variable {S : Subst}

/-- The model of `F` reads each type variable `S` replaces as the sort of its replacement. -/
private abbrev ReadsAsOpaque (S : Subst) (F : Expression.Factory) : Prop :=
  ∀ a t, S.find? a = some t → LMonoTy.substTyVars F.tyVarVal t = F.tyVarVal a

/-- A condition has its type under its own annotations. -/
private abbrev CondTyped (e : Expression.Expr) (ty : Expression.Ty) : Prop :=
  Expression.HasType (Expression.annotationTyping e) e ty

/-- A condition typed under its own annotations, in a store conforming to a typing its
    annotations agree with, evaluates to the same value after the substitution. -/
private theorem eval_subst_eq {F : Expression.Factory} {σ : SemanticStore Expression}
    {Γ : VarTyping Expression} {e : Expression.Expr} {ty : Expression.Ty}
    (hQ : ReadsAsOpaque S F) (hσ : StoreHasTyping F σ Γ)
    (hA : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e)) (he : CondTyped e ty) :
    Expression.eval F σ (e.applyTypeSubst S) = Expression.eval F σ e := by
  obtain ⟨v, hv, -⟩ := eval_of_annotates F Γ σ e ty hσ hA he
  rw [hv]; exact LExpr.denoteEval_applyTypeSubst hQ hv

/-- A command run, replayed after the substitution: the same store change, with each event
    replaced by one whose condition holds exactly when (or, for an assumption, whenever) the
    source's does; the store after it conforms to `Γ` extended by the command's
    definition. -/
private theorem cmd_sim {F : Expression.Factory} {σ σ' : SemanticStore Expression}
    {c : Cmd Expression} {evs : List (Event Expression)} {Γ : VarTyping Expression}
    (hQ : ReadsAsOpaque S F) (hσ : StoreHasTyping F σ Γ)
    (hA : Γ.annotates (Cmd.getTypedVars c)) (hc : CmdExt.condsTyped CondTyped (.cmd c))
    (h : EvalCmdE Expression F σ c σ' evs) :
    ∃ evs', EvalCmdE Expression F σ (Core.Statement.Cmd.subst S c) σ' evs' ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs' ∧
      StoreHasTyping F σ' (Γ.extend (Cmd.typedDefinedVars c)) := by
  cases h with
  | eval_init hev hinit hty hwf =>
    obtain ⟨h0, h1, hfr⟩ := hinit
    refine ⟨[], ?_, .nil, Imperative.DefInline.storeHasTyping_init hσ h1 hfr hty⟩
    simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet, ExprOrNondet.map]
    exact .eval_init (LExpr.denoteEval_applyTypeSubst hQ hev) ⟨h0, h1, hfr⟩
      ((subst_eq_of_valueOfTy hty).symm ▸ hty) hwf
  | eval_init_unconstrained hinit hty hwf =>
    obtain ⟨h0, h1, hfr⟩ := hinit
    refine ⟨[], ?_, .nil, Imperative.DefInline.storeHasTyping_init hσ h1 hfr hty⟩
    simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet, ExprOrNondet.map]
    exact .eval_init_unconstrained ⟨h0, h1, hfr⟩ ((subst_eq_of_valueOfTy hty).symm ▸ hty) hwf
  | eval_set hev hupd hst hwf =>
    refine ⟨[], ?_, .nil, fun y t hy => UpdateState_typedAt hupd hst (hσ y t hy)⟩
    simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet, ExprOrNondet.map]
    exact .eval_set (LExpr.denoteEval_applyTypeSubst hQ hev) hupd hst hwf
  | eval_set_nondet hupd hst hwf =>
    refine ⟨[], ?_, .nil, fun y t hy => UpdateState_typedAt hupd hst (hσ y t hy)⟩
    simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet, ExprOrNondet.map]
    exact .eval_set_nondet hupd hst hwf
  | eval_assert =>
    have heq := eval_subst_eq (S := S) hQ hσ hA hc
    exact ⟨_, .eval_assert, .cons ⟨rfl, rfl, fun _ => by
      show _ = _ ↔ _ = _
      rw [heq]⟩ .nil, hσ⟩
  | eval_assume =>
    exact ⟨_, .eval_assume, .cons ⟨rfl, rfl, fun _ => LExpr.denoteEval_applyTypeSubst hQ⟩ .nil,
      hσ⟩
  | eval_cover =>
    have heq := eval_subst_eq (S := S) hQ hσ hA hc
    exact ⟨_, .eval_cover, .cons ⟨rfl, rfl, fun _ => by
      show _ = _ ↔ _ = _
      rw [heq]⟩ .nil, hσ⟩

/-- Evaluating a deterministic guard to a Boolean survives the substitution. -/
private theorem guard_sim {F : Expression.Factory} {σ : SemanticStore Expression}
    (hQ : ReadsAsOpaque S F) {g : ExprOrNondet Expression} :
    (BigStep.guardEnters F σ g → BigStep.guardEnters F σ (g.map (LExpr.applyTypeSubst · S))) ∧
    (BigStep.guardExits F σ g → BigStep.guardExits F σ (g.map (LExpr.applyTypeSubst · S))) := by
  cases g with
  | det e => exact ⟨LExpr.denoteEval_applyTypeSubst hQ, LExpr.denoteEval_applyTypeSubst hQ⟩
  | nondet => exact ⟨id, id⟩

mutual
/-- **A run of a statement list, replayed after the substitution**: from a store of values
    conforming to a typing `Γ` the annotations of the list agree with, a run of a list whose
    conditions are typed under their own annotations has a run of its substitution with the
    same outcome, with corresponding events (`Event.WeakensAssume evalInterp`). -/
private theorem sim_run {F : Expression.Factory} (hQ : ReadsAsOpaque S F) :
    ∀ {ss : List Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)}
      {o : BigStep.Outcome Expression}, BigStep.BRun F ss σ evs o →
    ∀ {Γ : VarTyping Expression}, WellFormedStore σ F → StoreHasTyping F σ Γ →
    Block.fvarTypesWellAnnotated Γ ss → Block.condsTyped CondTyped ss →
    ∃ evs', BigStep.BRun F (ss.map (Core.Statement.Statement.subst S)) σ evs' o ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs'
  | _, _, _, _, .nil, _, _, _, _, _ => ⟨[], .nil, .nil⟩
  | _, _, _, _, .cons_normal h1 h2, _, hwf, hσ, hA, hc => by
    obtain ⟨e1, h1', r1, hσ1⟩ := sim_runS hQ h1 hwf hσ hA.1 hc.1
    obtain ⟨e2, h2', r2⟩ := sim_run hQ h2 (BigStep.brunS_typed h1 hwf).1 (hσ1 _ rfl) hA.2 hc.2
    exact ⟨e1 ++ e2, .cons_normal h1' h2', r1.append r2⟩
  | _, _, _, _, .cons_exit h1, _, hwf, hσ, hA, hc => by
    obtain ⟨e1, h1', r1, -⟩ := sim_runS hQ h1 hwf hσ hA.1 hc.1
    exact ⟨e1, .cons_exit h1', r1⟩

/-- **A run of a statement, replayed after the substitution**: `sim_run` for one statement;
    after a normal end, the store conforms to `Γ` extended by the statement's definitions. -/
private theorem sim_runS {F : Expression.Factory} (hQ : ReadsAsOpaque S F) :
    ∀ {s : Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)}
      {o : BigStep.Outcome Expression}, BigStep.BRunS F s σ evs o →
    ∀ {Γ : VarTyping Expression}, WellFormedStore σ F → StoreHasTyping F σ Γ →
    Stmt.fvarTypesWellAnnotated Γ s → Stmt.condsTyped CondTyped s →
    ∃ evs', BigStep.BRunS F (Core.Statement.Statement.subst S s) σ evs' o ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs' ∧
      ∀ σ', o = .normal σ' → StoreHasTyping F σ' (Γ.extend (Stmt.typedDefinedVars s))
  | _, _, _, _, .cmd (c := .cmd c) h, _, _, hσ, hA, hc => by
    obtain ⟨evs', h', hr, hσ'⟩ := cmd_sim hQ hσ hA hc h
    rw [Statement_subst_cmd]
    exact ⟨evs', .cmd h', hr, fun σ' ho => by cases ho; exact hσ'⟩
  | _, _, _, _, .cmd (c := .call _ _ _ _) h, _, _, _, _, _ => h.elim
  | _, _, _, _, .ite_true hg hrun, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_run hQ hrun hwf hσ hA.2.1 hc.1
    rw [Statement_subst_ite]
    exact ⟨evs', .ite_true (LExpr.denoteEval_applyTypeSubst hQ hg) h', hr, fun σ' ho => by
      have := BigStep.Outcome.proj_store _ _ ▸
        StoreHasTyping.projectStore hσ (BigStep.brun_storeHasTyping hrun hwf hσ)
      rw [ho] at this; exact this⟩
  | _, _, _, _, .ite_false hg hrun, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_run hQ hrun hwf hσ hA.2.2 hc.2
    rw [Statement_subst_ite]
    exact ⟨evs', .ite_false (LExpr.denoteEval_applyTypeSubst hQ hg) h', hr, fun σ' ho => by
      have := BigStep.Outcome.proj_store _ _ ▸
        StoreHasTyping.projectStore hσ (BigStep.brun_storeHasTyping hrun hwf hσ)
      rw [ho] at this; exact this⟩
  | _, _, _, _, .ite_nondet_true hrun, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_run hQ hrun hwf hσ hA.2.1 hc.1
    rw [Statement_subst_ite]
    exact ⟨evs', .ite_nondet_true h', hr, fun σ' ho => by
      have := BigStep.Outcome.proj_store _ _ ▸
        StoreHasTyping.projectStore hσ (BigStep.brun_storeHasTyping hrun hwf hσ)
      rw [ho] at this; exact this⟩
  | _, _, _, _, .ite_nondet_false hrun, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_run hQ hrun hwf hσ hA.2.2 hc.2
    rw [Statement_subst_ite]
    exact ⟨evs', .ite_nondet_false h', hr, fun σ' ho => by
      have := BigStep.Outcome.proj_store _ _ ▸
        StoreHasTyping.projectStore hσ (BigStep.brun_storeHasTyping hrun hwf hσ)
      rw [ho] at this; exact this⟩
  | _, _, _, _, .block hrun, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_run hQ hrun hwf hσ hA hc
    rw [Statement_subst_block]
    exact ⟨evs', .block h', hr, fun σ' ho => by
      rw [show σ' = (BigStep.Outcome.normal σ').store from rfl, ← ho]
      exact BigStep.Outcome.block_store _ _ _ ▸ StoreHasTyping.projectStore hσ
        (BigStep.brun_storeHasTyping hrun hwf hσ)⟩
  | _, _, _, _, .exit, _, _, hσ, _, _ => by
    rw [Statement_subst_exit]; exact ⟨[], .exit, .nil, fun _ ho => by cases ho⟩
  | _, _, _, _, .typeDecl, _, _, hσ, _, _ => by
    rw [Statement_subst_typeDecl]; exact ⟨[], .typeDecl, .nil, fun _ ho => by cases ho; exact hσ⟩
  | _, _, _, _, .loop_exit hg, _, _, hσ, _, _ => by
    rw [Statement_subst_loop]
    exact ⟨[], .loop_exit ((guard_sim hQ).2 hg), .nil, fun _ ho => by cases ho; exact hσ⟩
  | _, _, _, _, .loop_iter hg hbody hrest, _, hwf, hσ, hA, hc => by
    obtain ⟨e1, h1', r1⟩ := sim_run hQ hbody hwf hσ hA.2.2.2 hc.2.2
    have hσ1 := StoreHasTyping.projectStore hσ (BigStep.brun_storeHasTyping hbody hwf hσ)
    obtain ⟨e2, h2', r2, hpost⟩ := sim_runS hQ hrest
      (BigStep.WellFormedStore.proj (BigStep.brun_typed hbody hwf).1) hσ1 hA hc
    rw [Statement_subst_loop] at h2' ⊢
    exact ⟨e1 ++ e2, .loop_iter ((guard_sim hQ).1 hg) h1' h2', r1.append r2, hpost⟩
  | _, _, _, _, .loop_break hg hbody, _, _, _, hA, hc => by
    obtain ⟨e1, h1', r1⟩ := sim_run hQ hbody ‹_› ‹_› hA.2.2.2 hc.2.2
    rw [Statement_subst_loop]
    exact ⟨e1, .loop_break ((guard_sim hQ).1 hg) h1', r1, fun _ ho => by cases ho⟩
end

mutual
/-- **A reach of a statement list, replayed after the substitution**: `sim_run` for a run that
    stops right after a command emitting events. -/
private theorem sim_reach {F : Expression.Factory} (hQ : ReadsAsOpaque S F) :
    ∀ {ss : List Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)},
    BigStep.BReach F ss σ evs →
    ∀ {Γ : VarTyping Expression}, WellFormedStore σ F → StoreHasTyping F σ Γ →
    Block.fvarTypesWellAnnotated Γ ss → Block.condsTyped CondTyped ss →
    ∃ evs', BigStep.BReach F (ss.map (Core.Statement.Statement.subst S)) σ evs' ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs'
  | _, _, _, .here h, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_reachS hQ h hwf hσ hA.1 hc.1
    exact ⟨evs', .here h', hr⟩
  | _, _, _, .later h1 h2, _, hwf, hσ, hA, hc => by
    obtain ⟨e1, h1', r1, hσ1⟩ := sim_runS hQ h1 hwf hσ hA.1 hc.1
    obtain ⟨e2, h2', r2⟩ :=
      sim_reach hQ h2 (BigStep.brunS_typed h1 hwf).1 (hσ1 _ rfl) hA.2 hc.2
    exact ⟨e1 ++ e2, .later h1' h2', r1.append r2⟩

/-- **A reach of a statement, replayed after the substitution**: `sim_reach` for one
    statement. -/
private theorem sim_reachS {F : Expression.Factory} (hQ : ReadsAsOpaque S F) :
    ∀ {s : Statement} {σ : SemanticStore Expression} {evs : List (Event Expression)},
    BigStep.BReachS F s σ evs →
    ∀ {Γ : VarTyping Expression}, WellFormedStore σ F → StoreHasTyping F σ Γ →
    Stmt.fvarTypesWellAnnotated Γ s → Stmt.condsTyped CondTyped s →
    ∃ evs', BigStep.BReachS F (Core.Statement.Statement.subst S s) σ evs' ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs'
  | _, _, _, .cmd (c := .cmd c) h hne, _, _, hσ, hA, hc => by
    obtain ⟨evs', h', hr, -⟩ := cmd_sim hQ hσ hA hc h
    have hne' : evs' ≠ [] := fun h0 => hne (by subst h0; cases hr; rfl)
    rw [Statement_subst_cmd]
    exact ⟨evs', .cmd h' hne', hr⟩
  | _, _, _, .cmd (c := .call _ _ _ _) h _, _, _, _, _, _ => h.elim
  | _, _, _, .ite_true hg h, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_reach hQ h hwf hσ hA.2.1 hc.1
    rw [Statement_subst_ite]
    exact ⟨evs', .ite_true (LExpr.denoteEval_applyTypeSubst hQ hg) h', hr⟩
  | _, _, _, .ite_false hg h, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_reach hQ h hwf hσ hA.2.2 hc.2
    rw [Statement_subst_ite]
    exact ⟨evs', .ite_false (LExpr.denoteEval_applyTypeSubst hQ hg) h', hr⟩
  | _, _, _, .ite_nondet_true h, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_reach hQ h hwf hσ hA.2.1 hc.1
    rw [Statement_subst_ite]
    exact ⟨evs', .ite_nondet_true h', hr⟩
  | _, _, _, .ite_nondet_false h, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_reach hQ h hwf hσ hA.2.2 hc.2
    rw [Statement_subst_ite]
    exact ⟨evs', .ite_nondet_false h', hr⟩
  | _, _, _, .block h, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_reach hQ h hwf hσ hA hc
    rw [Statement_subst_block]
    exact ⟨evs', .block h', hr⟩
  | _, _, _, .loop_here hg h, _, hwf, hσ, hA, hc => by
    obtain ⟨evs', h', hr⟩ := sim_reach hQ h hwf hσ hA.2.2.2 hc.2.2
    rw [Statement_subst_loop]
    exact ⟨evs', .loop_here ((guard_sim hQ).1 hg) h', hr⟩
  | _, _, _, .loop_later hg hbody hrest, _, hwf, hσ, hA, hc => by
    obtain ⟨e1, h1', r1⟩ := sim_run hQ hbody hwf hσ hA.2.2.2 hc.2.2
    have hσ1 := StoreHasTyping.projectStore hσ (BigStep.brun_storeHasTyping hbody hwf hσ)
    obtain ⟨e2, h2', r2⟩ := sim_reachS hQ hrest
      (BigStep.WellFormedStore.proj (BigStep.brun_typed hbody hwf).1) hσ1 hA hc
    rw [Statement_subst_loop] at h2' ⊢
    exact ⟨e1 ++ e2, .loop_later ((guard_sim hQ).1 hg) h1' h2', r1.append r2⟩
end

/-- **A run of a statement list after a type substitution.**  When the model of `F` reads each
    type variable `S` replaces as the sort of its replacement, a run of a list whose conditions
    are typed under their own annotations, from a store of values conforming to a typing `Γ`
    the list's annotations agree with, has a run of the substituted list from the same store
    with the same outcome, whose events correspond one by one (`Event.WeakensAssume
    evalInterp`: each assertion and cover holds exactly when the source's does, each assumption
    whenever the source's does). -/
theorem subst_run_rel {F : Expression.Factory} {ss : List Statement}
    {σ : SemanticStore Expression} {evs : List (Event Expression)}
    {o : BigStep.Outcome Expression} {Γ : VarTyping Expression}
    (hQ : ∀ a t, S.find? a = some t → LMonoTy.substTyVars F.tyVarVal t = F.tyVarVal a)
    (hwf : WellFormedStore σ F) (hσ : StoreHasTyping F σ Γ)
    (hA : Block.fvarTypesWellAnnotated Γ ss)
    (hc : Block.condsTyped (fun e ty => Expression.HasType (Expression.annotationTyping e) e ty)
      ss)
    (h : BigStep.BRun F ss σ evs o) :
    ∃ evs', BigStep.BRun F (ss.map (Core.Statement.Statement.subst S)) σ evs' o ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs' :=
  sim_run hQ h hwf hσ hA hc

/-- **A reach of a statement list after a type substitution**: `subst_run_rel` for reaches. -/
theorem subst_reach_rel {F : Expression.Factory} {ss : List Statement}
    {σ : SemanticStore Expression} {evs : List (Event Expression)} {Γ : VarTyping Expression}
    (hQ : ∀ a t, S.find? a = some t → LMonoTy.substTyVars F.tyVarVal t = F.tyVarVal a)
    (hwf : WellFormedStore σ F) (hσ : StoreHasTyping F σ Γ)
    (hA : Block.fvarTypesWellAnnotated Γ ss)
    (hc : Block.condsTyped (fun e ty => Expression.HasType (Expression.annotationTyping e) e ty)
      ss)
    (h : BigStep.BReach F ss σ evs) :
    ∃ evs', BigStep.BReach F (ss.map (Core.Statement.Statement.subst S)) σ evs' ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs' :=
  sim_reach hQ h hwf hσ hA hc

end Sim

/-! ## Runs in a model read through an opaque-type substitution

Two instances of one statement list `ss`, `ss.map (Statement.subst S_t)` and
`ss.map (Statement.subst S_s)`, run alike when the first runs in a model read through an
opaque-type substitution `σ` (`Lambda.Interp.substOpaque`) of the model the second runs in, and
reading a type variable instantiated by `S_t` and substituting gives its reading instantiated by
`S_s` (`PB`). Stores correspond (`Lambda.ValStore.PullsBack`): each value of the second has the
substituted sort of the value of the first and holds the same element. -/

section Pullback

variable {σ : OpaqueTypeSubst} {hσ : σ.AvoidsBuiltins} {S_t S_s : Subst}
  {Ft Fs : Expression.Factory} {Typ : Expression.Expr → Expression.Ty → Prop}

/-- The model of `Ft` is that of `Fs` read through `σ`; reading a type variable instantiated by
    `S_t` under `Ft` and substituting gives its reading instantiated by `S_s` under `Fs`; and `S_t`
    instantiates the type variables `S_s` does, each at a ground type. -/
private structure PB (hσ : σ.AvoidsBuiltins) (S_t S_s : Subst) (Ft Fs : Expression.Factory) :
    Prop where
  tc : Ft.model.tcInterp = Fs.model.tcInterp.substOpaque σ
  op : HEq Ft.model.opInterp (Fs.model.opInterp.substOpaque hσ)
  vt : ∀ x, (match S_t.find? x with
      | some t => LMonoTy.substTyVars Ft.tyVarVal t | none => Ft.tyVarVal x).substOpaque σ =
    (match S_s.find? x with
      | some t => LMonoTy.substTyVars Fs.tyVarVal t | none => Fs.tyVarVal x)
  dom : ∀ x, S_t.find? x = none → S_s.find? x = none
  ground : ∀ x t, S_t.find? x = some t → t.IsGround

/-- An expression typed under its own annotations, possibly at a type with type variables, that
    `σ` leaves alone and whose constants keep their datatype sorts under `σ`. -/
private abbrev PTyped (σ : OpaqueTypeSubst) (e : Expression.Expr) (ty : Expression.Ty) : Prop :=
  ∃ τ, ty = .forAll [] τ ∧ e.HasTypeA [] τ ∧ e.substOpaque σ = e ∧
    ∀ c ∈ e.getConsts, c.dataSortsKept σ = true

/-- In a store conforming to the instance by `S` of a typing its annotations agree with, a
    typed expression has each free-variable occurrence annotated, and the store holds there a
    value whose sort is the instance of the annotation. -/
private theorem ann_of_typing {F : Expression.Factory} {S : Subst}
    {σ' : SemanticStore Expression} {Γ : VarTyping Expression} {e : Expression.Expr}
    {τ : LMonoTy} (hσ' : StoreHasTyping F σ' (substTyping S Γ))
    (hA : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e)) (hτ : e.HasTypeA [] τ) :
    ∀ x ty?, (x, ty?) ∈ e.freeVars → ∃ ty, ty? = some ty ∧
      (Lambda.ValStore.ann (T := CoreLParams) σ') x = some (ty.subst S) := by
  intro x ty? hx
  obtain ⟨ty, rfl⟩ := Option.isSome_iff_exists.mp (hτ.freeVars_annotated x ty? hx)
  have hΓ : Γ x = some (.forAll [] ty) := hA x _ (by
    simp only [HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap]
    exact ⟨(x, some ty), hx, rfl⟩)
  obtain ⟨v, hv, -, hmono⟩ := hσ' x (.forAll [] (ty.subst S))
    (by simp [substTyping, hΓ, LTy.subst, LTy.subst.go])
  simp only [LTy.toMonoType?, Option.some.injEq] at hmono
  exact ⟨ty, rfl, by simp [Lambda.ValStore.ann, hv, hmono]⟩

/-- An instance of a typed expression at a ground instance of its type evaluates, in a store of
    values conforming to the instance of a typing its annotations agree with, to a value of the
    instance of its type. -/
private theorem eval_inst {F : Expression.Factory} {S : Subst} {σ' : SemanticStore Expression}
    {Γ : VarTyping Expression} {e : Expression.Expr} {τ : LMonoTy}
    (hwf : WellFormedStore σ' F) (hσ' : StoreHasTyping F σ' (substTyping S Γ))
    (hA : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e)) (hτ : e.HasTypeA [] τ)
    (hg : (τ.subst S).IsGround) :
    ∃ v, Expression.eval F σ' (e.applyTypeSubst S) = some v ∧
      HasVal.valueOfTy F v (.forAll [] (τ.subst S)) := by
  obtain ⟨v, hv, htc, hsort⟩ := LExpr.denoteEval_applyTypeSubst_of_typed (M := F) hτ hg
    (ann_of_typing hσ' hA hτ) (fun x v hx => hwf x v hx)
  exact ⟨v, hv, htc, by simp [LTy.toMonoType?, hsort]⟩

/-- **An instance of a typed expression evaluating in the second world has a corresponding value
    in the first**, in corresponding stores conforming to the instances of a typing its
    annotations agree with. -/
private theorem eval_sim (hP : PB hσ S_t S_s Ft Fs) {σt σs : SemanticStore Expression}
    (hst : ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs)
    (hwft : WellFormedStore σt Ft)
    {Γ : VarTyping Expression} (hσt : StoreHasTyping Ft σt (substTyping S_t Γ))
    (hσs : StoreHasTyping Fs σs (substTyping S_s Γ)) {e : Expression.Expr}
    (hA : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e)) {ty : Expression.Ty}
    (he : PTyped σ e ty) {v : Expression.Val}
    (hs : Expression.eval Fs σs (e.applyTypeSubst S_s) = some v) :
    ∃ w, Expression.eval Ft σt (e.applyTypeSubst S_t) = some w ∧
      HasVal.valueOfTy Ft w (LTy.subst S_t ty) ∧
      SemValue.PullsBack σ Fs.model.tcInterp w v := by
  obtain ⟨τ, rfl, hτ, hfix, hk⟩ := he
  obtain ⟨hgs, -⟩ := LExpr.denoteEval_applyTypeSubst_isGround hτ (ann_of_typing hσs hA hτ) hs
  obtain ⟨w, hw, hwty⟩ := eval_inst hwft hσt hA hτ
    (LMonoTy.subst_isGround_of_dom hgs hP.dom hP.ground)
  exact ⟨w, hw, hwty, LExpr.denoteEval_pullBack hσ hP.tc hP.op hP.vt hst hτ hfix hk
    (ann_of_typing hσt hA hτ) (ann_of_typing hσs hA hτ) hw hs⟩

/-- **A Boolean condition evaluates to `true` (to `false`) in the first world exactly when it
    does in the second**, in corresponding stores conforming to the instances of a typing its
    annotations agree with. -/
private theorem cond_iff (hP : PB hσ S_t S_s Ft Fs) {σt σs : SemanticStore Expression}
    (hst : ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs)
    (hwft : WellFormedStore σt Ft)
    (hwfs : WellFormedStore σs Fs)
    {Γ : VarTyping Expression} (hσt : StoreHasTyping Ft σt (substTyping S_t Γ))
    (hσs : StoreHasTyping Fs σs (substTyping S_s Γ)) {e : Expression.Expr}
    (hA : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e))
    (he : PTyped σ e HasBool.boolTy) (b : Bool) :
    Expression.eval Ft σt (e.applyTypeSubst S_t) = some (SemValue.ofBool Ft.model.tcInterp b) ↔
      Expression.eval Fs σs (e.applyTypeSubst S_s) =
        some (SemValue.ofBool Fs.model.tcInterp b) := by
  obtain ⟨τ, hτeq, hτ, -, -⟩ := id he
  obtain rfl : τ = .bool := by
    simp only [HasBool.boolTy, LTy.forAll.injEq, true_and] at hτeq; exact hτeq.symm
  have hgb : (LMonoTy.bool.subst S_s).IsGround := by
    rw [LMonoTy.subst_bool]; rfl
  obtain ⟨v, hv, -⟩ := eval_inst hwfs hσs hA hτ hgb
  obtain ⟨w, hw, hwty, hwv⟩ := eval_sim hP hst hwft hσt hσs hA he hv
  have hws : w.sort = .bool := by
    obtain ⟨-, hm⟩ := hwty
    simp only [hτeq, LTy.subst, LTy.subst.go, LMonoTy.subst_bool, LTy.toMonoType?,
      Option.some.injEq] at hm
    exact LSort.toMonoTy_injective hm.symm
  rw [hw, hv, hP.tc]
  simp only [Option.some.injEq]
  exact hwv.ofBool_iff hσ hws b

/-- `substTyping` of an extended typing. -/
private theorem substTyping_extend_one (S : Subst) (Γ : VarTyping Expression)
    (x : Expression.Ident) (ty : Expression.Ty) :
    substTyping S (Γ.extend [(x, ty)]) = (substTyping S Γ).extend [(x, LTy.subst S ty)] :=
  substTyping_extend (S := S) Γ [(x, ty)]

/-- The value of a declared type in the first world, made from a value of its instance in the
    second. -/
private theorem exists_pullBack_value (hP : PB hσ S_t S_s Ft Fs) {τ : LMonoTy}
    (hτ : τ.substOpaque σ = τ) {v : Expression.Val}
    (hv : HasVal.valueOfTy Fs v (.forAll [] (τ.subst S_s))) :
    ∃ w, HasVal.valueOfTy Ft w (.forAll [] (τ.subst S_t)) ∧
      SemValue.PullsBack σ Fs.model.tcInterp w v := by
  obtain ⟨hvtc, hvs⟩ := hv
  simp only [LTy.toMonoType?, Option.some.injEq] at hvs
  have hgs : (τ.subst S_s).IsGround := by rw [hvs]; exact LSort.toMonoTy_isGround _
  have hgt := LMonoTy.subst_isGround_of_dom hgs hP.dom hP.ground
  let st := LMonoTy.substTyVars Ft.tyVarVal (τ.subst S_t)
  have hst : st.substOpaque σ = v.sort := by
    rw [LMonoTy.substTyVars_subst_pullBack hP.vt hτ, hvs, LSort.toMonoTy_substTyVars]
  have hcast : SortDenote v.tc v.sort = SortDenote Ft.model.tcInterp st := by
    rw [hP.tc, SortDenote_substOpaque hσ, hst, hvtc]
  refine ⟨⟨Ft.model.tcInterp, st, cast hcast v.val⟩, ⟨rfl, ?_⟩,
    ⟨hP.tc, hvtc, hst.symm, cast_heq _ _⟩⟩
  simp only [LTy.toMonoType?, Option.some.injEq]
  show _ = (LMonoTy.substTyVars Ft.tyVarVal (τ.subst S_t)).toMonoTy
  rw [hgt.substTyVars_eq Ft.tyVarVal refTyVarVal]
  exact hgt.symm

/-- The value of the sort a stored value has in the first world, made from a value of the sort
    of the corresponding stored value in the second. -/
private theorem exists_pullBack_value_at {tc : TyConstrInterp} {w₀ v₀ v : Expression.Val}
    (h₀ : SemValue.PullsBack σ tc w₀ v₀) (hσ' : σ.AvoidsBuiltins) (hv : v.tc = tc)
    (hs : v.sort = v₀.sort) :
    ∃ w, w.tc = w₀.tc ∧ w.sort = w₀.sort ∧ SemValue.PullsBack σ tc w v := by
  obtain ⟨h1, -, h3, -⟩ := h₀
  have hcast : SortDenote v.tc v.sort = SortDenote w₀.tc w₀.sort := by
    rw [h1, SortDenote_substOpaque hσ', hs, h3, hv]
  exact ⟨⟨w₀.tc, w₀.sort, cast hcast v.val⟩, rfl, rfl, h1, hv, hs.trans h3, cast_heq _ _⟩

/-- **A command run, replayed in the first world**: from corresponding stores conforming to the
    instances of a typing `Γ` the command's annotations agree with, a run of the second
    instance of a command whose conditions and right-hand sides are typed (`PTyped`) and whose
    declared type `σ` leaves alone has a run of the first, to corresponding stores conforming to
    the instances of `Γ` extended by the command's definition, with corresponding events. -/
private theorem cmd_psim (hP : PB hσ S_t S_s Ft Fs) (hTyp : ∀ e ty, Typ e ty → PTyped σ e ty)
    {σt σs σs' : SemanticStore Expression}
    {c : Cmd Expression} {evs : List (Event Expression)} {Γ : VarTyping Expression}
    (hst : ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs)
    (hwft : WellFormedStore σt Ft) (hwfs : WellFormedStore σs Fs)
    (hσt : StoreHasTyping Ft σt (substTyping S_t Γ))
    (hσs : StoreHasTyping Fs σs (substTyping S_s Γ))
    (hA : Γ.annotates (Cmd.getTypedVars c)) (hc : CmdExt.condsTyped Typ (.cmd c))
    (hr : CmdExt.rhsTyped Typ Γ (.cmd c))
    (hdecl : ∀ ty ∈ (Cmd.typedDefinedVars c).map Prod.snd,
      ∃ τ, ty = .forAll [] τ ∧ τ.substOpaque σ = τ)
    (h : EvalCmdE Expression Fs σs (Core.Statement.Cmd.subst S_s c) σs' evs) :
    ∃ σt' evs', EvalCmdE Expression Ft σt (Core.Statement.Cmd.subst S_t c) σt' evs' ∧
      ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt' σs' ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs' ∧
      StoreHasTyping Ft σt' (substTyping S_t (Γ.extend (Cmd.typedDefinedVars c))) ∧
      StoreHasTyping Fs σs' (substTyping S_s (Γ.extend (Cmd.typedDefinedVars c))) := by
  have hvar := coreEvaluator_WellFormedSemanticEvalVar Ft
  cases c with
  | init x ty rhs md =>
    obtain ⟨τ, rfl, hτσ⟩ := hdecl ty (by simp [Cmd.typedDefinedVars])
    simp only [Cmd.typedDefinedVars]
    -- the new value of `x` in the first world
    have key : ∀ v, InitState Expression σs x v σs' →
        HasVal.valueOfTy Fs v (LTy.subst S_s (.forAll [] τ)) →
        ∀ w, HasVal.valueOfTy Ft w (LTy.subst S_t (.forAll [] τ)) →
        SemValue.PullsBack σ Fs.model.tcInterp w v →
        ∃ σt', InitState Expression σt x w σt' ∧
          ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt' σs' ∧
          StoreHasTyping Ft σt' (substTyping S_t (Γ.extend [(x, .forAll [] τ)])) ∧
          StoreHasTyping Fs σs' (substTyping S_s (Γ.extend [(x, .forAll [] τ)])) := by
      intro v ⟨h0, h1, hfr⟩ hvty w hwty hwv
      let σt' : SemanticStore Expression := fun y => if y = x then some w else σt y
      have ht0 : σt x = none := by
        have := hst.isSome_eq x; rw [h0] at this; simpa using this
      have ht1 : σt' x = some w := by simp [σt']
      have htfr : ∀ y, x ≠ y → σt' y = σt y := fun y hy => by simp [σt', Ne.symm hy]
      rw [substTyping_extend_one, substTyping_extend_one]
      exact ⟨σt', ⟨ht0, ht1, htfr⟩, hst.update hwv ht1 htfr h1 hfr,
        Imperative.DefInline.storeHasTyping_init hσt ht1 htfr hwty,
        Imperative.DefInline.storeHasTyping_init hσs h1 hfr hvty⟩
    cases rhs with
    | det e =>
      simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet,
        ExprOrNondet.map] at h ⊢
      cases h with
      | eval_init hev hinit hty _ =>
        obtain ⟨w, hw, hwty, hwv⟩ := eval_sim hP hst hwft hσt hσs hA (hTyp _ _ hr) hev
        obtain ⟨σt', hinit', hrel, h1, h2⟩ := key _ hinit hty w hwty hwv
        exact ⟨σt', [], .eval_init hw hinit' hwty hvar, hrel, .nil, h1, h2⟩
    | nondet =>
      simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet,
        ExprOrNondet.map] at h ⊢
      cases h with
      | eval_init_unconstrained hinit hty _ =>
        obtain ⟨w, hwty, hwv⟩ := exists_pullBack_value hP hτσ hty
        obtain ⟨σt', hinit', hrel, h1, h2⟩ := key _ hinit hty w hwty hwv
        exact ⟨σt', [], .eval_init_unconstrained hinit' hwty hvar, hrel, .nil, h1, h2⟩
  | set x rhs md =>
    simp only [Cmd.typedDefinedVars]
    -- the new value of `x` in the first world
    have key : ∀ v, UpdateState Expression σs x v σs' →
        HasVal.valueOfStoredTy (P := Expression) Fs σs x v →
        ∀ w, HasVal.valueOfStoredTy (P := Expression) Ft σt x w →
        SemValue.PullsBack σ Fs.model.tcInterp w v →
        ∃ σt', UpdateState Expression σt x w σt' ∧
          ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt' σs' ∧
          StoreHasTyping Ft σt' (fun y => substTyping S_t Γ y) ∧
          StoreHasTyping Fs σs' (fun y => substTyping S_s Γ y) := by
      intro v hupd hstored w hstored' hwv
      obtain ⟨h1, h2, hfr⟩ := hupd
      obtain ⟨w₀, hw₀, hw₀'⟩ := hst.of_some h1
      let σt' : SemanticStore Expression := fun y => if y = x then some w else σt y
      have ht1 : σt' x = some w := by simp [σt']
      have htfr : ∀ y, x ≠ y → σt' y = σt y := fun y hy => by simp [σt', Ne.symm hy]
      have hupd' : UpdateState Expression σt x w σt' := ⟨hw₀, ht1, htfr⟩
      exact ⟨σt', hupd', hst.update hwv ht1 htfr h2 hfr,
        fun y t hy => UpdateState_typedAt hupd' hstored' (hσt y t hy),
        fun y t hy => UpdateState_typedAt ⟨h1, h2, hfr⟩ hstored (hσs y t hy)⟩
    cases rhs with
    | det e =>
      simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet,
        ExprOrNondet.map] at h ⊢
      cases h with
      | eval_set hev hupd hstored _ =>
        obtain ⟨T₀, hΓx, hT₀⟩ := hr
        obtain ⟨w, hw, hwty, hwv⟩ := eval_sim hP hst hwft hσt hσs hA (hTyp _ _ hT₀) hev
        obtain ⟨h1, -, -⟩ := id hupd
        obtain ⟨w₀, hw₀, -⟩ := hst.of_some h1
        obtain ⟨p, hp, hpty⟩ := hσt x (LTy.subst S_t T₀) (by simp [substTyping, hΓx])
        rw [hw₀] at hp; cases hp
        obtain ⟨σt', hupd', hrel, h1, h2⟩ := key _ hupd hstored w ⟨w₀, _, hw₀, hpty, hwty⟩ hwv
        exact ⟨σt', [], .eval_set hw hupd' ⟨w₀, _, hw₀, hpty, hwty⟩ hvar, hrel, .nil, h1, h2⟩
    | nondet =>
      simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet,
        ExprOrNondet.map] at h ⊢
      cases h with
      | eval_set_nondet hupd hstored _ =>
        obtain ⟨h1, -, -⟩ := id hupd
        obtain ⟨w₀, hw₀, hw₀v₀⟩ := hst.of_some h1
        obtain ⟨p, ty, hp, hpty, hvty⟩ := id hstored
        rw [h1] at hp; cases hp
        have hvs := LSort.toMonoTy_injective (Option.some.inj (hvty.2.symm.trans hpty.2))
        obtain ⟨w, hwtc, hws, hwv⟩ := exists_pullBack_value_at hw₀v₀ hσ hvty.1 hvs
        have hw₀tc : w₀.tc = Ft.model.tcInterp := hwft x w₀ hw₀
        have hstored' : HasVal.valueOfStoredTy (P := Expression) Ft σt x w :=
          ⟨w₀, .forAll [] w₀.sort.toMonoTy, hw₀, ⟨hw₀tc, rfl⟩, ⟨hwtc.trans hw₀tc, by rw [hws]; rfl⟩⟩
        obtain ⟨σt', hupd', hrel, h1, h2⟩ := key _ hupd hstored w hstored' hwv
        exact ⟨σt', [], .eval_set_nondet hupd' hstored' hvar, hrel, .nil, h1, h2⟩
  | assert l e md =>
    simp only [Core.Statement.Cmd.subst, Cmd.typedDefinedVars] at h ⊢
    cases h with
    | eval_assert =>
      refine ⟨σt, _, .eval_assert, hst, .cons ⟨rfl, rfl, fun _ => ?_⟩ .nil, ?_, ?_⟩
      · exact (cond_iff hP hst hwft hwfs hσt hσs hA (hTyp _ _ hc) true).symm
      · exact hσt
      · exact hσs
  | assume l e md =>
    simp only [Core.Statement.Cmd.subst, Cmd.typedDefinedVars] at h ⊢
    cases h with
    | eval_assume =>
      refine ⟨σt, _, .eval_assume, hst, .cons ⟨rfl, rfl, fun _ => ?_⟩ .nil, ?_, ?_⟩
      · exact (cond_iff hP hst hwft hwfs hσt hσs hA (hTyp _ _ hc) true).mpr
      · exact hσt
      · exact hσs
  | cover l e md =>
    simp only [Core.Statement.Cmd.subst, Cmd.typedDefinedVars] at h ⊢
    cases h with
    | eval_cover =>
      refine ⟨σt, _, .eval_cover, hst, .cons ⟨rfl, rfl, fun _ => ?_⟩ .nil, ?_, ?_⟩
      · exact (cond_iff hP hst hwft hwfs hσt hσs hA (hTyp _ _ hc) true).symm
      · exact hσt
      · exact hσs

section Inv
variable {S : Subst}

/-- The substituted statements of each shape come from statements of that shape. -/
private theorem subst_inv_cmd {s : Statement} {c' : Command}
    (h : Core.Statement.Statement.subst S s = .cmd c') :
    ∃ c, s = .cmd c ∧ c' = Core.Statement.Command.subst S c := by
  cases s with
  | cmd c => rw [Statement_subst_cmd] at h; exact ⟨c, rfl, (Stmt.cmd.inj h).symm⟩
  | block => rw [Statement_subst_block] at h; cases h
  | ite => rw [Statement_subst_ite] at h; cases h
  | loop => rw [Statement_subst_loop] at h; cases h
  | exit => rw [Statement_subst_exit] at h; cases h
  | typeDecl => rw [Statement_subst_typeDecl] at h; cases h

/-- A statement whose substitution is a block is a block with the same label and metadata, whose
    body substitutes to the block's body. -/
private theorem subst_inv_block {s : Statement} {l : String} {ss' : List Statement}
    {md : MetaData Expression}
    (h : Core.Statement.Statement.subst S s = .block l ss' md) :
    ∃ ss, s = .block l ss md ∧ ss' = ss.map (Core.Statement.Statement.subst S) := by
  cases s with
  | block l ss md =>
    rw [Statement_subst_block] at h
    obtain ⟨rfl, rfl, rfl⟩ := Stmt.block.inj h
    exact ⟨ss, rfl, rfl⟩
  | cmd => rw [Statement_subst_cmd] at h; cases h
  | ite => rw [Statement_subst_ite] at h; cases h
  | loop => rw [Statement_subst_loop] at h; cases h
  | exit => rw [Statement_subst_exit] at h; cases h
  | typeDecl => rw [Statement_subst_typeDecl] at h; cases h

/-- A statement whose substitution is an `ite` is an `ite` whose guard and branches substitute to
    the `ite`'s. -/
private theorem subst_inv_ite {s : Statement} {g' : ExprOrNondet Expression}
    {tss' ess' : List Statement} {md : MetaData Expression}
    (h : Core.Statement.Statement.subst S s = .ite g' tss' ess' md) :
    ∃ g tss ess, s = .ite g tss ess md ∧ g' = g.map (LExpr.applyTypeSubst · S) ∧
      tss' = tss.map (Core.Statement.Statement.subst S) ∧
      ess' = ess.map (Core.Statement.Statement.subst S) := by
  cases s with
  | ite g tss ess md =>
    rw [Statement_subst_ite] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Stmt.ite.inj h
    exact ⟨g, tss, ess, rfl, rfl, rfl, rfl⟩
  | cmd => rw [Statement_subst_cmd] at h; cases h
  | block => rw [Statement_subst_block] at h; cases h
  | loop => rw [Statement_subst_loop] at h; cases h
  | exit => rw [Statement_subst_exit] at h; cases h
  | typeDecl => rw [Statement_subst_typeDecl] at h; cases h

/-- A statement whose substitution is a loop is a loop whose guard, measure, invariants and body
    substitute to the loop's. -/
private theorem subst_inv_loop {s : Statement} {g' : ExprOrNondet Expression}
    {m' : Option Expression.Expr} {i' : List (String × Expression.Expr)}
    {body' : List Statement} {md : MetaData Expression}
    (h : Core.Statement.Statement.subst S s = .loop g' m' i' body' md) :
    ∃ g m i body, s = .loop g m i body md ∧ g' = g.map (LExpr.applyTypeSubst · S) ∧
      body' = body.map (Core.Statement.Statement.subst S) ∧
      Core.Statement.Statement.subst S (.loop g m i body md) = .loop g' m' i' body' md := by
  cases s with
  | loop g m i body md =>
    have h' := h
    rw [Statement_subst_loop] at h
    obtain ⟨rfl, -, -, rfl, rfl⟩ := Stmt.loop.inj h
    exact ⟨g, m, i, body, rfl, rfl, rfl, h'⟩
  | cmd => rw [Statement_subst_cmd] at h; cases h
  | block => rw [Statement_subst_block] at h; cases h
  | ite => rw [Statement_subst_ite] at h; cases h
  | exit => rw [Statement_subst_exit] at h; cases h
  | typeDecl => rw [Statement_subst_typeDecl] at h; cases h

/-- A statement whose substitution is an `exit` is that `exit`. -/
private theorem subst_inv_exit {s : Statement} {l : String} {md : MetaData Expression}
    (h : Core.Statement.Statement.subst S s = .exit l md) : s = .exit l md := by
  cases s with
  | exit => rw [Statement_subst_exit] at h; exact h
  | cmd => rw [Statement_subst_cmd] at h; cases h
  | block => rw [Statement_subst_block] at h; cases h
  | ite => rw [Statement_subst_ite] at h; cases h
  | loop => rw [Statement_subst_loop] at h; cases h
  | typeDecl => rw [Statement_subst_typeDecl] at h; cases h

/-- A statement whose substitution is a type declaration is that type declaration. -/
private theorem subst_inv_typeDecl {s : Statement} {tc : TypeConstructor}
    {md : MetaData Expression}
    (h : Core.Statement.Statement.subst S s = .typeDecl tc md) : s = .typeDecl tc md := by
  cases s with
  | typeDecl => rw [Statement_subst_typeDecl] at h; exact h
  | cmd => rw [Statement_subst_cmd] at h; cases h
  | block => rw [Statement_subst_block] at h; cases h
  | ite => rw [Statement_subst_ite] at h; cases h
  | loop => rw [Statement_subst_loop] at h; cases h
  | exit => rw [Statement_subst_exit] at h; cases h

/-- A list whose image under `f` is a cons is a cons whose head and tail map to the cons's. -/
private theorem map_inv_cons {f : Statement → Statement} {ss : List Statement}
    {s' : Statement} {rest' : List Statement} (h : s' :: rest' = ss.map f) :
    ∃ s rest, ss = s :: rest ∧ s' = f s ∧ rest' = rest.map f := by
  cases ss with
  | nil => cases h
  | cons s rest =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ⟨s, rest, rfl, rfl, rfl⟩

end Inv

/-- Corresponding outcomes: the same way of ending, with corresponding stores. -/
private def ORel (σ : OpaqueTypeSubst) (tc : TyConstrInterp) :
    BigStep.Outcome Expression → BigStep.Outcome Expression → Prop
  | .normal a, .normal b => ValStore.PullsBack (T := CoreLParams) σ tc a b
  | .exit l a, .exit l' b => l = l' ∧ ValStore.PullsBack (T := CoreLParams) σ tc a b
  | _, _ => False

/-- Projecting corresponding stores on corresponding stores gives corresponding stores. -/
private theorem pullsBack_projectStore {tc : TyConstrInterp}
    {σt₀ σs₀ σt σs : SemanticStore Expression}
    (h₀ : ValStore.PullsBack (T := CoreLParams) σ tc σt₀ σs₀)
    (h : ValStore.PullsBack (T := CoreLParams) σ tc σt σs) :
    ValStore.PullsBack (T := CoreLParams) σ tc (projectStore σt₀ σt) (projectStore σs₀ σs) :=
  fun x => by
    simp only [Imperative.projectStore]
    rw [h₀.isSome_eq x]
    split
    · exact h x
    · exact .none

/-- Projecting corresponding outcomes onto corresponding stores keeps them corresponding. -/
private theorem ORel.proj {tc : TyConstrInterp} {σt₀ σs₀ : SemanticStore Expression}
    (h₀ : ValStore.PullsBack (T := CoreLParams) σ tc σt₀ σs₀) :
    ∀ {ot os : BigStep.Outcome Expression}, ORel σ tc ot os →
      ORel σ tc (ot.proj σt₀) (os.proj σs₀)
  | .normal _, .normal _, h => pullsBack_projectStore h₀ h
  | .exit _ _, .exit _ _, h => ⟨h.1, pullsBack_projectStore h₀ h.2⟩
  | .normal _, .exit _ _, h | .exit _ _, .normal _, h => h.elim

/-- Ending a block labeled `l` on corresponding outcomes, from corresponding stores, keeps them
    corresponding. -/
private theorem ORel.block {tc : TyConstrInterp} {σt₀ σs₀ : SemanticStore Expression}
    (l : String) (h₀ : ValStore.PullsBack (T := CoreLParams) σ tc σt₀ σs₀) :
    ∀ {ot os : BigStep.Outcome Expression}, ORel σ tc ot os →
      ORel σ tc (ot.block l σt₀) (os.block l σs₀)
  | .normal _, .normal _, h => pullsBack_projectStore h₀ h
  | .exit l₁ _, .exit l₂ _, h => by
    obtain ⟨rfl, h⟩ := h
    simp only [BigStep.Outcome.block]
    split
    · exact pullsBack_projectStore h₀ h
    · exact ⟨rfl, pullsBack_projectStore h₀ h⟩
  | .normal _, .exit _ _, h | .exit _ _, .normal _, h => h.elim

/-- A deterministic guard, typed Boolean, lets a loop enter (stop) in the first world exactly
    when it does in the second. -/
private theorem guard_psim (hP : PB hσ S_t S_s Ft Fs) (hTyp : ∀ e ty, Typ e ty → PTyped σ e ty)
    {σt σs : SemanticStore Expression}
    (hst : ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs)
    (hwft : WellFormedStore σt Ft) (hwfs : WellFormedStore σs Fs)
    {Γ : VarTyping Expression} (hσt : StoreHasTyping Ft σt (substTyping S_t Γ))
    (hσs : StoreHasTyping Fs σs (substTyping S_s Γ)) {g : ExprOrNondet Expression}
    (hA : Γ.annotates g.getTypedVars)
    (hg : ∀ e, g = .det e → Typ e HasBool.boolTy) :
    (BigStep.guardEnters Fs σs (g.map (LExpr.applyTypeSubst · S_s)) →
      BigStep.guardEnters Ft σt (g.map (LExpr.applyTypeSubst · S_t))) ∧
    (BigStep.guardExits Fs σs (g.map (LExpr.applyTypeSubst · S_s)) →
      BigStep.guardExits Ft σt (g.map (LExpr.applyTypeSubst · S_t))) := by
  cases g with
  | det e =>
    exact ⟨(cond_iff hP hst hwft hwfs hσt hσs hA (hTyp _ _ (hg e rfl)) true).mpr,
      (cond_iff hP hst hwft hwfs hσt hσs hA (hTyp _ _ (hg e rfl)) false).mpr⟩
  | nondet => exact ⟨id, id⟩

/-- The declared types of a statement list that `σ` leaves alone. -/
private abbrev DeclsFixed (σ : OpaqueTypeSubst) (ds : List (Expression.Ident × Expression.Ty)) :
    Prop :=
  ∀ p ∈ ds, ∃ τ, p.2 = .forAll [] τ ∧ τ.substOpaque σ = τ

mutual
/-- **A run of the second instance of a statement list, replayed in the first world**: from
    corresponding stores of values conforming to the instances of a typing `Γ` the list's
    annotations agree with, a run of the second instance of a list whose conditions and
    right-hand sides are typed (`PTyped`) and whose declared types `σ` leaves alone has a run
    of the first instance ending alike, in a corresponding store, with corresponding events. -/
private theorem psim_run (hP : PB hσ S_t S_s Ft Fs) (hTyp : ∀ e ty, Typ e ty → PTyped σ e ty) :
    ∀ {ss' : List Statement} {σs : SemanticStore Expression} {evs : List (Event Expression)}
      {o : BigStep.Outcome Expression}, BigStep.BRun Fs ss' σs evs o →
    ∀ {ss : List Statement}, ss' = ss.map (Core.Statement.Statement.subst S_s) →
    ∀ {Γ : VarTyping Expression} {σt : SemanticStore Expression},
    ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs →
    WellFormedStore σt Ft → WellFormedStore σs Fs →
    StoreHasTyping Ft σt (substTyping S_t Γ) → StoreHasTyping Fs σs (substTyping S_s Γ) →
    Block.fvarTypesWellAnnotated Γ ss → Block.condsTyped Typ ss →
    Block.rhsTyped Typ Γ ss → DeclsFixed σ (Block.declaredTypes ss) →
    ∃ evs' ot, BigStep.BRun Ft (ss.map (Core.Statement.Statement.subst S_t)) σt evs' ot ∧
      ORel σ Fs.model.tcInterp ot o ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs'
  | _, _, _, _, .nil, ss, hss, _, _, hst, _, _, _, _, _, _, _, _ => by
    obtain rfl : ss = [] := List.map_eq_nil_iff.mp hss.symm
    exact ⟨[], _, .nil, hst, .nil⟩
  | _, _, _, _, .cons_normal h1 h2, ss, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨s, rest, rfl, hs1, hs2⟩ := map_inv_cons hss
    have hD1 : DeclsFixed σ (Stmt.declaredTypes s) := fun p hp =>
      hD p (by simp [Block.declaredTypes, hp])
    have hD2 : DeclsFixed σ (Block.declaredTypes rest) := fun p hp =>
      hD p (by simp [Block.declaredTypes, hp])
    obtain ⟨e1, ot1, h1', ho1, r1, hty⟩ :=
      psim_runS hP hTyp h1 hs1 hst hwft hwfs hσt hσs hA.1 hc.1 hr.1 hD1
    match ot1, ho1 with
    | .normal σt1, ho1 =>
      obtain ⟨hty1, hty2⟩ := hty _ _ rfl rfl
      obtain ⟨e2, ot, h2', ho, r2⟩ := psim_run hP hTyp h2 hs2 ho1
        (BigStep.brunS_typed h1' hwft).1 (BigStep.brunS_typed h1 hwfs).1 hty1 hty2 hA.2 hc.2
        hr.2 hD2
      exact ⟨e1 ++ e2, ot, .cons_normal h1' h2', ho, r1.append r2⟩
    | .exit _ _, ho1 => exact ho1.elim
  | _, _, _, _, .cons_exit h1, ss, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨s, rest, rfl, hs1, -⟩ := map_inv_cons hss
    have hD1 : DeclsFixed σ (Stmt.declaredTypes s) := fun p hp =>
      hD p (by simp [Block.declaredTypes, hp])
    obtain ⟨e1, ot1, h1', ho1, r1, -⟩ :=
      psim_runS hP hTyp h1 hs1 hst hwft hwfs hσt hσs hA.1 hc.1 hr.1 hD1
    match ot1, ho1 with
    | .exit l σt1, ho1' =>
      obtain ⟨rfl, ho2⟩ := ho1'
      exact ⟨e1, _, .cons_exit h1', ⟨rfl, ho2⟩, r1⟩
    | .normal _, ho1 => exact ho1.elim

/-- **A run of the second instance of a statement, replayed in the first world**: `psim_run`
    for one statement; after a normal end, the stores conform to the instances of `Γ` extended
    by the statement's definitions. -/
private theorem psim_runS (hP : PB hσ S_t S_s Ft Fs) (hTyp : ∀ e ty, Typ e ty → PTyped σ e ty) :
    ∀ {s' : Statement} {σs : SemanticStore Expression} {evs : List (Event Expression)}
      {o : BigStep.Outcome Expression}, BigStep.BRunS Fs s' σs evs o →
    ∀ {s : Statement}, s' = Core.Statement.Statement.subst S_s s →
    ∀ {Γ : VarTyping Expression} {σt : SemanticStore Expression},
    ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs →
    WellFormedStore σt Ft → WellFormedStore σs Fs →
    StoreHasTyping Ft σt (substTyping S_t Γ) → StoreHasTyping Fs σs (substTyping S_s Γ) →
    Stmt.fvarTypesWellAnnotated Γ s → Stmt.condsTyped Typ s →
    Stmt.rhsTyped Typ Γ s → DeclsFixed σ (Stmt.declaredTypes s) →
    ∃ evs' ot, BigStep.BRunS Ft (Core.Statement.Statement.subst S_t s) σt evs' ot ∧
      ORel σ Fs.model.tcInterp ot o ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs' ∧
      ∀ a b, ot = .normal a → o = .normal b →
        StoreHasTyping Ft a (substTyping S_t (Γ.extend (Stmt.typedDefinedVars s))) ∧
        StoreHasTyping Fs b (substTyping S_s (Γ.extend (Stmt.typedDefinedVars s)))
  | _, _, _, _, .cmd h, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨c, rfl, rfl⟩ := subst_inv_cmd hss.symm
    cases c with
    | cmd c =>
      obtain ⟨σt', evs', h', hrel, hev, hty1, hty2⟩ :=
        cmd_psim hP hTyp hst hwft hwfs hσt hσs hA hc hr (fun ty hty => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hty; exact hD p hp) h
      rw [Statement_subst_cmd]
      exact ⟨evs', _, .cmd h', hrel, hev, fun a b ha hb => by
        cases ha; cases hb; exact ⟨hty1, hty2⟩⟩
    | call => exact h.elim
  | _, _, _, _, .ite_true hg hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨g, tss, ess, rfl, hgeq, htss, hess⟩ := subst_inv_ite hss.symm
    cases g with
    | nondet => cases hgeq
    | det e =>
      cases hgeq
      have hDt : DeclsFixed σ (Block.declaredTypes tss) := fun p hp =>
        hD p (by simp [Stmt.declaredTypes, hp])
      obtain ⟨evs', ot, h', ho, hrel⟩ := psim_run hP hTyp hrun htss hst hwft hwfs hσt hσs
        hA.2.1 hc.1 hr.2.1 hDt
      rw [Statement_subst_ite]
      refine ⟨evs', _,
        .ite_true ((cond_iff hP hst hwft hwfs hσt hσs hA.1 (hTyp _ _ hr.1) true).mpr hg) h',
        ORel.proj hst ho, hrel, fun a b ha hb => ⟨?_, ?_⟩⟩
      · have := BigStep.Outcome.proj_store _ _ ▸
          StoreHasTyping.projectStore hσt (BigStep.brun_storeHasTyping h' hwft hσt)
        rw [ha] at this; exact this
      · have := BigStep.Outcome.proj_store _ _ ▸
          StoreHasTyping.projectStore hσs (BigStep.brun_storeHasTyping hrun hwfs hσs)
        rw [hb] at this; exact this
  | _, _, _, _, .ite_false hg hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨g, tss, ess, rfl, hgeq, htss, hess⟩ := subst_inv_ite hss.symm
    cases g with
    | nondet => cases hgeq
    | det e =>
      cases hgeq
      have hDe : DeclsFixed σ (Block.declaredTypes ess) := fun p hp =>
        hD p (by simp [Stmt.declaredTypes, hp])
      obtain ⟨evs', ot, h', ho, hrel⟩ := psim_run hP hTyp hrun hess hst hwft hwfs hσt hσs
        hA.2.2 hc.2 hr.2.2 hDe
      rw [Statement_subst_ite]
      refine ⟨evs', _,
        .ite_false ((cond_iff hP hst hwft hwfs hσt hσs hA.1 (hTyp _ _ hr.1) false).mpr hg) h',
        ORel.proj hst ho, hrel, fun a b ha hb => ⟨?_, ?_⟩⟩
      · have := BigStep.Outcome.proj_store _ _ ▸
          StoreHasTyping.projectStore hσt (BigStep.brun_storeHasTyping h' hwft hσt)
        rw [ha] at this; exact this
      · have := BigStep.Outcome.proj_store _ _ ▸
          StoreHasTyping.projectStore hσs (BigStep.brun_storeHasTyping hrun hwfs hσs)
        rw [hb] at this; exact this
  | _, _, _, _, .ite_nondet_true hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr,
      hD => by
    obtain ⟨g, tss, ess, rfl, hgeq, htss, hess⟩ := subst_inv_ite hss.symm
    cases g with
    | det => cases hgeq
    | nondet =>
      have hDt : DeclsFixed σ (Block.declaredTypes tss) := fun p hp =>
        hD p (by simp [Stmt.declaredTypes, hp])
      obtain ⟨evs', ot, h', ho, hrel⟩ := psim_run hP hTyp hrun htss hst hwft hwfs hσt hσs
        hA.2.1 hc.1 hr.2.1 hDt
      rw [Statement_subst_ite]
      refine ⟨evs', _, .ite_nondet_true h', ORel.proj hst ho, hrel, fun a b ha hb => ⟨?_, ?_⟩⟩
      · have := BigStep.Outcome.proj_store _ _ ▸
          StoreHasTyping.projectStore hσt (BigStep.brun_storeHasTyping h' hwft hσt)
        rw [ha] at this; exact this
      · have := BigStep.Outcome.proj_store _ _ ▸
          StoreHasTyping.projectStore hσs (BigStep.brun_storeHasTyping hrun hwfs hσs)
        rw [hb] at this; exact this
  | _, _, _, _, .ite_nondet_false hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr,
      hD => by
    obtain ⟨g, tss, ess, rfl, hgeq, htss, hess⟩ := subst_inv_ite hss.symm
    cases g with
    | det => cases hgeq
    | nondet =>
      have hDe : DeclsFixed σ (Block.declaredTypes ess) := fun p hp =>
        hD p (by simp [Stmt.declaredTypes, hp])
      obtain ⟨evs', ot, h', ho, hrel⟩ := psim_run hP hTyp hrun hess hst hwft hwfs hσt hσs
        hA.2.2 hc.2 hr.2.2 hDe
      rw [Statement_subst_ite]
      refine ⟨evs', _, .ite_nondet_false h', ORel.proj hst ho, hrel, fun a b ha hb => ⟨?_, ?_⟩⟩
      · have := BigStep.Outcome.proj_store _ _ ▸
          StoreHasTyping.projectStore hσt (BigStep.brun_storeHasTyping h' hwft hσt)
        rw [ha] at this; exact this
      · have := BigStep.Outcome.proj_store _ _ ▸
          StoreHasTyping.projectStore hσs (BigStep.brun_storeHasTyping hrun hwfs hσs)
        rw [hb] at this; exact this
  | _, _, _, _, .block hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨ss, rfl, hss'⟩ := subst_inv_block hss.symm
    obtain ⟨evs', ot, h', ho, hrel⟩ := psim_run hP hTyp hrun hss' hst hwft hwfs hσt hσs hA hc hr hD
    rw [Statement_subst_block]
    refine ⟨evs', _, .block h', ORel.block _ hst ho, hrel, fun a b ha hb => ⟨?_, ?_⟩⟩
    · rw [show a = (BigStep.Outcome.normal a).store from rfl, ← ha]
      exact BigStep.Outcome.block_store _ _ _ ▸ StoreHasTyping.projectStore hσt
        (BigStep.brun_storeHasTyping h' hwft hσt)
    · rw [show b = (BigStep.Outcome.normal b).store from rfl, ← hb]
      exact BigStep.Outcome.block_store _ _ _ ▸ StoreHasTyping.projectStore hσs
        (BigStep.brun_storeHasTyping hrun hwfs hσs)
  | _, _, _, _, .exit, s, hss, Γ, _, hst, _, _, _, _, _, _, _, _ => by
    obtain rfl := subst_inv_exit hss.symm
    rw [Statement_subst_exit]
    exact ⟨[], _, .exit, ⟨rfl, hst⟩, .nil, fun _ _ ha _ => by cases ha⟩
  | _, _, _, _, .typeDecl, s, hss, Γ, _, hst, _, _, hσt, hσs, _, _, _, _ => by
    obtain rfl := subst_inv_typeDecl hss.symm
    rw [Statement_subst_typeDecl]
    exact ⟨[], _, .typeDecl, hst, .nil, fun _ _ ha hb => by
      cases ha; cases hb; exact ⟨hσt, hσs⟩⟩
  | _, _, _, _, .loop_exit hg, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, _, _ => by
    obtain ⟨g, m, i, body, rfl, rfl, -, -⟩ := subst_inv_loop hss.symm
    rw [Statement_subst_loop]
    exact ⟨[], _, .loop_exit ((guard_psim hP hTyp hst hwft hwfs hσt hσs hA.1
        (fun e he => by subst he; exact hc.1)).2 hg), hst,
      .nil, fun _ _ ha hb => by cases ha; cases hb; exact ⟨hσt, hσs⟩⟩
  | _, _, _, _, .loop_iter hg hbody hrest, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc,
      hr, hD => by
    obtain ⟨g, m, i, body, rfl, hgeq, hbody', heq⟩ := subst_inv_loop hss.symm
    obtain ⟨e1, ot1, h1', ho1, r1⟩ := psim_run hP hTyp hbody hbody' hst hwft hwfs hσt hσs hA.2.2.2
      hc.2.2 hr hD
    match ot1, ho1 with
    | .normal σt1, ho1 =>
      obtain ⟨e2, ot, h2', ho, r2, hpost⟩ := psim_runS hP hTyp hrest heq.symm
        (pullsBack_projectStore hst ho1)
        (BigStep.WellFormedStore.proj (BigStep.brun_typed h1' hwft).1)
        (BigStep.WellFormedStore.proj (BigStep.brun_typed hbody hwfs).1)
        (StoreHasTyping.projectStore hσt (BigStep.brun_storeHasTyping h1' hwft hσt))
        (StoreHasTyping.projectStore hσs (BigStep.brun_storeHasTyping hbody hwfs hσs))
        hA hc hr hD
      rw [Statement_subst_loop] at h2' ⊢
      exact ⟨e1 ++ e2, ot,
        .loop_iter ((guard_psim hP hTyp hst hwft hwfs hσt hσs hA.1
        (fun e he => by subst he; exact hc.1)).1 (hgeq ▸ hg)) h1' h2', ho,
        r1.append r2, hpost⟩
    | .exit _ _, ho1 => exact ho1.elim
  | _, _, _, _, .loop_break hg hbody, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr,
      hD => by
    obtain ⟨g, m, i, body, rfl, hgeq, hbody', -⟩ := subst_inv_loop hss.symm
    obtain ⟨e1, ot1, h1', ho1, r1⟩ := psim_run hP hTyp hbody hbody' hst hwft hwfs hσt hσs hA.2.2.2
      hc.2.2 hr hD
    match ot1, ho1 with
    | .exit l σt1, ho1' =>
      obtain ⟨rfl, ho2⟩ := ho1'
      rw [Statement_subst_loop]
      exact ⟨e1, _, .loop_break ((guard_psim hP hTyp hst hwft hwfs hσt hσs hA.1
        (fun e he => by subst he; exact hc.1)).1 (hgeq ▸ hg)) h1',
        ⟨rfl, pullsBack_projectStore hst ho2⟩, r1, fun _ _ ha _ => by cases ha⟩
    | .normal _, ho1 => exact ho1.elim
end

mutual
/-- **A reach of the second instance of a statement list, replayed in the first world**:
    `psim_run` for a run that stops right after a command emitting events. -/
private theorem psim_reach (hP : PB hσ S_t S_s Ft Fs) (hTyp : ∀ e ty, Typ e ty → PTyped σ e ty) :
    ∀ {ss' : List Statement} {σs : SemanticStore Expression} {evs : List (Event Expression)},
      BigStep.BReach Fs ss' σs evs →
    ∀ {ss : List Statement}, ss' = ss.map (Core.Statement.Statement.subst S_s) →
    ∀ {Γ : VarTyping Expression} {σt : SemanticStore Expression},
    ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs →
    WellFormedStore σt Ft → WellFormedStore σs Fs →
    StoreHasTyping Ft σt (substTyping S_t Γ) → StoreHasTyping Fs σs (substTyping S_s Γ) →
    Block.fvarTypesWellAnnotated Γ ss → Block.condsTyped Typ ss →
    Block.rhsTyped Typ Γ ss → DeclsFixed σ (Block.declaredTypes ss) →
    ∃ evs', BigStep.BReach Ft (ss.map (Core.Statement.Statement.subst S_t)) σt evs' ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs'
  | _, _, _, .here h, ss, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨s, rest, rfl, hs1, -⟩ := map_inv_cons hss
    have hD1 : DeclsFixed σ (Stmt.declaredTypes s) := fun p hp =>
      hD p (by simp [Block.declaredTypes, hp])
    obtain ⟨evs', h', hr'⟩ := psim_reachS hP hTyp h hs1 hst hwft hwfs hσt hσs hA.1 hc.1 hr.1 hD1
    exact ⟨evs', .here h', hr'⟩
  | _, _, _, .later h1 h2, ss, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨s, rest, rfl, hs1, hs2⟩ := map_inv_cons hss
    have hD1 : DeclsFixed σ (Stmt.declaredTypes s) := fun p hp =>
      hD p (by simp [Block.declaredTypes, hp])
    have hD2 : DeclsFixed σ (Block.declaredTypes rest) := fun p hp =>
      hD p (by simp [Block.declaredTypes, hp])
    obtain ⟨e1, ot1, h1', ho1, r1, hty⟩ :=
      psim_runS hP hTyp h1 hs1 hst hwft hwfs hσt hσs hA.1 hc.1 hr.1 hD1
    match ot1, ho1 with
    | .normal σt1, ho1 =>
      obtain ⟨hty1, hty2⟩ := hty _ _ rfl rfl
      obtain ⟨e2, h2', r2⟩ := psim_reach hP hTyp h2 hs2 ho1
        (BigStep.brunS_typed h1' hwft).1 (BigStep.brunS_typed h1 hwfs).1 hty1 hty2 hA.2 hc.2
        hr.2 hD2
      exact ⟨e1 ++ e2, .later h1' h2', r1.append r2⟩
    | .exit _ _, ho1 => exact ho1.elim

/-- **A reach of the second instance of a statement, replayed in the first world**:
    `psim_reach` for one statement. -/
private theorem psim_reachS (hP : PB hσ S_t S_s Ft Fs) (hTyp : ∀ e ty, Typ e ty → PTyped σ e ty) :
    ∀ {s' : Statement} {σs : SemanticStore Expression} {evs : List (Event Expression)},
      BigStep.BReachS Fs s' σs evs →
    ∀ {s : Statement}, s' = Core.Statement.Statement.subst S_s s →
    ∀ {Γ : VarTyping Expression} {σt : SemanticStore Expression},
    ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs →
    WellFormedStore σt Ft → WellFormedStore σs Fs →
    StoreHasTyping Ft σt (substTyping S_t Γ) → StoreHasTyping Fs σs (substTyping S_s Γ) →
    Stmt.fvarTypesWellAnnotated Γ s → Stmt.condsTyped Typ s →
    Stmt.rhsTyped Typ Γ s → DeclsFixed σ (Stmt.declaredTypes s) →
    ∃ evs', BigStep.BReachS Ft (Core.Statement.Statement.subst S_t s) σt evs' ∧
      List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) evs evs'
  | _, _, _, .cmd h hne, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨c, rfl, rfl⟩ := subst_inv_cmd hss.symm
    cases c with
    | cmd c =>
      obtain ⟨σt', evs', h', -, hev, -, -⟩ :=
        cmd_psim hP hTyp hst hwft hwfs hσt hσs hA hc hr (fun ty hty => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hty; exact hD p hp) h
      have hne' : evs' ≠ [] := fun h0 => hne (by subst h0; cases hev; rfl)
      rw [Statement_subst_cmd]
      exact ⟨evs', .cmd h' hne', hev⟩
    | call => exact h.elim
  | _, _, _, .ite_true hg hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨g, tss, ess, rfl, hgeq, htss, -⟩ := subst_inv_ite hss.symm
    cases g with
    | nondet => cases hgeq
    | det e =>
      cases hgeq
      have hDt : DeclsFixed σ (Block.declaredTypes tss) := fun p hp =>
        hD p (by simp [Stmt.declaredTypes, hp])
      obtain ⟨evs', h', hrel⟩ := psim_reach hP hTyp hrun htss hst hwft hwfs hσt hσs
        hA.2.1 hc.1 hr.2.1 hDt
      rw [Statement_subst_ite]
      exact ⟨evs',
        .ite_true ((cond_iff hP hst hwft hwfs hσt hσs hA.1 (hTyp _ _ hr.1) true).mpr hg) h',
        hrel⟩
  | _, _, _, .ite_false hg hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨g, tss, ess, rfl, hgeq, -, hess⟩ := subst_inv_ite hss.symm
    cases g with
    | nondet => cases hgeq
    | det e =>
      cases hgeq
      have hDe : DeclsFixed σ (Block.declaredTypes ess) := fun p hp =>
        hD p (by simp [Stmt.declaredTypes, hp])
      obtain ⟨evs', h', hrel⟩ := psim_reach hP hTyp hrun hess hst hwft hwfs hσt hσs
        hA.2.2 hc.2 hr.2.2 hDe
      rw [Statement_subst_ite]
      exact ⟨evs',
        .ite_false ((cond_iff hP hst hwft hwfs hσt hσs hA.1 (hTyp _ _ hr.1) false).mpr hg) h', hrel⟩
  | _, _, _, .ite_nondet_true hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr,
      hD => by
    obtain ⟨g, tss, ess, rfl, hgeq, htss, -⟩ := subst_inv_ite hss.symm
    cases g with
    | det => cases hgeq
    | nondet =>
      have hDt : DeclsFixed σ (Block.declaredTypes tss) := fun p hp =>
        hD p (by simp [Stmt.declaredTypes, hp])
      obtain ⟨evs', h', hrel⟩ := psim_reach hP hTyp hrun htss hst hwft hwfs hσt hσs
        hA.2.1 hc.1 hr.2.1 hDt
      rw [Statement_subst_ite]
      exact ⟨evs', .ite_nondet_true h', hrel⟩
  | _, _, _, .ite_nondet_false hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr,
      hD => by
    obtain ⟨g, tss, ess, rfl, hgeq, -, hess⟩ := subst_inv_ite hss.symm
    cases g with
    | det => cases hgeq
    | nondet =>
      have hDe : DeclsFixed σ (Block.declaredTypes ess) := fun p hp =>
        hD p (by simp [Stmt.declaredTypes, hp])
      obtain ⟨evs', h', hrel⟩ := psim_reach hP hTyp hrun hess hst hwft hwfs hσt hσs
        hA.2.2 hc.2 hr.2.2 hDe
      rw [Statement_subst_ite]
      exact ⟨evs', .ite_nondet_false h', hrel⟩
  | _, _, _, .block hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨ss, rfl, hss'⟩ := subst_inv_block hss.symm
    obtain ⟨evs', h', hrel⟩ := psim_reach hP hTyp hrun hss' hst hwft hwfs hσt hσs hA hc hr hD
    rw [Statement_subst_block]
    exact ⟨evs', .block h', hrel⟩
  | _, _, _, .loop_here hg hrun, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc, hr, hD => by
    obtain ⟨g, m, i, body, rfl, hgeq, hbody', -⟩ := subst_inv_loop hss.symm
    obtain ⟨evs', h', hrel⟩ := psim_reach hP hTyp hrun hbody' hst hwft hwfs hσt hσs hA.2.2.2
      hc.2.2 hr hD
    rw [Statement_subst_loop]
    exact ⟨evs', .loop_here ((guard_psim hP hTyp hst hwft hwfs hσt hσs hA.1
      (fun e he => by subst he; exact hc.1)).1 (hgeq ▸ hg)) h', hrel⟩
  | _, _, _, .loop_later hg hbody hrest, s, hss, Γ, _, hst, hwft, hwfs, hσt, hσs, hA, hc,
      hr, hD => by
    obtain ⟨g, m, i, body, rfl, hgeq, hbody', heq⟩ := subst_inv_loop hss.symm
    obtain ⟨e1, ot1, h1', ho1, r1⟩ := psim_run hP hTyp hbody hbody' hst hwft hwfs hσt hσs hA.2.2.2
      hc.2.2 hr hD
    match ot1, ho1 with
    | .normal σt1, ho1 =>
      obtain ⟨e2, h2', r2⟩ := psim_reachS hP hTyp hrest heq.symm
        (pullsBack_projectStore hst ho1)
        (BigStep.WellFormedStore.proj (BigStep.brun_typed h1' hwft).1)
        (BigStep.WellFormedStore.proj (BigStep.brun_typed hbody hwfs).1)
        (StoreHasTyping.projectStore hσt (BigStep.brun_storeHasTyping h1' hwft hσt))
        (StoreHasTyping.projectStore hσs (BigStep.brun_storeHasTyping hbody hwfs hσs))
        hA hc hr hD
      rw [Statement_subst_loop] at h2' ⊢
      exact ⟨e1 ++ e2, .loop_later ((guard_psim hP hTyp hst hwft hwfs hσt hσs hA.1
        (fun e he => by subst he; exact hc.1)).1 (hgeq ▸ hg)) h1' h2', r1.append r2⟩
    | .exit _ _, ho1 => exact ho1.elim
end

end Pullback

/-! ## Corresponding entries -/

section Entry

/-- A nullary sort with the opaque prefix is a datatype sort: no built-in sort has the prefix. -/
private theorem isOpq_isDataSort (n : String) (h : IsOpq n = true) :
    (LSort.tcons n []).isDataSort = true := by
  have h' : opaqueTypePrefix.toList <+: n.toList := (String.startsWith_string_iff).mp h
  simp only [opaqueTypePrefix] at h'
  simp only [LSort.isDataSort]
  cases hc : ["bool", "int", "real", "string", "cpString", "u16String", "u8String",
      "u32String", "arrow", "Map", "Sequence"].contains n
  · rfl
  · exfalso
    have hm := List.mem_of_elem_eq_true hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h'

/-- Appending to a name with the opaque prefix keeps the prefix. -/
private theorem isOpq_append (n suf : String) (h : IsOpq n = true) : IsOpq (n ++ suf) = true :=
  String.startsWith_append_of_startsWith suf h

/-- A substitution of opaque-prefixed names sends only names that `!IsOpq` rejects. -/
private theorem notOpq_of_dom {σ : OpaqueTypeSubst} (hσq : ∀ n s, σ n = some s → IsOpq n = true) :
    ∀ n s, σ n = some s → (!IsOpq n) = false := fun n s h => by simp [hσq n s h]

/-- A model of a factory read through a substitution of opaque-prefixed names, when the factory
    meets the premises of `Lambda.Interp.substOpaque` at every such substitution. -/
private noncomputable def interpOf {F : Lambda.Factory CoreLParams}
    (hOK : ∀ σ : OpaqueTypeSubst, (∀ n s, σ n = some s → IsOpq n = true) → F.SubstOpaqueOK σ)
    {σ : OpaqueTypeSubst} (hσ : σ.AvoidsBuiltins) (hσq : ∀ n s, σ n = some s → IsOpq n = true)
    (I : Lambda.Interp F) : Lambda.Interp F :=
  I.substOpaque hσ (hOK σ hσq)

/-- The sort a typing gives a variable, instantiated by `S` and read under `vt`. -/
private noncomputable def typedSort (Γ : VarTyping Expression) (S : Subst) (vt : TyVarVal)
    (x : Expression.Ident) : Option LSort :=
  match Γ x with
  | some (.forAll [] τ) => some (LMonoTy.substTyVars vt (τ.subst S))
  | _ => none

/-- **A corresponding entry of the first world.**  For an entry of the second world over a
    factory meeting `Lambda.Factory.SubstOpaqueOK` at every substitution of opaque-prefixed
    names, whose store conforms to the instance by `S_s` of a typing `Γ`
    giving monotypes without opaque-prefixed names, there is an entry of the first world over the
    same factory, with a model read through a substitution of opaque-prefixed names, and a
    corresponding store conforming to the instance by `S_t` of `Γ`, when `S_t` instantiates type
    variables at distinct opaque-prefixed nullary type constructors named in `opqs`, and `S_s` at
    most the type variables `S_t` does. -/
private theorem exists_entry {F : Lambda.Factory CoreLParams}
    (hOK : ∀ σ : OpaqueTypeSubst, (∀ n s, σ n = some s → IsOpq n = true) → F.SubstOpaqueOK σ)
    {S_t S_s : Subst} {opqs : List String} (hopq : ∀ n ∈ opqs, IsOpq n = true)
    (hSt : ∀ x t, S_t.find? x = some t → ∃ n ∈ opqs, t = .tcons n [])
    (hinj : ∀ x y n, S_t.find? x = some (.tcons n []) → S_t.find? y = some (.tcons n []) →
      x = y)
    (hdom : ∀ x, S_t.find? x = none → S_s.find? x = none)
    {Γ : VarTyping Expression}
    (hΓ : ∀ x ty, Γ x = some ty → ∃ τ, ty = .forAll [] τ ∧ τ.allTyNames (!IsOpq ·) = true)
    {ρs : Imperative.Env Expression} (hFs : ρs.factory.factory = F)
    (hwfs : WellFormedStore ρs.store ρs.factory)
    (hσs : StoreHasTyping ρs.factory ρs.store (substTyping S_s Γ)) :
    ∃ (σ : OpaqueTypeSubst) (hσ : σ.AvoidsBuiltins) (ρt : Imperative.Env Expression),
      (∀ n s, σ n = some s → IsOpq n = true) ∧
      PB hσ S_t S_s ρt.factory ρs.factory ∧ PB hσ [] [] ρt.factory ρs.factory ∧
      ρt.factory.factory = F ∧
      ValStore.PullsBack (T := CoreLParams) σ ρs.factory.model.tcInterp ρt.store ρs.store ∧
      WellFormedStore ρt.store ρt.factory ∧
      StoreHasTyping ρt.factory ρt.store (substTyping S_t Γ) := by
  obtain ⟨σs, ⟨F', M, vt⟩⟩ := ρs
  simp only at hFs hwfs hσs ⊢
  subst hFs
  obtain ⟨σ, hσ, φ, hσq, hφ, hvt⟩ := exists_pullBack_subst isOpq_isDataSort isOpq_append hopq
    vt hSt hinj hdom
  let vt' : TyVarVal := fun y => φ (vt y)
  let M' := interpOf hOK hσ hσq M
  let Ft : Expression.Factory := ⟨F', M', vt'⟩
  let σt : SemanticStore Expression := fun x =>
    (σs x).map (SemValue.liftTo hσ M.tcInterp hφ (typedSort Γ S_t vt' x))
  have hst : ValStore.PullsBack (T := CoreLParams) σ M.tcInterp σt σs := by
    intro x
    simp only [σt]
    cases hx : σs x with
    | none => exact .none
    | some v => exact .some (SemValue.liftTo_pullsBack hσ M.tcInterp hφ _ (hwfs x v hx))
  have htc : M'.tcInterp = M.tcInterp.substOpaque σ := Interp.substOpaque_tcInterp hσ M
  have hop : HEq M'.opInterp (M.opInterp.substOpaque hσ) := Interp.substOpaque_opInterp hσ M
  refine ⟨σ, hσ, ⟨σt, Ft⟩, hσq, ⟨htc, hop, hvt, hdom, ?_⟩, ⟨htc, hop, ?_, fun _ _ => rfl,
    fun _ _ h => by cases h⟩, rfl, hst, ?_, ?_⟩
  · intro x t hx
    obtain ⟨n, -, rfl⟩ := hSt x t hx
    rfl
  · intro x
    exact hφ (vt x)
  · intro x w hx
    simp only [σt, Option.map_eq_some_iff] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact (SemValue.liftTo_pullsBack hσ M.tcInterp hφ _ (hwfs x v hv)).1.trans htc.symm
  · intro x ty hx
    simp only [substTyping, Option.map_eq_some_iff] at hx
    obtain ⟨ty₀, hΓx, rfl⟩ := hx
    obtain ⟨τ, rfl, hτn⟩ := hΓ x ty₀ hΓx
    have hτσ := LMonoTy.substOpaque_eq_self_of_allTyNames (notOpq_of_dom hσq) τ hτn
    obtain ⟨v, hv, hvtc, hvs⟩ := hσs x (LTy.subst S_s (.forAll [] τ))
      (by simp [substTyping, hΓx])
    simp only [LTy.subst, LTy.subst.go, LTy.toMonoType?, Option.some.injEq] at hvs
    have hgs : (τ.subst S_s).IsGround := by rw [hvs]; exact LSort.toMonoTy_isGround _
    have hgt := LMonoTy.subst_isGround_of_dom hgs hdom
      (fun y t hy => by obtain ⟨n, -, rfl⟩ := hSt y t hy; rfl)
    have hs' : (LMonoTy.substTyVars vt' (τ.subst S_t)).substOpaque σ = v.sort := by
      rw [LMonoTy.substTyVars_subst_pullBack hvt hτσ, hvs, LSort.toMonoTy_substTyVars]
    have hsort := SemValue.liftTo_sort hσ M.tcInterp hφ (hwfs x v hv) hs'
    refine ⟨SemValue.liftTo hσ M.tcInterp hφ
      (some (LMonoTy.substTyVars vt' (LMonoTy.subst S_t τ))) v,
      by simp only [σt, hv, Option.map_some, typedSort, hΓx], ?_, ?_⟩
    · exact (SemValue.liftTo_pullsBack hσ M.tcInterp hφ _ (hwfs x v hv)).1.trans htc.symm
    · simp only [LTy.subst, LTy.subst.go, LTy.toMonoType?, Option.some.injEq]
      rw [hsort, hgt.substTyVars_eq vt' refTyVarVal]
      exact hgt.symm

/-- **The gate holds of the first instance at a corresponding entry**: `BlockInitEnvWF` of the
    second instance of a statement list at an entry gives it for the first instance at a
    corresponding entry over the same factory, whose store conforms to the instance by `S_t` of
    a typing the list's annotations agree with, when the list's loop measures are typed under
    their own annotations and the factory finds Core's `Bool.Not`. -/
private theorem gate_pullBack (hP : PB hσ S_t S_s Ft Fs) {params : Core.Logic.InitEnvWFParams}
    {ss : List Statement} {σt σs : SemanticStore Expression}
    (hfac : Ft.factory = Fs.factory)
    (hst : ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs)
    (hwft : WellFormedStore σt Ft) {Γ : VarTyping Expression}
    (hσt : StoreHasTyping Ft σt (substTyping S_t Γ)) (hA : Block.fvarTypesWellAnnotated Γ ss)
    (hmeas : ∀ m ∈ Block.measures ss,
      Expression.HasType (Expression.annotationTyping m) m (HasInt.intTy (P := Expression)))
    (hBN : Ft.factory["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (h : Core.Logic.BlockInitEnvWF params (ss.map (Core.Statement.Statement.subst S_s))
      ⟨σs, Fs⟩) :
    Core.Logic.BlockInitEnvWF params (ss.map (Core.Statement.Statement.subst S_t)) ⟨σt, Ft⟩ := by
  have hd := fun b => (Statements_subst_definedVars (S := S_s) ss b).trans
    (Statements_subst_definedVars (S := S_t) ss b).symm
  have hm := (Statements_subst_modifiedVars (S := S_s) ss).trans
    (Statements_subst_modifiedVars (S := S_t) ss).symm
  have hr := (Statements_subst_getVars (S := S_s) ss).trans
    (Statements_subst_getVars (S := S_t) ss).symm
  have hl := (Statements_subst_labels (S := S_s) ss).trans
    (Statements_subst_labels (S := S_t) ss).symm
  have hdom : (fun x => (σt x).isSome) = (fun x => (σs x).isSome) := funext hst.isSome_eq
  exact {
    toWellFormedSemanticEval := coreEvaluator_WellFormedSemanticEval Ft hBN
    storeWellDefined := hwft
    readWritesDefined := fun x hx hnd => by
      show (σt x).isSome
      rw [hst.isSome_eq x]
      exact h.readWritesDefined x
        (by simpa [Block.touchedVars, Block.modifiedOrDefinedVars, hd, hm, hr] using hx)
        (by rwa [hd])
    defsUndefined := fun x hx => by
      show (σt x).isNone = true
      have hdef := h.defsUndefined x (by rwa [hd])
      simp only [Option.isNone_iff_eq_none] at hdef ⊢
      cases ht : σt x with
      | none => rfl
      | some w =>
        have hsome := hst.isSome_eq x; rw [ht] at hsome
        simp_all
    definedVarsNotReserved := fun x hx => h.definedVarsNotReserved x (by rwa [hd])
    reservedFresh := fun x hx => h.reservedFresh x (by
      show (σs x).isSome
      rw [← hst.isSome_eq x]; exact hx)
    exitsNotReserved := fun l hl' => h.exitsNotReserved l (by rwa [hl])
    defUseOk := by
      show Block.defUseWellFormed (fun x => (σt x).isSome) params.declaredFuncs _ = true
      rw [hdom, Statements_subst_defUseWellFormed, ← Statements_subst_defUseWellFormed (S := S_s)]
      exact h.defUseOk
    initTypesInhabited := fun ty hty => by
      rw [Statements_subst_initTypes] at hty
      obtain ⟨ty₀, h₀, rfl⟩ := List.mem_map.mp hty
      obtain ⟨v, hv⟩ := h.initTypesInhabited (LTy.subst S_s ty₀)
        (by rw [Statements_subst_initTypes]; exact List.mem_map_of_mem h₀)
      obtain ⟨-, hvs⟩ := hv
      obtain ⟨xs, τ⟩ := ty₀
      cases xs with
      | cons _ _ => simp [LTy.subst, LTy.toMonoType?] at hvs
      | nil =>
        simp only [LTy.subst, LTy.subst.go, LTy.toMonoType?, Option.some.injEq] at hvs
        have hgs : (τ.subst S_s).IsGround := by rw [hvs]; exact LSort.toMonoTy_isGround _
        have hgt := LMonoTy.subst_isGround_of_dom hgs hP.dom hP.ground
        letI := Ft.model.allInhabited
        refine ⟨⟨Ft.model.tcInterp, LMonoTy.substTyVars refTyVarVal (τ.subst S_t),
          (SortDenote.inhabited _ Ft.model.allInhabited.inhabited _).default⟩, rfl, ?_⟩
        simp only [LTy.subst, LTy.subst.go, LTy.toMonoType?, Option.some.injEq]
        exact hgt.symm
    factoryDeclared := h.factoryDeclared
    runtimeFactoryDeclared := fun f hf => h.runtimeFactoryDeclared f (by
      show f.name ∈ Fs.factory
      rw [← hfac]; exact hf)
    fvarTypesOk := ⟨substTyping S_t Γ, hσt, Statements_subst_fvarTypesWellAnnotated ss Γ hA⟩
    measuresTyped := fun m hm' => by
      rw [Statements_subst_measures] at hm'
      obtain ⟨m₀, h₀, rfl⟩ := List.mem_map.mp hm'
      exact Expression.hasType_annotationTyping_applyTypeSubst (hmeas m₀ h₀) }

/-- An expression typed under its own annotations, possibly at a type with type variables, that
    mentions no opaque-prefixed type name. -/
private abbrev OTyped (e : Expression.Expr) (ty : Expression.Ty) : Prop :=
  ∃ τ, ty = .forAll [] τ ∧ e.HasTypeA [] τ ∧ e.allTyNames (!IsOpq ·) = true

/-- An expression typed under its own annotations and free of opaque-prefixed type names is
    `PTyped` for every substitution of opaque-prefixed names. -/
private theorem OTyped.pTyped {σ : OpaqueTypeSubst} (hσq : ∀ n s, σ n = some s → IsOpq n = true)
    {e : Expression.Expr} {ty : Expression.Ty} (h : OTyped e ty) : PTyped σ e ty := by
  obtain ⟨τ, rfl, hτ, hn⟩ := h
  have hp := notOpq_of_dom hσq
  exact ⟨τ, rfl, hτ, LExpr.substOpaque_eq_self_of_allTyNames hp e hn, fun c hc =>
    (LConst.substOpaque_eq_self_of_allTyNames hp c (LExpr.allTyNames_getConsts e hn c hc)).2
      (hτ.consts_wt c hc)⟩

open Strata.Logic in
/-- **A Hoare triple carried from the first instance of a statement list to the second.**
    A triple for the first instance over a factory meeting `Lambda.Factory.SubstOpaqueOK` at
    every substitution of opaque-prefixed names gives the triple for the
    second, for preconditions whose entries conform to the instance by `S_s` of a typing `Γ`
    the list's annotations agree with, when the first precondition holds at the corresponding
    entries (`exists_entry`) and the second postcondition at the ends corresponding to those
    where the first holds. -/
private theorem triple_pullBack {πt πs : String → Option Procedure}
    {params : Core.Logic.InitEnvWFParams} {F : Lambda.Factory CoreLParams}
    (hOK : ∀ σ : OpaqueTypeSubst, (∀ n s, σ n = some s → IsOpq n = true) → F.SubstOpaqueOK σ)
    (hBN : F["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    {S_t S_s : Subst} {opqs : List String} (hopq : ∀ n ∈ opqs, IsOpq n = true)
    (hSt : ∀ x t, S_t.find? x = some t → ∃ n ∈ opqs, t = .tcons n [])
    (hinj : ∀ x y n, S_t.find? x = some (.tcons n []) → S_t.find? y = some (.tcons n []) →
      x = y)
    (hdom : ∀ x, S_t.find? x = none → S_s.find? x = none)
    {Γ : VarTyping Expression}
    (hΓ : ∀ x ty, Γ x = some ty → ∃ τ, ty = .forAll [] τ ∧ τ.allTyNames (!IsOpq ·) = true)
    {ss : List Statement} (hnc : Statements.noCalls ss = true)
    (hA : Block.fvarTypesWellAnnotated Γ ss) (hc : Block.condsTyped OTyped ss)
    (hr : Block.rhsTyped OTyped Γ ss)
    (hD : ∀ p ∈ Block.declaredTypes ss, ∃ τ, p.2 = .forAll [] τ ∧
      τ.allTyNames (!IsOpq ·) = true)
    (hmeas : ∀ m ∈ Block.measures ss,
      Expression.HasType (Expression.annotationTyping m) m (HasInt.intTy (P := Expression)))
    {Pre_t Post_t Pre_s Post_s : Imperative.Env Expression → Prop}
    (hFs : ∀ ρ, Pre_s ρ → ρ.factory.factory = F)
    (hσs : ∀ ρ, Pre_s ρ → WellFormedStore ρ.store ρ.factory →
      StoreHasTyping ρ.factory ρ.store (substTyping S_s Γ))
    (hpre : ∀ (σ : OpaqueTypeSubst) (hσ : σ.AvoidsBuiltins) (ρs ρt : Imperative.Env Expression),
      (∀ n s, σ n = some s → IsOpq n = true) → Pre_s ρs →
      PB hσ S_t S_s ρt.factory ρs.factory → PB hσ [] [] ρt.factory ρs.factory →
      ρt.factory.factory = F →
      ValStore.PullsBack (T := CoreLParams) σ ρs.factory.model.tcInterp ρt.store ρs.store →
      WellFormedStore ρt.store ρt.factory → WellFormedStore ρs.store ρs.factory →
      StoreHasTyping ρt.factory ρt.store (substTyping S_t Γ) →
      StoreHasTyping ρs.factory ρs.store (substTyping S_s Γ) → Pre_t ρt)
    (hpost : ∀ (σ : OpaqueTypeSubst) (hσ : σ.AvoidsBuiltins) (ρs ρt : Imperative.Env Expression),
      (∀ n s, σ n = some s → IsOpq n = true) →
      PB hσ S_t S_s ρt.factory ρs.factory → PB hσ [] [] ρt.factory ρs.factory →
      ρt.factory.factory = F → ρs.factory.factory = F →
      ValStore.PullsBack (T := CoreLParams) σ ρs.factory.model.tcInterp ρt.store ρs.store →
      WellFormedStore ρt.store ρt.factory → WellFormedStore ρs.store ρs.factory →
      StoreHasTyping ρt.factory ρt.store (substTyping S_t Γ) →
      StoreHasTyping ρs.factory ρs.store (substTyping S_s Γ) → Post_t ρt → Post_s ρs)
    (ht : Core.Logic.Hoare.Triple πt params Pre_t (ss.map (Core.Statement.Statement.subst S_t))
      Post_t F) :
    Core.Logic.Hoare.Triple πs params Pre_s (ss.map (Core.Statement.Statement.subst S_s))
      Post_s F := by
  intro ρs hps hgs
  obtain ⟨σs, Fs⟩ := ρs
  have hFsF := hFs _ hps
  have hwfs := hgs.storeWellDefined
  have hσs' := hσs _ hps hwfs
  obtain ⟨σ, hσ, ⟨σt, Ft⟩, hσq, hP, hP0, hFt, hst, hwft, hσt⟩ :=
    exists_entry hOK hopq hSt hinj hdom hΓ hFsF hwfs hσs'
  simp only at hP hP0 hFt hst hwft hσt hFsF hwfs hσs'
  have hTyp : ∀ e ty, OTyped e ty → PTyped σ e ty := fun _ _ h => h.pTyped hσq
  have hD' : DeclsFixed σ (Block.declaredTypes ss) := fun p hp => by
    obtain ⟨τ, h1, h2⟩ := hD p hp
    exact ⟨τ, h1, LMonoTy.substOpaque_eq_self_of_allTyNames (notOpq_of_dom hσq) τ h2⟩
  have hgt := gate_pullBack hP (hFt.trans hFsF.symm) hst hwft hσt hA hmeas (hFt ▸ hBN) hgs
  have hpt := hpre σ hσ _ ⟨σt, Ft⟩ hσq hps hP hP0 hFt hst hwft hwfs hσt hσs'
  obtain ⟨hvalid, hpostt⟩ := ht _ hpt hgt
  have hncs := (Statements_subst_noCalls (S := S_s) ss).trans hnc
  have hnct := (Statements_subst_noCalls (S := S_t) ss).trans hnc
  have hWB := hgt.bool
  -- the events of the two worlds are over `F`
  have hevS : ∀ {cfg tr}, (Core.Logic.EventLang.coreBlock πs).traceStar
      ((Core.Logic.EventLang.coreBlock πs).stmtCfg (ss.map (Core.Statement.Statement.subst S_s))
        ⟨σs, Fs⟩) tr cfg → ∀ ev ∈ tr, ev.condition.factory.factory = F :=
    fun h ev hev => by rw [Core.Logic.coreBlock_events_factory hncs h ev hev]; exact hFsF
  have hevT : ∀ {cfg tr}, (Core.Logic.EventLang.coreBlock πt).traceStar
      ((Core.Logic.EventLang.coreBlock πt).stmtCfg (ss.map (Core.Statement.Statement.subst S_t))
        ⟨σt, Ft⟩) tr cfg → ∀ ev ∈ tr, ev.condition.factory.factory = F :=
    fun h ev hev => by rw [Core.Logic.coreBlock_events_factory hnct h ev hev]; exact hFt
  refine ⟨fun cfg trace hrun => ?_, fun ρ' trace hterm hreach => ?_⟩
  · rcases Classical.em (trace = []) with rfl | htr
    · exact Trace.AssertionsValid.nil
    have h' := Core.Logic.star_evalE hrun hncs
    obtain ⟨evs', hb', hrel⟩ := psim_reach hP hTyp (BigStep.star_breach h' htr) rfl hst hwft
      hwfs hσt hσs' hA hc hr hD'
    obtain ⟨cfg', hc'⟩ := BigStep.breach_star hWB hb'
    have hrun' := Core.Logic.star_core πt hc'
    exact (Core.Logic.weakensAssumes_denoteBasedInterp (Trace.WeakensAssumes.of_rel₂ hrel)
      (hevS hrun)
      (hevT hrun')).assertionsValid_reflect (hvalid _ _ hrun')
  · -- a terminating run of the second instance
    have key : ∀ (o : BigStep.Outcome Expression),
        BigStep.BRun Fs (ss.map (Core.Statement.Statement.subst S_s)) σs trace o →
        (Core.Logic.EventLang.coreBlock πs).traceStar
          ((Core.Logic.EventLang.coreBlock πs).stmtCfg
            (ss.map (Core.Statement.Statement.subst S_s)) ⟨σs, Fs⟩) trace (BigStep.oCfg Fs o) →
        o.store = ρ'.store → Post_s ⟨ρ'.store, Fs⟩ := by
      intro o hb hrunS hos
      obtain ⟨evs', ot, hb', ho, hrel⟩ := psim_run hP hTyp hb rfl hst hwft hwfs hσt hσs' hA hc
        hr hD'
      have hrunT := Core.Logic.star_core πt (BigStep.brun_star hWB hb')
      have hreach' : Trace.Reachable Expression (Core.Logic.DenoteBasedInterp F) evs' := by
        obtain ⟨w, hw⟩ := hreach
        exact ⟨w, (Core.Logic.weakensAssumes_denoteBasedInterp (Trace.WeakensAssumes.of_rel₂ hrel)
          (hevS hrunS) (hevT hrunT)).assumptionsHold_transfer hw⟩
      have hstore : ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp ot.store o.store :=
        by cases ot <;> cases o <;> first | exact ho | exact ho.2 | exact ho.elim
      have hpT : Post_t ⟨ot.store, Ft⟩ := by
        cases ot with
        | normal σt' => exact hpostt _ _ (.inl hrunT) hreach'
        | exit l σt' => exact hpostt _ _ (.inr ⟨l, hrunT⟩) hreach'
      have hwfT := (BigStep.brun_typed hb' hwft).1
      have hwfS := (BigStep.brun_typed hb hwfs).1
      rw [← hos]
      exact hpost σ hσ ⟨o.store, Fs⟩ ⟨ot.store, Ft⟩ hσq hP hP0 hFt hFsF hstore hwfT hwfS
        (BigStep.brun_storeHasTyping hb' hwft hσt) (BigStep.brun_storeHasTyping hb hwfs hσs')
        hpT
    rcases hterm with hterm | ⟨l, hterm⟩
    · have h' := Core.Logic.star_evalE hterm hncs
      have hE := starE_preserves_factory h'
      obtain ⟨σ', Fs'⟩ := ρ'
      subst hE
      exact key (.normal σ') (BigStep.star_brun.1 h') hterm rfl
    · have h' := Core.Logic.star_evalE hterm hncs
      have hE := starE_preserves_factory h'
      obtain ⟨σ', Fs'⟩ := ρ'
      subst hE
      exact key (.exit l σ') (BigStep.star_brun.2 h') hterm rfl

/-! ## Contracts in corresponding worlds -/

/-- A contract clause holds in the first world exactly when it holds in the second, at
    corresponding entries over `F`, when it is a Boolean condition typed under its own
    annotations and mentioning no opaque-prefixed type name, whose annotations agree with the
    typing the stores conform to. -/
private theorem check_iff {σ : OpaqueTypeSubst} {hσ : σ.AvoidsBuiltins} {S_t S_s : Subst}
    {Ft Fs : Expression.Factory} (hP : PB hσ S_t S_s Ft Fs)
    (hσq : ∀ n s, σ n = some s → IsOpq n = true)
    {F : Lambda.Factory CoreLParams} (hFt : Ft.factory = F) (hFs : Fs.factory = F)
    {σt σs : SemanticStore Expression}
    (hst : ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs)
    (hwft : WellFormedStore σt Ft) (hwfs : WellFormedStore σs Fs)
    {Γ : VarTyping Expression} (hσt : StoreHasTyping Ft σt (substTyping S_t Γ))
    (hσs : StoreHasTyping Fs σs (substTyping S_s Γ)) {e : Expression.Expr}
    (hA : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e))
    (he : OTyped e HasBool.boolTy) (l : CoreLabel) (attr attr' : Procedure.CheckAttr)
    (md : Imperative.MetaData Expression) :
    Core.Logic.Hoare.Procedure.checkAsPredicate F ⟨σt, Ft⟩ l
        ⟨e.applyTypeSubst S_t, attr, md⟩ ↔
      Core.Logic.Hoare.Procedure.checkAsPredicate F ⟨σs, Fs⟩ l
        ⟨e.applyTypeSubst S_s, attr', md⟩ := by
  have hiff := cond_iff hP hst hwft hwfs hσt hσs hA (he.pTyped hσq) true
  constructor
  · intro h w
    rcases h w with ⟨-, h⟩ | ⟨hne, -⟩
    · exact .inl ⟨hFs, hiff.mp h⟩
    · exact absurd hFt hne
  · intro h w
    rcases h w with ⟨-, h⟩ | ⟨hne, -⟩
    · exact .inl ⟨hFt, hiff.mpr h⟩
    · exact absurd hFs hne

/-- The axioms and `distinct` declarations of `ds` are closed and typed under their own
    annotations at ground types, mentioning no opaque-prefixed type name. -/
private abbrev AxTyped (ds : List Decl) : Prop :=
  ∀ d ∈ ds, match d with
    | .ax a _ => OTyped a.e HasBool.boolTy ∧ a.e.freeVars = []
    | .distinct _ es _ => ∀ e ∈ es, (∃ τ, OTyped e (.forAll [] τ) ∧ τ.IsGround) ∧
        e.freeVars = []
    | _ => True

/-- **The axioms before a procedure hold at a corresponding entry** wherever they hold at the
    entry (`AxiomsBeforeProcedureDecl`). -/
private theorem axioms_pullBack {σ : OpaqueTypeSubst} {hσ : σ.AvoidsBuiltins}
    {Ft Fs : Expression.Factory} (hP : PB hσ [] [] Ft Fs)
    (hσq : ∀ n s, σ n = some s → IsOpq n = true)
    {σt σs : SemanticStore Expression}
    (hst : ValStore.PullsBack (T := CoreLParams) σ Fs.model.tcInterp σt σs)
    (hwft : WellFormedStore σt Ft) (hwfs : WellFormedStore σs Fs) :
    ∀ (n : String) (p : Program), AxTyped (p.declsBeforeProcedure n) →
      Core.Specification.AxiomsBeforeProcedureDecl n p ⟨σs, Fs⟩ →
      Core.Specification.AxiomsBeforeProcedureDecl n p ⟨σt, Ft⟩ := by
  have hσt : StoreHasTyping Ft σt (substTyping [] (fun _ => none)) := fun _ _ h => by
    simp [substTyping] at h
  have hσs : StoreHasTyping Fs σs (substTyping [] (fun _ => none)) := fun _ _ h => by
    simp [substTyping] at h
  -- an expression of `ds` evaluates in the first world to the value corresponding to its value
  have hval : ∀ e τ, OTyped e (.forAll [] τ) → τ.IsGround → e.freeVars = [] →
      ∃ v w, Expression.eval Fs σs e = some v ∧ Expression.eval Ft σt e = some w ∧
        SemValue.PullsBack σ Fs.model.tcInterp w v := by
    intro e τ he hg hfv
    have hA := Expression.typedFvars_nil hfv (fun _ => none)
    obtain ⟨τ', hτeq, hτ, -⟩ := id he
    obtain rfl : τ = τ' := by cases hτeq; rfl
    obtain ⟨v, hv, -⟩ := eval_inst (S := []) hwfs hσs hA hτ (by rwa [hg.subst_eq])
    obtain ⟨w, hw, -, hwv⟩ := eval_sim hP hst hwft hσt hσs hA (he.pTyped hσq) hv
    rw [LExpr.applyTypeSubst_nil] at hv hw
    exact ⟨v, w, hv, hw, hwv⟩
  intro n p
  unfold Core.Specification.AxiomsBeforeProcedureDecl
  generalize p.declsBeforeProcedure n = ds
  induction ds with
  | nil => intro _ _; trivial
  | cons d ds ih =>
    intro hT h
    have hT' : AxTyped ds := fun d' hd' => hT d' (List.mem_cons_of_mem _ hd')
    have hd := hT d List.mem_cons_self
    cases d with
    | ax a md =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨he, hfv⟩ := hd
      have hA := Expression.typedFvars_nil hfv (fun _ => none)
      have hiff := cond_iff hP hst hwft hwfs hσt hσs hA (he.pTyped hσq) true
      rw [LExpr.applyTypeSubst_nil] at hiff
      exact ⟨hiff.mpr h1, ih hT' h2⟩
    | distinct n es md =>
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, ih hT' h2⟩
      have hes : ∀ e ∈ es, ∃ v w, Expression.eval Fs σs e = some v ∧
          Expression.eval Ft σt e = some w ∧ SemValue.PullsBack σ Fs.model.tcInterp w v :=
        fun e he => by
          obtain ⟨⟨τ, hτ, hg⟩, hfv⟩ := hd e he
          exact hval e τ hτ hg hfv
      refine List.Pairwise.imp_of_mem (fun {e₁ e₂} h₁ h₂ hne heq => ?_) h1
      obtain ⟨v, w, hv, hw, hwv⟩ := hes e₁ h₁
      obtain ⟨v', w', hv', hw', hwv'⟩ := hes e₂ h₂
      rw [hw, hw'] at heq
      obtain rfl := Option.some.inj heq
      exact hne (by rw [hv, hv', SemValue.PullsBack.eq_right hwv hwv'])
    | _ => exact ih hT' h

/-- Filtering by a predicate that ignores values, after rewriting the values, keeps the keys
    the filter keeps on the original list. -/
private theorem keys_filter_map (ins : List (Expression.Ident × LMonoTy))
    (P : Expression.Ident × LMonoTy → Bool) (hP : ∀ a b c, P (a, b) = P (a, c))
    (f : LMonoTy → LMonoTy) :
    ListMap.keys ((ins.map fun p => (p.1, f p.2)).filter P) =
      ListMap.keys (ins.filter P) := by
  induction ins with
  | nil => rfl
  | cons p ins ih =>
    obtain ⟨a, b⟩ := p
    have hPf : P (a, f b) = P (a, b) := hP a (f b) b
    by_cases h : P (a, b) = true
    · simp only [List.map_cons, List.filter_cons, hPf, h, ↓reduceIte, ListMap.keys] at ih ⊢
      rw [ih]
    · simp only [List.map_cons, List.filter_cons, hPf, h, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih

/-- Mapping the types of the parameters of a signature keeps its in-out parameters' names. -/
private theorem keys_getInoutParams_map (ins outs : List (Expression.Ident × LMonoTy))
    (f g : LMonoTy → LMonoTy) :
    ListMap.keys (getInoutParams (ins.map fun p => (p.1, f p.2)) (outs.map fun p => (p.1, g p.2)))
      = ListMap.keys (getInoutParams ins outs) := by
  have hk : ListMap.keys (outs.map fun p => (p.1, g p.2)) = ListMap.keys outs :=
    ListMap.keys_map_values outs (fun p => g p.2)
  unfold getInoutParams
  rw [hk]
  exact keys_filter_map ins _ (fun _ _ _ => rfl) f

/-- A precondition of the substituted procedure is a precondition of the source with its
    expression's types substituted. -/
private theorem mem_substProc_pre {S : Subst} {proc : Procedure} {l : CoreLabel}
    {c : Procedure.Check} (h : (l, c) ∈ (substProc S proc).spec.preconditions.toList) :
    ∃ c₀, (l, c₀) ∈ proc.spec.preconditions.toList ∧
      c = { c₀ with expr := c₀.expr.applyTypeSubst S } := by
  simp only [substProc] at h
  exact List.mem_map_snd_iff.mp h

/-- A postcondition of the source, with its expression's types substituted, is a
    postcondition of the substituted procedure. -/
private theorem mem_substProc_post {S : Subst} {proc : Procedure} {l : CoreLabel}
    {c₀ : Procedure.Check} (h : (l, c₀) ∈ proc.spec.postconditions.toList) :
    (l, { c₀ with expr := c₀.expr.applyTypeSubst S }) ∈
      (substProc S proc).spec.postconditions.toList := by
  simp only [substProc]
  exact (List.mem_map_snd_iff
    (g := fun c : Procedure.Check => { c with expr := c.expr.applyTypeSubst S })).mpr ⟨c₀, h, rfl⟩

/-- `List.mem_map_snd_iff` for contract clauses whose expressions are rewritten by `f`. -/
private theorem mem_map_check {cs : List (CoreLabel × Procedure.Check)}
    {f : Expression.Expr → Expression.Expr} {l : CoreLabel} {c : Procedure.Check}
    (h : (l, c) ∈ cs.map fun p => (p.1, { p.2 with expr := f p.2.expr })) :
    ∃ c₀, (l, c₀) ∈ cs ∧ c = { c₀ with expr := f c₀.expr } :=
  List.mem_map_snd_iff.mp h

open Core.Logic.Hoare in
/-- **A contract triple carried to an instance of a procedure.**  For a procedure `proc₀` with a
    structured body `ss`, the contract triple of `substProc S_o proc₀` (its body `ss` with each
    type parameter replaced by an opaque type) gives the contract triple of its instance
    `proc₀.mapTys (LMonoTy.subst S_T) []`, over a factory meeting `Lambda.Factory.SubstOpaqueOK`
    at every substitution of opaque-prefixed names. -/
private theorem contract_pullBack {πt πs : String → Option Procedure}
    {params : Core.Logic.InitEnvWFParams} {F : Lambda.Factory CoreLParams}
    (hOK : ∀ σ : OpaqueTypeSubst, (∀ n s, σ n = some s → IsOpq n = true) → F.SubstOpaqueOK σ)
    (hBN : F["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    {proc₀ : Procedure} {ss : List Statement} {S_o S_T : Subst} {opqs : List String}
    (hopq : ∀ n ∈ opqs, IsOpq n = true)
    (hSo : ∀ x t, S_o.find? x = some t → ∃ n ∈ opqs, t = .tcons n [])
    (hinj : ∀ x y n, S_o.find? x = some (.tcons n []) → S_o.find? y = some (.tcons n []) →
      x = y)
    (hdom : ∀ x, S_o.find? x = none → S_T.find? x = none)
    {Γ : VarTyping Expression}
    (hΓ : ∀ x ty, Γ x = some ty → ∃ τ, ty = .forAll [] τ ∧ τ.allTyNames (!IsOpq ·) = true)
    (hin : ∀ id τ, (id, τ) ∈ proc₀.header.inputs.toList → Γ id = some (.forAll [] τ))
    (hout : ∀ id τ, (id, τ) ∈ proc₀.header.outputs.toList → Γ id = some (.forAll [] τ))
    (hold : ∀ id ∈ ListMap.keys proc₀.header.getInoutParams,
      Γ (CoreIdent.mkOld id.name) = Γ id)
    (hΓdom : ∀ x ty, Γ x = some ty → (∃ τ, (x, τ) ∈ proc₀.header.inputs.toList) ∨
      (∃ τ, (x, τ) ∈ proc₀.header.outputs.toList) ∨
      ∃ id ∈ ListMap.keys proc₀.header.getInoutParams, x = CoreIdent.mkOld id.name)
    (hnc : Statements.noCalls ss = true) (hdecl : Statements.AllDeclTys
      (fun ty => ∃ τ, ty = .forAll [] τ) ss)
    (hE : Block.ExprsTyped OTyped Γ ss)
    (hD : ∀ p ∈ Block.declaredTypes ss, ∃ τ, p.2 = .forAll [] τ ∧
      τ.allTyNames (!IsOpq ·) = true)
    (hmeas : ∀ m ∈ Block.measures ss,
      Expression.HasType (Expression.annotationTyping m) m (HasInt.intTy (P := Expression)))
    (hpre : ∀ l c, (l, c) ∈ proc₀.spec.preconditions.toList →
      OTyped c.expr HasBool.boolTy ∧ Γ.annotates (HasFvars.getTypedFvars (P := Expression) c.expr))
    (hpost : ∀ l c, (l, c) ∈ proc₀.spec.postconditions.toList →
      OTyped c.expr HasBool.boolTy ∧ Γ.annotates (HasFvars.getTypedFvars (P := Expression) c.expr))
    {n : String} {p : Program} (hax : AxTyped (p.declsBeforeProcedure n))
    {Ax_t Ax_s : Imperative.Env Expression → Prop}
    (hAxs : ∀ ρ, Ax_s ρ → Core.Specification.AxiomsBeforeProcedureDecl n p ρ)
    (hAxt : ∀ ρ, Core.Specification.AxiomsBeforeProcedureDecl n p ρ → Ax_t ρ)
    (ht : Triple πt params
      (fun ρ => Procedure.contractPre F (substProc S_o proc₀) ρ ∧ Ax_t ρ)
      [.block "" (ss.map (Core.Statement.Statement.subst S_o)) #[]]
      (Procedure.contractPost F (substProc S_o proc₀)) F) :
    Triple πs params
      (fun ρ => Procedure.contractPre F (proc₀.mapTys (LMonoTy.subst S_T) []) ρ ∧ Ax_s ρ)
      [.block "" (mapStmtsTys (LMonoTy.subst S_T) ss) #[]]
      (Procedure.contractPost F (proc₀.mapTys (LMonoTy.subst S_T) [])) F := by
  obtain ⟨hr, hc, hA⟩ := hE
  rw [Statements.mapStmtsTys_subst ss hdecl,
    show [Stmt.block "" (ss.map (Core.Statement.Statement.subst S_T)) #[]] =
      [Stmt.block "" ss #[]].map (Core.Statement.Statement.subst S_T) by
      simp [Statement_subst_block]]
  rw [show [Stmt.block "" (ss.map (Core.Statement.Statement.subst S_o)) #[]] =
      [Stmt.block "" ss #[]].map (Core.Statement.Statement.subst S_o) by
      simp [Statement_subst_block]] at ht
  -- the in-out parameters of the instances are those of `proc₀`
  have hkt : ListMap.keys (substProc S_o proc₀).header.getInoutParams =
      ListMap.keys proc₀.header.getInoutParams :=
    keys_getInoutParams_map proc₀.header.inputs proc₀.header.outputs _ _
  have hks : ListMap.keys (proc₀.mapTys (LMonoTy.subst S_T) []).header.getInoutParams =
      ListMap.keys proc₀.header.getInoutParams :=
    keys_getInoutParams_map proc₀.header.inputs proc₀.header.outputs _ _
  have hinout : ∀ id ∈ ListMap.keys proc₀.header.getInoutParams,
      ∃ τ, (id, τ) ∈ proc₀.header.inputs.toList := by
    intro id hid
    rw [ListMap.keys_eq_map_fst] at hid
    obtain ⟨⟨_, τ⟩, hm, rfl⟩ := List.mem_map.mp hid
    exact ⟨τ, (List.mem_filter.mp hm).1⟩
  -- a typed variable holds a value of its type in an entry satisfying the precondition
  have hσs : ∀ ρ : Imperative.Env Expression,
      Procedure.contractPre F (proc₀.mapTys (LMonoTy.subst S_T) []) ρ ∧ Ax_s ρ →
      WellFormedStore ρ.store ρ.factory → StoreHasTyping ρ.factory ρ.store (substTyping S_T Γ) := by
    rintro ρ ⟨⟨-, -, holdS, hinS, houtS⟩, -⟩ hwf x ty hx
    simp only [substTyping, Option.map_eq_some_iff] at hx
    obtain ⟨ty₀, hΓx, rfl⟩ := hx
    obtain ⟨τ, rfl, -⟩ := hΓ x ty₀ hΓx
    have hv_in : ∀ y τ', (y, τ') ∈ proc₀.header.inputs.toList → ∃ v, ρ.store y = some v ∧
        HasVal.valueOfTy ρ.factory v (LTy.subst S_T (.forAll [] τ')) := by
      intro y τ' hm
      obtain ⟨v, hv, hvt⟩ := hinS y (τ'.subst S_T)
        (List.mem_map_of_mem (f := fun p => (p.1, LMonoTy.subst S_T p.2)) hm)
      refine ⟨v, hv, hwf y v hv, ?_⟩
      simp only [LTy.subst, LTy.subst.go, LTy.toMonoType?, Option.some.injEq]
      exact hvt.symm
    have hv_out : ∀ y τ', (y, τ') ∈ proc₀.header.outputs.toList → ∃ v, ρ.store y = some v ∧
        HasVal.valueOfTy ρ.factory v (LTy.subst S_T (.forAll [] τ')) := by
      intro y τ' hm
      obtain ⟨v, hv, hvt⟩ := houtS y (τ'.subst S_T)
        (List.mem_map_of_mem (f := fun p => (p.1, LMonoTy.subst S_T p.2)) hm)
      refine ⟨v, hv, hwf y v hv, ?_⟩
      simp only [LTy.subst, LTy.subst.go, LTy.toMonoType?, Option.some.injEq]
      exact hvt.symm
    rcases hΓdom x _ hΓx with ⟨τ₁, hm⟩ | ⟨τ₁, hm⟩ | ⟨id, hid, rfl⟩
    · have := hin x τ₁ hm
      rw [hΓx] at this
      cases this
      exact hv_in x _ hm
    · have := hout x τ₁ hm
      rw [hΓx] at this
      cases this
      exact hv_out x _ hm
    · obtain ⟨τ₁, hm⟩ := hinout id hid
      have := hin id τ₁ hm
      rw [← hold id hid, hΓx] at this
      cases this
      obtain ⟨v, hv, hvt⟩ := hv_in id _ hm
      exact ⟨v, by rw [holdS id (by rw [hks]; exact hid)]; exact hv, hvt⟩
  refine triple_pullBack (ss := [Stmt.block "" ss #[]]) hOK hBN hopq hSo hinj hdom hΓ
    (noCalls_singleton (by rw [noCalls_eq_block]; exact hnc)) ⟨hA, trivial⟩ ⟨hc, trivial⟩
    ⟨hr, trivial⟩ (fun p hp => hD p (by simpa [Block.declaredTypes, Stmt.declaredTypes] using hp))
    (fun m hm => hmeas m (by simpa [Block.measures, Stmt.measures] using hm))
    (fun ρ h => h.1.2.1) hσs ?_ ?_ ht
  · rintro σ hσ ⟨σs, Fs⟩ ⟨σt, Ft⟩ hσq ⟨⟨hpreS, hFs, holdS, -, -⟩, haxS⟩ hP hP0 hFt hst hwft hwfs
      hσt hσs'
    simp only at hFs hFt hst hwft hwfs hσt hσs' hP hP0
    refine ⟨⟨?_, hFt, ?_, ?_, ?_⟩, hAxt _ (axioms_pullBack hP0 hσq hst hwft hwfs n p hax
      (hAxs _ haxS))⟩
    · intro l c hmem
      obtain ⟨c₀, hm, rfl⟩ := mem_substProc_pre hmem
      obtain ⟨he, hA'⟩ := hpre l c₀ hm
      have hs := hpreS l _ (List.mem_map_of_mem
        (f := fun p => (p.1, { p.2 with expr := Lambda.mapExprTys (LMonoTy.subst S_T) p.2.expr }))
        hm)
      simp only [mapExprTys_subst] at hs
      exact (check_iff hP hσq hFt hFs hst hwft hwfs hσt hσs' hA' he l _ _ _).mpr hs
    · intro id hid
      rw [hkt] at hid
      obtain ⟨τ, hm⟩ := hinout id hid
      have hΓid := hin id τ hm
      have hΓold := (hold id hid).trans hΓid
      obtain ⟨w₁, hw₁, -, hws₁⟩ := hσt (CoreIdent.mkOld id.name) (LTy.subst S_o (.forAll [] τ))
        (by simp [substTyping, hΓold])
      obtain ⟨w₂, hw₂, -, hws₂⟩ := hσt id (LTy.subst S_o (.forAll [] τ))
        (by simp [substTyping, hΓid])
      obtain ⟨v₁, hv₁, hp₁⟩ := hst.of_some' hw₁
      obtain ⟨v₂, hv₂, hp₂⟩ := hst.of_some' hw₂
      have hv : v₁ = v₂ := by
        have := holdS id (by rw [hks]; exact hid)
        simp only at this
        rw [hv₁, hv₂] at this
        exact Option.some.inj this
      subst hv
      show σt (CoreIdent.mkOld id.name) = σt id
      rw [hw₁, hw₂, SemValue.PullsBack.eq_of_sort hp₁ hp₂
        (LSort.toMonoTy_injective (Option.some.inj (hws₁.symm.trans hws₂)))]
    · intro id ty hmem
      obtain ⟨τ, hm, rfl⟩ := List.mem_map_snd_iff.mp hmem
      obtain ⟨w, hw, -, hws⟩ := hσt id (LTy.subst S_o (.forAll [] τ))
        (by simp [substTyping, hin id τ hm])
      refine ⟨w, hw, ?_⟩
      simp only [LTy.subst, LTy.subst.go, LTy.toMonoType?, Option.some.injEq] at hws
      exact hws.symm
    · intro id ty hmem
      obtain ⟨τ, hm, rfl⟩ := List.mem_map_snd_iff.mp hmem
      obtain ⟨w, hw, -, hws⟩ := hσt id (LTy.subst S_o (.forAll [] τ))
        (by simp [substTyping, hout id τ hm])
      refine ⟨w, hw, ?_⟩
      simp only [LTy.subst, LTy.subst.go, LTy.toMonoType?, Option.some.injEq] at hws
      exact hws.symm
  · rintro σ hσ ⟨σs, Fs⟩ ⟨σt, Ft⟩ hσq hP hP0 hFt hFs hst hwft hwfs hσt hσs' hpostT l c hmem
      hattr
    simp only at hFs hFt hst hwft hwfs hσt hσs' hP hP0
    obtain ⟨c₀, hm, rfl⟩ := mem_map_check hmem
    obtain ⟨he, hA'⟩ := hpost l c₀ hm
    have ht' := hpostT l { c₀ with expr := c₀.expr.applyTypeSubst S_o }
      (mem_substProc_post hm) hattr
    show Procedure.checkAsPredicate F ⟨σs, Fs⟩ l
      ⟨Lambda.mapExprTys (LMonoTy.subst S_T) c₀.expr, c₀.attr, c₀.md⟩
    rw [mapExprTys_subst]
    exact (check_iff hP hσq hFt hFs hst hwft hwfs hσt hσs' hA' he l _ _ _).mp ht'

end Entry

/-! ## The declarations of the output -/

section Decls

/-- The substitution the pass applies to a procedure of its input: it sends each type parameter
    of the procedure, and nothing else, to a nullary type constructor with the opaque prefix
    that `pre` declares, a different one for each. -/
private def SubstOK (proc : Procedure) (S : Subst) (pre : List Decl) : Prop :=
  (∀ a t, S.find? a = some t → a ∈ proc.header.typeArgs ∧
    ∃ n, t = .tcons n [] ∧ IsOpq n = true ∧ Decl.opaqueType n ∈ pre) ∧
  (∀ a b n, S.find? a = some (.tcons n []) → S.find? b = some (.tcons n []) → a = b) ∧
  ∀ a ∈ proc.header.typeArgs, S.find? a ≠ none

/-- What the pass makes of a declaration `d` of its input: a declaration `d'`, after the opaque
    type declarations `pre`. A procedure with type parameters is substituted (`substProc`); a
    lemma stays a lemma; every other declaration is kept. -/
private def BlockOf (d : Decl) (blk : List Decl) : Prop :=
  ∃ pre d', blk = pre ++ [d'] ∧ (∀ x ∈ pre, ∃ n, x = Decl.opaqueType n) ∧
    ((d' = d ∧ (∀ l md, d ≠ .lemma l md) ∧
        ∀ proc md, d = .proc proc md → proc.header.typeArgs = []) ∨
      (∃ l md l' md', d = .lemma l md ∧ d' = .lemma l' md') ∨
      ∃ proc md S, d = .proc proc md ∧ d' = .proc (substProc S proc) md ∧ SubstOK proc S pre)

/-- The declarations of the output of the pass for those of its input. -/
private def DeclsOf (ds out : List Decl) : Prop :=
  ∃ blks, List.Rel₂ BlockOf ds blks ∧ out = blks.flatten

/-- A declaration the facts read before a procedure leave alone: an opaque type, a lemma or a
    procedure. -/
private def Ignored (d : Decl) : Prop :=
  (∃ n, d = Decl.opaqueType n) ∨ (∃ l md, d = .lemma l md) ∨ ∃ q md, d = .proc q md

/-- Stops at the procedure named `n`. -/
private abbrev NotProcNamed (n : String) (d : Decl) : Bool :=
  match d with
  | .proc proc _ => proc.header.name.name != n
  | _ => true

/-- A left fold that ignores opaque type declarations leaves its accumulator unchanged over a
    list of them. -/
private theorem foldl_opaques {α : Type} (g : α → Decl → α)
    (hg : ∀ a d, Ignored d → g a d = a) :
    ∀ pre : List Decl, (∀ x ∈ pre, ∃ n, x = Decl.opaqueType n) →
      ∀ a, pre.foldl g a = a
  | [], _, _ => rfl
  | x :: xs, h, a => by
    simp only [List.foldl_cons]
    obtain ⟨m, rfl⟩ := h x List.mem_cons_self
    rw [hg a _ (.inl ⟨m, rfl⟩)]
    exact foldl_opaques g hg xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) a

/-- A right fold that ignores opaque type declarations leaves its accumulator unchanged over a
    list of them. -/
private theorem foldr_opaques {α : Type} (g : Decl → α → α)
    (hg : ∀ a d, Ignored d → g d a = a) :
    ∀ pre : List Decl, (∀ x ∈ pre, ∃ n, x = Decl.opaqueType n) →
      ∀ a, pre.foldr g a = a
  | [], _, _ => rfl
  | x :: xs, h, a => by
    simp only [List.foldr_cons]
    obtain ⟨m, rfl⟩ := h x List.mem_cons_self
    rw [foldr_opaques g hg xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) a]
    exact hg a _ (.inl ⟨m, rfl⟩)

/-- **A fold ignoring opaque types, lemmas and procedures reads the same declarations before a
    procedure** of the input and the output. -/
private theorem foldl_takeWhile {α : Type} (g : α → Decl → α)
    (hg : ∀ a d, Ignored d → g a d = a) (n : String) :
    ∀ {ds : List Decl} {blks : List (List Decl)}, List.Rel₂ BlockOf ds blks → ∀ init,
      (blks.flatten.takeWhile (NotProcNamed n)).foldl g init =
        (ds.takeWhile (NotProcNamed n)).foldl g init := by
  intro ds blks h
  induction h with
  | nil => intro _; rfl
  | @cons d blk ds blks hb _ ih =>
    intro init
    obtain ⟨pre, d', rfl, hpre, himg⟩ := hb
    have hpreT : ∀ x ∈ pre, NotProcNamed n x = true := fun x hx => by
      obtain ⟨m, rfl⟩ := hpre x hx; rfl
    have hpreF : ∀ a, pre.foldl g a = a := foldl_opaques g hg pre hpre
    have hsame : NotProcNamed n d' = NotProcNamed n d ∧ ∀ a, g a d' = g a d := by
      rcases himg with ⟨rfl, -, -⟩ | ⟨l, md, l', md', rfl, rfl⟩ | ⟨proc, md, S, rfl, rfl, -⟩
      · exact ⟨rfl, fun _ => rfl⟩
      · exact ⟨rfl, fun a => by rw [hg a _ (.inr (.inl ⟨l', md', rfl⟩)),
          hg a _ (.inr (.inl ⟨l, md, rfl⟩))]⟩
      · exact ⟨rfl, fun a => by rw [hg a _ (.inr (.inr ⟨_, md, rfl⟩)),
          hg a _ (.inr (.inr ⟨_, md, rfl⟩))]⟩
    simp only [List.flatten_cons, List.append_assoc, List.singleton_append]
    rw [List.takeWhile_append_of_pos hpreT, List.foldl_append, hpreF, List.takeWhile_cons,
      List.takeWhile_cons, hsame.1]
    split
    · simp only [List.foldl_cons, hsame.2]
      exact ih _
    · rfl

/-- `foldl_takeWhile` for right folds. -/
private theorem foldr_takeWhile {α : Type} (g : Decl → α → α)
    (hg : ∀ a d, Ignored d → g d a = a) (n : String) :
    ∀ {ds : List Decl} {blks : List (List Decl)}, List.Rel₂ BlockOf ds blks → ∀ init,
      (blks.flatten.takeWhile (NotProcNamed n)).foldr g init =
        (ds.takeWhile (NotProcNamed n)).foldr g init := by
  intro ds blks h
  induction h with
  | nil => intro _; rfl
  | @cons d blk ds blks hb _ ih =>
    intro init
    obtain ⟨pre, d', rfl, hpre, himg⟩ := hb
    have hpreT : ∀ x ∈ pre, NotProcNamed n x = true := fun x hx => by
      obtain ⟨m, rfl⟩ := hpre x hx; rfl
    have hpreF : ∀ a, pre.foldr g a = a := foldr_opaques g hg pre hpre
    have hsame : NotProcNamed n d' = NotProcNamed n d ∧ ∀ a, g d' a = g d a := by
      rcases himg with ⟨rfl, -, -⟩ | ⟨l, md, l', md', rfl, rfl⟩ | ⟨proc, md, S, rfl, rfl, -⟩
      · exact ⟨rfl, fun _ => rfl⟩
      · exact ⟨rfl, fun a => by rw [hg a _ (.inr (.inl ⟨l', md', rfl⟩)),
          hg a _ (.inr (.inl ⟨l, md, rfl⟩))]⟩
      · exact ⟨rfl, fun a => by rw [hg a _ (.inr (.inr ⟨_, md, rfl⟩)),
          hg a _ (.inr (.inr ⟨_, md, rfl⟩))]⟩
    simp only [List.flatten_cons, List.append_assoc, List.singleton_append]
    rw [List.takeWhile_append_of_pos hpreT, List.foldr_append, List.takeWhile_cons,
      List.takeWhile_cons, hsame.1]
    split
    · simp only [List.foldr_cons, hsame.2, ih]
      exact hpreF _
    · exact hpreF _

/-- Looking up a procedure ignores opaque type declarations in front of the declarations. -/
private theorem find_go_opaques (x : Expression.Ident) (rest : List Decl) :
    ∀ pre : List Decl, (∀ y ∈ pre, ∃ n, y = Decl.opaqueType n) →
      Program.find?.go .proc x (pre ++ rest) = Program.find?.go .proc x rest
  | [], _ => rfl
  | y :: ys, h => by
    obtain ⟨m, rfl⟩ := h y List.mem_cons_self
    simp only [List.cons_append, Program.find?.go, Decl.opaqueType, Decl.kind]
    exact find_go_opaques x rest ys (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- **The output finds a procedure where the input does**, the image of the input's. -/
private theorem find_go_declsOf (x : Expression.Ident) :
    ∀ {ds : List Decl} {blks : List (List Decl)}, List.Rel₂ BlockOf ds blks →
    ∀ {proc₀ : Procedure} {md : MetaData Expression},
      Program.find?.go .proc x ds = some (.proc proc₀ md) →
      ∃ pre proc', (∀ y ∈ pre, ∃ n, y = Decl.opaqueType n) ∧
        Program.find?.go .proc x blks.flatten = some (.proc proc' md) ∧
        (proc' = proc₀ ∧ proc₀.header.typeArgs = [] ∨
          ∃ S, proc' = substProc S proc₀ ∧ SubstOK proc₀ S pre) := by
  intro ds blks h
  induction h with
  | nil => intro _ _ h; cases h
  | @cons d blk ds blks hb _ ih =>
    intro proc₀ md hf
    obtain ⟨pre, d', rfl, hpre, himg⟩ := hb
    simp only [List.flatten_cons, List.append_assoc, List.singleton_append]
    rw [find_go_opaques x _ pre hpre]
    simp only [Program.find?.go] at hf ⊢
    rcases himg with ⟨rfl, -, hta⟩ | ⟨l, md₁, l', md', rfl, rfl⟩ | ⟨proc, md₁, S, rfl, rfl, hS⟩
    · split
      · rename_i hc
        simp only [hc, ↓reduceIte] at hf
        obtain rfl := Option.some.inj hf
        exact ⟨pre, proc₀, hpre, rfl, .inl ⟨rfl, hta _ _ rfl⟩⟩
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hf
        exact ih hf
    · simp only [Decl.kind] at hf ⊢
      exact ih hf
    · have hn : (substProc S proc).header.name = proc.header.name := rfl
      simp only [Decl.kind, Decl.name, hn] at hf ⊢
      split
      · rename_i hc
        simp only [hc, ↓reduceIte] at hf
        cases hf
        exact ⟨pre, _, hpre, rfl, .inr ⟨S, rfl, hS⟩⟩
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hf
        exact ih hf

end Decls

/-! ## The Core pass -/

section Pass

open Core.Transform

/-- Running `get >>= f` from `s` runs `f s` from `s`. -/
private theorem run_get_bind {α : Type} (f : CoreTransformState → CoreTransformM α)
    (s : CoreTransformState) :
    ((get : CoreTransformM CoreTransformState) >>= f).run s = (f s).run s := rfl

/-- Running the pipeline phase runs `genOpaqueTypeParams`, claiming the prefixes of its opaque
    types: it avoids the program's names with them only when they are not free, and always the
    names the state's factory mentions. -/
private theorem genOpaqueTypeParamsPipelinePhase_ok (program : Program) (s : CoreTransformState) :
    (genOpaqueTypeParamsPipelinePhase.transform program).run s =
      (Transform.withClaimedPrefixes "genOpaqueTypeParams" [opaqueTypePrefix, freeTyPrefix]
        program (fun free => genOpaqueTypeParams program (avoid := !free)
          (extra := factoryNames s.factory))
        (fun _ out => [opaqueTypePrefix, freeTyPrefix].filter
          (Transform.declaresWithPrefix out))).run s :=
  run_get_bind (fun st => Transform.withClaimedPrefixes "genOpaqueTypeParams"
    [opaqueTypePrefix, freeTyPrefix] program
    (fun free => genOpaqueTypeParams program (avoid := !free) (extra := factoryNames st.factory))
    (fun _ out => [opaqueTypePrefix, freeTyPrefix].filter (Transform.declaresWithPrefix out))) s

end Pass

/-! ## The declarations the pass returns -/

section PassDecls

/-- Sanitizing a name with the opaque prefix keeps the prefix. -/
private theorem sanitize_isOpq {s : String} (h : IsOpq s = true) :
    IsOpq (FreshPlainName.sanitize s) = true := by
  have h' : opaqueTypePrefix.toList <+: s.toList := (String.startsWith_string_iff).mp h
  show (FreshPlainName.sanitize s).startsWith opaqueTypePrefix = true
  rw [String.startsWith_string_iff]
  obtain ⟨t, ht⟩ := h'
  simp only [FreshPlainName.sanitize, String.toList_map, ← ht, List.map_append]
  exact List.prefix_append_of_prefix (by simp only [opaqueTypePrefix]; decide)

/-- A name the pass draws for a type parameter is new, kept by the generator, and has the opaque
    prefix. -/
private theorem genName_spec {taken : Std.HashSet String} {procName tv : String}
    {γ γ' : CoreGenState} {n : CoreIdent} (hwf : γ.WF)
    (h : CoreGenState.genAvoiding taken
      ⟨FreshPlainName.sanitize s!"{opaqueTypePrefix}_{procName}_{tv}", ()⟩ γ = (n, γ')) :
    γ'.WF ∧ n ∈ γ'.generated ∧ n ∉ γ.generated ∧ γ.generated ⊆ γ'.generated ∧
      IsOpq n.name = true := by
  obtain ⟨hwf', hmem, hfresh, hsub, -, γ₀, hgen⟩ := CoreGenState.genAvoiding_spec taken _ hwf h
  refine ⟨hwf', hmem, hfresh, hsub, ?_⟩
  rw [← hgen]
  simp only [CoreGenState.gen, StringGenState.gen]
  refine String.startsWith_append_of_startsWith _ (String.startsWith_append_of_startsWith _
    (sanitize_isOpq ?_))
  show (opaqueTypePrefix ++ "_" ++ procName ++ "_" ++ tv).startsWith opaqueTypePrefix = true
  rw [String.append_assoc, String.append_assoc, String.append_assoc]
  exact String.startsWith_append_self _ _

/-- The names `mkOpaqueSubst` draws: one per type variable, distinct, new and kept by the
    generator, with the opaque prefix. -/
private theorem names_post (taken : Std.HashSet String) (name : String) :
    ∀ (tyVars : List TyIdentifier) (γ : CoreGenState), γ.WF →
      Transform.PostGen (· = γ)
        (tyVars.mapM fun tv =>
          (do return (tv, (← genOpaqueTypeName taken name tv).name) :
            Transform.CoreTransformM _))
        fun names γ' => γ'.WF ∧ γ.generated ⊆ γ'.generated ∧ names.map (·.1) = tyVars ∧
          (∀ q ∈ names, (⟨q.2, ()⟩ : CoreIdent) ∈ γ'.generated ∧
            (⟨q.2, ()⟩ : CoreIdent) ∉ γ.generated ∧ IsOpq q.2 = true) ∧
          (names.map (·.2)).Nodup
  | [], γ, hwf => Transform.PostGen.pure fun g hg => by
      subst hg
      exact ⟨hwf, fun _ h => h, rfl, fun _ h => (by cases h), .nil⟩
  | tv :: rest, γ, hwf => by
    rw [List.mapM_cons]
    refine Transform.PostGen.bind (Q₁ := fun b γ₁ => ∃ n,
        CoreGenState.genAvoiding taken
          ⟨FreshPlainName.sanitize s!"{opaqueTypePrefix}_{name}_{tv}", ()⟩ γ = (n, γ₁) ∧
        b = (tv, n.name)) ?_ fun b => ?_
    · intro σ a σ' hσ hr
      simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, pure,
        ExceptT.pure, ExceptT.lift, liftM, monadLift, MonadLift.monadLift,
        genOpaqueTypeName] at hr
      obtain ⟨rfl, rfl⟩ := Transform.ok_pair_inj (show (Except.ok _, _) = _ from hr)
      subst hσ
      exact ⟨_, rfl, rfl⟩
    · refine Transform.PostGen.of_forall fun γ₁ hγ₁ => ?_
      obtain ⟨n, hg, rfl⟩ := hγ₁
      obtain ⟨hwf₁, hmem, hfresh, hsub, hopq⟩ := genName_spec hwf hg
      refine Transform.PostGen.bind (names_post taken name rest γ₁ hwf₁) fun bs =>
        Transform.PostGen.pure fun γ' ⟨hwf', hsub', hfst, hq, hnd⟩ => ⟨hwf',
          fun x hx => hsub' (hsub hx), by simp [hfst], fun q hq' => ?_, ?_⟩
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · exact ⟨hsub' hmem, hfresh, hopq⟩
        · obtain ⟨h1, h2, h3⟩ := hq q hq'
          exact ⟨h1, fun h => h2 (hsub h), h3⟩
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
        obtain ⟨q, hq', he⟩ := List.mem_map.mp hm
        exact (hq q hq').2.1 (by rw [he]; exact hmem)

/-- The substitution of `opaqueTypes names`, for distinct opaque-prefixed names, one per type
    variable of a procedure without duplicates removed, meets `SubstOK`. -/
private theorem substOK_opaqueTypes {proc : Procedure} {names : List (TyIdentifier × String)}
    (hfst : names.map (·.1) = proc.header.typeArgs.uniq) (hq : ∀ q ∈ names, IsOpq q.2 = true)
    (hnd : (names.map (·.2)).Nodup) :
    SubstOK proc (opaqueTypes names).2 (opaqueTypes names).1 := by
  simp only [opaqueTypes]
  refine ⟨fun a t h => ?_, fun a b n ha hb => ?_, fun a ha h => ?_⟩
  · rw [Subst.find?_ofNullaryConsts, Option.map_eq_some_iff] at h
    obtain ⟨q, hfind, rfl⟩ := h
    have hmem := List.mem_of_find?_eq_some hfind
    have hq1 : q.1 = a := by simpa using List.find?_some hfind
    refine ⟨?_, q.2, rfl, hq q hmem, List.mem_map.mpr ⟨q, hmem, rfl⟩⟩
    rw [← hq1]
    exact List.mem_dedup_of_mem _ _ (hfst ▸ List.mem_map_of_mem hmem)
  · rw [Subst.find?_ofNullaryConsts, Option.map_eq_some_iff] at ha hb
    obtain ⟨qa, hfa, hea⟩ := ha
    obtain ⟨qb, hfb, heb⟩ := hb
    have h1 : qa.1 = a := by simpa using List.find?_some hfa
    have h2 : qb.1 = b := by simpa using List.find?_some hfb
    injection hea with hna
    injection heb with hnb
    have := List.nodup_map_injOn hnd (List.mem_of_find?_eq_some hfa) (List.mem_of_find?_eq_some hfb)
      (hna.trans hnb.symm)
    rw [← h1, ← h2, this]
  · rw [Subst.find?_ofNullaryConsts] at h
    have ha' : a ∈ names.map (·.1) := hfst ▸ List.mem_of_mem_dedup _ _ ha
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp ha'
    simp only [Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq] at h
    exact h q hq' rfl

/-- The declarations `opaqueTypes` emits are opaque type declarations. -/
private theorem opaqueTypes_pre (names : List (TyIdentifier × String)) :
    ∀ x ∈ (opaqueTypes names).1, ∃ n, x = Decl.opaqueType n := by
  intro x hx
  simp only [opaqueTypes, List.mem_map] at hx
  obtain ⟨q, -, rfl⟩ := hx
  exact ⟨q.2, rfl⟩

/-- What the pass makes of a declaration `d`, drawing the names `ns`: a procedure or a lemma with
    no type parameters is kept and draws nothing; a procedure with type parameters becomes an
    opaque type for each of them, named by `ns`, followed by the procedure with its type
    parameters substituted (`substProc`); a lemma with type parameters likewise becomes opaque
    types followed by the lemma with them substituted; every other declaration is kept. -/
private def BlockWT (d : Decl) (blk : List Decl) (ns : List (TyIdentifier × String)) : Prop :=
  (blk = [d] ∧ ns = [] ∧ (∀ proc md, d = .proc proc md → proc.header.typeArgs.uniq = []) ∧
    ∀ l md, d = .lemma l md → l.typeArgs.uniq = []) ∨
  (∃ proc md, d = .proc proc md ∧ ns.map (·.1) = proc.header.typeArgs.uniq ∧
    blk = (opaqueTypes ns).1 ++ [.proc (substProc (opaqueTypes ns).2 proc) md]) ∨
  (∃ l md, d = .lemma l md ∧ ns.map (·.1) = l.typeArgs.uniq ∧
    blk = (opaqueTypes ns).1 ++
      [.lemma { l with typeArgs := [], e := l.e.applyTypeSubst (opaqueTypes ns).2 } md])

/-- The declarations of the output of `runAvoiding` for those of its input, drawing names that
    are opaque-prefixed and distinct across the whole run. -/
private def DeclsWT (ds out : List Decl) : Prop :=
  ∃ blks : List (List Decl × List (TyIdentifier × String)),
    List.Rel₂ (fun d b => BlockWT d b.1 b.2) ds blks ∧ out = (blks.map (·.1)).flatten ∧
    (∀ q ∈ (blks.map (·.2)).flatten, IsOpq q.2 = true) ∧
    (((blks.map (·.2)).flatten).map (·.2)).Nodup

/-- `mkOpaqueSubst` draws names it never drew before, which the generator keeps. -/
private theorem mkOpaqueSubst_postWT (taken : Std.HashSet String) (name : String)
    (tyVars : List TyIdentifier) (γ : CoreGenState) (hwf : γ.WF) :
    Transform.PostGen (· = γ) (mkOpaqueSubst taken name tyVars) fun r γ' => γ'.WF ∧
      γ.generated ⊆ γ'.generated ∧
      ∃ ns, r = opaqueTypes ns ∧ ns.map (·.1) = tyVars ∧
        (∀ q ∈ ns, (⟨q.2, ()⟩ : CoreIdent) ∈ γ'.generated ∧
          (⟨q.2, ()⟩ : CoreIdent) ∉ γ.generated ∧ IsOpq q.2 = true) ∧
        (ns.map (·.2)).Nodup := by
  unfold mkOpaqueSubst
  exact Transform.PostGen.bind (names_post taken name tyVars γ hwf) fun names =>
    Transform.PostGen.pure fun _ h =>
      ⟨h.1, h.2.1, names, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The state `foldlM` keeps: a well-formed generator holding every name drawn so far. -/
private abbrev DrawnIn (drawn : List String) (γ : CoreGenState) : Prop :=
  γ.WF ∧ ∀ n ∈ drawn, (⟨n, ()⟩ : CoreIdent) ∈ γ.generated

/-- What a step of `runAvoiding` does with a declaration, from a state that holds the names
    `drawn`: it appends the block of the declaration, drawing new opaque-prefixed names. -/
private abbrev StepWT (acc : Array Decl) (d : Decl) (drawn : List String) (acc' : Array Decl)
    (γ' : CoreGenState) : Prop :=
  ∃ blk ns, BlockWT d blk ns ∧ acc'.toList = acc.toList ++ blk ∧
    DrawnIn (drawn ++ ns.map (·.2)) γ' ∧ (∀ q ∈ ns, IsOpq q.2 = true) ∧
    (ns.map (·.2)).Nodup ∧ ∀ q ∈ ns, q.2 ∉ drawn

/-- Folding a step that turns each declaration into its block, drawing new names, returns the
    accumulator followed by the blocks, with all the names drawn distinct. -/
private theorem foldlM_postWT {f : Array Decl → Decl → Transform.CoreTransformM (Array Decl)}
    (hf : ∀ acc d drawn, Transform.PostGen (DrawnIn drawn) (f acc d) (StepWT acc d drawn)) :
    ∀ (ds : List Decl) (acc : Array Decl) (drawn : List String),
      Transform.PostGen (DrawnIn drawn) (ds.foldlM f acc) fun out γ' => γ'.WF ∧
        ∃ blks : List (List Decl × List (TyIdentifier × String)),
          List.Rel₂ (fun d b => BlockWT d b.1 b.2) ds blks ∧
          out.toList = acc.toList ++ (blks.map (·.1)).flatten ∧
          (∀ q ∈ (blks.map (·.2)).flatten, IsOpq q.2 = true) ∧
          (((blks.map (·.2)).flatten).map (·.2)).Nodup ∧
          ∀ q ∈ (blks.map (·.2)).flatten, q.2 ∉ drawn
  | [], acc, drawn => Transform.PostGen.pure fun _ h => ⟨h.1, [], .nil, by simp, by simp, by simp,
      by simp⟩
  | d :: ds, acc, drawn => by
    rw [List.foldlM_cons]
    refine Transform.PostGen.bind (hf acc d drawn) fun acc' => ?_
    refine Transform.PostGen.of_forall fun γ ⟨blk, ns, hb, he, hdrawn, hopq, hnd, hfresh⟩ => ?_
    refine Transform.PostGen.mono (foldlM_postWT hf ds acc' (drawn ++ ns.map (·.2)))
      (fun _ h => h ▸ hdrawn) ?_
    intro out _ ⟨hwf', blks, hr, he', hopq', hnd', hfresh'⟩
    refine ⟨hwf', (blk, ns) :: blks, .cons hb hr, by simp [he', he], ?_, ?_, ?_⟩
    · intro q hq
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at hq
      rcases hq with hq | hq
      · exact hopq q hq
      · exact hopq' q hq
    · simp only [List.map_cons, List.flatten_cons, List.map_append]
      refine List.nodup_append.mpr ⟨hnd, hnd', fun a ha b hb' hab => ?_⟩
      subst hab
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb'
      exact hfresh' q hq (List.mem_append_right _ ha)
    · intro q hq hqd
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at hq
      rcases hq with hq | hq
      · exact hfresh q hq hqd
      · exact hfresh' q hq (List.mem_append_left _ hqd)

/-- Drawing names `mkOpaqueSubst` returns from a state holding `drawn` gives the names of a
    step. -/
private theorem drawn_of_mkOpaqueSubst {drawn : List String} {γ γ' : CoreGenState}
    (hd : DrawnIn drawn γ) {ns : List (TyIdentifier × String)} (hwf' : γ'.WF)
    (hsub : γ.generated ⊆ γ'.generated)
    (hq : ∀ q ∈ ns, (⟨q.2, ()⟩ : CoreIdent) ∈ γ'.generated ∧
      (⟨q.2, ()⟩ : CoreIdent) ∉ γ.generated ∧ IsOpq q.2 = true) :
    DrawnIn (drawn ++ ns.map (·.2)) γ' ∧ (∀ q ∈ ns, IsOpq q.2 = true) ∧
      ∀ q ∈ ns, q.2 ∉ drawn := by
  refine ⟨⟨hwf', fun n hn => ?_⟩, fun q hq' => (hq q hq').2.2, fun q hq' hqd => ?_⟩
  · rcases List.mem_append.mp hn with hn | hn
    · exact hsub (hd.2 n hn)
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hn
      exact (hq q hq').1
  · exact (hq q hq').2.1 (hd.2 _ hqd)

/-- What a block-building step returns for a declaration: its block, drawing new names. -/
private abbrev BlockStep (d : Decl) (drawn : List String) (blk : List Decl) (γ' : CoreGenState) :
    Prop :=
  ∃ ns, BlockWT d blk ns ∧ DrawnIn (drawn ++ ns.map (·.2)) γ' ∧ (∀ q ∈ ns, IsOpq q.2 = true) ∧
    (ns.map (·.2)).Nodup ∧ ∀ q ∈ ns, q.2 ∉ drawn

/-- **What `genOpaqueProc` makes of a procedure**: from a well-formed generator that has drawn
    `drawn`, the block of opaque types for the procedure's type parameters followed by the
    procedure with them substituted (`BlockWT`), with the opaque types' names opaque-prefixed,
    distinct, new to `drawn`, and drawn by the generator it ends with, which stays well
    formed. -/
private theorem genOpaqueProc_postWT (taken : Std.HashSet String) (proc : Procedure)
    (md : MetaData Expression) (drawn : List String) :
    Transform.PostGen (DrawnIn drawn) (genOpaqueProc taken proc md)
      (BlockStep (.proc proc md) drawn) := by
  unfold genOpaqueProc
  dsimp only
  split
  · rename_i hempty
    refine Transform.PostGen.pure fun γ hd => ⟨[], .inl ⟨rfl, rfl,
      fun q md' h => ?_, fun _ _ h => by cases h⟩, by simpa using hd, by simp, by simp,
      by simp⟩
    cases h; exact List.isEmpty_iff.mp hempty
  · refine Transform.PostGen.of_forall fun γ hd => ?_
    refine Transform.PostGen.bind (mkOpaqueSubst_postWT taken _ _ γ hd.1) fun r => ?_
    obtain ⟨decls, S⟩ := r
    refine Transform.PostGen.pure fun γ' h => ?_
    obtain ⟨hwf', hsub, ns, he, hfst, hq, hnd⟩ := h
    cases he
    obtain ⟨hd', hopq, hfresh⟩ := drawn_of_mkOpaqueSubst hd hwf' hsub hq
    exact ⟨ns, Or.inr (Or.inl ⟨proc, md, rfl, hfst, rfl⟩), hd', hopq, hnd, hfresh⟩

/-- **What `genOpaqueLemma` makes of a lemma**: from a well-formed generator that has drawn
    `drawn`, the block of opaque types for the lemma's type parameters followed by the lemma
    with them substituted (`BlockWT`), with the opaque types' names opaque-prefixed, distinct,
    new to `drawn`, and drawn by the generator it ends with, which stays well formed. -/
private theorem genOpaqueLemma_postWT (taken : Std.HashSet String) (l : Lemma)
    (md : MetaData Expression) (drawn : List String) :
    Transform.PostGen (DrawnIn drawn) (genOpaqueLemma taken l md)
      (BlockStep (.lemma l md) drawn) := by
  unfold genOpaqueLemma
  dsimp only
  split
  · rename_i hempty
    have hl : ∀ l' md', Decl.lemma l md = .lemma l' md' → l'.typeArgs.uniq = [] := by
      intro l' md' h
      cases h
      exact List.isEmpty_iff.mp hempty
    have hp : ∀ proc md', Decl.lemma l md = .proc proc md' → proc.header.typeArgs.uniq = [] := by
      intro _ _ h
      cases h
    exact Transform.PostGen.pure fun γ hd => ⟨[], Or.inl ⟨rfl, rfl, hp, hl⟩, by simpa using hd,
      by simp, by simp, by simp⟩
  · refine Transform.PostGen.of_forall fun γ hd => ?_
    refine Transform.PostGen.bind (mkOpaqueSubst_postWT taken _ _ γ hd.1) fun r => ?_
    obtain ⟨decls, S⟩ := r
    refine Transform.PostGen.pure fun γ' h => ?_
    obtain ⟨hwf', hsub, ns, he, hfst, hq, hnd⟩ := h
    cases he
    obtain ⟨hd', hopq, hfresh⟩ := drawn_of_mkOpaqueSubst hd hwf' hsub hq
    exact ⟨ns, Or.inr (Or.inr ⟨l, md, rfl, hfst, rfl⟩), hd', hopq, hnd, hfresh⟩

/-- **What `runAvoiding` makes of the declarations** (`DeclsWT`). -/
private theorem runAvoiding_postWT (taken : Std.HashSet String) (p : Program) :
    Transform.PostGen CoreGenState.WF (runAvoiding taken p) fun out γ' =>
      γ'.WF ∧ DeclsWT p.decls out.decls := by
  unfold runAvoiding
  refine Transform.PostGen.mono (P := DrawnIn []) ?_
    (fun _ h => ⟨h, fun _ hn => by cases hn⟩) fun _ _ h => h
  refine Transform.PostGen.bind (foldlM_postWT ?_ p.decls #[] []) fun out =>
    Transform.PostGen.pure fun _ ⟨hwf, blks, hr, he, hopq, hnd, _⟩ =>
      ⟨hwf, blks, hr, by simpa using he, hopq, hnd⟩
  intro acc d drawn
  have kept : ∀ γ', DrawnIn drawn γ' →
      (∀ proc md, d = .proc proc md → proc.header.typeArgs.uniq = []) →
      (∀ l md, d = .lemma l md → l.typeArgs.uniq = []) →
      StepWT acc d drawn (acc.push d) γ' :=
    fun γ' hd hp hl => ⟨[d], [], Or.inl ⟨rfl, rfl, hp, hl⟩, by simp, by simpa using hd, by simp,
      by simp, by simp⟩
  have ofBlock : ∀ {m : Transform.CoreTransformM (List Decl)},
      Transform.PostGen (DrawnIn drawn) m (BlockStep d drawn) →
      Transform.PostGen (DrawnIn drawn) (do let c ← m; pure (acc ++ c.toArray))
        (StepWT acc d drawn) :=
    fun hm => Transform.PostGen.bind hm fun blk =>
      Transform.PostGen.pure fun _ ⟨ns, hb, hd, hopq, hnd, hfresh⟩ =>
        ⟨blk, ns, hb, by simp, hd, hopq, hnd, hfresh⟩
  cases d with
  | proc q md =>
    dsimp only
    split
    · rename_i hempty
      exact Transform.PostGen.pure fun γ' hd => kept γ' hd
        (fun _ _ h => by
          cases h
          rw [List.isEmpty_iff.mp hempty]; rfl)
        fun _ _ h => by cases h
    · split
      · exact Transform.PostGen.throw
      · exact ofBlock (genOpaqueProc_postWT taken q md drawn)
  | lemma l md => exact ofBlock (genOpaqueLemma_postWT taken l md drawn)
  | _ =>
    exact Transform.PostGen.pure fun γ' hd => kept γ' hd (fun _ _ h => by cases h)
      fun _ _ h => by cases h

/-- The structure `BlockWT` records gives the one `BlockOf` records, for distinct
    opaque-prefixed names. -/
private theorem blockOf_of_blockWT {d : Decl} {blk : List Decl} {ns : List (TyIdentifier × String)}
    (hb : BlockWT d blk ns) (hq : ∀ q ∈ ns, IsOpq q.2 = true) (hnd : (ns.map (·.2)).Nodup) :
    BlockOf d blk := by
  rcases hb with ⟨rfl, rfl, hpk, hlk⟩ | ⟨proc, md, rfl, hfst, rfl⟩ | ⟨l, md, rfl, -, rfl⟩
  · by_cases hl : ∃ l md, d = .lemma l md
    · obtain ⟨l, md, rfl⟩ := hl
      exact ⟨[], _, rfl, fun _ h => (by cases h), .inr (.inl ⟨l, md, l, md, rfl, rfl⟩)⟩
    · refine ⟨[], d, rfl, fun _ h => (by cases h), .inl ⟨rfl, fun l md h => hl ⟨l, md, h⟩,
        fun proc md h => ?_⟩⟩
      cases hta : proc.header.typeArgs with
      | nil => rfl
      | cons a as =>
        have : a ∈ proc.header.typeArgs.uniq := List.mem_of_mem_dedup _ _ (by simp [hta])
        rw [hpk proc md h] at this
        cases this
  · exact ⟨_, _, rfl, opaqueTypes_pre ns,
      .inr (.inr ⟨proc, md, _, rfl, rfl, substOK_opaqueTypes hfst hq hnd⟩)⟩
  · exact ⟨_, _, rfl, opaqueTypes_pre ns, .inr (.inl ⟨l, md, _, md, rfl, rfl⟩)⟩

/-- The structure `DeclsWT` records gives the one `DeclsOf` records. -/
private theorem declsOf_of_declsWT {ds out : List Decl} (h : DeclsWT ds out) :
    DeclsOf ds out := by
  obtain ⟨blks, hr, rfl, hq, hnd⟩ := h
  refine ⟨blks.map (·.1), ?_, rfl⟩
  induction hr with
  | nil => exact .nil
  | cons hb _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.mem_append] at hq hnd ⊢
    exact .cons (blockOf_of_blockWT hb (fun q h => hq q (.inl h)) (List.nodup_append.mp hnd).1)
      (ih (fun q h => hq q (.inr h)) (List.nodup_append.mp hnd).2.1)

/-- **What `runAvoiding` makes of the declarations** (`DeclsOf`). -/
private theorem runAvoiding_post (taken : Std.HashSet String) (p : Program) :
    Transform.PostGen CoreGenState.WF (runAvoiding taken p) fun out γ' =>
      γ'.WF ∧ DeclsOf p.decls out.decls :=
  Transform.PostGen.mono (runAvoiding_postWT taken p) (fun _ h => h)
    fun _ _ h => ⟨h.1, declsOf_of_declsWT h.2⟩

/-- What closing the type variables of lemmas makes of a declaration: a lemma becomes opaque type
    declarations and a lemma; every other declaration is kept. -/
private def CloseOf (d : Decl) (blk : List Decl) : Prop :=
  ((∀ l md, d ≠ .lemma l md) → blk = [d]) ∧ ∀ l md, d = .lemma l md →
    ∃ pre l', blk = pre ++ [.lemma l' md] ∧ ∀ x ∈ pre, ∃ n, x = Decl.opaqueType n

/-- Folding a step that turns each declaration into its closed block (`CloseOf`) returns the
    accumulator followed by the closed blocks of the declarations. -/
private theorem foldl_close {α : Type} {f : Array Decl × α → Decl → Array Decl × α}
    (hf : ∀ a d, ∃ blk, CloseOf d blk ∧ (f a d).1.toList = a.1.toList ++ blk) :
    ∀ (ds : List Decl) (a : Array Decl × α), ∃ blks, List.Rel₂ CloseOf ds blks ∧
      (ds.foldl f a).1.toList = a.1.toList ++ blks.flatten
  | [], a => ⟨[], .nil, by simp⟩
  | d :: ds, a => by
    obtain ⟨blk, hb, he⟩ := hf a d
    obtain ⟨blks, hr, he'⟩ := foldl_close hf ds (f a d)
    exact ⟨blk :: blks, .cons hb hr, by simp [List.foldl_cons, he', he]⟩

/-- Closing a list of opaque type declarations returns it unchanged. -/
private theorem close_opaques :
    ∀ {pre : List Decl} {cs : List (List Decl)}, (∀ x ∈ pre, ∃ n, x = Decl.opaqueType n) →
      List.Rel₂ CloseOf pre cs → cs.flatten = pre
  | [], _, _, h => by cases h; rfl
  | x :: xs, _, hp, .cons h hs => by
    obtain ⟨n, rfl⟩ := hp x List.mem_cons_self
    rw [List.flatten_cons, h.1 (fun _ _ h => by cases h),
      close_opaques (fun y hy => hp y (List.mem_cons_of_mem _ hy)) hs]
    rfl

/-- Closing the declarations of a block of `d` gives a block of `d`. -/
private theorem blockOf_close {d : Decl} {blk : List Decl} (hb : BlockOf d blk)
    {cs : List (List Decl)} (hc : List.Rel₂ CloseOf blk cs) : BlockOf d cs.flatten := by
  obtain ⟨pre, d', rfl, hpre, himg⟩ := hb
  obtain ⟨cs₁, cs₂, rfl, h₁, h₂⟩ := List.Rel₂.append_inv hc
  rw [List.flatten_append, close_opaques hpre h₁]
  obtain ⟨c, hc', h0⟩ : ∃ c, CloseOf d' c ∧ cs₂ = [c] := by
    cases h₂ with
    | cons h hs => cases hs; exact ⟨_, h, rfl⟩
  subst h0
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rcases himg with ⟨rfl, hl, hp⟩ | ⟨l, md, l', md', rfl, rfl⟩ | ⟨proc, md, S, rfl, rfl, hS⟩
  · exact ⟨pre, d', by rw [hc'.1 hl], hpre, .inl ⟨rfl, hl, hp⟩⟩
  · obtain ⟨pre₂, l'', he, hpre₂⟩ := hc'.2 l' md' rfl
    refine ⟨pre ++ pre₂, .lemma l'' md', by rw [he, List.append_assoc], fun x hx => ?_,
      .inr (.inl ⟨l, md, l'', md', rfl, rfl⟩)⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hpre x hx
    · exact hpre₂ x hx
  · exact ⟨pre, _, by rw [hc'.1 (fun _ _ h => by cases h)], hpre,
      .inr (.inr ⟨proc, md, S, rfl, rfl, hS⟩)⟩

/-- Closing the declarations of the blocks of `ds` gives blocks of `ds`. -/
private theorem rel₂_blockOf_close :
    ∀ {ds : List Decl} {blks : List (List Decl)} {cbs : List (List (List Decl))},
      List.Rel₂ BlockOf ds blks → List.Rel₂ (List.Rel₂ CloseOf) blks cbs →
      List.Rel₂ BlockOf ds (cbs.map List.flatten)
  | [], _, _, .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hb hbs, .cons hc hcs =>
    .cons (blockOf_close hb hc) (rel₂_blockOf_close hbs hcs)

/-- Closing the declarations of an output of `ds` gives an output of `ds`. -/
private theorem declsOf_flatten_close {ds out : List Decl} (h : DeclsOf ds out)
    {cs : List (List Decl)} (hc : List.Rel₂ CloseOf out cs) : DeclsOf ds cs.flatten := by
  obtain ⟨blks, hr, rfl⟩ := h
  obtain ⟨cbs, hcb, rfl⟩ := List.Rel₂.flatten_inv hc
  exact ⟨cbs.map List.flatten, rel₂_blockOf_close hr hcb, List.flatten_flatten⟩

/-- Folding the lemma-closing step over an output of `ds` gives an output of `ds`. -/
private theorem declsOf_foldl_close {α : Type} {f : Array Decl × α → Decl → Array Decl × α}
    (hf : ∀ a d, ∃ blk, CloseOf d blk ∧ (f a d).1.toList = a.1.toList ++ blk)
    {ds out : List Decl} (h : DeclsOf ds out) (a : α) :
    DeclsOf ds (out.foldl f (#[], a)).1.toList := by
  obtain ⟨cs, hc, he⟩ := foldl_close hf out (#[], a)
  rw [he]
  exact declsOf_flatten_close h hc

/-- **Closing the type variables of lemmas keeps `DeclsOf`.** -/
private theorem declsOf_close {ds : List Decl} {p : Program} (h : DeclsOf ds p.decls)
    (taken : Std.HashSet String) : DeclsOf ds (closeLemmaTypeVarsAvoiding taken p).decls := by
  unfold closeLemmaTypeVarsAvoiding
  refine declsOf_foldl_close (fun a d => ?_) h taken
  cases d with
  | lemma l md =>
    refine ⟨_, ⟨fun hn => absurd rfl (hn l md), fun l₀ md₀ he => ?_⟩,
      by simp only [Array.toList_append]; exact rfl⟩
    cases he
    split
    · exact ⟨[], l, rfl, by simp⟩
    · exact ⟨_, _, rfl, fun x hx => by
        simp only [opaqueTypes, List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact ⟨_, rfl⟩⟩
  | _ => exact ⟨_, ⟨fun _ => rfl, fun _ _ h => by cases h⟩, by simp⟩

/-- **What `genOpaqueTypeParams` makes of the declarations** (`DeclsOf`). -/
private theorem genOpaqueTypeParams_post (p : Program) (avoid : Bool) (extra : List String) :
    Transform.PostGen CoreGenState.WF (genOpaqueTypeParams p avoid extra) fun r _ =>
      DeclsOf p.decls r.2.decls := by
  unfold genOpaqueTypeParams
  exact Transform.PostGen.bind (runAvoiding_post _ p) fun _ =>
    Transform.PostGen.pure fun _ ⟨_, h⟩ => declsOf_close h _

/-- **What a run of the pipeline phase makes of the declarations**, from a well-formed generator
    state. -/
private theorem pipelinePhase_declsOf {p out : Program} {s s' : Transform.CoreTransformState}
    {changed : Bool} (hwf : s.genState.WF)
    (h : (genOpaqueTypeParamsPipelinePhase.transform p).run s = (.ok (changed, out), s')) :
    DeclsOf p.decls out.decls := by
  rw [genOpaqueTypeParamsPipelinePhase_ok] at h
  obtain ⟨_, _, s₀, _, ht, hg, rfl⟩ := Transform.withClaimedPrefixes_run h
  exact genOpaqueTypeParams_post p _ _ s₀ _ _ (hg ▸ hwf) ht

/-- **The output's factory before a procedure is the input's.** -/
private theorem factoryBefore_eq {p out : Program} (h : DeclsOf p.decls out.decls)
    (f : String) : out.factoryBeforeProcedure f = p.factoryBeforeProcedure f := by
  obtain ⟨blks, hr, he⟩ := h
  unfold Program.factoryBeforeProcedure Program.declsBeforeProcedure
  rw [he]
  refine foldl_takeWhile Decl.addToRuntimeFactory (fun a d hd => ?_) f hr _
  rcases hd with ⟨n, rfl⟩ | ⟨l, md, rfl⟩ | ⟨q, md, rfl⟩ <;> rfl

/-- **The output assumes the axioms before a procedure the input does.** -/
private theorem axiomsBefore_iff {p out : Program} (h : DeclsOf p.decls out.decls)
    (f : String) (ρ : Imperative.Env Expression) :
    Core.Specification.AxiomsBeforeProcedureDecl f out ρ ↔
      Core.Specification.AxiomsBeforeProcedureDecl f p ρ := by
  obtain ⟨blks, hr, he⟩ := h
  unfold Core.Specification.AxiomsBeforeProcedureDecl Program.declsBeforeProcedure
  rw [he]
  refine Iff.of_eq (foldr_takeWhile (fun d acc => match d with
      | .ax a _ => Expression.eval ρ.factory ρ.store a.e = some (HasBool.ttVal ρ.factory) ∧ acc
      | .distinct _ es _ => List.Pairwise (fun e₁ e₂ =>
          Expression.eval ρ.factory ρ.store e₁ ≠ Expression.eval ρ.factory ρ.store e₂) es ∧ acc
      | _ => acc) (fun a d hd => ?_) f hr True)
  rcases hd with ⟨n, rfl⟩ | ⟨l, md, rfl⟩ | ⟨q, md, rfl⟩ <;> rfl

/-- **The output finds the image of each procedure the input finds.** -/
private theorem findProc_declsOf {p out : Program} (h : DeclsOf p.decls out.decls)
    {f : String} {proc₀ : Procedure} (hf : p.findProcByString? f = some proc₀) :
    ∃ pre proc', (∀ y ∈ pre, ∃ n, y = Decl.opaqueType n) ∧
      out.findProcByString? f = some proc' ∧
      (proc' = proc₀ ∧ proc₀.header.typeArgs = [] ∨
        ∃ S, proc' = substProc S proc₀ ∧ SubstOK proc₀ S pre) := by
  obtain ⟨blks, hr, he⟩ := h
  unfold Program.findProcByString? Program.find? at hf ⊢
  rw [he]
  rcases hd : Program.find?.go .proc ⟨f, ()⟩ p.decls with _ | d
  · rw [hd] at hf; cases hf
  rw [hd] at hf
  have hk : d.kind = .proc := by
    have := Program.find?_kind (p := p) (k := .proc) (x := ⟨f, ()⟩) (d := d) hd
    exact this
  cases d with
  | proc q md =>
    cases hf
    obtain ⟨pre, proc', hpre, hf', himg⟩ := find_go_declsOf _ hr hd
    exact ⟨pre, proc', hpre, by rw [hf']; rfl, himg⟩
  | _ => cases hk

/-! ### What type checking gives the body and the contract -/

section Typing

open Core.TypeSpec Strata.Util

/-- The no-opaque-name collector of a list. -/
private abbrev NoOpqs (ss : List Statement) : Prop :=
  ∀ b ∈ stmtsCollect (fun e => [e.allTyNames (!IsOpq ·)]) (fun t => [t.allTyNames (!IsOpq ·)])
    ss, b = true

/-- The no-opaque-name collector. -/
private abbrev NoOpq (s : Statement) : Prop :=
  ∀ b ∈ stmtCollect (fun e => [e.allTyNames (!IsOpq ·)]) (fun t => [t.allTyNames (!IsOpq ·)]) s,
    b = true

/-- A well-typed expression with no opaque-prefixed name is `OTyped`, and its annotations agree
    with a typing extending the scopes. -/
private theorem exprWT_oTyped {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (he : ExprWellTyped C ts e mty)
    (hn : e.allTyNames (!IsOpq ·) = true) {Γ : VarTyping Expression}
    (hΓ : ∀ x ty, ts.find? x = some ty → Γ x = some ty) :
    OTyped e (.forAll [] mty) ∧ Γ.annotates (HasFvars.getTypedFvars (P := Expression) e) := by
  refine ⟨⟨mty, rfl, he.1, hn⟩, fun x ty hx => ?_⟩
  simp only [HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap] at hx
  obtain ⟨⟨y, τ?⟩, hy, he'⟩ := hx
  cases τ? with
  | none => cases he'
  | some τ =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact hΓ _ _ (he.2.2.fvarsDeclared _ _ hy)


/-- What a typed command gives: its right-hand sides and conditions are typed, and it declares
    variables at monotypes without opaque-prefixed names; a typing extending its entry scopes,
    extended with its definitions, extends its exit scopes. -/
private theorem cmdWT_typed {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {c : Imperative.Cmd Expression} (h : CmdWellTyped C ts c ts')
    (hn : NoOpq (.cmd (.cmd c))) {Γ : VarTyping Expression}
    (hΓ : ∀ x ty, ts.find? x = some ty → Γ x = some ty) :
    Stmt.rhsTyped OTyped Γ (.cmd (.cmd c) : Statement) ∧
    Stmt.condsTyped OTyped (.cmd (.cmd c) : Statement) ∧
    (∀ q ∈ Stmt.declaredTypes (.cmd (.cmd c) : Statement), ∃ τ, q.2 = .forAll [] τ ∧
      τ.allTyNames (!IsOpq ·) = true) ∧
    (∀ x ty, ts'.find? x = some ty →
      (Γ.extend (Stmt.typedDefinedVars (.cmd (.cmd c) : Statement))) x = some ty) := by
  have hext : ∀ (x : Expression.Ident) (ty : Expression.Ty),
      Strata.Util.HMaps.Equiv ts' (ts.insert x ty) → ∀ y t, ts'.find? y = some t →
        (Γ.extend [(x, ty)]) y = some t := by
    intro x ty heq y t hy
    rw [heq.find?] at hy
    simp only [VarTyping.extend, List.find?_cons, List.find?_nil]
    by_cases hxy : x = y
    · subst hxy
      rw [Strata.Util.HMaps.find?_insert_self] at hy
      simp [hy]
    · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ (Ne.symm hxy)] at hy
      have : (x == y) = false := beq_false_of_ne hxy
      simp only [this]
      exact hΓ _ _ hy
  have hsame : Strata.Util.HMaps.Equiv ts' ts → ∀ y t, ts'.find? y = some t → Γ y = some t :=
    fun heq y t hy => hΓ y t (by rw [← heq.find?]; exact hy)
  have hsimp : ∀ e, e ∈ Statement.cmdExprs (.cmd c) → e.allTyNames (!IsOpq ·) = true :=
    fun e he => hn _ (by
      simp only [stmtCollect, stmtOwnCollect, cmdCollect, List.mem_append, List.mem_flatMap,
        List.mem_singleton]
      exact .inl (.inr ⟨e, he, rfl⟩))
  have htys : ∀ ty, ty ∈ CmdExt.initTypes (P := Expression) (.cmd c) →
      ty.toMonoTypeUnsafe.allTyNames (!IsOpq ·) = true :=
    fun ty hty => hn _ (by
      simp only [stmtCollect, stmtOwnCollect, cmdCollect, List.mem_append, List.mem_flatMap,
        List.mem_singleton]
      exact .inl (.inl (.inl ⟨ty, hty, rfl⟩)))
  have hnodecl : ∀ c' : Imperative.Cmd Expression, Cmd.typedDefinedVars c' = [] →
      ∀ q ∈ Stmt.declaredTypes (.cmd (.cmd c') : Statement), ∃ τ, q.2 = .forAll [] τ ∧
        τ.allTyNames (!IsOpq ·) = true := fun c' hc' q hq => by
    simp [Stmt.declaredTypes, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
      hc'] at hq
  cases h with
  | init_det x xty e mty md _ hx _ hxty _ he heq =>
    subst hxty
    have ho := (exprWT_oTyped he (hsimp e (by simp [Statement.cmdExprs, Cmd.readExprs,
      ExprOrNondet.toList])) hΓ).1
    have hT := htys (.forAll [] mty) (by simp [CmdExt.initTypes, Cmd.initTypes])
    refine ⟨ho, trivial, fun q hq => ?_, hext _ _ heq⟩
    simp only [Stmt.declaredTypes, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
      Cmd.typedDefinedVars, List.mem_singleton] at hq
    subst hq
    exact ⟨mty, rfl, hT⟩
  | init_nondet x xty mty md _ hx hxty _ heq =>
    subst hxty
    have hT := htys (.forAll [] mty) (by simp [CmdExt.initTypes, Cmd.initTypes])
    refine ⟨trivial, trivial, fun q hq => ?_, hext _ _ heq⟩
    simp only [Stmt.declaredTypes, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
      Cmd.typedDefinedVars, List.mem_singleton] at hq
    subst hq
    exact ⟨mty, rfl, hT⟩
  | set_det x mty e md _ hx he heq =>
    have ho := (exprWT_oTyped he (hsimp e (by simp [Statement.cmdExprs, Cmd.readExprs,
      ExprOrNondet.toList])) hΓ).1
    exact ⟨⟨_, hΓ _ _ hx, ho⟩, trivial, hnodecl _ rfl, hsame heq⟩
  | set_nondet x mty md _ hx heq =>
    exact ⟨trivial, trivial, hnodecl _ rfl, hsame heq⟩
  | assert l e md _ he heq | assume l e md _ he heq | cover l e md _ he heq =>
    have ho := (exprWT_oTyped he (hsimp e (by simp [Statement.cmdExprs, Cmd.readExprs]))
      hΓ).1
    exact ⟨trivial, ho, hnodecl _ rfl, hsame heq⟩

/-- The facts the pass's proofs read off a statement list besides those
    `Core.TypeSpec.StatementsWellTyped.entry_wf` gives, under a typing `Γ`: its right-hand sides
    and conditions are `OTyped`, and it declares variables at monotypes without opaque-prefixed
    names. -/
private abbrev BlockFacts (Γ : VarTyping Expression) (ss : List Statement) : Prop :=
  Block.rhsTyped OTyped Γ ss ∧ Block.condsTyped OTyped ss ∧
    ∀ q ∈ Block.declaredTypes ss, ∃ τ, q.2 = .forAll [] τ ∧ τ.allTyNames (!IsOpq ·) = true

mutual
/-- A well-typed call-free statement mentioning no opaque-prefixed type name has typed
    right-hand sides and conditions under a typing `Γ` that agrees with the scopes, and declares
    monomorphic types mentioning no such name. -/
private theorem stmtWT_typed {P : Program} {C C' : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {s : Statement} (h : StatementWellTyped P C ts L s C' ts')
    (hnc : Statement.noCalls s = true) (hn : NoOpq s) {Γ : VarTyping Expression}
    (hΓ : ∀ x ty, ts.find? x = some ty → Γ x = some ty) :
    (Stmt.rhsTyped OTyped Γ s ∧ Stmt.condsTyped OTyped s ∧
      ∀ q ∈ Stmt.declaredTypes s, ∃ τ, q.2 = .forAll [] τ ∧ τ.allTyNames (!IsOpq ·) = true) ∧
    ∀ x ty, ts'.find? x = some ty → (Γ.extend (Stmt.typedDefinedVars s)) x = some ty := by
  have hsame : HMaps.Equiv ts' ts → ∀ y t, ts'.find? y = some t → Γ y = some t :=
    fun heq y t hy => hΓ y t (by rw [← heq.find?]; exact hy)
  cases h with
  | cmd =>
    rename_i hc
    cases hc with
    | cmd =>
      rename_i hc
      obtain ⟨h1, h2, h3, h4⟩ := cmdWT_typed hc hn hΓ
      exact ⟨⟨h1, h2, h3⟩, h4⟩
    | call =>
      obtain ⟨_, h⟩ := exists_baseCmd_of_noCalls hnc
      cases h
  | block =>
    rename_i hb heq
    simp only [NoOpq, stmtCollect, stmtOwnCollect, List.nil_append] at hn
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := stmtsWT_typed hb (noCalls_block hnc) hn hΓ
    exact ⟨⟨h1, h2, h3⟩, hsame heq⟩
  | ite_det =>
    rename_i hcond ht he heq
    simp only [NoOpq, stmtCollect, stmtOwnCollect, List.mem_append, List.mem_flatMap,
      List.mem_singleton] at hn
    simp only [Stmt.rhsTyped, Stmt.condsTyped, Stmt.declaredTypes, Stmt.typedDefinedVars,
      List.mem_append]
    have ho := (exprWT_oTyped hcond
      (hn _ (.inl ⟨_, by simp [ExprOrNondet.toList], rfl⟩)) hΓ).1
    obtain ⟨⟨t1, t2, t3⟩, -⟩ := stmtsWT_typed ht (noCalls_ite hnc).1
      (fun b h => hn b (.inr (.inl h))) hΓ
    obtain ⟨⟨e1, e2, e3⟩, -⟩ := stmtsWT_typed he (noCalls_ite hnc).2
      (fun b h => hn b (.inr (.inr h))) hΓ
    exact ⟨⟨⟨ho, t1, e1⟩, ⟨t2, e2⟩, fun q hq => hq.elim (t3 q) (e3 q)⟩, hsame heq⟩
  | ite_nondet =>
    rename_i ht he heq
    simp only [NoOpq, stmtCollect, stmtOwnCollect, List.mem_append, List.mem_flatMap,
      List.mem_singleton] at hn
    simp only [Stmt.rhsTyped, Stmt.condsTyped, Stmt.declaredTypes, Stmt.typedDefinedVars,
      List.mem_append]
    obtain ⟨⟨t1, t2, t3⟩, -⟩ := stmtsWT_typed ht (noCalls_ite hnc).1
      (fun b h => hn b (.inr (.inl h))) hΓ
    obtain ⟨⟨e1, e2, e3⟩, -⟩ := stmtsWT_typed he (noCalls_ite hnc).2
      (fun b h => hn b (.inr (.inr h))) hΓ
    exact ⟨⟨⟨trivial, t1, e1⟩, ⟨t2, e2⟩, fun q hq => hq.elim (t3 q) (e3 q)⟩, hsame heq⟩
  | loop =>
    rename_i _ _ gd ms invs body md hg hm hinv hb heq
    simp only [NoOpq, stmtCollect, stmtOwnCollect, List.mem_append, List.mem_flatMap,
      List.mem_singleton] at hn
    simp only [Stmt.rhsTyped, Stmt.condsTyped, Stmt.declaredTypes, Stmt.typedDefinedVars]
    have hle : ∀ e ∈ Statement.loopExprs _ _ _, e.allTyNames (!IsOpq ·) = true :=
      fun e he => hn _ (.inl ⟨e, he, rfl⟩)
    obtain ⟨⟨b1, b2, b3⟩, -⟩ := stmtsWT_typed hb (noCalls_loop hnc)
      (fun b h => hn b (.inr h)) hΓ
    have hiT : ∀ lp ∈ invs, OTyped lp.2 HasBool.boolTy := fun lp hlp =>
      (exprWT_oTyped (hinv lp hlp) (hle lp.2 (by
        simp only [Statement.loopExprs, List.mem_append, List.mem_map]
        exact .inr ⟨lp, hlp, rfl⟩)) hΓ).1
    cases gd with
    | det g =>
      have hgT := (exprWT_oTyped (hg g rfl)
        (hle g (by simp [Statement.loopExprs, ExprOrNondet.toList])) hΓ).1
      exact ⟨⟨b1, ⟨hgT, hiT, b2⟩, b3⟩, hsame heq⟩
    | nondet => exact ⟨⟨b1, ⟨trivial, hiT, b2⟩, b3⟩, hsame heq⟩
  | exit =>
    rename_i heq
    exact ⟨⟨trivial, trivial, fun _ h => by simp [Stmt.declaredTypes] at h⟩, hsame heq⟩
  | typeDecl =>
    rename_i heq
    exact ⟨⟨trivial, trivial, fun _ h => by simp [Stmt.declaredTypes] at h⟩, hsame heq⟩

/-- `stmtWT_typed` for a statement list. -/
private theorem stmtsWT_typed {P : Program} {C C' : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {ss : List Statement} (h : StatementsWellTyped P C ts L ss C' ts')
    (hnc : Statements.noCalls ss = true) (hn : NoOpqs ss) {Γ : VarTyping Expression}
    (hΓ : ∀ x ty, ts.find? x = some ty → Γ x = some ty) :
    BlockFacts Γ ss ∧ True := by
  cases h with
  | nil => exact ⟨⟨trivial, trivial, fun _ h => by simp [Block.declaredTypes] at h⟩, trivial⟩
  | cons =>
    rename_i hs hss
    simp only [NoOpqs, stmtsCollect, List.mem_append] at hn
    have hns : NoOpq _ := fun b hb => hn b (.inl hb)
    have hnss : NoOpqs _ := fun b hb => hn b (.inr hb)
    obtain ⟨⟨a1, a2, a3⟩, hΓ'⟩ := stmtWT_typed hs (noCalls_cons hnc).1 hns hΓ
    obtain ⟨⟨b1, b2, b3⟩, -⟩ := stmtsWT_typed hss (noCalls_cons hnc).2 hnss hΓ'
    refine ⟨⟨⟨a1, b1⟩, ⟨a2, b2⟩, fun q hq => ?_⟩, trivial⟩
    simp only [Block.declaredTypes, List.mem_append] at hq
    exact hq.elim (a3 q) (b3 q)
end

/-- The scopes of a procedure body give an input formal its declared type. -/
private theorem scopes_input {ts : TypeScopes} {proc : Procedure}
    (hin : proc.header.inputs.keys.Nodup) {id : Expression.Ident} {τ : LMonoTy}
    (h : (id, τ) ∈ proc.header.inputs.toList) :
    (procBodyScopes ts proc).find? id = some (.forAll [] τ) := by
  rw [procBodyScopes_find?, formalsScope_find?_of_mem _ hin h]
  rfl

/-- The scopes of a procedure body give an output formal its declared type, when inputs and
    outputs with one name have one type. -/
private theorem scopes_output {ts : TypeScopes} {proc : Procedure}
    (hin : proc.header.inputs.keys.Nodup) (hout : proc.header.outputs.keys.Nodup)
    (hio : ∀ x ty ty', (x, ty) ∈ proc.header.inputs.toList →
      proc.header.outputs.find? x = some ty' → ty' = ty)
    {id : Expression.Ident} {τ : LMonoTy} (h : (id, τ) ∈ proc.header.outputs.toList) :
    (procBodyScopes ts proc).find? id = some (.forAll [] τ) := by
  by_cases hI : id ∈ proc.header.inputs.keys
  · have hI' := hI
    rw [ListMap.keys_eq_map_fst] at hI'
    obtain ⟨⟨x1, t⟩, hq, hx1⟩ := List.mem_map.1 hI'
    have hx1' : x1 = id := hx1
    subst hx1'
    have hf : proc.header.outputs.find? x1 = some τ := by
      rw [ListMap.keys_eq_map_fst] at hout
      rw [ListMap.find?_eq_lookup]
      exact List.lookup_of_mem_nodup _ hout _ _ h
    rw [hio _ _ _ hq hf]
    exact scopes_input hin hq
  · rw [procBodyScopes_find?, formalsScope_find?_of_not_mem _ hI, Option.none_or,
      formalsScope_find?_of_mem _ hout h]
    rfl

/-- The scopes of a procedure body give the `old` snapshot of an in-out parameter the parameter's
    type. -/
private theorem scopes_old {ts : TypeScopes} {proc : Procedure}
    (hin : proc.header.inputs.keys.Nodup) (hfresh : proc.header.oldNamesFresh)
    {id : Expression.Ident} (hid : id ∈ ListMap.keys proc.header.getInoutParams) :
    (procBodyScopes ts proc).find? (CoreIdent.mkOld id.name) =
      (procBodyScopes ts proc).find? id := by
  have hk := (Procedure.Header.mem_keys_getInoutParams _ _).mp hid
  have hk1 := hk.1
  rw [ListMap.keys_eq_map_fst] at hk1
  obtain ⟨⟨id', τ⟩, hm, hid'⟩ := List.mem_map.mp hk1
  simp only at hid'
  subst id
  rw [scopes_input hin hm]
  have hnot := hfresh _ hid
  have hmo : (id', τ) ∈ proc.header.getInoutParams.toList :=
    List.mem_filter.mpr ⟨hm, List.contains_iff_mem.mpr hk.2⟩
  have hGnd : (proc.header.getInoutParams.toList.map Prod.fst).Nodup := by
    have hsub : proc.header.getInoutParams.toList.Sublist proc.header.inputs.toList :=
      List.filter_sublist
    rw [ListMap.keys_eq_map_fst] at hin
    exact (hsub.map Prod.fst).nodup hin
  have hnd' : (oldInoutSig proc.header.getInoutParams.toList).keys.Nodup := by
    have hmap : ((proc.header.getInoutParams.toList.map Prod.fst).map
        (fun id : CoreIdent => CoreIdent.mkOld id.name)).Nodup :=
      List.Pairwise.map _ (fun _ _ hab hfab => hab (CoreIdent.eq_of_mkOld_eq hfab)) hGnd
    rw [ListMap.keys_eq_map_fst]
    simp only [oldInoutSig, List.map_map, Function.comp_def] at hmap ⊢
    exact hmap
  have hmo' : (CoreIdent.mkOld id'.name, τ) ∈
      (oldInoutSig proc.header.getInoutParams.toList).toList :=
    List.mem_map.mpr ⟨_, hmo, rfl⟩
  rw [procBodyScopes_find?,
    formalsScope_find?_of_not_mem _ fun h => hnot (List.mem_append_left _ h), Option.none_or,
    formalsScope_find?_of_not_mem _ fun h => hnot (List.mem_append_right _ h), Option.none_or,
    formalsScope_find?_of_mem _ hnd' hmo']
  rfl

/-- The scopes of the inputs give a variable the type the body scopes give it. -/
private theorem scopes_inputScopes {ts : TypeScopes} {proc : Procedure} {x : Expression.Ident}
    {ty : LTy} (hts : ts.find? x = none) (h : (procInputScopes ts proc).find? x = some ty) :
    (procBodyScopes ts proc).find? x = some ty := by
  have h' : (procInputScopes ts proc).find? x =
      ((formalsScope proc.header.inputs).find? x).or (ts.find? x) := by
    show (ts.push (formalsScope proc.header.inputs)).find? x = _
    rw [HMaps.find?_push]
  rw [h', hts, Option.or_none] at h
  rw [procBodyScopes_find?, h]
  rfl

/-- A well-typed expression over scopes declaring nothing has no free variable. -/
private theorem exprWT_freeVars_nil {C : Lambda.LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (he : ExprWellTyped C ts e mty)
    (hts : ∀ x, ts.find? x = none) : e.freeVars = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, ty⟩ hx => ?_
  obtain ⟨τ, -, h⟩ := exprWellTyped_declared he x ty hx
  rw [hts x] at h
  cases h

/-- **The axioms and `distinct` declarations of a well-typed program are typed** (`AxTyped`),
    over scopes declaring nothing, when they mention no opaque-prefixed type name. -/
private theorem axTyped_of_wellTyped {C : Lambda.LContext CoreLParams} {ts : TypeScopes}
    {p : Program} (hW : ProgramWellTyped C ts p) (hts : ∀ x, ts.find? x = none)
    {ds : List Decl} (hsub : ∀ d ∈ ds, d ∈ p.decls)
    (hax : ∀ a md, Decl.ax a md ∈ ds → a.e.allTyNames (!IsOpq ·) = true)
    (hdist : ∀ l es md, Decl.distinct l es md ∈ ds → ∀ e ∈ es,
      e.allTyNames (!IsOpq ·) = true) : AxTyped ds := by
  obtain ⟨-, C', hds⟩ := hW
  intro d hd
  obtain ⟨C₀, C₁, -, hdw⟩ := DeclsWellTyped.mem_typed hds d (hsub d hd)
  cases d with
  | ax a md =>
    cases hdw with
    | ax _ _ _ he _ => exact ⟨⟨.bool, rfl, he.1, hax a md hd⟩, exprWT_freeVars_nil he hts⟩
  | distinct l es md =>
    cases hdw with
    | distinct _ _ _ _ hes hann =>
      obtain ⟨mty, hes⟩ := hes
      intro e he
      refine ⟨⟨mty, ⟨mty, rfl, (hes e he).1, hdist l es md hd e he⟩,
        LMonoTy.IsGround.of_freeVars_eq_nil
          ((hes e he).1.freeVars_eq_nil (by simp) (hann e he))⟩,
        exprWT_freeVars_nil (hes e he) hts⟩
  | _ => trivial

end Typing

open Core.Logic.Hoare in
/-- **A contract triple of the output gives the input's**, for a procedure of a well-typed
    program with a structured body without calls, typed under the types type checking gives its
    formals and `old` snapshots (`Core.TypeSpec.procBodyScopes`), in a context whose registered
    types extend Core's, over a factory meeting `FactoryHasNoOpaquePrefix`. -/
private theorem contractTriple_of_declsOf {p out : Program} (hDO : DeclsOf p.decls out.decls)
    {params : Core.Logic.InitEnvWFParams} {f : String} {proc₀ : Procedure}
    (hf : p.findProcByString? f = some proc₀) {ss : List Statement}
    {o : Bool} (hbody : proc₀.body = .structured ss o)
    (hF : FactoryHasNoOpaquePrefix (p.factoryBeforeProcedure f))
    {C : Lambda.LContext CoreLParams} {ts : Core.TypeSpec.TypeScopes}
    (hW : Core.TypeSpec.ProgramWellTyped C ts p) (hts : ∀ x, ts.find? x = none)
    (hK : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hnames : ∀ q ∈ proc₀.header.inputs.toList ++ proc₀.header.outputs.toList,
      q.2.allTyNames (!IsOpq ·) = true)
    (hcol : ∀ b ∈ procCollect (fun e => [e.allTyNames (!IsOpq ·)])
      (fun t => [t.allTyNames (!IsOpq ·)]) proc₀, b = true)
    (hnc : Statements.noCalls ss = true)
    (haxn : ∀ a md, Decl.ax a md ∈ p.declsBeforeProcedure f →
      a.e.allTyNames (!IsOpq ·) = true)
    (hdistn : ∀ l es md, Decl.distinct l es md ∈ p.declsBeforeProcedure f → ∀ e ∈ es,
      e.allTyNames (!IsOpq ·) = true)
    (h : Procedure.contractTriple out params f) : Procedure.contractTriple p params f := by
  have hax : AxTyped (p.declsBeforeProcedure f) :=
    axTyped_of_wellTyped hW hts (fun _ hd => (List.takeWhile_sublist _).subset hd) haxn hdistn
  have hBN := Program.factoryBeforeProcedure_getElem?_of_core p f Core.coreFactory_boolNot
  -- what type checking gives the procedure
  obtain ⟨C₁, hPW⟩ :=
    hW.procWellTyped_of_find? (Program.Procedure.find?_iff_findProcByString?.mpr hf)
  have hinN := hPW.inputsNodup
  have houtN := hPW.outputsNodup
  have hfresh := hPW.oldNamesFresh
  have hio := hPW.inoutTypesEqual
  have hbw := hPW.bodyTyped
  rw [hbody] at hbw
  obtain ⟨C', ts', hss⟩ : ∃ C' ts', Core.TypeSpec.StatementsWellTyped p C₁
      (Core.TypeSpec.procBodyScopes ts proc₀) [] ss C' ts' := by
    cases hbw with
    | structured _ C' ts' _ h => exact ⟨C', ts', h⟩
  have hcolB : NoOpqs ss := fun b hb => hcol b (by
    simp only [procCollect, bodyCollect, hbody, List.mem_append]; exact .inr hb)
  obtain ⟨⟨hr, hc, hD⟩, -⟩ := stmtsWT_typed hss hnc hcolB
    (Γ := fun x => (Core.TypeSpec.procBodyScopes ts proc₀).find? x) (fun _ _ h => h)
  -- the annotations and the measures, from `entry_wf`
  obtain ⟨-, hA, -, hmeas₀⟩ := hss.entry_wf id
    (D := fun x => ((Core.TypeSpec.procBodyScopes ts proc₀).find? x).isSome)
    (df := fun _ => true) (Γ := fun x => (Core.TypeSpec.procBodyScopes ts proc₀).find? x)
    (fun _ => rfl) (fun _ _ => rfl) (fun x ty h => by cases ty; exact h)
  rw [mapStmtsTys_id] at hA hmeas₀
  have hmeas : ∀ m ∈ Block.measures ss,
      Expression.HasType (Expression.annotationTyping m) m (HasInt.intTy (P := Expression)) :=
    fun m hm => by
      obtain ⟨_, _, m₀, rfl, hw⟩ := hmeas₀ m hm
      rw [mapExprTys_id]
      exact Core.TypeSpec.ExprWellTyped.hasType_annotationTyping hw (by decide)
  have hE : Block.ExprsTyped OTyped
      (fun x => (Core.TypeSpec.procBodyScopes ts proc₀).find? x) ss := ⟨hr, hc, hA⟩
  have hvals : ∀ {cs : ListMap CoreLabel Procedure.Check} {l c}, (l, c) ∈ cs.toList →
      c ∈ cs.values := fun {cs l c} hm => by
    rw [ListMap.values_eq_map_snd]; exact List.mem_map.mpr ⟨(l, c), hm, rfl⟩
  have hpre : ∀ l c, (l, c) ∈ proc₀.spec.preconditions.toList →
      OTyped c.expr HasBool.boolTy ∧
      VarTyping.annotates (fun x => (Core.TypeSpec.procBodyScopes ts proc₀).find? x)
        (HasFvars.getTypedFvars (P := Expression) c.expr) := fun l c hm =>
    exprWT_oTyped (hPW.preconditionsTyped c (hvals hm)) (hcol _ (by
      simp only [procCollect, List.mem_append, List.mem_flatMap, List.mem_singleton]
      exact .inl (.inl ⟨c, hvals hm, rfl⟩))) fun x _ hx => scopes_inputScopes (hts x) hx
  have hpost : ∀ l c, (l, c) ∈ proc₀.spec.postconditions.toList →
      OTyped c.expr HasBool.boolTy ∧
      VarTyping.annotates (fun x => (Core.TypeSpec.procBodyScopes ts proc₀).find? x)
        (HasFvars.getTypedFvars (P := Expression) c.expr) := fun l c hm =>
    exprWT_oTyped (hPW.postconditionsTyped c (hvals hm)) (hcol _ (by
      simp only [procCollect, List.mem_append, List.mem_flatMap, List.mem_singleton]
      exact .inl (.inr ⟨c, hvals hm, rfl⟩))) fun _ _ hx => hx
  -- the typing of the formals and `old` snapshots, `procBodyScopes`
  have hin : ∀ id τ, (id, τ) ∈ proc₀.header.inputs.toList →
      (Core.TypeSpec.procBodyScopes ts proc₀).find? id = some (.forAll [] τ) := fun _ _ h =>
    scopes_input hinN h
  have hout : ∀ id τ, (id, τ) ∈ proc₀.header.outputs.toList →
      (Core.TypeSpec.procBodyScopes ts proc₀).find? id = some (.forAll [] τ) := fun _ _ h =>
    scopes_output hinN houtN hio h
  have hold : ∀ id ∈ ListMap.keys proc₀.header.getInoutParams,
      (Core.TypeSpec.procBodyScopes ts proc₀).find? (CoreIdent.mkOld id.name) =
        (Core.TypeSpec.procBodyScopes ts proc₀).find? id := fun _ h =>
    scopes_old hinN hfresh h
  have hΓ : ∀ x ty, (Core.TypeSpec.procBodyScopes ts proc₀).find? x = some ty →
      ∃ τ, ty = .forAll [] τ ∧ τ.allTyNames (!IsOpq ·) = true := fun x _ h => by
    rcases Core.TypeSpec.procBodyScopes_find?_some (hts x) hinN houtN h with
      ⟨t, hm, rfl⟩ | ⟨-, t, hm, rfl⟩ | ⟨-, -, g, t, hm, -, rfl⟩
    · exact ⟨t, rfl, hnames _ (List.mem_append_left _ hm)⟩
    · exact ⟨t, rfl, hnames _ (List.mem_append_right _ hm)⟩
    · exact ⟨t, rfl, hnames _ (List.mem_append_left _ (List.mem_filter.mp hm).1)⟩
  have hΓdom : ∀ x ty, (Core.TypeSpec.procBodyScopes ts proc₀).find? x = some ty →
      (∃ τ, (x, τ) ∈ proc₀.header.inputs.toList) ∨
      (∃ τ, (x, τ) ∈ proc₀.header.outputs.toList) ∨
      ∃ id ∈ ListMap.keys proc₀.header.getInoutParams, x = CoreIdent.mkOld id.name :=
    fun x _ h => by
      rcases Core.TypeSpec.procBodyScopes_find?_some (hts x) hinN houtN h with
        ⟨t, hm, -⟩ | ⟨-, t, hm, -⟩ | ⟨-, -, g, t, hm, rfl, -⟩
      · exact .inl ⟨t, hm⟩
      · exact .inr (.inl ⟨t, hm⟩)
      · refine .inr (.inr ⟨g, ?_, rfl⟩)
        rw [ListMap.keys_eq_map_fst]; exact List.mem_map.mpr ⟨_, hm, rfl⟩
  have hdecl : Statements.AllDeclTys (fun ty => ∃ τ, ty = .forAll [] τ) ss :=
    Statements.AllDeclTys.of_declaredTypes ss hnc fun q hq => (hD q hq).imp fun _ h => h.1
  obtain ⟨pre, proc', hpreO, hf', himg⟩ := findProc_declsOf hDO hf
  obtain ⟨q, hq, hall⟩ := h
  rw [hf'] at hq
  have hqe : q = proc' := (Option.some.inj hq).symm
  subst q
  have hFeq := factoryBefore_eq hDO f
  refine ⟨proc₀, hf, fun tys inst hinst => ?_⟩
  have hAx : ∀ ρ, Core.Specification.AxiomsBeforeProcedureDecl f p ρ →
      Core.Specification.AxiomsBeforeProcedureDecl f out ρ := fun ρ h =>
    (axiomsBefore_iff hDO f ρ).2 h
  rcases himg with ⟨hpe, hta⟩ | ⟨S, hpe, hS⟩ <;> subst proc'
  · -- a procedure without type parameters is kept: its only instance is itself
    have hi : proc₀.instantiateTypes [] = some proc₀ := by
      simp [Procedure.instantiateTypes, hta]
    have hti : tys = [] ∧ inst = proc₀ := by
      simp only [Procedure.instantiateTypes, hta, List.isEmpty_nil, ↓reduceIte] at hinst
      split at hinst
      · exact ⟨List.isEmpty_iff.1 (by assumption), (Option.some.inj hinst).symm⟩
      · cases hinst
    obtain ⟨rfl, rfl⟩ := hti
    obtain ⟨hchk, ht⟩ := hall [] _ hi
    refine ⟨hchk, ?_⟩
    rw [hbody] at ht ⊢
    rw [hFeq] at ht
    dsimp only at ht ⊢
    exact Core.Logic.Hoare.Triple.of_noCalls
      (noCalls_singleton (by rw [noCalls_eq_block]; exact hnc))
      (consequence _ _ ht (fun ρ ⟨h₁, h₂⟩ => ⟨h₁, hAx ρ h₂⟩) fun _ h => h)
  · -- a procedure substituted by `S`: each instance is pulled back from it
    obtain ⟨hSdom, hinj, hScov⟩ := hS
    obtain ⟨ms, -, rfl⟩ := Procedure.instantiateTypes_eq_mapTys hinst
    have hi : (substProc S proc₀).instantiateTypes [] = some (substProc S proc₀) := by
      simp [Procedure.instantiateTypes, substProc]
    obtain ⟨-, ht⟩ := hall [] _ hi
    have hb' : (substProc S proc₀).body =
        .structured (ss.map (Core.Statement.Statement.subst S)) o := by
      simp [substProc, hbody]
    have hbi : (proc₀.mapTys (LMonoTy.subst
        (Strata.Util.HMaps.ofScopes [proc₀.header.typeArgs.zip ms])) []).body =
        .structured (mapStmtsTys (LMonoTy.subst
          (Strata.Util.HMaps.ofScopes [proc₀.header.typeArgs.zip ms])) ss) o := by
      simp [Procedure.mapTys, hbody]
    rw [hb', hFeq] at ht
    dsimp only at ht
    -- the instance's contract clauses are typed at `bool`
    have hchk : ∀ (cs : List (CoreLabel × Procedure.Check)),
        (∀ l c, (l, c) ∈ cs → OTyped c.expr HasBool.boolTy) →
        ((cs.map fun p => (p.1, { p.2 with expr := Lambda.mapExprTys (LMonoTy.subst
          (Strata.Util.HMaps.ofScopes [proc₀.header.typeArgs.zip ms])) p.2.expr })).all
          fun lc => decide (Lambda.LExpr.typeCheck [] lc.2.expr = some .bool)) = true := by
      intro cs hcs
      refine List.all_eq_true.mpr fun ⟨l, c⟩ hm => ?_
      obtain ⟨c₀, hm₀, rfl⟩ := mem_map_check hm
      obtain ⟨τ, hτ, hty, -⟩ := hcs l c₀ hm₀
      cases hτ
      refine decide_eq_true ?_
      rw [mapExprTys_subst, ← LExpr.HasTypeA_iff_typeCheck]
      have h := applyTypeSubst_typeCheck (Strata.Util.HMaps.ofScopes
        [proc₀.header.typeArgs.zip ms]) hty
      have hb : LMonoTys.subst (Strata.Util.HMaps.ofScopes [proc₀.header.typeArgs.zip ms]) [] =
          [] := by simp only [LMonoTys.subst]; split <;> rfl
      rw [LMonoTy.subst_tcons, hb] at h
      exact h
    refine ⟨⟨hchk _ fun l c h => (hpre l c h).1, hchk _ fun l c h => (hpost l c h).1⟩, ?_⟩
    rw [hbi]
    dsimp only
    -- the opaque names `S` sends the type parameters to
    let opqs := (proc₀.header.typeArgs.filterMap S.find?).map fun t => match t with
      | .tcons n _ => n
      | _ => ""
    have hopq : ∀ n ∈ opqs, IsOpq n = true := by
      intro n hn
      obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hn
      obtain ⟨a, -, hat⟩ := List.mem_filterMap.mp ht'
      obtain ⟨-, m, rfl, hm, -⟩ := hSdom a t hat
      exact hm
    have hSo : ∀ x t, S.find? x = some t → ∃ n ∈ opqs, t = .tcons n [] := by
      intro x t hx
      obtain ⟨hxa, m, rfl, -, -⟩ := hSdom x t hx
      exact ⟨m, List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨x, hxa, hx⟩, rfl⟩, rfl⟩
    have hdom : ∀ x, S.find? x = none →
        (Strata.Util.HMaps.ofScopes [proc₀.header.typeArgs.zip ms]).find? x = none := by
      intro x hx
      rcases h : (Strata.Util.HMaps.ofScopes [proc₀.header.typeArgs.zip ms]).find? x with
        _ | v
      · rfl
      · exfalso
        simp only [Strata.Util.HMaps.ofScopes, List.map_cons, List.map_nil,
          Strata.Util.HMaps.find?_single_scope] at h
        have hk := Strata.Util.HMap.mem_keys_ofList _ x (Strata.Util.HMap.find?_mem_keys _ h)
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hk
        exact hScov a (List.of_mem_zip hab).1 hx
    exact contract_pullBack (fun _ hσq => Core.TypeSpec.factoryBeforeProcedure_substOpaqueOK hW hts
      (Core.TypeSpec.containsName_arrow_of_extends hK) (notOpq_of_dom hσq) hF.sig hF.body hF.ax) hBN
      hopq hSo hinj hdom hΓ hin hout hold hΓdom hnc hdecl hE
      hD hmeas hpre hpost hax (fun _ h => h) hAx ht

/-- Every function of `Core.Factory` is one of `Core.WFFactoryArray`. -/
private theorem coreFactory_mem {f : Lambda.LFunc CoreLParams} (hf : f ∈ Core.Factory.toArray) :
    ∃ wf ∈ Core.WFFactoryArray.toList, f = wf.func := by
  obtain ⟨wf, hwf, rfl⟩ := Array.mem_map.mp
    (Lambda.Factory.ofArray_mem (a := Core.WFFactoryArray.map (·.func)) hf)
  exact ⟨wf, Array.mem_def.mp hwf, rfl⟩

/-- **`Core.Factory` has no opaque-prefixed type name** (`FactoryHasNoOpaquePrefix`), when its
    axioms have none (`axiomsHaveNoOpaquePrefix`).  Its axioms are built with hash maps, which the
    kernel does not reduce, so `hax₀` is meant to be discharged by `native_decide`: a caller
    trusts compiled code for this side condition. -/
theorem factoryHasNoOpaquePrefix_core
    (hax₀ : Core.Factory.toArray.all axiomsHaveNoOpaquePrefix = true) :
    FactoryHasNoOpaquePrefix Core.Factory := by
  -- `String.startsWith` does not reduce in the kernel; its list form does
  have hp : ∀ n, (!(opaqueTypePrefix.toList.isPrefixOf n.toList)) = true → (!IsOpq n) = true :=
    fun n h => by
      cases hq : IsOpq n
      · rfl
      · have h' : opaqueTypePrefix.toList <+: n.toList := (String.startsWith_string_iff).mp hq
        simp [List.isPrefixOf_iff_prefix.mpr h'] at h
  refine ⟨fun f hf ty hty => ?_, fun f hf body hb => ?_, fun f hf ax hax => ?_⟩
  · obtain ⟨wf, hwf, rfl⟩ := coreFactory_mem hf
    simp only [Core.WFFactoryArray, Array.toList_appendList] at hwf
    have h := (List.all_eq_true (p := fun wf : Lambda.WFLFunc CoreLParams =>
      (wf.func.output :: wf.func.inputs.values).all
        (·.allTyNames fun n => !(opaqueTypePrefix.toList.isPrefixOf n.toList)))).mp
      (by decide +kernel) wf hwf
    exact LMonoTy.allTyNames_mono hp ty (List.all_eq_true.mp h ty hty)
  · exact absurd hb (by rw [Core.FactoryInterpModel.all_bodies_none f hf]; simp)
  · exact List.all_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp hax₀ f hf) ax hax

/-- What the pass makes of a procedure of its input with a structured body `ss`, among the
    declarations `decls`: a procedure with the same name whose body is `ss` with a substitution
    `S` applied to every statement, which sends only type parameters of the procedure, each to
    a nullary type constructor that `decls` declares as an opaque type. -/
private def ProcSubstituted (proc : Procedure) (md : MetaData Expression)
    (decls : List Decl) : Prop :=
  ∀ ss opq, proc.body = .structured ss opq →
    ∃ (S : Subst) (proc' : Procedure), Decl.proc proc' md ∈ decls ∧
      proc'.header.name = proc.header.name ∧
      proc'.body = .structured (ss.map (Core.Statement.Statement.subst S)) opq ∧
      ∀ a t, S.find? a = some t → a ∈ proc.header.typeArgs ∧
        ∃ n, t = .tcons n [] ∧ Decl.opaqueType n ∈ decls

/-- Each declaration of `ds` has a block whose declarations are among those of the blocks of
    `ds`. -/
private theorem blockOf_mem :
    ∀ {ds : List Decl} {blks : List (List Decl)}, List.Rel₂ BlockOf ds blks → ∀ {d}, d ∈ ds →
      ∃ blk, BlockOf d blk ∧ ∀ x ∈ blk, x ∈ blks.flatten
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hb hr, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, hb, fun x hx => List.mem_flatten.mpr ⟨_, List.mem_cons_self, hx⟩⟩
    · obtain ⟨blk, hb', hsub⟩ := blockOf_mem hr h
      exact ⟨blk, hb', fun x hx => by
        rw [List.flatten_cons]; exact List.mem_append_right _ (hsub x hx)⟩

/-- **The output substitutes each procedure** of the input (`ProcSubstituted`). -/
private theorem procSubstituted_of_declsOf {p out : Program} (h : DeclsOf p.decls out.decls)
    {proc : Procedure} {md : MetaData Expression} (hm : Decl.proc proc md ∈ p.decls) :
    ProcSubstituted proc md out.decls := by
  intro ss opq hb
  obtain ⟨blks, hr, he⟩ := h
  obtain ⟨blk, hblk, hsub⟩ := blockOf_mem hr hm
  rw [← he] at hsub
  obtain ⟨pre, d', rfl, -, himg⟩ := hblk
  rcases himg with ⟨rfl, -, -⟩ | ⟨l, md₁, -, -, h₁, -⟩ | ⟨proc₁, md₁, S, h₁, rfl, hS⟩
  · refine ⟨[], proc, hsub _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl,
      by rw [hb, List.map_id'' Statement_subst_empty], fun a t ht => ?_⟩
    simp [Strata.Util.HMaps.find?] at ht
  · cases h₁
  · cases h₁
    obtain ⟨hdom, -, -⟩ := hS
    refine ⟨S, substProc S proc, hsub _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl,
      by simp [substProc, hb], fun a t ht => ?_⟩
    obtain ⟨ha, n, rfl, -, hn⟩ := hdom a t ht
    exact ⟨ha, n, rfl, hsub _ (List.mem_append_left _ hn)⟩

/-- **A run of the pipeline phase substitutes each procedure**, from a well-formed generator
    state. -/
theorem pipelinePhase_procSubstituted {p out : Program} {s s' : Transform.CoreTransformState}
    {changed : Bool} (hwf : s.genState.WF)
    (h : (genOpaqueTypeParamsPipelinePhase.transform p).run s = (.ok (changed, out), s'))
    {proc : Procedure} {md : MetaData Expression} (hm : Decl.proc proc md ∈ p.decls)
    {ss : List Statement} {opq : Bool} (hb : proc.body = .structured ss opq) :
    ∃ (S : Subst) (proc' : Procedure), Decl.proc proc' md ∈ out.decls ∧
      proc'.header.name = proc.header.name ∧
      proc'.body = .structured (ss.map (Core.Statement.Statement.subst S)) opq ∧
      ∀ a t, S.find? a = some t → a ∈ proc.header.typeArgs ∧
        ∃ n, t = .tcons n [] ∧ Decl.opaqueType n ∈ out.decls :=
  procSubstituted_of_declsOf (pipelinePhase_declsOf hwf h) hm ss opq hb

end PassDecls

end GenOpaqueTypeParams
end Core

end -- public section

/-! ## `GenOpaqueTypeParams` keeps programs well typed

The pass replaces the type parameters of a procedure or lemma by opaque types, declared just
before it (`substProc`, `opaqueTypes`). The program it returns is well typed, in the same
context, when the program it is given is: each opaque type is a new nullary type, and each
substituted procedure or lemma is typed in the context that registers its opaque types.

The key result is `pipelinePhase_wellTyped`: a run of the pipeline phase keeps programs well
typed, the factory and a well-formed generator. Its private steps: `substProc S` is
`Procedure.mapTys` at the substitution `S` on a procedure whose declared types are monotypes
(`substProc_eq_mapTys`); a well-typed procedure without calls, with its type parameters sent to
registered nullary types, is well typed with them substituted (`ProcWellTyped.substProc`); and
the declarations `runAvoiding` returns (`DeclsWT`, `runAvoiding_postWT`) are well typed with
distinct names (`declsWT_typed`, `declsWT_names`).
-/

public section

namespace Core.GenOpaqueTypeParams

open Lambda Imperative TypeSpec

/-! ### The header of a substituted procedure -/

variable (S : Subst) (proc : Procedure)

/-- The substituted procedure has no type parameters. -/
private theorem substProc_typeArgs : (substProc S proc).header.typeArgs = [] := by
  simp only [substProc]

/-- The inputs of the substituted procedure are those of the procedure, with `S` applied to their
    types. -/
private theorem substProc_inputs :
    (substProc S proc).header.inputs =
      proc.header.inputs.map fun q => (q.1, LMonoTy.subst S q.2) := by
  simp only [substProc]; rfl

/-- The outputs of the substituted procedure are those of the procedure, with `S` applied to
    their types. -/
private theorem substProc_outputs :
    (substProc S proc).header.outputs =
      proc.header.outputs.map fun q => (q.1, LMonoTy.subst S q.2) := by
  simp only [substProc]; rfl

/-- The in-out parameters of the substituted procedure are those of the procedure, with `S`
    applied to their types. -/
private theorem substProc_getInoutParams :
    (substProc S proc).header.getInoutParams.toList =
      proc.header.getInoutParams.toList.map fun q => (q.1, LMonoTy.subst S q.2) := by
  unfold Procedure.Header.getInoutParams Core.getInoutParams
  rw [substProc_inputs, substProc_outputs]
  have hk : ListMap.keys (proc.header.outputs.map fun q => (q.1, LMonoTy.subst S q.2)) =
      ListMap.keys proc.header.outputs :=
    ListMap.keys_map_values _ fun q => LMonoTy.subst S q.2
  rw [hk]
  exact List.filter_map

/-- The body scope of the substituted procedure looks a name up as the body scope of the
    procedure does, with the substitution applied, when the global scopes declare nothing. -/
private theorem procBodyScopes_substProc_find? {ts : TypeScopes} (hts : ∀ x, ts.find? x = none)
    (x : CoreIdent) :
    (procBodyScopes ts (substProc S proc)).find? x =
      ((procBodyScopes ts proc).substTys S).find? x := by
  rw [TypeScopes.find?_substTys, procBodyScopes_find?, procBodyScopes_find?,
    substProc_getInoutParams, substProc_inputs, substProc_outputs, oldInoutSig_map,
    formalsScope_find?_map, formalsScope_find?_map, formalsScope_find?_map, hts x]
  cases (formalsScope proc.header.inputs).find? x <;>
    cases (formalsScope proc.header.outputs).find? x <;>
    cases (formalsScope (oldInoutSig proc.header.getInoutParams.toList)).find? x <;> rfl

/-- The input scope of the substituted procedure looks a name up as the input scope of the
    procedure does, with the substitution applied, when the global scopes declare nothing. -/
private theorem procInputScopes_substProc_find? {ts : TypeScopes} (hts : ∀ x, ts.find? x = none)
    (x : CoreIdent) :
    (procInputScopes ts (substProc S proc)).find? x =
      ((procInputScopes ts proc).substTys S).find? x := by
  rw [TypeScopes.find?_substTys]
  simp only [procInputScopes, Strata.Util.HMaps.find?_push, substProc_inputs,
    formalsScope_find?_map, hts x]
  cases (formalsScope proc.header.inputs).find? x <;> rfl

/-- The CFG `substProc` builds is `DetCFG.mapCmdsGuards` at the substitution. -/
private theorem substProc_cfg (g : DetCFG) :
    { g with blocks := g.blocks.map fun (l, b) => (l, Core.Statement.DetBlock.subst S b) } =
      DetCFG.mapCmdsGuards g (Core.Statement.Command.subst S) (LExpr.applyTypeSubst · S) := by
  unfold DetCFG.mapCmdsGuards
  congr 1
  refine List.map_congr_left fun ⟨l, b⟩ _ => ?_
  simp only [Core.Statement.DetBlock.subst]
  cases b.transfer <;> rfl

/-- **`substProc S` is `Procedure.mapTys` at `S`** on a procedure whose structured body and CFG
    commands declare monotypes and call at monotypes. -/
private theorem substProc_eq_mapTys
    (hss : ∀ ss o, proc.body = .structured ss o →
      Statements.AllDeclTys (fun ty => ∃ τ, ty = .forAll [] τ) ss)
    (hcfg : ∀ g o, proc.body = .cfg g o → ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds,
      Statement.AllDeclTys (fun ty => ∃ τ, ty = .forAll [] τ) (.cmd c)) :
    substProc S proc = proc.mapTys (LMonoTy.subst S) [] := by
  have hchk : ∀ cs : ListMap CoreLabel Procedure.Check,
      cs.map (fun (l, c) => (l, { c with expr := c.expr.applyTypeSubst S })) =
        cs.map fun p => (p.1, { p.2 with expr := mapExprTys (LMonoTy.subst S) p.2.expr }) := by
    intro cs
    refine List.map_congr_left fun ⟨l, c⟩ _ => ?_
    simp only [mapExprTys_subst]
  have hbody : (substProc S proc).body = (proc.mapTys (LMonoTy.subst S) []).body := by
    unfold substProc Procedure.mapTys
    cases hb : proc.body with
    | structured ss o =>
      simp only [Statements.mapStmtsTys_subst ss (hss ss o hb)]
    | cfg g o =>
      simp only [substProc_cfg]
      have hfe : (LExpr.applyTypeSubst · S) = mapExprTys (LMonoTy.subst S) :=
        funext fun e => (mapExprTys_subst e).symm
      rw [hfe]
      congr 1
      unfold DetCFG.mapCmdsGuards
      congr 1
      refine List.map_congr_left fun lb hlb => ?_
      have hcmds : lb.2.cmds.map (Core.Statement.Command.subst S) =
          lb.2.cmds.map (mapCmdTys (LMonoTy.subst S)) := by
        refine List.map_congr_left fun c hc => ?_
        have h := Statement.mapStmtTys_subst (S := S) (.cmd c) (hcfg g o hb lb hlb c hc)
        rw [mapStmtTys_cmd, Statement_subst_cmd] at h
        exact (Stmt.cmd.inj h).symm
      simp only [hcmds]
    | abstract => rfl
  have hheader : (substProc S proc).header = (proc.mapTys (LMonoTy.subst S) []).header := by
    unfold substProc Procedure.mapTys
    simp only
  have hspec : (substProc S proc).spec = (proc.mapTys (LMonoTy.subst S) []).spec := by
    unfold substProc Procedure.mapTys
    simp only [hchk]
  calc substProc S proc
      = ⟨(substProc S proc).header, (substProc S proc).spec, (substProc S proc).body⟩ := rfl
    _ = ⟨(proc.mapTys (LMonoTy.subst S) []).header, (proc.mapTys (LMonoTy.subst S) []).spec,
          (proc.mapTys (LMonoTy.subst S) []).body⟩ := by rw [hheader, hspec, hbody]
    _ = proc.mapTys (LMonoTy.subst S) [] := rfl

/-! ### The substituted procedure is well typed -/

/-- A type is collected from a procedure's annotations with its free variables exactly as
    `annotTyVars` collects them. -/
private theorem procCollect_annotTyVars (q : Procedure) :
    procCollect annotTyVars LMonoTy.freeVars q =
      (procCollect exprAnnotTys (fun t => [t]) q).flatMap LMonoTy.freeVars := by
  rw [← Procedure.procCollect_flatMap]
  congr 1
  funext t
  simp

/-- The preconditions of the substituted procedure are those of the procedure, substituted. -/
private theorem substProc_preconditions_values :
    (substProc S proc).spec.preconditions.values =
      proc.spec.preconditions.values.map fun c => { c with expr := c.expr.applyTypeSubst S } := by
  simp only [substProc]
  rw [← ListMap.values_map_snd]

/-- The postconditions of the substituted procedure are those of the procedure, substituted. -/
private theorem substProc_postconditions_values :
    (substProc S proc).spec.postconditions.values =
      proc.spec.postconditions.values.map fun c =>
        { c with expr := c.expr.applyTypeSubst S } := by
  simp only [substProc]
  rw [← ListMap.values_map_snd]

variable {S proc}

/-- **A well-typed procedure without calls stays well typed with its type parameters
    substituted** (`substProc`), when the global scopes declare nothing, `S` is defined on every
    type parameter, and every value of `S` is a nullary type registered in the context. The
    program may change, as long as every type it declares is declared by the old program or
    named in `Y`, and no type the body declares is named in `Y`. -/
private theorem ProcWellTyped.substProc {P P' : Program} {C : LContext CoreLParams}
    {ts : TypeScopes}
    (h : ProcWellTyped P C ts proc) (hts : ∀ x, ts.find? x = none)
    (hS : Subst.RangeKnown S C.knownTypes) (hval : ∀ v ∈ S.values, ∃ n, v = .tcons n [])
    (hdom : ∀ a ∈ proc.header.typeArgs, (S.find? a).isSome)
    (hncs : ∀ ss o, proc.body = .structured ss o → Statements.noCalls ss = true)
    (hncg : ∀ g o, proc.body = .cfg g o → ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c')
    {Y : String → Prop}
    (hP : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type ∨ Y n.name)
    (hY : ∀ ss o, proc.body = .structured ss o → ∀ tc ∈ Block.localTypeDecls ss, ¬ Y tc.name) :
    ProcWellTyped P' C ts (GenOpaqueTypeParams.substProc S proc) := by
  have hclosed : ∀ t, (∀ v ∈ LMonoTy.freeVars t, v ∈ proc.header.typeArgs) →
      LMonoTy.freeVars (LMonoTy.subst S t) = [] :=
    fun t ht => LMonoTy.freeVars_subst_eq_nil hval hdom ht
  have hkin : (GenOpaqueTypeParams.substProc S proc).header.inputs.keys =
      proc.header.inputs.keys := by
    rw [substProc_inputs]; exact ListMap.keys_map_values _ fun q => LMonoTy.subst S q.2
  have hkout : (GenOpaqueTypeParams.substProc S proc).header.outputs.keys =
      proc.header.outputs.keys := by
    rw [substProc_outputs]; exact ListMap.keys_map_values _ fun q => LMonoTy.subst S q.2
  have hmono := h.initTypesMono
  have hcfgDecl : ∀ g o, proc.body = .cfg g o → ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds,
      Statement.AllDeclTys (fun ty => ∃ τ, ty = .forAll [] τ) (.cmd c) := by
    intro g o hb lb hlb c hc
    obtain ⟨c', rfl⟩ := hncg g o hb lb hlb c hc
    cases c' with
    | init x ty e md =>
      simp only [Procedure.initTypesMono, hb, List.all_eq_true] at hmono
      have hmem : ty ∈ DetCFG.initTypes g := by
        simp only [DetCFG.initTypes, List.mem_flatMap]
        exact ⟨lb, hlb, .cmd (.init x ty e md), hc, by
          simp [HasInitTypesImp.initTypes, CmdExt.initTypes, Cmd.initTypes]⟩
      have hmono' := hmono ty hmem
      obtain ⟨vs, τ⟩ := ty
      simp only [LTy.isMonoType, LTy.boundVars, List.isEmpty_iff] at hmono'
      subst hmono'
      exact ⟨τ, rfl⟩
    | _ => trivial
  have hmapTys := substProc_eq_mapTys S proc
    (fun ss o hb => (by
      have hbt := h.bodyTyped
      rw [hb] at hbt
      cases hbt with
      | structured _ _ _ _ hss => exact hss.allDeclTys_mono))
    hcfgDecl
  refine
    { inputsNodup := hkin ▸ h.inputsNodup
      outputsNodup := hkout ▸ h.outputsNodup
      oldNamesFresh := ?_
      inoutTypesEqual := ?_
      typeArgsNodup := by rw [substProc_typeArgs]; exact List.nodup_nil
      noUndeclaredVars := ?_
      annotTyVarsBound := ?_
      signatureWellKinded := ?_
      modRights := ?_
      preconditionsTyped := ?_
      postconditionsTyped := ?_
      bodyTyped := ?_ }
  · intro g hg
    rw [Procedure.Header.mem_keys_getInoutParams, hkin, hkout] at hg
    rw [hkin, hkout]
    exact h.oldNamesFresh g ((Procedure.Header.mem_keys_getInoutParams _ g).mpr hg)
  · intro x ty ty' hx hy
    rw [substProc_inputs] at hx
    rw [substProc_outputs, ListMap.find?_map_snd] at hy
    obtain ⟨⟨x0, ty0⟩, hmem, hq⟩ := List.mem_map.mp hx
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨ty1, h1, rfl⟩ := Option.map_eq_some_iff.mp hy
    rw [h.inoutTypesEqual x0 ty0 ty1 hmem h1]
  · intro v hv
    exfalso
    rw [substProc_inputs, substProc_outputs, ListMap.values_map_snd,
      ListMap.values_map_snd] at hv
    have hval' : ∀ l : List LMonoTy, (∀ t ∈ l, t ∈ proc.header.inputs.values ++
        proc.header.outputs.values) → v ∉ LMonoTys.freeVars (l.map (LMonoTy.subst S)) := by
      intro l hl hvl
      obtain ⟨t, ht, hvt⟩ := LMonoTys.freeVars_exists hvl
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
      rw [hclosed t0 fun a ha => h.typeArg_of_mem_freeVars_formal (hl t0 ht0) ha] at hvt
      cases hvt
    rcases List.mem_append.mp hv with hv | hv
    · exact hval' _ (fun t ht => List.mem_append_left _ ht) hv
    · exact hval' _ (fun t ht => List.mem_append_right _ ht) hv
  · intro v hv
    exfalso
    rw [hmapTys, procCollect_annotTyVars,
      procCollect_mapTys exprAnnotTys (fun t => [t]) (LMonoTy.subst S) (LMonoTy.subst S) []
        (exprAnnotTys_mapExprTys _) (fun _ => rfl), List.flatMap_map] at hv
    obtain ⟨t, ht, hvt⟩ := List.mem_flatMap.mp hv
    rw [hclosed t fun a ha => h.annotTyVarsBound a (by
      rw [procCollect_annotTyVars]; exact List.mem_flatMap.mpr ⟨t, ht, ha⟩)] at hvt
    cases hvt
  · intro ty hty
    rw [substProc_inputs, substProc_outputs, ListMap.values_map_snd,
      ListMap.values_map_snd, ← List.map_append] at hty
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp hty
    exact (h.signatureWellKinded t0 ht0).subst S hS
  · intro v hv
    have hm := h.modRights
    rw [hkout]
    cases hb : proc.body with
    | structured ss o =>
      have hbody : (GenOpaqueTypeParams.substProc S proc).body =
          .structured (ss.map (Core.Statement.Statement.subst S)) o := by
        simp only [GenOpaqueTypeParams.substProc, hb]
      rw [hbody] at hv ⊢
      rw [hb] at hm
      simp only [HasVarsImp.modifiedVars, HasVarsImp.definedVars] at hv hm ⊢
      rw [Statements_subst_modifiedVars] at hv
      rw [Statements_subst_definedVars]
      exact hm v hv
    | cfg g o =>
      have hbody : (GenOpaqueTypeParams.substProc S proc).body =
          .cfg (DetCFG.mapCmdsGuards g (mapCmdWith (mapExprTys (LMonoTy.subst S))
            (LMonoTy.subst S)) (mapExprTys (LMonoTy.subst S))) o := by
        rw [hmapTys]; simp only [Procedure.mapTys, hb]; rfl
      have hfe : ∀ e, HasFvars.getFvars (P := Expression) (mapExprTys (LMonoTy.subst S) e) =
          HasFvars.getFvars (P := Expression) e := fun e => by
        rw [mapExprTys_subst]; exact Lambda.getVars_applyTypeSubst e S
      obtain ⟨-, hmod, hdef⟩ := DetCFG.vars_mapCmdsGuards_mapCmdWith g (LMonoTy.subst S) hfe
      rw [hbody] at hv ⊢
      rw [hb] at hm
      change v ∈ HasVarsImp.modifiedVars (P := Expression) (DetCFG.mapCmdsGuards g _ _) at hv
      change v ∈ _ ++ HasVarsImp.definedVars (P := Expression) (DetCFG.mapCmdsGuards g _ _) false
      rw [hmod] at hv
      rw [hdef]
      exact hm v hv
    | abstract =>
      have hbody : (GenOpaqueTypeParams.substProc S proc).body = .abstract := by
        simp only [GenOpaqueTypeParams.substProc, hb]
      rw [hbody] at hv
      simp [HasVarsImp.modifiedVars] at hv
  · intro c hc
    rw [substProc_preconditions_values] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact ((h.preconditionsTyped c0 hc0).applyTypeSubst_bool S hS).of_scopeExtends
      fun x ty hx => by rw [procInputScopes_substProc_find? S proc hts x]; exact hx
  · intro c hc
    rw [substProc_postconditions_values] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact ((h.postconditionsTyped c0 hc0).applyTypeSubst_bool S hS).of_scopeExtends
      fun x ty hx => by rw [procBodyScopes_substProc_find? S proc hts x]; exact hx
  · have hbt := h.bodyTyped
    have hfind := procBodyScopes_substProc_find? S proc hts
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hbt
      have hbody : (GenOpaqueTypeParams.substProc S proc).body =
          .structured (ss.map (Core.Statement.Statement.subst S)) o := by
        simp only [GenOpaqueTypeParams.substProc, hb]
      rw [hbody]
      cases hbt with
      | structured _ C' ts' _ hss =>
        obtain ⟨tsOut, hss', -⟩ :=
          (hss.subst S hS (hncs ss o hb) hP (hY ss o hb)).of_findEq hfind
        exact .structured _ _ _ _ hss'
    | cfg g o =>
      rw [hb] at hbt
      have hbody : (GenOpaqueTypeParams.substProc S proc).body =
          .cfg (DetCFG.mapCmdsGuards g (Core.Statement.Command.subst S)
            (LExpr.applyTypeSubst · S)) o := by
        simp only [GenOpaqueTypeParams.substProc, hb, substProc_cfg]
      rw [hbody]
      cases hbt with
      | cfg _ R Γ _ hcfg =>
        exact .cfg _ R _ _ ((hcfg.subst S hS fun t b hlk c hc =>
          hncg g o hb (t, b) (List.mem_of_lookup_eq_some hlk) c hc).of_find? hfind)
    | abstract =>
      have hbody : (GenOpaqueTypeParams.substProc S proc).body = .abstract := by
        simp only [GenOpaqueTypeParams.substProc, hb]
      rw [hbody]
      exact .abstract

/-! ### The output's context during the run -/

/-- The context `D` the output is typed in, against the context `C` the input is typed in, after
    the opaque types named `E` are declared: `D` is `C` with each of `E` registered as a nullary
    type. -/
private structure OutCtx (E : List String) (C D : LContext CoreLParams) : Prop where
  ctx : ContextExtra (· ∈ E) C D
  registered : ∀ n ∈ E, D.knownTypes[n]? = some 0

/-- Declaring opaque types for fresh opaque-prefixed names, distinct, types them, ending in a
    context that registers them, when the input's context registers no opaque-prefixed name. -/
private theorem opaqueTypes_typed {P' : Program} {ts : TypeScopes} :
    ∀ (ns : List (TyIdentifier × String)) {E : List String} {C D : LContext CoreLParams},
      OutCtx E C D → LContext.KnownTypesAll (fun n => IsOpq n = false) C →
      (∀ q ∈ ns, IsOpq q.2 = true) → (∀ q ∈ ns, q.2 ∉ E) → (ns.map (·.2)).Nodup →
      ∃ D', DeclsWellTyped P' D ts (opaqueTypes ns).1 D' ∧ OutCtx (E ++ ns.map (·.2)) C D'
  | [], E, C, D, h, _, _, _, _ => ⟨D, .nil _ _, by simpa using h⟩
  | q :: rest, E, C, D, h, hC, hopq, hfresh, hnd => by
    have hn : q.2 ∉ D.knownTypes := by
      intro hm
      rcases h.ctx.knownTypes.onlyX _ hm with hc | he
      · have h1 : IsOpq q.2 = false := hC _ hc
        rw [hopq q List.mem_cons_self] at h1
        cases h1
      · exact hfresh q List.mem_cons_self he
    let D1 : LContext CoreLParams :=
      { D with knownTypes := D.knownTypes.insertIfNew q.2 0 }
    have hadd : D.addKnownTypeWithError
        { name := ({ name := q.2, params := [] } : TypeConstructor).name,
          metadata := ({ name := q.2, params := [] } : TypeConstructor).numargs } default =
        .ok D1 := by
      simp only [LContext.addKnownTypeWithError, KnownTypes.addWithError]
      rw [Identifiers.addWithError_of_not_mem (x := ⟨q.2, _⟩) hn]
      rfl
    have hmemD : ∀ (m : String) (a : Nat), D.knownTypes[m]? = some a → m ∈ D.knownTypes :=
      fun m a hm => Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hm])
    have h1 : OutCtx (E ++ [q.2]) C D1 := by
      refine ⟨⟨h.ctx.functions, h.ctx.datatypes, h.ctx.idents, h.ctx.rigidTypeVars,
        ⟨fun n a hna => ?_, fun n hmem => ?_⟩⟩, fun n hnE => ?_⟩
      · have hext := h.ctx.knownTypes.ext n a hna
        simp only [D1, Std.HashMap.getElem?_insertIfNew]
        split
        · rename_i hc
          have heq : q.2 = n := beq_iff_eq.mp hc.1
          exact absurd (hmemD n a hext) (heq ▸ hc.2)
        · exact hext
      · simp only [D1] at hmem
        rcases Std.HashMap.mem_insertIfNew.mp hmem with heq | hmem'
        · exact .inr (List.mem_append_right _ (by
            simp only [List.mem_singleton]; exact (beq_iff_eq.mp heq).symm))
        · rcases h.ctx.knownTypes.onlyX n hmem' with h1 | h2
          · exact .inl h1
          · exact .inr (List.mem_append_left _ h2)
      · simp only [D1, Std.HashMap.getElem?_insertIfNew]
        rcases List.mem_append.mp hnE with hnE | hnE
        · have hreg := h.registered n hnE
          split
          · rename_i hc
            have heq : q.2 = n := beq_iff_eq.mp hc.1
            exact absurd (hmemD n 0 hreg) (heq ▸ hc.2)
          · exact hreg
        · simp only [List.mem_singleton] at hnE
          subst hnE
          simp [hn]
    obtain ⟨D', hds, h'⟩ := opaqueTypes_typed rest h1 hC
      (fun q' hq => hopq q' (List.mem_cons_of_mem _ hq))
      (fun q' hq hqE => by
        rcases List.mem_append.mp hqE with hqE | hqE
        · exact hfresh q' (List.mem_cons_of_mem _ hq) hqE
        · simp only [List.mem_singleton] at hqE
          exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨q', hq, hqE⟩))
      (List.nodup_cons.mp hnd).2
    refine ⟨D', .cons _ _ _ _ _ _ (.type_con _ _ _ _ _ hadd) hds, ?_⟩
    simpa using h'

/-! ### Facts the induction over the declarations reads -/

/-- A substitution sending each annotation type variable of an expression to a nullary type
    leaves none. -/
private theorem annotTyVars_applyTypeSubst_eq_nil {S : Subst} {e : Expression.Expr}
    (hval : ∀ v ∈ S.values, ∃ n, v = .tcons n []) (hdom : ∀ a ∈ annotTyVars e, (S.find? a).isSome) :
    annotTyVars (e.applyTypeSubst S) = [] := by
  rw [← mapExprTys_subst]
  unfold annotTyVars
  rw [exprAnnotTys_mapExprTys, List.flatMap_map]
  refine List.flatMap_eq_nil_iff.mpr fun t ht =>
    LMonoTy.freeVars_subst_eq_nil hval hdom fun v hv => ?_
  exact List.mem_flatMap.mpr ⟨t, ht, hv⟩

/-- The range of the substitution of `opaqueTypes ns` holds nullary types. -/
private theorem opaqueTypes_values {ns : List (TyIdentifier × String)} :
    ∀ v ∈ (opaqueTypes ns).2.values, ∃ n, v = .tcons n [] := by
  intro v hv
  obtain ⟨q, -, rfl⟩ := Subst.mem_values_ofNullaryConsts hv
  exact ⟨q.2, rfl⟩

/-- The substitution of `opaqueTypes ns` sends every name `ns` pairs. -/
private theorem opaqueTypes_find? {ns : List (TyIdentifier × String)} {a : TyIdentifier}
    (ha : a ∈ ns.map (·.1)) : ((opaqueTypes ns).2.find? a).isSome := by
  simp only [opaqueTypes, Subst.find?_ofNullaryConsts, Option.isSome_map]
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  exact List.find?_isSome.mpr ⟨q, hq, by simp⟩

/-- The range of the substitution of `opaqueTypes ns` is registered once its names are
    registered as nullary types. -/
private theorem opaqueTypes_rangeKnown {ns : List (TyIdentifier × String)} {ks : Lambda.KnownTypes}
    (h : ∀ q ∈ ns, ks[q.2]? = some 0) : Subst.RangeKnown (opaqueTypes ns).2 ks := by
  intro v hv
  obtain ⟨q, hq, rfl⟩ := Subst.mem_values_ofNullaryConsts hv
  rw [LMonoTy.knownInstance_iff_wellKinded]
  intro ref k hk
  simp only [getTypeConsArities, List.length_nil, List.flatMap_nil, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hk
  obtain ⟨rfl, rfl⟩ := hk
  exact h q hq

/-! ### The declarations of the output are well typed -/

/-- **The declarations the pass makes of well-typed declarations are well typed** (`DeclsWT`),
    each block from the context the output's earlier blocks leave: the input's context with the
    opaque types drawn so far registered (`OutCtx`). The input's procedures make no call, its
    type names and those of its procedure bodies have no opaque prefix, nor do the known types of
    its context, and the global scopes declare nothing. -/
private theorem declsWT_typed {p p' : Program} {ts : TypeScopes} (hts : ∀ x, ts.find? x = none)
    (htn : ∀ n ∈ programNamesOfKind p .type, IsOpq n.name = false)
    (hnc : ∀ proc md, Decl.proc proc md ∈ p.decls →
      proc.body.allStatements Statements.noCalls = true)
    (hlt : ∀ proc md ss o, Decl.proc proc md ∈ p.decls → proc.body = .structured ss o →
      ∀ tc ∈ Block.localTypeDecls ss, IsOpq tc.name = false)
    (hP : ∀ n ∈ programNamesOfKind p' .type,
      n ∈ programNamesOfKind p .type ∨ IsOpq n.name = true) :
    ∀ (ds : List Decl) (blks : List (List Decl × List (TyIdentifier × String))),
      (∀ d ∈ ds, d ∈ p.decls) → List.Rel₂ (fun d b => BlockWT d b.1 b.2) ds blks →
      (∀ q ∈ (blks.map (·.2)).flatten, IsOpq q.2 = true) →
      (((blks.map (·.2)).flatten).map (·.2)).Nodup →
      ∀ (E : List String) (C D Cend : LContext CoreLParams), OutCtx E C D →
        LContext.KnownTypesAll (fun n => IsOpq n = false) C → (∀ n ∈ E, IsOpq n = true) →
        (∀ q ∈ (blks.map (·.2)).flatten, q.2 ∉ E) → DeclsWellTyped p C ts ds Cend →
        ∃ Dend, DeclsWellTyped p' D ts (blks.map (·.1)).flatten Dend
  | [], [], _, .nil, _, _, _, _, D, _, _, _, _, _, _ => ⟨D, .nil _ _⟩
  | d :: ds, (blk, ns) :: blks, hmem, .cons hb hr, hopq, hnd, E, C, D, Cend, hout, hC, hE,
      hfresh, .cons _ C1 _ _ _ _ hd hds => by
    have hdp : d ∈ p.decls := hmem d List.mem_cons_self
    have hmem' : ∀ d' ∈ ds, d' ∈ p.decls := fun d' h => hmem d' (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, List.flatten_cons, List.mem_append,
      List.map_append] at hopq hnd hfresh ⊢
    have hopq' : ∀ q ∈ (blks.map (·.2)).flatten, IsOpq q.2 = true := fun q hq => hopq q (.inr hq)
    have hnd' := (List.nodup_append.mp hnd).2.1
    have hdisj := (List.nodup_append.mp hnd).2.2
    -- The types `d` declares have no opaque prefix, so none is among the opaque types drawn.
    have hnames : declNameKind d = .type → ∀ n ∈ d.names, IsOpq n.name = false :=
      fun hk n hn => htn n (hk ▸ mem_programNamesOfKind hdp hn)
    have hC1 : LContext.KnownTypesAll (fun n => IsOpq n = false) C1 := hd.knownTypesAll hC hnames
    have hnotE : ∀ n, IsOpq n = false → n ∉ E := fun n hn hnE => by
      rw [hE n hnE] at hn; cases hn
    dsimp only at hb
    rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨proc, md, rfl, hfst, rfl⟩ | ⟨l, md, rfl, hfst, rfl⟩
    · -- The declaration is kept.
      obtain ⟨D1, hd', hD1⟩ := hd.extra hout.ctx (Y := fun n => IsOpq n = true) hP
        (fun tc md' h => hnotE _ (hnames (by subst h; rfl) ⟨tc.name, ()⟩ (by
          subst h; simp [Decl.names, TypeDecl.names])))
        (fun syn md' h => hnotE _ (hnames (by subst h; rfl) syn.name (by
          subst h; simp [Decl.names, TypeDecl.names])))
        (fun b md' h dt hdt => hnotE _ (hnames (by subst h; rfl) ⟨dt.name, ()⟩ (by
          subst h; simp only [Decl.names, TypeDecl.names, List.mem_map]; exact ⟨dt, hdt, rfl⟩)))
        (fun proc md' h => by
          subst h
          refine ⟨fun ss o hb => ⟨Procedure.noCalls_structured (hnc proc md' hdp) ss o hb,
            fun tc htc => hnotE _ (hlt proc md' ss o hdp hb tc htc),
            fun tc htc h' => by rw [hlt proc md' ss o hdp hb tc htc] at h'; cases h'⟩,
            fun g o hb t b hlk c hc => Procedure.noCalls_cfg (hnc proc md' hdp) g o hb (t, b)
              (List.mem_of_lookup_eq_some hlk) c hc⟩)
      have hout1 : OutCtx E C1 D1 :=
        ⟨hD1, fun n hn => hd'.contextExtends.knownTypes n 0 (hout.registered n hn)⟩
      obtain ⟨Dend, hds'⟩ := declsWT_typed hts htn hnc hlt hP ds blks hmem' hr hopq' hnd' E C1
        D1 Cend hout1 hC1 hE (fun q hq => hfresh q (.inr hq)) hds
      exact ⟨Dend, .cons _ _ _ _ _ _ hd' (by simpa using hds')⟩
    · -- A procedure with type parameters: its opaque types, then it substituted.
      cases hd with
      | proc _ _ _ hp =>
      obtain ⟨Dk, hopqDecls, houtk⟩ := opaqueTypes_typed (P' := p') (ts := ts) ns hout hC
        (fun q hq => hopq q (.inl hq)) (fun q hq => hfresh q (.inl hq))
        (List.nodup_append.mp hnd).1
      have hreg : ∀ q ∈ ns, Dk.knownTypes[q.2]? = some 0 := fun q hq =>
        houtk.registered _ (List.mem_append_right _ (List.mem_map_of_mem hq))
      have hp' := hp.extra houtk.ctx (P' := p') (Y := fun n => IsOpq n = true)
        (Procedure.noCalls_structured (hnc proc md hdp))
        (fun g o hb t b hlk c hc => Procedure.noCalls_cfg (hnc proc md hdp) g o hb (t, b)
          (List.mem_of_lookup_eq_some hlk) c hc)
        (fun ss o hb tc htc hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact hnotE _ (hlt proc md ss o hdp hb tc htc) hm
          · obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
            have := hopq q (.inl hq)
            rw [he, hlt proc md ss o hdp hb tc htc] at this
            cases this)
        hP (fun ss o hb tc htc h' => by rw [hlt proc md ss o hdp hb tc htc] at h'; cases h')
      have hsub := GenOpaqueTypeParams.ProcWellTyped.substProc hp' (S := (opaqueTypes ns).2)
        (P' := p') (Y := fun _ => False) hts
        (opaqueTypes_rangeKnown hreg) opaqueTypes_values
        (fun a ha => opaqueTypes_find? (by rw [hfst]; exact List.mem_of_mem_dedup _ _ ha))
        (Procedure.noCalls_structured (hnc proc md hdp))
        (Procedure.noCalls_cfg (hnc proc md hdp)) (fun n hn => .inl hn) (fun _ _ _ _ _ h => h)
      have houtk' : OutCtx (E ++ ns.map (·.2)) C Dk := houtk
      obtain ⟨Dend, hds'⟩ := declsWT_typed hts htn hnc hlt hP ds blks hmem' hr hopq' hnd'
        (E ++ ns.map (·.2)) C Dk Cend houtk' hC
        (fun n hn => by
          rcases List.mem_append.mp hn with hn | hn
          · exact hE n hn
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn; exact hopq q (.inl hq))
        (fun q hq hqE => by
          rcases List.mem_append.mp hqE with hqE | hqE
          · exact hfresh q (.inr hq) hqE
          · exact hdisj _ hqE _ (List.mem_map_of_mem hq) rfl)
        hds
      rw [List.append_assoc, List.singleton_append]
      exact ⟨Dend, hopqDecls.append (.cons _ _ _ _ _ _ (.proc _ _ _ md hsub) hds')⟩
    · -- A lemma with type parameters: its opaque types, then it substituted.
      cases hd with
      | lemma _ _ _ he _ hv =>
      obtain ⟨Dk, hopqDecls, houtk⟩ := opaqueTypes_typed (P' := p') (ts := ts) ns hout hC
        (fun q hq => hopq q (.inl hq)) (fun q hq => hfresh q (.inl hq))
        (List.nodup_append.mp hnd).1
      have hreg : ∀ q ∈ ns, Dk.knownTypes[q.2]? = some 0 := fun q hq =>
        houtk.registered _ (List.mem_append_right _ (List.mem_map_of_mem hq))
      have he' : ExprWellTyped Dk ts (l.e.applyTypeSubst (opaqueTypes ns).2) .bool :=
        ((he.of_contextExtends houtk.ctx.contextExtends).applyTypeSubst_bool _
          (opaqueTypes_rangeKnown hreg)).of_scopeExtends fun x ty hx => by
            rw [TypeScopes.find?_substTys, hts x] at hx; cases hx
      have hclosed : annotTyVars (l.e.applyTypeSubst (opaqueTypes ns).2) = [] :=
        annotTyVars_applyTypeSubst_eq_nil opaqueTypes_values
          (fun a ha => opaqueTypes_find? (by rw [hfst]; exact List.mem_of_mem_dedup _ _ (hv a ha)))
      obtain ⟨Dend, hds'⟩ := declsWT_typed hts htn hnc hlt hP ds blks hmem' hr hopq' hnd'
        (E ++ ns.map (·.2)) C Dk Cend houtk hC
        (fun n hn => by
          rcases List.mem_append.mp hn with hn | hn
          · exact hE n hn
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn; exact hopq q (.inl hq))
        (fun q hq hqE => by
          rcases List.mem_append.mp hqE with hqE | hqE
          · exact hfresh q (.inr hq) hqE
          · exact hdisj _ hqE _ (List.mem_map_of_mem hq) rfl)
        hds
      rw [List.append_assoc, List.singleton_append]
      exact ⟨Dend, hopqDecls.append (.cons _ _ _ _ _ _
        (.lemma _ _ { l with typeArgs := [], e := l.e.applyTypeSubst (opaqueTypes ns).2 } md he'
          List.nodup_nil (fun v hv => by simp [hclosed] at hv)) hds')⟩

/-! ### The names the output declares -/

/-- The names of kind `k` a list of declarations declares. -/
private abbrev namesOfKind (k : DeclKind) (ds : List Decl) : List Expression.Ident :=
  (ds.filter fun d => declNameKind d == k).flatMap Decl.names

/-- The opaque type names `ns` draws, as identifiers, when `k` is the kind of types. -/
private abbrev opaqueNames (k : DeclKind) (ns : List (TyIdentifier × String)) :
    List Expression.Ident :=
  if k = .type then ns.map fun q => ⟨q.2, ()⟩ else []

/-- The names of kind `k` of a concatenation are those of its parts. -/
private theorem namesOfKind_append (k : DeclKind) (a b : List Decl) :
    namesOfKind k (a ++ b) = namesOfKind k a ++ namesOfKind k b := by
  simp only [namesOfKind, List.filter_append, List.flatMap_append]

/-- The names of kind `k` one declaration declares. -/
private theorem namesOfKind_singleton (k : DeclKind) (d : Decl) :
    namesOfKind k [d] = if declNameKind d = k then d.names else [] := by
  by_cases h : declNameKind d = k <;> simp [namesOfKind, h]

/-- The opaque types `opaqueTypes ns` declares are the names `ns` draws. -/
private theorem namesOfKind_opaqueTypes (k : DeclKind) :
    ∀ ns : List (TyIdentifier × String),
      namesOfKind k (opaqueTypes ns).1 = opaqueNames k ns
  | [] => by simp [namesOfKind, opaqueNames, opaqueTypes]
  | q :: rest => by
    have ih := namesOfKind_opaqueTypes k rest
    have hd : declNameKind (Decl.opaqueType q.2) = .type := rfl
    have hn : (Decl.opaqueType q.2).names = [⟨q.2, ()⟩] := rfl
    rw [show (opaqueTypes (q :: rest)).1 = [Decl.opaqueType q.2] ++ (opaqueTypes rest).1 from rfl,
      namesOfKind_append, ih, namesOfKind_singleton, hd, hn]
    by_cases hk : k = .type
    · subst hk; simp [opaqueNames]
    · simp [opaqueNames, hk, Ne.symm hk]

/-- The names a block declares are the opaque types it draws and the names of the declaration it
    is made of. -/
private theorem namesOfKind_block (k : DeclKind) {d : Decl} {blk : List Decl}
    {ns : List (TyIdentifier × String)} (hb : BlockWT d blk ns) :
    namesOfKind k blk = opaqueNames k ns ++ namesOfKind k [d] := by
  rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨proc, md, rfl, -, rfl⟩ | ⟨l, md, rfl, -, rfl⟩
  · simp [opaqueNames]
  · rw [namesOfKind_append, namesOfKind_opaqueTypes, namesOfKind_singleton,
      namesOfKind_singleton]
    rfl
  · rw [namesOfKind_append, namesOfKind_opaqueTypes, namesOfKind_singleton,
      namesOfKind_singleton]
    rfl

/-- The names of kind `k` the output declares are those of the input followed, up to order, by
    the opaque types drawn when `k` is the kind of types. -/
private theorem namesOfKind_perm (k : DeclKind) :
    ∀ {ds : List Decl} {blks : List (List Decl × List (TyIdentifier × String))},
      List.Rel₂ (fun d b => BlockWT d b.1 b.2) ds blks →
      (namesOfKind k (blks.map (·.1)).flatten).Perm
        (namesOfKind k ds ++ opaqueNames k (blks.map (·.2)).flatten)
  | [], [], .nil => by simp [opaqueNames]
  | d :: ds, (blk, ns) :: blks, .cons hb hr => by
    have ih := namesOfKind_perm k hr
    have hblk := namesOfKind_block k hb
    have hon : opaqueNames k (ns ++ (blks.map (·.2)).flatten) =
        opaqueNames k ns ++ opaqueNames k (blks.map (·.2)).flatten := by
      simp only [opaqueNames]; split <;> simp
    simp only [List.map_cons, List.flatten_cons]
    rw [namesOfKind_append, hblk, hon, show d :: ds = [d] ++ ds from rfl, namesOfKind_append]
    refine (List.Perm.append_left _ ih).trans ?_
    refine List.perm_iff_count.mpr fun a => ?_
    simp only [List.count_append]
    omega

/-! ### A run of the pipeline phase -/

/-- `genOpaqueTypeParams` keeps the factory and a well-formed generator. -/
private theorem genOpaqueTypeParams_good (F : Lambda.Factory CoreLParams) (p : Program)
    (avoid : Bool) (extra : List String) :
    Transform.Good (fun σ => σ.genState.WF ∧ σ.factory = F)
      (genOpaqueTypeParams p avoid extra) := by
  have hname : ∀ taken name tv, Transform.Good (fun σ => σ.genState.WF ∧ σ.factory = F)
      (liftM (genOpaqueTypeName taken name tv) : Transform.CoreTransformM CoreIdent) :=
    fun _ _ _ => Transform.Good.lift (Transform.GenOK.genAvoiding _ _)
      fun _ h => ⟨h.1, fun _ hγ => ⟨hγ, h.2⟩⟩
  have hsubst : ∀ taken name tyVars, Transform.Good (fun σ => σ.genState.WF ∧ σ.factory = F)
      (mkOpaqueSubst taken name tyVars) := fun taken name tyVars => by
    unfold mkOpaqueSubst
    exact .bind (.mapM (fun tv => .bind (hname taken name tv) fun _ => .pure _) _) fun _ => .pure _
  unfold genOpaqueTypeParams runAvoiding genOpaqueProc genOpaqueLemma
  refine .bind (.bind (Transform.Good.foldlM (fun acc d => ?_) _ _) fun _ => .pure _)
    fun _ => .pure _
  repeat first
    | exact Transform.Good.pure _
    | exact Transform.Good.throw _
    | exact .bind (hsubst _ _ _) fun _ => .pure _
    | refine Transform.Good.bind ?_ fun _ => ?_
    | dsimp only
    | split

/-- The lemmas of the output of `runAvoiding` have no annotation type variable when those of
    its input have only type parameters. -/
private theorem declsWT_closed :
    ∀ {ds : List Decl} {blks : List (List Decl × List (TyIdentifier × String))},
      List.Rel₂ (fun d b => BlockWT d b.1 b.2) ds blks →
      (∀ l md, Decl.lemma l md ∈ ds → ∀ v ∈ annotTyVars l.e, v ∈ l.typeArgs) →
      ∀ l md, Decl.lemma l md ∈ (blks.map (·.1)).flatten → annotTyVars l.e = []
  | [], [], .nil, _ => by intro _ _ h; cases h
  | d :: ds, (blk, ns) :: blks, .cons hb hr, hv => by
    intro l md hm
    simp only [List.map_cons, List.flatten_cons, List.mem_append] at hm
    rcases hm with hm | hm
    · dsimp only at hb
      have hopq : Decl.lemma l md ∉ (opaqueTypes ns).1 := by
        simp [opaqueTypes, Decl.opaqueType]
      rcases hb with ⟨rfl, rfl, -, hlk⟩ | ⟨proc, md', rfl, -, rfl⟩ | ⟨l', md', rfl, hfst, -, rfl⟩
      · rcases List.mem_singleton.mp hm with rfl
        refine List.eq_nil_iff_forall_not_mem.mpr fun v hv' => ?_
        have := List.mem_of_mem_dedup _ _ (hv l md List.mem_cons_self v hv')
        rw [hlk l md rfl] at this
        cases this
      · rcases List.mem_append.mp hm with hm | hm
        · exact absurd hm hopq
        · simp at hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact absurd hm hopq
        · rcases List.mem_singleton.mp hm with ⟨⟩
          exact annotTyVars_applyTypeSubst_eq_nil opaqueTypes_values fun a ha => opaqueTypes_find?
            (by rw [hfst]; exact List.mem_of_mem_dedup _ _ (hv l' _ List.mem_cons_self a ha))
    · exact declsWT_closed hr (fun l' md' h => hv l' md' (List.mem_cons_of_mem _ h)) l md hm

/-- **What a run of the pipeline phase makes of the declarations** (`DeclsWT`), when the
    annotation type variables of each lemma are among its type parameters, with the factory it
    started with and a well-formed generator. -/
private theorem pipelinePhase_declsWT {p out : Program} {s s' : Transform.CoreTransformState}
    {changed : Bool} (hwf : s.genState.WF)
    (hv : ∀ l md, Decl.lemma l md ∈ p.decls → ∀ v ∈ annotTyVars l.e, v ∈ l.typeArgs)
    (h : (genOpaqueTypeParamsPipelinePhase.transform p).run s = (.ok (changed, out), s')) :
    DeclsWT p.decls out.decls ∧ s'.genState.WF ∧ s'.factory = s.factory := by
  have hgood := Transform.Good.withClaimedPrefixes (I := fun σ => σ.genState.WF ∧
      σ.factory = s.factory) (fun _ h _ => h) (pass := "genOpaqueTypeParams")
    (pfxs := [opaqueTypePrefix, freeTyPrefix]) (p := p)
    (recorded := fun _ out => [opaqueTypePrefix, freeTyPrefix].filter
      (Transform.declaresWithPrefix out))
    (fun free => genOpaqueTypeParams_good s.factory p (!free) (factoryNames s.factory))
  rw [genOpaqueTypeParamsPipelinePhase_ok] at h
  have ⟨⟨hwf', hfac⟩, _⟩ := hgood s _ s' ⟨hwf, rfl⟩ h
  refine ⟨?_, hwf', hfac⟩
  obtain ⟨_, _, s₀, out₀, ht, hg, rfl⟩ := Transform.withClaimedPrefixes_run h
  have hpost : ∀ avoid, Transform.PostGen CoreGenState.WF
      (genOpaqueTypeParams p avoid (factoryNames s.factory)) fun r _ =>
      DeclsWT p.decls r.2.decls := fun _ => by
    unfold genOpaqueTypeParams
    refine Transform.PostGen.bind (runAvoiding_postWT _ p) fun w =>
      Transform.PostGen.pure fun _ hw => ?_
    obtain ⟨-, blks, hr, he, hq, hnd⟩ := hw
    refine ⟨blks, hr, ?_, hq, hnd⟩
    rw [closeLemmaTypeVarsAvoiding_of_closed _ _ (he ▸ declsWT_closed hr hv), he]
  exact hpost _ s₀ _ _ (hg ▸ hwf) ht

/-- The opaque type names drawn, as identifiers, are distinct when their strings are. -/
private theorem opaqueNames_nodup {k : DeclKind} {ns : List (TyIdentifier × String)}
    (h : (ns.map (·.2)).Nodup) : (opaqueNames k ns).Nodup := by
  unfold opaqueNames
  split
  · have : ns.map (fun q => (⟨q.2, ()⟩ : Expression.Ident)) =
        (ns.map (·.2)).map fun n => (⟨n, ()⟩ : Expression.Ident) := by simp
    rw [this]
    exact List.Pairwise.map _ (fun a b hab heq => hab (congrArg Lambda.Identifier.name heq)) h
  · exact .nil

/-- **The names the output of a run declares**: of each kind, distinct when those of the input
    are and its type names have no opaque prefix; of types, those of the input or opaque-prefixed
    ones. -/
private theorem declsWT_names {p out : Program} (h : DeclsWT p.decls out.decls)
    (hnd : ∀ k, (programNamesOfKind p k).Nodup)
    (htn : ∀ n ∈ programNamesOfKind p .type, IsOpq n.name = false) :
    (∀ k, (programNamesOfKind out k).Nodup) ∧
      ∀ n ∈ programNamesOfKind out .type,
        n ∈ programNamesOfKind p .type ∨ IsOpq n.name = true := by
  obtain ⟨blks, hr, he, hq, hndd⟩ := h
  have hperm : ∀ k, (programNamesOfKind out k).Perm
      (programNamesOfKind p k ++ opaqueNames k (blks.map (·.2)).flatten) := fun k => by
    show (namesOfKind k out.decls).Perm _
    rw [he]
    exact namesOfKind_perm k hr
  have hopqN : ∀ k, ∀ n ∈ opaqueNames k (blks.map (·.2)).flatten, IsOpq n.name = true :=
    fun k n hn => by
      unfold opaqueNames at hn
      split at hn
      · obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hn
        exact hq q hqm
      · cases hn
  refine ⟨fun k => (hperm k).nodup_iff.mpr ?_, fun n hn => ?_⟩
  · refine List.nodup_append.mpr ⟨hnd k, opaqueNames_nodup hndd, fun a ha b hb hab => ?_⟩
    subst hab
    have h1 := hopqN k a hb
    unfold opaqueNames at hb
    split at hb
    · rename_i hk
      subst hk
      rw [htn a ha] at h1
      cases h1
    · cases hb
  · rcases List.mem_append.mp ((hperm .type).mem_iff.mp hn) with h | h
    · exact .inl h
    · exact .inr (hopqN _ n h)

/-- **A run of the pipeline phase keeps programs well typed**, in the same context, variable
    scopes and factory, when the scopes declare nothing, no procedure makes a call, and no type
    name of the input, of its procedure bodies or of the context has the opaque prefix. It ends
    with a well-formed generator state and the factory it started with. -/
theorem pipelinePhase_wellTyped {C : LContext CoreLParams} {ts : TypeScopes} {p out : Program}
    {s s' : Transform.CoreTransformState} {changed : Bool} (hwf : s.genState.WF)
    (hts : ∀ x, ts.find? x = none)
    (hnc : Program.allStatements Statements.noCalls p = true)
    (htn : ∀ n ∈ programNamesOfKind p .type, IsOpq n.name = false)
    (hlt : ∀ proc md ss o, Decl.proc proc md ∈ p.decls → proc.body = .structured ss o →
      ∀ tc ∈ Block.localTypeDecls ss, IsOpq tc.name = false)
    (hC : LContext.KnownTypesAll (fun n => IsOpq n = false) C)
    (hwt : ProgramWellTyped C ts p)
    (h : (genOpaqueTypeParamsPipelinePhase.transform p).run s = (.ok (changed, out), s')) :
    ProgramWellTyped C ts out ∧ s'.genState.WF ∧ s'.factory = s.factory := by
  obtain ⟨hnd, Cend, hds⟩ := hwt
  have hlv : ∀ l md, Decl.lemma l md ∈ p.decls → ∀ v ∈ annotTyVars l.e, v ∈ l.typeArgs := by
    intro l md hm
    obtain ⟨_, _, _, hdl⟩ := hds.mem_typed _ hm
    cases hdl with
    | lemma _ _ _ _ _ hv => exact hv
  obtain ⟨hd, hwf', hfac⟩ := pipelinePhase_declsWT hwf hlv h
  obtain ⟨hnd', hP⟩ := declsWT_names hd hnd htn
  obtain ⟨blks, hr, he, hq, hndd⟩ := hd
  have hnc' : ∀ proc md, Decl.proc proc md ∈ p.decls →
      proc.body.allStatements Statements.noCalls = true := fun proc md hd => by
    simpa [Program.allStatements, Decl.allStatements] using List.all_eq_true.mp hnc _ hd
  obtain ⟨Dend, hds'⟩ := declsWT_typed (p' := out) hts htn hnc' hlt hP p.decls blks
    (fun _ h => h) hr hq hndd [] C C Cend ⟨ContextExtra.refl _ C, fun _ h => by cases h⟩ hC
    (fun _ h => by cases h) (fun _ _ h => by cases h) hds
  exact ⟨⟨hnd', Dend, he ▸ hds'⟩, hwf', hfac⟩

end Core.GenOpaqueTypeParams
