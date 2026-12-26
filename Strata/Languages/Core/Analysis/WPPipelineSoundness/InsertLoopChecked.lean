/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.InstWellFormedSemanticsEval
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

import Strata.Languages.Core.StatementCollectExprs

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopSimplifyReady
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecordedDef
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimChecked
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.CheckedTransport
import Strata.Languages.Core.Analysis.WPPipelineSoundness.StateFnsLocalFacts
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopSimplifyReady
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopPolyReady
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAsserts
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAssertsPhase
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimChecked
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
import all Strata.Transform.InsertLoopInvariantAssertsProps
import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.DL.Lambda.LExpr
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import Strata.Transform.Passive.WellTypedProps
import Strata.Languages.Core.Analysis.WPPipelineSoundness.GroundAnnotsFacts

/-! # Inserting loop checks keeps the facts of type checking

The phase inserting loop checks rewrites procedure bodies only, keeps the state's factory, and
replaces each loop carrying invariants or a measure by its checked form: assertions and
assumptions of the invariants, of the negated guard and of the measure bounds, the measure
snapshot `$__loop_measure_<n>`, and the loop without invariants and measure. So it keeps the facts
of the type-checked program that read only declarations, headers and contracts (the
`_of_eraseBody` lemmas of `CheckedTransport`), and those that read bodies: constants free of
datatype values (`insertLoop_constsNoData`), operators instantiable by monomorphization
(`insertLoop_opsInstantiable`), ground instances reading their parameters and locals
(`insertLoop_groundInstancesScoped`), integer measures and the integer type known (no measure is
left), loop reads kept and loop conditions typed (`insertLoop_loopCondsTyped`). These hold on
programs without snapshot-prefixed names (`ProgramNamesUnreserved`) of the totalized segment, and
together give the facts of type checking of the output (`CheckedToTotalized`,
`insertLoopCheckedKept_of_unreserved`). The loop reads the phase's obligation asks of its input
are a fact of type checking the invariant carries (`insertLoopLoopReadsKept_holds`).

Key theorems: `insertLoopCheckedKept_of_unreserved`, `insertLoopLoopReadsKept_holds`,
`insertLoop_opsInstantiable`, `insertLoop_groundInstancesScoped`, `insertLoop_loopCondsTyped`,
`insertLoop_constsNoData`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.InsertLoopPhase
open Core.Specification.Analysis.WPPipeline.InsertLoopPhaseFacts

open Core Imperative Lambda Core.Logic Imperative.InsertLoopInvAsserts

variable {mp : String}

/-! ## Operators -/

/-- An operator node of a comparison is one of the compared expressions' or `Int.Lt` at its
    signature. -/
private theorem opNodes_lt (a b : Expression.Expr) :
    ∀ x ∈ opNodes (HasIntOps.lt (P := Expression) a b), x ∈ opNodes a ∨ x ∈ opNodes b ∨
      x = (⟨"Int.Lt", ()⟩, some (LMonoTy.arrow .int (LMonoTy.arrow .int .bool))) := by
  intro x hx
  simp only [HasIntOps.lt, intLt_opExpr_eq, opNodes, List.mem_append, List.mem_singleton] at hx
  exact hx.elim (Or.elim · (.inr ∘ .inr) .inl) (.inr ∘ .inl)

/-- A state keeping the totalized start factory has Core's integer comparison as its function
    `Int.Lt`. -/
private theorem intLt_of_startFactoryKept {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} (h : StartFactoryKept moreFns Bool.true Bool.false s) :
    s.factory["Int.Lt"]? = some (Lambda.intLtFunc (T := CoreLParams)).func :=
  startFactory_core h coreFactory_intLt fun F₀ hF₀ => by
    rw [Lambda.FactoryG.getElem?_addFactory hF₀, coreFactory_intLt]
    rfl

/-- **The phase inserting loop checks keeps every operator node monomorphization indexes
    annotated at an instance of its function** (`ProgOpsInstantiable`), when the state's
    `Bool.Not` and `Int.Lt` are Core's and no program function is named like a function of the
    state's factory: the checks add the monomorphic `Bool.Not` and `Int.Lt` at their
    signatures. -/
theorem insertLoop_opsInstantiable {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrel : List.Rel₂ (Core.Decl.BodyRel (BlockRel mp [])) p.decls p'.decls)
    (hF : s'.factory = s.factory)
    (hnot : s.factory["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (hlt : s.factory["Int.Lt"]? = some (Lambda.intLtFunc (T := CoreLParams)).func)
    (hfn : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, s.factory[f.name.name]? = none)
    (hp : ProgOpsInstantiable s p) : ProgOpsInstantiable s' p' := by
  let Inst : Expression.Expr → Prop := fun e => ∀ x ∈ opNodes e, ∀ fdef src,
    (MonomorphizeFunctions.collectPolymorphicFuncDecls p s.factory).lookup s.factory x.1.name =
      some (fdef, src) → (MonomorphizeFunctions.getTypeSubstitution fdef x.2).isSome
  have hbuiltin : ∀ {nm : String} {f : LFunc CoreLParams} {ty : Option LMonoTy},
      s.factory[nm]? = some f → (MonomorphizeFunctions.getTypeSubstitution f.toFunc ty).isSome →
      Inst (.op default ⟨nm, ()⟩ ty) := by
    intro nm f ty hs hty x hx fdef src hl
    cases List.mem_singleton.1 hx
    rcases lookup_some hl with ⟨didx, d, -, hdd, hf, hn⟩ | ⟨-, lf, hlf, rfl⟩
    · cases (hn ▸ hfn d (List.mem_of_getElem? hdd) fdef hf).symm.trans hs
    · cases hlf.symm.trans hs
      exact hty
  have hnotI : ∀ g, Inst g → Inst (HasBoolOps.not (P := Expression) g) :=
    fun g hg x hx => (LoopElim.opNodes_not g x hx).elim (hg x)
      fun h => hbuiltin hnot rfl x (List.mem_singleton.2 h)
  have hltI : ∀ a b, Inst a → Inst b → Inst (HasIntOps.lt (P := Expression) a b) :=
    fun a b ha hb x hx => (opNodes_lt a b x hx).elim (ha x)
      (Or.elim · (hb x) fun h => hbuiltin hlt rfl x (List.mem_singleton.2 h))
  have hfv : ∀ x, Inst (HasFvar.mkTypedFvar (P := Expression) x HasInt.intTy) := fun _ _ => nofun
  have hz : Inst (HasInt.zero (P := Expression)) := nofun
  intro d' hd' e he x hx fdef src hl
  rw [hF, LoopElim.lookup_eraseBody (BodyRewrite.bodyRewrite_eraseBody hrel)] at hl
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨-, rfl⟩⟩ :=
    BodyRewrite.bodyRewrite_decl hrel hd'
  · simp only [Decl.statements, Body.statements, List.mem_append] at he
    rcases he with he | he
    · refine blockRel_exprs (P := Inst) hnotI (fun n => hnotI _ (hltI _ _ (hfv _) hz))
        (fun n me hme => hltI _ _ hme (hfv _)) hr (fun e' he' => hp _ hd e' ?_) e he x hx
        fdef src (hF ▸ hl)
      simp only [Decl.statements, Body.statements, hb, BodyRewrite.allExprs_eq_blockExprs]
      exact List.mem_append_left _ he'
    · refine hp _ hd e (List.mem_append_right _ ?_) x hx fdef src (hF ▸ hl)
      simpa [Decl.ownExprs, hb] using he
  · exact hp d' hd e he x hx fdef src (hF ▸ hl)

/-! ## What a body reads -/

mutual
/-- Every expression of a statement in order is one `StmtsOk` reads of it. -/
private theorem stmtExprs_sub : ∀ (s : Statement) (e : Expression.Expr),
    e ∈ Core.Statement.collectExprs s → e ∈ readsOf s
  | .cmd (.cmd c), e, he => by
    rcases c with ⟨_, _, _ | _, _⟩ | ⟨_, _ | _, _⟩ | _ | _ | _ <;>
      simp_all [collect_exprs, Imperative.ExprOrNondet.toList, stmtCollect, stmtOwnCollect,
        cmdCollect, Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList]
  | .cmd (.call _ _ args _), e, he => by
    simp only [collect_exprs, List.mem_filterMap] at he
    simp only [stmtCollect, stmtOwnCollect, cmdCollect, Statement.cmdExprs, List.append_nil,
      List.mem_append, List.flatMap_singleton', CallArg.getInputExprs, Calls.getInputExprs,
      List.mem_filterMap]
    exact .inr (he.imp fun a ⟨ha, hae⟩ => ⟨ha, by cases a <;> simp_all⟩)
  | .block _ bss _, e, he => blockExprs_sub bss e he
  | .ite c tss ess _, e, he => by
    simp only [collect_exprs, List.mem_append] at he
    simp only [stmtCollect, stmtOwnCollect, List.mem_append]
    rcases he with (he | he) | he
    · cases c <;> simp_all [Imperative.ExprOrNondet.toList, ExprOrNondet.toList]
    · exact .inr (.inl (blockExprs_sub tss e he))
    · exact .inr (.inr (blockExprs_sub ess e he))
  | .loop g m inv body _, e, he => by
    simp only [collect_exprs, List.mem_append] at he
    simp only [stmtCollect, stmtOwnCollect, Statement.loopExprs, List.mem_append,
      List.mem_flatMap, List.mem_singleton]
    rcases he with ((he | he) | he) | he
    · cases g <;> simp_all [Imperative.ExprOrNondet.toList, ExprOrNondet.toList]
    · exact .inl ⟨e, .inl (.inr he), rfl⟩
    · exact .inl ⟨e, .inr he, rfl⟩
    · exact .inr (blockExprs_sub body e he)
  | .exit _ _, _, he => nomatch he

/-- Every expression of a statement list in order is one `StmtsOk` reads of it. -/
private theorem blockExprs_sub : ∀ (ss : Statements) (e : Expression.Expr),
    e ∈ Core.Statements.collectExprs ss → e ∈ readsOfB ss
  | [], _, he => nomatch he
  | s :: ss, e, he => by
    simp only [collect_exprs, List.mem_append] at he
    simp only [stmtsCollect, List.mem_append]
    exact he.imp (stmtExprs_sub s e) (blockExprs_sub ss e)
end

mutual
/-- Every expression `StmtsOk` reads of a statement is one of its expressions in order, or the
    variable of an in-out argument of a call. -/
private theorem readsOf_sub : ∀ (s : Statement) (e : Expression.Expr), e ∈ readsOf s →
    e ∈ Core.Statement.collectExprs s ∨ ∃ x, e = HasFvar.mkFvar (P := Expression) x
  | .cmd (.cmd c), e, he => by
    left
    rcases c with ⟨_, _, _ | _, _⟩ | ⟨_, _ | _, _⟩ | _ | _ | _ <;>
      simp_all [collect_exprs, Imperative.ExprOrNondet.toList, stmtCollect, stmtOwnCollect,
        cmdCollect, Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList]
  | .cmd (.call pn ta args md), e, he => by
    have hc : readsOf (.cmd (.call pn ta args md)) = CallArg.getInputExprs args := by
      simp [stmtCollect, stmtOwnCollect, cmdCollect, Statement.cmdExprs, Statement.cmdTyArgs,
        CmdExt.initTypes]
    obtain ⟨a, ha, hae⟩ := List.mem_filterMap.1 (hc ▸ he)
    rcases a with e' | x | x <;> simp only [Option.some.injEq, reduceCtorEq] at hae
    · rw [Core.Statement.collectExprs_call]
      exact .inl (List.mem_filterMap.2 ⟨_, ha, by simp [hae]⟩)
    · exact .inr ⟨x, hae.symm⟩
  | .block _ bss _, e, he => readsOfB_sub bss e he
  | .ite c tss ess _, e, he => by
    simp only [stmtCollect, stmtOwnCollect, List.mem_append] at he
    simp only [collect_exprs, List.mem_append]
    rcases he with he | he | he
    · cases c <;> simp_all [Imperative.ExprOrNondet.toList, ExprOrNondet.toList]
    · exact (readsOfB_sub tss e he).imp_left (.inl ∘ .inr)
    · exact (readsOfB_sub ess e he).imp_left .inr
  | .loop g m inv body _, e, he => by
    simp only [stmtCollect, stmtOwnCollect, Statement.loopExprs, List.mem_append,
      List.mem_flatMap, List.mem_singleton] at he
    simp only [collect_exprs, List.mem_append]
    rcases he with ⟨e', (he' | he') | he', rfl⟩ | he
    · cases g <;> simp_all [Imperative.ExprOrNondet.toList, ExprOrNondet.toList]
    · exact .inl (.inl (.inl (.inr he')))
    · exact .inl (.inl (.inr he'))
    · exact (readsOfB_sub body e he).imp_left .inr
  | .exit _ _, _, he => nomatch he

/-- Every expression `StmtsOk` reads of a statement list is one of its expressions in order, or
    the variable of an in-out argument of a call. -/
private theorem readsOfB_sub : ∀ (ss : Statements) (e : Expression.Expr), e ∈ readsOfB ss →
    e ∈ Core.Statements.collectExprs ss ∨ ∃ x, e = HasFvar.mkFvar (P := Expression) x
  | [], _, he => nomatch he
  | s :: ss, e, he => by
    simp only [stmtsCollect, List.mem_append] at he
    simp only [collect_exprs, List.mem_append]
    exact he.elim (fun h => (readsOf_sub s e h).imp_left .inl)
      fun h => (readsOfB_sub ss e h).imp_left .inr
end

mutual
/-- A variable a statement reads is a free variable of an expression `StmtsOk` reads of it. -/
private theorem getVars_sub : ∀ (s : Statement) (x : Expression.Ident), x ∈ Stmt.getVars s →
    ∃ e ∈ readsOf s, x ∈ HasFvars.getFvars (P := Expression) e
  | .cmd (.cmd c), x, hx => by
    rcases c with ⟨_, _, _ | _, _⟩ | ⟨_, _ | _, _⟩ | _ | _ | _ <;>
      simp_all [Stmt.getVars, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        ExprOrNondet.getVars, stmtCollect, stmtOwnCollect, cmdCollect, Statement.cmdExprs,
        Cmd.readExprs, ExprOrNondet.toList]
  | .cmd (.call _ _ args _), x, hx => by
    simp only [Stmt.getVars, HasVarsImp.readVars, CmdExt.readVars, List.mem_flatMap] at hx
    simp only [stmtCollect, stmtOwnCollect, cmdCollect, Statement.cmdExprs, List.append_nil,
      List.mem_append, List.flatMap_singleton', CallArg.getInputExprs]
    exact hx.imp fun _ => .imp_left .inr
  | .block _ bss _, x, hx => getVarsB_sub bss x hx
  | .ite c tss ess _, x, hx => by
    simp only [Stmt.getVars, List.mem_append] at hx
    simp only [stmtCollect, stmtOwnCollect, List.mem_append]
    rcases hx with (hx | hx) | hx
    · cases c <;> simp_all [ExprOrNondet.getVars, ExprOrNondet.toList]
    · exact (getVarsB_sub tss x hx).imp fun _ => .imp_left (.inr ∘ .inl)
    · exact (getVarsB_sub ess x hx).imp fun _ => .imp_left (.inr ∘ .inr)
  | .loop g m inv body _, x, hx => by
    simp only [Stmt.getVars, List.mem_append, List.mem_flatMap] at hx
    simp only [stmtCollect, stmtOwnCollect, Statement.loopExprs, List.mem_append,
      List.mem_flatMap, List.mem_singleton]
    rcases hx with ((hx | hx) | ⟨lp, hlp, hx⟩) | hx
    · cases g with
      | det ge => exact ⟨ge, .inl ⟨ge, .inl (.inl (by simp [ExprOrNondet.toList])), rfl⟩,
          by simpa [ExprOrNondet.getVars] using hx⟩
      | nondet => simp [ExprOrNondet.getVars] at hx
    · cases m with
      | none => simp at hx
      | some me => exact ⟨me, .inl ⟨me, .inl (.inr (by simp)), rfl⟩, by simpa using hx⟩
    · exact ⟨lp.2, .inl ⟨lp.2, .inr (List.mem_map_of_mem hlp), rfl⟩, hx⟩
    · exact (getVarsB_sub body x hx).imp fun _ => .imp_left .inr
  | .exit _ _, _, hx => nomatch hx

/-- A variable a statement list reads is a free variable of an expression `StmtsOk` reads of
    it. -/
private theorem getVarsB_sub : ∀ (ss : Statements) (x : Expression.Ident), x ∈ Block.getVars ss →
    ∃ e ∈ readsOfB ss, x ∈ HasFvars.getFvars (P := Expression) e
  | [], _, hx => nomatch hx
  | s :: ss, x, hx => (List.mem_append.1 hx).elim
    (fun h => (getVars_sub s x h).imp fun _ => .imp_left (List.mem_append_left _))
    fun h => (getVarsB_sub ss x h).imp fun _ => .imp_left (List.mem_append_right _)

end

/-- A comparison reads the free variables and type variables of the compared expressions. -/
private theorem exprOk_lt {X : Expression.Ident → Prop} {A : String → Prop}
    {a b : Expression.Expr} (ha : ExprOk X A a) (hb : ExprOk X A b) :
    ExprOk X A (HasIntOps.lt (P := Expression) a b) := by
  refine ⟨fun p hp => ?_, fun v hv => ?_⟩
  · simp only [HasIntOps.lt, intLt_opExpr_eq, LExpr.freeVars, List.nil_append,
      List.mem_append] at hp
    exact hp.elim (ha.1 p) (hb.1 p)
  · simp only [HasIntOps.lt, intLt_opExpr_eq, Lambda.annotTyVars, Lambda.exprAnnotTys,
      List.mem_flatMap, List.mem_append] at hv
    obtain ⟨t, (ht | ht) | ht, hv⟩ := hv
    · cases List.mem_singleton.1 ht
      simp [LMonoTy.freeVars, LMonoTys.freeVars] at hv
    · exact ha.2 v (List.mem_flatMap.2 ⟨t, ht, hv⟩)
    · exact hb.2 v (List.mem_flatMap.2 ⟨t, ht, hv⟩)

/-- A snapshot variable annotated as an integer reads only itself and no type variable. -/
private theorem exprOk_snap {X : Expression.Ident → Prop} {A : String → Prop}
    {x : Expression.Ident} (hx : X x) :
    ExprOk X A (HasFvar.mkTypedFvar (P := Expression) x HasInt.intTy) :=
  ⟨fun _ hp => by
    simp only [HasFvar.mkTypedFvar, LExpr.freeVars_read_identifier, List.mem_singleton] at hp
    exact hp ▸ hx, fun _ hv => by
    simp [HasFvar.mkTypedFvar, Lambda.annotTyVars, HasInt.intTy,
      LTy.toMonoType?, LMonoTy.freeVars, LMonoTys.freeVars] at hv⟩

/-- Zero reads nothing. -/
private theorem exprOk_zero {X : Expression.Ident → Prop} {A : String → Prop} :
    ExprOk X A (HasInt.zero (P := Expression)) :=
  ⟨fun _ hp => by simp [HasInt.zero, LExpr.intConst] at hp, fun _ ha => by
    simp [HasInt.zero, LExpr.intConst, Lambda.annotTyVars] at ha⟩

/-- A contract-wrapped body def-use well formed from some names has its body def-use well
    formed from some names. -/
private theorem defUse_of_contractWrapped {q : Core.Procedure} {ss : Statements}
    {D df : Expression.Ident → Bool}
    (h : Block.defUseWellFormed D df (q.contractWrapped ss) = Bool.true) :
    ∃ D', Block.defUseWellFormed D' df ss = Bool.true := by
  simp only [Imperative.Procedure.contractWrapped, Block.defUseWellFormed_append,
    Bool.and_eq_true] at h
  exact ⟨_, h.1.2⟩

/-- **Inserting the checks of a body's loops keeps its free-variable annotations checked**,
    under a typing of no snapshot-prefixed name, when the body mentions no snapshot-prefixed name
    and is def-use well formed over operators including `Bool.Not` and `Int.Lt`. -/
private theorem fvarTypes_of_blockRel {ss ss' : Statements} (hr : BlockRel mp [] ss ss')
    (hav : blockNamesAvoid (insertLoopReservedOf mp) ss) {D df : Expression.Ident → Bool}
    (hn : df ⟨"Bool.Not", ()⟩ = Bool.true) (hl : df ⟨"Int.Lt", ()⟩ = Bool.true)
    (hdu : Block.defUseWellFormed D df ss = Bool.true) {Γ : VarTyping Expression}
    (hΓ : ∀ x ty, Γ x = some ty → insertLoopReservedOf mp x = Bool.false)
    (hw : Block.fvarTypesWellAnnotated Γ ss) : Block.fvarTypesWellAnnotated Γ ss' := by
  rw [block_defUse_congr df ss D (fun x => D x && !insertLoopReservedOf mp x)
    (fun x hx => by simp [hx]) hav] at hdu
  exact hr.fvarTypesWellAnnotated (Res := fun x => insertLoopReservedOf mp x = Bool.true)
    insertLoopReserved_measureIdent (fun _ h => nomatch h)
    (fun x hx => by simp [block_idents_avoid _ hav x hx])
    (fun x hx => by simp_all) hdu
    (fun x ty hx => by simp [hΓ x ty hx]) (fun _ _ => rfl) (fun _ h => nomatch h)
    (checkExprFacts' hn hl) hw

/-- The runtime factory before every procedure of a program of the totalized segment has
    `Bool.Not` and `Int.Lt`. -/
private theorem checkOps_before {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} {p : Program} (hI : Inv moreFns .totalized s p)
    (n : String) :
    ((runtimeFactoryOf s.factory (p.declsBeforeProcedure n))["Bool.Not"]?).isSome = Bool.true ∧
      ((runtimeFactoryOf s.factory (p.declsBeforeProcedure n))["Int.Lt"]?).isSome = Bool.true :=
  ⟨runtimeFactoryOf_isSome.2 (.inl (LoopElim.boolNotInFactory_of_startFactoryKept hI.2.1.1)),
    runtimeFactoryOf_isSome.2 (.inl (intLtInFactory hI.2.1.1))⟩

/-- A procedure of the checked program is either a procedure of the source whose structured
    body the checks rewrite, with its other fields, or a declaration of the source. -/
private theorem proc_of_rel {p p' : Program}
    (hrel : List.Rel₂ (Core.Decl.BodyRel (BlockRel mp [])) p.decls p'.decls)
    {q' : Core.Procedure} {md : MetaData Expression} (hq' : .proc q' md ∈ p'.decls) :
    (∃ q ss ss' o, .proc q md ∈ p.decls ∧ q.body = .structured ss o ∧ BlockRel mp [] ss ss' ∧
      q' = { q with body := .structured ss' o }) ∨ .proc q' md ∈ p.decls := by
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hbq, hr, he⟩ | ⟨-, rfl⟩⟩ :=
    BodyRewrite.bodyRewrite_decl hrel hq'
  · injection he with hq hmd
    subst hq hmd
    exact .inl ⟨q, ss, ss', o, hd, hbq, hr, rfl⟩
  · exact .inr hd

/-- **The phase inserting loop checks keeps the ground instances of the polymorphic procedures
    reading only their parameters and locals** (`GroundInstancesScoped`), on a program of the
    totalized segment with no snapshot-prefixed name: the checks read what the loop reads and the
    snapshots they declare, assign nothing new, add no type variable, and keep the free-variable
    annotations checked. -/
theorem insertLoop_groundInstancesScoped {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p')
    (hI : Inv moreFns .totalized s p) (hX : ProgramNamesUnreserved
      (insertLoopReservedOf (InsertLoopInvAsserts.chosenPrefix p)) p)
    (hp : GroundInstancesScoped p) : GroundInstancesScoped p' := by
  have hrel := insertLoopPhase_rel h hI.1.genWF
  intro q' md' hq' hta tys qi' hi hg body opq hb'
  obtain ⟨q, ss, ss', _, hd, hbq, hr, rfl⟩ | hd := proc_of_rel hrel hq'
  · obtain ⟨S, qi, hqi, hqb, rfl⟩ := instantiateTypes_of_blockRel' hbq hr hi
    cases hb'
    obtain ⟨h1, h2, h3, h4⟩ := hp q md' hd hta tys qi hqi hg _ opq hqb
    have hr' := blockRel_mapStmtsTys S hr
    obtain ⟨hcav, hbav⟩ := hX.1 q md' hd
    have hav := blockNamesAvoid_map (LMonoTy.subst S) ss (hbav ss opq hbq)
    obtain ⟨-, f₂, f₃, f₄⟩ := blockRel_facts hr'
    have fr₁ := (Core.InsertLoopInvAsserts.BlockRel.vars hr').1
    have hiv : ∀ x, InstVars qi (mapStmtsTys (LMonoTy.subst S) ss) x →
        InstVars { qi with body := .structured (mapStmtsTys (LMonoTy.subst S) ss') opq }
          (mapStmtsTys (LMonoTy.subst S) ss') x := fun x hx => hx.imp id (f₂ x)
    refine ⟨⟨fun e he => ⟨fun v hv => ?_, fun a ha => ?_⟩, fun c hc x e md hce =>
      hiv x (h1.2 c (f₄ c hc x e md hce) x e md hce)⟩, fun x hx => ?_,
      fun lc hlc => ⟨fun v hv => hiv _ ((h3 lc hlc).1 v hv), (h3 lc hlc).2⟩, ?_⟩
    · exact (f₃ e he v hv).elim (fun ⟨e₀, h₀, hv₀⟩ => hiv _ ((h1.1 e₀ h₀).1 v hv₀)) .inr
    · rcases readsOfB_sub _ e he with he | ⟨x, rfl⟩
      · exact (blockRel_exprs (P := ExprOk (fun _ => True) (fun _ => False))
          (fun _ => LoopElim.exprOk_not)
          (fun n => LoopElim.exprOk_not (exprOk_lt (exprOk_snap trivial) exprOk_zero))
          (fun n me hme => exprOk_lt hme (exprOk_snap trivial)) hr'
          (fun e' he' => ⟨fun _ _ => trivial, (h1.1 e' (blockExprs_sub _ e' he')).2⟩) e he).2 a ha
      · simp [HasFvar.mkFvar, Lambda.annotTyVars] at ha
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨e, he, hxe⟩ := getVarsB_sub _ x hx
        change x ∈ LExpr.LExpr.getVars e at hxe
        rw [getVars_eq_freeVars_idents] at hxe
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hxe
        exact (f₃ e he q₀ hq₀).elim (fun ⟨e₀, h₀, hv₀⟩ => hiv _ ((h1.1 e₀ h₀).1 q₀ hv₀)) .inr
      · exact hiv x (h2 x (List.mem_append_right _ (fr₁ x hx)))
    · obtain ⟨D, hD⟩ := hI.1.bodiesDefUse q md' hd tys qi _ opq hqi hqb
      obtain ⟨D', hD'⟩ := defUse_of_contractWrapped hD
      exact fvarTypes_of_blockRel hr' hav (checkOps_before hI _).1 (checkOps_before hI _).2 hD'
        (fun x ty hx => (contractNamesAvoid_instantiateTypes hqi hcav).1 x
          (mem_contractEntryNames hx)) h4
  · exact hp q' md' hd hta tys qi' hi hg body opq hb'

/-! ## The loops of the checked bodies -/

/-- No loop of a list is left to check, and no loop body redeclares what its loop reads. -/
private def LoopFacts (ss : Statements) : Prop :=
  Block.loopReadsKept ss ∧ Block.loopHasNoInvariants ss = Bool.true ∧
    Block.noMeasureLoops ss = Bool.true

/-- A concatenation has no loop left to check and no loop body redeclaring what its loop reads
    (`LoopFacts`) exactly when both parts have these facts. -/
private theorem loopFacts_append : ∀ {a b : Statements},
    LoopFacts (a ++ b) ↔ LoopFacts a ∧ LoopFacts b
  | [], _ => by simp [LoopFacts, Block.loopReadsKept, Block.loopHasNoInvariants,
      Block.noMeasureLoops]
  | s :: a, b => by
    have ih := loopFacts_append (a := a) (b := b)
    simp only [LoopFacts, List.cons_append, Block.loopReadsKept, Block.loopHasNoInvariants,
      Block.noMeasureLoops, Bool.and_eq_true] at ih ⊢
    grind

/-- A list of commands has `LoopFacts`: it has no loop, so no loop is left to check and no loop
    body redeclares what its loop reads. -/
private theorem loopFacts_cmds : ∀ {l : Statements}, (∀ s ∈ l, ∃ c, s = .cmd c) → LoopFacts l
  | [], _ => by simp [LoopFacts, Block.loopReadsKept, Block.loopHasNoInvariants,
      Block.noMeasureLoops]
  | s :: l, h => by
    obtain ⟨c, rfl⟩ := h s List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := loopFacts_cmds (l := l) fun s hs => h s (List.mem_cons_of_mem _ hs)
    exact ⟨⟨trivial, h1⟩, by simp [Block.loopHasNoInvariants, Stmt.loopHasNoInvariants, h2],
      by simp [Block.noMeasureLoops, Stmt.noMeasureLoops, h3]⟩

/-- A passive list has `LoopFacts`: it is a list of commands, so it has no loop left to check and
    no loop body redeclaring what its loop reads. -/
private theorem loopFacts_passive {R : Expression.Expr → Prop} {l : Statements}
    (h : PassiveOver R l) : LoopFacts l := loopFacts_cmds h.cmds

/-- The checks of a measure before an iteration have `LoopFacts`: they contain no loop left to
    check and no loop body redeclaring what its loop reads. -/
private theorem loopFacts_measurePre (n : String) (m : Option Expression.Expr)
    (md : MetaData Expression) : LoopFacts (measurePre mp (C := Command) n m md) := by
  cases m with
  | none => exact loopFacts_cmds nofun
  | some _ =>
    refine loopFacts_cmds fun s hs => ?_
    simp only [measurePre, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact ⟨_, rfl⟩

mutual
/-- **The checked form of a statement leaves no loop to check**, and no loop of it reads a
    variable its body redeclares, as no loop of it has a measure or invariants. -/
private theorem stmtRel_loopFacts {E : List Expression.Ident} :
    ∀ {s : Statement} {ss : Statements}, StmtRel mp E s ss → LoopFacts ss
  | _, _, .cmd => loopFacts_cmds fun s hs => ⟨_, List.mem_singleton.1 hs⟩
  | _, _, .exit => ⟨⟨trivial, trivial⟩, by simp [Block.loopHasNoInvariants,
      Stmt.loopHasNoInvariants], by simp [Block.noMeasureLoops, Stmt.noMeasureLoops]⟩
  | _, _, .block hb => by
    obtain ⟨h1, h2, h3⟩ := blockRel_loopFacts hb
    exact ⟨⟨h1, trivial⟩, by simp [Block.loopHasNoInvariants, Stmt.loopHasNoInvariants, h2],
      by simp [Block.noMeasureLoops, Stmt.noMeasureLoops, h3]⟩
  | _, _, .ite ht he => by
    obtain ⟨h1, h2, h3⟩ := blockRel_loopFacts ht
    obtain ⟨h4, h5, h6⟩ := blockRel_loopFacts he
    exact ⟨⟨⟨h1, h4⟩, trivial⟩,
      by simp [Block.loopHasNoInvariants, Stmt.loopHasNoInvariants, h2, h5],
      by simp [Block.noMeasureLoops, Stmt.noMeasureLoops, h3, h6]⟩
  | _, _, .loopBare hb => by
    obtain ⟨h1, h2, h3⟩ := blockRel_loopFacts hb
    exact ⟨⟨⟨fun _ h => (nomatch h), h1⟩, trivial⟩,
      by simp [Block.loopHasNoInvariants, Stmt.loopHasNoInvariants, h2],
      by simp [Block.noMeasureLoops, Stmt.noMeasureLoops, h3]⟩
  | _, _, .loop (g := g) (m := m) (inv := inv) (body' := body') (md := md) n _ hb => by
    obtain ⟨h1, h2, h3⟩ : LoopFacts (loopBody mp (C := Command) n m inv body' md) := by
      unfold loopBody
      exact loopFacts_append.2 ⟨loopFacts_append.2 ⟨loopFacts_append.2 ⟨loopFacts_append.2
        ⟨loopFacts_passive (midAssumes_passive n inv md), loopFacts_measurePre n m md⟩,
        blockRel_loopFacts hb⟩, loopFacts_passive (maintainAsserts_passive n inv md)⟩,
        loopFacts_passive (measurePost_passive n m md)⟩
    unfold Stmt.invChecked
    refine loopFacts_append.2 ⟨loopFacts_append.2 ⟨loopFacts_append.2
      ⟨loopFacts_passive (entryAsserts_passive n inv md),
        loopFacts_passive (entryAssumes_passive n inv md)⟩, ⟨⟨⟨fun _ h => (nomatch h), h1⟩,
          trivial⟩, by simp [Block.loopHasNoInvariants, Stmt.loopHasNoInvariants, h2],
          by simp [Block.noMeasureLoops, Stmt.noMeasureLoops, h3]⟩⟩,
      loopFacts_passive (exitAssumes_passive n g inv md)⟩

/-- **The checked form of a list leaves no loop to check**, as `stmtRel_loopFacts`. -/
private theorem blockRel_loopFacts {E : List Expression.Ident} :
    ∀ {ss ss' : Statements}, BlockRel mp E ss ss' → LoopFacts ss'
  | _, _, .nil => loopFacts_cmds nofun
  | _, _, .cons hs hr => loopFacts_append.2 ⟨stmtRel_loopFacts hs, blockRel_loopFacts hr⟩
end

mutual
/-- **Inserting the checks of a statement's loops keeps its conditions Boolean**, when its
    measures are integer expressions. -/
private theorem stmtRel_condsTyped {E : List Expression.Ident} :
    ∀ {s : Statement} {ss : Statements}, StmtRel mp E s ss →
      (∀ me ∈ Stmt.measures s, Expression.Typed me HasInt.intTy) →
      Stmt.condsTyped Expression.Typed s → Block.condsTyped Expression.Typed ss
  | _, _, .cmd, _, h => ⟨h, trivial⟩
  | _, _, .exit, _, _ => ⟨trivial, trivial⟩
  | _, _, .block hb, hm, h => ⟨blockRel_condsTyped hb hm h, trivial⟩
  | _, _, .ite ht he, hm, h =>
    ⟨⟨blockRel_condsTyped ht (fun me h' => hm me (List.mem_append_left _ h')) h.1,
      blockRel_condsTyped he (fun me h' => hm me (List.mem_append_right _ h')) h.2⟩, trivial⟩
  | _, _, .loopBare hb, hm, h =>
    ⟨⟨h.1, h.2.1, blockRel_condsTyped hb hm h.2.2⟩, trivial⟩
  | _, _, .loop (g := g) (m := m) (inv := inv) (body' := body') (md := md) n _ hb, hm, h => by
    have hmm : ∀ me ∈ m.toList, Expression.Typed me HasInt.intTy :=
      fun me h' => hm me (List.mem_append_left _ h')
    obtain ⟨hA, hB, hM, hX⟩ := boolChecks_inv n inv md h.2.1
    have hE := boolChecks_exit n g inv md h.2.1 fun e he => by subst he; exact h.1
    have hc : ∀ {l : Statements}, BoolChecks l → Block.condsTyped Expression.Typed l :=
      fun hl => (tyL_passive (Γ := fun _ => none) hl).1.2.1
    have hbody := blockRel_condsTyped hb (fun me h' => hm me (List.mem_append_right _ h')) h.2.2
    have hL : Block.condsTyped Expression.Typed (loopBody mp (C := Command) n m inv body' md) := by
      unfold loopBody
      refine (Imperative.Block.condsTyped_append _ _).2 ⟨(Imperative.Block.condsTyped_append _ _).2
        ⟨(Imperative.Block.condsTyped_append _ _).2 ⟨(Imperative.Block.condsTyped_append _ _).2
          ⟨hc hM, (tyL_measurePre (fun _ => none) n m md hmm).1.2.1⟩, hbody⟩, hc hX⟩,
        (tyL_measurePost (fun _ => none) n m md hmm).2.1⟩
    unfold Stmt.invChecked
    exact (Imperative.Block.condsTyped_append _ _).2 ⟨(Imperative.Block.condsTyped_append _ _).2
      ⟨(Imperative.Block.condsTyped_append _ _).2 ⟨hc hA, hc hB⟩,
        ⟨⟨h.1, fun _ h => (nomatch h), hL⟩, trivial⟩⟩, hc hE⟩

/-- **Inserting the checks of a list's loops keeps its conditions Boolean**, when its measures
    are integer expressions. -/
private theorem blockRel_condsTyped {E : List Expression.Ident} :
    ∀ {ss ss' : Statements}, BlockRel mp E ss ss' →
      (∀ me ∈ Block.measures ss, Expression.Typed me HasInt.intTy) →
      Block.condsTyped Expression.Typed ss → Block.condsTyped Expression.Typed ss'
  | _, _, .nil, _, _ => trivial
  | _, _, .cons hs hr, hm, h =>
    (Imperative.Block.condsTyped_append _ _).2
      ⟨stmtRel_condsTyped hs (fun me h' => hm me (List.mem_append_left _ h')) h.1,
        blockRel_condsTyped hr (fun me h' => hm me (List.mem_append_right _ h')) h.2⟩
end

/-- A list of parameter types looks a name up as `Tys.get?` does. -/
private theorem lookup_eq_get? (l : List (Expression.Ident × Expression.Ty))
    (x : Expression.Ident) : l.lookup x = Imperative.WP.Tys.get? l x := by
  induction l <;> grind [List.lookup, Imperative.WP.Tys.get?]

/-- **The phase inserting loop checks keeps the loop conditions of every ground instance typed
    for Simplify** (`LoopCondsTypedAtInstances`), on a program of the totalized segment with no
    snapshot-prefixed name: Simplify's factory reads no procedure body, the checks are Boolean
    and annotate `Bool.Not` and `Int.Lt` as Simplify's factory declares them, and no measure is
    left. -/
theorem insertLoop_loopCondsTyped {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p')
    (hI : Inv moreFns .totalized s p) (hX : ProgramNamesUnreserved
      (insertLoopReservedOf (InsertLoopInvAsserts.chosenPrefix p)) p)
    (hp : LoopCondsTypedAtInstances s p) : LoopCondsTypedAtInstances s' p' := by
  have hrel := insertLoopPhase_rel h hI.1.genWF
  have hpf : Simplify.programFactory p' = Simplify.programFactory p :=
    (programFactory_eraseBody (p' := { p with decls := p.decls.map LoopElim.eraseBody })
      (BodyRewrite.bodyRewrite_eraseBody hrel)).symm.trans (programFactory_eraseBody rfl)
  intro t ht F t₁ hrun q' md' hq' tys qi' hi hg ss₁ opq hb'
  rw [hpf] at hrun
  have ht' := ht.trans (insertLoopPhase_factory h)
  obtain ⟨hn, hl⟩ := programFactory_checkOps hI ht' hrun
  obtain ⟨q, ss, ss', _, hd, hbq, hr, rfl⟩ | hd := proc_of_rel hrel hq'
  · obtain ⟨S, qi, hqi, hqb, rfl⟩ := instantiateTypes_of_blockRel' hbq hr hi
    cases hb'
    obtain ⟨c1, c2, c3, c4⟩ := hp t ht' F t₁ hrun q md' hd tys qi hqi hg _ opq hqb
    have hr' := blockRel_mapStmtsTys S hr
    obtain ⟨hcav, hbav⟩ := hX.1 q md' hd
    have hav := blockNamesAvoid_map (LMonoTy.subst S) ss (hbav ss opq hbq)
    obtain ⟨D, hD⟩ := hI.1.bodiesDefUse q md' hd tys qi _ opq hqi hqb
    obtain ⟨D', hD'⟩ := defUse_of_contractWrapped hD
    have hnotO : ∀ g, OpsConsistent F g → OpsConsistent F (HasBoolOps.not (P := Expression) g) := by
      intro g hg
      rcases LoopElim.not_cases g with ⟨m, b, rfl, he⟩ | he <;> rw [he]
      · exact OpsConsistent.const rfl
      · exact OpsConsistent.app (LoopElim.boolNot_opExpr_eq ▸ hn) hg
    have hltO : ∀ a b, OpsConsistent F a → OpsConsistent F b →
        OpsConsistent F (HasIntOps.lt (P := Expression) a b) :=
      fun _ _ ha hb => OpsConsistent.app (OpsConsistent.app hl ha) hb
    refine ⟨blockRel_condsTyped hr' c4 c1, fvarTypes_of_blockRel hr' hav
      (checkOps_before hI _).1 (checkOps_before hI _).2 hD' (fun x ty hx =>
        (contractNamesAvoid_instantiateTypes hqi hcav).1 x
          (mem_contractEntryNames ((lookup_eq_get? _ x).symm.trans hx))) c2,
      fun e he => ?_, fun me hme => ?_⟩
    · exact blockRel_exprs (P := OpsConsistent F) hnotO
        (fun n => hnotO _ (hltO _ _ OpsConsistent.read (OpsConsistent.const rfl)))
        (fun n me hme => hltO _ _ hme OpsConsistent.read) hr'
        c3 e he
    · simp [hr'.labels_measures.2] at hme
  · exact hp t ht' F t₁ hrun q' md' hd tys qi' hi hg ss₁ opq hb'

/-! ## Constants, and the facts of type checking of the output -/

/-- **The phase inserting loop checks keeps every constant free of datatype values**
    (`ProgramConstsNoData`): it keeps the contracts and the declarations other than procedures,
    and the checks add only negations, integer comparisons, integer variables and `0`. -/
theorem insertLoop_constsNoData {p p' : Program}
    (hrel : List.Rel₂ (Core.Decl.BodyRel (BlockRel mp [])) p.decls p'.decls)
    (hp : ProgramConstsNoData p) : ProgramConstsNoData p' := by
  let ND : Expression.Expr → Prop := fun e => ∀ c ∈ LExpr.getConsts e, c.hasData = Bool.false
  have hlt : ∀ a b, ND a → ND b → ND (HasIntOps.lt (P := Expression) a b) := by
    intro a b ha hb c hc
    simp only [HasIntOps.lt, intLt_opExpr_eq, LExpr.getConsts, List.mem_append,
      List.not_mem_nil, false_or] at hc
    exact hc.elim (ha c) (hb c)
  have hfv : ∀ x, ND (HasFvar.mkTypedFvar (P := Expression) x HasInt.intTy) := fun _ _ hc => by
    simp [HasFvar.mkTypedFvar] at hc
  have hz : ND (HasInt.zero (P := Expression)) := fun _ hc => by
    simp only [HasInt.zero, LExpr.intConst, LExpr.getConsts, List.mem_singleton] at hc
    rw [hc]
    rfl
  refine ⟨fun d' hd' e he => ?_, fun q' md' ss₁ o₁ hq' hb₁ e he => ?_⟩
  · obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, -, rfl⟩ | ⟨-, rfl⟩⟩ :=
      BodyRewrite.bodyRewrite_decl hrel hd'
    · exact hp.1 _ hd e (by simpa [Decl.ownExprs, hb] using he)
    · exact hp.1 d' hd e he
  · obtain ⟨q, ss, ss', _, hd, hb, hr, rfl⟩ | hd := proc_of_rel hrel hq'
    · cases hb₁
      have h2 := hp.2 q md' ss o₁ hd hb
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · refine blockRel_exprs (P := ND) (fun g hg => LoopElim.getConsts_not hg)
          (fun n => LoopElim.getConsts_not (hlt _ _ (hfv _) hz))
          (fun n me hme => hlt _ _ hme (hfv _)) hr (fun e' he' => h2 e' ?_) e he
        exact List.mem_append_left _ (List.mem_append_left _ he')
      · exact h2 e (List.mem_append_left _ (List.mem_append_right _ he))
      · exact h2 e (List.mem_append_right _ he)
    · exact hp.2 q' md' ss₁ o₁ hd hb₁ e he

/-- **A run of the phase inserting loop checks from a totalized program without
    snapshot-prefixed names keeps the facts of type checking its segment carries**
    (`CheckedToTotalized`): the facts reading only declarations, headers and contracts are kept
    as the phase rewrites bodies only and keeps the factory; the facts reading bodies are kept by
    the checks. -/
theorem insertLoopCheckedKept_of_unreserved {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program} (hI : Inv moreFns .totalized s p)
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p')
    (hXp : ProgramNamesUnreserved
      (insertLoopReservedOf (InsertLoopInvAsserts.chosenPrefix p)) p) :
    CheckedToTotalized s' p' := by
  have hrel := insertLoopPhase_rel h hI.1.genWF
  have hF := insertLoopPhase_factory h
  have he := BodyRewrite.bodyRewrite_eraseBody hrel
  have hct := hI.2.2.2.2.2.2.2.2.2.1
  have hsk := hI.2.1.1
  refine ⟨⟨⟨⟨contractOpsBefore_of_eraseBody he hF hct.contractOpsBefore,
      contractOpsAnnotated_of_eraseBody he hF hct.contractOpsAnnotated,
      insertLoop_constsNoData hrel hct.constsNoData,
      fun n g hg => hct.stateKeepsCtors n g (hF ▸ hg),
      LoopElim.funcMeasureOpsDeclared_of_eraseBody he hF hct.measureOpsDeclared⟩,
      progSigsClosed_of_eraseBody he hct.sigsClosed,
      funcsNotSelfNamed_of_eraseBody he hct.funcsNotSelfNamed,
      progInstancesStable_of_eraseBody he hct.instancesStable,
      insertLoop_opsInstantiable hrel hF (LoopElim.boolNot_of_startFactoryKept hsk)
        (intLt_of_startFactoryKept hsk) hI.1.funcNamesNotInState hct.opsInstantiable,
      dtFnsApart_of_eraseBody he hF hct.dtFnsApart⟩,
      precondsTypeCheck_of_eraseBody he hct.precondsTypeCheck,
      insertLoop_groundInstancesScoped h hI hXp hct.groundInstancesScoped,
      typeNamesNotOpaque_of_eraseBody he hct.typeNamesNotOpaque⟩,
    procNamesUnique_of_eraseBody he hct.procNamesUnique, ?measures, ?intKnown, ?reads,
    insertLoop_loopCondsTyped h hI hXp hct.loopCondsTyped⟩
  case measures =>
    intro q' md' hq' tys qi' hi hg body opq hb' me hme
    obtain ⟨q, ss, ss', _, hd, hbq, hr, rfl⟩ | hd := proc_of_rel hrel hq'
    · obtain ⟨S, qi, -, -, rfl⟩ := instantiateTypes_of_blockRel' hbq hr hi
      cases hb'
      simp [(blockRel_mapStmtsTys S hr).labels_measures.2] at hme
    · exact hct.measuresTyped q' md' hd tys qi' hi hg body opq hb' me hme
  case intKnown =>
    intro q' md' hq' hta ss₁ o₁ hb'
    obtain ⟨q, ss, ss', _, hd, hbq, hr, rfl⟩ | hd := proc_of_rel hrel hq'
    · cases hb'
      obtain ⟨P, C, ts, ts', hw, hts, hK, htw, hlc⟩ :=
        hct.polyBodiesIntKnown q md' hd hta ss o₁ hbq
      obtain ⟨hcav, hbav⟩ := hXp.1 q md' hd
      have hN : NoRes (InsertLoopInvAsserts.chosenPrefix p) ts := fun x hx =>
        Option.eq_none_iff_forall_ne_some.2 fun _ hf => by
          simpa [hx] using hcav.1 x (mem_contractEntryNames ((hts x).symm.trans hf))
      obtain ⟨ts₂', hw', -, -⟩ := blockRel_wellTypedSpec hw hr (hbav ss o₁ hbq) ⟨hK, hlc⟩ hN
        ⟨fun _ _ => rfl, fun x hx _ => hN x hx⟩
      exact ⟨P, univCtx C, ts, ts₂', hw', hts, hK, univCtx_names htw⟩
    · exact hct.polyBodiesIntKnown q' md' hd hta ss₁ o₁ hb'
  case reads =>
    intro q' md' hq' tys qi' hi ss₁ opq hb'
    obtain ⟨q, ss, ss', _, hd, hbq, hr, rfl⟩ | hd := proc_of_rel hrel hq'
    · obtain ⟨S, qi, -, -, rfl⟩ := instantiateTypes_of_blockRel' hbq hr hi
      cases hb'
      exact (blockRel_loopFacts (blockRel_mapStmtsTys S hr)).1
    · exact hct.loopReadsKept q' md' hd tys qi' hi ss₁ opq hb'

/-- **`InsertLoopLoopReadsKept` holds**: it is the fact of type checking
    `CheckedToTotalized.loopReadsKept` that the invariant of `.totalized` carries. -/
theorem insertLoopLoopReadsKept_holds : InsertLoopLoopReadsKept :=
  fun _ _ _ hI => hI.2.2.2.2.2.2.2.2.2.1.loopReadsKept
end Core.Specification.Analysis.WPPipeline.InsertLoopPhase
end -- public section
