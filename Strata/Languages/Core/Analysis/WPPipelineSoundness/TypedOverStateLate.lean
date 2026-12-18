/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypedOverStatePhases
public import Strata.Transform.ContextualRewriteCorrect
public import Strata.Transform.NondetElimCoreCorrect
import Strata.Languages.Core.Analysis.WPPipelineSoundness.Assembly
import all Strata.Transform.ContextualRewrite
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.Statement
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Program
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.TypeFactory
import all Strata.Transform.NondetElim
import Strata.Transform.NondetElimProps
import Strata.Transform.CoreTransformProps
import all Strata.Transform.BetaReduce
import Strata.Transform.BetaReduceProps
import Strata.Transform.BetaReduceTyping
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.LExprTypedBeta
import Strata.DL.Lambda.LExprCtorsInProps
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.ProgramFactProps
import Strata.Languages.Core.FactoryProps
import Strata.DL.Util.StringGenProps
import Strata.Languages.Core.NameSetsProps
import Strata.Util.StringProps
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeTyping
import Strata.Languages.Core.Analysis.WPPipelineSoundness.EraseAscriptionsTyping

/-! # Late phases that keep programs well typed over the state

`contextualRewrite` replaces the goals of some `assert`s by `true` and leaves the state's
factory as it is: `contextualRewrite_typedOverState`. `betaReduce` contracts the redexes of every
expression and leaves the state as it is; contracting a redex keeps an expression typed and adds
no free variable, annotation or operator, so the program stays typed:
`betaReduce_typedOverState`. Both run from `passive` on, where the program is typed with each
procedure closed over the variables it reads without declaring them (`closeProcs`); they keep
the procedures' headers, so the output closed over the same variables stays typed.
`nondetElim` leaves the state's factory as it is and, before each nondeterministic `ite` or
loop, declares a fresh `bool` guard that it reads as the condition; the
guard names start with a prefix that no internal name of the program starts with
(`NondetElim.chosenPrefix`), so each guard is declared fresh and the program stays typed:
`nondetElim_typedOverState`.

Key theorems: `contextualRewrite_typedOverState`, `betaReduce_typedOverState`,
`nondetElim_typedOverState`.

The typing of beta reduction itself (`Core.BetaReduce.programWellTyped_betaReduce` and its
helpers) is in this file, not in `Strata/Transform/BetaReduceTyping.lean`, because it is proved
with `programWellTyped_exprMapCalls` of `EraseAscriptionsTyping.lean`, a file of the pipeline's
soundness proofs that the transforms under `Strata/Transform` do not import. -/


public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda TypeSpec ContextualRewrite

/-- `true` is a well-typed boolean in every context and scopes. -/
private theorem exprWellTyped_true (C : LContext CoreLParams) (ts : TypeScopes)
    (m : ExpressionMetadata) : ExprWellTyped C ts (LExpr.true m) .bool := by
  refine ⟨.const rfl,
    ⟨by simp [LExpr.true, LExpr.boolConst], by simp [LExpr.true, LExpr.boolConst]⟩,
    ⟨by simp [LExpr.true, LExpr.boolConst], by simp [LExpr.true, LExpr.boolConst],
      by simp [LExpr.true, LExpr.boolConst], ?_⟩⟩
  simp [LExpr.CtorsIn, LConst.ctorsIn, LExpr.true, LExpr.boolConst]

mutual
/-- Replacing goals by `true` keeps a statement well typed, with the same scopes after it. -/
private theorem StmtGoalsReplaced.wellTyped {P : Program} {C : LContext CoreLParams} :
    ∀ {s s' : Statement}, StmtGoalsReplaced s s' → ∀ {ts L ts'},
      StatementWellTyped P C ts L s ts' → StatementWellTyped P C ts L s' ts'
  | _, _, .cmd .same, _, _, _, ht => ht
  | _, _, .cmd .assert, _, _, _, .cmd _ _ _ _ _ (.cmd _ _ _ (.assert _ _ _ _ _ _ hE)) =>
    .cmd _ _ _ _ _ (.cmd _ _ _ (.assert _ _ _ _ _ (exprWellTyped_true ..) hE))
  | _, _, .cmd .check, _, _, _, .cmd _ _ _ _ _ (.cmd _ _ _ (.check _ _ _ _ _ _ hE)) =>
    .cmd _ _ _ _ _ (.cmd _ _ _ (.check _ _ _ _ _ (exprWellTyped_true ..) hE))
  | _, _, .block h, _, _, _, .block _ _ _ _ _ _ _ _ hl hb hE =>
    .block _ _ _ _ _ _ _ _ hl (StmtsGoalsReplaced.wellTyped h hb) hE
  | _, _, .ite h1 h2, _, _, _, .ite_det _ _ _ _ _ _ _ _ _ _ hc ht he hE =>
    .ite_det _ _ _ _ _ _ _ _ _ _ hc (StmtsGoalsReplaced.wellTyped h1 ht)
      (StmtsGoalsReplaced.wellTyped h2 he) hE
  | _, _, .ite h1 h2, _, _, _, .ite_nondet _ _ _ _ _ _ _ _ _ ht he hE =>
    .ite_nondet _ _ _ _ _ _ _ _ _ (StmtsGoalsReplaced.wellTyped h1 ht)
      (StmtsGoalsReplaced.wellTyped h2 he) hE
  | _, _, .loop h, _, _, _, .loop _ _ _ _ _ _ _ _ _ _ hg hm hi hb hE =>
    .loop _ _ _ _ _ _ _ _ _ _ hg hm hi (StmtsGoalsReplaced.wellTyped h hb) hE
  | _, _, .exit, _, _, _, ht => ht

/-- Replacing goals by `true` keeps a statement list well typed, with the same scopes after
    it. -/
private theorem StmtsGoalsReplaced.wellTyped {P : Program} {C : LContext CoreLParams} :
    ∀ {ss ss' : Statements}, StmtsGoalsReplaced ss ss' → ∀ {ts L ts'},
      StatementsWellTyped P C ts L ss ts' → StatementsWellTyped P C ts L ss' ts'
  | _, _, .nil, _, _, _, ht => ht
  | _, _, .cons h1 h2, _, _, _, .cons _ _ _ _ _ _ _ hs ht =>
    .cons _ _ _ _ _ _ _ (StmtGoalsReplaced.wellTyped h1 hs) (StmtsGoalsReplaced.wellTyped h2 ht)
end

mutual
/-- Replacing goals by `true` keeps the variables a statement modifies and declares, and
    collects no type variable of an annotation that the statement does not. -/
private theorem StmtGoalsReplaced.vars : ∀ {s s' : Statement}, StmtGoalsReplaced s s' →
    Imperative.Stmt.modifiedVars s' = Imperative.Stmt.modifiedVars s ∧
      (∀ b, Imperative.Stmt.definedVars s' b = Imperative.Stmt.definedVars s b) ∧
      ∀ v ∈ stmtCollect annotTyVars LMonoTy.freeVars s',
        v ∈ stmtCollect annotTyVars LMonoTy.freeVars s
  | _, _, .cmd .same => ⟨rfl, fun _ => rfl, fun _ h => h⟩
  | _, _, .cmd .assert | _, _, .cmd .check => ⟨rfl, fun _ => rfl, by
      simp [stmtCollect_cmd, cmdCollect, Statement.cmdExprs, Imperative.Cmd.readExprs,
        Imperative.CmdExt.initTypes, Imperative.Cmd.initTypes, Statement.cmdTyArgs, annotTyVars,
        LExpr.true, LExpr.boolConst]⟩
  | _, _, .block h => by
    obtain ⟨h1, h2, h3⟩ := StmtsGoalsReplaced.vars h
    exact ⟨by simp [h1], fun b => by simp [h2], by simpa [stmtCollect_block] using h3⟩
  | _, _, .ite h1 h2 => by
    obtain ⟨m1, d1, c1⟩ := StmtsGoalsReplaced.vars h1
    obtain ⟨m2, d2, c2⟩ := StmtsGoalsReplaced.vars h2
    refine ⟨by simp [m1, m2], fun b => by simp [d1, d2], fun v hv => ?_⟩
    simp only [stmtCollect_ite, List.mem_append] at hv ⊢
    exact hv.imp_right (Or.imp (c1 v) (c2 v))
  | _, _, .loop h => by
    obtain ⟨h1, h2, h3⟩ := StmtsGoalsReplaced.vars h
    refine ⟨by simp [h1], fun b => by simp [h2], fun v hv => ?_⟩
    simp only [stmtCollect_loop, List.mem_append] at hv ⊢
    exact hv.imp_right (h3 v)
  | _, _, .exit => ⟨rfl, fun _ => rfl, fun _ h => h⟩

/-- Replacing goals by `true` keeps the variables a statement list modifies and declares, and
    collects no type variable of an annotation that the list does not. -/
private theorem StmtsGoalsReplaced.vars : ∀ {ss ss' : Statements}, StmtsGoalsReplaced ss ss' →
    Imperative.Block.modifiedVars ss' = Imperative.Block.modifiedVars ss ∧
      (∀ b, Imperative.Block.definedVars ss' b = Imperative.Block.definedVars ss b) ∧
      ∀ v ∈ stmtsCollect annotTyVars LMonoTy.freeVars ss',
        v ∈ stmtsCollect annotTyVars LMonoTy.freeVars ss
  | _, _, .nil => ⟨rfl, fun _ => rfl, fun _ h => h⟩
  | _, _, .cons h1 h2 => by
    obtain ⟨m1, d1, c1⟩ := StmtGoalsReplaced.vars h1
    obtain ⟨m2, d2, c2⟩ := StmtsGoalsReplaced.vars h2
    refine ⟨by simp [m1, m2], fun b => by simp [d1, d2], fun v hv => ?_⟩
    simp only [stmtsCollect_cons, List.mem_append] at hv ⊢
    exact hv.imp (c1 v) (c2 v)
end

/-- A run of `contextualRewritePhase` leaves the state's factory as it is. -/
private theorem contextualRewrite_factory {s s' : Transform.CoreTransformState} {p p' : Program}
    (hr : Core.contextualRewritePhase.Runs s p s' p') : s'.factory = s.factory := by
  obtain ⟨b, h⟩ := hr
  change (runContextualRewrite p).run s = _ at h
  obtain ⟨G, hG⟩ := programFactory_run_eq (withoutCopyMarks p)
  simp only [runContextualRewrite, Env.ofProgram, ExceptT.run_bind] at h
  simp only [bind, StateT.bind, hG] at h
  rcases hF : G s.factory with _ | F <;> simp only [hF] at h
  · cases h
  have hs : _ = s' := congrArg Prod.snd h
  rw [← hs]
  rfl

/-- **`contextualRewrite` keeps the program, closed over the variables its procedures read
    without declaring them, well typed over the state** from `Inv .passive`, which carries that
    the program has no lemma and no control-flow graph body: the phase then only replaces the
    goals of some `assert`s of structured bodies by `true`, a well-typed boolean, and leaves the
    state's factory as it is, so the output closed over the same variables (`closeProcs`) is well
    typed. -/
theorem contextualRewrite_typedOverState {s s' : Transform.CoreTransformState} {p p' : Program}
    (hi : Inv Lambda.FactoryG.default .passive s p)
    (hr : Core.contextualRewritePhase.Runs s p s' p') :
    ∃ vs, TypedOverState s' (closeProcs vs p') := by
  obtain ⟨vs, ⟨C, hK, hO, hD, hW⟩, hF⟩ := hi.closedTyped
  obtain ⟨-, -, -, hcfg, -, -, -, ⟨hnl, -⟩, -⟩ := hi
  have hc : ∀ q md, Decl.proc q md ∈ p.decls → ∀ g o, q.body ≠ .cfg g o := fun q md hq g o hb => by
    have h := List.all_eq_true.1 hcfg _ hq
    simp [Decl.isStructuredOrNonProc, hb, Imperative.Body.isCfg, Except.isOk, Except.toBool] at h
  rw [← contextualRewrite_factory hr] at hW hF
  obtain ⟨b, h⟩ := hr
  refine ⟨vs, ⟨C, hK, hO, hD,
    hW.of_bodyRel (closeProcs_bodyRel vs (contextualRewritePhase_bodyRel h hnl hc))
    (Q := fun _ => True) (fun _ _ => trivial) ?_⟩, hF⟩
  intro C' proc md ss ss' opq _ hb hR _ hnames hcalls hp
  obtain ⟨hmod, hdef, hcol⟩ := StmtsGoalsReplaced.vars hR
  have hbt := hp.bodyTyped
  have hm := hp.modRights
  rw [hb] at hbt hm
  obtain ⟨_, ts', _, hs⟩ := hbt
  refine hp.of_body (fun v hv => hp.bodyCollect_annotTyVars v (hb ▸ hcol v hv)) ?_ (.structured _ ts' _
    (StmtsGoalsReplaced.wellTyped hR (hs.program_congr_calls hnames (hcalls _))))
  intro v hv
  show v ∈ _ ++ Imperative.Block.definedVars ss' false
  rw [hdef]
  exact hm v (show v ∈ Imperative.Block.modifiedVars ss from hmod ▸ hv)

end Core.Specification.Analysis.WPPipeline

namespace Core.BetaReduce

open Lambda Imperative TypeSpec SeqTotalize

/-- Beta reduction of a statement list maps its expressions by `reduceExpr`. -/
private theorem reduceBlock_eq (ss : List Statement) :
    reduceBlock ss = Statements.mapExprs reduceExpr ss := by
  rw [Statements.mapExprs_eq_block]
  induction ss using Block.mapExpr.induct
    (motive1 := fun s => reduceStmt s = Stmt.mapExpr reduceExpr (Command.mapExpr reduceExpr) s) <;>
    simp_all [reduceStmt, reduceBlock, Stmt.mapExpr, Block.mapExpr]

/-- **Without control-flow graph bodies, beta reduction maps the program's expressions** by
    `reduceExpr` (`Program.mapExprs`). -/
private theorem betaReduceProgram_eq {p : Program}
    (h : ∀ q md, Decl.proc q md ∈ p.decls → ∀ g o, q.body ≠ .cfg g o) :
    betaReduceProgram p = p.mapExprs reduceExpr := by
  simp only [betaReduceProgram, Program.mapExprs]
  congr 1
  refine List.map_congr_left fun d hd => ?_
  cases d with
  | proc q md =>
    rw [Decl.mapExprs, mapAllExprs_eq (h q md hd)]
    cases hb : q.body with
    | cfg g o => exact absurd hb (h q md hd g o)
    | _ => simp [Procedure.mapExprs, hb, reduceBlock_eq]
  | _ => rfl

/-- Beta reduction leaves a free variable as it is. -/
private theorem reduceExpr_fvar (md : ExpressionMetadata) (x : Expression.Ident)
    (ty : Option LMonoTy) : reduceExpr (.read md x ty) = .read md x ty := by
  have h : ∀ n, LExpr.betaReduceRedexesFuel? (T := CoreLParams.mono) LExpr.mergeMetadataForSubst
      false n (.read md x ty : Expression.Expr) = none := fun n => by cases n <;> rfl
  simp only [reduceExpr, LExpr.betaReduceRedexesWith, LExpr.betaReduceRedexesFuel, h,
    Option.getD_none]

/-- **Beta reduction carries typing** from `C` to `C` with functions `F` of the same signatures. -/
private theorem exprMapTyped_reduce (C : LContext CoreLParams) (F : Lambda.Factory CoreLParams)
    (hR : SigCtx (fun _ => True) C F) : ExprMapTyped reduceExpr C { C with functions := F } where
  typed ts e mty h := by
    obtain ⟨hty, hknown, hagree⟩ := h
    refine ⟨LExpr.HasTypeA_betaReduceRedexesWith _ hty,
      ⟨fun t ht => hknown.binder t (LExpr.binderAnnotations_betaReduceRedexesWith_subset _ e ht),
        fun o t ht => hknown.op o t (LExpr.opAnnots_betaReduceRedexesWith_subset _ e ht)⟩,
      ⟨fun x ann hx =>
        hagree.fvarsDeclared x ann (LExpr.freeVars_betaReduceRedexesWith_subset _ e hx),
        fun o ty ho => ?_, fun o ho => ?_, fun c hc => ?_⟩⟩
    · obtain ⟨f, xs, body, hf, hft, hsub⟩ :=
        hagree.opsInstantiate o ty (LExpr.opAnnots_betaReduceRedexesWith_subset _ e ho)
      obtain ⟨g, hg, hgs⟩ := hR.get hf
      simp only [fsig, Prod.mk.injEq] at hgs
      exact ⟨g, xs, body, hg, type_ok_of_sig hgs.2.1 hgs.2.2.1 hgs.2.2.2.1 hft, hsub⟩
    · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1
        (hagree.opsKnown o (LExpr.getOps_betaReduceRedexesWith_subset _ e ho))
      obtain ⟨g, hg, -⟩ := hR.get hf
      exact Option.isSome_iff_exists.2 ⟨g, hg⟩
    · exact LConst.ctorsIn_mono (fun n as s h => (hR.groundConstr n as s) ▸ h) c
        (hagree.ctorsKnown c (LExpr.getConsts_betaReduceRedexesWith_subset _ e hc))
  vars e x hx := LExpr.getVars_betaReduceRedexesWith_subset _ e hx
  annotTyVars e v hv := by
    simp only [annotTyVars, List.mem_flatMap] at hv ⊢
    obtain ⟨t, ht, hv⟩ := hv
    exact ⟨t, exprAnnotTys_betaReduceRedexesWith_subset _ e ht, hv⟩
  knownTypes := rfl
  datatypes := rfl
  fvar := reduceExpr_fvar

/-- **Beta reduction keeps a program well typed** over the same factory, when its procedures
    have no control-flow graph body. -/
theorem programWellTyped_betaReduce {C : LContext CoreLParams} {p : Program}
    (hproc : ∀ q md, Decl.proc q md ∈ p.decls → ∀ g o, q.body ≠ .cfg g o)
    (h : ProgramWellTyped C [] p) : ProgramWellTyped C [] (betaReduceProgram p) := by
  rw [betaReduceProgram_eq hproc]
  exact programWellTyped_exprMapCalls (K := fun _ => True) (fun _ _ _ _ => trivial)
    exprMapTyped_reduce ⟨fun _ => rfl, trivial⟩ hproc h

end Core.BetaReduce

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda TypeSpec

/-- Beta reduction commutes with closing the procedures: it keeps every procedure's header. -/
private theorem betaReduceProgram_closeProcs (vs : CoreIdent → @LMonoTySignature Unit)
    (p : Program) :
    BetaReduce.betaReduceProgram (closeProcs vs p) =
      closeProcs vs (BetaReduce.betaReduceProgram p) := by
  simp only [BetaReduce.betaReduceProgram, closeProcs, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  cases d <;> rfl

/-- **`betaReduce` keeps the program, closed over the variables its procedures read without
    declaring them, well typed over the state**, from a state and program in the invariant of
    `.passive`: the phase leaves the state as it is and reduces the program, whose procedures
    have no control-flow graph body, and reducing commutes with closing the procedures
    (`closeProcs`). -/
theorem betaReduce_typedOverState {s s' : Transform.CoreTransformState} {p p' : Program}
    (hi : Inv Lambda.FactoryG.default .passive s p)
    (hr : Core.betaReducePipelinePhase.Runs s p s' p') :
    ∃ vs, TypedOverState s' (closeProcs vs p') := by
  obtain ⟨vs, ⟨C, hK, hO, hD, hW⟩, hF⟩ := hi.closedTyped
  obtain ⟨-, -, -, hcfg, -, -⟩ := hi
  obtain ⟨b, h⟩ := hr
  have h0 := (Core.betaReducePipelinePhase_ok p s).symm.trans h
  cases h0
  refine ⟨vs, ⟨C, hK, hO, hD, betaReduceProgram_closeProcs vs p ▸
    BetaReduce.programWellTyped_betaReduce (fun q md hq => ?_) hW⟩, hF⟩
  obtain ⟨q0, hq0, rfl⟩ := mem_closeProcs_proc hq
  intro g o hb
  have h := List.all_eq_true.1 hcfg _ hq0
  replace hb : q0.body = .cfg g o := hb
  simp [Decl.isStructuredOrNonProc, hb, Imperative.Body.isCfg, Except.isOk, Except.toBool] at h

section NondetElim

open Imperative

/-- What rewriting a statement or list for nondeterminism elimination gives, from generator
    `σ` to `σ'`, in terms of what the input declares (`d`), modifies (`m`) and collects as
    annotation type variables (`c`). -/
private structure NdOut (σ σ' : StringGenState) (d m : List Expression.Ident) (c : List String)
    (out : Statements) : Prop where
  /-- The generator only advances. -/
  step : σ.GenStep σ'
  /-- The output declares what the input declares and guards `σ` had not drawn. -/
  defOut : σ.WF → ∀ y ∈ Imperative.Block.definedVars out false, y ∈ d ∨ y.name ∉ σ.stringGens
  /-- The output declares what the input declares. -/
  defSrc : ∀ y ∈ d, y ∈ Imperative.Block.definedVars out false
  /-- The output modifies what the input modifies or what the output declares. -/
  modOut : ∀ y ∈ Imperative.Block.modifiedVars out,
    y ∈ m ∨ y ∈ Imperative.Block.definedVars out false
  /-- The output's annotations name the type variables the input's name. -/
  collect : ∀ v ∈ stmtsCollect annotTyVars Lambda.LMonoTy.freeVars out, v ∈ c

/-- Rewriting two lists in turn gives what rewriting each gives, for their concatenation. -/
private theorem NdOut.append {σ σ₁ σ₂ : StringGenState} {d₁ d₂ m₁ m₂ : List Expression.Ident}
    {c₁ c₂ : List String} {o₁ o₂ : Statements} (h₁ : NdOut σ σ₁ d₁ m₁ c₁ o₁)
    (h₂ : NdOut σ₁ σ₂ d₂ m₂ c₂ o₂) :
    NdOut σ σ₂ (d₁ ++ d₂) (m₁ ++ m₂) (c₁ ++ c₂) (o₁ ++ o₂) where
  step := h₁.step.trans h₂.step
  defOut hwf y hy := by
    rw [Imperative.Block.definedVars_append, List.mem_append] at hy
    refine hy.elim (fun h => (h₁.defOut hwf y h).imp (List.mem_append_left _) id) fun h => ?_
    exact (h₂.defOut (h₁.step.wf_mono hwf) y h).imp (List.mem_append_right _)
      fun hn hm => hn (h₁.step.subset hm)
  defSrc y hy := by
    rw [Imperative.Block.definedVars_append, List.mem_append]
    exact (List.mem_append.1 hy).imp (h₁.defSrc y) (h₂.defSrc y)
  modOut y hy := by
    simp only [Imperative.Block.modifiedVars_append, Imperative.Block.definedVars_append,
      List.mem_append] at hy ⊢
    exact hy.elim (fun h => (h₁.modOut y h).imp .inl .inl) fun h => (h₂.modOut y h).imp .inr .inr
  collect v hv := by
    rw [stmtsCollect_append, List.mem_append] at hv
    exact List.mem_append.2 (hv.imp (h₁.collect v) (h₂.collect v))

/-- A list `o'` that declares and modifies what `o` does, and collects what `o` does or `g`,
    gives what `o` gives, collecting `g` too. -/
private theorem NdOut.wrap {σ σ' : StringGenState} {d m : List Expression.Ident}
    {c g : List String} {o o' : Statements} (h : NdOut σ σ' d m c o)
    (hd : Imperative.Block.definedVars o' false = Imperative.Block.definedVars o false)
    (hm : Imperative.Block.modifiedVars o' = Imperative.Block.modifiedVars o)
    (hc : ∀ v ∈ stmtsCollect annotTyVars Lambda.LMonoTy.freeVars o',
      v ∈ g ∨ v ∈ stmtsCollect annotTyVars Lambda.LMonoTy.freeVars o) :
    NdOut σ σ' d m (g ++ c) o' where
  step := h.step
  defOut hwf y hy := h.defOut hwf y (hd ▸ hy)
  defSrc y hy := hd ▸ h.defSrc y hy
  modOut y hy := hd ▸ h.modOut y (hm ▸ hy)
  collect v hv := List.mem_append.2 ((hc v hv).imp id (h.collect v))

/-- A single statement left as it is gives what it declares, modifies and collects. -/
private theorem NdOut.single (σ : StringGenState) (s : Statement) :
    NdOut σ σ (Stmt.definedVars s false) (Stmt.modifiedVars s)
      (stmtCollect annotTyVars Lambda.LMonoTy.freeVars s) [s] where
  step := .refl σ
  defOut _ y hy := .inl (by simpa using hy)
  defSrc y hy := by simpa using hy
  modOut y hy := .inl (by simpa using hy)
  collect v hv := by simpa [stmtsCollect_cons, stmtsCollect] using hv

/-- The guard declaration the rewrite of a nondeterministic construct starts with declares a
    guard the generator had not drawn, and collects nothing. -/
private theorem NdOut.guard (pfx : String) (σ : StringGenState) (md : MetaData Expression) :
    NdOut σ (StringGenState.gen pfx σ).2 [] [] []
      [Stmt.cmd (HasInit.init (HasIdent.ident (P := Expression) (StringGenState.gen pfx σ).1)
        HasBool.boolTy .nondet md)] where
  step := .of_gen pfx σ
  defOut hwf y hy := .inr (by
    simp only [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
      HasInit.init, Cmd.definedVars, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    subst hy
    exact StringGenState.stringGens_gen_not_in pfx σ hwf)
  defSrc _ h := nomatch h
  modOut y hy := by
    simp [HasInit.init, HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars] at hy
  collect v hv := by
    simp [HasInit.init, stmtCollect_cmd, cmdCollect, stmtsCollect, CmdExt.initTypes, Cmd.initTypes,
      Statement.cmdTyArgs, Statement.cmdExprs, HasBool.boolTy, Cmd.readExprs, LTy.toMonoTypeUnsafe,
      LMonoTy.freeVars, LMonoTys.freeVars] at hv

mutual
/-- **What rewriting a statement for nondeterminism elimination gives** (`NdOut`), against what
    the statement declares, modifies and collects. -/
private theorem Stmt.nondetElimM_ndOut (gb : String) : ∀ (s : Statement) (σ : StringGenState),
    NdOut σ (Stmt.nondetElimM gb s σ).2 (Stmt.definedVars s false) (Stmt.modifiedVars s)
      (stmtCollect annotTyVars LMonoTy.freeVars s) (Stmt.nondetElimM gb s σ).1
  | .cmd c, σ => by rw [Stmt.nondetElimM]; exact .single σ _
  | .exit l md, σ => by rw [Stmt.nondetElimM]; exact .single σ _
  | .block l bss md, σ => by
    rw [Stmt.nondetElimM]
    dsimp only
    rcases h : Block.nondetElimM gb bss σ with ⟨bss', σ'⟩
    dsimp only
    have hb := Block.nondetElimM_ndOut gb bss σ
    rw [h] at hb
    refine hb.wrap (g := []) ?_ ?_ fun v hv => .inr ?_
    · simp
    · simp
    · simpa [stmtsCollect, stmtCollect_block] using hv
  | .ite (.det e) tss ess md, σ => by
    rw [Stmt.nondetElimM]
    dsimp only
    rcases h₁ : Block.nondetElimM gb tss σ with ⟨tss', σ₁⟩
    dsimp only
    rcases h₂ : Block.nondetElimM gb ess σ₁ with ⟨ess', σ₂⟩
    dsimp only
    have ht := Block.nondetElimM_ndOut gb tss σ
    have he := Block.nondetElimM_ndOut gb ess σ₁
    rw [h₁] at ht; rw [h₂] at he
    rw [stmtCollect_ite]
    refine (ht.append he).wrap ?_ ?_ fun v hv => ?_
    · simp [Block.definedVars_append]
    · simp [Block.modifiedVars_append]
    · simpa [stmtsCollect, stmtCollect_ite, stmtsCollect_append] using hv
  | .ite .nondet tss ess md, σ => by
    rw [Stmt.nondetElimM]
    dsimp only
    rcases hg : StringGenState.gen (NondetElim.prefixIte gb) σ with ⟨g, σ₀⟩
    dsimp only
    rcases h₁ : Block.nondetElimM gb tss σ₀ with ⟨tss', σ₁⟩
    dsimp only
    rcases h₂ : Block.nondetElimM gb ess σ₁ with ⟨ess', σ₂⟩
    dsimp only
    have hG := NdOut.guard (NondetElim.prefixIte gb) σ md
    have ht := Block.nondetElimM_ndOut gb tss σ₀
    have he := Block.nondetElimM_ndOut gb ess σ₁
    rw [hg] at hG; rw [h₁] at ht; rw [h₂] at he
    rw [stmtCollect_ite]
    refine hG.append ((ht.append he).wrap (g := []) ?_ ?_ fun v hv => ?_)
    · simp [Block.definedVars_append]
    · simp [Block.modifiedVars_append]
    · simpa [stmtsCollect, stmtCollect_ite, stmtsCollect_append, HasFvar.mkTypedFvar, annotTyVars,
        exprAnnotTys, HasBool.boolTy, boolTy_toMonoType, LMonoTy.freeVars,
        LMonoTys.freeVars] using hv
  | .loop (.det e) m inv body md, σ => by
    rw [Stmt.nondetElimM]
    dsimp only
    rcases h : Block.nondetElimM gb body σ with ⟨body', σ'⟩
    dsimp only
    have hb := Block.nondetElimM_ndOut gb body σ
    rw [h] at hb
    rw [stmtCollect_loop]
    refine hb.wrap ?_ ?_ fun v hv => ?_
    · simp
    · simp
    · simpa [stmtsCollect, stmtCollect_loop] using hv
  | .loop .nondet m inv body md, σ => by
    rw [Stmt.nondetElimM]
    dsimp only
    rcases hg : StringGenState.gen (NondetElim.prefixLoop gb) σ with ⟨g, σ₀⟩
    dsimp only
    rcases h : Block.nondetElimM gb body σ₀ with ⟨body', σ₁⟩
    dsimp only
    have hG := NdOut.guard (NondetElim.prefixLoop gb) σ md
    have hb := Block.nondetElimM_ndOut gb body σ₀
    rw [hg] at hG; rw [h] at hb
    have hA := hG.append (hb.wrap (g := Statement.loopExprs (.det (HasFvar.mkTypedFvar
      (HasIdent.ident (P := Expression) g) HasBool.boolTy)) m inv |>.flatMap annotTyVars)
      (o' := [.loop (.det (HasFvar.mkTypedFvar (HasIdent.ident (P := Expression) g)
        HasBool.boolTy)) m inv body' md]) (by simp) (by simp) fun v hv => by
        simpa [stmtsCollect, stmtCollect_loop] using hv)
    refine ⟨hA.step, fun hwf y hy => hA.defOut hwf y ?_, fun y hy => ?_, fun y hy => ?_,
      fun v hv => ?_⟩
    · simpa [Block.definedVars_append, HasHavoc.havoc, HasVarsImp.definedVars,
        CmdExt.definedVars, Cmd.definedVars] using hy
    · simpa [Block.definedVars_append, HasHavoc.havoc, HasVarsImp.definedVars,
        CmdExt.definedVars, Cmd.definedVars] using hA.defSrc y hy
    · simp only [Block.modifiedVars, Stmt.modifiedVars, Block.modifiedVars_append, HasHavoc.havoc,
        List.mem_append] at hy
      rcases hy with hy | (hy | hy | hy) | hy
      · simp [HasInit.init, HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars] at hy
      · refine (hA.modOut y (by simp [hy])).imp (by simpa using ·) fun h => ?_
        simpa [Block.definedVars_append, HasHavoc.havoc, HasVarsImp.definedVars,
          CmdExt.definedVars, Cmd.definedVars] using h
      · simp only [HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars,
          Expression.locVars_eq, List.mem_singleton] at hy
        subst hy
        exact .inr (by simp [HasInit.init, HasVarsImp.definedVars, CmdExt.definedVars,
          Cmd.definedVars])
      · nomatch hy
      · nomatch hy
    · have hc := hA.collect v (by simpa [stmtsCollect, stmtCollect_loop, stmtsCollect_append,
        HasHavoc.havoc, stmtCollect_cmd, cmdCollect, CmdExt.initTypes, Cmd.initTypes,
        Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs] using hv)
      simpa [stmtCollect_loop, Statement.loopExprs, annotTyVars, HasFvar.mkTypedFvar,
        HasBool.boolTy, boolTy_toMonoType, LMonoTy.freeVars, LMonoTys.freeVars] using hc



  termination_by s => sizeOf s
/-- **What rewriting a statement list for nondeterminism elimination gives** (`NdOut`). -/
private theorem Block.nondetElimM_ndOut (gb : String) : ∀ (ss : Statements) (σ : StringGenState),
    NdOut σ (Block.nondetElimM gb ss σ).2 (Block.definedVars ss false) (Block.modifiedVars ss)
      (stmtsCollect annotTyVars LMonoTy.freeVars ss) (Block.nondetElimM gb ss σ).1
  | [], σ => by
    rw [Block.nondetElimM]
    dsimp only
    exact ⟨.refl σ, fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
      fun _ h => by simp [stmtsCollect] at h⟩

  | s :: rest, σ => by
    rw [Block.nondetElimM]
    dsimp only
    rcases h₁ : Stmt.nondetElimM gb s σ with ⟨o₁, σ₁⟩
    dsimp only
    rcases h₂ : Block.nondetElimM gb rest σ₁ with ⟨o₂, σ₂⟩
    dsimp only
    have hs := Stmt.nondetElimM_ndOut gb s σ
    have hr := Block.nondetElimM_ndOut gb rest σ₁
    rw [h₁] at hs; rw [h₂] at hr

    exact hs.append hr
  termination_by ss => sizeOf ss
end

variable {gb : String}

/-- Whether a name starts with one of the guard prefixes of `nondetElim` under the base prefix
    `gb` (`NondetElim.prefixesReserved`). -/
private def GuardName (gb : String) (x : Expression.Ident) : Bool :=
  (NondetElim.prefixesReserved gb).any fun q => q.toList.isPrefixOf x.name.toList

/-- A name that does not start with `gb` starts with no guard prefix under `gb`. -/
private theorem guardName_of_startsWith {y : Expression.Ident}
    (h : y.name.startsWith gb = Bool.false) : GuardName gb y = Bool.false := by
  refine Bool.eq_false_iff.2 fun hg => ?_
  obtain ⟨q, hq, hp⟩ := List.any_eq_true.1 hg
  have hgq : gb.toList <+: q.toList := by
    simp only [NondetElim.prefixesReserved, NondetElim.prefixIte, NondetElim.prefixLoop,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact ⟨_, (String.toList_append ..).symm⟩
  rw [String.startsWith_eq_isPrefixOf, List.isPrefixOf_iff_prefix.2
    (hgq.trans (List.isPrefixOf_iff_prefix.1 hp))] at h
  cases h

/-- The scopes `ts` declare no variable named with a guard prefix of `nondetElim` that the
    generator `σ` has not drawn. -/
private def ScopeFresh (gb : String) (σ : StringGenState) (ts : TypeScopes) : Prop :=
  ∀ y t, ts.find? y = some t → GuardName gb y = Bool.false ∨ y.name ∈ σ.stringGens

/-- A guard the generator draws at a prefix of `nondetElim` is a guard name (`GuardName`). -/
private theorem guardName_gen {pfx : String} (hp : pfx ∈ NondetElim.prefixesReserved gb)
    (σ : StringGenState) :
    GuardName gb (HasIdent.ident (P := Expression) (StringGenState.gen pfx σ).1) =
      Bool.true :=
  have ⟨p, hp', h⟩ := NondetElim.isGeneratedName_reservedPrefix (gb := gb) ⟨pfx, hp, σ, rfl⟩
  List.any_eq_true.2 ⟨p, hp', by exact h⟩


/-- A variable declared at `bool`, annotated with the boolean type, is a boolean. -/
private theorem exprWellTyped_boolFvar {C : LContext CoreLParams} {ts : TypeScopes}
    {x : Expression.Ident} (hx : ts.find? x = some (.forAll [] .bool)) :
    ExprWellTyped C ts (HasFvar.mkTypedFvar (P := Expression) x HasBool.boolTy) .bool :=
  ⟨.read (by intro c hc; simp [LocShape.children_identifier] at hc),
    ⟨by simp [HasFvar.mkTypedFvar],
    by simp [HasFvar.mkTypedFvar]⟩,
    ⟨fun y ann hy => by
      simp only [HasFvar.mkTypedFvar, HasBool.boolTy, boolTy_toMonoType,
        LExpr.freeVars_read_identifier,
        List.mem_cons, Prod.mk.injEq, Option.some.injEq, List.not_mem_nil, or_false] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact hx,
     by simp [HasFvar.mkTypedFvar], by simp [HasFvar.mkTypedFvar],
     LExpr.ctorsIn_readVar⟩⟩

/-- **Declaring a fresh guard**: the guard the generator draws at a prefix of `nondetElim` is
    not in scopes that hold no undrawn guard name, and its `bool` declaration adds it to them. -/
private theorem guard_wellTyped {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {L : List String} {σ : StringGenState} (hkt : KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hwf : σ.WF) (hf : ScopeFresh gb σ ts) {pfx : String}
    (hp : pfx ∈ NondetElim.prefixesReserved gb)
    (md : MetaData Expression) :
    let x := HasIdent.ident (P := Expression) (StringGenState.gen pfx σ).1
    ScopesAddFresh ts (ts.insert x (.forAll [] .bool)) x (.forAll [] .bool) ∧
      StatementWellTyped P C ts L (.cmd (HasInit.init x HasBool.boolTy .nondet md))
        (ts.insert x (.forAll [] .bool)) := by
  intro x
  have hfr : ts.find? x = none := by
    cases h : ts.find? x with
    | none => rfl
    | some t =>
      exact ((hf x t h).elim
        (fun h' => Bool.noConfusion ((guardName_gen hp σ).symm.trans h'))
        (StringGenState.stringGens_gen_not_in pfx σ hwf)).elim
  refine ⟨⟨hfr, Strata.Util.HMaps.find?_insert_self _ _ _,
    fun y hy => Strata.Util.HMaps.find?_insert_ne _ _ _ _ hy⟩, .cmd _ _ _ _ _ (.cmd _ _ _
      (.init_nondet _ _ _ .bool _ _ hfr rfl (fun ref n h => ?_) (Strata.Util.HMaps.Equiv.refl _)))⟩
  simp only [LMonoTy.bool, getTypeConsArities, List.length_nil, List.flatMap_nil, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hkt _ _ Core.knownTypes_bool

/-- A guard name the generator `σ` has drawn is not declared by the rewrite of a list from
    `σ` whose declared variables are not guard names. -/
private theorem notMem_definedVars {ss : Statements} {σ : StringGenState} (hwf : σ.WF)
    (hd : ∀ y ∈ Block.definedVars ss false, GuardName gb y = Bool.false)
    {x : Expression.Ident}
    (hx : GuardName gb x = Bool.true) (hg : x.name ∈ σ.stringGens) :
    x ∉ Block.definedVars (Block.nondetElimM gb ss σ).1 false := fun h =>
  ((Block.nondetElimM_ndOut gb ss σ).defOut hwf x h).elim (fun h' => by simp [hd x h'] at hx) (· hg)

/-- A typed statement is a typed one-statement list. -/
private theorem single_wellTyped {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {s : Statement} (h : StatementWellTyped P C ts L s ts') :
    StatementsWellTyped P C ts L [s] ts' :=
  .cons _ _ _ _ _ _ _ h (.nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _))

mutual
/-- **Rewriting a typed statement for nondeterminism elimination keeps it typed**, from scopes
    that declare no guard name the generator `σ` has not drawn, when the statement declares no
    guard name. The rewrite ends in the statement's end scopes, or in them with one more
    `bool` variable, a guard name the generator has drawn by the end of the rewrite. -/
private theorem Stmt.nondetElimM_wellTyped {P : Program} {C : LContext CoreLParams}
    (hkt : KnownTypesExtends Core.KnownTypes C.knownTypes) : ∀ {ts L ts₁} {s : Statement}
    {σ : StringGenState}, StatementWellTyped P C ts L s ts₁ →
    (∀ y ∈ Stmt.definedVars s false, GuardName gb y = Bool.false) → σ.WF →
    ScopeFresh gb σ ts →
    StatementsWellTyped P C ts L (Stmt.nondetElimM gb s σ).1 ts₁ ∨
      ∃ x ts₂, ScopesAddFresh ts₁ ts₂ x (.forAll [] .bool) ∧ GuardName gb x = Bool.true ∧
        x.name ∈ (Stmt.nondetElimM gb s σ).2.stringGens ∧
        StatementsWellTyped P C ts L (Stmt.nondetElimM gb s σ).1 ts₂
  | _, _, _, _, _, .cmd _ _ _ _ _ hc, _, _, _ => by
    rw [Stmt.nondetElimM]
    exact .inl (single_wellTyped (.cmd _ _ _ _ _ hc))
  | _, _, _, _, _, .exit _ _ _ _ _ _ hl heq, _, _, _ => by
    rw [Stmt.nondetElimM]
    exact .inl (single_wellTyped (.exit _ _ _ _ _ _ hl heq))
  | _, _, _, _, σ, .block _ _ _ _ _ body _ _ hl hb heq, hd, hwf, hf => by
    rw [Stmt.nondetElimM]
    dsimp only
    rcases h : Block.nondetElimM gb body σ with ⟨body', σ'⟩
    dsimp only
    have hb' := Block.nondetElimM_wellTyped hkt hb hd hwf hf
    rw [h] at hb'
    obtain ⟨_, hb'⟩ := hb'
    exact .inl (single_wellTyped (.block _ _ _ _ _ _ _ _ hl hb' heq))
  | _, _, _, _, σ, .ite_det _ _ _ _ _ _ tss ess _ _ hc ht he heq, hd, hwf, hf => by
    rw [Stmt.nondetElimM]
    dsimp only
    rcases h₁ : Block.nondetElimM gb tss σ with ⟨tss', σ₁⟩
    dsimp only
    rcases h₂ : Block.nondetElimM gb ess σ₁ with ⟨ess', σ₂⟩
    dsimp only
    have hV := Block.nondetElimM_ndOut gb tss σ
    have ht' :=
      Block.nondetElimM_wellTyped hkt ht (fun y h => hd y (List.mem_append_left _ h)) hwf hf

    rw [h₁] at hV ht'
    have he' := Block.nondetElimM_wellTyped hkt he (fun y h => hd y (List.mem_append_right _ h))
      (hV.step.wf_mono hwf) fun y t h => (hf y t h).imp_right (hV.step.subset ·)
    rw [h₂] at he'
    obtain ⟨_, ht'⟩ := ht'
    obtain ⟨_, he'⟩ := he'
    exact .inl (single_wellTyped (.ite_det _ _ _ _ _ _ _ _ _ _ hc ht' he' heq))
  | _, L, _, _, σ, .ite_nondet _ ts _ _ _ tss ess md _ ht he heq, hd, hwf, hf => by
    have ⟨hadd, hinit⟩ := guard_wellTyped (P := P) (L := L) hkt hwf hf
      (pfx := NondetElim.prefixIte gb) (by simp [NondetElim.prefixesReserved]) md
    have hres := guardName_gen (gb := gb) (pfx := NondetElim.prefixIte gb)
      (by simp [NondetElim.prefixesReserved]) σ
    have hG := StringGenState.GenStep.of_gen (NondetElim.prefixIte gb) σ
    have hgen := StringGenState.stringGens_gen (NondetElim.prefixIte gb) σ
    rw [Stmt.nondetElimM]
    dsimp only
    rcases hg : StringGenState.gen (NondetElim.prefixIte gb) σ with ⟨g, σ₀⟩
    dsimp only
    rcases h₁ : Block.nondetElimM gb tss σ₀ with ⟨tss', σ₁⟩
    dsimp only
    rcases h₂ : Block.nondetElimM gb ess σ₁ with ⟨ess', σ₂⟩
    dsimp only
    rw [hg] at hadd hinit hres hG hgen
    have hgen₀ : (HasIdent.ident (P := Expression) g).name ∈ σ₀.stringGens := hgen ▸ .head _
    have hwf₀ := hG.wf_mono hwf
    have hV := Block.nondetElimM_ndOut gb tss σ₀
    have hW := Block.nondetElimM_ndOut gb ess σ₁
    have hdt := fun y h => hd y (List.mem_append_left _ h)
    have hde := fun y h => hd y (List.mem_append_right _ h)
    have ht' := Block.nondetElimM_wellTyped hkt ht hdt hwf₀
      fun y t h => (hf y t h).imp_right (hG.subset ·)
    have hn₁ := notMem_definedVars hwf₀ hdt hres hgen₀
    rw [h₁] at hV ht' hn₁
    have he' := Block.nondetElimM_wellTyped hkt he hde (hV.step.wf_mono hwf₀)
      fun y t h => (hf y t h).imp_right fun h => hV.step.subset (hG.subset h)
    have hn₂ := notMem_definedVars (hV.step.wf_mono hwf₀) hde hres (hV.step.subset hgen₀)
    rw [h₂] at hW he' hn₂
    obtain ⟨_, ht'⟩ := ht'
    obtain ⟨_, he'⟩ := he'
    obtain ⟨_, ht'', -⟩ := ht'.addFresh hadd hn₁
    obtain ⟨_, he'', -⟩ := he'.addFresh hadd hn₂
    refine .inr ⟨_, _, ⟨by rw [heq.find?]; exact hadd.fresh, hadd.found,
      fun y hy => by rw [heq.find?]; exact hadd.others y hy⟩, hres,
      hW.step.subset (hV.step.subset hgen₀), .cons _ _ _ _ _ _ _ hinit (single_wellTyped
        (.ite_det _ _ _ _ _ _ _ _ _ _ (exprWellTyped_boolFvar hadd.found) ht'' he''
          (Strata.Util.HMaps.Equiv.refl _)))⟩
  | _, _, _, _, σ, .loop _ _ _ _ (.det e) m inv body _ _ hg hm hi hb heq, hd, hwf, hf => by
    rw [Stmt.nondetElimM]
    dsimp only
    rcases h : Block.nondetElimM gb body σ with ⟨body', σ'⟩
    dsimp only
    have hb' := Block.nondetElimM_wellTyped hkt hb hd hwf hf
    rw [h] at hb'
    obtain ⟨_, hb'⟩ := hb'
    exact .inl (single_wellTyped (.loop _ _ _ _ _ _ _ _ _ _ hg hm hi hb' heq))
  | _, L, _, _, σ, .loop _ ts _ _ .nondet m inv body md _ _ hm hi hb heq, hd, hwf, hf => by
    have ⟨hadd, hinit⟩ := guard_wellTyped (P := P) (L := L) hkt hwf hf
      (pfx := NondetElim.prefixLoop gb) (by simp [NondetElim.prefixesReserved]) md
    have hres := guardName_gen (gb := gb) (pfx := NondetElim.prefixLoop gb)
      (by simp [NondetElim.prefixesReserved]) σ
    have hG := StringGenState.GenStep.of_gen (NondetElim.prefixLoop gb) σ
    have hgen := StringGenState.stringGens_gen (NondetElim.prefixLoop gb) σ
    rw [Stmt.nondetElimM]
    dsimp only
    rcases hg : StringGenState.gen (NondetElim.prefixLoop gb) σ with ⟨g, σ₀⟩
    dsimp only
    rcases h : Block.nondetElimM gb body σ₀ with ⟨body', σ₁⟩
    dsimp only
    rw [hg] at hadd hinit hres hG hgen
    have hgen₀ : (HasIdent.ident (P := Expression) g).name ∈ σ₀.stringGens := hgen ▸ .head _
    have hwf₀ := hG.wf_mono hwf
    have hV := Block.nondetElimM_ndOut gb body σ₀
    have hb' := Block.nondetElimM_wellTyped hkt hb hd hwf₀
      fun y t h => (hf y t h).imp_right (hG.subset ·)
    have hn := notMem_definedVars hwf₀ hd hres hgen₀
    rw [h] at hV hb' hn
    obtain ⟨_, hb'⟩ := hb'
    obtain ⟨_, hb'', haddb⟩ := hb'.addFresh hadd hn
    have hext := hadd.scopeExtends
    refine .inr ⟨_, _, ⟨by rw [heq.find?]; exact hadd.fresh, hadd.found,
      fun y hy => by rw [heq.find?]; exact hadd.others y hy⟩, hres, hV.step.subset hgen₀,
      .cons _ _ _ _ _ _ _ hinit (single_wellTyped (.loop _ _ _ _ _ _ _ _ _ _
        (fun _ h => by cases h; exact exprWellTyped_boolFvar hadd.found)
        (fun e h => (hm e h).of_scopeExtends hext) (fun p h => (hi p h).of_scopeExtends hext)
        (hb''.append (single_wellTyped (.cmd _ _ _ _ _ (.cmd _ _ _ (.set_nondet _ _ .bool _ _
          haddb.found (Strata.Util.HMaps.Equiv.refl _))))))
        (Strata.Util.HMaps.Equiv.refl _)))⟩

  termination_by structural _ _ _ _ _ h => h

/-- **Rewriting a typed statement list for nondeterminism elimination keeps it typed**, from
    scopes that declare no guard name the generator `σ` has not drawn, when the list declares no
    guard name. -/
private theorem Block.nondetElimM_wellTyped {P : Program} {C : LContext CoreLParams}
    (hkt : KnownTypesExtends Core.KnownTypes C.knownTypes) : ∀ {ts L ts'} {ss : Statements}
    {σ : StringGenState}, StatementsWellTyped P C ts L ss ts' →
    (∀ y ∈ Block.definedVars ss false, GuardName gb y = Bool.false) → σ.WF →
    ScopeFresh gb σ ts → ∃ ts'', StatementsWellTyped P C ts L (Block.nondetElimM gb ss σ).1 ts''
  | _, _, _, _, _, .nil _ _ _ _ heq, _, _, _ => by
    rw [Block.nondetElimM]
    exact ⟨_, .nil _ _ _ _ heq⟩
  | _, _, _, _, σ, .cons _ _ _ _ _ s _ hs hr, hd, hwf, hf => by
    rw [Block.nondetElimM_cons_out]
    have hV := Stmt.nondetElimM_ndOut gb s σ
    have hds := fun y h => hd y (List.mem_append_left _ h)
    have hdr := fun y h => hd y (List.mem_append_right _ h)
    have hwf₁ := hV.step.wf_mono hwf
    have hr' := Block.nondetElimM_wellTyped hkt hr hdr hwf₁ fun y t h => by
      by_cases hy : y ∈ Stmt.definedVars s false
      · exact .inl (hds y hy)
      · exact (hf y t ((hs.find?_of_not_defined hy).1 ▸ h)).imp_right (hV.step.subset ·)
    obtain ⟨_, hr'⟩ := hr'
    rcases Stmt.nondetElimM_wellTyped hkt hs hds hwf hf with h | ⟨x, _, hadd, hres, hgen, h⟩
    · exact ⟨_, h.append hr'⟩
    · obtain ⟨_, hr'', -⟩ := hr'.addFresh hadd (notMem_definedVars hwf₁ hdr hres hgen)

      exact ⟨_, h.append hr''⟩
  termination_by structural _ _ _ _ _ h => h
end

/-- **Rewriting a typed procedure's structured body for nondeterminism elimination keeps the
    procedure typed**, in a context that registers Core's types, when no formal of the procedure,
    no `old` name and no variable its body declares starts with a guard prefix under `gb`. -/
private theorem procWellTyped_nondetElim {P : Program} {C : LContext CoreLParams}
    {proc : Procedure} {ss : Statements} {opq : Bool} (start : Nat) (gb : String)
    (hb : proc.body = .structured ss opq) (hkt : KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hin : ∀ y ∈ proc.header.inputs.keys ++ proc.header.outputs.keys, GuardName gb y = Bool.false)
    (hold : ∀ n, GuardName gb (CoreIdent.mkOld n) = Bool.false)
    (hss : ∀ y ∈ Block.definedVars ss false, GuardName gb y = Bool.false)
    (h : ProcWellTyped P C [] proc) :
    ProcWellTyped P C [] { proc with body := .structured (Block.nondetElim ss start gb) opq } := by
  have hV := Block.nondetElimM_ndOut gb ss (NondetElim.startState start)
  have hm := h.modRights
  have hbt := h.bodyTyped
  rw [hb] at hm hbt
  have hf : ScopeFresh gb (NondetElim.startState start) (procBodyScopes [] proc) :=
    fun y t hy => .inl (by
      rcases procBodyScopes_find?_some (Strata.Util.HMaps.find?_nil y) h.inputsNodup
        h.outputsNodup hy with ⟨t, hm, -⟩ | ⟨-, t, hm, -⟩ | ⟨-, -, g, t, hm, rfl, -⟩
      · exact hin y (List.mem_append_left _
          ((ListMap.keys_eq_map_fst _).symm ▸ List.mem_map_of_mem (f := Prod.fst) hm))
      · exact hin y (List.mem_append_right _
          ((ListMap.keys_eq_map_fst _).symm ▸ List.mem_map_of_mem (f := Prod.fst) hm))
      · exact hold _)
  refine h.of_body (fun v hv => h.bodyCollect_annotTyVars v (hb ▸ hV.collect v hv))
    (fun v hv => ?_) ?_
  · rcases hV.modOut v hv with h1 | h1
    · exact (List.mem_append.1 (hm v h1)).elim (List.mem_append_left _)
        fun h2 => List.mem_append_right _ (hV.defSrc v h2)
    · exact List.mem_append_right _ h1
  · cases hbt with
    | structured _ _ _ hs =>
      obtain ⟨_, ht⟩ := Block.nondetElimM_wellTyped hkt hs hss
        (NondetElim.startState_wf start) hf
      exact .structured _ _ _ ht

/-- A successful declaration rewrite of `nondetElim` relates each declaration to its image by
    rewriting its structured body (`Decl.BodyRel`). -/
private theorem nondetElimDecls_bodyRel {start : Nat} {gb : String} :
    ∀ {ds : List Decl} {rs : List (Decl × Bool)},
      ds.mapM (NondetElim.nondetElimDecl start gb) = .ok rs →
      List.Rel₂ (Decl.BodyRel fun ss ss' => ss' = Block.nondetElim ss start gb) ds (rs.map (·.1))
  | [], rs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .nil
  | d :: ds, rs, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i r hr
    split at h
    · cases h
    rename_i rs' hrs
    cases h
    refine .cons ?_ (nondetElimDecls_bodyRel hrs)
    unfold NondetElim.nondetElimDecl at hr
    (repeat' split at hr) <;> cases hr <;> simp_all [Decl.BodyRel]

/-- A successful run of `nondetElim` keeps the state and rewrites each declaration. -/
private theorem nondetElim_run {p out : Program} {start : Nat} {gb : String}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (NondetElim.nondetElim p start gb).run s = (.ok (b, out), s')) :
    s' = s ∧ ∃ rs, p.decls.mapM (NondetElim.nondetElimDecl start gb) = .ok rs ∧
      out.decls = rs.map (·.1) := by
  cases hmap : p.decls.mapM (NondetElim.nondetElimDecl start gb) with
  | error e =>
    simp only [NondetElim.nondetElim, hmap, liftExcept, pure] at h
    cases h
  | ok rs =>
    simp only [NondetElim.nondetElim, hmap, liftExcept, pure] at h
    injection h with hresult hs
    injection hresult with hp
    injection hp with _ hout
    exact ⟨hs.symm, rs, rfl, hout ▸ rfl⟩

/-- **`nondetElim` keeps the program well typed over the state**, from `Inv .specialized`. The
    phase leaves the state's factory as it is and rewrites each structured body: before each
    nondeterministic `ite` or loop it declares a `bool` guard, whose name the generator draws
    apart from the earlier guards, and reads it as the condition. The guard names start with a
    prefix that no internal name of the program starts with (`NondetElim.chosenPrefix`), so no
    variable in scope or declared by the program has a guard's name. -/
theorem nondetElim_typedOverState {s s' : Transform.CoreTransformState} {p p' : Program}
    (hi : Inv Lambda.FactoryG.default .specialized s p)
    (hr : NondetElim.nondetElimPipelinePhase.Runs s p s' p') : TypedOverState s' p' := by
  obtain ⟨⟨C, hK, hO, hD, hW⟩, hF⟩ := hi.typedOverState ⟨nofun, nofun, nofun⟩
  obtain ⟨b, h⟩ := hr
  have h0 := (NondetElim.nondetElimPipelinePhase_ok p s).symm.trans h
  have hfac : s'.factory = s.factory :=
    (Transform.Good.withClaimedPrefixes (I := fun σ => σ.factory = s.factory) (fun _ h _ => h)
      (fun _ _ a _ hI hr => by
        obtain ⟨rfl, -⟩ := nondetElim_run (b := a.1) (out := a.2) hr
        exact ⟨hI, fun _ h => h⟩) s _ s' rfl h0).1
  obtain ⟨_, -, s₀, out₀, ht, -, rfl⟩ := Transform.withClaimedPrefixes_run h0
  obtain ⟨-, rs, hmap, hdecls⟩ := nondetElim_run ht
  unfold TypedOverState
  rw [hfac]
  refine ⟨⟨C, hK, hO, hD, hW.of_bodyRel (Q := (· ∈ p.decls))
    (by rw [Program.addIdentPrefixes_decls, hdecls]; exact nondetElimDecls_bodyRel hmap)
    (fun _ hd => hd) fun C' proc md ss ss' opq hd hb hR hext hnames hcalls hp => ?_⟩, hF⟩
  subst hR
  have hB : Strata.Name.isInternal Imperative.NondetElim.basePrefix = Bool.true := by
    rw [Strata.Name.isInternal, String.startsWith_eq_isPrefixOf]; decide
  have hfr : ∀ y : Expression.Ident,
      (Strata.Name.isInternal y.name = Bool.true → y.name ∈ p.internalNames) →
      GuardName (NondetElim.chosenPrefix p) y = Bool.false := fun y hy =>
    guardName_of_startsWith (Program.startsWith_freshPrefix_false hB hy)
  refine procWellTyped_nondetElim _ _ hb (hK.trans hext.knownTypes)
    (fun y hy => hfr y (Program.mem_internalNames_of_formal hd hy)) (fun n => hfr _ fun hin => ?_)
    (fun y hy => hfr y (Program.mem_internalNames_of_body hd hb (.inl (List.mem_map_of_mem hy))))
    (hp.program_congr_calls hnames (hcalls _))
  rw [Strata.Name.isInternal, String.startsWith_eq_isPrefixOf] at hin
  have hpre := List.isPrefixOf_iff_prefix.1 hin
  simp [CoreIdent.mkOld, CoreIdent.oldStr, Strata.Name.internalMarker] at hpre

end NondetElim

end Core.Specification.Analysis.WPPipeline

end
