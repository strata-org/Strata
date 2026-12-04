/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StructuredToUnstructuredNondetCorrect
public import Strata.Transform.StructuredToUnstructuredCoreCorrect
public import Strata.Languages.Core.StmtExtendCallBridgeProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import all Strata.Transform.StructuredToUnstructured
import all Strata.DL.Imperative.StmtExtendCallBridge

/-! # Core structured-to-CFG lowering with nondeterministic conditionals

The passive VC phase lowers a structured Core body with `Imperative.stmtsToCFG` at the Core
command type (`Command`). This file shows that, on a call-free body, that lowering is the
embedding of the lowering of its projection to base commands, and lifts
`Imperative.StructuredToUnstructured.overapproximatesTraces_nondet` to Core's event languages.

Key theorems: `Imperative.stmtsToBlocks_embed`, `Imperative.stmtsToCFG_embed`,
`Core.StructuredToUnstructured.overapproximatesTraces_nondet`. -/

public section

namespace Imperative

open StructuredToUnstructured

variable {P : PureExpr}

/-- The rest of a loop-free list is loop-free. -/
private theorem noLoops_tail' {C : Type} {s : Stmt P C} {ss : List (Stmt P C)}
    (h : Block.noLoops (s :: ss) = true) : Block.noLoops ss = true := by
  rw [Block.noLoops_cons, Bool.and_eq_true] at h; exact h.2

/-- The head of a loop-free list is loop-free. -/
private theorem noLoops_head' {C : Type} {s : Stmt P C} {ss : List (Stmt P C)}
    (h : Block.noLoops (s :: ss) = true) : Stmt.noLoops s = true := by
  rw [Block.noLoops_cons, Bool.and_eq_true] at h; exact h.1

/-- Embedding keeps whether a list is loop-free. -/
theorem embedStmts_noLoops (bs : List (Stmt P (Cmd P))) :
    Block.noLoops (embedStmts bs) = Block.noLoops bs := by
  match bs with
  | [] => simp [embedStmts, Block.noLoops_nil]
  | s :: rest =>
    simp only [embedStmts, Block.noLoops_cons, embedStmts_noLoops rest]
    congr 1
    match s with
    | .cmd c => simp [embedStmt, Stmt.noLoops_cmd]
    | .block l body md => simp only [embedStmt, Stmt.noLoops_block, embedStmts_noLoops body]
    | .ite g t f md =>
      simp only [embedStmt, Stmt.noLoops_ite, embedStmts_noLoops t, embedStmts_noLoops f]
    | .loop _ _ _ _ _ => simp [embedStmt, Stmt.noLoops_loop]
    | .exit l md => simp [embedStmt, Stmt.noLoops_exit]
    | .typeDecl tc md => simp [embedStmt, Stmt.noLoops_typeDecl]
termination_by sizeOf bs

variable [HasBoolOps P] [HasIdent P] [HasFvar P] [HasFvars P] [HasInt P] [HasIntOps P]

/-- Embedding the blocks of a lowering. -/
@[expose] def embedDetBlocks (bs : DetBlocks String (Cmd P) P) : DetBlocks String (CmdExt P) P :=
  bs.map fun lb => (lb.1, embedDetBlock lb.2)

omit [HasIdent P] [HasFvar P] [HasFvars P] [HasInt P] [HasIntOps P] in
/-- Flushing embedded pending commands emits the embedded blocks. -/
private theorem flushCmds_embed (pfx : String) (accum : List (Cmd P))
    (tr? : Option (DetTransferCmd String P)) (k : String) (gen : StringGenState) :
    flushCmds (CmdT := CmdExt P) pfx (accum.map embedCommand) tr? k gen =
      (((flushCmds pfx accum tr? k gen).1.1,
        embedDetBlocks (flushCmds pfx accum tr? k gen).1.2),
        (flushCmds pfx accum tr? k gen).2) := by
  unfold flushCmds
  rcases h : StringGenState.gen pfx gen with ⟨l, g'⟩
  cases tr? with
  | none =>
    by_cases ha : accum = [] <;>
      simp [ha, bind, pure, StateT.bind, StateT.pure, h, embedDetBlocks, embedDetBlock,
        List.map_reverse]
  | some tr =>
    simp [bind, pure, StateT.bind, StateT.pure, h, embedDetBlocks, embedDetBlock,
      List.map_reverse]

/-- **Lowering an embedded loop-free list emits the embedded blocks** of the lowering of the
    list, from the same state, to the same state and entry. -/
theorem stmtsToBlocks_embed (k : String) (bs : List (Stmt P (Cmd P)))
    (hnl : Block.noLoops bs = true) (exitConts : List (Option String × String))
    (accum : List (Cmd P)) (gen : StringGenState) :
    stmtsToBlocks (CmdT := CmdExt P) k (embedStmts bs) exitConts (accum.map embedCommand) gen =
      (((stmtsToBlocks k bs exitConts accum gen).1.1,
        embedDetBlocks (stmtsToBlocks k bs exitConts accum gen).1.2),
        (stmtsToBlocks k bs exitConts accum gen).2) := by
  match bs with
  | [] =>
    simp only [embedStmts]
    unfold stmtsToBlocks
    exact flushCmds_embed _ _ _ _ _
  | .cmd c :: rest =>
    simp only [embedStmts, embedStmt]
    unfold stmtsToBlocks
    exact stmtsToBlocks_embed k rest (noLoops_tail' hnl) exitConts (c :: accum) gen
  | .typeDecl t md :: rest =>
    simp only [embedStmts, embedStmt]
    unfold stmtsToBlocks
    exact stmtsToBlocks_embed k rest (noLoops_tail' hnl) exitConts accum gen
  | .exit l md :: rest =>
    simp only [embedStmts, embedStmt]
    unfold stmtsToBlocks
    exact flushCmds_embed _ _ _ _ _
  | .block l body md :: rest =>
    have hb : Block.noLoops body = true := by
      have h := noLoops_head' hnl; rwa [Stmt.noLoops_block] at h
    simp only [embedStmts, embedStmt]
    unfold stmtsToBlocks
    rcases h1 : stmtsToBlocks k rest exitConts [] gen with ⟨⟨kn, bsn⟩, g1⟩
    have e1 := stmtsToBlocks_embed k rest (noLoops_tail' hnl) exitConts [] gen
    rw [h1] at e1
    rcases h2 : stmtsToBlocks kn body ((some l, kn) :: exitConts) [] g1 with ⟨⟨bl, bbs⟩, g2⟩
    have e2 := stmtsToBlocks_embed kn body hb ((some l, kn) :: exitConts) [] g1
    rw [h2] at e2
    rcases h3 : flushCmds (P := P) (CmdT := Cmd P) blockFlushPrefix accum none bl g2 with
      ⟨⟨ae, abs⟩, g3⟩
    have e3 := flushCmds_embed blockFlushPrefix accum none bl g2
    rw [h3] at e3
    simp only [List.map_nil] at e1 e2
    simp only [bind, StateT.bind, h1, h2, h3, e1, e2, e3]
    split <;> simp [pure, StateT.pure, embedDetBlocks, embedDetBlock]
  | .ite g t f md :: rest =>
    have hh := noLoops_head' hnl
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hh
    simp only [embedStmts, embedStmt]
    unfold stmtsToBlocks
    rcases h1 : stmtsToBlocks k rest exitConts [] gen with ⟨⟨kn, bsn⟩, g1⟩
    have e1 := stmtsToBlocks_embed k rest (noLoops_tail' hnl) exitConts [] gen
    rw [h1] at e1
    rcases hl : StringGenState.gen iteLabelPrefix g1 with ⟨l, gc⟩
    rcases h2 : stmtsToBlocks kn t exitConts [] gc with ⟨⟨tl, tbs⟩, g2⟩
    have e2 := stmtsToBlocks_embed kn t hh.1 exitConts [] gc
    rw [h2] at e2
    rcases h3 : stmtsToBlocks kn f exitConts [] g2 with ⟨⟨fl, fbs⟩, g3⟩
    have e3 := stmtsToBlocks_embed kn f hh.2 exitConts [] g2
    rw [h3] at e3
    simp only [List.map_nil] at e1 e2 e3
    cases g with
    | det e =>
      rcases h4 : flushCmds (P := P) (CmdT := Cmd P) iteFlushPrefix (accum ++ [])
        (some (.condGoto e tl fl .empty)) l g3 with ⟨⟨ae, abs⟩, g4⟩
      have e4 := flushCmds_embed iteFlushPrefix (accum ++ []) (some (.condGoto e tl fl .empty)) l g3
      rw [h4] at e4
      simp only [List.map_append, List.map_nil] at e4
      simp only [bind, StateT.bind, h1, hl, h2, h3, e1, e2, e3, e4, h4, pure, StateT.pure]
      simp [embedDetBlocks]
    | nondet =>
      rcases hx : StringGenState.gen nondetItePrefix g3 with ⟨xn, gn⟩
      rcases h4 : flushCmds (P := P) (CmdT := Cmd P) iteFlushPrefix
        (accum ++ [HasInit.init (HasIdent.ident (P := P) xn) HasBool.boolTy .nondet
          synthesizedMd])
        (some (.condGoto (HasFvar.mkFvar (HasIdent.ident xn)) tl fl .empty)) l gn with
        ⟨⟨ae, abs⟩, g4⟩
      have e4 := flushCmds_embed iteFlushPrefix
        (accum ++ [HasInit.init (HasIdent.ident (P := P) xn) HasBool.boolTy .nondet
          synthesizedMd])
        (some (.condGoto (HasFvar.mkFvar (HasIdent.ident xn)) tl fl .empty)) l gn
      rw [h4] at e4
      simp only [List.map_append, List.map_cons, List.map_nil] at e4
      simp only [bind, StateT.bind, h1, hl, h2, h3, hx, e1, e2, e3, pure, StateT.pure]
      rw [show (HasInit.init (P := P) (CmdT := CmdExt P) (HasIdent.ident xn) HasBool.boolTy
          .nondet synthesizedMd) = embedCommand (HasInit.init (P := P) (CmdT := Cmd P)
          (HasIdent.ident xn) HasBool.boolTy .nondet synthesizedMd) from rfl, e4]
      have h4' : flushCmds (P := P) (CmdT := Cmd P) iteFlushPrefix
          (accum ++ [Cmd.init (HasIdent.ident xn) HasBool.boolTy .nondet synthesizedMd])
          (some (.condGoto (HasFvar.mkFvar (HasIdent.ident xn)) tl fl .empty)) l gn =
          ((ae, abs), g4) := h4
      simp [embedDetBlocks, h4']
  | .loop g m i body md :: rest =>
    have h := noLoops_head' hnl
    rw [Stmt.noLoops_loop] at h
    cases h
termination_by sizeOf bs

/-- **Lowering an embedded loop-free list gives the embedded CFG** of the lowering of the
    list. -/
theorem stmtsToCFG_embed (bs : List (Stmt P (Cmd P))) (hnl : Block.noLoops bs = true) :
    stmtsToCFG (CmdT := CmdExt P) (embedStmts bs) = embedCFG (stmtsToCFG bs) := by
  have h := stmtsToBlocks_embed (StringGenState.gen endPrefix StringGenState.emp).1 bs hnl [] []
    (StringGenState.gen endPrefix StringGenState.emp).2
  simp only [List.map_nil] at h
  rcases hr : stmtsToBlocks (StringGenState.gen endPrefix StringGenState.emp).1 bs [] []
    (StringGenState.gen endPrefix StringGenState.emp).2 with ⟨⟨e, b⟩, g⟩
  rw [hr] at h
  simp [stmtsToCFG, stmtsToCFGM, bind, StateT.bind, pure, StateT.pure, h, hr, embedCFG,
    embedDetBlocks, embedDetBlock]

end Imperative

namespace Core.StructuredToUnstructured

open Core Core.Logic Imperative Imperative.Logic Strata.Logic
open Imperative.StructuredToUnstructured
open Imperative.Specification Imperative.Specification.Transform

/-- **The lowering at the Core command type over-approximates a loop-free list with
    nondeterministic conditionals**, as the passive VC phase lowers a structured body
    (`Imperative.stmtsToCFG` at `Command`).  For a call-free, loop-free list with unique
    declarations, every `exit` covered by an enclosing block, and user labels distinct and not
    of the generated shape, from an entry `ρ₀` admitted by the gate reserving the lowering's
    prefixes: every finite run of the list has a run of its CFG from `ρ₀` with a trace matching
    it under `Trace.WithWF (EventArg.ExtendsEnv (fun _ => True))`; every terminating or
    exiting run has a run of the CFG to its terminal configuration, in an environment whose
    store agrees with the source's (`EnvStoreAgree`), with a matching trace. Loops are
    excluded (see `Imperative.StructuredToUnstructured.overapproximatesTraces_nondet`). -/
theorem overapproximatesTraces_nondet (π : String → Option Procedure)
    (base : InitEnvWFParams) (ss : Statements)
    (hnc : Statements.noCalls ss = Bool.true) (hnl : Block.noLoops ss = Bool.true)
    (hunique : Block.uniqueInits (C := Command) ss)
    (hcovered : Block.exitsCoveredByBlocks (CmdT := Command) [] ss)
    (hlabels : Block.userLabelsShapeNodup (C := Command) ss)
    (ρ₀ : Imperative.Env Expression)
    (hwf : Core.Logic.BlockInitEnvWF (base.extend prefixesReserved) ss ρ₀) :
    (∀ c trace, (EventLang.coreBlock π).traceStar ((EventLang.coreBlock π).stmtCfg ss ρ₀) trace c →
      ∃ c' trace', (EventLang.coreCFG π).traceStar ((EventLang.coreCFG π).stmtCfg
          (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss) ρ₀) trace' c' ∧
        Trace.WithWF (P := Expression) (EventArg.ExtendsEnv (fun _ => True)) trace trace') ∧
    (∀ ρ' trace, (EventLang.coreBlock π).traceStar ((EventLang.coreBlock π).stmtCfg ss ρ₀) trace
        ((EventLang.coreBlock π).terminalCfg ρ') →
      ∃ ρ'' trace', (EventLang.coreCFG π).traceStar ((EventLang.coreCFG π).stmtCfg
          (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss) ρ₀) trace'
          ((EventLang.coreCFG π).terminalCfg ρ'') ∧
        EnvStoreAgree ρ' ρ'' ∧
        Trace.WithWF (P := Expression) (EventArg.ExtendsEnv (fun _ => True)) trace trace') ∧
    (∀ lbl ρ' trace, (EventLang.coreBlock π).traceStar ((EventLang.coreBlock π).stmtCfg ss ρ₀)
        trace ((EventLang.coreBlock π).exitingCfg lbl ρ') →
      ∃ ρ'' trace', (EventLang.coreCFG π).traceStar ((EventLang.coreCFG π).stmtCfg
          (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss) ρ₀) trace'
          ((EventLang.coreCFG π).terminalCfg ρ'') ∧
        EnvStoreAgree ρ' ρ'' ∧
        Trace.WithWF (P := Expression) (EventArg.ExtendsEnv (fun _ => True)) trace trace') := by
  obtain ⟨bs, hproj, hemb⟩ := Core.noCalls_projectStmts hnc
  have hnlB : Block.noLoops bs = Bool.true := by rw [← embedStmts_noLoops, hemb]; exact hnl
  have huniq : Block.uniqueInits (C := Cmd Expression) bs :=
    (Imperative.embedStmts_uniqueInits bs).mp (by rwa [hemb])
  have hcov : Block.exitsCoveredByBlocks (CmdT := Cmd Expression) [] bs :=
    (Imperative.embedStmts_exitsCoveredByBlocks [] bs).mp (by rwa [hemb])
  have hlab : Block.userLabelsShapeNodup (C := Cmd Expression) bs :=
    (Imperative.embedStmts_userLabelsShapeNodup bs).mp (by rwa [hemb])
  have hcfg : Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss =
      Imperative.embedCFG (Imperative.stmtsToCFG bs) := by
    rw [← hemb]; exact Imperative.stmtsToCFG_embed bs hnlB
  obtain ⟨h_prefix, h_term, h_exit⟩ :=
    Imperative.StructuredToUnstructured.overapproximatesTraces_nondet (P := Expression) base
      coreEvaluator_WellFormedSemanticEvalVar bs hnlB huniq hcov hlab ρ₀
      (Core.Logic.BlockInitEnvWF.toImperativeProject hwf hproj)
  have hsrc : (EventLang.coreBlock π).stmtCfg ss ρ₀ = embedConfig (.stmts bs ρ₀) := by
    simp only [EventLang.coreBlock, EventLang.imperativeBlockE, embedConfig, hemb]
  have htgt : (EventLang.coreCFG π).stmtCfg
      (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss) ρ₀
      = Imperative.embedCFGConfig
          (.atBlock (Imperative.stmtsToCFG bs) (Imperative.stmtsToCFG bs).entry ρ₀) := by
    rw [hcfg]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro cfg trace hrun
    rw [hsrc] at hrun
    obtain ⟨c', rfl, hbase⟩ :=
      Imperative.embedConfig_stepStarE_rev π (c := .stmts bs ρ₀) hrun
    obtain ⟨cfgb, trace', hrunb, htr⟩ := h_prefix c' trace hbase
    exact ⟨Imperative.embedCFGConfig cfgb, trace',
      by rw [htgt]; exact Imperative.embedCFGConfig_stepCFGStarE π hrunb, htr⟩
  · intro ρ' trace hrun
    rw [hsrc] at hrun
    obtain ⟨c', hc', hbase⟩ :=
      Imperative.embedConfig_stepStarE_rev π (c := .stmts bs ρ₀) hrun
    rw [show (EventLang.coreBlock π).terminalCfg ρ' = embedConfig (.terminal ρ') from rfl] at hc'
    obtain rfl := Imperative.embedConfig_injective hc'
    obtain ⟨ρ'', trace', hrunb, hout, htr⟩ := h_term ρ' trace hbase
    exact ⟨ρ'', trace',
      by rw [htgt]; exact Imperative.embedCFGConfig_stepCFGStarE π hrunb, hout, htr⟩
  · intro lbl ρ' trace hrun
    rw [hsrc] at hrun
    obtain ⟨c', hc', hbase⟩ :=
      Imperative.embedConfig_stepStarE_rev π (c := .stmts bs ρ₀) hrun
    rw [show (EventLang.coreBlock π).exitingCfg lbl ρ' = embedConfig (.exiting lbl ρ') from rfl]
      at hc'
    obtain rfl := Imperative.embedConfig_injective hc'
    obtain ⟨ρ'', trace', hrunb, hout, htr⟩ := h_exit lbl ρ' trace hbase
    exact ⟨ρ'', trace',
      by rw [htgt]; exact Imperative.embedCFGConfig_stepCFGStarE π hrunb, hout, htr⟩

end Core.StructuredToUnstructured
