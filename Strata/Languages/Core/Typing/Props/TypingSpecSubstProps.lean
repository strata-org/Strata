/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Props.TypingSpecProps
public import Strata.Languages.Core.Typing.Props.StatementTypeProps
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.StatementType
import all Strata.DL.Lambda.LTy
import Strata.DL.Lambda.KnownTypesProps
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.LExprProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.Languages.Core.StatementProps
import Strata.Util.HMapsProps
import Strata.Languages.Core.ProcedureProps
import Strata.DL.Imperative.MetaDataProps
import all Strata.Languages.Core.Procedure
import all Strata.DL.Imperative.BasicBlock
import all Strata.Languages.Core.WF
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import Strata.DL.Util.Nodup
import Strata.DL.Lambda.LTyWFProps
import Strata.DL.Lambda.LExprEvalFuelProps
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Lambda.LExprTypeEnv

/-! # Typing under a type substitution

A pass that replaces type variables by types, such as `genOpaqueTypeParams`, which sends the
type parameters of a procedure to opaque types, keeps the typing of the code it substitutes when
the types it substitutes are registered in the context.

## Key results

- `TypeScopes.find?_substTys`, `ScopeExtends.substTys`: what the scopes with a substitution
  applied to every declared type (`TypeScopes.substTys`) declare.
- `ExprWellTyped.applyTypeSubst`: an expression typed at `mty` is typed at `S mty` once `S` is
  applied to its annotations, in the scopes with `S` applied, when the range of `S` is
  registered in the context.
- `CmdWellTyped.subst`, `StatementWellTyped.subst`, `StatementsWellTyped.subst`,
  `CFGWellTypedWith.subst`: the same for commands, statements without calls
  (`Statement.subst`) and control-flow graphs, from and to the same contexts.
-/

public section

namespace Core.TypeSpec

open Lambda Imperative

/-! ## Scopes -/

/-- A variable the substituted scopes declare is one the scopes declare, at the substituted
    type. -/
theorem TypeScopes.find?_substTys (S : Subst) (ts : TypeScopes) (x : Expression.Ident) :
    (ts.substTys S).find? x = (ts.find? x).map (mapLTyTys (LMonoTy.subst S)) :=
  Strata.Util.HMaps.find?_mapValues _ ts x

/-- Equivalent scopes stay equivalent with a substitution applied. -/
theorem TypeScopes.substTys_equiv (S : Subst) {ts ts' : TypeScopes}
    (h : Strata.Util.HMaps.Equiv ts ts') :
    Strata.Util.HMaps.Equiv (ts.substTys S) (ts'.substTys S) :=
  Strata.Util.HMaps.mapValues_equiv _ h

/-- `x` declared at `ty` after `ts'`, equivalent to `ts` with `x` inserted at `ty`, stays so with
    a substitution applied. -/
theorem TypeScopes.substTys_insert_equiv (S : Subst) {ts ts' : TypeScopes} {x : Expression.Ident}
    {ty : LTy} (h : Strata.Util.HMaps.Equiv ts' (ts.insert x ty)) :
    Strata.Util.HMaps.Equiv (ts'.substTys S)
      ((ts.substTys S).insert x (mapLTyTys (LMonoTy.subst S) ty)) :=
  (TypeScopes.substTys_equiv S h).trans (Strata.Util.HMaps.mapValues_insert_equiv _ ts x ty)

/-! ## Expressions -/

/-- **An expression typed at `mty` is typed at `S mty` with `S` applied to its annotations**, in
    the scopes with `S` applied, when every type in the range of `S` is registered in the
    context. -/
theorem ExprWellTyped.applyTypeSubst {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (S : Subst) (hS : Subst.RangeKnown S C.knownTypes)
    (h : ExprWellTyped C ts e mty) :
    ExprWellTyped C (ts.substTys S) (e.applyTypeSubst S) (LMonoTy.subst S mty) := by
  obtain ⟨hty, hknown, hagree⟩ := h
  refine ⟨by simpa using Lambda.applyTypeSubst_typeCheck (T := CoreLParams) S hty, ?_, ?_⟩
  · rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType]
    exact hknown.replaceUserProvidedType (fun t ht => knownInstance_subst _ S t hS ht)
  · refine ⟨fun x ann hx => ?_, fun o ty ho => ?_, fun o ho => ?_, fun c hc => ?_⟩
    · rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType,
        LExpr.freeVars_replaceUserProvidedType] at hx
      obtain ⟨⟨x0, a0⟩, hmem, hpair⟩ := List.mem_map.mp hx
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, ha⟩ := hpair
      cases a0 with
      | none => cases ha
      | some a0 =>
        cases ha
        rw [TypeScopes.find?_substTys, hagree.fvarsDeclared x0 a0 hmem]
        rfl
    · rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType,
        LExpr.opAnnots_replaceUserProvidedType] at ho
      obtain ⟨⟨o0, t0⟩, hmem, hpair⟩ := List.mem_map.mp ho
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨f, xs, body, hf, hfty, τ, rfl⟩ := hagree.opsInstantiate o0 t0 hmem
      obtain ⟨τ', hτ'⟩ := Lambda.LMonoTy.exists_subst_subst S τ body
      exact ⟨f, xs, body, hf, hfty, τ', hτ'⟩
    · rw [LExpr.getOps_applyTypeSubst] at ho
      exact hagree.opsKnown o ho
    · rw [getConsts_applyTypeSubst] at hc
      exact hagree.ctorsKnown c hc

/-- A boolean expression stays boolean with a substitution applied whose range is
    registered. -/
theorem ExprWellTyped.applyTypeSubst_bool {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} (S : Subst) (hS : Subst.RangeKnown S C.knownTypes)
    (h : ExprWellTyped C ts e .bool) :
    ExprWellTyped C (ts.substTys S) (e.applyTypeSubst S) .bool := by
  have h' := h.applyTypeSubst S hS
  rwa [show LMonoTy.subst S .bool = .bool by simp [LMonoTy.subst_tcons_map, LMonoTy.bool]] at h'

/-- An integer expression stays an integer with a substitution applied whose range is
    registered. -/
theorem ExprWellTyped.applyTypeSubst_int {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} (S : Subst) (hS : Subst.RangeKnown S C.knownTypes)
    (h : ExprWellTyped C ts e .int) :
    ExprWellTyped C (ts.substTys S) (e.applyTypeSubst S) .int := by
  have h' := h.applyTypeSubst S hS
  rwa [show LMonoTy.subst S .int = .int by simp [LMonoTy.subst_tcons_map, LMonoTy.int]] at h'

/-! ## Commands -/

/-- **A command typed from `ts` to `ts'` is typed with `S` applied** (`Cmd.subst`), from and to
    the scopes with `S` applied, when the range of `S` is registered in the context. -/
theorem CmdWellTyped.subst {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {c : Cmd Expression} (S : Subst) (hS : Subst.RangeKnown S C.knownTypes)
    (h : CmdWellTyped C ts c ts') :
    CmdWellTyped C (ts.substTys S) (Core.Statement.Cmd.subst S c) (ts'.substTys S) := by
  cases h with
  | init_det x xty e mty md _ hfind hnfv hxty hwk he heq =>
    subst hxty
    simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet, ExprOrNondet.map,
      LTy.subst_forAll_nil]
    refine .init_det _ x _ _ _ md _ ?_ ?_ rfl (hwk.subst S hS) (he.applyTypeSubst S hS)
      (TypeScopes.substTys_insert_equiv S heq)
    · rw [TypeScopes.find?_substTys, hfind]; rfl
    · show x ∉ LExpr.LExpr.getVars (e.applyTypeSubst S)
      rw [Lambda.getVars_applyTypeSubst]; exact hnfv
  | init_nondet x xty mty md _ hfind hxty hwk heq =>
    subst hxty
    simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet, ExprOrNondet.map,
      LTy.subst_forAll_nil]
    refine .init_nondet _ x _ _ md _ ?_ rfl (hwk.subst S hS)
      (TypeScopes.substTys_insert_equiv S heq)
    rw [TypeScopes.find?_substTys, hfind]; rfl
  | set_det x mty e md _ hfind he heq =>
    simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet, ExprOrNondet.map]
    refine .set_det _ x _ _ md _ ?_ (he.applyTypeSubst S hS) (TypeScopes.substTys_equiv S heq)
    rw [TypeScopes.find?_substTys, hfind]; rfl
  | set_nondet x mty md _ hfind heq =>
    simp only [Core.Statement.Cmd.subst, Core.Statement.substExprOrNondet, ExprOrNondet.map]
    refine .set_nondet _ x (LMonoTy.subst S mty) md _ ?_ (TypeScopes.substTys_equiv S heq)
    rw [TypeScopes.find?_substTys, hfind]; rfl
  | assert l e md _ he heq =>
    exact .assert _ l _ md _ (he.applyTypeSubst_bool S hS) (TypeScopes.substTys_equiv S heq)
  | assume l e md _ he heq =>
    exact .assume _ l _ md _ (he.applyTypeSubst_bool S hS) (TypeScopes.substTys_equiv S heq)
  | cover l e md _ he heq =>
    exact .cover _ l _ md _ (he.applyTypeSubst_bool S hS) (TypeScopes.substTys_equiv S heq)

/-! ## Statements -/

mutual

/-- **A statement without calls typed from `ts` to `ts'` is typed with `S` applied**
    (`Statement.subst`), from and to the scopes with `S` applied and between the same contexts,
    when the range of `S` is registered in the context. The program may change, as long as every
    type it declares is declared by the old program or named in `Y`, and no type the statement
    declares is named in `Y`. -/
theorem StatementWellTyped.subst {P P' : Program} {C C' : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement} (S : Subst)
    (hS : Subst.RangeKnown S C.knownTypes) (hnc : Statement.noCalls s = true)
    {Y : String → Prop}
    (hP : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type ∨ Y n.name)
    (hY : ∀ tc ∈ Stmt.localTypeDecls s, ¬ Y tc.name)
    (h : StatementWellTyped P C ts L s C' ts') :
    StatementWellTyped P' C (ts.substTys S) L (Core.Statement.Statement.subst S s) C'
      (ts'.substTys S) :=
  match h with
  | .cmd _ _ _ c _ hc => by
    obtain ⟨c', rfl⟩ := exists_baseCmd_of_noCalls hnc
    cases hc with
    | cmd _ _ hc' =>
      rw [Statement_subst_cmd]
      exact .cmd _ _ _ _ _ (.cmd _ _ _ (hc'.subst S hS))
  | .block _ _ _ _ _ label body md _ hl hb heq => by
    rw [Statement_subst_block]
    exact .block _ _ _ _ _ _ _ _ _ hl
      (StatementsWellTyped.subst S hS (noCalls_block hnc)
        hP (fun tc htc => hY tc (by simpa [Stmt.localTypeDecls] using htc)) hb)
      (TypeScopes.substTys_equiv S heq)
  | .ite_det _ _ _ _ _ _ _ cond thenb elseb md _ hc ht he heq => by
    rw [Statement_subst_ite]
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    exact .ite_det _ _ _ _ _ _ _ _ _ _ _ _ (hc.applyTypeSubst_bool S hS)
      (StatementsWellTyped.subst S hS hnt
        hP (fun tc htc => hY tc (by simp [Stmt.localTypeDecls, htc])) ht)
      (StatementsWellTyped.subst S hS hne
        hP (fun tc htc => hY tc (by simp [Stmt.localTypeDecls, htc])) he)
      (TypeScopes.substTys_equiv S heq)
  | .ite_nondet _ _ _ _ _ _ _ thenb elseb md _ ht he heq => by
    rw [Statement_subst_ite]
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    exact .ite_nondet _ _ _ _ _ _ _ _ _ _ _
      (StatementsWellTyped.subst S hS hnt
        hP (fun tc htc => hY tc (by simp [Stmt.localTypeDecls, htc])) ht)
      (StatementsWellTyped.subst S hS hne
        hP (fun tc htc => hY tc (by simp [Stmt.localTypeDecls, htc])) he)
      (TypeScopes.substTys_equiv S heq)
  | .loop _ _ _ _ _ guard measure invariants body md _ hg hm hi hb heq => by
    rw [Statement_subst_loop]
    refine .loop _ _ _ _ _ _ _ _ _ _ _ (fun g hgd => ?_) (fun m hmd => ?_) (fun p hp => ?_)
      (StatementsWellTyped.subst S hS (noCalls_loop hnc)
        hP (fun tc htc => hY tc (by simpa [Stmt.localTypeDecls] using htc)) hb)
      (TypeScopes.substTys_equiv S heq)
    · cases guard with
      | det g0 =>
        simp only [ExprOrNondet.map, ExprOrNondet.det.injEq] at hgd
        subst hgd
        exact (hg g0 rfl).applyTypeSubst_bool S hS
      | nondet => simp [ExprOrNondet.map] at hgd
    · cases measure with
      | some m0 =>
        simp only [Option.map_some, Option.some.injEq] at hmd
        subst hmd
        exact (hm m0 rfl).applyTypeSubst_int S hS
      | none => simp at hmd
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      exact (hi p0 hp0).applyTypeSubst_bool S hS
  | .exit _ _ _ label md _ hl heq => by
    rw [Statement_subst_exit]
    exact .exit _ _ _ _ _ _ hl (TypeScopes.substTys_equiv S heq)
  | .typeDecl _ _ _ _ tc md _ hn' hadd heq => by
    rw [Statement_subst_typeDecl]
    refine .typeDecl _ _ _ _ _ _ _ (fun n hn => ?_) hadd (TypeScopes.substTys_equiv S heq)
    rcases hP n hn with h1 | h2
    · exact hn' n h1
    · exact fun he => hY tc (by simp [Stmt.localTypeDecls]) (he ▸ h2)

/-- **A statement list without calls typed from `ts` to `ts'` is typed with `S` applied**, from
    and to the scopes with `S` applied and between the same contexts, when the range of `S` is
    registered in the context (`StatementWellTyped.subst`). -/
theorem StatementsWellTyped.subst {P P' : Program} {C C' : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : List Statement} (S : Subst)
    (hS : Subst.RangeKnown S C.knownTypes) (hnc : Statements.noCalls ss = true)
    {Y : String → Prop}
    (hP : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type ∨ Y n.name)
    (hY : ∀ tc ∈ Block.localTypeDecls ss, ¬ Y tc.name)
    (h : StatementsWellTyped P C ts L ss C' ts') :
    StatementsWellTyped P' C (ts.substTys S) L (ss.map (Core.Statement.Statement.subst S)) C'
      (ts'.substTys S) :=
  match h with
  | .nil _ _ _ _ heq => .nil _ _ _ _ (TypeScopes.substTys_equiv S heq)
  | .cons _ _ _ _ _ _ _ s rest hs hr => by
    obtain ⟨hn1, hn2⟩ := noCalls_cons hnc
    exact .cons _ _ _ _ _ _ _ _ _
      (StatementWellTyped.subst S hS hn1
        hP (fun tc htc => hY tc (by simp [Block.localTypeDecls, htc])) hs)
      (StatementsWellTyped.subst S
        (Subst.RangeKnown_mono _ _ S hs.contextExtends.knownTypes hS) hn2
        hP (fun tc htc => hY tc (by simp [Block.localTypeDecls, htc])) hr)

end

/-! ## Control-flow graphs -/

/-- Scopes extending others still do with a substitution applied to both. -/
theorem ScopeExtends.substTys (S : Subst) {ts ts' : TypeScopes} (h : ScopeExtends ts ts') :
    ScopeExtends (ts.substTys S) (ts'.substTys S) := by
  intro x ty hx
  rw [TypeScopes.find?_substTys] at hx ⊢
  obtain ⟨ty0, h0, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [h x ty0 h0]
  rfl

/-- A base command list typed from `ts` to `ts'` is typed with `S` applied to each command, from
    and to the scopes with `S` applied, when the range of `S` is registered in the context. -/
private theorem CmdExtsWellTyped.subst {C : LContext CoreLParams} {P P' : Program}
    {ts ts' : TypeScopes} {cs : List Command} (S : Subst) (hS : Subst.RangeKnown S C.knownTypes)
    (hnc : ∀ c ∈ cs, ∃ c', c = .cmd c') (h : CmdExtsWellTyped C P ts cs ts') :
    CmdExtsWellTyped C P' (ts.substTys S) (cs.map (Core.Statement.Command.subst S))
      (ts'.substTys S) := by
  induction h with
  | nil _ _ heq => exact .nil _ _ (TypeScopes.substTys_equiv S heq)
  | cons _ _ _ c rest hc _ ih =>
    obtain ⟨c', rfl⟩ := hnc c List.mem_cons_self
    cases hc with
    | cmd _ _ hc' =>
      exact .cons _ _ _ _ _ (.cmd _ _ _ (hc'.subst S hS))
        (ih fun d hd => hnc d (List.mem_cons_of_mem _ hd))

/-- **A typed control-flow graph without calls stays typed with `S` applied to its commands,
    guards and loop invariants** (`DetCFG.mapCmdsGuards`), from the body scopes and the block
    scopes with `S` applied, when the range of `S` is registered in the context. -/
theorem CFGWellTypedWith.subst {P P' : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {g : DetCFG} {R : String → Prop} {Γ : String → TypeScopes} (S : Subst)
    (hS : Subst.RangeKnown S C.knownTypes)
    (hnc : ∀ t b, g.blocks.lookup t = some b → ∀ c ∈ b.cmds, ∃ c', c = .cmd c')
    (h : CFGWellTypedWith P C ts g R Γ) :
    CFGWellTypedWith P' C (ts.substTys S)
      (DetCFG.mapCmdsGuards g (Core.Statement.Command.subst S) (LExpr.applyTypeSubst · S)) R
      (fun t => (Γ t).substTys S) := by
  have hlk := DetCFG.lookup_mapCmdsGuards g (Core.Statement.Command.subst S)
    (LExpr.applyTypeSubst · S)
  have hdef : HasVarsImp.definedVars (P := Expression)
      (DetCFG.mapCmdsGuards g (Core.Statement.Command.subst S) (LExpr.applyTypeSubst · S)) false =
      HasVarsImp.definedVars (P := Expression) g false := by
    obtain ⟨entry, blocks⟩ := g
    simp only [DetCFG.mapCmdsGuards, HasVarsImp.definedVars, List.flatMap_map]
    congr 1; funext lb
    congr 1; funext c
    exact Command.definedVars_subst S c
  refine
    { entryReachable := h.entryReachable
      entryScope := h.entryScope.substTys S
      scopesKeepBody := fun t ht => (h.scopesKeepBody t ht).substTys S
      blocksTyped := fun t b' ht hb' => ?_
      labelsNodup := ?_
      scopesBounded := fun t ht x ty hx => ?_
      othersTyped := fun t b' ht hb' => ?_
      invariantsTyped := fun t b' hb' e he => ?_
      metadataKnown := fun t b' hb' e he => ?_
      blocksExist := fun t ht => ?_
      initsOnce := ?_ }
  · rw [hlk] at hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨ts', hcs, htr⟩ := h.blocksTyped t b ht hb
    refine ⟨ts'.substTys S, hcs.subst S hS (hnc t b hb), ?_⟩
    show TransferWellTyped C R _ _ (b.transfer.mapGuard (LExpr.applyTypeSubst · S))
    cases hbt : b.transfer with
    | condGoto p lt lf md =>
      rw [hbt] at htr
      cases htr with
      | condGoto _ _ _ _ hp hlt hlf hextT hextF =>
        exact .condGoto _ lt lf md (hp.applyTypeSubst_bool S hS) hlt hlf (hextT.substTys S)
          (hextF.substTys S)
    | finish md => exact .finish md
  · simpa [DetCFG.mapCmdsGuards, List.map_map, Function.comp_def] using h.labelsNodup
  · rw [TypeScopes.find?_substTys] at hx
    obtain ⟨ty0, h0, rfl⟩ := Option.map_eq_some_iff.mp hx
    rcases h.scopesBounded t ht x ty0 h0 with hts | hd
    · left; rw [TypeScopes.find?_substTys, hts]; rfl
    · right; rw [hdef]; exact hd
  · rw [hlk] at hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨ts', hcs, hg⟩ := h.othersTyped t b ht hb
    refine ⟨ts'.substTys S, hcs.subst S hS (hnc t b hb), fun p lt lf md htr => ?_⟩
    cases hbt : b.transfer with
    | condGoto p0 lt0 lf0 md0 =>
      rw [hbt] at htr
      simp only [DetTransferCmd.mapGuard, DetTransferCmd.condGoto.injEq] at htr
      obtain ⟨rfl, rfl, rfl, rfl⟩ := htr
      exact (hg p0 lt0 lf0 md0 hbt).applyTypeSubst_bool S hS
    | finish md0 => rw [hbt] at htr; cases htr
  · rw [hlk] at hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    simp only [MetaData.loopInvariantValues_mapExprs, List.mem_map] at he
    obtain ⟨v, hv, hve⟩ := he
    cases v with
    | expr e0 =>
      simp only [MetaDataElem.Value.expr.injEq] at hve
      subst hve
      exact ⟨fun ht => ((h.invariantsTyped t b hb e0 hv).1 ht).applyTypeSubst_bool S hS,
        fun ht => ((h.invariantsTyped t b hb e0 hv).2 ht).applyTypeSubst_bool S hS⟩
    | _ => cases hve
  · rw [hlk] at hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    simp only [MetaData.exprs_mapExprs, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨hk, hc⟩ := h.metadataKnown t b hb e0 he0
    refine ⟨?_, fun c hcm => hc c (by rwa [getConsts_applyTypeSubst] at hcm)⟩
    rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType]
    exact hk.replaceUserProvidedType (fun t ht => knownInstance_subst _ S t hS ht)
  · obtain ⟨b, hb⟩ := h.blocksExist t ht
    exact DetCFG.lookup_mapCmdsGuards_isSome hb
  · exact CFGInitsOnce.transfer (DetCFG.jump_mapCmdsGuards _ _ _)
      (DetCFG.lookup_mapCmdsGuards_initVars (Command.definedVars_subst S)) h.initsOnce

end Core.TypeSpec
