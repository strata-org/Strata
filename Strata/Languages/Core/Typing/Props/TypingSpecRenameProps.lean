/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Props.TypingSpecProps
public import Strata.Languages.Core.Typing.Props.StatementTypeProps
public import Strata.DL.Lambda.LExprRenameOps
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.StmtProps
import Strata.Languages.Core.ProcedureProps
import all Strata.Languages.Core.Procedure
import Strata.Util.ListMapProps
import Strata.Languages.Core.ProcedureTypeProps
import Strata.DL.Imperative.MetaDataProps

/-! # Typing with the operators renamed

A pass that renames operators, such as `monomorphizeFunctions`, which sends each operator of a
polymorphic function to the copy of the function at the operator's instance, types the renamed
code in a context whose function table holds, under each new name, a function the operator's
annotation instantiates.

## Key results

- `OpRenOK`: an operator typed by one function table keeps a type, under its new name, in
  another.
- `ContextRen C D`: `D` is `C` with another function table, with the constructors of `C`.
- `ExprWellTyped.renameOpNodes`, `CmdWellTyped.renameOpNodes`,
  `StatementsWellTyped.renameOpNodes`, `CFGWellTypedWith.renameOpNodes`,
  `ProcWellTyped.renameOpNodes`, `FuncWellTyped.renameOpNodes`: typing carries over from `C` to
  `D`, with the operators renamed.
-/

public section

namespace Core.TypeSpec

open Lambda Imperative

/-! ## Contexts and operators -/

/-- **An operator `o` annotated `ty` keeps a type**: when the function table `Fc` types it, the
    table `Fd` holds, under the name `g` gives it, a function whose type scheme `ty`
    instantiates. -/
@[expose] def OpRenOK (g : CoreIdent → Option LMonoTy → CoreIdent)
    (Fc Fd : Lambda.Factory CoreLParams) (o : CoreIdent) (ty : LMonoTy) : Prop :=
  ∀ f xs body, Fc[o.name]? = some f → f.type = .ok (.forAll xs body) →
    (∃ τ, ty = LMonoTy.subst τ body) →
    ∃ f' xs' body', Fd[(g o (some ty)).name]? = some f' ∧ f'.type = .ok (.forAll xs' body') ∧
      ∃ τ', ty = LMonoTy.subst τ' body'

/-- Every operator of `e` keeps a type (`OpRenOK`) when its annotation is an instance of the known
    types `ks`. -/
@[expose] def OpsRenOK (g : CoreIdent → Option LMonoTy → CoreIdent) (ks : Lambda.KnownTypes)
    (Fc Fd : Lambda.Factory CoreLParams) (e : Expression.Expr) : Prop :=
  ∀ o ty, (o, ty) ∈ e.opAnnots → LMonoTy.knownInstance ty ks = true → OpRenOK g Fc Fd o ty

/-- `D` is `C` with another function table, which has every constructor of `C` at its ground
    signatures. -/
structure ContextRen (C D : LContext CoreLParams) : Prop where
  knownTypes : D.knownTypes = C.knownTypes
  datatypes : D.datatypes = C.datatypes
  idents : D.idents = C.idents
  rigidTypeVars : D.rigidTypeVars = C.rigidTypeVars
  /-- Every constructor of `C` at a ground signature is one of `D`. -/
  ctors : ∀ n as s, C.functions.isGroundConstr n as s = true →
    D.functions.isGroundConstr n as s = true

/-- Registering a type in both contexts keeps them related, with the same function tables. -/
theorem ContextRen.addKnownTypeWithError
    {C C' D : LContext CoreLParams} {k : KnownType} {f : Strata.Message} (hD : ContextRen C D)
    (h : C.addKnownTypeWithError k f = .ok C') :
    ∃ D', D.addKnownTypeWithError k f = .ok D' ∧ ContextRen C' D' ∧
      C'.functions = C.functions ∧ D'.functions = D.functions := by
  simp only [LContext.addKnownTypeWithError, bind, Except.bind] at h ⊢
  rw [hD.knownTypes]
  cases hk : C.knownTypes.addWithError k f with
  | error => rw [hk] at h; cases h
  | ok ks =>
    rw [hk] at h
    cases h
    exact ⟨_, rfl, ⟨rfl, hD.datatypes, hD.idents, hD.rigidTypeVars, hD.ctors⟩, rfl, rfl⟩

/-! ## Expressions -/

/-- Renaming the operators keeps an expression's annotations registered, in a related context. -/
theorem AnnotsKnown.renameOpNodes {g : CoreIdent → Option LMonoTy → CoreIdent}
    {C D : LContext CoreLParams} {e : Expression.Expr} (hD : ContextRen C D)
    (h : AnnotsKnown C e) : AnnotsKnown D (e.renameOpNodes g) := by
  refine ⟨fun t ht => ?_, fun o' t ht => ?_⟩
  · rw [LExpr.binderAnnotations_renameOpNodes] at ht
    rw [hD.knownTypes]
    exact h.binder t ht
  · obtain ⟨o, hmem, rfl⟩ := LExpr.mem_opAnnots_renameOpNodes (T := CoreLParams) g ht
    rw [hD.knownTypes]
    exact h.op o t hmem

/-- **A well-typed expression stays well typed with its operators renamed**, in a related
    context, when every annotated operator keeps a type. -/
theorem ExprWellTyped.renameOpNodes {g : CoreIdent → Option LMonoTy → CoreIdent}
    {C D : LContext CoreLParams} {ts : TypeScopes} {e : Expression.Expr} {mty : LMonoTy}
    (hD : ContextRen C D) (hops : OpsRenOK g C.knownTypes C.functions D.functions e)
    (h : ExprWellTyped C ts e mty) : ExprWellTyped D ts (e.renameOpNodes g) mty := by
  obtain ⟨hty, hknown, hagree⟩ := h
  refine ⟨LExpr.HasTypeA_renameOpNodes g hty, hknown.renameOpNodes hD,
    ⟨fun x ann hx => ?_, fun o' ty ho => ?_, fun o' ho => ?_, fun c hc => ?_⟩⟩
  · rw [LExpr.freeVars_renameOpNodes] at hx
    exact hagree.fvarsDeclared x ann hx
  · obtain ⟨o, hmem, rfl⟩ := LExpr.mem_opAnnots_renameOpNodes (T := CoreLParams) g ho
    obtain ⟨f, xs, body, hf, hft, hsub⟩ := hagree.opsInstantiate o ty hmem
    exact hops o ty hmem (hknown.op o ty hmem) f xs body hf hft hsub
  · obtain ⟨ty, hann'⟩ := LExpr.exists_opAnnots_of_HasTypeA
      (LExpr.HasTypeA_renameOpNodes g hty) o' ho
    obtain ⟨o, hann, rfl⟩ := LExpr.mem_opAnnots_renameOpNodes (T := CoreLParams) g hann'
    obtain ⟨f, xs, body, hf, hft, hsub⟩ := hagree.opsInstantiate o ty hann
    obtain ⟨f', xs', body', hf', -⟩ :=
      hops o ty hann (hknown.op o ty hann) f xs body hf hft hsub
    rw [hf']; rfl
  · rw [LExpr.getConsts_renameOpNodes] at hc
    exact LConst.ctorsIn_mono hD.ctors c (hagree.ctorsKnown c hc)

/-! ## Commands -/

/-- Renaming the operators keeps the free variables of an expression. -/
private theorem getFvars_renameOpNodes (g : CoreIdent → Option LMonoTy → CoreIdent)
    (e : Expression.Expr) :
    HasFvars.getFvars (P := Expression) (e.renameOpNodes g) = HasFvars.getFvars e :=
  LExpr.getVars_renameOpNodes g e

/-- **A command typed from `ts` to `ts'` stays typed with its operators renamed**, in a related
    context, when every annotated operator of its expressions keeps a type. -/
theorem CmdWellTyped.renameOpNodes {g : CoreIdent → Option LMonoTy → CoreIdent}
    {C D : LContext CoreLParams} {P' : Program} {ts ts' : TypeScopes} {c : Cmd Expression}
    (hD : ContextRen C D)
    (hops : ∀ e ∈ Statement.collectExprs (.cmd (.cmd c)),
      OpsRenOK g C.knownTypes C.functions D.functions e)
    (h : CmdWellTyped C ts c ts') :
    CmdExtWellTyped D P' ts (Command.mapExpr (·.renameOpNodes g) (.cmd c)) ts' := by
  cases h with
  | init_det x xty e mty md _ hf hnfv hxty hwk hexpr heq =>
    exact .cmd _ _ _ (.init_det _ x _ _ mty md _ hf (by rwa [getFvars_renameOpNodes]) hxty
      (by unfold LContext.WellKindedTy; rw [hD.knownTypes]; exact hwk)
      (hexpr.renameOpNodes hD (hops e (by simp [ExprOrNondet.toList]))) heq)
  | init_nondet x xty mty md _ hf hxty hwk heq =>
    exact .cmd _ _ _ (.init_nondet _ x _ mty md _ hf hxty
      (by unfold LContext.WellKindedTy; rw [hD.knownTypes]; exact hwk) heq)
  | set_det x mty e md _ hf hexpr heq =>
    exact .cmd _ _ _ (.set_det _ x mty _ md _ hf
      (hexpr.renameOpNodes hD (hops e (by simp [ExprOrNondet.toList]))) heq)
  | set_nondet x mty md _ hf heq => exact .cmd _ _ _ (.set_nondet _ x mty md _ hf heq)
  | assert l e md _ hexpr heq =>
    exact .cmd _ _ _ (.assert _ l _ md _ (hexpr.renameOpNodes hD (hops e (by simp))) heq)
  | assume l e md _ hexpr heq =>
    exact .cmd _ _ _ (.assume _ l _ md _ (hexpr.renameOpNodes hD (hops e (by simp))) heq)
  | cover l e md _ hexpr heq =>
    exact .cmd _ _ _ (.cover _ l _ md _ (hexpr.renameOpNodes hD (hops e (by simp))) heq)

/-! ## Statements -/

mutual

/-- **A statement without calls stays typed with its operators renamed**
    (`Statement.mapExprs`), in a related context, ending in a related context with the same
    function tables and known types, when every annotated operator of its expressions keeps a
    type and it declares no local type. -/
theorem StatementWellTyped.renameOpNodes {g : CoreIdent → Option LMonoTy → CoreIdent}
    {P P' : Program} {C C' D : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
    {s : Statement} (hD : ContextRen C D) (hnc : Statement.noCalls s = true)
    (hops : ∀ e ∈ Statement.collectExprs s, OpsRenOK g C.knownTypes C.functions D.functions e)
    (hlt : Stmt.localTypeDecls s = [])
    (h : StatementWellTyped P C ts L s C' ts') :
    ∃ D', StatementWellTyped P' D ts L (Statement.mapExprs (·.renameOpNodes g) s) D' ts' ∧
      ContextRen C' D' ∧ C'.functions = C.functions ∧ D'.functions = D.functions ∧
      C'.knownTypes = C.knownTypes :=
  match h with
  | .cmd _ _ _ c _ hc => by
    obtain ⟨c', rfl⟩ := exists_baseCmd_of_noCalls hnc
    cases hc with
    | cmd _ _ hc' =>
      refine ⟨D, ?_, hD, rfl, rfl, rfl⟩
      simp only [Statement.mapExprs, Stmt.mapExpr]
      exact .cmd _ _ _ _ _ (hc'.renameOpNodes hD (fun e he => hops e he))
  | .block _ _ _ _ _ label body md _ hl hb heq => by
    obtain ⟨_, hb', -, -, -, -⟩ := StatementsWellTyped.renameOpNodes hD (noCalls_block hnc)
      (fun e he => hops e (by simpa using he)) (Stmt.localTypeDecls_block hlt) hb
    refine ⟨D, ?_, hD, rfl, rfl, rfl⟩
    simp only [Statement.mapExprs, Stmt.mapExpr]
    rw [← Statements.mapExprs_eq_block]
    exact .block _ _ _ _ _ _ _ _ _ hl hb' heq
  | .ite_det _ _ _ _ _ _ _ cond thenb elseb md _ hc ht he heq => by
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    obtain ⟨hlt1, hlt2⟩ := Stmt.localTypeDecls_ite hlt
    obtain ⟨_, ht', -, -, -, -⟩ := StatementsWellTyped.renameOpNodes hD hnt
      (fun e he => hops e (by simp [he])) hlt1 ht
    obtain ⟨_, he', -, -, -, -⟩ := StatementsWellTyped.renameOpNodes hD hne
      (fun e he => hops e (by simp [he])) hlt2 he
    refine ⟨D, ?_, hD, rfl, rfl, rfl⟩
    simp only [Statement.mapExprs, Stmt.mapExpr]
    rw [← Statements.mapExprs_eq_block, ← Statements.mapExprs_eq_block]
    exact .ite_det _ _ _ _ _ _ _ _ _ _ _ _
      (hc.renameOpNodes hD (hops cond (by simp [ExprOrNondet.toList]))) ht' he' heq
  | .ite_nondet _ _ _ _ _ _ _ thenb elseb md _ ht he heq => by
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    obtain ⟨hlt1, hlt2⟩ := Stmt.localTypeDecls_ite hlt
    obtain ⟨_, ht', -, -, -, -⟩ := StatementsWellTyped.renameOpNodes hD hnt
      (fun e he => hops e (by simp [he])) hlt1 ht
    obtain ⟨_, he', -, -, -, -⟩ := StatementsWellTyped.renameOpNodes hD hne
      (fun e he => hops e (by simp [he])) hlt2 he
    refine ⟨D, ?_, hD, rfl, rfl, rfl⟩
    simp only [Statement.mapExprs, Stmt.mapExpr]
    rw [← Statements.mapExprs_eq_block, ← Statements.mapExprs_eq_block]
    exact .ite_nondet _ _ _ _ _ _ _ _ _ _ _ ht' he' heq
  | .loop _ _ _ _ _ guard measure invariants body md _ hg hm hi hb heq => by
    obtain ⟨_, hb', -, -, -, -⟩ := StatementsWellTyped.renameOpNodes hD (noCalls_loop hnc)
      (fun e he => hops e (by simp [he])) (Stmt.localTypeDecls_loop hlt) hb
    refine ⟨D, ?_, hD, rfl, rfl, rfl⟩
    have hm' : ∀ m, measure.map (·.renameOpNodes g) = some m → ExprWellTyped D ts m .int := by
      intro m hm'
      obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.mp hm'
      exact (hm m0 hm0).renameOpNodes hD (hops m0 (by simp [hm0]))
    have hi' : ∀ p ∈ invariants.map (fun (l, e) => (l, e.renameOpNodes g)),
        ExprWellTyped D ts p.2 .bool := by
      intro p hp
      obtain ⟨⟨l, e⟩, hpe, rfl⟩ := List.mem_map.mp hp
      have hmem : e ∈ Statement.collectExprs (.loop guard measure invariants body md) := by
        simp only [Statement.collectExprs_loop, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨(l, e), hpe, rfl⟩)
      exact (hi (l, e) hpe).renameOpNodes hD (hops e hmem)
    rw [Statements.mapExprs_eq_block] at hb'
    cases guard with
    | det e =>
      simp only [Statement.mapExprs, Stmt.mapExpr]
      refine .loop _ _ _ _ _ _ _ _ _ _ _ (fun g' hg' => ?_) hm' hi' hb' heq
      cases hg'
      exact (hg e rfl).renameOpNodes hD (hops e (by simp [ExprOrNondet.toList]))
    | nondet =>
      simp only [Statement.mapExprs, Stmt.mapExpr]
      exact .loop _ _ _ _ _ _ _ _ _ _ _ (fun _ h => by cases h) hm' hi' hb' heq
  | .exit _ _ _ label md _ hl heq => by
    refine ⟨D, ?_, hD, rfl, rfl, rfl⟩
    simp only [Statement.mapExprs, Stmt.mapExpr]
    exact .exit _ _ _ _ _ _ hl heq
  | .typeDecl _ _ _ _ tc md _ _ _ _ => by
    exact absurd hlt (by simp [Stmt.localTypeDecls])

/-- **A statement list without calls stays typed with its operators renamed**
    (`StatementWellTyped.renameOpNodes`). -/
theorem StatementsWellTyped.renameOpNodes {g : CoreIdent → Option LMonoTy → CoreIdent}
    {P P' : Program} {C C' D : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
    {ss : List Statement} (hD : ContextRen C D) (hnc : Statements.noCalls ss = true)
    (hops : ∀ e ∈ Statements.collectExprs ss, OpsRenOK g C.knownTypes C.functions D.functions e)
    (hlt : Block.localTypeDecls ss = [])
    (h : StatementsWellTyped P C ts L ss C' ts') :
    ∃ D', StatementsWellTyped P' D ts L (Statements.mapExprs (·.renameOpNodes g) ss) D' ts' ∧
      ContextRen C' D' ∧ C'.functions = C.functions ∧ D'.functions = D.functions ∧
      C'.knownTypes = C.knownTypes :=
  match h with
  | .nil _ _ _ _ heq => ⟨D, .nil _ _ _ _ heq, hD, rfl, rfl, rfl⟩
  | .cons _ _ _ _ _ _ _ s rest hs hr => by
    obtain ⟨hn1, hn2⟩ := noCalls_cons hnc
    have hlt' : Stmt.localTypeDecls s ++ Block.localTypeDecls rest = [] := by
      rw [Block.localTypeDecls] at hlt; exact hlt
    obtain ⟨hlt1, hlt2⟩ := List.append_eq_nil_iff.mp hlt'
    obtain ⟨D1, hs', hD1, hC1, hD1f, hK1⟩ := StatementWellTyped.renameOpNodes hD hn1
      (fun e he => hops e (by simp [he])) hlt1 hs
    obtain ⟨D2, hr', hD2, hC2, hD2f, hK2⟩ := StatementsWellTyped.renameOpNodes hD1 hn2
      (fun e he => by
        rw [hC1, hD1f, hK1]
        exact hops e (by simp [he])) hlt2 hr
    exact ⟨D2, .cons _ _ _ _ _ _ _ _ _ hs' hr', hD2, hC2.trans hC1, hD2f.trans hD1f,
      hK2.trans hK1⟩

end

/-! ## Control-flow graphs -/

/-- A command list without calls typed from `ts` to `ts'` stays typed with its operators renamed,
    in a related context, when every annotated operator of its expressions keeps a type. -/
private theorem CmdExtsWellTyped.renameOpNodes {g : CoreIdent → Option LMonoTy → CoreIdent}
    {C D : LContext CoreLParams} {P P' : Program} {ts ts' : TypeScopes} {cs : List Command}
    (hD : ContextRen C D) (hnc : ∀ c ∈ cs, ∃ c', c = .cmd c')
    (hops : ∀ c ∈ cs, ∀ e ∈ Statement.collectExprs (.cmd c),
      OpsRenOK g C.knownTypes C.functions D.functions e)
    (h : CmdExtsWellTyped C P ts cs ts') :
    CmdExtsWellTyped D P' ts (cs.map (Command.mapExpr (·.renameOpNodes g))) ts' := by
  induction h with
  | nil _ _ hEqv => exact .nil _ _ hEqv
  | cons _ _ _ c cs hc _ ih =>
    obtain ⟨c', rfl⟩ := hnc _ List.mem_cons_self
    cases hc with
    | cmd _ _ hc' =>
      exact .cons _ _ _ _ _ (hc'.renameOpNodes hD (hops _ List.mem_cons_self))
        (ih (fun c hc => hnc c (List.mem_cons_of_mem _ hc))
          (fun c hc => hops c (List.mem_cons_of_mem _ hc)))

/-- **A typed control-flow graph without calls stays typed with its operators renamed** in its
    commands, guards and block metadata (`DetCFG.mapCmdsGuards`), in a related context, when every
    annotated operator of those expressions keeps a type. -/
theorem CFGWellTypedWith.renameOpNodes {g : CoreIdent → Option LMonoTy → CoreIdent}
    {P P' : Program} {C D : LContext CoreLParams} {ts : TypeScopes}
    {G : DetCFG} {R : String → Prop} {Γ : String → TypeScopes} (hD : ContextRen C D)
    (hnc : ∀ t b, G.blocks.lookup t = some b → ∀ c ∈ b.cmds, ∃ c', c = .cmd c')
    (hcmd : ∀ t b, G.blocks.lookup t = some b → ∀ c ∈ b.cmds,
      ∀ e ∈ Statement.collectExprs (.cmd c), OpsRenOK g C.knownTypes C.functions D.functions e)
    (hguard : ∀ t b, G.blocks.lookup t = some b → ∀ p lt lf md, b.transfer = .condGoto p lt lf md →
      OpsRenOK g C.knownTypes C.functions D.functions p)
    (hmd : ∀ t b, G.blocks.lookup t = some b → ∀ e ∈ b.md.exprs,
      OpsRenOK g C.knownTypes C.functions D.functions e)
    (h : CFGWellTypedWith P C ts G R Γ) :
    CFGWellTypedWith P' D ts
      (DetCFG.mapCmdsGuards G (Command.mapExpr (·.renameOpNodes g)) (·.renameOpNodes g)) R Γ := by
  have hlk := DetCFG.lookup_mapCmdsGuards G (Command.mapExpr (·.renameOpNodes g))
    (·.renameOpNodes g)
  have hdv : ∀ c : Command, Command.definedVars (Command.mapExpr (·.renameOpNodes g) c) =
      Command.definedVars c := fun c => by
    rw [Command.mapExpr_eq_mapCmdWith]; exact Command.definedVars_mapCmdWith _ _ c
  have hdef : HasVarsImp.definedVars (P := Expression)
      (DetCFG.mapCmdsGuards G (Command.mapExpr (·.renameOpNodes g)) (·.renameOpNodes g)) false =
      HasVarsImp.definedVars (P := Expression) G false := by
    have hc : Command.mapExpr (·.renameOpNodes g) = mapCmdWith (·.renameOpNodes g) id :=
      funext (Command.mapExpr_eq_mapCmdWith _)
    rw [hc]
    exact (DetCFG.vars_mapCmdsGuards_mapCmdWith G id (LExpr.getVars_renameOpNodes g)).2.2
  refine
    { entryReachable := h.entryReachable
      entryScope := h.entryScope
      scopesKeepBody := h.scopesKeepBody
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
    refine ⟨ts', hcs.renameOpNodes hD (hnc t b hb) (hcmd t b hb), ?_⟩
    show TransferWellTyped D R Γ ts' (b.transfer.mapGuard (·.renameOpNodes g))
    cases hbt : b.transfer with
    | condGoto p lt lf md =>
      rw [hbt] at htr
      cases htr with
      | condGoto _ _ _ _ hp hlt hlf hextT hextF =>
        exact .condGoto _ lt lf md (hp.renameOpNodes hD (hguard t b hb p lt lf md hbt)) hlt hlf
          hextT hextF
    | finish md => exact .finish md
  · simpa [DetCFG.mapCmdsGuards, List.map_map, Function.comp_def] using h.labelsNodup
  · rcases h.scopesBounded t ht x ty hx with hts | hd
    · exact .inl hts
    · right; rw [hdef]; exact hd
  · rw [hlk] at hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨ts', hcs, hg⟩ := h.othersTyped t b ht hb
    refine ⟨ts', hcs.renameOpNodes hD (hnc t b hb) (hcmd t b hb), fun p lt lf md htr => ?_⟩
    cases hbt : b.transfer with
    | condGoto p0 lt0 lf0 md0 =>
      rw [hbt] at htr
      simp only [DetTransferCmd.mapGuard, DetTransferCmd.condGoto.injEq] at htr
      obtain ⟨rfl, rfl, rfl, rfl⟩ := htr
      exact (hg p0 lt0 lf0 md0 hbt).renameOpNodes hD (hguard t b hb p0 lt0 lf0 md0 hbt)
    | finish md0 => rw [hbt] at htr; cases htr
  · rw [hlk] at hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    simp only [MetaData.loopInvariantValues_mapExprs, List.mem_map] at he
    obtain ⟨v, hv, hve⟩ := he
    cases v with
    | expr e0 =>
      simp only [MetaDataElem.Value.expr.injEq] at hve
      subst hve
      have hop := hmd t b hb e0 (MetaData.mem_exprs_of_loopInvariant hv)
      exact ⟨fun ht => ((h.invariantsTyped t b hb e0 hv).1 ht).renameOpNodes hD hop,
        fun ht => ((h.invariantsTyped t b hb e0 hv).2 ht).renameOpNodes hD hop⟩
    | _ => cases hve
  · rw [hlk] at hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    simp only [MetaData.exprs_mapExprs, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨hk, hc⟩ := h.metadataKnown t b hb e0 he0
    refine ⟨hk.renameOpNodes hD, fun c hcm => ?_⟩
    rw [LExpr.getConsts_renameOpNodes] at hcm
    exact LConst.ctorsIn_mono hD.ctors c (hc c hcm)
  · obtain ⟨b, hb⟩ := h.blocksExist t ht
    exact DetCFG.lookup_mapCmdsGuards_isSome hb
  · exact CFGInitsOnce.transfer (DetCFG.jump_mapCmdsGuards _ _ _)
      (DetCFG.lookup_mapCmdsGuards_initVars hdv) h.initsOnce

/-! ## Procedures and functions -/

/-- Renaming the operators of a statement list keeps the variables it modifies and defines. -/
private theorem vars_mapExprs_renameOpNodes (g : CoreIdent → Option LMonoTy → CoreIdent)
    (ss : List Statement) :
    Block.modifiedVars (Statements.mapExprs (·.renameOpNodes g) ss) = Block.modifiedVars ss ∧
      ∀ b, Block.definedVars (Statements.mapExprs (·.renameOpNodes g) ss) b =
        Block.definedVars ss b := by
  have hc : Command.mapExpr (·.renameOpNodes g) = mapCmdWith (·.renameOpNodes g) id :=
    funext (Command.mapExpr_eq_mapCmdWith _)
  rw [Statements.mapExprs_eq_block, hc]
  exact ⟨Block.modifiedVars_mapExpr_mapCmdWith _ _ ss, Block.definedVars_mapExpr_mapCmdWith _ _ ss⟩

/-- **A procedure without calls stays typed with its operators renamed**
    (`Procedure.mapAllExprs`, control-flow graph bodies included), in a related context, when
    every annotated operator of its conditions and body keeps a type and the body declares no
    local type. -/
theorem ProcWellTyped.renameOpNodes {g : CoreIdent → Option LMonoTy → CoreIdent}
    {P P' : Program} {C D : LContext CoreLParams} {ts : TypeScopes} {proc : Procedure}
    (hD : ContextRen C D)
    (hncs : ∀ ss o, proc.body = .structured ss o → Statements.noCalls ss = true)
    (hncc : ∀ G o, proc.body = .cfg G o → ∀ t b, G.blocks.lookup t = some b →
      ∀ c ∈ b.cmds, ∃ c', c = .cmd c')
    (hpre : ∀ c ∈ proc.spec.preconditions.values,
      OpsRenOK g C.knownTypes C.functions D.functions c.expr)
    (hpost : ∀ c ∈ proc.spec.postconditions.values,
      OpsRenOK g C.knownTypes C.functions D.functions c.expr)
    (hbody : ∀ ss o, proc.body = .structured ss o → ∀ e ∈ Statements.collectExprs ss,
      OpsRenOK g C.knownTypes C.functions D.functions e)
    (hcfg : ∀ G o, proc.body = .cfg G o → ∀ t b, G.blocks.lookup t = some b →
      (∀ c ∈ b.cmds, ∀ e ∈ Statement.collectExprs (.cmd c),
        OpsRenOK g C.knownTypes C.functions D.functions e) ∧
      (∀ p lt lf md, b.transfer = .condGoto p lt lf md →
        OpsRenOK g C.knownTypes C.functions D.functions p) ∧
      ∀ e ∈ b.md.exprs, OpsRenOK g C.knownTypes C.functions D.functions e)
    (hlt : ∀ ss o, proc.body = .structured ss o → Block.localTypeDecls ss = [])
    (h : ProcWellTyped P C ts proc) :
    ProcWellTyped P' D ts (proc.mapAllExprs (·.renameOpNodes g)) := by
  have hvals : ∀ cs : ListMap CoreLabel Procedure.Check,
      ListMap.values (List.map (fun p => (p.1,
        (⟨p.2.expr.renameOpNodes g, p.2.attr, p.2.md⟩ : Procedure.Check))) cs) =
      cs.values.map fun c => (⟨c.expr.renameOpNodes g, c.attr, c.md⟩ : Procedure.Check) :=
    fun cs => ListMap.values_map_snd cs
      (fun c => (⟨c.expr.renameOpNodes g, c.attr, c.md⟩ : Procedure.Check))
  have hc : Command.mapExpr (·.renameOpNodes g) = mapCmdWith (·.renameOpNodes g) id :=
    funext (Command.mapExpr_eq_mapCmdWith _)
  refine ⟨h.inputsNodup, h.outputsNodup, h.oldNamesFresh, h.inoutTypesEqual, h.typeArgsNodup,
    h.noUndeclaredVars, fun v hv => ?_, fun ty hty => ?_, fun v hv => ?_, fun c hc => ?_,
    fun c hc => ?_, ?_⟩
  · rw [Procedure.procCollect_mapAllExprs (annotTyVars_renameOpNodes g)] at hv
    exact h.annotTyVarsBound v hv
  · unfold LContext.WellKindedTy; rw [hD.knownTypes]; exact h.signatureWellKinded ty hty
  · have hm := h.modRights v
    simp only [Procedure.mapAllExprs, Procedure.mapExprs] at hv ⊢
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hv hm
      obtain ⟨h1, h2⟩ := vars_mapExprs_renameOpNodes g ss
      simp only [HasVarsImp.modifiedVars, HasVarsImp.definedVars] at hv hm ⊢
      rw [h2]
      exact hm (by rw [← h1]; exact hv)
    | cfg G o =>
      rw [hb] at hv hm
      obtain ⟨-, h1, h2⟩ :=
        DetCFG.vars_mapCmdsGuards_mapCmdWith G id (LExpr.getVars_renameOpNodes g)
      rw [hc] at hv ⊢
      simp only [HasVarsImp.modifiedVars, HasVarsImp.definedVars] at hv hm h1 h2 ⊢
      rw [h2]
      exact hm (by rw [← h1]; exact hv)
    | abstract => rw [hb] at hv; simp [HasVarsImp.modifiedVars] at hv
  · simp only [Procedure.mapAllExprs, Procedure.mapExprs, hvals, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    exact (h.preconditionsTyped c0 hc0).renameOpNodes hD (hpre c0 hc0)
  · simp only [Procedure.mapAllExprs, Procedure.mapExprs, hvals, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    exact (h.postconditionsTyped c0 hc0).renameOpNodes hD (hpost c0 hc0)
  · have hbt := h.bodyTyped
    simp only [Procedure.mapAllExprs, Procedure.mapExprs]
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hbt
      cases hbt with
      | structured _ _ _ _ hss =>
        obtain ⟨_, hss', -⟩ := hss.renameOpNodes hD (hncs ss o hb) (hbody ss o hb) (hlt ss o hb)
        exact .structured _ _ _ _ hss'
    | cfg G o =>
      rw [hb] at hbt
      cases hbt with
      | cfg _ R Γ _ hg =>
        exact .cfg _ R Γ _ (hg.renameOpNodes hD (hncc G o hb)
          (fun t b hlk => (hcfg G o hb t b hlk).1) (fun t b hlk => (hcfg G o hb t b hlk).2.1)
          (fun t b hlk => (hcfg G o hb t b hlk).2.2))
    | abstract => exact .abstract

/-- **A function stays typed with the operators of its expressions renamed**, in a related
    context, when every annotated operator of its expressions keeps a type. -/
theorem FuncWellTyped.renameOpNodes {g : CoreIdent → Option LMonoTy → CoreIdent}
    {C D : LContext CoreLParams} {ts : TypeScopes} {func : Function} (hD : ContextRen C D)
    (hops : ∀ e ∈ func.exprs, OpsRenOK g C.knownTypes C.functions D.functions e)
    (h : FuncWellTyped C ts func) :
    FuncWellTyped D ts { func with
      body := func.body.map (·.renameOpNodes g)
      axioms := func.axioms.map (·.renameOpNodes g)
      preconditions := func.preconditions.map
        (fun pc => { pc with expr := pc.expr.renameOpNodes g })
      measure := func.measure.map (·.renameOpNodes g) } where
  inputsNodup := h.inputsNodup
  typeArgsNodup := h.typeArgsNodup
  noUndeclaredVars := h.noUndeclaredVars
  typeArgsInSignature := h.typeArgsInSignature
  signatureWellKinded ty hty := by
    unfold LContext.WellKindedTy; rw [hD.knownTypes]; exact h.signatureWellKinded ty hty
  bodyTyped b hb := by
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact (h.bodyTyped b0 hb0).renameOpNodes hD (hops b0 (by simp [Strata.DL.Util.Func.exprs, hb0]))
  measureOnlyRecursive hr := by
    simp only [h.measureOnlyRecursive hr, Option.map_none]
  measureTyped m hm := by
    obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.mp hm
    have hmt := h.measureTyped m0 hm0
    have hop := hops m0 (by simp [Strata.DL.Util.Func.exprs, hm0])
    cases m0 with
    | fvar md x ty =>
      obtain ⟨ty', hfind, hor⟩ := hmt
      refine ⟨ty', hfind, ?_⟩
      rcases hor with hint | ⟨n, args, hty, hdt, he⟩
      · exact .inl (hint.renameOpNodes hD hop)
      · exact .inr ⟨n, args, hty, by rw [hD.datatypes]; exact hdt, he.renameOpNodes hD hop⟩
    | _ => exact hmt.renameOpNodes hD hop
  preconditionsTyped p hp := by
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
    exact (h.preconditionsTyped p0 hp0).renameOpNodes hD
      (hops p0.expr (by
        simp only [Strata.DL.Util.Func.exprs, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨p0, hp0, rfl⟩)))
  axiomsTyped ax hax := by
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hax
    exact (h.axiomsTyped a0 ha0).renameOpNodes hD
      (hops a0 (by simp [Strata.DL.Util.Func.exprs, ha0]))
  annotsScoped e he v hv := by
    have hex : ∀ e ∈ Strata.DL.Util.Func.exprs { func with
        body := func.body.map (·.renameOpNodes g)
        axioms := func.axioms.map (·.renameOpNodes g)
        preconditions := func.preconditions.map
          (fun pc => { pc with expr := pc.expr.renameOpNodes g })
        measure := func.measure.map (·.renameOpNodes g) },
        ∃ e0 ∈ Strata.DL.Util.Func.exprs func, e = e0.renameOpNodes g := by
      intro e he
      simp only [Strata.DL.Util.Func.exprs, List.mem_append, List.mem_map] at he ⊢
      rcases he with ((hb | ⟨a, ha, rfl⟩) | ⟨p, ⟨p0, hp0, rfl⟩, rfl⟩) | hm
      · cases hfb : func.body with
        | none => simp [hfb] at hb
        | some b0 =>
          simp only [hfb, Option.map_some, Option.toList_some, List.mem_singleton] at hb
          exact ⟨b0, by simp, hb⟩
      · exact ⟨a, by simp [ha], rfl⟩
      · exact ⟨p0.expr, Or.inl (Or.inr ⟨p0, hp0, rfl⟩), rfl⟩
      · cases hfm : func.measure with
        | none => simp [hfm] at hm
        | some m0 =>
          simp only [hfm, Option.map_some, Option.toList_some, List.mem_singleton] at hm
          exact ⟨m0, by simp, hm⟩
    obtain ⟨e0, he0, rfl⟩ := hex e he
    rw [annotTyVars_renameOpNodes] at hv
    exact h.annotsScoped e0 he0 v hv
  notConstr := h.notConstr

end Core.TypeSpec

end -- public section
