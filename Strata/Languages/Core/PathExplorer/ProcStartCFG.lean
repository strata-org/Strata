/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.OverapproxProc
public import Strata.Languages.Core.PathExplorer.OblEnd
public import Strata.Transform.ContextualRewrite
public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Languages.Core.PathExplorer.TreeRun.CFG
public import Strata.Languages.Core.PathExplorer.Typing.CFG
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerFresh
import Strata.Languages.Core.PathExplorer.TreeRun.Names
import Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.Languages.Core.PathExplorer.TreeRun.Structured
import Strata.Languages.Core.PathExplorer.TreeRun.CFG
import Strata.Languages.Core.PathExplorer.Typing.CFG
import all Strata.Languages.Core.PathExplorer.Typing.Core
import Strata.Languages.Core.PathExplorer.Typing.LoopAny
import all Strata.Languages.Core.PathExplorer.RefSemWellTypedAnn
import all Strata.Languages.Core.PathExplorer.PhaseRun
import all Strata.Languages.Core.PathExplorer.ProcStart
import Strata.Transform.PassiveVCGenCoreProgramProps
import Strata.Transform.ContextualRewriteProps
import Strata.Languages.Core.PathExplorerProps
import Strata.DL.Imperative.CFGProps
import Strata.DL.Imperative.BasicBlockProps
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Util.NameProofs

/-! # The tree of the symexec phase's run of a CFG procedure

For a procedure `q` with a CFG body `g`: the CFG the path explorer runs (`wrapProcCFG`, whose
precondition assumes are `PassiveVC.requiresAssumes`, `procPres_eq`, and whose expressions
`mem_cfgExprs_wrapProcCFG` lists), the reference configuration a run of it starts from
(`cfgEntryConfig`), and what the CFG proofs ask of `q` and `g` (`CFGScopes`, `ProcSpecTyped`, and
`CFGSnapshotsTyped`, which `CFGScopes` gives).
Then the facts of the tree of the symexec phase's run of `q` that the obligation procedure rests on
(`symExecProc_tree_cfg`): under any merge policy, the tree is shaped, scoped and typed, with typed
definitions. Last, the wrapped CFG is well typed (`wrapCFG_wellTyped`, `wrapProcCFG_wellTyped`), for
a well-typed procedure in one context shared by its body and contract
(`wrapProcCFG_wellTyped_of_proc`).

What the explorer's run needs of the wrapped CFG `W` (`wrapProcCFG q g`: an entry block of
the precondition assumes, `g`'s blocks with each `finish` a jump to an exit block, and the exit
block of the postcondition checks) comes from three sources:
* the passive VC generator's single typing of `PassiveVC.verifyCFG q g` (`CFGPre`), which holds
  `g`'s commands, the parameters' declarations and the precondition assumes: their reads are
  annotated and their declarations ground;
* the type checker's per-block scopes of `g` (`CFGScopes`): `g`'s conditional jumps are typed,
  its entry is a block, and its commands keep the path's stores typed (`CFGScoped`);
* the typing of `q`'s postconditions (`ProcSpecTyped`): the checked ones annotate every free
  variable (`ProcSpecTyped.ensuresAnn`); `verifyCFG` holds them only when some block of `g`
  returns.

The proofs reuse private lemmas of the structured proofs through `import all` of `ProcStart`,
`TreeRun.Structured`, `PhaseRun` and `RefSemWellTypedAnn` (the start store's typing, the typing
of the run's nodes, the phase's tree facts, the annotations of typed statements): they are
statements about steps of those proofs, kept private there.
-/

namespace Core.SymExec

open Imperative Lambda
open Strata.Util (HMaps)

public section

/-! ## The wrapped CFG of a procedure -/

/-- The CFG the path explorer runs for a procedure `p` with the CFG body `g`: `g` wrapped in
    `p`'s precondition assumes and postcondition checks (`wrapCFG`), as `cfgProcStart` starts. -/
@[expose] def wrapProcCFG (p : Procedure) (g : Core.DetCFG) : Core.DetCFG :=
  wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)

/-- The precondition assumes of `q` (`procPres`) are those of `PassiveVC.requiresAssumes`. -/
theorem procPres_eq (q : Procedure) :
    (procPres q).map CmdExt.cmd = PassiveVC.requiresAssumes q.spec := by
  rw [PassiveVC.requiresAssumes_eq]
  simp only [procPres, Check.assumes, List.map_map]
  rfl

/-- A command of a block of `wrapProcCFG q g` is a precondition assume, a command of a block of
    `g`, or a postcondition check; the guard of a conditional jump of it is `HasBool.tt` or the
    guard of a conditional jump of a block of `g`. -/
private theorem mem_wrapProcCFG {q : Procedure} {g : Core.DetCFG}
    {lb : String × BasicBlock String Command Expression} (h : lb ∈ (wrapProcCFG q g).blocks) :
    (∀ c ∈ lb.2.cmds, c ∈ (procPres q).map CmdExt.cmd ∨ (∃ lb0 ∈ g.blocks, c ∈ lb0.2.cmds) ∨
      c ∈ (procPosts q).map CmdExt.cmd) ∧
    ∀ e lt lf md, lb.2.transfer = .condGoto e lt lf md →
      e = HasBool.tt ∨ ∃ lb0 ∈ g.blocks, lb0.2.transfer = .condGoto e lt lf md := by
  rcases mem_wrapCFG h with rfl | ⟨b0, hb0, hcmds, hfin, hgoto⟩ | rfl
  · refine ⟨fun c hc => .inl hc, fun e lt lf md ht => ?_⟩
    simp only [TransferCmd.jump_eq_condGoto, TransferCmd.condGoto.injEq] at ht
    obtain ⟨rfl, -⟩ := ht
    exact .inl rfl
  · refine ⟨fun c hc => .inr (.inl ⟨_, hb0, by rw [hcmds] at hc; exact hc⟩),
      fun e lt lf md ht => ?_⟩
    match ht0 : b0.transfer with
    | .finish md0 =>
      rw [hfin md0 ht0] at ht
      simp only [TransferCmd.jump_eq_condGoto, TransferCmd.condGoto.injEq] at ht
      obtain ⟨rfl, -⟩ := ht
      exact .inl rfl
    | .goto c0 lt0 lf0 md0 =>
      rw [hgoto _ _ _ _ ht0, ht0] at ht
      exact .inr ⟨_, hb0, ht0.trans ht⟩
  · refine ⟨fun c hc => .inr (.inr hc), fun e lt lf md ht => ?_⟩
    simp [TransferCmd.condGoto] at ht

/-- **An expression of the wrapped CFG** `wrapProcCFG q g` (`ContextualRewrite.cfgExprs`) is
    `HasBool.tt`, a precondition, a checked postcondition, or an expression of a command or the
    guard of a conditional jump of a block of `g`. -/
theorem mem_cfgExprs_wrapProcCFG {q : Procedure} {g : Core.DetCFG} {e : Expression.Expr}
    (he : e ∈ ContextualRewrite.cfgExprs (wrapProcCFG q g)) :
    e = HasBool.tt ∨ (∃ x ∈ q.spec.preconditions.toList, e = x.2.expr) ∨
      (∃ x ∈ q.spec.postconditions.toList, x.2.attr = .Default ∧ e = x.2.expr) ∨
      ∃ lb ∈ g.blocks, (∃ c ∈ lb.2.cmds, e ∈ Statement.cmdExprs c) ∨
        ∃ lt lf md, lb.2.transfer = .condGoto e lt lf md := by
  obtain ⟨lb, hlb, he⟩ := ContextualRewrite.of_mem_cfgExprs he
  obtain ⟨hcmds, hgd⟩ := mem_wrapProcCFG hlb
  rcases he with ⟨c, hc, he⟩ | ⟨lt, lf, md, ht⟩
  · rcases hcmds c hc with hc | ⟨lb0, hlb0, hc⟩ | hc
    · rw [procPres_eq, PassiveVC.requiresAssumes_eq] at hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton] at he
      subst he
      exact .inr (.inl ⟨x, hx, rfl⟩)
    · exact .inr (.inr (.inr ⟨lb0, hlb0, .inl ⟨c, hc, he⟩⟩))
    · simp only [procPosts, Check.asserts, List.map_map, List.mem_map] at hc
      obtain ⟨⟨l, chk⟩, hm, rfl⟩ := hc
      cases hattr : chk.attr <;>
        simp only [Statement.cmdExprs, HasPassiveCmds.assume, HasPassiveCmds.check,
          Function.comp_apply, hattr, Cmd.readExprs, List.mem_cons, List.not_mem_nil,
          or_false] at he <;> subst he
      · exact .inl rfl
      · exact .inr (.inr (.inl ⟨(l, chk), hm, hattr, rfl⟩))
  · rcases hgd e lt lf md ht with rfl | ⟨lb0, hlb0, ht0⟩
    · exact .inl rfl
    · exact .inr (.inr (.inr ⟨lb0, hlb0, .inr ⟨lt, lf, md, ht0⟩⟩))

/-- The reference configuration a run of a procedure `p` with the CFG body `g` starts from,
    under the factory `M` with the entry values `ent`: the entry of the wrapped CFG
    (`wrapProcCFG`) in the entry store (`procEntryStore`). -/
@[expose] def cfgEntryConfig (M : ModeledFactory CoreLParams) (p : Procedure) (g : Core.DetCFG)
    (ent : CoreIdent → SemValue) : CFGConfig String Command Expression :=
  .atBlock (wrapProcCFG p g) (wrapProcCFG p g).entry
    { store := procEntryStore p ent, factory := M }

/-- The variables a CFG body `g` of `q` reads are in scope as the type checker scopes them: some
    scopes `Γ` per block type `g` (`TypeSpec.CFGWellTypedWith`) over `q`'s body scopes, in global
    scopes that bind nothing. -/
@[expose] def CFGScopes (q : Procedure) (g : Core.DetCFG) : Prop :=
  ∃ (P : Program) (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes) (R : String → Prop)
    (Γ : String → TypeSpec.TypeScopes), (∀ x, ts.find? x = none) ∧
    TypeSpec.CFGWellTypedWith P C (TypeSpec.procBodyScopes ts q) g R Γ

/-- The labels of a CFG body whose reads are scoped (`CFGScopes`) are distinct. -/
theorem CFGScopes.labelsNodup {q : Procedure} {g : Core.DetCFG} (h : CFGScopes q g) :
    (g.blocks.map (·.1)).Nodup := by
  obtain ⟨_, _, _, _, _, -, hW⟩ := h
  exact hW.labelsNodup

/-- The pre- and postconditions of `q` are typed as the type checker types them
    (`TypeSpec.ProcWellTyped`), over global scopes that bind nothing: each precondition a boolean
    over the inputs, each postcondition a boolean over the inputs, outputs and `old` in-outs. -/
@[expose] def ProcSpecTyped (q : Procedure) : Prop :=
  ∃ (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes), (∀ x, ts.find? x = none) ∧
    (∀ c ∈ q.spec.preconditions.values,
      TypeSpec.ExprWellTyped C (TypeSpec.procInputScopes ts q) c.expr .bool) ∧
    ∀ c ∈ q.spec.postconditions.values,
      TypeSpec.ExprWellTyped C (TypeSpec.procBodyScopes ts q) c.expr .bool

/-- Every command of `g` is kept by `PassiveVC.Command.typeOldSnapshot`. -/
@[expose] def CFGSnapshotsTyped (g : Core.DetCFG) : Prop :=
  ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, PassiveVC.Command.typeOldSnapshot c = c

/-- A command the type checker types has no snapshot read to type: an unannotated variable has
    no type. -/
private theorem typeOldSnapshot_of_wt {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeSpec.TypeScopes} {c : Command} (h : TypeSpec.CmdExtWellTyped C P ts c ts') :
    PassiveVC.Command.typeOldSnapshot c = c := by
  cases h with
  | call => rfl
  | cmd _ _ hc =>
    cases hc with
    | init_det _ _ e _ _ _ _ _ hxty _ hwt _ =>
      subst hxty
      cases e with
      | read m y ty =>
        cases ty with
        | none => cases hwt.1
        | some _ => rfl
      | const | op | bvar | abs | quant | app | ite | eq => rfl
    | init_nondet _ _ _ _ _ _ hxty _ _ => subst hxty; rfl
    | set_det | set_nondet | assert | check | assume | cover => rfl

/-- The commands of a list the type checker types have no snapshot read to type. -/
private theorem typeOldSnapshot_of_cmdsWt {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeSpec.TypeScopes} {cs : List Command}
    (h : TypeSpec.CmdExtsWellTyped C P ts cs ts') :
    ∀ c ∈ cs, PassiveVC.Command.typeOldSnapshot c = c := by
  induction h with
  | nil => intro c hc; cases hc
  | cons _ _ _ c cs hc _ ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact typeOldSnapshot_of_wt hc
    · exact ih d hd

/-- **The commands of a CFG body whose reads are scoped have no snapshot read to type**
    (`CFGScopes`): the type checker types every command of every block. -/
theorem CFGScopes.snapshotsTyped {q : Procedure} {g : Core.DetCFG} (h : CFGScopes q g) :
    CFGSnapshotsTyped g := by
  obtain ⟨_, _, _, R, _, -, hW⟩ := h
  intro lb hlb c hc
  have hl := List.lookup_of_mem_nodup _ hW.labelsNodup _ _ hlb
  by_cases hR : R lb.1
  · obtain ⟨ts', hcs, -⟩ := hW.blocksTyped _ _ hR hl
    exact typeOldSnapshot_of_cmdsWt hcs c hc
  · obtain ⟨ts', hcs, -⟩ := hW.othersTyped _ _ hR hl
    exact typeOldSnapshot_of_cmdsWt hcs c hc

/-- **The checked postconditions of a procedure with typed pre- and postconditions annotate every
    free variable** (`ProcSpecTyped`). -/
theorem ProcSpecTyped.ensuresAnn {q : Procedure} (h : ProcSpecTyped q) :
    ∀ c ∈ PassiveVC.ensuresCmds q.spec, cmdAnn c = true := by
  obtain ⟨_, _, -, -, hpost⟩ := h
  intro c hc
  rw [PassiveVC.ensuresCmds_eq] at hc
  obtain ⟨⟨l, chk⟩, hm, rfl⟩ := List.mem_map.1 hc
  exact (hpost chk (by
    rw [ListMap.values_eq_map_snd]
    exact List.mem_map_of_mem (f := Prod.snd) (List.mem_filter.1 hm).1)).exprAnn

/-! ## Commands of the passive VC generator's source -/

/-- A command whose statement is well typed annotates every free variable and declares a
    ground type. -/
private theorem cmd_text_of_wt {Γ : VarTyping Expression} {c : Command}
    (h : Statements.WellTyped Γ [Stmt.cmd c]) :
    cmdAnn c = true ∧ ∀ x ty e md, c = .cmd (.init x ty e md) → tyGroundScheme ty = true := by
  obtain ⟨⟨hr, hc, -⟩, N, hn⟩ := h
  have ha := stmt_ann_of (.cmd c) hr.1 hc.1
  rw [Stmt.allSubstmts_cmd] at ha
  refine ⟨ha, fun x ty e md he => ?_⟩
  subst he
  exact tyG_of_groundMono (stmt_ground_of (N := N) (f := Statement.isNotCall)
    (fun _ _ _ _ => rfl) (.cmd (.cmd (.init x ty e md))) hr.1 hn.1
    (by rw [Stmt.allSubstmts_cmd]; rfl))

/-- A command of a block of a CFG with a single typing (`CFGWellTyped`) is, once its snapshot
    read is typed, a well-typed statement. -/
private theorem cmd_wt_of_cfgWellTyped {Γ : VarTyping Expression} {G : Core.DetCFG}
    (h : PassiveVC.CFGWellTyped Γ G) {lb : String × BasicBlock String Command Expression}
    (hlb : lb ∈ G.blocks) {c : Command} (hc : c ∈ lb.2.cmds) :
    ∃ Γ', Statements.WellTyped Γ' [Stmt.cmd (PassiveVC.Command.typeOldSnapshot c)] :=
  wellTyped_mem (h lb hlb).1 _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩)

/-- The literal `true` annotates every free variable. -/
private theorem exprAnn_tt : exprAnn (HasBool.tt (P := Expression)) = true := by
  simp [exprAnn, HasBool.tt, Core.true, LExpr.boolConst]

/-- The literal `true` has no symbol. -/
private theorem exprNoSym_tt {pre : String} :
    exprNoSym pre (HasBool.tt (P := Expression)) = true := by
  simp [exprNoSym, HasBool.tt, Core.true, LExpr.boolConst]

/-! ## The text of the wrapped CFG -/

/-- A command whose expressions are `exprGT` and whose `init` declares a ground type is
    `cmdGT`. -/
private theorem cmdGT_of {F : Lambda.Factory CoreLParams} (c : Command)
    (hg : ∀ x ty e md, c = .cmd (.init x ty e md) → tyGroundScheme ty = true)
    (he : ∀ e ∈ Statement.cmdExprs c, exprGT F e = true) : cmdGT F c = true := by
  cases c with
  | cmd base =>
    cases base with
    | init x ty e md =>
      cases e with
      | det e =>
        simp only [cmdGT, Bool.and_eq_true]
        exact ⟨he e (by simp [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList]),
          hg _ _ _ _ rfl⟩
      | nondet => exact hg _ _ _ _ rfl
    | set x e md =>
      cases e with
      | det e => exact he e (by simp [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList])
      | nondet => rfl
    | assert l e md | check l e md | assume l e md | cover l e md =>
      exact he e (by simp [Statement.cmdExprs, Cmd.readExprs])
  | call => rfl

/-- The blocks of a CFG whose commands annotate every free variable and declare ground types,
    and whose conditional jumps annotate every free variable, are `CfgTextOKA`, when the CFG
    names no symbol and its expressions are `exprGT`. -/
private theorem cfgTextOKA_of {pre : String} {F : Lambda.Factory CoreLParams} {G : Core.DetCFG}
    (hns : CFGNoSym pre G)
    (hag : (ContextualRewrite.cfgExprs G).all DefInline.annGround = true)
    (hops : (ContextualRewrite.cfgExprs G).all (opsInstantiated F) = true)
    (hann : ∀ lb ∈ G.blocks, (∀ c ∈ lb.2.cmds, cmdAnn c = true ∧
        ∀ x ty e md, c = .cmd (.init x ty e md) → tyGroundScheme ty = true) ∧
      ∀ p lt lf md, lb.2.transfer = .condGoto p lt lf md → exprAnn p = true) :
    CfgTextOKA pre F G := by
  have hgt : ∀ e ∈ ContextualRewrite.cfgExprs G, exprGT F e = true := fun e he => by
    simp only [exprGT, List.all_eq_true.1 hag e he, List.all_eq_true.1 hops e he,
      Bool.and_self]
  intro lb hlb
  obtain ⟨hcs, htr⟩ := hann lb hlb
  refine ⟨List.all_eq_true.2 fun c hc => ?_, ?_⟩
  · have h := stmtOKA_of pre F (.cmd c) (List.all_eq_true.1 (hns lb hlb).1 c hc) (hcs c hc).1
      (cmdGT_of c (hcs c hc).2 fun e he =>
        hgt e (ContextualRewrite.mem_cfgExprs_cmd hlb hc he))
    exact h
  · have hn := (hns lb hlb).2
    generalize ht : lb.2.transfer = tr at hn htr
    cases tr with
    | condGoto p lt lf md =>
      simp only [transferNoSym] at hn
      have hg := hgt p (ContextualRewrite.mem_cfgExprs_guard hlb ht)
      simp only [exprGT, Bool.and_eq_true] at hg
      simp only [transferOKA, exprOKA, hn, htr p lt lf md rfl, hg.1, hg.2, Bool.and_self]
    | finish md => rfl
    | nondetGoto lt lf md => rfl

/-- A check is kept by `Command.typeOldSnapshot`. -/
private theorem typeOldSnapshot_check {c : Command} (h : CmdKeepsScopes c) :
    PassiveVC.Command.typeOldSnapshot c = c := by
  cases c with
  | cmd base => cases base <;> first | rfl | exact h.elim
  | call => exact h.elim

/-! ## The tree -/

/-- A command of the postconditions' checks of `q` (`procPosts`) annotates every free variable,
    when the checked ones do. -/
private theorem posts_ann {q : Procedure}
    (hposts : ∀ c ∈ PassiveVC.ensuresCmds q.spec, cmdAnn c = true) :
    ∀ c ∈ (procPosts q).map CmdExt.cmd, cmdAnn c = true := by
  intro c hc
  simp only [procPosts, Check.asserts, List.map_map, List.mem_map] at hc
  obtain ⟨⟨l, chk⟩, hm, rfl⟩ := hc
  dsimp only [Function.comp]
  cases hattr : chk.attr with
  | Free => exact exprAnn_tt
  | Default =>
    refine hposts _ ?_
    rw [PassiveVC.ensuresCmds_eq]
    refine List.mem_map.2 ⟨(l, chk), List.mem_filter.2 ⟨hm, by simp [hattr]⟩, ?_⟩
    rfl

/-- The precondition assumes are checks. -/
private theorem pres_checks (q : Procedure) :
    ∀ c ∈ (procPres q).map CmdExt.cmd, CmdKeepsScopes c := by
  intro c hc
  rw [procPres_eq, PassiveVC.requiresAssumes_eq, List.mem_map] at hc
  obtain ⟨_, -, rfl⟩ := hc
  trivial

/-- The postcondition checks are checks. -/
private theorem posts_checks (q : Procedure) :
    ∀ c ∈ (procPosts q).map CmdExt.cmd, CmdKeepsScopes c := by
  intro c hc
  simp only [procPosts, Check.asserts, List.map_map, List.mem_map] at hc
  obtain ⟨⟨l, chk⟩, -, rfl⟩ := hc
  dsimp only [Function.comp]
  cases chk.attr <;> trivial

/-- The literal `true` is a Boolean term with no free variables, so it meets `CondTypedAt` for any
    scopes. -/
private theorem condTypedAt_tt {ts : TypeSpec.TypeScopes} :
    CondTypedAt ts (HasBool.tt (P := Expression)) := by
  refine ⟨?_, fun y τ? hy => ?_⟩
  · rw [LExpr.HasTypeA_iff_typeCheck]
    simp only [HasBool.tt, Core.true, LExpr.boolConst, LExpr.typeCheck_const,
      Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨rfl, rfl⟩
  · simp [HasBool.tt, Core.true, LExpr.boolConst] at hy

/-- The postcondition checks' `assume`s, those of free postconditions, assume `true`. -/
private theorem posts_untyped (q : Procedure) {ts : TypeSpec.TypeScopes} :
    ∀ c ∈ (procPosts q).map CmdExt.cmd, ∀ l e md,
      c = .cmd (.assume l e md) ∨ c = .cmd (.assert l e md) → CondTypedAt ts e := by
  intro c hc l e md hce
  simp only [procPosts, Check.asserts, List.map_map, List.mem_map] at hc
  obtain ⟨⟨l', chk⟩, -, rfl⟩ := hc
  dsimp only [Function.comp] at hce
  cases h : chk.attr <;> simp only [h] at hce
  · rcases hce with hce | hce
    · simp only [HasPassiveCmds.assume, CmdExt.cmd.injEq, Cmd.assume.injEq] at hce
      rw [← hce.2.1]
      exact condTypedAt_tt
    · simp [HasPassiveCmds.assume] at hce
  · simp [HasPassiveCmds.check] at hce

/-- The precondition assumes of `q`, whose preconditions are typed (`ProcSpecTyped`), are
    `CondTypedAt` the entry scopes of a CFG body whose scopes keep the body's variables. -/
private theorem pres_typed {q : Procedure} (hspec : ProcSpecTyped q) {P : Program}
    {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes} {g : Core.DetCFG} {R : String → Prop}
    {Γs : String → TypeSpec.TypeScopes} (hts : ∀ x, ts.find? x = none)
    (hW : TypeSpec.CFGWellTypedWith P C (TypeSpec.procBodyScopes ts q) g R Γs) :
    ∀ c ∈ (procPres q).map CmdExt.cmd, ∀ l e md,
      c = .cmd (.assume l e md) ∨ c = .cmd (.assert l e md) → CondTypedAt (Γs g.entry) e := by
  obtain ⟨C', ts0, hts0, hpre, -⟩ := hspec
  intro c hc l e md hce
  rw [procPres_eq, PassiveVC.requiresAssumes_eq, List.mem_map] at hc
  obtain ⟨pr, hpr, rfl⟩ := hc
  replace hce := hce.resolve_right (by simp)
  simp only [CmdExt.cmd.injEq, Cmd.assume.injEq] at hce
  obtain ⟨-, rfl, -⟩ := hce
  have hv : pr.2 ∈ q.spec.preconditions.values := by
    rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hpr
  have ht := CondTypedAt.of_wellTyped (hpre pr.2 hv)
  refine ⟨ht.1, fun y τ? hy => ?_⟩
  obtain ⟨τy, h1, h2⟩ := ht.2 y τ? hy
  refine ⟨τy, h1, hW.scopesKeepBody _ hW.entryReachable y _ ?_⟩
  rw [← TypeSpec.procBodyScopes_find?_eq hts0 hts q y]
  exact TypeSpec.procBodyScopes_of_procInputScopes hts0 h2

/-- **What the path explorer's run of a CFG procedure needs of its start's typing**: for `q`
    whose CFG body `g` is typed by the type checker's per-block scopes (`CFGScopes`), whose
    contract is typed (`ProcSpecTyped`), with `verifyCFG q g` meeting `CFGPre`, formals meeting
    `ProcFormalsOK`, the run's symbols avoiding `q`'s names (`ProcNamesFree`), and the wrapped
    CFG's expressions with ground annotations and operators at instances of the factory's
    functions: the formals have ground types, the wrapped CFG is `CfgTextOKA` for the run's
    prefix, and it is `CFGScoped` for some labels `Ok` and per-block scopes `Sc` with an `Ok`
    entry whose scopes the declared types `procTypes q` have (`ScopeT`). -/
theorem cfgProc_startTyped (cfg : ExploreCfg) (F : Lambda.Factory CoreLParams) {q : Procedure}
    (extraNames : List String) (tag : String) {g : Core.DetCFG} {o : Bool}
    (hb : q.body = .cfg g o) (hfo : ProcFormalsOK q)
    (hCP : PassiveVC.CFGPre (PassiveVC.verifyCFG q g)) (hscope : CFGScopes q g)
    (hspec : ProcSpecTyped q)
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    (hF : ExplorerFactoryOK F)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all (opsInstantiated F) = true)
    {free : Bool} (hfreeq : ProcNamesFree free q) :
    (∀ xt ∈ procFormals q, xt.2.IsGround) ∧
      CfgTextOKA (procCfg cfg q extraNames tag free).pre F (wrapProcCFG q g) ∧
      ∃ (C : LContext CoreLParams) (P : Program) (Ok : String → Prop)
        (Sc : String → TypeSpec.TypeScopes), CFGScoped C P (wrapProcCFG q g) Ok Sc ∧
        Ok (wrapProcCFG q g).entry ∧ ScopeT (Sc (wrapProcCFG q g).entry) (procTypes q) := by
  have hsnap := hscope.snapshotsTyped
  have hposts := hspec.ensuresAnn
  obtain ⟨P, C, ts, R, Γs, hts, hW⟩ := hscope
  obtain ⟨Γ, hΓ⟩ := hCP.2.1
  obtain ⟨blk, hblk⟩ := hW.blocksExist _ hW.entryReachable
  have hnd := hW.labelsNodup
  -- Commands of the source `verifyCFG q g` annotate every free variable and declare ground
  -- types.
  have hsrc : ∀ lb' ∈ (PassiveVC.verifyCFG q g).blocks, ∀ c ∈ lb'.2.cmds,
      PassiveVC.Command.typeOldSnapshot c = c →
      cmdAnn c = true ∧ ∀ x ty e md, c = .cmd (.init x ty e md) → tyGroundScheme ty = true := by
    intro lb' hlb' c hc hs
    obtain ⟨Γ', hwt⟩ := cmd_wt_of_cfgWellTyped hΓ hlb' hc
    rw [hs] at hwt
    exact cmd_text_of_wt hwt
  have hreqs := PassiveVC.reqs_bracket (cfg := g) (ens := PassiveVC.ensuresCmds q.spec)
    (reqs := PassiveVC.headerTypeDecls q.header ++ PassiveVC.oldSnapshotDecls q.header ++
      PassiveVC.requiresAssumes q.spec) hblk
  -- The formals have ground types: the source declares each.
  have hsig : ∀ xt ∈ procFormals q, xt.2.IsGround := by
    intro xt hxt
    have hmem : (CmdExt.cmd (.init xt.1 (.forAll [] xt.2) .nondet #[]) : Command) ∈
        PassiveVC.headerTypeDecls q.header ++ PassiveVC.oldSnapshotDecls q.header ++
          PassiveVC.requiresAssumes q.spec := by
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      unfold PassiveVC.headerTypeDecls Statements.commands ProcBodyVerify.paramInits
      exact List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨xt, hxt, rfl⟩, rfl⟩
    obtain ⟨lb', hlb', hc⟩ := hreqs _ hmem
    have h := (hsrc lb' hlb' _ hc rfl).2 _ _ _ _ rfl
    simpa [tyGroundScheme, LTy.toMonoType?] using h
  -- The text of the wrapped CFG.
  have hns := (procStart_cfg_below cfg F q extraNames tag hb hF.wf free hfreeq).1
  have hann : ∀ lb ∈ (wrapProcCFG q g).blocks, (∀ c ∈ lb.2.cmds, cmdAnn c = true ∧
        ∀ x ty e md, c = .cmd (.init x ty e md) → tyGroundScheme ty = true) ∧
      ∀ p lt lf md, lb.2.transfer = .condGoto p lt lf md → exprAnn p = true := by
    intro lb hlb
    obtain ⟨hcmds, hgd⟩ := mem_wrapProcCFG hlb
    refine ⟨fun c hc => ?_, fun p lt lf md ht => ?_⟩
    · rcases hcmds c hc with hc | ⟨lb0, hlb0, hc⟩ | hc
      · obtain ⟨lb', hlb', hc'⟩ := hreqs c (List.mem_append_right _ (procPres_eq q ▸ hc))
        exact hsrc lb' hlb' c hc' (typeOldSnapshot_check (pres_checks q c hc))
      · obtain ⟨lb', hlb', hc'⟩ := PassiveVC.cmds_bracket
          (reqs := PassiveVC.headerTypeDecls q.header ++ PassiveVC.oldSnapshotDecls q.header ++
            PassiveVC.requiresAssumes q.spec) (ens := PassiveVC.ensuresCmds q.spec) _ hlb0 c hc
        exact hsrc lb' hlb' c hc' (hsnap _ hlb0 c hc)
      · refine ⟨posts_ann hposts c hc, fun x ty e md he => ?_⟩
        have hck := posts_checks q c hc
        rw [he] at hck
        exact hck.elim
    · rcases hgd p lt lf md ht with rfl | ⟨lb0, hlb0, ht0⟩
      · exact exprAnn_tt
      · have hlk := List.lookup_of_mem_nodup _ hnd lb0.1 lb0.2 hlb0
        by_cases hR : R lb0.1
        · obtain ⟨ts', -, htw⟩ := hW.blocksTyped _ _ hR hlk
          rw [ht0] at htw
          cases htw with
          | condGoto _ _ _ _ he _ _ _ _ => exact TypeSpec.ExprWellTyped.exprAnn he
        · obtain ⟨ts', -, hg⟩ := hW.othersTyped _ _ hR hlk
          exact TypeSpec.ExprWellTyped.exprAnn (hg _ _ _ _ ht0)
  have htext := cfgTextOKA_of hns hag hops hann
  -- The per-block scopes of the wrapped CFG.
  let Ok : String → Prop := fun l => l = wrapEntry g ∨ l = wrapExit g ∨ R l
  let Sc : String → TypeSpec.TypeScopes := fun l =>
    if l = wrapEntry g then Γs g.entry else if l = wrapExit g then [] else Γs l
  have hRlab : ∀ t, R t → t ∈ g.blocks.map (·.1) := fun t ht => by
    obtain ⟨b, hb'⟩ := hW.blocksExist t ht
    exact List.mem_map.2 ⟨(t, b), List.mem_of_lookup_eq_some hb', rfl⟩
  have hScR : ∀ t, R t → Sc t = Γs t := fun t ht => by
    have h1 : ¬t = wrapEntry g := fun h => wrapEntry_ne (.inl (hRlab t ht)) h.symm
    have h2 : ¬t = wrapExit g := fun h => wrapExit_ne (.inl (hRlab t ht)) h.symm
    simp only [Sc, h1, h2, ↓reduceIte]
  have hScE : Sc (wrapEntry g) = Γs g.entry := by simp only [Sc, ↓reduceIte]
  have hScX : Sc (wrapExit g) = [] := by
    have h1 : ¬wrapExit g = wrapEntry g := wrapExit_ne (.inr (.inr rfl))
    simp only [Sc, h1, ↓reduceIte]
  have hWs : CFGScoped C P (wrapProcCFG q g) Ok Sc := by
    intro l b hl hlk
    rcases mem_wrapCFG (List.mem_of_lookup_eq_some hlk) with he | ⟨b0, hb0, hcmds, hfin, hgoto⟩ |
      he
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨Γs g.entry, ?_, fun t ht => ?_, fun p lt lf md hp => ?_⟩
      · rw [hScE]
        exact CmdsScoped.of_checks (pres_checks q) (pres_typed hspec hts hW)
      · rcases (TransferCmd.mem_targets_condGoto ..).1 ht with rfl | rfl <;>
          exact ⟨.inr (.inr hW.entryReachable),
            by rw [hScR _ hW.entryReachable]; exact fun _ _ h => h⟩
      · simp only [TransferCmd.jump, TransferCmd.goto.injEq, ExprOrNondet.det.injEq] at hp
        rw [← hp.1]
        exact condTypedAt_tt
    · dsimp only at hb0 hcmds hfin hgoto
      have hlab : l ∈ g.blocks.map (·.1) := List.mem_map.2 ⟨_, hb0, rfl⟩
      have hRl : R l := by
        rcases hl with h | h | h
        · exact absurd h.symm (wrapEntry_ne (.inl hlab))
        · exact absurd h.symm (wrapExit_ne (.inl hlab))
        · exact h
      obtain ⟨ts', hcw, htw⟩ := hW.blocksTyped l b0 hRl (List.lookup_of_mem_nodup _ hnd _ _ hb0)
      refine ⟨ts', by rw [hScR l hRl, hcmds]; exact CmdsScoped.of_wellTyped hcw, ?_⟩
      match ht0 : b0.transfer with
      | .finish md0 =>
        refine ⟨fun t ht => ?_, fun p lt lf md hp => ?_⟩
        · rw [hfin md0 ht0] at ht
          rcases (TransferCmd.mem_targets_condGoto ..).1 ht with rfl | rfl <;>
            exact ⟨.inr (.inl rfl), by rw [hScX]; exact fun _ _ h => by cases h⟩
        · rw [hfin md0 ht0] at hp
          simp only [TransferCmd.jump, TransferCmd.goto.injEq, ExprOrNondet.det.injEq] at hp
          rw [← hp.1]
          exact condTypedAt_tt
      | .goto c0 lt0 lf0 md0 =>
        refine ⟨fun t ht => ?_, fun p lt lf md hp => ?_⟩
        · rw [hgoto _ _ _ _ ht0, ht0] at ht
          rw [ht0] at htw
          obtain ⟨hRt, hext⟩ := TypeSpec.TransferWellTyped.targets htw t ht
          exact ⟨.inr (.inr hRt), by rw [hScR t hRt]; exact hext⟩
        · rw [hgoto _ _ _ _ ht0, ht0] at hp
          rw [ht0, hp] at htw
          cases htw with
          | condGoto _ _ _ _ he _ _ _ _ => exact CondTypedAt.of_wellTyped he
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, CmdsScoped.of_checks (posts_checks q) (posts_untyped q), fun t ht => by simp at ht,
        fun p lt lf md hp => by cases hp⟩
  have hsc : ScopeT (Sc (wrapProcCFG q g).entry) (procTypes q) := by
    rw [show (wrapProcCFG q g).entry = wrapEntry g from rfl, hScE]
    intro x τ hx
    have hlk := foldl_insFormal_lookup (procFormals q) {} hfo.formalsNodup
      (fun x _ y hy h => hfo.formalsNotOld y hy x.1.name h.symm)
    rcases TypeSpec.procBodyScopes_find?_some (hts x) hfo.inputsNodup hfo.outputsNodup
      (hW.entryScope x _ hx) with ⟨t, hmem, heq⟩ | ⟨hnot, t, hmem, heq⟩ |
      ⟨-, -, g0, t, hmem, rfl, heq⟩
    · cases heq
      exact (hlk _ (List.mem_append_left _ hmem)).1
    · cases heq
      exact (hlk _ (List.mem_append_right _ (List.mem_filter.2 ⟨hmem, by simpa using hnot⟩))).1
    · cases heq
      have hs : q.header.getInoutParams.toList.Sublist q.header.inputs.toList := by
        simp only [Procedure.Header.getInoutParams, Core.getInoutParams, ListMap.toList]
        exact List.filter_sublist
      exact (hlk _ (List.mem_append_left _ (hs.subset hmem))).2
  exact ⟨hsig, htext, C, P, Ok, Sc, hWs, Or.inl rfl, hsc⟩

/-- **The tree of the symexec phase's run of a CFG procedure under the merge policy `pol` is
    shaped, scoped and typed**, with typed definitions: the facts `symExecProc_tree_of` gives of
    a run's tree, and `NodesT`. -/
theorem symExecProc_tree_cfg {options : VerifyOptions} {E : Env} {q : Procedure}
    {g : Core.DetCFG} {o : Bool} (hb : q.body = .cfg g o) (hfo : ProcFormalsOK q)
    (hCP : PassiveVC.CFGPre (PassiveVC.verifyCFG q g)) (hscope : CFGScopes q g)
    (hspec : ProcSpecTyped q)
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
      (opsInstantiated E.exprEnv.config.factory) = true)
    {free : Bool} (hfreeq : ProcNamesFree free q) (idx : Nat)
    (mark : String → MetaData Expression → MetaData Expression) (pol : MergePolicy)
    {axioms : List PCEntry}
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = []) {r' : Result}
    (hr' : r'.nodes = (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
        symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
        (pol := pol) (procNamesFree := free)).result.nodes.map (fun n =>
          { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } }))
    (hu' : r'.unreached = (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
        symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
        (pol := pol) (procNamesFree := free)).result.unreached.map
          (fun o => { o with md := mark o.label o.md })) :
    TreeShaped r'.nodes ∧
      (∀ Y, IsTreePoint r'.nodes Y → PtScoped (TreeD r'.nodes) Y) ∧
      (∀ (i : Nat) (n : Node), r'.nodes[i]? = some n → ∀ o ∈ n.obls.toList, ∀ x ty,
        (x, ty) ∈ o.cond.freeVars → TreeD r'.nodes x → x ∈ o.defs.filterMap Def.symName?) ∧
      (∃ vars : List (CoreIdent × LMonoTy),
        blockVarDecls q.header.name.name
          (((axioms.map (fun (l, e, md) => Statement.assume l e md)) ++ r'.treeStmts) ::
            symExecRestBlocks axioms r').flatten = vars.map PassiveVC.obVarDecl ∧
        (∀ M : Expression.Factory, OblDeclsOK (TreeD r'.nodes) M r' vars)) ∧
      (∀ n, r'.nodes[0]? = some n → n.startSnap = ([], [])) ∧
      (∃ pre, RunTyped pre r'.nodes r'.unreached) ∧ NodesT r'.nodes := by
  obtain ⟨hsig, htext, C, P, Ok, Sc, hWs, hok, hsc⟩ :=
    cfgProc_startTyped (symExecCfg options E.exprEnv.config.fuel) E.exprEnv.config.factory
      (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_" hb hfo hCP hscope
      hspec hag hF hops hfreeq
  have hty := exploreProcWith_cfg_typed (symExecCfg options E.exprEnv.config.fuel)
    symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_" free pol hb hF hfreeq
    hsig htext
  obtain ⟨hshape, hscoped, hcond, vars, hdecls, hdeclsOK, hroot', tpre, hty'⟩ :=
    symExecProc_tree_of q.header.name.name mark
      (exploreProcWith_cfg_treeShaped _ _ _ _ q .unit none _ _ free pol hb)
      (exploreProcWith_cfg_rootEmpty _ _ _ _ q .unit none _ _ free pol hb) hty hcl hr' hu'
  have hnt := exploreProcWith_cfg_nodesT (symExecCfg options E.exprEnv.config.fuel)
    symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_" free pol hb hF hfreeq
    hsig htext hWs hok hsc (procStartStore_typed hfo _) (tKeys_procTypes _ q _ _ hfreeq)
  refine ⟨hshape, hscoped, hcond, ⟨vars, hdecls, hdeclsOK⟩, hroot', ⟨_, hty'⟩, ?_⟩
  rw [hr']
  exact nodesT_map_obls (fun o => { o with md := mark o.label o.md }) (fun _ => rfl) hnt

/-! ## The wrapped CFG is well typed -/

/-- The labels a run of `wrapCFG g pre post` reaches, for the labels `R` a run of `g` reaches: the
    new entry, `R`, and the new exit when a block of `R` finishes. -/
@[expose] def wrapReach (g : Core.DetCFG) (R : String → Prop) (l : String) : Prop :=
  l = wrapEntry g ∨ R l ∨
    (l = wrapExit g ∧ ∃ t b md, R t ∧ g.blocks.lookup t = some b ∧ b.transfer = .finish md)

/-- The scopes a run of `wrapCFG g pre post` enters each block in, for the body scopes `bs` and the
    scopes `Γ` of `g`'s blocks: `bs` at the new entry and exit, `Γ` elsewhere. -/
@[expose] def wrapScopes (g : Core.DetCFG) (bs : TypeSpec.TypeScopes)
    (Γ : String → TypeSpec.TypeScopes) (l : String) : TypeSpec.TypeScopes :=
  if l = wrapEntry g ∨ l = wrapExit g then bs else Γ l

/-- The wrapped CFG fetches, at a label of `g`, the block of `g` there with its commands and
    metadata, and its transfer wrapped (`WrapT`). -/
private theorem wrap_lookup_g {g : Core.DetCFG} (pre post : List Command)
    (hnd : (g.blocks.map Prod.fst).Nodup) {l : String} {b : BasicBlock String Command Expression}
    (hl : g.blocks.lookup l = some b) :
    ∃ b', (wrapCFG g pre post).blocks.lookup l = some b' ∧ b'.cmds = b.cmds ∧ b'.md = b.md ∧
      WrapT g b b'.transfer := by
  refine ⟨_, List.lookup_of_mem_nodup _ (wrapCFG_nodup pre post hnd) _ _ (by
    unfold wrapCFG
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_of_lookup_eq_some hl)))), ?_, ?_, fun md hmd => ?_,
    fun c lt lf md hmd => ?_⟩
  · dsimp only; split <;> rfl
  · dsimp only; split <;> rfl
  · dsimp only; rw [hmd]
  · dsimp only; split <;> simp_all

/-- A block of the wrapped CFG is its entry block, its exit block, or, at a label of `g`, the
    block of `g` there with its commands and metadata, and its transfer wrapped. -/
private theorem wrap_lookup {g : Core.DetCFG} {pre post : List Command}
    (hnd : (g.blocks.map Prod.fst).Nodup) {l : String} {b : BasicBlock String Command Expression}
    (h : (wrapCFG g pre post).blocks.lookup l = some b) :
    (l = wrapEntry g ∧ b = { cmds := pre, transfer := .jump g.entry }) ∨
      (l = wrapExit g ∧ b = { cmds := post, transfer := .finish #[] }) ∨
      (l ∈ g.blocks.map Prod.fst ∧ ∃ b0, g.blocks.lookup l = some b0 ∧ b.cmds = b0.cmds ∧
        b.md = b0.md ∧ WrapT g b0 b.transfer) := by
  by_cases hE : l = wrapEntry g
  · subst hE
    rw [wrapCFG_lookup_entry pre post hnd] at h
    exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  by_cases hX : l = wrapExit g
  · subst hX
    rw [wrapCFG_lookup_exit pre post hnd] at h
    exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  have hk : l ∈ (wrapCFG g pre post).blocks.map Prod.fst :=
    List.mem_map.2 ⟨(l, b), List.mem_of_lookup_eq_some h, rfl⟩
  rw [wrapCFG_keys] at hk
  have hl : l ∈ g.blocks.map Prod.fst := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hk
    rcases hk with h1 | h1 | h1
    · exact absurd h1 hE
    · exact h1
    · exact absurd h1 hX
  obtain ⟨⟨l', b0⟩, hb0, rfl⟩ := List.mem_map.1 hl
  have hl0 := List.lookup_of_mem_nodup _ hnd _ _ hb0
  obtain ⟨b', hb', hc, hm, hw⟩ := wrap_lookup_g pre post hnd hl0
  rw [h] at hb'
  cases hb'
  exact .inr (.inr ⟨hl, b0, hl0, hc, hm, hw⟩)

/-- Typed commands end in scopes that keep every declaration they start with. -/
private theorem cmdExts_scopeExtends {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeSpec.TypeScopes} {cs : List Command}
    (h : TypeSpec.CmdExtsWellTyped C P ts cs ts') : TypeSpec.ScopeExtends ts ts' := by
  induction h with
  | nil _ _ hE => exact fun x ty hx => by rw [HMaps.Equiv.find? hE]; exact hx
  | cons _ _ _ _ _ hc _ ih => exact fun x ty hx => ih x ty (hc.scopeExtends x ty hx)

/-- Commands each typed from `ts` back to `ts` are typed as a list from `ts` to `ts`. -/
private theorem cmdExts_of_each {C : LContext CoreLParams} {P : Program}
    {ts : TypeSpec.TypeScopes} :
    ∀ {cs : List Command}, (∀ c ∈ cs, TypeSpec.CmdExtWellTyped C P ts c ts) →
      TypeSpec.CmdExtsWellTyped C P ts cs ts
  | [], _ => .nil _ _ (HMaps.Equiv.refl _)
  | _ :: _, h => .cons _ _ _ _ _ (h _ List.mem_cons_self)
      (cmdExts_of_each fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- A check declares no local. -/
private theorem definedVars_check {c : Command} (h : CmdKeepsScopes c) :
    Command.definedVars c = [] := by
  cases c with
  | cmd base => cases base <;> first | rfl | exact h.elim
  | call => exact h.elim

/-- The checks `cs` declare no local. -/
private theorem flatMap_definedVars_checks {cs : List Command}
    (h : ∀ c ∈ cs, CmdKeepsScopes c) : cs.flatMap Command.definedVars = [] := by
  rw [List.flatMap_eq_nil_iff]
  exact fun c hc => definedVars_check (h c hc)

/-- A transfer typed for `R` and `Γ` is typed for any `R'` and `Γ'` that contain `R` and agree
    with `Γ` on it. -/
private theorem transfer_lift {C : LContext CoreLParams} {R R' : String → Prop}
    {Γ Γ' : String → TypeSpec.TypeScopes} {ts : TypeSpec.TypeScopes}
    {tr : TransferCmd String Expression} (h : ∀ l, R l → R' l ∧ Γ' l = Γ l)
    (ht : TypeSpec.TransferWellTyped C R Γ ts tr) : TypeSpec.TransferWellTyped C R' Γ' ts tr := by
  cases ht with
  | condGoto p lt lf md he hl hr hel her =>
    exact .condGoto p lt lf md he (h lt hl).1 (h lf hr).1 ((h lt hl).2 ▸ hel)
      ((h lf hr).2 ▸ her)
  | finish md => exact .finish md
  | nondetGoto lt lf md hl hr hel her =>
    exact .nondetGoto lt lf md (h lt hl).1 (h lf hr).1 ((h lt hl).2 ▸ hel) ((h lf hr).2 ▸ her)

section WrapPaths

variable {g : Core.DetCFG} {pre post : List Command}

/-- A jump of the wrapped CFG from a label of `g` is a jump of `g`, or the jump to the new exit
    of a block of `g` that finishes. -/
private theorem wrap_jump_g (hnd : (g.blocks.map Prod.fst).Nodup) {a b : String}
    (ha : a ∈ g.blocks.map Prod.fst) (h : CFG.Jump (wrapCFG g pre post) a b) :
    (b = wrapExit g ∧ ∃ b0 md, g.blocks.lookup a = some b0 ∧ b0.transfer = .finish md) ∨
      CFG.Jump g a b := by
  obtain ⟨bb, hbb, hb⟩ := h
  rcases wrap_lookup hnd hbb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, b0, hl0, -, -, hw⟩
  · exact absurd rfl (wrapEntry_ne (.inl ha))
  · exact absurd rfl (wrapExit_ne (.inl ha))
  · match ht0 : b0.transfer with
    | .finish md =>
      rw [hw.1 md ht0, TransferCmd.mem_targets_jump] at hb
      exact .inl ⟨hb, b0, md, hl0, ht0⟩
    | .goto c lt lf md =>
      rw [hw.2 _ _ _ _ ht0, ht0] at hb
      exact .inr ⟨b0, hl0, by rw [ht0]; exact hb⟩

/-- Every jump of `g` is a jump of the wrapped CFG. -/
private theorem wrap_jump_of_g (hnd : (g.blocks.map Prod.fst).Nodup) {a b : String}
    (h : CFG.Jump g a b) : CFG.Jump (wrapCFG g pre post) a b := by
  obtain ⟨b0, hl0, hb⟩ := h
  obtain ⟨b', hb', -, -, hw⟩ := wrap_lookup_g pre post hnd hl0
  refine ⟨b', hb', ?_⟩
  match ht0 : b0.transfer with
  | .finish md => rw [ht0] at hb; cases hb
  | .goto c lt lf md => rw [hw.2 _ _ _ _ ht0]; exact ht0 ▸ hb

/-- No jump of the wrapped CFG leaves its exit. -/
private theorem wrap_noJump_exit (hnd : (g.blocks.map Prod.fst).Nodup) {b : String} :
    ¬ CFG.Jump (wrapCFG g pre post) (wrapExit g) b := by
  rintro ⟨bb, hbb, hb⟩
  rw [wrapCFG_lookup_exit pre post hnd] at hbb
  cases hbb
  cases hb

/-- A path of the wrapped CFG from its exit stays at its exit. -/
private theorem wrap_path_exit (hnd : (g.blocks.map Prod.fst).Nodup) {Q : String → Prop}
    {u : String}
    (h : ReflTrans (fun a b => CFG.Jump (wrapCFG g pre post) a b ∧ Q b) (wrapExit g) u) :
    u = wrapExit g := by
  generalize hX : wrapExit g = x at h
  cases h with
  | refl => rfl
  | step _ y _ h1 _ => subst hX; exact absurd h1.1 (wrap_noJump_exit hnd)

/-- A path of the wrapped CFG between labels of `g`, each step to a label meeting `Q`, is a path
    of `g` with the same steps. -/
private theorem wrap_path_g (hnd : (g.blocks.map Prod.fst).Nodup)
    (htg : ∀ lb ∈ g.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ g.blocks.map (·.1))
    {Q : String → Prop} {v u : String} (hv : v ∈ g.blocks.map Prod.fst) (hu : u ≠ wrapExit g)
    (h : ReflTrans (fun a b => CFG.Jump (wrapCFG g pre post) a b ∧ Q b) v u) :
    ReflTrans (fun a b => CFG.Jump g a b ∧ Q b) v u := by
  induction h with
  | refl => exact .refl _
  | step a b _ hab _ ih =>
    rcases wrap_jump_g hnd hv hab.1 with ⟨rfl, -⟩ | hj
    · exact absurd (wrap_path_exit hnd (by assumption)) hu
    · obtain ⟨b0, hl0, hb⟩ := hj
      exact .step _ _ _ ⟨⟨b0, hl0, hb⟩, hab.2⟩
        (ih (htg _ (List.mem_of_lookup_eq_some hl0) _ hb) hu)

end WrapPaths

/-- **The wrapped CFG of a well-typed CFG is well typed** (`CFGWellTypedWith`), when the commands
    before and after `g` are checks typed from the body scopes `bs`: the run reaches the new
    entry, `g`'s labels `R` and, when a block of `R` finishes, the new exit (`wrapReach`), and
    enters the new blocks in `bs` and `g`'s blocks in their scopes `Γ` (`wrapScopes`). -/
private theorem wrapCFG_wellTyped {P : Program} {C : LContext CoreLParams}
    {bs : TypeSpec.TypeScopes} {g : Core.DetCFG} {R : String → Prop}
    {Γ : String → TypeSpec.TypeScopes}
    {pre post : List Command} (hW : TypeSpec.CFGWellTypedWith P C bs g R Γ)
    (hpre : TypeSpec.CmdExtsWellTyped C P bs pre bs)
    (hpost : TypeSpec.CmdExtsWellTyped C P bs post bs)
    (hchk : ∀ c ∈ pre ++ post, CmdKeepsScopes c) :
    TypeSpec.CFGWellTypedWith P C bs (wrapCFG g pre post) (wrapReach g R)
      (wrapScopes g bs Γ) := by
  have hnd := hW.labelsNodup
  have hlab : ∀ t, R t → t ∈ g.blocks.map Prod.fst := fun t ht => by
    obtain ⟨b, hb⟩ := hW.blocksExist t ht
    exact List.mem_map.2 ⟨(t, b), List.mem_of_lookup_eq_some hb, rfl⟩
  have hΓg : ∀ t, t ∈ g.blocks.map Prod.fst → wrapScopes g bs Γ t = Γ t := fun t ht => by
    have h1 : ¬(t = wrapEntry g ∨ t = wrapExit g) := by
      rintro (h | h)
      · exact wrapEntry_ne (.inl ht) h.symm
      · exact wrapExit_ne (.inl ht) h.symm
    simp only [wrapScopes, h1, ↓reduceIte]
  have hΓE : wrapScopes g bs Γ (wrapEntry g) = bs := by simp [wrapScopes]
  have hΓX : wrapScopes g bs Γ (wrapExit g) = bs := by simp [wrapScopes]
  have hRg : ∀ t, t ∈ g.blocks.map Prod.fst → wrapReach g R t → R t := fun t ht h => by
    rcases h with h | h | ⟨h, -⟩
    · exact absurd h.symm (wrapEntry_ne (.inl ht))
    · exact h
    · exact absurd h.symm (wrapExit_ne (.inl ht))
  have hlift : ∀ l, R l → wrapReach g R l ∧ wrapScopes g bs Γ l = Γ l := fun l hl =>
    ⟨.inr (.inl hl), hΓg l (hlab l hl)⟩
  have hentry : g.entry ∈ g.blocks.map Prod.fst := hlab _ hW.entryReachable
  have hkeys : ∀ l, l ∈ (wrapCFG g pre post).blocks.map Prod.fst ↔
      l = wrapEntry g ∨ l ∈ g.blocks.map Prod.fst ∨ l = wrapExit g := fun l => by
    rw [wrapCFG_keys]; simp
  have hpreE : pre.flatMap Command.definedVars = [] :=
    flatMap_definedVars_checks fun c hc => hchk c (List.mem_append_left _ hc)
  have hpostE : post.flatMap Command.definedVars = [] :=
    flatMap_definedVars_checks fun c hc => hchk c (List.mem_append_right _ hc)
  have hext : ∀ t b ts', R t → g.blocks.lookup t = some b →
      TypeSpec.CmdExtsWellTyped C P (Γ t) b.cmds ts' → TypeSpec.ScopeExtends bs ts' :=
    fun t b ts' hR _ hcs x ty hx => cmdExts_scopeExtends hcs x ty (hW.scopesKeepBody t hR x ty hx)
  have hjumpE : CFG.Jump (wrapCFG g pre post) (wrapEntry g) g.entry :=
    ⟨_, wrapCFG_lookup_entry pre post hnd, TransferCmd.mem_targets_jump.2 rfl⟩
  have hreach : ∀ t, R t → ReflTrans (CFG.Jump (wrapCFG g pre post)) (wrapEntry g) t :=
    fun t ht => .step _ _ _ hjumpE
      (ReflTrans.mono (fun _ _ => wrap_jump_of_g hnd) (hW.scopesReachable t ht))
  refine
    { entryReachable := .inl rfl
      entryScope := ?_
      scopesKeepBody := ?_
      blocksTyped := ?_
      labelsNodup := wrapCFG_nodup pre post hnd
      scopesBounded := ?_
      othersTyped := ?_
      invariantsTyped := ?_
      metadataKnown := ?_
      blocksExist := ?_
      initsOnce := ?_
      scopesReachable := ?_
      targetsExist := ?_
      scopesDominated := ?_ }
  · show TypeSpec.ScopeExtends (wrapScopes g bs Γ (wrapEntry g)) bs
    rw [hΓE]; exact fun _ _ h => h
  · intro t ht
    rcases ht with rfl | ht | ⟨rfl, -⟩
    · rw [hΓE]; exact fun _ _ h => h
    · rw [hΓg t (hlab t ht)]; exact hW.scopesKeepBody t ht
    · rw [hΓX]; exact fun _ _ h => h
  · intro t b ht hb
    rcases wrap_lookup hnd hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨htl, b0, hl0, hc, -, hw⟩
    · refine ⟨bs, by rw [hΓE]; exact hpre, ?_⟩
      exact .condGoto _ _ _ _ (TypeSpec.ExprWellTyped.tt C bs) (.inr (.inl hW.entryReachable))
        (.inr (.inl hW.entryReachable)) (by rw [hΓg _ hentry]; exact hW.entryScope)
        (by rw [hΓg _ hentry]; exact hW.entryScope)
    · exact ⟨bs, by rw [hΓX]; exact hpost, .finish _⟩
    · have hR := hRg t htl ht
      obtain ⟨ts', hcw, htw⟩ := hW.blocksTyped t b0 hR hl0
      refine ⟨ts', by rw [hΓg t htl, hc]; exact hcw, ?_⟩
      match ht0 : b0.transfer with
      | .finish md =>
        rw [hw.1 md ht0]
        have hX : wrapReach g R (wrapExit g) := .inr (.inr ⟨rfl, t, b0, md, hR, hl0, ht0⟩)
        have hs : TypeSpec.ScopeExtends (wrapScopes g bs Γ (wrapExit g)) ts' := by
          rw [hΓX]; exact hext t b0 ts' hR hl0 hcw
        exact .condGoto _ _ _ _ (TypeSpec.ExprWellTyped.tt C ts') hX hX hs hs
      | .goto c lt lf md =>
        rw [hw.2 _ _ _ _ ht0]
        exact transfer_lift hlift htw
  · intro t ht x ty hx
    rcases ht with rfl | ht | ⟨rfl, -⟩
    · rw [hΓE] at hx; exact .inl hx
    · rw [hΓg t (hlab t ht)] at hx
      rcases hW.scopesBounded t ht x ty hx with h | h
      · exact .inl h
      · refine .inr ?_
        simp only [HasVarsImp.definedVars, List.mem_flatMap] at h ⊢
        obtain ⟨lb, hlb, c, hc, hxc⟩ := h
        obtain ⟨b', hb', hc', -, -⟩ :=
          wrap_lookup_g pre post hnd (List.lookup_of_mem_nodup _ hnd _ _ hlb)
        exact ⟨(lb.1, b'), List.mem_of_lookup_eq_some hb', c, by rw [hc']; exact hc, hxc⟩
    · rw [hΓX] at hx; exact .inl hx
  · intro t b ht hb
    rcases wrap_lookup hnd hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨htl, b0, hl0, hc, -, hw⟩
    · exact absurd (.inl rfl) ht
    · exact ⟨bs, hpost, fun p lt lf md h => by simp [TransferCmd.condGoto] at h⟩
    · obtain ⟨ts', hcs, hg⟩ := hW.othersTyped t b0 (fun h => ht (.inr (.inl h))) hl0
      refine ⟨ts', by rw [hc]; exact hcs, fun p lt lf md h => ?_⟩
      match ht0 : b0.transfer with
      | .finish md0 =>
        rw [hw.1 md0 ht0, TransferCmd.jump_eq_condGoto _ md0, TransferCmd.condGoto.injEq] at h
        rw [← h.1]
        exact TypeSpec.ExprWellTyped.tt C ts'
      | .goto c lt' lf' md' =>
        rw [hw.2 _ _ _ _ ht0, ht0] at h
        exact hg p lt lf md (ht0.trans h)
  · intro t b hb e he
    rcases wrap_lookup hnd hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨htl, b0, hl0, -, hm, -⟩
    · simp [MetaData.loopInvariantValues, MetaData.empty] at he
    · simp [MetaData.loopInvariantValues, MetaData.empty] at he
    · rw [hm] at he
      obtain ⟨h1, h2⟩ := hW.invariantsTyped t b0 hl0 e he
      exact ⟨fun h => by rw [hΓg t htl]; exact h1 (hRg t htl h),
        fun h => h2 fun h' => h (.inr (.inl h'))⟩
  · intro t b hb e he
    rcases wrap_lookup hnd hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨htl, b0, hl0, -, hm, -⟩
    · simp [MetaData.exprs, MetaData.empty] at he
    · simp [MetaData.exprs, MetaData.empty] at he
    · rw [hm] at he
      exact hW.metadataKnown t b0 hl0 e he
  · intro t ht
    rcases ht with rfl | ht | ⟨rfl, -⟩
    · exact ⟨_, wrapCFG_lookup_entry pre post hnd⟩
    · obtain ⟨b0, hl0⟩ := hW.blocksExist t ht
      obtain ⟨b', hb', -⟩ := wrap_lookup_g pre post hnd hl0
      exact ⟨b', hb'⟩
    · exact ⟨_, wrapCFG_lookup_exit pre post hnd⟩
  · intro t u bt bu x ht hu hbt hbu hxt hxu v hj hp
    rcases wrap_lookup hnd hbt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨htl, bt0, hlt, hct, -, -⟩
    · simp [WF.blockInitVars, hpreE] at hxt
    · simp [WF.blockInitVars, hpostE] at hxt
    rcases wrap_lookup hnd hbu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hul, bu0, hlu, hcu, -, -⟩
    · simp [WF.blockInitVars, hpreE] at hxu
    · simp [WF.blockInitVars, hpostE] at hxu
    have hux : u ≠ wrapExit g := fun h => wrapExit_ne (.inl hul) h.symm
    have hp' : ReflTrans (fun a b => CFG.Jump (wrapCFG g pre post) a b ∧ True) v u :=
      ReflTrans.mono (fun _ _ h => ⟨h, trivial⟩) hp
    rcases wrap_jump_g hnd htl hj with ⟨rfl, -⟩ | hjg
    · exact hux (wrap_path_exit hnd hp')
    · obtain ⟨b1, hl1, hv⟩ := hjg
      have hvl := hW.targetsExist _ (List.mem_of_lookup_eq_some hl1) _ hv
      refine hW.initsOnce t u bt0 bu0 x (hRg t htl ht) (hRg u hul hu) hlt hlu
        (by unfold WF.blockInitVars at hxt ⊢; rw [← hct]; exact hxt)
        (by unfold WF.blockInitVars at hxu ⊢; rw [← hcu]; exact hxu) v ⟨b1, hl1, hv⟩ ?_
      exact ReflTrans.mono (fun _ _ h => h.1) (wrap_path_g hnd hW.targetsExist hvl hux hp')
  · intro t ht
    rcases ht with rfl | ht | ⟨rfl, t0, b0, md, hR0, hl0, ht0⟩
    · exact .refl _
    · exact hreach t ht
    · obtain ⟨b', hb', -, -, hw⟩ := wrap_lookup_g pre post hnd hl0
      exact ReflTrans_Transitive _ _ _ _ (hreach t0 hR0)
        (.step _ _ _ ⟨b', hb', by rw [hw.1 md ht0, TransferCmd.mem_targets_jump]⟩ (.refl _))
  · intro lb hlb t ht
    rw [hkeys]
    rcases mem_wrapCFG hlb with rfl | ⟨b0, hb0, -, hfin, hgoto⟩ | rfl
    · rw [TransferCmd.mem_targets_jump] at ht
      exact .inr (.inl (ht ▸ hentry))
    · match ht0 : b0.transfer with
      | .finish md =>
        rw [hfin md ht0, TransferCmd.mem_targets_jump] at ht
        exact .inr (.inr ht)
      | .goto c lt lf md =>
        rw [hgoto _ _ _ _ ht0, ht0] at ht
        exact .inr (.inl (hW.targetsExist _ hb0 t (ht0 ▸ ht)))
    · cases ht
  · intro t ht x ty hx
    rcases ht with rfl | ht | ⟨rfl, -⟩
    · rw [hΓE] at hx; exact .inl hx
    · have htl := hlab t ht
      rw [hΓg t htl] at hx
      rcases hW.scopesDominated t ht x ty hx with h | ⟨d, bd, hd, hxd, hne, hor⟩
      · exact .inl h
      · obtain ⟨bd', hbd', hcd, -, -⟩ := wrap_lookup_g pre post hnd hd
        have hdl : d ∈ g.blocks.map Prod.fst :=
          List.mem_map.2 ⟨(d, bd), List.mem_of_lookup_eq_some hd, rfl⟩
        refine .inr ⟨d, bd', hbd', by unfold WF.blockInitVars at hxd ⊢; rw [hcd]; exact hxd,
          hne, fun w hw => Classical.byContradiction fun hdw => ?_⟩
        have hp : ReflTrans (fun u v => CFG.Jump (wrapCFG g pre post) u v ∧ v ≠ d)
            (wrapCFG g pre post).entry t :=
          (CFG.Walk.reflTrans_avoid hw hdw).mono fun _ _ h =>
            ⟨(CFG.edge_iff_jump (wrapCFG_nodup pre post hnd)).1 h.1, h.2⟩
        have htx : t ≠ wrapExit g := fun h => wrapExit_ne (.inl htl) h.symm
        generalize hE : (wrapCFG g pre post).entry = e at hp
        cases hp with
        | refl => exact wrapEntry_ne (.inl htl) hE
        | step _ y _ h1 h2 =>
          obtain ⟨⟨bb, hbb, hy⟩, hyd⟩ := h1
          have hE' : e = wrapEntry g := hE.symm
          subst hE'
          rw [wrapCFG_lookup_entry pre post hnd] at hbb
          cases hbb
          rw [TransferCmd.mem_targets_jump] at hy
          subst hy
          have hg := wrap_path_g hnd hW.targetsExist hentry htx h2
          obtain ⟨w', hw', hav⟩ := CFG.Walk.extend_avoid
            (hg.mono fun _ _ h => ⟨(CFG.edge_iff_jump hnd).2 h.1, h.2⟩) (.refl g.entry)
            fun x hx => .inl (List.mem_singleton.1 hx)
          rcases hav d (hor w' hw') with h | h
          · exact hyd h.symm
          · exact h rfl
    · rw [hΓX] at hx; exact .inl hx

/-- **The CFG the path explorer runs for a CFG procedure is well typed** (`CFGWellTypedWith`):
    for `q` whose CFG body `g` is typed over its body scopes, and whose pre- and postconditions are
    booleans over its input and body scopes in the same context `C`, over global scopes `ts` that
    bind nothing, `wrapProcCFG q g` is typed over the body scopes, reaching `wrapReach g R` and
    entering its blocks in `wrapScopes`. -/
private theorem wrapProcCFG_wellTyped {P : Program} {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {q : Procedure} {g : Core.DetCFG} {R : String → Prop}
    {Γ : String → TypeSpec.TypeScopes}
    (hts : ∀ x, ts.find? x = none)
    (hW : TypeSpec.CFGWellTypedWith P C (TypeSpec.procBodyScopes ts q) g R Γ)
    (hpre : ∀ c ∈ q.spec.preconditions.values,
      TypeSpec.ExprWellTyped C (TypeSpec.procInputScopes ts q) c.expr .bool)
    (hpost : ∀ c ∈ q.spec.postconditions.values,
      TypeSpec.ExprWellTyped C (TypeSpec.procBodyScopes ts q) c.expr .bool) :
    TypeSpec.CFGWellTypedWith P C (TypeSpec.procBodyScopes ts q) (wrapProcCFG q g)
      (wrapReach g R) (wrapScopes g (TypeSpec.procBodyScopes ts q) Γ) := by
  refine wrapCFG_wellTyped hW (cmdExts_of_each fun c hc => ?_) (cmdExts_of_each fun c hc => ?_)
    fun c hc => (List.mem_append.1 hc).elim (pres_checks q c) (posts_checks q c)
  · rw [procPres_eq, PassiveVC.requiresAssumes_eq, List.mem_map] at hc
    obtain ⟨pr, hpr, rfl⟩ := hc
    have hv : pr.2 ∈ q.spec.preconditions.values := by
      rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hpr
    exact .cmd _ _ _ (.assume _ _ _ _ _ ((hpre pr.2 hv).of_scopeExtends
      fun _ _ h => TypeSpec.procBodyScopes_of_procInputScopes hts h) (HMaps.Equiv.refl _))
  · simp only [procPosts, Check.asserts, List.map_map, List.mem_map] at hc
    obtain ⟨⟨l, chk⟩, hm, rfl⟩ := hc
    have hv : chk ∈ q.spec.postconditions.values := by
      rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem (f := Prod.snd) hm
    dsimp only [Function.comp]
    cases chk.attr
    · exact .cmd _ _ _ (.assume _ _ _ _ _ (TypeSpec.ExprWellTyped.tt C _) (HMaps.Equiv.refl _))
    · exact .cmd _ _ _ (.check _ _ _ _ _ (hpost chk hv) (HMaps.Equiv.refl _))

/-- **The CFG the path explorer runs for a CFG procedure of a well-typed procedure is well
    typed** (`CFGWellTypedWith`), over global scopes that bind nothing. -/
theorem wrapProcCFG_wellTyped_of_proc {P : Program} {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {q : Procedure} {g : Core.DetCFG} {o : Bool}
    (h : TypeSpec.ProcWellTyped P C ts q) (hts : ∀ x, ts.find? x = none)
    (hb : q.body = .cfg g o) :
    ∃ R Γ, TypeSpec.CFGWellTypedWith P C (TypeSpec.procBodyScopes ts q) g R Γ ∧
      TypeSpec.CFGWellTypedWith P C (TypeSpec.procBodyScopes ts q) (wrapProcCFG q g)
        (wrapReach g R) (wrapScopes g (TypeSpec.procBodyScopes ts q) Γ) := by
  have hbt := h.bodyTyped
  rw [hb] at hbt
  cases hbt with
  | cfg _ R Γ _ hW =>
    exact ⟨R, Γ, hW, wrapProcCFG_wellTyped hts hW h.preconditionsTyped h.postconditionsTyped⟩

end -- public section

end Core.SymExec
