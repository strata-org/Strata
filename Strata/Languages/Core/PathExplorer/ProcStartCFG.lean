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
Then the facts of the tree of the symexec phase's run of `q` that the obligation procedure rests
on (`symExecProc_tree_cfg`): the tree is shaped, scoped and typed, with typed definitions.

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

/-- **The tree of the symexec phase's run of a CFG procedure is shaped, scoped and typed**, with
    typed definitions: the facts `symExecProc_tree`
    gives of a structured procedure, and `NodesT`. -/
theorem symExecProc_tree_cfg {options : VerifyOptions} {E : Env} {q : Procedure}
    {g : Core.DetCFG} {o : Bool} (hb : q.body = .cfg g o) (hfo : ProcFormalsOK q)
    (hCP : PassiveVC.CFGPre (PassiveVC.verifyCFG q g)) (hscope : CFGScopes q g)
    (hspec : ProcSpecTyped q)
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all
      (opsInstantiated E.exprEnv.config.factory) = true)
    {free : Bool} (hfreeq : ProcNamesFree free q) (idx : Nat)
    (mark : String → MetaData Expression → MetaData Expression) {axioms : List PCEntry}
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = []) {r' : Result}
    (hr' : r'.nodes = (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
        symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
        (pol := .never) (procNamesFree := free)).result.nodes.map (fun n =>
          { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } }))
    (hu' : r'.unreached = (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
        symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
        (pol := .never) (procNamesFree := free)).result.unreached.map
          (fun o => { o with md := mark o.label o.md })) :
    TreeShaped r'.nodes ∧ NoCont r'.nodes ∧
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
  have hns := (procStart_cfg_below (symExecCfg options E.exprEnv.config.fuel)
    E.exprEnv.config.factory q (E.exprEnv.config.factory.toArray.toList.map (·.name.name))
    s!"{idx}_" hb hF.wf free hfreeq).1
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
      refine ⟨Γs g.entry, ?_, fun t ht => ?_⟩
      · rw [hScE]
        exact CmdsScoped.of_checks (pres_checks q)
      · rcases (TransferCmd.mem_targets_condGoto ..).1 ht with rfl | rfl <;>
          exact ⟨.inr (.inr hW.entryReachable),
            by rw [hScR _ hW.entryReachable]; exact fun _ _ h => h⟩
    · dsimp only at hb0 hcmds hfin hgoto
      have hlab : l ∈ g.blocks.map (·.1) := List.mem_map.2 ⟨_, hb0, rfl⟩
      have hRl : R l := by
        rcases hl with h | h | h
        · exact absurd h.symm (wrapEntry_ne (.inl hlab))
        · exact absurd h.symm (wrapExit_ne (.inl hlab))
        · exact h
      obtain ⟨ts', hcw, htw⟩ := hW.blocksTyped l b0 hRl (List.lookup_of_mem_nodup _ hnd _ _ hb0)
      refine ⟨ts', by rw [hScR l hRl, hcmds]; exact CmdsScoped.of_wellTyped hcw, fun t ht => ?_⟩
      match ht0 : b0.transfer with
      | .finish md0 =>
        rw [hfin md0 ht0] at ht
        rcases (TransferCmd.mem_targets_condGoto ..).1 ht with rfl | rfl <;>
          exact ⟨.inr (.inl rfl), by rw [hScX]; exact fun _ _ h => by cases h⟩
      | .goto c0 lt0 lf0 md0 =>
        rw [hgoto _ _ _ _ ht0, ht0] at ht
        rw [ht0] at htw
        obtain ⟨hRt, hext⟩ := TypeSpec.TransferWellTyped.targets htw t ht
        exact ⟨.inr (.inr hRt), by rw [hScR t hRt]; exact hext⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, CmdsScoped.of_checks (posts_checks q), fun t ht => by simp at ht⟩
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
  -- The facts of the tree.
  have hty := exploreProcWith_cfg_typed (symExecCfg options E.exprEnv.config.fuel)
    symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_" free hb hF hfreeq
    hsig htext
  have hty' := runTyped_map_obls
    (fun o => { o with md := mark o.label o.md }) (fun _ => ⟨rfl, rfl, rfl⟩) hty
  rw [← hr', ← hu'] at hty'
  have hroot := exploreProcWith_cfg_rootEmpty (symExecCfg options E.exprEnv.config.fuel)
    symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_" free hb
  have hscoped := treeScoped_ptScoped (hr' ▸ treeScoped_map_obls
    (fun o => { o with md := mark o.label o.md })
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (exploreProcWith_cfg_scoped _ _ _ _ q .unit none _ _ free hb hF hfreeq hsig htext))
  obtain ⟨hshape, hnocont⟩ := hr' ▸ treeShaped_map_obls
    (fun o => { o with md := mark o.label o.md }) (fun _ => rfl)
    (exploreProcWith_cfg_treeShaped _ _ _ _ q .unit none _ _ free hb).1
    (exploreProcWith_cfg_treeShaped _ _ _ _ q .unit none _ _ free hb).2
  have hroot' : ∀ n, r'.nodes[0]? = some n → n.startSnap = ([], []) := by
    intro n hn
    rw [hr', Array.getElem?_map] at hn
    cases hm : (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
        symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
        (pol := .never) (procNamesFree := free)).result.nodes[0]? with
    | none => rw [hm] at hn; cases hn
    | some m =>
      rw [hm] at hn
      cases hn
      exact hroot m hm
  obtain ⟨vars, hdecls, -, hdeclsOK⟩ :=
    tree_blockVarDecls q.header.name.name hshape hnocont hroot' hty' axioms hcl
  have hnt := exploreProcWith_cfg_nodesT (symExecCfg options E.exprEnv.config.fuel)
    symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_" free hb hF hfreeq
    hsig htext hWs (Or.inl rfl) hsc (procStartStore_typed hfo _) (tKeys_procTypes _ q _ _ hfreeq)
  refine ⟨hshape, hnocont, hscoped.1, hscoped.2, ⟨vars, hdecls, hdeclsOK⟩, hroot', ⟨_, hty'⟩, ?_⟩
  rw [hr']
  exact nodesT_map_obls (fun o => { o with md := mark o.label o.md }) (fun _ => rfl) hnt

end -- public section

end Core.SymExec
