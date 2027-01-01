/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimCFG
public import Strata.Languages.Core.PathExplorer.ProcStartCFG
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorer.RefSimCFG
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStart
import all Strata.Languages.Core.PathExplorer.RefSemWellTyped
import all Strata.Languages.Core.PathExplorer.ProcStartCFG
import Strata.Languages.Core.PathExplorer.Typing.CFG
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import Strata.Transform.PassiveVCGenCoreProgramProps
import Strata.Transform.ContextualRewriteProps
import Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.Typing.Preservation.SmallStep
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.InstExprTyping
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.DL.Imperative.BasicBlockProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.Util.HMapsProps
import Strata.DL.Lambda.LTyUnifyProps

/-! # Every configuration of a run of a CFG procedure meets the explorer's step conditions

Along a reference run of a procedure `q`'s wrapped CFG `W` (`wrapProcCFG q g`: an entry block of
the precondition assumes, `g`'s blocks with each `finish` a jump to an exit block, and the exit
block of the postcondition checks) from its entry configuration (`cfgEntryConfig`), every
configuration meets what the path explorer's CFG step simulation needs of the command or guard
it runs next (`CFGNextOK`).

The invariant (`RunTyCFG`) records, for every configuration of `W`, scopes its store conforms to
(`StoreHasTyping`):
* in `g`'s blocks, the type checker's per-block scopes (`CFGScopes`, `CFGWellTypedWith`), from
  which the rest of the block is typed (`CmdExtsWellTyped`, `TransferWellTyped`), as in the type
  checker's preservation theorem for CFG runs (`cfgStep_preserves_cfgConfigWellTyped`);
* in the entry and the exit block, the body scopes, which the type checker types the pre- and
  postconditions in (`ProcSpecTyped`).

The expressions' ground types come from the passive VC generator's typing of
`PassiveVC.verifyCFG q g` (`CFGPre`), their text facts from the premises on `W`'s expressions
and from the run's symbol prefix avoiding `q`'s names (`ProcNamesFree`).

Key results: `RunTyCFG.star`, `nextOK_of_runTyCFG`, and the public link of a CFG procedure's
run, `cfg_proc_failure_matched`.

The proofs reuse a private lemma of the structured link through `import all` of
`RefSemWellTyped` (`exprOK_of_typed`), a statement about a step of that proof, kept private
there.
-/

namespace Core.SymExec

open Imperative Lambda
open Strata.Util (HMaps)

public section

/-! ## The next expression -/

/-- An expression each of whose free variables is annotated with the type the typing `Γ` gives
    it, of a ground type, with ground annotations and operators at instances of `M`'s functions,
    meets what evaluation agreement needs (`ExprOK`) at a store conforming to `Γ` under `M`. -/
private theorem exprOK_of_scoped {M : ModeledFactory CoreLParams} {Γ : VarTyping Expression}
    {σ : SemanticStore Expression} {e : Expression.Expr} {τ : LMonoTy}
    (hfv : ∀ x t?, (x, t?) ∈ e.freeVars → ∃ s, t? = some s ∧ Γ x = some (.forAll [] s))
    (hσ : StoreHasTyping M σ Γ) (hT : e.HasTypeA [] τ) (hg : τ.IsGround)
    (hag : DefInline.annGround e = true) (hops : opsInstantiated M.factory e = true) :
    ExprOK M σ e := by
  refine exprOK_of_typed (ty := .forAll [] τ) ⟨τ, rfl, hg, fun x t? hx => ?_, hT⟩
    (fun x ty hx => ?_) hσ hag hops
  · obtain ⟨s, rfl, hs⟩ := hfv x t? hx
    obtain ⟨v, -, hvt⟩ := hσ x _ hs
    have hsv := ty_eq_of_valueOfTy hvt
    simp only [Lambda.LTy.forAll.injEq, true_and] at hsv
    exact ⟨s, rfl, by rw [hsv]; exact LSort.toMonoTy_isGround _⟩
  · have hx' : (x, ty) ∈ Expression.typedFvars e := hx
    obtain ⟨⟨y, t?⟩, hy, hm⟩ := List.mem_filterMap.1 hx'
    obtain ⟨s, rfl, hs⟩ := hfv y t? hy
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact hs

/-- The literal `true` meets `ExprOK` at every store. -/
private theorem exprOK_tt {M : ModeledFactory CoreLParams} {σ : SemanticStore Expression} :
    ExprOK M σ (HasBool.tt (P := Expression)) :=
  exprOK_of_scoped (Γ := fun _ => none)
    (fun _ _ h => by simp [HasBool.tt, Core.true, LExpr.boolConst] at h)
    (fun _ _ h => by cases h) (.const rfl) rfl rfl rfl

/-- A command's text as the explorer needs it (`CommandOK`): its text names no symbol
    (`cmdNoSym`) and each expression it evaluates meets `ExprOK`. -/
private theorem commandOK_of {pre : String} {M : ModeledFactory CoreLParams}
    {σ : SemanticStore Expression} {cmd : Command} (hns : cmdNoSym pre cmd = true)
    (hex : ∀ e ∈ Statement.cmdExprs cmd, ExprOK M σ e) : CommandOK pre M σ cmd := by
  cases cmd with
  | call => trivial
  | cmd b =>
    cases b with
    | init x ty e md =>
      cases e with
      | det e =>
        simp only [cmdNoSym, guardNoSym, Bool.and_eq_true, Bool.not_eq_true'] at hns
        exact ⟨hns.1, hns.2,
          hex e (by simp [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList])⟩
      | nondet =>
        simp only [cmdNoSym, guardNoSym, Bool.and_true, Bool.not_eq_true'] at hns
        exact hns
    | set x e md =>
      cases e with
      | det e =>
        exact ⟨hns, hex e (by simp [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList])⟩
      | nondet => trivial
    | assert l e md | check l e md | assume l e md | cover l e md =>
      exact ⟨hns, hex e (by simp [Statement.cmdExprs, Cmd.readExprs])⟩

/-- The expressions a base command evaluates, when its statement is well typed
    (`Statements.WellTyped`), have ground types. -/
private theorem cmdExprs_ground {Γ : VarTyping Expression} {b : Imperative.Cmd Expression}
    (h : Statements.WellTyped Γ [Stmt.cmd (CmdExt.cmd b)]) :
    ∀ e ∈ Statement.cmdExprs (CmdExt.cmd b : Command), ∃ τ, e.HasTypeA [] τ ∧ τ.IsGround := by
  obtain ⟨⟨hr, hc, -⟩, -⟩ := h
  simp only [Block.rhsTyped, Block.condsTyped, Stmt.rhsTyped, Stmt.condsTyped, and_true] at hr hc
  have typ : ∀ {e : Expression.Expr} {ty}, Expression.Typed e ty →
      ∃ τ, e.HasTypeA [] τ ∧ τ.IsGround := fun ⟨τ, _, hg, _, hT⟩ => ⟨τ, hT, hg⟩
  intro e he
  cases b with
  | init x ty r md =>
    cases r with
    | det r =>
      simp only [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, List.mem_singleton] at he
      subst he
      exact typ hr
    | nondet => simp [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList] at he
  | set x r md =>
    cases r with
    | det r =>
      simp only [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, List.mem_singleton] at he
      subst he
      obtain ⟨T, -, hT⟩ := hr x (by simp)
      exact typ hT
    | nondet => simp [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList] at he
  | assert l r md | check l r md | assume l r md | cover l r md =>
    simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton] at he
    subst he
    exact typ hc

/-- The expressions a base command the type checker types evaluates are typed in the scopes it
    runs from. -/
private theorem cmdExprs_wellTyped {C : LContext CoreLParams} {ts ts' : TypeSpec.TypeScopes}
    {b : Imperative.Cmd Expression} (h : TypeSpec.CmdWellTyped C ts b ts') :
    ∀ e ∈ Statement.cmdExprs (CmdExt.cmd b : Command),
      ∃ mty, TypeSpec.ExprWellTyped C ts e mty := by
  intro e he
  cases h <;>
    simp only [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, List.mem_singleton,
      List.not_mem_nil] at he <;>
    subst he <;> exact ⟨_, by assumption⟩

/-! ## Stores -/

/-- **The entry store conforms to the body scopes** of a procedure over global scopes that bind
    nothing, for entry values of `M` of the formals' types (`EntryValuesOK`) and formals meeting
    `ProcFormalsOK`. -/
private theorem procEntryStore_bodyTyped {p : Procedure} {M : ModeledFactory CoreLParams}
    {ent : CoreIdent → SemValue} {ts : TypeSpec.TypeScopes} (hts : ∀ x, ts.find? x = none)
    (hwf : ProcFormalsOK p) (hent : EntryValuesOK M p ent) :
    StoreHasTyping M (procEntryStore p ent) (TypeSpec.procBodyScopes ts p).find? := by
  intro x ty hx
  rcases TypeSpec.procBodyScopes_find?_some (hts x) hwf.inputsNodup hwf.outputsNodup hx with
    ⟨t, hmem, rfl⟩ | ⟨hnot, t, hmem, rfl⟩ | ⟨-, -, g0, t, hmem, rfl, rfl⟩
  · exact ⟨_, procEntryStore_formal_hasTy hwf hent (by
      unfold procFormals; exact List.mem_append_left _ hmem)⟩
  · exact ⟨_, procEntryStore_formal_hasTy hwf hent (by
      unfold procFormals
      exact List.mem_append_right _ (List.mem_filter.2 ⟨hmem, by simpa using hnot⟩))⟩
  · have hgt := List.mem_filter.1 hmem
    exact ⟨_, procEntryStore_old_hasTy hwf hent hgt.1 hgt.2⟩

/-- A check keeps the store. -/
private theorem check_keeps_store {π : String → Option Procedure} {F : Expression.Factory}
    {σ σ' : SemanticStore Expression} {c : Command} {evs : Trace Expression}
    (hc : CmdKeepsScopes c) (h : EvalCommandE π F σ c σ' evs) : σ' = σ := by
  cases c with
  | cmd b =>
    have hb := evalCommandE_cmd_inv h
    cases b with
    | assert => exact (EvalCmdE.assert_inv hb).1
    | check => exact (EvalCmdE.check_inv hb).1
    | assume => exact (EvalCmdE.assume_inv hb).1
    | cover => exact (EvalCmdE.cover_inv hb).1
    | _ => exact hc.elim
  | call => exact hc.elim

/-- A command the type checker types from scopes `ts` to `ts'` takes a store conforming to `ts`
    to one conforming to `ts'`. -/
private theorem cmd_keeps_typing {π : String → Option Procedure} {F : Expression.Factory}
    {C : LContext CoreLParams} {P : Program} {ts ts' : TypeSpec.TypeScopes} {c : Command}
    {σ σ' : SemanticStore Expression} {evs : Trace Expression}
    (hc : TypeSpec.CmdExtWellTyped C P ts c ts') (hs : StoreHasTyping F σ ts.find?)
    (he : EvalCommandE π F σ c σ' evs) : StoreHasTyping F σ' ts'.find? := by
  have hid : LMonoTy.subst Subst.empty = id := funext LMonoTy.subst_nil
  have h := TypeSpec.CmdExtWellTyped.preserves_storeHasTyping (S := Subst.empty) hc
    (by rw [hid, mapCmdTys_id]) (by rw [TypeSpec.TypeScopes.instVarTyping_empty]; exact hs) he
  rwa [TypeSpec.TypeScopes.instVarTyping_empty] at h

/-! ## Typing along a run of the wrapped CFG -/

/-- **What a reference configuration of `q`'s wrapped CFG keeps of the typing of its text**, for
    `g`'s per-block scopes `Γs` on the labels `R` and the body scopes `bs`:
    * at the entry or the exit block, the store conforms to `bs`; at a block `l` of `g` in `R`,
      to `Γs l`;
    * in the entry block, the commands left are precondition assumes, and the store conforms to
      `bs`; in the exit block, the commands left are postcondition checks, and the store
      conforms to `bs`;
    * in a block of `g` in `R`, the commands left are a suffix of the block's, typed from scopes
      the store conforms to, which declare every variable `bs` declares, to scopes the block's
      transfer is typed in, and the transfer is the block's, wrapped (`WrapT`). -/
private def RunTyCFG (C : LContext CoreLParams) (P : Program) (q : Procedure) (g : Core.DetCFG)
    (R : String → Prop) (Γs : String → TypeSpec.TypeScopes) (bs : TypeSpec.TypeScopes) :
    CFGConfig String Command Expression → Prop
  | .atBlock W l ρ => W = wrapProcCFG q g ∧
      ((l = wrapEntry g ∨ l = wrapExit g) ∧ StoreHasTyping ρ.factory ρ.store bs.find? ∨
        R l ∧ StoreHasTyping ρ.factory ρ.store (Γs l).find?)
  | .inBlock W l cs tr ρ => W = wrapProcCFG q g ∧
      ((l = wrapEntry g ∧ cs <:+ (procPres q).map CmdExt.cmd ∧ tr = .jump g.entry ∧
          StoreHasTyping ρ.factory ρ.store bs.find?) ∨
        (l = wrapExit g ∧ cs <:+ (procPosts q).map CmdExt.cmd ∧ tr = .finish #[] ∧
          StoreHasTyping ρ.factory ρ.store bs.find?) ∨
        (R l ∧ ∃ b0 tsc ts', g.blocks.lookup l = some b0 ∧ cs <:+ b0.cmds ∧ WrapT g b0 tr ∧
          StoreHasTyping ρ.factory ρ.store tsc.find? ∧ TypeSpec.ScopeExtends bs tsc ∧
          TypeSpec.CmdExtsWellTyped C P tsc cs ts' ∧
          TypeSpec.TransferWellTyped C R Γs ts' b0.transfer))
  | .terminal _ => True

section RunTy

variable {C : LContext CoreLParams} {P : Program} {q : Procedure} {g : Core.DetCFG}
  {R : String → Prop} {Γs : String → TypeSpec.TypeScopes} {bs : TypeSpec.TypeScopes}

/-- A jump out of a block of `g` whose commands are done, from scopes the store conforms to,
    goes to a configuration meeting `RunTyCFG`. -/
private theorem runTyCFG_jump {b0 : BasicBlock String Command Expression}
    {tr : TransferCmd String Expression} {tsc ts' : TypeSpec.TypeScopes}
    {ρ : Imperative.Env Expression} (hwt : WrapT g b0 tr)
    (hs : StoreHasTyping ρ.factory ρ.store tsc.find?) (hbs : TypeSpec.ScopeExtends bs tsc)
    (he : HMaps.Equiv ts' tsc) (htr : TypeSpec.TransferWellTyped C R Γs ts' b0.transfer)
    {t : String} (ht : t ∈ tr.targets) :
    RunTyCFG C P q g R Γs bs (.atBlock (wrapProcCFG q g) t ρ) := by
  match ht0 : b0.transfer with
  | .finish md0 =>
    rw [hwt.1 md0 ht0] at ht
    obtain rfl | rfl := (TransferCmd.mem_targets_condGoto ..).1 ht <;>
      exact ⟨rfl, .inl ⟨.inr rfl, fun x ty hx => hs x ty (hbs x ty hx)⟩⟩
  | .goto c0 lt0 lf0 md0 =>
    rw [hwt.2 _ _ _ _ ht0, ht0] at ht
    rw [ht0] at htr
    obtain ⟨hRt, hext⟩ := TypeSpec.TransferWellTyped.targets htr t ht
    exact ⟨rfl, .inr ⟨hRt, fun x ty hx => hs x ty (by
      rw [← HMaps.Equiv.find? he x]; exact hext x ty hx)⟩⟩

/-- **One reference step keeps `RunTyCFG`**, for `g` typed by the type checker
    (`CFGWellTypedWith`) over the body scopes `bs`. -/
private theorem RunTyCFG.step {π : String → Option Procedure}
    (hW : TypeSpec.CFGWellTypedWith P C bs g R Γs)
    {c c' : CFGConfig String Command Expression} {evs : Trace Expression}
    (h : StepCFGE Expression (EvalCommandE π) c evs c') (hty : RunTyCFG C P q g R Γs bs c) :
    RunTyCFG C P q g R Γs bs c' := by
  have hnd := hW.labelsNodup
  -- A jump to a target of the entry block's jump.
  have entry_jump : ∀ {t : String} {ρ : Imperative.Env Expression},
      StoreHasTyping ρ.factory ρ.store bs.find? →
      t ∈ (TransferCmd.jump (P := Expression) g.entry).targets →
      RunTyCFG C P q g R Γs bs (.atBlock (wrapProcCFG q g) t ρ) := by
    intro t ρ hs ht
    obtain rfl | rfl := (TransferCmd.mem_targets_condGoto ..).1 ht <;>
      exact ⟨rfl, .inr ⟨hW.entryReachable, fun x ty hx => hs x ty (hW.entryScope x ty hx)⟩⟩
  cases h with
  | fetch hlk =>
    obtain ⟨rfl, ⟨hl, hs⟩ | ⟨hR, hs⟩⟩ := hty
    · rcases hl with rfl | rfl
      · rw [wrapProcCFG, wrapCFG_lookup_entry _ _ hnd] at hlk
        cases hlk
        exact ⟨rfl, .inl ⟨rfl, List.suffix_refl _, rfl, hs⟩⟩
      · rw [wrapProcCFG, wrapCFG_lookup_exit _ _ hnd] at hlk
        cases hlk
        exact ⟨rfl, .inr (.inl ⟨rfl, List.suffix_refl _, rfl, hs⟩)⟩
    · obtain ⟨b0, hb0⟩ := hW.blocksExist _ hR
      obtain ⟨b', hlk', hcmds, hwt⟩ :=
        wrapCFG_lookup ((procPres q).map CmdExt.cmd) ((procPosts q).map CmdExt.cmd) hnd hb0
      rw [wrapProcCFG, hlk'] at hlk
      rw [← Option.some.inj hlk]
      obtain ⟨ts', hcs, htr⟩ := hW.blocksTyped _ b0 hR hb0
      refine ⟨rfl, .inr (.inr ⟨hR, b0, Γs _, ts', hb0, ?_, hwt, hs, hW.scopesKeepBody _ hR, ?_,
        htr⟩)⟩
      · show b'.cmds <:+ b0.cmds
        rw [hcmds]
        exact List.suffix_refl _
      · show TypeSpec.CmdExtsWellTyped C P (Γs _) b'.cmds ts'
        rw [hcmds]
        exact hcs
  | step_cmd hev =>
    obtain ⟨rfl, ⟨rfl, hsuf, htr, hs⟩ | ⟨rfl, hsuf, htr, hs⟩ |
      ⟨hR, b0, tsc, ts', hb0, hsuf, hwt, hs, hbs, hcs, htr⟩⟩ := hty
    · rw [check_keeps_store (pres_checks q _ (hsuf.subset List.mem_cons_self)) hev]
      exact ⟨rfl, .inl ⟨rfl, (List.suffix_cons _ _).trans hsuf, htr, hs⟩⟩
    · rw [check_keeps_store (posts_checks q _ (hsuf.subset List.mem_cons_self)) hev]
      exact ⟨rfl, .inr (.inl ⟨rfl, (List.suffix_cons _ _).trans hsuf, htr, hs⟩)⟩
    · cases hcs with
      | cons _ ts1 _ _ _ hc0 hrest =>
        exact ⟨rfl, .inr (.inr ⟨hR, b0, ts1, ts', hb0, (List.suffix_cons _ _).trans hsuf, hwt,
          cmd_keeps_typing hc0 hs hev,
          fun x ty hx => TypeSpec.CmdExtWellTyped.scopeExtends hc0 x ty (hbs x ty hx), hrest,
          htr⟩)⟩
  | goto_true _ =>
    obtain ⟨rfl, ⟨rfl, -, htr, hs⟩ | ⟨rfl, -, htr, -⟩ |
      ⟨hR, b0, tsc, ts', hb0, -, hwt, hs, hbs, hcs, htr⟩⟩ := hty
    · rw [← htr] at entry_jump
      exact entry_jump hs TransferCmd.mem_targets_goto.1
    · cases htr
    · cases hcs with
      | nil _ _ he => exact runTyCFG_jump hwt hs hbs he htr TransferCmd.mem_targets_goto.1
  | goto_false _ =>
    obtain ⟨rfl, ⟨rfl, -, htr, hs⟩ | ⟨rfl, -, htr, -⟩ |
      ⟨hR, b0, tsc, ts', hb0, -, hwt, hs, hbs, hcs, htr⟩⟩ := hty
    · rw [← htr] at entry_jump
      exact entry_jump hs TransferCmd.mem_targets_goto.2
    · cases htr
    · cases hcs with
      | nil _ _ he => exact runTyCFG_jump hwt hs hbs he htr TransferCmd.mem_targets_goto.2
  | nondet_true =>
    obtain ⟨rfl, ⟨rfl, -, htr, -⟩ | ⟨rfl, -, htr, -⟩ |
      ⟨hR, b0, tsc, ts', hb0, -, hwt, hs, hbs, hcs, htr⟩⟩ := hty
    · cases htr
    · cases htr
    · cases hcs with
      | nil _ _ he => exact runTyCFG_jump hwt hs hbs he htr TransferCmd.mem_targets_goto.1
  | nondet_false =>
    obtain ⟨rfl, ⟨rfl, -, htr, -⟩ | ⟨rfl, -, htr, -⟩ |
      ⟨hR, b0, tsc, ts', hb0, -, hwt, hs, hbs, hcs, htr⟩⟩ := hty
    · cases htr
    · cases htr
    · cases hcs with
      | nil _ _ he => exact runTyCFG_jump hwt hs hbs he htr TransferCmd.mem_targets_goto.2
  | finish =>
    obtain ⟨rfl, ⟨rfl, -, htr, -⟩ | ⟨rfl, -, -, -⟩ |
      ⟨hR, b0, tsc, ts', hb0, -, hwt, -, -, -, -⟩⟩ := hty
    · cases htr
    · trivial
    · match ht0 : b0.transfer with
      | .finish md0 => cases (hwt.1 md0 ht0)
      | .goto c0 lt0 lf0 md0 => cases (hwt.2 _ _ _ _ ht0).trans ht0

/-- **`RunTyCFG` holds along every reference run from a configuration that has it.** -/
private theorem RunTyCFG.star {π : String → Option Procedure}
    (hW : TypeSpec.CFGWellTypedWith P C bs g R Γs)
    {c c' : CFGConfig String Command Expression} {evs : Trace Expression}
    (h : StepCFGStarE Expression (EvalCommandE π) c evs c') (hc : RunTyCFG C P q g R Γs bs c) :
    RunTyCFG C P q g R Γs bs c' := by
  induction h with
  | refl => exact hc
  | step _ _ _ _ _ hs _ ih => exact ih (RunTyCFG.step hW hs hc)

end RunTy

/-! ## The next step -/

/-- The text facts of a command of a block of the wrapped CFG: its text names no symbol of the
    run's prefix, and its expressions have ground annotations and operators at instances of the
    factory's functions. -/
private theorem wrapped_cmd_text {pre : String} {F : Lambda.Factory CoreLParams}
    {W : Core.DetCFG} (hns : CFGNoSym pre W)
    (hag : (ContextualRewrite.cfgExprs W).all DefInline.annGround = true)
    (hops : (ContextualRewrite.cfgExprs W).all (opsInstantiated F) = true)
    {lb : String × BasicBlock String Command Expression} (hlb : lb ∈ W.blocks) {cmd : Command}
    (hc : cmd ∈ lb.2.cmds) :
    cmdNoSym pre cmd = true ∧ ∀ e ∈ Statement.cmdExprs cmd,
      DefInline.annGround e = true ∧ opsInstantiated F e = true :=
  ⟨List.all_eq_true.1 (hns lb hlb).1 cmd hc, fun e he =>
    ⟨List.all_eq_true.1 hag e (ContextualRewrite.mem_cfgExprs_cmd hlb hc he),
      List.all_eq_true.1 hops e (ContextualRewrite.mem_cfgExprs_cmd hlb hc he)⟩⟩

/-- **A reference configuration meeting `RunTyCFG` meets the explorer's needs of its text.** For
    `g` typed by the type checker over the body scopes of `q` (`CFGWellTypedWith`), `q`'s pre-
    and postconditions typed (`ProcSpecTyped`), `verifyCFG q g` meeting `CFGPre`, `g`'s commands
    kept by `typeOldSnapshot`, and the wrapped CFG naming no symbol of the prefix, with ground
    annotations and operators at instances of `M`'s functions: a configuration of the wrapped
    CFG under `M`'s factory meeting `RunTyCFG` meets `CFGNextOK`. -/
private theorem nextOK_of_runTyCFG {pre : String} {M : ModeledFactory CoreLParams}
    {C : LContext CoreLParams} {P : Program} {q : Procedure} {g : Core.DetCFG}
    {R : String → Prop} {Γs : String → TypeSpec.TypeScopes} {ts : TypeSpec.TypeScopes}
    (hts : ∀ x, ts.find? x = none)
    (hW : TypeSpec.CFGWellTypedWith P C (TypeSpec.procBodyScopes ts q) g R Γs)
    (hspec : ProcSpecTyped q) (hCP : PassiveVC.CFGPre (PassiveVC.verifyCFG q g))
    (hsnap : CFGSnapshotsTyped g) (hns : CFGNoSym pre (wrapProcCFG q g))
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all (opsInstantiated M.factory) =
      true) :
    ∀ x, RunTyCFG C P q g R Γs (TypeSpec.procBodyScopes ts q) x → x.getEnv.factory = M →
      CFGNextOK pre M x := by
  have hnd := hW.labelsNodup
  obtain ⟨C', ts', hts', hpre, hpost⟩ := hspec
  obtain ⟨Γ, hΓ⟩ := hCP.2.1
  -- The body scopes declare as those of the pre- and postconditions.
  have hbs : ∀ x, (TypeSpec.procBodyScopes ts' q).find? x =
      (TypeSpec.procBodyScopes ts q).find? x := TypeSpec.procBodyScopes_find?_eq hts' hts q
  have hentry := List.mem_of_lookup_eq_some
    (wrapCFG_lookup_entry ((procPres q).map CmdExt.cmd) ((procPosts q).map CmdExt.cmd) hnd)
  have hexit := List.mem_of_lookup_eq_some
    (wrapCFG_lookup_exit ((procPres q).map CmdExt.cmd) ((procPosts q).map CmdExt.cmd) hnd)
  intro x hty hfac
  cases x with
  | atBlock => trivial
  | terminal => trivial
  | inBlock W l cs tr ρ =>
    simp only [CFGConfig.getEnv] at hfac
    subst hfac
    obtain ⟨rfl, hcase⟩ := hty
    cases cs with
    | cons cmd cs =>
      show CommandOK pre ρ.factory ρ.store cmd
      rcases hcase with ⟨rfl, hsuf, -, hs⟩ | ⟨rfl, hsuf, -, hs⟩ |
        ⟨hR, b0, tsc, ts1, hb0, hsuf, hwt, hs, -, hcs, -⟩
      · -- A precondition assume, typed over the inputs.
        have hc := hsuf.subset List.mem_cons_self
        obtain ⟨hn, htext⟩ := wrapped_cmd_text hns hag hops hentry hc
        refine commandOK_of hn fun e he => ?_
        have htx := htext e he
        simp only [procPres, Check.assumes, List.map_map, List.mem_map] at hc
        obtain ⟨⟨lbl, chk⟩, hm, rfl⟩ := hc
        have hew := hpre chk (by
          rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem (f := Prod.snd) hm)
        change e ∈ [chk.expr] at he
        rw [List.mem_singleton] at he
        subst he
        exact exprOK_of_scoped (fun y t? hy => by
            obtain ⟨s, rfl, hy'⟩ := TypeSpec.ExprWellTyped.freeVars_typed hew y t? hy
            exact ⟨s, rfl, by
              rw [← hbs]; exact TypeSpec.procBodyScopes_of_procInputScopes hts' hy'⟩)
          hs hew.1 rfl htx.1 htx.2
      · -- A postcondition check, typed over the body scopes, or `assume true`.
        have hc := hsuf.subset List.mem_cons_self
        obtain ⟨hn, htext⟩ := wrapped_cmd_text hns hag hops hexit hc
        refine commandOK_of hn fun e he => ?_
        have htx := htext e he
        simp only [procPosts, Check.asserts, List.map_map, List.mem_map] at hc
        obtain ⟨⟨lbl, chk⟩, hm, rfl⟩ := hc
        simp only [Function.comp] at he
        cases hattr : chk.attr with
        | Free =>
          simp only [hattr] at he
          change e ∈ [HasBool.tt] at he
          rw [List.mem_singleton] at he
          subst he
          exact exprOK_tt
        | Default =>
          simp only [hattr] at he
          change e ∈ [chk.expr] at he
          rw [List.mem_singleton] at he
          subst he
          have hew := hpost chk (by
            rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem (f := Prod.snd) hm)
          exact exprOK_of_scoped (fun y t? hy => by
              obtain ⟨s, rfl, hy'⟩ := TypeSpec.ExprWellTyped.freeVars_typed hew y t? hy
              exact ⟨s, rfl, by rw [← hbs]; exact hy'⟩)
            hs hew.1 rfl htx.1 htx.2
      · -- A command of `g`, typed by the type checker.
        obtain ⟨b', hlk', hcmds, -⟩ :=
          wrapCFG_lookup ((procPres q).map CmdExt.cmd) ((procPosts q).map CmdExt.cmd) hnd hb0
        have hc0 : cmd ∈ b0.cmds := hsuf.subset List.mem_cons_self
        have hlb : (l, b') ∈ (wrapProcCFG q g).blocks := List.mem_of_lookup_eq_some hlk'
        obtain ⟨hn, htext⟩ := wrapped_cmd_text hns hag hops hlb (by rw [hcmds]; exact hc0)
        cases hcs with
        | cons _ _ _ _ _ hcw _ =>
          cases hcw with
          | call => trivial
          | cmd =>
            rename_i hcb
            refine commandOK_of hn fun e he => ?_
            obtain ⟨mty, hew⟩ := cmdExprs_wellTyped hcb e he
            -- The source `verifyCFG q g` holds the command, with a ground type for `e`.
            obtain ⟨lb', hlb', hc'⟩ := PassiveVC.cmds_bracket
              (reqs := PassiveVC.headerTypeDecls q.header ++ PassiveVC.oldSnapshotDecls q.header ++
                PassiveVC.requiresAssumes q.spec) (ens := PassiveVC.ensuresCmds q.spec) _
              (List.mem_of_lookup_eq_some hb0) _ hc0
            obtain ⟨Γ', hwt'⟩ := cmd_wt_of_cfgWellTyped hΓ hlb' hc'
            rw [hsnap _ (List.mem_of_lookup_eq_some hb0) _ hc0] at hwt'
            obtain ⟨τ, hT, hg⟩ := cmdExprs_ground hwt' e he
            exact exprOK_of_scoped hew.freeVars_typed hs hT hg (htext e he).1
              (htext e he).2
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        show exprNoSym pre p = true ∧ ExprOK ρ.factory ρ.store p
        rcases hcase with ⟨rfl, -, htr, -⟩ | ⟨rfl, -, htr, -⟩ |
          ⟨hR, b0, tsc, ts1, hb0, -, hwt, hs, -, hcs, htr⟩
        · simp only [TransferCmd.jump_eq_condGoto, TransferCmd.condGoto, TransferCmd.goto.injEq,
            ExprOrNondet.det.injEq] at htr
          obtain ⟨rfl, -⟩ := htr
          exact ⟨exprNoSym_tt, exprOK_tt⟩
        · cases htr
        · cases hcs with
          | nil _ _ he =>
            match ht0 : b0.transfer with
            | .finish md0 =>
              have h := hwt.1 md0 ht0
              simp only [TransferCmd.jump_eq_condGoto, TransferCmd.condGoto,
                TransferCmd.goto.injEq, ExprOrNondet.det.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact ⟨exprNoSym_tt, exprOK_tt⟩
            | .goto (.det p0) lt0 lf0 md0 =>
              have h := (hwt.2 _ _ _ _ ht0).trans ht0
              simp only [TransferCmd.condGoto, TransferCmd.goto.injEq, ExprOrNondet.det.injEq]
                at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              rw [ht0] at htr
              cases htr with
              | condGoto _ _ _ _ hew _ _ _ _ =>
                obtain ⟨b', hlk', -, hwt'⟩ := wrapCFG_lookup ((procPres q).map CmdExt.cmd)
                  ((procPosts q).map CmdExt.cmd) hnd hb0
                have hlb : (l, b') ∈ (wrapProcCFG q g).blocks := List.mem_of_lookup_eq_some hlk'
                have htb : b'.transfer = .condGoto p lt lf md := by
                  rw [hwt'.2 _ _ _ _ ht0, ht0]
                have hn := (hns _ hlb).2
                rw [htb] at hn
                exact ⟨hn, exprOK_of_scoped (fun y t? hy => by
                    obtain ⟨s, rfl, hy'⟩ := TypeSpec.ExprWellTyped.freeVars_typed hew y t? hy
                    exact ⟨s, rfl, by rw [← HMaps.Equiv.find? he y]; exact hy'⟩)
                  hs hew.1 rfl
                  (List.all_eq_true.1 hag p (ContextualRewrite.mem_cfgExprs_guard hlb htb))
                  (List.all_eq_true.1 hops p (ContextualRewrite.mem_cfgExprs_guard hlb htb))⟩
            | .goto .nondet lt0 lf0 md0 => cases (hwt.2 _ _ _ _ ht0).trans ht0
      | nondetGoto => trivial
      | finish => trivial

/-- The entry configuration of a run of `q`'s wrapped CFG meets `RunTyCFG`, for entry values of
    `M` of the formals' types and formals meeting `ProcFormalsOK`. -/
private theorem runTyCFG_entry {C : LContext CoreLParams} {P : Program} {q : Procedure}
    {g : Core.DetCFG} {R : String → Prop} {Γs : String → TypeSpec.TypeScopes}
    {ts : TypeSpec.TypeScopes} (hts : ∀ x, ts.find? x = none) {M : ModeledFactory CoreLParams}
    {ent : CoreIdent → SemValue} (hwf : ProcFormalsOK q) (hent : EntryValuesOK M q ent) :
    RunTyCFG C P q g R Γs (TypeSpec.procBodyScopes ts q) (cfgEntryConfig M q g ent) :=
  ⟨rfl, .inl ⟨.inl rfl, procEntryStore_bodyTyped hts hwf hent⟩⟩

/-! ## Linking a run of a CFG procedure -/

/-- **A failing check of a run of a CFG procedure has a matching obligation**: under a factory
    meeting `ExplorerFactoryOK`, for a per-path run of the path explorer over `q` that is
    complete, every reference run of `q`'s wrapped CFG (`wrapProcCFG q g`) from its entry
    configuration (`cfgEntryConfig`), at entry values of the formals' types (`EntryValuesOK`),
    whose last event is an `assert` or `cover` after assumptions that hold has an obligation in
    the run's tree (`chainObls`) that matches the event under some values of its symbols
    (`ObMatches`). The CFG is typed by the type checker's per-block scopes (`CFGScopes`), the
    contract is typed (`ProcSpecTyped`), `verifyCFG q g` meets `CFGPre`, the formals meet
    `ProcFormalsOK`, the run's symbols avoid `q`'s names (`ProcNamesFree`), and the wrapped
    CFG's expressions have ground annotations and operators at instances of the factory's
    functions. For the merge policy `never` only, it is the link of a CFG procedure under the
    type checker's per-block scopes; `cfg_proc_failure_matched_anyPolicy`
    (`PathExplorer/RefSimMergeCoverCFG`) covers every merge policy, for a procedure the type
    checker accepts over global scopes that bind nothing. -/
theorem cfg_proc_failure_matched {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (M : ModeledFactory CoreLParams) (q : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {g : Core.DetCFG} {o : Bool}
    (hb : q.body = .cfg g o) {π : String → Option Procedure}
    (hCP : PassiveVC.CFGPre (PassiveVC.verifyCFG q g)) (hscope : CFGScopes q g)
    (hspec : ProcSpecTyped q)
    (hfo : ProcFormalsOK q)
    (hF : ExplorerFactoryOK M.factory) {free : Bool} (hfree : ProcNamesFree free q)
    {ent : CoreIdent → SemValue} (hent : EntryValuesOK M q ent)
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all (opsInstantiated M.factory) =
      true)
    {evsT : Trace Expression} {cEnd : CFGConfig String Command Expression}
    (hrun : StepCFGStarE Expression (EvalCommandE π) (cfgEntryConfig M q g ent) evsT cEnd)
    (hc : (exploreProcWith cfg maxSteps runFuel M.factory q cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ i, ∃ o ∈ chainObls (exploreProcWith cfg maxSteps runFuel M.factory q cl start?
      extraNames tag (pol := .never) (procNamesFree := free)).result.nodes i,
      ∃ V, ObMatches M V o ev := by
  have hsnap := hscope.snapshotsTyped
  obtain ⟨P, C, ts, R, Γs, hts, hW⟩ := hscope
  have hns := (procStart_cfg_below cfg M.factory q extraNames tag hb hF.wf free hfree).1
  have hty0 : RunTyCFG C P q g R Γs (TypeSpec.procBodyScopes ts q) (cfgEntryConfig M q g ent) :=
    runTyCFG_entry hts hfo hent
  exact cfg_proc_linkW cfg maxSteps runFuel M q cl start? extraNames tag hb hF hfree hfo hent hrun
    (fun _ x h => nextOK_of_runTyCFG hts hW hspec hCP hsnap hns hag hops x
      (RunTyCFG.star hW h hty0) (StepCFGStarE.preserves_factory h).symm) hc htr hA hev

end -- public section

end Core.SymExec
