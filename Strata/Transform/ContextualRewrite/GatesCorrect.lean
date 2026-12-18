/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.CFGCorrect
public import Strata.Languages.Core.Logic.LangDef
import Strata.Util.ListUtilsProps

/-! # Replacing goals by `true` keeps the initial-environment gates

The walk and the graph driver of contextual rewriting change only goals, each to `true`
(`StmtsGoalsReplaced`, `CFGGoalsReplaced`). The goal `true` reads no variable, operator or
annotation, and every other part of a statement or block stays as written. So every field of
Core's gates, which reads the variables, operators, annotations, declarations, labels, loop
measures and init types of a body, holds of the rewritten body wherever it holds of the
original:

* `blockInitEnvWF_of_goalsReplaced`: the gate of statement lists, `BlockInitEnvWF`;
* `cfgInitEnvWF_of_goalsReplaced`: the gate of graphs, `CFGInitEnvWF`. -/

namespace Core.ContextualRewrite

open Lambda Imperative Core.Logic

public section

/-! ## Commands -/

/-- What a command whose goal is replaced declares, writes and reads: the same declarations,
    writes and init types, and no read, operator or annotated read the command does not
    have. -/
structure CmdSame (c c' : Command) : Prop where
  definedVars : ∀ b, HasVarsImp.definedVars (P := Expression) c' b =
    HasVarsImp.definedVars (P := Expression) c b
  modifiedVars : HasVarsImp.modifiedVars (P := Expression) c' =
    HasVarsImp.modifiedVars (P := Expression) c
  readVars : ∀ x ∈ HasVarsImp.readVars (P := Expression) c',
    x ∈ HasVarsImp.readVars (P := Expression) c
  getOps : ∀ o ∈ HasOpsImp.getOps (P := Expression) c', o ∈ HasOpsImp.getOps (P := Expression) c
  typedReadVars : ∀ p ∈ HasTypedVarsImp.typedReadVars (P := Expression) c',
    p ∈ HasTypedVarsImp.typedReadVars (P := Expression) c
  typedDefinedVars : HasTypedVarsImp.typedDefinedVars (P := Expression) c' =
    HasTypedVarsImp.typedDefinedVars (P := Expression) c
  initTypes : HasInitTypesImp.initTypes (P := Expression) c' =
    HasInitTypesImp.initTypes (P := Expression) c

/-- A command whose goal is replaced by `true` declares, writes and reads no more. -/
private theorem CmdGoalReplaced.cmdSame {c c' : Command} (h : CmdGoalReplaced c c') : CmdSame c c' := by
  cases h with
  | same => exact ⟨fun _ => rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => h, rfl, rfl⟩
  | assert | check =>
    have h1 : HasFvars.getFvars (P := Expression) (.true valueLoc) = [] := by
      simp [HasFvars.getFvars, Lambda.LExpr.true, Lambda.LExpr.boolConst]
    have h2 : HasOps.getOps (P := Expression) (.true valueLoc) = [] := by
      simp [HasOps.getOps, Lambda.LExpr.true, Lambda.LExpr.boolConst]
    have h3 : HasFvars.getTypedFvars (P := Expression) (.true valueLoc) = [] := by
      simp [HasFvars.getTypedFvars, Expression.typedFvars, Lambda.LExpr.true, Lambda.LExpr.boolConst]
    refine ⟨fun _ => rfl, rfl, fun x hx => ?_, fun o ho => ?_, fun p hp => ?_, rfl, rfl⟩ <;>
      simp_all [HasVarsImp.readVars, HasOpsImp.getOps, HasTypedVarsImp.typedReadVars,
        CmdExt.readVars, CmdExt.getOps, CmdExt.typedReadVars, Cmd.getVars, Cmd.getOps,
        Cmd.getTypedVars]

/-! ## Statements -/

/-- What a statement whose goals are replaced declares, writes and reads: the same
    declarations, writes, labels, loop measures and init types, no read the statement does
    not have, and the annotation and def-use checks it passes. -/
structure StmtSame (s s' : Statement) : Prop where
  definedVars : ∀ b, Stmt.definedVars s' b = Stmt.definedVars s b
  modifiedVars : Stmt.modifiedVars s' = Stmt.modifiedVars s
  getVars : ∀ x ∈ Stmt.getVars s', x ∈ Stmt.getVars s
  labels : Stmt.labels s' = Stmt.labels s
  measures : Stmt.measures s' = Stmt.measures s
  initTypes : Stmt.initTypes s' = Stmt.initTypes s
  typedDefinedVars : Stmt.typedDefinedVars s' = Stmt.typedDefinedVars s
  fvarTypes : ∀ Γ, Stmt.fvarTypesWellAnnotated Γ s → Stmt.fvarTypesWellAnnotated Γ s'
  defUse : ∀ V fs, Stmt.defUseWellFormed V fs s = true → Stmt.defUseWellFormed V fs s' = true

/-- `StmtSame` for statement lists. -/
structure StmtsSame (ss ss' : Statements) : Prop where
  definedVars : ∀ b, Block.definedVars ss' b = Block.definedVars ss b
  modifiedVars : Block.modifiedVars ss' = Block.modifiedVars ss
  getVars : ∀ x ∈ Block.getVars ss', x ∈ Block.getVars ss
  labels : Block.labels ss' = Block.labels ss
  measures : Block.measures ss' = Block.measures ss
  initTypes : Block.initTypes ss' = Block.initTypes ss
  fvarTypes : ∀ Γ, Block.fvarTypesWellAnnotated Γ ss → Block.fvarTypesWellAnnotated Γ ss'
  defUse : ∀ V fs, Block.defUseWellFormed V fs ss = true →
    Block.defUseWellFormed V fs ss' = true

mutual

/-- A statement whose goals are replaced by `true` declares, writes and reads no more. -/
private theorem StmtGoalsReplaced.stmtSame : ∀ {s s' : Statement}, StmtGoalsReplaced s s' →
    StmtSame s s'
  | _, _, .cmd hc => by
    have h := hc.cmdSame
    refine ⟨fun b => ?_, ?_, fun x hx => ?_, rfl, rfl, ?_, ?_, fun Γ hΓ => ?_,
      fun V fs hd => ?_⟩
    · simp only [Stmt.definedVars]; exact h.definedVars b
    · simp only [Stmt.modifiedVars]; exact h.modifiedVars
    · exact h.readVars x hx
    · exact h.initTypes
    · exact h.typedDefinedVars
    · exact fun x ty hx => hΓ x ty (h.typedReadVars _ hx)
    · simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at hd ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
      refine ⟨⟨⟨fun x hx => h1 x (h.readVars x hx), fun x hx => h2 x ?_⟩,
        fun x hx => h3 x ?_⟩, fun o ho => h4 o (h.getOps o ho)⟩
      · rwa [h.modifiedVars] at hx
      · rwa [h.definedVars] at hx
  | _, _, .block hs => by
    have h := hs.stmtsSame
    refine ⟨fun b => ?_, ?_, fun x hx => ?_, ?_, ?_, ?_, rfl, fun Γ hΓ => ?_,
      fun V fs hd => ?_⟩
    · simp only [Stmt.definedVars]; rw [h.definedVars]
    · simp only [Stmt.modifiedVars]; exact h.modifiedVars
    · exact h.getVars x hx
    · simp only [Stmt.labels]; exact h.labels
    · simp only [Stmt.measures]; exact h.measures
    · simp only [Stmt.initTypes]; exact h.initTypes
    · exact h.fvarTypes Γ hΓ
    · exact h.defUse V fs hd
  | _, _, .ite ht he => by
    have h1 := ht.stmtsSame
    have h2 := he.stmtsSame
    refine ⟨fun b => ?_, ?_, fun x hx => ?_, ?_, ?_, ?_, rfl, fun Γ hΓ => ?_,
      fun V fs hd => ?_⟩
    · simp only [Stmt.definedVars]; rw [h1.definedVars, h2.definedVars]
    · simp only [Stmt.modifiedVars]; rw [h1.modifiedVars, h2.modifiedVars]
    · simp only [Stmt.getVars, List.mem_append] at hx ⊢
      exact hx.imp (Or.imp_right (h1.getVars x)) (h2.getVars x)
    · simp only [Stmt.labels]; rw [h1.labels, h2.labels]
    · simp only [Stmt.measures]; rw [h1.measures, h2.measures]
    · simp only [Stmt.initTypes]; rw [h1.initTypes, h2.initTypes]
    · exact ⟨hΓ.1, h1.fvarTypes Γ hΓ.2.1, h2.fvarTypes Γ hΓ.2.2⟩
    · simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hd ⊢
      exact ⟨⟨hd.1.1, h1.defUse V fs hd.1.2⟩, h2.defUse V fs hd.2⟩
  | _, _, .loop hb => by
    have h := hb.stmtsSame
    refine ⟨fun b => ?_, ?_, fun x hx => ?_, ?_, ?_, ?_, rfl, fun Γ hΓ => ?_,
      fun V fs hd => ?_⟩
    · simp only [Stmt.definedVars]; rw [h.definedVars]
    · simp only [Stmt.modifiedVars]; exact h.modifiedVars
    · simp only [Stmt.getVars, List.mem_append] at hx ⊢
      exact hx.imp_right (h.getVars x)
    · simp only [Stmt.labels]; exact h.labels
    · simp only [Stmt.measures]; rw [h.measures]
    · simp only [Stmt.initTypes]; exact h.initTypes
    · exact ⟨hΓ.1, hΓ.2.1, hΓ.2.2.1, h.fvarTypes Γ hΓ.2.2.2⟩
    · simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hd ⊢
      exact ⟨hd.1, h.defUse V fs hd.2⟩
  | _, _, .exit => ⟨fun _ => rfl, rfl, fun _ h => h, rfl, rfl, rfl, rfl, fun _ h => h,
      fun _ _ h => h⟩

/-- A statement list whose goals are replaced by `true` declares, writes and reads no more. -/
private theorem StmtsGoalsReplaced.stmtsSame : ∀ {ss ss' : Statements}, StmtsGoalsReplaced ss ss' →
    StmtsSame ss ss'
  | _, _, .nil => ⟨fun _ => rfl, rfl, fun _ h => h, rfl, rfl, rfl, fun _ h => h,
      fun _ _ h => h⟩
  | _, _, .cons hs hr => by
    have h1 := hs.stmtSame
    have h2 := hr.stmtsSame
    refine ⟨fun b => ?_, ?_, fun x hx => ?_, ?_, ?_, ?_, fun Γ hΓ => ?_, fun V fs hd => ?_⟩
    · simp only [Block.definedVars]; rw [h1.definedVars, h2.definedVars]
    · simp only [Block.modifiedVars]; rw [h1.modifiedVars, h2.modifiedVars]
    · simp only [Block.getVars, List.mem_append] at hx ⊢
      exact hx.imp (h1.getVars x) (h2.getVars x)
    · simp only [Block.labels]; rw [h1.labels, h2.labels]
    · simp only [Block.measures]; rw [h1.measures, h2.measures]
    · simp only [Block.initTypes]; rw [h1.initTypes, h2.initTypes]
    · simp only [Block.fvarTypesWellAnnotated] at hΓ ⊢
      rw [h1.typedDefinedVars]
      exact ⟨h1.fvarTypes Γ hΓ.1, h2.fvarTypes _ hΓ.2⟩
    · simp only [Block.defUseWellFormed, Bool.and_eq_true] at hd ⊢
      rw [h1.definedVars]
      exact ⟨h1.defUse V fs hd.1, h2.defUse _ fs hd.2⟩

end

/-- **A statement list whose goals are replaced passes the gate wherever the list does.** -/
theorem blockInitEnvWF_of_goalsReplaced {params : InitEnvWFParams} {ss ss' : Statements}
    {ρ : Imperative.Env Expression} (hr : StmtsGoalsReplaced ss ss')
    (h : BlockInitEnvWF params ss ρ) : BlockInitEnvWF params ss' ρ := by
  have hs := hr.stmtsSame
  refine { h with
    readWritesDefined := fun x hx hnd => ?_
    defsUndefined := fun x hx => h.defsUndefined x (by rwa [hs.definedVars] at hx)
    definedVarsNotReserved := fun x hx =>
      h.definedVarsNotReserved x (by rwa [hs.definedVars] at hx)
    exitsNotReserved := fun l hl => h.exitsNotReserved l (by rwa [hs.labels] at hl)
    defUseOk := hs.defUse _ _ h.defUseOk
    initTypesInhabited := fun ty hty => h.initTypesInhabited ty (by rwa [hs.initTypes] at hty)
    fvarTypesOk := by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      exact ⟨Γ, hσ, hs.fvarTypes Γ hw⟩
    measuresTyped := fun m hm => h.measuresTyped m (by rwa [hs.measures] at hm) }
  rw [hs.definedVars] at hnd
  refine h.readWritesDefined x ?_ hnd
  simp only [Block.touchedVars, Block.modifiedOrDefinedVars, List.mem_append] at hx ⊢
  rw [hs.modifiedVars, hs.definedVars] at hx
  exact hx.imp_right (hs.getVars x)

/-! ## Graphs -/

/-- Lists related pointwise by `R` have `flatMap`s in the subset relation when related
    elements give lists in that relation. -/
private theorem rel₂_flatMap_sub {α β γ : Type} {R : α → β → Prop} {f : α → List γ}
    {g : β → List γ} {l : List α} {l' : List β} (h : List.Rel₂ R l l')
    (hfg : ∀ a b, R a b → ∀ x ∈ g b, x ∈ f a) : ∀ x ∈ l'.flatMap g, x ∈ l.flatMap f := by
  induction h with
  | nil => intro x hx; simp at hx
  | cons hab _ ih =>
    intro x hx
    simp only [List.flatMap_cons, List.mem_append] at hx ⊢
    exact hx.imp (hfg _ _ hab x) (ih x)

/-- **A graph whose goals are replaced passes the gate wherever the graph does.** -/
theorem cfgInitEnvWF_of_goalsReplaced {params : InitEnvWFParams} {cfg cfg' : DetCFG}
    {ρ : Imperative.Env Expression} (hr : CFGGoalsReplaced cfg cfg')
    (h : CFGInitEnvWF params cfg ρ) : CFGInitEnvWF params cfg' ρ := by
  obtain ⟨-, hb⟩ := hr
  have hcmds : ∀ {γ : Type} (f : Command → List γ),
      (∀ c c', CmdGoalReplaced c c' → f c = f c') →
      ∀ lb lb' : String × BasicBlock String Command Expression, (lb'.1 = lb.1 ∧
        lb'.2.transfer = lb.2.transfer ∧ List.Rel₂ CmdGoalReplaced lb.2.cmds lb'.2.cmds ∧
        lb'.2.md = lb.2.md) →
      lb.2.cmds.flatMap f = lb'.2.cmds.flatMap f :=
    fun f hf _ _ hl => hl.2.2.1.flatMap_eq hf
  have hdef : HasVarsImp.definedVars (P := Expression) cfg' false =
      HasVarsImp.definedVars (P := Expression) cfg false :=
    (hb.flatMap_eq (hcmds _ fun _ _ hc => (hc.cmdSame.definedVars false).symm)).symm
  have hmod : HasVarsImp.modifiedVars (P := Expression) cfg' =
      HasVarsImp.modifiedVars (P := Expression) cfg :=
    (hb.flatMap_eq (hcmds _ fun _ _ hc => hc.cmdSame.modifiedVars.symm)).symm
  have hinit : DetCFG.initTypes (P := Expression) cfg' = DetCFG.initTypes (P := Expression) cfg :=
    (hb.flatMap_eq (hcmds _ fun _ _ hc => hc.cmdSame.initTypes.symm)).symm
  have hread : ∀ x ∈ HasVarsImp.readVars (P := Expression) cfg',
      x ∈ HasVarsImp.readVars (P := Expression) cfg := by
    refine rel₂_flatMap_sub hb fun lb lb' hl x hx => ?_
    obtain ⟨_, blk'⟩ := lb'
    obtain ⟨_, blk⟩ := lb
    obtain ⟨-, ht, hc, hmd⟩ := hl
    simp only at ht hc hmd hx ⊢
    rw [ht, hmd] at hx
    simp only [List.mem_append] at hx ⊢
    exact hx.imp_left (Or.imp_left (rel₂_flatMap_sub hc (fun _ _ hc => hc.cmdSame.readVars) x))
  refine { h with
    readWritesDefined := fun x hx hnd => ?_
    defsUndefined := fun x hx => h.defsUndefined x (by rwa [hdef] at hx)
    definedVarsNotReserved := fun x hx => h.definedVarsNotReserved x (by rwa [hdef] at hx)
    initTypesInhabited := fun ty hty => h.initTypesInhabited ty (by
      change ty ∈ DetCFG.initTypes cfg' at hty
      rwa [hinit] at hty) }
  rw [hdef] at hnd
  refine h.readWritesDefined x ?_ hnd
  simp only [List.mem_append] at hx ⊢
  rw [hmod, hdef] at hx
  exact hx.imp_right (hread x)

end -- public section

end Core.ContextualRewrite
