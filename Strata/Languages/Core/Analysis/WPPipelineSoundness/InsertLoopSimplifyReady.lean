/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.InstWellFormedSemanticsEval
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopPolyReady
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecordedDef
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyRuntime
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrecondElimGate
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.PrecondElimGate
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAsserts
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAssertsPhase
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
import all Strata.Transform.InsertLoopInvariantAssertsProps
import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.Transform.Simplify
import all Strata.Transform.CoreTransform
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeRun

/-! # Inserting loop checks keeps what Simplify needs at every instance

The checks the phase inserts around and inside a loop assert and assume its invariants, the
negation of its guard and the bounds of its measure, and declare the measure snapshot as an
integer. Simplify's readiness (`SimplifyReadyAtInstances`) checks the expressions of loop bodies
but not the guards, invariants and measures of the loops, so the phase keeps it only when those
are accepted by Simplify under the typing at the loop (`Block.loopExprsOKIn`) and no loop body
redeclares a variable its measure or invariants read (`Block.loopReadsKept`), the checks after
the body reading them under the typing the body leaves. Simplify's factory reads no procedure
body (`programFactory_eraseBody`), so it is the same before and after the phase, and in the
totalized segment it has Core's `Bool.Not` and `Int.Lt`. Under these, a checked body is
accepted wherever its source is (`blockRel_exprsOK`), and the phase keeps
`SimplifyReadyAtInstances` (`insertLoop_simplifyReady_of_extra`) and `PolyReady`
(`insertLoop_polyReady_of_loopFacts`).

Key definitions: `Block.loopExprsOKIn`, `Block.loopReadsKept`, `InsertLoopLoopExprsOK`,
`InsertLoopLoopReadsKept`.
Key theorems: `exprOK_congr`, `programFactory_eraseBody`, `insertLoop_simplifyReady_of_extra`,
`insertLoop_polyReady_of_loopFacts`, `exprOK_not`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.InsertLoopPhase
open Core.Specification.Analysis.WPPipeline.InsertLoopPhaseFacts

open Core Imperative Lambda Imperative.InsertLoopInvAsserts Core.Logic
open _root_.Core.Specification.Analysis.WPPipeline.PrecondElim (extendBlock extendBlock_of_not_mem)

variable {mp : String}

/-! ## What Simplify asks of the inserted conditions -/

/-- **`Simplify.ExprOK` reads the typing only at the variables of the expression.** -/
theorem exprOK_congr {F : Lambda.Factory CoreLParams} {Γ Γ' : VarTyping Expression}
    {e : Expression.Expr} {ty : Expression.Ty}
    (h : ∀ x ∈ HasFvars.getFvars (P := Expression) e, Γ' x = Γ x)
    (he : Simplify.ExprOK F Γ e ty) : Simplify.ExprOK F Γ' e ty := by
  obtain ⟨⟨τ, hτ, hg, hv, ht⟩, ho, ha⟩ := he
  have hann : e.annotateFvars (fun x => (Γ' x).bind LTy.toMonoType?) =
      e.annotateFvars (fun x => (Γ x).bind LTy.toMonoType?) :=
    LExpr.annotateFvars_congr e fun x _ hx => by rw [h x (LExpr.mem_getVars_of_mem_freeVars hx)]
  rw [← hann] at ht ha
  exact ⟨⟨τ, hτ, hg, fun x hx => (h x hx).symm ▸ hv x hx, ht⟩, ho, ha⟩

/-- `Int.Lt` annotated as it is declared is consistent with a factory holding it. -/
private theorem opsConsistent_intLt {F : Lambda.Factory CoreLParams}
    (h : F["Int.Lt"]? = some (intLtFunc (T := CoreLParams)).func) :
    OpsConsistent F (intLtFunc (T := CoreLParams)).opExpr := by
  simp only [OpsConsistent, WFLFunc.opExpr, LFuncG.opExpr, LFuncDefined.opExpr]
  exact h ▸ rfl

/-- `Bool.Not` annotated as it is declared is consistent with a factory holding it. -/
private theorem opsConsistent_boolNot {F : Lambda.Factory CoreLParams}
    (h : F["Bool.Not"]? = some (boolNotFunc (T := CoreLParams)).func) :
    OpsConsistent F (boolNotFunc (T := CoreLParams)).opExpr := by
  simp only [OpsConsistent, WFLFunc.opExpr, LFuncG.opExpr, LFuncDefined.opExpr]
  exact h ▸ rfl

/-- The negation of a Boolean expression Simplify accepts is one it accepts, over a factory
    annotating `Bool.Not` consistently. -/
theorem exprOK_not {F : Lambda.Factory CoreLParams} {Γ : VarTyping Expression}
    {g : Expression.Expr} (hn : OpsConsistent F (boolNotFunc (T := CoreLParams)).opExpr)
    (h : Simplify.ExprOK F Γ g HasBool.boolTy) :
    Simplify.ExprOK F Γ (HasBoolOps.not (P := Expression) g) HasBool.boolTy := by
  obtain ⟨⟨τ, hτ, hg, hv, ht⟩, ho, ha⟩ := h
  cases hτ
  rw [ha] at ht
  rcases LoopElim.not_cases g with ⟨m, b, rfl, hnot⟩ | hnot
  · rw [hnot]
    exact ⟨⟨.bool, rfl, hg, fun _ hx => by simp at hx,
      by rw [LExpr.annotateFvars_const]; exact .const rfl⟩,
      OpsConsistent.const rfl, LExpr.annotateFvars_const _ _ _⟩
  · rw [LoopElim.boolNot_opExpr_eq] at hn
    rw [hnot]
    refine ⟨⟨.bool, rfl, hg, fun x hx => hv x (by simpa [LExpr.LExpr.getVars] using hx), ?_⟩,
      OpsConsistent.app hn ho, ?_⟩ <;> simp only [LExpr.annotateFvars, ha]
    exact .app .op ht

/-- The comparison of two integer expressions Simplify accepts is a Boolean expression it
    accepts, over a factory annotating `Int.Lt` consistently. -/
private theorem exprOK_lt {F : Lambda.Factory CoreLParams} {Γ : VarTyping Expression}
    {a b : Expression.Expr} (hl : OpsConsistent F (intLtFunc (T := CoreLParams)).opExpr)
    (ha : Simplify.ExprOK F Γ a HasInt.intTy) (hb : Simplify.ExprOK F Γ b HasInt.intTy) :
    Simplify.ExprOK F Γ (HasIntOps.lt (P := Expression) a b) HasBool.boolTy := by
  obtain ⟨⟨τa, hτa, -, hva, hta⟩, hoa, haa⟩ := ha
  obtain ⟨⟨τb, hτb, -, hvb, htb⟩, hob, hab⟩ := hb
  cases hτa
  cases hτb
  rw [haa] at hta
  rw [hab] at htb
  refine ⟨⟨.bool, rfl, rfl, fun x hx => ?_, ?_⟩, OpsConsistent.app (OpsConsistent.app hl hoa) hob,
    ?_⟩
  · simp only [HasIntOps.lt, intLt_opExpr_eq, LExpr.LExpr.getVars, List.nil_append,
      List.mem_append] at hx
    exact hx.elim (hva x) (hvb x)
  all_goals simp only [HasIntOps.lt, intLt_opExpr_eq, LExpr.annotateFvars, haa, hab]
  exact .app (.app .op hta) htb

/-- A variable the typing declares an integer, annotated as one, is an integer expression
    Simplify accepts. -/
private theorem exprOK_intFvar {F : Lambda.Factory CoreLParams} {Γ : VarTyping Expression}
    {x : Expression.Ident} (h : Γ x = some HasInt.intTy) :
    Simplify.ExprOK F Γ (HasFvar.mkTypedFvar (P := Expression) x HasInt.intTy) HasInt.intTy := by
  have ha : (HasFvar.mkTypedFvar (P := Expression) x HasInt.intTy).annotateFvars
      (fun x => (Γ x).bind LTy.toMonoType?) = HasFvar.mkTypedFvar (P := Expression) x
        HasInt.intTy := by
    simp [HasFvar.mkTypedFvar, h, LTy.toMonoType?, HasInt.intTy]
  refine ⟨⟨.int, rfl, rfl, fun y hy => ?_, by rw [ha]; exact .read (by simp)⟩,
    OpsConsistent.read, ha⟩
  simp only [HasFvar.mkTypedFvar, LExpr.getVars_read, LocShape.vars_identifier,
    LocShape.children_identifier, List.flatMap_nil, List.append_nil, List.mem_singleton] at hy
  simp [hy, h]

/-- Zero is an integer expression Simplify accepts. -/
private theorem exprOK_zero {F : Lambda.Factory CoreLParams} {Γ : VarTyping Expression} :
    Simplify.ExprOK F Γ (HasInt.zero (P := Expression)) HasInt.intTy :=
  ⟨⟨.int, rfl, rfl, fun _ hx => by simp [HasInt.zero, LExpr.intConst] at hx,
    LExpr.annotateFvars_const _ _ _ ▸ .const rfl⟩,
    OpsConsistent.const rfl, LExpr.annotateFvars_const _ _ _⟩

/-! ## The facts on loops the checks need -/

mutual
/-- **The conditions of the statement's loops are what Simplify asks of an expression**
    (`Simplify.ExprOK`) under the typing in scope at the loop: a deterministic guard and every
    invariant are Boolean, a measure is an integer. `Simplify.Stmt.exprsOKIn` checks the
    expressions of a loop's body but not those of the loop itself. -/
@[expose] def Stmt.loopExprsOKIn (F : Lambda.Factory CoreLParams) (Γ : VarTyping Expression) :
    Statement → Prop
  | .block _ ss _ => Block.loopExprsOKIn F Γ ss
  | .ite _ ts es _ => Block.loopExprsOKIn F Γ ts ∧ Block.loopExprsOKIn F Γ es
  | .loop g m inv body _ =>
    (∀ e, g = .det e → Simplify.ExprOK F Γ e (HasBool.boolTy (P := Expression))) ∧
    (∀ e ∈ m.toList, Simplify.ExprOK F Γ e (HasInt.intTy (P := Expression))) ∧
    (∀ lp ∈ inv, Simplify.ExprOK F Γ lp.2 (HasBool.boolTy (P := Expression))) ∧
    Block.loopExprsOKIn F Γ body
  | _ => True

/-- `Stmt.loopExprsOKIn` of every statement of the list, each under the typing extended with
    what the statements before it declare, as `Simplify.Block.exprsOKIn` threads it. -/
@[expose] def Block.loopExprsOKIn (F : Lambda.Factory CoreLParams) (Γ : VarTyping Expression) :
    Statements → Prop
  | [] => True
  | s :: rest => Stmt.loopExprsOKIn F Γ s ∧
      Block.loopExprsOKIn F (Γ.extend (Stmt.typedDefinedVars (P := Expression) s)) rest
end

/-! ## Simplify's typing of the checked bodies -/

/-- A list of statements defining nothing at top level leaves the typing unchanged. -/
private theorem extendBlock_of_noDefs {Γ : VarTyping Expression} {a : Statements}
    (h : ∀ s ∈ a, Stmt.typedDefinedVars s = []) : extendBlock Γ a = Γ := by
  induction a generalizing Γ with
  | nil => rfl
  | cons s a ih =>
    simp only [extendBlock, List.foldl_cons, h s List.mem_cons_self]
    exact ih fun s hs => h s (List.mem_cons_of_mem _ hs)

/-- The statements with the checks of a statement's loops inserted extend a typing as the
    statement does. -/
private theorem stmtRel_extendBlock {E : List Expression.Ident} {s : Statement} {ss : Statements}
    (h : StmtRel mp E s ss) (Γ : VarTyping Expression) :
    extendBlock Γ ss = Γ.extend (Stmt.typedDefinedVars s) := by
  match h with
  | .cmd | .exit | .block _ | .ite _ _ | .loopBare _ => rfl
  | .loop (g := g) (m := m) (inv := inv) (body' := body') (md := md) n _ _ =>
    refine extendBlock_of_noDefs fun s hs => ?_
    simp only [Stmt.invChecked, List.mem_append, List.mem_singleton] at hs
    exact hs.elim (·.elim (·.elim ((entryAsserts_passive n inv md).typedDefs s)
      ((entryAssumes_passive n inv md).typedDefs s)) (· ▸ rfl))
      ((exitAssumes_passive n g inv md).typedDefs s)

/-- Simplify accepts the expressions of a concatenation under `Γ` (`Simplify.Block.exprsOKIn`)
    exactly when it accepts those of the first part under `Γ` and those of the second under the
    typing after the definitions of the first. -/
private theorem exprsOKIn_append {F : Lambda.Factory CoreLParams} :
    ∀ {Γ : VarTyping Expression} {a b : Statements}, Simplify.Block.exprsOKIn F Γ (a ++ b) ↔
      Simplify.Block.exprsOKIn F Γ a ∧ Simplify.Block.exprsOKIn F (extendBlock Γ a) b
  | _, [], _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | _, _ :: _, _ => (and_congr_right fun _ => exprsOKIn_append).trans and_assoc.symm

/-- A passive list over conditions Simplify accepts as Boolean is accepted, and leaves the
    typing as it is. -/
private theorem exprsOKIn_passive {F : Lambda.Factory CoreLParams} {Γ : VarTyping Expression}
    {R : Expression.Expr → Prop} (hR : ∀ e, R e → Simplify.ExprOK F Γ e HasBool.boolTy) :
    ∀ {l : Statements}, PassiveOver R l →
      Simplify.Block.exprsOKIn F Γ l ∧ extendBlock Γ l = Γ
  | [], _ => ⟨trivial, rfl⟩
  | s :: l, h => by
    have ih := exprsOKIn_passive hR (l := l) fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨lb, e, md, he, rfl | rfl | rfl⟩ := h s List.mem_cons_self
    all_goals exact ⟨⟨hR e he, ih.1⟩, ih.2⟩


/-- A command mentioning no snapshot-prefixed name is accepted by Simplify under a typing
    agreeing off the snapshot prefix with one under which it is. -/
private theorem cmd_exprsOK {F : Lambda.Factory CoreLParams} {Γ Γ' : VarTyping Expression}
    (hΓ : AgreeOffL mp Γ Γ') {c : Command} (hav : cmdNamesAvoid (insertLoopReservedOf mp) c)
    (h : Simplify.Stmt.exprsOKIn F Γ (.cmd c)) : Simplify.Stmt.exprsOKIn F Γ' (.cmd c) := by
  match c, h, hav with
  | .cmd (.init _ _ (.det e) _), h, hav | .cmd (.assert _ e _), h, hav
  | .cmd (.check _ e _), h, hav | .cmd (.assume _ e _), h, hav | .cmd (.cover _ e _), h, hav =>
    exact exprOK_congr (fun x hx => hΓ x (hav x (by
      simp [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars, hx]))) h
  | .cmd (.init _ _ .nondet _), h, _ => exact h
  | .cmd (.set y (.det e) _), ⟨T, hT, he⟩, hav =>
    refine ⟨T, (hΓ y (hav y ?_)).trans hT, exprOK_congr (fun x hx => hΓ x (hav x (by
      simp [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars, hx]))) he⟩
    simp [HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars]
  | .cmd (.set y .nondet _), h, hav =>
    show (Γ' y).isSome = Bool.true
    rw [hΓ y (hav y (by simp [HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars]))]
    exact h
  | .call .., h, _ => exact h

/-- The checks of the measure of loop `n` before an iteration are accepted by Simplify, for a
    measure it accepts as an integer, over a factory annotating `Bool.Not` and `Int.Lt`
    consistently; they type the snapshot variable as an integer, and every other name as
    before. -/
private theorem measurePre_ok {F : Lambda.Factory CoreLParams} {Γ : VarTyping Expression}
    (hn : OpsConsistent F (boolNotFunc (T := CoreLParams)).opExpr)
    (hl : OpsConsistent F (intLtFunc (T := CoreLParams)).opExpr) (n : String)
    (m : Option Expression.Expr) (md : MetaData Expression)
    (hm : ∀ e ∈ m.toList, Simplify.ExprOK F Γ e HasInt.intTy) :
    Simplify.Block.exprsOKIn F Γ (measurePre mp (C := Command) n m md) ∧
      AgreeOffL mp Γ (extendBlock Γ (measurePre mp (C := Command) n m md)) ∧
      (m.isSome → extendBlock Γ (measurePre mp (C := Command) n m md) (measureIdent mp n) =
        some HasInt.intTy) := by
  cases m with
  | none => exact ⟨trivial, fun _ _ => rfl, nofun⟩
  | some me =>
    have hself : (Γ.extend [(measureIdent mp n, HasInt.intTy)]) (measureIdent mp n) =
        some HasInt.intTy := by simp [VarTyping.extend]
    exact ⟨⟨hm me (by simp), exprOK_not hn (exprOK_lt hl (exprOK_intFvar hself) exprOK_zero),
      trivial⟩, agreeOffL_extend (agreeOffL_extend_reserved (fun _ _ => rfl)
      (insertLoopReserved_measureIdent n) _) [], fun _ => hself⟩

/-- The typing after a concatenation is the typing after its second part, from the typing
    after its first. -/
private theorem extendBlock_append (Γ : VarTyping Expression) (a b : Statements) :
    extendBlock Γ (a ++ b) = extendBlock (extendBlock Γ a) b :=
  List.foldl_append ..

mutual
/-- **Inserting the checks of a statement's loops keeps it accepted by Simplify**
    (`Simplify.Block.exprsOKIn`), under a typing agreeing off the snapshot prefix with the
    source's, when the statement mentions no snapshot-prefixed name, its loops' conditions are
    accepted under the typing at the loop (`Stmt.loopExprsOKIn`), its loop bodies redeclare no
    variable their measure or invariants read (`Stmt.loopReadsKept`), and the factory annotates
    `Bool.Not` and `Int.Lt` consistently. -/
private theorem stmtRel_exprsOK {F : Lambda.Factory CoreLParams}
    (hn : OpsConsistent F (boolNotFunc (T := CoreLParams)).opExpr)
    (hl : OpsConsistent F (intLtFunc (T := CoreLParams)).opExpr) {E : List Expression.Ident} :
    ∀ {s : Statement} {ss : Statements}, StmtRel mp E s ss → ∀ Γ Γ', AgreeOffL mp Γ Γ' →
      stmtNamesAvoid (insertLoopReservedOf mp) s → Stmt.loopExprsOKIn F Γ s → Stmt.loopReadsKept s →
      Simplify.Stmt.exprsOKIn F Γ s → Simplify.Block.exprsOKIn F Γ' ss
  | _, _, .cmd, _, _, hΓ, hav, _, _, h => ⟨cmd_exprsOK hΓ hav h, trivial⟩
  | _, _, .exit, _, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | _, _, .block hb, Γ, Γ', hΓ, hav, hL, hK, h =>
    ⟨blockRel_exprsOK hn hl hb Γ Γ' hΓ hav hL hK h, trivial⟩
  | _, _, .ite (c := .det g) ht he, Γ, Γ', hΓ, hav, hL, hK, h =>
    ⟨⟨exprOK_congr (fun x hx => hΓ x (hav.1 x (List.mem_append_left _ hx))) h.1,
      blockRel_exprsOK hn hl ht Γ Γ' hΓ hav.2.1 hL.1 hK.1 h.2.1,
      blockRel_exprsOK hn hl he Γ Γ' hΓ hav.2.2 hL.2 hK.2 h.2.2⟩, trivial⟩
  | _, _, .ite (c := .nondet) ht he, Γ, Γ', hΓ, hav, hL, hK, h =>
    ⟨⟨blockRel_exprsOK hn hl ht Γ Γ' hΓ hav.2.1 hL.1 hK.1 h.1,
      blockRel_exprsOK hn hl he Γ Γ' hΓ hav.2.2 hL.2 hK.2 h.2⟩, trivial⟩
  | _, _, .loopBare hb, Γ, Γ', hΓ, hav, hL, hK, h =>
    ⟨blockRel_exprsOK hn hl hb Γ Γ' hΓ hav.2.2 hL.2.2.2 hK.2 h, trivial⟩
  | _, _, .loop (g := g) (m := m) (inv := inv) (body := body) (body' := body') (md := md) n _ hb,
      Γ, Γ', hΓ, hav, ⟨hgOK, hmOK, hiOK, hLb⟩, ⟨hKr, hKb⟩, h => by
    have hres : ∀ e ∈ m.toList ++ inv.map (·.2), ∀ x ∈ HasFvars.getFvars (P := Expression) e,
        insertLoopReservedOf mp x = Bool.false := fun e he x hx =>
      hav.2.1 e he x (List.mem_append_left _ hx)
    have hiI : ∀ {lp}, lp ∈ inv → lp.2 ∈ m.toList ++ inv.map (·.2) := fun hlp =>
      List.mem_append_right _ (List.mem_map_of_mem hlp)
    have hinv' : ∀ e, InvExpr inv e → Simplify.ExprOK F Γ' e HasBool.boolTy :=
      fun e ⟨lp, hlp, he⟩ => he ▸ exprOK_congr (fun x hx => hΓ x (hres _ (hiI hlp) x hx))
        (hiOK lp hlp)
    have hm' : ∀ e ∈ m.toList, Simplify.ExprOK F Γ' e HasInt.intTy := fun e he =>
      exprOK_congr (fun x hx => hΓ x (hres e (List.mem_append_left _ he) x hx)) (hmOK e he)
    have hexit : ∀ e, (InvExpr inv e ∨ ∃ g', g = .det g' ∧ e = HasBoolOps.not g') →
        Simplify.ExprOK F Γ' e HasBool.boolTy := by
      rintro e (he | ⟨g', rfl, rfl⟩)
      · exact hinv' e he
      · exact exprOK_not hn (exprOK_congr (fun x hx => hΓ x (hav.1 x (List.mem_append_left _ hx)))
          (hgOK g' rfl))
    obtain ⟨hA, hA'⟩ := exprsOKIn_passive hinv' (entryAsserts_passive n inv md)
    obtain ⟨hB, hB'⟩ := exprsOKIn_passive hinv' (entryAssumes_passive n inv md)
    obtain ⟨hM, hM'⟩ := exprsOKIn_passive hinv' (midAssumes_passive n inv md)
    obtain ⟨hE, -⟩ := exprsOKIn_passive hexit (exitAssumes_passive n g inv md)
    obtain ⟨hP, hPa, hPm⟩ := measurePre_ok hn hl n m md hm'
    have hΓm : AgreeOffL mp Γ (extendBlock Γ' (measurePre mp (C := Command) n m md)) :=
      fun x hx => (hPa x hx).trans (hΓ x hx)
    have hbody := blockRel_exprsOK hn hl hb Γ _ hΓm hav.2.2 hLb hKb h
    have hdef : ∀ x, x ∉ Block.definedVars body true →
        extendBlock (extendBlock Γ' (measurePre mp (C := Command) n m md)) body' x =
          extendBlock Γ' (measurePre mp (C := Command) n m md) x := fun x hx =>
      extendBlock_of_not_mem fun h => hx ((hb.defs.1 x).1 h)
    have hsrc : ∀ e ∈ m.toList ++ inv.map (·.2), ∀ ty, Simplify.ExprOK F Γ e ty →
        Simplify.ExprOK F (extendBlock (extendBlock Γ' (measurePre mp (C := Command) n m md))
          body') e ty := fun e he _ h =>
      exprOK_congr (fun x hx => (hdef x (hKr e he x hx)).trans (hΓm x (hres e he x hx))) h
    obtain ⟨hX, hX'⟩ := exprsOKIn_passive (fun e ⟨lp, hlp, he⟩ => he ▸ hsrc _ (hiI hlp) _
      (hiOK lp hlp)) (maintainAsserts_passive n inv md)
    have hLB : Simplify.Block.exprsOKIn F Γ' (loopBody mp n m inv body' md) := by
      simp only [loopBody, exprsOKIn_append, extendBlock_append, hM', hX']
      refine ⟨⟨⟨⟨hM, hP⟩, hbody⟩, hX⟩, ?_⟩
      cases m with
      | none => trivial
      | some me =>
        have hmid : measureIdent mp n ∉ Block.definedVars body true := fun hx =>
          Bool.false_ne_true ((Core.Logic.block_definedVars_avoid _ hav.2.2 _
            (Block.definedVars_true_subset_false (fun _ _ h => h) hx)).symm.trans
            (insertLoopReserved_measureIdent n))
        exact ⟨exprOK_lt hl (hsrc me (by simp) _ (hmOK me (by simp)))
          (exprOK_intFvar ((hdef _ hmid).trans (hPm rfl))), trivial⟩
    simp only [Stmt.invChecked, exprsOKIn_append, extendBlock_append, hA', hB']
    exact ⟨⟨⟨hA, hB⟩, hLB, trivial⟩, hE⟩

/-- **Inserting the checks of a list's loops keeps it accepted by Simplify**, under the
    conditions of `stmtRel_exprsOK`. -/
private theorem blockRel_exprsOK {F : Lambda.Factory CoreLParams}
    (hn : OpsConsistent F (boolNotFunc (T := CoreLParams)).opExpr)
    (hl : OpsConsistent F (intLtFunc (T := CoreLParams)).opExpr) {E : List Expression.Ident} :
    ∀ {ss ss' : Statements}, BlockRel mp E ss ss' → ∀ Γ Γ', AgreeOffL mp Γ Γ' →
      blockNamesAvoid (insertLoopReservedOf mp) ss → Block.loopExprsOKIn F Γ ss →
      Block.loopReadsKept ss → Simplify.Block.exprsOKIn F Γ ss → Simplify.Block.exprsOKIn F Γ' ss'
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .cons hs hr, Γ, Γ', hΓ, hav, hL, hK, h =>
    exprsOKIn_append.2 ⟨stmtRel_exprsOK hn hl hs Γ Γ' hΓ hav.1 hL.1 hK.1 h.1,
      (stmtRel_extendBlock hs Γ').symm ▸ blockRel_exprsOK hn hl hr _ _ (agreeOffL_extend hΓ _)
        hav.2 hL.2 hK.2 h.2⟩
end

/-! ## Simplify's factory across the phase -/

/-- **Simplify's factory of a program reads no procedure body**: it is that of the program with
    every procedure body forgotten. -/
theorem programFactory_eraseBody {p p' : Program} (hd : p'.decls = p.decls.map LoopElim.eraseBody) :
    Simplify.programFactory p' = Simplify.programFactory p := by
  have hdt : ∀ {β : Type} (x : Decl) (h1) (b : β),
      Simplify.arrowCarryingDatatypes.saturate.match_1 (fun _ => β) (LoopElim.eraseBody x) h1
        (fun _ => b) =
      Simplify.arrowCarryingDatatypes.saturate.match_1 (fun _ => β) x h1 (fun _ => b) :=
    fun x _ _ => by cases x <;> rfl
  have hfn : ∀ {β : Type} (x : Decl) (h1 h2) (b : β),
      Simplify.lambdaCarriers.saturate.match_1 (fun _ => β) (LoopElim.eraseBody x) h1 h2
        (fun _ => b) =
      Simplify.lambdaCarriers.saturate.match_1 (fun _ => β) x h1 h2 (fun _ => b) :=
    fun x _ _ _ => by cases x <;> rfl
  unfold Simplify.programFactory
  simp only [hd, List.forIn_map, List.flatMap_map, hdt, hfn]

open Core.SeqTotalize (totalizeFactory_getElem? totLF) in
/-- A built-in function Core's factory finds under a name is the function a state keeping the
    totalized start factory finds under it. -/
private theorem startFactory_core {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} (h : StartFactoryKept moreFns Bool.true Bool.false s)
    {n : String} {f : LFunc CoreLParams} (hc : Core.Factory[n]? = some f)
    (hF₀ : ∀ F₀, Core.Factory.addFactory moreFns = .ok F₀ → F₀[n]? = some f) :
    s.factory[n]? = some f := by
  obtain ⟨F₀, hF, hk⟩ := h
  have hm : f.name.name ∈ Core.Factory := Lambda.FactoryG.getElem?_some_implies_mem
    ((Lambda.FactoryG.getElem?_name hc) ▸ hc)
  exact hk _ f
    (by simp only [ite_true]; rw [totalizeFactory_getElem?, hF₀ F₀ hF]; simp [totLF, hm]) (.inl rfl)

/-- **Simplify's factory of a program of the invariant of `.totalized` has `Bool.Not` and
    `Int.Lt` of Core's built-ins**, annotated consistently. -/
private theorem programFactory_checkOps {moreFns : Lambda.Factory CoreLParams}
    {s t t₁ : Transform.CoreTransformState} {p : Program} {F : Lambda.Factory CoreLParams}
    (hI : Inv moreFns .totalized s p) (ht : t.factory = s.factory)
    (hr : (Core.Simplify.programFactory p).run t = (.ok F, t₁)) :
    OpsConsistent F (boolNotFunc (T := CoreLParams)).opExpr ∧
      OpsConsistent F (intLtFunc (T := CoreLParams)).opExpr := by
  obtain ⟨hb, ⟨hsk, -⟩, -⟩ := hI
  have hkeep : ∀ {n : String} {f : LFunc CoreLParams}, s.factory[n]? = some f → F[n]? = some f :=
    fun {n f} hs => by
      rw [programFactory_getElem? hr n, ht, hs, List.find?_eq_none.2 fun g hg hgn => by
        obtain ⟨d, hd, hg⟩ := List.mem_flatMap.1 hg
        obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
        have h0 := hb.funcNamesNotInState d hd g' hg'
        cases hs.symm.trans (beq_iff_eq.1 hgn ▸ h0)]
      rfl
  exact ⟨opsConsistent_boolNot (hkeep (startFactory_core hsk Core.coreFactory_boolNot
    fun _ hF₀ => by
      simp only [Lambda.FactoryG.getElem?_addFactory hF₀]
      exact congrArg (Option.or · _) Core.coreFactory_boolNot)),
    opsConsistent_intLt (hkeep (startFactory_core hsk coreFactory_intLt
      fun _ hF₀ => by
        simp only [Lambda.FactoryG.getElem?_addFactory hF₀]
        exact congrArg (Option.or · _) coreFactory_intLt))⟩

/-! ## The phase keeps what Simplify needs -/

/-- **The extra fact on loop conditions the phase inserting loop checks needs**: in every
    program the totalized segment admits, the conditions of the loops of the structured body of
    every ground instance of every procedure (the procedure itself when it has no type
    parameters) are accepted by Simplify under the typing at the loop, over Simplify's factory
    of the program in every state with the state's factory (`Block.loopExprsOKIn`): a
    deterministic guard and every invariant are Boolean, a measure is an integer, as type
    checking requires; Simplify's readiness (`SimplifyReadyAtInstances`) checks the expressions
    of loop bodies but not those of the loops. -/
@[expose] def InsertLoopLoopExprsOK : Prop :=
  ∀ (moreFns : Lambda.Factory CoreLParams) s p, Inv moreFns .totalized s p →
    ∀ t : Transform.CoreTransformState, t.factory = s.factory →
    ∀ F t₁, (Core.Simplify.programFactory p).run t = (.ok F, t₁) →
    ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi, q.instantiateTypes tys = some qi →
      (∀ t ∈ tys, ∃ m, t.toMonoType? = some m ∧ m.IsGround) →
      ∀ ss opq, qi.body = .structured ss opq →
        Block.loopExprsOKIn F (fun x => qi.paramTys.lookup x) ss

/-- **The extra fact on loop bodies the phase inserting loop checks needs**: in every program
    the totalized segment admits, no loop body of the structured body of any instance of any
    procedure redeclares at its top level a variable its loop's measure or invariants read
    (`Block.loopReadsKept`), as type checking, which rejects a declaration of a variable in
    scope, ensures. -/
@[expose] def InsertLoopLoopReadsKept : Prop :=
  ∀ (moreFns : Lambda.Factory CoreLParams) s p, Inv moreFns .totalized s p →
    ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi, q.instantiateTypes tys = some qi →
      ∀ ss opq, qi.body = .structured ss opq → Block.loopReadsKept ss

/-- **The phase inserting loop checks keeps what Simplify needs at every instance**
    (`SimplifyReadyAtInstances`), from a state and program of the invariant of `.totalized`
    with no snapshot-prefixed name, when the loops' conditions are accepted by Simplify
    (`InsertLoopLoopExprsOK`) and no loop body redeclares a variable its measure or invariants
    read (`InsertLoopLoopReadsKept`). -/
theorem insertLoop_simplifyReady_of_extra (hA : InsertLoopLoopExprsOK)
    (hK : InsertLoopLoopReadsKept) {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p')
    (hI : Inv moreFns .totalized s p) (hX : ProgramNamesUnreserved
      (insertLoopReservedOf (InsertLoopInvAsserts.chosenPrefix p)) p) :
    SimplifyReadyAtInstances s' p' := by
  have hrel := insertLoopPhase_rel h hI.1.genWF
  have hpf : Simplify.programFactory p' = Simplify.programFactory p :=
    (programFactory_eraseBody (p' := { p with decls := p.decls.map LoopElim.eraseBody })
      (BodyRewrite.bodyRewrite_eraseBody hrel)).symm.trans (programFactory_eraseBody rfl)
  intro t ht F t₁ hr
  rw [hpf] at hr
  have ht' := ht.trans (insertLoopPhase_factory h)
  obtain ⟨hE, hmono, hpoly⟩ := hI.2.2.2.2.2.2.2.2.1.simplifyReady t ht' F t₁ hr
  obtain ⟨hn, hl⟩ := programFactory_checkOps hI ht' hr
  refine ⟨hE, fun q' md' ss' opq hq' hta hb' => ?_, fun q' md' hq' hta tys qi' hi hg ss' opq hb' =>
    ?_⟩
  · obtain ⟨d, hd, ⟨q, md, ss, ss'', o, rfl, hbq, hbr, hed⟩ | ⟨-, rfl⟩⟩ :=
      BodyRewrite.bodyRewrite_decl hrel hq'
    · cases hed
      obtain ⟨rfl, rfl⟩ : ss'' = ss' ∧ o = opq := by simpa using hb'
      have hta₀ : q.header.typeArgs = [] := hta
      have hnil : q.instantiateTypes [] = some q := by simp [Core.Procedure.instantiateTypes, hta₀]
      exact blockRel_exprsOK hn hl hbr _ _ (fun _ _ => rfl) ((hX.1 q md' hd).2 ss _ hbq)
        (hA moreFns s p hI t ht' F t₁ hr q md' hd [] q hnil nofun ss _ hbq)
        (hK moreFns s p hI q md' hd [] q hnil ss _ hbq) (hmono q md' ss _ hd hta₀ hbq)
    · exact hmono q' md' ss' opq hd hta hb'
  · obtain ⟨d, hd, ⟨q, md, ss, ss'', o, rfl, hbq, hbr, hed⟩ | ⟨-, rfl⟩⟩ :=
      BodyRewrite.bodyRewrite_decl hrel hq'
    · cases hed
      obtain ⟨S, qi, hqi, hqib, rfl⟩ := instantiateTypes_of_blockRel' hbq hbr hi
      obtain ⟨rfl, rfl⟩ : mapStmtsTys (LMonoTy.subst S) ss'' = ss' ∧ o = opq := by
        simpa using hb'
      exact blockRel_exprsOK hn hl (hbr.mapStmtsTys_subst S) _ _ (fun _ _ => rfl)
        (blockNamesAvoid_map _ ss ((hX.1 q md' hd).2 ss _ hbq))
        (hA moreFns s p hI t ht' F t₁ hr q md' hd tys qi hqi hg _ _ hqib)
        (hK moreFns s p hI q md' hd tys qi hqi _ _ hqib)
        (hpoly q md' hd hta tys qi hqi hg _ _ hqib)
    · exact hpoly q' md' hd hta tys qi' hi hg ss' opq hb'

/-- **The phase inserting loop checks keeps the polymorphic procedures' bodies typed and ready for
    Simplify at every instance** (`PolyReady`), from a state and program of the
    invariant of `.totalized` with no snapshot-prefixed name whose polymorphic bodies are typed
    in a context registering the integer type (`PolyBodiesIntKnown`), when the loops'
    conditions are accepted by Simplify (`InsertLoopLoopExprsOK`) and no loop body redeclares a
    variable its measure or invariants read (`InsertLoopLoopReadsKept`). -/
theorem insertLoop_polyReady_of_loopFacts (hA : InsertLoopLoopExprsOK)
    (hK : InsertLoopLoopReadsKept) {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p')
    (hI : Inv moreFns .totalized s p) (hX : ProgramNamesUnreserved
      (insertLoopReservedOf (InsertLoopInvAsserts.chosenPrefix p)) p)
    (hT : PolyBodiesIntKnown p) : PolyReady s' p' :=
  ⟨insertLoopPhase_polyBodiesTypeSpec h hI.1.genWF hX hT hI.2.2.2.2.2.2.2.2.1.typeSpec,
    insertLoop_simplifyReady_of_extra hA hK h hI hX⟩

end Core.Specification.Analysis.WPPipeline.InsertLoopPhase

end -- public section
