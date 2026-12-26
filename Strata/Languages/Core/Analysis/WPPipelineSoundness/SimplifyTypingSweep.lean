/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingStmts
public import Strata.Transform.Simplify.DeadDefsShape
import all Strata.Transform.Simplify
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.StmtProps

/-! # Dropping dead definitions keeps statements typed

The sweep of `dropDeadDefs` removes a definition `init x := e` when nothing after it reads or
writes `x`. The statements after it are then typed from the scopes without `x`
(`StatementsWellTyped.removeFresh`), so the swept list is typed from the scopes the original
list starts from (`sweepStmts_typed`). The sweep also keeps a list free of loops and calls, with
ground annotations, and modifying no variable the original does not modify.

Key theorems: `ExprWellTyped.of_agree`, `StatementsWellTyped.removeFresh`, `sweepStmts_typed`,
`StatementsWellTyped.defined_fresh`. -/

public section

namespace Core.TypeSpec

open Lambda Imperative Simplify SimplifyTyping

/-- An expression typed over some scopes is typed over any scopes that declare its free
    variables alike. -/
theorem ExprWellTyped.of_agree {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {e : Expression.Expr} {τ : LMonoTy} (h : ExprWellTyped C ts e τ)
    (hagree : ∀ y ∈ HasFvars.getFvars (P := Expression) e, ts'.find? y = ts.find? y) :
    ExprWellTyped C ts' e τ :=
  ⟨h.1, h.2.1, fun y ann hy => by
      rw [hagree y (mem_getFvars_iff_items.2 ⟨_, (mem_freeVars_iff e y _).1 hy⟩)]
      exact h.2.2.fvarsDeclared y ann hy,
    h.2.2.opsInstantiate, h.2.2.opsKnown, h.2.2.ctorsKnown⟩

/-- Scopes with one more variable than others stay so when the larger ones are replaced by
    equivalent scopes. -/
private theorem ScopesAddFresh.of_equiv_right {ts₁ ts₂ ts₂' : TypeScopes} {x : Expression.Ident}
    {ty : LTy} (h : ScopesAddFresh ts₁ ts₂ x ty) (heq : Strata.Util.HMaps.Equiv ts₂' ts₂) :
    ScopesAddFresh ts₁ ts₂' x ty :=
  ⟨h.fresh, by rw [heq.find?]; exact h.found, fun y hy => by rw [heq.find?]; exact h.others y hy⟩

/-- Over scopes with one more variable `x`, a variable other than `x` is declared as without
    it. -/
private theorem ScopesAddFresh.agree {ts₁ ts₂ : TypeScopes} {x y : Expression.Ident} {ty : LTy}
    (h : ScopesAddFresh ts₁ ts₂ x ty) (hy : y ≠ x) : ts₁.find? y = ts₂.find? y :=
  (h.others y hy).symm

/-- An expression typed over scopes with one more variable it does not mention is typed over
    the scopes without it. -/
private theorem ExprWellTyped.of_addFresh {C : LContext CoreLParams} {ts₁ ts₂ : TypeScopes}
    {x : Expression.Ident} {ty : LTy} {e : Expression.Expr} {τ : LMonoTy}
    (h : ExprWellTyped C ts₂ e τ) (hadd : ScopesAddFresh ts₁ ts₂ x ty)
    (hx : x ∉ HasFvars.getFvars (P := Expression) e) : ExprWellTyped C ts₁ e τ :=
  h.of_agree fun _ hy => hadd.agree fun he => hx (he ▸ hy)

mutual

/-- A statement without loops or calls typed from scopes with one more variable `x`, which it
    neither reads nor writes nor declares, is typed from the scopes without `x`, ending in scopes
    that lack `x` the same way. -/
theorem StatementWellTyped.removeFresh {P : Program} {C : LContext CoreLParams}
    {ts₁ ts₂ ts₂' : TypeScopes} {L : List String} {s : Statement} {x : Expression.Ident}
    {ty : LTy} (h : StatementWellTyped P C ts₂ L s ts₂') (hadd : ScopesAddFresh ts₁ ts₂ x ty)
    (hnl : Stmt.noLoops s = true) (hnc : Statement.noCalls s = true)
    (hx : x ∉ Stmt.getVars s ++ Stmt.modifiedOrDefinedVars s false) :
    ∃ ts₁', StatementWellTyped P C ts₁ L s ts₁' ∧ ScopesAddFresh ts₁' ts₂' x ty := by
  have hrefl := Strata.Util.HMaps.Equiv.refl ts₁
  match s, h with
  | .cmd (.cmd c), .cmd _ _ _ _ _ (.cmd _ _ _ hc) =>
    cases hc with
    | init_det y yty e mty md _ hnone hnot hyty hk he heq =>
      simp only [Stmt.getVars, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        ExprOrNondet.getVars, Stmt.modifiedOrDefinedVars, Stmt.modifiedVars, Stmt.definedVars,
        HasVarsImp.modifiedVars, HasVarsImp.definedVars, CmdExt.modifiedVars,
        CmdExt.definedVars, Cmd.modifiedVars, Cmd.definedVars, List.nil_append,
        List.mem_append, List.mem_singleton, not_or] at hx
      have hyx : y ≠ x := fun he => hx.2 he.symm
      exact ⟨_, .cmd _ _ _ _ _ (.cmd _ _ _ (.init_det _ y _ e mty md _
          (by rw [hadd.agree hyx]; exact hnone) hnot hyty hk (he.of_addFresh hadd hx.1)
          (Strata.Util.HMaps.Equiv.refl _))),
        (hadd.insert hyx).of_equiv_right heq⟩
    | init_nondet y yty mty md _ hnone hyty hk heq =>
      simp only [Stmt.modifiedOrDefinedVars, Stmt.modifiedVars, Stmt.definedVars,
        HasVarsImp.modifiedVars, HasVarsImp.definedVars, CmdExt.modifiedVars,
        CmdExt.definedVars, Cmd.modifiedVars, Cmd.definedVars, List.nil_append,
        List.mem_append, List.mem_singleton, not_or] at hx
      have hyx : y ≠ x := fun he => hx.2 he.symm
      exact ⟨_, .cmd _ _ _ _ _ (.cmd _ _ _ (.init_nondet _ y _ mty md _
          (by rw [hadd.agree hyx]; exact hnone) hyty hk (Strata.Util.HMaps.Equiv.refl _))),
        (hadd.insert hyx).of_equiv_right heq⟩
    | set_det y mty e md _ hy he heq =>
      simp only [Stmt.getVars, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        ExprOrNondet.getVars, Stmt.modifiedOrDefinedVars, Stmt.modifiedVars, Stmt.definedVars,
        HasVarsImp.modifiedVars, HasVarsImp.definedVars, CmdExt.modifiedVars,
        CmdExt.definedVars, Cmd.modifiedVars, Cmd.definedVars, List.append_nil,
        List.mem_append, Expression.locVars_eq, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, true_and, not_or] at hx
      have hyx : y ≠ x := fun he => hx.2 he.symm
      exact ⟨_, .cmd _ _ _ _ _ (.cmd _ _ _ (.set_det _ y mty e md _
          (by rw [hadd.agree hyx]; exact hy) (he.of_addFresh hadd hx.1)
          (Strata.Util.HMaps.Equiv.refl _))), hadd.of_equiv_right heq⟩
    | set_nondet y mty md _ hy heq =>
      simp only [Stmt.modifiedOrDefinedVars, Stmt.modifiedVars, Stmt.definedVars,
        HasVarsImp.modifiedVars, HasVarsImp.definedVars, CmdExt.modifiedVars,
        CmdExt.definedVars, Cmd.modifiedVars, Cmd.definedVars, List.append_nil,
        List.mem_append, Expression.locVars_eq, List.mem_singleton, not_or] at hx
      have hyx : y ≠ x := fun he => hx.2 he.symm
      exact ⟨_, .cmd _ _ _ _ _ (.cmd _ _ _ (.set_nondet _ y mty md _
          (by rw [hadd.agree hyx]; exact hy) (Strata.Util.HMaps.Equiv.refl _))),
        hadd.of_equiv_right heq⟩
    | assert l e md _ he heq =>
      simp only [Stmt.getVars, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        List.mem_append, not_or] at hx
      exact ⟨_, .cmd _ _ _ _ _ (.cmd _ _ _ (.assert _ l e md _ (he.of_addFresh hadd hx.1)
        (Strata.Util.HMaps.Equiv.refl _))), hadd.of_equiv_right heq⟩
    | check l e md _ he heq =>
      simp only [Stmt.getVars, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        List.mem_append, not_or] at hx
      exact ⟨_, .cmd _ _ _ _ _ (.cmd _ _ _ (.check _ l e md _ (he.of_addFresh hadd hx.1)
        (Strata.Util.HMaps.Equiv.refl _))), hadd.of_equiv_right heq⟩
    | assume l e md _ he heq =>
      simp only [Stmt.getVars, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        List.mem_append, not_or] at hx
      exact ⟨_, .cmd _ _ _ _ _ (.cmd _ _ _ (.assume _ l e md _ (he.of_addFresh hadd hx.1)
        (Strata.Util.HMaps.Equiv.refl _))), hadd.of_equiv_right heq⟩
    | cover l e md _ he heq =>
      simp only [Stmt.getVars, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        List.mem_append, not_or] at hx
      exact ⟨_, .cmd _ _ _ _ _ (.cmd _ _ _ (.cover _ l e md _ (he.of_addFresh hadd hx.1)
        (Strata.Util.HMaps.Equiv.refl _))), hadd.of_equiv_right heq⟩
  | .cmd (.call pname tyArgs args md), _ =>
    obtain ⟨c', hc'⟩ := exists_baseCmd_of_noCalls hnc
    cases hc'
  | .block l ss md, .block _ _ _ _ _ _ _ _ hl hb heq =>
    rw [Stmt.noLoops_block] at hnl
    have hx' : x ∉ Block.getVars ss ++ Block.modifiedOrDefinedVars ss false := by
      simpa [Stmt.getVars, Stmt.modifiedVars, Stmt.definedVars] using hx
    obtain ⟨_, hb', _⟩ := StatementsWellTyped.removeFresh hb hadd hnl (noCalls_block hnc) hx'
    exact ⟨ts₁, .block _ _ _ _ _ _ _ _ hl hb' hrefl, hadd.of_equiv_right heq⟩
  | .ite (.det c) tss ess md, .ite_det _ _ _ _ _ _ _ _ _ _ hc ht he heq =>
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    simp only [Stmt.getVars, ExprOrNondet.getVars_det, Stmt.modifiedOrDefinedVars,
      Stmt.modifiedVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
      List.mem_append, not_or] at hx
    obtain ⟨_, ht', _⟩ := StatementsWellTyped.removeFresh ht hadd hnl.1 (noCalls_ite hnc).1
      (by simp only [Block.modifiedOrDefinedVars, List.mem_append, not_or]; grind)
    obtain ⟨_, he', _⟩ := StatementsWellTyped.removeFresh he hadd hnl.2 (noCalls_ite hnc).2
      (by simp only [Block.modifiedOrDefinedVars, List.mem_append, not_or]; grind)
    exact ⟨ts₁, .ite_det _ _ _ _ _ _ _ _ _ _ (hc.of_addFresh hadd hx.1.1.1) ht' he' hrefl,
      hadd.of_equiv_right heq⟩
  | .ite .nondet tss ess md, .ite_nondet _ _ _ _ _ _ _ _ _ ht he heq =>
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    simp only [Stmt.getVars, ExprOrNondet.getVars, Stmt.modifiedOrDefinedVars,
      Stmt.modifiedVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
      List.mem_append, not_or] at hx
    obtain ⟨_, ht', _⟩ := StatementsWellTyped.removeFresh ht hadd hnl.1 (noCalls_ite hnc).1
      (by simp only [Block.modifiedOrDefinedVars, List.mem_append, not_or]; grind)
    obtain ⟨_, he', _⟩ := StatementsWellTyped.removeFresh he hadd hnl.2 (noCalls_ite hnc).2
      (by simp only [Block.modifiedOrDefinedVars, List.mem_append, not_or]; grind)
    exact ⟨ts₁, .ite_nondet _ _ _ _ _ _ _ _ _ ht' he' hrefl, hadd.of_equiv_right heq⟩
  | .loop g m invs body md, _ => rw [Stmt.noLoops_loop] at hnl; cases hnl
  | .exit l md, .exit _ _ _ _ _ _ hl heq =>
    exact ⟨ts₁, .exit _ _ _ _ _ _ hl hrefl, hadd.of_equiv_right heq⟩
  termination_by sizeOf s

/-- A statement list without loops or calls typed from scopes with one more variable `x`, which
    it neither reads nor writes nor declares, is typed from the scopes without `x`, ending in
    scopes that lack `x` the same way. -/
theorem StatementsWellTyped.removeFresh {P : Program} {C : LContext CoreLParams}
    {ts₁ ts₂ ts₂' : TypeScopes} {L : List String} {ss : List Statement} {x : Expression.Ident}
    {ty : LTy} (h : StatementsWellTyped P C ts₂ L ss ts₂') (hadd : ScopesAddFresh ts₁ ts₂ x ty)
    (hnl : Block.noLoops ss = true) (hnc : Statements.noCalls ss = true)
    (hx : x ∉ Block.getVars ss ++ Block.modifiedOrDefinedVars ss false) :
    ∃ ts₁', StatementsWellTyped P C ts₁ L ss ts₁' ∧ ScopesAddFresh ts₁' ts₂' x ty := by
  match ss, h with
  | [], .nil _ _ _ _ heq =>
    exact ⟨ts₁, .nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _), hadd.of_equiv_right heq⟩
  | s :: rest, .cons _ _ _ _ _ _ _ hs hr =>
    rw [Block.noLoops_cons, Bool.and_eq_true] at hnl
    simp only [Block.getVars, Block.modifiedOrDefinedVars, Block.modifiedVars,
      Block.definedVars, List.mem_append, not_or] at hx
    obtain ⟨_, hs', hadd₁⟩ := StatementWellTyped.removeFresh hs hadd hnl.1 (noCalls_cons hnc).1
      (by simp only [Stmt.modifiedOrDefinedVars, List.mem_append, not_or]; grind)
    obtain ⟨ts₁', hr', hadd₂⟩ := StatementsWellTyped.removeFresh hr hadd₁ hnl.2
      (noCalls_cons hnc).2
      (by simp only [Block.modifiedOrDefinedVars, List.mem_append, not_or]; grind)
    exact ⟨ts₁', .cons _ _ _ _ _ _ _ hs' hr', hadd₂⟩
  termination_by sizeOf ss

end

/-- A typed statement list declares only variables its start scopes lack. -/
theorem StatementsWellTyped.defined_fresh {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : List Statement}
    (h : StatementsWellTyped P C ts L ss ts') :
    ∀ x ∈ Block.definedVars ss false, ts.find? x = none :=
  (h.entry_wf id (D := fun x => (ts.find? x).isSome) (df := fun _ => true)
    (Γ := fun x => (ts.find? x).map (mapLTyTys id)) (fun _ => rfl) (fun _ _ => rfl)
    (fun x ty hx => by rw [hx]; rfl)).2.2.1

end Core.TypeSpec

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Simplify

mutual

/-- **Sweeping one statement keeps it typed.** A typed statement without loops or calls, with the
    statement lists nested in it swept, is typed from and to the same scopes; it has no loops or
    calls, modifies only what the statement modifies, and has ground annotations when the
    statement has. -/
theorem sweepStmt_typed (F : Lambda.Factory CoreLParams) (D : Defined)
    (live : Std.HashSet String) (added : List String) {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (h : StatementWellTyped P C ts L s ts') (hnl : Stmt.noLoops s = true)
    (hnc : Statement.noCalls s = true) :
    StatementWellTyped P C ts L (dropDeadDefsStmt F D live added s).1 ts' ∧
      Stmt.noLoops (dropDeadDefsStmt F D live added s).1 = true ∧
      Statement.noCalls (dropDeadDefsStmt F D live added s).1 = true ∧
      (∀ v ∈ Stmt.modifiedVars (dropDeadDefsStmt F D live added s).1,
        v ∈ Stmt.modifiedVars s) ∧
      (stmtCollect annotTyVars LMonoTy.freeVars s = [] →
        stmtCollect annotTyVars LMonoTy.freeVars (dropDeadDefsStmt F D live added s).1 = []) := by
  match s, h with
  | .cmd c, h =>
    rw [dropDeadDefsStmt_cmd]
    exact ⟨h, hnl, hnc, fun _ hv => hv, id⟩
  | .block l ss md, .block _ _ _ _ _ _ _ _ hl hb heq =>
    rw [dropDeadDefsStmt_block]
    rw [Stmt.noLoops_block] at hnl
    obtain ⟨_, hb', hnl', hnc', hmod', hgr'⟩ :=
      sweepStmts_typed F D live added hb hnl (noCalls_block hnc)
    refine ⟨.block _ _ _ _ _ _ _ _ hl hb' heq, by rw [Stmt.noLoops_block]; exact hnl',
      by rw [noCalls_eq_block]; exact hnc', fun v hv => ?_, fun hg => ?_⟩
    · simp only [Stmt.modifiedVars] at hv ⊢
      exact hmod' v hv
    · simp only [stmtCollect, stmtOwnCollect, List.nil_append] at hg ⊢
      exact hgr' hg
  | .ite (.det c) tss ess md, .ite_det _ _ _ _ _ _ _ _ _ _ hc ht he heq =>
    rw [dropDeadDefsStmt_ite_arms]
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    obtain ⟨_, ht', hnlt, hnct, hmodt, hgrt⟩ :=
      sweepStmts_typed F D live [] ht hnl.1 (noCalls_ite hnc).1
    obtain ⟨_, he', hnle, hnce, hmode, hgre⟩ :=
      sweepStmts_typed F D live [] he hnl.2 (noCalls_ite hnc).2
    refine ⟨.ite_det _ _ _ _ _ _ _ _ _ _ hc ht' he' heq,
      by rw [Stmt.noLoops_ite, hnlt, hnle]; rfl, by rw [noCalls_eq_ite, hnct, hnce]; rfl,
      fun v hv => ?_, fun hg => ?_⟩
    · simp only [Stmt.modifiedVars, List.mem_append] at hv ⊢
      exact hv.imp (hmodt v) (hmode v)
    · simp only [stmtCollect, List.append_eq_nil_iff] at hg ⊢
      exact ⟨hg.1, hgrt hg.2.1, hgre hg.2.2⟩
  | .ite .nondet tss ess md, .ite_nondet _ _ _ _ _ _ _ _ _ ht he heq =>
    rw [dropDeadDefsStmt_ite_arms]
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    obtain ⟨_, ht', hnlt, hnct, hmodt, hgrt⟩ :=
      sweepStmts_typed F D live [] ht hnl.1 (noCalls_ite hnc).1
    obtain ⟨_, he', hnle, hnce, hmode, hgre⟩ :=
      sweepStmts_typed F D live [] he hnl.2 (noCalls_ite hnc).2
    refine ⟨.ite_nondet _ _ _ _ _ _ _ _ _ ht' he' heq,
      by rw [Stmt.noLoops_ite, hnlt, hnle]; rfl, by rw [noCalls_eq_ite, hnct, hnce]; rfl,
      fun v hv => ?_, fun hg => ?_⟩
    · simp only [Stmt.modifiedVars, List.mem_append] at hv ⊢
      exact hv.imp (hmodt v) (hmode v)
    · simp only [stmtCollect, List.append_eq_nil_iff] at hg ⊢
      exact ⟨hg.1, hgrt hg.2.1, hgre hg.2.2⟩
  | .loop g m invs body md, _ => rw [Stmt.noLoops_loop] at hnl; cases hnl
  | .exit l md, h =>
    rw [dropDeadDefsStmt_exit]
    exact ⟨h, hnl, hnc, fun _ hv => hv, id⟩
  termination_by sizeOf s

/-- **Sweeping a statement list keeps it typed.** A typed statement list without loops or calls,
    swept, is typed from the same scopes; it has no loops or calls, modifies only what the list
    modifies, and has ground annotations when the list has. -/
theorem sweepStmts_typed (F : Lambda.Factory CoreLParams) (D : Defined)
    (live : Std.HashSet String) (added : List String) {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : List Statement}
    (h : StatementsWellTyped P C ts L ss ts') (hnl : Block.noLoops ss = true)
    (hnc : Statements.noCalls ss = true) :
    ∃ ts'', StatementsWellTyped P C ts L (dropDeadDefsAux F D live added ss).1 ts'' ∧
      Block.noLoops (dropDeadDefsAux F D live added ss).1 = true ∧
      Statements.noCalls (dropDeadDefsAux F D live added ss).1 = true ∧
      (∀ v ∈ Block.modifiedVars (dropDeadDefsAux F D live added ss).1,
        v ∈ Block.modifiedVars ss) ∧
      (stmtsCollect annotTyVars LMonoTy.freeVars ss = [] →
        stmtsCollect annotTyVars LMonoTy.freeVars (dropDeadDefsAux F D live added ss).1 = []) := by
  match ss, h with
  | [], h =>
    rw [dropDeadDefsAux_nil]
    exact ⟨ts', h, hnl, hnc, fun _ hv => hv, id⟩
  | s :: rest, .cons _ _ ts₁ _ _ _ _ hs hr =>
    rw [Block.noLoops_cons, Bool.and_eq_true] at hnl
    obtain ⟨ts₂, hr', hnl', hnc', hmod', hgr'⟩ :=
      sweepStmts_typed F (D.after s) live added hr hnl.2 (noCalls_cons hnc).2
    by_cases hd : ∃ x, definedBy F D s = some x ∧
        (dropDeadDefsAux F (D.after s) live added rest).2.1.contains x.name = false
    · obtain ⟨x, hdef, hdead⟩ := hd
      rw [dropDeadDefsAux_cons_dead hdef hdead]
      have hmodr : ∀ v ∈ Block.modifiedVars (dropDeadDefsAux F (D.after s) live added rest).1,
          v ∈ Block.modifiedVars (s :: rest) := fun v hv => by
        simp only [Block.modifiedVars, List.mem_append]
        exact .inr (hmod' v hv)
      have hgrr : stmtsCollect annotTyVars LMonoTy.freeVars (s :: rest) = [] →
          stmtsCollect annotTyVars LMonoTy.freeVars
            (dropDeadDefsAux F (D.after s) live added rest).1 = [] := fun hg => by
        simp only [stmtsCollect, List.append_eq_nil_iff] at hg
        exact hgr' hg.2
      obtain ⟨ty, e, md, rfl, -⟩ := init_of_definedBy hdef
      cases hs with
      | cmd _ _ _ _ hc =>
        cases hc with
        | cmd _ _ hc =>
          cases hc with
          | init_det _ _ _ _ _ _ hfresh _ _ _ _ heq =>
            have hadd : ScopesAddFresh ts ts₁ x ty :=
              ⟨hfresh, by rw [heq.find?, Strata.Util.HMaps.find?_insert_self, ‹ty = _›],
                fun y hy => by rw [heq.find?, Strata.Util.HMaps.find?_insert_ne _ _ _ _ hy]⟩
            have hx : x ∉ Block.getVars (dropDeadDefsAux F (D.after _) live added rest).1 ++
                Block.modifiedOrDefinedVars (dropDeadDefsAux F (D.after _) live added rest).1
                  false := fun hm => by
              have hlive := (mem_dropDeadDefsAux_live _ live added rest x.name).2 (.inr (by
                rw [List.mem_append] at hm
                exact hm.imp (List.mem_map_of_mem ·) (List.mem_map_of_mem ·)))
              rw [Std.HashSet.mem_iff_contains, hdead] at hlive
              cases hlive
            obtain ⟨ts₃, hr'', -⟩ := hr'.removeFresh hadd hnl' hnc' hx
            exact ⟨ts₃, hr'', hnl', hnc', hmodr, hgrr⟩
    · rw [dropDeadDefsAux_cons_keep (keep_of_not_dead hd)]
      obtain ⟨hs', hnl₁, hnc₁, hmod₁, hgr₁⟩ := sweepStmt_typed F D
        (dropDeadDefsAux F (D.after s) live added rest).2.1
        (dropDeadDefsAux F (D.after s) live added rest).2.2 hs hnl.1 (noCalls_cons hnc).1
      refine ⟨ts₂, .cons _ _ _ _ _ _ _ hs' hr', ?_, ?_, fun v hv => ?_, fun hg => ?_⟩
      · rw [Block.noLoops_cons, hnl₁, hnl']; rfl
      · rw [noCalls_eq_cons, hnc₁, hnc']; rfl
      · simp only [Block.modifiedVars, List.mem_append] at hv ⊢
        exact hv.imp (hmod₁ v) (hmod' v)
      · simp only [stmtsCollect, List.append_eq_nil_iff] at hg ⊢
        exact ⟨hgr₁ hg.1, hgr' hg.2⟩
  termination_by sizeOf ss

end

end Core.SimplifyTyping

end
