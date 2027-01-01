/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.InstWellFormedSemanticsEval
import all Strata.Transform.PassiveVC.StructuredDDR
import all Strata.Transform.PassiveVCUniquifyInitsCorrect
import all Strata.Transform.StructuredToUnstructuredCorrect
import all Strata.Transform.StructuredToUnstructuredNondetCorrect
import Strata.Languages.Core.StatementSemanticsProps
public import Strata.Transform.PassiveVC.StructuredDDR

/-! # Framing runs to the empty store, and the lowering of a structured body

Two steps of the structured path of the passive VC phase, and the framing of a CFG run:

* `frame_run`: a call-free, loop-free list without free variables whose declared names are
  undefined in `ρ` runs from `ρ` with its store emptied, with traces related by renaming
  (`EvRelI`) and terminal runs kept, through a masked store (`maskStore`, `maskCfg`);
  `frame_cfg_run` is the same for a call-free CFG whose names are undefined in `ρ`;
* `body_lift`: a run of a structured body from a store defining exactly the parameter and
  snapshot names is matched by a run of its lowering (`uniquifyLabels`, `uniquifyInits`,
  `stmtsToCFG`), events matched by `EvLe`, terminal runs by terminal runs with the same factory
  and the same values of those names.

Key theorems: `frame_run`, `frame_cfg_run`, `body_lift`. -/

namespace Core.PassiveVC
open Imperative
public section

/-- The names a list declares, writes and reads. -/
private abbrev namesL (ss : Statements) : List Expression.Ident :=
  Block.definedVars (C := Command) ss false ++ Block.modifiedVars (C := Command) ss ++
    Block.getVars (C := Command) ss

/-- The names a statement declares, writes and reads. -/
private abbrev namesS (s : Statement) : List Expression.Ident :=
  Stmt.definedVars (C := Command) s false ++ Stmt.modifiedVars (C := Command) s ++
    Stmt.getVars (C := Command) s

/-- The names of a list are those of its head and of its rest. -/
private theorem mem_namesL_cons {s : Statement} {rest : Statements} {x : Expression.Ident}
    (h : x ∈ namesL (s :: rest)) : x ∈ namesS s ∨ x ∈ namesL rest := by
  simp only [namesL, namesS, Block.definedVars, Block.modifiedVars, Block.getVars,
    List.mem_append] at h ⊢
  grind

/-- A call-free, loop-free list whose free variables and declared names satisfy `sc` declares,
    writes and reads only names satisfying `sc`. -/
private theorem names_of_freeVars (sc : Expression.Ident → Prop) :
    ∀ (ss : Statements), Statements.noCalls ss = true → Block.noLoops ss = true →
      (∀ x ∈ Block.freeVars ss, sc x) → (∀ x ∈ Block.definedVars (C := Command) ss false, sc x) →
      ∀ x ∈ namesL ss, sc x
  | [], _, _, _, _ => by simp [namesL, Block.getVars]
  | s :: rest, hnc, hnl, hf, hd => by
    obtain ⟨hnc1, hnc2⟩ := noCalls_cons hnc
    rw [Block.noLoops_cons, Bool.and_eq_true] at hnl
    have hds : ∀ x ∈ Stmt.definedVars (C := Command) s false, sc x :=
      fun x hx => hd x (List.mem_append_left _ hx)
    have hdr : ∀ x ∈ Block.definedVars (C := Command) rest false, sc x :=
      fun x hx => hd x (List.mem_append_right _ hx)
    suffices hs : (∀ x ∈ Block.freeVars rest, sc x) ∧ ∀ x ∈ namesS s, sc x from
      fun x hx => (mem_namesL_cons hx).elim (hs.2 x)
        (names_of_freeVars sc rest hnc2 hnl.2 hs.1 hdr x)
    match he : s, hnc1, hnl.1, hf, hds with
    | .cmd (.cmd (.init y ty e md)), _, _, hf, hds =>
      simp only [Block.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hf
      have hy : sc y := hds y (by simp [Stmt.definedVars, HasVarsImp.definedVars,
        CmdExt.definedVars, Cmd.definedVars])
      refine ⟨fun x hx => if hxy : x = y then hxy ▸ hy else hf x (.inr ⟨hx, hxy⟩),
        fun x hx => ?_⟩
      simp only [namesS, Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars, HasVarsImp.definedVars,
        HasVarsImp.modifiedVars, HasVarsImp.readVars, CmdExt.definedVars, CmdExt.modifiedVars,
        CmdExt.readVars, Cmd.definedVars, Cmd.modifiedVars, Cmd.getVars, List.mem_append,
        List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx
      · exact hy
      · cases e with
        | det e => exact hf x (.inl (by simpa [exprFV, Strata.Util.OrderedSet.mem_eraseDups,
            ExprOrNondet.getVars] using hx))
        | nondet => simp [ExprOrNondet.getVars] at hx
    | .cmd (.cmd (.set y e md)), _, _, hf, _ =>
      have hf' : ∀ x ∈ y :: (match e with | .det e => exprFV (P := Expression) e | .nondet => [])
          ++ Block.freeVars rest, sc x := fun x hx => hf x (by
        cases e <;> simpa [Block.freeVars, Stmt.freeVars] using hx)
      refine ⟨fun x hx => hf' x (by simp [hx]), fun x hx => hf' x ?_⟩
      simp only [namesS, Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars, HasVarsImp.definedVars,
        HasVarsImp.modifiedVars, HasVarsImp.readVars, CmdExt.definedVars, CmdExt.modifiedVars,
        CmdExt.readVars, Cmd.definedVars, Cmd.modifiedVars, Cmd.getVars, List.mem_append,
        List.not_mem_nil, false_or] at hx
      cases e with
      | det e =>
        simp only [ExprOrNondet.getVars] at hx
        rcases hx with h | h <;>
          simp_all [exprFV, Strata.Util.OrderedSet.mem_eraseDups, Expression.locVars_eq]
      | nondet => simp_all [ExprOrNondet.getVars]
    | .cmd (.cmd (.assert l e md)), _, _, hf, _ | .cmd (.cmd (.check l e md)), _, _, hf, _
    | .cmd (.cmd (.assume l e md)), _, _, hf, _ | .cmd (.cmd (.cover l e md)), _, _, hf, _ =>
      have hf' : ∀ x ∈ exprFV (P := Expression) e ++ Block.freeVars rest, sc x :=
        fun x hx => hf x (by simpa [Block.freeVars, Stmt.freeVars] using hx)
      refine ⟨fun x hx => hf' x (List.mem_append_right _ hx), fun x hx => hf' x ?_⟩
      simp_all [namesS, Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars, HasVarsImp.definedVars,
        HasVarsImp.modifiedVars, HasVarsImp.readVars, CmdExt.definedVars, CmdExt.modifiedVars,
        CmdExt.readVars, Cmd.definedVars, Cmd.modifiedVars, Cmd.getVars, exprFV,
        Strata.Util.OrderedSet.mem_eraseDups]
    | .cmd (.call ..), hc, _, _, _ =>
      rw [Statement.noCalls, Imperative.Stmt.allSubstmts_cmd] at hc; cases hc
    | .block l b md, hc, hl, hf, hds =>
      have hf' : ∀ x ∈ Block.freeVars b ++ Block.freeVars rest, sc x :=
        fun x hx => hf x (by simpa [Block.freeVars, Stmt.freeVars] using hx)
      refine ⟨fun x hx => hf' x (List.mem_append_right _ hx), fun x hx => ?_⟩
      have hb := names_of_freeVars sc b (noCalls_block hc) (by rwa [Stmt.noLoops_block] at hl)
        (fun x hx => hf' x (List.mem_append_left _ hx)) (fun x hx => hds x (by
          simpa [Stmt.definedVars] using hx))
      exact hb x (by simpa [namesS, namesL, Stmt.definedVars, Stmt.modifiedVars,
        Stmt.getVars] using hx)
    | .ite c t f md, hc, hl, hf, hds =>
      rw [Stmt.noLoops_ite, Bool.and_eq_true] at hl
      have hf' : ∀ x ∈ (c.getVars ++ Block.freeVars t ++ Block.freeVars f) ++
          Block.freeVars rest, sc x := fun x hx => hf x (by
        cases c <;> simpa [Block.freeVars, Stmt.freeVars, ExprOrNondet.getVars, exprFV,
          Strata.Util.OrderedSet.mem_eraseDups] using hx)
      refine ⟨fun x hx => hf' x (List.mem_append_right _ hx), fun x hx => ?_⟩
      have ht := names_of_freeVars sc t (noCalls_ite hc).1 hl.1
        (fun x hx => hf' x (by simp [hx])) (fun x hx => hds x (by
          simp [Stmt.definedVars, hx]))
      have hff := names_of_freeVars sc f (noCalls_ite hc).2 hl.2
        (fun x hx => hf' x (by simp [hx])) (fun x hx => hds x (by
          simp [Stmt.definedVars, hx]))
      simp only [namesS, Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars, Bool.false_eq_true,
        ite_false, List.mem_append] at hx
      rcases hx with ((hx | hx) | hx | hx) | (hx | hx) | hx
      · exact ht x (by simp [hx])
      · exact hff x (by simp [hx])
      · exact ht x (by simp [hx])
      · exact hff x (by simp [hx])
      · exact hf' x (by simp [hx])
      · exact ht x (by simp [hx])
      · exact hff x (by simp [hx])
    | .loop .., _, hl, _, _ => rw [Stmt.noLoops_loop] at hl; cases hl
    | .exit _ _, _, _, hf, _ =>
      refine ⟨fun x hx => hf x (by simpa [Block.freeVars, Stmt.freeVars] using hx),
        fun x hx => ?_⟩
      simp [namesS, Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars] at hx
termination_by ss => sizeOf ss

/-- The store `σ` with every name that `J` defines dropped. -/
private def maskStore (J σ : CoreStore) : CoreStore := fun x => if (J x).isSome then none else σ x

/-- A configuration with every store in it masked by `J` (`maskStore`). -/
private def maskCfg (J : CoreStore) : Config Expression Command → Config Expression Command
  | .stmt s ρ => .stmt s { ρ with store := maskStore J ρ.store }
  | .stmts ss ρ => .stmts ss { ρ with store := maskStore J ρ.store }
  | .terminal ρ => .terminal { ρ with store := maskStore J ρ.store }
  | .exiting l ρ => .exiting l { ρ with store := maskStore J ρ.store }
  | .block l σ c => .block l (maskStore J σ) (maskCfg J c)
  | .seq c ss => .seq (maskCfg J c) ss

/-- The names `n` such that `J` defines no identifier named `n`. -/
private def NotIn (J : CoreStore) (n : String) : Prop :=
  ∀ x : Expression.Ident, x.name = n → J x = none

/-- The statement is call-free and loop-free and declares, writes and reads no name `J` defines. -/
private def OkS (J : CoreStore) (s : Statement) : Prop :=
  StmtNamesI (NotIn J) s ∧ Statement.noCalls s = true ∧ Stmt.noLoops s = true

/-- The list is call-free and loop-free and declares, writes and reads no name `J` defines. -/
private def OkL (J : CoreStore) (ss : Statements) : Prop :=
  CodeNamesI (NotIn J) ss ∧ Statements.noCalls ss = true ∧ Block.noLoops ss = true

/-- Every code in a configuration is call-free, loop-free and has only names outside `J`. -/
private def CfgOk (J : CoreStore) : Config Expression Command → Prop
  | .stmt s _ => OkS J s
  | .stmts ss _ => OkL J ss
  | .terminal _ | .exiting _ _ => True
  | .block _ _ c => CfgOk J c
  | .seq c ss => CfgOk J c ∧ OkL J ss

/-- Masking commutes with leaving a block. -/
private theorem mask_project (J σp σ : CoreStore) :
    projectStore (maskStore J σp) (maskStore J σ) = maskStore J (projectStore σp σ) := by
  funext x
  simp only [projectStore, maskStore]
  cases J x <;> simp

/-- An expression reading only names outside `J` has the same value in the masked store. -/
private theorem eval_mask {J σ : CoreStore} (f : Expression.Factory) (e : Expression.Expr)
    (h : ∀ y ∈ HasFvars.getFvars (P := Expression) e, J y = none) :
    Expression.eval f (maskStore J σ) e = Expression.eval f σ e :=
  Lambda.LExpr.denoteEval_congr e fun x ty hx => by
    simp [maskStore, h x (mem_getFvars_iff'.2 ⟨ty, hx⟩)]

/-- Initializing a name outside `J` commutes with masking. -/
private theorem initState_mask {J σ σ₁ : CoreStore} {x : Expression.Ident} {v : Expression.Val}
    (h : InitState Expression σ x v σ₁) (hx : J x = none) :
    InitState Expression (maskStore J σ) x v (maskStore J σ₁) := by
  cases h with
  | init h0 h1 h2 =>
    exact .init (by simp [maskStore, hx, h0]) (by simp [maskStore, hx, h1])
      fun y hy => by simp [maskStore, h2 y hy]

/-- Updating a name outside `J` commutes with masking. -/
private theorem updateState_mask {J σ σ₁ : CoreStore} {x : Expression.Ident}
    {v : Expression.Val} (h : UpdateState Expression σ x v σ₁) (hx : J x = none) :
    UpdateState Expression (maskStore J σ) x v (maskStore J σ₁) := by
  cases h with
  | update h0 h1 h2 =>
    rename_i v'
    exact .update (v' := v') (by simp [maskStore, hx, h0]) (by simp [maskStore, hx, h1])
      fun y hy => by simp [maskStore, h2 y hy]

variable {π : String → Option Procedure}

/-- A call-free command step whose names are outside `J` is matched from the masked store, to
    the masked store, with matched events. -/
private theorem cmdStep_mask {J σ σ₁ : CoreStore} {f : Expression.Factory} {c : Command}
    {ev : List (Imperative.Event Expression)} (hok : OkS J (.cmd c))
    (h : EvalCommandE π f σ c σ₁ ev) :
    ∃ ev', EvalCommandE π f (maskStore J σ) c (maskStore J σ₁) ev' ∧
      List.Rel₂ EvRelI ev ev' := by
  obtain ⟨hn, hnc, -⟩ := hok
  have hJ : ∀ x ∈ Stmt.definedVars (C := Command) (.cmd c) false ++
      Stmt.modifiedVars (C := Command) (.cmd c) ++ Stmt.getVars (C := Command) (.cmd c),
      J x = none := fun x hx => hn x hx x rfl
  obtain ⟨c, rfl⟩ := exists_baseCmd_of_noCalls hnc
  have hst : ∀ {x p}, J x = none → σ x = some p → maskStore J σ x = some p :=
    fun hx hp => by simp [maskStore, hx, hp]
  cases c with
  | init x ty e md =>
    have hx : J x = none := hJ x (by simp [Stmt.definedVars, HasVarsImp.definedVars,
      CmdExt.definedVars, Cmd.definedVars])
    cases h with
    | cmd_sem h =>
      cases h with
      | eval_init hv hinit hty hvar =>
        refine ⟨[], .cmd_sem (.eval_init ?_ (initState_mask hinit hx) hty hvar), .nil⟩
        exact (eval_mask _ _ fun y hy => hJ y (by simp [Stmt.getVars, HasVarsImp.readVars,
          CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars, hy])).trans hv
      | eval_init_unconstrained hinit hty hvar =>
        exact ⟨[], .cmd_sem (.eval_init_unconstrained (initState_mask hinit hx) hty hvar), .nil⟩
  | set x e md =>
    have hx : J x = none := hJ x (by simp [Stmt.modifiedVars, HasVarsImp.modifiedVars,
      CmdExt.modifiedVars, Cmd.modifiedVars])
    cases h with
    | cmd_sem h =>
      cases h with
      | eval_set hv hupd hty hvar =>
        obtain ⟨p, ty, hp, h1, h2⟩ := hty
        refine ⟨[], .cmd_sem (.eval_set ?_ (updateState_mask hupd hx) ⟨p, ty, hst hx hp, h1, h2⟩
          hvar), .nil⟩
        exact (eval_mask _ _ fun y hy => hJ y (by simp [Stmt.getVars, HasVarsImp.readVars,
          CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars, hy])).trans hv
      | eval_set_nondet hupd hty hvar =>
        obtain ⟨p, ty, hp, h1, h2⟩ := hty
        exact ⟨[], .cmd_sem (.eval_set_nondet (updateState_mask hupd hx)
          ⟨p, ty, hst hx hp, h1, h2⟩ hvar), .nil⟩
  | assert l e md | check l e md | assume l e md | cover l e md =>
    have he : Expression.eval f σ e = Expression.eval f (maskStore J σ) e :=
      (eval_mask _ _ fun y hy => hJ y (by simp [Stmt.getVars, HasVarsImp.readVars,
        CmdExt.readVars, Cmd.getVars, hy])).symm
    cases h with
    | cmd_sem h =>
      cases h <;> first
        | exact ⟨_, .cmd_sem .eval_assert,
            .cons ⟨rfl, rfl, rfl, he⟩ (.cons ⟨rfl, rfl, rfl, he⟩ .nil)⟩
        | exact ⟨_, .cmd_sem .eval_check, .cons ⟨rfl, rfl, rfl, he⟩ .nil⟩
        | exact ⟨_, .cmd_sem .eval_assume, .cons ⟨rfl, rfl, rfl, he⟩ .nil⟩
        | exact ⟨_, .cmd_sem .eval_cover, .cons ⟨rfl, rfl, rfl, he⟩ .nil⟩

/-- **One step from the masked configuration**: a step of a configuration whose code is
    call-free, loop-free and has only names outside `J` is matched by a step of its masking with
    matched events, to the masking of the successor, whose code is again of that kind. -/
private theorem step_mask {J : CoreStore} {c d : Config Expression Command}
    {ev : List (Imperative.Event Expression)}
    (h : StepStmtE Expression (EvalCommandE π) c ev d) (hok : CfgOk J c) :
    ∃ ev', StepStmtE Expression (EvalCommandE π) (maskCfg J c) ev' (maskCfg J d) ∧
      List.Rel₂ EvRelI ev ev' ∧ CfgOk J d := by
  induction h with
  | step_cmd hc =>
    obtain ⟨ev', h', hr⟩ := cmdStep_mask hok hc
    exact ⟨ev', .step_cmd h', hr, trivial⟩
  | step_block =>
    obtain ⟨hn, hnc, hnl⟩ := hok
    exact ⟨[], .step_block, .nil, hn.block, noCalls_block hnc, by rwa [Stmt.noLoops_block] at hnl⟩
  | step_ite_true hc =>
    obtain ⟨hn, hnc, hnl⟩ := hok
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    obtain ⟨hcn, hnt, -⟩ := hn.ite
    refine ⟨[], .step_ite_true ((eval_mask _ _ fun y hy => hcn y ?_ y rfl).trans hc), .nil, hnt,
      (noCalls_ite hnc).1, hnl.1⟩
    simpa [ExprOrNondet.getVars] using hy
  | step_ite_false hc =>
    obtain ⟨hn, hnc, hnl⟩ := hok
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    obtain ⟨hcn, -, hnf⟩ := hn.ite
    refine ⟨[], .step_ite_false ((eval_mask _ _ fun y hy => hcn y ?_ y rfl).trans hc), .nil, hnf,
      (noCalls_ite hnc).2, hnl.2⟩
    simpa [ExprOrNondet.getVars] using hy
  | step_ite_nondet_true =>
    obtain ⟨hn, hnc, hnl⟩ := hok
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    exact ⟨[], .step_ite_nondet_true, .nil, hn.ite.2.1, (noCalls_ite hnc).1, hnl.1⟩
  | step_ite_nondet_false =>
    obtain ⟨hn, hnc, hnl⟩ := hok
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    exact ⟨[], .step_ite_nondet_false, .nil, hn.ite.2.2, (noCalls_ite hnc).2, hnl.2⟩
  | step_loop_enter | step_loop_exit | step_loop_nondet_enter | step_loop_nondet_exit =>
    exact absurd hok.2.2 (by simp [Stmt.noLoops_loop])
  | step_exit => exact ⟨[], .step_exit, .nil, trivial⟩
  | step_stmts_nil => exact ⟨[], .step_stmts_nil, .nil, trivial⟩
  | step_stmts_cons =>
    obtain ⟨hn, hnc, hnl⟩ := hok
    rw [Block.noLoops_cons, Bool.and_eq_true] at hnl
    exact ⟨[], .step_stmts_cons, .nil, ⟨hn.cons.1, (noCalls_cons hnc).1, hnl.1⟩,
      hn.cons.2, (noCalls_cons hnc).2, hnl.2⟩
  | step_seq_inner _ ih =>
    obtain ⟨ev', hd, hev, hok'⟩ := ih hok.1
    exact ⟨ev', .step_seq_inner hd, hev, hok', hok.2⟩
  | step_seq_done => exact ⟨[], .step_seq_done, .nil, hok.2⟩
  | step_seq_exit => exact ⟨[], .step_seq_exit, .nil, trivial⟩
  | step_block_body _ ih =>
    obtain ⟨ev', hd, hev, hok'⟩ := ih hok
    exact ⟨ev', .step_block_body hd, hev, hok'⟩
  | step_block_done =>
    refine ⟨[], ?_, .nil, trivial⟩
    simp only [maskCfg, ← mask_project]
    exact .step_block_done
  | step_block_exit_match hm =>
    refine ⟨[], ?_, .nil, trivial⟩
    simp only [maskCfg, ← mask_project]
    exact .step_block_exit_match hm
  | step_block_exit_mismatch hm =>
    refine ⟨[], ?_, .nil, trivial⟩
    simp only [maskCfg, ← mask_project]
    exact .step_block_exit_mismatch hm

/-- **A run from the masked configuration**: a run of a configuration whose code is call-free,
    loop-free and has only names outside `J` is matched by a run of its masking with pointwise
    matched events, to the masking of its end. -/
private theorem star_mask {J : CoreStore} {c d : Config Expression Command}
    {tr : List (Imperative.Event Expression)}
    (h : StepStmtStarE Expression (EvalCommandE π) c tr d) (hok : CfgOk J c) :
    ∃ tr', StepStmtStarE Expression (EvalCommandE π) (maskCfg J c) tr' (maskCfg J d) ∧
      List.Rel₂ EvRelI tr tr' := by
  induction h with
  | refl => exact ⟨[], .refl _, .nil⟩
  | step _ _ _ _ _ h1 _ ih =>
    obtain ⟨ev', hm, hev, hok'⟩ := step_mask h1 hok
    obtain ⟨tr', hd, htr⟩ := ih hok'
    exact ⟨ev' ++ tr', .step _ _ _ _ _ hm hd, hev.append htr⟩

/-- **Framing a run to the empty store**: a call-free, loop-free list `ss` that reads and writes
    only names it declares (`Block.freeVars ss = []`) and declares only names undefined in `ρ`
    runs from `ρ` with its store emptied alike: every run from `ρ` is matched by a run from the
    emptied environment whose events match it pointwise (`EvRelI`), a terminating run by a
    terminating one. -/
theorem frame_run {π : String → Option Procedure} {ss : Statements}
    {ρ : Imperative.Env Expression}
    (hnc : Statements.noCalls ss = true) (hnl : Block.noLoops ss = true)
    (hfv : Block.freeVars ss = [])
    (hdef : ∀ x ∈ Block.definedVars (C := Command) ss false, ρ.store x = none)
    {tr : List (Imperative.Event Expression)} {c : Config Expression Command}
    (h : StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ) tr c) :
    ∃ c' tr', StepStmtStarE Expression (EvalCommandE π)
        (.stmts ss { ρ with store := fun _ => none }) tr' c' ∧
      List.Rel₂ EvRelI tr tr' ∧ ∀ ρf, c = .terminal ρf → ∃ ρf', c' = .terminal ρf' := by
  have hok : CfgOk ρ.store (.stmts ss ρ) := by
    refine ⟨fun x hx y hy => ?_, hnc, hnl⟩
    rw [ident_ext hy]
    exact names_of_freeVars (ρ.store · = none) ss hnc hnl (by simp [hfv]) hdef x hx
  obtain ⟨tr', hrun, hrel⟩ := star_mask h hok
  have he : maskCfg ρ.store (.stmts ss ρ) = .stmts ss { ρ with store := fun _ => none } := by
    simp only [maskCfg]
    congr
    funext x
    simp only [maskStore]
    cases ρ.store x <;> rfl
  refine ⟨_, tr', he ▸ hrun, hrel, fun ρf hc => ?_⟩
  subst hc
  exact ⟨_, rfl⟩

/-! ## Framing a CFG run to the empty store -/

/-- A CFG configuration with its store masked by `J` (`maskStore`). -/
private def maskCfgC (J : CoreStore) :
    CFGConfig String Command Expression → CFGConfig String Command Expression
  | .atBlock G t ρ => .atBlock G t { ρ with store := maskStore J ρ.store }
  | .inBlock G t cs tr ρ => .inBlock G t cs tr { ρ with store := maskStore J ρ.store }
  | .terminal ρ => .terminal { ρ with store := maskStore J ρ.store }

/-- The configuration runs `G`, and the commands and the transfer left in it are of one block
    of `G`. -/
private def InG (G : Core.DetCFG) : CFGConfig String Command Expression → Prop
  | .atBlock G' _ _ => G' = G
  | .inBlock G' _ cs tr _ => G' = G ∧
      ∃ lb ∈ G.blocks, (∀ c ∈ cs, c ∈ lb.2.cmds) ∧ tr = lb.2.transfer
  | .terminal _ => True

/-- One step of a run of `G`, whose commands are call-free with names outside `J` and whose
    guards read no name `J` defines, is matched from the masked configuration, to the masked
    successor, with matched events. -/
private theorem step_maskC {π : String → Option Procedure} {J : CoreStore} {G : Core.DetCFG}
    (hG : ∀ lb ∈ G.blocks, (∀ c ∈ lb.2.cmds, OkS J (.cmd c)) ∧
      ∀ p lt lf md, lb.2.transfer = .condGoto p lt lf md →
        ∀ y ∈ HasFvars.getFvars (P := Expression) p, J y = none)
    {c d : CFGConfig String Command Expression} {ev : List (Imperative.Event Expression)}
    (h : StepCFGE Expression (EvalCommandE π) c ev d) (hc : InG G c) :
    ∃ ev', StepCFGE Expression (EvalCommandE π) (maskCfgC J c) ev' (maskCfgC J d) ∧
      List.Rel₂ EvRelI ev ev' ∧ InG G d := by
  cases h with
  | fetch hl =>
    cases hc
    exact ⟨[], .fetch hl, .nil, rfl, _, List.mem_of_lookup_eq_some hl, fun _ h => h, rfl⟩
  | step_cmd hx =>
    obtain ⟨rfl, lb, hlb, hcs, htr⟩ := hc
    obtain ⟨ev', hx', hr⟩ := cmdStep_mask ((hG lb hlb).1 _ (hcs _ List.mem_cons_self)) hx
    exact ⟨ev', .step_cmd hx', hr, rfl, lb, hlb, fun c h => hcs c (List.mem_cons_of_mem _ h), htr⟩
  | goto_true hb | goto_false hb =>
    obtain ⟨rfl, lb, hlb, -, htr⟩ := hc
    refine ⟨[], ?_, .nil, rfl⟩
    first
      | exact .goto_true ((eval_mask _ _ ((hG lb hlb).2 _ _ _ _ htr.symm)).trans hb)
      | exact .goto_false ((eval_mask _ _ ((hG lb hlb).2 _ _ _ _ htr.symm)).trans hb)
  | nondet_true => exact ⟨[], .nondet_true, .nil, hc.1⟩
  | nondet_false => exact ⟨[], .nondet_false, .nil, hc.1⟩
  | finish => exact ⟨[], .finish, .nil, trivial⟩

/-- A run of `G`, whose commands are call-free with names outside `J` and whose guards read no
    name `J` defines, is matched from the masked configuration, to the masked end, with pointwise
    matched events. -/
private theorem star_maskC {π : String → Option Procedure} {J : CoreStore} {G : Core.DetCFG}
    (hG : ∀ lb ∈ G.blocks, (∀ c ∈ lb.2.cmds, OkS J (.cmd c)) ∧
      ∀ p lt lf md, lb.2.transfer = .condGoto p lt lf md →
        ∀ y ∈ HasFvars.getFvars (P := Expression) p, J y = none)
    {c d : CFGConfig String Command Expression} {tr : List (Imperative.Event Expression)}
    (h : StepCFGStarE Expression (EvalCommandE π) c tr d) (hc : InG G c) :
    ∃ tr', StepCFGStarE Expression (EvalCommandE π) (maskCfgC J c) tr' (maskCfgC J d) ∧
      List.Rel₂ EvRelI tr tr' := by
  induction h with
  | refl => exact ⟨[], .refl _, .nil⟩
  | step _ _ _ _ _ h1 _ ih =>
    obtain ⟨ev', hm, hev, hc'⟩ := step_maskC hG h1 hc
    obtain ⟨tr', hd, htr⟩ := ih hc'
    exact ⟨ev' ++ tr', .step _ _ _ _ _ hm hd, hev.append htr⟩

/-- **Framing a CFG run to the empty store**: a CFG `G` whose commands are call-free and whose
    declared, written and read names are undefined in `ρ` runs from `ρ` with its store emptied
    alike: every run from a block of `G` in `ρ` is matched by a run from the emptied environment
    whose events match it pointwise (`EvRelI`). -/
theorem frame_cfg_run {π : String → Option Procedure} {G : Core.DetCFG}
    {ρ : Imperative.Env Expression} {t : String}
    (hnc : ∀ lb ∈ G.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c')
    (hdef : ∀ x ∈ HasVarsImp.definedVars (P := Expression) G false ++
      HasVarsImp.modifiedVars (P := Expression) G ++ HasVarsImp.readVars (P := Expression) G,
      ρ.store x = none)
    {tr : List (Imperative.Event Expression)} {c : CFGConfig String Command Expression}
    (h : StepCFGStarE Expression (EvalCommandE π) (.atBlock G t ρ) tr c) :
    ∃ c' tr', StepCFGStarE Expression (EvalCommandE π)
        (.atBlock G t { ρ with store := fun _ => none }) tr' c' ∧
      List.Rel₂ EvRelI tr tr' := by
  have hG : ∀ lb ∈ G.blocks, (∀ c ∈ lb.2.cmds, OkS ρ.store (.cmd c)) ∧
      ∀ p lt lf md, lb.2.transfer = .condGoto p lt lf md →
        ∀ y ∈ HasFvars.getFvars (P := Expression) p, ρ.store y = none := by
    intro lb hlb
    refine ⟨fun c hc => ?_, fun p lt lf md htr y hy => hdef y ?_⟩
    · obtain ⟨c', rfl⟩ := hnc lb hlb c hc
      refine ⟨fun x hx y hy => ?_, by rw [Statement.noCalls, Stmt.allSubstmts_cmd]; rfl,
        Stmt.noLoops_cmd _⟩
      rw [ident_ext hy]
      refine hdef x ?_
      simp only [Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars, List.mem_append] at hx
      simp only [HasVarsImp.definedVars, HasVarsImp.modifiedVars, HasVarsImp.readVars,
        List.mem_append, List.mem_flatMap]
      rcases hx with (hx | hx) | hx
      · exact .inl (.inl ⟨lb, hlb, _, hc, hx⟩)
      · exact .inl (.inr ⟨lb, hlb, _, hc, hx⟩)
      · exact .inr ⟨lb, hlb, .inl (.inl ⟨_, hc, hx⟩)⟩
    · simp only [HasVarsImp.readVars, List.mem_append, List.mem_flatMap]
      refine .inr ⟨lb, hlb, .inl (.inr ?_)⟩
      rw [htr]
      exact hy
  obtain ⟨tr', hrun, hrel⟩ := star_maskC hG h rfl
  have he : maskCfgC ρ.store (.atBlock G t ρ) = .atBlock G t { ρ with store := fun _ => none } := by
    simp only [maskCfgC]
    congr
    funext x
    simp only [maskStore]
    cases ρ.store x <;> rfl
  exact ⟨_, tr', he ▸ hrun, hrel⟩

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative
public section

/-- Events matched up to a store extension are matched up to definedness growth. -/
private theorem evLe_of_extendsEnv {a b : Imperative.Event Expression}
    (h : Event.ExtendsEnv (fun _ => True) a b) : EvLe a b := by
  cases a <;> cases b <;> simp only [Event.ExtendsEnv, EvLe, Event.Matches] at h ⊢ <;>
    first | exact h.elim |
      (obtain ⟨hf, ⟨hs, -⟩, hl, he, hm⟩ := h
       refine ⟨hf, hl, hm, fun v hv => hf ▸ he ▸ coreEvaluator_WellFormedSemanticEvalMono _ _ v
         _ _ (fun x w hx => (hs x fun y hy => by simp_all).symm.trans hx) hv⟩)

/-- **A call-free, loop-free list writes and reads only names it declares or reads free**:
    every written or read name is a free variable or a declared name of the list. -/
private theorem touched_free_or_init (ss : Statements) (hnc : Statements.noCalls ss = true)
    (hnl : Block.noLoops ss = true) :
    ∀ x ∈ Block.modifiedVars (C := Command) ss ++ Block.getVars (C := Command) ss,
      x ∈ Block.freeVars ss ∨ x ∈ Block.initVars (C := Command) ss := fun x hx =>
  names_of_freeVars (fun x => x ∈ Block.freeVars ss ∨ x ∈ Block.initVars (C := Command) ss) ss
    hnc hnl (fun _ => .inl) (fun _ => .inr) x ((List.mem_append.1 hx).elim
      (fun h => List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _))

mutual
/-- `uniquifyInits` keeps the block labels of a statement. -/
private theorem StmtRelI.labels {F : String → Prop} {R R' : Renames} {st st' : UState}
    {s s' : Statement} (h : StmtRelI F R st s s' R' st') :
    Block.getBlockLabels.stmtGetBlockLabels s' = Block.getBlockLabels.stmtGetBlockLabels s := by
  cases h with
  | block hb => simp only [Block.getBlockLabels.stmtGetBlockLabels, ListRelI.labels hb]
  | ite ht hf =>
    simp only [Block.getBlockLabels.stmtGetBlockLabels, ListRelI.labels ht, ListRelI.labels hf]
  | _ => rfl

/-- `uniquifyInits` keeps the block labels of a list. -/
private theorem ListRelI.labels {F : String → Prop} {R R' : Renames} {st st' : UState}
    {ss ss' : Statements} (h : ListRelI F R st ss ss' R' st') :
    Block.getBlockLabels ss' = Block.getBlockLabels ss := by
  cases h with
  | nil => rfl
  | cons hs hr => simp only [Block.getBlockLabels, StmtRelI.labels hs, ListRelI.labels hr]
end

/-- The renamings in effect after a list are those before it, or rename a name the list
    declares. -/
private theorem ListRelI.keys {F : String → Prop} :
    ∀ {ss ss' : Statements} {R R' : Renames} {st st' : UState},
      ListRelI F R st ss ss' R' st' → ∀ n p, R'[n]? = some p →
        R[n]? = some p ∨ ∃ y ∈ Block.initVars (C := Command) ss, y.name = n
  | [], _, _, _, _, _, h => by cases h; exact fun _ _ h => .inl h
  | s :: rest, _, _, _, _, _, h => by
    cases h with
    | cons hs hr =>
      intro n p hp
      have hmem : ∀ y ∈ Stmt.initVars s ++ Block.initVars (C := Command) rest,
          y ∈ Block.initVars (C := Command) (s :: rest) := fun _ h => h
      rcases ListRelI.keys hr n p hp with h1 | ⟨y, hy, rfl⟩
      · cases hs with
        | @initRen _ _ x =>
          rw [Std.HashMap.getElem?_insert] at h1
          split at h1
          · exact .inr ⟨x, hmem x (List.mem_append_left _ (List.mem_singleton_self x)),
              by simp_all⟩
          · exact .inl h1
        | _ => exact .inl h1
      · exact .inr ⟨y, hmem y (List.mem_append_right _ hy), rfl⟩

/-- **A run of a body is a run of its `uniquifyInits` renaming** (`uniquifyInits_run`), and a
    terminating run is matched by a terminating run with the same factory whose final store
    agrees with the source's on every taken name the body does not declare. -/
private theorem uniquifyInits_run_keep {π : String → Option Procedure} (ss : Statements)
    (st₀ : UState) (hnl : Block.noLoops ss = Bool.true) (hnc : Statements.noCalls ss = Bool.true)
    (hnames : ∀ x ∈ Block.definedVars (C := Command) ss false ++
      Block.modifiedVars (C := Command) ss ++ Block.getVars (C := Command) ss, x.name ∈ st₀.2.1)
    {ρ : Imperative.Env Expression}
    (hentry : ∀ y, (ρ.store y).isSome → y.name ∈ st₀.2.1 ∨
      ∀ x ∈ Block.initVars (C := Command) ss, ∀ k, y.name ≠ freshInitName x.name k)
    {tr : List (Imperative.Event Expression)} {c : Config Expression Command}
    (h : StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ) tr c) :
    ∃ c' tr', StepStmtStarE Expression (EvalCommandE π)
        (.stmts ((uniquifyInits {} ss).run st₀).1 ρ) tr' c' ∧ List.Rel₂ EvRelI tr tr' ∧
      ∀ ρf, c = .terminal ρf → ∃ ρf', c' = .terminal ρf' ∧ ρf'.factory = ρf.factory ∧
        ∀ x : Expression.Ident, x.name ∈ st₀.2.1 →
          (∀ y ∈ Block.initVars (C := Command) ss, y.name ≠ x.name) → ρf'.store x = ρf.store x := by
  have hnotF : ∀ n, (∀ x ∈ Block.initVars (C := Command) ss, ∀ k, n ≠ freshInitName x.name k) →
      ¬ UFresh ss n := fun n hn ⟨x, hx, k, he⟩ => hn x hx k he
  obtain ⟨R', hrel⟩ := uniquifyInits_listRelI (UFresh ss) {} ss st₀ hnl hnc
    fun x hx k => ⟨x, hx, k, rfl⟩
  have hempty : ∀ (n : String), ({} : Renames)[n]? = none := fun n => by simp
  have hleaf : LeafI (UNames st₀ ss) (UFresh ss) [] {} st₀ ρ ρ := by
    refine ⟨rfl, ⟨fun x _ => by rw [Renames.ident_of_none (hempty _)], fun x hx => ?_⟩,
      fun y hy => (hentry y hy).imp_right (hnotF _), ⟨fun n p hp => by simp at hp,
        fun n p hp => by simp at hp, fun n m p q hp => by simp at hp⟩, fun _ hn => hn, nofun⟩
    cases h : ρ.store x with
    | none => rfl
    | some _ => exact absurd ((hentry x (by simp [h])).imp_right (hnotF _)) hx
  obtain ⟨c', tr', hrun, htr, hr⟩ := CfgRelI.star h
    (.stmts hrel (fun x hx => .inl (hnames x hx)) hleaf)
  refine ⟨c', tr', hrun, htr, fun ρf hc => ?_⟩
  subst hc
  cases hr with
  | terminal hl =>
    refine ⟨_, rfl, hl.fac, fun x hx hd => ?_⟩
    have hk : R'[x.name]? = none := Option.eq_none_iff_forall_ne_some.2 fun p hp =>
      (ListRelI.keys hrel _ p hp).elim (by simp) fun ⟨y, hy, he⟩ => hd y hy he
    rw [← hl.store.1 x (.inl hx), Renames.ident_of_none hk]

open StructuredToUnstructuredCorrect StructuredToUnstructuredCorrect.S2UTrace in
/-- **The lowering of a call-free, loop-free list simulates it**: for
    a list with unique declarations, covered exits, and distinct labels not of the generated
    shape, declaring and writing no name under the reserved prefix, from an environment
    leaving undefined the names it declares and the names under the reserved prefix, with a
    factory producing values: every run of the list is matched by a run of its CFG whose
    events match it up to store extension (`TraceExtendsEnv`); a terminating run is matched by
    a terminating run with the same factory whose store agrees with the source's. -/
private theorem lower_sim {π : String → Option Procedure} (ss : Statements)
    (hnc : Statements.noCalls ss = true) (hnl : Block.noLoops ss = true)
    (huniq : Block.uniqueInits (C := Command) ss)
    (hcov : Block.exitsCoveredByBlocks (CmdT := Command) [] ss)
    (hlab : Block.userLabelsShapeNodup (C := Command) ss)
    (hns : ∀ y ∈ Block.initVars (C := Command) ss, NoS2U y)
    (hmod : ∀ y ∈ Block.modifiedVars (C := Command) ss, NoS2U y)
    {ρ₀ : Imperative.Env Expression}
    (hfresh : ∀ x ∈ Block.initVars (C := Command) ss, ρ₀.store x = none)
    (hres : ∀ y, ¬ NoS2U y → ρ₀.store y = none)
    (hval : WellFormedSemanticEvalVal ρ₀.factory) :
    (∀ c t, StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ₀) t c →
      ∃ c' t', StepCFGStarE Expression (EvalCommandE π)
        (.atBlock (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss)
          (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).entry ρ₀) t' c' ∧
        TraceExtendsEnv (fun _ => True) t t') ∧
    (∀ ρ' t, StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ₀) t (.terminal ρ') →
      ∃ ρ'' t', StepCFGStarE Expression (EvalCommandE π)
        (.atBlock (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss)
          (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).entry ρ₀) t'
          (.terminal ρ'') ∧
        TraceExtendsEnv (fun _ => True) t t' ∧ ρ''.factory = ρ'.factory ∧
        StoreAgreement ρ'.store ρ''.store) := by
  obtain ⟨bs, -, hemb⟩ := Core.noCalls_projectStmts hnc
  subst hemb
  have hnlB : Block.noLoops bs = true := by rwa [← embedStmts_noLoops]
  have hlabB : Block.userLabelsShapeNodup (C := Cmd Expression) bs :=
    (Imperative.embedStmts_userLabelsShapeNodup bs).mp hlab
  have hiv : ∀ y, y ∈ Block.initVars (C := Cmd Expression) bs →
      y ∈ Block.initVars (C := Command) (embedStmts bs) := fun y hy => by
    simpa [Block.initVars, Imperative.embedStmts_definedVars] using hy
  have hsim := stmtsToCFGTraceSimNondet coreEvaluator_WellFormedSemanticEvalVar bs ρ₀ hnlB
    ((Imperative.embedStmts_uniqueInits bs).mp huniq)
    ((Imperative.embedStmts_exitsCoveredByBlocks [] bs).mp hcov) hlabB
    (fun y hy => hns y (hiv y hy))
    (fun y hy => hmod y (by rwa [Imperative.embedStmts_modifiedVars]))
    (fun y hy => hfresh y (hiv y hy)) hres (coreEvaluator_WellFormedSemanticEvalMono _) hval
    (stmtsToCFG_nodup_keys bs (Block.userLabelsDisjoint_of_shapeNodup bs hlabB))
  have hcfg : Imperative.stmtsToCFG (P := Expression) (CmdT := Command) (embedStmts bs) =
      Imperative.embedCFG (Imperative.stmtsToCFG bs) := Imperative.stmtsToCFG_embed bs hnlB
  rw [hcfg]
  refine ⟨fun c t hrun => ?_, fun ρ' t hrun => ?_⟩
  · obtain ⟨c', rfl, hbase⟩ := Imperative.embedConfig_stepStarE_rev π (c := .stmts bs ρ₀) hrun
    obtain ⟨cfgb, t', hrunb, htr⟩ := hsim.simulate hbase
    exact ⟨_, t', Imperative.embedCFGConfig_stepCFGStarE π hrunb, htr⟩
  · obtain ⟨c', hc', hbase⟩ := Imperative.embedConfig_stepStarE_rev π (c := .stmts bs ρ₀) hrun
    rw [show (Config.terminal ρ' : Config Expression Command) = embedConfig (.terminal ρ')
      from rfl] at hc'
    obtain rfl := Imperative.embedConfig_injective hc'
    obtain ⟨ρ'', t', hrunb, hrel, htr⟩ := hsim.terminal hbase
    exact ⟨ρ'', t', Imperative.embedCFGConfig_stepCFGStarE π hrunb, htr, hrel.factory,
      hrel.store⟩

/-- Covered exits of a concatenation are covered in each part. -/
private theorem exitsCovered_append {l : List String} :
    ∀ {a b : Statements}, Block.exitsCoveredByBlocks (CmdT := Command) l (a ++ b) →
      Block.exitsCoveredByBlocks (CmdT := Command) l a ∧
        Block.exitsCoveredByBlocks (CmdT := Command) l b
  | [], _, h => ⟨trivial, h⟩
  | _ :: _, _, h => ⟨⟨h.1, (exitsCovered_append h.2).1⟩, (exitsCovered_append h.2).2⟩

open StructuredToUnstructuredCorrect.S2UTrace in
/-- **The lowering of a structured body simulates it**: for a procedure `p` with the structured
    body `body` on which `procObligations` succeeds, whose checking list meets `StructuredPre`,
    and the lowering `g` of `body` (`uniquifyLabels`, `uniquifyInits`, `stmtsToCFG`), from an
    environment `ρ₁` defining exactly the parameter and snapshot names (`bracketDeclNames`):
    every run of `body` from `ρ₁` is matched by a run of `g` from `ρ₁` whose events match it up
    to definedness growth (`EvLe`); a terminating run is matched by a terminating
    run whose final environment has the same factory and agrees on the parameter and snapshot
    names. -/
theorem body_lift {π : String → Option Procedure} {p : Procedure} {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) {method : PassiveVCGen.VcMethod}
    {prefixes avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    (h : procObligations method prefixes p avoid = .ok vc)
    (hpre : StructuredPre (verifyStmts p body)) {g : DetCFG}
    (hlow : lowerStructured p.header.name.name (structuredParams p) body = .ok g)
    {ρ₁ : Imperative.Env Expression} (hW : WellFormedSemanticEval ρ₁.factory)
    (hρ : ∀ x, (ρ₁.store x).isSome ↔ x ∈ bracketDeclNames p.header) :
    (∀ c t, StepStmtStarE Expression (EvalCommandE π) (.stmts body ρ₁) t c →
      ∃ c' t', StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ₁) t' c' ∧
        List.Rel₂ EvLe t t') ∧
    (∀ ρ' t, StepStmtStarE Expression (EvalCommandE π) (.stmts body ρ₁) t (.terminal ρ') →
      ∃ ρ'' t', StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ₁) t'
          (.terminal ρ'') ∧ List.Rel₂ EvLe t t' ∧ ρ''.factory = ρ'.factory ∧
        ∀ x ∈ bracketDeclNames p.header, ρ''.store x = ρ'.store x) := by
  obtain ⟨hfind, -, -, hnc, hnl, -⟩ := procObligations_structured hb h
  obtain ⟨hshape, rfl⟩ := lowerStructured_ok hlow
  obtain ⟨hfvB, hivB⟩ := body_facts hpre
  have hcovB : Block.exitsCoveredByBlocks (CmdT := Command) [] body := by
    have hc := hpre.2.2.1
    rw [verifyStmts_split] at hc
    exact (exitsCovered_append (exitsCovered_append hc).2).1
  generalize hss1 : ((uniquifyLabels [] body).run ({}, {})).1 = ss1 at hshape ⊢
  obtain ⟨hk1, hk2, hk3, hk4⟩ : KeepsShape body ss1 := hss1 ▸ uniquifyLabels_keeps [] body _
  have hnc1 : Statements.noCalls ss1 = true := hk1.trans hnc
  have hnl1 : Block.noLoops ss1 = true := hk2.trans hnl
  generalize hst0 : (({} : Std.HashSet String),
    Std.HashSet.ofList (Statements.varNames body ++ structuredParams p),
    ({} : Std.HashMap String Nat)) = st0 at hshape ⊢
  have hwf0 : UState.WF st0 := by subst hst0; intro n hn; simp at hn
  have hpar : ∀ x ∈ bracketDeclNames p.header, x.name ∈ st0.2.1 := fun x hx => by
    subst hst0
    exact Std.HashSet.mem_ofList.2 (List.elem_iff.2 (List.mem_append_right _ (name_mem_params hx)))
  obtain ⟨R', hrel⟩ := uniquifyInits_listRelI (fun _ => True) {} ss1 st0 hnl1 hnc1
    fun _ _ _ => trivial
  obtain ⟨hncS, hnlS, hivS⟩ := ListRelI.shape hrel hwf0
  have hlabS := ListRelI.labels hrel
  have huniqS := uniquifyInits_uniqueInits {} ss1 st0 hnl1 hnc1 hwf0
  generalize hss' : ((uniquifyInits {} ss1).run st0).1 = ss' at hshape hncS hnlS hivS huniqS hlabS
  have hfvS : ∀ x ∈ Block.freeVars ss', x ∈ bracketDeclNames p.header := fun x hx =>
    hfvB x (hk4 ▸ uniquifyInits_freeVars_subset ss1 st0 hnl1 hnc1 x (hss' ▸ hx))
  simp only [StructuredToUnstructured.shapeError?] at hshape
  split at hshape
  · cases hshape
  split at hshape
  · cases hshape
  split at hshape
  · cases hshape
  rename_i hex hlabels hres
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hex hlabels hres
  obtain ⟨hcov, hlab⟩ := StructuredToUnstructured.loweringShape_of_checks hex hlabels
  have hnd1 : (Block.getBlockLabels ((uniquifyLabels [] body).run ({}, {})).1).Nodup :=
    hss1 ▸ hlabS ▸ hlab.2
  have hnames : ∀ x ∈ Block.definedVars (C := Command) ss1 false ++
      Block.modifiedVars (C := Command) ss1 ++ Block.getVars (C := Command) ss1,
      x.name ∈ st0.2.1 := by
    have hinit : ∀ x ∈ Block.initVars (C := Command) ss1, x.name ∈ st0.2.1 := fun x hx => by
      subst hst0
      refine Std.HashSet.mem_ofList.2 (List.elem_iff.2 (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem (f := fun y : Expression.Ident => y.name)
          (show x ∈ Block.initVars (C := Command) body from hk3 ▸ hx)))))
    intro x hx
    rw [List.append_assoc, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hinit x hx
    · rcases touched_free_or_init ss1 hnc1 hnl1 x hx with hx | hx
      · exact hpar x (hfvB x (hk4 ▸ hx))
      · exact hinit x hx
  have hentry : ∀ y, (ρ₁.store y).isSome → y.name ∈ st0.2.1 ∨
      ∀ x ∈ Block.initVars (C := Command) ss1, ∀ k, y.name ≠ freshInitName x.name k :=
    fun y hy => .inl (hpar y ((hρ y).1 hy))
  have hns : ∀ y ∈ Block.initVars (C := Command) ss', NoS2U y := fun y hy s hs => by
    simp only [Core.StructuredToUnstructured.initsAvoidReservedPrefixes, List.all_eq_true,
      Bool.not_eq_true', List.any_eq_false] at hres
    have h := hres y hy Imperative.StructuredToUnstructured.s2uPrefix
      (by simp [Imperative.StructuredToUnstructured.prefixesReserved])
    subst hs
    exact Bool.eq_false_iff.2 h
  have hsim := lower_sim (π := π) ss' hncS hnlS huniqS hcov hlab hns
    (fun y hy => (touched_free_or_init ss' hncS hnlS y (List.mem_append_left _ hy)).elim
      (fun h => noS2U_of_params hfind (hfvS y h)) (hns y))
    (fun x hx => by
      refine Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_
      have hxD := (hρ x).1 (by simp [hv])
      rcases hivS x hx with h1 | h2
      · exact hivB x (hk3 ▸ h1) hxD
      · exact h2 (hpar x hxD))
    (fun y hy => Option.eq_none_iff_forall_ne_some.2 fun v hv =>
      hy (noS2U_of_params hfind ((hρ y).1 (by simp [hv])))) hW.val
  have hcomp : ∀ {t t2 t3}, List.Rel₂ EvRelI t t2 → TraceExtendsEnv (fun _ => True) t2 t3 →
      List.Rel₂ EvLe t t3 :=
    fun h1 h2 => (h1.comp h2).imp fun _ _ ⟨_, h1, h2⟩ =>
      (evLe_of_evRelI h1).trans (evLe_of_extendsEnv h2)
  refine ⟨fun c t hrun => ?_, fun ρ' t hrun => ?_⟩
  · obtain ⟨c1, hrun1, -⟩ := uniquifyLabels_run body ({}, {}) hcovB hnd1 hrun
    rw [hss1] at hrun1
    obtain ⟨c2, t2, hrun2, htr2, -⟩ := uniquifyInits_run_keep ss1 st0 hnl1 hnc1 hnames hentry hrun1
    rw [hss'] at hrun2
    obtain ⟨c3, t3, hrun3, htr3⟩ := hsim.1 c2 t2 hrun2
    exact ⟨c3, t3, hrun3, hcomp htr2 htr3⟩
  · have hrun1 := uniquifyLabels_terminal body ({}, {}) hcovB hnd1 hrun
    rw [hss1] at hrun1
    obtain ⟨c2, t2, hrun2, htr2, hterm⟩ :=
      uniquifyInits_run_keep ss1 st0 hnl1 hnc1 hnames hentry hrun1
    obtain ⟨ρf, rfl, hfac, hst⟩ := hterm ρ' rfl
    rw [hss'] at hrun2
    obtain ⟨ρ'', t3, hrun3, htr3, hfac3, hagree⟩ := hsim.2 ρf t2 hrun2
    refine ⟨ρ'', t3, hrun3, hcomp htr2 htr3, hfac3.trans hfac, fun x hx => ?_⟩
    have hxs : ρf.store x = ρ'.store x := hst x (hpar x hx) fun y hy he => hivB y (hk3 ▸ hy) (by
      obtain ⟨n, ⟨⟩⟩ := y
      obtain ⟨m, ⟨⟩⟩ := x
      cases he
      exact hx)
    have hdef := core_stmts_preserves_isSomeE π hrun ((hρ x).2 hx)
    rw [← hagree x fun y hy => by
      rw [List.mem_singleton.1 hy, hxs]
      exact hdef, hxs]

end
end Core.PassiveVC
