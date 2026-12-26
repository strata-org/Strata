/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Preservation.CFGSmallStep
public import Strata.Languages.Core.Typing.Preservation.Progress
import all Strata.Languages.Core.Typing.Preservation.Progress
import all Strata.Languages.Core.Typing.Preservation.CFGSmallStep
import all Strata.Languages.Core.Typing.Spec.ConfigTyping
import all Strata.Languages.Core.Procedure
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Imperative.CFGProps
import Strata.Util.RelationsProps

/-! ## Freshness and one-step progress for control-flow graph runs

A run of a control-flow graph keeps every local it declares bound until the body ends, so the
store at a block may bind more than the block has in scope. An `init` still finds its target
unbound: the typing rules out declaring a local twice in a block, and `CFGWellTypedWith` rules out
a declaring block that reaches a declarer of the same local, itself included (`initsOnce`).

Key results:
* `CFGStoreFresh`: every variable the store binds is a body variable, or a local declared by a
  block that reaches the current one in one or more jumps (`CFGDeclaredBefore`), or, inside a
  block, by the commands of the block already run.
* `cfgStep_preserves_cfgStoreFresh`, `cfgStepStar_preserves_cfgStoreFresh`: one step, and every
  run, from a well-typed configuration whose store is fresh ends in a configuration whose store is
  fresh.
* `CFGStoreFresh.init_unbound`: in a fresh configuration of a typed graph, the next command finds
  every variable it declares unbound.
* `cfgStep_progress`: a well-typed configuration with a fresh store is finished, steps, or runs
  next a call that does not finish (`CFGCallDoesNotFinish`).

The same results with callees that run on are in `Typing/Preservation/ProgressForever.lean`.
-/

namespace Core
namespace TypeSpec

open Lambda Imperative
open Strata.Util (HMaps)

public section

/-- The local `x` is declared by a block of `g0` with a label in `R` from which a run reaches the
    block labeled `t` in one or more jumps. -/
@[expose] def CFGDeclaredBefore (g0 : DetCFG) (R : String → Prop) (x : Expression.Ident)
    (t : String) : Prop :=
  ∃ d bd v, R d ∧ g0.blocks.lookup d = some bd ∧ x ∈ WF.blockInitVars bd ∧
    Imperative.CFG.Jump g0 d v ∧ ReflTrans (Imperative.CFG.Jump g0) v t

/-- Freshness of the store of a configuration of a run of `g0` with the type substitution `S`
    applied: every variable the store binds is a body variable (in `ts`), or a local declared by a
    block with a label in `R` that reaches the current block in one or more jumps. Inside the
    block labeled `t`, the commands still to run are a suffix of `t`'s commands, with `S` applied,
    and a bound variable may also be one the commands already run declare. -/
inductive CFGStoreFresh (ts : TypeScopes) (g0 : DetCFG) (R : String → Prop) (S : Subst) :
    CFGConfig String Command Expression → Prop where
  /-- About to enter the block labeled `t`. -/
  | atBlock {g t ρ} :
      (∀ x, (ρ.store x).isSome = true →
        (ts.find? x).isSome = true ∨ CFGDeclaredBefore g0 R x t) →
      CFGStoreFresh ts g0 R S (.atBlock g t ρ)
  /-- Inside the block labeled `t`, whose commands are `pre0` followed by `cs0`; `cs0` and the
      block's transfer, with `S` applied, are left to run. -/
  | inBlock {g t cs tr ρ b0 pre0 cs0} :
      R t → g0.blocks.lookup t = some b0 → b0.cmds = pre0 ++ cs0 →
      cs = cs0.map (mapCmdTys (LMonoTy.subst S)) → tr = transferInstTys S b0.transfer →
      (∀ x, (ρ.store x).isSome = true →
        (ts.find? x).isSome = true ∨ CFGDeclaredBefore g0 R x t ∨
          x ∈ pre0.flatMap Command.definedVars) →
      CFGStoreFresh ts g0 R S (.inBlock g t cs tr ρ)
  /-- The run has finished. -/
  | terminal {ρ} : CFGStoreFresh ts g0 R S (.terminal ρ)

/-- Both labels of a jump that a transfer becomes under a type substitution are targets of the
    transfer. -/
private theorem transferInstTys_goto {S : Subst} {tr : TransferCmd String Expression}
    {c : ExprOrNondet Expression} {lt lf : String} {md : MetaData Expression}
    (h : transferInstTys S tr = .goto c lt lf md) :
    lt ∈ tr.targets ∧ lf ∈ tr.targets := by
  rw [← TransferCmd.targets_mapGuard (mapExprTys (LMonoTy.subst S)) tr]
  unfold transferInstTys at h
  rw [h]
  exact TransferCmd.mem_targets_goto

/-- A jump keeps every bound variable fresh at its target: a local declared before the jumping
    block, or by it, is declared before the target. -/
private theorem jump_fresh {ts : TypeScopes} {g0 : DetCFG} {R : String → Prop}
    {t lt : String} {b0 : BasicBlock String Command Expression} {pre0 : List Command}
    {σ : CoreStore} (hR : R t) (hb0 : g0.blocks.lookup t = some b0) (hcmds : b0.cmds = pre0)
    (hlt : lt ∈ b0.transfer.targets)
    (hf : ∀ x, (σ x).isSome = true →
      (ts.find? x).isSome = true ∨ CFGDeclaredBefore g0 R x t ∨
        x ∈ pre0.flatMap Command.definedVars) :
    ∀ x, (σ x).isSome = true → (ts.find? x).isSome = true ∨ CFGDeclaredBefore g0 R x lt := by
  have hj : Imperative.CFG.Jump g0 t lt := ⟨b0, hb0, hlt⟩
  intro x hx
  rcases hf x hx with hbody | ⟨d, bd, v, hd, hbd, hxd, hdv, hvt⟩ | hpre
  · exact .inl hbody
  · exact .inr ⟨d, bd, v, hd, hbd, hxd, hdv,
      ReflTrans_Transitive _ _ _ _ hvt (.step _ _ _ hj (.refl _))⟩
  · refine .inr ⟨t, b0, lt, hR, hb0, ?_, hj, .refl _⟩
    simpa only [WF.blockInitVars, hcmds] using hpre

/-- One step of a control-flow graph run, against any procedure table, from a well-typed
    configuration whose store is fresh ends in a configuration whose store is fresh. -/
theorem cfgStep_preserves_cfgStoreFresh {π : String → Option Procedure} {P : Program}
    {F : Expression.Factory} {S : Subst} {C : LContext CoreLParams} {ts : TypeScopes}
    {g0 : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    {cfg cfg' : CFGConfig String Command Expression} {evs : Trace Expression}
    (hstep : StepCFGE Expression (EvalCommandE π) cfg evs cfg')
    (hty : CFGConfigWellTyped P F S C ts g0 R Γ cfg) (hf : CFGStoreFresh ts g0 R S cfg) :
    CFGStoreFresh ts g0 R S cfg' := by
  cases hstep with
  | fetch hlk =>
    cases hty with
    | atBlock _ hmap hR _ =>
      subst hmap
      cases hf with
      | atBlock hb =>
        obtain ⟨b0, hb0, hcmds, htr⟩ := lookup_cfgInstTys hlk
        exact .inBlock (pre0 := []) hR hb0 (List.nil_append _).symm hcmds htr
          (fun x hx => (hb x hx).elim .inl (fun h => .inr (.inl h)))
  | @step_cmd _ _ c cs _ _ m σ' _ hev =>
    cases hf with
    | @inBlock _ _ _ _ _ b0 pre0 cs0 hR hb0 hsplit hcs htr hb =>
      cases cs0 with
      | nil => simp at hcs
      | cons c0 rest0 =>
        simp only [List.map_cons, List.cons.injEq] at hcs
        obtain ⟨rfl, rfl⟩ := hcs
        refine .inBlock (pre0 := pre0 ++ [c0]) hR hb0 (by simp [hsplit]) rfl htr ?_
        intro x hx
        by_cases h0 : (m x).isSome = true
        · rcases hb x h0 with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (List.mem_flatMap.mpr
              (by obtain ⟨c1, hc1, hx1⟩ := List.mem_flatMap.mp h
                  exact ⟨c1, List.mem_append_left _ hc1, hx1⟩)))
        · have hn : m x = none := by simpa using h0
          by_cases hdef : x ∈ Command.definedVars c0
          · exact .inr (.inr (List.mem_flatMap.mpr ⟨c0, by simp, hdef⟩))
          · have hdef' : x ∉ Command.definedVars (mapCmdTys (LMonoTy.subst S) c0) := by
              rwa [Command.definedVars_mapCmdTys]
            have := evalCommandE_preserves_none_of_not_def π hev hn hdef'
            simp [this] at hx
  | goto_true _ =>
    cases hf with
    | @inBlock _ _ _ _ _ b0 pre0 cs0 hR hb0 hsplit hcs htr hb =>
      obtain rfl : cs0 = [] := by simpa using hcs.symm
      exact .atBlock (jump_fresh hR hb0 (by simpa using hsplit)
        (transferInstTys_goto htr.symm).1 hb)
  | goto_false _ =>
    cases hf with
    | @inBlock _ _ _ _ _ b0 pre0 cs0 hR hb0 hsplit hcs htr hb =>
      obtain rfl : cs0 = [] := by simpa using hcs.symm
      exact .atBlock (jump_fresh hR hb0 (by simpa using hsplit)
        (transferInstTys_goto htr.symm).2 hb)
  | nondet_true =>
    cases hf with
    | @inBlock _ _ _ _ _ b0 pre0 cs0 hR hb0 hsplit hcs htr hb =>
      obtain rfl : cs0 = [] := by simpa using hcs.symm
      exact .atBlock (jump_fresh hR hb0 (by simpa using hsplit)
        (transferInstTys_goto htr.symm).1 hb)
  | nondet_false =>
    cases hf with
    | @inBlock _ _ _ _ _ b0 pre0 cs0 hR hb0 hsplit hcs htr hb =>
      obtain rfl : cs0 = [] := by simpa using hcs.symm
      exact .atBlock (jump_fresh hR hb0 (by simpa using hsplit)
        (transferInstTys_goto htr.symm).2 hb)
  | finish => exact .terminal

/-- Every run of a control-flow graph, against any procedure table, from a well-typed
    configuration whose store is fresh ends in a configuration whose store is fresh. The graph
    that runs is the well-typed graph `g0` with `S` applied, and its blocks in `R` are ground. -/
theorem cfgStepStar_preserves_cfgStoreFresh {π : String → Option Procedure} {P : Program}
    {F : Expression.Factory} {S : Subst} {C : LContext CoreLParams} {ts : TypeScopes}
    {g0 : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    {cfg cfg' : CFGConfig String Command Expression} {evs : Trace Expression}
    (hg : CFGWellTypedWith P C ts g0 R Γ) (hground : CFGGround R (cfgInstTys S g0))
    (hstar : StepCFGStarE Expression (EvalCommandE π) cfg evs cfg')
    (hty : CFGConfigWellTyped P F S C ts g0 R Γ cfg) (hf : CFGStoreFresh ts g0 R S cfg) :
    CFGStoreFresh ts g0 R S cfg' := by
  revert hty hf
  induction hstar with
  | refl => exact fun _ hf => hf
  | step _ _ _ _ _ hstep _ ih =>
    exact fun hty hf => ih (cfgStep_preserves_cfgConfigWellTyped hg hground hstep hty)
      (cfgStep_preserves_cfgStoreFresh hstep hty hf)

/-- A run starting at a block from a store that binds only body variables starts fresh. -/
theorem CFGStoreFresh.of_storeFresh {ts : TypeScopes} {g0 : DetCFG} {R : String → Prop}
    {S : Subst} {g : DetCFG} {t : String} {ρ : Env Expression}
    (h : StoreFresh ρ.store ts.find?) : CFGStoreFresh ts g0 R S (.atBlock g t ρ) := by
  refine .atBlock fun x hx => .inl ?_
  cases hfx : ts.find? x with
  | none => rw [h x hfx] at hx; cases hx
  | some _ => rfl

/-- In a fresh configuration of a run of a typed graph, the next command finds every variable it
    declares unbound. -/
theorem CFGStoreFresh.init_unbound {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {g0 : DetCFG} {R : String → Prop} {Γ : String → TypeScopes} {S : Subst}
    {g : DetCFG} {t : String} {c : Command} {cs : List Command}
    {tr : TransferCmd String Expression} {ρ : Env Expression}
    (hg : CFGWellTypedWith P C ts g0 R Γ)
    (hf : CFGStoreFresh ts g0 R S (.inBlock g t (c :: cs) tr ρ))
    {x : Expression.Ident} (hx : x ∈ Command.definedVars c) : ρ.store x = none := by
  cases hf with
  | @inBlock _ _ _ _ _ b0 pre0 cs0 hR hb0 hsplit hcs _ hb =>
    cases cs0 with
    | nil => simp at hcs
    | cons c0 rest0 =>
      simp only [List.map_cons, List.cons.injEq] at hcs
      obtain ⟨rfl, -⟩ := hcs
      have hx0 : x ∈ Command.definedVars c0 := by rwa [Command.definedVars_mapCmdTys] at hx
      have hxb : x ∈ WF.blockInitVars b0 := by
        simp only [WF.blockInitVars, hsplit, List.flatMap_append, List.flatMap_cons,
          List.mem_append]
        exact .inr (.inl hx0)
      obtain ⟨tsB, hcsB, -⟩ := hg.blocksTyped t b0 hR hb0
      rw [hsplit] at hcsB
      cases hσ : ρ.store x with
      | none => rfl
      | some _ =>
        exfalso
        rcases hb x (by simp [hσ]) with hbody | ⟨d, bd, v, hd, hbd, hxd, hdv, hvt⟩ | hpre
        · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hbody
          exact CmdExtsWellTyped.not_redeclared hx0 pre0 hcsB
            (.inl (by rw [hg.scopesKeepBody t hR x ty hty]; rfl))
        · exact hg.initsOnce d t bd b0 x hd hR hbd hb0 hxd hxb v hdv hvt
        · exact CmdExtsWellTyped.not_redeclared hx0 pre0 hcsB (.inr hpre)

/-- One step of progress for control-flow graph runs. A well-typed configuration whose store is
    fresh, in a well-typed program whose procedure table contains the program's procedures, is
    finished, steps, or runs next a call that does not finish. -/
theorem cfgStep_progress {C0 : LContext CoreLParams} {ts0 : TypeScopes} {P : Program}
    {π : String → Option Procedure} {F : Expression.Factory} {S : Subst}
    {C : LContext CoreLParams} {ts : TypeScopes} {g0 : DetCFG} {R : String → Prop}
    {Γ : String → TypeScopes} {cfg : CFGConfig String Command Expression}
    (hP : ProgramWellTyped C0 ts0 P)
    (hπ : ∀ (n : String) p, Program.Procedure.find? P n = some p → π n = some p)
    (hg : CFGWellTypedWith P C ts g0 R Γ)
    (hty : CFGConfigWellTyped P F S C ts g0 R Γ cfg) (hf : CFGStoreFresh ts g0 R S cfg) :
    (∃ ρ, cfg = .terminal ρ) ∨
      (∃ evs cfg', StepCFGE Expression (EvalCommandE π) cfg evs cfg') ∨
      CFGCallDoesNotFinish π cfg := by
  cases hty with
  | terminal => exact .inl ⟨_, rfl⟩
  | atBlock _ hmap hR _ =>
    subst hmap
    obtain ⟨b0, hb0⟩ := hg.blocksExist _ hR
    obtain ⟨b, hb⟩ := DetCFG.lookup_mapCmdsGuards_isSome (fc := mapCmdTys (LMonoTy.subst S))
      (fe := mapExprTys (LMonoTy.subst S)) hb0
    exact .inr (.inl ⟨_, _, .fetch hb⟩)
  | @inBlock g t cs cs0 tr tr0 ρ tsc ts' hfac hmap hcs htr hgr hs hbody hcs0 htr0 =>
    cases cs with
    | nil =>
      cases tr with
      | finish md => exact .inr (.inl ⟨_, _, .finish⟩)
      | nondetGoto lt lf md => exact .inr (.inl ⟨_, _, .nondet_true⟩)
      | condGoto p lt lf md =>
        have hty' : CFGConfigWellTyped P F S C ts g0 R Γ
            (.inBlock g t [] (.condGoto p lt lf md) ρ) :=
          .inBlock hfac hmap hcs htr hgr hs hbody hcs0 htr0
        obtain ⟨tsg, p0, -, -, hp0, hp, -, -, -, -, hsg⟩ := hty'.inv_condGoto
        subst hp0
        rw [← hfac] at hsg
        obtain ⟨v, hv, hbool⟩ := eval_bool_progress_inst S hp hsg
        rcases hbool with rfl | rfl
        · exact .inr (.inl ⟨_, _, .goto_true hv⟩)
        · exact .inr (.inl ⟨_, _, .goto_false hv⟩)
    | cons c rest =>
      cases cs0 with
      | nil => simp at hcs
      | cons c0 rest0 =>
        simp only [List.map_cons, List.cons.injEq] at hcs
        obtain ⟨hc, -⟩ := hcs
        cases hcs0 with
        | cons _ ts1 _ _ _ hc0 _ =>
          have hgrc := hgr c List.mem_cons_self
          rw [← hfac] at hs
          cases c with
          | cmd cc =>
            obtain ⟨c1, rfl⟩ := mapCmdTys_eq_cmd hc
            cases hc0 with
            | cmd _ _ hcmd =>
              have hinit : ∀ x xty e md, cc = .init x xty e md → LTy.GroundMono xty := by
                intro x xty e md heq
                subst heq
                exact hgrc
              have hfresh : ∀ x, tsc.find? x = none → x ∈ Cmd.definedVars c1 → ρ.store x = none :=
                fun x _ hx => hf.init_unbound hg
                  (by rw [hc, Command.definedVars_mapCmdTys]; exact hx)
              obtain ⟨σ', evs, heval⟩ := CmdWellTyped.progress hcmd hc hinit hs hfresh
              exact .inr (.inl ⟨_, _, .step_cmd (.cmd_sem heval)⟩)
          | call n tyArgs' callArgs' md =>
            obtain ⟨tyArgs, callArgs, rfl, htyArgs, hargs⟩ := mapCmdTys_eq_call hc
            rcases CmdExtWellTyped.call_eval_progress hP hc0 htyArgs hargs (hπ n) hgrc hs
              with ⟨_, _, he⟩ | ⟨_, _, hcallee, hno, hentry, hrun⟩
            · exact .inr (.inl ⟨_, _, .step_cmd he⟩)
            · exact .inr (.inr (.call hcallee hno hentry hrun))

end -- public section

end TypeSpec
end Core
