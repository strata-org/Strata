/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSim
public import Strata.Languages.Core.PathExplorer.RefSimCFG
public import Strata.Languages.Core.PathExplorer.RefSimDropCFG
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Imperative.CmdProps
import Strata.Languages.Core.ExpressionsProps
import Strata.Languages.Core.Logic.StoreFrame

/-! # A reference CFG step ignores the dead variables its store binds

The reference CFG semantics (`StepCFGE` with `EvalCommandE π`) has the frame property for
`CFGDropExt` (`RefSim.ExtFrame`, `PathExplorer/RefSim`): if `r'` is `r` with more
variables bound, each dead at `r` (`CFGDeadAt`), a step of `r'` is matched by a step of `r` with
events observed alike (`Event.obs`), to a configuration that the target of `r'`'s step extends
by dead variables again (`cfgDropExt_step`); and `r` meets `CFGNextOK` when `r'` does
(`cfgDropExt_nextOK`), which `cfgRefSim_extFrame` packages. So the steps of the path explorer
(`--vcgen symexec`) on a CFG body keep the tracking property up to `CFGDropExt`
(`RefSim.stepClosedObls_tracksUpTo`).

A dead variable is one no step from the configuration on declares, reads or writes
(`CFGAvoids`); the command-level fact is `evalCommandE_drop`. A base command evaluates and
writes only variables it reads or writes, and emits its check at the whole store, which is
observed only through the condition's value; a call evaluates its input arguments, reads its
`out` variables and writes back its `out` and `inout` variables (`CmdExt.readVars`,
`CmdExt.modifiedVars`), and its events are at the callee's stores, which the caller's dead
variables do not reach.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- Defining or updating `x` as `v` in both stores keeps them agreeing except at variables of
    `D` the second leaves unbound. -/
private theorem drop_update {D : Expression.Ident → Prop} {σ σs σ1 : SemanticStore Expression}
    {x : Expression.Ident} {v : Expression.Val} (hσ : ∀ y, σ y = σs y ∨ (σs y = none ∧ D y))
    (h1 : σ1 x = some v) (hfr : ∀ y, x ≠ y → σ1 y = σ y) :
    ∀ y, σ1 y = SemanticStore.update σs x v y ∨
      (SemanticStore.update σs x v y = none ∧ D y) := by
  intro y
  by_cases hy : x = y
  · subst hy; left; rw [h1]; simp [SemanticStore.update]
  · rw [hfr y hy]
    have : SemanticStore.update σs x v y = σs y := by
      simp [SemanticStore.update, Ne.symm hy]
    rw [this]; exact hσ y

/-- Updating the variables `xs`, none of them in `D`, from two stores that agree except at
    variables of `D` the second leaves unbound, gives two such stores. -/
private theorem updateStates_drop {D : Expression.Ident → Prop} {σ σs σ1 : SemanticStore Expression}
    {xs : List Expression.Ident} {vs : List Expression.Val} (h : UpdateStates σ xs vs σ1)
    (hσ : ∀ y, σ y = σs y ∨ (σs y = none ∧ D y)) (hx : ∀ y ∈ xs, ¬ D y) :
    ∃ σ1', UpdateStates σs xs vs σ1' ∧ ∀ y, σ1 y = σ1' y ∨ (σ1' y = none ∧ D y) := by
  induction h generalizing σs with
  | update_none => exact ⟨_, .update_none, hσ⟩
  | @update_some σ0 x v σm xs vs σ2 hu _ ih =>
    obtain ⟨h0, h1, hfr⟩ := hu
    have hxs : σs x = σ0 x := by
      rcases hσ x with h | ⟨-, hD⟩
      · exact h.symm
      · exact absurd hD (hx x List.mem_cons_self)
    obtain ⟨σ1', hU, hst⟩ := ih (drop_update hσ h1 hfr)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    exact ⟨σ1', .update_some (.update (hxs.trans h0) (by simp [SemanticStore.update])
      (fun y hy => by simp [SemanticStore.update, Ne.symm hy])) hU, hst⟩

/-- A variable among a base command's annotated reads (`Cmd.getTypedVars`) is among its reads
(`Cmd.getVars`). -/
private theorem mem_getVars_of_typedVars {b : Imperative.Cmd Expression} {x : Expression.Ident}
    {t : Expression.Ty} (h : (x, t) ∈ Cmd.getTypedVars b) : x ∈ Cmd.getVars b := by
  have he : ∀ e : Expression.Expr, (x, t) ∈ HasFvars.getTypedFvars (P := Expression) e →
      x ∈ HasFvars.getFvars (P := Expression) e := fun e h => by
    obtain ⟨T, hm, -⟩ := Expression.mem_typedFvars h
    show x ∈ LExpr.LExpr.getVars e
    rw [Lambda.getVars_eq_freeVars_idents]; exact List.mem_map_of_mem hm
  cases b with
  | init _ _ e _ =>
    cases e with
    | det e => simp only [Cmd.getVars, ExprOrNondet.getVars_det]; exact he e h
    | nondet => simp [Cmd.getTypedVars, ExprOrNondet.getTypedVars] at h
  | set _ e _ =>
    cases e with
    | det e =>
      simp only [Cmd.getVars, ExprOrNondet.getVars_det, List.mem_append]; exact .inr (he e h)
    | nondet => simp [Cmd.getTypedVars, ExprOrNondet.getTypedVars] at h
  | assert _ e _ | check _ e _ | assume _ e _ | cover _ e _ => exact he e h

/-- **A command ignores the variables it never declares, reads or writes.** Let the store `σs`
    agree with `σ` except at variables of `D` that `σs` leaves unbound, none of which the
    command `c` declares, reads or writes. A step of `c` (`EvalCommandE π`) from `σ` to `σ1` is
    matched by a step of `c` from `σs` whose events are observed alike (`Event.obs`), to a store
    that agrees with `σ1` except at variables of `D` it leaves unbound. -/
private theorem evalCommandE_drop {π : String → Option Procedure} {F : Expression.Factory}
    {D : Expression.Ident → Prop} {σ σs σ1 : SemanticStore Expression} {c : Command}
    {evs : Trace Expression} (h : EvalCommandE π F σ c σ1 evs)
    (hσ : ∀ y, σ y = σs y ∨ (σs y = none ∧ D y))
    (hc : ∀ y, D y → y ∉ Command.definedVars c ∧
      y ∉ HasVarsImp.readVars (P := Expression) c ++ HasVarsImp.modifiedVars (P := Expression) c) :
    ∃ σ1' evs', EvalCommandE π F σs c σ1' evs' ∧ evs'.map Event.obs = evs.map Event.obs ∧
      ∀ y, σ1 y = σ1' y ∨ (σ1' y = none ∧ D y) := by
  have hv : ∀ y, y ∈ Command.definedVars c ∨
      y ∈ HasVarsImp.readVars (P := Expression) c ++ HasVarsImp.modifiedVars (P := Expression) c →
      σs y = σ y := by
    intro y hy
    rcases hσ y with h | ⟨-, hD⟩
    · exact h.symm
    · rcases hy with hy | hy
      · exact absurd hy (hc y hD).1
      · exact absurd hy (hc y hD).2
  have hr : ∀ y ∈ HasVarsImp.readVars (P := Expression) c, σs y = σ y :=
    fun y hy => hv y (.inr (List.mem_append_left _ hy))
  have hm : ∀ y ∈ HasVarsImp.modifiedVars (P := Expression) c, σs y = σ y :=
    fun y hy => hv y (.inr (List.mem_append_right _ hy))
  cases h with
  | cmd_sem h =>
    rename_i b
    obtain ⟨N, hNe⟩ : ∃ N : Expression.Ident → Bool,
        ∀ y, N y = ((σs y).isNone && (σ y).isSome) := ⟨_, fun _ => rfl⟩
    have hN : ∀ y, N y = true → D y := fun y hy => by
      rcases hσ y with h | ⟨-, hD⟩
      · cases hs : σs y <;> simp [hNe, h, hs] at hy
      · exact hD
    have hdrop : Logic.dropStore N σ = σs := by
      funext y
      unfold Logic.dropStore
      rcases hσ y with h | ⟨h1, -⟩
      · cases hs : σs y <;> simp [hNe, h, hs]
      · cases hs : σ y <;> simp [hNe, h1, hs]
    have hav : Core.Specification.Analysis.WPPipeline.cmdNamesAvoid N (.cmd b) := by
      intro y hy
      cases hNy : N y
      · rfl
      · exfalso
        obtain ⟨hdef, hrm⟩ := hc y (hN y hNy)
        simp only [List.mem_append, List.mem_map] at hy
        rcases hy with ((hy | hy) | hy) | ⟨⟨_, t⟩, hxt, rfl⟩
        · exact hrm (List.mem_append_left _ hy)
        · exact hrm (List.mem_append_right _ hy)
        · exact hdef hy
        · exact hrm (List.mem_append_left _ (mem_getVars_of_typedVars hxt))
    obtain ⟨h', hev⟩ := Logic.evalE_dropStore (N := N) (c := .cmd b) h hav
    rw [hdrop] at h'
    refine ⟨_, _, EvalCmdExtE.cmd_sem h', ?_, fun y => ?_⟩
    · rw [List.map_map]
      refine List.map_congr_left fun ev hmem => ?_
      obtain ⟨-, hfv⟩ := hev ev hmem
      cases ev <;>
        simp only [Function.comp_apply, Logic.dropEvent, Logic.dropArg, Event.obs,
          Event.condition, Prod.mk.injEq, true_and] at hfv ⊢ <;>
        exact Logic.eval_dropStore _ _ hfv
    · by_cases hy : N y = true
      · exact .inr ⟨by simp [Logic.dropStore, hy], hN y hy⟩
      · exact .inl (by simp [Logic.dropStore, hy])
  | call_sem hπ hno hentry hbody hexit =>
    obtain ⟨iv, ov, hE, hR, hI⟩ := hentry
    obtain ⟨hnd, outs, hRo, hU, hrel⟩ := hexit
    have hl : ∀ y ∈ CallArg.getLhs _, σs y = σ y := fun y hy => hm y hy
    obtain ⟨σ1', hU', hst1⟩ := updateStates_drop hU hσ
      (fun y hy hD => (hc y hD).2 (List.mem_append_right _ hy))
    exact ⟨σ1', _, EvalCmdExtE.call_sem hπ hno
      ⟨iv, ov, hE.congr_store (fun e he y hy => hr y (List.mem_flatMap.2 ⟨e, he, hy⟩))
          fun e he => Logic.eval_congr _ _ fun y hy => hr y (List.mem_flatMap.2 ⟨e, he, hy⟩),
        hR.congr_store fun y hy => hl y (CallArg.mem_getLhs_of_mem_getOutArgs hy), hI⟩
      hbody ⟨hnd, outs, hRo, hU', valuesOfStoredTy_congr_store hrel hl⟩, rfl, hst1⟩
  | call_abstract_sem hπ ho hentry hhavoc hexit =>
    obtain ⟨iv, ov, hE, hR, hI⟩ := hentry
    obtain ⟨hnd, outs, hRo, hU, hrel⟩ := hexit
    have hl : ∀ y ∈ CallArg.getLhs _, σs y = σ y := fun y hy => hm y hy
    obtain ⟨σ1', hU', hst1⟩ := updateStates_drop hU hσ
      (fun y hy hD => (hc y hD).2 (List.mem_append_right _ hy))
    exact ⟨σ1', _, EvalCmdExtE.call_abstract_sem hπ ho
      ⟨iv, ov, hE.congr_store (fun e he y hy => hr y (List.mem_flatMap.2 ⟨e, he, hy⟩))
          fun e he => Logic.eval_congr _ _ fun y hy => hr y (List.mem_flatMap.2 ⟨e, he, hy⟩),
        hR.congr_store fun y hy => hl y (CallArg.mem_getLhs_of_mem_getOutArgs hy), hI⟩
      hhavoc ⟨hnd, outs, hRo, hU', valuesOfStoredTy_congr_store hrel hl⟩, rfl, hst1⟩

/-- A step from `r` to `y'` gives `CFGDropExt y' y` for a configuration `y` of the shape of `y'`
    whose store agrees with `y'`'s except at variables dead at `r` that `y'` leaves unbound. -/
private theorem cfgDropExt_of_step {EventT : Type _}
    {EvalCmd : EvalCmdParamE Expression Command EventT}
    {r y y' : CFGConfig String Command Expression} {evs : List EventT}
    (hs : StepCFGE Expression EvalCmd r evs y') (hy : y = cfgWithStore y.getStore y')
    (hst : ∀ x, y.getStore x = y'.getStore x ∨ (y'.getStore x = none ∧ CFGDeadAt x r)) :
    CFGDropExt y' y :=
  ⟨hy, fun x => (hst x).imp_right fun h => ⟨h.1, cfgDeadAt_step hs h.2⟩⟩

/-- **A reference CFG step ignores dead variables.** If `r'` is `r` with more variables bound,
    each dead at `r` (`CFGDropExt r r'`), a step of `r'` (`StepCFGE` with `EvalCommandE π`) with
    events `evs` to `y` is matched by a step of `r` with events observed alike (`Event.obs`) to
    a configuration `y'` with `CFGDropExt y' y`. -/
private theorem cfgDropExt_step {π : String → Option Procedure}
    {r r' y : CFGConfig String Command Expression} {evs : Trace Expression}
    (hext : CFGDropExt r r') (h : StepCFGE Expression (EvalCommandE π) r' evs y) :
    ∃ evs' y', StepCFGE Expression (EvalCommandE π) r evs' y' ∧ CFGDropExt y' y ∧
      evs'.map Event.obs = evs.map Event.obs := by
  obtain ⟨hr, hst⟩ := hext
  generalize r'.getStore = σ' at hr hst
  subst hr
  cases r with
  | terminal ρ => cases h
  | atBlock g l ρ =>
    obtain ⟨σs, f⟩ := ρ
    change StepCFGE Expression (EvalCommandE π) (.atBlock g l ⟨σ', f⟩) evs y at h
    cases h with
    | fetch hb =>
      have hs : StepCFGE Expression (EvalCommandE π) (.atBlock g l ⟨σs, f⟩) [] _ := .fetch hb
      exact ⟨[], _, hs, cfgDropExt_of_step hs rfl hst, rfl⟩
  | inBlock g l cs tr ρ =>
    obtain ⟨σs, f⟩ := ρ
    change StepCFGE Expression (EvalCommandE π) (.inBlock g l cs tr ⟨σ', f⟩) evs y at h
    cases h with
    | step_cmd hc =>
      rename_i c cs σ1
      obtain ⟨σ1', evs', hc', hobs, hst1⟩ := evalCommandE_drop hc hst fun x hx => by
        obtain ⟨⟨h1, h2, -⟩, -⟩ := hx
        exact ⟨fun hd => h1 (List.mem_flatMap.2 ⟨c, List.mem_cons_self, hd⟩),
          h2 c List.mem_cons_self⟩
      have hs : StepCFGE Expression (EvalCommandE π) (.inBlock g l (c :: cs) tr ⟨σs, f⟩) evs'
          (.inBlock g l cs tr ⟨σ1', f⟩) := .step_cmd hc'
      exact ⟨evs', _, hs, cfgDropExt_of_step hs rfl hst1, hobs⟩
    | goto_true hb =>
      rename_i p lt lf md
      have hs : StepCFGE Expression (EvalCommandE π)
          (.inBlock g l [] (.condGoto p lt lf md) ⟨σs, f⟩) [] (.atBlock g lt ⟨σs, f⟩) := by
        refine .goto_true ?_
        show Expression.eval f σs p = _
        rw [Logic.eval_congr _ _ (σ' := σ') fun x hx => ?_]
        · exact hb
        · rcases hst x with h | ⟨-, hd⟩
          · exact h.symm
          · exact absurd hx (hd.1.2.2 p lt lf md rfl)
      exact ⟨[], _, hs, cfgDropExt_of_step hs rfl hst, rfl⟩
    | goto_false hb =>
      rename_i p lt lf md
      have hs : StepCFGE Expression (EvalCommandE π)
          (.inBlock g l [] (.condGoto p lt lf md) ⟨σs, f⟩) [] (.atBlock g lf ⟨σs, f⟩) := by
        refine .goto_false ?_
        show Expression.eval f σs p = _
        rw [Logic.eval_congr _ _ (σ' := σ') fun x hx => ?_]
        · exact hb
        · rcases hst x with h | ⟨-, hd⟩
          · exact h.symm
          · exact absurd hx (hd.1.2.2 p lt lf md rfl)
      exact ⟨[], _, hs, cfgDropExt_of_step hs rfl hst, rfl⟩
    | nondet_true =>
      rename_i lt lf md
      have hs : StepCFGE Expression (EvalCommandE π)
          (.inBlock g l [] (.nondetGoto lt lf md) ⟨σs, f⟩) [] (.atBlock g lt ⟨σs, f⟩) :=
        .nondet_true
      exact ⟨[], _, hs, cfgDropExt_of_step hs rfl hst, rfl⟩
    | nondet_false =>
      rename_i lt lf md
      have hs : StepCFGE Expression (EvalCommandE π)
          (.inBlock g l [] (.nondetGoto lt lf md) ⟨σs, f⟩) [] (.atBlock g lf ⟨σs, f⟩) :=
        .nondet_false
      exact ⟨[], _, hs, cfgDropExt_of_step hs rfl hst, rfl⟩
    | finish =>
      rename_i md
      have hs : StepCFGE Expression (EvalCommandE π)
          (.inBlock g l [] (.finish md) ⟨σs, f⟩) [] (.terminal ⟨σs, f⟩) := .finish
      exact ⟨[], _, hs, cfgDropExt_of_step hs rfl hst, rfl⟩

/-- `ExprOK` of an expression carries over to a store that agrees on its free variables. -/
private theorem exprOK_agree {M : ModeledFactory CoreLParams} {σ σ' : SemanticStore Expression}
    {e : Expression.Expr} (hag : ∀ y ∈ HasFvars.getFvars (P := Expression) e, σ y = σ' y)
    (h : ExprOK M σ e) : ExprOK M σ' e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hmem : ∀ x ty, (x, ty) ∈ e.freeVars → x ∈ HasFvars.getFvars (P := Expression) e :=
    fun x ty hx => by
      show x ∈ LExpr.LExpr.getVars e
      rw [getVars_eq_freeVars_idents]
      exact List.mem_map.2 ⟨_, hx, rfl⟩
  refine ⟨h1, h2, fun x ty hx => ?_, fun x hx => ?_, h5⟩
  · obtain ⟨s, hs, ha⟩ := h3 x ty hx
    refine ⟨s, hs, ?_⟩
    simp only [ValStore.ann] at ha ⊢
    rw [← hag x (hmem x ty hx)]
    exact ha
  · obtain ⟨v, hv, htc⟩ := h4 x hx
    exact ⟨v, (hag x hx) ▸ hv, htc⟩

/-- A configuration meets `CFGNextOK` when a configuration extending it by dead variables does
    (`CFGDropExt`). -/
private theorem cfgDropExt_nextOK {pre : String} {M : ModeledFactory CoreLParams}
    {r r' : CFGConfig String Command Expression} (hext : CFGDropExt r r')
    (h : CFGNextOK pre M r') : CFGNextOK pre M r := by
  obtain ⟨hr, hst⟩ := hext
  generalize r'.getStore = σ' at hr hst
  subst hr
  have hag : ∀ x, ¬ CFGDeadAt x r → σ' x = r.getStore x := fun x hx => by
    rcases hst x with h | h
    · exact h
    · exact absurd h.2 hx
  cases r with
  | atBlock => trivial
  | terminal => trivial
  | inBlock g l cs tr ρ =>
    cases cs with
    | cons c cs =>
      have hr : ∀ y ∈ HasVarsImp.readVars (P := Expression) c, σ' y = ρ.store y :=
        fun y hy => hag y fun hd => hd.1.2.1 c List.mem_cons_self (List.mem_append_left _ hy)
      change CommandOK pre M σ' c at h
      show CommandOK pre M ρ.store c
      cases c with
      | call => trivial
      | cmd b =>
        cases b with
        | init x ty e md =>
          cases e with
          | det e =>
            exact ⟨h.1, h.2.1, exprOK_agree (fun y hy => hr y (by
              simpa [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars] using hy)) h.2.2⟩
          | nondet => exact h
        | set x e md =>
          cases e with
          | det e =>
            exact ⟨h.1, exprOK_agree (fun y hy => hr y (by
              simp [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, hy])) h.2⟩
          | nondet => exact h
        | assert _ e _ | check _ e _ | assume _ e _ | cover _ e _ =>
          exact ⟨h.1, exprOK_agree (fun y hy => hr y (by
            simpa [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars] using hy)) h.2⟩
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        change exprNoSym pre p = true ∧ ExprOK M σ' p at h
        exact ⟨h.1, exprOK_agree (fun y hy => hag y fun hd => hd.1.2.2 p lt lf md rfl hy) h.2⟩
      | nondetGoto => trivial
      | finish => trivial

/-- **`CFGDropExt` has the frame property** (`RefSim.ExtFrame`) for the CFG instance of the
    step simulation (`cfgRefSim`). -/
theorem cfgRefSim_extFrame (c : ExploreCfg) (M : ModeledFactory CoreLParams)
    (π : String → Option Procedure) (G : Core.DetCFG) :
    (cfgRefSim c M π G).ExtFrame CFGDropExt where
  step := fun hext h => cfgDropExt_step hext h
  nextOK := fun hext h => cfgDropExt_nextOK hext h

end -- public section

end Core.SymExec
