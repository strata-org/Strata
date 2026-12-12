/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.InoutArgsSim
import all Strata.Languages.Cortex.InoutArgs
import all Strata.Languages.Cortex.InoutArgsProps
import all Strata.Languages.Cortex.InoutArgsSim
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.TypedRunProps
import all Strata.Languages.Cortex.SafeRefsProps
import Strata.Languages.Cortex.HeapExplicitSim
import Strata.Languages.Cortex.HeapExplicitCallsCallSim
import Strata.Languages.Cortex.HeapExplicitCallsSteps
import Strata.Languages.Cortex.HeapExplicitCallsMain
import Strata.Languages.Cortex.HeapExplicitCallsBody
import Strata.Languages.Cortex.TrivialPassesCorrect
import Strata.Languages.Cortex.CopyAssignedInputsProps
import all Strata.Languages.Cortex.CopyAssignedInputsSim

/-! # The runs of a frame of the input of `InoutArgs` simulated, step by step

A call with temporaries is simulated by its group (`group_normal`, `group_exn`); the other steps
by themselves. Bodies are simulated through the declarations of their temporaries at the entry
(`body_start`), and runs of frames by mutual induction over commands, calls, bodies and steps
(`trace_sim`).

## Key definitions

- `Rest`, `FrRel`, `CfgRel`, `CfgGoal`.

## Key theorems

- `group_normal`, `group_exn`, `body_start`, `trace_sim`.
-/

namespace Cortex.InoutArgs

open Imperative Lambda Cortex.Sem
open Cortex.HeapExplicit (TypedStore CallArgsTyped step_one ident_ext RunsNormally)
open CopyAssignedInputs (initState_eq updateState_eq initState_update
    updateState_update storedTy_at)

public section

/-! ## Arguments of a call -/

/-- An initialization writes its values to its distinct names. -/
theorem initStates_get {σ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : InitStates σ xs vs σ') : ∀ (n : Nat) x v, xs[n]? = some x → vs[n]? = some v →
      σ' x = some v := by
  induction h with
  | init_none => intro n x v hx; simp at hx
  | @init_some σ₀ x₀ v₀ σ₁ xs vs σ₂ h₁ h₂ ih =>
    intro n x v hx hv
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hv
      subst hx hv
      cases h₁ with
      | init _ hs _ => rw [HeapExplicit.initStates_keepBound h₂ (by simp [hs]), hs]
    | succ n => exact ih n x v (by simpa using hx) (by simpa using hv)

/-- The entry store of a call holds at each input the value of its argument. -/
theorem callFrame_arg {Γ₀ : UnorderedProgram} {f : Fac} {σ σ₀ : Store} {p : Procedure}
    {args : List Expr} {lhs : List Core.Expression.Ident} (h : CallFrame Γ₀ f σ p args lhs σ₀)
    {i : Nat} {a : Expr} {xt : Core.Expression.Ident × LTy}
    (ha : args[i]? = some a) (hx : p.inputs[i]? = some xt) :
    ∃ v, Core.Expression.eval f σ (eraseExpr Γ₀ a) = some v ∧ σ₀ xt.1 = some v := by
  obtain ⟨gvals, ins, outs, σG, σI, -, hig, hev, hii, -, hio⟩ := h
  rw [evalExpressions_iff] at hev
  obtain ⟨v, hv, -, hvv⟩ := hev.getElem?_some (by rw [List.getElem?_map, ha]; rfl)
  refine ⟨v, hvv, ?_⟩
  have hI := initStates_get hii i xt.1 v (by rw [List.getElem?_map, hx]; rfl) hv
  rw [HeapExplicit.initStates_keepBound hio (by simp [hI]), hI]

/-- Two lists have, at a common position, a pair of their zip. -/
theorem mem_zip_of_getElem? {α β : Type _} :
    ∀ {l : List α} {l' : List β} {n : Nat} {a : α} {b : β}, l[n]? = some a → l'[n]? = some b →
      (a, b) ∈ l.zip l'
  | _ :: _, _ :: _, 0, _, _, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
    subst ha hb; exact .head _
  | _ :: l, _ :: l', n + 1, _, _, ha, hb =>
    .tail _ (mem_zip_of_getElem? (l := l) (l' := l') (n := n)
        (by simpa using ha) (by simpa using hb))
  | [], _, _, _, _, ha, _ => by simp at ha
  | _ :: _, [], _, _, _, _, hb => by simp at hb

/-! ## Groups -/

section Group

variable {Γ : UnorderedProgram} {tt : Core.Expression.Ident → Option LMonoTy}

/-- The input's call frame of a call, and the safety of its entry store. -/
private theorem callProc_frame {s s₁ : CState} {lhs : List Core.Expression.Ident} {q : ProcName}
    {args : List Expr} {md : MD} {evs : Trace Core.Expression} {p : Procedure}
    (hfp : (Cx Γ).findProcedure? q = some p)
    (h : EvalIRCmd (Cx Γ) s (.call lhs q args md) s₁ evs) :
    ∃ σ₀, CallFrame (Cx Γ) s.env.factory s.env.store p args lhs σ₀ ∧
      StoreSafe s.env.factory s.heap σ₀ ∧ lhs.Nodup := by
  cases h with
  | call hcp =>
    cases hcp with
    | normal hfp₂ _ hcf hss _ _ hnd => rw [hfp] at hfp₂; cases hfp₂; exact ⟨_, hcf, hss, hnd⟩
    | raised hfp₂ _ hcf hss _ _ hnd => rw [hfp] at hfp₂; cases hfp₂; exact ⟨_, hcf, hss, hnd⟩
    | abstract hfp₂ _ hcf hss _ _ _ _ _ _ hnd =>
      rw [hfp] at hfp₂; cases hfp₂; exact ⟨_, hcf, hss, hnd⟩

/-- **The call of a group.** A call of the input with temporaries, simulated by the same call in
the output (`CmdGoal`), is simulated by the writes of its arguments to the temporaries, which run
without events, and the group's call, with the call's exception and events: in the store after
the writes, each temporary holds the value of its argument, of its type, and the other names keep
their values; the group's call ends as `callProc_group` states; and each target's value after the
input's call has its temporary's type. -/
private theorem group_call (hc : SimCtx Γ) (htt : TtOK tt) {s s₁ s' : CState}
    {lhs : List Core.Expression.Ident} {q : ProcName} {args : List Expr} {md : MD}
    {p : Procedure} {pts : List Pt} {evs : Trace Core.Expression}
    {ann : Core.Expression.Ident → Option LMonoTy}
    (hfp : (Cx Γ).findProcedure? q = some p) (hg : GroupOK Γ tt p lhs args pts)
    (hok : COK (.call lhs q args md)) (hs : s.exn = none)
    (hin : EvalIRCmd (Cx Γ) s (.call lhs q args md) s₁ evs)
    (ih : CmdGoal Γ s (.call lhs q args md) s₁ evs)
    (hty : CmdTyped (Cx Γ) ann (.call lhs q args md))
    (hts : TypedStore s.env.factory ann s.env.store)
    (hwf : WellFormedSemanticEval (P := Core.Expression) s.env.factory)
    (hsv : SafeValues s.env.factory)
    (hm : HeapApiModel (Cx Γ) s.env.factory) (hsf : s.Safe (Cx Γ) s.env.factory)
    (hst : StRel tt s s') :
    ∃ σp s₃ s₄ evs', RunsNormally (Cx' Γ) s' (groupPre pts md)
        { s' with env := { s'.env with store := σp } } [] ∧
      CallProc (Cx' Γ) { s' with env := { s'.env with store := σp } } (groupLhs lhs pts) q
        (groupArgs args pts) md s₄ evs' ∧
      EvRel evs evs' ∧ StRel tt s₁ s₃ ∧ s₄.heap = s₃.heap ∧ s₄.env.factory = s.env.factory ∧
      s₄.exn = s₃.exn ∧
      (s₃.exn = none →
        (∀ y, (∀ pt ∈ pts, y ≠ ident pt.2 ∧ y ≠ pt.1.2.2.2.1) → s₄.env.store y = s₃.env.store y) ∧
        ∀ pt ∈ pts, ∃ r, s₄.env.store (ident pt.2) = some r ∧
          s₃.env.store pt.1.2.2.2.1 = some r ∧
          HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s'.env.store
            pt.1.2.2.2.1 r ∧
          s₄.env.store pt.1.2.2.2.1 = s'.env.store pt.1.2.2.2.1) ∧
      (∀ v, s₃.exn = some v → s₄.env.store = σp) ∧
      (∀ y, (∀ pt ∈ pts, y ≠ ident pt.2) → σp y = s'.env.store y) ∧
      (∀ pt ∈ pts, ∃ m v, tt (ident pt.2) = some m ∧ σp (ident pt.2) = some v ∧
        IsOfTy s.env.factory v m) ∧
      (∀ pt ∈ pts, ∀ r, s₁.env.store pt.1.2.2.2.1 = some r →
        ∃ m, tt (ident pt.2) = some m ∧ IsOfTy s.env.factory r m) ∧ lhs.Nodup := by
  have hl : ∀ x ∈ lhs, IsTemp x = false := fun x hx => hok.2.1 x hx
  have ha : ∀ e ∈ args, ∀ x ∈ HasFvars.getFvars (P := Core.Expression) e, IsTemp x = false :=
    fun e he => hok.1 e he
  obtain ⟨s₃, evs', hE, hrel, hst₃⟩ := ih tt s' ann htt hok hty hts hwf hsv hm hsf hst
  have hcall : CallProc (Cx' Γ) s' lhs q args md s₃ evs' := by cases hE; assumption
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨htyi, htyo⟩ := hty.2.1 p hfp
  obtain ⟨σ₀, hcf₀, hss₀, hnd⟩ := callProc_frame hfp hin
  obtain ⟨-, hts₁⟩ := evalIRCmd_typed (prog := .unordered Γ) hc.typed hin hty
    (hc.globalsAnn ann) rfl hts
  obtain ⟨hf, hj, ht⟩ := hg.facts
  have hτ : ∀ pt ∈ pts, ∃ τ, tt (ident pt.2) = some τ ∧
      (∃ v, Core.Expression.eval s.env.factory s.env.store (eraseExpr (Cx Γ) pt.1.2.2.1) = some v ∧
        SafeRef s.env.factory s.heap v ∧ IsOfTy s.env.factory v τ) ∧
      ann pt.1.2.2.2.1 = some τ := by
    intro pt hpt
    obtain ⟨hij, ha', hx', ⟨n, hn⟩, -, htt'⟩ := hf pt hpt
    obtain ⟨τ, hτ', -, hfv, htc⟩ := htyi _ _ (mem_zip_of_getElem? ha' hn)
    obtain ⟨v, hv, hσ₀⟩ := callFrame_arg hcf₀ ha' hn
    obtain ⟨o', xt, ho, hxt, -⟩ := mem_inoutPositions hij
    rw [hn] at hxt
    cases hxt
    refine ⟨τ, htt'.trans hτ', ⟨v, hv, hss₀ _ v hσ₀, HeapExplicit.eval_annTyped hfv htc hts hv⟩, ?_⟩
    rw [htyo _ _ (mem_zip_of_getElem? hx' ho), ← hc.inout p hp _ _ hij _ _ hn ho, hτ']
  let L := pts.map fun pt => (ident pt.2, pt.1.2.2.1)
  have hLm : L.map Prod.fst = pts.map fun pt => ident pt.2 := by simp [L, List.map_map]
  have hpre : groupPre pts md = L.map fun xe => .cmd (.set xe.1 (.det xe.2) md) := by
    simp [L, groupPre, List.map_map]
  have hnL : (L.map Prod.fst).Nodup := by
    rw [hLm, show (fun pt : Pt => ident pt.2) = ident ∘ Prod.snd from rfl, ← List.map_map]
    exact List.Pairwise.map _ (fun a b hab he =>
      hab (congrArg (fun i : Core.Expression.Ident => i.name) he)) ht
  have hmemL : ∀ y, y ∈ L.map Prod.fst → ∃ pt ∈ pts, y = ident pt.2 := fun y hy => by
    rw [hLm] at hy
    obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hy
    exact ⟨pt, hpt, rfl⟩
  have hargOK : ∀ pt ∈ pts, ∀ y ∈ HasFvars.getFvars (P := Core.Expression) pt.1.2.2.1,
      IsTemp y = false := fun pt hpt =>
    ha _ (List.mem_of_getElem? (hf pt hpt).2.1)
  have heval : ∀ pt ∈ pts, Core.Expression.eval s.env.factory s'.env.store
      (eraseExpr (Cx' Γ) pt.1.2.2.1) =
      Core.Expression.eval s.env.factory s.env.store (eraseExpr (Cx Γ) pt.1.2.2.1) := by
    intro pt hpt
    rw [SimCtx.eraseExpr_eq]
    exact eval_agree hst.agree (hargOK pt hpt)
  obtain ⟨σp, hrun, hk, hw⟩ := sets_run (Γ₀ := Cx' Γ) hwf.var md L s' hst.factory hnL
    (fun xe hxe y hy hm' => by
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hxe
      obtain ⟨pt', hpt', rfl⟩ := hmemL y hm'
      rw [CopyAssignedInputs.getFvars_eraseExpr] at hy
      have h1 := hargOK pt hpt _ hy
      rw [(hf pt' hpt').2.2.2.2.1] at h1; cases h1)
    (fun xe hxe => by
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hxe
      obtain ⟨τ, htτ, ⟨v, hv, hsv, hvτ⟩, -⟩ := hτ pt hpt
      obtain ⟨w, hw, hwτ⟩ := hst.temps _ τ htτ
      exact ⟨v, (heval pt hpt).trans hv, ⟨w, .forAll [] τ, hw, hwτ, hvτ⟩,
        .inl (by rw [hst.heap]; exact hsv)⟩)
  have hkeep : ∀ y, (∀ pt ∈ pts, y ≠ ident pt.2) → σp y = s'.env.store y := fun y hy =>
    hk y fun hm' => by obtain ⟨pt, hpt, rfl⟩ := hmemL y hm'; exact hy pt hpt rfl
  have htmp : ∀ pt ∈ pts, σp (ident pt.2) =
      Core.Expression.eval s'.env.factory s'.env.store (eraseExpr (Cx' Γ) pt.1.2.2.1) :=
    fun pt hpt => hst.factory ▸ hw (ident pt.2, pt.1.2.2.1) (List.mem_map.2 ⟨pt, hpt, rfl⟩)
  have hσt : ∀ pt ∈ pts, ∃ τ v, tt (ident pt.2) = some τ ∧ σp (ident pt.2) = some v ∧
      IsOfTy s.env.factory v τ := by
    intro pt hpt
    obtain ⟨τ, htτ, ⟨v, hv, -, hvτ⟩, -⟩ := hτ pt hpt
    refine ⟨τ, v, htτ, (htmp pt hpt).trans ?_, hvτ⟩
    rw [hst.factory]; exact (heval pt hpt).trans hv
  have hres₁ : ∀ pt ∈ pts, ∀ r, s₁.env.store pt.1.2.2.2.1 = some r →
      ∃ m, tt (ident pt.2) = some m ∧ IsOfTy s.env.factory r m := by
    intro pt hpt r hr
    obtain ⟨τ, htτ, -, hax⟩ := hτ pt hpt
    exact ⟨τ, htτ, hts₁ _ r τ hr hax⟩
  obtain ⟨s₄, hcp, hh, hfa, hx₄, hn, hx⟩ := callProc_group hc hg hfp hl ha (hst.exn.trans hs)
    hcall hkeep htmp
    (fun pt hpt => by obtain ⟨_, v, -, hv, -⟩ := hσt pt hpt; simp [hv])
    (fun pt hpt r hr => by
      obtain ⟨τ, v, htτ, hv, hvτ⟩ := hσt pt hpt
      rw [hst₃.agree _ (hl _ (List.mem_of_getElem? (hf pt hpt).2.2.1))] at hr
      obtain ⟨m, htm, hrm⟩ := hres₁ pt hpt r hr
      rw [htτ] at htm; cases htm
      rw [hst.factory]
      exact ⟨v, .forAll [] τ, hv, hvτ, hrm⟩)
  refine ⟨σp, s₃, s₄, evs', by rw [hpre]; exact hrun, hcp, hrel, hst₃, hh, hfa.trans hst.factory,
    hx₄, fun ho => ?_, hx, hkeep, fun pt hpt => ?_, hres₁, hnd⟩
  · obtain ⟨h1, h2⟩ := hn ho
    refine ⟨h1, fun pt hpt => ?_⟩
    obtain ⟨r, a, b, c, d⟩ := h2 pt hpt
    exact ⟨r, a, b, hst.factory ▸ c, d⟩
  · obtain ⟨τ, v, h1, h2, h3⟩ := hσt pt hpt
    exact ⟨τ, v, h1, h2, h3⟩

/-- A command that ends normally from a safe state that records no exception ends in a safe
state. -/
theorem evalIRCmd_safe {f : Fac} (hm : HeapApiModel (Cx Γ) f) (cfg : CFG Label IBlock)
    (t : Label) {s s₁ : CState} {c : IRCmd} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Cx Γ) s c s₁ evs) (hn : s₁.exn = s.exn) (hs₀ : s.exn = none)
    (hs : s.Safe (Cx Γ) f) : s₁.Safe (Cx Γ) f :=
  (trace_safe hm (step_one (stepCmd (cfg := cfg) (t := t) (cs := []) (tr := .finish .empty) h hn
    hs₀)) hs hs₀).1

/-- The copies of a group write distinct targets. -/
private theorem GroupOK.targets_nodup {p : Procedure} {lhs : List Core.Expression.Ident} {args : List Expr}
    {pts : List Pt} (hg : GroupOK Γ tt p lhs args pts) (hnd : lhs.Nodup) :
    (pts.map (·.1.2.2.2.1)).Nodup := by
  obtain ⟨hf, hj, -⟩ := hg.facts
  rw [List.Nodup, List.pairwise_map] at hj ⊢
  refine hj.imp_of_mem fun {a b} ha hb hab he => hab ?_
  have h1 := (hf a ha).2.2.1
  have h2 := (hf b hb).2.2.1
  rw [he] at h1
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 hnd).1 (h1.trans h2.symm)

/-- **A call with temporaries that ends normally is simulated by its group.** The output runs the
writes to the temporaries, the group's call and the copies back, to a related state, with
related events. -/
theorem group_normal (hc : SimCtx Γ) (htt : TtOK tt) {cfg : CFG Label IBlock} {t : Label}
    {rest' : List IRCmd} {tr : TransferCmd Label Core.Expression}
    {s s₁ s' : CState} {lhs : List Core.Expression.Ident} {q : ProcName} {args : List Expr}
    {md : MD} {p : Procedure} {pts : List Pt} {evs : Trace Core.Expression}
    {ann : Core.Expression.Ident → Option LMonoTy}
    (hfp : (Cx Γ).findProcedure? q = some p) (hg : GroupOK Γ tt p lhs args pts)
    (hok : COK (.call lhs q args md)) (hs : s.exn = none) (hs₁ : s₁.exn = none)
    (hin : EvalIRCmd (Cx Γ) s (.call lhs q args md) s₁ evs)
    (ih : CmdGoal Γ s (.call lhs q args md) s₁ evs)
    (hty : CmdTyped (Cx Γ) ann (.call lhs q args md))
    (hts : TypedStore s.env.factory ann s.env.store)
    (hwf : WellFormedSemanticEval (P := Core.Expression) s.env.factory)
    (hsv : SafeValues s.env.factory)
    (hm : HeapApiModel (Cx Γ) s.env.factory) (hsf : s.Safe (Cx Γ) s.env.factory)
    (hst : StRel tt s s') :
    ∃ s₅ evs', ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ)))
        (.inBlock cfg t (groupCmds pts lhs q args md ++ rest') tr s') evs'
        (.inBlock cfg t rest' tr s₅) ∧ EvRel evs evs' ∧ StRel tt s₁ s₅ := by
  have hl : ∀ x ∈ lhs, IsTemp x = false := fun x hx => hok.2.1 x hx
  obtain ⟨σp, s₃, s₄, evs', hrun, hcp, hrel, hst₃, hh, hfa, hx₄, hn, -, -, -, hres₁, hnd⟩ :=
    group_call hc htt hfp hg hok hs hin ih hty hts hwf hsv hm hsf hst
  obtain ⟨hn1, hn2⟩ := hn (hst₃.exn.trans hs₁)
  obtain ⟨hf, -, -⟩ := hg.facts
  obtain ⟨hf₁, -⟩ := evalIRCmd_typed (prog := .unordered Γ) hc.typed hin hty
    (hc.globalsAnn ann) rfl hts
  have hsf₁ := evalIRCmd_safe hm cfg t hin (hs₁.trans hs.symm) hs hsf
  have hs' : s'.exn = none := hst.exn.trans hs
  have hs₄ : s₄.exn = none := hx₄.trans (hst₃.exn.trans hs₁)
  have hxt : ∀ pt ∈ pts, IsTemp pt.1.2.2.2.1 = false := fun pt hpt =>
    hl _ (List.mem_of_getElem? (hf pt hpt).2.2.1)
  let L := pts.map fun pt => (pt.1.2.2.2.1, mkFvar pt.2)
  have hLm : L.map Prod.fst = pts.map (·.1.2.2.2.1) := by simp [L, List.map_map]
  have hpost : groupPost pts md = L.map fun xe => .cmd (.set xe.1 (.det xe.2) md) := by
    simp [L, groupPost, copyBack, List.map_map]
  have hval : ∀ pt ∈ pts, ∃ r, s₄.env.store (ident pt.2) = some r ∧
      s₁.env.store pt.1.2.2.2.1 = some r ∧
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s₄.env.store pt.1.2.2.2.1 r ∧
      WriteSafe s.env.factory s₄.heap r ∧ r.tc = s.env.factory.model.tcInterp := by
    intro pt hpt
    obtain ⟨r, h4, h3, hsr, h4x⟩ := hn2 pt hpt
    have h1 : s₁.env.store pt.1.2.2.2.1 = some r := (hst₃.agree _ (hxt pt hpt)).symm.trans h3
    obtain ⟨m, -, hrm⟩ := hres₁ pt hpt r h1
    refine ⟨r, h4, h1, storedTy_at hsr h4x, ?_, hrm.1⟩
    rw [hh, hst₃.heap]
    exact hsf₁.2.1 _ r h1
  obtain ⟨σ'', hrun₂, hk₂, hw₂⟩ := sets_run (Γ₀ := Cx' Γ) hwf.var md L s₄ hfa
    (by rw [hLm]; exact hg.targets_nodup hnd)
    (fun xe hxe y hy hm' => by
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hxe
      rw [hLm] at hm'
      obtain ⟨pt', hpt', rfl⟩ := List.mem_map.1 hm'
      rw [eraseExpr_mkFvar, getFvars_mkFvar, List.mem_singleton] at hy
      have h1 := hxt pt' hpt'
      rw [hy, (hf pt hpt).2.2.2.2.1] at h1; cases h1)
    (fun xe hxe => by
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hxe
      obtain ⟨r, h4, -, hsr, hsafe, htc⟩ := hval pt hpt
      exact ⟨r, by rw [eraseExpr_mkFvar]; exact eval_mkFvar h4 htc, hsr, hsafe⟩)
  have hmemL : ∀ y, y ∈ L.map Prod.fst → ∃ pt ∈ pts, y = pt.1.2.2.2.1 := fun y hy => by
    rw [hLm] at hy
    obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hy
    exact ⟨pt, hpt, rfl⟩
  have hσx : ∀ pt ∈ pts, σ'' pt.1.2.2.2.1 = s₁.env.store pt.1.2.2.2.1 := by
    intro pt hpt
    obtain ⟨r, h4, h1, -, -, htc⟩ := hval pt hpt
    rw [hw₂ _ (List.mem_map.2 ⟨pt, hpt, rfl⟩), eraseExpr_mkFvar, eval_mkFvar h4 htc, h1]
  have hσo : ∀ y, (∀ pt ∈ pts, y ≠ pt.1.2.2.2.1) → σ'' y = s₄.env.store y := fun y hy =>
    hk₂ y fun hm' => by obtain ⟨pt, hpt, rfl⟩ := hmemL y hm'; exact hy pt hpt rfl
  refine ⟨{ s₄ with env := { s₄.env with store := σ'' } }, [] ++ (evs' ++ []), ?_,
    by simpa using hrel, ⟨hfa.trans hf₁.symm, hh.trans hst₃.heap, fun y hy => ?_, hst₃.free,
      fun y m hm' => ?_, hx₄.trans hst₃.exn⟩⟩
  · have hcmds : groupCmds pts lhs q args md ++ rest' =
        groupPre pts md ++ (.call (groupLhs lhs pts) q (groupArgs args pts) md ::
          (groupPost pts md ++ rest')) := by
      simp [groupCmds]
    rw [hcmds]
    refine .trans _ (hrun.steps hs' cfg t _ tr) (.step _ _ _ _ _
      (stepCmd (EvalIRCmd.call hcp) (hs₄.trans hs'.symm) hs') ?_)
    rw [hpost]
    simpa using hrun₂.steps hs₄ cfg t rest' tr
  · show σ'' y = s₁.env.store y
    by_cases hyx : ∃ pt ∈ pts, y = pt.1.2.2.2.1
    · obtain ⟨pt, hpt, rfl⟩ := hyx
      exact hσx pt hpt
    · have hyx' : ∀ pt ∈ pts, y ≠ pt.1.2.2.2.1 := fun pt hpt he => hyx ⟨pt, hpt, he⟩
      have hyt : ∀ pt ∈ pts, y ≠ ident pt.2 ∧ y ≠ pt.1.2.2.2.1 := fun pt hpt =>
        ⟨fun he => (by rw [he, (hf pt hpt).2.2.2.2.1] at hy; cases hy), hyx' pt hpt⟩
      rw [hσo y hyx', hn1 y hyt, hst₃.agree y hy]
  · show ∃ v, σ'' y = some v ∧ IsOfTy s₁.env.factory v m
    have hyt := htt y m hm'
    have hyx : ∀ pt ∈ pts, y ≠ pt.1.2.2.2.1 := fun pt hpt he => by
      rw [he, hxt pt hpt] at hyt; cases hyt
    rw [hσo y hyx]
    by_cases hyp : ∃ pt ∈ pts, y = ident pt.2
    · obtain ⟨pt, hpt, rfl⟩ := hyp
      obtain ⟨r, h4, h1, -⟩ := hval pt hpt
      obtain ⟨m', hm'', hrm⟩ := hres₁ pt hpt r h1
      rw [hm''] at hm'; cases hm'
      exact ⟨r, h4, hf₁ ▸ hrm⟩
    · rw [hn1 y fun pt hpt => ⟨fun he => hyp ⟨pt, hpt, he⟩, hyx pt hpt⟩]
      exact hst₃.temps y m hm'

/-- **A call with temporaries that ends with an exception is simulated by its group.** The output
runs the writes to the temporaries, and the group's call ends with the same exception, related
events and a related state. -/
theorem group_exn (hc : SimCtx Γ) (htt : TtOK tt) {cfg : CFG Label IBlock} {t : Label}
    {rest' : List IRCmd} {tr : TransferCmd Label Core.Expression}
    {s s₁ s' : CState} {lhs : List Core.Expression.Ident} {q : ProcName} {args : List Expr}
    {md : MD} {p : Procedure} {pts : List Pt} {evs : Trace Core.Expression} {v : SemValue}
    {ann : Core.Expression.Ident → Option LMonoTy}
    (hfp : (Cx Γ).findProcedure? q = some p) (hg : GroupOK Γ tt p lhs args pts)
    (hok : COK (.call lhs q args md)) (hs : s.exn = none) (hx : s₁.exn = some v)
    (hin : EvalIRCmd (Cx Γ) s (.call lhs q args md) s₁ evs)
    (ih : CmdGoal Γ s (.call lhs q args md) s₁ evs)
    (hty : CmdTyped (Cx Γ) ann (.call lhs q args md))
    (hts : TypedStore s.env.factory ann s.env.store)
    (hwf : WellFormedSemanticEval (P := Core.Expression) s.env.factory)
    (hsv : SafeValues s.env.factory)
    (hm : HeapApiModel (Cx Γ) s.env.factory) (hsf : s.Safe (Cx Γ) s.env.factory)
    (hst : StRel tt s s') :
    ∃ sp s₄ evs', ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ)))
        (.inBlock cfg t (groupCmds pts lhs q args md ++ rest') tr s') []
        (.inBlock cfg t (.call (groupLhs lhs pts) q (groupArgs args pts) md ::
          (groupPost pts md ++ rest')) tr sp) ∧
      EvalIRCmd (Cx' Γ) sp (.call (groupLhs lhs pts) q (groupArgs args pts) md) s₄ evs' ∧
      EvRel evs evs' ∧ StRel tt s₁ s₄ ∧ sp.env.factory = s.env.factory := by
  obtain ⟨σp, s₃, s₄, evs', hrun, hcp, hrel, hst₃, hh, hfa, hx₄, -, hx₃, hkeep, hσt, -, -⟩ :=
    group_call hc htt hfp hg hok hs hin ih hty hts hwf hsv hm hsf hst
  obtain ⟨hf, -, -⟩ := hg.facts
  have hs₁ : s₁.env.store = s.env.store := by
    cases hin with
    | call hcp₀ =>
      cases hcp₀ with
      | normal => exact nomatch hs.symm.trans hx
      | raised _ _ _ _ _ _ _ hgb => exact hc.globalsBack_eq hgb
      | abstract => exact nomatch hs.symm.trans hx
  have hcmds : groupCmds pts lhs q args md ++ rest' =
      groupPre pts md ++ (.call (groupLhs lhs pts) q (groupArgs args pts) md ::
        (groupPost pts md ++ rest')) := by
    simp [groupCmds]
  obtain ⟨hf₁, -⟩ := evalIRCmd_typed (prog := .unordered Γ) hc.typed hin hty
    (hc.globalsAnn ann) rfl hts
  have hσ₄ : s₄.env.store = σp := hx₃ v (hst₃.exn.trans hx)
  refine ⟨_, s₄, evs', by rw [hcmds]; exact hrun.steps (hst.exn.trans hs) cfg t _ tr, .call hcp,
    hrel, ⟨hfa.trans hf₁.symm, hh.trans hst₃.heap, fun y hy => ?_, hst₃.free, fun y m hm' => ?_,
      hx₄.trans hst₃.exn⟩, hst.factory⟩
  · have hyt : ∀ pt ∈ pts, y ≠ ident pt.2 := fun pt hpt he => by
      rw [he, (hf pt hpt).2.2.2.2.1] at hy; cases hy
    rw [hσ₄, hkeep y hyt, hst.agree y hy, hs₁]
  · show ∃ v', s₄.env.store y = some v' ∧ IsOfTy s₁.env.factory v' m
    rw [hσ₄, hf₁]
    by_cases hyp : ∃ pt ∈ pts, y = ident pt.2
    · obtain ⟨pt, hpt, rfl⟩ := hyp
      obtain ⟨m', v', hm'', hv', hvm⟩ := hσt pt hpt
      rw [hm''] at hm'; cases hm'
      exact ⟨v', hv', hvm⟩
    · rw [hkeep y fun pt hpt he => hyp ⟨pt, hpt, he⟩]
      exact hst.temps y m hm'

end Group

/-! ## The relations of configurations -/

/-- The remaining commands `rest` of the input's block and `rest'` of the output's: each command
of the input, the same in the output when it names no temporary, or a call with temporaries and
its group. -/
inductive Rest (Γ : UnorderedProgram) (tt : Core.Expression.Ident → Option LMonoTy) :
    List IRCmd → List IRCmd → Prop where
  | nil : Rest Γ tt [] []
  | same {c rest rest'} : COK c → Rest Γ tt rest rest' → Rest Γ tt (c :: rest) (c :: rest')
  | group {lhs q args md p pts rest rest'} : (Cx Γ).findProcedure? q = some p →
      GroupOK Γ tt p lhs args pts → COK (.call lhs q args md) → Rest Γ tt rest rest' →
      Rest Γ tt (.call lhs q args md :: rest) (groupCmds pts lhs q args md ++ rest')

/-- The output's frame `fr'` runs the lowering of the body of the input's frame `fr`, with the
temporaries typed by `tt`: the same `throws` clause, no constrained variables and no checks of a
normal return, the lowered block, with related commands, at each target of a transfer of the
input's body; the variables of the input's body are no temporaries, neither body has handlers, and
`tt` types only temporaries. -/
structure FrRel (Γ : UnorderedProgram) (tt : Core.Expression.Ident → Option LMonoTy) (fr fr' : Fr) :
    Prop where
  throws : fr'.throws = fr.throws
  vars : fr.vars = []
  vars' : fr'.vars = []
  exits : fr.exits = []
  exits' : fr'.exits = []
  later : ∀ t blk, (∃ lb ∈ fr.body.cfg.blocks, t ∈ lb.2.transfer.targets) →
    fr.body.cfg.blocks.lookup t = some blk → ∃ blk', fr'.body.cfg.blocks.lookup t = some blk' ∧
      blk'.transfer = blk.transfer ∧
      Rest Γ tt (fr.blockCmds (Cx Γ) blk) (fr'.blockCmds (Cx' Γ) blk')
  names : ∀ x ∈ fr.body.used ++ fr.body.declared, IsTemp x = false
  handlers : fr.body.handlers = []
  handlers' : fr'.body.handlers = []
  tt : TtOK tt

/-- The output's configuration simulates the input's, in the CFGs of the frames `fr` and `fr'`
with the temporaries typed by `tt`. Before a block, the output reaches, without events, related
commands of the block the input fetches, in a related state, at a label of the output's body. In a
block, the output runs related remaining commands with the transfer of a block of the input's
body, at a label of the output's body. A return and an exception are related by their states. -/
@[expose] def CfgRel (Γ : UnorderedProgram) (tt : Core.Expression.Ident → Option LMonoTy)
    (fr fr' : Fr) : CConfig → CConfig → Prop
  | .atBlock cfg t s, c' => cfg = fr.cfg (Cx Γ) ∧ ∀ blk, fr.body.cfg.blocks.lookup t = some blk →
      ∃ s' cs', (fr'.body.cfg.blocks.lookup t).isSome ∧
        ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ))) c' []
          (.inBlock (fr'.cfg (Cx' Γ)) t cs' blk.transfer s') ∧
        Rest Γ tt (fr.blockCmds (Cx Γ) blk) cs' ∧ StRel tt s s'
  | .inBlock cfg t cs tr s, .inBlock cfg' t' cs' tr' s' => cfg = fr.cfg (Cx Γ) ∧
      cfg' = fr'.cfg (Cx' Γ) ∧ t' = t ∧ tr' = tr ∧ StRel tt s s' ∧
      (fr'.body.cfg.blocks.lookup t).isSome ∧ Rest Γ tt cs cs' ∧
      ∃ lb ∈ fr.body.cfg.blocks, lb.2.transfer = tr
  | .returned s, .returned s' => StRel tt s s'
  | .raised s v, .raised s' v' => v' = v ∧ StRel tt s s'
  | _, _ => False

/-- A run of the input in the CFG of a frame, from a typed and safe configuration that records no
exception, is simulated by a run of the output in the CFG of a related frame from a related
configuration, to a related configuration. -/
@[expose] def CfgGoal (Γ : UnorderedProgram) (c : CConfig) (evs : Trace Core.Expression)
    (c₂ : CConfig) : Prop :=
  ∀ tt fr fr' f ann, FrRel Γ tt fr fr' → WellFormedSemanticEval (P := Core.Expression) f →
    SafeValues f → HeapApiModel (Cx Γ) f → c.NoExn → c.Typed (Cx Γ) f ann → c.Safe (Cx Γ) f →
    ∀ c', CfgRel Γ tt fr fr' c c' →
    ∃ c₂' evs', ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ))) c' evs' c₂' ∧
      EvRel evs evs' ∧ CfgRel Γ tt fr fr' c₂ c₂'

/-! ## Steps -/

section Steps

variable {Γ : UnorderedProgram}

/-- The empty run is simulated. -/
theorem CfgGoal.refl (c : CConfig) : CfgGoal Γ c [] c :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ c' h => ⟨c', [], .refl _, .nil, h⟩

/-- A simulated step followed by a simulated run is simulated. -/
theorem CfgGoal.trans (hc : SimCtx Γ) {c c₁ c₂ : CConfig} {e e' : Trace Core.Expression}
    (hs : StepCortex (Cx Γ) (EvalIRCmd (Cx Γ)) c e c₁) (h : CfgGoal Γ c e c₁)
    (h' : CfgGoal Γ c₁ e' c₂) : CfgGoal Γ c (e ++ e') c₂ := by
  intro tt fr fr' f ann hfr hwf hsv hm hn hty hsf c' hrel
  obtain ⟨c₁', e₁, hr₁, ht₁, hc₁⟩ := h tt fr fr' f ann hfr hwf hsv hm hn hty hsf c' hrel
  obtain ⟨c₂', e₂, hr₂, ht₂, hc₂⟩ := h' tt fr fr' f ann hfr hwf hsv hm hs.noExn
    (trace_typed (prog := .unordered Γ) hc.typed (step_one hs) hn hty)
    (trace_safe hm (step_one hs) hsf hn).1 c₁' hc₁
  exact ⟨c₂', e₁ ++ e₂, .trans _ hr₁ hr₂, ht₁.append ht₂, hc₂⟩

/-- A fetch of the input is simulated. -/
theorem fetch_goal {cfg : CFG Label IBlock} {t : Label} {s : CState} {blk : IBlock}
    (hl : List.lookup t cfg.blocks = some blk) :
    CfgGoal Γ (.atBlock cfg t s) [] (.inBlock cfg t blk.cmds blk.transfer s) := by
  rintro tt fr fr' f ann - - - - - - - c' ⟨rfl, hrel⟩
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  obtain ⟨s', cs', hsome, htr, hrest, hst⟩ := hrel b hb
  exact ⟨_, [], htr, .nil, rfl, rfl, rfl, rfl, hst, hsome, hrest,
    ⟨_, CopyAssignedInputs.mem_of_lookup hb, rfl⟩⟩

/-- A command step of the input in a block, to a state that records no exception, is simulated,
when the command is (`CmdGoal`). -/
theorem stepCmd_goal (hc : SimCtx Γ) {cfg : CFG Label IBlock} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : TransferCmd Label Core.Expression} {s r : CState}
    {evs : Trace Core.Expression} (hin : EvalIRCmd (Cx Γ) s c r evs) (hr : r.exn = none)
    (ih : CmdGoal Γ s c r evs) :
    CfgGoal Γ (.inBlock cfg t (c :: cs) tr s) evs (.inBlock cfg t cs tr r) := by
  intro tt fr fr' f ann hfr hwf hsv hm hn hty hsf c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, rfl, rfl, hst, hsome, hrest, htr⟩ := hrel
  obtain ⟨-, hcT, hf, hts⟩ := hty
  subst hf
  cases hrest with
  | same hok hrest' =>
    obtain ⟨s₁', evs', hE, hrel', hst'⟩ :=
      ih tt _ ann hfr.tt hok (hcT _ (.head _)) hts hwf hsv hm hsf hst
    have hs' : _ = none := hst.exn.trans hn
    exact ⟨_, evs', step_one (stepCmd hE (hst'.exn.trans (hr.trans hs'.symm)) hs'), hrel', rfl,
      rfl, rfl, rfl, hst', hsome, hrest', htr⟩
  | group hfp hg hok hrest' =>
    obtain ⟨s₅, evs', htr', hrel', hst'⟩ := group_normal hc hfr.tt hfp hg hok hn hr hin ih
      (hcT _ (.head _)) hts hwf hsv hm hsf hst
    exact ⟨_, evs', htr', hrel', rfl, rfl, rfl, rfl, hst', hsome, hrest', htr⟩

/-- A block at a target of a transfer of the input's body is fetched by the output from a related
state that records no exception. -/
theorem atBlock_rel {tt : Core.Expression.Ident → Option LMonoTy} {fr fr' : Fr}
    (hfr : FrRel Γ tt fr fr') {t : Label}
    (hT : ∃ lb ∈ fr.body.cfg.blocks, t ∈ lb.2.transfer.targets) {s s' : CState}
    (hst : StRel tt s s') (hs : s.exn = none) :
    CfgRel Γ tt fr fr' (.atBlock (fr.cfg (Cx Γ)) t s) (.atBlock (fr'.cfg (Cx' Γ)) t s') := by
  refine ⟨rfl, fun blk hl => ?_⟩
  obtain ⟨blk', hl', htr, hrest⟩ := hfr.later t blk hT hl
  refine ⟨s', _, by rw [hl']; rfl, ?_, hrest, hst⟩
  rw [← htr]
  exact step_one (stepFetch (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ))
    (lookup_frCfg.2 ⟨_, hl', rfl⟩) (hst.exn.trans hs))

/-- The condition of a transfer of a block of a body reads variables of the body. -/
private theorem cond_vars {b : Body} {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : Expr}
    {lt lf : Label} {md : MetaData Core.Expression} (ht : lb.2.transfer = .condGoto c lt lf md) :
    ∀ x ∈ HasFvars.getFvars (P := Core.Expression) c, x ∈ b.used := fun x hx =>
  List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_right _ (by rw [ht]; exact hx)⟩

/-- A jump of the input is simulated. -/
theorem goto_goal {cfg : CFG Label IBlock} {t : Label} {c : Expr} {lt lf l : Label}
    {md : MetaData Core.Expression} {s : CState} {v : Bool}
    (hcond : ceval (Cx Γ) s.env.factory s.env.store c =
      some (cond v (HasBool.ttVal (P := Core.Expression) s.env.factory)
        (HasBool.ffVal (P := Core.Expression) s.env.factory)))
    (hl : l = if v then lt else lf) :
    CfgGoal Γ (.inBlock cfg t [] (.condGoto c lt lf md) s) [] (.atBlock cfg l s) := by
  intro tt fr fr' f ann hfr _ _ _ hn _ _ c' hrel
  cases c' with
  | inBlock cfg₁ t₁ cs₁ tr₁ s' =>
    obtain ⟨rfl, rfl, rfl, rfl, hst, -, hrest, lb, hlb, htr⟩ := hrel
    cases hrest
    have hcv : ceval (Cx' Γ) s'.env.factory s'.env.store c =
        ceval (Cx Γ) s.env.factory s.env.store c := by
      rw [SimCtx.ceval_eq, hst.factory, ceval, ceval]
      exact eval_agree hst.agree fun x hx =>
        hfr.names x (List.mem_append_left _ (cond_vars hlb htr x hx))
    have hT : ∃ lb ∈ fr.body.cfg.blocks, l ∈ lb.2.transfer.targets := by
      refine ⟨lb, hlb, ?_⟩
      rw [htr]
      simp only [TransferCmd.targets]
      subst hl
      cases v <;> split <;> simp_all
    refine ⟨_, [], step_one ?_, .nil, atBlock_rel hfr hT hst hn⟩
    subst hl
    exact stepGoto (b := v) (hcv.trans (by rw [hcond, hst.factory]; cases v <;> rfl))
      (hst.exn.trans hn)
  | _ => simp only [CfgRel] at hrel

/-- A nondeterministic jump of the input is simulated. -/
theorem nondet_goal {cfg : CFG Label IBlock} {t lt lf l : Label} {md : MetaData Core.Expression}
    {s : CState} (v : Bool) (hl : l = if v then lt else lf) :
    CfgGoal Γ (.inBlock cfg t [] (.nondetGoto lt lf md) s) [] (.atBlock cfg l s) := by
  intro tt fr fr' f ann hfr _ _ _ hn _ _ c' hrel
  cases c' with
  | inBlock cfg₁ t₁ cs₁ tr₁ s' =>
    obtain ⟨rfl, rfl, rfl, rfl, hst, -, hrest, lb, hlb, htr⟩ := hrel
    cases hrest
    have hT : ∃ lb ∈ fr.body.cfg.blocks, l ∈ lb.2.transfer.targets := by
      refine ⟨lb, hlb, ?_⟩
      rw [htr]
      subst hl
      cases v <;> simp
    refine ⟨_, [], step_one ?_, .nil, atBlock_rel hfr hT hst hn⟩
    subst hl
    exact stepNondet v (hst.exn.trans hn)
  | _ => simp only [CfgRel] at hrel

/-- A `finish` of the input is simulated. -/
theorem finish_goal {cfg : CFG Label IBlock} {t : Label} {md : MetaData Core.Expression}
    {s : CState} : CfgGoal Γ (.inBlock cfg t [] (.finish md) s) [] (.returned s) := by
  intro tt fr fr' f ann hfr _ _ _ hn _ _ c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, rfl, rfl, hst, -, hrest, -⟩ := hrel
  cases hrest
  exact ⟨_, _, step_one (stepFinish (hst.exn.trans hn)), .nil, hst⟩

/-- No exception of the input is caught: a block of a frame of the input has no handlers. -/
theorem caught_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    {tr : TransferCmd Label Core.Expression} {s : CState} {ty : LMonoTy} {h : Handler}
    {blk : IBlock} {evs : Trace Core.Expression} {c₂ : CConfig}
    (hl : List.lookup t cfg.blocks = some blk) (hh : blk.handlerFor? (Cx Γ) ty = some h) :
    CfgGoal Γ (.inBlock cfg t (c :: cs) tr s) evs c₂ := by
  intro tt fr fr' f ann hfr _ _ _ _ _ _ c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, -⟩ := hrel
  obtain ⟨b, -, rfl⟩ := lookup_frCfg.1 hl
  simp [IBlock.handlerFor?, hfr.handlers] at hh

/-- A command of the input that ends with an exception, in a block of a frame of the input, in a
related configuration, is simulated: the output reaches, without events, a command with the same
summary and metadata that ends with the same exception, with related events, in a related state,
in a block of the lowered frame without handlers and with the input's `throws` clause. -/
private theorem raise_sim (hc : SimCtx Γ) {tt : Core.Expression.Ident → Option LMonoTy}
    {fr fr' : Fr} (hfr : FrRel Γ tt fr fr') {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f) (hsv : SafeValues f)
    (hm : HeapApiModel (Cx Γ) f) {t : Label} {c : IRCmd} {cs : List IRCmd}
    {tr : TransferCmd Label Core.Expression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} (hn : s.exn = none) (hx : s₁.exn = some v)
    (hdt : semDynTy (Cx Γ) s.env.factory v = some ty) (hin : EvalIRCmd (Cx Γ) s c s₁ evs)
    (ih : CmdGoal Γ s c s₁ evs)
    (hty : CConfig.Typed (Cx Γ) f ann (.inBlock (fr.cfg (Cx Γ)) t (c :: cs) tr s))
    (hsf : s.Safe (Cx Γ) f) {c' : CConfig}
    (hrel : CfgRel Γ tt fr fr' (.inBlock (fr.cfg (Cx Γ)) t (c :: cs) tr s) c') :
    ∃ cp cs' tr' sp s₁' evs' blk',
      ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ))) c' []
        (.inBlock (fr'.cfg (Cx' Γ)) t (cp :: cs') tr' sp) ∧
      EvalIRCmd (Cx' Γ) sp cp s₁' evs' ∧ s₁'.exn = some v ∧
      semDynTy (Cx' Γ) sp.env.factory v = some ty ∧
      List.lookup t (fr'.cfg (Cx' Γ)).blocks = some blk' ∧
      blk'.handlerFor? (Cx' Γ) ty = none ∧ blk'.throws = fr.throws ∧
      raiseSummary (Cx' Γ) cp = raiseSummary (Cx Γ) c ∧ Sem.IRCmd.md cp = Sem.IRCmd.md c ∧
      EvRel evs evs' ∧ StRel tt s₁ s₁' := by
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨-, rfl, rfl, rfl, hst, hsome, hrest, -⟩ := hrel
  obtain ⟨-, hcT, hf, hts⟩ := hty
  subst hf
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hsome
  cases hrest with
  | same hok _ =>
    obtain ⟨s₁', evs', hE, hrel', hst'⟩ :=
      ih tt _ ann hfr.tt hok (hcT _ (.head _)) hts hwf hsv hm hsf hst
    rw [← hst.factory, ← SimCtx.semDynTy_eq] at hdt
    exact ⟨_, _, _, _, s₁', evs', _, .refl _, hE, hst'.exn.trans hx, hdt,
      lookup_frCfg.2 ⟨b', hb', rfl⟩, by simp [IBlock.handlerFor?, hfr.handlers'], hfr.throws,
      by rw [SimCtx.raiseSummary_eq], rfl, hrel', hst'⟩
  | group hfp hg hok _ =>
    obtain ⟨sp, s₄, evs', htr', hE, hrel', hst', hspf⟩ := group_exn hc hfr.tt hfp hg hok hn hx
      hin ih (hcT _ (.head _)) hts hwf hsv hm hsf hst
    rw [← hspf, ← SimCtx.semDynTy_eq] at hdt
    exact ⟨_, _, _, sp, s₄, evs', _, htr', hE, hst'.exn.trans hx, hdt,
      lookup_frCfg.2 ⟨b', hb', rfl⟩, by simp [IBlock.handlerFor?, hfr.handlers'], hfr.throws,
      by rw [SimCtx.raiseSummary_eq]; rfl, rfl, hrel', hst'⟩

/-- An exception of the input that escapes a procedure with `throws` is simulated, when its
command is (`CmdGoal`). -/
theorem throws_goal (hc : SimCtx Γ) {cfg : CFG Label IBlock} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : TransferCmd Label Core.Expression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {th : TypeName} {blk : IBlock}
    (hin : EvalIRCmd (Cx Γ) s c s₁ evs) (hx : s₁.exn = some v)
    (hdt : semDynTy (Cx Γ) s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk) (hth : blk.throws = some th)
    (ih : CmdGoal Γ s c s₁ evs) :
    CfgGoal Γ (.inBlock cfg t (c :: cs) tr s) evs (.raised s₁ v) := by
  intro tt fr fr' f ann hfr hwf hsv hm hn hty hsf c' hrel
  obtain ⟨rfl, -⟩ : cfg = fr.cfg (Cx Γ) ∧ True := by
    cases c' <;> simp only [CfgRel] at hrel
    exact ⟨hrel.1, trivial⟩
  obtain ⟨b, -, rfl⟩ := lookup_frCfg.1 hl
  obtain ⟨_, _, _, _, _, evs', _, htr, hE, hx', hdt', hl', hh', hth', -, -, hrel', hst'⟩ :=
    raise_sim hc hfr hwf hsv hm hn hx hdt hin ih hty hsf hrel
  exact ⟨_, [] ++ evs', .trans _ htr (step_one (StepCortex.cmd_uncaught_throws hE hx' hdt' hl'
    hh' (hth'.trans hth))), hrel', rfl, hst'⟩

/-- The events of an exception that escapes are related in related states, for commands with the
same summary and metadata. -/
private theorem uncaught_rel {tt : Core.Expression.Ident → Option LMonoTy} {s s' : CState}
    (hst : StRel tt s s') {c c' : IRCmd} (hr : raiseSummary (Cx' Γ) c' = raiseSummary (Cx Γ) c)
    (hmd : Sem.IRCmd.md c' = Sem.IRCmd.md c) :
    EvRel (uncaughtEvents (Cx Γ) s.env.factory s.env.store c)
      (uncaughtEvents (Cx' Γ) s'.env.factory s'.env.store c') := by
  unfold EvRel uncaughtEvents
  rw [hr, hmd, hst.factory]
  refine .cons ⟨rfl, rfl, trivial, rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, trivial, rfl, rfl, ?_⟩ .nil) <;>
    exact LExpr.denoteEval_congr _ fun _ _ hx => by simp [LExpr.freeVars, Cortex.ff] at hx

/-- An exception of the input that escapes a procedure without `throws` is simulated, when its
command is (`CmdGoal`). -/
theorem nothrows_goal (hc : SimCtx Γ) {cfg : CFG Label IBlock} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : TransferCmd Label Core.Expression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {blk : IBlock}
    (hin : EvalIRCmd (Cx Γ) s c s₁ evs) (hx : s₁.exn = some v)
    (hdt : semDynTy (Cx Γ) s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk) (hth : blk.throws = none)
    (ih : CmdGoal Γ s c s₁ evs) :
    CfgGoal Γ (.inBlock cfg t (c :: cs) tr s)
      (evs ++ uncaughtEvents (Cx Γ) s₁.env.factory s₁.env.store c)
      (.returned { s₁ with exn := none }) := by
  intro tt fr fr' f ann hfr hwf hsv hm hn hty hsf c' hrel
  obtain ⟨rfl, -⟩ : cfg = fr.cfg (Cx Γ) ∧ True := by
    cases c' <;> simp only [CfgRel] at hrel
    exact ⟨hrel.1, trivial⟩
  obtain ⟨b, -, rfl⟩ := lookup_frCfg.1 hl
  obtain ⟨_, _, _, _, _, _, _, htr, hE, hx', hdt', hl', hh', hth', hrs, hmd, hrel', hst'⟩ :=
    raise_sim hc hfr hwf hsv hm hn hx hdt hin ih hty hsf hrel
  exact ⟨_, [] ++ _, .trans _ htr (step_one (StepCortex.cmd_uncaught_nothrows hE hx' hdt' hl'
    hh' (hth'.trans hth))), hrel'.append (uncaught_rel hst' hrs hmd), hst'.withExn none⟩

/-- A call of the unwrap of a nullable reference whose precondition fails on its argument is
simulated: the output reaches the same call, which fails the same precondition on the same
argument and writes the same value to the same target. -/
theorem unwrap_goal (hc : SimCtx Γ) {cfg : CFG Label IBlock} {t : Label}
    {lhs : List Core.Expression.Ident} {args : List Expr}
    {md : MD} {cs : List IRCmd} {tr : TransferCmd Label Core.Expression} {s : CState}
    {p : Procedure} {a : Expr} {n : SemValue} {x : Core.Expression.Ident} {ty : LTy}
    {pre : Precondition} {y : Core.Expression.Ident} {w : SemValue} {σ₁ : Store}
    (hfp : (Cx Γ).findProcedure? nullableValueName = some p) (hpi : p.inputs = [(x, ty)])
    (hargs : args = [a]) (ha : ceval (Cx Γ) s.env.factory s.env.store a = some n)
    (hpre : pre ∈ p.requires) (hfail : UnwrapFails (Cx Γ) s.env.factory x n pre)
    (hl : lhs = [y])
    (hsv : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store y w)
    (hsafe : SafeRef s.env.factory s.heap w ∨ IsOfTy s.env.factory w compositeTy)
    (hu : UpdateState Core.Expression s.env.store y w σ₁) :
    CfgGoal Γ (.inBlock cfg t (.call lhs nullableValueName args md :: cs) tr s)
      [unwrapEvent (Cx Γ) s.env.factory x n pre md]
      (.inBlock cfg t cs tr ⟨{ s.env with store := σ₁ }, s.heap, none⟩) := by
  intro tt fr fr' f ann hfr _ _ _ _ _ _ c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  rename_i s'
  obtain ⟨rfl, rfl, rfl, rfl, hst, hsome, hrest, hlb⟩ := hrel
  subst hargs hl
  have hfp' : (Cx' Γ).findProcedure? nullableValueName = some (lowerProc Γ p) := by
    rw [SimCtx.findProcedure_eq, hfp]; rfl
  obtain ⟨-, hin, -, hreq, -⟩ := lowerProc_same Γ p
  rw [← hst.factory, ← SimCtx.unwrapFails_eq] at hfail
  have hev : EvRel [unwrapEvent (Cx Γ) s.env.factory x n pre md]
      [unwrapEvent (Cx' Γ) s'.env.factory x n pre md] := by
    rw [SimCtx.unwrapEvent_eq, hst.factory]
    exact EvRel.refl _
  have hsafe' := hsafe
  rw [← hst.factory, ← hst.heap] at hsafe'
  have hrel₁ : ∀ {σ₁'}, StRel tt { s with env := { s.env with store := σ₁ } }
      { s' with env := { s'.env with store := σ₁' } } →
      StRel tt ⟨{ s.env with store := σ₁ }, s.heap, none⟩
        ⟨{ s'.env with store := σ₁' }, s'.heap, none⟩ :=
    fun h => ⟨h.factory, h.heap, h.agree, h.free, h.temps, rfl⟩
  cases hrest with
  | same hok hrest =>
    have ha' := (ceval_rel hst (hok.1 a (.head _))).trans ha
    obtain ⟨σ₁', hsv', hu', hrel'⟩ := write_sim hfr.tt hst (hok.2.1 y (.head _)) hsv hu
    exact ⟨_, _, step_one (StepCortex.unwrapNull hfp' (hin.trans hpi) rfl ha' (hreq ▸ hpre)
      hfail rfl hsv' hsafe' hu'), hev, rfl, rfl, rfl, rfl, hrel₁ hrel', hsome, hrest, hlb⟩
  | group hfp₂ hg hok hrest =>
    rw [hfp] at hfp₂
    cases hfp₂
    obtain ⟨temps, rfl, -⟩ := hg
    have hnil : tempPositions p [y] [a] = [] := by simp [tempPositions, hc.unwrap p hfp]
    have ha' := (ceval_rel hst (hok.1 a (.head _))).trans ha
    obtain ⟨σ₁', hsv', hu', hrel'⟩ := write_sim hfr.tt hst (hok.2.1 y (.head _)) hsv hu
    rw [hnil]
    exact ⟨_, _, step_one (StepCortex.unwrapNull hfp' (hin.trans hpi) rfl ha' (hreq ▸ hpre)
      hfail rfl hsv' hsafe' hu'), hev, rfl, rfl, rfl, rfl, hrel₁ hrel', hsome, hrest, hlb⟩

end Steps

/-! ## Lowered blocks -/

section Blocks

variable {Γ : UnorderedProgram}

/-- The typing of the temporaries declared by `D`: the erased type of each one's declaration. -/
@[expose] def declTy (Γ : UnorderedProgram) (D : List IRCmd) (y : Core.Expression.Ident) :
    Option LMonoTy :=
  (D.find? (fun c => declName c == y.name)).bind fun c => match c with
    | .cmd (.init _ ty _ _) => (eraseTy (Cx Γ) ty).toMonoType?
    | _ => none

/-- In a list whose keys are distinct, the element with the key of a member is the member. -/
theorem find?_key {α β : Type _} [BEq β] [LawfulBEq β] (g : α → β) :
    ∀ {l : List α}, (l.map g).Nodup → ∀ {a : α}, a ∈ l → l.find? (fun c => g c == g a) = some a
  | [], _, _, h => nomatch h
  | c :: l, hnd, a, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have hne : (g c == g a) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun he => hnd.1 (he ▸ List.mem_map_of_mem h)
      rw [hne]
      exact find?_key g hnd.2 h

/-- A declaration of `D`, whose names are distinct, gives its name its erased type. -/
theorem declTy_of_mem {D : List IRCmd} (hnd : (D.map declName).Nodup) {x : Core.Expression.Ident}
    {ty : LTy} {e : ExprOrNondet Core.Expression} {md : MD}
    (h : IRCmd.cmd (.init x ty e md) ∈ D) : declTy Γ D x = (eraseTy (Cx Γ) ty).toMonoType? := by
  unfold declTy
  rw [show x.name = declName (.cmd (.init x ty e md)) from rfl, find?_key declName hnd h]
  rfl

/-- The typing of the temporaries declared by lowered blocks types only temporaries. -/
theorem declTy_ok {D : List IRCmd}
    (hD : ∀ n ∈ D.map declName, tempPfx.isPrefixOf n = true) : TtOK (declTy Γ D) := by
  intro y m hm
  unfold declTy at hm
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 hm
  have hmem := List.mem_of_find?_eq_some hc
  have hn := List.find?_some hc
  simp only [beq_iff_eq] at hn
  rw [IsTemp, ← hn]
  exact hD _ (List.mem_map_of_mem hmem)

/-- Commands that name no temporary, in front of related commands, are related. -/
theorem Rest.same_append {tt : Core.Expression.Ident → Option LMonoTy} {rest rest' : List IRCmd}
    (h : Rest Γ tt rest rest') : ∀ (L : List IRCmd), (∀ c ∈ L, COK c) →
        Rest Γ tt (L ++ rest) (L ++ rest')
  | [], _ => h
  | c :: L, hL => .same (hL c (.head _)) (Rest.same_append h L fun c' h' => hL c' (.tail _ h'))

/-- A call of a frame without constrained variables runs without checks. -/
theorem SimCtx.checkedCmd_call (hc : SimCtx Γ) (lhs : List Core.Expression.Ident) (q : ProcName)
    (args : List Expr) (md : MD) :
    checkedCmd (Cx Γ) [] (.call lhs q args md) = [.call lhs q args md] := by
  simp only [checkedCmd, hc.callPreChecks_nil, hc.callPostChecks_nil, List.map_nil,
    List.nil_append, List.append_nil]

/-- The group of a lowered call runs, in a frame of the output without constrained variables,
without checks. -/
theorem SimCtx.groupCmds_checked (hc : SimCtx Γ) (pts : List Pt) (lhs : List Core.Expression.Ident)
    (q : ProcName) (args : List Expr) (md : MD) :
    (groupCmds pts lhs q args md).flatMap (checkedCmd (Cx' Γ) []) =
        groupCmds pts lhs q args md := by
  rw [SimCtx.checkedCmd_eq]
  have hset : ∀ (x : Core.Expression.Ident) (e : Expr),
      checkedCmd (Cx Γ) [] (.cmd (.set x (.det e) md)) = [.cmd (.set x (.det e) md)] :=
    fun _ _ => rfl
  simp only [groupCmds, groupPre, groupPost, copyBack, List.flatMap_append, List.flatMap_map,
    hset, List.flatMap_cons, List.flatMap_nil, hc.checkedCmd_call, List.append_nil,
    ← List.map_eq_flatMap]

/-- **A block's commands and their lowering are related.** The commands of a block that name no
temporary, with their checks in a frame without constrained variables, are related to their
lowering, whose declarations are among `D`, with its checks in the output's frame, for the typing of
the temporaries that `D` declares. -/
theorem SimCtx.rest_block (hc : SimCtx Γ) {D : List IRCmd} (hnd : (D.map declName).Nodup) :
    ∀ (u : List String) (cs : List IRCmd), (∀ c ∈ cs, COK c) →
      (∀ c ∈ (lowerCmds Γ u cs).1, c ∈ D) →
      Rest Γ (declTy Γ D) (cs.flatMap (checkedCmd (Cx Γ) []))
        ((lowerCmds Γ u cs).2.1.flatMap (checkedCmd (Cx' Γ) []))
  | u, [], _, _ => .nil
  | u, c :: cs, hok, hD => by
    have hl : lowerCmds Γ u (c :: cs) = ((lowerCmd Γ u c).1 ++
        (lowerCmds Γ (lowerCmd Γ u c).2.2 cs).1, (lowerCmd Γ u c).2.1 ++
        (lowerCmds Γ (lowerCmd Γ u c).2.2 cs).2.1, (lowerCmds Γ (lowerCmd Γ u c).2.2 cs).2.2) := rfl
    rw [hl] at hD ⊢
    have ih := hc.rest_block hnd (lowerCmd Γ u c).2.2 cs (fun c' h' => hok c' (.tail _ h'))
      fun c' h' => hD c' (List.mem_append_right _ h')
    simp only [List.flatMap_cons, List.flatMap_append]
    rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c) with h | ⟨lhs, q, args, md, p, rfl, hp, hne, h⟩
    · rw [h] at ih ⊢
      dsimp only at ih ⊢
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show checkedCmd (Cx' Γ) [] c = checkedCmd (Cx Γ) [] c by rw [SimCtx.checkedCmd_eq]]
      exact ih.same_append _ (hc.checkedCmd_ok (hok c (.head _)))
    · rw [h] at ih hD ⊢
      rw [hc.checkedCmd_call, hc.groupCmds_checked]
      obtain ⟨hlen, hndt, -, hpfx⟩ := freshTemps_spec u (tempPositions p lhs args)
      refine .group hp ⟨_, rfl, hlen, hndt, hpfx, fun pt hpt => ?_⟩ (hok _ (.head _)) ih
      exact declTy_of_mem hnd (hD _ (List.mem_append_left _ (List.mem_map_of_mem hpt)))

/-- The commands of a block of a frame without constrained variables and without checks of a
normal return: the block's commands with their checks. -/
theorem blockCmds_eq {Γ₀ : UnorderedProgram} {fr : Fr} (hv : fr.vars = []) (he : fr.exits = [])
    (blk : LBlock) : fr.blockCmds Γ₀ blk = blk.cmds.flatMap (checkedCmd Γ₀ []) := by
  unfold Fr.blockCmds
  rw [hv, he]
  split <;> simp

/-- The names of a body of a procedure of the input are no temporaries. -/
theorem SimCtx.body_names (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) : ∀ x ∈ b.used ++ b.declared, IsTemp x = false := fun x hx =>
  hc.names _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by
    simp only [HeapExplicit.procVarNames, hb, Option.map_some, Option.getD_some]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_append_left _ hx)))⟩))


/-- A command of a body of a procedure of the input names no temporary. -/
theorem SimCtx.cmd_ok (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd}
    (hcm : c ∈ lb.2.cmds) : COK c := by
  obtain ⟨he, hu, hd⟩ := CopyAssignedInputs.cmd_vars hlb hcm
  have hn := hc.body_names hp hb
  exact ⟨fun e h x hx => hn x (List.mem_append_left _ (he e h x hx)),
    fun x h => hn x (List.mem_append_left _ (hu x h)),
    fun x h => hn x (List.mem_append_right _ (hd x h))⟩

/-- **The frames of a body and of its lowering are related**, for the typing of the temporaries the
lowering declares. -/
theorem SimCtx.frRel_of (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) (u : List String) {fr fr' : Fr} (hfb : fr.body = b)
    (hfb' : fr'.body = lowerBody Γ u b) (hthr : fr'.throws = fr.throws) (hv : fr.vars = [])
    (hv' : fr'.vars = []) (he : fr.exits = []) (he' : fr'.exits = []) :
    FrRel Γ (declTy Γ (lowerBlocks Γ u b.cfg.blocks).1) fr fr' := by
  obtain ⟨hnd, hpfx, -⟩ := lowerBlocks_names Γ u b.cfg.blocks
  subst hfb
  refine ⟨hthr, hv, hv', he, he', fun t blk hT hl => ?_, hc.body_names hp hb,
    hc.handlers p hp _ hb, by rw [hfb', lowerBody_handlers]; exact hc.handlers p hp _ hb,
    declTy_ok fun n hn => (hpfx n hn).2⟩
  obtain ⟨u₀, hl', hd⟩ := lowerBody_lookup (Γ := Γ) (used := u) hT hl
  refine ⟨{ blk with cmds := (lowerCmds Γ u₀ blk.cmds).2.1 }, by rw [hfb']; exact hl', rfl, ?_⟩
  rw [blockCmds_eq hv he]
  erw [blockCmds_eq hv' he']
  exact hc.rest_block hnd u₀ blk.cmds
    (fun c hcm => hc.cmd_ok hp hb (CopyAssignedInputs.mem_of_lookup hl) hcm) hd

/-- A typed command of the input declares each temporary of its group at a ground type. -/
theorem decls_typed {ann : Core.Expression.Ident → Option LMonoTy} {b : Body}
    (hcalls : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdTyped (Cx Γ) ann c) (u : List String) :
    ∀ c ∈ (lowerBlocks Γ u b.cfg.blocks).1, ∃ t ty τ, c = .cmd (.init (ident t) ty .nondet .empty) ∧
      (eraseTy (Cx Γ) ty).toMonoType? = some τ ∧ τ.IsGround := by
  intro c hc
  obtain ⟨lb, hlb, hdecl⟩ := (lowerBlocks_names Γ u b.cfg.blocks).2.2 c hc
  obtain ⟨lhs, q, args, md, p, hm, hp, i, j, a, x, n, ty, t, hps, hn, rfl⟩ := tempDecl_ty hdecl
  obtain ⟨-, ha, -⟩ := mem_tempPositions hps
  obtain ⟨τ, hτ, hg, -⟩ := ((hcalls lb hlb _ hm).2.1 p hp).1 a (n, ty) (mem_zip_of_getElem? ha hn)
  exact ⟨t, ty, τ, rfl, hτ, hg⟩

/-- A type scheme with a monotype is that monotype. -/
private theorem eq_of_toMonoType? {t : LTy} {τ : LMonoTy} (h : t.toMonoType? = some τ) :
    t = .forAll [] τ := by
  rcases t with ⟨_ | _, m⟩
  · simp only [LTy.toMonoType?, Option.some.injEq] at h
    rw [h]
  · simp [LTy.toMonoType?] at h

/-- **The declarations of temporaries run.** Declarations of distinct temporaries at ground types,
none of them bound, run without events and bind each temporary to a safe value of its type; the
other names keep their values. -/
theorem decls_run {f : Fac} (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hsv : SafeValues f) :
    ∀ (D' : List IRCmd) (s : CState), s.env.factory = f → (D'.map declName).Nodup →
      (∀ c ∈ D', ∃ t ty τ, c = .cmd (.init (ident t) ty .nondet .empty) ∧
        (eraseTy (Cx Γ) ty).toMonoType? = some τ ∧ τ.IsGround) →
      (∀ c ∈ D', s.env.store (ident (declName c)) = none) →
      ∃ σ₁, RunsNormally (Cx' Γ) s D' { s with env := { s.env with store := σ₁ } } [] ∧
        (∀ y, (∀ c ∈ D', y ≠ ident (declName c)) → σ₁ y = s.env.store y) ∧
        ∀ t ty, IRCmd.cmd (.init (ident t) ty .nondet .empty) ∈ D' → ∀ τ,
          (eraseTy (Cx Γ) ty).toMonoType? = some τ → ∃ v, σ₁ (ident t) = some v ∧ IsOfTy f v τ
  | [], s, _, _, _, _ => ⟨s.env.store, .nil, fun _ _ => rfl, nofun⟩
  | c :: D', s, hf, hnd, hD, hfr => by
    obtain ⟨t, ty, τ, rfl, hτ, hg⟩ := hD _ (.head _)
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨v, hv, hvs⟩ : ∃ v, IsOfTy f v τ ∧ WriteSafe f s.heap v :=
      (hsv τ hg).imp fun _ h => ⟨h.1, h.2 _⟩
    have hn := hfr _ (.head _)
    have hstep : EvalIRCmd (Cx' Γ) s (.cmd (.init (ident t) ty .nondet .empty))
        { s with env := { s.env with store := s.env.store.update (ident t) v } } [] := by
      refine .baseState (evs := []) (evalCState_iff.2 ⟨_, ?_, rfl⟩) (fun z w hz hzn => ?_) ?_
      · subst hf
        have hte : eraseTy (Cx' Γ) ty = .forAll [] τ := by
          rw [SimCtx.eraseTy_eq]; exact eq_of_toMonoType? hτ
        simp only [eraseCmd, mapBaseCmd, hte]
        exact .eval_init_unconstrained (initState_update v hn) hv hwf.var
      · by_cases hzx : z = ident t
        · subst hzx
          simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
          subst hz
          exact hf ▸ hvs
        · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz
          exact absurd hz hzn
      · rfl
    have hne : ∀ c' ∈ D', ident (declName c') ≠ ident t := fun c' hc' he => by
      have h1 : declName c' = t := congrArg (fun i : Core.Expression.Ident => i.name) he
      refine hnd.1 ?_
      show t ∈ D'.map declName
      rw [← h1]
      exact List.mem_map_of_mem hc'
    obtain ⟨σ₁, hr, hk, ht⟩ := decls_run hwf hsv D'
      { s with env := { s.env with store := s.env.store.update (ident t) v } } hf hnd.2
      (fun c' h' => hD c' (.tail _ h'))
      (fun c' h' => by simp [SemanticStore.update, hne c' h', hfr c' (.tail _ h')])
    refine ⟨σ₁, RunsNormally.cons hstep rfl hr, fun y hy => ?_, fun t' ty' hm τ' hτ' => ?_⟩
    · have hyt : y ≠ ident t := hy _ (.head _)
      rw [hk y fun c' h' => hy c' (.tail _ h')]
      simp [SemanticStore.update, hyt]
    · rcases List.mem_cons.1 hm with he | hm
      · simp only [IRCmd.cmd.injEq, Cmd.init.injEq] at he
        obtain ⟨he1, rfl, -⟩ := he
        have htt : t' = t := congrArg (fun i : Core.Expression.Ident => i.name) he1
        subst htt
        rw [hτ] at hτ'; cases hτ'
        refine ⟨v, ?_, hv⟩
        rw [hk _ fun c' h' he => hne c' h' he.symm]
        simp [SemanticStore.update]
      · exact ht t' ty' hm τ' hτ'

/-- Declarations of temporaries run without checks. -/
private theorem decls_checked {D : List IRCmd}
    (hD : ∀ c ∈ D, ∃ t ty, c = .cmd (.init (ident t) ty .nondet .empty)) :
    D.flatMap (checkedCmd (Cx' Γ) []) = D := by
  induction D with
  | nil => rfl
  | cons c D ih =>
    obtain ⟨t, ty, rfl⟩ := hD c (.head _)
    rw [List.flatMap_cons, ih fun c' h' => hD c' (.tail _ h')]
    rfl

/-- **The output's run of a lowered body reaches the input's entry block.** From the output's
entry, with a state that binds no temporary, the output runs, without events, the declarations of
the temporaries and reaches commands related to those of the input's entry block, in a state
related to the input's entry state, which records no exception. -/
theorem SimCtx.frame_start (hc : SimCtx Γ) {b : Body} {ann : Core.Expression.Ident → Option LMonoTy}
    (hcalls : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdTyped (Cx Γ) ann c)
    (hok : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, COK c) (u : List String) {fr fr' : Fr}
    (hfb : fr.body = b) (hfb' : fr'.body = lowerBody Γ u b) (hv : fr.vars = [])
    (he : fr.exits = []) (hv' : fr'.vars = []) (he' : fr'.exits = []) {s₀ : CState}
    (hwf : WellFormedSemanticEval (P := Core.Expression) s₀.env.factory)
    (hsv : SafeValues s₀.env.factory) (hs₀ : s₀.exn = none)
    (hfree : ∀ y, IsTemp y = true → s₀.env.store y = none) :
    CfgRel Γ (declTy Γ (lowerBlocks Γ u b.cfg.blocks).1) fr fr'
      (.atBlock (fr.cfg (Cx Γ)) b.cfg.entry s₀)
      (.atBlock (fr'.cfg (Cx' Γ)) fr'.body.cfg.entry s₀) := by
  subst hfb
  obtain ⟨hnd, hpfx, -⟩ := lowerBlocks_names Γ u fr.body.cfg.blocks
  have hdt := decls_typed (Γ := Γ) hcalls u
  obtain ⟨σ₁, hrun, hk, ht⟩ := decls_run hwf hsv _ s₀ rfl hnd hdt fun c hc' =>
    hfree _ (hpfx _ (List.mem_map_of_mem hc')).2
  have hst : StRel (declTy Γ (lowerBlocks Γ u fr.body.cfg.blocks).1) s₀
      { s₀ with env := { s₀.env with store := σ₁ } } := by
    refine ⟨rfl, rfl, fun y hy => hk y fun c hc' he => ?_, hfree, fun y m hm => ?_, rfl⟩
    · rw [he] at hy
      have := (hpfx _ (List.mem_map_of_mem hc')).2
      simp only [IsTemp, ident] at hy
      rw [this] at hy; cases hy
    · obtain ⟨c, hcf, hcm⟩ := Option.bind_eq_some_iff.1 hm
      have hmem := List.mem_of_find?_eq_some hcf
      have hn := List.find?_some hcf
      simp only [beq_iff_eq] at hn
      obtain ⟨t, ty, τ, rfl, hτ, -⟩ := hdt c hmem
      simp only at hcm
      rw [hτ] at hcm; cases hcm
      have hy : y = ident t := ident_ext hn.symm
      subst hy
      exact ht t ty hmem m hτ
  have hdc := decls_checked (Γ := Γ) fun c hc' => by
    obtain ⟨t, ty, _, h, -⟩ := hdt c hc'
    exact ⟨t, ty, h⟩
  refine ⟨rfl, fun blk hl => ?_⟩
  obtain ⟨u₀, hd, hA | hB⟩ := lowerBody_entry (Γ := Γ) (used := u) hl
  · refine ⟨_, (lowerCmds Γ u₀ blk.cmds).2.1.flatMap (checkedCmd (Cx' Γ) []),
      by rw [hfb', hA.2]; rfl, ?_, ?_, hst⟩
    · rw [hfb', hA.1]
      have hl₁ : List.lookup fr.body.cfg.entry (fr'.cfg (Cx' Γ)).blocks = some _ :=
        lookup_frCfg.2 ⟨_, by rw [hfb']; exact hA.2, rfl⟩
      have hs := stepFetch (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ)) hl₁ hs₀
      refine .step _ _ _ _ _ hs ?_
      erw [blockCmds_eq hv' he']
      rw [List.flatMap_append, hdc]
      exact hrun.steps hs₀ _ fr.body.cfg.entry _ blk.transfer
    · rw [blockCmds_eq hv he]
      exact hc.rest_block hnd u₀ blk.cmds
        (fun c hcm => hok _ (CopyAssignedInputs.mem_of_lookup hl) c hcm) hd
  · refine ⟨_, (lowerCmds Γ u₀ blk.cmds).2.1.flatMap (checkedCmd (Cx' Γ) []),
      by rw [hfb', hB.2]; rfl, ?_, ?_, hst⟩
    · have hl₀ : List.lookup fr'.body.cfg.entry (fr'.cfg (Cx' Γ)).blocks = some _ :=
        lookup_frCfg.2 ⟨_, by rw [hfb']; exact hB.1, rfl⟩
      have hl₁ : List.lookup fr.body.cfg.entry (fr'.cfg (Cx' Γ)).blocks = some _ :=
        lookup_frCfg.2 ⟨_, by rw [hfb']; exact hB.2, rfl⟩
      have hs := stepFetch (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ)) hl₀ hs₀
      have htt : ceval (Cx' Γ) s₀.env.factory σ₁ HasBool.tt =
          some (HasBool.ttVal (P := Core.Expression) s₀.env.factory) := hwf.val.eval_tt σ₁
      have hs₂ := stepFetch (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ))
        (s := { s₀ with env := { s₀.env with store := σ₁ } }) hl₁ hs₀
      have h1 : ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ)))
          (.inBlock (fr'.cfg (Cx' Γ)) fr'.body.cfg.entry (lowerBlocks Γ u fr.body.cfg.blocks).1
            (.jump fr.body.cfg.entry) s₀) []
          (.inBlock (fr'.cfg (Cx' Γ)) fr'.body.cfg.entry [] (.jump fr.body.cfg.entry)
            { s₀ with env := { s₀.env with store := σ₁ } }) := by
        simpa using hrun.steps hs₀ (fr'.cfg (Cx' Γ)) fr'.body.cfg.entry [] (.jump fr.body.cfg.entry)
      erw [blockCmds_eq hv' he'] at hs₂
      refine .step _ _ _ _ _ hs ?_
      erw [blockCmds_eq hv' he']
      rw [hdc]
      exact .trans _ h1 (.step _ _ _ _ _ (stepGoto (b := true)
        (s := { s₀ with env := { s₀.env with store := σ₁ } }) htt hs₀) (step_one hs₂))
    · rw [blockCmds_eq hv he]
      exact hc.rest_block hnd u₀ blk.cmds
        (fun c hcm => hok _ (CopyAssignedInputs.mem_of_lookup hl) c hcm) hd

end Blocks

/-! ## Bodies -/

section Bodies

variable {Γ : UnorderedProgram}

/-- The lowered procedure has the lowered body. -/
theorem lowerProc_body {p : Procedure} {b : Body} (hb : p.body = some b) :
    (lowerProc Γ p).body = some (lowerBody Γ (usedOf Γ p b) b) := by
  simp [lowerProc, hb]

/-- **A body of the input, simulated in the CFG of its frame (`CfgGoal`), is simulated by its
lowering.** From a typed and safe entry state that records no exception and binds no temporary, the
output runs the lowered body in the CFG of its frame from the same state, through the declarations
of its temporaries, to a configuration related to the input's. -/
theorem SimCtx.body_core (hc : SimCtx Γ) {p : Procedure} {b : Body} {s₀ : CState}
    {evs : Trace Core.Expression} {c₂ : CConfig} (hp : p ∈ Γ.procedures) (hb : p.body = some b)
    (hs₀ : s₀.exn = none) (hwf : WellFormedSemanticEval (P := Core.Expression) s₀.env.factory)
    (hsv : SafeValues s₀.env.factory)
    (hm : HeapApiModel (Cx Γ) s₀.env.factory)
    (hts : TypedStore s₀.env.factory (HeapExplicit.declAnn (Cx Γ) p b) s₀.env.store)
    (hsf : s₀.Safe (Cx Γ) s₀.env.factory) (hfree : ∀ y, IsTemp y = true → s₀.env.store y = none)
    (ih : CfgGoal Γ (.atBlock ((procFrame (Cx Γ) p b).cfg (Cx Γ)) b.cfg.entry s₀) evs c₂) :
    ∃ tt c₂' evs', ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ)))
      (.atBlock ((procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ (usedOf Γ p b) b)).cfg (Cx' Γ))
        (lowerBody Γ (usedOf Γ p b) b).cfg.entry s₀) evs' c₂' ∧ EvRel evs evs' ∧
      CfgRel Γ tt (procFrame (Cx Γ) p b)
        (procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ (usedOf Γ p b) b)) c₂ c₂' := by
  obtain ⟨-, -, -, -, -, hthr, -, -, -⟩ := lowerProc_same Γ p
  obtain ⟨⟨-, he, hv⟩, ⟨-, he', hv'⟩⟩ := hc.checks hp
  have hfty := procFrame_typed (prog := .unordered Γ) hc.typed hp hb
  have hfr := hc.frRel_of hp hb (usedOf Γ p b) (fr := procFrame (Cx Γ) p b)
    (fr' := procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ (usedOf Γ p b) b)) rfl rfl
    hthr hv hv' he he'
  have hstart := hc.frame_start hfty.cmds (fun lb hlb c hcm => hc.cmd_ok hp hb hlb hcm)
    (usedOf Γ p b) (fr := procFrame (Cx Γ) p b)
    (fr' := procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ (usedOf Γ p b) b)) rfl rfl
    hv he hv' he' hwf hsv hs₀ hfree
  obtain ⟨c₂', evs', htr', hrel, hcfg⟩ := ih _ _ _ _ _ hfr hwf hsv hm hs₀
    ⟨frTyped_cfg hfty, rfl, hts⟩ hsf _ hstart
  exact ⟨_, c₂', evs', htr', hrel, hcfg⟩

/-- **A body of the input that returns is simulated** (`BodyGoal`), when its run in the CFG of its
frame is (`CfgGoal`). -/
theorem bodyGoal_returned (hc : SimCtx Γ) {p : Procedure} {b₀ : Body} {s₀ sE : CState}
    {evs : Trace Core.Expression} (hb₀ : p.body = some b₀)
    (ih : CfgGoal Γ (.atBlock ((procFrame (Cx Γ) p b₀).cfg (Cx Γ)) b₀.cfg.entry s₀) evs
      (.returned sE)) :
    BodyGoal Γ p s₀ evs (.returned sE) := by
  intro b hp hb hs₀ hwf hsv hm hts hsf hfree
  rw [hb] at hb₀
  injection hb₀ with hb₀
  subst hb₀
  obtain ⟨tt, c₂', evs', htr', hrel, hcfg⟩ := hc.body_core hp hb hs₀ hwf hsv hm hts hsf hfree ih
  cases c₂' <;> simp only [CfgRel] at hcfg
  exact ⟨_, evs', .returned (lowerProc_body hb) htr', hrel, tt, hcfg⟩

/-- **A body of the input that ends with an exception is simulated** (`BodyGoal`), when its run in
the CFG of its frame is (`CfgGoal`). -/
theorem bodyGoal_raised (hc : SimCtx Γ) {p : Procedure} {b₀ : Body} {s₀ sE : CState}
    {v : SemValue} {evs : Trace Core.Expression} (hb₀ : p.body = some b₀)
    (ih : CfgGoal Γ (.atBlock ((procFrame (Cx Γ) p b₀).cfg (Cx Γ)) b₀.cfg.entry s₀) evs
      (.raised sE v)) :
    BodyGoal Γ p s₀ evs (.raised sE v) := by
  intro b hp hb hs₀ hwf hsv hm hts hsf hfree
  rw [hb] at hb₀
  injection hb₀ with hb₀
  subst hb₀
  obtain ⟨tt, c₂', evs', htr', hrel, hcfg⟩ := hc.body_core hp hb hs₀ hwf hsv hm hts hsf hfree ih
  cases c₂' <;> simp only [CfgRel] at hcfg
  obtain ⟨rfl, hst⟩ := hcfg
  exact ⟨_, evs', .raised (lowerProc_body hb) htr', hrel, rfl, tt, hst⟩

end Bodies

/-! ## The simulation -/

/-- **The runs of a frame of the input are simulated.** Every run of the input in the CFG of a
frame, through blocks, calls and exceptions, is simulated by a run of the output in the CFG of the
lowered frame (`CfgGoal`): by mutual induction over commands, calls, bodies and steps. -/
theorem SimCtx.trace_sim {Γ : UnorderedProgram} (hc : SimCtx Γ) {c c' : CConfig}
    {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex (Cx Γ) (EvalIRCmd (Cx Γ))) c evs c') : CfgGoal Γ c evs c' := by
  refine EvalIRCmd.rec_1
    (motive_1 := fun s c s₁ evs _ => CmdGoal Γ s c s₁ evs)
    (motive_2 := fun s lhs n args md s₁ evs _ => CallGoal Γ s lhs n args md s₁ evs)
    (motive_3 := fun p s₀ evs r _ => BodyGoal Γ p s₀ evs r)
    (motive_4 := fun c evs c' _ => CfgGoal Γ c evs c')
    (motive_5 := fun c evs c' _ => CfgGoal Γ c evs c')
    (motive_6 := fun c evs c' _ => CfgGoal Γ c evs c')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ h
  · exact fun hev hsafe hr => cmdGoal_base hev hsafe hr
  · exact fun hr hev => cmdGoal_check hr hev
  · exact fun hcd hn hw hst hu => cmdGoal_new hc hcd hn hw hst hu
  · exact fun hv hr ha hfd hrd hst hu => cmdGoal_readField hv hr ha hfd hrd hst hu
  · exact fun hv hr ha hw hs hfd hty hwr => cmdGoal_writeField hv hr ha hw hs hfd hty hwr
  · exact fun hm hv htt hst hu => cmdGoal_instanceOf hm hv htt hst hu
  · exact fun hm hat hin hl hn hna hst hu => cmdGoal_newArray hm hat hin hl hn hna hst hu
  · exact fun ha hr hal hi hit hm hat hrd hst hu =>
      cmdGoal_readElem ha hr hal hi hit hm hat hrd hst hu
  · exact fun ha hr hal hi hit hw hs hm hat hwt hwr =>
      cmdGoal_writeElem ha hr hal hi hit hw hs hm hat hwt hwr
  · exact fun ha hr hal hn hst hu => cmdGoal_arrayLength ha hr hal hn hst hu
  · exact fun hv ha hct hst hu => cmdGoal_instanceOfComponent hv ha hct hst hu
  · exact fun hv hs => cmdGoal_throw hv hs
  · exact fun _ ih => cmdGoal_call ih
  · exact fun hv hdt _ ih => cmdGoal_vcall hc hv hdt ih
  · exact fun hfp habs hcf hss hnu _ hnd' hrd hgb hrel hup ih =>
      callGoal_normal hc hfp habs hcf hss hnu hnd' hrd hgb hrel hup ih
  · exact fun hfp habs hcf hss hnu _ hnd' hgb ih =>
      callGoal_raised hc hfp habs hcf hss hnu hnd' hgb ih
  · exact fun hfp habs hcf hss hhav hht hwt hgr hss₁ hcl hnd' hrd hgb hrel hup =>
      callGoal_abstract hc hfp habs hcf hss hhav hht hwt hgr hss₁ hcl hnd' hrd hgb hrel hup
  · exact fun hb _ ih => bodyGoal_returned hc hb ih
  · exact fun hb _ ih => bodyGoal_raised hc hb ih
  · exact fun c => CfgGoal.refl c
  · exact fun _ _ _ _ _ hs _ ih ih' => CfgGoal.trans hc hs ih ih'
  · exact fun _ ih => ih
  · exact fun _ _ _ hl hh _ => caught_goal hl hh
  · exact fun hin hx hdt hl _ hth ih => throws_goal hc hin hx hdt hl hth ih
  · exact fun hin hx hdt hl _ hth ih => nothrows_goal hc hin hx hdt hl hth ih
  · exact fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => unwrap_goal hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact fun hl => fetch_goal hl
  · exact fun hin ih => stepCmd_goal hc hin rfl ih
  · exact fun hcond => goto_goal (v := true) hcond rfl
  · exact fun hcond => goto_goal (v := false) hcond rfl
  · exact nondet_goal true rfl
  · exact nondet_goal false rfl
  · exact finish_goal

end -- public section

end Cortex.InoutArgs
