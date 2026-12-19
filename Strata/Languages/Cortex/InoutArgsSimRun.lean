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
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCallSim
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsSteps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsMain
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsBody
import Strata.Languages.Cortex.TrivialPassesCorrect
import Strata.Languages.Cortex.CopyAssignedInputsProps
import all Strata.Languages.Cortex.CopyAssignedInputsSim

/-! # The runs of a frame of the input of `InoutArgs` simulated, step by step

A call is simulated by its lowering (`group_normal`), and no call ends with an exception
(`call_not_raised`); the other steps are simulated by themselves. Bodies are simulated from their
entry (`frame_start`), and runs of frames by mutual induction over commands, calls, bodies and
steps (`trace_sim`).

## Key definitions

- `Rest`, `FrRel`, `CfgRel`, `CfgGoal`.

## Key theorems

- `group_normal`, `call_not_raised`, `frame_start`, `trace_sim`.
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

/-- The store of a call frame binds the variables of the erasure of each argument. -/
theorem callFrame_arg_defined {Γ₀ : UnorderedProgram} {f : Fac} {σ σ₀ : Store} {p : Procedure}
    {args : List Expr} {lhs : List Core.Expression.Ident} (h : CallFrame Γ₀ f σ p args lhs σ₀)
    {a : Expr} (ha : a ∈ args) :
    SemanticStore.varsDefined (· ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ₀ a)) σ := by
  obtain ⟨_, _, _, _, _, _, _, hev, _, _, _⟩ := h
  rw [evalExpressions_iff] at hev
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨-, -, hd, -⟩ := hev.getElem?_some (by rw [List.getElem?_map, hi]; rfl)
  exact hd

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

/-! ## Lowered calls -/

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
    | abstract hfp₂ _ hcf hss _ _ _ _ hnd =>
      rw [hfp] at hfp₂; cases hfp₂; exact ⟨_, hcf, hss, hnd⟩

/-- The targets of a call of the output that returns are bound before it. -/
private theorem callProc_bound {s s₃ : CState} {lhs : List Core.Expression.Ident} {q : ProcName}
    {args : List Expr} {md : MD} {evs : Trace Core.Expression} (hc : SimCtx Γ)
    (h : CallProc (Cx' Γ) s lhs q args md s₃ evs) (hx : s₃.exn = none) :
    ∀ x ∈ lhs, (s.env.store x).isSome := by
  cases h with
  | normal _ _ _ _ _ _ _ _ hgb _ hup =>
    obtain rfl := globalsBack_nil (hc.callGlobals_nil' _) hgb
    exact updateStates_bound hup
  | raised => simp at hx
  | abstract _ _ _ _ _ _ _ _ _ _ hgb _ hup =>
    obtain rfl := globalsBack_nil (hc.callGlobals_nil' _) hgb
    exact updateStates_bound hup

/-- A call frame passes as many arguments as the callee has inputs. -/
theorem callFrame_length {Γ₀ : UnorderedProgram} {f : Fac} {σ σ₀ : Store} {p : Procedure}
    {args : List Expr} {lhs : List Core.Expression.Ident} (h : CallFrame Γ₀ f σ p args lhs σ₀) :
    args.length = p.inputs.length := by
  obtain ⟨_, ins, _, _, _, -, -, hev, hii, -, -⟩ := h
  rw [evalExpressions_iff] at hev
  have h1 := hev.length_eq
  have h2 := HeapExplicit.initStates_length hii
  simp only [List.length_map] at h1 h2
  omega

/-- The variables the erasure of a temporary reads: the temporary. -/
private theorem hfvs_mkFvar (t : String) (rd : ReadsOf) :
    LocExpr.hfvs (mkFvar t) .current rd = [ident t] := (rfl)

/-- What a program without state-reading functions reads at a read key is what `binderReads`
reads there. -/
private theorem sfReads_sub_binderReads {Γ₀ : UnorderedProgram} (hS : Γ₀.stateFunctions = []) :
    ∀ n, ∀ y ∈ Γ₀.sfReads n, y ∈ binderReads n
  | .op _, y, h => by simp [UnorderedProgram.sfReads_op_eq_nil hS] at h
  | .binder _, y, h => by
    rw [UnorderedProgram.sfReads_binder_mem h]; exact List.mem_singleton_self _

/-- **A call of the input that ends normally is simulated by its lowering.** The output runs the
reads of arguments into their temporaries and the writes of the arguments to the targets, without
events, then the lowered call, to the state the call reaches from a related state (`CmdGoal`),
with the temporaries' values of the reads, with related events. -/
theorem group_normal (hc : SimCtx Γ) {cfg : CFG Label IBlock} {t : Label}
    {rest' : List IRCmd} {tr : TransferCmd Label CortexExpression}
    {s s₁ s' : CState} {lhs : List Core.Expression.Ident} {q : ProcName} {args : List Expr}
    {md : MD} {p : Procedure} {sts : List St} {pts : List Pt} {evs : Trace Core.Expression}
    {ann : Core.Expression.Ident → Option LMonoTy}
    (hfp : (Cx Γ).findProcedure? q = some p) (hg : GroupOK p lhs args sts pts)
    (htts : ∀ st ∈ sts, tt (ident st.2) = (eraseTy (Cx Γ) st.1.2.2).toMonoType?) (htt : TtOK tt)
    (hok : COK (.call lhs q args md)) (hpa : ∀ e ∈ args, e.timePure = true)
    (hs : s.exn = none) (hs₁ : s₁.exn = none)
    (hin : EvalIRCmd (Cx Γ) s (.call lhs q args md) s₁ evs)
    (ih : CmdGoal Γ s (.call lhs q args md) s₁ evs)
    (hty : CmdTyped (Cx Γ) ann (.call lhs q args md))
    (hts : TypedStore s.env.factory ann s.env.store)
    (hwf : WellFormedSemanticEval (P := Core.Expression) s.env.factory)
    (hsv : SafeValues s.env.factory)
    (hm : HeapApiModel (Cx Γ) s.env.factory) (hsf : s.Safe (Cx Γ) s.env.factory)
    (hst : StRel tt s s') :
    ∃ s₅ evs', ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ)))
        (.inBlock cfg t (groupCmds sts pts lhs q args md ++ rest') tr s') evs'
        (.inBlock cfg t rest' tr s₅) ∧ EvRel evs evs' ∧ StRel tt s₁ s₅ := by
  have hl : ∀ x ∈ lhs, IsTemp x = false := fun x hx => hok.2.1 x hx
  have ha : ∀ e ∈ args, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false :=
    fun e he => hok.1 e he
  obtain ⟨s₃, evs', hE, hrel, hst₃⟩ := ih tt s' ann htt hok hty hts hwf hsv hm hsf hst
  have hcall : CallProc (Cx' Γ) s' lhs q args md s₃ evs' := by cases hE; assumption
  have hf₃ : s₃.env.factory = s'.env.factory := by cases hcall <;> rfl
  have hs' : s'.exn = none := hst.exn.trans hs
  have hs₃ : s₃.exn = none := hst₃.exn.trans hs₁
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨htyi, htyo⟩ := hty.2.1 p hfp
  obtain ⟨σ₀, hcf₀, hss₀, hnd⟩ := callProc_frame hfp hin
  obtain ⟨-, hts₁⟩ := evalIRCmd_typed (prog := .unordered Γ) hc.typed hin hty
    (hc.globalsAnn ann) rfl hts
  obtain ⟨hf, hj, hsf', -, hsn, hnr⟩ := hg.facts
  have hxt : ∀ pt ∈ pts, IsTemp pt.2.2.2.1 = false := fun pt hpt =>
    hl _ (List.mem_of_getElem? (hf pt hpt).2.2.1)
  have hbnd := callProc_bound hc hcall hs₃
  have hlenI := callFrame_length hcf₀
  have hin_of : ∀ k e, args[k]? = some e → ∃ xt, p.inputs[k]? = some xt := fun k e he =>
    ⟨_, List.getElem?_eq_getElem (hlenI ▸ (List.getElem?_eq_some_iff.1 he).1)⟩
  -- the value of each argument, of the input's type
  have harg : ∀ (k : Nat) e (xt : Core.Expression.Ident × LTy), args[k]? = some e →
      p.inputs[k]? = some xt → ∃ τ v,
      Core.Expression.eval s.env.factory s.env.store (eraseExpr (Cx Γ) e) = some v ∧
      SafeRef s.env.factory s.heap v ∧ IsOfTy s.env.factory v τ ∧
      (eraseTy (Cx Γ) xt.2).toMonoType? = some τ := by
    intro k e xt he hx
    obtain ⟨τ, hτ', -, hfv, htc⟩ := htyi _ _ (mem_zip_of_getElem? he hx)
    obtain ⟨v, hv, hσ₀⟩ := callFrame_arg hcf₀ he hx
    exact ⟨τ, v, hv, hss₀ _ v hσ₀, HeapExplicit.eval_annTyped hfv htc hts hv, hτ'⟩
  -- the type of each target of a position
  have htgt : ∀ pt ∈ pts, ∃ τ v, Core.Expression.eval s.env.factory s.env.store
        (eraseExpr (Cx Γ) pt.2.2.1) = some v ∧ SafeRef s.env.factory s.heap v ∧
        IsOfTy s.env.factory v τ ∧ ann pt.2.2.2.1 = some τ := by
    intro pt hpt
    obtain ⟨hij, ha', hx', ⟨n, hn⟩⟩ := hf pt hpt
    obtain ⟨τ, v, hv, hsv', hvτ, hτ'⟩ := harg _ _ _ ha' hn
    obtain ⟨o', xt, ho, hxt', -⟩ := mem_inoutPositions hij
    rw [hn] at hxt'
    cases hxt'
    refine ⟨τ, v, hv, hsv', hvτ, ?_⟩
    rw [htyo _ _ (mem_zip_of_getElem? hx' ho), ← hc.inout p hp _ _ hij _ _ hn ho, hτ']
  have heval : ∀ e ∈ args, Core.Expression.eval s.env.factory s'.env.store
      (eraseExpr (Cx' Γ) e) = Core.Expression.eval s.env.factory s.env.store (eraseExpr (Cx Γ) e) :=
    fun e he => by rw [SimCtx.eraseExpr_eq]; exact eval_agree (hSF := hc.noState) hst.agree (ha e
        he)
  have hfvT : ∀ e ∈ args, ∀ x ∈ LocExpr.hfvs e .current (Cx' Γ).sfReads, IsTemp x = false :=
    fun e he x hx => by
      rw [SimCtx.sfReads_eq] at hx
      rcases CopyAssignedInputs.hfvs_sfReads_sub hc.noState (hpa e he) hx with hx | rfl
      · exact ha e he x hx
      · exact heap_notTemp
  have hrdL : ∀ (L : List (Core.Expression.Ident × Expr)) (σ : Store),
      σ heapIdent = s'.env.store heapIdent →
      (∀ xe ∈ L, xe.2.hasRead .current (Cx' Γ).sfReads = true →
        ∃ e ∈ args, e.hasRead .current (Cx Γ).sfReads = true) →
      (∀ xe ∈ L, xe.2.hasRead .current (Cx' Γ).sfReads = false) ∨ σ heapIdent ≠ none :=
      fun L σ hσ hL => by
    by_cases hr : ∃ xe ∈ L, xe.2.hasRead .current (Cx' Γ).sfReads = true
    · obtain ⟨xe, hxe, hxr⟩ := hr
      obtain ⟨e, he, her⟩ := hL xe hxe hxr
      have hm := (CopyAssignedInputs.getFvars_eraseExpr (Cx Γ) e heapIdent).2
        (LocExpr.heapIdent_mem_hfvs_of_hasRead_rd (Cx Γ).sfReads_readsHeap _ her (hpa e he))
      rw [hσ, hst.agree _ heap_notTemp]
      exact .inr (Option.isSome_iff_ne_none.1 (callFrame_arg_defined hcf₀ he _ hm))
    · exact .inl fun xe hxe => Bool.eq_false_iff.2 fun h => hr ⟨xe, hxe, h⟩
  -- the reads into the temporaries
  let L₀ := sts.map fun st => (ident st.2, st.1.2.1)
  have hL₀ : L₀.map Prod.fst = sts.map fun st => ident st.2 := by simp [L₀, List.map_map]
  have hpre₀ : snapPre sts md = L₀.map fun xe => .cmd (.set (.var xe.1) (.det xe.2) md) := by
    simp [L₀, snapPre, List.map_map]
  have hmem₀ : ∀ y, y ∈ L₀.map Prod.fst → IsTemp y = true := fun y hy => by
    rw [hL₀] at hy
    obtain ⟨st, hsm, rfl⟩ := List.mem_map.1 hy
    exact (hsf' st hsm).2.2
  have hnd₀ : (L₀.map Prod.fst).Nodup := by
    rw [hL₀, show (fun st : St => ident st.2) = ident ∘ Prod.snd from rfl, ← List.map_map]
    exact List.Pairwise.map _ (fun a b hab he =>
      hab (congrArg (fun i : Core.Expression.Ident => i.name) he)) hsn
  obtain ⟨σA, hrunA, hkA, hwA⟩ := sets_run (Γ₀ := Cx' Γ) hc.noState hwf.var md L₀ s'
      hst.factory hnd₀
    (List.pairwise_of_forall_mem_list fun xe hxe xe' hxe' y hy he => by
      obtain ⟨st', hst', rfl⟩ := List.mem_map.1 hxe'
      rw [CopyAssignedInputs.getFvars_eraseExpr] at hy
      have hy' := hfvT _ (List.mem_of_getElem? (hsf' st' hst').1) y hy
      rw [he, hmem₀ _ (List.mem_map_of_mem hxe)] at hy'
      cases hy')
    (hrdL L₀ _ rfl fun xe hxe hr => by
      obtain ⟨st, hsm, rfl⟩ := List.mem_map.1 hxe
      exact ⟨_, List.mem_of_getElem? (hsf' st hsm).1, SimCtx.sfReads_eq ▸ hr⟩)
    (fun xe hxe => by
      obtain ⟨st, hsm, rfl⟩ := List.mem_map.1 hxe
      obtain ⟨he, ⟨n, hn⟩, -⟩ := hsf' st hsm
      obtain ⟨τ, v, hv, hsv', hvτ, hτ⟩ := harg _ _ _ he hn
      obtain ⟨w, hw, hwτ⟩ := hst.temps _ τ ((htts st hsm).trans hτ)
      exact ⟨v, (heval _ (List.mem_of_getElem? he)).trans hv, ⟨w, .forAll [] τ, hw, hwτ, hvτ⟩,
        by rw [hst.heap]; exact hsv'⟩)
  have hkA' : ∀ y, IsTemp y = false → σA y = s'.env.store y := fun y hy =>
    hkA y fun hm' => by rw [hmem₀ y hm'] at hy; cases hy
  have hwA' : ∀ st ∈ sts, σA (ident st.2) = Core.Expression.eval s.env.factory s'.env.store
      (eraseExpr (Cx' Γ) st.1.2.1) := fun st hsm =>
    hwA (ident st.2, st.1.2.1) (List.mem_map.2 ⟨st, hsm, rfl⟩)
  -- the arguments with the temporaries
  have hA₁ : ∀ (k : Nat) e₁, (snapArgs args sts)[k]? = some e₁ → ∃ e, args[k]? = some e ∧
      ((∃ st ∈ sts, st.1.2.1 = e ∧ e₁ = mkFvar st.2) ∨ (e₁ = e ∧ ∀ st ∈ sts, st.1.1 ≠ k)) := by
    intro k e₁ he₁
    rcases snapArgs_getElem? args sts k with ⟨st, hsm, hk, hge⟩ | ⟨hno, hge⟩ <;> rw [hge] at he₁
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 he₁
      have h1 := (hsf' st hsm).1
      rw [hk, he] at h1
      exact ⟨e, he, .inl ⟨st, hsm, (Option.some.inj h1).symm, rfl⟩⟩
    · exact ⟨e₁, he₁, .inr ⟨rfl, hno⟩⟩
  have hA₁ex : ∀ (k : Nat) e, args[k]? = some e → ∃ e₁, (snapArgs args sts)[k]? = some e₁ :=
    fun k e he => by
      rcases snapArgs_getElem? args sts k with ⟨st, -, -, hge⟩ | ⟨-, hge⟩ <;> rw [hge, he] <;> simp
  have hR : ∀ (k : Nat) e₁, (snapArgs args sts)[k]? = some e₁ → ∀ pt ∈ pts,
      ∀ y ∈ LocExpr.hfvs e₁ .current binderReads, y = pt.2.2.2.1 →
        pt.1 = k ∧ ∀ pt' ∈ pts, pt'.1 = k → pt'.2.1 = pt.2.1 := by
    intro k e₁ he₁ pt hpt y hy hyx
    obtain ⟨e, he, ⟨st, hsm, -, rfl⟩ | ⟨rfl, hno⟩⟩ := hA₁ k e₁ he₁
    · rw [hfvs_mkFvar, List.mem_singleton] at hy
      subst hy
      have h1 := hxt pt hpt
      rw [← hyx, (hsf' st hsm).2.2] at h1
      cases h1
    · obtain ⟨xt, hx⟩ := hin_of k _ he
      exact hnr k _ xt he hx hno pt hpt y hy hyx
  have hVA : ∀ (k : Nat) e₁ e v, (snapArgs args sts)[k]? = some e₁ → args[k]? = some e →
      Core.Expression.eval s.env.factory s.env.store (eraseExpr (Cx Γ) e) = some v →
      Core.Expression.eval s.env.factory σA (eraseExpr (Cx' Γ) e₁) = some v := by
    intro k e₁ e v he₁ he hv
    obtain ⟨e', he', h⟩ := hA₁ k e₁ he₁
    rw [he] at he'
    cases he'
    rcases h with ⟨st, hsm, hse, rfl⟩ | ⟨rfl, -⟩
    · have hσ : σA (ident st.2) = some v := by
        rw [hwA' st hsm, hse, heval _ (List.mem_of_getElem? he), hv]
      rw [eraseExpr_mkFvar]
      exact eval_mkFvar hσ (LExpr.denoteEval_tc hv)
    · rw [eval_congr_on (Γ₀ := Cx' Γ) fun x hx => hkA' x (hfvT _
          (List.mem_of_getElem? he) x hx)]
      exact (heval _ (List.mem_of_getElem? he)).trans hv
  -- the writes of the arguments to the targets
  let ex : Pt → Expr := fun pt => ((snapArgs args sts)[pt.1]?).getD pt.2.2.1
  have hex : ∀ pt ∈ pts, (snapArgs args sts)[pt.1]? = some (ex pt) := fun pt hpt => by
    obtain ⟨e₁, he₁⟩ := hA₁ex _ _ (hf pt hpt).2.1
    simp [ex, he₁]
  have hexv : ∀ pt ∈ pts, ∃ τ v, Core.Expression.eval s.env.factory σA
        (eraseExpr (Cx' Γ) (ex pt)) = some v ∧ SafeRef s.env.factory s.heap v ∧
        IsOfTy s.env.factory v τ ∧ ann pt.2.2.2.1 = some τ := fun pt hpt => by
    obtain ⟨τ, v, hv, h1, h2, h3⟩ := htgt pt hpt
    exact ⟨τ, v, hVA _ _ _ _ (hex pt hpt) (hf pt hpt).2.1 hv, h1, h2, h3⟩
  let L₁ := pts.map fun pt => (pt.2.2.2.1, ex pt)
  have hL₁ : L₁.map Prod.fst = pts.map (·.2.2.2.1) := by simp [L₁, List.map_map]
  have hpre₁ : groupPre (copyArgs (snapArgs args sts) pts) md =
      L₁.map fun xe => .cmd (.set (.var xe.1) (.det xe.2) md) := by
    simp [L₁, ex, groupPre, copyArgs, List.map_map]
  obtain ⟨σp, hrun₁, hk₁, hw₁⟩ := sets_run (Γ₀ := Cx' Γ) hc.noState hwf.var md L₁
    { s' with env := { s'.env with store := σA } } hst.factory
    (by rw [hL₁]; exact hg.targets_nodup hnd)
    (by
      rw [List.pairwise_map]
      rw [List.Nodup, List.pairwise_map] at hj
      refine hj.imp_of_mem fun {a b} ha' hb hab y hy he => ?_
      rw [CopyAssignedInputs.getFvars_eraseExpr, SimCtx.sfReads_eq] at hy
      exact hab ((hR _ _ (hex b hb) a ha' y
        (LocExpr.hfvs_rd_mono (sfReads_sub_binderReads hc.noState) _ _ _ hy) he).2 b hb rfl).symm)
    (hrdL L₁ σA (hkA' _ heap_notTemp) fun xe hxe hr => by
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hxe
      change (ex pt).hasRead .current (Cx' Γ).sfReads = true at hr
      obtain ⟨e, he, ⟨st, -, -, h⟩ | ⟨h, -⟩⟩ := hA₁ _ _ (hex pt hpt)
      · rw [h] at hr; cases hr
      · exact ⟨e, List.mem_of_getElem? he, SimCtx.sfReads_eq ▸ h ▸ hr⟩)
    (fun xe hxe => by
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hxe
      obtain ⟨τ, v, hv, hsv', hvτ, hax⟩ := hexv pt hpt
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hbnd _ (List.mem_of_getElem? (hf pt hpt).2.2.1))
      have hw' : s.env.store pt.2.2.2.1 = some w := (hst.agree _ (hxt pt hpt)).symm.trans hw
      refine ⟨v, hv, ⟨w, .forAll [] τ, (hkA' _ (hxt pt hpt)).trans hw, hts _ w τ hw' hax, hvτ⟩, ?_⟩
      show SafeRef _ s'.heap v
      rw [hst.heap]; exact hsv')
  have hkp : ∀ y, (∀ pt ∈ pts, y ≠ pt.2.2.2.1) → σp y = σA y := fun y hy =>
    hk₁ y fun hm' => by
      rw [hL₁] at hm'
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hm'
      exact hy pt hpt rfl
  have hσt : ∀ pt ∈ pts, ∃ τ v, σp pt.2.2.2.1 = some v ∧ IsOfTy s.env.factory v τ ∧
      ann pt.2.2.2.1 = some τ := fun pt hpt => by
    obtain ⟨τ, v, hv, -, hvτ, hax⟩ := hexv pt hpt
    exact ⟨τ, v, (hw₁ _ (List.mem_map.2 ⟨pt, hpt, rfl⟩)).trans hv, hvτ, hax⟩
  -- the call
  obtain ⟨σ₃, hcp, hσ₃a, hσ₃b⟩ := callProc_congr hc hfp hcall (σp := σp)
    (D := fun y => IsTemp y = true ∨ ∃ pt ∈ pts, y = pt.2.2.2.1)
    (args' := groupArgs (snapArgs args sts) pts)
    (by simp only [groupArgs, snapArgs, length_foldl_set])
    (fun n e₂ e v h₂ he hv hd => by
      rw [hst.factory] at hv ⊢
      have hv' := (heval _ (List.mem_of_getElem? he)).symm.trans hv
      rcases groupArgs_getElem? (snapArgs args sts) pts n with ⟨pt, hpt, hn, hge⟩ | ⟨hno, hge⟩ <;>
        rw [hge] at h₂
      · obtain ⟨e₁, -, rfl⟩ := Option.map_eq_some_iff.1 h₂
        subst hn
        have hσ : σp (ident pt.2.2.2.1.name) = some v := by
          rw [show ident pt.2.2.2.1.name = pt.2.2.2.1 from ident_ext rfl,
            hw₁ _ (List.mem_map.2 ⟨pt, hpt, rfl⟩)]
          exact hVA _ _ _ _ (hex pt hpt) he hv'
        refine ⟨fun x hx => ?_, ?_⟩
        · rw [eraseExpr_mkFvar, getFvars_mkFvar, List.mem_singleton] at hx
          subst hx; simp [hσ]
        · rw [eraseExpr_mkFvar]
          exact eval_mkFvar hσ (LExpr.denoteEval_tc hv)
      · have hc' : ∀ x ∈ LocExpr.hfvs e₂ .current (Cx' Γ).sfReads, σp x = σA x := fun x hx =>
          hkp x fun pt hpt hxe => hno pt hpt (hR _ _ h₂ pt hpt x
            (LocExpr.hfvs_rd_mono (sfReads_sub_binderReads hc.noState) _ _ _
              (SimCtx.sfReads_eq (Γ := Γ) ▸ hx)) hxe).1
        refine ⟨fun x hx => ?_, (eval_congr_on (Γ₀ := Cx' Γ) hc').trans (hVA _ _
            _ _ h₂ he hv')⟩
        replace hx := (CopyAssignedInputs.getFvars_eraseExpr (Cx' Γ) _ x).1 hx
        rw [hc' x hx]
        obtain ⟨e', he', h⟩ := hA₁ _ _ h₂
        rw [he] at he'
        cases he'
        rcases h with ⟨st, hsm, hse, rfl⟩ | ⟨rfl, -⟩
        · rw [hfvs_mkFvar, List.mem_singleton] at hx
          subst hx
          rw [hwA' st hsm, hse, heval _ (List.mem_of_getElem? he), hv']; rfl
        · rw [hkA' x (hfvT _ (List.mem_of_getElem? he) x hx)]
          exact hd x ((CopyAssignedInputs.getFvars_eraseExpr (Cx' Γ) _ x).2 hx))
    (fun y hy => by
      have hyt : IsTemp y = false := by
        cases h : IsTemp y
        · rfl
        · exact absurd (.inl h) hy
      rw [hkp y fun pt hpt he => hy (.inr ⟨pt, hpt, he⟩), hkA' y hyt])
    (fun y hy hD => by
      rcases hD with hD | ⟨pt, hpt, he⟩
      · rw [hl y (mem_outOnlyLhs hy)] at hD; cases hD
      · exact hg.outOnly_ne hnd hy pt hpt he)
    (fun y hy hD => by
      rcases hD with hD | ⟨pt, hpt, rfl⟩
      · rw [hl y hy] at hD; cases hD
      · obtain ⟨τ, v, hv, -⟩ := hσt pt hpt; simp [hv])
    (fun y hy hD r hr => by
      rcases hD with hD | ⟨pt, hpt, rfl⟩
      · rw [hl _ hy] at hD; cases hD
      · obtain ⟨τ, v, hv, hvτ, hax⟩ := hσt pt hpt
        rw [hst₃.agree _ (hxt pt hpt)] at hr
        rw [hst.factory]
        exact ⟨v, .forAll [] τ, hv, hvτ, hts₁ _ r τ hr hax⟩)
  have hf₁ : s₁.env.factory = s.env.factory := hst₃.factory.symm.trans (hf₃.trans hst.factory)
  have hst₅ : StRel tt s₁ { s₃ with env := { s₃.env with store := σ₃ } } := by
    refine ⟨hst₃.factory, hst₃.heap, fun y hy => ?_, hst₃.free, fun y m hm' => ?_, hst₃.exn,
      hst₃.times⟩
    · refine (hσ₃a y ?_).trans (hst₃.agree y hy)
      by_cases hyt : ∃ pt ∈ pts, y = pt.2.2.2.1
      · obtain ⟨pt, hpt, rfl⟩ := hyt
        exact .inl (List.mem_of_getElem? (hf pt hpt).2.2.1)
      · exact .inr fun h => h.elim (fun h' => by rw [hy] at h'; cases h') hyt
    · have hyt := htt y m hm'
      have hyl : y ∉ lhs := fun h => by rw [hl y h] at hyt; cases hyt
      show ∃ v, σ₃ y = some v ∧ _
      rw [hσ₃b y hyl, hkp y (fun pt hpt he => by rw [he, hxt pt hpt] at hyt; cases hyt),
        hf₁]
      by_cases hy0 : y ∈ L₀.map Prod.fst
      · rw [hL₀] at hy0
        obtain ⟨st, hsm, rfl⟩ := List.mem_map.1 hy0
        obtain ⟨he, ⟨n, hn⟩, -⟩ := hsf' st hsm
        obtain ⟨τ, v, hv, -, hvτ, hτ⟩ := harg _ _ _ he hn
        rw [htts st hsm, hτ] at hm'
        cases hm'
        exact ⟨v, (hwA' st hsm).trans ((heval _ (List.mem_of_getElem? he)).trans hv), hvτ⟩
      · rw [hkA y hy0]
        exact hst.temps y m hm'
  have hcmds : groupCmds sts pts lhs q args md ++ rest' = snapPre sts md ++
      (groupPre (copyArgs (snapArgs args sts) pts) md ++
        (.call lhs q (groupArgs (snapArgs args sts) pts) md :: rest')) := by
    simp [groupCmds]
  refine ⟨_, [] ++ ([] ++ evs'), ?_, by simpa using hrel, hst₅⟩
  rw [hcmds, hpre₀, hpre₁]
  exact .trans _ (hrunA.steps hs' cfg t _ tr) (.trans _ (hrun₁.steps hs' cfg t _ tr)
    (step_one (stepCmd (EvalIRCmd.call hcp) (hs₃.trans hs'.symm) hs')))

/-- No call of the input ends with an exception: no procedure has `throws`. -/
theorem call_not_raised (hc : SimCtx Γ) {s s₁ : CState} {lhs : List Core.Expression.Ident}
    {q : ProcName} {args : List Expr} {md : MD} {evs : Trace Core.Expression} {v : SemValue}
    (hs : s.exn = none) (hx : s₁.exn = some v)
    (hin : EvalIRCmd (Cx Γ) s (.call lhs q args md) s₁ evs) : False := by
  cases hin with
  | call hcp =>
    cases hcp with
    | normal => exact nomatch hs.symm.trans hx
    | raised hfp _ _ _ _ hrb =>
      exact runBody_not_raised (hc.throws _ (List.mem_of_find?_eq_some hfp)) hrb
    | abstract => exact nomatch hs.symm.trans hx

end Group

/-! ## The relations of configurations -/

/-- The remaining commands `rest` of the input's block and `rest'` of the output's: each command
of the input, the same in the output when it names no temporary, or a call the pass does not
refuse, whose arguments have no time binder, and its lowering. -/
inductive Rest (Γ : UnorderedProgram) (tt : Core.Expression.Ident → Option LMonoTy) :
    List IRCmd → List IRCmd → Prop where
  | nil : Rest Γ tt [] []
  | same {c rest rest'} : COK c → Rest Γ tt rest rest' → Rest Γ tt (c :: rest) (c :: rest')
  | group {lhs q args md p sts pts rest rest'} : (Cx Γ).findProcedure? q = some p →
      GroupOK p lhs args sts pts →
      (∀ st ∈ sts, tt (ident st.2) = (eraseTy (Cx Γ) st.1.2.2).toMonoType?) →
      COK (.call lhs q args md) → (∀ e ∈ args, e.timePure = true) → Rest Γ tt rest rest' →
      Rest Γ tt (.call lhs q args md :: rest) (groupCmds sts pts lhs q args md ++ rest')

/-- The output's frame `fr'` runs the lowering of the body of the input's frame `fr`, with the
temporaries typed by `tt`: the same `throws` clause, no constrained variables and no checks of a
normal return, the lowered block, with related commands, at each target of a transfer of the
input's body; the variables of the input's body are no temporaries, neither body has handlers,
`tt` types only temporaries, and no computation of the input's body has a time binder. -/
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
  pure : fr.body.computationsTimePure = true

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
    {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s r : CState}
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
  | group hfp hg htts hok hpa hrest' =>
    obtain ⟨s₅, evs', htr', hrel', hst'⟩ := group_normal hc hfp hg htts hfr.tt hok hpa hn hr hin ih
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
private theorem cond_vars {b : Body} (hp : b.computationsTimePure = true) {lb : Label × LBlock}
    (hlb : lb ∈ b.cfg.blocks) {c : Expr} {lt lf : Label} {md : MetaData CortexExpression}
    (ht : lb.2.transfer = .condGoto c lt lf md) :
    ∀ x ∈ HasFvars.getFvars (P := CortexExpression) c, x ∈ b.used := fun x hx =>
  List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_right _ (by
    rw [ht]
    exact LocExpr.fvs_sub_hfvs c x
      (CopyAssignedInputs.guard_pure hp hlb (by rw [ht]; exact List.mem_singleton_self _)) hx)⟩

/-- A jump of the input is simulated. The program has no state-reading function. -/
theorem goto_goal {cfg : CFG Label IBlock} {t : Label} {c : Expr} {lt lf l : Label}
    (hSF : (Cx Γ).stateFunctions = [])
    {md : MetaData CortexExpression} {s : CState} {v : Bool}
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
      exact eval_agree (hSF := hSF) hst.agree fun x hx =>
        hfr.names x (List.mem_append_left _ (cond_vars hfr.pure hlb htr x hx))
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
theorem nondet_goal {cfg : CFG Label IBlock} {t lt lf l : Label} {md : MetaData CortexExpression}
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
theorem finish_goal {cfg : CFG Label IBlock} {t : Label} {md : MetaData CortexExpression}
    {s : CState} : CfgGoal Γ (.inBlock cfg t [] (.finish md) s) [] (.returned s) := by
  intro tt fr fr' f ann hfr _ _ _ hn _ _ c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, rfl, rfl, hst, -, hrest, -⟩ := hrel
  cases hrest
  exact ⟨_, _, step_one (stepFinish (hst.exn.trans hn)), .nil, hst⟩

/-- No exception of the input is caught: a block of a frame of the input has no handlers. -/
theorem caught_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {s : CState} {ty : LMonoTy} {h : Handler}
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
    {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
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
  | group => exact (call_not_raised hc hn hx hin).elim

/-- An exception of the input that escapes a procedure with `throws` is simulated, when its
command is (`CmdGoal`). -/
theorem throws_goal (hc : SimCtx Γ) {cfg : CFG Label IBlock} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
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
    exact LExpr.denoteEval_congr _ fun _ _ hx => by simp at hx

/-- An exception of the input that escapes a procedure without `throws` is simulated, when its
command is (`CmdGoal`). -/
theorem nothrows_goal (hc : SimCtx Γ) {cfg : CFG Label IBlock} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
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
    {md : MD} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s : CState}
    {p : Procedure} {a : Expr} {n : SemValue} {x : Core.Expression.Ident} {ty : LTy}
    {pre : Precondition} {y : Core.Expression.Ident} {w : SemValue} {σ₁ : Store}
    (hfp : (Cx Γ).findProcedure? nullableValueName = some p) (hpi : p.inputs = [(x, ty)])
    (hargs : args = [a]) (ha : ceval (Cx Γ) s.env.factory s.env.store a = some n)
    (hpre : pre ∈ p.requires) (hfail : UnwrapFails (Cx Γ) s.env.factory x n pre)
    (hl : lhs = [y])
    (hsv : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store y w)
    (hsafe : SafeRef s.env.factory s.heap w)
    (hu : UpdateState Core.Expression s.env.store y w σ₁) :
    CfgGoal Γ (.inBlock cfg t (.call lhs nullableValueName args md :: cs) tr s)
      [unwrapEvent (Cx Γ) s.env.factory x n pre md]
      (.inBlock cfg t cs tr ⟨{ s.env with store := σ₁ }, s.heap, none, s.times⟩) := by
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
      StRel tt ⟨{ s.env with store := σ₁ }, s.heap, none, s.times⟩
        ⟨{ s'.env with store := σ₁' }, s'.heap, none, s'.times⟩ :=
    fun h => ⟨h.factory, h.heap, h.agree, h.free, h.temps, rfl, h.times⟩
  cases hrest with
  | same hok hrest =>
    have ha' := (ceval_rel (hSF := hc.noState) hst (hok.1 a (.head _))).trans ha
    obtain ⟨σ₁', hsv', hu', hrel'⟩ := write_sim hfr.tt hst (hok.2.1 y (.head _)) hsv hu
    exact ⟨_, _, step_one (StepCortex.unwrapNull hfp' (hin.trans hpi) rfl ha' (hreq ▸ hpre)
      hfail rfl hsv' hsafe' hu'), hev, rfl, rfl, rfl, rfl, hrel₁ hrel', hsome, hrest, hlb⟩
  | group hfp₂ hg _ hok _ hrest =>
    rw [hfp] at hfp₂
    cases hfp₂
    obtain ⟨rfl, hs, -⟩ := hg
    have hnil : copyPositions p [y] [a] = [] := by simp [copyPositions, hc.unwrap p hfp]
    obtain rfl := List.map_eq_nil_iff.1 (hs.trans (show snapPositions p [y] [a] = [] by
      simp [snapPositions, needsSnap, hnil]))
    have ha' := (ceval_rel (hSF := hc.noState) hst (hok.1 a (.head _))).trans ha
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
    {ty : LTy} {e : ExprOrNondet CortexExpression} {md : MD}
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

/-- The group of a lowered call whose reads into temporaries and writes to targets write no field
read runs, in a frame of the output without constrained variables, without checks. -/
theorem SimCtx.groupCmds_checked (hc : SimCtx Γ) (sts : List St) (pts : List Pt)
    (lhs : List Core.Expression.Ident) (q : ProcName) (args : List Expr) (md : MD)
    (h1 : ∀ st ∈ sts, isFieldRead st.1.2.1 = false)
    (h2 : ∀ pt ∈ copyArgs (snapArgs args sts) pts, isFieldRead pt.2.2.1 = false) :
    (groupCmds sts pts lhs q args md).flatMap (checkedCmd (Cx' Γ) []) =
        groupCmds sts pts lhs q args md := by
  rw [SimCtx.checkedCmd_eq]
  have hset : ∀ (x : Core.Expression.Ident) (e : Expr), isFieldRead e = false →
      checkedCmd (Cx Γ) [] (.cmd (.set (.var x) (.det e) md)) =
        [.cmd (.set (.var x) (.det e) md)] := fun x e he => by
    rcases e with _ | _ | _ | ⟨m, _ | ⟨r, f⟩ | ⟨a, i⟩, ty⟩ <;> first | rfl | cases he
  have hfm : ∀ {α : Type} (l : List α) (g : α → IRCmd),
      (∀ a ∈ l, checkedCmd (Cx Γ) [] (g a) = [g a]) →
        (l.map g).flatMap (checkedCmd (Cx Γ) []) = l.map g := fun l g h => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [h a (.head _), ih fun b hb => h b (.tail _ hb)]
  simp only [groupCmds, snapPre, groupPre, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, hc.checkedCmd_call, List.append_nil]
  rw [hfm sts (fun st => .cmd (.set (.var (ident st.2)) (.det st.1.2.1) md))
      fun st hst => hset _ _ (h1 st hst),
    hfm _ (fun pt => .cmd (.set (.var pt.2.2.2.1) (.det pt.2.2.1) md))
      fun pt hpt => hset _ _ (h2 pt hpt)]

/-- **A block's commands and their lowering are related.** Commands that name no temporary and
whose calls the pass does not refuse, with their checks in a frame without constrained variables,
are related to their lowering, whose declarations are among `D`, with its checks in the output's
frame, for the typing of the temporaries that `D` declares. -/
theorem SimCtx.rest_block (hc : SimCtx Γ) {D : List IRCmd} (hnd : (D.map declName).Nodup) :
    ∀ (u : List String) (cs : List IRCmd), (∀ c ∈ cs, COK c) →
      (∀ c ∈ cs, callRefusal? Γ c = none) →
      (∀ lhs q args md, IRCmd.call lhs q args md ∈ cs → ∀ e ∈ args, e.timePure = true) →
      (∀ c ∈ (lowerCmds Γ u cs).1, c ∈ D) →
      Rest Γ (declTy Γ D) (cs.flatMap (checkedCmd (Cx Γ) []))
        ((lowerCmds Γ u cs).2.1.flatMap (checkedCmd (Cx' Γ) []))
  | u, [], _, _, _, _ => .nil
  | u, c :: cs, hok, hr, hpa, hD => by
    have hl : lowerCmds Γ u (c :: cs) = ((lowerCmd Γ u c).1 ++
        (lowerCmds Γ (lowerCmd Γ u c).2.2 cs).1, (lowerCmd Γ u c).2.1 ++
        (lowerCmds Γ (lowerCmd Γ u c).2.2 cs).2.1, (lowerCmds Γ (lowerCmd Γ u c).2.2 cs).2.2) := rfl
    rw [hl] at hD ⊢
    have ih := hc.rest_block hnd (lowerCmd Γ u c).2.2 cs (fun c' h' => hok c' (.tail _ h'))
      (fun c' h' => hr c' (.tail _ h')) (fun _ _ _ _ h' => hpa _ _ _ _ (.tail _ h'))
      fun c' h' => hD c' (List.mem_append_right _ h')
    simp only [List.flatMap_cons, List.flatMap_append]
    rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c) with h | ⟨lhs, q, args, md, p, rfl, hp, h⟩
    · rw [h] at ih ⊢
      dsimp only at ih ⊢
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show checkedCmd (Cx' Γ) [] c = checkedCmd (Cx Γ) [] c by rw [SimCtx.checkedCmd_eq]]
      exact ih.same_append _ (hc.checkedCmd_ok (hok c (.head _)))
    · rw [h] at ih hD ⊢
      obtain ⟨-, -, hfr⟩ := callRefusal_none (hr _ (.head _)) hp
      have hnf : (∀ st ∈ callTemps p u lhs args, isFieldRead st.1.2.1 = false) ∧
          ∀ pt ∈ copyArgs (snapArgs args (callTemps p u lhs args)) (copyPositions p lhs args),
            isFieldRead pt.2.2.1 = false := by
        rcases hfr with he | he
        · have hcp : copyPositions p lhs args = [] := List.isEmpty_iff.1 he
          have hsp : snapPositions p lhs args = [] := by simp [snapPositions, hcp, needsSnap]
          simp [callTemps, hsp, copyArgs, hcp]
        refine ⟨fun ⟨⟨k, b, ty⟩, t⟩ hst => ?_, fun pt hpt => ?_⟩
        · exact he b (List.mem_of_getElem? (mem_snapPositions (List.of_mem_zip hst).1).1)
        · obtain ⟨⟨i, j, a, x, ty⟩, hpc, rfl⟩ := List.mem_map.1 hpt
          have ha := (mem_copyPositions hpc).2.1
          rcases snapArgs_getElem? args (callTemps p u lhs args) i with ⟨st, -, -, hge⟩ | ⟨-, hge⟩ <;>
            simp only [hge, ha, Option.map_some, Option.getD_some]
          · rfl
          · exact he _ (List.mem_of_getElem? ha)
      rw [hc.checkedCmd_call, hc.groupCmds_checked _ _ _ _ _ _ hnf.1 hnf.2]
      obtain ⟨hlen, hndt, -, hpfx⟩ := freshTemps_spec u (snapPositions p lhs args)
      refine .group hp ⟨rfl, List.map_fst_zip (Nat.le_of_eq hlen.symm), by
          rw [callTemps, List.map_snd_zip (Nat.le_of_eq hlen)]; exact hndt,
        fun st hst => hpfx _ (List.of_mem_zip hst).2,
        (callRefusal_none (hr _ (.head _)) hp).1⟩
        (fun st hst => declTy_of_mem hnd (hD _ (List.mem_append_left _ (List.mem_map_of_mem hst))))
        (hok _ (.head _)) (hpa _ _ _ _ (.head _)) ih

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


/-- The names of a body of a procedure of the input have no temporary at a time stamp. -/
theorem SimCtx.body_stamps (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) : ∀ x ∈ b.used ++ b.declared, StampOk x := fun x hx =>
  hc.stampOk (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by
    simp only [HeapExplicit.procVarNames, hb, Option.map_some, Option.getD_some]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_append_left _ hx)))⟩))

/-- A command of a body of a procedure of the input names no temporary. -/
theorem SimCtx.cmd_ok (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd}
    (hcm : c ∈ lb.2.cmds) : COK c := by
  obtain ⟨he, hu, hd⟩ := CopyAssignedInputs.cmd_vars hlb hcm
  have hn := hc.body_names hp hb
  have hs := hc.body_stamps hp hb
  exact ⟨fun e h x hx => hn x (List.mem_append_left _ (he (hc.bodiesPure p hp b hb) e h x hx)),
    fun x h => hn x (List.mem_append_left _ (hu x h)),
    fun x h => hn x (List.mem_append_right _ (hd x h)),
    List.all_eq_true.2 ((hc.contractsPure p hp).2.2 b hb lb hlb c hcm),
    fun e h x hx => hs x (List.mem_append_left _ (he (hc.bodiesPure p hp b hb) e h x hx)),
    fun x h => hs x (List.mem_append_left _ (hu x h))⟩

/-- The arguments of a call of a body of a procedure of the input have no time binder. -/
theorem SimCtx.callArgs_pure (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) :
    ∀ lhs q args md, IRCmd.call lhs q args md ∈ lb.2.cmds → ∀ e ∈ args, e.timePure = true :=
  CopyAssignedInputs.callArgs_pure (hc.bodiesPure p hp _ hb) hlb

/-- **The frames of a body and of its lowering are related**, for the typing of the temporaries the
lowering declares. -/
theorem SimCtx.frRel_of (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {fr fr' : Fr} (hfb : fr.body = b)
    (hfb' : fr'.body = lowerBody Γ b) (hthr : fr'.throws = fr.throws) (hv : fr.vars = [])
    (hv' : fr'.vars = []) (he : fr.exits = []) (he' : fr'.exits = []) :
    FrRel Γ (declTy Γ (lowerBlocks Γ [] b.cfg.blocks).1) fr fr' := by
  obtain ⟨hnd, hpfx, -⟩ := lowerBlocks_names Γ [] b.cfg.blocks
  subst hfb
  refine ⟨hthr, hv, hv', he, he', fun t blk hT hl => ?_, hc.body_names hp hb,
    hc.handlers p hp _ hb, by rw [hfb', lowerBody_handlers]; exact hc.handlers p hp _ hb,
    declTy_ok fun n hn => (hpfx n hn).2, hc.bodiesPure p hp _ hb⟩
  obtain ⟨u₀, hl', hd⟩ := lowerBody_lookup (Γ := Γ) hT hl
  refine ⟨{ blk with cmds := (lowerCmds Γ u₀ blk.cmds).2.1 }, by rw [hfb']; exact hl', rfl, ?_⟩
  rw [blockCmds_eq hv he]
  erw [blockCmds_eq hv' he']
  have hlb := CopyAssignedInputs.mem_of_lookup hl
  exact hc.rest_block hnd u₀ blk.cmds (fun c hcm => hc.cmd_ok hp hb hlb hcm)
    (fun c hcm => hc.calls p hp _ hb _ hlb c hcm) (hc.callArgs_pure hp hb hlb) hd

/-- A typed body of the input declares each temporary of its lowering at a ground type other than
`$Composite`. -/
theorem SimCtx.decls_typed (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {ann : Core.Expression.Ident → Option LMonoTy}
    (hcalls : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdTyped (Cx Γ) ann c) (u : List String) :
    ∀ c ∈ (lowerBlocks Γ u b.cfg.blocks).1, ∃ t ty τ, c = .cmd (.init (ident t) ty .nondet .empty) ∧
      (eraseTy (Cx Γ) ty).toMonoType? = some τ ∧ τ.IsGround ∧ τ ≠ compositeTy := by
  intro c hc'
  obtain ⟨lb, hlb, hdecl⟩ := (lowerBlocks_names Γ u b.cfg.blocks).2.2 c hc'
  obtain ⟨lhs, q, args, md, p', hm, hp', k, e, n, ty, t, hs, hn, rfl⟩ := tempDecl_ty hdecl
  obtain ⟨ha, -⟩ := mem_snapPositions hs
  obtain ⟨τ, hτ, hg, -⟩ :=
    ((hcalls lb hlb _ hm).2.1 p' hp').1 e (n, ty) (mem_zip_of_getElem? ha hn)
  have hr := (callRefusal_none (hc.calls p hp b hb lb hlb _ hm) hp').2.1 _ hs
  exact ⟨t, ty, τ, rfl, hτ, hg, fun he => hr (he ▸ hτ)⟩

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
        (eraseTy (Cx Γ) ty).toMonoType? = some τ ∧ τ.IsGround ∧ τ ≠ compositeTy) →
      (∀ c ∈ D', s.env.store (ident (declName c)) = none) →
      ∃ σ₁, RunsNormally (Cx' Γ) s D' { s with env := { s.env with store := σ₁ } } [] ∧
        (∀ y, (∀ c ∈ D', y ≠ ident (declName c)) → σ₁ y = s.env.store y) ∧
        ∀ t ty, IRCmd.cmd (.init (ident t) ty .nondet .empty) ∈ D' → ∀ τ,
          (eraseTy (Cx Γ) ty).toMonoType? = some τ → ∃ v, σ₁ (ident t) = some v ∧ IsOfTy f v τ
  | [], s, _, _, _, _ => ⟨s.env.store, .nil, fun _ _ => rfl, nofun⟩
  | c :: D', s, hf, hnd, hD, hfr => by
    obtain ⟨t, ty, τ, rfl, hτ, hg, hnc⟩ := hD _ (.head _)
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨v, hv, hvs⟩ : ∃ v, IsOfTy f v τ ∧ WriteSafe f s.heap v :=
      (hsv τ hg hnc).imp fun _ h => ⟨h.1, h.2 _⟩
    have hn := hfr _ (.head _)
    have hstep : EvalIRCmd (Cx' Γ) s (.cmd (.init (ident t) ty .nondet .empty))
        { s with env := { s.env with store := s.env.store.update (ident t) v } } [] := by
      refine .baseState (evs := []) (evalCState_iff.2 ⟨_, ?_, rfl⟩) (fun z w hz hzn => ?_) rfl
        (fun _ _ _ h => by cases h) (.inl rfl)
      · subst hf
        have hte : eraseTy (Cx' Γ) ty = .forAll [] τ := by
          rw [SimCtx.eraseTy_eq]; exact eq_of_toMonoType? hτ
        simp only [eraseCmd, hte]
        exact .eval_init_unconstrained (initState_update v hn) hv hwf.var
      · by_cases hzx : z = ident t
        · subst hzx
          simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
          subst hz
          exact hf ▸ hvs
        · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz
          exact absurd hz hzn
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
theorem SimCtx.frame_start (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {ann : Core.Expression.Ident → Option LMonoTy}
    (hcalls : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdTyped (Cx Γ) ann c) {fr fr' : Fr}
    (hfb : fr.body = b) (hfb' : fr'.body = lowerBody Γ b) (hv : fr.vars = [])
    (he : fr.exits = []) (hv' : fr'.vars = []) (he' : fr'.exits = []) {s₀ : CState}
    (hwf : WellFormedSemanticEval (P := Core.Expression) s₀.env.factory)
    (hsv : SafeValues s₀.env.factory) (hs₀ : s₀.exn = none)
    (hfree : ∀ y, IsTemp y = true → s₀.env.store y = none) :
    CfgRel Γ (declTy Γ (lowerBlocks Γ [] b.cfg.blocks).1) fr fr'
      (.atBlock (fr.cfg (Cx Γ)) b.cfg.entry s₀)
      (.atBlock (fr'.cfg (Cx' Γ)) fr'.body.cfg.entry s₀) := by
  subst hfb
  obtain ⟨hnd, hpfx, -⟩ := lowerBlocks_names Γ [] fr.body.cfg.blocks
  have hdt := hc.decls_typed hp hb hcalls []
  obtain ⟨σ₁, hrun, hk, ht⟩ := decls_run hwf hsv _ s₀ rfl hnd hdt fun c hc' =>
    hfree _ (hpfx _ (List.mem_map_of_mem hc')).2
  have hst : StRel (declTy Γ (lowerBlocks Γ [] fr.body.cfg.blocks).1) s₀
      { s₀ with env := { s₀.env with store := σ₁ } } := by
    refine ⟨rfl, rfl, fun y hy => hk y fun c hc' he => ?_, hfree, fun y m hm => ?_, rfl,
      stampsRel_refl _⟩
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
  obtain ⟨u₀, hd, hA | hB⟩ := lowerBody_entry (Γ := Γ) hl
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
        (fun c hcm => hc.cmd_ok hp hb (CopyAssignedInputs.mem_of_lookup hl) hcm)
        (fun c hcm => hc.calls p hp _ hb _ (CopyAssignedInputs.mem_of_lookup hl) c hcm)
        (hc.callArgs_pure hp hb (CopyAssignedInputs.mem_of_lookup hl)) hd
  · refine ⟨_, (lowerCmds Γ u₀ blk.cmds).2.1.flatMap (checkedCmd (Cx' Γ) []),
      by rw [hfb', hB.2]; rfl, ?_, ?_, hst⟩
    · have hl₀ : List.lookup fr'.body.cfg.entry (fr'.cfg (Cx' Γ)).blocks = some _ :=
        lookup_frCfg.2 ⟨_, by rw [hfb']; exact hB.1, rfl⟩
      have hl₁ : List.lookup fr.body.cfg.entry (fr'.cfg (Cx' Γ)).blocks = some _ :=
        lookup_frCfg.2 ⟨_, by rw [hfb']; exact hB.2, rfl⟩
      have hs := stepFetch (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ)) hl₀ hs₀
      have htt : ceval (Cx' Γ) s₀.env.factory σ₁ (HasBool.tt (P := CortexExpression)) =
          some (HasBool.ttVal (P := Core.Expression) s₀.env.factory) := hwf.val.eval_tt σ₁
      have hs₂ := stepFetch (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ))
        (s := { s₀ with env := { s₀.env with store := σ₁ } }) hl₁ hs₀
      have h1 : ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ)))
          (.inBlock (fr'.cfg (Cx' Γ)) fr'.body.cfg.entry (lowerBlocks Γ [] fr.body.cfg.blocks).1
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
        (fun c hcm => hc.cmd_ok hp hb (CopyAssignedInputs.mem_of_lookup hl) hcm)
        (fun c hcm => hc.calls p hp _ hb _ (CopyAssignedInputs.mem_of_lookup hl) c hcm)
        (hc.callArgs_pure hp hb (CopyAssignedInputs.mem_of_lookup hl)) hd

end Blocks

/-! ## Bodies -/

section Bodies

variable {Γ : UnorderedProgram}

/-- The lowered procedure has the lowered body. -/
theorem lowerProc_body {p : Procedure} {b : Body} (hb : p.body = some b) :
    (lowerProc Γ p).body = some (lowerBody Γ b) := by
  simp [lowerProc, hb]

/-- **A body of the input, simulated in the CFG of its frame (`CfgGoal`), is simulated by its
lowering.** From a typed and safe entry state that records no exception and binds no temporary, the
output runs the lowered body in the CFG of its frame from the same state, to a configuration
related to the input's. -/
theorem SimCtx.body_core (hc : SimCtx Γ) {p : Procedure} {b : Body} {s₀ : CState}
    {evs : Trace Core.Expression} {c₂ : CConfig} (hp : p ∈ Γ.procedures) (hb : p.body = some b)
    (hs₀ : s₀.exn = none) (hwf : WellFormedSemanticEval (P := Core.Expression) s₀.env.factory)
    (hsv : SafeValues s₀.env.factory)
    (hm : HeapApiModel (Cx Γ) s₀.env.factory)
    (hts : TypedStore s₀.env.factory (HeapExplicit.declAnn (Cx Γ) p b) s₀.env.store)
    (hsf : s₀.Safe (Cx Γ) s₀.env.factory) (hfree : ∀ y, IsTemp y = true → s₀.env.store y = none)
    (ih : CfgGoal Γ (.atBlock ((procFrame (Cx Γ) p b).cfg (Cx Γ)) b.cfg.entry s₀) evs c₂) :
    ∃ tt c₂' evs', ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ)))
      (.atBlock ((procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ b)).cfg (Cx' Γ))
        (lowerBody Γ b).cfg.entry s₀) evs' c₂' ∧ EvRel evs evs' ∧
      CfgRel Γ tt (procFrame (Cx Γ) p b)
        (procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ b)) c₂ c₂' := by
  obtain ⟨-, -, -, -, -, hthr, -, -, -⟩ := lowerProc_same Γ p
  obtain ⟨⟨-, he, hv⟩, ⟨-, he', hv'⟩⟩ := hc.checks hp
  have hfty := procFrame_typed (prog := .unordered Γ) hc.typed hp hb
  have hfr := hc.frRel_of hp hb (fr := procFrame (Cx Γ) p b)
    (fr' := procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ b)) rfl rfl
    hthr hv hv' he he'
  have hstart := hc.frame_start hp hb hfty.cmds (fr := procFrame (Cx Γ) p b)
    (fr' := procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ b)) rfl rfl hv he hv' he' hwf hsv hs₀
    hfree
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
    ?_ ?_ ?_ h
  · exact fun hev hsafe hr hn hrd => cmdGoal_base (hSF := hc.noState) hev hsafe hr hn hrd
  · exact fun hr hev => cmdGoal_check (hSF := hc.noState) hr hev
  · exact fun hrd hnone hev hsafe hn hr => cmdGoal_baseHeap (hSF := hc.noState) hrd hnone hev hsafe
        hn hr
  · exact fun hn hev => cmdGoal_setLoc (hSF := hc.noState) hn hev
  · exact fun hcd hn hw hst hu hov => cmdGoal_new hc hcd hn hw hst hu hov
  · exact fun hm hv htt hst hu => cmdGoal_instanceOf (hSF := hc.noState) hm hv htt hst hu
  · exact fun hm hat hin hl hn hna hst hu => cmdGoal_newArray (hSF := hc.noState) hm hat hin hl hn
        hna hst hu
  · exact fun ha hal hi hit hm hat hrd hst hu =>
      cmdGoal_readElem (hSF := hc.noState) ha hal hi hit hm hat hrd hst hu
  · exact fun ha hal hi hit hw hs hm hat hwt hwr =>
      cmdGoal_writeElem hc ha hal hi hit hw hs hm hat hwt hwr
  · exact fun ha hal hn hst hu => cmdGoal_arrayLength (hSF := hc.noState) ha hal hn hst hu
  · exact fun hv ha hct hst hu => cmdGoal_instanceOfComponent (hSF := hc.noState) hv ha hct hst hu
  · exact fun hv hs => cmdGoal_throw (hSF := hc.noState) hv hs
  · exact cmdGoal_snapshot
  · exact fun _ ih => cmdGoal_call ih
  · exact fun hv hdt _ ih => cmdGoal_vcall hc hv hdt ih
  · exact fun hfp habs hcf hss hnu _ hnd' hrd hgb hrel hup ih =>
      callGoal_normal hc hfp habs hcf hss hnu hnd' hrd hgb hrel hup ih
  · exact fun hfp habs hcf hss hnu _ hnd' hgb ih =>
      callGoal_raised hc hfp habs hcf hss hnu hnd' hgb ih
  · exact fun hfp habs hcf hss hhav hht hgr hss₁ hnd' hrd hgb hrel hup =>
      callGoal_abstract hc hfp habs hcf hss hhav hht hgr hss₁ hnd' hrd hgb hrel hup
  · exact fun hb _ ih => bodyGoal_returned hc hb ih
  · exact fun hb _ ih => bodyGoal_raised hc hb ih
  · exact fun c => CfgGoal.refl c
  · exact fun _ _ _ _ _ hs _ ih ih' => CfgGoal.trans hc hs ih ih'
  · exact fun _ ih => ih
  · exact fun _ _ _ hl hh _ _ => caught_goal hl hh
  · exact fun hin hx hdt hl _ hth ih => throws_goal hc hin hx hdt hl hth ih
  · exact fun hin hx hdt hl _ hth ih => nothrows_goal hc hin hx hdt hl hth ih
  · exact fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => unwrap_goal hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact fun hl => fetch_goal hl
  · exact fun hin ih => stepCmd_goal hc hin rfl ih
  · exact fun hcond => goto_goal (hSF := hc.noState) (v := true) hcond rfl
  · exact fun hcond => goto_goal (hSF := hc.noState) (v := false) hcond rfl
  · exact nondet_goal true rfl
  · exact nondet_goal false rfl
  · exact finish_goal

end -- public section

end Cortex.InoutArgs
