/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerDispatchRun
public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
public import Strata.Transform.Specification
import all Strata.Languages.Cortex.LowerDispatch
import all Strata.Languages.Cortex.LowerDispatchProps
import all Strata.Languages.Cortex.LowerDispatchSim
import all Strata.Languages.Cortex.LowerDispatchRun
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.InoutArgsSim
import all Strata.Languages.Cortex.TrivialPassesCorrect
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsInitWF
import Strata.Languages.Cortex.LangDefProps

/-! # Correctness of `LowerDispatch`

`LowerDispatch.run` replaces each virtual call by type tests of its receiver, one per target it
may run, each followed by the call of that target, and the call of the owner's procedure when no
test holds; the test variable `$dispatchTest` is declared at the entry of a lowered body.

`lowerDispatch_overapproximates` is that every run of the input from an entry has a run of the
output from the entry with the lowered body (`lowerFrame`), from the same initial environment,
event by event up to the stores the conditions are captured in (`HeapExplicit.heapTraceRel`, with
no event inserted), to a final store that agrees with the input's on every name the input's binds
(`EnvStoreAgree`).

## Key definitions

- `lowerFrame`, `FramePre`: the entries.

## Key theorems

- `lowerDispatch_overapproximates`.
-/

namespace Cortex.LowerDispatch

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem

public section

/-- An entry with the body of its frame lowered as the pass lowers it. -/
@[expose] def lowerFrame (Γ : UnorderedProgram) (st : Entry) : Option Entry :=
  some { st with frame := { st.frame with body := lowerBody Γ st.frame.body } }

/-- The entries of `lowerDispatch_overapproximates`: the frame of the procedure of `Γ` it names,
with the procedure's body, with postconditions whose erasures read no name of the test variable
(`ErasedNoTest`). -/
@[expose] def FramePre (Γ : UnorderedProgram) (st : Entry) : Prop :=
  (∃ p, Γ.findProcedure? st.frame.proc = some p ∧ p.body = some st.frame.body) ∧
  ∀ post ∈ st.ensures, ErasedNoTest (Cx Γ) post.cond

/-- An expression that the pass's check accepts (`erasedNoTest`) has an erasure that reads only
`NotTest` names. -/
theorem erasedNoTest_sound {Γ : UnorderedProgram} {e : Expr} (h : erasedNoTest Γ e = true) :
    ErasedNoTest (Cx Γ) e := fun x hx => by
  have h' := List.all_eq_true.1 h x (by rwa [HeapExplicit.ctx_sfReads] at hx)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h'
  exact notTest_of h'

/-- The postconditions and the commands of a program that the pass's check accepts
(`checksNoTest`) have erasures that read only `NotTest` names. -/
theorem checksNoTest_sound {Γ : UnorderedProgram} (h : checksNoTest Γ = true) :
    ∀ p ∈ Γ.procedures, (∀ post ∈ p.ensures, ErasedNoTest (Cx Γ) post.cond) ∧
      ∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e ∈ c.exprs,
        ErasedNoTest (Cx Γ) e := fun p hp => by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ List.all_eq_true.1 h p hp
  refine ⟨fun post hpost => erasedNoTest_sound (List.all_eq_true.1 h1 post hpost),
    fun b hb lb hlb c hcm e he => erasedNoTest_sound ?_⟩
  rw [hb, Option.all_some] at h2
  exact List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h2 lb hlb) c hcm) e he

section WF

variable {Γ : UnorderedProgram}

/-- The output's context checks handler tables as the input's. -/
private theorem checkHandlers_eq : Body.checkHandlers (Cx' Γ) = Body.checkHandlers (Cx Γ) := by
  rw [cx'_eq]; exact checkHandlers_procs

/-- A lowered body has a well-formed handler table when the body has. -/
theorem checkHandlers_lower {b : Body} (hfree : LabelsFree b)
    (h : b.checkHandlers (Cx Γ) = .ok ()) : (lowerBody Γ b).checkHandlers (Cx' Γ) = .ok () := by
  rw [checkHandlers_eq]
  cases hv : b.hasVirtualCall with
  | false => rw [lowerBody_of_not Γ hv]; exact h
  | true =>
    obtain ⟨hlab, hcov⟩ := lowerBody_labels Γ hv hfree
    rw [HeapExplicit.checkHandlers_iff] at h ⊢
    intro h' hh'
    obtain ⟨h₀, hh₀, ht, hct, hcv⟩ := hcov h' hh'
    obtain ⟨h1, h2, h3⟩ := h h₀ hh₀
    simp only [List.contains_iff_mem] at h1 h2 ⊢
    exact ⟨ht ▸ hlab _ h1, fun l hl => (hcv l hl).elim (fun h => hlab _ (h2 l h)) id,
      fun t ht' => h3 t (hct ▸ ht')⟩

/-- The variables a body declares. -/
private theorem declared_eq (b : Body) :
    b.declared = b.cfg.blocks.flatMap fun lb => lb.2.cmds.flatMap IRCmd.declared := rfl

/-- The declarations kill virtual calls and the commands the pass makes. -/
private theorem kills_declared : Kills IRCmd.declared :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ c hc => by rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl⟩

/-- The variables a lowered body declares: the test variable, then the body's. -/
theorem lowerBody_declared {b : Body} (hv : b.hasVirtualCall = true) (hfree : LabelsFree b) :
    (lowerBody Γ b).declared = testId :: b.declared := by
  rw [declared_eq, declared_eq, lowerBody_flatMap _ kills_declared Γ hv hfree]
  rfl

end WF

/-- **`LowerDispatch` over-approximates its input.** For a program of the premises (`SimCtx`):
from the same initial environment (the input's gate is `params` extended with the name of the
test variable), every run of the input from an entry (`FramePre`) has a run of the output from
the lowered entry (`lowerFrame`), event by event up to the stores of the conditions
(`HeapExplicit.heapTraceRel`), and a run that ends has one that ends in a store that agrees with
the input's wherever the input's is defined (`EnvStoreAgree`); the initial environment is well
formed for the output. -/
theorem lowerDispatch_overapproximates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (hc : SimCtx Γ) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen HeapExplicit.heapTraceRel (· = ·) EnvStoreAgree
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex (.unordered Γ'))
      (lowerFrame Γ) (FramePre Γ) (params.extend [testVar]) params := by
  obtain ⟨rfl, hck, hnt⟩ := run_eq hrun
  obtain ⟨hcp, hbp⟩ := UnorderedProgram.computationBinderRefusal?_none hnt
  replace hc : RunCtx Γ :=
    { hc with
      constrPure := hcp, bodiesPure := hbp, checksNoTest := (checksNoTest_sound hck),
      sfNoTest := run_sfNoTest hrun }
  intro st st' hT hfp ρ₀ ρ₀' hρ hwf
  subst hρ
  obtain ⟨⟨p, hpf, hpb⟩, hposts⟩ := hfp
  have hp := List.mem_of_find?_eq_some hpf
  simp only [lowerFrame] at hT
  cases hT
  have hfl := hc.labels p hp _ hpb
  -- the input binds no test variable
  have hfree : ρ₀.store testId = none := by
    refine Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_
    have hne : testId ≠ entryHeapVar := fun h => by
      simp [testId, ident, testVar, entryHeapVar] at h
    exact hwf.reservedFresh testId hne (by simp [hv]) testVar (List.mem_append_left _ (.head _))
      (by simp [testId, ident, List.isPrefixOf_iff_prefix])
  -- the frames
  let b' := lowerBody Γ st.frame.body
  let s₀ : CState := (CState.init ρ₀ (entryHeap ρ₀.factory ρ₀.store))
  have hq : st.frame.procOf (Cx Γ) = p := Frame.procOf_eq hpf hpb
  have hq' : ({ st.frame with body := b' } : Frame).procOf (Cx' Γ) = lowerProc Γ p :=
    Frame.procOf_eq (Γ := Cx' Γ) (by rw [findProcedure_eq]; exact congrArg _ hpf)
      (by simp [b', lowerProc, hpb])
  obtain ⟨hE, hX, hV⟩ := hc.checks_eq hp
  let fr := st.frame.toFr (Cx Γ)
  let fr' := ({ st.frame with body := b' } : Frame).toFr (Cx' Γ)
  have hfr : FrRel Γ st.frame.body.hasVirtualCall fr fr' :=
    hc.frRel hp hpb rfl rfl rfl (by show procVars _ _ = _; rw [hq])
      (by show procVars _ _ = _; rw [hq']) (by show exitChecks _ _ = _; rw [hq])
      (by show exitChecks _ _ = _; rw [hq'])
  obtain ⟨s₀', hr₀, hst₀⟩ := hc.start (b := st.frame.body) (fr' := fr') rfl
    (by show (procVars _ _).lookup _ = none; rw [hq', hV]; exact hc.vars_lookup hp)
    (s₀ := s₀) rfl hfree
  have key : ∀ c τ, ReflTransTrace (StepCortex (Cx Γ) (EvalIRCmd (Cx Γ)))
      (.atBlock (fr.cfg (Cx Γ)) st.frame.body.cfg.entry s₀) τ c →
      ∃ c' τ', ReflTransTrace (Step' Γ) (.atBlock (fr'.cfg (Cx' Γ)) b'.cfg.entry s₀) τ' c' ∧
        InoutArgs.EvRel τ τ' ∧ CfgRel Γ st.frame.body.hasVirtualCall fr fr' c c' :=
    fun c τ htr => hc.trace_sim htr _ _ _ hfr rfl _ ⟨rfl, s₀', hr₀, hst₀⟩
  have hE' : entryChecks (Cx' Γ) (({ st.frame with body := b' } : Frame).procOf (Cx' Γ)) =
      entryChecks (Cx Γ) (st.frame.procOf (Cx Γ)) := by rw [hq', hq, hE]
  have hrun : ∀ {τ d}, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ d →
      ∃ d' τ', (EventLang.cortex (.unordered (lowerProg Γ))).traceStar
        ((EventLang.cortex (.unordered (lowerProg Γ))).stmtCfg
          { st with frame := { st.frame with body := b' } } ρ₀) τ' d' ∧
        InoutArgs.EvRel τ τ' ∧ ∀ ρ, d = .done ρ → ∃ ρ', d' = .done ρ' ∧ EnvStoreAgree ρ ρ' := by
    intro τ d htr
    rcases StepProc.run_cases htr with ⟨c, rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
    · rcases cortex_entryCfg_split h' with ⟨cs₁, cs₂, hcs, rfl, rfl⟩ | ⟨τ₂, rfl, h₂⟩
      · have hsteps := assumes_steps (Γ := Cx' Γ) (cfg := fr'.cfg (Cx' Γ))
          (t := b'.cfg.entry) (tr := .jump b'.cfg.entry) (s := s₀) (rest := cs₂.map .cmd) rfl cs₁
          fun c h => entryChecks_assume (Γ := Cx' Γ)
            (p := ({ st.frame with body := b' } : Frame).procOf (Cx' Γ))
            (by rw [hE', hcs]; exact List.mem_append_left _ h)
        refine ⟨_, stateCheckEvents (Cx' Γ) cs₁ s₀, StepProc.run_running (c' := .inBlock
          (fr'.cfg (Cx' Γ)) b'.cfg.entry (cs₂.map .cmd) (.jump b'.cfg.entry) s₀) ?_, ?_,
          fun _ h => nomatch h⟩
        · show ReflTransTrace _ (CConfig.inBlock _ _ ((entryChecks (Cx' Γ) _).map .cmd) _ _) _ _
          rw [hE', hcs, List.map_append]
          exact hsteps
        · rw [stateCheckEvents_eq]; exact InoutArgs.EvRel.refl _
      · obtain ⟨c', τ', htr', hrel, -⟩ := key _ _ h₂
        have hr := cortex_entryCfg_run (st := { st.frame with body := b' }) htr'
        rw [hE', stateCheckEvents_eq] at hr
        exact ⟨_, _, StepProc.run_running hr, (InoutArgs.EvRel.refl _).append hrel,
          fun _ h => nomatch h⟩
    · rcases cortex_entryCfg_split h' with ⟨cs₁, cs₂, -, -, h⟩ | ⟨τ₂, rfl, h₂⟩
      · cases h
      obtain ⟨c', τ', htr', hrel, hcfg⟩ := key _ _ h₂
      cases c' <;> simp only [CfgRel] at hcfg
      have hr := cortex_entryCfg_run (st := { st.frame with body := b' }) htr'
      rw [hE', stateCheckEvents_eq] at hr
      refine ⟨_, _, StepProc.run_done hr,
        ((InoutArgs.EvRel.refl _).append hrel).append
          (ensures_rel hposts hcfg), fun _ h => ?_⟩
      cases h
      refine ⟨_, rfl, fun y hy => ?_⟩
      have hd : (s.env.store y).isSome := by simpa [SemanticStore.varsDefined] using hy
      by_cases hyt : y = testId
      · subst hyt; rw [hcfg.free] at hd; cases hd
      · exact (hcfg.agree y hyt).symm
  have hterm : ∀ ρ' τ, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ (.done ρ') →
      ∃ ρ'' τ', (EventLang.cortex (.unordered (lowerProg Γ))).traceStar
        ((EventLang.cortex (.unordered (lowerProg Γ))).stmtCfg
          { st with frame := { st.frame with body := b' } } ρ₀) τ' (.done ρ'') ∧
        EnvStoreAgree ρ' ρ'' ∧ HeapExplicit.heapTraceRel τ τ' := by
    intro ρ' τ htr
    obtain ⟨d', τ', htr', hrel, hd⟩ := hrun htr
    obtain ⟨ρ'', rfl, hag⟩ := hd ρ' rfl
    exact ⟨ρ'', τ', htr', hag, hrel.heapTraceRel⟩
  refine ⟨fun cfg τ htr => (hrun htr).elim fun d' ⟨τ', h1, h2, _⟩ =>
    ⟨d', τ', h1, h2.heapTraceRel⟩, hterm, fun _ ρ' τ htr => hterm ρ' τ htr, ?_⟩
  exact
    { toWellFormedSemanticEval := hwf.toWellFormedSemanticEval
      storeWellDefined := hwf.storeWellDefined
      refTag := by
        show RefTagModel (Cx' Γ) _
        rw [cx'_eq]; exact refTag_procs hc.arrayTysKept hwf.refTag
      heapApi := by
        show HeapApiModel (Cx' Γ) _
        rw [cx'_eq]; exact heapApi_procs hc.arrayTysKept hwf.heapApi
      procsWF := fun q' hq' c' hc' => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
        cases hqb : q.body with
        | none => simp [lowerProc, hqb] at hc'
        | some c =>
          simp only [lowerProc, hqb, Option.map_some, Option.some.injEq] at hc'
          subst hc'
          obtain ⟨hi, ho, hch⟩ := hwf.procsWF q hq c hqb
          exact ⟨hi, ho, checkHandlers_lower (hc.labels q hq c hqb) hch⟩
      entryHandlers := checkHandlers_lower hfl hwf.entryHandlers
      entryReadsDefined := fun x hx hnd => by
        show (ρ₀.store x).isSome
        cases hv : st.frame.body.hasVirtualCall with
        | false =>
          rw [lowerBody_of_not Γ hv] at hx hnd
          exact hwf.entryReadsDefined x hx hnd
        | true =>
          change x ∉ (lowerBody Γ st.frame.body).declared at hnd
          rw [lowerBody_declared hv hfl] at hnd
          rcases lowerBody_used Γ hfl (hc.receivers p hp _ hpb) x hx with hx | rfl
          · exact hwf.entryReadsDefined x hx fun h => hnd (.tail _ h)
          · exact absurd (.head _) hnd
      entryDeclaredUndefined := fun x hx => by
        cases hv : st.frame.body.hasVirtualCall with
        | false =>
          rw [lowerBody_of_not Γ hv] at hx
          exact hwf.entryDeclaredUndefined x hx
        | true =>
          change x ∈ (lowerBody Γ st.frame.body).declared at hx
          rw [lowerBody_declared hv hfl] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hfree
          · exact hwf.entryDeclaredUndefined x hx
      globalsTyped := fun xt hxt v hv => by
        show HasVal.valueOfTy (P := Core.Expression) ρ₀.factory v (eraseTy (Cx' Γ) xt.2)
        rw [eraseTy_eq]
        exact hwf.globalsTyped xt hxt v hv
      paramsTyped := fun q' hq' xt hxt v hv => by
        obtain ⟨q, hq, rfl⟩ :=
          Option.map_eq_some_iff.1 ((findProcedure_eq (Γ := Γ) _).symm.trans hq')
        show HasVal.valueOfTy (P := Core.Expression) ρ₀.factory v (eraseTy (Cx' Γ) xt.2)
        rw [eraseTy_eq]
        exact hwf.paramsTyped q hq xt hxt v hv
      inputsBound := Frame.inputsBound_of (st := st.frame) rfl (fun q' hq' => by
        obtain ⟨q, hq, rfl⟩ :=
          Option.map_eq_some_iff.1 ((findProcedure_eq (Γ := Γ) _).symm.trans hq')
        exact ⟨q, hq, rfl⟩) (fun _ h => h) hwf.inputsBound
      entryHeap := hwf.entryHeap
      entryRefsBound := fun q' hq' hin x hx => by
        obtain ⟨q, hq, rfl⟩ :=
          Option.map_eq_some_iff.1 ((findProcedure_eq (Γ := Γ) _).symm.trans hq')
        have hr : refInputs (Cx' Γ) (lowerProc Γ q) = refInputs (Cx Γ) q := by
          simp only [refInputs, safeMono?, eraseTy_eq]; rfl
        have hx' : x ∈ refInputs (Cx' Γ) (lowerProc Γ q) := hx
        rw [hr] at hx'
        exact hwf.entryRefsBound q hq hin x hx'
      reservedFresh := fun n hn hs pr hpr =>
        hwf.reservedFresh n hn hs pr (List.mem_append_right _ hpr) }

end -- public section

end Cortex.LowerDispatch
