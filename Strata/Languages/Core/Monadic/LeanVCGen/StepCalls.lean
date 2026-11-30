/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.CallContracts
public import Strata.Languages.Core.Monadic.LeanVCGen.StepLoops
public import Strata.DL.Imperative.Monadic.CompositionalEquiv

/-! # Calls of the machine read through the procedures' meaning

The machine runs a call in body mode by pushing a frame for the callee and stepping its body. A
callee that is recursive or has a loop cannot be stepped through by the VC generator, so the
`lean-step` instance reads such a call through the procedures' meaning `callMeaning` of the
compositional semantics, whose Core contracts `MeetsContracts` describes (`CallContracts`):

- `wp_mrun_call`: from a machine state whose active command is a call, the machine run meets a
  postcondition when the call's meaning `callMeaning` does, followed by the delivery of the call's
  events to the caller completed by the call's final store and the machine run from there. The
  machine reproduces every finished result of `callMeaning` (`callOK_callMeaning`), and a finished
  machine run is a finished run of the compositional meaning of the machine state, which runs the
  call's meaning first (`CMm_of_iterFuel`, `CMm_call_none`); so the machine diverges whenever the
  call's meaning does, which divergence-allowing postconditions accept.
- `wp_until_call`: the same reading for the machine run up to the next cut (`iterUntil`), when no
  machine state with call frames is a cut. That run is a runner below every non-empty stack of
  frames (`kruns_iterUntil`), so it reproduces every finished result of `callMeaning`
  (`callOKK_callMeaning`); when the call's meaning diverges, so does the machine run, and the
  postcondition `untilPost` of the run up to the next cut constrains only runs that end.
- `stepCert_of_contracts`: `compCert_of_contracts` for the machine run, the procedures' contracts
  proved as there.

Key theorems: `wp_mrun_call`, `kruns_iterUntil`, `wp_until_call`, `stepCert_of_contracts`.
-/

namespace Core.Monadic.LeanVCGen

open Imperative Imperative.Monadic Strata.Semantics.Monadic

public section

/-- A structured configuration with an active command has not finished. -/
private theorem MConfig.nonFinal_of_active (c : MConfig Expression Ref Command) {x}
    (h : c.active = some x) : c.NonFinal := by
  refine ⟨fun _ e => ?_, fun _ _ e => ?_⟩ <;> subst e <;> cases h

/-- A structured step at a configuration whose active command is a call whose instantiated
    callee, if any, is not opaque, in body mode, returns the call. -/
private theorem MConfig.step_active_call (π : String → Option Core.Procedure) (sc : String) :
    ∀ (c : MConfig Expression Ref Command) {n tyArgs args md ρ},
      c.active = some (.call n tyArgs args md, ρ) →
      ((Calls.typeInstantiatedCallee π n tyArgs).all fun p => !p.body.isOpaque) = true →
      MConfig.step Ref π .body sc c = pure (.call n tyArgs args md ρ)
  | .stmt (.cmd _) _, _, _, _, _, _, h, hno => by
    cases h
    simp only [MConfig.step, cmdStep]
    split
    · rename_i p hp
      rw [hp, Option.all_some, Bool.not_eq_true'] at hno
      rw [hno]
      rfl
    · rfl
  | .seq inner ss, n, tyArgs, args, md, ρ, h, hno => by
    rw [MConfig.step_seq Ref π .body sc inner ss (MConfig.nonFinal_of_active inner h),
      step_active_call π sc inner h hno]
    rfl
  | .block lbl σp inner, n, tyArgs, args, md, ρ, h, hno => by
    rw [MConfig.step_block Ref π .body sc lbl σp inner (MConfig.nonFinal_of_active inner h),
      step_active_call π sc inner h hno]
    rfl
  | .stmt (.block ..) _, _, _, _, _, _, h, _ | .stmt (.ite ..) _, _, _, _, _, _, h, _
  | .stmt (.loop ..) _, _, _, _, _, _, h, _ | .stmt (.exit ..) _, _, _, _, _, _, h, _
  | .stmt (.typeDecl ..) _, _, _, _, _, _, h, _ | .stmts .. , _, _, _, _, _, h, _
  | .terminal _, _, _, _, _, _, h, _ | .exiting .., _, _, _, _, _, h, _ => by cases h

/-- A step of either kind at a configuration whose active command is a call whose instantiated
    callee, if any, is not opaque, in body mode, returns the call. -/
private theorem MAnyConfig.step_active_call (π : String → Option Core.Procedure) (sc : String)
    (c : MAnyConfig Expression Ref Command) {n tyArgs args md ρ}
    (h : c.active = some (.call n tyArgs args md, ρ))
    (hno : ((Calls.typeInstantiatedCallee π n tyArgs).all fun p => !p.body.isOpaque) = true) :
    MAnyConfig.step Ref π .body sc c = pure (.call n tyArgs args md ρ) := by
  rcases c with c | ⟨_ | ⟨_, _, _ | ⟨c, _⟩, _, _⟩ | _⟩
  · simp only [MAnyConfig.step, MConfig.step_active_call π sc c h hno]
    rfl
  all_goals cases h
  simp only [MAnyConfig.step, MCFGConfig.step, cmdStep]
  split
  · rename_i p hp
    rw [hp, Option.all_some, Bool.not_eq_true'] at hno
    rw [hno]
    rfl
  · rfl

/-- A configuration with an active command has not finished. -/
private theorem MAnyConfig.nonFinal_of_active (c : MAnyConfig Expression Ref Command) {x}
    (h : c.active = some x) : c.NonFinal := by
  rcases c with c | c
  · exact MConfig.nonFinal_of_active c h
  · intro _ e; subst e; cases h

/-- When the meaning of the active call diverges, so does the compositional meaning of the
    machine state. -/
private theorem CMm_call_none (π : String → Option Core.Procedure) (chk : Ref.Event → Bool)
    (F : List (Frame Expression Ref Core.Procedure.Header)) (sc : String)
    (cur : MAnyConfig Expression Ref Command) {n tyArgs args md ρ}
    (hact : cur.active = some (.call n tyArgs args md, ρ))
    (hno : ((Calls.typeInstantiatedCallee π n tyArgs).all fun p => !p.body.isOpaque) = true)
    (s : MState Expression Ref)
    (h : callMeaning Ref π .body chk (n, tyArgs) args md ρ s = none) :
    CMm Ref π .body chk (callMeaning Ref π .body chk) ⟨F, sc, cur⟩ s = none := by
  simp only [CMm]
  rw [CM_eq Ref π .body chk (callMeaning Ref π .body chk) F sc cur,
    cany_step Ref π .body chk _ _ _ _ _ (MAnyConfig.nonFinal_of_active cur hact),
    MAnyConfig.step_active_call π sc cur hact hno]
  simp only [pure_bind, stepKAny, M.bind_apply, h]

/-- **A call read through the procedures' meaning.** From a machine state whose active command is
    the call of `n` at the type arguments `tyArgs`, whose instantiated callee, if any, is not
    opaque, the machine run meets `post` and `E` when the call's meaning does, followed by
    the delivery of its events `r.2` to the caller completed by its final store `r.1`, and the
    machine run from there; divergence must be allowed. -/
theorem wp_mrun_call (π : String → Option Core.Procedure) (chk : Ref.Event → Bool)
    (F : List (Frame Expression Ref Core.Procedure.Header)) (sc : String)
    (cur : MAnyConfig Expression Ref Command) {n : String} {tyArgs : Option (List Expression.Ty)}
    {args : List (CallArg Expression)} {md : MetaData Expression} {ρ : REnv Expression Ref}
    (hact : cur.active = some (.call n tyArgs args md, ρ))
    (hno : ((Calls.typeInstantiatedCallee π n tyArgs).all fun p => !p.body.isOpaque) = true)
    {post : Outcome Expression Ref → MState Expression Ref → Prop}
    {E : EPost (MState Expression Ref) PEmpty Ref.Event} (hdv : E.2 ⟨⟩) {s : MState Expression Ref}
    (h : wp (callMeaning Ref π .body chk (n, tyArgs) args md ρ) (fun r s' =>
      wp (deliver Ref chk r.2 ⟨F, sc, cur.plug { ρ with store := r.1 }⟩ >>=
        mrun Ref π .body chk) post E s') E s) :
    wp (mrun Ref π .body chk ⟨F, sc, cur⟩) post E s := by
  have hrun : mrun Ref π .body chk ⟨F, sc, cur⟩ =
      Machine.push Ref π ⟨F, sc, cur⟩ n tyArgs args md ρ >>= iterK Ref π .body chk := by
    rw [mrun_nonFinal Ref π .body chk F sc cur (MAnyConfig.nonFinal_of_active cur hact),
      MAnyConfig.step_active_call π sc cur hact hno, pure_bind]
  unfold wp at h ⊢
  rcases hc : callMeaning Ref π .body chk (n, tyArgs) args md ρ s with _ | ⟨_ | ⟨σ', evs⟩, s1⟩ <;>
    rw [hc] at h
  · rcases hm : mrun Ref π .body chk ⟨F, sc, cur⟩ s with _ | r
    · exact hdv
    · obtain ⟨N, hN⟩ := (iter_eq_some_iff _ _ s r).1 hm
      have := CMm_of_iterFuel Ref π .body chk N _ s r hN
      rw [CMm_call_none π chk F sc cur hact hno s hc] at this
      cases this
  · have hl := callOK_callMeaning Ref π .body chk (n, tyArgs) args md ρ s _ hc ⟨F, sc, cur⟩ hact
    rw [hrun]
    simp only [CallLands, CallReaches] at hl
    rw [hl]
    exact h
  · have hl := callOK_callMeaning Ref π .body chk (n, tyArgs) args md ρ s _ hc ⟨F, sc, cur⟩ hact
    rw [hrun]
    simp only [CallLands, CallReaches] at hl
    rw [hl]
    exact h

/-- The machine run up to a cut is a runner below every non-empty stack of frames, when no
    machine state with call frames is a cut. -/
theorem kruns_iterUntil (π : String → Option Core.Procedure) (chk : Ref.Event → Bool)
    (cut : Machine Expression Ref Core.Procedure.Header → Bool)
    (hcut : ∀ m : Machine Expression Ref Core.Procedure.Header, m.frames ≠ [] → cut m = false)
    (fr : Frame Expression Ref Core.Procedure.Header)
    (F : List (Frame Expression Ref Core.Procedure.Header)) :
    KRuns Ref π .body chk (iterUntil (Machine.step Ref π .body chk) cut) Sum.inr (fr :: F) := by
  intro p sc cur
  funext s
  have hc := hcut ⟨setPend (fr :: F) p, sc, cur⟩ (by simp [setPend])
  rw [iterUntil_unfold, hc, M.bind_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases Machine.step Ref π .body chk _ s with _ | ⟨_ | (_ | _), _⟩ <;> rfl

/-- **A call read through the procedures' meaning, up to the next cut.** From a machine state
    whose active command is the call of `n` at the type arguments `tyArgs`, whose instantiated
    callee, if any, is not opaque, and that is not a cut, the run up to the next cut meets
    `untilPost` when the call's meaning does, followed by the delivery of its events `r.2` to the
    caller completed by its final store `r.1`, and the run up to the next cut from there; no
    machine state with call frames is a cut, and divergence must be allowed. When the call's
    meaning diverges, so does the machine run from the state, so `untilPost` holds of every result
    of the run up to the next cut. -/
theorem wp_until_call (π : String → Option Core.Procedure) (chk : Ref.Event → Bool)
    (cut : Machine Expression Ref Core.Procedure.Header → Bool)
    (hcut : ∀ m : Machine Expression Ref Core.Procedure.Header, m.frames ≠ [] → cut m = false)
    (F : List (Frame Expression Ref Core.Procedure.Header)) (sc : String)
    (cur : MAnyConfig Expression Ref Command) {n : String} {tyArgs : Option (List Expression.Ty)}
    {args : List (CallArg Expression)} {md : MetaData Expression} {ρ : REnv Expression Ref}
    (hact : cur.active = some (.call n tyArgs args md, ρ))
    (hno : ((Calls.typeInstantiatedCallee π n tyArgs).all fun p => !p.body.isOpaque) = true) (hnc : cut ⟨F, sc, cur⟩ = false)
    {J : Machine Expression Ref Core.Procedure.Header → MState Expression Ref → Prop}
    {post : Outcome Expression Ref → MState Expression Ref → Prop}
    {E : EPost (MState Expression Ref) PEmpty Ref.Event} (hdv : E.2 ⟨⟩) {s : MState Expression Ref}
    (h : wp (callMeaning Ref π .body chk (n, tyArgs) args md ρ) (fun r s' =>
      wp (deliver Ref chk r.2 ⟨F, sc, cur.plug { ρ with store := r.1 }⟩ >>=
        iterUntil (Machine.step Ref π .body chk) cut)
        (untilPost (Machine.step Ref π .body chk) J post) E s') E s) :
    wp (iterUntil (Machine.step Ref π .body chk) cut ⟨F, sc, cur⟩)
      (untilPost (Machine.step Ref π .body chk) J post) E s := by
  have hrun : iterUntil (Machine.step Ref π .body chk) cut ⟨F, sc, cur⟩ =
      Machine.push Ref π ⟨F, sc, cur⟩ n tyArgs args md ρ >>=
        iterKr Ref (iterUntil (Machine.step Ref π .body chk) cut) Sum.inr := by
    funext s
    rw [iterUntil_unfold, hnc, M.bind_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Machine.step_nonFinal Ref π .body chk _ (MAnyConfig.nonFinal_of_active cur hact)]
    simp only [Machine.advance, MAnyConfig.step_active_call π sc cur hact hno, pure_bind,
      Machine.afterStep]
    rcases Machine.push Ref π ⟨F, sc, cur⟩ n tyArgs args md ρ s with _ | ⟨_ | (_ | _), _⟩ <;> rfl
  unfold wp at h ⊢
  rcases hc : callMeaning Ref π .body chk (n, tyArgs) args md ρ s with _ | ⟨_ | ⟨σ', evs⟩, s1⟩ <;>
    rw [hc] at h
  · have hno : ∀ r, iter (Machine.step Ref π .body chk) ⟨F, sc, cur⟩ s = some r → False := by
      intro r hm
      obtain ⟨N, hN⟩ := (iter_eq_some_iff _ _ s r).1 hm
      have := CMm_of_iterFuel Ref π .body chk N _ s r hN
      rw [CMm_call_none π chk F sc cur hact hno s hc] at this
      cases this
    have hi := iter_eq_iterUntil_bind (Machine.step Ref π .body chk) cut ⟨F, sc, cur⟩ s
    rw [M.bind_apply] at hi
    rcases hu : iterUntil (Machine.step Ref π .body chk) cut ⟨F, sc, cur⟩ s with
      _ | ⟨_ | (c | b), s'⟩ <;> rw [hu] at hi
    · exact hdv
    · exact (hno _ hi).elim
    · simp only [untilPost, iterAfter] at hi ⊢
      intro hs
      rcases hc' : iter (Machine.step Ref π .body chk) c s' with _ | r <;> rw [hc'] at hs hi
      · cases hs
      · exact (hno r hi).elim
    · exact (hno _ hi).elim
  all_goals
    have hl := callOKK_callMeaning Ref π .body chk (kruns_iterUntil π chk cut hcut)
      (n, tyArgs) args md ρ s _ hc ⟨F, sc, cur⟩ hact
    rw [hrun]
    simp only [CallLandsK, CallReachesK] at hl
    rw [hl]
    exact h

/-- **Contracts ⇒ certificate, on the machine.** `compCert_of_contracts` for the `lean-step`
    certificate: the procedures' contracts are proved as there (`hstep`), and the machine run of
    `q`'s verification from every entry environment, with the procedures' meaning meeting the
    contracts, does not fail a check (`hmain`). -/
theorem stepCert_of_contracts {p : Program} {q : String} {a : Imperative.AssertId Expression}
    (S : List CallKey)
    (hstep : ∀ wd : (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)).World,
      ∀ D, MeetsContracts p (p.factoryBeforeProcedure q)
        (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd) S D →
      MeetsContracts p (p.factoryBeforeProcedure q)
        (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd) S
        (callStep Ref p.findProcByString? .body
          (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd) D))
    (hmain : ∀ proc, p.findProcByString? q = some proc →
      ∀ (params : Core.Logic.InitEnvWFParams) (ρ₀ : Imperative.Env Expression)
        (wd : (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)).World)
        (ω : Oracle Expression Ref),
        Core.Specification.ProcEntryEnv params q p proc ρ₀ →
        MeetsContracts p (p.factoryBeforeProcedure q)
          (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd) S
          (callMeaning Ref p.findProcByString? .body
            (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd)) →
        wp (verifyProcedure p .body
              (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd)
              q ρ₀)
          (fun _ _ => True) EPost.noFail (MState.init ω)) :
    StepCert p q a :=
  fun proc hp params ρ₀ wd ω h =>
    hmain proc hp params ρ₀ wd ω h (meetsContracts_callMeaning (hstep wd))

end -- public section

end Core.Monadic.LeanVCGen
