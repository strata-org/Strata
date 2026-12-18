/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Locality
public import Strata.DL.Imperative.Monadic.StepSound

/-! # Step-level completeness of the monadic semantics

On the reference runtime, every step of the reference relations is produced by the
corresponding monadic step from any state, once the oracle is extended at the visits the step
makes (`CanReach`). Extensions for consecutive computations combine, by oracle locality.

Key definitions: `Oracle.setValue`, `Oracle.setBranch`, `CanReach`. Key theorems:
`CanReach.bind`, `baseStep_complete`, `cmdStep_complete`,
`MConfig.step_complete`, `MCFGConfig.step_complete`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u

variable {P : PureExpr.{u}} [HasBool P] [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty]

/-- The oracle `ω` with the value `w` at the `n`-th visit of `site`. -/
@[expose] def Oracle.setValue (ω : Oracle P (Runtime.ofPure P)) (site : Site P) (n : Nat)
    (w : (Runtime.ofPure P).Val) : Oracle P (Runtime.ofPure P) :=
  { ω with value := fun t k => if t = site ∧ k = n then w else ω.value t k }

/-- The oracle `ω` with the branch `b` at the `n`-th visit of `site`. -/
@[expose] def Oracle.setBranch (ω : Oracle P (Runtime.ofPure P)) (site : Site P) (n : Nat)
    (b : Bool) : Oracle P (Runtime.ofPure P) :=
  { ω with branch := fun t k => if t = site ∧ k = n then b else ω.branch t k }

/-- `c` returns `r` and ends in `s'` from `s` with some oracle that agrees with `s`'s below the
    visit counts of `s`. -/
@[expose] def CanReach {α : Type u} (c : MachM (Runtime.ofPure P) α) (s : MState P (Runtime.ofPure
    P))
    (r : Except (Exit PEmpty.{u + 1} (Event P)) α) (s' : MState P (Runtime.ofPure P)) : Prop :=
  ∃ ω, MState.AgreeBelow s.visits s (s.withOracle ω) ∧ c (s.withOracle ω) = some (r, s')

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Replacing a state's oracle by its own oracle leaves the state unchanged. -/
theorem MState.withOracle_self (s : MState P (Runtime.ofPure P)) : s.withOracle s.oracle = s := rfl

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A computation that returns `r` and ends in `s'` from `s` itself can reach them. -/
theorem CanReach.of_eq {α : Type u} {c : MachM (Runtime.ofPure P) α}
    {s : MState P (Runtime.ofPure P)} {r} {s'} (h : c s = some (r, s')) : CanReach c s r s' :=
  ⟨s.oracle, ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩, h⟩

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Reachability composes along a bind of a local computation. -/
theorem CanReach.bind {α β : Type u} {c : MachM (Runtime.ofPure P) α}
    {k : α → MachM (Runtime.ofPure P) β} (hc : Local c) {s s₁ s₂ : MState P (Runtime.ofPure P)}
    {a : α} {r} (h₁ : CanReach c s (.ok a) s₁) (h₂ : CanReach (k a) s₁ r s₂) :
    CanReach (c >>= k) s r s₂ := by
  obtain ⟨ω₁, hag₁, hc₁⟩ := h₁
  obtain ⟨ω₂, hag₂, hk₂⟩ := h₂
  obtain ⟨hmono, horc, hcong⟩ := hc _ _ _ hc₁
  have hag : MState.AgreeBelow s₁.visits (s.withOracle ω₁) (s.withOracle ω₂) :=
    ⟨rfl, rfl, fun site n hn => horc ▸ hag₂.2.2 site n hn⟩
  refine ⟨ω₂, ⟨rfl, rfl, fun site n hn => ?_⟩, ?_⟩
  · have h1 := hag.2.2 site n (Nat.lt_of_lt_of_le hn (hmono site))
    have h2 := hag₁.2.2 site n hn
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · rw [M.bind_apply, hcong _ hag]
    exact hk₂

omit [HasFvar P] in
/-- Setting the oracle at the next visit of a site keeps it below the visit counts. -/
private theorem agreeBelow_setValue (s : MState P (Runtime.ofPure P)) (site : Site P)
    (w : (Runtime.ofPure P).Val) :
    MState.AgreeBelow s.visits s (s.withOracle (s.oracle.setValue site (s.visits site) w)) :=
  ⟨rfl, rfl, fun t k hk => ⟨by
    simp only [MState.withOracle, Oracle.setValue]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; omega
    · rfl, rfl⟩⟩

omit [HasFvar P] in
/-- Setting the branch at the next visit of a site keeps the oracle below the visit counts. -/
private theorem agreeBelow_setBranch (s : MState P (Runtime.ofPure P)) (site : Site P) (b : Bool) :
    MState.AgreeBelow s.visits s (s.withOracle (s.oracle.setBranch site (s.visits site) b)) :=
  ⟨rfl, rfl, fun t k hk => ⟨rfl, by
    simp only [MState.withOracle, Oracle.setBranch]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; omega
    · rfl⟩⟩

omit [HasFvar P] in
/-- `pick` can return any value that satisfies its test. -/
theorem pick_reach (s : MState P (Runtime.ofPure P)) (site : Site P)
    (ok : (Runtime.ofPure P).Val → Bool) (fb : Option (Runtime.ofPure P).Val)
    (w : (Runtime.ofPure P).Val) (hw : ok w = true) :
    CanReach (pick (Runtime.ofPure P) site ok fb) s (.ok w)
      ((s.withOracle (s.oracle.setValue site (s.visits site) w)).visit site) := by
  refine ⟨_, agreeBelow_setValue s site w, ?_⟩
  rw [pick_apply]
  have hv : (s.oracle.setValue site (s.visits site) w).value site (s.visits site) = w := by
    simp [Oracle.setValue]
  simp only [MState.withOracle] at hv ⊢
  simp only [hv, hw, ↓reduceIte]

omit [HasFvar P] in
/-- `pickBranch` can return any branch. -/
theorem pickBranch_reach (s : MState P (Runtime.ofPure P)) (site : Site P) (b : Bool) :
    CanReach (pickBranch (Runtime.ofPure P) site) s (.ok ⟨b⟩)
      ((s.withOracle (s.oracle.setBranch site (s.visits site) b)).visit site) := by
  refine ⟨_, agreeBelow_setBranch s site b, ?_⟩
  rw [pickBranch_apply]
  simp [MState.withOracle, Oracle.setBranch]

/-- Every `EvalCmdE` step is a base-command step of the reference runtime, from any state, with
    an extended oracle; the trace is kept. -/
theorem baseStep_complete (scope : String) {c : Cmd P} {ρ : REnv P (Runtime.ofPure P)}
    {σ' : SemanticStore P} {evs : List (Event P)} (h : EvalCmdE P ρ.factory ρ.store c σ' evs)
    (s : MState P (Runtime.ofPure P)) :
    ∃ s', CanReach (baseStep (Runtime.ofPure P) scope c ρ) s (.ok (σ', evs)) s' ∧
      s'.trace = s.trace := by
  cases h with
  | eval_init he hinit hty _ =>
    obtain ⟨hx, rfl⟩ := initState_iff.1 hinit
    refine ⟨s, CanReach.of_eq ?_, rfl⟩
    simp only [baseStep, M.bind_apply, M.ofOption_apply,
      show (Runtime.ofPure P).eval _ _ _ = _ from he, require, hx, Option.isNone_none,
      ofTy_ofPure.2 hty, Bool.and_self, ↓reduceIte]
    rfl
  | @eval_init_unconstrained _ x w _ _ ty md hinit hty _ =>
    obtain ⟨hx, rfl⟩ := initState_iff.1 hinit
    have hp := pick_reach s (.stmt scope (.cmd (.cmd (.init x ty .nondet md))))
      ((Runtime.ofPure P).ofTy ρ.factory · ty) ((Runtime.ofPure P).inhabitant ρ.factory ty) w
      (ofTy_ofPure.2 hty)
    have hr : CanReach (require (Runtime.ofPure P) (ρ.store x).isNone) s (.ok ⟨⟩) s :=
      CanReach.of_eq (by simp only [require, Option.isNone_iff_eq_none.2 hx]; rfl)
    exact ⟨_, CanReach.bind (Local.require _) hr (CanReach.bind (Local.pick _ _ _) hp
      (CanReach.of_eq rfl)), rfl⟩
  | eval_set he hupd hst _ =>
    obtain ⟨hx, rfl⟩ := updateState_iff.1 hupd
    obtain ⟨prev, ty, hp, h1, h2⟩ := hst
    refine ⟨s, CanReach.of_eq ?_, rfl⟩
    simp only [baseStep, P.toIdent?_ofIdent, M.bind_apply, M.ofOption_apply,
      show (Runtime.ofPure P).eval _ _ _ = _ from he, hp, require,
      storedTy_ofPure.2 ⟨ty, h1, h2⟩, ↓reduceIte]
    rfl
  | @eval_set_nondet _ x w _ _ md hupd hst _ =>
    obtain ⟨hx, rfl⟩ := updateState_iff.1 hupd
    obtain ⟨prev, ty, hp, h1, h2⟩ := hst
    have hpk := pick_reach s (.stmt scope (.cmd (.cmd (.set (P.ofIdent x) .nondet md))))
      ((Runtime.ofPure P).storedTy ρ.factory prev ·)
      (keepFallback (Runtime.ofPure P) ρ.factory prev) w
      (storedTy_ofPure.2 ⟨ty, h1, h2⟩)
    have hr : CanReach (M.ofOption (ρ.store x) : MachM (Runtime.ofPure P) _) s (.ok prev) s :=
      CanReach.of_eq (by simp [M.ofOption_apply, hp])
    simp only [baseStep, P.toIdent?_ofIdent]
    exact ⟨_, CanReach.bind (Local.ofOption _) hr
      (CanReach.bind (Local.pick _ _ _) hpk (CanReach.of_eq rfl)), rfl⟩
  | eval_assert => exact ⟨s, CanReach.of_eq rfl, rfl⟩
  | eval_check => exact ⟨s, CanReach.of_eq rfl, rfl⟩
  | eval_assume => exact ⟨s, CanReach.of_eq rfl, rfl⟩
  | eval_cover => exact ⟨s, CanReach.of_eq rfl, rfl⟩

omit [HasFvar P] in
/-- The havoc candidates of a call can be any values, one per output formal, from any state,
    with an extended oracle; the trace is kept. -/
theorem havocCandidates_reach (scope : String) (call : CmdExt P) :
    ∀ {xs : List P.Ident} {ws : List (Runtime.ofPure P).Val}, ws.length = xs.length →
      ∀ s : MState P (Runtime.ofPure P), ∃ s',
        CanReach (havocCandidates (Runtime.ofPure P) scope call xs) s (.ok ws) s' ∧
          s'.trace = s.trace
  | [], [], _, s => ⟨s, CanReach.of_eq rfl, rfl⟩
  | x :: _, w :: _, hl, s => by
    obtain ⟨s', hrest, ht⟩ := havocCandidates_reach scope call (Nat.succ.inj hl)
      ((s.withOracle (s.oracle.setValue (.havoc scope call x)
        (s.visits (.havoc scope call x)) w)).visit (.havoc scope call x))
    exact ⟨s', CanReach.bind (Local.pick _ _ _) (pick_reach s _ _ none w rfl)
      (CanReach.bind (Local.havocCandidates _ _ _) hrest (CanReach.of_eq rfl)), ht⟩

omit [HasFvar P] in
/-- Every `Calls.HavocVars` havoc of the output formals of an opaque callee followed by a
    `Calls.CallExit` is a run of `opaqueCall` on the reference runtime, from any state, with an
    extended oracle; the trace is kept. -/
theorem opaqueCall_complete [HasOldIdent P] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr]
    [ProcedureHeader P Hdr] (scope : String) (call : CmdExt P) {f : P.Factory}
    {σ σAO σO σ' : SemanticStore P} {p : Procedure P (CmdExt P) Hdr} {args : List (CallArg P)}
    (hhav : Calls.HavocVars f σAO (ProcedureHeader.outputParams (P := P) p.header) σO)
    (hexit : Calls.CallExit f σ p args σO σ') (s : MState P (Runtime.ofPure P)) :
    ∃ s', CanReach (opaqueCall (Runtime.ofPure P) scope call f σ p args σAO) s (.ok (σO, σ')) s' ∧
      s'.trace = s.trace := by
  obtain ⟨ws, hws⟩ := havocWith_iff.2 hhav
  obtain ⟨s', hc, ht⟩ := havocCandidates_reach scope call (havocWith_length hws) s
  refine ⟨s', CanReach.bind (Local.havocCandidates _ _ _) hc (CanReach.of_eq ?_), ht⟩
  simp only [opaqueStores, hws, Option.bind_some, callExitO_iff.2 hexit, Option.map_some,
    Option.some_or]
  rfl

section Cmd
variable [HasOldIdent P] [HasBoolOps P] [HasFvars P] {Hdr : Type}
  [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]
  (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode) (scope : String)

omit [HasBoolOps P] [ProcedureTypeInstantiation P Hdr] in
/-- Every callee entry, `Calls.HavocVars` havoc of the output formals and `Calls.CallExit`
    write-back of a call of `p` is a run of `contractCall` on the reference runtime, from any
    state, with an extended oracle; the trace is kept. -/
private theorem contractCall_complete {n : String} {tyArgs : Option (List P.Ty)}
    {args : List (CallArg P)} {md : MetaData P} {ρ : REnv P (Runtime.ofPure P)}
    {p : Procedure P (CmdExt P) Hdr} {σAO σO σ' : SemanticStore P}
    (hentry : Calls.CallEntry ρ.factory ρ.store p args σAO)
    (hhav : Calls.HavocVars ρ.factory σAO (ProcedureHeader.outputParams (P := P) p.header) σO)
    (hexit : Calls.CallExit ρ.factory ρ.store p args σO σ') (s : MState P (Runtime.ofPure P)) :
    ∃ s', CanReach (contractCall (Runtime.ofPure P) scope n tyArgs args md ρ p) s
      (.ok (.done σ' (preEvents (Runtime.ofPure P) ρ.factory σAO md p ++
        assumeEventsR (Runtime.ofPure P) ρ.factory σO (Calls.checksAtCall md p.spec.postconditions)))) s' ∧
      s'.trace = s.trace := by
  obtain ⟨s1, hh, ht⟩ := opaqueCall_complete scope (.call n tyArgs args md) hhav hexit s
  refine ⟨s1, ?_, ht⟩
  simp only [contractCall, callEntry_eq]
  exact CanReach.bind (Local.ofOption _)
    (CanReach.of_eq (by rw [callEntryO_iff.2 hentry]; rfl))
    (CanReach.bind (Local.opaqueCall _ _ _ _ _ _ _) hh (CanReach.of_eq rfl))

/-- Every step of the call mode's command relation, other than a call in body mode whose callee
    is not opaque, is a command step of the reference runtime, from any state, with an extended
    oracle; the trace is kept. -/
theorem cmdStep_complete {c : CmdExt P} {ρ : REnv P (Runtime.ofPure P)} {σ' : SemanticStore P}
    {evs : List (Event P)} (h : (mode.cmdRel π) ρ.factory ρ.store c σ' evs)
    (hnc : mode = .body → ∀ n tyArgs args md p, c = .call n tyArgs args md →
      Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = true)
    (s : MState P (Runtime.ofPure P)) :
    ∃ s', CanReach (cmdStep (Runtime.ofPure P) π mode scope c ρ) s (.ok (.done σ' evs)) s' ∧
      s'.trace = s.trace := by
  have hbase : ∀ {c : Cmd P} {σ' evs}, EvalCmdE P ρ.factory ρ.store c σ' evs →
      ∃ s', CanReach (cmdStep (Runtime.ofPure P) π mode scope (.cmd c) ρ) s
        (.ok (.done σ' evs)) s' ∧ s'.trace = s.trace := fun hc => by
    obtain ⟨s', hb, ht⟩ := baseStep_complete scope hc s
    exact ⟨s', CanReach.bind (Local.baseStep scope _ ρ) hb (CanReach.of_eq rfl), ht⟩
  cases mode with
  | body =>
    change EvalCmdExtE π _ _ _ _ _ at h
    cases h with
    | cmd_sem hc => exact hbase hc
    | call_sem hπ hno => exact nomatch hno.symm.trans (hnc rfl _ _ _ _ _ rfl hπ)
    | @call_abstract_sem _ σO n tyArgs p args _ md _ σAO hp ho hentry hhav hexit =>
      simp only [cmdStep, hp, ho, ↓reduceIte]
      exact contractCall_complete scope hentry hhav hexit s
  | contract =>
    cases h with
    | cmd_sem hc => exact hbase hc
    | @call_sem _ σO n tyArgs p args _ md _ σAO hp hentry hhav hexit =>
      simp only [cmdStep, hp]
      exact contractCall_complete scope hentry hhav hexit s

end Cmd

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Reachability is kept by mapping the result. -/
theorem CanReach.map {α β : Type u} (g : α → β) {x : MachM (Runtime.ofPure P) α}
    {s s' : MState P (Runtime.ofPure P)} {a : α} (h : CanReach x s (.ok a) s') :
    CanReach (g <$> x) s (.ok (g a)) s' := by
  obtain ⟨ω, hag, hx⟩ := h
  exact ⟨ω, hag, by rw [M.map_apply, hx]⟩

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- An exit that a computation can reach is an exit that its bind with any continuation can
    reach. -/
theorem CanReach.bind_error {α β : Type u} {c : MachM (Runtime.ofPure P) α}
    {k : α → MachM (Runtime.ofPure P) β} {s s' : MState P (Runtime.ofPure P)} {x}
    (h : CanReach c s (.error x) s') : CanReach (c >>= k) s (.error x) s' := by
  obtain ⟨ω, hag, hc⟩ := h
  exact ⟨ω, hag, by rw [M.bind_apply, hc]⟩

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- `evalBool` reads `true` from a condition that evaluates to `ttVal`. -/
private theorem evalBool_tt {ρ : REnv P (Runtime.ofPure P)} {e : P.Expr}
    (he : P.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory)) (s : MState P
        (Runtime.ofPure P)) :
    evalBool (Runtime.ofPure P) ρ e s = some (.ok ⟨true⟩, s) := by
  obtain ⟨r, hr, hm⟩ := evalBool_res ρ e s
  rw [hr]
  rcases r with x | ⟨_ | _⟩
  · exact absurd he hm.2.1
  · have hv := he.symm.trans hm
    simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at hv
    exact absurd hv (HasBool.ttVal_ne_ffVal _)
  · rfl

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- `evalBool` reads `false` from a condition that evaluates to `ffVal`. -/
private theorem evalBool_ff {ρ : REnv P (Runtime.ofPure P)} {e : P.Expr}
    (he : P.eval ρ.factory ρ.store e = some (HasBool.ffVal ρ.factory)) (s : MState P
        (Runtime.ofPure P)) :
    evalBool (Runtime.ofPure P) ρ e s = some (.ok ⟨false⟩, s) := by
  obtain ⟨r, hr, hm⟩ := evalBool_res ρ e s
  rw [hr]
  rcases r with x | ⟨_ | _⟩
  · exact absurd he hm.2.2
  · rfl
  · have hv := he.symm.trans hm
    simp only [Option.some.injEq, ↓reduceIte] at hv
    exact absurd hv.symm (HasBool.ttVal_ne_ffVal _)

section CfgStep
variable [HasOldIdent P] [HasBoolOps P] [HasFvars P] {Hdr : Type}
  [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr]
  (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode) (scope : String)

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] [ProcedureTypeInstantiation P Hdr] in
/-- A configuration that steps has not finished. -/
private theorem StepStmtE.nonFinal {EvalCmd : EvalCmdParamE P (CmdExt P) (Event P)}
    {c c' : Config P (CmdExt P)} {evs : List (Event P)} (h : StepStmtE P EvalCmd c evs c') :
    (MConfig.ofConfig c : MConfig P (Runtime.ofPure P) (CmdExt P)).NonFinal := by
  cases h <;> exact ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- Every `StepStmtE` step of the call mode's relation, other than a call in body mode whose
    callee is not opaque, is a structured-configuration step of the reference runtime, from any
    state, with an extended oracle; the trace is kept. -/
theorem MConfig.step_complete {c : Config P (CmdExt P)} {evs : List (Event P)}
    {c' : Config P (CmdExt P)} (h : StepStmtE P (mode.cmdRel π) c evs c')
    (hnc : mode = .body → ∀ n tyArgs args md ρ p, activeCmd c = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = true)
    (s : MState P (Runtime.ofPure P)) :
    ∃ s', CanReach (MConfig.step (Runtime.ofPure P) π mode scope (MConfig.ofConfig c)) s
      (.ok (.next (MConfig.ofConfig c') evs)) s' ∧ s'.trace = s.trace := by
  induction h generalizing s with
  | step_cmd hc =>
    obtain ⟨s', hr, ht⟩ := cmdStep_complete π mode scope (ρ := REnv.ofEnv _) hc
      (fun hm n tyArgs args md p he => hnc hm n tyArgs args md _ p (by subst he; rfl)) s
    exact ⟨s', CanReach.map _ hr, ht⟩
  | step_ite_true he => exact ⟨s, CanReach.of_eq (by
      simp only [MConfig.ofConfig, MConfig.step, M.bind_apply, evalBool_tt (ρ := REnv.ofEnv _) he]
      rfl), rfl⟩
  | step_ite_false he => exact ⟨s, CanReach.of_eq (by
      simp only [MConfig.ofConfig, MConfig.step, M.bind_apply, evalBool_ff (ρ := REnv.ofEnv _) he]
      rfl), rfl⟩
  | step_loop_enter he => exact ⟨s, CanReach.of_eq (by
      simp only [MConfig.ofConfig, MConfig.step, M.bind_apply, evalBool_tt (ρ := REnv.ofEnv _) he]
      rfl), rfl⟩
  | step_loop_exit he => exact ⟨s, CanReach.of_eq (by
      simp only [MConfig.ofConfig, MConfig.step, M.bind_apply, evalBool_ff (ρ := REnv.ofEnv _) he]
      rfl), rfl⟩
  | @step_ite_nondet_true tss ess md ρ =>
    exact ⟨_, CanReach.bind (Local.pickBranch _) (pickBranch_reach s _ true)
      (CanReach.of_eq rfl), rfl⟩
  | @step_ite_nondet_false tss ess md ρ =>
    exact ⟨_, CanReach.bind (Local.pickBranch _) (pickBranch_reach s _ false)
      (CanReach.of_eq rfl), rfl⟩
  | @step_loop_nondet_enter m inv body md ρ =>
    exact ⟨_, CanReach.bind (Local.pickBranch _) (pickBranch_reach s _ true)
      (CanReach.of_eq rfl), rfl⟩
  | @step_loop_nondet_exit m inv body md ρ =>
    exact ⟨_, CanReach.bind (Local.pickBranch _) (pickBranch_reach s _ false)
      (CanReach.of_eq rfl), rfl⟩
  | step_block_exit_match hl =>
    exact ⟨s, CanReach.of_eq (by simp only [MConfig.ofConfig, MConfig.step, hl, ↓reduceIte]; rfl),
      rfl⟩
  | step_block_exit_mismatch hl =>
    exact ⟨s, CanReach.of_eq (by simp only [MConfig.ofConfig, MConfig.step, hl, ↓reduceIte]; rfl),
      rfl⟩
  | @step_seq_inner inner emitted inner' ss hs ih =>
    obtain ⟨s', hr, ht⟩ := ih (fun hm n tyArgs args md ρ p => hnc hm n tyArgs args md ρ p) s
    refine ⟨s', ?_, ht⟩
    rw [MConfig.ofConfig, MConfig.step_seq _ π mode scope _ ss (StepStmtE.nonFinal hs)]
    exact CanReach.map _ hr
  | @step_block_body inner emitted inner' lbl σp hs ih =>
    obtain ⟨s', hr, ht⟩ := ih (fun hm n tyArgs args md ρ p => hnc hm n tyArgs args md ρ p) s
    refine ⟨s', ?_, ht⟩
    rw [MConfig.ofConfig, MConfig.step_block _ π mode scope lbl σp _
      (StepStmtE.nonFinal hs)]
    exact CanReach.map _ hr
  | _ => exact ⟨s, CanReach.of_eq rfl, rfl⟩

/-- Every `StepCFGE` step of the call mode's relation, other than a call in body mode whose callee
    is not opaque, is a CFG-configuration step of the reference runtime, from any state, with an
    extended oracle; the trace is kept. -/
theorem MCFGConfig.step_complete {c : CFGConfig String (CmdExt P) P} {evs : List (Event P)}
    {c' : CFGConfig String (CmdExt P) P} (h : StepCFGE P (mode.cmdRel π) c evs c')
    (hnc : mode = .body → ∀ n tyArgs args md ρ p,
      (AnyConfig.cfg c).activeCmd = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = true)
    (s : MState P (Runtime.ofPure P)) :
    ∃ s', CanReach (MCFGConfig.step (Runtime.ofPure P) π mode scope (MCFGConfig.ofConfig c)) s
      (.ok (.next (MCFGConfig.ofConfig c') evs)) s' ∧ s'.trace = s.trace := by
  cases h with
  | fetch hb =>
    exact ⟨s, CanReach.of_eq (by simp only [MCFGConfig.ofConfig, MCFGConfig.step, hb]; rfl), rfl⟩
  | step_cmd hc =>
    obtain ⟨s', hr, ht⟩ := cmdStep_complete π mode scope (ρ := REnv.ofEnv ⟨_, _⟩) hc
      (fun hm n tyArgs args md p he => hnc hm n tyArgs args md _ p (by subst he; rfl)) s
    exact ⟨s', CanReach.map _ hr, ht⟩
  | goto_true he => exact ⟨s, CanReach.of_eq (by
      simp only [MCFGConfig.ofConfig, MCFGConfig.step, M.bind_apply,
        evalBool_tt (ρ := REnv.ofEnv ⟨_, _⟩) he]
      rfl), rfl⟩
  | goto_false he => exact ⟨s, CanReach.of_eq (by
      simp only [MCFGConfig.ofConfig, MCFGConfig.step, M.bind_apply,
        evalBool_ff (ρ := REnv.ofEnv ⟨_, _⟩) he]
      rfl), rfl⟩
  | nondet_true =>
    exact ⟨_, CanReach.bind (Local.pickBranch _) (pickBranch_reach s _ true)
      (CanReach.of_eq rfl), rfl⟩
  | nondet_false =>
    exact ⟨_, CanReach.bind (Local.pickBranch _) (pickBranch_reach s _ false)
      (CanReach.of_eq rfl), rfl⟩
  | finish => exact ⟨s, CanReach.of_eq rfl, rfl⟩

/-- Every `StepAnyE` step of the call mode's relation, other than a call in body mode whose callee
    is not opaque, is a configuration step of the reference runtime, from any state, with an
    extended oracle; the trace is kept. -/
theorem MAnyConfig.step_complete {c : AnyConfig P (CmdExt P)} {evs : List (Event P)}
    {c' : AnyConfig P (CmdExt P)} (h : StepAnyE (mode.cmdRel π) c evs c')
    (hnc : mode = .body → ∀ n tyArgs args md ρ p, c.activeCmd = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = true)
    (s : MState P (Runtime.ofPure P)) :
    ∃ s', CanReach (MAnyConfig.step (Runtime.ofPure P) π mode scope (MAnyConfig.ofConfig c)) s
      (.ok (.next (MAnyConfig.ofConfig c') evs)) s' ∧ s'.trace = s.trace := by
  cases h with
  | stmt h =>
    obtain ⟨s', hr, ht⟩ := MConfig.step_complete π mode scope h hnc s
    exact ⟨s', CanReach.map _ hr, ht⟩
  | cfg h =>
    obtain ⟨s', hr, ht⟩ := MCFGConfig.step_complete π mode scope h hnc s
    exact ⟨s', CanReach.map _ hr, ht⟩

end CfgStep

end -- public section

end Imperative.Monadic
