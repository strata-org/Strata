/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.MachineProps

/-! # Oracle locality of the machine

A machine computation reads the oracle only at the visits it makes: the value it returns from a
state depends on the oracle only below the visit counts of its final state. So runs from states
whose oracles agree there coincide, which lets oracles for consecutive segments of a run be
combined.

Key definitions: `MState.withOracle`, `MState.AgreeBelow`, `Local`. Key theorems: `Local.bind`,
`Machine.step_local`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u v

variable {P : PureExpr.{u}} {R : Runtime.{u, v} P}

/-- The state `s` with the oracle `ω`. -/
@[expose] def MState.withOracle (s : MState P R) (ω : Oracle P R) : MState P R :=
  { s with oracle := ω }

/-- `t` has the visit counts and trace of `s`, and an oracle that agrees with `s`'s below the
    visit counts `V`. -/
@[expose] def MState.AgreeBelow (V : Site P → Nat) (s t : MState P R) : Prop :=
  t.visits = s.visits ∧ t.trace = s.trace ∧ ∀ site n, n < V site →
    t.oracle.value site n = s.oracle.value site n ∧ t.oracle.branch site n = s.oracle.branch site n

/-- A computation is local when each of its successful results never decreases visit counts,
    keeps the oracle, and is also the result from every state that agrees with the start state
    below the final visit counts. -/
@[expose] def Local {α : Type v} (c : MachM R α) : Prop :=
  ∀ s r s', c s = some (r, s') →
    (∀ site, s.visits site ≤ s'.visits site) ∧ s'.oracle = s.oracle ∧
    ∀ t, MState.AgreeBelow s'.visits s t → c t = some (r, s'.withOracle t.oracle)

/-- Agreement below larger visit counts implies agreement below smaller ones. -/
theorem MState.AgreeBelow.mono {V W : Site P → Nat} {s t : MState P R}
    (h : MState.AgreeBelow W s t) (hVW : ∀ site, V site ≤ W site) : MState.AgreeBelow V s t :=
  ⟨h.1, h.2.1, fun site n hn => h.2.2 site n (Nat.lt_of_lt_of_le hn (hVW site))⟩

/-- A computation whose result never depends on the state's oracle or visits is local. -/
private theorem Local.of_eq {α : Type v} (c : MachM R α)
    (h : ∀ s, ∃ r, c s = some (r, s) ∧ ∀ t, t.visits = s.visits → t.trace = s.trace →
      c t = some (r, t)) : Local c := by
  intro s r s' hc
  obtain ⟨r₀, hr₀, ht⟩ := h s
  rw [hr₀] at hc
  cases hc
  refine ⟨fun _ => Nat.le_refl _, rfl, fun t ⟨hv, htr, _⟩ => ?_⟩
  rw [ht t hv htr]
  cases t
  cases hv
  cases htr
  rfl

/-- `pure` is local. -/
private theorem Local.pure {α : Type v} (a : α) : Local (pure a : MachM R α) :=
  Local.of_eq _ fun _ => ⟨_, rfl, fun _ _ _ => rfl⟩

/-- Raising an exit is local. -/
private theorem Local.throw {α : Type v} (e : Exit PEmpty.{v + 1} R.Event) :
    Local (throw e : MachM R α) :=
  Local.of_eq _ fun _ => ⟨_, rfl, fun _ _ _ => rfl⟩

/-- Lifting an option is local. -/
theorem Local.ofOption {α : Type v} (o : Option α) : Local (M.ofOption o : MachM R α) := by
  cases o
  · exact Local.throw _
  · exact Local.pure _

/-- Sequencing two local computations is local. -/
theorem Local.bind {α β : Type v} {c : MachM R α} {k : α → MachM R β}
    (hc : Local c) (hk : ∀ a, Local (k a)) : Local (c >>= k) := by
  intro s r s2 h
  rw [M.bind_apply] at h
  rcases hcs : c s with _ | ⟨_ | a, s1⟩ <;> rw [hcs] at h
  · cases h
  · cases h
    obtain ⟨h1, h2, h3⟩ := hc s _ _ hcs
    exact ⟨h1, h2, fun t ht => by rw [M.bind_apply, h3 t ht]⟩
  · obtain ⟨h1, h2, h3⟩ := hc s _ _ hcs
    obtain ⟨h1', h2', h3'⟩ := hk a s1 r s2 h
    refine ⟨fun site => Nat.le_trans (h1 site) (h1' site), h2'.trans h2, fun t ht => ?_⟩
    rw [M.bind_apply, h3 t (ht.mono h1')]
    exact h3' _ ⟨rfl, rfl, fun site n hn => h2 ▸ ht.2.2 site n hn⟩

/-- Mapping over a local computation is local. -/
private theorem Local.map {α β : Type v} (g : α → β) {x : MachM R α} (hx : Local x) :
    Local (g <$> x) := by
  intro s r s' h
  rw [M.map_apply] at h
  rcases hxs : x s with _ | ⟨_ | a, s1⟩ <;> rw [hxs] at h <;> cases h
  · obtain ⟨h1, h2, h3⟩ := hx s _ _ hxs
    exact ⟨h1, h2, fun t ht => by rw [M.map_apply, h3 t ht]⟩
  · obtain ⟨h1, h2, h3⟩ := hx s _ _ hxs
    exact ⟨h1, h2, fun t ht => by rw [M.map_apply, h3 t ht]⟩

/-- `require` is local. -/
theorem Local.require (b : Bool) : Local (require R b) := by
  cases b
  · exact Local.throw _
  · exact Local.pure _

variable [DecidableEq P.Expr] [DecidableEq P.Ty]

/-- Picking a value from the oracle is local. -/
theorem Local.pick (site : Site P) (ok : R.Val → Bool) (fb : Option R.Val) :
    Local (pick R site ok fb) := by
  intro s r s' h
  rw [pick_apply] at h
  have hv : ∀ t : MState P R, t.visits = s.visits → (t.visit site).visits = (s.visit site).visits :=
    fun t ht => by simp only [MState.visit, ht]
  have hmono : ∀ x, s.visits x ≤ (s.visit site).visits x := fun x => by
    by_cases hx : x = site
    · subst hx; simp [MState.visit]
    · simp [MState.visit, hx]
  have hread : ∀ t : MState P R, MState.AgreeBelow (s.visit site).visits s t →
      t.oracle.value site (t.visits site) = s.oracle.value site (s.visits site) := fun t ht => by
    rw [ht.1]
    exact (ht.2.2 site _ (by simp [MState.visit])).1
  split at h
  · cases h
    refine ⟨hmono, rfl, fun t ht => ?_⟩
    rw [pick_apply, hread t ht, ite_eq_left ‹_›]
    simp only [MState.visit, MState.withOracle, ht.1, ht.2.1]
  · rw [M.ofOption_apply] at h
    cases fb <;> cases h
    · refine ⟨hmono, rfl, fun t ht => ?_⟩
      rw [pick_apply, hread t ht, ite_eq_right ‹_›, M.ofOption_apply]
      simp only [MState.visit, MState.withOracle, ht.1, ht.2.1]
    · refine ⟨hmono, rfl, fun t ht => ?_⟩
      rw [pick_apply, hread t ht, ite_eq_right ‹_›, M.ofOption_apply]
      simp only [MState.visit, MState.withOracle, ht.1, ht.2.1]

/-- Picking a branch from the oracle is local. -/
theorem Local.pickBranch (site : Site P) : Local (pickBranch R site) := by
  intro s r s' h
  rw [pickBranch_apply] at h
  cases h
  refine ⟨fun x => ?_, rfl, fun t ht => ?_⟩
  · by_cases hx : x = site
    · subst hx; simp [MState.visit]
    · simp [MState.visit, hx]
  · rw [pickBranch_apply]
    have hb : t.oracle.branch site (t.visits site) = s.oracle.branch site (s.visits site) := by
      rw [ht.1]
      exact (ht.2.2 site _ (by simp [MState.visit])).2
    rw [hb]
    simp only [MState.visit, MState.withOracle, ht.1, ht.2.1]

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Evaluating a Boolean condition is local. -/
theorem Local.evalBool (ρ : REnv P R) (e : P.Expr) : Local (evalBool R ρ e) := by
  unfold Imperative.Monadic.evalBool
  split
  · split
    · exact Local.pure _
    · exact Local.throw _
  · exact Local.throw _

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Modifying the trace is local. -/
theorem Local.modifyTrace (g : List R.Event → List R.Event) :
    Local (modify (fun st : MState P R => { st with trace := g st.trace }) : MachM R PUnit) := by
  intro s r s' h
  cases h
  exact ⟨fun _ => Nat.le_refl _, rfl, fun t ht => by
    cases t; obtain ⟨h1, h2, -⟩ := ht; cases h1; cases h2; rfl⟩

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Checking one event is local. -/
theorem Local.checkEvent (chk : R.Event → Bool) (e : R.Event) : Local (checkEvent R chk e) := by
  unfold Imperative.Monadic.checkEvent
  split
  · unfold M.check; split
    · exact Local.pure _
    · exact Local.throw _
  · unfold M.check; split
    · exact Local.pure _
    · exact Local.throw _
  · unfold M.assume; split
    · exact Local.pure _
    · exact Local.throw _
  · exact Local.pure _

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Committing a list of events is local. -/
theorem Local.commit (chk : R.Event → Bool) (evs : List R.Event) : Local (commit R chk evs) := by
  induction evs with
  | nil => exact Local.pure _
  | cons e evs ih =>
    exact Local.bind (Local.modifyTrace (· ++ [e])) fun _ =>
      Local.bind (Local.checkEvent chk e) fun _ => ih

section Calls
variable [HasOldIdent P] [HasFvar P] [HasFvars P] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr]
  [ProcedureHeader P Hdr]

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Entering a call is local. -/
private theorem Local.callEntry (f : R.Fac) (σ : RStore P R) (p : Procedure P (CmdExt P) Hdr)
    (args : List (CallArg P)) : Local (callEntry R f σ p args) :=
  callEntry_eq R f σ p args ▸ Local.ofOption _

omit [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasFvar P] [HasFvars P] in
/-- Exiting a call is local. -/
private theorem Local.callExit (f : R.Fac) (σ : RStore P R) (p : Procedure P (CmdExt P) Hdr)
    (args : List (CallArg P)) (σEnd : RStore P R) : Local (callExit R f σ p args σEnd) :=
  callExit_eq R f σ p args σEnd ▸ Local.ofOption _

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [ProcedureHeader P Hdr] in
/-- Reading the havoc candidates of a call is local. -/
theorem Local.havocCandidates (scope : String) (call : CmdExt P) :
    ∀ xs : List P.Ident, Local (havocCandidates R scope call xs)
  | [] => Local.pure _
  | _ :: xs => Local.bind (Local.pick _ _ _) fun _ =>
      Local.bind (Local.havocCandidates scope call xs) fun _ => Local.pure _

omit [HasOldIdent P] [HasFvar P] [HasFvars P] in
/-- The havoc and write-back of a call of an opaque callee are local. -/
theorem Local.opaqueCall (scope : String) (call : CmdExt P) (f : R.Fac) (σ : RStore P R)
    (p : Procedure P (CmdExt P) Hdr) (args : List (CallArg P)) (σAO : RStore P R) :
    Local (opaqueCall R scope call f σ p args σAO) := by
  refine Local.bind (Local.havocCandidates scope call _) fun ws => ?_
  split
  · exact Local.pure _
  · exact Local.ofOption _

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [ProcedureHeader P Hdr] in
omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Delivering events is local. -/
private theorem Local.deliver (chk : R.Event → Bool) (evs : List R.Event) (m : Machine P R Hdr) :
    Local (deliver R chk evs m) := by
  unfold Imperative.Monadic.deliver
  split
  · exact Local.bind (Local.commit chk evs) fun _ => Local.pure _
  · exact Local.pure _

variable [ProcedureTypeInstantiation P Hdr] (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (scope : String)

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [ProcedureTypeInstantiation P Hdr] in
/-- A base command step is local. -/
theorem Local.baseStep (c : Cmd P) (ρ : REnv P R) : Local (baseStep R scope c ρ) := by
  unfold Imperative.Monadic.baseStep
  split
  · exact Local.bind (Local.ofOption _) fun _ => Local.bind (Local.require _) fun _ =>
      Local.pure _
  · exact Local.bind (Local.require _) fun _ => Local.bind (Local.pick _ _ _) fun _ =>
      Local.pure _
  · split
    · exact Local.bind (Local.ofOption _) fun _ => Local.bind (Local.ofOption _) fun _ =>
        Local.bind (Local.require _) fun _ => Local.pure _
    · exact Local.throw _
  · split
    · exact Local.bind (Local.ofOption _) fun _ => Local.bind (Local.pick _ _ _) fun _ =>
        Local.pure _
    · exact Local.throw _
  all_goals exact Local.pure _

omit [ProcedureTypeInstantiation P Hdr] in
/-- A call run as its callee's contract is local. -/
private theorem Local.contractCall (n : String) (tyArgs : Option (List P.Ty))
    (args : List (CallArg P)) (md : MetaData P) (ρ : REnv P R) (p : Procedure P (CmdExt P) Hdr) :
    Local (contractCall R scope n tyArgs args md ρ p) :=
  Local.bind (Local.callEntry _ _ _ _) fun _ =>
    Local.bind (Local.opaqueCall _ _ _ _ _ _ _) fun _ => Local.pure _

/-- A command step is local. -/
private theorem Local.cmdStep (c : CmdExt P) (ρ : REnv P R) :
    Local (cmdStep R π mode scope c ρ) := by
  unfold Imperative.Monadic.cmdStep
  split
  · exact Local.bind (Local.baseStep scope _ ρ) fun _ => Local.pure _
  · split
    · split
      · exact Local.contractCall scope _ _ _ _ ρ _
      · exact Local.pure _
    · exact Local.pure _
  · split
    · exact Local.throw _
    · exact Local.contractCall scope _ _ _ _ ρ _

/-- A structured configuration step is local. -/
private theorem Local.mconfigStep (c : MConfig P R (CmdExt P)) :
    Local (MConfig.step R π mode scope c) := by
  induction c with
  | stmt st ρ =>
    cases st with
    | cmd c => exact Local.map _ (Local.cmdStep π mode scope c ρ)
    | ite g =>
      cases g
      · exact Local.bind (Local.evalBool _ _) fun _ => Local.pure _
      · exact Local.bind (Local.pickBranch _) fun _ => Local.pure _
    | loop g =>
      cases g
      · exact Local.bind (Local.evalBool _ _) fun _ => Local.pure _
      · exact Local.bind (Local.pickBranch _) fun _ => Local.pure _
    | _ => exact Local.pure _
  | stmts ss ρ => cases ss <;> exact Local.pure _
  | seq inner ss ih => cases inner <;> first | exact Local.pure _ | exact Local.map _ ih
  | block lbl σp inner ih => cases inner <;> first | exact Local.pure _ | exact Local.map _ ih
  | terminal => exact Local.throw _
  | exiting => exact Local.throw _

/-- A CFG configuration step is local. -/
private theorem Local.mcfgStep (c : MCFGConfig P R (CmdExt P)) :
    Local (MCFGConfig.step R π mode scope c)
    := by
  unfold MCFGConfig.step
  split
  · split
    · exact Local.pure _
    · exact Local.throw _
  · exact Local.map _ (Local.cmdStep π mode scope _ _)
  · exact Local.bind (Local.evalBool _ _) fun _ => Local.pure _
  · exact Local.bind (Local.pickBranch _) fun _ => Local.pure _
  · exact Local.pure _
  · exact Local.throw _

/-- A configuration step of either kind is local. -/
theorem Local.manyStep (c : MAnyConfig P R (CmdExt P)) :
    Local (MAnyConfig.step R π mode scope c) := by
  cases c with
  | stmt c => exact Local.map _ (Local.mconfigStep π mode scope c)
  | cfg c => exact Local.map _ (Local.mcfgStep π mode scope c)

omit [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasFvar P] [HasFvars P]
  [ProcedureTypeInstantiation P Hdr] in
/-- Returning from a call frame is local. -/
private theorem Local.pop (chk : R.Event → Bool) (fr : Frame P R Hdr) (rest : List (Frame P R Hdr))
    (σEnd : RStore P R) : Local (Machine.pop R chk fr rest σEnd) := by
  unfold Machine.pop
  refine Local.bind (Local.ofOption _) fun x => ?_
  obtain ⟨_, ρc⟩ := x
  exact Local.bind (Local.callExit _ _ _ _ _) fun _ => Local.map _ (Local.deliver _ _ _)

/-- A machine step is local. -/
theorem Machine.step_local (chk : R.Event → Bool) (m : Machine P R Hdr) :
    Local (Machine.step R π mode chk m) := by
  unfold Machine.step
  split
  · exact Local.pure _
  · exact Local.pure _
  · exact Local.pure _
  · exact Local.throw _
  · exact Local.pop _ _ _ _
  · exact Local.pop _ _ _ _
  · refine Local.bind (Local.manyStep π mode m.scope _) fun a => ?_
    cases a with
    | next c' evs => exact Local.map _ (Local.deliver _ _ _)
    | call n tyArgs args md ρ =>
      dsimp only [Machine.afterStep, Machine.push]
      split
      · exact Local.throw _
      · exact Local.bind (Local.callEntry _ _ _ _) fun _ => Local.pure _

end Calls

end -- public section

end Imperative.Monadic
