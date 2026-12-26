/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Counterexample.CexLift

/-! # Properties of lifting back-links

A back-link is correct when it *preserves validity*: it lifts every outcome valid at a
phase's output unit to one valid at its input unit (`PreservesOf`, in
`CexLift`).

Key theorems:
- `LiftUnit.isEmpty_list`, `LiftUnit.empty_list`: the `List` unit instance.
- `valid_empty`, `valid_nil`, `valid_drop`, `valid_withLower`, `valid_mapReason`: outcomes without a claim, and
  outcomes whose claim is dropped, are valid.
- `Valid.fail_iff_isFail`: on a valid outcome, `isFail` is the `Fail` verdict.
- `composeBackLinks_cons_eq`, `composeTargeted_id`: unfolding the compositions.
- `composeCross_sound`: a `composeCross` step through a preserving link keeps validity.
- `exactBackLink_preserves`: the replay-free back-link of an exact phase preserves validity.
- `BackLink.empty_preserves`, `BackLink.id_preserves`, `guardEmptyUnit_preserves`,
  `orElseIfEmpty_preserves`, `preferClaim_preserves`: the combinators keep preservation.
-/

namespace Imperative.CexLift

public section

variable {UIn UOut CIn COut Tgt TgtIn TgtOut : Type}
  {TopIn : UIn → CIn → Prop} {WFIn : CIn → Prop} {V : CexValidity TgtIn CIn}
  {TopOut : UOut → COut → Prop} {WFOut : COut → Prop} {V' : CexValidity TgtOut COut}

/-- A list is an empty unit when it is the empty list. -/
@[simp] theorem LiftUnit.isEmpty_list {α : Type} (l : List α) :
    LiftUnit.isEmpty l = l.isEmpty := rfl

/-- The empty list unit is `[]`. -/
@[simp] theorem LiftUnit.empty_list {α : Type} : (LiftUnit.empty : List α) = [] := rfl

/-- The empty outcome is valid. -/
theorem valid_empty {U C : Type} {Top : U → C → Prop} {WF : C → Prop}
    {W : CexValidity Tgt C} (t : Tgt) (u : U) :
    Valid Top WF W t u (Outcome.empty : Outcome C) :=
  ⟨fun _ => nofun, fun _ _ => nofun, fun _ => nofun⟩

/-- A confirmed claim reads as the slice and its fuel. -/
@[simp, grind =] theorem Claim.get?_confirmed {C : Type} (c : C) (f : Nat) :
    (Claim.confirmed c f).get? = some (c, f) := rfl

/-- An unconfirmed claim reads as no slice. -/
@[simp, grind =] theorem Claim.get?_unconfirmed {C : Type} (r : UnconfirmedReason) :
    (Claim.unconfirmed r : Claim C).get? = none := rfl

/-- `k.bindSome f` confirms `c` at `n` exactly when `k` confirms a slice that `f` maps to `c` at
    `n`. -/
private theorem Claim.bindSome_eq_confirmed {C C' : Type} {k : Claim C}
    {f : C → Nat → Option (C' × Nat)} {c : C'} {n : Nat} :
    k.bindSome f = .confirmed c n ↔ ∃ c0 n0, k = .confirmed c0 n0 ∧ f c0 n0 = some (c, n) := by
  constructor
  · intro h
    rcases k with ⟨c0, n0⟩ | r
    · refine ⟨c0, n0, rfl, ?_⟩
      revert h
      simp only [Claim.bindSome]
      split <;> simp_all
    · simp [Claim.bindSome] at h
  · rintro ⟨c0, n0, rfl, h⟩
    simp [Claim.bindSome, h]

/-- An outcome with no slice and no claim is valid, whatever its reason. -/
theorem valid_nil {U C : Type} {Top : U → C → Prop} {WF : C → Prop}
    {W : CexValidity Tgt C} (t : Tgt) (u : U) (r : UnconfirmedReason) :
    Valid Top WF W t u (⟨[], .unconfirmed r⟩ : Outcome C) :=
  ⟨fun _ => nofun, fun _ _ => nofun, fun _ => nofun⟩

/-- Dropping the claim of a valid outcome, for any reason, keeps it valid. -/
theorem valid_drop {U C : Type} {Top : U → C → Prop} {WF : C → Prop}
    {W : CexValidity Tgt C} {t : Tgt} {u : U} {o : Outcome C} (h : Valid Top WF W t u o)
    (r : UnconfirmedReason) : Valid Top WF W t u ⟨o.slices, .unconfirmed r⟩ := by
  obtain ⟨sl, k⟩ := o
  obtain ⟨hh, -, hw⟩ := h
  cases sl with
  | nil => exact valid_nil t u r
  | cons s rest =>
    have hm : ∀ x, x ∈ (⟨s :: rest, .unconfirmed r⟩ : Outcome C).chain → x ∈ s :: rest := by
      simp [Outcome.chain, Claim.get?]
    refine ⟨fun x hx => hh x ?_, fun _ _ => nofun,
      fun x hx => hw x (List.mem_append_left _ (hm x hx))⟩
    simpa [Outcome.chain, Claim.get?] using hx

/-- Giving a valid outcome a lower reason (`Outcome.withLower`) keeps it valid. -/
theorem valid_withLower {U C : Type} {Top : U → C → Prop} {WF : C → Prop}
    {W : CexValidity Tgt C} {t : Tgt} {u : U} {o : Outcome C} (h : Valid Top WF W t u o)
    (r : UnconfirmedReason) : Valid Top WF W t u (o.withLower r) := by
  unfold Outcome.withLower
  split
  · exact h
  · exact valid_drop h _

/-- Changing the reason of a valid outcome (`Outcome.mapReason`) keeps it valid. -/
theorem valid_mapReason {U C : Type} {Top : U → C → Prop} {WF : C → Prop}
    {W : CexValidity Tgt C} {t : Tgt} {u : U} {o : Outcome C} (h : Valid Top WF W t u o)
    (f : UnconfirmedReason → UnconfirmedReason) : Valid Top WF W t u (o.mapReason f) := by
  unfold Outcome.mapReason
  split
  · exact h
  · exact valid_drop h _

/-- On a valid outcome, the runtime verdict `isFail` is the `Fail` verdict: a claim with no
    unconfirmed slices before it is exactly a claim that starts at the top of the unit. -/
theorem Valid.fail_iff_isFail {U C : Type} {Top : U → C → Prop} {WF : C → Prop}
    {W : CexValidity Tgt C} {t : Tgt} {u : U} {o : Outcome C}
    (hv : Valid Top WF W t u o) : o.Fail Top u ↔ o.isFail = true := by
  obtain ⟨hhead, hclaim, -⟩ := hv
  rcases o with ⟨sl, ⟨c, f⟩ | r⟩
  · simp only [Outcome.Fail, Outcome.isFail, Claim.isSome, Claim.get?, Option.isSome_some,
      Bool.and_true, List.isEmpty_iff, Claim.confirmed.injEq]
    constructor
    · rintro ⟨c, f, ⟨rfl, rfl⟩, htop⟩
      exact Classical.byContradiction fun hne => (hclaim c f rfl).2 hne htop
    · rintro rfl
      exact ⟨c, f, ⟨rfl, rfl⟩, hhead c rfl⟩
  · simp [Outcome.Fail, Outcome.isFail, Claim.isSome, Claim.get?]

/-- Prepending a link (forward order) composes it as the outermost `composeStep`. -/
theorem composeBackLinks_cons_eq {U C : Type} (link : BackLink U C C)
    (links : List (BackLink U C C)) (u : U) (us : List U) (initial : Outcome C) :
    composeBackLinks (link :: links) (u :: us) initial
      = composeStep u (composeBackLinks links us initial) link := by
  simp only [composeBackLinks, List.zip_cons_cons, List.reverse_cons, List.foldl_append]
  rfl

/-- With identity target maps, `targetIn` returns the output target. -/
private theorem targetIn_id {U C : Type} (l : List (Tgt → BackLink U C C)) (t : Tgt) :
    targetIn (l.map fun b => ({ build := b, upstream := fun t => t } : TargetedBackLink U C Tgt))
      t = t := by
  induction l <;> simp_all [targetIn]

/-- With identity target maps, target-threading composition is `composeBackLinks`. -/
theorem composeTargeted_id {U C : Type} (build : List (Tgt → BackLink U C C)) (us : List U)
    (t : Tgt) (initial : Outcome C) (hlen : build.length = us.length) :
    composeTargeted (build.map fun b => { build := b, upstream := fun t => t }) us t initial
      = composeBackLinks (build.map fun b => b t) us initial := by
  induction build generalizing us with
  | nil => cases us <;> simp_all [composeTargeted, composeBackLinks]
  | cons b bs ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.map_cons, composeTargeted, composeBackLinks_cons_eq, targetIn, targetIn_id,
        ih us (by simpa using hlen)]

/-- An outcome's chain is empty exactly when it has no slice and no claim. -/
theorem Outcome.chain_eq_nil {C : Type} {o : Outcome C} :
    o.chain = [] ↔ ∃ r, o = ⟨[], .unconfirmed r⟩ := by
  rcases o with ⟨_ | _, ⟨_, _⟩ | r⟩ <;> simp [Outcome.chain, Claim.get?]

/-- A `composeCross` step at an outcome that is not one with no slice and no claim is the link's
    lift. -/
theorem composeCross_of_ne {UIn CIn COut : Type} {u : UIn} {o : Outcome COut}
    {link : BackLink UIn CIn COut} (h : ∀ r, o ≠ ⟨[], .unconfirmed r⟩) :
    composeCross u o link = link.lift u o := by
  simp only [composeCross]

/-- A `composeCross` step through a link that preserves validity along `T`, at units `T`
    relates, keeps the outcome valid. -/
theorem composeCross_sound {T : UIn → Option UOut} {link : BackLink UIn CIn COut}
    {t : TgtOut} {t' : TgtIn}
    (hlink : PreservesOf TopIn WFIn V TopOut WFOut V' t t' T link)
    {u : UIn} {u' : UOut} (hT : T u = some u') {o : Outcome COut}
    (ho : Valid TopOut WFOut V' t u' o) :
    Valid TopIn WFIn V t' u (composeCross u o link) := by
  simp only [composeCross]
  split
  · exact valid_nil t' u _
  · exact hlink u u' hT o ho

/-! ## Exact phases -/

namespace SliceCert

variable {T : UIn → Option UOut}

/-- Every element of a translated outcome's chain translates an element of the incoming
    chain. -/
private theorem liftOutcome_chain (cert : SliceCert TopIn WFIn V TopOut WFOut V' T) (u : UIn)
    (o : Outcome COut) :
    ∀ x ∈ (cert.liftOutcome u o).chain,
      ∃ x' ∈ o.chain, ∃ head, cert.backCex u head x' = some x := by
  intro x hx
  rcases o with ⟨_ | _, ⟨_, _⟩ | _⟩ <;>
    simp only [liftOutcome, Claim.bindSome] at hx <;> (repeat' split at hx) <;>
    simp_all only [Outcome.chain, Outcome.empty, Claim.get?, Option.toList_some,
      Option.toList_none, Option.map_eq_some_iff, List.not_mem_nil,
      List.mem_append, List.mem_map, List.map_nil, List.append_nil, List.nil_append,
      List.mem_cons, List.mem_filterMap] <;> grind

end SliceCert

/-- **Validity of the replay-free back-link.**  A valid output outcome for target `t`
    translates to a valid input outcome for `cert.backTarget t`. -/
theorem exactBackLink_preserves {T : UIn → Option UOut} (name : String)
    (cert : SliceCert TopIn WFIn V TopOut WFOut V' T) (t : TgtOut) :
    PreservesOf TopIn WFIn V TopOut WFOut V' t (cert.backTarget t) T
      (exactBackLink name cert) := by
  intro u u' hT ⟨sl, cl⟩ ⟨hhead, hclaim, hwf⟩
  have hwf' : ∀ x ∈ ((exactBackLink name cert).lift u ⟨sl, cl⟩).chain, WFIn x := fun x hx => by
    obtain ⟨x', hx', head, hback⟩ := cert.liftOutcome_chain u _ x hx
    exact cert.wf_back u u' hT head _ _ (hwf x' hx') hback
  revert hwf'
  rcases sl with _ | ⟨s, rest⟩
  · rcases cl with ⟨c', f⟩ | r
    rotate_left
    · exact fun _ => valid_nil _ _ _
    simp only [exactBackLink, SliceCert.liftOutcome]
    split
    · exact fun _ => valid_empty _ _
    rename_i _ hb
    refine fun hw => ⟨fun _ hh => ?_, fun _ _ hc => ?_, hw⟩
    · cases hh
      exact cert.top_back u u' hT c' _ (hhead c' rfl) hb
    · cases hc
      exact ⟨cert.claim_back u u' hT t f true c' _ (hwf c' (.head _)) (hclaim c' f rfl).1 hb,
        nofun⟩
  simp only [exactBackLink, SliceCert.liftOutcome]
  split
  · exact fun _ => valid_empty _ _
  rename_i _ hb
  refine fun hw => ⟨fun _ hh => ?_, fun c f hc => ?_, hw⟩
  · cases hh
    exact cert.top_back u u' hT s _ (hhead s rfl) hb
  obtain ⟨c', f', rfl, hm⟩ := Claim.bindSome_eq_confirmed.1 hc
  obtain ⟨c0, hb', hc⟩ := Option.map_eq_some_iff.1 hm
  cases hc
  obtain ⟨hv, hnt⟩ := hclaim c' f' rfl
  have hw' := hwf c' (List.mem_append_right _ (.head _))
  exact ⟨cert.claim_back u u' hT t f' false c' _ hw' hv hb',
    fun _ => cert.nontop_back u u' hT c' _ (hnt nofun) hb'⟩

/-! ## Combinators -/

/-- The link that lifts nothing preserves validity. -/
theorem BackLink.empty_preserves (name : String) (t : TgtOut) (t' : TgtIn) (T : UIn → Option UOut) :
    PreservesOf TopIn WFIn V TopOut WFOut V' t t' T (BackLink.empty name) :=
  fun u _ _ _ _ => valid_nil t' u _

/-- The pass-through link preserves validity along a forward map that keeps the unit, when
    output claims are valid upstream. -/
theorem BackLink.id_preserves {U C : Type} {Top : U → C → Prop} {WF : C → Prop}
    {V V' : CexValidity Tgt C} (name : String) (t t' : Tgt) (T : U → Option U)
    (hT : ∀ u u', T u = some u' → u' = u) (hV : ∀ f c, V' t f c → V t' f c) :
    PreservesOf Top WF V Top WF V' t t' T (BackLink.id name) := by
  intro u u' hu o ⟨hh, hc, hw⟩
  cases hT u u' hu
  exact ⟨hh, fun c f h => ⟨hV f c (hc c f h).1, (hc c f h).2⟩, hw⟩

/-- Guarding a link at empty units keeps preservation. -/
theorem guardEmptyUnit_preserves [LiftUnit UIn] {t : TgtOut} {t' : TgtIn} {T : UIn → Option UOut}
    {link : BackLink UIn CIn COut}
    (h : PreservesOf TopIn WFIn V TopOut WFOut V' t t' T link) :
    PreservesOf TopIn WFIn V TopOut WFOut V' t t' T link.guardEmptyUnit := by
  intro u u' hu o ho
  simp only [BackLink.guardEmptyUnit]
  split
  · exact valid_empty t' u
  · exact h u u' hu o ho

/-- Falling back from one preserving link to another keeps preservation. -/
theorem orElseIfEmpty_preserves {t : TgtOut} {t' : TgtIn} {T : UIn → Option UOut}
    {primary fallback : BackLink UIn CIn COut}
    (hp : PreservesOf TopIn WFIn V TopOut WFOut V' t t' T primary)
    (hf : PreservesOf TopIn WFIn V TopOut WFOut V' t t' T fallback) :
    PreservesOf TopIn WFIn V TopOut WFOut V' t t' T (primary.orElseIfEmpty fallback) := by
  intro u u' hu o ho
  simp only [BackLink.orElseIfEmpty]
  split
  · exact hf u u' hu o ho
  · exact hp u u' hu o ho

/-- Preferring a claim of a second preserving link keeps preservation. -/
theorem preferClaim_preserves {t : TgtOut} {t' : TgtIn} {T : UIn → Option UOut}
    {primary fallback : BackLink UIn CIn COut}
    (hp : PreservesOf TopIn WFIn V TopOut WFOut V' t t' T primary)
    (hf : PreservesOf TopIn WFIn V TopOut WFOut V' t t' T fallback) :
    PreservesOf TopIn WFIn V TopOut WFOut V' t t' T (primary.preferClaim fallback) := by
  intro u u' hu o ho
  simp only [BackLink.preferClaim]
  split
  · split
    · exact hf u u' hu o ho
    · exact valid_drop (hp u u' hu o ho) _
  · exact hp u u' hu o ho

end -- public section

end Imperative.CexLift
