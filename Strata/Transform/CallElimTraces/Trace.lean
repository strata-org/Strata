/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.StatementSemantics
public import Strata.DL.Imperative.BigStep.Sem
public import Strata.DL.Imperative.Logic.TraceInterpProps
public import Strata.Util.ListUtilsProps

/-! # Assertion validity across traces related segment by segment

Assertion validity read by evaluation (`Imperative.BigStep.evalInterp`) transports from a
target trace back to a source trace when the two decompose into related segments
(`TrRel`): each segment pair *transfers*
(`Transfers`), that is, when the target segment has valid assertions,
so does the source segment, and the source segment's assumptions holding makes the target
segment's assumptions hold.

Two events *match* (`SameEv`) when they have the same kind and their
conditions hold alike; a list of matching events transfers
(`transfers_of_rel₂`).

Key definitions (in `Core.CallElimTraces`): `Holds`, `SameEv`, `Transfers`, `TrRel`.
Key theorems: `transfers_trRel`, `assertionsValid_iff`. -/

@[expose] public section

namespace Core.CallElimTraces

open Core Imperative Imperative.BigStep

/-- The condition of an event holds when it evaluates to `true` in the event's store. -/
abbrev Holds (a : EventArg Expression) : Prop :=
  Expression.eval a.factory a.store a.expr = some (HasBool.ttVal a.factory)

/-- The assertions of a trace hold, each where the assumptions before it hold, conditions
    read by evaluation. -/
abbrev HoldIn (tr : Trace Expression) : Prop :=
  Trace.AssertionsHoldIn Expression evalInterp () tr

/-- Every assumption of a trace holds, conditions read by evaluation. -/
abbrev AssumeOk (tr : Trace Expression) : Prop :=
  Trace.AssumptionsHold Expression evalInterp () tr

/-- Two events of the same kind whose conditions hold alike. -/
def SameEv : Event Expression → Event Expression → Prop :=
  Event.Matches fun a b => (Holds a ↔ Holds b)

/-- Assertion validity read by evaluation is the assertions holding in the single world. -/
theorem assertionsValid_iff (tr : Trace Expression) :
    Trace.AssertionsValid Expression evalInterp tr ↔ HoldIn tr :=
  (Trace.AssertionsValid_iff_assertionsHoldIn _ tr).trans ⟨fun h => h (), fun h _ => h⟩

/-- The assertions of `l ++ r` hold exactly when those of `l` hold and, where the
    assumptions of `l` hold, those of `r` hold. -/
theorem holdIn_append (l r : Trace Expression) :
    HoldIn (l ++ r) ↔ HoldIn l ∧ (AssumeOk l → HoldIn r) :=
  Trace.AssertionsHoldIn.append_iff

/-- The assumptions of `l ++ r` hold exactly when those of `l` and those of `r` do. -/
theorem assumeOk_append (l r : Trace Expression) :
    AssumeOk (l ++ r) ↔ AssumeOk l ∧ AssumeOk r := Trace.AssumptionsHold_append _ _ l r

/-- A source segment transfers from a target segment: when the target's assertions hold, so do
    the source's, and the source's assumptions holding makes the target's hold. -/
def Transfers (s t : Trace Expression) : Prop :=
  HoldIn t → HoldIn s ∧ (AssumeOk s → AssumeOk t)

/-- Segments that transfer compose. -/
theorem Transfers.append {s₁ t₁ s₂ t₂ : Trace Expression} (h₁ : Transfers s₁ t₁)
    (h₂ : Transfers s₂ t₂) : Transfers (s₁ ++ s₂) (t₁ ++ t₂) := by
  intro ht
  obtain ⟨ht₁, ht₂⟩ := (holdIn_append t₁ t₂).1 ht
  obtain ⟨hs₁, ha₁⟩ := h₁ ht₁
  refine ⟨(holdIn_append s₁ s₂).2 ⟨hs₁, fun ha => (h₂ (ht₂ (ha₁ ha))).1⟩, fun ha => ?_⟩
  obtain ⟨has₁, has₂⟩ := (assumeOk_append s₁ s₂).1 ha
  exact (assumeOk_append t₁ t₂).2 ⟨ha₁ has₁, (h₂ (ht₂ (ha₁ has₁))).2 has₂⟩

/-- A matching event transfers. -/
theorem transfers_single {e e' : Event Expression} (he : SameEv e e') : Transfers [e] [e'] := by
  cases e <;> cases e' <;> simp only [SameEv, Event.Matches] at he
  · exact fun ht => ⟨⟨he.2 ht.1, trivial⟩, fun _ _ h => nomatch h⟩
  · exact fun _ => ⟨fun _ => trivial, fun ha c hc => by
      cases List.mem_singleton.1 hc
      exact he.1 (ha _ (List.mem_singleton.2 rfl))⟩
  · exact fun _ => ⟨trivial, fun _ _ h => nomatch h⟩

/-- Lists of matching events transfer. -/
theorem transfers_of_rel₂ {s t : Trace Expression} (h : List.Rel₂ SameEv s t) :
    Transfers s t := by
  induction h with
  | nil => exact fun _ => ⟨trivial, fun _ _ h => nomatch h⟩
  | cons he _ ih => exact (Transfers.append (transfers_single he) ih :)

/-- Source and target traces that decompose into segments related by `G`. -/
inductive TrRel (G : Trace Expression → Trace Expression → Prop) :
    Trace Expression → Trace Expression → Prop where
  | nil : TrRel G [] []
  | app {s t s' t' : Trace Expression} : G s t → TrRel G s' t' → TrRel G (s ++ s') (t ++ t')

/-- Traces related by `G` concatenate. -/
theorem TrRel.append {G : Trace Expression → Trace Expression → Prop}
    {s t s' t' : Trace Expression} (h : TrRel G s t) (h' : TrRel G s' t') :
    TrRel G (s ++ s') (t ++ t') := by
  induction h with
  | nil => simpa using h'
  | app hg _ ih => simpa [List.append_assoc] using TrRel.app hg ih

/-- Traces related by `G` are related by every relation containing `G`. -/
theorem TrRel.mono {G G' : Trace Expression → Trace Expression → Prop}
    (hG : ∀ s t, G s t → G' s t) {s t : Trace Expression} (h : TrRel G s t) : TrRel G' s t := by
  induction h with
  | nil => exact .nil
  | app hg _ ih => exact .app (hG _ _ hg) ih

/-- Traces whose segments transfer transfer. -/
theorem transfers_trRel {G : Trace Expression → Trace Expression → Prop}
    (hG : ∀ s t, G s t → Transfers s t) {s t : Trace Expression} (h : TrRel G s t) :
    Transfers s t := by
  induction h with
  | nil => exact fun _ => ⟨trivial, fun _ _ h => nomatch h⟩
  | app hg _ ih => exact Transfers.append (hG _ _ hg) ih

/-! ## Assertions with chosen conditions -/

/-- The assertions of a trace whose conditions satisfy `K` hold, each where the assumptions
    before it hold, conditions read by evaluation. -/
def HoldK (K : EventArg Expression → Prop) : Trace Expression → Prop
  | [] => True
  | .assume c :: r => Holds c → HoldK K r
  | .assert c :: r => (K c → Holds c) ∧ HoldK K r
  | .cover _ :: r => HoldK K r

/-- With the assumptions `acc` before it, a trace has valid assertions among those whose
    conditions satisfy `keep` exactly when, where `acc` holds, those assertions hold. -/
private theorem assertionsValidFromP_iff (keep : EventArg Expression → Prop) :
    ∀ (acc tr : Trace Expression), Trace.AssertionsValidFromP Expression evalInterp keep acc tr ↔
      (AssumeOk acc → HoldK keep tr)
  | acc, [] => by simp [Trace.AssertionsValidFromP, HoldK]
  | acc, .assume c :: r => by
    rw [Trace.AssertionsValidFromP, assertionsValidFromP_iff keep _ r, assumeOk_append]
    simp only [HoldK, AssumeOk, Trace.AssumptionsHold, List.mem_singleton, Event.assume.injEq,
      forall_eq]
    exact ⟨fun h ha hc => h ⟨ha, hc⟩, fun h ha => h ha.1 ha.2⟩
  | acc, .assert c :: r => by
    rw [Trace.AssertionsValidFromP, assertionsValidFromP_iff keep _ r]
    exact ⟨fun h ha => ⟨fun hk => h.1 hk () ha, h.2 ha⟩,
      fun h => ⟨fun hk _ ha => (h ha).1 hk, fun ha => (h ha).2⟩⟩
  | acc, .cover c :: r => by
    rw [Trace.AssertionsValidFromP, assertionsValidFromP_iff keep _ r]
    rfl

/-- The assertions whose conditions satisfy `K` hold exactly when every such occurrence holds
    where the assumptions before it hold. -/
theorem holdK_iff_occurrences (K : EventArg Expression → Prop) (tr : Trace Expression) :
    HoldK K tr ↔ ∀ pre c post, tr = pre ++ Event.assert c :: post → K c → AssumeOk pre →
      Holds c := by
  have h := (assertionsValidFromP_iff K [] tr).symm.trans
    (Trace.AssertionsValidFromP_iff_occurrences evalInterp K)
  simp only [List.nil_append] at h
  exact ⟨fun hk pre c post he hc ha => h.1 (fun _ => hk) pre c post he hc () ha,
    fun hk => h.2 (fun pre c post he hc _ ha => hk pre c post he hc ha) fun _ h => nomatch h⟩

/-- An assertion identifier is valid in a trace exactly when the assertions of its label and
    metadata hold. -/
theorem assertionValid_iff_holdK (a : AssertId Expression) (tr : Trace Expression) :
    Trace.AssertionValid Expression evalInterp a tr ↔
      HoldK (fun c => c.label = a.label ∧ c.metadata = a.md) tr :=
  (assertionsValidFromP_iff _ [] tr).trans ⟨fun h => h (fun _ h => nomatch h), fun h _ => h⟩

/-- Every assertion identifier satisfying `K` is valid in a trace exactly when the assertions
    whose label and metadata satisfy `K` hold. -/
theorem forall_assertionValid_iff (K : AssertId Expression → Prop) (tr : Trace Expression) :
    (∀ a, K a → Trace.AssertionValid Expression evalInterp a tr) ↔
      HoldK (fun c => K ⟨c.label, c.metadata⟩) tr := by
  simp only [assertionValid_iff_holdK, holdK_iff_occurrences]
  exact ⟨fun h pre c post he hc => h _ hc pre c post he ⟨rfl, rfl⟩,
    fun h a ha pre c post he ⟨hl, hm⟩ => h pre c post he (by cases a; cases hl; cases hm; exact ha)⟩

/-- The assertions of `l ++ r` whose conditions satisfy `K` hold exactly when those of `l` hold
    and, where the assumptions of `l` hold, those of `r` hold. -/
theorem holdK_append (K : EventArg Expression → Prop) : ∀ (l r : Trace Expression),
    HoldK K (l ++ r) ↔ HoldK K l ∧ (AssumeOk l → HoldK K r)
  | [], r => ⟨fun h => ⟨trivial, fun _ => h⟩, fun h => h.2 fun _ h => nomatch h⟩
  | .assume c :: l, r => by
    have ih := holdK_append K l r
    have hc := Trace.assumptionsHold_cons_assume evalInterp () c l
    exact ⟨fun h => ⟨fun hc' => (ih.1 (h hc')).1, fun ha => (ih.1 (h (hc.1 ha).1)).2 (hc.1 ha).2⟩,
      fun h hc' => ih.2 ⟨h.1 hc', fun ha => h.2 (hc.2 ⟨hc', ha⟩)⟩⟩
  | .assert c :: l, r => by
    have ih := holdK_append K l r
    have hc := Trace.assumptionsHold_cons_assert evalInterp () c l
    exact ⟨fun h => ⟨⟨h.1, (ih.1 h.2).1⟩, fun ha => (ih.1 h.2).2 (hc.1 ha)⟩,
      fun h => ⟨h.1.1, ih.2 ⟨h.1.2, fun ha => h.2 (hc.2 ha)⟩⟩⟩
  | .cover c :: l, r => by
    have ih := holdK_append K l r
    have hc := Trace.assumptionsHold_cons_cover evalInterp () c l
    exact ⟨fun h => ⟨(ih.1 h).1, fun ha => (ih.1 h).2 (hc.1 ha)⟩,
      fun h => ih.2 ⟨h.1, fun ha => h.2 (hc.2 ha)⟩⟩

/-- Where all assertions of a trace hold, those whose conditions satisfy `K` do. -/
theorem holdK_of_holdIn (K : EventArg Expression → Prop) :
    ∀ {tr : Trace Expression}, HoldIn tr → HoldK K tr
  | [], _ => trivial
  | .assume _ :: tl, h => fun hc => holdK_of_holdIn K (tr := tl) (h hc)
  | .assert _ :: tl, h => ⟨fun _ => h.1, holdK_of_holdIn K (tr := tl) h.2⟩
  | .cover _ :: tl, h => holdK_of_holdIn K (tr := tl) h

/-- When every assertion of a trace has a condition satisfying `K`, the assertions satisfying
    `K` holding is all of them holding. -/
theorem holdIn_of_holdK {K : EventArg Expression → Prop} :
    ∀ {tr : Trace Expression}, (∀ c, Event.assert c ∈ tr → K c) → HoldK K tr → HoldIn tr
  | [], _, _ => trivial
  | .assume _ :: tl, hK, h => fun hc =>
    holdIn_of_holdK (tr := tl) (fun c hc => hK c (List.mem_cons_of_mem _ hc)) (h hc)
  | .assert _ :: tl, hK, h => ⟨h.1 (hK _ List.mem_cons_self),
    holdIn_of_holdK (tr := tl) (fun c hc => hK c (List.mem_cons_of_mem _ hc)) h.2⟩
  | .cover _ :: tl, hK, h =>
    holdIn_of_holdK (tr := tl) (fun c hc => hK c (List.mem_cons_of_mem _ hc)) h

/-- A source segment transfers from a target segment for the assertions whose conditions
    satisfy `KS` in the source and `KT` in the target: when the target's assertions satisfying
    `KT` hold, the source's satisfying `KS` do, and the source's assumptions holding makes the
    target's hold. -/
def TransfersK (KS KT : EventArg Expression → Prop) (s t : Trace Expression) : Prop :=
  HoldK KT t → HoldK KS s ∧ (AssumeOk s → AssumeOk t)

/-- Segments that transfer for chosen assertions compose. -/
theorem TransfersK.append {KS KT : EventArg Expression → Prop} {s₁ t₁ s₂ t₂ : Trace Expression}
    (h₁ : TransfersK KS KT s₁ t₁) (h₂ : TransfersK KS KT s₂ t₂) :
    TransfersK KS KT (s₁ ++ s₂) (t₁ ++ t₂) := by
  intro ht
  obtain ⟨ht₁, ht₂⟩ := (holdK_append KT t₁ t₂).1 ht
  obtain ⟨hs₁, ha₁⟩ := h₁ ht₁
  refine ⟨(holdK_append KS s₁ s₂).2 ⟨hs₁, fun ha => (h₂ (ht₂ (ha₁ ha))).1⟩, fun ha => ?_⟩
  obtain ⟨has₁, has₂⟩ := (assumeOk_append s₁ s₂).1 ha
  exact (assumeOk_append t₁ t₂).2 ⟨ha₁ has₁, (h₂ (ht₂ (ha₁ has₁))).2 has₂⟩

/-- Traces whose segments transfer for chosen assertions transfer for them. -/
theorem transfersK_trRel {KS KT : EventArg Expression → Prop}
    {G : Trace Expression → Trace Expression → Prop} (hG : ∀ s t, G s t → TransfersK KS KT s t)
    {s t : Trace Expression} (h : TrRel G s t) : TransfersK KS KT s t := by
  induction h with
  | nil => exact fun _ => ⟨trivial, fun _ _ h => nomatch h⟩
  | app hg _ ih => exact TransfersK.append (hG _ _ hg) ih

end Core.CallElimTraces

end
