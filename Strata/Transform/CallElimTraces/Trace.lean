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

A stricter relation keeps assertion identity: the target *matches* the source (`Match`) when it
is the source event for event, metadata equal or differing by a call site's file range, with
only exact repeats of earlier assumptions inserted. Matching traces have valid assertions
together (`Match.assertionsValid_iff`), each source assertion is valid when the target
assertions it becomes are (`Match.assertionValid`), for an interpretation that reads no label
or metadata (`ReadsMatch`), and they hold alike (`Match.equiv`).

Key definitions (in `Core.CallElimTraces`): `Holds`, `SameEv`, `Transfers`, `TrRel`, `Equiv`,
`ArgMatch`, `EvMatch`, `MatchFrom`, `Match`, `ReadsMatch`, `IdMatch`.
Key theorems: `transfers_trRel`, `assertionsValid_iff`, `equiv_of_rel₂`,
`equiv_append_assumes`, `MatchFrom.holds`, `MatchFrom.valid`, `Match.assertionsValid_iff`,
`Match.assertionValid`,
`Match.equiv`. -/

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
  | .check c :: r => (K c → Holds c) ∧ HoldK K r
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
  | acc, .assert c :: r | acc, .check c :: r => by
    rw [Trace.AssertionsValidFromP, assertionsValidFromP_iff keep _ r]
    exact ⟨fun h ha => ⟨fun hk => h.1 hk () ha, h.2 ha⟩,
      fun h => ⟨fun hk _ ha => (h ha).1 hk, fun ha => (h ha).2⟩⟩
  | acc, .cover c :: r => by
    rw [Trace.AssertionsValidFromP, assertionsValidFromP_iff keep _ r]
    rfl

/-- The assertions whose conditions satisfy `K` hold exactly when every such occurrence (an
    `assert` or a `check` event) holds where the assumptions before it hold. -/
theorem holdK_iff_occurrences (K : EventArg Expression → Prop) (tr : Trace Expression) :
    HoldK K tr ↔ ∀ pre c post,
      (tr = pre ++ Event.assert c :: post ∨ tr = pre ++ Event.check c :: post) → K c →
      AssumeOk pre → Holds c := by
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
  | .check c :: l, r => by
    have ih := holdK_append K l r
    have hc := Trace.assumptionsHold_cons_check evalInterp () c l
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
  | .check _ :: tl, h => ⟨fun _ => h.1, holdK_of_holdIn K (tr := tl) h.2⟩
  | .cover _ :: tl, h => holdK_of_holdIn K (tr := tl) h

/-- When every assertion (an `assert` or a `check` event) of a trace has a condition satisfying
    `K`, the assertions satisfying `K` holding is all of them holding. -/
theorem holdIn_of_holdK {K : EventArg Expression → Prop} :
    ∀ {tr : Trace Expression}, (∀ c, Event.assert c ∈ tr ∨ Event.check c ∈ tr → K c) →
      HoldK K tr → HoldIn tr
  | [], _, _ => trivial
  | .assume _ :: tl, hK, h => fun hc =>
    holdIn_of_holdK (tr := tl) (fun c hc => hK c (hc.imp (List.mem_cons_of_mem _)
      (List.mem_cons_of_mem _))) (h hc)
  | .assert _ :: tl, hK, h => ⟨h.1 (hK _ (.inl List.mem_cons_self)),
    holdIn_of_holdK (tr := tl) (fun c hc => hK c (hc.imp (List.mem_cons_of_mem _)
      (List.mem_cons_of_mem _))) h.2⟩
  | .check _ :: tl, hK, h => ⟨h.1 (hK _ (.inr List.mem_cons_self)),
    holdIn_of_holdK (tr := tl) (fun c hc => hK c (hc.imp (List.mem_cons_of_mem _)
      (List.mem_cons_of_mem _))) h.2⟩
  | .cover _ :: tl, hK, h =>
    holdIn_of_holdK (tr := tl) (fun c hc => hK c (hc.imp (List.mem_cons_of_mem _)
      (List.mem_cons_of_mem _))) h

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

/-! ## Traces that hold alike -/

/-- Two traces that hold alike: each transfers from the other (`Transfers`). Unfolded: the
    assertions of `s` all hold (each where the assumptions before it hold) exactly when those of
    `t` do, and, when they do, the assumptions of `s` all hold exactly when those of `t` do.

    This keeps only the whole-trace verdict. Any two traces that each fail some assertion are
    related, whichever assertion fails; when assertions fail, nothing is said about the
    assumptions. Labels and metadata are not compared (`SameEv` compares only whether conditions
    hold), covers are ignored, and conditions are read by evaluation in one world. The
    per-assertion form is `TransfersK`. -/
def Equiv (s t : Trace Expression) : Prop := Transfers s t ∧ Transfers t s

/-- A trace transfers to itself. -/
theorem Transfers.refl (t : Trace Expression) : Transfers t t := fun h => ⟨h, id⟩

/-- A trace holds alike with itself. -/
theorem Equiv.refl (t : Trace Expression) : Equiv t t := ⟨Transfers.refl t, Transfers.refl t⟩

/-- `Equiv` is symmetric. -/
theorem Equiv.symm {s t : Trace Expression} (h : Equiv s t) : Equiv t s := ⟨h.2, h.1⟩

/-- Traces that hold alike concatenate. -/
theorem Equiv.append {s₁ t₁ s₂ t₂ : Trace Expression} (h₁ : Equiv s₁ t₁) (h₂ : Equiv s₂ t₂) :
    Equiv (s₁ ++ s₂) (t₁ ++ t₂) := ⟨h₁.1.append h₂.1, h₁.2.append h₂.2⟩

/-- Transfer composes. -/
private theorem transfers_trans {a b c : Trace Expression} (h₁ : Transfers a b)
    (h₂ : Transfers b c) : Transfers a c := fun hc =>
  let ⟨hb, hbc⟩ := h₂ hc
  let ⟨ha, hab⟩ := h₁ hb
  ⟨ha, fun h => hbc (hab h)⟩

/-- `Equiv` is transitive. -/
theorem Equiv.trans {a b c : Trace Expression} (h₁ : Equiv a b) (h₂ : Equiv b c) : Equiv a c :=
  ⟨transfers_trans h₁.1 h₂.1, transfers_trans h₂.2 h₁.2⟩

/-- Matching events match the other way round. -/
private theorem sameEv_symm {e e' : Event Expression} (h : SameEv e e') : SameEv e' e := by
  cases e <;> cases e' <;> simp only [SameEv, Event.Matches] at h ⊢ <;> exact h.symm

/-- Lists of matching events hold alike. -/
theorem equiv_of_rel₂ {s t : Trace Expression} (h : List.Rel₂ SameEv s t) : Equiv s t := by
  refine ⟨transfers_of_rel₂ h, transfers_of_rel₂ ?_⟩
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact .cons (sameEv_symm he) ih

/-- A trace of assumptions has its assertions hold. -/
private theorem holdIn_of_assumes : ∀ {D : Trace Expression}, (∀ e ∈ D, ∃ c, e = .assume c) →
    HoldIn D
  | [], _ => trivial
  | e :: D, h => by
    obtain ⟨c, rfl⟩ := h e List.mem_cons_self
    exact fun _ => holdIn_of_assumes fun e he => h e (List.mem_cons_of_mem _ he)

/-- **Assumptions a trace already makes can be added after it.** When `D` holds only
    assumptions, and they hold wherever those of `X` do, `X` and `X ++ D` hold alike. -/
theorem equiv_append_assumes {X D : Trace Expression} (hD : ∀ e ∈ D, ∃ c, e = .assume c)
    (hX : AssumeOk X → AssumeOk D) : Equiv X (X ++ D) := by
  refine ⟨fun h => ⟨((holdIn_append X D).1 h).1, fun ha => (assumeOk_append X D).2 ⟨ha, hX ha⟩⟩,
    fun h => ⟨(holdIn_append X D).2 ⟨h, fun _ => holdIn_of_assumes hD⟩,
      fun ha => ((assumeOk_append X D).1 ha).1⟩⟩


/-! ## Traces matched event for event, up to call-site provenance and repeated assumptions -/

/-- Two event arguments that differ at most in the call-site file range of their metadata: the
    first's metadata is the second's, or the second's with a call site's range set
    (`MetaData.setCallSiteFileRange`). -/
def ArgMatch (a b : EventArg Expression) : Prop :=
  a.factory = b.factory ∧ a.store = b.store ∧ a.label = b.label ∧ a.expr = b.expr ∧
    (a.metadata = b.metadata ∨ ∃ cm, a.metadata = b.metadata.setCallSiteFileRange cm)

/-- Two events of the same kind whose arguments match (`ArgMatch`). -/
def EvMatch : Event Expression → Event Expression → Prop := Event.Matches ArgMatch

/-- `t` is `s` event for event, each pair matching (`EvMatch`), with assumptions inserted in `t`
    that repeat an assumption of `pre` or of `t` before them, where `pre` is what precedes `t`. -/
inductive MatchFrom : Trace Expression → Trace Expression → Trace Expression → Prop where
  | nil {pre : Trace Expression} : MatchFrom pre [] []
  | cons {pre s t : Trace Expression} {e e' : Event Expression} :
      EvMatch e e' → MatchFrom (pre ++ [e']) s t → MatchFrom pre (e :: s) (e' :: t)
  | dup {pre s t : Trace Expression} {a : EventArg Expression} :
      Event.assume a ∈ pre → MatchFrom (pre ++ [.assume a]) s t → MatchFrom pre s (.assume a :: t)

/-- **The output's trace matches the input's**: event for event, up to call-site provenance, with
    only assumptions inserted, each repeating an earlier one (`MatchFrom []`). -/
def Match (s t : Trace Expression) : Prop := MatchFrom [] s t

/-- `MatchFrom` holds for any longer context. -/
private theorem MatchFrom.mono {pre s t : Trace Expression} (h : MatchFrom pre s t) :
    ∀ {pre' : Trace Expression}, (∀ e ∈ pre, e ∈ pre') → MatchFrom pre' s t := by
  induction h with
  | nil => exact fun _ => .nil
  | cons he _ ih =>
    exact fun hp => .cons he (ih fun e hm => by
      simp only [List.mem_append, List.mem_singleton] at hm ⊢
      exact hm.imp_left (hp e))
  | dup ha _ ih =>
    exact fun hp => .dup (hp _ ha) (ih fun e hm => by
      simp only [List.mem_append, List.mem_singleton] at hm ⊢
      exact hm.imp_left (hp e))

/-- Lists of matching events match, in any context. -/
theorem MatchFrom.of_rel₂ {s t : Trace Expression} (h : List.Rel₂ EvMatch s t) :
    ∀ {pre : Trace Expression}, MatchFrom pre s t := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact .cons he ih

/-- Assumptions that repeat assumptions of the context may be inserted. -/
theorem MatchFrom.dups {pre D : Trace Expression}
    (hD : ∀ e ∈ D, ∃ a, e = .assume a ∧ e ∈ pre) : MatchFrom pre [] D := by
  induction D generalizing pre with
  | nil => exact .nil
  | cons e D ih =>
    obtain ⟨a, rfl, ha⟩ := hD _ List.mem_cons_self
    refine .dup ha (ih fun e he => ?_)
    obtain ⟨a', rfl, ha'⟩ := hD e (List.mem_cons_of_mem _ he)
    exact ⟨a', rfl, List.mem_append_left _ ha'⟩


/-- `MatchFrom` concatenates. -/
theorem MatchFrom.append {pre a b c d : Trace Expression} (h₁ : MatchFrom pre a b)
    (h₂ : MatchFrom (pre ++ b) c d) : MatchFrom pre (a ++ c) (b ++ d) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons he _ ih => exact .cons he (ih (by simpa [List.append_assoc] using h₂))
  | dup ha _ ih => exact .dup ha (ih (by simpa [List.append_assoc] using h₂))

/-- Matching traces concatenate. -/
theorem Match.append {a b c d : Trace Expression} (h₁ : Match a b) (h₂ : Match c d) :
    Match (a ++ c) (b ++ d) :=
  MatchFrom.append h₁ (h₂.mono fun _ h => nomatch h)

/-- Matching traces match in any context. -/
theorem Match.from {s t : Trace Expression} (h : Match s t) {pre : Trace Expression} :
    MatchFrom pre s t := h.mono fun _ h => nomatch h

/-- A trace matches itself. -/
theorem Match.refl (t : Trace Expression) : Match t t := by
  suffices ∀ pre, MatchFrom pre t t from this []
  induction t with
  | nil => exact fun _ => .nil
  | cons e t ih =>
    refine fun pre => .cons ?_ (ih _)
    cases e <;> exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩

/-- A condition interpretation that reads an event's condition only through what `ArgMatch` keeps:
    it is stable under `ArgMatch`, so two matching arguments hold alike in every world. Evaluation
    is one (`argMatch_evalInterp`). -/
abbrev ReadsMatch (I : ConditionInterp Expression) : Prop := I.StableUnder ArgMatch

/-- Evaluation reads only the factory, the store and the condition. -/
theorem argMatch_evalInterp : ReadsMatch evalInterp := by
  rintro _ a b ⟨hf, hs, -, he, -⟩
  simp only [evalInterp, hf, hs, he]

/-- An assertion changes no assumption of a trace. -/
private theorem ah_assert {I : ConditionInterp Expression} {w : I.World} {a : EventArg Expression}
    {t : Trace Expression} : Trace.AssumptionsHold Expression I w (.assert a :: t) ↔
      Trace.AssumptionsHold Expression I w t := by
  simp [Trace.AssumptionsHold]

/-- A check changes no assumption of a trace. -/
private theorem ah_check {I : ConditionInterp Expression} {w : I.World} {a : EventArg Expression}
    {t : Trace Expression} : Trace.AssumptionsHold Expression I w (.check a :: t) ↔
      Trace.AssumptionsHold Expression I w t := by
  simp [Trace.AssumptionsHold]

/-- A cover changes no assumption of a trace. -/
private theorem ah_cover {I : ConditionInterp Expression} {w : I.World} {a : EventArg Expression}
    {t : Trace Expression} : Trace.AssumptionsHold Expression I w (.cover a :: t) ↔
      Trace.AssumptionsHold Expression I w t := by
  simp [Trace.AssumptionsHold]

/-- The assumptions of a trace that starts with an assumption hold when that one and the rest's
    do. -/
private theorem ah_assume {I : ConditionInterp Expression} {w : I.World} {a : EventArg Expression}
    {t : Trace Expression} : Trace.AssumptionsHold Expression I w (.assume a :: t) ↔
      I.holds w a ∧ Trace.AssumptionsHold Expression I w t := by
  simp [Trace.AssumptionsHold]

/-- **Matching traces hold alike, world by world**, for an interpretation that reads conditions
    through what `ArgMatch` keeps, in a world where the assumptions of the context hold: their
    assertions hold together, each where the assumptions before it hold, and so do their
    assumptions. -/
theorem MatchFrom.holds {I : ConditionInterp Expression} (hI : ReadsMatch I)
    {pre s t : Trace Expression} (h : MatchFrom pre s t) :
    ∀ w, Trace.AssumptionsHold Expression I w pre →
      (Trace.AssertionsHoldIn Expression I w t ↔ Trace.AssertionsHoldIn Expression I w s) ∧
      (Trace.AssumptionsHold Expression I w s ↔ Trace.AssumptionsHold Expression I w t) := by
  induction h with
  | nil => exact fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  | @cons pre s t e e' he _ ih =>
    intro w hp
    have hpe : ∀ (x : Event Expression), (∀ c, x = .assume c → I.holds w c) →
        Trace.AssumptionsHold Expression I w (pre ++ [x]) := fun x hx =>
      (Trace.AssumptionsHold_append I w pre [x]).2
        ⟨hp, fun c hc => hx c (List.mem_singleton.1 hc).symm⟩
    cases e <;> cases e' <;> simp only [EvMatch, Event.Matches] at he
    · have hih := ih w (hpe _ fun _ h => nomatch h)
      simp only [Trace.AssertionsHoldIn, hI w _ _ he, hih.1, ah_assert, hih.2, true_and]
    · have hih := ih w (hpe _ fun _ h => nomatch h)
      simp only [Trace.AssertionsHoldIn, hI w _ _ he, hih.1, ah_check, hih.2, true_and]
    · have hiff := hI w _ _ he
      simp only [Trace.AssertionsHoldIn, ah_assume]
      refine ⟨⟨fun h ha => ?_, fun h ha => ?_⟩, ⟨fun ⟨ha, hs⟩ => ?_, fun ⟨ha, ht⟩ => ?_⟩⟩
      · exact (ih w (hpe _ fun c hc => by cases hc; exact hiff.1 ha)).1.1 (h (hiff.1 ha))
      · exact (ih w (hpe _ fun c hc => by cases hc; exact ha)).1.2 (h (hiff.2 ha))
      · exact ⟨hiff.1 ha, (ih w (hpe _ fun c hc => by cases hc; exact hiff.1 ha)).2.1 hs⟩
      · exact ⟨hiff.2 ha, (ih w (hpe _ fun c hc => by cases hc; exact ha)).2.2 ht⟩
    · have hih := ih w (hpe _ fun _ h => nomatch h)
      simp only [Trace.AssertionsHoldIn, hih.1, ah_cover, hih.2, and_self]
  | @dup pre s t a ha _ ih =>
    intro w hp
    have hw : I.holds w a := hp a ha
    have hih := ih w ((Trace.AssumptionsHold_append I w pre _).2 ⟨hp, fun c hc => by
      cases List.mem_singleton.1 hc; exact hw⟩)
    simp only [Trace.AssertionsHoldIn, ah_assume]
    exact ⟨⟨fun h => hih.1.1 (h hw), fun h _ => hih.1.2 h⟩,
      ⟨fun h => ⟨hw, hih.2.1 h⟩, fun h => hih.2.2 h.2⟩⟩

/-- **Matching traces have valid assertions together**, for an interpretation that reads
    conditions through what `ArgMatch` keeps. -/
theorem Match.assertionsValid_iff {I : ConditionInterp Expression} (hI : ReadsMatch I)
    {s t : Trace Expression} (h : Match s t) :
    Trace.AssertionsValid Expression I s ↔ Trace.AssertionsValid Expression I t := by
  simp only [Trace.AssertionsValid_iff_assertionsHoldIn]
  exact ⟨fun hs w => ((h.holds hI) w fun _ h => nomatch h).1.2 (hs w),
    fun ht w => ((h.holds hI) w fun _ h => nomatch h).1.1 (ht w)⟩

/-- Matching traces hold alike. -/
theorem Match.equiv {s t : Trace Expression} (h : Match s t) : Equiv s t := by
  have H := h.holds argMatch_evalInterp () fun _ h => nomatch h
  exact ⟨fun ht => ⟨H.1.1 ht, H.2.1⟩, fun hs => ⟨H.1.2 hs, H.2.2⟩⟩

/-- **Validity of chosen assertions carries back along a match.** When every input assertion
    `KS` keeps matches only output assertions `KT` keeps, the `KT` assertions of `t` being valid
    after `accT` makes the `KS` assertions of `s` valid after `accS`, provided `accS`'s
    assumptions give `accT`'s and `accT` holds the assumptions of the context `pre`. -/
theorem MatchFrom.valid {I : ConditionInterp Expression} (hI : ReadsMatch I)
    {KS KT : EventArg Expression → Prop} (hK : ∀ a b, ArgMatch a b → KS a → KT b)
    {pre s t : Trace Expression} (h : MatchFrom pre s t) :
    ∀ accS accT, (∀ c, Event.assume c ∈ pre → Event.assume c ∈ accT) →
      (∀ w, Trace.AssumptionsHold Expression I w accS → Trace.AssumptionsHold Expression I w accT) →
      Trace.AssertionsValidFromP Expression I KT accT t →
      Trace.AssertionsValidFromP Expression I KS accS s := by
  induction h with
  | nil => exact fun _ _ _ _ _ => trivial
  | @cons pre s t e e' he _ ih =>
    intro accS accT hpre hacc hv
    have hpre' : ∀ c, Event.assume c ∈ pre ++ [e'] → Event.assume c ∈ accT ++ [e'] := fun c hc => by
      simp only [List.mem_append] at hc ⊢; exact hc.imp_left (hpre c)
    cases e <;> cases e' <;> simp only [EvMatch, Event.Matches] at he
    · simp only [Trace.AssertionsValidFromP] at hv ⊢
      refine ⟨fun hk w hw => (hI w _ _ he).2 (hv.1 (hK _ _ he hk) w (hacc w hw)), ?_⟩
      exact ih accS accT (fun c hc => by
        simp only [List.mem_append, List.mem_singleton] at hc
        exact hc.elim (hpre c) (fun h => nomatch h)) hacc hv.2
    · simp only [Trace.AssertionsValidFromP] at hv ⊢
      refine ⟨fun hk w hw => (hI w _ _ he).2 (hv.1 (hK _ _ he hk) w (hacc w hw)), ?_⟩
      exact ih accS accT (fun c hc => by
        simp only [List.mem_append, List.mem_singleton] at hc
        exact hc.elim (hpre c) (fun h => nomatch h)) hacc hv.2
    · simp only [Trace.AssertionsValidFromP] at hv ⊢
      refine ih _ _ hpre' (fun w hw => ?_) hv
      rw [Trace.AssumptionsHold_append_assume] at hw ⊢
      exact ⟨hacc w hw.1, (hI w _ _ he).1 hw.2⟩
    · simp only [Trace.AssertionsValidFromP] at hv ⊢
      exact ih accS accT (fun c hc => by
        simp only [List.mem_append, List.mem_singleton] at hc
        exact hc.elim (hpre c) (fun h => nomatch h)) hacc hv
  | @dup pre s t a ha _ ih =>
    intro accS accT hpre hacc hv
    simp only [Trace.AssertionsValidFromP] at hv
    refine ih accS _ (fun c hc => ?_) (fun w hw => ?_) hv
    · simp only [List.mem_append] at hc ⊢; exact hc.imp_left (hpre c)
    · rw [Trace.AssumptionsHold_append_assume]
      exact ⟨hacc w hw, hacc w hw a (hpre a ha)⟩

/-- An output assertion identifier that an input one becomes: the same label, and the same
    metadata or the metadata the input's has before a call site's range is set. -/
def IdMatch (a b : AssertId Expression) : Prop :=
  a.label = b.label ∧ (a.md = b.md ∨ ∃ cm, a.md = b.md.setCallSiteFileRange cm)

/-- **Validity of one assertion carries back along a match**: when every output assertion
    identifier the input's `a` matches is valid on `t`, `a` is valid on `s`, for an interpretation
    that reads conditions through what `ArgMatch` keeps. -/
theorem Match.assertionValid {I : ConditionInterp Expression} (hI : ReadsMatch I)
    {s t : Trace Expression} (h : Match s t) (a : AssertId Expression)
    (ht : ∀ b, IdMatch a b → Trace.AssertionValid Expression I b t) :
    Trace.AssertionValid Expression I a s := by
  have hT : Trace.AssertionsValidFromP Expression I
      (fun c => IdMatch a ⟨c.label, c.metadata⟩) [] t := by
    rw [Trace.AssertionsValidFromP_iff_occurrences]
    intro pre c post he hk w hw
    have hb := ht _ hk
    unfold Trace.AssertionValid Trace.AssertionValidFrom at hb
    rw [Trace.AssertionsValidFromP_iff_occurrences] at hb
    exact hb pre c post he ⟨rfl, rfl⟩ w hw
  exact MatchFrom.valid hI (fun x y ⟨_, _, hl, _, hm⟩ ⟨hxl, hxm⟩ =>
    ⟨by rw [← hxl, hl], by rw [← hxm]; exact hm⟩) h [] [] (fun _ h => nomatch h) (fun _ h => h) hT

end Core.CallElimTraces

end
