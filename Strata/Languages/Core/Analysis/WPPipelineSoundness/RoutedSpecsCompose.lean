/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness

/-! # Phase obligations compose along a run

The routes and kept lemmas of a run of phases compose (`PhasesRunRouted`); this file proves that
the phases' obligations, each with its own pre- and postcondition, compose along them.

## Key theorems

- `EntrySpecHolds.of_keep_imp`: a specification for more kept lemmas gives one for fewer.
- `routedSpecsCompose_holds`: `RoutedSpecsComposeObligation`.
- `PhasesRunRouted.eq_id`: phases that route every entry to itself and keep every lemma compose
  to the same.
- `PhasesRunRouted.total`: phases that cover every entry and keep every lemma compose to a route
  that covers every entry and keeps every lemma.
- `RoutesSpecs.id_back`: carrying specifications back along `idRoute` gives the specification of
  each entry from that of the entry with its name.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative

/-- **A specification for more kept lemmas gives one for fewer**: when `keep` admits only
    assertions `keep'` admits, the specification of an entry for `keep'` gives the one for
    `keep`. -/
theorem EntrySpecHolds.of_keep_imp {keep keep' : AssertId Expression → Prop}
    {base : Lambda.Factory CoreLParams} {p : Program} {n : EntryName}
    (hk : ∀ a, keep a → keep' a) (h : EntrySpecHolds keep' base p n) :
    EntrySpecHolds keep base p n := by
  cases n with
  | proc => exact h
  | decls => exact fun a ρ hρ hs ha => h a ρ hρ hs (hk a ha)

/-- **A covered composed route comes from covered routes**: when `r.bind R` covers an entry by
    `targets`, `r` covers it by some `ts`, and `R` covers every `t ∈ ts` by names among
    `targets`. -/
private theorem EntryRoute.bind_covered {r : EntryRoute} {R : EntryName → EntryRoute}
    {targets : List EntryName} (h : r.bind R = .covered targets) :
    ∃ ts, r = .covered ts ∧ ∀ t ∈ ts, ∃ us, R t = .covered us ∧ ∀ u ∈ us, u ∈ targets := by
  have hm : ∀ (ts : List EntryName) uss,
      ts.mapM (fun t => match R t with | .covered us => some us | .unchecked => none) = some uss →
      ∀ t ∈ ts, ∃ us, R t = .covered us ∧ us ∈ uss := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      intro uss h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨us, hus, uss', huss, rfl⟩ := h
      split at hus <;> grind
  cases r with
  | unchecked => cases h
  | covered ts =>
    simp only [EntryRoute.bind] at h
    split at h
    · cases h
      refine ⟨ts, rfl, fun t ht => ?_⟩
      obtain ⟨us, hR, hus⟩ := hm ts _ ‹_› t ht
      exact ⟨us, hR, fun u hu => List.mem_flatten.2 ⟨us, hus, hu⟩⟩
    · cases h

/-- **A covered route followed by covering routes is covered.** -/
private theorem EntryRoute.bind_covered_of {ts : List EntryName} {R : EntryName → EntryRoute}
    (h : ∀ t, ∃ us, R t = .covered us) : ∃ vs, (EntryRoute.covered ts).bind R = .covered vs := by
  have hm : ∀ (f : EntryName → Option (List EntryName)) (ts : List EntryName),
      (∀ t, f t ≠ none) → ts.mapM f ≠ none := by
    intro f ts hf
    induction ts with
    | nil => nofun
    | cons t ts ih =>
      obtain ⟨us, hus⟩ := Option.ne_none_iff_exists'.1 (hf t)
      obtain ⟨uss, huss⟩ := Option.ne_none_iff_exists'.1 ih
      simp [List.mapM_cons, hus, huss]
  simp only [EntryRoute.bind]
  split
  · exact ⟨_, rfl⟩
  · exact absurd ‹_› (hm _ _ fun t => by obtain ⟨us, hus⟩ := h t; simp [hus])

/-- **Phase obligations compose along a run** (`RoutedSpecsComposeObligation`): a run of phases
    that each meet their obligation, with each postcondition giving the next precondition, ends
    in what `exit` admits and carries the specifications back along its composed route, for its
    composed kept lemmas. -/
theorem routedSpecsCompose_holds : RoutedSpecsComposeObligation := by
  intro exit specs hOb hL s p s' p' R K hI hrun
  induction hrun with
  | nil =>
    refine ⟨hI, fun n targets hr keep' ht => ?_⟩
    cases hr
    have hn := List.mem_singleton_self n
    exact (ht n hn).of_keep_imp fun _ ha => ha.2 n hn
  | @cons sp rest s p s₁ p₁ s' p' R K hph _ ih =>
    obtain ⟨hL₁, hL₂⟩ := hL
    have hob := hOb sp (List.mem_cons_self ..)
    obtain ⟨hexit, ih'⟩ := ih (fun φ hφ => hOb φ (List.mem_cons_of_mem _ hφ)) hL₂
      (hL₁ s p s₁ p₁ hI hph (hob.2 s p s₁ p₁ hI hph))
    refine ⟨hexit, fun n targets hr keep' ht => ?_⟩
    obtain ⟨ts, hts, hR⟩ := EntryRoute.bind_covered hr
    have hstep := hob.1 s p s₁ p₁ hI hph n ts hts
      (fun t a => K t a ∧ ∀ u ∈ (R t).targets, keep' u a) fun t htt => by
        obtain ⟨us, hRt, hus⟩ := hR t htt
        exact (ih' t us hRt keep' fun u hu => ht u (hus u hu)).of_keep_imp fun _ ha => (hRt ▸ ha :)
    refine hstep.of_keep_imp fun a ⟨⟨hk, hK⟩, hk'⟩ => ⟨hk, fun t htt => ?_⟩
    obtain ⟨us, hRt, hus⟩ := hR t htt
    exact ⟨hK t (hts ▸ htt), fun u hu => hk' u (hus u (hRt ▸ hu :))⟩

/-- **Phases that route every entry to itself and keep every lemma compose to the same.** -/
theorem PhasesRunRouted.eq_id {specs : List PhaseSpec} {s s' : Transform.CoreTransformState}
    {p p' : Program} {R : EntryName → EntryRoute} {K : EntryName → AssertId Expression → Prop}
    (hid : ∀ sp ∈ specs, sp.route = (fun _ _ => idRoute) ∧ sp.keep = fun _ _ _ _ => True)
    (h : PhasesRunRouted specs s p s' p' R K) : R = idRoute ∧ K = fun _ _ => True := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih =>
    obtain ⟨rfl, rfl⟩ := ih fun sp h => hid sp (List.mem_cons_of_mem _ h)
    obtain ⟨hr, hk⟩ := hid _ (List.mem_cons_self ..)
    rw [hr, hk]
    exact ⟨funext fun _ => rfl, funext fun _ => funext fun _ => by simp [RoutedKeep]⟩

/-- **Phases that cover every entry and keep every lemma compose to the same**: the composed
    route covers every entry, and the composed kept lemmas are all of them. -/
theorem PhasesRunRouted.total {specs : List PhaseSpec} {s s' : Transform.CoreTransformState}
    {p p' : Program} {R : EntryName → EntryRoute} {K : EntryName → AssertId Expression → Prop}
    (htot : ∀ sp ∈ specs, ∀ q q' n, ∃ ts, sp.route q q' n = .covered ts)
    (hk : ∀ sp ∈ specs, ∀ q q' n a, sp.keep q q' n a)
    (h : PhasesRunRouted specs s p s' p' R K) : ∀ n, ∃ ts, R n = .covered ts ∧ ∀ a, K n a := by
  induction h with
  | nil => exact fun n => ⟨[n], rfl, fun _ => trivial⟩
  | @cons sp rest s p s₁ p₁ s' p' R K _ _ ih =>
    have ih := ih (fun sp h => htot sp (List.mem_cons_of_mem _ h))
      (fun sp h => hk sp (List.mem_cons_of_mem _ h))
    intro n
    obtain ⟨ts, hts⟩ := htot sp (List.mem_cons_self ..) p p₁ n
    obtain ⟨vs, hvs⟩ := EntryRoute.bind_covered_of (ts := ts) (R := R)
      fun t => (ih t).elim fun us h => ⟨us, h.1⟩
    refine ⟨vs, ?_, fun a => ⟨hk sp (List.mem_cons_self ..) p p₁ n a,
      fun t _ => (ih t).elim fun _ h => h.2 a⟩⟩
    change (sp.route p p₁ n).bind R = _
    rw [hts, hvs]

/-- **Carrying specifications back along `idRoute` gives each entry's specification from that
    of the entry with its name**, for the same kept lemmas. -/
theorem RoutesSpecs.id_back {base base' : Lambda.Factory CoreLParams} {p p' : Program}
    (h : RoutesSpecs base p base' p' idRoute fun _ _ => True) {keep : AssertId Expression → Prop}
    {n : EntryName} (hs : EntrySpecHolds keep base' p' n) : EntrySpecHolds keep base p n :=
  (h n [n] rfl (fun _ => keep) fun _ ht => List.mem_singleton.1 ht ▸ hs).of_keep_imp
    fun _ ha => ⟨trivial, fun _ _ => ha⟩

end Core.Specification.Analysis.WPPipeline

end -- public section
