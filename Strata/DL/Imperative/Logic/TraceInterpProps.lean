/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Logic.TraceInterp
import all Strata.DL.Imperative.Logic.TraceInterp
import all Strata.DL.Imperative.CmdTrace
import all Strata.DL.Imperative.Cmd
import all Strata.Util.ListUtils
import all Strata.Util.ListUtilsProps

---------------------------------------------------------------------
/-! # Deductive trace interpretation metatheory

Proves assertion validity and cover satisfiability under assumption weakening,
together with basic assumption-prefix algebra.

## Key results

- `Trace.AssumptionsHold_matches_transfer` and
  `Trace.AssertionValidFrom_matches_reflect` provide the generic transport over
  `Event.Matches`; `Trace.AssumptionsHold_transfer` and
  `Trace.AssertionValidFrom_reflect` specialize it to pointwise environment
  extension.
- `Trace.AssertionsValidFromP.mono_assumptions` — transports filtered
  assertion validity when accumulated assumptions are strengthened;
  `AssertionsValidFrom` and `AssertionValidFrom` are its two specializations.
- `Trace.AssertionsValidFromP.mono_keep`,
  `Trace.AssertionValid.of_assertionsValid`, and
  `Trace.AssertionsValid.of_all_assertionValid` — weaken the assertion filter
  and relate whole-trace validity to pointwise assertion-identifier validity;
  `Trace.AssertionsValidFromP.or` combines two filters.
- `Trace.AssertionValidFrom.drop_true_assumption` — removes a universally true
  assumption from an accumulated validity prefix.
- `Trace.AssumptionsHold_append_assume` and `Trace.AssumptionsHold_append` —
  characterize assumption satisfaction under trace extension and concatenation;
  `Trace.AssumptionsHold.append` is the direction that concatenates.
- `Trace.Reachable.left_of_append` / `right_of_append` — project reachability
  from a concatenated trace to either component.
- `Trace.AssertionsValid.append`, `Trace.AssertionsValid.left_of_append`, and
  `Trace.AssertionsValid.append_of_reachable_left` — compose, restrict, and
  conditionally sequence trace validity.
- `Trace.AssertionsValid.suffix` — keeps validity of a suffix once the dropped
  prefix's assumptions hold in every world.
- `Trace.CoverSatisfiableFrom.mono_assumptions` — preserves per-ID cover
  satisfiability when accumulated assumptions are weakened.
- `Trace.AssertionsValidFromP_iff_occurrences`, `Trace.AssertionValid_iff_occurrences` and
  `Trace.AssertionsValid_iff_occurrences` — validity holds exactly when every kept
  assertion occurrence holds in every world satisfying the assumptions before it.
- `Trace.AssertionsValid_iff_assertionsHoldIn` — validity holds exactly when the assertions
  hold in every world, each where the assumptions before it hold there
  (`Trace.AssertionsHoldIn`).
- `Trace.AssertionsHoldIn.append` — assertions holding in a world compose along a
  concatenation, the second part constrained only when the first part's assumptions hold;
  `Trace.AssertionsHoldIn.right_of_append` reads the second part back, and
  `Trace.AssertionsHoldIn.append_iff` states both directions.
- `Trace.AssertionsHoldIn.iff_of_forall_assert` and `Trace.AssumptionsHold.of_forall_assert` —
  traces made only of assertions.
- `Trace.AssumptionsHold.mapFactory_iff` and `Trace.AssertionsHoldIn.mapFactory_iff` — mapping
  the factories of a trace keeps its assumptions and assertions holding, when each condition
  holds exactly when its image does.
- `Trace.AssertionsValid.nil` — the empty trace has valid assertions.
-/

namespace Imperative

public section

/-! ## Trace validity under assumption strengthening -/

/-- Predicate-filtered assertion validity is contravariant in accumulated
assumptions: if `stronger` follows whenever `weaker` holds, validity under
`stronger` implies validity under `weaker`. -/
theorem Trace.AssertionsValidFromP.mono_assumptions
    {P : PureExpr} (I : ConditionInterp P) (keep : EventArg P → Prop)
    {weaker stronger trace : Trace P}
    (himp : ∀ world, Trace.AssumptionsHold P I world weaker →
      Trace.AssumptionsHold P I world stronger)
    (hvalid : Trace.AssertionsValidFromP P I keep stronger trace) :
    Trace.AssertionsValidFromP P I keep weaker trace := by
  induction trace generalizing weaker stronger with
  | nil => trivial
  | cons event rest ih =>
    cases event with
    | assert condition | check condition =>
      exact ⟨fun hkeep world hweak => hvalid.1 hkeep world (himp world hweak),
        ih himp hvalid.2⟩
    | assume condition =>
      apply ih (hvalid := hvalid)
      intro world hweakPlus
      intro observed hmem
      rcases List.mem_append.mp hmem with hmem | hsingle
      · exact (himp world (fun c hc => hweakPlus c
          (List.mem_append_left _ hc))) observed hmem
      · have heq : Event.assume observed = Event.assume condition :=
          List.mem_singleton.mp hsingle
        have hcondition : observed = condition := Event.assume.inj heq
        subst observed
        exact hweakPlus condition
          (List.mem_append_right _ (List.mem_singleton_self (Event.assume condition)))
    | cover _ => exact ih himp hvalid

/-- Validity of all assertions is contravariant in accumulated assumptions. -/
theorem Trace.AssertionsValidFrom.mono_assumptions
    {P : PureExpr} (I : ConditionInterp P)
    {weaker stronger trace : Trace P}
    (himp : ∀ world, Trace.AssumptionsHold P I world weaker →
      Trace.AssumptionsHold P I world stronger)
    (hvalid : Trace.AssertionsValidFrom P I stronger trace) :
    Trace.AssertionsValidFrom P I weaker trace :=
  Trace.AssertionsValidFromP.mono_assumptions I (fun _ => True) himp hvalid

/-- Per-identifier assertion validity is contravariant in accumulated assumptions. -/
theorem Trace.AssertionValidFrom.mono_assumptions
    {P : PureExpr} (I : ConditionInterp P) (aid : AssertId P)
    {weaker stronger trace : Trace P}
    (himp : ∀ world, Trace.AssumptionsHold P I world weaker →
      Trace.AssumptionsHold P I world stronger)
    (hvalid : Trace.AssertionValidFrom P I aid stronger trace) :
    Trace.AssertionValidFrom P I aid weaker trace :=
  Trace.AssertionsValidFromP.mono_assumptions I
    (fun condition => condition.label = aid.label ∧ condition.metadata = aid.md)
    himp hvalid

/-- A universally true inserted assumption can be removed from the accumulated
prefix of a per-assert validity proof. -/
theorem Trace.AssertionValidFrom.drop_true_assumption
    {P : PureExpr} (I : ConditionInterp P) (aid : AssertId P)
    {assumptions trace : Trace P} {condition : EventArg P}
    (htrue : ∀ world, I.holds world condition)
    (hvalid : Trace.AssertionValidFrom P I aid
      (assumptions ++ [Event.assume condition]) trace) :
    Trace.AssertionValidFrom P I aid assumptions trace := by
  apply Trace.AssertionValidFrom.mono_assumptions I aid
    (stronger := assumptions ++ [Event.assume condition])
  · intro world h assumptionsEvent hmem
    rcases List.mem_append.mp hmem with hmem | hsingle
    · exact h _ hmem
    · have heq : Event.assume assumptionsEvent = Event.assume condition :=
        List.mem_singleton.mp hsingle
      have hcondition : assumptionsEvent = condition := Event.assume.inj heq
      subst assumptionsEvent
      exact htrue world
  · exact hvalid

/-! ## Trace validity under `keep` weakening -/

/-- Filtered assertion validity is antimonotone in the `keep` filter: a `weaker`
filter (implied by `stronger`) keeps no more obligations, so validity under the
`stronger` filter implies validity under the `weaker` one. The `keep` predicate
occurs only as the antecedent of each assertion obligation. -/
theorem Trace.AssertionsValidFromP.mono_keep
    {P : PureExpr} (I : ConditionInterp P) {keepStrong keepWeak : EventArg P → Prop}
    {assumptions trace : Trace P}
    (himp : ∀ condition, keepWeak condition → keepStrong condition)
    (hvalid : Trace.AssertionsValidFromP P I keepStrong assumptions trace) :
    Trace.AssertionsValidFromP P I keepWeak assumptions trace := by
  induction trace generalizing assumptions with
  | nil => trivial
  | cons event rest ih =>
    cases event with
    | assert condition | check condition =>
      exact ⟨fun hkeep => hvalid.1 (himp condition hkeep), ih hvalid.2⟩
    | assume condition => exact ih hvalid
    | cover _ => exact ih hvalid

/-- Filtered assertion validity under two filters is validity under their disjunction. -/
theorem Trace.AssertionsValidFromP.or
    {P : PureExpr} (I : ConditionInterp P) {keep₁ keep₂ : EventArg P → Prop}
    {assumptions trace : Trace P}
    (h₁ : Trace.AssertionsValidFromP P I keep₁ assumptions trace)
    (h₂ : Trace.AssertionsValidFromP P I keep₂ assumptions trace) :
    Trace.AssertionsValidFromP P I (fun c => keep₁ c ∨ keep₂ c) assumptions trace := by
  induction trace generalizing assumptions with
  | nil => trivial
  | cons event rest ih =>
    cases event with
    | assert condition | check condition =>
      exact ⟨fun hk => hk.elim h₁.1 h₂.1, ih h₁.2 h₂.2⟩
    | assume condition => exact ih h₁ h₂
    | cover _ => exact ih h₁ h₂

/-- Validity of every assertion implies validity of the occurrences matching one
assertion identifier: `AssertionValid` keeps a subset of what `AssertionsValid`
keeps. -/
theorem Trace.AssertionValid.of_assertionsValid
    {P : PureExpr} (I : ConditionInterp P) (aid : AssertId P)
    {trace : Trace P}
    (hvalid : Trace.AssertionsValid P I trace) :
    Trace.AssertionValid P I aid trace :=
  Trace.AssertionsValidFromP.mono_keep I (fun _ _ => trivial) hvalid

/-- Validity of every assertion identifier implies validity of every assertion
occurrence in the trace. -/
theorem Trace.AssertionsValidFrom.of_all_assertionValidFrom
    {P : PureExpr} (I : ConditionInterp P) {assumptions trace : Trace P}
    (hvalid : ∀ aid, Trace.AssertionValidFrom P I aid assumptions trace) :
    Trace.AssertionsValidFrom P I assumptions trace := by
  induction trace generalizing assumptions with
  | nil => trivial
  | cons event rest ih =>
    cases event with
    | assert condition | check condition =>
      refine ⟨?_, ih (fun aid => (hvalid aid).2)⟩
      intro _ world hassum
      exact (hvalid ⟨condition.label, condition.metadata⟩).1
        ⟨rfl, rfl⟩ world hassum
    | assume _ => exact ih hvalid
    | cover _ => exact ih hvalid

/-- Pointwise validity of every assertion identifier is equivalent to
whole-trace assertion validity. -/
theorem Trace.AssertionsValid.of_all_assertionValid
    {P : PureExpr} (I : ConditionInterp P) {trace : Trace P}
    (hvalid : ∀ aid, Trace.AssertionValid P I aid trace) :
    Trace.AssertionsValid P I trace :=
  Trace.AssertionsValidFrom.of_all_assertionValidFrom I hvalid

/-- A trace each of whose assertions (`assert` and `check` events) holds in every world has
valid assertions after any accumulated assumptions. -/
theorem Trace.AssertionsValidFrom.of_forall_assert_holds
    {P : PureExpr} (I : ConditionInterp P) {assumptions trace : Trace P}
    (h : ∀ c, Event.assert c ∈ trace ∨ Event.check c ∈ trace → ∀ world, I.holds world c) :
    Trace.AssertionsValidFrom P I assumptions trace := by
  induction trace generalizing assumptions with
  | nil => trivial
  | cons e rest ih =>
    have hrest : ∀ c, Event.assert c ∈ rest ∨ Event.check c ∈ rest →
        ∀ world, I.holds world c :=
      fun c hc => h c (hc.imp (.tail _) (.tail _))
    cases e with
    | assume => exact ih hrest
    | assert c => exact ⟨fun _ world _ => h c (.inl (.head _)) world, ih hrest⟩
    | check c => exact ⟨fun _ world _ => h c (.inr (.head _)) world, ih hrest⟩
    | cover => exact ih hrest

/-- A trace whose events are all assumptions has valid assertions after any accumulated
assumptions: it has no assertion. -/
theorem Trace.AssertionsValidFrom.of_forall_assume
    {P : PureExpr} (I : ConditionInterp P) {assumptions trace : Trace P}
    (h : ∀ e ∈ trace, ∃ c, e = .assume c) :
    Trace.AssertionsValidFrom P I assumptions trace :=
  Trace.AssertionsValidFrom.of_forall_assert_holds I fun c hc => by
    rcases hc with hc | hc <;> obtain ⟨_, he⟩ := h _ hc <;> cases he

/-! ## Assumption-prefix algebra -/

/-- Appending one assumption extends `AssumptionsHold` by exactly that
condition. -/
theorem Trace.AssumptionsHold_append_assume
    {P : PureExpr} (I : ConditionInterp P) (world : I.World)
    (prior : Trace P) (condition : EventArg P) :
    Trace.AssumptionsHold P I world (prior ++ [Event.assume condition]) ↔
      Trace.AssumptionsHold P I world prior ∧ I.holds world condition := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      h condition (List.mem_append_right _ (List.mem_singleton_self _))⟩
  · rintro ⟨hprior, hcondition⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hprior c hc
    · have heq : Event.assume c = Event.assume condition := List.mem_singleton.mp hc
      have : c = condition := Event.assume.inj heq
      subst c
      exact hcondition

/-- Cover satisfiability is preserved when accumulated assumptions are weakened. -/
theorem Trace.CoverSatisfiableFrom.mono_assumptions
    {P : PureExpr} (I : ConditionInterp P) (cid : CoverId P)
    {weaker stronger trace : Trace P}
    (himp : ∀ world, Trace.AssumptionsHold P I world stronger →
      Trace.AssumptionsHold P I world weaker)
    (hcover : Trace.CoverSatisfiableFrom P I cid stronger trace) :
    Trace.CoverSatisfiableFrom P I cid weaker trace := by
  induction trace generalizing weaker stronger with
  | nil => exact hcover
  | cons event rest ih =>
    cases event with
    | assert _ | check _ => exact ih himp hcover
    | cover condition =>
      rcases hcover with hhere | hlater
      · obtain ⟨hlabel, hmd, world, hstrong, hcondition⟩ := hhere
        exact .inl ⟨hlabel, hmd, world, himp world hstrong, hcondition⟩
      · exact .inr (ih himp hlater)
    | assume condition =>
      apply ih (hcover := hcover)
      intro world hstrong
      rw [Trace.AssumptionsHold_append_assume] at hstrong ⊢
      exact ⟨himp world hstrong.1, hstrong.2⟩

/-- Assumption satisfaction ignores a leading assertion. -/
@[simp] theorem Trace.assumptionsHold_cons_assert
    {P : PureExpr} (I : ConditionInterp P) (world : I.World)
    (condition : EventArg P) (rest : Trace P) :
    Trace.AssumptionsHold P I world (Event.assert condition :: rest) ↔
      Trace.AssumptionsHold P I world rest := by
  simp [Trace.AssumptionsHold]

/-- Assumption satisfaction ignores a leading check. -/
@[simp] theorem Trace.assumptionsHold_cons_check
    {P : PureExpr} (I : ConditionInterp P) (world : I.World)
    (condition : EventArg P) (rest : Trace P) :
    Trace.AssumptionsHold P I world (Event.check condition :: rest) ↔
      Trace.AssumptionsHold P I world rest := by
  simp [Trace.AssumptionsHold]

/-- Assumption satisfaction ignores a leading cover. -/
@[simp] theorem Trace.assumptionsHold_cons_cover
    {P : PureExpr} (I : ConditionInterp P) (world : I.World)
    (condition : EventArg P) (rest : Trace P) :
    Trace.AssumptionsHold P I world (Event.cover condition :: rest) ↔
      Trace.AssumptionsHold P I world rest := by
  simp [Trace.AssumptionsHold]

/-- Assumption satisfaction of a leading assumption is its condition together
with satisfaction of the remaining assumptions. -/
@[simp] theorem Trace.assumptionsHold_cons_assume
    {P : PureExpr} (I : ConditionInterp P) (world : I.World)
    (condition : EventArg P) (rest : Trace P) :
    Trace.AssumptionsHold P I world (Event.assume condition :: rest) ↔
      I.holds world condition ∧ Trace.AssumptionsHold P I world rest := by
  constructor
  · intro h
    exact ⟨h condition List.mem_cons_self,
      fun c hc => h c (List.mem_cons_of_mem _ hc)⟩
  · rintro ⟨hcondition, hrest⟩ c hc
    rcases List.mem_cons.mp hc with heq | hc
    · have : c = condition := Event.assume.inj heq
      subst c
      exact hcondition
    · exact hrest c hc

/-! ## Trace concatenation -/

/-- Assumption satisfaction distributes over trace concatenation. -/
theorem Trace.AssumptionsHold_append
    {P : PureExpr} (I : ConditionInterp P) (world : I.World)
    (left right : Trace P) :
    Trace.AssumptionsHold P I world (left ++ right) ↔
      Trace.AssumptionsHold P I world left ∧
      Trace.AssumptionsHold P I world right := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨hl, hr⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hl c hc
    · exact hr c hc

/-- The assumptions of a concatenated trace hold when those of both parts hold (the `mpr`
    direction of `Trace.AssumptionsHold_append`). -/
theorem Trace.AssumptionsHold.append {P : PureExpr} {I : ConditionInterp P} {world : I.World}
    {left right : Trace P} (hl : Trace.AssumptionsHold P I world left)
    (hr : Trace.AssumptionsHold P I world right) :
    Trace.AssumptionsHold P I world (left ++ right) :=
  (Trace.AssumptionsHold_append I world left right).2 ⟨hl, hr⟩

/-- Reachability of a concatenated trace implies reachability of its prefix. -/
theorem Trace.Reachable.left_of_append
    {P : PureExpr} (I : ConditionInterp P) {left right : Trace P}
    (h : Trace.Reachable P I (left ++ right)) : Trace.Reachable P I left := by
  obtain ⟨world, hworld⟩ := h
  exact ⟨world, (Trace.AssumptionsHold_append I world left right).mp hworld |>.1⟩

/-- Reachability of a concatenated trace implies reachability of its suffix. -/
theorem Trace.Reachable.right_of_append
    {P : PureExpr} (I : ConditionInterp P) {left right : Trace P}
    (h : Trace.Reachable P I (left ++ right)) : Trace.Reachable P I right := by
  obtain ⟨world, hworld⟩ := h
  exact ⟨world, (Trace.AssumptionsHold_append I world left right).mp hworld |>.2⟩

/-- Valid traces remain valid when concatenated chronologically. Assumptions in
`left` may additionally discharge assertions in `right`. -/
theorem Trace.AssertionsValidFrom.append
    {P : PureExpr} (I : ConditionInterp P)
    {assumptions left right : Trace P}
    (hleft : Trace.AssertionsValidFrom P I assumptions left)
    (hright : Trace.AssertionsValid P I right) :
    Trace.AssertionsValidFrom P I assumptions (left ++ right) := by
  induction left generalizing assumptions with
  | nil =>
      apply Trace.AssertionsValidFrom.mono_assumptions I
        (stronger := [])
      · intro world _ condition hmem
        simp at hmem
      · exact hright
  | cons event rest ih =>
      cases event with
      | assert _ | check _ => exact ⟨hleft.1, ih hleft.2⟩
      | assume _ => exact ih hleft
      | cover _ => exact ih hleft

/-- Concatenating two valid traces yields a valid trace. -/
theorem Trace.AssertionsValid.append
    {P : PureExpr} (I : ConditionInterp P) {left right : Trace P}
    (hleft : Trace.AssertionsValid P I left)
    (hright : Trace.AssertionsValid P I right) :
    Trace.AssertionsValid P I (left ++ right) :=
  Trace.AssertionsValidFrom.append I hleft hright

/-- Validity of a concatenated trace restricts to its chronological prefix. -/
theorem Trace.AssertionsValidFrom.left_of_append
    {P : PureExpr} (I : ConditionInterp P)
    {assumptions left right : Trace P}
    (hvalid : Trace.AssertionsValidFrom P I assumptions (left ++ right)) :
    Trace.AssertionsValidFrom P I assumptions left := by
  induction left generalizing assumptions with
  | nil => trivial
  | cons event rest ih =>
    cases event with
    | assert _ | check _ => exact ⟨hvalid.1, ih hvalid.2⟩
    | assume _ => exact ih hvalid
    | cover _ => exact ih hvalid

/-- Validity of all assertions in a concatenated trace implies validity of all
assertions in its prefix. -/
theorem Trace.AssertionsValid.left_of_append
    {P : PureExpr} (I : ConditionInterp P) {left right : Trace P}
    (hvalid : Trace.AssertionsValid P I (left ++ right)) :
    Trace.AssertionsValid P I left :=
  Trace.AssertionsValidFrom.left_of_append I hvalid

/-! ## Validity under an unsatisfiable accumulator -/

/-- When the accumulated assumptions can never be satisfied, every assertion in
the remaining trace is vacuously valid: its guard is discharged by the
impossible antecedent, and later assumptions only strengthen an already
unsatisfiable prefix. -/
theorem Trace.AssertionsValidFrom.of_unsatisfiable_assumptions
    {P : PureExpr} (I : ConditionInterp P) {acc trace : Trace P}
    (hunsat : ∀ world, ¬ Trace.AssumptionsHold P I world acc) :
    Trace.AssertionsValidFrom P I acc trace := by
  induction trace generalizing acc with
  | nil => trivial
  | cons event rest ih =>
    cases event with
    | assert _ | check _ =>
        exact ⟨fun _ world hhold => absurd hhold (hunsat world), ih hunsat⟩
    | assume condition =>
        exact ih (fun world hhold =>
          hunsat world
            ((Trace.AssumptionsHold_append_assume I world acc condition).mp hhold).1)
    | cover _ => exact ih hunsat

/-- Chronological concatenation where the suffix need only be valid when the
prefix under the accumulated assumptions is jointly satisfiable. If that
combined prefix is unsatisfiable, the suffix's assertions are vacuously valid. -/
theorem Trace.AssertionsValidFrom.append_cond
    {P : PureExpr} (I : ConditionInterp P) {acc left right : Trace P}
    (hleft : Trace.AssertionsValidFrom P I acc left)
    (hright : Trace.Reachable P I (acc ++ left) →
      Trace.AssertionsValid P I right) :
    Trace.AssertionsValidFrom P I acc (left ++ right) := by
  induction left generalizing acc with
  | nil =>
      simp only [List.append_nil, List.nil_append] at hright ⊢
      by_cases hs : Trace.Reachable P I acc
      · exact Trace.AssertionsValidFrom.mono_assumptions I (stronger := [])
          (fun world _ c hc => by simp at hc) (hright hs)
      · exact Trace.AssertionsValidFrom.of_unsatisfiable_assumptions I
          (fun world hhold => hs ⟨world, hhold⟩)
  | cons event rest ih =>
      cases event with
      | assert condition =>
          refine ⟨hleft.1, ih hleft.2 ?_⟩
          rintro ⟨world, hhold⟩
          refine hright ⟨world, ?_⟩
          rw [Trace.AssumptionsHold_append] at hhold ⊢
          exact ⟨hhold.1,
            (Trace.assumptionsHold_cons_assert I world condition rest).mpr hhold.2⟩
      | check condition =>
          refine ⟨hleft.1, ih hleft.2 ?_⟩
          rintro ⟨world, hhold⟩
          refine hright ⟨world, ?_⟩
          rw [Trace.AssumptionsHold_append] at hhold ⊢
          exact ⟨hhold.1,
            (Trace.assumptionsHold_cons_check I world condition rest).mpr hhold.2⟩
      | assume condition =>
          show Trace.AssertionsValidFrom P I
            (acc ++ [Event.assume condition]) (rest ++ right)
          refine ih hleft ?_
          rintro ⟨world, hhold⟩
          refine hright ⟨world, ?_⟩
          rw [List.append_assoc] at hhold
          exact hhold
      | cover condition =>
          refine ih hleft ?_
          rintro ⟨world, hhold⟩
          refine hright ⟨world, ?_⟩
          rw [Trace.AssumptionsHold_append] at hhold ⊢
          exact ⟨hhold.1,
            (Trace.assumptionsHold_cons_cover I world condition rest).mpr hhold.2⟩

/-- Validity of `pre ++ rest` gives validity of `rest` under the accumulated
assumptions together with those of `pre`. -/
private theorem Trace.AssertionsValidFromP.split {P : PureExpr} (I : ConditionInterp P)
    {keep : EventArg P → Prop} :
    ∀ (pre rest acc : Trace P),
      Trace.AssertionsValidFromP P I keep acc (pre ++ rest) →
      Trace.AssertionsValidFromP P I keep (acc ++ pre) rest
  | [], rest, acc, h => by simpa using h
  | (.assume c) :: pre, rest, acc, h => by
    simp only [List.cons_append, Trace.AssertionsValidFromP] at h
    have := Trace.AssertionsValidFromP.split I pre rest _ h
    simpa [List.append_assoc] using this
  | (.assert c) :: pre, rest, acc, h | (.check c) :: pre, rest, acc, h => by
    simp only [List.cons_append, Trace.AssertionsValidFromP] at h
    exact Trace.AssertionsValidFromP.mono_assumptions I keep
      (fun _ hw c' hc' => hw c' (by
        rcases List.mem_append.mp hc' with hc' | hc'
        · exact List.mem_append_left _ hc'
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')))
      (Trace.AssertionsValidFromP.split I pre rest acc h.2)
  | (.cover c) :: pre, rest, acc, h => by
    simp only [List.cons_append, Trace.AssertionsValidFromP] at h
    exact Trace.AssertionsValidFromP.mono_assumptions I keep
      (fun _ hw c' hc' => hw c' (by
        rcases List.mem_append.mp hc' with hc' | hc'
        · exact List.mem_append_left _ hc'
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')))
      (Trace.AssertionsValidFromP.split I pre rest acc h)

/-- A valid trace stays valid for any of its suffixes once the assumptions of
the dropped prefix hold in every world. -/
theorem Trace.AssertionsValid.suffix {P : PureExpr} (I : ConditionInterp P)
    (pre rest : Trace P) (hpre : ∀ c, Event.assume c ∈ pre → ∀ world, I.holds world c)
    (h : Trace.AssertionsValid P I (pre ++ rest)) :
    Trace.AssertionsValid P I rest :=
  Trace.AssertionsValidFromP.mono_assumptions I _ (weaker := []) (stronger := [] ++ pre)
    (fun world _ c hc => hpre c (by simpa using hc) world)
    (Trace.AssertionsValidFromP.split I pre rest [] h)

/-- Sequencing rule for assertion validity: the prefix is valid, and the suffix
need only be valid when the prefix is reachable. -/
theorem Trace.AssertionsValid.append_of_reachable_left
    {P : PureExpr} (I : ConditionInterp P) {left right : Trace P}
    (hleft : Trace.AssertionsValid P I left)
    (hright : Trace.Reachable P I left → Trace.AssertionsValid P I right) :
    Trace.AssertionsValid P I (left ++ right) := by
  refine Trace.AssertionsValidFrom.append_cond I hleft (fun hex => hright ?_)
  simpa using hex

/-! ## Validity under pointwise event matching -/

/-- Assumptions remain satisfied across same-kind event matching when the
condition interpretation is stable under the argument relation. -/
theorem Trace.AssumptionsHold_matches_transfer {P : PureExpr}
    {I : ConditionInterp P} {ArgRel : EventArg P → EventArg P → Prop}
    (hstable : I.StableUnder ArgRel) {world : I.World} :
    ∀ {source target : Trace P},
      List.Rel₂ (Event.Matches ArgRel) source target →
      Trace.AssumptionsHold P I world source →
      Trace.AssumptionsHold P I world target
  | _, _, .nil, h => h
  | .assume source :: _, .assume target :: _, .cons harg hrest, h =>
      fun condition hmem => by
        rcases List.mem_cons.mp hmem with heq | hmem
        · have : condition = target := Event.assume.inj heq
          subst condition
          exact (hstable world source target harg).mp
            (h source List.mem_cons_self)
        · exact Trace.AssumptionsHold_matches_transfer hstable hrest
            (fun c hc => h c (List.mem_cons_of_mem _ hc)) condition hmem
  | .assert _ :: _, .assert _ :: _, .cons _ hrest, h
  | .check _ :: _, .check _ :: _, .cons _ hrest, h
  | .cover _ :: _, .cover _ :: _, .cons _ hrest, h =>
      fun condition hmem => by
        rcases List.mem_cons.mp hmem with heq | hmem
        · cases heq
        · exact Trace.AssumptionsHold_matches_transfer hstable hrest
            (fun c hc => h c (List.mem_cons_of_mem _ hc)) condition hmem
  | .assert _ :: _, .assume _ :: _, .cons harg _, _
  | .assert _ :: _, .check _ :: _, .cons harg _, _
  | .assert _ :: _, .cover _ :: _, .cons harg _, _
  | .check _ :: _, .assert _ :: _, .cons harg _, _
  | .check _ :: _, .assume _ :: _, .cons harg _, _
  | .check _ :: _, .cover _ :: _, .cons harg _, _
  | .assume _ :: _, .assert _ :: _, .cons harg _, _
  | .assume _ :: _, .check _ :: _, .cons harg _, _
  | .assume _ :: _, .cover _ :: _, .cons harg _, _
  | .cover _ :: _, .assert _ :: _, .cons harg _, _
  | .cover _ :: _, .check _ :: _, .cons harg _, _
  | .cover _ :: _, .assume _ :: _, .cons harg _, _ => by
      simp [Event.Matches] at harg

/-- Pointwise same-kind event matching reflects assertion validity when related
arguments preserve assertion identity and interpreted truth. -/
theorem Trace.AssertionValidFrom_matches_reflect {P : PureExpr}
    {I : ConditionInterp P} {ArgRel : EventArg P → EventArg P → Prop}
    (hstable : I.StableUnder ArgRel)
    (hsame : ∀ {source target}, ArgRel source target →
      source.label = target.label ∧ source.metadata = target.metadata)
    (aid : AssertId P) :
    ∀ {assumptions assumptions' source target : Trace P},
      List.Rel₂ (Event.Matches ArgRel) assumptions assumptions' →
      List.Rel₂ (Event.Matches ArgRel) source target →
      Trace.AssertionValidFrom P I aid assumptions' target →
      Trace.AssertionValidFrom P I aid assumptions source
  | _, _, _, _, _, .nil, _ => trivial
  | _, _, .assume _ :: _, .assume _ :: _, hassumptions,
      .cons harg hrest, h =>
      (Trace.AssertionValidFrom_matches_reflect hstable hsame aid
        (hassumptions.append (.cons harg .nil)) hrest h :)
  | _, _, .assert source :: _, .assert target :: _, hassumptions,
      .cons harg hrest, h
  | _, _, .check source :: _, .check target :: _, hassumptions,
      .cons harg hrest, h =>
      have hfields := hsame harg
      ⟨fun hkeep world hholds =>
          (hstable world source target harg).mpr
            (h.1 ⟨hfields.1.symm.trans hkeep.1,
                    hfields.2.symm.trans hkeep.2⟩ world
              (Trace.AssumptionsHold_matches_transfer hstable hassumptions hholds)),
        (Trace.AssertionValidFrom_matches_reflect hstable hsame aid
          hassumptions hrest h.2 :)
      ⟩
  | _, _, .cover _ :: _, .cover _ :: _, hassumptions, .cons _ hrest, h =>
      (Trace.AssertionValidFrom_matches_reflect hstable hsame aid
        hassumptions hrest h :)
  | _, _, .assert _ :: _, .assume _ :: _, _, .cons harg _, _
  | _, _, .assert _ :: _, .check _ :: _, _, .cons harg _, _
  | _, _, .assert _ :: _, .cover _ :: _, _, .cons harg _, _
  | _, _, .check _ :: _, .assert _ :: _, _, .cons harg _, _
  | _, _, .check _ :: _, .assume _ :: _, _, .cons harg _, _
  | _, _, .check _ :: _, .cover _ :: _, _, .cons harg _, _
  | _, _, .assume _ :: _, .assert _ :: _, _, .cons harg _, _
  | _, _, .assume _ :: _, .check _ :: _, _, .cons harg _, _
  | _, _, .assume _ :: _, .cover _ :: _, _, .cons harg _, _
  | _, _, .cover _ :: _, .assert _ :: _, _, .cons harg _, _
  | _, _, .cover _ :: _, .check _ :: _, _, .cons harg _, _
  | _, _, .cover _ :: _, .assume _ :: _, _, .cons harg _, _ => by
      simp [Event.Matches] at harg

/-! ## Validity under trace-environment extension -/

/-- Assumptions remain satisfied when each captured event argument is extended
and the interpretation is stable under that extension. -/
theorem Trace.AssumptionsHold_transfer {P : PureExpr}
    {I : ConditionInterp P} {Extra : P.Ident → Prop}
    (hstable : I.StableUnderExtendsEnv Extra) {world : I.World} :
    ∀ {source target : Trace P},
      List.Rel₂ (Event.ExtendsEnv Extra) source target →
      Trace.AssumptionsHold P I world source →
      Trace.AssumptionsHold P I world target :=
  Trace.AssumptionsHold_matches_transfer hstable

/-- Pointwise event-argument extension reflects per-identifier assertion
validity from a target trace to its source trace. -/
theorem Trace.AssertionValidFrom_reflect {P : PureExpr}
    {I : ConditionInterp P} {Extra : P.Ident → Prop}
    (hstable : I.StableUnderExtendsEnv Extra) (aid : AssertId P) :
    ∀ {assumptions assumptions' source target : Trace P},
      List.Rel₂ (Event.ExtendsEnv Extra) assumptions assumptions' →
      List.Rel₂ (Event.ExtendsEnv Extra) source target →
      Trace.AssertionValidFrom P I aid assumptions' target →
      Trace.AssertionValidFrom P I aid assumptions source :=
  Trace.AssertionValidFrom_matches_reflect hstable
    (fun ⟨_, _, hlabel, _, hmd⟩ => ⟨hlabel, hmd⟩) aid

/-! ## Validity occurrence by occurrence -/

/-- An occurrence of an assertion (`assert` or `check`) with condition `c` in a trace headed
by `e` is either `e` itself, or an occurrence in the tail. -/
private theorem Trace.assertionOccurrence_cons {P : PureExpr} {e : Event P}
    {rest pre post : Trace P} {c : EventArg P}
    (h : e :: rest = pre ++ Event.assert c :: post ∨ e :: rest = pre ++ Event.check c :: post) :
    (pre = [] ∧ (e = Event.assert c ∨ e = Event.check c)) ∨
      ∃ pre', pre = e :: pre' ∧
        (rest = pre' ++ Event.assert c :: post ∨ rest = pre' ++ Event.check c :: post) := by
  cases pre with
  | nil =>
    left
    refine ⟨rfl, ?_⟩
    rcases h with h | h <;> simp only [List.nil_append, List.cons.injEq] at h <;> simp [h.1]
  | cons p pre =>
    right
    refine ⟨pre, ?_, ?_⟩ <;> rcases h with h | h <;>
      simp only [List.cons_append, List.cons.injEq] at h <;> simp [h]

/-- Filtered assertion validity holds exactly when every kept assertion occurrence (an `assert`
or a `check` event) holds in every world satisfying the accumulated assumptions and the
assumptions before it. -/
theorem Trace.AssertionsValidFromP_iff_occurrences {P : PureExpr} (I : ConditionInterp P)
    (keep : EventArg P → Prop) {acc trace : Trace P} :
    Trace.AssertionsValidFromP P I keep acc trace ↔
      ∀ pre c post,
        (trace = pre ++ Event.assert c :: post ∨ trace = pre ++ Event.check c :: post) →
        keep c →
        ∀ world, Trace.AssumptionsHold P I world (acc ++ pre) → I.holds world c := by
  induction trace generalizing acc with
  | nil =>
    simp only [Trace.AssertionsValidFromP, true_iff]
    intro pre c post hpre
    rcases hpre with hpre | hpre <;> simp at hpre
  | cons ev rest ih =>
    cases ev with
    | assume a =>
      simp only [Trace.AssertionsValidFromP, ih]
      constructor
      · intro h pre c post hpre hk w hw
        rcases Trace.assertionOccurrence_cons hpre with ⟨rfl, he | he⟩ | ⟨pre', rfl, hpre'⟩
        · cases he
        · cases he
        · exact h pre' c post hpre' hk w (by simpa using hw)
      · intro h pre c post hpre hk w hw
        exact h (.assume a :: pre) c post (by rcases hpre with hpre | hpre <;> simp [hpre])
          hk w (by simpa using hw)
    | assert a =>
      simp only [Trace.AssertionsValidFromP, ih]
      constructor
      · rintro ⟨h1, h2⟩ pre c post hpre hk w hw
        rcases Trace.assertionOccurrence_cons hpre with ⟨rfl, he | he⟩ | ⟨pre', rfl, hpre'⟩
        · cases he
          exact h1 hk w (by simpa using hw)
        · cases he
        · refine h2 pre' c post hpre' hk w ?_
          rw [Trace.AssumptionsHold_append] at hw ⊢
          exact ⟨hw.1, (Trace.assumptionsHold_cons_assert I w a pre').1 hw.2⟩
      · intro h
        refine ⟨fun hk w hw => h [] a rest (.inl rfl) hk w (by simpa using hw), ?_⟩
        intro pre c post hpre hk w hw
        refine h (.assert a :: pre) c post (by rcases hpre with hpre | hpre <;> simp [hpre])
          hk w ?_
        rw [Trace.AssumptionsHold_append] at hw ⊢
        exact ⟨hw.1, (Trace.assumptionsHold_cons_assert I w a pre).2 hw.2⟩
    | check a =>
      simp only [Trace.AssertionsValidFromP, ih]
      constructor
      · rintro ⟨h1, h2⟩ pre c post hpre hk w hw
        rcases Trace.assertionOccurrence_cons hpre with ⟨rfl, he | he⟩ | ⟨pre', rfl, hpre'⟩
        · cases he
        · cases he
          exact h1 hk w (by simpa using hw)
        · refine h2 pre' c post hpre' hk w ?_
          rw [Trace.AssumptionsHold_append] at hw ⊢
          exact ⟨hw.1, (Trace.assumptionsHold_cons_check I w a pre').1 hw.2⟩
      · intro h
        refine ⟨fun hk w hw => h [] a rest (.inr rfl) hk w (by simpa using hw), ?_⟩
        intro pre c post hpre hk w hw
        refine h (.check a :: pre) c post (by rcases hpre with hpre | hpre <;> simp [hpre])
          hk w ?_
        rw [Trace.AssumptionsHold_append] at hw ⊢
        exact ⟨hw.1, (Trace.assumptionsHold_cons_check I w a pre).2 hw.2⟩
    | cover a =>
      simp only [Trace.AssertionsValidFromP, ih]
      constructor
      · intro h pre c post hpre hk w hw
        rcases Trace.assertionOccurrence_cons hpre with ⟨rfl, he | he⟩ | ⟨pre', rfl, hpre'⟩
        · cases he
        · cases he
        · refine h pre' c post hpre' hk w ?_
          rw [Trace.AssumptionsHold_append] at hw ⊢
          exact ⟨hw.1, (Trace.assumptionsHold_cons_cover I w a pre').1 hw.2⟩
      · intro h pre c post hpre hk w hw
        refine h (.cover a :: pre) c post (by rcases hpre with hpre | hpre <;> simp [hpre])
          hk w ?_
        rw [Trace.AssumptionsHold_append] at hw ⊢
        exact ⟨hw.1, (Trace.assumptionsHold_cons_cover I w a pre).2 hw.2⟩

/-- An assertion identifier is valid in a trace exactly when every occurrence (an `assert` or a
`check` event) holds in every
world satisfying the assumptions before it. -/
theorem Trace.AssertionValid_iff_occurrences {P : PureExpr} (I : ConditionInterp P)
    (aid : AssertId P) {trace : Trace P} :
    Trace.AssertionValid P I aid trace ↔
      ∀ pre c post,
        (trace = pre ++ Event.assert c :: post ∨ trace = pre ++ Event.check c :: post) →
        c.label = aid.label → c.metadata = aid.md →
        ∀ world, Trace.AssumptionsHold P I world pre → I.holds world c := by
  unfold Trace.AssertionValid Trace.AssertionValidFrom
  rw [Trace.AssertionsValidFromP_iff_occurrences]
  exact ⟨fun h pre c post hp hl hm w hw => h pre c post hp ⟨hl, hm⟩ w (by simpa using hw),
    fun h pre c post hp hk w hw => h pre c post hp hk.1 hk.2 w (by simpa using hw)⟩

/-- Every assertion of a trace is valid exactly when every occurrence (an `assert` or a `check`
event) holds in every world
satisfying the assumptions before it. -/
theorem Trace.AssertionsValid_iff_occurrences {P : PureExpr} (I : ConditionInterp P)
    {trace : Trace P} :
    Trace.AssertionsValid P I trace ↔
      ∀ pre c post,
        (trace = pre ++ Event.assert c :: post ∨ trace = pre ++ Event.check c :: post) →
        ∀ world, Trace.AssumptionsHold P I world pre → I.holds world c := by
  unfold Trace.AssertionsValid Trace.AssertionsValidFrom
  rw [Trace.AssertionsValidFromP_iff_occurrences]
  exact ⟨fun h pre c post hp w hw => h pre c post hp trivial w (by simpa using hw),
    fun h pre c post hp _ w hw => h pre c post hp w (by simpa using hw)⟩

/-- With assumptions `acc` before it, a trace has valid assertions exactly when, in every
    world satisfying `acc`, its assertions hold there. -/
private theorem Trace.AssertionsValidFrom_iff_assertionsHoldIn {P : PureExpr}
    (I : ConditionInterp P) :
    ∀ (acc trace : Trace P), Trace.AssertionsValidFrom P I acc trace ↔
      ∀ world, Trace.AssumptionsHold P I world acc → Trace.AssertionsHoldIn P I world trace
  | _, [] => by simp [Trace.AssertionsValidFrom, Trace.AssertionsValidFromP,
      Trace.AssertionsHoldIn]
  | acc, Event.assume c :: rest => by
    simp only [Trace.AssertionsValidFrom, Trace.AssertionsValidFromP, Trace.AssertionsHoldIn]
    rw [show Trace.AssertionsValidFromP P I (fun _ => True) (acc ++ [Event.assume c]) rest ↔ _
      from Trace.AssertionsValidFrom_iff_assertionsHoldIn I (acc ++ [Event.assume c]) rest]
    simp only [Trace.AssumptionsHold_append, Trace.assumptionsHold_cons_assume]
    exact ⟨fun h w ha hc => h w ⟨ha, hc, fun _ h => nomatch h⟩,
      fun h w ⟨ha, hc, _⟩ => h w ha hc⟩
  | acc, Event.assert c :: rest | acc, Event.check c :: rest => by
    simp only [Trace.AssertionsValidFrom, Trace.AssertionsValidFromP, Trace.AssertionsHoldIn]
    rw [show Trace.AssertionsValidFromP P I (fun _ => True) acc rest ↔ _
      from Trace.AssertionsValidFrom_iff_assertionsHoldIn I acc rest]
    exact ⟨fun ⟨h1, h2⟩ w ha => ⟨h1 trivial w ha, h2 w ha⟩,
      fun h => ⟨fun _ w ha => (h w ha).1, fun w ha => (h w ha).2⟩⟩
  | acc, Event.cover _ :: rest => by
    simp only [Trace.AssertionsValidFrom, Trace.AssertionsValidFromP, Trace.AssertionsHoldIn]
    exact Trace.AssertionsValidFrom_iff_assertionsHoldIn I acc rest

/-- **Assertion validity, world by world.**  A trace has valid assertions exactly when, in
    every world, its assertions hold there, each where the assumptions before it hold. -/
theorem Trace.AssertionsValid_iff_assertionsHoldIn {P : PureExpr} (I : ConditionInterp P)
    (trace : Trace P) :
    Trace.AssertionsValid P I trace ↔ ∀ world, Trace.AssertionsHoldIn P I world trace := by
  unfold Trace.AssertionsValid
  rw [Trace.AssertionsValidFrom_iff_assertionsHoldIn I [] trace]
  exact ⟨fun h w => h w (fun _ h => nomatch h), fun h w _ => h w⟩

/-- The assertions of `left ++ right` hold in `world` when those of `left` do, and those of
    `right` do whenever the assumptions of `left` hold in `world`. -/
theorem Trace.AssertionsHoldIn.append {P : PureExpr} {I : ConditionInterp P}
    {world : I.World} :
    ∀ {left : Trace P} {right : Trace P}, Trace.AssertionsHoldIn P I world left →
      (Trace.AssumptionsHold P I world left → Trace.AssertionsHoldIn P I world right) →
      Trace.AssertionsHoldIn P I world (left ++ right)
  | [], _, _, hr => hr (fun _ h => nomatch h)
  | Event.assume _ :: _, _, hl, hr => fun hc =>
    Trace.AssertionsHoldIn.append (hl hc) fun ha =>
      hr ((Trace.assumptionsHold_cons_assume I world _ _).2 ⟨hc, ha⟩)
  | Event.assert _ :: _, _, hl, hr =>
    ⟨hl.1, Trace.AssertionsHoldIn.append hl.2 fun ha =>
      hr ((Trace.assumptionsHold_cons_assert I world _ _).2 ha)⟩
  | Event.check _ :: _, _, hl, hr =>
    ⟨hl.1, Trace.AssertionsHoldIn.append hl.2 fun ha =>
      hr ((Trace.assumptionsHold_cons_check I world _ _).2 ha)⟩
  | Event.cover _ :: tail, _, hl, hr =>
    Trace.AssertionsHoldIn.append (left := tail) hl
      fun ha => hr ((Trace.assumptionsHold_cons_cover I world _ _).2 ha)

/-- The empty trace has valid assertions. -/
theorem Trace.AssertionsValid.nil {P : PureExpr} {I : ConditionInterp P} :
    Trace.AssertionsValid P I [] := by
  simp [Trace.AssertionsValid, Trace.AssertionsValidFrom, Trace.AssertionsValidFromP]

/-- The assertions of `left ++ right` holding in `world`, where the assumptions of `left` hold,
    give those of `right`. -/
theorem Trace.AssertionsHoldIn.right_of_append {P : PureExpr} {I : ConditionInterp P}
    {world : I.World} :
    ∀ {left right : Trace P}, Trace.AssertionsHoldIn P I world (left ++ right) →
      Trace.AssumptionsHold P I world left → Trace.AssertionsHoldIn P I world right
  | [], _, h, _ => h
  | Event.assume c :: left, _, h, ha =>
    Trace.AssertionsHoldIn.right_of_append (left := left) (h (ha c List.mem_cons_self))
      fun c' hc => ha c' (List.mem_cons_of_mem _ hc)
  | Event.assert _ :: left, _, h, ha | Event.check _ :: left, _, h, ha =>
    Trace.AssertionsHoldIn.right_of_append (left := left) h.2
      fun c' hc => ha c' (List.mem_cons_of_mem _ hc)
  | Event.cover _ :: left, _, h, ha =>
    Trace.AssertionsHoldIn.right_of_append (left := left) h
      fun c' hc => ha c' (List.mem_cons_of_mem _ hc)

/-- The assertions of `left ++ right` hold in `world` exactly when those of `left` do, and those
    of `right` do whenever the assumptions of `left` hold in `world`. -/
theorem Trace.AssertionsHoldIn.append_iff {P : PureExpr} {I : ConditionInterp P}
    {world : I.World} :
    ∀ {left : Trace P} {right : Trace P}, Trace.AssertionsHoldIn P I world (left ++ right) ↔
      Trace.AssertionsHoldIn P I world left ∧
        (Trace.AssumptionsHold P I world left → Trace.AssertionsHoldIn P I world right)
  | [], _ => ⟨fun h => ⟨trivial, fun _ => h⟩, fun h => h.2 (fun _ h => nomatch h)⟩
  | Event.assume c :: tail, right => by
    simp only [List.cons_append, Trace.AssertionsHoldIn, Trace.assumptionsHold_cons_assume]
    refine ⟨fun h => ⟨fun hc => (Trace.AssertionsHoldIn.append_iff.1 (h hc)).1,
      fun ⟨hc, ha⟩ => (Trace.AssertionsHoldIn.append_iff.1 (h hc)).2 ha⟩,
      fun ⟨hl, hr⟩ hc => Trace.AssertionsHoldIn.append_iff.2 ⟨hl hc, fun ha => hr ⟨hc, ha⟩⟩⟩
  | Event.assert c :: tail, right => by
    simp only [List.cons_append, Trace.AssertionsHoldIn, Trace.assumptionsHold_cons_assert]
    rw [Trace.AssertionsHoldIn.append_iff (left := tail)]
    exact ⟨fun ⟨hc, hl, hr⟩ => ⟨⟨hc, hl⟩, hr⟩, fun ⟨⟨hc, hl⟩, hr⟩ => ⟨hc, hl, hr⟩⟩
  | Event.check c :: tail, right => by
    simp only [List.cons_append, Trace.AssertionsHoldIn, Trace.assumptionsHold_cons_check]
    rw [Trace.AssertionsHoldIn.append_iff (left := tail)]
    exact ⟨fun ⟨hc, hl, hr⟩ => ⟨⟨hc, hl⟩, hr⟩, fun ⟨⟨hc, hl⟩, hr⟩ => ⟨hc, hl, hr⟩⟩
  | Event.cover c :: tail, right => by
    simp only [List.cons_append, Trace.AssertionsHoldIn, Trace.assumptionsHold_cons_cover]
    exact Trace.AssertionsHoldIn.append_iff (left := tail)

/-- The assertions of a trace of assertions hold in a world exactly when each of them does. -/
theorem Trace.AssertionsHoldIn.iff_of_forall_assert {P : PureExpr} {I : ConditionInterp P}
    {world : I.World} : ∀ {trace : Trace P}, (∀ e ∈ trace, ∃ c, e = .assert c) →
      (Trace.AssertionsHoldIn P I world trace ↔ ∀ c, Event.assert c ∈ trace → I.holds world c)
  | [], _ => by simp [Trace.AssertionsHoldIn]
  | e :: rest, h => by
    obtain ⟨c, rfl⟩ := h e (.head _)
    simp only [Trace.AssertionsHoldIn, List.mem_cons, Event.assert.injEq]
    rw [Trace.AssertionsHoldIn.iff_of_forall_assert fun e he => h e (.tail _ he)]
    exact ⟨fun ⟨hc, hr⟩ c' hc' => hc'.elim (fun he => he ▸ hc) (hr c'),
      fun hall => ⟨hall c (.inl rfl), fun c' hc' => hall c' (.inr hc')⟩⟩

/-- A trace of assertions has its assumptions hold in every world. -/
theorem Trace.AssumptionsHold.of_forall_assert {P : PureExpr} {I : ConditionInterp P}
    {world : I.World} {trace : Trace P} (h : ∀ e ∈ trace, ∃ c, e = .assert c) :
    Trace.AssumptionsHold P I world trace := fun c hc => by
  obtain ⟨_, he⟩ := h _ hc
  cases he

/-- The assumptions of `trace` hold in `world` under `I` exactly when those of `trace` with
    its factories mapped by `φ` hold in `world'` under `I'`, when each condition of `trace`
    holds in the first exactly when its image does in the second. -/
theorem Trace.AssumptionsHold.mapFactory_iff {P : PureExpr} {I I' : ConditionInterp P}
    {world : I.World} {world' : I'.World} {φ : P.Factory → P.Factory} {trace : Trace P}
    (h : ∀ e ∈ trace, I.holds world e.condition ↔
      I'.holds world' (e.condition.mapFactory φ)) :
    Trace.AssumptionsHold P I world trace ↔
      Trace.AssumptionsHold P I' world' (trace.map (Event.mapFactory φ)) := by
  simp only [Trace.AssumptionsHold, List.mem_map]
  constructor
  · rintro hA c ⟨e, he, hc⟩
    cases e <;> simp only [Event.mapFactory, reduceCtorEq, Event.assume.injEq] at hc
    subst hc
    exact (h _ he).1 (hA _ he)
  · intro hA c hc
    exact (h _ hc).2 (hA _ ⟨_, hc, rfl⟩)

/-- The assertions of `trace` hold in `world` under `I` exactly when those of `trace` with its
    factories mapped by `φ` hold in `world'` under `I'`, as `AssumptionsHold.mapFactory_iff`. -/
theorem Trace.AssertionsHoldIn.mapFactory_iff {P : PureExpr} {I I' : ConditionInterp P}
    {world : I.World} {world' : I'.World} {φ : P.Factory → P.Factory} :
    ∀ {trace : Trace P}, (∀ e ∈ trace, I.holds world e.condition ↔
      I'.holds world' (e.condition.mapFactory φ)) →
    (Trace.AssertionsHoldIn P I world trace ↔
      Trace.AssertionsHoldIn P I' world' (trace.map (Event.mapFactory φ)))
  | [], _ => Iff.rfl
  | e :: rest, h => by
    have ih := Trace.AssertionsHoldIn.mapFactory_iff (trace := rest)
      fun e he => h e (.tail _ he)
    have he := h e (.head _)
    cases e <;>
      simp only [List.map_cons, Event.mapFactory, Trace.AssertionsHoldIn, Event.condition] at he ⊢
    · exact and_congr he ih
    · exact and_congr he ih
    · exact imp_congr he ih
    · exact ih

end -- public section
end Imperative
