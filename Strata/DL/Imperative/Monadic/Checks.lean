/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Logic.TraceInterp

/-! # Check readings of event traces

A *check reading* `chk` decides whether the condition of an event holds. A *check* is an
assertion (an `assert` or a `check` event) or an assumption; covers are never checks.
`ChecksPass chk tr` says every check of `tr` holds, and `FirstRejectIsAssert chk tr` says the
first rejected check of `tr` is an assertion. For a condition interpretation `I` and a world `w`,
`chkOf I w` reads conditions in `w`.

`chkKeep I keep w` reads only the assertions selected by `keep`.

Key definitions: `Event.isCheck`, `ChecksPass`, `FirstRejectIsAssert`, `chkOf`, `chkKeep`. Key
theorems: `ChecksPass.append`, `FirstRejectIsAssert.append`, `assertionsValid_iff_noRejectedAssert` (assertion validity of a trace is the absence of
a world whose first rejected check is an assertion) and `assertionValid_iff_noRejectedAssert`
(the same for one assertion, read by `chkKeep`).
-/

namespace Imperative.Monadic

public section

universe u w

variable {P : PureExpr.{u}}

/-- An event is a check when it is an assertion, a check-only assertion or an assumption. -/
@[expose] def _root_.Imperative.Event.isCheck : Event P → Bool
  | .cover _ => false
  | .assert _ | .check _ | .assume _ => true

/-- Every check of `tr` holds under the reading `chk`. -/
@[expose] def ChecksPass (chk : Event P → Bool) (tr : Trace P) : Prop :=
  ∀ e ∈ tr, e.isCheck = true → chk e = true

/-- The first check of `tr` that `chk` rejects is an assertion (an `assert` or a `check`
    event, `Event.isAssertion`). -/
@[expose] def FirstRejectIsAssert (chk : Event P → Bool) (tr : Trace P) : Prop :=
  ∃ pre e post, tr = pre ++ e :: post ∧ ChecksPass chk pre ∧ e.isAssertion = true ∧
    chk e = false

/-- The check reading of an interpretation in a world: an event's condition holds in `w`. -/
@[expose] noncomputable def chkOf (I : ConditionInterp.{u, w} P) (w : I.World) : Event P → Bool :=
  fun e => open Classical in decide (I.holds w e.condition)

/-- `chkOf I w` accepts an event exactly when its condition holds in `w`. -/
private theorem chkOf_eq_true {I : ConditionInterp.{u, w} P} {w : I.World} {e : Event P} :
    chkOf I w e = true ↔ I.holds w e.condition := by
  simp [chkOf]

/-- `chkOf I w` rejects an event exactly when its condition fails in `w`. -/
private theorem chkOf_eq_false {I : ConditionInterp.{u, w} P} {w : I.World} {e : Event P} :
    chkOf I w e = false ↔ ¬ I.holds w e.condition := by
  simp [chkOf]

/-- The first rejected check of `e :: tr` is an assertion exactly when `e` is a rejected
    assertion, or `e` is not a rejected check and the first rejected check of `tr` is an
    assertion. -/
private theorem firstRejectIsAssert_cons {chk : Event P → Bool} {e : Event P} {tr : Trace P} :
    FirstRejectIsAssert chk (e :: tr) ↔
      (e.isAssertion = true ∧ chk e = false) ∨
        ((e.isCheck = true → chk e = true) ∧ FirstRejectIsAssert chk tr) := by
  constructor
  · rintro ⟨_ | ⟨x, pre⟩, a, post, h, hp, hae, ha⟩
    · cases h
      exact .inl ⟨hae, ha⟩
    · cases h
      exact .inr ⟨hp e (List.mem_cons_self ..), pre, a, post, rfl,
        fun y hy => hp y (List.mem_cons_of_mem _ hy), hae, ha⟩
  · rintro (⟨hae, ha⟩ | ⟨he, pre, a, post, rfl, hp, hae, ha⟩)
    · exact ⟨[], e, tr, rfl, nofun, hae, ha⟩
    · refine ⟨e :: pre, a, post, rfl, fun y hy => ?_, hae, ha⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact he
      · exact hp y hy

/-- The empty trace rejects no check, so its first rejected check is never an assertion. -/
private theorem not_firstRejectIsAssert_nil {chk : Event P → Bool} :
    ¬ FirstRejectIsAssert chk ([] : Trace P) := by
  rintro ⟨_ | _, _, _, h, -⟩ <;> cases h

/-- The checks of a concatenation pass exactly when the checks of both parts pass. -/
theorem ChecksPass.append {chk : Event P → Bool} {A B : Trace P} :
    ChecksPass chk (A ++ B) ↔ ChecksPass chk A ∧ ChecksPass chk B :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩,
    fun ⟨hA, hB⟩ e he => (List.mem_append.1 he).elim (hA e) (hB e)⟩

/-- The first rejected check of a concatenation is an assertion when it is one of the first part,
    or when every check of the first part passes and it is one of the second part. -/
theorem FirstRejectIsAssert.append {chk : Event P → Bool} {A B : Trace P}
    (h : FirstRejectIsAssert chk (A ++ B)) :
    FirstRejectIsAssert chk A ∨ (ChecksPass chk A ∧ FirstRejectIsAssert chk B) := by
  obtain ⟨pre, a, post, heq, hp, hae, ha⟩ := h
  rcases List.append_eq_append_iff.1 heq with ⟨a', rfl, rfl⟩ | ⟨c', rfl, hc⟩
  · exact .inr ⟨fun e he => hp e (List.mem_append_left _ he), a', a, post, rfl,
      fun e he => hp e (List.mem_append_right _ he), hae, ha⟩
  · rcases c' with _ | ⟨x, c''⟩
    · exact .inr ⟨by simpa using hp, [], a, post, by simpa using hc.symm, nofun, hae, ha⟩
    · obtain ⟨rfl, -⟩ := List.cons.inj hc
      exact .inl ⟨pre, a, c'', rfl, hp, hae, ha⟩

/-- Assertion validity from accumulated assumptions `as` is the absence of a world that
    satisfies `as` and whose first rejected check of `tr` is an assertion. -/
private theorem assertionsValidFrom_iff (I : ConditionInterp.{u, w} P) (tr as : Trace P) :
    Trace.AssertionsValidFrom P I as tr ↔
      ∀ w : I.World, Trace.AssumptionsHold P I w as → ¬ FirstRejectIsAssert (chkOf I w) tr := by
  induction tr generalizing as with
  | nil => exact ⟨fun _ _ _ => not_firstRejectIsAssert_nil, fun _ => trivial⟩
  | cons e tr ih =>
    have hcons : ∀ w : I.World, FirstRejectIsAssert (chkOf I w) (e :: tr) ↔ _ :=
      fun w => firstRejectIsAssert_cons
    cases e with
    | assume c =>
      simp only [Trace.AssertionsValidFromP, ih, hcons, Trace.AssumptionsHold, List.mem_append,
        List.mem_singleton, Event.assume.injEq, chkOf_eq_true, chkOf_eq_false, Event.condition,
        Event.isCheck, Event.isAssertion, Bool.false_eq_true, forall_const, false_and, false_or]
      exact ⟨fun h w has ⟨hc, hr⟩ => h w (fun d hd => hd.elim (has d) (· ▸ hc)) hr,
        fun h w has hr => h w (fun d hd => has d (.inl hd)) ⟨has c (.inr rfl), hr⟩⟩
    | assert c | check c =>
      simp only [Trace.AssertionsValidFromP, ih, hcons, chkOf_eq_true, chkOf_eq_false,
        Event.condition, Event.isCheck, Event.isAssertion, true_and, forall_const]
      exact ⟨fun ⟨h1, h2⟩ w has h => h.elim (· (h1 w has)) fun ⟨_, hr⟩ => h2 w has hr,
        fun h => ⟨fun w has => Classical.byContradiction fun hc => h w has (.inl hc),
          fun w has hr => h w has (.inr ⟨Classical.byContradiction fun hc => h w has (.inl hc),
            hr⟩)⟩⟩
    | cover c =>
      simp only [Trace.AssertionsValidFromP, ih, hcons, Event.isCheck, Event.isAssertion,
        Bool.false_eq_true, false_and, false_or, false_implies, true_and]

/-- **Both directions.** A trace is assertion-valid under `I` exactly when no world rejects an
    assertion before every other check: in each world, the first rejected check, if any, is an
    assumption. -/
theorem assertionsValid_iff_noRejectedAssert (I : ConditionInterp.{u, w} P) (tr : Trace P) :
    Trace.AssertionsValid P I tr ↔ ∀ w : I.World, ¬ FirstRejectIsAssert (chkOf I w) tr :=
  (assertionsValidFrom_iff I tr []).trans
    ⟨fun h w => h w nofun, fun h w _ => h w⟩

/-- The check reading of an interpretation in a world for the assertions selected by `keep`: a
    selected assertion or check-only assertion is accepted when its condition holds in `w`, any
    other assertion is accepted, and an assumption or a cover is read in `w`. -/
@[expose] noncomputable def chkKeep (I : ConditionInterp.{u, w} P) (keep : EventArg P → Prop)
    (w : I.World) : Event P → Bool
  | .assert c | .check c => open Classical in decide (keep c → I.holds w c)
  | e@(.assume _) | e@(.cover _) => chkOf I w e

/-- Validity of the assertions selected by `keep`, from accumulated assumptions `as`, is the
    absence of a world that satisfies `as` and whose first check of `tr` rejected by
    `chkKeep I keep` is an assertion. -/
private theorem assertionsValidFromP_iff (I : ConditionInterp.{u, w} P) (keep : EventArg P → Prop)
    (tr as : Trace P) :
    Trace.AssertionsValidFromP P I keep as tr ↔
      ∀ w : I.World, Trace.AssumptionsHold P I w as →
        ¬ FirstRejectIsAssert (chkKeep I keep w) tr := by
  induction tr generalizing as with
  | nil => exact ⟨fun _ _ _ => not_firstRejectIsAssert_nil, fun _ => trivial⟩
  | cons e tr ih =>
    have hcons : ∀ w : I.World, FirstRejectIsAssert (chkKeep I keep w) (e :: tr) ↔ _ :=
      fun w => firstRejectIsAssert_cons
    cases e with
    | assume c =>
      simp only [Trace.AssertionsValidFromP, ih, hcons, Trace.AssumptionsHold, List.mem_append,
        List.mem_singleton, Event.assume.injEq, chkKeep, chkOf_eq_true, Event.condition,
        Event.isCheck, Event.isAssertion, Bool.false_eq_true, forall_const, false_and, false_or]
      exact ⟨fun h w has ⟨hc, hr⟩ => h w (fun d hd => hd.elim (has d) (· ▸ hc)) hr,
        fun h w has hr => h w (fun d hd => has d (.inl hd)) ⟨has c (.inr rfl), hr⟩⟩
    | assert c | check c =>
      simp only [Trace.AssertionsValidFromP, ih, hcons, chkKeep, Event.isCheck,
        Event.isAssertion, true_and, forall_const, decide_eq_true_eq,
        decide_eq_false_iff_not, Classical.not_imp]
      exact ⟨fun ⟨h1, h2⟩ w has h => h.elim (fun ⟨hk, hc⟩ => hc (h1 hk w has))
          fun ⟨_, hr⟩ => h2 w has hr,
        fun h => ⟨fun hk w has => Classical.byContradiction fun hc => h w has (.inl ⟨hk, hc⟩),
          fun w has hr => h w has (.inr ⟨fun hk => Classical.byContradiction fun hc =>
            h w has (.inl ⟨hk, hc⟩), hr⟩)⟩⟩
    | cover c =>
      simp only [Trace.AssertionsValidFromP, ih, hcons, Event.isCheck, Event.isAssertion,
        Bool.false_eq_true, false_and, false_or, false_implies, true_and]

/-- **Both directions.** Assertion `aid` is valid on a trace under `I` exactly when no world
    rejects an occurrence of `aid` before every other check that `chkKeep` reads: in each world,
    the first rejected check, if any, is an assumption. -/
theorem assertionValid_iff_noRejectedAssert (I : ConditionInterp.{u, w} P) (aid : AssertId P)
    (tr : Trace P) :
    Trace.AssertionValid P I aid tr ↔
      ∀ w : I.World, ¬ FirstRejectIsAssert
        (chkKeep I (fun c => c.label = aid.label ∧ c.metadata = aid.md) w) tr :=
  (assertionsValidFromP_iff I _ tr []).trans ⟨fun h w => h w nofun, fun h w _ => h w⟩

end -- public section

end Imperative.Monadic
