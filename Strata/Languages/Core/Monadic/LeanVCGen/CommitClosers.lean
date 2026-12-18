/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Machine

/-! # Committing events whose assertions are accepted

A run commits the events a procedure delivers at top level by `commit`, a recursion on the event
list. When the list is not known element by element (the events of a callee loop or of a callee
read through its contract), the generic VC generator leaves `wp (commit …)` to the closers, which
read it with `wp_commit_of_allAcc`: committing events whose assertions the check reading accepts
ends normally, or is blocked by a rejected assumption.

Key definitions: `AllAcc`. Key theorems: `wp_commit_of_allAcc`, `allAcc_nil`, `allAcc_cons`,
`allAcc_append`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u v

variable {P : PureExpr.{u}} {R : Runtime.{u, v} P}

/-- Every assertion and check-only assertion among the events `evs` is accepted by the check
    reading `chk`. -/
@[expose] def AllAcc (R : Runtime.{u, v} P) (chk : R.Event → Bool) (evs : List R.Event) : Prop :=
  ∀ e ∈ evs, R.kind e = .assert ∨ R.kind e = .check → chk e = true

/-- The empty event list has no rejected assertion. -/
theorem allAcc_nil (chk : R.Event → Bool) : AllAcc R chk [] ↔ True :=
  iff_true_intro nofun

/-- The assertions of `e :: evs` are accepted when `e`, if an assertion or a check-only
    assertion, and those of `evs` are. -/
theorem allAcc_cons (chk : R.Event → Bool) (e : R.Event) (evs : List R.Event) :
    AllAcc R chk (e :: evs) ↔
      (R.kind e = .assert ∨ R.kind e = .check → chk e = true) ∧ AllAcc R chk evs :=
  List.forall_mem_cons

/-- The assertions of `evs ++ evs'` are accepted when those of both lists are. -/
theorem allAcc_append (chk : R.Event → Bool) (evs evs' : List R.Event) :
    AllAcc R chk (evs ++ evs') ↔ AllAcc R chk evs ∧ AllAcc R chk evs' :=
  List.forall_mem_append

/-- **Commit of accepted events.** Committing events whose assertions `chk` accepts meets `post`
    when `post` holds in every state and every rejected assumption's `blocked` exit is allowed. -/
theorem wp_commit_of_allAcc {chk : R.Event → Bool} {post : PUnit → MState P R → Prop}
    {E : EPost (MState P R) PEmpty.{v + 1} R.Event}
    (hbl : ∀ e s', E.1 (.blocked e) s') (hpost : ∀ s', post ⟨⟩ s') :
    ∀ {evs : List R.Event} {s : MState P R}, AllAcc R chk evs → wp (commit R chk evs) post E s
  | [], _, _ => hpost _
  | e :: evs, s, h => by
    obtain ⟨he, hs⟩ := (allAcc_cons chk e evs).1 h
    refine wp_spec_bind (wp_spec_modify (wp_spec_bind ?_))
    unfold checkEvent
    split
    · rename_i hk
      exact wp_spec_check ⟨fun _ => wp_commit_of_allAcc hbl hpost hs, fun hc => by
        simp [he (.inl hk)] at hc⟩
    · rename_i hk
      exact wp_spec_check ⟨fun _ => wp_commit_of_allAcc hbl hpost hs, fun hc => by
        simp [he (.inr hk)] at hc⟩
    · exact wp_spec_assume ⟨fun _ => wp_commit_of_allAcc hbl hpost hs, fun _ => hbl _ _⟩
    · exact wp_spec_pure (wp_commit_of_allAcc hbl hpost hs)

end -- public section

end Imperative.Monadic
