/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Verifier
import all Strata.Languages.Core.DefinitionSlicing
import all Strata.Languages.Core.Verifier

/-! # Obligations without some of their definitions

`DefinitionsRemoved a b` says that `b` is `a` without the definitions of some names. The pruning
steps of the verifier's back ends (`pruneUnusedCSEDefinitions`, `pruneUnusedDefinitions` and
`ProofObligation.withoutDefinitions`) each produce such an obligation, and so do their
compositions (`definitionsRemoved_discharged`).
-/

namespace Core

open Imperative

public section

/-- `DefinitionsRemoved` is reflexive: an obligation is itself with no definitions removed. -/
theorem DefinitionsRemoved.refl (a : ProofObligation Expression) : DefinitionsRemoved a a := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => false, ?_⟩
  conv => lhs; rw [← List.map_id a.assumptions]
  refine List.map_congr_left fun pc _ => (List.filter_eq_self.2 fun e _ => ?_).symm
  rcases e with _ | ⟨_, _, _ | _⟩ | _ <;> rfl

/-- Leaving out definitions twice leaves out definitions: `DefinitionsRemoved` is transitive. -/
theorem DefinitionsRemoved.trans {a b c : ProofObligation Expression}
    (h₁ : DefinitionsRemoved a b) (h₂ : DefinitionsRemoved b c) : DefinitionsRemoved a c := by
  obtain ⟨l₁, p₁, o₁, m₁, d₁, hd₁⟩ := h₁
  obtain ⟨l₂, p₂, o₂, m₂, d₂, hd₂⟩ := h₂
  refine ⟨l₂.trans l₁, p₂.trans p₁, o₂.trans o₁, m₂.trans m₁, fun n => d₁ n || d₂ n, ?_⟩
  rw [hd₂, hd₁, List.map_map]
  refine List.map_congr_left fun pc _ => ?_
  simp only [Function.comp_apply, List.filter_filter]
  congr 1
  funext e
  rcases e with _ | ⟨_, _, _ | _⟩ | _ <;> simp [keepsEntry, Bool.not_or, Bool.and_comm]

/-- `pruneUnusedCSEDefinitions` leaves out definitions only. -/
theorem definitionsRemoved_pruneUnusedCSEDefinitions (ob : ProofObligation Expression)
    (generated : String → Bool) :
    DefinitionsRemoved ob (pruneUnusedCSEDefinitions ob generated) := by
  unfold pruneUnusedCSEDefinitions
  dsimp only
  split
  · exact .refl ob
  · refine ⟨rfl, rfl, rfl, rfl, fun n => generated n &&
      !(neededCSEDefinitions ob (cseDefinitions ob generated) generated).contains n, ?_⟩
    refine List.map_congr_left fun pc _ => ?_
    congr 1
    funext e
    rcases e with _ | ⟨_, _, _ | _⟩ | _ <;> simp [keepsEntry]

/-- `pruneUnusedDefinitions` leaves out definitions only. -/
theorem definitionsRemoved_pruneUnusedDefinitions (ob : ProofObligation Expression) :
    DefinitionsRemoved ob (pruneUnusedDefinitions ob) :=
  definitionsRemoved_pruneUnusedCSEDefinitions ob _

/-- `ProofObligation.withoutDefinitions` leaves out definitions only. -/
theorem definitionsRemoved_withoutDefinitions (ob : ProofObligation Expression)
    (unread : Std.HashSet String) :
    DefinitionsRemoved ob (ProofObligation.withoutDefinitions ob unread) := by
  unfold ProofObligation.withoutDefinitions
  split
  · exact .refl ob
  · exact ⟨rfl, rfl, rfl, rfl, unread.contains, List.map_congr_left fun pc _ => rfl⟩

/-- The obligation the default back end discharges from an extracted obligation `ob`, without
    its unused generated definitions (`obligationsOf`) and then without the definitions it does
    not read (`dischargeObligations`), is `ob` without some of its definitions; so is the one the
    incremental back end discharges, pruned of its unused CSE definitions first. -/
theorem definitionsRemoved_discharged (ob : ProofObligation Expression)
    (unread : Std.HashSet String) :
    DefinitionsRemoved ob
        (ProofObligation.withoutDefinitions (pruneUnusedDefinitions ob) unread) ∧
      DefinitionsRemoved ob
        (ProofObligation.withoutDefinitions (pruneUnusedCSEDefinitions ob) unread) :=
  ⟨(definitionsRemoved_pruneUnusedDefinitions ob).trans
      (definitionsRemoved_withoutDefinitions _ unread),
    (definitionsRemoved_pruneUnusedCSEDefinitions ob _).trans
      (definitionsRemoved_withoutDefinitions _ unread)⟩

end -- public section

end Core
