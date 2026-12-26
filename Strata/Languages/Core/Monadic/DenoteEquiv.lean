/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.Compositional

/-! # Equivalence of Core procedures as equality of denotations

Two procedures are equivalent on output variables `outs` from the environments satisfying `pre`
when their compositional denotations, read through their results on `outs`, are *equal* monadic
computations (`DenoteEquivOn`): from every machine state (every oracle, trace and visit count)
the two runs diverge together, end in the same exit with the same state, or end normally with
the same values of `outs` and the same state. Divergence, rejected checks, blocked assumptions
and stuck runs are all observed, and so are the committed events. Both procedures must exist:
`procDenote` reads a missing procedure as a stuck run, so without this, two misspelled names
would be equivalent.

The notion is meant for deterministic procedures. Every nondeterministic choice (a `havoc`, a
nondeterministic guard, a `nondetGoto`) is read from the oracle at a site that names the procedure
and the statement, and the machine state counts the visits of each site. So two different
procedures that make such a choice are never equivalent, even with identical bodies: they read
different oracle entries, and end with different visit counts. This is sound, being stronger
than equal sets of behaviours, but it relates no two nondeterministic procedures.

The equation is between denotations, so it is proved by unfolding the compositional semantics and
rewriting with the monad laws, without a VC generator. The tactics of `DenoteEquivTactic` prove it
of a program quoted as a Lean term (`quote_program%`), whose round trip to the program it quotes
is checked when it is elaborated.

Key definitions: `procDenote`, `readOuts`, `DenoteEquivOn`, `DenoteComputes`.
Key theorems: `DenoteEquivOn.intro`, `DenoteEquivOn.of_computes`, `DenoteEquivOn.refl`,
`DenoteEquivOn.symm`, `DenoteEquivOn.trans`, `DenoteEquivOn.mono`, `DenoteComputes.intro`.
-/

namespace Core.Monadic

open Imperative Imperative.Monadic Strata.Semantics.Monadic

public section

/-- The compositional denotation of the body of procedure `q` of `p` from the entry environment
    `ρ₀`, at top level, with the check reading `chk`; `stuck` when `p` has no procedure `q`. -/
@[expose] noncomputable def procDenote (p : Program) (chk : Event Expression → Bool) (q : String)
    (ρ₀ : Imperative.Env Expression) :
    M (MState Expression Ref) PEmpty.{2} (Event Expression) (Outcome Expression Ref) :=
  match p.findProcByString? q with
  | none => M.stuck
  | some proc =>
    cdenote Ref p.findProcByString? .body chk q (MAnyConfig.ofConfig (proc.body.startConfig ρ₀))

/-- The observation of an outcome on the variables `outs`: their values after a normal end, and
    the label of an exit. -/
@[expose] def readOuts (outs : List String) :
    Outcome Expression Ref → Option (List (Option Ref.Val)) ⊕ String
  | .normal ρ => .inl (some (outs.map fun y => ρ.store ⟨y, ()⟩))
  | .exiting l _ => .inr l

/-- The procedures `q₁` and `q₂` of `p` are equivalent on `outs`, from the entry environments
    that satisfy `pre`, when both exist and, for every check reading and every such environment,
    their denotations read through `readOuts outs` are equal. It is meant for deterministic
    procedures, as the module doc explains. -/
@[expose] def DenoteEquivOn (p : Program) (pre : Imperative.Env Expression → Prop)
    (q₁ q₂ : String) (outs : List String) : Prop :=
  (p.findProcByString? q₁).isSome ∧ (p.findProcByString? q₂).isSome ∧
  ∀ (chk : Event Expression → Bool) (ρ₀ : Imperative.Env Expression), pre ρ₀ →
    readOuts outs <$> procDenote p chk q₁ ρ₀ = readOuts outs <$> procDenote p chk q₂ ρ₀

/-- The procedure `q` of `p` computes `res` on `outs`, from the entry environments `ρ₀` that
    satisfy `pre`, when it exists and, for every check reading and every such environment, its
    denotation read through `readOuts outs` returns `res ρ₀` without touching the machine state
    (no event, no oracle read). -/
@[expose] def DenoteComputes (p : Program) (pre : Imperative.Env Expression → Prop) (q : String)
    (outs : List String)
    (res : Imperative.Env Expression → Option (List (Option Ref.Val)) ⊕ String) : Prop :=
  (p.findProcByString? q).isSome ∧
  ∀ (chk : Event Expression → Bool) (ρ₀ : Imperative.Env Expression), pre ρ₀ →
    readOuts outs <$> procDenote p chk q ρ₀ = pure (res ρ₀)

/-- Builds `DenoteComputes` from its two parts. -/
theorem DenoteComputes.intro {p : Program} {pre : Imperative.Env Expression → Prop} {q : String}
    {outs : List String}
    {res : Imperative.Env Expression → Option (List (Option Ref.Val)) ⊕ String}
    (hq : (p.findProcByString? q).isSome)
    (h : ∀ (chk : Event Expression → Bool) (ρ₀ : Imperative.Env Expression), pre ρ₀ →
      readOuts outs <$> procDenote p chk q ρ₀ = pure (res ρ₀)) :
    DenoteComputes p pre q outs res :=
  ⟨hq, h⟩

namespace DenoteEquivOn

variable {p : Program} {pre pre' : Imperative.Env Expression → Prop} {q₁ q₂ q₃ : String}
  {outs : List String}

/-- Builds `DenoteEquivOn` from its three parts. -/
theorem intro (h₁ : (p.findProcByString? q₁).isSome) (h₂ : (p.findProcByString? q₂).isSome)
    (h : ∀ (chk : Event Expression → Bool) (ρ₀ : Imperative.Env Expression), pre ρ₀ →
      readOuts outs <$> procDenote p chk q₁ ρ₀ = readOuts outs <$> procDenote p chk q₂ ρ₀) :
    DenoteEquivOn p pre q₁ q₂ outs :=
  ⟨h₁, h₂, h⟩

/-- Two procedures that compute one result are equivalent. -/
theorem of_computes {res : Imperative.Env Expression → Option (List (Option Ref.Val)) ⊕ String}
    (h₁ : DenoteComputes p pre q₁ outs res) (h₂ : DenoteComputes p pre q₂ outs res) :
    DenoteEquivOn p pre q₁ q₂ outs :=
  ⟨h₁.1, h₂.1, fun chk ρ₀ hp => (h₁.2 chk ρ₀ hp).trans (h₂.2 chk ρ₀ hp).symm⟩

/-- A procedure that exists is equivalent to itself (reflexivity). -/
theorem refl (h : (p.findProcByString? q₁).isSome) : DenoteEquivOn p pre q₁ q₁ outs :=
  ⟨h, h, fun _ _ _ => rfl⟩

/-- An equivalence holds with its two procedures swapped (symmetry). -/
theorem symm (h : DenoteEquivOn p pre q₁ q₂ outs) : DenoteEquivOn p pre q₂ q₁ outs :=
  ⟨h.2.1, h.1, fun chk ρ₀ hp => (h.2.2 chk ρ₀ hp).symm⟩

/-- Two equivalences that share a procedure give an equivalence between the other two
    (transitivity). -/
theorem trans (h₁ : DenoteEquivOn p pre q₁ q₂ outs) (h₂ : DenoteEquivOn p pre q₂ q₃ outs) :
    DenoteEquivOn p pre q₁ q₃ outs :=
  ⟨h₁.1, h₂.2.1, fun chk ρ₀ hp => (h₁.2.2 chk ρ₀ hp).trans (h₂.2.2 chk ρ₀ hp)⟩

/-- An equivalence from `pre` holds from any stronger precondition `pre'` (weakening). -/
theorem mono (h : DenoteEquivOn p pre q₁ q₂ outs) (hpre : ∀ ρ₀, pre' ρ₀ → pre ρ₀) :
    DenoteEquivOn p pre' q₁ q₂ outs :=
  ⟨h.1, h.2.1, fun chk ρ₀ hp => h.2.2 chk ρ₀ (hpre ρ₀ hp)⟩

end DenoteEquivOn

end -- public section

end Core.Monadic
