/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.Iter

/-! # Monadic semantics interfaces

`Semantics L` gives the programs `L` a denotation in a monad. `StepSemantics L` builds one from
a step function on configurations: a program denotes `iter step` from its initial
configuration, and `run fuel` is the fuelled approximant.

Key definitions: `Semantics`, `StepSemantics`, `StepSemantics.denote`, `StepSemantics.run`,
`StepSemantics.toSemantics`. Key theorems: `StepSemantics.denote_eq_some_iff`,
`StepSemantics.denote_eq_none_iff`.
-/

namespace Strata.Semantics.Monadic

public section

universe u v

/-- A language `L` with a denotation of each program in a monad `m`, returning `Result`. -/
class Semantics.{w, x} (L : Type x) where
  /-- The monad of denotations. -/
  m : Type w → Type w
  /-- The monad structure of `m`. -/
  [inst : Monad m]
  /-- The type of results. -/
  Result : Type w
  /-- The denotation of a program. -/
  denote : L → m Result

/-- A small-step presentation of a semantics: configurations, an initial configuration for each
    program, and a step function that continues with a configuration or returns a result. -/
structure StepSemantics.{w, x} (L : Type x) where
  /-- The monad state. -/
  σ : Type w
  /-- Language exceptions. -/
  ε : Type w
  /-- Check payloads. -/
  κ : Type w
  /-- Configurations. -/
  Cfg : Type w
  /-- Results. -/
  Result : Type w
  /-- The initial configuration of a program. -/
  init : L → Cfg
  /-- One step. -/
  step : Cfg → M σ ε κ (Cfg ⊕ Result)

/-- The denotation of `l`: `iter step` from its initial configuration. -/
@[expose] def StepSemantics.denote {L : Type v} (S : StepSemantics.{u, v} L) (l : L) :
    M S.σ S.ε S.κ S.Result := iter S.step (S.init l)
/-- The fuelled run of `l`: at most `fuel` steps from its initial configuration. -/
@[expose] def StepSemantics.run {L : Type v} (S : StepSemantics.{u, v} L) (fuel : Nat) (l : L) :
    M S.σ S.ε S.κ S.Result := iterFuel S.step fuel (S.init l)
/-- The `Semantics` of a step semantics. -/
@[expose, instance_reducible] def StepSemantics.toSemantics {L : Type v}
    (S : StepSemantics.{u, v} L) :
    Semantics.{u, v} L where
  m := M S.σ S.ε S.κ
  Result := S.Result
  denote := S.denote

/-- A denotation finishes with `r` exactly when some fuelled run finishes with `r`. -/
theorem StepSemantics.denote_eq_some_iff {L : Type v} (S : StepSemantics.{u, v} L) (l : L) (s : S.σ)
    (r : Except (Exit S.ε S.κ) S.Result × S.σ) :
    S.denote l s = some r ↔ ∃ fuel, S.run fuel l s = some r :=
  iter_eq_some_iff S.step (S.init l) s r
/-- A denotation diverges exactly when every fuelled run runs out of fuel. -/
theorem StepSemantics.denote_eq_none_iff {L : Type v} (S : StepSemantics.{u, v} L) (l : L)
    (s : S.σ) :
    S.denote l s = none ↔ ∀ fuel, S.run fuel l s = none :=
  iter_eq_none_iff S.step (S.init l) s


end -- public section

end Strata.Semantics.Monadic
