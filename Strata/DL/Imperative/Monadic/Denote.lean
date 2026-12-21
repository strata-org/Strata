/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Machine

/-! # The monadic semantics of Imperative programs

`denote R π mode chk scope c` runs the machine from the top-level configuration `c` with
`iter`; `run … fuel c` is its fuelled approximant. They agree on finished runs and on
divergence.

Key definitions: `denote`, `run`, `stepSemantics`. Key theorems: `denote_eq_some_iff`,
`denote_eq_none_iff`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u v

variable {P : PureExpr.{u}} [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr]
  [DecidableEq P.Ty] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]

/-- The monadic semantics of the configuration `c` of the procedure `scope`: the machine with no
    frames, run to completion. -/
@[expose] def denote (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (chk : R.Event → Bool) (scope : String) (c : MAnyConfig P R (CmdExt P)) :
    M (MState P R) PEmpty.{v + 1} R.Event (Outcome P R) :=
  iter (Machine.step R π mode chk) ⟨[], scope, c⟩

/-- The fuelled approximant of `denote`: at most `fuel` machine steps. -/
@[expose] def run (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (chk : R.Event → Bool) (scope : String) (fuel : Nat)
    (c : MAnyConfig P R (CmdExt P)) :
    M (MState P R) PEmpty.{v + 1} R.Event (Outcome P R) :=
  iterFuel (Machine.step R π mode chk) fuel ⟨[], scope, c⟩

/-- `denote` finishes with `r` exactly when some fuelled run finishes with `r`. -/
theorem denote_eq_some_iff (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (chk : R.Event → Bool) (scope : String) (c : MAnyConfig P R (CmdExt P))
    (s : MState P R) (r : Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R) × MState P R) :
    denote R π mode chk scope c s = some r ↔ ∃ fuel, run R π mode chk scope fuel c s = some r :=
  iter_eq_some_iff _ _ s r

/-- `denote` diverges exactly when every fuelled run runs out of fuel. -/
theorem denote_eq_none_iff (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (chk : R.Event → Bool) (scope : String) (c : MAnyConfig P R (CmdExt P))
    (s : MState P R) :
    denote R π mode chk scope c s = none ↔ ∀ fuel, run R π mode chk scope fuel c s = none :=
  iter_eq_none_iff _ _ s

/-- The step semantics of the machine, over programs given as a scope and a top-level
    configuration. -/
@[expose] def stepSemantics (R : Runtime.{u, v} P)
    (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode) (chk : R.Event → Bool) :
    StepSemantics.{v, v} (String × MAnyConfig P R (CmdExt P)) where
  σ := MState P R
  ε := PEmpty.{v + 1}
  κ := R.Event
  Cfg := Machine P R Hdr
  Result := Outcome P R
  init l := ⟨[], l.1, l.2⟩
  step := Machine.step R π mode chk

/-- The denotation of the step semantics is `denote`. -/
private theorem stepSemantics_denote (R : Runtime.{u, v} P)
    (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode) (chk : R.Event → Bool)
    (scope : String) (c : MAnyConfig P R (CmdExt P)) :
    (stepSemantics R π mode chk).denote (scope, c) = denote R π mode chk scope c := rfl

/-- The fuelled run of the step semantics is `run`. -/
private theorem stepSemantics_run (R : Runtime.{u, v} P)
    (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode) (chk : R.Event → Bool)
    (scope : String) (fuel : Nat) (c : MAnyConfig P R (CmdExt P)) :
    (stepSemantics R π mode chk).run fuel (scope, c) = run R π mode chk scope fuel c := rfl

end -- public section

end Imperative.Monadic
