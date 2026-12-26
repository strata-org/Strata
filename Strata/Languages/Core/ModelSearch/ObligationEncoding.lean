/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Strata.Languages.Core.Options
public import Strata.Languages.Core.Program
public import Strata.DL.Imperative.EvalContext

/-! # Obligation encodings

The interface of the model search: a way of asking an undecided check again on its obligation
under another encoding (`ObligationEncoding`), what its answers count for (`AnswerUse`), and
the solver options the model search adds (`modelSearchSolverOptions`). -/

public section

namespace Core

open Imperative

/-- The solver options the model search adds after the caller's (`VerifyOptions.solverOptions`):
    z3's model-based quantifier instantiation (`smt.mbqi`), which the verification prelude
    turns off, and cvc5's (`mbqi`). Other solvers: none. The solver is named by its file name
    (`solverFileName`). -/
def modelSearchSolverOptions (solver : String) : Array (String × String) :=
  match solverFileName solver with
  | "z3" => #[("smt.mbqi", "true")]
  | "cvc5" => #[("mbqi", "true")]
  | _ => #[]

/-- What an encoding's answers count for: finding models (a `sat` is a counterexample or a cover's
    witness, once the VC check of the original obligation passes on its model), proofs (an `unsat`
    proves an assertion or shows a cover unreachable), or both. -/
inductive AnswerUse where
  | models
  | proofs
  | both
  deriving DecidableEq, Repr

/-- Whether an encoding whose answers count for `u` may report a `sat`. -/
def AnswerUse.findsModels : AnswerUse → Bool
  | .models | .both => true
  | .proofs => false

/-- Whether an encoding whose answers count for `u` may report an `unsat`. -/
def AnswerUse.proves : AnswerUse → Bool
  | .proofs | .both => true
  | .models => false

/-- What an encoding asks, built from the obligation program: the program and the factory the
    encoded obligations are encoded with, and each obligation under the encoding, `none` where the
    encoding does not apply to it. -/
structure EncodedObligations where
  program : Program
  factory : @Lambda.Factory CoreLParams
  encoded : Array (Option (ProofObligation Expression))

/-- A way of asking an undecided check again, on its obligation under another encoding. -/
structure ObligationEncoding where
  /-- The name of the encoding's entries in the solver log (`<name>.sat`, `<name>.val`). -/
  name : String
  /-- What its answers count for. -/
  uses : AnswerUse
  /-- The options its obligations are discharged with, from the run's. -/
  options : VerifyOptions → VerifyOptions
  /-- The obligations `obs` of the obligation program under the encoding, given the run's
      options, the program, its factory, and the factory of the program's environment (`none`
      when the environment does not build), read on first use; `none` when it applies to none
      of them. -/
  encode : VerifyOptions → Program → @Lambda.Factory CoreLParams →
    Thunk (Option (@Lambda.Factory CoreLParams)) → Array (ProofObligation Expression) →
    Option EncodedObligations
  /-- Whether a name in a model of an encoded obligation is one the encoding declares. -/
  ownsName : String → Bool := fun _ => false

end Core

end -- public section
