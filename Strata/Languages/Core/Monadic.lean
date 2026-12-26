/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.Denote
public import Strata.Languages.Core.Monadic.Equiv
public import Strata.Languages.Core.Monadic.ProcedureCorrectness
public import Strata.Languages.Core.Monadic.Exec
public import Strata.Languages.Core.Monadic.ExecAgree
public import Strata.Languages.Core.Monadic.ExecTransfer
public import Strata.Languages.Core.Monadic.Compositional

/-! # Monadic semantics of Core

Core's instance of the monadic semantics: statements and procedure bodies run over the reference
runtime of Core's expressions, with their equivalence to Core's relational semantics and to
Core's trace-based procedure correctness, and an executable runtime whose runs transfer to the
reference runtime.
-/
