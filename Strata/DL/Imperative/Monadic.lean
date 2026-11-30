/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Runtime
public import Strata.DL.Imperative.Monadic.Config
public import Strata.DL.Imperative.Monadic.Machine
public import Strata.DL.Imperative.Monadic.Denote
public import Strata.DL.Imperative.Monadic.Checks
public import Strata.DL.Imperative.Monadic.RelObs
public import Strata.DL.Imperative.Monadic.MachineProps
public import Strata.DL.Imperative.Monadic.StepSound
public import Strata.DL.Imperative.Monadic.Sound
public import Strata.DL.Imperative.Monadic.Locality
public import Strata.DL.Imperative.Monadic.StepComplete
public import Strata.DL.Imperative.Monadic.Complete
public import Strata.DL.Imperative.Monadic.Compositional
public import Strata.DL.Imperative.Monadic.CompositionalEquiv
public import Strata.DL.Imperative.Monadic.Padding

/-! # Monadic semantics of Imperative programs

The Imperative-level instance of the monadic semantics framework: a machine over a runtime,
with call frames, oracle-resolved nondeterminism, and top-level checking of events.
-/
