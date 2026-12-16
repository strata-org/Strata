/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.Monad
public import Strata.DL.Semantics.Monadic.Iter
public import Strata.DL.Semantics.Monadic.WP
public import Strata.DL.Semantics.Monadic.Semantics
public import Strata.DL.Semantics.Monadic.IterCut
public import Strata.DL.Semantics.Monadic.Spec
public import Strata.DL.Semantics.Monadic.IterProps

/-! # Monadic denotational semantics framework

A generic framework for monadic denotational semantics: the monad `M` with its exits, iteration
of a step function (`iter`, `iterFuel`), weakest preconditions and Hoare triples (`wp`, `Triple`,
`wpPartial`, `wpTotal`, `wpUntil`), the spec lemmas of the monad's primitives and of iteration
with their annotations (`IterAnn`), and the interfaces `Semantics` and `StepSemantics`.
-/
