/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.Claims
public import Strata.Languages.Core.Monadic.LeanVCGen.Closers
public import Strata.Languages.Core.Monadic.LeanVCGen.Annotations
public import Strata.Languages.Core.Monadic.LeanVCGen.CompWP
public import Strata.Languages.Core.Monadic.LeanVCGen.StepWP
public import Strata.Languages.Core.Monadic.LeanVCGen.StdVCGenModes
public import Strata.Languages.Core.Monadic.LeanVCGen.Layered

/-! # The environment root of the Lean verification modes

The module that the runtime of the Lean verification modes imports into its Lean `Environment`
(`Strata.Languages.Core.Monadic.LeanVCGen.Runtime`). It imports every declaration that a
certificate statement or a closing tactic uses: the certificate statements `CompCert` and
`StepCert` (`Claims`), the generic VC generator `wp_vcgen` and its instance tactic on the
compositional semantics `lean_wp_comp` (`CompWP`), the certificate tactics with Lean's built-in
`vcgen` as VC generator (`StdVCGenModes`), the layered VC generator `lwp_vcgen` and its
certificate tactic `lean_lwp_comp` on the compositional semantics (`Layered`), the annotations
of CFG bodies (`Annotations`), and the closers with their simp set `lean_wp` (`Closers`, which
imports `EntryFacts`, `EvalLemmas` and `CheckLemmas`).
-/
