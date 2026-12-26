/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.Attr

/-! # The simp set of the closers of the Lean verification modes

Declares the simp attribute `lean_wp`. The lemmas of the set are tagged in
`Strata.Languages.Core.Monadic.LeanVCGen.Closers`; the attribute is declared in its own module
because a simp attribute is usable only in modules that import its declaration.
-/

public section

/-- The rewriting lemmas the closers of the Lean verification modes simplify leaf goals and
hypotheses with: the evaluation equations of Core's operators, store updates and lookups, the
readings of checks and the annotation definitions. -/
register_simp_attr lean_wp

end
