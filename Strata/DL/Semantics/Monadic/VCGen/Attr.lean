/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Lean.LabelAttribute

/-! # The spec attribute and the bound message of the generic VC generator

Declares the label attribute `wp_spec`. The generator `wp_vcgen` reads the lemmas tagged with it;
the attribute is declared in its own module because an attribute is usable only in modules that
import its declaration. Also declares `vcgenBoundMessage`, the prefix of the generator's error
when it exceeds its bound, which code that runs the generator without importing it matches.
-/

public section

/-- The spec lemmas of the framework's primitives, read by `wp_vcgen`: each concludes
    `wp c post epost s` for a program `c` with a constant head. -/
register_label_attr wp_spec

namespace Strata.Semantics.Monadic

/-- The prefix of the error raised by `wp_vcgen` when it exceeds its bound of rule
    applications. -/
def vcgenBoundMessage : String := "wp_vcgen: bound"

end Strata.Semantics.Monadic

end
