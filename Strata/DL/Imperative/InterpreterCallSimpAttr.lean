/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.Attr

/-! # The simp set of Core's call protocol

Declares the simp attribute `core_protocol`. Its members are tagged in
`Strata.DL.Imperative.InterpreterCall`; the attribute is declared in its own module because a
simp attribute is usable only in modules that import its declaration.
-/

public section

/-- The unfolding of a call at Core's default call protocol: the equations that state the
protocol's `enter`, `runBody`, `contract` and `leave` at `coreEnter`, `runCallee`, `coreContract`
and `coreLeave`, and the definitions of `coreEnter`, `coreContract` and `coreLeave`. -/
register_simp_attr core_protocol

end
