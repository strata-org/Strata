/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.Quote
public meta import Lean.Elab.Term
meta import Strata.Languages.Core.Monadic.LeanVCGen.Quote

/-! # Quoting a Core program in a Lean term

`quote_program% v` elaborates to the quotation of the program constant `v`, and `quote_stmt% v`
to that of the statement constant `v`. Each quotation is checked by its round trip
(`quoteCheckedOf`): evaluated back, it must equal the value of `v`. The quotation is a term that
the kernel and `simp` can reduce, which the value of `v`, built by running code, is not: proofs
about a program, such as those of `DenoteEquivTactic`, are stated of its quotation.

Key definitions: `quote_program%`, `quote_stmt%`.
-/

namespace Core.Monadic.LeanVCGen

public section

open Lean Elab Term

/-- The checked quotation of the value of the constant `v` of type `α` (`quoteCheckedOf`). -/
private meta unsafe def quoteConstUnsafe (α : Type) [ToExpr α] [DecidableEq α] (what : String)
    (v : Ident) : TermElabM Expr := do
  let x ← evalConst α (← realizeGlobalConstNoOverload v)
  match ← quoteCheckedOf (← getEnv) x with
  | .ok e => return e
  | .error msg => throwError "{what}: {msg}"

/-- `quote_program% v` is the quotation of the program constant `v`, checked by its round trip. -/
elab "quote_program% " v:ident : term =>
  unsafe quoteConstUnsafe Core.Program "quote_program%" v

/-- `quote_stmt% v` is the quotation of the statement constant `v`, checked by its round trip. -/
elab "quote_stmt% " v:ident : term =>
  unsafe quoteConstUnsafe Core.Statement "quote_stmt%" v

end

end Core.Monadic.LeanVCGen
