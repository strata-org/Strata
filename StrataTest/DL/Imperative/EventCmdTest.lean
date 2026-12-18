/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Imperative.Cmd

/-! Tests of the event representation of Imperative commands: `assert`, `check`, `assume`
and `cover` are events of the matching kind, and a case split on a command still gives one
goal per command form. -/

meta section

namespace EventCmdTest

open Imperative

variable {P : PureExpr} (l : String) (b : P.Expr) (md : MetaData P)

/-! Each of the four command forms is an event of its kind. -/

example : (Cmd.assert l b md : Cmd P) = .event .assert l b md := rfl
example : (Cmd.check l b md : Cmd P) = .event .check l b md := rfl
example : (Cmd.assume l b md : Cmd P) = .event .assume l b md := rfl
example : (Cmd.cover l b md : Cmd P) = .event .cover l b md := rfl

/-! The four forms still match as patterns. -/

def kindOf : Cmd P → Option EventKind
  | .assert .. => some .assert
  | .check .. => some .check
  | .assume .. => some .assume
  | .cover .. => some .cover
  | _ => none

example : kindOf (Cmd.assume l b md : Cmd P) = some .assume := rfl
example : kindOf (Cmd.check l b md : Cmd P) = some .check := rfl

/-! `cases` on a command gives the six goals `init`, `set`, `assert`, `check`, `assume`,
`cover`. -/

example (c : Cmd P) : c.getMetaData = c.getMetaData := by
  cases c with
  | init => rfl
  | set => rfl
  | assert => rfl
  | check => rfl
  | assume => rfl
  | cover => rfl

/-- `cases c using Cmd.casesOn` gives a single `event` case. -/
example (c : Cmd P) : c.getMetaData = c.getMetaData := by
  cases c using Cmd.casesOn with
  | init => rfl
  | set => rfl
  | event => rfl

end EventCmdTest

end
