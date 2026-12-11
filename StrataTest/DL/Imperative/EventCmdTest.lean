/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Imperative.Cmd

/-! Tests of the event representation of Imperative commands: `assert`, `assume` and
`cover` are events of the matching kind, and a case split on a command still gives one
goal per command form. -/

meta section

namespace EventCmdTest

open Imperative

variable {P : PureExpr} (l : String) (b : P.Expr) (md : MetaData P)

/-! Each of the three command forms is an event of its kind. -/

example : (Cmd.assert l b md : Cmd P) = .event .assert l b md := rfl
example : (Cmd.assume l b md : Cmd P) = .event .assume l b md := rfl
example : (Cmd.cover l b md : Cmd P) = .event .cover l b md := rfl

/-! The three forms still match as patterns. -/

def kindOf : Cmd P → Option EventKind
  | .assert .. => some .assert
  | .assume .. => some .assume
  | .cover .. => some .cover
  | _ => none

example : kindOf (Cmd.assume l b md : Cmd P) = some .assume := rfl

/-! `cases` on a command gives the five goals `init`, `set`, `assert`, `assume`, `cover`. -/

example (c : Cmd P) : c.getMetaData = c.getMetaData := by
  cases c with
  | init => rfl
  | set => rfl
  | assert => rfl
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
