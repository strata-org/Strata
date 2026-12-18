/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

/-! # Event kinds

An event command observes a condition at a program point without changing the
program state. Its kind says how analyses read the observation. Program
semantics never depends on the kind: two contradictory assumptions do not halt
a program, they only make the checks after them vacuous. So a program can be
written without contracts and have them added later as events, without changing
what it does.
-/

namespace Imperative

public section

/-- The kind of an event command. -/
inductive EventKind where
  /-- The condition must hold on every path reaching the event. -/
  | assert
  /-- The condition must hold on every path reaching the event; nothing after the event
      assumes it. -/
  | check
  /-- Paths on which the condition does not hold are of no interest to the
      checks after the event. -/
  | assume
  /-- Some path reaching the event should satisfy the condition. -/
  | cover
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The keyword of an event kind, as written in concrete syntax. -/
def EventKind.name : EventKind → String
  | .assert => "assert"
  | .check => "check"
  | .assume => "assume"
  | .cover => "cover"

instance : ToString EventKind where
  toString k := k.name

end -- public section
end Imperative
