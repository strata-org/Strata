/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

/-! # Counterexamples: a start configuration and an oracle

A counterexample to replay is a start configuration of an interpreter together with the
oracle of nondeterministic values the run takes, in order.  `CexOf Cfg E` is that pair for
any configuration type `Cfg` and value type `E`; the statement interpreter's (`CexA`) and the
CFG interpreter's (`CFGLift.CFGCex`) counterexamples are its instances.

Key definitions: `CexOf`.
-/

namespace Imperative

public section

/-- A counterexample to replay: a start configuration and the oracle of nondeterministic
    values the run takes. -/
structure CexOf (Cfg E : Type) where
  /-- The interpreter's start configuration. -/
  cfg : Cfg
  /-- The nondeterministic values the run takes, in order. -/
  oracle : List E

end -- public section

end Imperative
