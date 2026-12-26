/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.Languages.Core
public meta import Strata.Languages.Core.IncrementalSolve

/-! # Shared test support for the transform tests

The per-phase and per-verdict helpers the heap test files share (the pattern
`FixtureLoader.lean` sets for the fixture reader): run one phase's transform, and
print a verification run's verdicts one labeled line at a time. -/

public meta section

namespace StrataTest.TestSupport

/-- Run one pipeline phase's transform on `p`. -/
def phaseOn (ph : Core.PipelinePhase) (p : Core.Program) :
    Except String (Bool × Core.Program) :=
  match Core.Transform.run p ph.transform with
  | .ok r => .ok r
  | .error e => .error s!"{e.message}"

/-- Verify `p` under `o` and print one `label: outcome` line per result whose label
    satisfies `keep`; an error prints as one `error: …` line. -/
def printResults (p : Core.Program) (o : Core.VerifyOptions)
    (keep : String → Bool := fun _ => true) : IO Unit := do
  match ← (Strata.Core.verifyProgram p o).toBaseIO with
  | .ok rs =>
    for r in rs do
      if keep r.obligation.label then
        IO.println s!"{r.obligation.label}: {r.formatOutcome}"
  | .error e => IO.println s!"error: {e}"

/-- Keep the goals other than the generated `Heap.new`'s own. -/
def notHeapNew (label : String) : Bool := !label.startsWith "Heap.new_"

end StrataTest.TestSupport

end
