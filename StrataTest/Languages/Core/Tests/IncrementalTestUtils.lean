/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.Languages.Core

meta section

public section

/-!
# A back end that records what it was given and what it counted

The incremental tests run a program through `Core.verify` on a back end of their choosing and
then look at what the back end was called with (the factory and the obligation program) and at
the counters it returned. `recording` wraps a back end so that each call leaves both behind.
-/

namespace Strata.IncrementalTestUtils
open _root_.Core

/-- What a back end was last called with, and the counters it returned. -/
structure Call where
  factory : @Lambda.Factory CoreLParams
  obligations : _root_.Core.Program
  stats : _root_.Statistics

/-- `inner`, recording each call in the returned reference. -/
def recording (inner : CoreSMTSolver) : IO (CoreSMTSolver × IO.Ref (Option Call)) := do
  let last ← IO.mkRef none
  let solver : CoreSMTSolver := fun factory obligations => do
    let (results, stats) ← inner factory obligations
    last.set (some { factory, obligations, stats })
    pure (results, stats)
  pure (solver, last)

/-- The incremental back end for `program` under `options`, recording its calls. -/
def recordingIncremental (options : VerifyOptions) (program : _root_.Core.Program) :
    IO (CoreSMTSolver × IO.Ref (Option Call)) :=
  recording (IncrementalSolve.coreSMTSolver options.parallelWorkers
    { options with incremental := true } (axiomProgram := some program))

/-- The call a recording back end received, failing when it received none. -/
def Call.get (last : IO.Ref (Option Call)) : IO Call := do
  match ← last.get with
  | some call => pure call
  | none => throw (IO.userError "the back end was not called")

/-- The Core program of `p`. -/
def coreOf (p : StrataDDM.Program) : IO _root_.Core.Program :=
  match Strata.strataProgramToCore p with
  | .ok program => pure program
  | .error e => throw (IO.userError s!"{e}")

end Strata.IncrementalTestUtils

end -- public section
