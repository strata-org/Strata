/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core
import Strata.Languages.Core.Monadic.LeanVCGen.Driver

/-! # The Lean verification modes behind `Core.verifyProgram`

`Core.verifyProgram` hands a run with `--vcgen lean-comp` or `--vcgen lean-step` to the verifier
in `Strata.Core.leanVerifier`. This module installs it when it is initialized: it type checks the
program (`Strata.Core.typeCheck`) and certifies the type-checked program over the Lean
environment that `loadEnv` imports (`LeanVCGen.verifyWithEnv`), with the `lean*` options of the
run. No pipeline phase runs.
-/

public section

namespace Strata.Cli.LeanVCGen

open Core.Monadic.LeanVCGen

/-- The Lean verification mode of a `--vcgen` mode, `none` for a mode that is not one. -/
private def leanMode? : _root_.Core.VCGenMode → Option LeanMode
  | .leanComp => some .comp
  | .leanStep => some .step
  | .wp | .symbolic | .symexec _ | .uwp | .usp => none

/-- The options of the Lean verification modes that `options` set: the `--lean-*` flags (with the
    VC generator, `--lean-generator`) and the procedures to verify. -/
private def leanOptions (options : _root_.Core.VerifyOptions) : LeanOptions :=
  { timeoutMs := options.leanTimeout * 1000, maxHeartbeats := options.leanMaxHeartbeats,
    reportPath := options.leanReport, jobs := options.leanJobs,
    proceduresToVerify := options.proceduresToVerify, closerReport := options.leanCloserReport,
    generator := options.leanGenerator }

/-- Verifies `program` in the Lean mode of `options.vcgen`, running no pipeline phase: type checks
    it over the factory of the program, reporting a type error with `fileMap`, then certifies the
    type-checked program over the environment `loadEnv` imports. It is private, so a run reaches
    it only through `Core.verifyProgram`, which refuses the options a Lean mode does not apply. -/
private def verifyProgramInLean : Strata.Core.LeanVerifier := fun program options fileMap => do
  let some mode := leanMode? options.vcgen |
    throw s!"--vcgen {options.vcgen.flagName} is not a Lean verification mode"
  let checked ← match Strata.Core.typeCheck options program with
    | .ok p => pure p
    | .error e => throw (toString (e.format fileMap))
  IO.toEIO (fun e => s!"{e}") do
    verifyWithEnv (← Strata.LeanVCGen.loadEnv) checked (leanOptions options) mode

initialize Strata.Core.leanVerifier.set (some verifyProgramInLean)

end Strata.Cli.LeanVCGen

end
