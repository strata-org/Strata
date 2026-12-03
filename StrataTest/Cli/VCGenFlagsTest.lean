/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Cli.CoreCommands

/-! # `verify` flags under `--vcgen`

`--display-phases` prints the default order of the options in effect (`displayPhasesFor`), so
under `--vcgen wp` it lists the declaration, WP, SSA and dead-definition phases in place of
symbolic evaluation, and symbolic evaluation among the phases outside the default order.
A path cap, which only symbolic evaluation reads, is refused for a pipeline without a symbolic
evaluation phase, whatever `--vcgen` says (`vcgenFlagIssues`); `--path-cap none` sets no cap and
is accepted. `--vcgen symexec[:MODE]` runs symbolic execution in place of symbolic evaluation
(`symexec` alone means `symexec:merged`); a path cap is refused under it whatever its merge mode,
since `--vcgen symexec:merge-above:N` sets its merging. `--vcgen symexec` is refused for an
explicit pipeline without a symbolic execution phase. The default orders of `--vcgen symexec`
and `--vcgen wp` run the contextual rewriting phase after `betaReduce`, and those of the legacy
symbolic evaluator, `--vcgen usp` and `--vcgen uwp` do not; a `--phases` list without it runs
the rest of the order. Every mode names the same phases (`nameablePhases`).
`verify --phases` with no input file refuses the same flags (`phasesReport`), and refuses
`--vcgen` together with `--phases`, since each chooses the run's Core pipeline (`vcgenConflict`). -/

meta section

open Strata.Cli

/--
info: To run the phases in the default order:

  --phases typeCheck,assertNoCFGBodies,callElim,termCheck,precondElim,seqTotalize,insertLoopInvariantAsserts,loopElim,genOpaqueTypeParams,monomorphizeFunctions,simplify,nondetElim,declObligations,wp,ssa,wpLoop,betaReduce,contextualRewrite,lambdaLift,separateVarNames

You can change this order. Give it back to --phases with no input file and
Strata reports whether it composes without verifying anything.
To see what each phase requires and delivers, use --display-phase-contracts.

Available, not in the default order:

  inlineProcedures
  unrollBoundedQuantifiers
  functionInlining
  foldAxioms
  equalitySimplification
  guardFwd
  defInline
  deadDefElim
  guardProp
  ctorFold
  symbolicEval
  symExec
  commonSubexprElim
  hoistNondetChoices
  cfgLoopElim
  passiveVC:usp
  lambdaLiftIfNeeded

symExec merges paths at every join; symExec:MODE sets its merge mode, MODE being per-path, merged or merge-above:N (N ≥ 1).

commonSubexprElim runs on every program; commonSubexprElim:minTreeSize=N runs only on a program with an expression whose tree has more than N nodes.

passiveVC:usp derives the verification conditions by strongest postconditions, passiveVC:uwp by weakest preconditions.
-/
#guard_msgs in
#eval IO.println (displayPhasesFor {} { Core.VerifyOptions.quiet with vcgen := .wp })

/-- The issues `vcgenFlagIssues` reports for the options these flags parse to, for a run of
    `phases` (`none` for the default order). -/
private def issuesOf (flags : List (String × String))
    (phases : Option (List Core.PipelinePhase) := none) : IO (List String) := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  return vcgenFlagIssues (← parseVerifyOptions pflags Core.VerifyOptions.quiet) phases

/-- The warnings `vcgenFlagWarnings` gives for the options these flags parse to, for the default
    order. -/
private def warningsOf (flags : List (String × String)) : IO (List String) := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  return vcgenFlagWarnings (← parseVerifyOptions pflags Core.VerifyOptions.quiet)

/-! Under the default order of `--vcgen wp`, which runs no symbolic evaluation, a path cap has no
effect: it is not refused, and the run warns. -/

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "wp"), ("path-cap", "4")])

/--
info: [--path-cap has no effect under --vcgen wp; add --vcgen symbolic to bound symbolic evaluation's paths]
-/
#guard_msgs in
#eval do IO.println (← warningsOf [("path-cap", "4")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← warningsOf [("vcgen", "symbolic"), ("path-cap", "4")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "wp"), ("path-cap", "none")])

/-! A pipeline with a symbolic evaluation phase reads the path cap whatever `--vcgen` says. -/

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "wp"), ("path-cap", "4")]
  (some [Core.symbolicEvalPipelinePhase]))

/--
info: [--path-cap applies only to a pipeline that runs symbolic evaluation: it bounds the paths symbolic evaluation keeps, and the phases of this run keep none. Add symbolicEval to --phases, or give --vcgen symbolic in place of --phases. To bound the paths of symbolic execution instead, name it symExec:merge-above:N in --phases.]
-/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "wp"), ("path-cap", "4")]
  (some (Core.wpVCGenPhases Core.VerifyOptions.quiet)))

/-! A pipeline without a symbolic evaluation phase does not read the path cap under
`--vcgen symbolic` either. -/

/--
info: [--path-cap applies only to a pipeline that runs symbolic evaluation: it bounds the paths symbolic evaluation keeps, and the phases of this run keep none. Add symbolicEval to --phases, or give --vcgen symbolic in place of --phases. To bound the paths of symbolic execution instead, name it symExec:merge-above:N in --phases.]
-/
#guard_msgs in
#eval do IO.println (← issuesOf [("path-cap", "4")]
  (some (Core.wpVCGenPhases Core.VerifyOptions.quiet)))

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("path-cap", "4")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "wp")])

/-! The merge modes of `--vcgen symexec` run on the default order, which has a symbolic
execution phase. -/

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "symexec")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "symexec:merge-above:2")])

/-! An explicit pipeline: refused without a `symExec` phase, accepted with one. -/

/-- info: [--vcgen symexec applies only to a pipeline that runs symbolic execution, such as the
default order of --vcgen symexec: it selects how symbolic execution merges paths, and the pipeline
of this run has no symbolic execution phase.] -/
#guard_msgs (whitespace := lax) in
#eval do IO.println (← issuesOf [("vcgen", "symexec:per-path")]
  (some (Core.wpVCGenPhases Core.VerifyOptions.quiet)))

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "symexec:per-path")]
  (some [Core.symExecPipelinePhase]))

/-! The default orders of `--vcgen symexec` and `--vcgen wp` run the `contextualRewrite` phase
after `betaReduce`. Those of the legacy symbolic evaluator, `--vcgen usp` and `--vcgen uwp` do
not run it. -/

/-- The phases the default order of the options these flags parse to runs after `betaReduce`. -/
private def afterBetaReduce (flags : List (String × String)) : IO Unit := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  let o ← parseVerifyOptions pflags Core.VerifyOptions.quiet
  IO.println (((Core.corePipelinePhases o).map Strata.Core.phaseName).dropWhile (· != "betaReduce"))

/--
info: [betaReduce, contextualRewrite, lambdaLift, separateVarNames]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "symexec")]

/--
info: [betaReduce, contextualRewrite, lambdaLift, separateVarNames]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "symexec:per-path")]

/--
info: [betaReduce, contextualRewrite, lambdaLift, separateVarNames]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "wp")]

/--
info: [betaReduce, lambdaLift, separateVarNames]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "usp")]

/--
info: [betaReduce, lambdaLift, separateVarNames]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "uwp")]

/--
info: [betaReduce, commonSubexprElim, lambdaLift, separateVarNames]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "symbolic")]

/-! `--path-cap N` is refused under `--vcgen symexec` whatever the merge mode: it bounds the
legacy symbolic evaluator's paths, and `--vcgen symexec:merge-above:N` sets when symbolic
execution merges. -/

/--
info: [--path-cap bounds the legacy symbolic evaluator's paths; under --vcgen symexec, use
  --vcgen symexec:merge-above:N (merge whenever more than N paths would exist).]
-/
#guard_msgs (whitespace := lax) in
#eval do IO.println (← issuesOf [("vcgen", "symexec:per-path"), ("path-cap", "3")])

/--
info: [--path-cap bounds the legacy symbolic evaluator's paths; under --vcgen symexec, use
  --vcgen symexec:merge-above:N (merge whenever more than N paths would exist).]
-/
#guard_msgs (whitespace := lax) in
#eval do IO.println (← issuesOf [("vcgen", "symexec:merge-above:2"), ("path-cap", "3")])

/--
info: [--path-cap bounds the legacy symbolic evaluator's paths; under --vcgen symexec, use
  --vcgen symexec:merge-above:N (merge whenever more than N paths would exist).]
-/
#guard_msgs (whitespace := lax) in
#eval do IO.println (← issuesOf [("vcgen", "symexec"), ("path-cap", "3")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "symexec:per-path"), ("path-cap", "none")])

/-- The generator these flags select. -/
private def vcgenOf (flags : List (String × String)) : IO Unit := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  IO.println (repr (← parseVerifyOptions pflags Core.VerifyOptions.quiet).vcgen)

/-- info: Core.VCGenMode.symexec (Core.MergeMode.pathsAbove 2) -/
#guard_msgs in
#eval vcgenOf [("vcgen", "symexec:merge-above:2")]

/-- info: Core.VCGenMode.symexec (Core.MergeMode.never) -/
#guard_msgs in
#eval vcgenOf [("vcgen", "symexec:per-path"), ("path-cap", "none")]

-- `symexec` alone merges at every join.
/-- info: Core.VCGenMode.symexec (Core.MergeMode.always) -/
#guard_msgs in
#eval vcgenOf [("vcgen", "symexec")]

/-- info: Core.VCGenMode.symbolic -/
#guard_msgs in
#eval vcgenOf [("vcgen", "symbolic")]

/-- info: Core.VCGenMode.wp -/
#guard_msgs in
#eval vcgenOf [("vcgen", "wp")]

-- Given more than once, the last `--vcgen` counts (`ParsedFlags.getString`).
/-- info: Core.VCGenMode.symexec (Core.MergeMode.always) -/
#guard_msgs in
#eval vcgenOf [("vcgen", "wp"), ("vcgen", "symexec")]

/-- info: Core.VCGenMode.symbolic -/
#guard_msgs in
#eval vcgenOf [("vcgen", "symexec:per-path"), ("vcgen", "symbolic")]

/-! Every mode names the same phases (`nameablePhases`), each once. -/

/-- Whether `name` resolves against the nameable phases of `o`. -/
private def resolves (o : Core.VerifyOptions) (name : String) : Bool :=
  (Strata.Core.resolvePhases (Strata.Core.nameablePhases o) [name]).isOk

/-- The modes: default (`--vcgen wp`), `--vcgen symbolic`, and `--vcgen symexec` under each
    merge mode. -/
private def modes : List Core.VerifyOptions :=
  let q := Core.VerifyOptions.quiet
  [q, { q with vcgen := .symbolic }, { q with vcgen := .symexec .never },
    { q with vcgen := .symexec .always }, { q with vcgen := .symexec (.pathsAbove 4) }]

#guard resolves Core.VerifyOptions.quiet "symExec"
#guard resolves { Core.VerifyOptions.quiet with vcgen := .symexec .never } "symbolicEval"
#guard modes.all fun o => ["symExec", "symbolicEval", "commonSubexprElim", "wp", "ssa",
  "declObligations", "deadDefElim", "contextualRewrite"].all (resolves o)
#guard (modes.eraseIdx 1).all fun o =>
  ((Core.corePipelinePhases o).map Strata.Core.phaseName).contains "contextualRewrite"
#guard ([{ Core.VerifyOptions.quiet with vcgen := .symbolic },
    { Core.VerifyOptions.quiet with vcgen := .usp },
    { Core.VerifyOptions.quiet with vcgen := .uwp }]).all fun o =>
  !((Core.corePipelinePhases o).map Strata.Core.phaseName).contains "contextualRewrite"
#guard modes.all fun o =>
  let names := (Strata.Core.nameablePhases o).map Strata.Core.phaseName
  names.eraseDups.length == names.length
#guard modes.all fun o =>
  ((Strata.Core.nameablePhases o).map Strata.Core.phaseName).mergeSort ==
    ((Strata.Core.nameablePhases Core.VerifyOptions.quiet).map Strata.Core.phaseName).mergeSort

/-! A value that names no generator, or `symexec:` followed by nothing or by a value that names
no merge mode, is refused (`parseVCGenFlag`, which `parseVerifyOptions` exits on). -/

/-- The verdict of `parseVCGenFlag` on `value` over the quiet options. -/
private def vcgenFlagOf (value : String) : String :=
  match parseVCGenFlag (some value) Core.VerifyOptions.quiet.vcgen with
  | .ok vcgen => s!"ok {repr vcgen}"
  | .error msg => s!"refused: {msg}"

/--
info: refused: Invalid vcgen: 'bogus'. Must be 'symbolic', 'wp', 'usp', 'uwp' or
  'symexec[:per-path|merged|merge-above:N]'.
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (vcgenFlagOf "bogus")

/--
info: refused: Invalid vcgen: 'symexec:bogus'. The merge mode after 'symexec:' must be
  'per-path', 'merged' or 'merge-above:N' (N ≥ 1).
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (vcgenFlagOf "symexec:bogus")

/--
info: refused: Invalid vcgen: 'symexec:merge-above:0'. The merge mode after 'symexec:' must be
  'per-path', 'merged' or 'merge-above:N' (N ≥ 1).
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (vcgenFlagOf "symexec:merge-above:0")

/--
info: refused: Invalid vcgen: 'symexec:never'. The merge mode after 'symexec:' must be
  'per-path', 'merged' or 'merge-above:N' (N ≥ 1).
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (vcgenFlagOf "symexec:never")

/--
info: refused: Invalid vcgen: 'symexec:always'. The merge mode after 'symexec:' must be
  'per-path', 'merged' or 'merge-above:N' (N ≥ 1).
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (vcgenFlagOf "symexec:always")

/--
info: refused: Invalid vcgen: 'symexec:paths:2'. The merge mode after 'symexec:' must be
  'per-path', 'merged' or 'merge-above:N' (N ≥ 1).
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (vcgenFlagOf "symexec:paths:2")

/--
info: refused: Invalid vcgen: 'symexec:'. The merge mode after 'symexec:' must be
  'per-path', 'merged' or 'merge-above:N' (N ≥ 1).
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (vcgenFlagOf "symexec:")

/-- info: ok Core.VCGenMode.symexec (Core.MergeMode.always) -/
#guard_msgs in
#eval IO.println (vcgenFlagOf "symexec")

/-- info: ok Core.VCGenMode.symexec (Core.MergeMode.always) -/
#guard_msgs in
#eval IO.println (vcgenFlagOf "symexec:merged")

/-- info: ok Core.VCGenMode.symexec (Core.MergeMode.never) -/
#guard_msgs in
#eval IO.println (vcgenFlagOf "symexec:per-path")

/-- info: ok Core.VCGenMode.symbolic -/
#guard_msgs in
#eval IO.println (vcgenFlagOf "symbolic")

/-- info: ok Core.VCGenMode.wp -/
#guard_msgs in
#eval IO.println (vcgenFlagOf "wp")

/-! `verify --phases` with no input file: the default resolver, the default order of
`--vcgen wp` given by name. -/

/-- The phase names of the default order of `--vcgen wp`, comma-separated. -/
private def wpOrder : String :=
  ",".intercalate ((Core.corePipelinePhases { Core.VerifyOptions.quiet with vcgen := .wp }).map
    Strata.Core.phaseName)

/-- What `verify --phases` with no input file reports for these flags, with the default
    resolver: its lines, or `refused: ` and the refusal. -/
private def reportOf (flags : List (String × String)) : IO Unit := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  match phasesReport {} pflags (← parseVerifyOptions pflags Core.VerifyOptions.quiet) with
  | .ok lines => lines.forM IO.println
  | .error msg => IO.println s!"refused: {msg}"

/--
info: refused: --path-cap applies only to a pipeline that runs symbolic evaluation: it bounds the paths symbolic evaluation keeps, and the phases of this run keep none. Add symbolicEval to --phases, or give --vcgen symbolic in place of --phases. To bound the paths of symbolic execution instead, name it symExec:merge-above:N in --phases.
-/
#guard_msgs in
#eval reportOf [("path-cap", "3"), ("phases", wpOrder)]

/--
info: This order composes: typeCheck, assertNoCFGBodies, callElim, termCheck, precondElim, seqTotalize, insertLoopInvariantAsserts, loopElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, nondetElim, declObligations, wp, ssa, wpLoop, betaReduce, contextualRewrite, lambdaLift, separateVarNames
-/
#guard_msgs in
#eval reportOf [("phases", wpOrder)]

/-! Each run chooses its Core pipeline in exactly one way: `--vcgen` with `--phases` is refused,
whatever the two say. -/

/-- info: refused: --vcgen and --phases both choose the Core pipeline of the run: pass one. --vcgen selects the default order of a VC generator; --phases names the pipeline itself. -/
#guard_msgs in
#eval reportOf [("vcgen", "wp"), ("phases", wpOrder)]

/-- info: refused: --vcgen and --phases both choose the Core pipeline of the run: pass one. --vcgen selects the default order of a VC generator; --phases names the pipeline itself. -/
#guard_msgs in
#eval reportOf [("vcgen", "symbolic"), ("phases", wpOrder)]

/-! The default orders of `--vcgen symexec` and `--vcgen wp` without `contextualRewrite`, the
phase lists that run them without contextual rewriting, compose. -/

/-- The phase names of the default order of `o` without `contextualRewrite`, comma-separated. -/
private def withoutRewrite (o : Core.VerifyOptions) : String :=
  ",".intercalate (((Core.corePipelinePhases o).map Strata.Core.phaseName).erase
    "contextualRewrite")

/--
info: This order composes: hoistNondetChoices, typeCheck, cfgLoopElim, callElim, termCheck, precondElim, seqTotalize, insertLoopInvariantAsserts, loopElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, nondetElim, symExec, betaReduce, lambdaLift, separateVarNames
-/
#guard_msgs in
#eval reportOf [("phases",
  (withoutRewrite { Core.VerifyOptions.quiet with vcgen := .symexec .never }).replace ",symExec,"
    ",symExec:per-path,")]

/--
info: This order composes: typeCheck, assertNoCFGBodies, callElim, termCheck, precondElim, seqTotalize, insertLoopInvariantAsserts, loopElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, nondetElim, declObligations, wp, ssa, wpLoop, betaReduce, lambdaLift, separateVarNames
-/
#guard_msgs in
#eval reportOf [("phases", withoutRewrite { Core.VerifyOptions.quiet with vcgen := .wp })]

/-! A phase list sets the merge mode of symbolic execution in the phase's name,
`symExec:MODE`, with the modes of `--vcgen symexec:MODE`; a bare `symExec` merges at every
join. Each mode resolves to the phase under that mode; none establishes `noInits`, since the
path explorer declares the symbols it names values with. -/

/-- Whether `name` resolves, and if so whether the phase establishes `noInits`. -/
private def symExecNamed (name : String) : String :=
  match Strata.Core.resolvePhases (Strata.Core.nameablePhases Core.VerifyOptions.quiet) [name]
      (options := Core.VerifyOptions.quiet) with
  | .ok [p] => s!"{Strata.Core.phaseName p}: noInits {(Strata.Pipeline.factsOf p.establishes).contains .noInits}"
  | .ok _ => "unexpected"
  | .error msg => s!"refused: {msg}"

/--
info: symExec: noInits false
symExec: noInits false
symExec: noInits false
symExec: noInits false
refused: Invalid merge mode in 'symExec:sometimes': after 'symExec:' comes per-path, merged or merge-above:N (N ≥ 1).
-/
#guard_msgs in
#eval ["symExec", "symExec:per-path", "symExec:merged", "symExec:merge-above:3",
  "symExec:sometimes"].forM fun n => IO.println (symExecNamed n)

/--
info: This order composes: hoistNondetChoices, typeCheck, cfgLoopElim, callElim, termCheck, precondElim, seqTotalize, insertLoopInvariantAsserts, loopElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, nondetElim, symExec, betaReduce, contextualRewrite, lambdaLift, separateVarNames
-/
#guard_msgs in
#eval reportOf [("phases", ",".intercalate ((Core.corePipelinePhases
  { Core.VerifyOptions.quiet with vcgen := .symexec .never }).map Strata.Core.phaseName |>.map
    fun n => if n == "symExec" then "symExec:per-path" else n))]

/-! A phase list sets the tree-size bound of common subexpression elimination in the phase's
name, `commonSubexprElim:minTreeSize=N`; a bare `commonSubexprElim` is unbounded. Another option,
or a size that is not a number, is refused. -/

/-- Whether `name` resolves to a phase. -/
private def cseNamed (name : String) : String :=
  match Strata.Core.resolvePhases (Strata.Core.nameablePhases Core.VerifyOptions.quiet) [name]
      (options := Core.VerifyOptions.quiet) with
  | .ok [p] => s!"{Strata.Core.phaseName p}"
  | .ok _ => "unexpected"
  | .error msg => s!"refused: {msg}"

/--
info: commonSubexprElim
commonSubexprElim
refused: Invalid option in 'commonSubexprElim:minTreeSize=big': after 'commonSubexprElim:' comes minTreeSize=N: run only on a program with an expression whose tree has more than N nodes.
refused: Invalid option in 'commonSubexprElim:sometimes': after 'commonSubexprElim:' comes minTreeSize=N: run only on a program with an expression whose tree has more than N nodes.
-/
#guard_msgs in
#eval ["commonSubexprElim", "commonSubexprElim:minTreeSize=100000",
  "commonSubexprElim:minTreeSize=big", "commonSubexprElim:sometimes"].forM fun n =>
    IO.println (cseNamed n)

/-! `--display-phases` under `--vcgen symexec:per-path` prints no common subexpression
elimination: the path explorer names values itself. -/

#guard ((displayPhasesFor {} { Core.VerifyOptions.quiet with vcgen := .symexec .never }).splitOn
  ",commonSubexprElim").length == 1
#guard ((displayPhasesFor {} { Core.VerifyOptions.quiet with vcgen := .symbolic }).splitOn
  "commonSubexprElim:minTreeSize=").length == 2

/-! `--display-phases` under `--vcgen symexec:per-path` names the phase `symExec:per-path` in
the default order it prints, so that order, given back to `--phases`, runs under that mode. -/

#guard ((displayPhasesFor {} { Core.VerifyOptions.quiet with vcgen := .symexec .never }).splitOn
  ",symExec:per-path,").length == 2

#guard ((displayPhasesFor {}
  { Core.VerifyOptions.quiet with vcgen := .symexec (.pathsAbove 2) }).splitOn
  ",symExec:merge-above:2,").length == 2

/-! `--fresh-retry-timeout PCT` takes a percentage from 1 to 99, and is refused together with
`--no-fresh-retry`, which turns every fresh retry off. -/

/-- What `parseFreshRetryTimeout` makes of these flags. -/
private def freshRetryOf (flags : List (String × String)) : String :=
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  match parseFreshRetryTimeout (pflags.getString "fresh-retry-timeout")
      (pflags.getBool "no-fresh-retry") none with
  | .ok p => s!"ok {p}"
  | .error msg => s!"refused: {msg}"

#guard freshRetryOf [] == "ok none"
#guard freshRetryOf [("fresh-retry-timeout", "10")] == "ok (some 10)"

/-- info: refused: Invalid fresh retry timeout: '100'. Must be a percentage from 1 to 99. -/
#guard_msgs in
#eval IO.println (freshRetryOf [("fresh-retry-timeout", "100")])

/--
info: refused: --fresh-retry-timeout and --no-fresh-retry cannot be given together: --no-fresh-retry turns off every fresh retry, that of a timed out goal included.
-/
#guard_msgs in
#eval IO.println (freshRetryOf [("fresh-retry-timeout", "10"), ("no-fresh-retry", "")])

/-! The passive generators: `--vcgen usp` and `--vcgen uwp` name them, with no symbolic
execution mode, and a path cap, which only the legacy symbolic evaluator reads, is refused
under them. -/

/-- info: ok Core.VCGenMode.usp -/
#guard_msgs in
#eval IO.println (vcgenFlagOf "usp")

/-- info: ok Core.VCGenMode.uwp -/
#guard_msgs in
#eval IO.println (vcgenFlagOf "uwp")

/--
info: [--path-cap applies only to a pipeline that runs symbolic evaluation: it bounds the paths symbolic evaluation keeps, and --vcgen usp runs none. Add --vcgen symbolic to run symbolic evaluation.]
-/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "usp"), ("path-cap", "3")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "uwp")])


/-! `--cel-mode gating` is refused under symbolic execution and the passive generators, which
have no proved counterexample back-link; `--cel-mode advisory` and `off` are accepted. -/

/-- info: [--cel-mode gating cannot be used with --vcgen symexec, usp or uwp: gating reports a failure only for a counterexample lifted back to the source program, and symbolic execution and passive VC generation have no proved counterexample back-link, so every result would be reported unknown. Use --cel-mode advisory or off with these VC generators, or --cel-mode gating with --vcgen symbolic or wp.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "symexec"), ("cel-mode", "gating")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "symexec"), ("cel-mode", "advisory")])

/-- info: [--cel-mode gating cannot be used with --vcgen symexec, usp or uwp: gating reports a failure only for a counterexample lifted back to the source program, and symbolic execution and passive VC generation have no proved counterexample back-link, so every result would be reported unknown. Use --cel-mode advisory or off with these VC generators, or --cel-mode gating with --vcgen symbolic or wp.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "usp"), ("cel-mode", "gating")])

/-- info: [--cel-mode gating cannot be used with --vcgen symexec, usp or uwp: gating reports a failure only for a counterexample lifted back to the source program, and symbolic execution and passive VC generation have no proved counterexample back-link, so every result would be reported unknown. Use --cel-mode advisory or off with these VC generators, or --cel-mode gating with --vcgen symbolic or wp.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "uwp"), ("cel-mode", "gating")])

/-- info: []
[] -/
#guard_msgs in
#eval do
  IO.println (← issuesOf [("vcgen", "usp"), ("cel-mode", "advisory")])
  IO.println (← issuesOf [("vcgen", "uwp"), ("cel-mode", "off")])


/-- The CEL mode (`effectiveCELMode`) of the options `flags` parse to. -/
private def celModeOf (flags : List (String × String))
    (base : Core.VerifyOptions := Core.VerifyOptions.quiet) : IO String := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  return toString (repr (← parseVerifyOptions pflags base).effectiveCELMode)

-- A run writing SARIF lifts only on request: without `--cel-mode` it is `off`
-- (`Core.CELMode.sarifDefault`), with it the mode given; without SARIF the default holds.
-- A mode the base options name is kept, and a base writing SARIF lifts only on request too.
/--
info: Core.CELMode.off
Core.CELMode.off
Core.CELMode.advisory
Core.CELMode.gating
Core.CELMode.advisory
Core.CELMode.gating
Core.CELMode.off
-/
#guard_msgs in
#eval do
  IO.println (← celModeOf [("sarif", "")])
  IO.println (← celModeOf [("output-format", "sarif")])
  IO.println (← celModeOf [("sarif", ""), ("cel-mode", "advisory")])
  IO.println (← celModeOf [("sarif", ""), ("cel-mode", "gating")])
  IO.println (← celModeOf [])
  IO.println (← celModeOf [("sarif", "")]
    { Core.VerifyOptions.quiet with celMode := some .gating })
  IO.println (← celModeOf [] { Core.VerifyOptions.quiet with outputSarif := true })

end
