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
`--vcgen` together with `--phases`, since each chooses the run's Core pipeline (`vcgenConflict`).

The Lean modes `--vcgen lean-comp` and `--vcgen lean-step` run no pipeline phase, so their
default order has none after `nondetElim`, and they refuse a path cap, `--incremental`, a
pipeline other than the default order, a check mode other than `deductive`, a check level other
than `minimal`, `--check`, `--contract-wf procedure`, `--stop-on-first-error`, `--lean-directory`
(with or without `--lean-scope`), `--vc-directory`, `--parallel` with a worker count other than
the default, a solver other than the default, `--keep-all-files`, `--set-option`,
`--solver-timeout` other than the default, `--min-sessions`, `--use-array-theory`,
`--remove-irrelevant-axioms` other than `off`, `--remove-irrelevant-datatypes`, the cvc5 flags and
`--no-solve` (`vcgenLeanFlagIssues`). The
`--lean-*` flags set the `lean*` fields of `Core.VerifyOptions`, which only the Lean modes read,
so another mode refuses them when they set a value other than the default
(`vcgenNonLeanFlagIssues`); `--lean-closer-report` is off by default, and `--lean-generator` is
`wp` by default and refuses a value other than `wp` and `vcgen`. `Core.verifyProgram` in a
Lean mode refuses the arguments that configure pipeline phases or a solver, and the entry facts. -/

meta section

open Strata.Cli

/--
info: To run the phases in the default order:

  --phases typeCheck,desugarAsserts,eraseAscriptions,assertNoCFGBodies,callElim,termCheck,precondElim,seqTotalize,insertLoopInvariantAsserts,loopElim,genOpaqueTypeParams,monomorphizeFunctions,simplify,nondetElim,declObligations,wp,ssa,wpLoop,betaReduce,contextualRewrite,lambdaLift,separateVarNames,stringsToSmt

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
  cfgLoopElim
  passiveVC:usp
  lambdaLiftIfNeeded

symExec merges paths at every join; symExec:MODE sets its merge mode, MODE being per-path, merged or merge-above:N (N ≥ 1).

commonSubexprElim runs on every program; commonSubexprElim:minTreeSize=N runs only on a program with an expression whose tree has more than N nodes.

passiveVC:usp derives the verification conditions by strongest postconditions, passiveVC:uwp by weakest preconditions.
-/
#guard_msgs in
#eval IO.println (displayPhasesFor {} { Core.VerifyOptions.quiet with vcgen := .wp })

-- Source elaboration is opt-in. All VC generators keep their stock order; only
-- the representation split is added to the phase catalog.
#eval show IO Unit from do
  let ordinary ← parseVerifyOptions {} Core.VerifyOptions.quiet
  let disabled ←
    parseVerifyOptions (ParsedFlags.insert {} "heap-api" (some "off")) Core.VerifyOptions.quiet
  let enabled ←
    parseVerifyOptions (ParsedFlags.insert {} "heap-api" (some "on")) Core.VerifyOptions.quiet
  unless !ordinary.heapApi && !disabled.heapApi && enabled.heapApi do
    throw (IO.userError "unexpected default or explicit heap API mode")
  -- None of these names is a declared phase anywhere in the tree; the pin keeps
  -- any of them from becoming nameable.
  let heapPhases := ["heapHostedFront", "heapTheoryHosted", "heapHostedGate", "counterModel",
    "heapLoweringRequired"]
  for mode in [Core.VCGenMode.wp, .symexec .always, .symbolic, .usp, .uwp] do
    let opts := { ordinary with vcgen := mode }
    let on := { enabled with vcgen := mode }
    let phaseNames (o : Core.VerifyOptions) := (Core.corePipelinePhases o).map Strata.Core.phaseName
    unless phaseNames opts == phaseNames { disabled with vcgen := mode } &&
        !(phaseNames opts).any heapPhases.contains do
      throw (IO.userError s!"{repr mode}: default pipeline includes heap phases")
    unless phaseNames on == phaseNames opts do
      throw (IO.userError s!"{repr mode}: heap source elaboration changed the default phase order")
    let optional := ["perFieldModel"]
    for name in
        heapPhases ++ ["heapGate", "assertHeapWellFormed", "assertHeapGateIntegrity"] ++ optional do
      let resolve (o : Core.VerifyOptions) :=
        Strata.Core.resolvePhases (Strata.Core.nameablePhases o) [name] (options := o)
      unless !(resolve opts).isOk && (resolve on).isOk == optional.contains name do
        throw (IO.userError s!"{repr mode}/{name}: unexpected CLI phase availability")

/-- The issues `vcgenFlagIssues` reports for the options these flags parse to, with
    `checkOnly` as `--check` sets it, for a run of `phases` (`none` for the default order). -/
private def issuesOf (flags : List (String × String))
    (phases : Option (List Core.PipelinePhase) := none) (checkOnly := false) :
    IO (List String) := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  let opts ← parseVerifyOptions pflags Core.VerifyOptions.quiet
  return vcgenFlagIssues { opts with checkOnly } phases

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
info: [betaReduce, contextualRewrite, lambdaLift, separateVarNames, stringsToSmt]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "symexec")]

/--
info: [betaReduce, contextualRewrite, lambdaLift, separateVarNames, stringsToSmt]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "symexec:per-path")]

/--
info: [betaReduce, contextualRewrite, lambdaLift, separateVarNames, stringsToSmt]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "wp")]

/--
info: [betaReduce, lambdaLift, separateVarNames, stringsToSmt]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "usp")]

/--
info: [betaReduce, lambdaLift, separateVarNames, stringsToSmt]
-/
#guard_msgs in
#eval afterBetaReduce [("vcgen", "uwp")]

/--
info: [betaReduce, commonSubexprElim, lambdaLift, separateVarNames, stringsToSmt]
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
info: refused: Invalid vcgen: 'bogus'. Must be 'symbolic', 'wp', 'usp', 'uwp',
  'symexec[:per-path|merged|merge-above:N]', 'lean-comp' or 'lean-step'.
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
info: This order composes: typeCheck, desugarAsserts, eraseAscriptions, assertNoCFGBodies, callElim, termCheck, precondElim, seqTotalize, insertLoopInvariantAsserts, loopElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, nondetElim, declObligations, wp, ssa, wpLoop, betaReduce, contextualRewrite, lambdaLift, separateVarNames, stringsToSmt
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
info: This order composes: typeCheck, desugarAsserts, eraseAscriptions, cfgLoopElim, callElim, termCheck, precondElim, seqTotalize, insertLoopInvariantAsserts, loopElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, nondetElim, symExec, betaReduce, lambdaLift, separateVarNames, stringsToSmt
-/
#guard_msgs in
#eval reportOf [("phases",
  (withoutRewrite { Core.VerifyOptions.quiet with vcgen := .symexec .never }).replace ",symExec,"
    ",symExec:per-path,")]

/--
info: This order composes: typeCheck, desugarAsserts, eraseAscriptions, assertNoCFGBodies, callElim, termCheck, precondElim, seqTotalize, insertLoopInvariantAsserts, loopElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, nondetElim, declObligations, wp, ssa, wpLoop, betaReduce, lambdaLift, separateVarNames, stringsToSmt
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
info: This order composes: typeCheck, desugarAsserts, eraseAscriptions, cfgLoopElim, callElim, termCheck, precondElim, seqTotalize, insertLoopInvariantAsserts, loopElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, nondetElim, symExec, betaReduce, contextualRewrite, lambdaLift, separateVarNames, stringsToSmt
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


/-! `--cel-mode gating` is accepted under symbolic execution, which has a counterexample back-link
(`symExecCexLink`), and under the passive generators (`passiveVCCexLink`) with their default
orders; `--cel-mode advisory` and `off` are accepted. -/

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "symexec"), ("cel-mode", "gating")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "symexec"), ("cel-mode", "advisory")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "usp"), ("cel-mode", "gating")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "uwp"), ("cel-mode", "gating")])

/-- info: []
[] -/
#guard_msgs in
#eval do
  IO.println (← issuesOf [("vcgen", "usp"), ("cel-mode", "advisory")])
  IO.println (← issuesOf [("vcgen", "uwp"), ("cel-mode", "off")])

/-- The issues of `flags` for a phase list naming the passive VC phase as `name`, resolved from
    the phases nameable under the options the flags parse to. -/
private def passiveListIssues (flags : List (String × String)) (name : String) :
    IO (List String) := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  let o ← parseVerifyOptions pflags Core.VerifyOptions.quiet
  match Strata.Core.resolvePhases (Strata.Core.nameablePhases o) [name] (options := o) with
  | .ok ps => issuesOf flags (some ps)
  | .error e => throw (IO.userError s!"{name}: {e}")

/-! A phase list naming the passive VC phase gets it with the back-links of the orders of
`--vcgen usp` and `uwp` (`passiveVCWired`), with either generator, so `--cel-mode gating` is
accepted for it under those modes. Under another mode the phases around it have that mode's
links, and gating is refused; so is a pipeline built with the bare phase, or with the phase
wired by `noLiftCexLink`, under any mode. `--cel-mode advisory` is accepted. -/

/--
info: [--cel-mode gating cannot be used with a --phases list that names passiveVC: a --phases run takes the default --vcgen wp, whose phases do not lift the passive VC phase's counterexamples, so every failure would be reported unknown. Use --vcgen usp or uwp without --phases, or --cel-mode advisory or off.]
[]
[]
[]
[]
-/
#guard_msgs in
#eval do
  IO.println (← passiveListIssues [("vcgen", "wp"), ("cel-mode", "gating")] "passiveVC:usp")
  IO.println (← passiveListIssues [("vcgen", "wp"), ("cel-mode", "advisory")] "passiveVC:usp")
  IO.println (← passiveListIssues [("vcgen", "usp"), ("cel-mode", "gating")] "passiveVC")
  IO.println (← passiveListIssues [("vcgen", "usp"), ("cel-mode", "gating")] "passiveVC:uwp")
  IO.println (← passiveListIssues [("vcgen", "uwp"), ("cel-mode", "gating")] "passiveVC:usp")

/--
info: [--cel-mode gating cannot be used with a --phases list that names passiveVC: a --phases run takes the default --vcgen wp, whose phases do not lift the passive VC phase's counterexamples, so every failure would be reported unknown. Use --vcgen usp or uwp without --phases, or --cel-mode advisory or off.]
[--cel-mode gating cannot be used with a --phases list that names passiveVC: a --phases run takes the default --vcgen wp, whose phases do not lift the passive VC phase's counterexamples, so every failure would be reported unknown. Use --vcgen usp or uwp without --phases, or --cel-mode advisory or off.]
[]
-/
#guard_msgs in
#eval do
  IO.println (← issuesOf [("vcgen", "usp"), ("cel-mode", "gating")]
    (some [Core.passiveVCPipelinePhase .usp []]))
  IO.println (← issuesOf [("vcgen", "usp"), ("cel-mode", "gating")]
    (some [Core.noLiftCexLink (Core.passiveVCPipelinePhase .usp [])]))
  IO.println (← issuesOf [("vcgen", "wp"), ("cel-mode", "advisory")]
    (some [Core.passiveVCPipelinePhase .usp []]))


/-- The CEL mode (`celMode`) of the options `flags` parse to. -/
private def celModeOf (flags : List (String × String))
    (base : Core.VerifyOptions := Core.VerifyOptions.quiet) : IO String := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  return toString (repr (← parseVerifyOptions pflags base).celMode)

-- Without `--cel-mode` the mode is `off`, with or without SARIF output; with it the mode given.
-- A mode the base options name is kept.
/--
info: Core.CELMode.off
Core.CELMode.off
Core.CELMode.advisory
Core.CELMode.gating
Core.CELMode.off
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
    { Core.VerifyOptions.quiet with celMode := .gating })
  IO.println (← celModeOf [] { Core.VerifyOptions.quiet with outputSarif := true })
/-! ## The Lean modes -/

/-- The `--vcgen` mode, the `--lean-*` options and the Lean options these flags parse to. -/
private def leanOptionsOf (flags : List (String × String)) : IO Unit := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  let o ← parseVerifyOptions pflags Core.VerifyOptions.quiet
  IO.println s!"{o.vcgen.flagName} lean={o.vcgen.isLean} jobs={o.leanJobs} \
    timeout={o.leanTimeout} heartbeats={o.leanMaxHeartbeats} report={o.leanReport}"

/-- info: wp lean=false jobs=1 timeout=0 heartbeats=400000 report=none -/
#guard_msgs in
#eval leanOptionsOf []

/-- info: lean-comp lean=true jobs=1 timeout=0 heartbeats=400000 report=none -/
#guard_msgs in
#eval leanOptionsOf [("vcgen", "lean-comp")]

/-- info: lean-step lean=true jobs=4 timeout=30 heartbeats=1000 report=(some r.json) -/
#guard_msgs in
#eval leanOptionsOf [("vcgen", "lean-step"), ("lean-jobs", "4"), ("lean-timeout", "30"),
  ("lean-max-heartbeats", "1000"), ("lean-report", "r.json")]

-- `--lean-timeout none` sets no wall-clock limit, which the options hold as `0`.
/-- info: lean-comp lean=true jobs=1 timeout=0 heartbeats=400000 report=none -/
#guard_msgs in
#eval leanOptionsOf [("vcgen", "lean-comp"), ("lean-timeout", "none")]

-- `--lean-closer-report` turns on the closer report of the certificate report, off by default:
-- `leanCloserReport` with the flag, then without it.
/-- info: (true, false) -/
#guard_msgs in
#eval do
  let on ← parseVerifyOptions (ParsedFlags.insert {} "lean-closer-report" none)
    Core.VerifyOptions.quiet
  let off ← parseVerifyOptions {} Core.VerifyOptions.quiet
  return (on.leanCloserReport, off.leanCloserReport)

-- `--lean-generator` selects the VC generator of the certificates, `wp` by default:
-- `leanGenerator` with `vcgen`, with `wp`, then without the flag.
/-- info: vcgen wp wp -/
#guard_msgs in
#eval do
  let v ← parseVerifyOptions (ParsedFlags.insert {} "lean-generator" (some "vcgen"))
    Core.VerifyOptions.quiet
  let w ← parseVerifyOptions (ParsedFlags.insert {} "lean-generator" (some "wp"))
    Core.VerifyOptions.quiet
  let d ← parseVerifyOptions {} Core.VerifyOptions.quiet
  IO.println s!"{v.leanGenerator.flagName} {w.leanGenerator.flagName} {d.leanGenerator.flagName}"

-- A value that names no generator is refused (`parseLeanGeneratorFlag`, which
-- `parseVerifyOptions` exits on).
/-- info: Invalid Lean generator: 'smt'. Must be 'wp' or 'vcgen'. -/
#guard_msgs in
#eval match parseLeanGeneratorFlag (some "smt") .wp with
  | .ok g => IO.println s!"ok {repr g}"
  | .error msg => IO.println msg

/-! Outside the Lean modes the `--lean-*` flags are refused when they set a value other than the
default. -/

/-- info: [--lean-jobs has no effect with --vcgen wp: it sets how many Lean certificates run at once, and only --vcgen lean-comp|lean-step checks certificates.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("lean-jobs", "4")])

/-- info: [--lean-timeout has no effect with --vcgen wp: it sets the wall-clock limit of one Lean certificate, and only --vcgen lean-comp|lean-step checks certificates.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "wp"), ("lean-timeout", "30")])

/-- info: [--lean-max-heartbeats has no effect with --vcgen symbolic: it sets the heartbeat limit of one Lean certificate, and only --vcgen lean-comp|lean-step checks certificates.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "symbolic"), ("lean-max-heartbeats", "1000")])

/-- info: [--lean-report has no effect with --vcgen wp: it writes the report of the Lean certificates, and only --vcgen lean-comp|lean-step checks certificates.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("lean-report", "r.json")])

/-- info: [--lean-closer-report has no effect with --vcgen wp: it lists the closers in the report of the Lean certificates, and only --vcgen lean-comp|lean-step checks certificates.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "wp"), ("lean-closer-report", "")])

/-- info: [--lean-generator has no effect with --vcgen wp: it selects the VC generator of the Lean certificates, and only --vcgen lean-comp|lean-step checks certificates.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("lean-generator", "vcgen")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "wp"), ("lean-generator", "wp")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("lean-generator", "vcgen")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("lean-jobs", "1"), ("lean-timeout", "none"),
  ("lean-max-heartbeats", "400000")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step"), ("lean-jobs", "4"),
  ("lean-report", "r.json"), ("lean-closer-report", "")])

-- The default order of the Lean modes is the phases before VC generation, then the renaming of
-- variables apart from functions and `stringsToSmt`, which every default order ends with.
#guard (Core.corePipelinePhases { Core.VerifyOptions.quiet with vcgen := .leanComp }).map
    Strata.Core.phaseName ==
  (Core.corePipelinePhases { Core.VerifyOptions.quiet with vcgen := .leanStep }).map
    Strata.Core.phaseName
#guard ((Core.corePipelinePhases { Core.VerifyOptions.quiet with vcgen := .leanComp }).map
    Strata.Core.phaseName).reverse.take 3 == ["stringsToSmt", "separateVarNames", "nondetElim"]

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("path-cap", "none")])

/-- info: [--path-cap has no effect with --vcgen lean-comp: it bounds the paths of symbolic evaluation, which this mode does not run.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("path-cap", "4")])

/-- info: [--incremental has no effect with --vcgen lean-step: it selects the solver sessions, and this mode runs no solver.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step"), ("incremental", "")])

/-- info: [A pipeline (--phases, --pipeline) has no effect with --vcgen lean-comp: this mode runs no pipeline phase; it certifies the type-checked program in Lean.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp")] (some [Core.symbolicEvalPipelinePhase]))

/-- info: This is the default order. -/
#guard_msgs in
#eval reportOf [("vcgen", "lean-comp")]

/-- info: [--check is not supported with --vcgen lean-step: this mode has no step before solving to stop at; it decides each goal by checking its certificates. Omit --check, or use --type-check to stop after type checking.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step")] (checkOnly := true))

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "wp")] (checkOnly := true))

/-- info: [--check-mode other than deductive is not supported with --vcgen lean-comp: this mode reports a goal valid when its certificates prove it and unknown otherwise, and finds no bugs.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("check-mode", "bugFinding")])

/-- info: [--check-level other than minimal is not supported with --vcgen lean-step: this mode checks validity only, by certificates, and no satisfiability.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step"), ("check-level", "full")])

/-- info: [--vc-directory has no effect with --vcgen lean-comp: it stores the SMT-Lib files of the goals, and this mode writes none.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("vc-directory", "vcs")])

/-! `--contract-wf procedure` and `--stop-on-first-error` are refused under a Lean mode: it
generates no well-formedness procedure, and it certifies every goal. -/

/-- info: [--contract-wf procedure is not supported with --vcgen lean-comp: this mode reports the well-formedness checks of a contract as lemmas, which it does not prove, and checks no procedure that precondition elimination generates. Omit --contract-wf.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("contract-wf", "procedure")])

/-- info: [--stop-on-first-error has no effect with --vcgen lean-step: this mode certifies every goal and does not stop at the first goal that is not certified.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step"), ("stop-on-first-error", "")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("contract-wf", "lemmas")])

/-! `--lean-directory` exports the validity checks a solver leaves undecided, so it is refused
under a Lean mode, with or without `--lean-scope`. -/

/-- info: [--lean-directory (and --lean-scope) has no effect with --vcgen lean-comp: it writes as Lean theorems the validity checks a solver leaves undecided, and this mode runs no solver; --lean-report writes the report of the certificates.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("lean-directory", "ldir")])

/-- info: [--lean-directory (and --lean-scope) has no effect with --vcgen lean-step: it writes as Lean theorems the validity checks a solver leaves undecided, and this mode runs no solver; --lean-report writes the report of the certificates.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step"), ("lean-directory", "ldir"),
  ("lean-scope", "all")])

/-- info: [--parallel has no effect with --vcgen lean-step: it sets the number of solver workers, and this mode runs no solver; --lean-jobs sets how many certificates run at once.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step"), ("parallel", "4")])

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step"), ("parallel", "1")])

/-- info: [--solver has no effect with --vcgen lean-comp: it selects the SMT solver, and this mode runs no solver.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("solver", "z3")])

/-! The options do not record whether `--solver` was given, so naming the default solver is
accepted. -/

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("solver", Core.defaultSolver)])

/-- info: [--keep-all-files has no effect with --vcgen lean-step: it stores the program after each pipeline phase, and this mode runs no pipeline phase.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step"), ("keep-all-files", "out")])

/-! The other flags that configure the solver are refused too, each with its own message. -/

/-- info: [--set-option has no effect with --vcgen lean-step: it sets options of the SMT solver, and this mode runs no solver., --solver-timeout has no effect with --vcgen lean-step: it limits each solver call, and this mode runs no solver; --lean-timeout and --lean-max-heartbeats limit each certificate., --min-sessions has no effect with --vcgen lean-step: it splits the goals among solver sessions, and this mode runs no solver., --use-array-theory has no effect with --vcgen lean-step: it selects the SMT encoding of maps, and this mode writes no SMT., --remove-irrelevant-axioms has no effect with --vcgen lean-step: it prunes the axioms sent to the solver, and this mode runs no solver., --remove-irrelevant-datatypes has no effect with --vcgen lean-step: it prunes the datatypes sent to the solver, and this mode runs no solver.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step"), ("set-option", "smt.mbqi=true"),
  ("solver-timeout", "5"), ("min-sessions", "3"), ("use-array-theory", ""),
  ("remove-irrelevant-axioms", "aggressive"), ("remove-irrelevant-datatypes", "")])

/-! The cvc5 flags are refused, each with its own message. -/

/-- info: [--cvc5-full-saturate-quant has no effect with --vcgen lean-comp: it configures cvc5, and this mode runs no solver., --cvc5-retry-full-saturate-quant has no effect with --vcgen lean-comp: it configures cvc5's retries, and this mode runs no solver., --cvc5-retry-timeout has no effect with --vcgen lean-comp: it limits cvc5's retries, and this mode runs no solver.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("cvc5-full-saturate-quant", ""),
  ("cvc5-retry-full-saturate-quant", ""), ("cvc5-retry-timeout", "5")])

/-! `--no-solve` is refused under a Lean mode, without asking for `--vc-directory`. -/

/-- info: [--no-solve has no effect with --vcgen lean-comp: it writes the SMT-Lib files of the goals without solving them, and this mode writes none.] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-comp"), ("no-solve", "")])

/-! The default solver timeout and `--remove-irrelevant-axioms off` set the defaults, so they are
accepted. -/

/-- info: [] -/
#guard_msgs in
#eval do IO.println (← issuesOf [("vcgen", "lean-step"), ("solver-timeout", "10"),
  ("remove-irrelevant-axioms", "off")])


/-- info: --vcgen lean-comp: mkDischarge, options.vcDirectory cannot be used with a Lean verification mode, which runs no pipeline phase and no solver and states its certificates over the factory of the program -/
#guard_msgs in
#eval show IO Unit from do
  let opts := { Core.VerifyOptions.quiet with vcgen := .leanComp, vcDirectory := some "vcs" }
  match ← (Strata.Core.verifyProgram { decls := [] } opts (mkDischarge := some Core.mkDischargeFn)).toBaseIO with
  | Except.ok _ => IO.println "accepted"
  | Except.error e => IO.println e

/-- What `Core.verifyProgram` returns for the empty program under these options: `accepted`, or
    the refusal. -/
private def verifyProgramOf (opts : Core.VerifyOptions) : IO Unit := do
  match ← (Strata.Core.verifyProgram { decls := [] } opts).toBaseIO with
  | Except.ok _ => IO.println "accepted"
  | Except.error e => IO.println e

/-! `Core.verifyProgram` in a Lean mode refuses the options the CLI refuses for it: a check mode
other than `deductive`, a check level other than `minimal`, `checkOnly` and a path cap. -/

/-- info: --vcgen lean-comp: options.checkMode other than deductive cannot be used with a Lean verification mode, which checks validity only, by certificates, finds no bugs, has no step before checking them to stop at, and runs no symbolic evaluation -/
#guard_msgs in
#eval verifyProgramOf { Core.VerifyOptions.quiet with vcgen := .leanComp, checkMode := .bugFinding }

/-- info: --vcgen lean-step: options.checkLevel other than minimal cannot be used with a Lean verification mode, which checks validity only, by certificates, finds no bugs, has no step before checking them to stop at, and runs no symbolic evaluation -/
#guard_msgs in
#eval verifyProgramOf { Core.VerifyOptions.quiet with vcgen := .leanStep, checkLevel := .full }

/-- info: --vcgen lean-comp: options.checkOnly cannot be used with a Lean verification mode, which checks validity only, by certificates, finds no bugs, has no step before checking them to stop at, and runs no symbolic evaluation -/
#guard_msgs in
#eval verifyProgramOf { Core.VerifyOptions.quiet with vcgen := .leanComp, checkOnly := true }

/-- info: --vcgen lean-comp: options.pathCap other than none cannot be used with a Lean verification mode, which checks validity only, by certificates, finds no bugs, has no step before checking them to stop at, and runs no symbolic evaluation -/
#guard_msgs in
#eval verifyProgramOf { Core.VerifyOptions.quiet with vcgen := .leanComp, pathCap := some 1 }

/-- info: --vcgen lean-step: options.checkMode other than deductive, options.checkLevel other than minimal, options.checkOnly, options.pathCap other than none cannot be used with a Lean verification mode, which checks validity only, by certificates, finds no bugs, has no step before checking them to stop at, and runs no symbolic evaluation -/
#guard_msgs in
#eval verifyProgramOf { Core.VerifyOptions.quiet with
  vcgen := .leanStep, checkMode := .bugFinding, checkLevel := .full, checkOnly := true,
  pathCap := some 1 }

/-! A path cap of `none` and the default check mode, check level and `checkOnly` pass these
checks: only the VC directory is refused here. -/

/-- info: --vcgen lean-comp: options.vcDirectory cannot be used with a Lean verification mode, which runs no pipeline phase and no solver and states its certificates over the factory of the program -/
#guard_msgs in
#eval verifyProgramOf
  { Core.VerifyOptions.quiet with vcgen := .leanComp, pathCap := none, vcDirectory := some "vcs" }

/-! Entry facts are refused as well; a pipeline context is not, since it only times the run. -/

/-- info: --vcgen lean-step: entryFacts cannot be used with a Lean verification mode, which runs no pipeline phase and no solver and states its certificates over the factory of the program -/
#guard_msgs in
#eval show IO Unit from do
  let opts := { Core.VerifyOptions.quiet with vcgen := .leanStep }
  let pctx ← Strata.Pipeline.PipelineContext.create
  match ← (Strata.Core.verifyProgram { decls := [] } opts (entryFacts := factSet![.noCalls])
      (entryFactsHold := fun f hf => by cases f <;> first | rfl | exact absurd hf (by decide))
      (pipelineCtx := some pctx)).toBaseIO with
  | Except.ok _ => IO.println "accepted"
  | Except.error e => IO.println e

end
