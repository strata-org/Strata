/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Cli.Framework
public import Strata.Languages.Core.Verifier
import Std.Sync.Mutex

/-! # Verify-options flag parsing

Common CLI flag definitions and parsers for `Core.VerifyOptions`.

The Laurel counterpart lives in `StrataLaurel.Implementation.CliOptions`, which
builds on `parseVerifyOptions` from here. Keeping it there leaves this module
free of any dependency on the Laurel layer. -/

public section

open Strata
open Core (VerifyOptions VerboseMode VerificationMode CheckLevel)

def parseCheckMode (pflags : ParsedFlags)
    (default : VerificationMode := .deductive) : IO VerificationMode :=
  match pflags.getString "check-mode" with
  | .none => pure default
  | .some s => match VerificationMode.ofString? s with
    | .some m => pure m
    | .none => exitFailure s!"Invalid check mode: '{s}'. Must be {VerificationMode.options}."

def parseCheckLevel (pflags : ParsedFlags)
    (default : CheckLevel := .minimal) : IO CheckLevel :=
  match pflags.getString "check-level" with
  | .none => pure default
  | .some s => match CheckLevel.ofString? s with
    | .some l => pure l
    | .none => exitFailure s!"Invalid check level: '{s}'. Must be {CheckLevel.options}."

/-- Common CLI flags for VerifyOptions fields.
    Commands can append these to their own flags list.
    Note: `parseOnly`, `typeCheckOnly`, and `checkOnly` are omitted here
    because they are specific to the `verify` command. -/
def verifyOptionsFlags : List Flag := [
  { name := "check-mode",
    help := s!"Check mode: {VerificationMode.options}. Default: 'deductive'.",
    takesArg := .arg "mode" },
  { name := "check-level",
    help := s!"Check level: {CheckLevel.options}. Default: 'minimal'.",
    takesArg := .arg "level" },
  { name := "verbose", help := "Enable verbose output." },
  { name := "quiet", help := "Suppress warnings on stderr." },
  { name := "profile", help := "Print elapsed time for each pipeline step." },
  { name := "sarif", help := "Write results as SARIF to <file>.sarif. Counterexamples are lifted to the source program, and their SARIF properties written, only with --cel-mode advisory or gating." },
  { name := "solver",
    help := s!"SMT solver executable (default: {Core.defaultSolver}). A cvc5 given by path "
      ++ "(a path ending in cvc5) gets the flags and time limit of cvc5 given by name. Any other "
      ++ "solver given by path gets no time limit (--solver-timeout does not apply) and no "
      ++ "solver-specific flags. A z3 given by path does not run under "
      ++ "--incremental, which starts it without the flag that makes it read its input, so "
      ++ "--incremental needs z3 given by name.",
    takesArg := .arg "name" },
  { name := "solver-timeout",
    help := "Solver timeout in seconds (default: 10).",
    takesArg := .arg "seconds" },
  { name := "vc-directory",
    help := "Store VCs in SMT-Lib format in <dir>. Without --no-solve, only the obligations \
      sent to the solver are written, numbered in that order, so a goal settled before the \
      solver (by evaluation, or by a phase such as contextual rewriting) gets no file; with \
      --no-solve every obligation gets a file, and a settled one has no check-sat. A \
      --phases order without contextualRewrite gives a goal that phase would prove a full \
      query. Runs may share <dir>: each verdict is the answer to its own run's query, and a \
      file both runs name holds the last writer's. A model-search query is written as \
      <label>_<n>.model-search.smt2, numbered with the other files. \
      Hidden .strata-<hex>.smt2 files left by an interrupted run are safe to delete.",
    takesArg := .arg "dir" },
  { name := "no-solve",
    help := "Generate SMT-Lib files but do not invoke the solver." },
  { name := "lean-directory",
    help := "Store in <dir>, as Lean theorems with an open proof, the validity checks the \
             solver leaves undecided (unknown or timeout). Results are unchanged. What became \
             of each check is appended to <dir>/export.log, or printed on stderr when it \
             cannot be. docs/LeanExport.md says which checks are never exported.",
    takesArg := .arg "dir" },
  { name := "lean-scope",
    help := s!"Which validity checks --lean-directory stores, by the solver's answer: \
              {Core.LeanExport.Scope.options}. Default: 'undecided'. 'all' also works with \
              --no-solve.",
    takesArg := .arg "scope" },
  { name := "stop-on-first-error",
    help := "Exit after the first verification error. In a bug-finding mode an unreachable assertion counts as failed but does not stop the run: it may be one dead path of a check another path reaches." },
  { name := "strict-coverage",
    help := "Fail the run when the verification back end returns no result for a check on a reachable path. Without it, such a check reads not checked and the run exits with code 3. Covers the assertions and covers the program writes and a front end's copies of them, not yet the checks the Core pipeline generates (loop invariants, call-site preconditions) or copies by inlining, nor a check written twice with the same label and metadata, which one result answers." },
  { name := "use-array-theory",
    help := "Use SMT-LIB Array theory instead of axiomatized maps." },
  { name := "migrate-decl-order",
    help := "Before type checking, migrate a program written when calls to later procedures \
      were accepted: the procedures of each run of consecutive procedures that covers the calls \
      to later procedures move to its last member's position, past the declarations between \
      them, callees first; procedures that call each other become one procedure block (rec \
      procedure), the others stay outside any block. A warning names each procedure moved past an axiom or distinct declaration, whose \
      obligations now assume them, so its verdicts may change (for example to proved)." },
  { name := "split-func-blocks",
    help := "Before type checking, split each rec function block into the strongly connected \
      components of the references between its members, callees first: a function that refers \
      to no member of its block, itself included, becomes a plain function. Valid obligations \
      stay valid, and the well-formedness checks of a split function can use the definitions of \
      the functions before it." },
  { name := "cvc5-full-saturate-quant",
    help := "With cvc5, fall back to enumerative quantifier instantiation (--full-saturate-quant) on every query. A satisfiability check (--check-level full) of a satisfiable property may then run until the time limit; --cvc5-retry-full-saturate-quant applies the fallback to the validity check only." },
  { name := "cvc5-retry-full-saturate-quant",
    help := "With cvc5, retry a query cvc5 reports unknown (incomplete) with --full-saturate-quant, keeping only a proof. Ignored under --incremental, which has no retry." },
  { name := "cvc5-retry-timeout",
    help := "Time limit in seconds of the cvc5 retry (0: the query's own limit, or 10 when the query has none). It bounds only the retry; the probe that first asks cvc5 why it answered unknown reruns the query under the query's own limit.",
    takesArg := .arg "seconds" },
  { name := "remove-irrelevant-axioms",
    help := "Prune irrelevant axioms: 'off', 'aggressive', 'precise', \
      or 'directed'.",
    takesArg := .arg "mode" },
  { name := "remove-irrelevant-datatypes",
    help := "Leave out of each SMT query the datatype declarations that \
      it does not mention." },
  { name := "overflow-checks",
    help := "Comma-separated overflow checks to enable (signed,unsigned,float64,all,none).",
    takesArg := .arg "checks" },
  { name := "contract-wf",
    help := "How a procedure contract's well-formedness (the preconditions of the partial \
      functions its clauses call) is checked: 'lemmas' (default: one lemma per check, under \
      the clauses before it) or 'procedure' (one procedure per contract that assumes the \
      clauses in order and asserts each check before its clause, so each clause is written \
      once). The checks and their names are the same, and so are their verdicts, except that \
      under counterexample lifting a failing check of the contract's procedure is not \
      confirmed ('gating' reports it unknown). 'procedure' applies to \
      deductive checking below the full check level; other check modes and the full level use \
      'lemmas', since there a contract whose clauses contradict each other would get other \
      verdicts.",
    takesArg := .arg "lemmas|procedure" },
  { name := "incremental",
    help := "Check the assertions of a Core program that share assumptions in long-lived solvers that keep the shared context. Other front ends (such as Laurel) keep one live solver per obligation. Ignored when SMT files are kept, which the per-obligation path writes." },
  { name := "no-fresh-retry",
    help := "With --incremental, ask no goal once more on a fresh solver. By default a goal "
      ++ "that a solver session answers unknown is asked again: one more full per-obligation "
      ++ "discharge of the goal, each of its solver checks under the same --solver-timeout. A "
      ++ "goal the session timed out on is asked again only under --fresh-retry-timeout, which "
      ++ "cannot be given together with this flag." },
  { name := "fresh-retry-timeout",
    help := "With --incremental, also ask a goal that a solver session timed out on once more "
      ++ "on a fresh solver, within the goal's --solver-timeout: every goal a session walks gets "
      ++ "(100-PCT)% of it there and that retry PCT% (PCT from 1 to 99; whole seconds that add "
      ++ "up to --solver-timeout, each at least 1 s, so a limit of 1 s or none is not split and "
      ++ "its timed out goals are not asked again). A goal sent alone to a solver of its own and "
      ++ "the retry of a goal answered unknown keep the whole --solver-timeout. Off by default: "
      ++ "a timed out goal is not asked again. Refused with --no-fresh-retry.",
    takesArg := .arg "PCT" },
  { name := "path-cap",
    help := "Maximum continuing paths between statements of the legacy symbolic evaluator. "
      ++ "'none' (default) disables; N merges paths when count exceeds N. A cap needs "
      ++ "--vcgen symbolic: under the default --vcgen wp, which runs no symbolic evaluation, it "
      ++ "has no effect and a warning says so; it is refused under --vcgen symexec, where "
      ++ "--vcgen symexec:merge-above:N sets when to merge, and for a --phases list without "
      ++ "symbolicEval.",
    takesArg := .arg "N|none" },
  { name := "vcgen",
    help := "Verification-condition generation: 'wp' (default: the WP phase, the SSA phase "
      ++ "and a rewrite loop of beta reduction, guard forwarding, the inlining of single-use "
      ++ "definitions, dead-definition elimination, guard propagation and the constructor "
      ++ "fold), 'symbolic' (the legacy symbolic evaluator), 'usp' or 'uwp' (experimental: "
      ++ "passification of each procedure's control-flow graph, then strongest postconditions "
      ++ "or weakest preconditions; these accept CFG bodies, and are not yet proved sound), "
      ++ "'symexec[:MODE]' (symbolic execution by the path explorer, in place of the legacy "
      ++ "evaluator), or 'lean-comp' or 'lean-step' (no VC generation phase: one kernel-checked "
      ++ "Lean certificate per goal and entry procedure, over the compositional or the machine "
      ++ "semantics; run through `lake env`). MODE says when to merge the two branches of an if where they meet: "
      ++ "'merged' (the default: merge at every join where the two paths can be merged; "
      ++ "elsewhere they stay separate), 'per-path' (no merging, up to "
      ++ "10,000 paths), or 'merge-above:N' (merge whenever more than N paths would exist; a "
      ++ "join whose branches cannot be merged keeps them apart, so N is not a hard bound). "
      ++ "In every mode, if a procedure cannot be fully explored (for example more than 10,000 "
      ++ "paths, a path that stopped, or a loop in a CFG body), the run stops with an error "
      ++ "naming the procedure and the reason, and no results are reported. Given more than "
      ++ "once, the last --vcgen counts.",
    takesArg := .arg "symbolic|wp|usp|uwp|symexec[:per-path|merged|merge-above:N]|lean-comp|lean-step" },
  { name := "cel-mode",
    help := s!"Counterexample-lifting verdict mode: {Core.CELMode.options}. "
      ++ "Default: 'off'. 'advisory' lifts only in a run that writes SARIF (--sarif, "
      ++ "--output-format sarif), whose counterexample properties report the lift. "
      ++ "'gating' cannot be used with a --phases list that names passiveVC: use --vcgen usp or "
      ++ "uwp without --phases. 'gating' reports a Python "
      ++ "program's deductive failures as unknown: the Python front end over-approximates and "
      ++ "rejects every model, so they stay unknown in every mode. 'gating' also reports as "
      ++ "unknown every deductive failure of a Laurel program that has a deterministic hole "
      ++ "(<?>), a labelled block in an expression that a jump may leave without a value, or a "
      ++ "field store in a loop condition, which the translation to Core does not keep as it "
      ++ "is. In both cases a definite "
      ++ "failure that --check-mode bugFinding or bugFindingAssumingCompleteSpec finds comes "
      ++ "from the satisfiability check, which is not lifted, so it stays a failure. "
      ++ "Under --vcgen symbolic and symexec, as under wp, the "
      ++ "counterexample of a false lemma or of a failing termination check is replayed on the "
      ++ "lemma's obligation, so 'gating' reports such a failure as a failure. Under 'gating', a "
      ++ "failure is reported as unknown when its replay reads a map whose counterexample value "
      ++ "does not read back as a map literal, and when its condition has a quantifier. A map "
      ++ "input or local the counterexample leaves out gets a constant map as its default. It "
      ++ "is also reported as unknown when an earlier "
      ++ "int.div, int.mod or datatype selector is applied to an input the counterexample "
      ++ "leaves out; when the replay reads a declared constant or a function without a body; "
      ++ "when it needs a value the counterexample leaves out whose type is a declared type "
      ++ "(with or without parameters) or a function type; when it needs real "
      ++ "arithmetic; and, under --vcgen symbolic, when the failure follows a choice in a "
      ++ "branch the counterexample does not take. Under 'gating', a failure whose solver query "
      ++ "contains an axiom or distinct fact (those declared before its procedure or lemma) is "
      ++ "reported unknown unless the counterexample satisfies every such fact; the facts of a "
      ++ "front end's prelude count like the user's, and a fact declared later does not count. "
      ++ "Under 'gating', a failure is reported unknown when a recursive function declared "
      ++ "before its procedure or lemma has a precondition or is not proved terminating by the "
      ++ "run, whether or not its solver query includes that function; a recursive function "
      ++ "declared later does not count, and a termination check of a function counts those "
      ++ "declared before that function's block. A cover reported unreachable is still a "
      ++ "failure. A "
      ++ "termination lemma removed by --procedures, or not run under --stop-on-first-error, "
      ++ "counts as not proved. "
      ++ "The model printed for a failure, and in its SARIF message, is the solver's model of "
      ++ "the verification condition, not the run the replay confirmed; for a check in a loop "
      ++ "it can be a state no run reaches. One model gives one path, so whether 'gating' "
      ++ "confirms a failure depends on which failing path the solver's model takes. 'gating' "
      ++ "lifts reached covers as it lifts failures: a reached cover whose lift does not "
      ++ "confirm it is reported unknown, for the reasons above. 'gating' replays each failing "
      ++ "result's and each reached cover's counterexample, which adds that replay's time to "
      ++ "the run: each lift redoes per-procedure work, so the lift time grows with the number "
      ++ "of failures and reached covers times the procedure's size (600 failing assertions in "
      ++ "one procedure: 237 s under --vcgen wp with 'gating', 19 s with 'off'). Under 'gating', "
      ++ "a counterexample is confirmed only by that replay, never by a solver's sat alone: "
      ++ "a failure or reached cover whose replay cannot show that the model satisfies the "
      ++ "axioms and distinct facts declared before its check is reported unknown.",
    takesArg := .arg "off|advisory|gating" },
  { name := "lean-jobs",
    help := "With --vcgen lean-comp|lean-step, how many certificates run at once (default: 1).",
    takesArg := .arg "N" },
  { name := "lean-timeout",
    help := "With --vcgen lean-comp|lean-step, the wall-clock limit of one certificate, in "
      ++ "seconds (default: none); 'none' sets no limit. Wall-clock time "
      ++ "depends on the load of the machine and on --lean-jobs, so a tight limit can make a "
      ++ "valid certificate 'unknown'; --lean-max-heartbeats is the deterministic limit.",
    takesArg := .arg "seconds|none" },
  { name := "lean-max-heartbeats",
    help := "With --vcgen lean-comp|lean-step, the heartbeat limit of one certificate, in "
      ++ s!"thousands, as Lean's maxHeartbeats (default: {Core.leanDefaultMaxHeartbeats}).",
    takesArg := .arg "N" },
  { name := "lean-report",
    help := "With --vcgen lean-comp|lean-step, write the JSON certificate report to <file>.",
    takesArg := .arg "file" },
  { name := "lean-closer-report",
    help := "With --vcgen lean-comp|lean-step, list in the JSON certificate report the closer "
      ++ "of each leaf goal of an accepted certificate." },
  { name := "lean-generator",
    help := "With --vcgen lean-comp|lean-step, the VC generator of the certificates: 'wp' "
      ++ "(default), Strata's weakest-precondition tactic; 'vcgen', Lean's built-in vcgen. Both "
      ++ "prove the same statements. 'vcgen' reports an entry with a recursive callee "
      ++ "(lean-comp), or with a loop, CFG cut points or a call read through a contract "
      ++ "(lean-step), as unknown with the reason 'unsupported'.",
    takesArg := .arg "wp|vcgen" },
  { name := "model-search",
    help := "Ask a check again when the solver answers unknown or runs out of time: "
      ++ "'off' (default) or 'after-unknown'. The second query encodes the check with "
      ++ "sequences as a length and an element map, with every axiom, the array theory and the "
      ++ "solver's model finding on (z3's smt.mbqi, cvc5's --mbqi). It looks for models only: "
      ++ "its counterexample, or a cover's witness, read back as sequences, is reported when its "
      ++ "values make the check's assumptions true and its goal false; any other answer leaves "
      ++ "the first one. With a solver other than z3, a check is not asked again when it, or a "
      ++ "function or axiom of the program, quantifies over a type holding sequences or maps; "
      ++ "when a function or axiom of the program applies append, take or drop (safe or not); "
      ++ "or when the check applies one of them to arguments that read a bound variable. A "
      ++ "quantifier whose type is not given counts as one over sequences and maps.",
    takesArg := .arg "off|after-unknown" },
  { name := "model-search-timeout",
    help := "Time limit in seconds of each query of --model-search (default: the "
      ++ "--solver-timeout).",
    takesArg := .arg "seconds" },
  { name := "lift-work-budget",
    help := "The total work B, in steps of the evaluator and the interpreter, of the lift of one "
      ++ s!"counterexample (default: {Core.defaultLiftWorkBudget}). Each lift counts k, the "
      ++ "linked phases whose back-links replay for its target, and gives each of its k + 1 "
      ++ "stages B / (k + 1) steps: one per such phase, and one for the lift's own stage (the "
      ++ "check of the counterexample against its verification condition, the replay and the "
      ++ "checks after it). The runs of a stage share its steps in sequence. A check or replay "
      ++ "that needs more than it has left gives no verdict, so its result is unknown. When "
      ++ "0 < B < k + 1, every stage gets 1 step, so every lift that needs more ends unknown. "
      ++ "Under --cel-mode gating, a failure whose replay needs more than a stage's share is "
      ++ "reported unknown with the budget as the reason; a larger budget may confirm it.",
    takesArg := .arg "steps" },
  { name := "parallel",
    help := "Number of parallel solver workers (default: 1, sequential).",
    takesArg := .arg "N" },
  { name := "min-sessions",
    help := "With --incremental, cut the program into at least N sessions, each checked from a fresh solver (default: the --parallel count), or with 'nodes' make every node holding goals a session of its own. Runs with the same value give the same results whatever --parallel is, except that a goal retried after its solver failed starts again from an empty solver, so under lazy pruning it may then see fewer extra axioms.",
    takesArg := .arg "N|nodes" },
  { name := "incremental-pruning",
    help := "With --incremental and --remove-irrelevant-axioms, 'lazy' (default) lets a solver keep the axioms earlier goals needed, never another path's assumptions, so a goal may be checked with program axioms its own pruned query leaves out: it may then be proved, or a cover found unreachable, where without --incremental pruning left out an axiom it needs and it is refuted or unknown; 'exact' resets the solver when a goal drops an axiom it holds, so every goal sees exactly its own, at the cost of starting a solver again whenever that happens. Laurel programs always use 'exact'.",
    takesArg := .arg "lazy|exact" },
  { name := "set-option",
    help := "Set an SMT solver option verbatim as NAME=VALUE (repeatable), applied after the built-in prelude so it overrides it. Option names are solver-specific (e.g. for z3, `--set-option smt.mbqi=true`). For local experimentation on the local solver invocation.",
    takesArg := .repeat "NAME=VALUE" },
  { name := "keep-all-files",
    help := "Store intermediate programs in <dir>.",
    takesArg := .arg "dir" }
]

/-- Derive the base filename used *inside* the `--keep-all-files` directory
    from the command's input path, so emitted files read as
    `<dir>/<baseName>.<n>.<phase>.core.st`.
            ^^^^^^^^ this function returns this part.

    This follows Strata's `<name>.<dialect>.st[.ion]` convention structurally:
    only when the terminal component (or the last component before a trailing
    `ion`) is exactly `st` do we treat the name as `.st`-family and drop both
    the `st` sentinel and the dialect/kind token immediately before it (e.g.
    `core`, `python`, `laurel`), keeping at least the first component.
    Examples: `Foo.core.st → Foo`, `Foo.python.st.ion → Foo`, `Foo.st → Foo`,
    `a.b.core.st → a.b`.

    Anchoring on the *terminal* `st` (rather than the first `st` found from the
    end) avoids mis-stripping names where `st` appears mid-name, e.g.
    `Foo.st.txt → Foo` via the fallback rather than dropping `.txt` as a dialect
    token. When the name is not `.st`-family (e.g. `Foo.py.ion`, `Foo.st.txt`),
    fall back to the first dotted component; when there is no input file (e.g.
    stdin) — or the derived base would be empty, as for dot-prefixed inputs like
    `.st` / `.st.ion` / `..st` — to `"program"`. -/
def keepAllFilesBaseName : Option String → String
  | none => "program"
  | some file =>
    let name := System.FilePath.fileName file |>.getD file
    let comps := name.splitOn "."
    -- Ignore a trailing `ion` wrapper so `<name>.<dialect>.st.ion` is handled
    -- like `<name>.<dialect>.st`.
    let comps := if comps.getLast? == some "ion" then comps.dropLast else comps
    if comps.getLast? == some "st" && comps.length ≥ 2 then
      -- `.st`-family: drop `st` and the preceding dialect token; keep ≥ 1.
      let base := ".".intercalate (comps.take (max 1 (comps.length - 2)))
      if base.isEmpty then "program" else base
    else
      comps.headD name

/-- The flags a run of a Lean mode (`--vcgen lean-comp|lean-step`) refuses, each with the
    reason its message states. A Lean mode certifies the type-checked program in Lean: it runs no
    pipeline phase, no symbolic evaluation and no solver, writes no SMT file, finds no bugs and
    checks no satisfiability, so every flag that configures one of these is refused. A flag is
    refused when its option differs from the default, since the options record the value and not
    whether the flag was given (so `--solver` naming the default solver is accepted). -/
def vcgenLeanFlagIssues (opts : Core.VerifyOptions)
    (phases : Option (List Core.PipelinePhase) := none) : List String :=
  let d := Core.VerifyOptions.default
  let mode := s!"--vcgen {opts.vcgen.flagName}"
  let noEffect (flag : String) (why : String) : String :=
    s!"{flag} has no effect with {mode}: {why}."
  (if opts.pathCap.isSome then
    [noEffect "--path-cap" "it bounds the paths of symbolic evaluation, which this mode does \
      not run"] else [])
  ++ (if opts.incremental then
    [noEffect "--incremental" "it selects the solver sessions, and this mode runs no solver"]
    else [])
  ++ (if phases.isSome then
    [noEffect "A pipeline (--phases, --pipeline)" "this mode runs no pipeline phase; it \
      certifies the type-checked program in Lean"] else [])
  ++ (match opts.checkMode with
    | .deductive => []
    | _ => [s!"--check-mode other than deductive is not supported with {mode}: this mode reports \
      a goal valid when its certificates prove it and unknown otherwise, and finds no bugs."])
  ++ (match opts.checkLevel with
    | .minimal => []
    | _ => [s!"--check-level other than minimal is not supported with {mode}: this mode checks \
      validity only, by certificates, and no satisfiability."])
  ++ (if opts.checkOnly then
    [s!"--check is not supported with {mode}: this mode has no step before solving to stop at; \
      it decides each goal by checking its certificates. Omit --check, or use --type-check \
      to stop after type checking."] else [])
  ++ (if opts.contractWF != d.contractWF then
    [s!"--contract-wf procedure is not supported with {mode}: this mode reports the \
      well-formedness checks of a contract as lemmas, which it does not prove, and checks no \
      procedure that precondition elimination generates. Omit --contract-wf."] else [])
  ++ (if opts.stopOnFirstError then
    [noEffect "--stop-on-first-error" "this mode certifies every goal and does not stop at the \
      first goal that is not certified"] else [])
  ++ (if opts.leanExport.isSome then
    [noEffect "--lean-directory (and --lean-scope)" "it writes as Lean theorems the validity \
      checks a solver leaves undecided, and this mode runs no solver; --lean-report writes the \
      report of the certificates"] else [])
  ++ (if opts.vcDirectory.isSome then
    [noEffect "--vc-directory" "it stores the SMT-Lib files of the goals, and this mode writes \
      none"] else [])
  ++ (if opts.parallelWorkers != d.parallelWorkers then
    [noEffect "--parallel" "it sets the number of solver workers, and this mode runs no solver; \
      --lean-jobs sets how many certificates run at once"] else [])
  ++ (if opts.solver != Core.defaultSolver then
    [noEffect "--solver" "it selects the SMT solver, and this mode runs no solver"] else [])
  ++ (if opts.keepAllFilesPrefix.isSome then
    [noEffect "--keep-all-files" "it stores the program after each pipeline phase, and this \
      mode runs no pipeline phase"] else [])
  ++ (if !opts.solverOptions.isEmpty then
    [noEffect "--set-option" "it sets options of the SMT solver, and this mode runs no solver"]
    else [])
  ++ (if opts.solverTimeout != d.solverTimeout then
    [noEffect "--solver-timeout" "it limits each solver call, and this mode runs no solver; \
      --lean-timeout and --lean-max-heartbeats limit each certificate"] else [])
  ++ (if opts.minSessions.isSome || opts.splitByNode then
    [noEffect "--min-sessions" "it splits the goals among solver sessions, and this mode runs \
      no solver"] else [])
  ++ (if opts.useArrayTheory then
    [noEffect "--use-array-theory" "it selects the SMT encoding of maps, and this mode writes no \
      SMT"] else [])
  ++ (if opts.removeIrrelevantAxioms != d.removeIrrelevantAxioms then
    [noEffect "--remove-irrelevant-axioms" "it prunes the axioms sent to the solver, and this \
      mode runs no solver"] else [])
  ++ (if opts.removeIrrelevantDatatypes then
    [noEffect "--remove-irrelevant-datatypes" "it prunes the datatypes sent to the solver, and \
      this mode runs no solver"] else [])
  ++ (if opts.cvc5FullSaturateQuant then
    [noEffect "--cvc5-full-saturate-quant" "it configures cvc5, and this mode runs no solver"]
    else [])
  ++ (if opts.cvc5RetryFullSaturateQuant then
    [noEffect "--cvc5-retry-full-saturate-quant" "it configures cvc5's retries, and this mode \
      runs no solver"] else [])
  ++ (if opts.cvc5RetryTimeout != d.cvc5RetryTimeout then
    [noEffect "--cvc5-retry-timeout" "it limits cvc5's retries, and this mode runs no solver"]
    else [])
  ++ (if opts.skipSolver then
    [noEffect "--no-solve" "it writes the SMT-Lib files of the goals without solving them, and \
      this mode writes none"] else [])

/-- The `--lean-*` flags a run of a mode other than a Lean mode refuses, each with the reason:
    they configure the Lean certificates (how many run at once, the wall-clock and heartbeat
    limits of one, the JSON report of them and of their closers, and their VC generator), and only
    a Lean mode
    checks certificates. A flag is refused when its option differs from the default, since the
    options do not record whether the flag was given. -/
def vcgenNonLeanFlagIssues (opts : Core.VerifyOptions) : List String :=
  let d := Core.VerifyOptions.default
  let noEffect (flag : String) (what : String) (given : Bool) : List String :=
    if given then [s!"{flag} has no effect with --vcgen {opts.vcgen.flagName}: it {what}, and \
      only --vcgen lean-comp|lean-step checks certificates."] else []
  noEffect "--lean-jobs" "sets how many Lean certificates run at once"
      (opts.leanJobs != d.leanJobs)
  ++ noEffect "--lean-timeout" "sets the wall-clock limit of one Lean certificate"
      (opts.leanTimeout != d.leanTimeout)
  ++ noEffect "--lean-max-heartbeats" "sets the heartbeat limit of one Lean certificate"
      (opts.leanMaxHeartbeats != d.leanMaxHeartbeats)
  ++ noEffect "--lean-report" "writes the report of the Lean certificates" opts.leanReport.isSome
  ++ noEffect "--lean-closer-report" "lists the closers in the report of the Lean certificates"
      opts.leanCloserReport
  ++ noEffect "--lean-generator" "selects the VC generator of the Lean certificates"
      (opts.leanGenerator != d.leanGenerator)

/-- The options that only one VC generation phase reads, set for a pipeline that does not run
    it, each with the reason it is refused: a path cap (`--path-cap N`) bounds the paths the
    legacy symbolic evaluator keeps, so it is refused under symbolic execution, whose merging
    `--vcgen symexec:merge-above:N` sets, and for a pipeline with neither phase (such as the
    default order of `--vcgen wp`, whose WP and SSA phases keep no paths); `--vcgen symexec`
    selects how the symbolic execution phase merges, so an explicit pipeline without one never
    reads it; `--cel-mode gating` is refused for a phase list whose passive VC phase has no
    counterexample back-link, which a pipeline built in code may have
    (`Core.VerifyOptions.celGatingIssue?`).
    Under a Lean mode the issues are `vcgenLeanFlagIssues`; under another mode they
    also include the `--lean-*` flags (`vcgenNonLeanFlagIssues`).
    `--path-cap none` sets no cap, so it is accepted. `phases` is the pipeline the run executes,
    `none` for the default order of `opts`, which runs symbolic evaluation exactly when
    `opts.vcgen` is `.symbolic`, and symbolic execution exactly when `opts.vcgen` is
    `.symexec _`. A path cap on the default order of `--vcgen wp` is not refused: it has no
    effect there, and `vcgenFlagWarnings` reports it. -/
def vcgenFlagIssues (opts : Core.VerifyOptions)
    (phases : Option (List Core.PipelinePhase) := none) : List String :=
  if opts.vcgen.isLean then vcgenLeanFlagIssues opts phases else
  let runs (name : String) (default : Bool) : Bool := match phases with
    | none => default
    | some ps => ps.any (·.phase.name == name)
  let symExecSet := opts.vcgen matches .symexec _
  let runsSymbolicEval := runs Core.symbolicEvalPipelinePhase.phase.name (opts.vcgen == .symbolic)
  let runsSymExec := runs Core.symExecPipelinePhase.phase.name symExecSet
  (if opts.pathCap.isSome && runsSymExec then
    [match phases with
     | none => "--path-cap bounds the legacy symbolic evaluator's paths; under --vcgen symexec, \
         use --vcgen symexec:merge-above:N (merge whenever more than N paths would exist)."
     | some _ => s!"--path-cap bounds the legacy symbolic evaluator's paths; in --phases, name \
         symbolic execution {Core.symExecPipelinePhase.phase.name}:merge-above:N instead \
         (merge whenever more than N paths would exist)."]
  else if opts.pathCap.isSome && !runsSymbolicEval && !(phases.isNone && opts.vcgen == .wp) then
    [match phases with
     | none =>
       let generator := match opts.vcgen with
         | .usp => "--vcgen usp runs"
         | .uwp => "--vcgen uwp runs"
         | _ => "--vcgen wp runs"
       s!"--path-cap applies only to a pipeline that runs symbolic evaluation: it bounds \
         the paths symbolic evaluation keeps, and {generator} none. Add --vcgen symbolic to run \
         symbolic evaluation."
     | some _ => s!"--path-cap applies only to a pipeline that runs symbolic evaluation: it \
         bounds the paths symbolic evaluation keeps, and the phases of this run keep none. Add \
         {Core.symbolicEvalPipelinePhase.phase.name} to --phases, or give --vcgen symbolic in \
         place of --phases. To bound the paths of symbolic execution instead, name it \
         {Core.symExecPipelinePhase.phase.name}:merge-above:N in --phases."]
  else [])
  ++ (opts.celGatingIssue? phases).toList
  ++ (if symExecSet && !runsSymExec then
    ["--vcgen symexec applies only to a pipeline that runs symbolic execution, such as the \
      default order of --vcgen symexec: it selects how symbolic execution merges paths, and the \
      pipeline of this run has no symbolic execution phase."]
  else []) ++ vcgenNonLeanFlagIssues opts

/-- The `--lean-generator` flag's value, if given: `wp` or `vcgen`; `base` when the flag is absent;
    `.error` for a value that names no generator. -/
def parseLeanGeneratorFlag (value : Option String) (base : Core.LeanGenerator) :
    Except String Core.LeanGenerator :=
  match value with
  | none => .ok base
  | some "wp" => .ok .wp
  | some "vcgen" => .ok .vcgen
  | some v => .error s!"Invalid Lean generator: '{v}'. Must be 'wp' or 'vcgen'."

/-- The warnings for options a run accepts but does not read: a path cap (`--path-cap N`) on the
    default order of `--vcgen wp`, which runs no symbolic evaluation, has no effect. `phases` is
    as in `vcgenFlagIssues`. -/
def vcgenFlagWarnings (opts : Core.VerifyOptions)
    (phases : Option (List Core.PipelinePhase) := none) : List String :=
  if opts.pathCap.isSome && phases.isNone && opts.vcgen == .wp then
    ["--path-cap has no effect under --vcgen wp; add --vcgen symbolic to bound symbolic \
      evaluation's paths"]
  else []

/-- Check the options against the pipeline the run executes (`phases`, as in `vcgenFlagIssues`):
    refuse the run, with the reasons, when an option is set that the pipeline cannot read
    (`vcgenFlagIssues`), and warn on standard error about each option it accepts but does not
    read (`vcgenFlagWarnings`). Every command that verifies a Core program checks its options
    through this. -/
def checkVCGenFlags (opts : Core.VerifyOptions)
    (phases : Option (List Core.PipelinePhase) := none) : IO Unit := do
  let issues := vcgenFlagIssues opts phases
  unless issues.isEmpty do
    exitUserError (String.intercalate "\n" issues)
  (vcgenFlagWarnings opts phases).forM fun w => IO.eprintln s!"warning: {w}"

/-- The `--vcgen` flag's value, if given: the generator it names; `base` when the flag is
    absent; `.error` for a value that names no generator, or `symexec:` followed by a value that
    names no merge mode. `symexec` alone means `symexec:merged`. -/
def parseVCGenFlag (value : Option String) (base : Core.VCGenMode) :
    Except String Core.VCGenMode :=
  match value with
  | none => .ok base
  | some "symbolic" => .ok .symbolic
  | some "wp" => .ok .wp
  | some "usp" => .ok .usp
  | some "uwp" => .ok .uwp
  | some "lean-comp" => .ok .leanComp
  | some "lean-step" => .ok .leanStep
  | some "symexec" => .ok (.symexec .default)
  | some v =>
    match v.dropPrefix? "symexec:" with
    | some m => match Core.MergeMode.ofString? m.toString with
      | some mode => .ok (.symexec mode)
      | none => .error s!"Invalid vcgen: '{v}'. The merge mode after 'symexec:' must be \
        'per-path', 'merged' or 'merge-above:N' (N ≥ 1)."
    | none => .error s!"Invalid vcgen: '{v}'. Must be 'symbolic', 'wp', 'usp', 'uwp', \
      'symexec[:per-path|merged|merge-above:N]', 'lean-comp' or 'lean-step'."

/-- The value of `--heap-api` (`on`/`off`), `base` when the flag is absent: the one
    parser for every command that takes the flag. -/
def parseHeapApiFlag (pflags : ParsedFlags) (base : Bool) : IO Bool :=
  match pflags.getString "heap-api" with
  | none => pure base
  | some "on" => pure true
  | some "off" => pure false
  | some mode => exitUserError s!"Invalid heap API mode '{mode}'. Expected 'on' or 'off'."

/-- The value of `--cvc5-retry-timeout`: `base` when the flag is absent, else its value in
    seconds, or an error message when that value is not a natural number. -/
def parseCvc5RetryTimeout (value : Option String) (base : Nat) : Except String Nat :=
  match value with
  | none => .ok base
  | some s => match s.toNat? with
    | some n => .ok n
    | none => .error s!"Invalid cvc5 retry timeout: '{s}'"

/-- The value of `--fresh-retry-timeout`: `base` when the flag is absent, else its percentage, or
    an error message when that is not a number from 1 to 99, or when `--no-fresh-retry`
    (`noFreshRetry`), which turns every retry off, is given too. -/
def parseFreshRetryTimeout (value : Option String) (noFreshRetry : Bool) (base : Option Nat) :
    Except String (Option Nat) :=
  match value with
  | none => .ok base
  | some s =>
    if noFreshRetry then
      .error "--fresh-retry-timeout and --no-fresh-retry cannot be given together: \
        --no-fresh-retry turns off every fresh retry, that of a timed out goal included."
    else match s.toNat? with
      | some n => if 1 ≤ n && n ≤ 99 then .ok (some n) else
        .error s!"Invalid fresh retry timeout: '{s}'. Must be a percentage from 1 to 99."
      | none => .error s!"Invalid fresh retry timeout: '{s}'. Must be a percentage from 1 to 99."

/-- Build a VerifyOptions from parsed CLI flags, starting from a base config.
    Fields not present in the flags keep their base values.
    Note: boolean flags can only enable a setting; a `true` in the base
    cannot be turned off from the CLI (there is no `--no-X` syntax).

    `inputFile` is the command's input path (if any); it is used to derive the
    per-run base name inside the `--keep-all-files <dir>` directory. -/
def parseVerifyOptions (pflags : ParsedFlags)
    (base : VerifyOptions := VerifyOptions.default)
    (inputFile : Option String := none) : IO VerifyOptions := do
  let heapApi ← parseHeapApiFlag pflags base.heapApi
  let checkMode ← parseCheckMode pflags base.checkMode
  let checkLevel ← parseCheckLevel pflags base.checkLevel
  let solverTimeout ← match pflags.getString "solver-timeout" with
    | .none => pure base.solverTimeout
    | .some s => match s.toNat? with
      | .some n => pure n
      | .none => exitFailure s!"Invalid solver timeout: '{s}'"
  let cvc5RetryTimeout ← match parseCvc5RetryTimeout (pflags.getString "cvc5-retry-timeout")
      base.cvc5RetryTimeout with
    | .ok n => pure n
    | .error msg => exitFailure msg
  let freshRetryTimeoutPct ← match parseFreshRetryTimeout (pflags.getString "fresh-retry-timeout")
      (pflags.getBool "no-fresh-retry") base.freshRetryTimeoutPct with
    | .ok p => pure p
    | .error msg => exitFailure msg
  let noSolve := pflags.getBool "no-solve"
  let removeIrrelevantAxioms ← match pflags.getString "remove-irrelevant-axioms" with
    | .none => pure base.removeIrrelevantAxioms
    | .some "off" => pure .Off
    | .some "aggressive" => pure .Aggressive
    | .some "precise" => pure .Precise
    | .some "directed" => pure .Directed
    | .some s => exitFailure s!"Invalid remove-irrelevant-axioms mode: '{s}'. \
        Must be 'off', 'aggressive', 'precise', or 'directed'."
  let contractWF ← match pflags.getString "contract-wf" with
    | .none => pure base.contractWF
    | .some s => match Core.ContractWFMode.ofString? s with
      | .some m => pure m
      | .none => exitFailure s!"Invalid contract-wf: '{s}'. Must be 'lemmas' or 'procedure'."
  let overflowChecks := match pflags.getString "overflow-checks" with
    | .none => base.overflowChecks
    | .some s => s.splitOn "," |>.foldl (fun acc c =>
        match c.trimAscii.toString with
        | "signed"   => { acc with signedBV := true }
        | "unsigned" => { acc with unsignedBV := true }
        | "float64"  => { acc with float64 := true }
        | "none"     => { signedBV := false, unsignedBV := false, float64 := false }
        | "all"      => { signedBV := true, unsignedBV := true, float64 := true }
        | _          => acc) { signedBV := false, unsignedBV := false, float64 := false }
  let pathCap ← match pflags.getString "path-cap" with
    | .none => pure base.pathCap
    | .some "none" => pure .none
    | .some s => match s.toNat? with
      | .some n => if n == 0 then exitFailure "--path-cap must be at least 1 or 'none'."
                   else pure (.some n)
      | .none => exitFailure s!"Invalid path-cap: '{s}'. Must be a positive number or 'none'."
  -- A `--vcgen symexec` the pipeline does not read (an explicit pipeline without a symbolic
  -- execution phase) is refused by `vcgenFlagIssues`, against the pipeline the run executes.
  let vcgen ← match parseVCGenFlag (pflags.getString "vcgen") base.vcgen with
    | .ok r => pure r
    | .error msg => exitFailure msg
  let celMode ← match pflags.getString "cel-mode" with
    | .none => pure base.celMode
    | .some s => match Core.CELMode.ofString? s with
      | .some m => pure m
      | .none => exitFailure s!"Invalid cel-mode: '{s}'. Must be {Core.CELMode.options}."
  let positiveNat (flag : String) (dflt : Nat) : IO Nat := match pflags.getString flag with
    | .none => pure dflt
    | .some s => match s.toNat? with
      | .some n => if n == 0 then exitFailure s!"--{flag} must be at least 1." else pure n
      | .none => exitFailure s!"Invalid {flag}: '{s}'. Must be a positive number."
  let leanJobs ← positiveNat "lean-jobs" base.leanJobs
  let leanTimeout ← match pflags.getString "lean-timeout" with
    | .some "none" => pure 0
    | _ => positiveNat "lean-timeout" base.leanTimeout
  let leanMaxHeartbeats ← positiveNat "lean-max-heartbeats" base.leanMaxHeartbeats
  let leanGenerator ← match parseLeanGeneratorFlag (pflags.getString "lean-generator")
      base.leanGenerator with
    | .ok g => pure g
    | .error msg => exitFailure msg
  let modelSearch ← match pflags.getString "model-search" with
    | .none => pure base.modelSearch
    | .some s => match Core.ModelSearchMode.ofString? s with
      | .some m => pure m
      | .none => exitFailure s!"Invalid model-search: '{s}'. Must be 'off' or 'after-unknown'."
  let modelSearchTimeout ← match pflags.getString "model-search-timeout" with
    | .none => pure base.modelSearchTimeout
    | .some s => match s.toNat? with
      | .some n => pure (some n)
      | .none => exitFailure s!"Invalid model-search timeout: '{s}'"
  let liftWorkBudget ← match pflags.getString "lift-work-budget" with
    | .none => pure base.liftWorkBudget
    | .some s => match s.toNat? with
      | .some n => if n == 0 then exitFailure "--lift-work-budget must be at least 1."
                   else pure n
      | .none => exitFailure s!"Invalid lift work budget: '{s}'. Must be a positive number."
  let parallelWorkers ← match pflags.getString "parallel" with
    | .none => pure base.parallelWorkers
    | .some s => match s.toNat? with
      | .some n => if n == 0 then exitFailure "--parallel must be at least 1."
                   else pure n
      | .none => exitFailure s!"Invalid parallel workers: '{s}'. Must be a positive number."
  let (minSessions, splitByNode) ← match pflags.getString "min-sessions" with
    | .none => pure (base.minSessions, base.splitByNode)
    | .some "nodes" => pure (base.minSessions, true)
    | .some s => match s.toNat? with
      | .some n => if n == 0 then exitFailure "--min-sessions must be at least 1."
                   else pure (some n, false)
      | .none => exitFailure s!"Invalid min-sessions: '{s}'. Must be a positive number or 'nodes'."
  let exactPruning ← match pflags.getString "incremental-pruning" with
    | .none => pure base.exactPruning
    | .some "lazy" => pure false
    | .some "exact" => pure true
    | .some s => exitFailure s!"Invalid incremental-pruning: '{s}'. Must be 'lazy' or 'exact'."
  let mut solverOptions := base.solverOptions
  for s in pflags.getRepeated "set-option" do
    match s.splitOn "=" with
    | name :: v :: rest =>
      let value := "=".intercalate (v :: rest)
      if name.isEmpty then
        exitFailure s!"Invalid --set-option '{s}': option name is empty. Expected NAME=VALUE."
      else if value.isEmpty then
        exitFailure s!"Invalid --set-option '{s}': option value is empty. Expected NAME=VALUE."
      else
        solverOptions := solverOptions.push (name, value)
    | _ => exitFailure s!"Invalid --set-option '{s}'. Expected NAME=VALUE (e.g. --set-option smt.mbqi=true)."
  let vcDirectory := (pflags.getString "vc-directory" |>.map (⟨·⟩ : String → System.FilePath)).orElse (fun _ => base.vcDirectory)
  let skipSolver := noSolve || base.skipSolver
  -- Under a Lean mode, `vcgenLeanFlagIssues` refuses `--no-solve` itself.
  if skipSolver && vcDirectory.isNone && !vcgen.isLean then
    exitFailure "--no-solve requires --vc-directory to specify where SMT files are stored."
  -- `--keep-all-files <dir>`: derive the internal prefix `<dir>/<baseName>` so
  -- every intermediate file lands inside the directory. Threaded to the
  -- verifier via `keepAllFilesPrefix` below (single audit point).
  let keepAllFilesPrefix ← match pflags.getString "keep-all-files" with
    | none => pure base.keepAllFilesPrefix
    | some dir =>
      if dir.isEmpty then
        exitFailure "--keep-all-files must be a non-empty directory."
      else
        pure (some s!"{dir}/{keepAllFilesBaseName inputFile}")
  -- `--lean-directory <dir>`: each validity check in scope is also written as a Lean theorem
  -- file. What became of each check is appended to `<dir>/export.log`, one line per check; a
  -- file that cannot be written is reported on stderr as well, and so is a line that cannot be
  -- appended to the log.
  let scope? ← (pflags.getString "lean-scope").mapM fun s =>
    match Core.LeanExport.Scope.ofString? s with
    | some scope => pure scope
    | none => exitFailure s!"Invalid lean-scope: '{s}'. Must be {Core.LeanExport.Scope.options}."
  let leanExport ← match pflags.getString "lean-directory", base.leanExport with
    -- The flags replace an export the preset sets.
    | some dir, _ =>
      if dir.isEmpty then
        exitFailure "--lean-directory must be a non-empty directory."
      -- The workers of a run report concurrently; the lock keeps their lines apart.
      let lock ← Std.Mutex.new ()
      let observe (event : Core.LeanExport.Event) : IO Unit := do
        let outcome := match event.stage, event.file with
          | .kept, some file => s!"kept existing {file}"
          | _, some file => s!"wrote {file}"
          | stage, none => s!"no file ({stage}): {event.diagnostic}"
        -- One line per check, whatever its label and diagnostic contain.
        let line := s!"{event.label}: {outcome}".map fun c =>
          if c == '\n' || c == '\r' then ' ' else c
        let appended ← lock.atomically do
          try
            IO.FS.createDirAll dir
            IO.FS.withFile (System.FilePath.mk dir / "export.log") .append fun h => do
              -- Runs that share the directory append to one log: the file lock keeps their
              -- lines apart, and the flush makes a failed write an error here.
              try h.lock catch _ => pure ()
              h.putStrLn line
              h.flush
            pure true
          catch _ => pure false
        if event.stage == .writeFailure || !appended then
          IO.eprintln
            s!"Lean export: {line}{if appended then "" else " (not appended to export.log)"}"
      pure (some { directory := dir, scope := scope?.getD .undecided, observe })
    | none, some preset => pure (some { preset with scope := scope?.getD preset.scope })
    | none, none =>
      if scope?.isSome then
        exitFailure "--lean-scope requires --lean-directory to specify where Lean files are stored."
      pure none
  let options := { base with
    heapApi,
    leanExport,
    verbose := if pflags.getBool "verbose" then .normal
              else if pflags.getBool "quiet" then .quiet
              else base.verbose,
    solver := pflags.getString "solver" |>.getD base.solver,
    solverTimeout,
    checkMode, checkLevel,
    stopOnFirstError := pflags.getBool "stop-on-first-error" || base.stopOnFirstError,
    useArrayTheory := pflags.getBool "use-array-theory" || base.useArrayTheory,
    migrateDeclOrder := pflags.getBool "migrate-decl-order" || base.migrateDeclOrder,
    splitFuncBlocks := pflags.getBool "split-func-blocks" || base.splitFuncBlocks,
    strictCoverage := pflags.getBool "strict-coverage" || base.strictCoverage,
    cvc5FullSaturateQuant := pflags.getBool "cvc5-full-saturate-quant" || base.cvc5FullSaturateQuant,
    cvc5RetryFullSaturateQuant :=
      pflags.getBool "cvc5-retry-full-saturate-quant" || base.cvc5RetryFullSaturateQuant,
    cvc5RetryTimeout,
    removeIrrelevantAxioms,
    removeIrrelevantDatatypes :=
      pflags.getBool "remove-irrelevant-datatypes"
        || base.removeIrrelevantDatatypes,
    outputSarif := pflags.getBool "sarif" || base.outputSarif,
    profile := pflags.getBool "profile" || base.profile,
    contractWF,
    incremental := if noSolve then false else pflags.getBool "incremental" || base.incremental,
    freshRetry := base.freshRetry && !pflags.getBool "no-fresh-retry",
    freshRetryTimeoutPct,
    solverOptions,
    skipSolver,
    alwaysGenerateSMT := noSolve || base.alwaysGenerateSMT,
    overflowChecks,
    vcDirectory,
    pathCap,
    vcgen,
    celMode,
    modelSearch,
    modelSearchTimeout,
    liftWorkBudget,
    parallelWorkers,
    minSessions,
    splitByNode,
    exactPruning,
    keepAllFilesPrefix,
    leanJobs, leanTimeout, leanMaxHeartbeats,
    leanReport := (pflags.getString "lean-report").map (⟨·⟩ : String → System.FilePath)
      |>.orElse fun _ => base.leanReport,
    leanCloserReport := pflags.getBool "lean-closer-report" || base.leanCloserReport,
    leanGenerator
  }
  pure options

end -- public section
