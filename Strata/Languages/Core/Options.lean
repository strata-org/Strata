/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Strata.Languages.SMT.Lean.ExportConfig

public section
namespace Core

inductive VerboseMode where
  | quiet
  | models
  | normal
  | debug
  deriving Inhabited, Repr, DecidableEq

def VerboseMode.toNat (v : VerboseMode) : Nat :=
  match v with
  | .quiet => 0
  | .models => 1
  | .normal => 2
  | .debug => 3

/-- Verification mode for SARIF error level mapping -/
inductive VerificationMode where
  | deductive  -- Prove correctness (unknown is error)
  | bugFinding -- Find bugs assuming incomplete preconditions (only definite bugs are errors)
  | bugFindingAssumingCompleteSpec -- Find bugs assuming complete preconditions (any counterexample is error)
  /-- Deductive, on the premise that the path condition of every obligation the evaluator
      reduces to the literal `false` is satisfiable. That path condition holds the axioms,
      preconditions, assumptions and branch conditions that lead to the obligation, including
      the postconditions, invariants and function preconditions that call, loop and
      precondition elimination introduce. An assert-like obligation (one that passes when
      unreachable: an `assert`, or a division-by-zero, overflow or out-of-bounds check) is
      reported failing without a solver call when its goal reduces to `false` and none of its
      assumptions is literally `false`. Only such an assumption in the generated obligation marks
      a path as dead, so which dead paths are recognized depends on the VC generator. At the
      `full` check level such a failure is reported reachable on the premise. Passes mean what
      they mean in `deductive`. -/
  | deductiveAssumingSatisfiablePaths
  deriving Repr, DecidableEq

instance : Inhabited VerificationMode where
  default := .deductive

def VerificationMode.ofString? (s : String) : Option VerificationMode :=
  match s with
  | "deductive" => some .deductive
  | "bugFinding" => some .bugFinding
  | "bugFindingAssumingCompleteSpec" => some .bugFindingAssumingCompleteSpec
  | "deductiveAssumingSatisfiablePaths" => some .deductiveAssumingSatisfiablePaths
  | _ => none

def VerificationMode.toString : VerificationMode → String
  | .deductive => "deductive"
  | .bugFinding => "bugFinding"
  | .bugFindingAssumingCompleteSpec => "bugFindingAssumingCompleteSpec"
  | .deductiveAssumingSatisfiablePaths => "deductiveAssumingSatisfiablePaths"

/-- The modes that ask for validity and report what `deductive` reports. -/
def VerificationMode.isDeductive : VerificationMode → Bool
  | .deductive | .deductiveAssumingSatisfiablePaths => true
  | .bugFinding | .bugFindingAssumingCompleteSpec => false

instance : ToString VerificationMode := ⟨VerificationMode.toString⟩

def VerificationMode.options : String :=
  "'deductive' (prove correctness), " ++
  "'bugFinding' (find bugs), " ++
  "'bugFindingAssumingCompleteSpec' (find bugs assuming complete preconditions), or " ++
  "'deductiveAssumingSatisfiablePaths' " ++
  "(prove correctness, assuming every path to an assertion can be taken)"

def VerboseMode.ofBool (b : Bool) : VerboseMode :=
  match b with
  | false => .quiet
  | true => .normal

instance : Coe VerboseMode Nat where
  coe := VerboseMode.toNat

instance : LT VerboseMode where
  lt a b := a.toNat < b.toNat

instance : DecidableRel (fun a b : VerboseMode => a < b) :=
  fun a b => decidable_of_iff (a.toNat < b.toNat) Iff.rfl

instance : LE VerboseMode where
  le a b := a.toNat ≤ b.toNat

instance : DecidableRel (fun a b : VerboseMode => a ≤ b) :=
  fun a b => decidable_of_iff (a.toNat ≤ b.toNat) Iff.rfl

/-- Default SMT solver to use -/
def defaultSolver : String := "cvc5"

/-- The file name of the solver executable `solver`, given by itself or under a path
(`/opt/x/z3` is `z3`), by which the solver-specific flags and options are chosen. -/
def solverFileName (solver : String) : String :=
  (System.FilePath.mk solver).fileName.getD solver

#guard solverFileName "/opt/x/z3" == "z3"
#guard solverFileName "cvc5" == "cvc5"

/-- Whether the solver executable `solver` is cvc5: its file name (`solverFileName`) is `cvc5`.
The cvc5-specific flags and options go to such a solver. -/
def isCvc5 (solver : String) : Bool :=
  solverFileName solver == "cvc5"

#guard isCvc5 "cvc5"
#guard isCvc5 "/opt/x/cvc5"
#guard !isCvc5 "z3"

/--
Control how aggressively irrelevant axioms are pruned from proof obligations.

Axiom removal is **sound for assert obligations**: removing axioms can only
weaken the proof context, so a valid goal remains valid and an invalid goal
cannot become falsely provable. However, valid goals may become **unprovable**:
a counterexample may violate a dropped axiom, and if the dropped axioms are
contradictory the goal is in fact valid. So when axioms were dropped for a
goal and the solver answers `sat`, the `sat` reports as `unknown` with its model
attached. In `Aggressive` and `Precise` modes the goal is first asked again with
every axiom, and reports that answer when it decides the goal; `Directed` mode
asks no second query. A goal that really fails but that the solver cannot
decide with every axiom also reports as `unknown`.

Axiom removal is **unsound for cover obligations**: removing axioms weakens
path conditions, potentially making unreachable paths appear satisfiable
and producing spurious "covered" results. Cover obligations always skip
axiom pruning regardless of this setting.

Future improvement: trigger-based pruning could make relevance analysis
more precise by using quantifier triggers to determine which functions
can actually instantiate an axiom (see Boogie PR #427).
-/
inductive IrrelevantAxiomsMode where
  | Off        -- No axiom pruning (default)
  | Aggressive -- Only consequent Q functions used for relevance
  | Precise    -- Both antecedent P and consequent Q functions used
  | Directed   -- Axioms reached from P and Q through constants, and those
               -- without constants
  deriving Repr, DecidableEq, Inhabited

/-- Check level: how much information to gather and display -/
inductive CheckLevel where
  | minimal         -- One check, simple messages (pass/fail/unknown)
  | minimalVerbose  -- One check, detailed messages (always true if reached, etc.)
  | full            -- Both checks, detailed messages (all 9 outcomes)
  deriving Repr, DecidableEq

instance : Inhabited CheckLevel where
  default := .minimal

/-- Configuration for which arithmetic overflow checks to enable.
    Defaults match C/IEEE 754 semantics: signed BV overflow is UB (checked),
    unsigned BV wraps (unchecked), float64 overflows to ±∞ (unchecked). -/
structure OverflowChecks where
  /-- Check signed bitvector overflow (undefined behavior in C). -/
  signedBV   : Bool := true
  /-- Check unsigned bitvector overflow (defined wrapping in C). -/
  unsignedBV : Bool := false
  /-- Check float64 overflow to ±∞ (defined in IEEE 754). -/
  float64    : Bool := false
  deriving Repr, Inhabited

def CheckLevel.ofString? (s : String) : Option CheckLevel :=
  match s with
  | "minimal" => some .minimal
  | "minimalVerbose" => some .minimalVerbose
  | "full" => some .full
  | _ => none

def CheckLevel.options : String :=
  "'minimal' (simple messages), 'minimalVerbose' (detailed messages, one check), or 'full' (both checks, all outcomes)"

/-- When symbolic execution (`--vcgen symexec`) merges the two branches of an `if` where they meet
    (`SymExec.MergePolicy.ofMode`). -/
inductive MergeMode where
  /-- Never merge: one path per way through the procedure. -/
  | never
  /-- Merge at every join where the two paths can be merged (the merge shape checks);
      elsewhere keep them separate. -/
  | always
  /-- Merge whenever more than `n` paths would exist (`SymExec.MergePolicy.pathsAbove`). -/
  | pathsAbove (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The merge mode symbolic execution uses when none is named: `always` (`merged`). -/
def MergeMode.default : MergeMode := .always

/-- The modes by name: `per-path` (`never`), `merged` (`always`), `merge-above:N` with `N ≥ 1`
    (`pathsAbove N`; as for `--path-cap`, a bound of 0 is refused). -/
def MergeMode.ofString? (s : String) : Option MergeMode :=
  match s with
  | "per-path" => some .never
  | "merged" => some .always
  | _ =>
    if s.startsWith "merge-above:" then
      match (s.drop 12).toString.toNat? with
      | some n => if n == 0 then none else some (.pathsAbove n)
      | none => none
    else none
/-- Whether a check the solver leaves undecided is asked again in a search for a model
    (`--model-search`).
    * `off` — no second query.
    * `afterUnknown` — a check whose query the solver answers `unknown`, or does not answer
      within its time limit, is asked again on its own, on its obligation under the model-search
      encoding: sequences as records of a length and an element map (`Core.SeqRecordRewrite`),
      with every axiom, the array theory and the solver's model finding on
      (`modelSearchSolverOptions`). The encoding is for finding models only: its `sat` counts when
      the model, read back as sequences, makes the obligation's assumptions true and its goal
      false (the VC check); any other answer leaves the first one. -/
inductive ModelSearchMode where
  | off
  | afterUnknown
  deriving Repr, DecidableEq, Inhabited

/-- The modes by name: `off`, `after-unknown`. -/
def ModelSearchMode.ofString? : String → Option ModelSearchMode
  | "off" => some .off
  | "after-unknown" => some .afterUnknown
  | _ => none

/-- How counterexample lifting (CEL) affects verification verdicts.
    * `off` — no VC check and no counterexample reconstruction; a solver `sat` is
      adjusted only by the pipeline phases' model validation
      (`AbstractedPhase.getValidation`).
    * `advisory` — the reported outcome is the one `off` reports. When SARIF output is
      requested (`VerifyOptions.outputSarif`), the VC check and the reconstruction run, and
      their verdicts are recorded on each result (the solver log's VC-check entries and
      `VCResult.reconstruction`, which the SARIF `counterexample*` properties report);
      otherwise neither runs.
    * `gating` — the VC verdict (`applyVCVerdict`) and the reconstruction outcome
      (`reconstructionGate`) decide the outcome: only a reconstructed counterexample
      keeps `sat`; Core's own phases' model validation applies only to the check the gate
      does not decide (`VCResult.applyGatingPhases`). A counterexample is confirmed only by
      Strata's replay, never by a solver's `sat` alone: a failure whose replay cannot rule out
      the facts its query contains (the axioms and `distinct` facts declared before its check)
      stays `unknown`. -/
inductive CELMode where
  | off
  | advisory
  | gating
  deriving Repr, DecidableEq, Inhabited

def CELMode.ofString? (s : String) : Option CELMode :=
  match s with
  | "off" => some .off
  | "advisory" => some .advisory
  | "gating" => some .gating
  | _ => none

def CELMode.options : String :=
  "'off' (no counterexample lifting), 'advisory' (lift and record, verdicts unchanged), "
    ++ "or 'gating' (only a reconstructed counterexample is reported as a failure, "
    ++ "except the failures --check-mode bugFinding reports from the satisfiability check, which "
    ++ "are not lifted)"

/-- How precondition elimination checks the well-formedness of a procedure's contract: that
    the preconditions of the partial functions each clause calls hold under the clauses before
    it. -/
inductive ContractWFMode where
  /-- One lemma per check, whose hypotheses are the clauses before it. -/
  | lemmas
  /-- One procedure per contract, whose body assumes the clauses in order and asserts each
      check before the clause it belongs to, so that each clause is written once. It is used
      only where it gives the verdicts of `lemmas` (`VerifyOptions.effectiveContractWF`). -/
  | procedure
  deriving Repr, DecidableEq, Inhabited

/-- The modes by name: `lemmas` and `procedure`. -/
def ContractWFMode.ofString? : String → Option ContractWFMode
  | "lemmas" => some .lemmas
  | "procedure" => some .procedure
  | _ => none

/-- How verification conditions are generated from the loop-free program, one constructor per
    prepared pipeline (`corePipelinePhases`): `wp` (the WP phase, the SSA phase, then beta
    reduction, guard forwarding, the inlining of single-use definitions, dead-definition
    elimination, guard propagation and the constructor fold repeated until they change nothing,
    `Core.wpVCGenPhases`), `symbolic` (the legacy symbolic evaluator,
    `toCoreProofObligationProgram`), or `symexec mode` (symbolic execution on the monadic
    interpreter, `Core.SymExec`, merging paths as `mode` says); or, by passification of each
    procedure's control-flow graph (`Imperative.PassiveVCGen`), `uwp` (then weakest
    preconditions) or `usp` (then strongest postconditions). `uwp` and `usp` lower structured
    bodies to CFGs, after eliminating their loops, and also accept CFG bodies, which the legacy
    symbolic evaluator and `wp` reject. `uwp` and `usp` are not yet proved sound (see the
    transforms documentation), so they run only when selected. Symbolic execution also handles
    a CFG body, whose loops it cuts at their headers (`cfgLoopElim`). With no VC generation
    phase, from the type-checked program inside Lean, one kernel-checked certificate per goal (an
    assertion or another obligation the SMT pipelines report) and entry procedure: `leanComp` (the
    compositional semantics) or `leanStep` (the machine semantics, stepped symbolically). `wp`
    comes first, so it is the `Inhabited` default. -/
inductive VCGenMode where
  | wp
  | symbolic
  | symexec (mode : MergeMode)
  | uwp
  | usp
  | leanComp
  | leanStep
  deriving Repr, DecidableEq, Inhabited

/-- Whether the mode verifies inside Lean (`leanComp`, `leanStep`), running no pipeline phase. -/
def VCGenMode.isLean : VCGenMode → Bool
  | .leanComp | .leanStep => true
  | .wp | .symbolic | .symexec _ | .uwp | .usp => false

/-- The `--vcgen` argument naming the mode, for `symexec` without its merge mode. -/
def VCGenMode.flagName : VCGenMode → String
  | .wp => "wp"
  | .symbolic => "symbolic"
  | .symexec _ => "symexec"
  | .uwp => "uwp"
  | .usp => "usp"
  | .leanComp => "lean-comp"
  | .leanStep => "lean-step"

/-- The default heartbeat limit of one Lean certificate, in thousands, the unit of Lean's
    `maxHeartbeats` (`--lean-max-heartbeats`). -/
def leanDefaultMaxHeartbeats : Nat := 400000

/-- The default wall-clock limit of one Lean certificate, in seconds (`--lean-timeout`): `0`,
    none, so that a default run depends only on the deterministic heartbeat limit. -/
def leanDefaultTimeout : Nat := 0

/-- The VC generator of the Lean verification modes (`--lean-generator`): Strata's
    weakest-precondition tactic `wp_vcgen` (`wp`), or Lean's built-in `vcgen` over `Std.WP`
    (`vcgen`). Both prove the same certificate statements. -/
inductive LeanGenerator where
  | wp
  | vcgen
  deriving Repr, DecidableEq, Inhabited

/-- The `--lean-generator` value of a generator. -/
def LeanGenerator.flagName : LeanGenerator → String
  | .wp => "wp"
  | .vcgen => "vcgen"

/-- The default of `VerifyOptions.liftWorkBudget`, in steps. -/
def defaultLiftWorkBudget : Nat := 7000000

/-- Options controlling the verification pipeline.
    When adding or removing fields, keep `verifyOptionsFlags` and
    `parseVerifyOptions` in StrataMain.lean in sync. -/
structure VerifyOptions where
  /-- Optional Lean export: each validity check in its scope, by default the checks the solver
      leaves undecided, is also written as a Lean theorem file. Frontends inherit this
      setting. The command line sets it with `--lean-directory`. -/
  leanExport : Option LeanExport.ExportConfig := none
  -- Pipeline stopping points
  /-- How much diagnostic output to emit. -/
  verbose : VerboseMode
  /-- Exit after DDM parsing and type checking (no semantic analysis). -/
  parseOnly : Bool
  /-- Exit after the semantic dialect's type inference/checking. -/
  typeCheckOnly : Bool
  /-- Stop after type-checking; do not generate VCs or invoke the solver. -/
  checkOnly : Bool
  /-- Write SMT-Lib files but do not invoke the solver.
      Requires `vcDirectory` to be set so the files are preserved. -/
  skipSolver : Bool
  -- Solver configuration
  /-- SMT solver executable to use. -/
  solver : String
  /-- Solver time limit in seconds. -/
  solverTimeout : Nat
  /-- A wall-clock limit, in milliseconds, on each solver run of the back end that writes the
      query to a file, whatever the solver's name and flags (`Imperative.SMT.runSolver`). With 0,
      a cvc5 run that asks both checks still gets a backstop (`SMT.fileRunWallClockMs`). The second
      query with recursive definitions sets it (`recDefsOptions`); no command-line option does. It holds for a file
      with two checks too: the satisfiability answer comes first, so a run stopped after it has
      no validity answer, reads as no answers (`Imperative.SMT.readValidityAnswer`), and is
      reported as a timeout by the stop line `runSolver` adds; a stopped run never reads as a
      verdict. It does not apply to the incremental back end. -/
  solverWallClockLimit : Nat := 0
  /-- Directory to store generated SMT-Lib (`.smt2`) files. Concurrent runs may share it: each
      verdict answers its own run's query, and a file name both runs use holds the query of the
      run that wrote it last. A model-search query (`modelSearchQuery`) is written as
      `<label>_<n>.model-search.smt2`, numbered with the run's other files. -/
  vcDirectory : Option System.FilePath
  /-- Always generate SMT-Lib files, even if the verification
      condition is trivial (i.e. resolved by symbolic evaluation
      without needing the solver). -/
  alwaysGenerateSMT : Bool
  -- Encoding options
  /-- Use SMT-LIB Array theory instead of axiomatized maps.

      With it, `Map` and `Set` encode as SMT arrays, which are extensional: two maps
      equal at every key, or two sets with the same members, are equal. Without it,
      they are declared sorts. The axioms of a `Map` speak only about `select`, so two
      maps equal at every key are not provably equal. A `Set` has the extensionality
      axiom of `Set.contains`, triggered on its witness `Set#diff`, and the encoder adds
      its instance at each pair of sets a query compares outside a quantifier, so such a
      comparison is proved at default solver settings. A comparison under a quantifier
      needs instantiation beyond e-matching (z3's `smt.mbqi`, cvc5's
      `--full-saturate-quant`). When the axiom is sent, which is decided once per query,
      any false goal in that query reports `unknown` at default settings, whether or not
      it involves sets (for example, a query with a datatype that has a set field, or an
      `assume s == t`), and so does a reachable `cover`, since a reaching state found
      without the axiom could hold two different sets with the same members. This option,
      or z3's `smt.mbqi`, gives the counterexample or the reaching state.
      `Core.verify` defaults to `false`;
      `MetaVerifier.Options` (for `gen_smt_vcs`) defaults to `true`.
      The heap API's generated tables are Core `Map`s and follow this encoding
      like any other `Map`: a decisive heap counterexample, and the per-field
      frame equalities, need this option; without it those verdicts degrade to
      `unknown`. -/
  useArrayTheory : Bool
  /-- With cvc5, fall back to enumerative quantifier instantiation once E-matching saturates
      (`--full-saturate-quant`). cvc5 then proves some goals whose quantifiers have no usable
      trigger, which it otherwise reports `unknown` (incomplete). It applies to every cvc5 query,
      the satisfiability check of `checkLevel := .full` included, where enumerative
      instantiation may run until the time limit on a satisfiable property, so the obligation
      reports a solver timeout. `cvc5RetryFullSaturateQuant` applies the fallback to the validity
      check only. Off by default. -/
  cvc5FullSaturateQuant : Bool := false
  /-- With cvc5, when a validity check answers `unknown` because the procedure is incomplete
      (`:reason-unknown incomplete`), rerun that one query with `--full-saturate-quant`. Other
      queries keep the default instantiation. Applies to the per-obligation backend only: with
      `incremental` the option has no effect. The rerun asks only the validity check. Off by
      default. -/
  cvc5RetryFullSaturateQuant : Bool := false
  /-- The time limit of that retry, in seconds; `0` means the query's own limit
      (`solverTimeout`), or the default solver timeout when the query has none
      (`solverTimeout := 0`), so the retry always stops. -/
  cvc5RetryTimeout : Nat := 0
  -- Verification behavior
  /-- Exit after the first verification error instead of
      continuing. In a bug-finding mode an unreachable assertion counts as failed but does not
      stop the run (`VCResult.stopsRun`). -/
  stopOnFirstError : Bool
  /-- Fail the run when the verification back end returns no result for a check on a reachable
      path, instead of reporting that check as not checked (which the CLI exits on with code 3).
      A check here is an assertion or cover the program writes, or a front end's copy of one; a
      check a Core phase generates (a loop invariant's maintenance, a call site's precondition) or
      copies (the Core pipeline's inlining) is not compared with the results yet, and a check
      written twice with the same label and metadata, both copies reached, is answered by one
      result for either copy. -/
  strictCoverage : Bool := false
  /-- How aggressively to prune irrelevant axioms from proof
      obligations. See `IrrelevantAxiomsMode` for details. -/
  removeIrrelevantAxioms : IrrelevantAxiomsMode
  /-- Leave out of each SMT query the datatype declarations that the query
      does not mention. -/
  removeIrrelevantDatatypes : Bool := false
  /-- Verification mode: deductive (prove correctness) or
      bugFinding (find bugs). -/
  checkMode : VerificationMode
  /-- How many checks to run per VC and how detailed the
      messages should be. -/
  checkLevel : CheckLevel
  /-- Overflow check configuration: which arithmetic overflow checks to enable. -/
  overflowChecks : OverflowChecks := {}
  /-- Maximum number of continuing symbolic-evaluation paths allowed
      between statements. When the combined path count from all input
      paths exceeds this cap after a statement, the evaluator merges
      paths towards the cap using splitId matching on `splitConds`
      and `Env.merge`. The cap is best-effort: a path with no partner
      from the same split stays unmerged, so the count can stay above it.
      `none` (default) means no cap — paths diverge freely.
      `some 1` is eager merging; `some N` allows bounded exploration.

      The evaluator processes statements in batch: all active paths
      evaluate the current statement, the results are combined, merged
      down to the cap, and then all proceed to the next statement
      together. This bounds both the total path count and the
      evaluation work. Paths with active exit labels are left
      untouched — they skip remaining statements and accumulate at
      most linearly. Symbolic execution (`vcgen := .symexec`) does not read it: its
      merging is set by its merge mode (`pathsAbove n`). -/
  pathCap : Option Nat := .none
  /-- Verification-condition generation mode (`--vcgen`), `wp` unless set; see `VCGenMode`. -/
  vcgen : VCGenMode := .wp
  /-- How precondition elimination checks the well-formedness of procedure contracts
      (`--contract-wf`); see `ContractWFMode` and `effectiveContractWF`. -/
  contractWF : ContractWFMode := .lemmas
  /-- How counterexample lifting affects verdicts (`--cel-mode`); see `CELMode`. -/
  celMode : CELMode := .off
  /-- With a Lean mode of `vcgen`, how many certificates run at once (`--lean-jobs`). -/
  leanJobs : Nat := 1
  /-- With a Lean mode of `vcgen`, the wall-clock limit of one certificate, in seconds, `0` for
      none (`--lean-timeout none`, the default). Wall-clock time depends on the load of the
      machine and on `leanJobs`, so a tight limit can turn a valid certificate into `unknown`;
      the heartbeat limit `leanMaxHeartbeats` is the deterministic one. -/
  leanTimeout : Nat := leanDefaultTimeout
  /-- With a Lean mode of `vcgen`, the heartbeat limit of one certificate, in thousands, the unit
      of Lean's `maxHeartbeats` (`--lean-max-heartbeats`). -/
  leanMaxHeartbeats : Nat := leanDefaultMaxHeartbeats
  /-- With a Lean mode of `vcgen`, where to write the JSON certificate report (`--lean-report`). -/
  leanReport : Option System.FilePath := none
  /-- With a Lean mode of `vcgen`, whether the JSON certificate report lists the closer of each
      leaf goal of an accepted certificate (`--lean-closer-report`). -/
  leanCloserReport : Bool := false
  /-- With a Lean mode of `vcgen`, the VC generator of the certificates (`--lean-generator`). -/
  leanGenerator : LeanGenerator := .wp
  /-- Whether undecided checks are asked again in a search for a model (`--model-search`); see
      `ModelSearchMode`. -/
  modelSearch : ModelSearchMode := .off
  /-- The time limit, in seconds, of each query of the model search (`--model-search-timeout`);
      `none` for `solverTimeout`. -/
  modelSearchTimeout : Option Nat := none
  /-- Whether the obligations being discharged are the model search's encoded obligations
      (`Core.modelSearchEncodings`). Set by the model search for its own queries only. -/
  modelSearchQuery : Bool := false
  /-- The total work budget `B`, in steps of the evaluator and the interpreter, of one
      obligation's counterexample lift (`--lift-work-budget`): each of its `k + 1` stages, one per
      linked phase whose back-link replays for the obligation's target and one for the lift's own
      runs (the VC check of the model among them), gets `B / (k + 1)` steps (`LiftWorkBudget`).
      A check or replay that needs more steps than it has left supports no claim, so its result
      is unknown. See `defaultLiftWorkBudget`. -/
  liftWorkBudget : Nat := defaultLiftWorkBudget
  /-- For each obligation label, the number `k` of linked phases the lift of a counterexample of
      that obligation replays at (the largest, for a label several obligations share), from which
      the VC check of its model starts the lift's own stage of `B / (k + 1)` steps
      (`VerifyOptions.vcCheckWork`): set by the verifier once the pipeline has run. -/
  liftStageCounts : Option (Thunk (Std.HashMap String (Thunk Nat))) := none
  -- Output
  /-- Output results in SARIF format. -/
  outputSarif : Bool
  /-- Print elapsed time for each verification sub-step. -/
  profile : Bool
  /-- Use the incremental solver backend (stdin/stdout) instead of the
      batch pipeline (write file, run solver). Opt-in via `--incremental`;
      disabled automatically with `--no-solve`. -/
  incremental : Bool
  /-- Number of parallel solver workers. When > 1, obligations are dispatched
      to concurrent solver processes using `IO.asTask`. Each task spawns its
      own solver instance. Default 1 (sequential). -/
  parallelWorkers : Nat
  /-- With `incremental`, the least number of sessions the program is cut into, each checked from
      a fresh solver. It decides which goals each solver checks, so runs with the same value give
      the same results whatever `parallelWorkers` is. `none` uses `parallelWorkers`. -/
  minSessions : Option Nat := none
  /-- With `incremental`, make every node holding goals a session of its own: its path, then its
      goals, and nothing below it, whatever `minSessions` is. Set by `--min-sessions nodes`. -/
  splitByNode : Bool := false
  /-- With `incremental` and `removeIrrelevantAxioms`, reset a solver when a goal drops an axiom
      it holds, so every goal is asked the per-obligation question. Off by default: a solver
      then keeps the axioms earlier goals needed. Set by `--incremental-pruning exact`. -/
  exactPruning : Bool := false
  /-- With `incremental`, ask a goal that a session answers `unknown` once more on a fresh,
      non-incremental solver: one more full per-obligation discharge of the goal, each of its
      solver checks under the same time limit. A goal the session timed out on is asked again
      only under `freshRetryTimeoutPct`. On by default; `--no-fresh-retry` turns off every
      retry, `freshRetryTimeoutPct` included. -/
  freshRetry : Bool := true
  /-- With `incremental` and `freshRetry`, `some PCT` also asks a goal that a session timed out
      on once more on a fresh, non-incremental solver, within the goal's time limit
      `solverTimeout`: every goal a session walks gets `(100 - PCT)%` of it on the session and
      the retry of a timed out goal `PCT%` (`freshRetrySplit`). A goal sent alone, which no
      session shares, and a retry of an `unknown` keep the whole limit. `none` by default: a
      timed out goal is not asked again. Set by `--fresh-retry-timeout PCT`. -/
  freshRetryTimeoutPct : Option Nat := none
  /-- Extra SMT solver options applied verbatim (as `(set-option :NAME VALUE)`)
      after the built-in solver prelude, so they override it. Populated by
      `--set-option NAME=VALUE` (repeatable). Option names are solver-specific
      (e.g. for z3, `smt.mbqi=true` enables model-based quantifier instantiation
      for quantified spec lemmas). Intended for local experimentation on the
      local solver invocation only. -/
  solverOptions : Array (String × String) := #[]
  /-- When set, verify only these procedures: the pipeline's `filterProcedures`
      phases restrict the program to them and to the obligation procedures
      generated for them. An empty list verifies nothing. -/
  proceduresToVerify : Option (List String) := none
  /-- When set, discharge only the obligations with these labels; the others
      are skipped (no solver call, no result).  Lets a client re-query a subset
      of obligations, e.g. those a first pass left `unknown`, under different
      options. -/
  obligationsToVerify : Option (List String) := none
  /-- When set, the program state after each pipeline phase is written to
      `{prefix}.{n}.{phase}.core.st` (1-indexed). Populated from
      `--keep-all-files <dir>`, where the CLI derives the prefix as
      `<dir>/<baseName>` so all intermediate files land inside the directory.
      Threaded automatically into `Core.verify`; see `Cli/VerifyOptions.lean`. -/
  keepAllFilesPrefix : Option String := none
  /-- Emit recursive functions as SMT-LIB `define-fun-rec` definitions instead
      of uninterpreted functions with per-constructor axioms.  Opt-in: the
      axiom form (with its patterns) is the better encoding for proving; the
      recursive definition is what lets cvc5 find models for recursively
      defined functions (`--fmf-fun`, via `solverOptions`), e.g. to produce a
      counterexample whose value must be computed through the function.
      `fmf-fun` is an expert cvc5 option, which a cvc5 in stable mode rejects.
      A recursive function may call other recursive functions; mutually
      recursive functions are an error (`define-funs-rec` is not supported
      yet).
      Requires solver backend support for `define-fun-rec`. -/
  recursiveFnsAsDefineFunRec : Bool := false
  /-- Elaborate the heap API to its concrete Core source definitions. -/
  heapApi : Bool := false
  /-- Before type checking, migrate a program written when calls to later procedures were
      accepted: the procedures of each run of consecutive procedures that covers the calls to later
      procedures move to its last member's position, callees first, those that call each other
      as one procedure block (`Program.blockForwardCalls`), with a warning for each procedure moved past an axiom or a
      `distinct` declaration, whose verdicts may then change. First, each axiom that a function
      carries itself moves out of it into a program axiom after its function block, attached to
      the block (`Program.liftFuncAxioms`), with a warning for each moved axiom, as the verdicts
      of the declarations after the block and inside it may then change, and an error for each
      axiom that cannot be moved and stays in its function. Off by default; the command line
      sets it with `--migrate-decl-order`. -/
  migrateDeclOrder : Bool := false
  /-- Before type checking, and before `migrateDeclOrder`'s migration, split each recursive
      function block into the strongly connected components of the references between its
      members, callees first (`Program.splitFuncBlocks`): a function that refers to no member of
      its block, itself included, becomes a plain function, whose well-formedness lemmas can read
      the definitions of the functions before it. Off by default; the command line sets it with
      `--split-func-blocks`. -/
  splitFuncBlocks : Bool := false

def VerifyOptions.default : VerifyOptions := {
  verbose := .normal,
  parseOnly := false,
  typeCheckOnly := false,
  checkOnly := false,
  stopOnFirstError := false,
  removeIrrelevantAxioms := .Off,
  useArrayTheory := false,
  solverTimeout := 10,
  outputSarif := false,
  solver := defaultSolver
  vcDirectory := .none
  checkMode := .deductive
  checkLevel := .minimal
  alwaysGenerateSMT := false
  skipSolver := false
  profile := false
  incremental := false
  solverOptions := #[]
  pathCap := .none
  parallelWorkers := 1
  celMode := .off
  keepAllFilesPrefix := none
  recursiveFnsAsDefineFunRec := false
  obligationsToVerify := none
}

instance : Inhabited VerifyOptions where
  default := .default

/-- The merge mode symbolic execution runs under: the one `vcgen := .symexec mode` names, else
    `MergeMode.default` (a pipeline can name the symbolic execution phase without
    `--vcgen symexec`). -/
def VerifyOptions.symExecMode (o : VerifyOptions) : MergeMode :=
  match o.vcgen with
  | .symexec mode => mode
  | _ => .default

/-- Whether a run lifts counterexamples as it reports: under `gating`, whose verdicts the lift
    decides, and under `advisory` when SARIF output is requested (`outputSarif`), since the
    SARIF `counterexample*` properties are what reads the lift's reconstruction. -/
def VerifyOptions.liftsCounterexamples (o : VerifyOptions) : Bool :=
  o.celMode == .gating || (o.celMode == .advisory && o.outputSarif)

/-- Whether the default discharge function sends a check to the incremental backend (a live
    solver session) and not to the batch backend (one SMT-LIB file per check). -/
def VerifyOptions.usesIncrementalBackend (o : VerifyOptions) : Bool :=
  o.incremental && !o.alwaysGenerateSMT

/-- The time limits, in seconds, of a goal's first run and of the fresh retry of a goal that run
    timed out on, under `freshRetryTimeoutPct := some pct`, as `(first, retry)`. They split
    `solverTimeout` exactly, `first + retry = solverTimeout`, in whole seconds: `retry` is `pct%`
    of it, rounded to the nearest second and kept between 1 s and `solverTimeout - 1` s, so that
    each run has at least 1 s. A limit that cannot be split so, 0 (no limit) or 1 s, or `pct = 0`,
    gives `(solverTimeout, 0)`: the first run keeps the whole limit and `retry = 0` means that a
    timed out goal is not asked again. -/
def VerifyOptions.freshRetrySplit (o : VerifyOptions) (pct : Nat) : Nat × Nat :=
  let t := o.solverTimeout
  if pct == 0 || t ≤ 1 then (t, 0) else
  let retry := max 1 (min ((t * pct + 50) / 100) (t - 1))
  (t - retry, retry)

def VerifyOptions.quiet : VerifyOptions :=
  { VerifyOptions.default with verbose := .quiet }

def VerifyOptions.models : VerifyOptions :=
  { VerifyOptions.default with verbose := .models }

def VerifyOptions.debug : VerifyOptions :=
  { VerifyOptions.default with verbose := .debug }

/-- The way precondition elimination checks procedure contracts: `contractWF`, except that
    `.procedure` is used only in deductive checking below the full check level, and `.lemmas`
    everywhere else. The two give the same verdicts there. Elsewhere they differ on a contract
    whose clauses contradict each other: the procedure assumes the clauses, so its later checks are
    unreachable, which the bug-finding modes report as failures and the full check level reports
    as unreachable, while each lemma, whose hypotheses are those clauses, is valid. -/
def VerifyOptions.effectiveContractWF (o : VerifyOptions) : ContractWFMode :=
  if o.checkMode == .deductive && o.checkLevel != .full then o.contractWF else .lemmas

end Core
end
