# CBMC tests

`run_cbmc_tests.sh` runs the CBMC test suites listed in its `SUITES` array and
exits with the number of failed suites. To add a test, add it to one of the
suites or add a suite to the array.

Requirements: Bash 4 or newer, GNU coreutils `timeout`, and `cbmc`,
`goto-cc`, `goto-instrument`, `symtab2gb` and `z3` on `PATH`, with
`lake build strataLaurel laurelToCBMC` done. The `cbmc` on `PATH`
must be the version named in `patches/CBMC_VERSION`; on a mismatch the script
fails, or prints `SKIP` and exits 0 when `CBMC_TESTS_SKIP_IF_MISSING=1`.

## How it is run

- **Required-tool CI:** `lake test` runs
  `StrataTestExtra/Backends/CBMC/RunCBMCTests.lean`, which calls the script.
  The required-tool build sets `CBMC_TESTS_REQUIRED=1` and provides the `cbmc`
  named in `patches/CBMC_VERSION`; with that variable set, a missing CBMC tool
  or a `cbmc` of another version fails the build.
- **Plain `lake test`** (`CBMC_TESTS_REQUIRED` unset): if any required tool is
  not on `PATH`, or `cbmc` is not the version in `patches/CBMC_VERSION`, the
  script prints `SKIP` and the test passes. The test runner
  prints a child's output only on failure, so the `SKIP` line does not appear
  in the `lake test` log; run the script directly to see it.
- **GitHub CI configuration:** `patches/CBMC_VERSION` and
  `patches/*.patch` provide the inputs needed to build CBMC from source without
  duplicating the version or patch list in the workflow.

## What the suites prove

- `StrataLaurel/Tests/CBMC/run_laurel_cbmc_tests.sh` uses the inlining route,
  runs `symtab2gb`, `goto-cc`, `goto-instrument` and CBMC, and checks every
  listed property verdict. Its passing cases are solver results.
- `GOTO/test_property_summary_e2e.sh`, `GOTO/test_structs_globals_e2e.sh` and
  the ordinary string cases also require concrete CBMC verdicts.
- `contracts/test_contracts_e2e.sh` exercises the all-procedures
  `laurelAnalyzeToGoto` route. By default it is a structural GOTO test only;
  its DFCC and CBMC checks are explicitly skipped because CBMC 6.11 aborts on
  the generated mathematical-function symbols.
- The `frame_*_writer.lr.st` cases in the string suite are translation-policy
  tests only. They require the unsupported-`Field` warning and GOTO JSON, but
  they do not claim a CBMC verdict. The full all-procedures façade is blocked
  independently of that quantifier by the mathematical-function-symbol abort.

## CBMC version and patches

`patches/` describes the CBMC version and source changes required by the tests:

- `patches/CBMC_VERSION` names the upstream CBMC tag (`cbmc-6.11.0`).
- `patches/*.patch` are the source changes on top of that tag. There are
  currently no patches.

The version file and patch files define the intended source build. Each test
environment is responsible for providing that version and applying that patch
set.

The script checks only that the `cbmc` on `PATH` reports the version in
`CBMC_VERSION`; it cannot detect whether patches were applied. An environment
that runs the script with a different CBMC version fails, or skips with
`CBMC_TESTS_SKIP_IF_MISSING=1`, before the suites run.

A patched build reports the same version number as an unpatched build. Solver
versions, operating systems and compilers may also differ between environments;
the suites compare verdicts, not solver output.

To change the CBMC version or add a patch, update `patches/` together with the
Strata change that needs it. Each patch must apply with `git apply` to the tag
named in `CBMC_VERSION`. Every environment that runs the suites as required
tests must move to the new version in the same change, since the version check
fails them otherwise; environments that run them as optional tests skip until
they are updated.

## Upstream compatibility probes

`strings/CBMC9133Probe.lean` deliberately serializes the native string Contains
and IndexOf built-ins, bypassing Strata's temporary rejections.
`test_string_ops_e2e.sh` requires stock CBMC 6.11 to hit the known simplifier
invariant from [diffblue/cbmc#9133](https://github.com/diffblue/cbmc/pull/9133).
If CBMC accepts both applications, the suite fails intentionally and directs
removal of both rejections before making the probe an ordinary positive test.

`strings/CBMC9138Probe.lean` deliberately serializes direct assignments headed
by the value-returning string concat, substring and replace built-ins, bypassing
Strata's production `lowerStringAssigns` pass. `test_string_ops_e2e.sh` runs
stock CBMC 6.11 on that program with `--program-only` and requires the known
invariant failure from [diffblue/cbmc#9138](https://github.com/diffblue/cbmc/pull/9138).
This is a capability check, not a verification verdict.

If the probe starts succeeding, the suite fails intentionally. That means the
configured CBMC includes the upstream fix, and the follow-up is to remove
`LowerStringAssigns.lean` and its `Context.toJson` call, update the lowering
shape guards, and turn the capability probe into an ordinary positive test.
`lowerStringAssigns` runs before goto-instrument and therefore does not rewrite
assignments instrumentation creates later. The string suite exercises
`--apply-loop-contracts` for an integer decreases expression containing string
built-ins. The structural contract suite does not exercise
`--enforce-contract` or `--replace-call-with-contract` over strings.
The `Str.Contains` and `Str.IndexOf` rejections, string-constant checks,
quantifier policy and contract metadata checks are independent of #9138.

## Rejected inputs

The files under `strings/tests/reject/` check that unsupported operations and
string values fail with the known-limitation exit code 4 before CBMC runs.
Malformed or ill-typed source remains a user error (code 1), while unexpected
translation or serialization failures use the internal-error code 3. The suite
pins the user-error distinction with an unresolved `exit` target and pins the
internal-error distinction with user data that copies a complete rejection
diagnostic after a source-position delimiter. The rejected-input fixtures cover
literal and symbolic `Str.Contains`, non-ASCII
constants including one in an unread local initializer, raw `\u` sequences,
cover procedures that apply uninterpreted string operators (including an
operator unrelated to the cover condition), symbolic `Re.Loop` bounds in local
and formal variables, literal bounds above `2^32 - 1`, lone-surrogate constants,
and the direct `coreToGoto` route's structured-loop limitation.
Direct Lean guards also cover `Str.IndexOf`, Core's outside-alphabet sentinel,
unsupported universal and existential quantifier binders, cover procedures that
must keep every axiom, and the same constant checks on both expression-translation
routes. Rejection is deliberately syntactic and fail-closed: an unread local or
an axiom retained for a cover is still translated and therefore still checked.
The suite also checks that generated Laurel frame helpers with an unsupported
universal `Field` binder stay uninterpreted with a warning when no procedure in
the program has a `cover`, and that `--apply-loop-contracts` receives a scalar
integer decreases measure over string built-ins as one tuple component and
produces the expected verdicts.

## Skipped checks

Known gaps on CBMC 6.11.0 that no suite covers:

- Quantified assertions: CBMC 6.11.0 reports `FAILURE` for a true quantified
  assertion such as `assert forall(x: int) => x + 1 > x`. A false quantified
  assertion also reports `FAILURE`, so the gap is spurious failures, not
  spurious successes. No suite asserts a quantified property.
- Bounds checks on integer-indexed arrays: no suite exercises array indexing,
  so CBMC 6.11.0's behaviour there is untested.
- `contracts/test_contracts_e2e.sh` runs its general `goto-instrument --dfcc`
  and `cbmc` checks only with `CBMC_CONTRACTS_RUN_DFCC=1`; by default it checks
  GOTO structure, not verification verdicts. The string suite separately runs
  one `--apply-loop-contracts` decreases probe on every invocation.
  `laurelAnalyzeToGoto` emits GOTO bodies for the generated `$pre`/`$post`
  functions while typing their symbols `mathematical_function`; `cbmc` and
  `goto-instrument --dfcc` abort on them with `to_code_type` during
  function-pointer removal. The fix belongs in
  `Strata/Backends/CBMC/GOTO/CoreToGOTOPipeline.lean`.
