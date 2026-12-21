# Core-to-GOTO Translation: Remaining Gaps

This document tracks the remaining gaps in the Strata Core → CProver GOTO
translation pipeline used for CBMC verification.

## Pipeline Overview

The following steps need the `strata` executable from
[`Strata-CLI`](https://github.com/strata-org/Strata-CLI) installed.

### Laurel pipeline (with DFCC — Dynamic Frame Condition Checking — contracts)

```
strata laurelAnalyzeToGoto <file.lr.st>
symtab2gb <basename>.symtab.json --goto-functions <basename>.goto.json --out output.gb
goto-cc --function main -o output_cc.gb output.gb
goto-instrument --dfcc main output_cc.gb output_dfcc.gb
cbmc output_dfcc.gb --function main
```

### Python pipeline (direct verification)

```
strata pyAnalyzeLaurelToGoto <file.py.ion>
symtab2gb <basename>.symtab.json --goto-functions <basename>.goto.json --out output.gb
cbmc output.gb --function main --z3
```

Both pipelines run on the CBMC version recorded in
`StrataTest/Backends/CBMC/patches/CBMC_VERSION` (see "CBMC Version and Patches"
below).

## Implemented Features

- Global variables (`Decl.var`) with optional initializers
- Procedure contracts: `requires`, `ensures`, `modifies` → DFCC annotations
  (`#spec_requires`, `#spec_ensures`, `#spec_assigns`)
- Free requires/ensures: silently filtered (no CBMC equivalent)
- `exit` statement → unconditional GOTO to end of enclosing labeled block
- Loop invariants → `#spec_loop_invariant` on backward GOTO edge (multiple
  invariants supported)
- Loop measure (decreases clause) → a one-component `tuple` in the
  `#spec_decreases` annotation on the backward GOTO edge. CBMC reads the
  annotation's operands as lexicographic components; a bare scalar expression
  would be split into its own operands or silently treated as an empty measure.
- `old(x)` → GOTO unary `Old` expression when `old` appears as a function
  application over a variable. Compound operands are rejected: current source
  front ends push `old` to variables, and the restriction prevents later
  contract instrumentation from introducing an unreviewed assignment shape.
  In pipelines where the Core verifier resolves `old` to plain variables (e.g.,
  after contract inlining), `old` variables appear as regular symbols in GOTO
- All arithmetic, comparison, boolean, bitvector, and real operators
- Integer Euclidean division/modulo (`Int.Div`, `Int.SafeDiv`, `Int.Mod`,
  `Int.SafeMod`) → expanded into compound GOTO expressions using truncating
  div/mod with a correction term
- Integer truncating division/modulo (`Int.DivT`, `Int.ModT`) → GOTO `div`/`mod`
  directly
- Signed bitvector operations (`SDiv`, `SMod`, `SLt`, `SLe`, `SGt`, `SGe`) →
  same GOTO operators as unsigned, with operands cast from `unsignedbv` to
  `signedbv`
- BV Extract operations → `extractbits`
- `cover` command → ASSERT instruction
- Datatypes and type constructors → struct symbol table entries (type
  constructors with no fields get a dummy `__padding` bool component to
  satisfy CBMC's requirement that structs have at least one component)
- Pure functions with bodies → GOTO functions with SET_RETURN_VALUE
- Procedure calls → FUNCTION_CALL instructions (including inside if-then-else
  and loops)
- Axioms (`Decl.ax`) → ASSUME instructions at procedure start. If an axiom
  contains an operation the CBMC translation rejects, Core's existing
  irrelevant-axiom analysis may omit it with a warning when no assertion in
  the procedure needs it. A procedure with a `cover` keeps every axiom, matching
  Core verification's rule that axiom pruning is unsound for cover witnesses;
  an axiom that cannot be encoded is therefore a translation error on that
  route. Universal or existential quantifiers over types unsupported by CBMC's
  SMT2 backend — `string`, `struct_tag`, `regex`, `empty` — are omitted with a
  warning for procedures without a `cover`: dropping an assumption is a sound
  over-approximation for assertion checking. A procedure with a `cover` rejects
  either quantifier kind because dropping an axiom could create a false witness.
- Distinct declarations (`Decl.distinct`) → pairwise `!=` ASSUME instructions
- `Map.const` → GOTO `array_of` expression (constant-valued map/array)
- Regex type → GOTO primitive type `regex`, which CBMC's SMT2 backend maps to
  SMT-LIB `RegLan`
- String/regex operations → `function_application` of CBMC 6.11's
  `cprover_string_*`/`cprover_regex_*` built-ins, which CBMC's SMT2 back-end
  lowers to SMT-LIB (`Str.Length` → `cprover_string_length_func` → `str.len`,
  `Re.Star` → `cprover_regex_star_func` → `re.*`, etc.). `Str.Contains` and
  `Str.IndexOf` are temporary translation errors because their CBMC 6.11
  simplifiers abort on these native-string operands
  (https://github.com/diffblue/cbmc/pull/9133). `CBMC9133Probe.lean` bypasses
  both rejections in test-only output and makes the suite fail when the configured
  CBMC accepts native Contains and IndexOf, at which point both rejections should
  be removed.
  `Str.At(s, i)` remains `substring(s, i, 1)`. `Str.Lt`, `Str.Le`,
  `Str.ToCode`, `Str.FromCode`, `Str.FromInt` and `Str.ToInt` have no built-in
  and stay uninterpreted; `emitProc` and `coreToGoto` print a warning when a
  program applies one, and a `cover` is a translation error when its procedure,
  any function or procedure it calls, or any caller that can reach it applies
  one. Caller context matters because an uninterpreted result can determine a
  covered procedure's argument or reachability.
- String constants containing a lone surrogate, a non-ASCII code point, or a
  backslash followed by `u` are translation errors. CBMC 6.11's text
  representation cannot hold a lone surrogate, and its SMT2 printer changes the meaning of the other forms by
  treating each non-ASCII UTF-8 byte as one code point or a raw `\u` prefix as
  an escape. The string types other than SMT-LIB's (`cpString`, `u16String`,
  `u8String`, `u32String`), their constants, and the string validity predicates
  and conversions are rejected by the same pre-translation checks, so irrelevant
  axioms can omit them consistently and a reached function cannot be left
  uninterpreted behind them. These checks apply
  syntactically to every translated statement, including an initializer whose
  local is never read, and to every kept axiom. Such a string type in a
  procedure or function header or a declared local type is rejected when the
  GOTO type translation reaches it, which includes `Map` value types but not
  `Map` key types, since a `Map` becomes an array indexed without its key type.
- Assignments from `concat`, `substring` or `replace`: while simplification is
  on, CBMC 6.11.0 aborts on an assignment or function result computed by one of
  them (https://github.com/diffblue/cbmc/pull/9138). `Context.toJson` emits such
  an assignment `x := e` as `tmp := nondet; ASSUME tmp == e; x := tmp`, and a
  function result likewise (`CProverGOTO.lowerStringAssigns`), on every route,
  so `cbmc` needs no extra option and loops keep being unwound by
  simplification. `CBMC9138Probe.lean` bypasses the rewrite in test-only output
  and pins stock 6.11's invariant failure. If the configured CBMC accepts that
  probe, the test fails and the follow-up is to remove `lowerStringAssigns` and
  make the probe positive. `lowerStringAssigns` runs before goto-instrument, so
  it cannot rewrite assignments that instrumentation adds later. Those generated
  assignments are Boolean checks, integer decreases values, nondeterministic
  havocs, and snapshots of variables. Compound `old` operands are rejected, and
  scalar decreases measures are wrapped as one-component tuples so generated
  assignments are not headed by `concat`, `substring` or `replace`. The
  `loop_decreases_string.core.st` probe runs `--apply-loop-contracts` over an
  integer measure containing string built-ins and checks the resulting verdicts.
- `Re.Loop(r, lo, hi)` is emitted only when `lo` and `hi` are natural-number
  literals no greater than `2^32 - 1` in the translated expression. CBMC's
  SMT2 back-end aborts on a bound that symbolic execution has not reduced to a
  constant, and Z3 4.12.6 rejects indexed `re.loop` parameters above that
  limit. Core's SMT encoder also accepts a bound that partial evaluation reduces
  to a literal, such as the argument of an `inline` function; the GOTO
  translation does no partial evaluation and rejects it.
- Multi-procedure programs: symbol table deduplication preserves proper code types
- Output parameter types emitted in GOTO symbol table (not empty)
- Source locations reconstructed from byte offsets in the source text and
  propagated to GOTO instructions (CBMC reports correct line numbers)

## Soundness

The translation must be sound: if a program state is reachable in Core/Laurel,
then CBMC must also consider it reachable (or the translation must abort). A
false negative (CBMC says "verified" when a bug exists) must never occur due to
the translation.

### Design principles

- **Unhandled constructs abort.** Unrecognized types (`LMonoTy.ftvar`, `.arrow`)
  and expressions (`.abs`) return `Except.error`, halting the translation. They
  never silently produce wrong GOTO. An internal `function` declaration lowers to
  a local initialized with a `.abs` value, so it aborts through this path.

- **Unknown operators over-approximate.** Operators not explicitly mapped
  fall through to `functionApplication`, which CBMC encodes as uninterpreted
  functions in SMT. This is sound: the SMT solver considers all possible
  return values, which is an over-approximation (may produce false positives /
  spurious counterexamples, but never false negatives). This holds for
  assertions. A `cover` is emitted as an assertion of its negation, so a
  `cover` over an uninterpreted application can report a witness that the real
  operation never produces, also when the application decides the cover's
  reachability through an assignment, an assumption or a function result. The
  translation conservatively rejects every `cover` when its procedure, a body
  it reaches, or a caller that can reach it applies one of the uninterpreted
  string operators, but not a `cover` that depends on other uninterpreted
  functions. This rule may reject a cover that is unrelated to an operator used
  only by another assertion in the same calling context; it fails closed and is
  a precision limitation, not a soundness gap. Rejecting only an affected cover
  would require a cone-of-influence analysis through assignments, assumptions,
  path conditions, contracts, function results and procedure calls. Strata does
  not perform that analysis; an approximate relation could admit a spurious witness.

- **Operations and values CBMC cannot take abort.** A `Re.Loop` bound that is not a
  natural-number literal accepted by the configured solver, `Str.Contains`,
  `Str.IndexOf`, a string constant containing a lone surrogate, a non-ASCII code
  point or a raw `\u` prefix, the string types other than SMT-LIB's with their
  constants, the string validity predicates and conversions, and an
  unsupported quantifier binder are translation errors at the statement's
  source position, or at the operation in an axiom or in the body of any
  function the procedure reaches, including one applied only from a loop
  invariant, a contract or a quantified expression. The all-procedures
  `laurelAnalyzeToGoto` route currently translates every monomorphic top-level
  function with a body except `Int.DivT` and `Int.ModT`, reached or not. Removing
  that limitation requires a reachability-aware all-procedures emitter. The
  check is syntactic: a rejected value in a translated initializer remains an
  error even when its local is never read.
  Proving such an initializer dead requires a complete cone-of-influence
  analysis across contracts, invariants, calls and `old` expressions; guessing
  would turn a fail-closed rejection into a possible semantic change. A reached
  function whose only unsupported construct is a universal binder may instead
  remain uninterpreted, with a warning, when the procedure has no `cover`.
  Arbitrary function results over-approximate assertion checking; a procedure
  with a `cover` keeps the rejection because an arbitrary interpretation could
  create a false witness.

- **Exit codes distinguish input, limitations and bugs.** Malformed or ill-typed
  source is a user error (code 1). `coreToGoto` and `laurelAnalyzeToGoto`
  report intentional CBMC and route restrictions with the framework's
  known-limitation code 4. Unexpected translation or serialization failures use
  internal-error code 3.

- **Unresolved `exit` statements abort.** The Core type checker rejects an
  `exit` whose label has no matching enclosing block. The lower-level GOTO
  transformation also fails closed if a programmatic caller bypasses that check.

- **Skipped axioms are sound only for assertion checking.** For a procedure
  without a `cover`, an axiom with an unsupported universal or existential
  binder is omitted with a warning, and a rejected axiom that Core's
  irrelevant-axiom analysis does not reach from any assertion is omitted with a
  warning. Dropping an ASSUME makes the verifier consider more states, so
  assertions can fail spuriously but cannot pass falsely. A procedure containing
  a `cover` keeps every axiom: dropping one could create a witness that Core
  rules out, so any axiom the route cannot encode is a located translation error.

- **Dropped free specs are sound.** Free specification clauses (assumed but not
  checked) are silently omitted from the GOTO output:
  - Dropping a `free requires` means the implementation is verified under
    *weaker* assumptions (more input states considered).
  - Dropping a `free ensures` means callers cannot assume the postcondition
    (more return states considered).
  Both directions are over-approximations.

## Open Gaps

### Low Priority

#### Unhandled types

The GOTO type translation (`LMonoTy.toGotoType` in `LambdaToCProverGOTO.lean`)
handles all concrete types: `bitvec n`, `int`, `bool`, `string`, `real`,
`regex`, `Map k v` (→ GOTO array), and named type constructors (→ struct tags).
The following `LMonoTy` forms are not handled:

- **`.ftvar`** (free type variables): Represented as `LMonoTy.ftvar name`.
  These appear when a polymorphic type (`LTy.forAll ["a"] (.ftvar "a")`) has
  not been fully instantiated. After type checking, all types should be
  monomorphized — if a `.ftvar` survives to GOTO translation, it indicates
  that monomorphization was incomplete. CBMC is monomorphic and has no type
  variable concept.

- **Function types** (`.arrow`): Represented as `LMonoTy.tcons "arrow" [argTy, retTy]`
  (or via `LMonoTy.mkArrow`). The translation returns an error for this type.
  CBMC has `mathematical_function` for declaring function *symbols* but cannot
  represent function *values* as data (no first-class functions). Programs
  passing functions as arguments must be defunctionalized before GOTO
  translation.

These are inherent limitations of targeting CBMC. Programs using these features
must be monomorphized and defunctionalized before GOTO translation.

#### Unhandled expressions

The expression translation (`LExprT.toGotoExpr` / `LExpr.toGotoExprCtx` in
`LambdaToCProverGOTO.lean`) handles constants, variables, operators, quantifiers,
conditionals, and function application. The following `LExpr` constructor is
not handled:

- **`.abs`** (lambda abstractions): `LExpr.abs m ty body` represents an
  anonymous function `fun (x : ty) => body`. GOTO programs have no concept of
  anonymous functions or closures. To support this, lambdas would need to be
  eliminated before GOTO translation, either by:
  - **Lambda-lifting**: extract each lambda into a named top-level function.
  - **Inlining**: substitute the lambda body at every application site.

  In practice, well-prepared Core programs reaching the GOTO backend should not
  contain raw `.abs` nodes — they should have been eliminated by earlier
  transformations in the pipeline.

### Known Limitations

#### Hardcoded architecture configuration

The CBMC default symbols (`DefaultSymbols.lean`) use `ArchConfig.default`,
which is hardcoded to arm64/macOS/LP64. This means all generated symbol tables
assume 64-bit pointers, 64-bit `long`, little-endian byte order, etc.

To support cross-platform verification (e.g., 32-bit targets, Windows LLP64,
big-endian architectures):

1. Make `ArchConfig` configurable via a CLI flag (e.g., `--arch-config <file>`
   or `--target <triple>`).
2. Thread the `ArchConfig` through `CProverGOTO.wrapSymtab` at each call site
   (in `CoreToCProverGOTO.writeToGotoJson`, `CoreToGOTOPipeline.emitProc`,
   and `StrataMain.laurelAnalyzeToGotoCommand`).
3. Optionally provide preset configurations for common targets (e.g.,
   `ArchConfig.x86_64_linux`, `ArchConfig.arm64_macos`).

Key parameters that vary across platforms:
- `pointerWidth`: 32 on ILP32, 64 on LP64/LLP64
- `longIntWidth`: 32 on LLP64 (Windows), 64 on LP64 (Linux/macOS)
- `endianness`: 1 = little-endian, 2 = big-endian
- `arch`/`os`: string identifiers for the target platform

#### Division by zero and overflow are undefined in GOTO

Core gives every operator a value at every argument: a safe operator equals its
plain operator, and division by zero and overflow have SMT-LIB's values (the
language reference, "Values outside a precondition"). The GOTO translation maps
division and modulus to GOTO's `div` and `mod`, which follow C, where division
by zero is undefined, shifts to C's shifts, where a shift by the width or more
is undefined, and signed operations to C's signed operators, where signed
overflow is undefined. So CBMC need not give these cases Core's values, and a
Core assertion whose proof relies on one (for example `bv8.uDiv(x, 0) == 255`
or `bv8.shl(x, bv{8}(8)) == bv{8}(0)`) can fail under CBMC.

#### DFCC with mathematical integers

CBMC's DFCC instrumentation requires concrete-sized types for assigns clause
targets. The `modifies` clause now emits actual variable types (looked up from
the program's declarations) instead of hardcoded `integer`, which fixes the
"no definite size for lvalue target" error for programs using bounded types.
Programs that genuinely use mathematical integers in `modifies` targets will
still fail, as `integer` has no fixed bit width.

#### Procedure inlining duplicates variable declarations

The `ProcedureInlining` transform does not rename local variables when inlining
a procedure body. If multiple inlined procedures declare a variable with the
same name (e.g., `maybe_except`), the type checker rejects the program with
"Variable ... already in context." This affects `test_function_def_calls` in
the Python pipeline.

## CBMC Version and Patches

The CBMC version the tests run against, and any source patches on top of it,
are recorded in `StrataTest/Backends/CBMC/patches/` (see
`StrataTest/Backends/CBMC/README.md`). The checks currently enabled in the
suites pass on unpatched CBMC 6.11.0; the contracts suite's verdict checks are
skipped (README, "Skipped checks").

Known gaps on CBMC 6.11.0 that no suite covers (also listed under "Skipped
checks" in the README):

- Quantified assertions: CBMC 6.11.0 reports `FAILURE` for a true quantified
  assertion such as `assert forall(x: int) => x + 1 > x`. A false quantified
  assertion also reports `FAILURE`, so the gap is spurious failures, not
  spurious successes. No suite asserts a quantified property.
- Bounds checks on integer-indexed arrays: no suite exercises array indexing,
  so CBMC 6.11.0's behaviour there is untested.

Additionally, quantifier bound variables are emitted wrapped in a `tuple` node
in the GOTO JSON to match CBMC's `binding_exprt` internal structure, which
expects `op0()` to be a tuple containing the variable list.

## Known Issues

### Quantifiers over types unsupported by CBMC's SMT2 backend

CBMC's SMT2 backend cannot encode quantifier bound variables of `string`,
`struct_tag`, `regex`, or `empty` type. String-typed quantifier variables cause
Z3 to hang; struct/regex/empty types have no SMT2 sort mapping for quantifier
variable declarations. Laurel's generated frame postconditions quantify over
`Field`, which maps to `struct_tag`, so heap-writing procedures exercise this
restriction.

For procedures without a `cover`, an axiom with an unsupported universal or
existential binder is omitted with a warning, which is a sound
over-approximation for assertion checking. A procedure with a `cover` cannot
drop either quantifier kind without risking a false witness, so an unsupported
binder in any kept axiom is a translation error. Unsupported binders in
statements, contracts and reached function bodies are also rejected before CBMC
runs, except that a function whose only unsupported construct is a universal
binder may remain uninterpreted for a no-cover assertion route as described
above. On the all-procedures `laurelAnalyzeToGoto` route, the no-cover decision
is program-wide: one `cover` in any emitted procedure, or no procedure at all,
makes every unsupported generated helper a translation error.

### Z3 timeout on complex quantified axioms

Some tests (`test_missing_models`, `test_precondition_verification` in the
Python pipeline) produce axioms with deeply nested integer quantifiers that
cause Z3 to hang indefinitely. These tests are marked SKIP in
`cbmc_expected.txt`.

### #490: DDM parser infinite loop with `modifies` before `ensures`

The DDM parser expects `ensures` clauses before `modifies` clauses. When
`modifies` appears before `ensures` in the source text, the parser enters an
infinite loop instead of reporting a syntax error.

**Workaround:** Always write `ensures` before `modifies`.

**Proper fix:** The DDM parser should either accept clauses in any order
(preferred) or report a clear syntax error when clauses are out of order.
This is a DDM infrastructure issue, not specific to the GOTO backend.
