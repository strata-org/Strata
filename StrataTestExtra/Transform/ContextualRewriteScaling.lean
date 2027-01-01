/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-! ## Contextual rewriting on a value that copies itself

`selfCopyProg k` repeats `r := int.add(r, r)` `k` times and asserts `int.ge(r, r)`. Inlining
each assignment would make the goal a tree of about `2^(k+3)` nodes. The path explorer names
an assigned value larger than `SymExec.defaultNameAbove` nodes (`SymExec.nameValue`), so the goal
stays small, and the `contextualRewrite` phase rewrites it rather than leaving it alone as a goal
with more than `maxTreeSize` nodes (counted in `ContextualRewrite.skippedLarge`).

The test verifies the program with 24 copies under `--vcgen symexec:per-path`, whose default
order runs the phase, using the compiled `strataLaurel` executable, and reads the time of the
`contextualRewrite` phase from `--profile`, keeping the fastest of three runs. A goal left
unnamed would have more than `maxTreeSize` nodes and be skipped, which the pinned count of
skipped goals catches; the 1 s bound catches a rewrite that walks more than the named goal,
without flaking on a loaded host. The test reads the clock, so it runs under `lake test` rather
than `lake build`, where host load could fail the build. -/

namespace Strata.ContextualRewriteScaling

/-- Built by `lake`; listed in `StrataTestMain`'s `needs`. -/
def strataLaurelExe : System.FilePath := ".lake/build/bin/strataLaurel"

/-- `r := int.add(r, r)` repeated `k` times, then an assert. -/
def selfCopyProg (k : Nat) : String := Id.run do
  let mut lines := #["program Core;", "procedure P(x : int, out r : int) {",
    "  assume int.gt(x, 0);", "  r := x;"]
  for _ in [0:k] do
    lines := lines.push "  r := int.add(r, r);"
  lines := lines ++ #["  check [pos]: int.ge(r, r);", "};"]
  return "\n".intercalate lines.toList

/-- The milliseconds `--profile` reports for the `contextualRewrite` phase. -/
def phaseMillis (out : String) : Option Nat := do
  let line ← (out.splitOn "\n").find? (·.contains "[profile] contextualRewrite ")
  let after ← (line.splitOn "total: ")[1]?
  (after.takeWhile Char.isDigit).toString.toNat?

/-- Verifies `src` three times with the flags `flags`, by default under `--vcgen vcgen` with the
    phase on, returning the last run's verdict line, its `ContextualRewrite.skippedLarge`
    statistic line (empty when it skips none), and the fastest `contextualRewrite` time in
    milliseconds. -/
def timedPhase (src : String) (vcgen : String := "symexec")
    (flags : Array String := #["--vcgen", vcgen]) :
    IO (String × String × Nat) := do
  unless ← strataLaurelExe.pathExists do
    throw <| IO.userError s!"{strataLaurelExe} has not been built; run `lake build`."
  let dir ← IO.FS.createTempDir
  let file := dir / "ContextualRewriteScaling.core.st"
  IO.FS.writeFile file src
  let mut best := 0
  let mut verdict := ""
  let mut skipped := ""
  for i in [0:3] do
    let r ← IO.Process.output
      { cmd := strataLaurelExe.toString,
        args := #["verify"] ++ flags ++ #["--profile", file.toString] }
    let some ms := phaseMillis r.stdout
      | IO.FS.removeDirAll dir
        throw <| IO.userError
          s!"no contextualRewrite time (exit {r.exitCode}):\n{r.stdout}\n{r.stderr}"
    let lines := r.stdout.trimAscii.toString.splitOn "\n"
    verdict := lines.getLast?.getD ""
    skipped := (lines.find? (·.contains "ContextualRewrite.skippedLarge")).getD ""
    best := if i == 0 then ms else min best ms
  IO.FS.removeDirAll dir
  return (verdict, skipped, best)

/--
info: All 1 goals passed.
goals skipped as large: none
within the time bound: true
-/
#guard_msgs in
#eval show IO Unit from do
  let (verdict, skipped, ms) ← timedPhase (selfCopyProg 24) (vcgen := "symexec:per-path")
  let skipped := if skipped.isEmpty then "none" else skipped
  IO.println s!"{verdict}\ngoals skipped as large: {skipped}\n\
    within the time bound: {decide (ms < 1000)}"

/-! ## Contextual rewriting on chained joins

`diamondProg k` updates an `IntOpt` value `r` in one branch of each of `k` conditionals and
asserts `IntOpt..isSome(r)` after them, or after each one. Symbolic execution defines a join
symbol after each conditional,
`r_i == ite(b_i, Some(val(r_{i-1}) + val(r_{i-1})), r_{i-1})`, which reads its predecessor three
times, so the definitions expanded into one another grow as `3^i`. The phase
reads through a definition only while the expanded size of what it reads stays within its
allowance, so it gives up on the later goals quickly; the solver proves them. -/

/-- The diamond program with `k` conditionals, asserting `IntOpt..isSome(r)` at the end, or,
    with `each`, after every conditional. -/
def diamondProg (k : Nat) (each : Bool := false) : String := Id.run do
  let bs := ", ".intercalate ((List.range k).map fun i => s!"b{i} : bool")
  let mut lines := #["program Core;", "datatype IntOpt { None(), Some(val: int) };",
    s!"procedure P(i : int, {bs}, out r : IntOpt) \{", "  r := Some(i);"]
  for i in [0:k] do
    lines := lines.push
      s!"  if (b{i}) \{ r := Some(int.add(IntOpt..val(r), IntOpt..val(r))); } else \{ r := r; }"
    if each then lines := lines.push s!"  check [s{i}]: IntOpt..isSome(r);"
  lines := lines ++ #["  check [s]: IntOpt..isSome(r);", "};"]
  return "\n".intercalate lines.toList

/--
info: All 41 goals passed.
within the time bound: true
-/
#guard_msgs in
#eval show IO Unit from do
  let (verdict, _, ms) ← timedPhase (diamondProg 20)
  IO.println s!"{verdict}\nwithin the time bound: {decide (ms < 1000)}"

/--
info: All 61 goals passed.
within the time bound: true
-/
#guard_msgs in
#eval show IO Unit from do
  let (verdict, _, ms) ← timedPhase (diamondProg 20 (each := true))
  IO.println s!"{verdict}\nwithin the time bound: {decide (ms < 1000)}"

/-! ## Contextual rewriting on a long straight-line program under `--vcgen wp`

`straightProg n` declares `n` variables in a row, each followed by an assumption about it and
an assertion of the same fact. The WP phase writes its obligation as a chain of `if *`
statements, one per assertion, each the last statement of the `else` branch of the one before,
so the walk reaches a depth of `n`. The facts grow by one variable at each level; the walk
neither joins nor copies them there, nor forgets anything at a declaration, so its time grows
about linearly with `n`; the 1 s bound catches a walk whose time grows with the square of `n`.
The phase proves every goal. -/

/-- `n` declarations, each followed by an assumption and an assertion of the same fact. -/
def straightProg (n : Nat) : String := Id.run do
  let mut lines := #["program Core;", "procedure P(x : int, y : int) {"]
  for i in [0:n] do
    lines := lines ++ #[s!"  var v{i} : int := int.add(x, {i});",
      s!"  assume int.gt(v{i}, y);", s!"  check [a{i}]: int.gt(v{i}, y);"]
  lines := lines.push "};"
  return "\n".intercalate lines.toList

/--
info: All 2000 goals passed.
within the time bound: true
-/
#guard_msgs in
#eval show IO Unit from do
  let (verdict, _, ms) ← timedPhase (straightProg 2000) (vcgen := "wp")
  IO.println s!"{verdict}\nwithin the time bound: {decide (ms < 1000)}"

/-! ## Contextual rewriting on a control-flow graph of nested loops

The default orders run the phase after VC generation, on structured bodies; the test names the
phases with `--phases` so that it runs on a control-flow graph, before `cfgLoopElim` cuts its
loops and symbolic execution writes the obligations. `nestedLoopsProg n` nests `n` loops, each
header asserting what the entry assumes, so the loops of the header at depth `i` have
`2 * (n - i)` blocks. The phase computes the loops of each header once, from maps it computes
once for the graph, so its time grows with the sum of their sizes, about `n ^ 2` blocks: about
0.2 s at `n = 800`. The 1 s bound catches faster growth, such as work per header that grows
with the whole graph on top of its loops. The phase proves every goal. -/

/-- The phases the test runs: up to `precondElim` as in the default order, the phase, then
    what turns a control-flow graph into obligations, ending as the default order does. -/
def cfgPhases : String :=
  "typeCheck,desugarAsserts,callElim,termCheck,precondElim,contextualRewrite,cfgLoopElim," ++
  "insertLoopInvariantAsserts,loopElim,genOpaqueTypeParams,monomorphizeFunctions,nondetElim," ++
  "symExec,betaReduce,lambdaLift,separateVarNames"

/-- A procedure whose body is a control-flow graph of `n` nested loops. The entry assumes
    `int.gt(k, 0)` and jumps to `h0`. The header `h{i}` asserts `int.gt(k, 0)` and enters the
    loop of `h{i+1}`, or leaves its own loop through `x{i-1}`, the block that ends an iteration
    of the enclosing loop (`done` for the outermost); `x{i}` increments `x` and jumps back to
    `h{i}`. -/
def nestedLoopsProg (n : Nat) : String := Id.run do
  let mut lines := #["program Core;", "procedure P(k : int, out x : int)", "cfg entry {",
    "  entry: { assume [hk]: int.gt(k, 0); x := 0; goto h0; }"]
  for i in [0:n] do
    let inner := if i + 1 < n then s!"h{i+1}" else s!"x{n-1}"
    let out := if i == 0 then "done" else s!"x{i-1}"
    lines := lines ++ #[s!"  h{i}: \{ check [a{i}]: int.gt(k, 0); \
      branch (int.lt(x, k)) goto {inner} else goto {out}; }",
      s!"  x{i}: \{ x := int.add(x, 1); goto h{i}; }"]
  lines := lines ++ #["  done: { return; }", "};"]
  return "\n".intercalate lines.toList

/--
info: All 800 goals passed.
within the time bound: true
-/
#guard_msgs in
#eval show IO Unit from do
  let (verdict, _, ms) ← timedPhase (nestedLoopsProg 800) (flags := #["--phases", cfgPhases])
  IO.println s!"{verdict}\nwithin the time bound: {decide (ms < 1000)}"


/-! ## Contextual rewriting of a long conjunction nested to the left

`conjProg n` assumes `x != 0 && x != 1 && … && x != n-1`, which the parser nests to the left,
and asserts `x != n / 2`. The engine rewrites each right operand under the literals of the
left one, so it takes `i` literals at the `i`-th conjunction: its time grows with `n ^ 2`,
about 0.7 s at `n = 2000`. The 3 s bound catches work that grows with `n ^ 3`, such as
building the literals of each left operand by appending lists. The phase proves the goal. -/

/-- An assumption of `n` disequalities joined by `&&`, and an assertion that follows from it. -/
def conjProg (n : Nat) : String :=
  let conj := " && ".intercalate ((List.range n).map fun i => s!"x != {i}")
  "\n".intercalate ["program Core;", "procedure P(x : int) {", s!"  assume {conj};",
    s!"  check [g]: x != {n / 2};", "};"]

/--
info: All 1 goals passed.
within the time bound: true
-/
#guard_msgs in
#eval show IO Unit from do
  let (verdict, _, ms) ← timedPhase (conjProg 2000) (vcgen := "wp")
  IO.println s!"{verdict}\nwithin the time bound: {decide (ms < 3000)}"

/-! ## Contextual rewriting of a large body

`splitsProg n` is the program of `Examples/CSEPathSplits.core.st` with `n` branches. Under
`--vcgen symexec`, which merges two paths where they meet, the obligation repeats after each
branch the assumptions of the branches inside it, each as a chain of `ite`s, so the
expressions of its body have about `n ^ 3 / 6` nodes in all, over 5 million at `n = 150`.
The walk rewrites every assumption, so the phase walks a body whose expressions have more than
`maxBodySize` nodes with the engine off, and counts it in `ContextualRewrite.skippedLarge`;
rewriting them takes seconds. The 1 s bound catches a walk that rewrites them. Evaluation
proves every goal. -/

/-- The program of `Examples/CSEPathSplits.core.st`, with `n` branches. -/
def splitsProg (n : Nat) : String := Id.run do
  let mut lines := #["program Core;", "procedure Dispatch(x : int, out y : int, out r : int)",
    "spec { ensures [r_is_y]: r == y; }", "{", "  y := x;"]
  for _ in [0:4] do
    lines := lines.push "  y := int.add(int.mul(y, y), y);"
  lines := lines.push "  done: {"
  for i in [0:n] do
    lines := lines.push s!"    if (x == {i}) \{ assume [a{i}]: int.ge(int.add(y, {i}), 0); \
      r := y; check [b{i}]: r == y; exit done; }"
  lines := lines ++ #["    r := y;", "  }", "};"]
  return "\n".intercalate lines.toList

/--
info: All 151 goals passed.
[statistics] ContextualRewrite.skippedLarge: 1
within the time bound: true
-/
#guard_msgs in
#eval show IO Unit from do
  let (verdict, skipped, ms) ← timedPhase (splitsProg 150)
  IO.println s!"{verdict}\n{skipped}\nwithin the time bound: {decide (ms < 1000)}"

end Strata.ContextualRewriteScaling
