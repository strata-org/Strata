/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.Verifier
meta import Strata.SimpleAPI
meta import Strata.Languages.Core.SarifOutput
import StrataDDM.Integration.Lean.HashCommands

meta section

/-!
# Results grouped by the assertion they come from

The verifier reports one line per assertion of its input (`VCResults.groupByOrigin`), tracing
each obligation back through the phases' origin maps. A line passes only if every obligation
traced back to it passed. These tests run each phase that copies or adds assertions:
procedure inlining, the loop-invariant checks and call elimination. Each shows that a failing
copy lands on the line of the assertion it comes from and makes that line fail. The last test
shows that a check a phase generates keeps a line of its own.
-/

namespace Core.OriginGrouping.Tests

open Imperative

/-- The results `verifyProgram` reports for `pgm` under `options`, after `phases` ran on it as
    the front end's phases. -/
private def verifiedWith (pgm : StrataDDM.Program) (phases : List Core.PipelinePhase)
    (options : Core.VerifyOptions) : IO Core.VCResults := do
  let (coreProg, _) := Strata.Core.getProgram pgm
  let prog ← match ← (Strata.Core.runTransforms coreProg phases).toBaseIO with
    | .ok (p, _) => pure p
    | .error e => throw (IO.userError s!"transform failed: {e}")
  EIO.toIO (fun e => IO.Error.userError e)
    (Strata.Core.verifyProgram prog options (externalPhases := phases.map (·.phase)))

/-- The quiet options, verifying `procs` in `checkMode`. -/
private def quietOptions (procs : Option (List String) := none)
    (checkMode : VerificationMode := .deductive) : Core.VerifyOptions :=
  { Core.VerifyOptions.default with
    verbose := .quiet, proceduresToVerify := procs, checkMode := checkMode }

/-- The results `verifyProgram` reports for `pgm` after `phases` ran on it, verifying `procs`. -/
private def verified (pgm : StrataDDM.Program) (phases : List Core.PipelinePhase)
    (procs : Option (List String) := none) (checkMode : VerificationMode := .deductive) :
    IO Core.VCResults :=
  verifiedWith pgm phases (quietOptions procs checkMode)

/-- Results as `<label>: <outcome>` lines. -/
private def showLines (rs : Core.VCResults) (sep : String := "\n") : String :=
  sep.intercalate (rs.toList.map fun r => s!"{r.obligation.label}: {r.formatOutcome}")

/-- The lines `verifyProgram` reports for `pgm` after `phases` ran on it, as
    `<label>: <outcome>`. -/
private def lines (pgm : StrataDDM.Program) (phases : List Core.PipelinePhase)
    (procs : Option (List String) := none) (checkMode : VerificationMode := .deductive) :
    IO String :=
  return showLines (← verified pgm phases procs checkMode)

/-! ## Procedure inlining -/

private def inlinePgm : StrataDDM.Program :=
#strata
program Core;
procedure callee(x : int) {
  check [pos]: int.gt(x, 0);
};
procedure caller() {
  call callee(1);
  call callee(int.neg(1));
};
#end

-- Two inlined copies of `pos`, with different arguments: the second fails, so the one line
-- for `pos` fails.
/--
info:

Obligation $__inline2_pos: failed!

Result obtained during evaluation.
---
info: "pos: ❌ fail (fail on 1 path, pass on 1 path)"
-/
#guard_msgs in
#eval lines inlinePgm [Strata.Core.passInlineAll] (some ["caller"])

-- In bug-finding mode the second copy is always false: the line keeps that definite failure,
-- though the first copy is satisfiable (`VCResult.keepBugFindingFailure`).
/-- info: "pos: ❌ fail" -/
#guard_msgs in
#eval lines inlinePgm [Strata.Core.passInlineAll] (some ["caller"]) (checkMode := .bugFinding)

-- Asking for one inlined copy discharges the other too: the line for `pos` still fails.
/--
info:

Obligation $__inline2_pos: failed!

Result obtained during evaluation.
---
info: "pos: ❌ fail (fail on 1 path, pass on 1 path)"
-/
#guard_msgs in
#eval return showLines (← verifiedWith inlinePgm [Strata.Core.passInlineAll]
  { quietOptions (some ["caller"]) with obligationsToVerify := some ["$__inline1_pos"] })

private def inlinePassPgm : StrataDDM.Program :=
#strata
program Core;
procedure callee(x : int) {
  check [pos]: int.gt(x, 0);
};
procedure caller() {
  call callee(1);
  call callee(2);
};
#end

-- Both copies pass, so the line for `pos` passes.
/-- info: "pos: ✅ pass" -/
#guard_msgs in
#eval lines inlinePassPgm [Strata.Core.passInlineAll] (some ["caller"])

private def inlineLivePgm : StrataDDM.Program :=
#strata
program Core;
procedure callee(x : int) {
  check [live]: x == x;
};
procedure caller(n : int) {
  call callee(n);
  call callee(int.neg(n));
};
#end

-- Verifying every procedure, with coverage asked of each written check: the inlined copies are
-- the front end's phase's, so they ask no line of their own; the callee's assertion has one,
-- which its copies' results join, also under `strictCoverage`.
/-- info: "live: ✅ pass" -/
#guard_msgs in
#eval lines inlineLivePgm [Strata.Core.passInlineAll]
/-- info: "live: ✅ pass" -/
#guard_msgs in
#eval return showLines (← verifiedWith inlineLivePgm [Strata.Core.passInlineAll]
  { quietOptions with strictCoverage := true })
/-- info: "live: ✅ pass" -/
#guard_msgs in
#eval return showLines (← verifiedWith inlineLivePgm [Strata.Core.passInlineAll]
  { quietOptions with strictCoverage := true, vcgen := .symexec default })

private def coverInlPgm : StrataDDM.Program :=
#strata
program Core;
procedure callee(x : int) {
  cover [c]: int.gt(x, 0);
};
procedure caller() {
  call callee(0);
};
#end

-- A cover's inlined copy keeps a line of its own: merged covers pass when any member is
-- satisfied, so the callee's own cover would hide the copy failing at its call site.
/-- info: "c: ✅ pass\n$__inline1_c: ❌ fail" -/
#guard_msgs in
#eval lines coverInlPgm [Strata.Core.passInlineAll]
/-- info: "c: ✅ satisfiable and reachable from declaration entry\n$__inline1_c: ❌ always false and is reachable from declaration entry" -/
#guard_msgs in
#eval return showLines (← verifiedWith coverInlPgm [Strata.Core.passInlineAll]
  { quietOptions with checkLevel := .full })

private def inlineDeadCopyPgm : StrataDDM.Program :=
#strata
program Core;
procedure callee(x : int) {
  check [pos]: int.gt(x, 0);
};
procedure caller(b : int) {
  call callee(1);
  l: { if (int.gt(b, 0)) { exit l; } else { exit l; } call callee(0); }
};
#end

-- In bug-finding mode an inlined copy that no execution reaches (after an `if` whose branches
-- both exit) gets no line, in every VC generator, and does not fail its callee's line: only the
-- live copy's result is reported.
/--
info: Core.VCGenMode.symbolic: pos: ❓ satisfiable
Core.VCGenMode.wp: pos: ❓ satisfiable
Core.VCGenMode.symexec (Core.MergeMode.never): pos: ❓ satisfiable
Core.VCGenMode.usp: pos: ❓ satisfiable
Core.VCGenMode.uwp: pos: ❓ satisfiable
-/
#guard_msgs in
#eval show IO Unit from do
  for vcgen in [Core.VCGenMode.symbolic, .wp, .symexec .never, .usp, .uwp] do
    let rs ← verifiedWith inlineDeadCopyPgm [Strata.Core.passInlineAll]
      { quietOptions (some ["caller"]) .bugFinding with vcgen := vcgen }
    IO.println s!"{repr vcgen}: {showLines rs ", "}"

-- The line for the inlined copies carries the callee assertion's range, not a call site's.
#guard_msgs (drop info) in
#eval show IO Unit from do
  let (coreProg, _) := Strata.Core.getProgram inlinePgm
  let rs ← verified inlinePgm [Strata.Core.passInlineAll] (some ["caller"])
  let calleeRange := do
    let .proc q _ ← coreProg.decls.find? (fun d => d.name.name == "callee") | none
    let .structured ss _ := q.body | none
    let a ← (Core.Statements.collectAssertIds ss).head?
    Imperative.getFileRange a.md
  let lineRange := rs.toList.head?.bind fun r => Imperative.getFileRange r.obligation.metadata
  unless lineRange.isSome && lineRange == calleeRange do
    throw (IO.userError s!"line range {repr lineRange}, callee assertion's {repr calleeRange}")

/-! ### Where an inlined check was called

A line names an inlined check by the callee's assertion, and lists where its copies were
called (`VCResult.callSites`), shown with models and in SARIF as related locations. The
callee's own result, not inlined, adds no call site. -/

/-- For each line `verifyProgram` reports for `pgm` after inlining, its label, its outcome, how
    many call sites it lists (all distinct, none the line's own range), and its SARIF related
    locations' messages. -/
private def callSiteLines (pgm : StrataDDM.Program) (procs : List String) : IO String := do
  let rs ← verified pgm [Strata.Core.passInlineAll] (some procs)
  -- Every file the results mention, with room for any position in it.
  let fm := Lean.FileMap.ofString (String.ofList (List.replicate 100000 ' '))
  let files : Map Strata.Uri Lean.FileMap := rs.toList.foldl (init := Map.empty) fun m r =>
    (r.callSites ++ (Imperative.getFileRange r.obligation.metadata).toList).foldl
      (fun m fr => m.insert fr.file fm) m
  return "\n".intercalate (rs.toList.map fun r =>
    let own := Imperative.getFileRange r.obligation.metadata
    let ok := r.callSites.eraseDups.length == r.callSites.length &&
      r.callSites.all (some · != own)
    let related := (Core.Sarif.vcResultToSarifResult .deductive files r).relatedLocations.toList.map
      (·.message.text)
    s!"{r.obligation.label}: {r.formatOutcome}; {r.callSites.length} call sites (distinct, not the line's: {ok}); related {related}")

-- Two call sites into the failing callee: the line lists both.
/--
info:

Obligation $__inline2_pos: failed!

Result obtained during evaluation.
---
info: "pos: ❌ fail (fail on 1 path, pass on 1 path); 2 call sites (distinct, not the line's: true); related [call site, call site]"
-/
#guard_msgs in
#eval callSiteLines inlinePgm ["caller"]

-- The callee verified alone: its own failure, with no call site.
/-- info: "pos: ❌ fail; 0 call sites (distinct, not the line's: true); related []" -/
#guard_msgs in
#eval callSiteLines inlinePgm ["callee"]

/-! ## Loop invariants -/

private def loopPgm : StrataDDM.Program :=
#strata
program Core;
procedure count() {
  var i : int;
  i := 0;
  while (int.lt(i, 10))
    invariant int.le(i, 5)
  {
    i := int.add(i, 1);
  }
};
#end

-- The invariant holds on entry and is not proved on maintenance: its one line, for the
-- invariant, does not pass.
/--
info: "insertLoopInvAssert_invariant_loop_0_0: ❓ unknown (pass on 1 path, unknown on 1 path): maintenance"
-/
#guard_msgs in
#eval lines loopPgm []

-- Asking for that line by the label it is reported under discharges both its parts.
/--
info: "insertLoopInvAssert_invariant_loop_0_0: ❓ unknown (pass on 1 path, unknown on 1 path): maintenance"
-/
#guard_msgs in
#eval return showLines (← verifiedWith loopPgm []
  { quietOptions with obligationsToVerify := some ["insertLoopInvAssert_invariant_loop_0_0"] })

-- Asking for one of its parts discharges the other too, so the line is not reported from one part.
/--
info: "insertLoopInvAssert_invariant_loop_0_0: ❓ unknown (pass on 1 path, unknown on 1 path): maintenance"
-/
#guard_msgs in
#eval return showLines (← verifiedWith loopPgm []
  { quietOptions with obligationsToVerify := some ["insertLoopInvAssert_entry_invariant_loop_0_0"] })

/-! ## An assertion the user wrote under a label a phase uses

The loop phase's map recognizes its checks by their labels. An assertion of the input with such a
label is the user's, and keeps its own line under its own label. -/

private def lookalikePgm : StrataDDM.Program :=
#strata
program Core;
procedure p(x : int) {
  check [insertLoopInvAssert_entry_invariant_loop_0_0]: int.ge(x, x);
  check [insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0]: int.gt(x, x);
};
#end

/--
info: "insertLoopInvAssert_entry_invariant_loop_0_0: ✅ pass\ninsertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: ❌ fail"
-/
#guard_msgs in
#eval lines lookalikePgm []

/-! ## Call elimination -/

private def callPgm : StrataDDM.Program :=
#strata
program Core;
procedure callee(x : int)
spec {
  requires [pre]: int.gt(x, 0);
}
{
};
procedure caller() {
  call callee(1);
  call callee(int.neg(1));
};
#end

-- A callee precondition is not an assertion of the input, so each call site checks `pre` on a
-- line of its own: the second fails.
/--
info:

Obligation $__callElimAssert_pre_3: failed!

Result obtained during evaluation.
---
info: "$__callElimAssert_pre_1: ✅ pass\n$__callElimAssert_pre_3: ❌ fail"
-/
#guard_msgs in
#eval lines callPgm []

/-! ## An invariant always false on entry, in bug-finding mode

The entry check of `i >= 5` is always false (`i` starts at 0), while its maintenance check is
satisfiable. The one line for the invariant fails, naming the entry. -/

private def entryFalsePgm : StrataDDM.Program :=
#strata
program Core;
procedure r(out i : int) {
  i := 0;
  while (int.lt(i, 10))
    invariant int.ge(i, 5)
  {
    i := int.add(i, 1);
  }
};
#end

/-- info: "insertLoopInvAssert_invariant_loop_0_0: ❌ fail: entry, maintenance" -/
#guard_msgs in
#eval lines entryFalsePgm [] (checkMode := .bugFinding)

/-! ## An invariant that fails on entry and on maintenance

Each part's result is reported with its own counterexample, under `--models` and in SARIF. -/

private def bothPartsPgm : StrataDDM.Program :=
#strata
program Core;
procedure q(n : int, out i : int) {
  i := n;
  while (int.lt(i, 10))
    invariant i == 0
  {
    i := int.add(i, 1);
  }
};
#end

/-- The obligation blocks `verifyProgram` reports for `pgm` with models shown, and each line's
    SARIF property bag, in a run that writes SARIF under `--cel-mode advisory`, so that the bag
    reports the lift. -/
private def withModels (pgm : StrataDDM.Program) : IO String := do
  let (p, _) := Strata.Core.getProgram pgm
  let rs ← EIO.toIO (fun e => IO.Error.userError e)
    (Strata.Core.verifyProgram p { Core.VerifyOptions.default with
      verbose := .models, celMode := .advisory, outputSarif := true })
  return "\n\n".intercalate (rs.toList.map fun r =>
    s!"{Std.format r}\nSARIF properties: \
      {(Lean.toJson (Core.Sarif.vcResultToSarifResult .deductive {} r).properties).compress}")

/-- info: "Obligation: insertLoopInvAssert_invariant_loop_0_0\nProperty: assert\nResult: ❌ fail: entry, maintenance\n  entry: ❌ fail\n  Model:\n  (n@0, int.neg(1))\n  maintenance: ❓ unknown\n  Model:\n  (i@4, 0) (n@0, 0) \nSARIF properties: {\"counterexampleChain\":[{\"claimFuel\":10000,\"oracle\":[],\"quality\":\"whole-verification-unit\"}],\"counterexampleQuality\":\"whole-verification-unit\",\"counterexampleStatus\":\"genuine\",\"parts\":[{\"counterexample\":\"(n@0, int.neg(1))\",\"outcome\":\"Can be false and is reachable, unknown if always false\",\"part\":\"entry\"},{\"counterexample\":\"(i@4, 0) (n@0, 0) \",\"outcome\":\"Unknown (solver timeout or incomplete)\",\"part\":\"maintenance\"}],\"propertyType\":\"assert\"}" -/
#guard_msgs in
#eval withModels bothPartsPgm

/-! ## Checks precondElim adds

`precondElim` adds a check for a call to a function with a precondition, labeled `…_calls_…`,
and marks it generated: it is reported on a line of its own. An assertion the user writes with
such a label is the user's, and stays on its own line under its own label. -/

private def precondPgm : StrataDDM.Program :=
#strata
program Core;
function f(x : int) : int
  requires int.gt(x, 0);
{ x }
procedure p(y : int) {
  check [r_calls_f_0]: int.gt(y, y);
  check [use]: f(y) == y;
};
#end

/-- info: "r_calls_f_0: ❌ fail\nassert_use_calls_f_0: ❌ fail\nuse: ✅ pass" -/
#guard_msgs in
#eval lines precondPgm []

/-! ## Generated checks -/

/-- Metadata with a source range at `start`. -/
private def rangeMd (start : Nat) : MetaData Core.Expression :=
  #[⟨.label "provenance", .provenance (.loc (.file "") ⟨⟨start⟩, ⟨start + 1⟩⟩)⟩]

/-- A result for the obligation `label` with metadata `md`, passing when `pass`. -/
private def result (label : String) (md : MetaData Core.Expression) (pass : Bool) :
    Core.VCResult :=
  { obligation := { label, property := .assert, assumptions := [],
                    obligation := .true (ExprSourceLoc.synthesized "test"), metadata := md }
    outcome := .ok { satisfiabilityProperty := .unknown none,
                     validityProperty := if pass then .unsat else .sat [] } }

/-! ## One diagnostic for checks with the same message (`mergeSameDisplay`)

A front end can emit one source check as several Core assertions with the same message and
metadata; `mergeSameDisplay` reports them once. In bug-finding mode a satisfiable assertion does
not hide one that is always false, and a cover never joins an assertion. -/

/-- A bug-finding result for the check `label` of kind `property`, whose satisfiability check
    answers `sat` when `satisfiable` and `unsat` otherwise. -/
private def bugFindingResult (label : String) (property : Imperative.PropertyType)
    (satisfiable : Bool) : Core.VCResult :=
  { obligation := { label, property, assumptions := [],
                    obligation := .true (ExprSourceLoc.synthesized "test"), metadata := rangeMd 7 }
    outcome := .ok { satisfiabilityProperty := if satisfiable then .sat [] else .unsat,
                     validityProperty := .unknown none }
    checkMode := .bugFinding }

/-- The lines `mergeSameDisplay` reports for `rs`, each with whether it is a bug-finding failure. -/
private def displayLines (rs : Core.VCResults) : String :=
  "\n".intercalate (rs.mergeSameDisplay.toList.map fun r =>
    let kind := if r.obligation.property == .cover then "cover" else "assert"
    s!"{r.obligation.label} ({kind}): definite failure {r.isBugFindingFailure}")

/-- info: "c1 (assert): definite failure true" -/
#guard_msgs in
#eval displayLines #[bugFindingResult "c1" .assert true, bugFindingResult "c1" .assert false]

/-- info: "c1 (assert): definite failure true" -/
#guard_msgs in
#eval displayLines #[bugFindingResult "c1" .assert false, bugFindingResult "c1" .assert true]

/-- info: "c1 (assert): definite failure false\nc1 (cover): definite failure false" -/
#guard_msgs in
#eval displayLines #[bugFindingResult "c1" .assert true, bugFindingResult "c1" .cover true]

-- An inconclusive assertion is not hidden by a satisfiable one either.
/-- info: "c1 (assert): success false" -/
#guard_msgs in
#eval
  let unk : Core.VCResult := { bugFindingResult "c1" .assert true with
    outcome := .ok { satisfiabilityProperty := .unknown none, validityProperty := .unknown none } }
  "\n".intercalate ((Core.VCResults.mergeSameDisplay #[bugFindingResult "c1" .assert true, unk]).toList.map
    fun r => s!"{r.obligation.label} (assert): success {r.isBugFindingSuccess}")

-- Ids that share a label but not their place hash apart, so a hash map keyed by them does not
-- put every check written under one label in one bucket.
#guard
  let at_ (n : Nat) : Imperative.AssertId Core.Expression :=
    ⟨"same", Imperative.MetaData.ofSourceRange (.file "a.core.st") ⟨⟨n⟩, ⟨n + 1⟩⟩⟩
  hash (at_ 1) != hash (at_ 2) && hash (at_ 1) == hash (at_ 1)

-- Nor do ids that share a label and differ only in an expression of their metadata.
#guard
  let with_ (n : Int) : Imperative.AssertId Core.Expression :=
    ⟨"same", #[⟨.label "e", .expr (.const default (.intConst n))⟩]⟩
  hash (with_ 1) != hash (with_ 2) && hash (with_ 1) == hash (with_ 1)

-- Two lines merged into one keep the call sites of both.
#guard
  let site (n : Nat) : Strata.FileRange := ⟨.file "", ⟨⟨n⟩, ⟨n + 1⟩⟩⟩
  let a := { bugFindingResult "c1" .assert true with callSites := [site 1] }
  let b := { bugFindingResult "c1" .assert true with callSites := [site 2] }
  (Core.VCResults.mergeSameDisplay #[a, b]).toList.map (·.callSites.length) == [2]

-- A line merged with a member whose back end failed keeps the error and both call sites.
#guard
  let site (n : Nat) : Strata.FileRange := ⟨.file "", ⟨⟨n⟩, ⟨n + 1⟩⟩⟩
  let a := { bugFindingResult "c1" .assert true with callSites := [site 1] }
  let b := { bugFindingResult "c1" .assert true with callSites := [site 2], outcome := .error (.solverCrash "boom") }
  [Core.VCResult.merge a b, Core.VCResult.merge b a].map (fun r => (r.outcome.isOk, r.callSites.length))
    == [(false, 2), (false, 2)]

-- Results with no source range are not known to be one source check, so each keeps its line.
/-- info: "c1 (assert): definite failure false\nc1 (assert): definite failure true" -/
#guard_msgs in
#eval displayLines #[{ bugFindingResult "c1" .assert true with
    obligation.metadata := #[] }, { bugFindingResult "c1" .assert false with
    obligation.metadata := #[] }]

-- Two assertions the program writes with the same label and metadata share one line; in
-- bug-finding mode an always-false one is not hidden by a satisfiable one.
/-- info: "d (assert): definite failure true" -/
#guard_msgs in
#eval
  let ids : List (Imperative.AssertId Core.Expression) := [⟨"d", rangeMd 7⟩, ⟨"d", rangeMd 7⟩]
  let rs : Core.VCResults := #[bugFindingResult "d" .assert true, bugFindingResult "d" .assert false]
  "\n".intercalate ((rs.groupByOrigin [] ids).toList.map fun r =>
    s!"{r.obligation.label} (assert): definite failure {r.isBugFindingFailure}")

/-- A phase that generates the check `gen`, reported under the user's assertion `a`'s label and
    metadata. -/
private def generatingPhase : Core.AbstractedPhase :=
  { name := "generating",
    origin := some fun b => if b.label == "gen" then .generated ⟨"a", rangeMd 0⟩ else .same }

-- The user's assertion `a` passes; the generated check fails under the same label and
-- metadata. It keeps a line of its own, which fails, and `a`'s line still passes.
/-- info: "a: ✅ pass\na: ❌ fail" -/
#guard_msgs in
#eval
  let rs : Core.VCResults := #[result "a" (rangeMd 0) true, result "gen" (rangeMd 0) false]
  "\n".intercalate ((rs.groupByOrigin [generatingPhase] [⟨"a", rangeMd 0⟩]).toList.map
    fun r => s!"{r.obligation.label}: {r.formatOutcome}")

/-! ## The parts a line names are a message -/

/-- A phase that splits the check `c` into the parts `first` and `second`. -/
private def splittingPhase : Core.AbstractedPhase :=
  { name := "splitting",
    origin := some fun b => if b.label == "c1" || b.label == "c2" then .of ⟨"c", rangeMd 0⟩ else .same,
    partOf := fun l => if l == "c1" then some "first" else if l == "c2" then some "second" else none }

private def splitResults : Core.VCResults :=
  #[result "c1" (rangeMd 0) true, result "c2" (rangeMd 0) false]

-- The line for `c` fails, and names the part that did.
/-- info: "c: ❌ fail (fail on 1 path, pass on 1 path): second" -/
#guard_msgs in
#eval
  "\n".intercalate ((splitResults.groupByOrigin [splittingPhase] [⟨"c", rangeMd 0⟩]).toList.map
    fun r => s!"{r.obligation.label}: {r.formatOutcome}")

-- Clearing the parts and their results leaves each line's verdict unchanged.
#guard
  let ls := splitResults.groupByOrigin [splittingPhase] [⟨"c", rangeMd 0⟩]
  let cleared := ls.map ({ · with failedParts := [], failedPartResults := [] })
  ls.map (·.isSuccess) == cleared.map (·.isSuccess)

/-! ## Grouping in one pass gives the lines the definition by filtering gives

`groupByOrigin` counts the ids once and groups the results in one pass. `byFiltering` below is
the same grouping written as a filter per line; the two give the same lines, in the same order,
with the same members, on the programs above and on results with repeated and generated ids. -/

/-- `groupByOrigin`'s lines, each line's members found by filtering all results. -/
private def byFiltering (phases : List Core.AbstractedPhase)
    (ids : List (Imperative.AssertId Core.Expression)) (rs : Core.VCResults) : Core.VCResults :=
  let keyed := rs.toList.zipIdx.map fun p => (Core.reportedCheck phases ids p, p.1)
  let keys := (keyed.map (·.1)).eraseDups
  (keys.filterMap fun k =>
    match (keyed.filter (·.1 == k)).map (·.2) with
    | [] => none
    | r :: more =>
      let v := more.foldl Core.VCResult.merge r
      some { v with
        obligation := { v.obligation with label := k.assertId.label, metadata := k.assertId.md }
        failedParts := if v.isSuccess then [] else
          Core.failedPartsOf phases ((r :: more).filter (·.assertId != k.assertId))
        failedPartResults := if v.isSuccess then [] else
          Core.failedPartResultsOf phases ((r :: more).filter (·.assertId != k.assertId))
        callSites := Core.callSitesOf k.assertId.md (r :: more) }).toArray

/-- What a line shows: its id, its outcome, its parts and its call sites. -/
private def shown (rs : Core.VCResults) : List String :=
  rs.toList.map fun r =>
    s!"{r.obligation.label}@{repr r.obligation.metadata}: {r.formatOutcome} {r.failedParts} {repr r.callSites}"

private def agree (phases : List Core.AbstractedPhase)
    (ids : List (Imperative.AssertId Core.Expression)) (rs : Core.VCResults) : Bool :=
  shown (rs.groupByOrigin phases ids) == shown (byFiltering phases ids rs)

#guard agree [splittingPhase] [⟨"c", rangeMd 0⟩] splitResults
#guard agree [generatingPhase] [⟨"a", rangeMd 0⟩]
  #[result "a" (rangeMd 0) true, result "gen" (rangeMd 0) false]
-- Repeated ids (`apart`), range-less results, and an id listed twice.
#guard agree [] [⟨"x", {}⟩, ⟨"x", {}⟩, ⟨"y", rangeMd 3⟩]
  #[result "x" {} true, result "y" (rangeMd 3) false, result "x" {} false, result "z" {} true,
    result "y" (rangeMd 3) true, result "z" {} false]

-- A line whose failed member comes after a passed one, and one in the other order.
#guard agree [] [⟨"w", rangeMd 5⟩, ⟨"v", rangeMd 7⟩]
  #[result "w" (rangeMd 5) true, result "v" (rangeMd 7) false, result "w" (rangeMd 5) false,
    result "v" (rangeMd 7) true]
#guard (shown (Core.VCResults.groupByOrigin [] [⟨"w", rangeMd 5⟩]
  #[result "w" (rangeMd 5) true, result "w" (rangeMd 5) false])).all (·.contains '❌')

/-! ## A line fails when any of its results fails, and passes only when all pass

The line of an assertion merges every result reported for it: one that fails makes the line
fail, whatever order the results come in; a line passes only when every result passes; a pass
with an inconclusive result is inconclusive. An assertion with no result has no line, which the
coverage check reports (`OriginCoverageTests`). -/

/-- A result for `label` whose validity check is inconclusive. -/
private def unknownResult (label : String) (md : MetaData Core.Expression) : Core.VCResult :=
  { result label md true with
    outcome := .ok { satisfiabilityProperty := .unknown none, validityProperty := .unknown none } }

private def lineOf (rs : Core.VCResults) : List String :=
  (rs.groupByOrigin [] [⟨"a", rangeMd 0⟩]).toList.map fun r =>
    s!"{r.obligation.label}: {r.formatOutcome}"

/-- info: ["a: ❌ fail (fail on 1 path, pass on 1 path)"] -/
#guard_msgs in #eval lineOf #[result "a" (rangeMd 0) true, result "a" (rangeMd 0) false]
/-- info: ["a: ❌ fail (fail on 1 path, pass on 1 path)"] -/
#guard_msgs in #eval lineOf #[result "a" (rangeMd 0) false, result "a" (rangeMd 0) true]
/-- info: ["a: ✅ pass"] -/
#guard_msgs in #eval lineOf #[result "a" (rangeMd 0) true, result "a" (rangeMd 0) true]
/-- info: ["a: ❓ unknown (pass on 1 path, unknown on 1 path)"] -/
#guard_msgs in #eval lineOf #[result "a" (rangeMd 0) true, unknownResult "a" (rangeMd 0)]
/-- info: ["a: ❓ unknown (pass on 1 path, unknown on 1 path)"] -/
#guard_msgs in #eval lineOf #[unknownResult "a" (rangeMd 0), result "a" (rangeMd 0) true]
/-- info: [] -/
#guard_msgs in #eval lineOf #[]

/-! ## An assertion a phase removed reads proved

A phase that removes an assertion declares it (`AbstractedPhase.dropped`), and the verifier
reports it from that entry (`droppedResult`), as proved: the phase's preservation theorem, where
it has one, covers the assertions it removes, and otherwise the removal is trusted as the phase's
kept assertions are. When another result of the same assertion fails, the line fails: the removal
does not hide it. -/

/-- info: ["d: ✅ pass"] -/
#guard_msgs in
#eval (Core.VCResults.groupByOrigin [] [⟨"d", rangeMd 4⟩]
    #[Core.droppedResult ⟨"d", rangeMd 4⟩]).toList.map fun r =>
  s!"{r.obligation.label}: {r.formatOutcome}"

/-- info: ["d: ❌ fail (fail on 1 path, pass on 1 path)"] -/
#guard_msgs in
#eval (Core.VCResults.groupByOrigin [] [⟨"d", rangeMd 4⟩]
    #[result "d" (rangeMd 4) false, Core.droppedResult ⟨"d", rangeMd 4⟩]).toList.map fun r =>
  s!"{r.obligation.label}: {r.formatOutcome}"
-- A removed assertion's entry gives it a result, so coverage holds.
#guard Core.VCResults.coversOrigins [] [⟨"d", rangeMd 4⟩] #[Core.droppedResult ⟨"d", rangeMd 4⟩]

/-! ## A marked written check and its unmarked twin keep separate lines

`b` carries `MetaData.onlyCheck`, and `L` is `b` without it. Both are written, so they name the
same check (`AssertId.sameCheck`), and neither result may be filed on the other's line: each gets
a line of its own. A pass of `b` never makes `L` pass. -/

private def markedMd : MetaData Core.Expression :=
  (rangeMd 6).pushElem Imperative.MetaData.onlyCheck (.switch true)

private def twins : List (Imperative.AssertId Core.Expression) :=
  [⟨"t", markedMd⟩, ⟨"t", rangeMd 6⟩]

/-- info: ["t: ✅ pass", "t: ❌ fail"] -/
#guard_msgs in
#eval (Core.VCResults.groupByOrigin [] twins
    #[result "t" markedMd true, result "t" (rangeMd 6) false]).toList.map fun r =>
  s!"{r.obligation.label}: {r.formatOutcome}"
#guard agree [] twins #[result "t" markedMd true, result "t" (rangeMd 6) false]
-- `L` has no result: it is a missing check, so it gets an unknown line, and `b`'s pass does not
-- cover it.
#guard Core.VCResults.missingChecks [] twins #[result "t" markedMd true] == [⟨"t", rangeMd 6⟩]
#guard !Core.VCResults.coversOrigins [] twins #[result "t" markedMd true]
/-- info: ["t: ✅ pass", "t: ❓ unknown"] -/
#guard_msgs in
#eval (Core.VCResults.groupByOrigin [] twins
    #[result "t" markedMd true, Core.unknownResultFor ⟨"t", rangeMd 6⟩]).toList.map fun r =>
  s!"{r.obligation.label}: {r.formatOutcome}"

-- Without a source range, the unmarked twin's results on two paths, one passing and one
-- failing, are one line, which fails: a written id keeps one line for all its results.
private def twinsNoRange : List (Imperative.AssertId Core.Expression) :=
  [⟨"u", #[⟨Imperative.MetaData.onlyCheck, .switch true⟩]⟩, ⟨"u", {}⟩]
/-- info: ["u: ❌ fail (fail on 1 path, pass on 1 path)"] -/
#guard_msgs in
#eval (Core.VCResults.groupByOrigin [] twinsNoRange
    #[result "u" {} true, result "u" {} false]).toList.map fun r =>
  s!"{r.obligation.label}: {r.formatOutcome}"
#guard agree [] twinsNoRange #[result "u" {} true, result "u" {} false]

-- Two covers written with one id: merging covers passes when either is satisfied, so they keep
-- a line per result, and the unsatisfiable one still reads fail.
private def coverResult (pass : Bool) : Core.VCResult :=
  { obligation := { label := "k", property := .cover, assumptions := [],
                    obligation := .true (ExprSourceLoc.synthesized "test"), metadata := rangeMd 8 }
    outcome := .ok { satisfiabilityProperty := if pass then .sat [] else .unsat,
                     validityProperty := if pass then .unsat else .sat [] } }
/-- info: ["k: ❌ fail", "k: ✅ pass"] -/
#guard_msgs in
#eval (Core.VCResults.groupByOrigin [] [⟨"k", rangeMd 8⟩, ⟨"k", rangeMd 8⟩]
    #[coverResult false, coverResult true]).toList.map fun r =>
  s!"{r.obligation.label}: {r.formatOutcome}"

#guard agree [] [⟨"k", rangeMd 8⟩, ⟨"k", rangeMd 8⟩] #[coverResult false, coverResult true]
-- A cover written once, beside its marked twin, keeps its paths on one line: one cover passes when
-- any path is satisfied.
private def coverTwins : List (Imperative.AssertId Core.Expression) :=
  [⟨"k", (rangeMd 8).pushElem Imperative.MetaData.onlyCheck (.switch true)⟩, ⟨"k", rangeMd 8⟩]
/-- info: ["k: ✅ pass (fail on 1 path, pass on 1 path)"] -/
#guard_msgs in
#eval (Core.VCResults.groupByOrigin [] coverTwins #[coverResult false, coverResult true]).toList.map
  fun r => s!"{r.obligation.label}: {r.formatOutcome}"
#guard agree [] coverTwins #[coverResult false, coverResult true]

/-! ## Two written checks with one id

A program can write two checks with the same label and metadata (a front end that repeats a
check at one location). One id then stands for both, so the coverage check is skipped for it, and
its line merges the results of both copies: it fails when either fails, so a pass of one copy
never stands for the other.
Such a program is outside the premise of the deductive-verification theorem, which assumes
distinct ids; it is reported as it is. -/

private def twice : List (Imperative.AssertId Core.Expression) := [⟨"d", rangeMd 4⟩, ⟨"d", rangeMd 4⟩]

/-- info: ["d: ❌ fail (fail on 1 path, pass on 1 path)"] -/
#guard_msgs in
#eval (Core.VCResults.groupByOrigin [] twice
    #[result "d" (rangeMd 4) true, result "d" (rangeMd 4) false]).toList.map fun r =>
  s!"{r.obligation.label}: {r.formatOutcome}"
#guard Core.VCResults.coversOrigins [] twice
  #[result "d" (rangeMd 4) true, result "d" (rangeMd 4) false]

-- The programs above, verified, before grouping.
#guard_msgs (drop info) in
#eval show IO Unit from do
  for (pgm, phases, procs) in [(inlinePgm, [Strata.Core.passInlineAll], some ["caller"]),
      (inlinePgm, [Strata.Core.passInlineAll], some ["caller", "callee"]),
      (loopPgm, [], none), (callPgm, [], none), (bothPartsPgm, [], none)] do
    let (coreProg, _) := Strata.Core.getProgram pgm
    let prog ← match ← (Strata.Core.runTransforms coreProg phases).toBaseIO with
      | .ok (p, _) => pure p
      | .error e => throw (IO.userError s!"transform failed: {e}")
    -- The results before grouping are the grouped run's members, so regroup the lines of a run
    -- whose phases have no origin map: each line is then its own member.
    let rs ← EIO.toIO (fun e => IO.Error.userError e)
      (Strata.Core.verifyProgram prog
        { Core.VerifyOptions.default with verbose := .quiet, proceduresToVerify := procs }
        (externalPhases := phases.map (·.phase)))
    let ids := (Core.writtenCheckIds prog).map fun (l, md) => ⟨l, md⟩
    unless agree (phases.map (·.phase)) ids rs do
      throw (IO.userError "groupByOrigin and the filtering definition disagree")

/-! ## Unreachable assertions in bug-finding mode

In a bug-finding mode an unreachable assertion is dead code: its line reads as failing, and the
run counts it as not passed (`VCResult.passes`). Deductive modes count it as passed (it holds
vacuously). -/

private def deadCallSitePgm : StrataDDM.Program :=
#strata
program Core;
procedure callee(x : int) {
  check [pos]: int.gt(x, 0);
};
procedure caller(y : int) {
  call callee(y);
  assume [dead]: false;
  call callee(1);
};
procedure lone() {
  assume [dead]: false;
  check [d]: true;
};
procedure holdsW(y : int) {
  assume [ypos]: int.gt(y, 0);
  check [w]: int.gt(y, 0);
};
procedure twice(y : int) {
  assume [ypos]: int.gt(y, 0);
  check [t]: int.gt(y, 0);
  check [t]: int.gt(y, 1);
};
procedure holds() {
  call callee(5);
  assume [dead]: false;
  call callee(1);
};
procedure split(y : int) {
  assume [ypos]: int.gt(y, 0);
  if (int.gt(y, 0)) { assume [t]: true; } else { }
  check [x]: int.gt(y, 0);
};
#end

-- Inlined, `pos` has a copy at `callee(y)`, which can be false, and a copy at `callee(1)` on a
-- dead path. The line reports the dead call site, and the run counts the line as not passed.
/--
info: "pos: ❌ fail (❗unreachable in this context), passes false"
-/
#guard_msgs in
#eval do
  let rs ← verifiedWith deadCallSitePgm [Strata.Core.passInlineAll]
    { quietOptions (some ["caller"]) .bugFinding with checkLevel := .full }
  return ", ".intercalate (rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.obligation.label}: {r.formatOutcome}, passes {r.passes}")

-- A call site on a dead path is a finding even when the reached call site holds: an assertion
-- that encodes an API's requirements must not be called where no execution goes.
/-- info: "pos: ❌ fail (❗unreachable in this context), passes false" -/
#guard_msgs in
#eval do
  let rs ← verifiedWith deadCallSitePgm [Strata.Core.passInlineAll]
    { quietOptions (some ["holds"]) .bugFinding with checkLevel := .full }
  return ", ".intercalate (rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.obligation.label}: {r.formatOutcome}, passes {r.passes}")

-- One written assertion that path splitting checks on a reachable path and on a dead one is not a
-- finding: its paths are merged, and the reached path holds.
/-- info: "x: ✅ always true and is reachable from declaration entry, passes true" -/
#guard_msgs in
#eval do
  let rs ← verifiedWith deadCallSitePgm []
    { quietOptions (some ["split"]) .bugFinding with checkLevel := .full }
  return ", ".intercalate (rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.obligation.label}: {r.formatOutcome}, passes {r.passes}")

-- A lone unreachable assertion, in each of the four check modes.
/--
info: "bugFinding: passes false\nbugFindingAssumingCompleteSpec: passes false\ndeductive: passes true\ndeductiveAssumingSatisfiablePaths: passes true"
-/
#guard_msgs in
#eval do
  let modes : List Core.VerificationMode :=
    [.bugFinding, .bugFindingAssumingCompleteSpec, .deductive, .deductiveAssumingSatisfiablePaths]
  let mut out := #[]
  for mode in modes do
    let rs ← verifiedWith deadCallSitePgm []
      { quietOptions (some ["lone"]) mode with checkLevel := .full }
    for r in rs do out := out.push s!"{mode}: passes {r.passes}"
  return "\n".intercalate out.toList

-- Under `stopOnFirstError`, the stop is decided on each path's result, so an unreachable assertion
-- does not stop a bug-finding run: it may be one dead path of a check another path reaches
-- (`VCResult.stopsRun`). It still counts as not passed (above).
#guard
  let dead : Core.VCResult := { bugFindingResult "d" .assert false with
    outcome := .ok { satisfiabilityProperty := .unsat, validityProperty := .unsat } }
  !dead.stopsRun && !dead.passes

private def perPathPgm : StrataDDM.Program :=
#strata
program Core;
procedure split4(y : int) {
  var a : int;
  assume [ygt5]: int.gt(y, 5);
  if (int.lt(y, 1)) { a := 2; } else { a := 1; }
  check [x4]: int.gt(y, 3);
  check [z4]: int.ge(y, 2);
};
procedure later(y : int) {
  assume [ypos]: int.gt(y, 0);
  check [w]: int.gt(y, 0);
};
procedure three(y : int) {
  var a : int;
  assume [ypos]: int.gt(y, 0);
  if (int.lt(y, 0)) { a := 0; } else { if (int.lt(y, 5)) { a := 1; } else { a := 2; } }
  check [q]: int.gt(y, 3);
};
procedure pf(y : int) {
  var a : int;
  if (int.gt(y, 0)) { a := 1; } else { a := 0; }
  check [m]: int.gt(a, 0);
};
procedure dbody() {
  var i : int;
  i := 0;
  while (int.lt(i, 10))
    invariant int.le(i, 10)
  {
    assume [dead]: false;
    i := int.add(i, 1);
  }
};
procedure dl() {
  var k : int;
  k := 0;
  assume [nope]: false;
  while (int.lt(k, 3))
    invariant int.le(k, 3)
  {
    k := int.add(k, 1);
  }
};
#end

-- Symbolic execution that keeps each path (`symexec .never`) checks `x4` and `z4` on a reachable
-- path and on a dead one. The paths of one written assertion are merged, so in bug-finding mode
-- each line passes, and under `stopOnFirstError` the run checks every goal.
/--
info: "stop false: x4 passes true, z4 passes true, w passes true\nstop true: x4 passes true, z4 passes true, w passes true"
-/
#guard_msgs in
#eval do
  let mut out := #[]
  for stop in [false, true] do
    let rs ← verifiedWith perPathPgm []
      { quietOptions (some ["split4", "later"]) .bugFinding with
        checkLevel := .full, stopOnFirstError := stop, vcgen := .symexec .never }
    out := out.push (s!"stop {stop}: " ++ ", ".intercalate (rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} passes {r.passes}"))
  return "\n".intercalate out.toList

-- Merging the paths of one check does not hide a reached path that can be false: `q` has a dead
-- path, a path where it can be false (`y = 1`) and one where it holds, and the line does not
-- pass in either bug-finding mode, with symbolic execution per path or merged, nor with the
-- default VC generator.
/-- info: "q passes false: 6 of 6" -/
#guard_msgs in
#eval do
  let mut fails := 0
  let mut n := 0
  for mode in [Core.VerificationMode.bugFinding, .bugFindingAssumingCompleteSpec] do
    for vcgen in [Core.VCGenMode.symexec .never, .symexec .always, .wp] do
      let rs ← verifiedWith perPathPgm []
        { quietOptions (some ["three"]) mode with checkLevel := .full, vcgen := vcgen }
      n := n + 1
      if rs.size == 1 && rs.toList.all (fun (r : Core.VCResult) =>
          r.obligation.label == "q" && !r.passes) then fails := fails + 1
  return s!"q passes false: {fails} of {n}"

-- A loop whose body always ends in `assume false`: only the invariant's maintenance is
-- unreachable, and the line names it and counts as not passed.
/-- info: "❌ fail (❗unreachable in this context): maintenance, passes false" -/
#guard_msgs in
#eval do
  let rs ← verifiedWith perPathPgm []
    { quietOptions (some ["dbody"]) .bugFinding with checkLevel := .full }
  return ", ".intercalate (rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.formatOutcome}, passes {r.passes}")

-- A reached path on which an assertion is always false stays a definite failure under symbolic
-- execution per path: only a path no execution takes is merged into the others.
/-- info: "m: ❌ always false and is reachable from declaration entry, definite failure true" -/
#guard_msgs in
#eval do
  let rs ← verifiedWith perPathPgm []
    { quietOptions (some ["pf"]) .bugFinding with checkLevel := .full, vcgen := .symexec .never }
  return ", ".intercalate (rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.obligation.label}: {r.formatOutcome}, definite failure {r.isBugFindingFailure}")

-- A loop invariant on a dead path: the line reads as unreachable, names the parts that do not
-- pass, and counts as not passed.
/-- info: "❌ fail (❗unreachable in this context): entry, maintenance, passes false" -/
#guard_msgs in
#eval do
  let rs ← verifiedWith perPathPgm []
    { quietOptions (some ["dl"]) .bugFinding with checkLevel := .full }
  return ", ".intercalate (rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.formatOutcome}, passes {r.passes}")

-- A lone unreachable assertion still reads as unreachable and counts as not passed, with and
-- without `stopOnFirstError`; the run goes on past it to the next goal.
/--
info: "stop false: d ❌ fail (❗unreachable in this context) passes false, w passes true\nstop true: d ❌ fail (❗unreachable in this context) passes false, w passes true"
-/
#guard_msgs in
#eval do
  let mut out := #[]
  for stop in [false, true] do
    let rs ← verifiedWith deadCallSitePgm []
      { quietOptions (some ["lone", "holdsW"]) .bugFinding with
        checkLevel := .full, stopOnFirstError := stop }
    out := out.push (s!"stop {stop}: " ++ ", ".intercalate (rs.toList.map fun (r : Core.VCResult) =>
      if r.obligation.label == "d" then s!"d {r.formatOutcome} passes {r.passes}"
      else s!"{r.obligation.label} passes {r.passes}"))
  return "\n".intercalate out.toList

-- The paths of one check merge, but two checks written with the same label stay apart: in
-- `twice`, the first `t` holds and the second can fail, and under per-path symbolic execution
-- each keeps a line of its own, the second failing.
/-- info: "t: passes true, t: passes false" -/
#guard_msgs in
#eval do
  let rs ← verifiedWith deadCallSitePgm []
    { quietOptions (some ["twice"]) .bugFinding with checkLevel := .full, vcgen := .symexec .never }
  return ", ".intercalate (rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.obligation.label}: passes {r.passes}")

end Core.OriginGrouping.Tests

end
