/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core.SarifOutput
import Strata.Languages.Core
import Strata.MetaVerifier
import StrataTest.Languages.Core.Tests.LiftWorkBudgetTestUtils

/-! # A counterexample `gating` does not confirm

Under `--cel-mode gating` a solver counterexample that the reconstruction gate does not confirm is
reported `unknown` (`VCResult.counterexampleNotConfirmed`). Its verdict line says so, with the
lift's reason when it gives one (`VCResult.notConfirmedText`), and so does its SARIF message, with
`counterexampleStatus` `unknown`, so that it does not read as a solver timeout. The cases:
* `uninterp`: an assertion over an uninterpreted function, whose value the replay cannot
  evaluate from the first check's model; under `gating` the probed second check gives it
  (`Core.Counterexample.ProbeEncode`), so the failure is confirmed: `❌ fail`, `genuine`;
* `mapRead`, confirmed: a failing assertion after a read of a map input the counterexample leaves
  unbound, which gets a constant map as its default, so the replay reads it and fails the
  assertion;
* `fib12`: a replay that runs out of its share of the work budget, whose reason is the budget.
  At a budget of 30,000 steps the lift of `t` replays at 11 linked phases under `wp` and at 8
  under `symbolic`, so each stage gets 30,000 / 12 = 2,500 and 30,000 / 9 = 3,333 steps; the
  reason gives what the lift's own stage starts from after its VC check;
* `noLink`: a phase order with a phase that has no counterexample link (`foldAxioms`), whose
  reason names that phase;
* `noLink` under `emptiedOrder`: the same `foldAxioms` order with `contextualRewrite`, which runs
  after `foldAxioms`, lifting every outcome to the empty one. The lift empties the outcome at
  `contextualRewrite`, before it reaches `foldAxioms`, so the reason names no phase.
* `alwaysFalse`: an always-false assertion beside the front-end phase (`Strata.frontEndPhase`),
  which rejects every model. Under a bug-finding check mode its verdict is the failure the
  satisfiability check shows, which the gate does not lift, so it carries no suffix. -/

namespace Strata.CounterexampleNotConfirmedTest

local instance : _root_.Core.LiftWorkBudget := _root_.Core.testLiftWorkBudget

private def uninterp :=
#strata
program Core;
function f(x : int) : int;
procedure P(x : int) { assert [a]: f(x) == 1; };
#end

private def mapRead :=
#strata
program Core;
procedure P(m : Map int int, x : int) { var y : int := m[0]; assert [t]: x != 7; };
#end

private def fib12 :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(x : int, j : int) {
  assume [jj]: j == 12;
  var r : int := fib(j);
  assert [t]: int.gt(x, 0);
};
#end

/-- For `--cel-mode off` and `gating` and each VC generator, with z3, the verdict line of the
    obligation labelled `label` and, from the run with SARIF output, its SARIF
    `counterexampleStatus` (`-` when it reports none) and message, under the work budget `budget`
    (`VerifyOptions.liftWorkBudget`, in steps). -/
private def run (pgm : StrataDDM.Program) (label : String)
    (budget : Nat := Core.defaultLiftWorkBudget) : IO Unit := do
  for cel in [Core.CELMode.off, .gating] do
    for vcgen in [Core.VCGenMode.symbolic, .wp] do
      let opts : Core.VerifyOptions :=
        { Core.VerifyOptions.quiet with
          vcgen, celMode := cel, solver := "z3", liftWorkBudget := budget }
      let text ← Core.verify pgm (options := opts)
      let sarif ← Core.verify pgm (options := { opts with outputSarif := true })
      for (r, s) in text.toList.zip sarif.toList do
        if r.obligation.label != label then continue
        let sr := Core.Sarif.vcResultToSarifResult .deductive {} s
        IO.println s!"{repr cel} {repr vcgen} {r.obligation.label}: {r.formatOutcome} | \
          {sr.properties.counterexampleStatus.getD "-"} | {sr.message.text}"

/--
info: Core.CELMode.off Core.VCGenMode.symbolic a: ❌ fail | - | Can be false and is reachable, unknown if always false with counterexample: (x@1, 2)
Core.CELMode.off Core.VCGenMode.wp a: ❌ fail | - | Can be false and is reachable, unknown if always false with counterexample: (x@0, 2)
Core.CELMode.gating Core.VCGenMode.symbolic a: ❌ fail | genuine | Can be false and is reachable, unknown if always false with counterexample: (x@1, 2)
Core.CELMode.gating Core.VCGenMode.wp a: ❌ fail | genuine | Can be false and is reachable, unknown if always false with counterexample: (x@0, 2)
-/
#guard_msgs in
#eval run uninterp "a"

/--
info: Core.CELMode.off Core.VCGenMode.symbolic t: ❌ fail | - | Can be false and is reachable, unknown if always false with counterexample: (x@1, 7)
Core.CELMode.off Core.VCGenMode.wp t: ❌ fail | - | Can be false and is reachable, unknown if always false with counterexample: (x@1, 7)
Core.CELMode.gating Core.VCGenMode.symbolic t: ❌ fail | genuine | Can be false and is reachable, unknown if always false with counterexample: (x@1, 7)
Core.CELMode.gating Core.VCGenMode.wp t: ❌ fail | genuine | Can be false and is reachable, unknown if always false with counterexample: (x@1, 7)
-/
#guard_msgs in
#eval run mapRead "t"

/--
info: Core.CELMode.off Core.VCGenMode.symbolic t: ❌ fail | - | Can be false and is reachable, unknown if always false with counterexample: (x@1, 0) (j@1, 12)
Core.CELMode.off Core.VCGenMode.wp t: ❌ fail | - | Can be false and is reachable, unknown if always false with counterexample: (x@0, 0) (j@1, 12)
Core.CELMode.gating Core.VCGenMode.symbolic t: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3333 steps)) | unknown | Unknown (counterexample not confirmed: the replay ran out of its work budget (3333 steps))
Core.CELMode.gating Core.VCGenMode.wp t: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2500 steps)) | unknown | Unknown (counterexample not confirmed: the replay ran out of its work budget (2500 steps))
-/
#guard_msgs in
#eval run fib12 "t" (budget := 30000)

private def noLink :=
#strata
program Core;
procedure P(x : int) { assert [a]: x != 5; cover [c]: x == 7; };
#end

/-- The default `--vcgen wp` order with `foldAxioms`, which has no counterexample link, before
    `betaReduce`. -/
private def foldAxiomsOrder : IO (Core.ValidatedPipeline Core.ProgramFactSet.empty) := do
  let base := Core.corePipelinePhases { Core.VerifyOptions.quiet with vcgen := .wp }
  let i := base.findIdx (Core.phaseName · == "betaReduce")
  match Strata.Core.validatePipeline (base.take i ++ Strata.Core.passFoldAxioms :: base.drop i) with
  | .ok vp => pure vp
  | .error e => throw (IO.userError e)

/-- For `--cel-mode off` and `gating`, under `--vcgen wp` with z3 and the phase order
    `foldAxiomsOrder`, each verdict line and, from the run with SARIF output, its SARIF
    `counterexampleStatus` (`-` when it reports none). -/
private def runNoLink : IO Unit := do
  let p := (Strata.strataProgramToCore noLink).toOption.getD default
  for cel in [Core.CELMode.off, .gating] do
    let opts : Core.VerifyOptions :=
      { Core.VerifyOptions.quiet with vcgen := .wp, celMode := cel, solver := "z3" }
    let verify (o : Core.VerifyOptions) : IO Core.VCResults := do
      match ← (Strata.Core.verifyProgram p o (pipeline := some (← foldAxiomsOrder))).toBaseIO with
      | .ok rs => pure rs
      | .error e => throw (IO.userError e)
    let text ← verify opts
    let sarif ← verify { opts with outputSarif := true }
    for (r, s) in text.toList.zip sarif.toList do
      let sr := Core.Sarif.vcResultToSarifResult .deductive {} s
      IO.println s!"{repr cel} {r.obligation.label}: {r.formatOutcome} | \
        {sr.properties.counterexampleStatus.getD "-"}"

/--
info: Core.CELMode.off a: ❌ fail | -
Core.CELMode.off c: ✅ pass | -
Core.CELMode.gating a: ❓ unknown (counterexample not confirmed: the phase foldAxioms has no counterexample link) | unknown
Core.CELMode.gating c: ❓ unknown (counterexample not confirmed: the phase foldAxioms has no counterexample link) | unknown
-/
#guard_msgs in
#eval runNoLink

/-- `foldAxiomsOrder` with `contextualRewrite` lifting every outcome to the empty one
    (`noLiftCexLink`). -/
private def emptiedOrder : IO (Core.ValidatedPipeline Core.ProgramFactSet.empty) := do
  let base := Core.corePipelinePhases { Core.VerifyOptions.quiet with vcgen := .wp }
  let base := base.map fun q =>
    if Core.phaseName q == "contextualRewrite" then Core.noLiftCexLink q else q
  let i := base.findIdx (Core.phaseName · == "betaReduce")
  match Strata.Core.validatePipeline (base.take i ++ Strata.Core.passFoldAxioms :: base.drop i) with
  | .ok vp => pure vp
  | .error e => throw (IO.userError e)

/-- Under `--cel-mode gating`, `--vcgen wp` with z3 and the phase order `emptiedOrder`, the
    verdict line of the assertion `a`. -/
private def runEmptied : IO Unit := do
  let p := (Strata.strataProgramToCore noLink).toOption.getD default
  let opts : Core.VerifyOptions :=
    { Core.VerifyOptions.quiet with vcgen := .wp, celMode := .gating, solver := "z3" }
  match ← (Strata.Core.verifyProgram p opts (pipeline := some (← emptiedOrder))).toBaseIO with
  | .ok rs =>
    for r in rs.toList do
      if r.obligation.label == "a" then IO.println s!"a: {r.formatOutcome}"
  | .error e => throw (IO.userError e)

/-- info: a: ❓ unknown (counterexample not confirmed) -/
#guard_msgs in
#eval runEmptied
private def alwaysFalse :=
#strata
program Core;
procedure P(y : int) { assert [alwaysFalse]: int.gt(y, y); };
#end

/-- Under `--cel-mode gating` with the front-end phase as an external phase, for each check mode
    and VC generator, with z3, the verdict line and, from the run with SARIF output, its SARIF
    message. -/
private def runAlwaysFalse : IO Unit := do
  let p := (Strata.strataProgramToCore alwaysFalse).toOption.getD default
  for mode in [Core.VerificationMode.bugFinding, .bugFindingAssumingCompleteSpec, .deductive] do
    for vcgen in [Core.VCGenMode.symbolic, .wp] do
      let opts : Core.VerifyOptions := { Core.VerifyOptions.quiet with
        vcgen, checkMode := mode, celMode := Core.CELMode.gating, solver := "z3" }
      let verify (o : Core.VerifyOptions) : IO Core.VCResults := do
        match ← (Strata.Core.verifyProgram p o
            (externalPhases := [Strata.frontEndPhase])).toBaseIO with
        | .ok rs => pure rs
        | .error e => throw (IO.userError e)
      let text ← verify opts
      let sarif ← verify { opts with outputSarif := true }
      for (r, s) in text.toList.zip sarif.toList do
        let sr := Core.Sarif.vcResultToSarifResult mode {} s
        IO.println s!"{mode} {repr vcgen} {r.obligation.label}: {r.formatOutcome} | \
          {sr.message.text}"

/--
info: bugFinding Core.VCGenMode.symbolic alwaysFalse: ❌ fail | Always false if reached, reachability unknown
bugFinding Core.VCGenMode.wp alwaysFalse: ❌ fail | Always false if reached, reachability unknown
bugFindingAssumingCompleteSpec Core.VCGenMode.symbolic alwaysFalse: ❌ fail | Always false if reached, reachability unknown
bugFindingAssumingCompleteSpec Core.VCGenMode.wp alwaysFalse: ❌ fail | Always false if reached, reachability unknown
deductive Core.VCGenMode.symbolic alwaysFalse: ❓ unknown (counterexample not confirmed) | Unknown (counterexample not confirmed)
deductive Core.VCGenMode.wp alwaysFalse: ❓ unknown (counterexample not confirmed) | Unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval runAlwaysFalse

end Strata.CounterexampleNotConfirmedTest
