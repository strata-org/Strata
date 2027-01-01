/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Transform.FixtureLoader

/-! Raw solver checks for footprint union, call frames and fresh allocations. Each
location belongs to either union exactly when it lies in one of its operands.
An opaque allocator can return an object whose map omits the queried key.
Among the pins: decisive verdicts for the footprint laws (FootprintUnion,
FootprintObjects) and AssumedAllocatesExactly's makeAe failure; a kept-reachable check
(unknown accepted) for Account's wrongBalance; never-proved requirements for
false claims solvers leave undecided (EscapedFootprint, FreshObjectMapKey,
OpaqueFrameFreshWrite); the opaque-frame 160-call chains and the checked wrapper
(OpaqueFramePreservation); and RestoreOpaqueField's decisive requirement.
The solver portfolio accepts a decisive response from either solver. -/
open StrataTest.CounterFixtures (fixture concreteFixture verifyLayout layouts layoutName
  rawValidity)

private def checkRawVerdicts (name : String) (labels : List String)
    (layout : Option Core.PipelinePhase)
    (expectSat : Bool) (vcgen : Core.VCGenMode := .symbolic) : IO Unit := do
  let program ← fixture name
  let mut pending := labels
  for solver in ["cvc5", "z3"] do
    -- The Core Z3 prelude disables both options. Restore Z3's defaults so it
    -- runs the same quantifier heuristics as standalone Z3 on the emitted VC.
    let solverOptions :=
      if solver == "z3" then #[("smt.mbqi", "true"), ("auto_config", "true")] else #[]
    let options := { Core.VerifyOptions.quiet with
      solver, solverOptions, solverTimeout := 10, useArrayTheory := true, vcgen }
    let results ← verifyLayout program layout options
    for label in labels do
      let site := s!"{layoutName layout}/{solver}/{label}"
      -- A solver hitting its own timeout leaves this assertion pending for the other solver.
      let some vc := results.find? (·.obligation.label == label)
        | throw (IO.userError s!"{site}: missing assertion")
      if vc.outcome matches .error (.solverTimeout _) then continue
      let (_, answer) ← rawValidity results label site
      match answer.result with
      | .sat _ | .unsat =>
        unless answer.result.isSat == expectSat do
          throw (IO.userError s!"{site}: unexpected raw verdict {repr answer.result}")
        pending := pending.erase label
      | .unknown _ => pure ()
      | .err msg => throw (IO.userError s!"{site}: {msg}")
  unless pending.isEmpty do
    throw (IO.userError s!"{layoutName layout}: neither solver decided {pending}")

#eval show IO Unit from do
  for label in ["acceptedMask", "acceptedResult", "acceptedArgument"] do
    StrataTest.CounterFixtures.checkSourceCounterexample "EscapedFootprint" label

#eval show IO Unit from do
  for layout in layouts do
    checkRawVerdicts "FootprintUnion" ["commutes"] layout (expectSat := false)
    -- A table member appears in `Locs.objs` of that table, and a singleton
    -- `Locs.object` footprint is `Locs.subset` of a union containing it.
    checkRawVerdicts "FootprintObjects" ["memObjs", "bound"] layout (expectSat := false)
  for label in ["optionalKey", "broadOptionalKey"] do
    StrataTest.CounterFixtures.checkSourceCounterexample "FreshObjectMapKey" label
  StrataTest.CounterFixtures.checkSourceCounterexample "Account" "wrongBalance"

-- Checked access preserves the written field and the frame on a live object.
-- Reading or writing through Ref.null violates the call's allocation precondition.
#eval show IO Unit from do
  let p ← fixture "CheckedFieldAccess"
  let options := { Core.VerifyOptions.quiet with
    solver := "z3", solverOptions := #[("smt.mbqi", "true"), ("auto_config", "true")],
    solverTimeout := 10, useArrayTheory := true, vcgen := .symbolic }
  for layout in layouts do
    let live ← verifyLayout p layout { options with
      proceduresToVerify := some ["load", "update", "roundTrip"] }
    for label in ["loaded", "stored", "frame", "sameAllocation", "seven"] do
      let _ ← rawValidity live label (layoutName layout)
    unless live.all (·.isSuccess) do
      throw (IO.userError s!"{layoutName layout}: live access: {live.format}")
    let dead ← verifyLayout p layout { options with
      proceduresToVerify := some ["readDead", "writeDead"] }
    for pre in ["readable", "writable"] do
      let #[vc] := dead.filter (·.obligation.label.startsWith s!"$__callElimAssert_{pre}_")
        | throw (IO.userError s!"expected one call requiring {pre}")
      let (_, answer) ← rawValidity dead vc.obligation.label (layoutName layout)
      unless answer.result.isSat && !vc.isSuccess do
        throw (IO.userError s!"{layoutName layout}: expected a counterexample to {pre} at Ref.null")

-- One caller saves a live non-anchor's value. The other gets a newly live row
-- whose value can have changed from 0 to 1, refuting the claim that it holds 42.
#eval show IO Unit from do
  checkRawVerdicts "OpaqueFramePreservation" ["preserved"] (some Strata.Core.passPerFieldModel)
    (expectSat := false) (vcgen := .symexec .default)
  StrataTest.CounterFixtures.checkSourceCounterexample "OpaqueFrameFreshWrite" "fortyTwo"

-- The frame preserves q's saved value. On the concrete source cvc5 proves the equality
-- and refutes the opposite assertion in bug-finding mode, even when it cannot construct
-- the deductive countermodel.
#eval show IO Unit from do
  let options := { Core.VerifyOptions.quiet with
    solver := "cvc5", solverTimeout := 10, useArrayTheory := true }
  let site := "ObjectCallFrame/perFieldModel/cvc5"
  let p ← concreteFixture "ObjectCallFrame"
  let rs ← verifyLayout p (some Strata.Core.passPerFieldModel) options
  let (_, preserved) ← rawValidity rs "preserved" site
  let (bad, falseClaim) ← rawValidity rs "deliberatelyFalse" site
  unless preserved.result == .unsat && !bad.isSuccess &&
      (falseClaim.result.isSat || (falseClaim.result matches .unknown _)) do
    throw (IO.userError s!"{site}: {rs.format}")
  let bug ← verifyLayout p (some Strata.Core.passPerFieldModel)
    { options with checkMode := .bugFinding }
  unless bug.any (fun r => r.obligation.label == "deliberatelyFalse" && r.isFailure) do
    throw (IO.userError s!"{site}: bug-finding failed to refute the changed-value assertion")

-- `make` returns Ref.null. No execution can meet its contract to allocate that reference.
#eval show IO Unit from do
  let p ← concreteFixture "AssumedAllocatesExactly"
  for layout in layouts do
    for solver in ["cvc5", "z3"] do
      let opts := { Core.VerifyOptions.quiet with
        solver, solverTimeout := 10, useArrayTheory := true, checkMode := .bugFinding,
        proceduresToVerify := some ["Probe.make"] }
      let rs ← verifyLayout p layout opts
      let some vc := rs.find? (·.obligation.label == "makeAe")
        | throw (IO.userError "missing makeAe")
      unless vc.isFailure do
        throw (IO.userError s!"{layoutName layout}/{solver}/makeAe: {vc.formatOutcome}")

-- Remove postconditions from the opaque callee while retaining its written-value guarantee.
private def omitGetPostconditions (p : Core.Program) (names : List String) : Core.Program :=
  { p with decls := p.decls.map fun
    | .proc proc md =>
      if proc.header.name.name == "get" then
        .proc { proc with spec := { proc.spec with
          postconditions := proc.spec.postconditions.filter (!names.contains ·.1) } } md
      else .proc proc md
    | d => d }

-- With only the frame removed, the remaining live-reference guarantee on the concrete
-- allocated set can make the model query unknown. Removing that guarantee too
-- restores SAT on both solvers.
#eval show IO Unit from do
  let p ← concreteFixture "OpaqueFrameFreshWrite"
  for solver in ["z3", "cvc5"] do
    let options := { Core.VerifyOptions.quiet with
      solver, solverTimeout := 10, vcgen := .symexec .default, useArrayTheory := true }
    let site := s!"OpaqueFrameFreshWrite/perFieldModel/{solver}"
    for remove in [["frame"], ["frame", "live"]] do
      let control := omitGetPostconditions p remove
      let (vc, raw) ← rawValidity
        (← verifyLayout control (some Strata.Core.passPerFieldModel) options) "fortyTwo" site
      unless !vc.isSuccess &&
          (raw.result.isSat || (remove == ["frame"] && (raw.result matches .unknown _))) do
        throw (IO.userError s!"{site}: removing {remove} gave {vc.formatOutcome}")

-- Replicate the stable client's call while keeping the wrapper body a single checked call.
private def frameChain (wrapped : Bool) : IO Core.Program := do
  let p ← fixture "OpaqueFramePreservation"
  let callee := if wrapped then "updateFor" else "update"
  let chain := { p with decls := p.decls.map fun
    | .proc proc md => match proc.body with
      | .structured ss origin =>
        if proc.header.name.name != "stable" then .proc proc md else
        let body := ss.flatMap fun s => match s with
          | .cmd (.call "update" tyArgs args callMd) =>
            let pArg := Imperative.CallArg.inArg (P := Core.Expression)
              (.read Core.Heap.heapLoc ⟨"p", ()⟩ none)
            let passed := if wrapped then pArg :: args else args
            let call : Core.Statement := .cmd (.call callee tyArgs passed callMd)
            List.replicate 160 call
          | s => [s]
        .proc { proc with body := .structured body origin } md
      | _ => .proc proc md
    | d => d }
  let some client := Core.Program.Procedure.find? chain ⟨"stable", ()⟩
    | throw (IO.userError "missing opaque-frame client")
  unless client.callSites.map (·.procName) == List.replicate 160 callee do
    throw (IO.userError s!"expected 160 calls to {callee}")
  return chain

-- At each call growth preserves p's liveness, so the frame preserves p.v.
-- Repeating the call can exhaust quantifier instantiation even on this valid assertion.
#eval show IO Unit from do
  let chain ← frameChain false
  let options := { Core.VerifyOptions.quiet with
    solver := "cvc5", solverOptions := #[("rlimit-per", "5000")], solverTimeout := 10,
    vcgen := .symexec .default, useArrayTheory := true,
    obligationsToVerify := some ["preserved"] }
  let (_, answer) ← rawValidity (← verifyLayout chain (some Strata.Core.passPerFieldModel) options)
    "preserved" "opaque-frame call chain"
  match answer.result with
  | .unsat | .unknown _ => pure ()
  | .err msg => unless msg.startsWith "Solver Timeout!" do throw (IO.userError msg)
  | result => throw (IO.userError s!"opaque-frame call chain: {repr result}")

-- Verify every call precondition, the three checked wrapper guarantees, and the final saved read.
#eval show IO Unit from do
  let wrapped ← frameChain true
  for solver in ["z3", "cvc5"] do
    let options := { Core.VerifyOptions.quiet with
      solver, solverTimeout := 10, useArrayTheory := true, vcgen := .symexec .default }
    let results ← verifyLayout wrapped (some Strata.Core.passPerFieldModel) options
    -- 160 calls to updateFor and its own call to update must each establish anchorLive.
    let labels := results.map (·.obligation.label)
    let calls := labels.filter (·.startsWith "$__callElimAssert_anchorLive_")
    let guarantees := ["anchorPreserved", "pPreserved", "valuePreserved", "preserved"]
    unless calls.size == 161 && results.size == calls.size + guarantees.length &&
        guarantees.all (fun label => labels.contains label) do
      throw (IO.userError s!"{solver}/wrapped frame: unexpected obligations {labels}")
    for result in results do
      unless result.isSuccess do
        throw (IO.userError s!"{solver}/{result.obligation.label}: {result.formatOutcome}")

-- The opaque procedure may modify just (p,f), and even there its postcondition preserves
-- the value, so its effective frame is empty. An opaque residual component compared at
-- a declared field would let this call change only the component and generate a false SAT.
#eval show IO Unit from do
  let two ← fixture "RestoreOpaqueField"
  let one := { two with decls := two.decls.filter (·.name.name != "other") }
  for program in [one, two] do
    for layout in layouts do
      for solver in ["z3", "cvc5"] do
        let options :=
          { Core.VerifyOptions.quiet with solver, solverTimeout := 10, useArrayTheory := true }
        let (_, answer) ←
          rawValidity (← verifyLayout program layout options) "restored" "restored field frame"
        unless answer.result matches .unsat do
          throw (IO.userError
            s!"{layoutName layout}/{solver}: expected UNSAT, got {repr answer.result}")
