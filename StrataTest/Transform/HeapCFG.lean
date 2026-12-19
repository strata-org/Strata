/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Cli.CoreCommands
meta import StrataTest.Transform.FixtureLoader
meta import StrataTest.Transform.TestSupport
meta import Strata.Languages.Core
meta import Strata.Languages.Core.HeapWellFormed
meta import Strata.Transform.HeapLowering.Hosted
meta import Strata.Transform.HeapLowering.PerField
meta import Strata.Transform.CFGLoopElim
import StrataDDM.Integration.Lean.HashCommands

/-! # Heap programs with CFG bodies, end to end

`CounterFixtures/CFGLoop.core.st` exercises branches, allocation, nondeterministic jumps
and loops in the concrete source under symbolic execution. The structural checks below
also exercise the optional per-field split against the same fixture. -/

meta section

open StrataTest.CounterFixtures (fixture)
open StrataTest.TestSupport (phaseOn printResults notHeapNew)

open Strata Core Core.Heap

private def opts : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with
    heapApi := true, useArrayTheory := true, vcgen := .symexec .never }

private def bugOpts : Core.VerifyOptions := { opts with checkMode := .bugFinding }


/-- The verdicts of the fixture's goals other than `Heap.new`'s, under `o`, restricted
    to the procedures `procs` (`printResults`). -/
private def verdicts (procs : List String) (o : Core.VerifyOptions := opts) : IO Unit := do
  let p ← fixture "CFGLoop"
  printResults p { o with proceduresToVerify := some procs } (keep := notHeapNew)

/-! ## The pass case: the diamond and the kept loop -/

/--
info: resetNonNeg: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts ["Reset"]

-- The loop cut checks the user's invariant on entry and maintenance.
/--
info: $__cfgLoopElimAssert_entry_head_0: ✅ pass
$__cfgLoopElimAssert_maintain_head_body_0: ✅ pass
bumpNonNeg: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts ["BumpLoop"]

-- The CFG block calls the concrete allocator.
/--
info: countZero: ✅ pass
freshAlloc: ✅ pass
freshTag: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts ["Fresh"]

-- Core hoists the translator's nondeterministic choice to a fresh entry.
/--
info: $__cfgLoopElimAssert_entry_head_0: ✅ pass
$__cfgLoopElimAssert_maintain_head_body_0: ✅ pass
ndNonNeg: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts ["NondetBump"]

/-! ## The fail cases: a broken back edge, and a failure off the cut

The maintenance assertion is inconclusive at the loop cut. `WrongInit` stores 1
and asserts 0 before the cut. With the raw allocated set both modes find that
counterexample, allocation precondition or not. -/

/--
info: $__cfgLoopElimAssert_entry_head_0: ✅ pass
$__cfgLoopElimAssert_maintain_head_body_0: ❓ unknown
dropNonNeg: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts ["DropLoop"]

-- The maintenance check sits past the cut's labelled `assume` (its path runs through
-- the pre-header), so even bug-finding reports it unknown rather than definite: the
-- failing state is an arbitrary iteration's, not necessarily a reached one.
/--
info: $__cfgLoopElimAssert_entry_head_0: ❓ satisfiable
$__cfgLoopElimAssert_maintain_head_body_0: ❓ unknown
dropNonNeg: ❓ unknown
-/
#guard_msgs (whitespace := lax) in
#eval verdicts ["DropLoop"] bugOpts

/--
info: initZero: ❌ fail
$__cfgLoopElimAssert_entry_head_0: ✅ pass
$__cfgLoopElimAssert_maintain_head_body_0: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts ["WrongInit"]

/--
info: initZero: ❌ fail
$__cfgLoopElimAssert_entry_head_0: ❓ satisfiable
$__cfgLoopElimAssert_maintain_head_body_0: ❓ unknown
-/
#guard_msgs (whitespace := lax) in
#eval verdicts ["WrongInit"] bugOpts

-- The original precondition is the only difference. The same CFG, field writes
-- and pre-cut assertion still yield a concrete failure without quantified liveness.
#eval show IO Unit from do
  let p ← fixture "CFGLoop"
  let control := { p with decls := p.decls.map fun d => match d with
    | .proc q md => if q.header.name.name == "WrongInit" then
        let preconditions := q.spec.preconditions.filter (·.1 != "oAlloc")
        .proc { q with spec := {q.spec with preconditions} } md else d
    | _ => d }
  let rs ← (Strata.Core.verifyProgram control
    { opts with proceduresToVerify := some ["WrongInit"] }).toIO IO.userError
  let (vc, raw) ← StrataTest.CounterFixtures.rawValidity rs "initZero" "WrongInit without oAlloc"
  unless vc.isFailure && raw.result.isSat do throw (IO.userError s!"initZero: {vc.formatOutcome}")

private def withHeapApi := StrataTest.CounterFixtures.textClient "heapCFG"

/-- Both layouts use a Boolean table for every admitted footprint. -/
private def checkConcreteFootprints (client : String) : IO Unit := do
  let input ← withHeapApi client
  let elaborated ← IO.ofExcept ((Heap.Concrete.elaborate input).mapError (·.message))
  let split ← IO.ofExcept (StrataTest.TestSupport.phaseOn Strata.Core.passPerFieldModel elaborated)
  for out in [elaborated, split.2] do
    let _ ← IO.ofExcept ((Core.typeCheck opts out).mapError (·.message))
    let dataMask := out.decls.any fun d => d.name.name == "Locs" && (d matches .type (.data ..) _)
    let read := out.decls.findSome? fun d => d.getFunc?.bind fun f =>
      if f.name.name == "Locs.mem" then f.body else none
    let readsMask := read.any fun e => match e with
      | .app _ (.app _ (.app _ (.op _ n _) _) _) _ => n.name == "Locs..bits!"
      | _ => false
    let axioms := (out.decls.filterMap Decl.getAxiom?).map (·.name)
    unless dataMask && readsMask &&
        !axioms.any (fun n => n.startsWith "Locs." || n.startsWith "$__heap.Alloc.mem_") do
      throw (IO.userError s!"expected concrete footprint membership, got axioms {axioms}")

#eval checkConcreteFootprints "
const C.f : Field int;
procedure mask(inout h : Heap, A : Locs, r : Ref)
spec { ensures [frame]: Heap.onlyModifies(old h, h, A); }
cfg entry {
  entry: { branch (Locs.mem(A,r,Field.id(C.f))) goto yes else goto no; }
  yes: { check [membership]: Locs.mem(A,r,Field.id(C.f)); return; }
  no: { return; }
};"

-- Saving a constructed footprint or comparing its members needs no footprint input.
#eval checkConcreteFootprints "
const n : int;
axiom [positive]: int.gt(n,0);
function mask(h : Heap) : Locs { Locs.unallocated(h) }
procedure save(h : Heap) {
  var saved : Locs := mask(h);
  check [same]: saved == Locs.unallocated(h);
};"

/-- Branches and CFG back edges allocate independently. Every generated declaration
    is unique and the cyclic block havocs the result reference on every visit. -/
private def checkFreshTemporaries : IO Unit := do
  let input ← withHeapApi "
    const T : Tag;
    procedure branches(inout h : Heap, c : bool, out r : Ref) {
      if (c) { call Heap.new(inout h,T,out r); } else { call Heap.new(inout h,T,out r); }
      call Heap.new(inout h,T,out r);
    };
    procedure cycle(inout h : Heap, c : bool, out r : Ref) cfg head {
      head: { call Heap.new(inout h,T,out r); branch (c) goto head else goto done; }
      done: { return; }
    };
  "
  -- Allocation calls are inlined to a choice and a mark only by the per-field split.
  let elaborated ← IO.ofExcept ((Heap.Concrete.elaborate input).mapError (·.message))
  for out in [(← IO.ofExcept
      (StrataTest.TestSupport.phaseOn Strata.Core.passPerFieldModel elaborated)).2] do
    let _ ← IO.ofExcept ((Core.typeCheck opts out).mapError (·.message))
    let findProc (n : String) :=
      out.decls.findSome? fun d => d.getProc?.filter (·.header.name.name == n)
    let some branches := findProc "branches" | throw (IO.userError "missing branch procedure")
    let vars := (Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command)
      branches.body.statements false).map (·.name)
    let tempPrefix := genName ["new"] ++ NameMangling.monoDelim
    let temps := vars.filter (·.startsWith tempPrefix)
    unless temps.length == 3 && temps.eraseDups == temps do
      throw (IO.userError s!"allocation temporaries {temps}")
    let some cycle := findProc "cycle" | throw (IO.userError "missing cyclic procedure")
    let .cfg g _ := cycle.body | throw (IO.userError "expected CFG")
    let some head := g.blocks.lookup "head" | throw (IO.userError "missing loop header")
    unless g.entry != "head" && !head.cmds.any (· matches .cmd (.init ..)) &&
        head.cmds.any (fun c => match c with
          | .cmd (.set x .nondet _) => x.name == "r"
          | _ => false) do
        throw (IO.userError "cyclic allocation must execute havoc at the original site")

#eval checkFreshTemporaries

/-- Restoring a value from the entry state restores the whole frame, including at an
    arbitrary modular input heap. Each layout must also prove the allocated-ref case. -/
private def checkRestoredField : IO Unit := do
  for guard in ["", "requires [live]: Heap.allocated(h,p);"] do
    let p ← withHeapApi ("const fld : Field int; \
        procedure restore(inout h : Heap, p : Ref, x : int) spec { " ++ guard ++ "
      ensures [unchanged]: Heap.onlyModifies(old h,h,Locs.none());
    } {
      var original : int := Heap.read(h,p,fld);
      h := Heap.write(h,p,fld,x);
      h := Heap.write(h,p,fld,original);
    };")
    -- Array-theory maps, as in the other heap batteries: the per-field layout states
    -- the write-then-restore frame as a store-chain equality, whose proof needs the
    -- extensional (array) encoding; under the axiomatized default that arm reports
    -- unknown (the monolithic arm still passes).
    let o := { Core.VerifyOptions.quiet with heapApi := true, useArrayTheory := true }
    for perField in [false, true] do
      let phases := Strata.Core.corePipelinePhases o
      let phases := if perField then Strata.Core.passPerFieldModel :: phases else phases
      let pipeline ← IO.ofExcept ((Strata.Core.validatePipeline phases).mapError toString)
      let results ← (Core.verifyProgram p o (pipeline := pipeline)).toBaseIO
      match results with
      | .error e => throw (IO.userError e)
      | .ok rs =>
        let goals := rs.filter (·.obligation.label == "unchanged")
        unless goals.size == 1 && goals.all (fun g => g.formatOutcome.startsWith "✅ pass") do
          throw (IO.userError s!"restored field: {goals.map (·.formatOutcome)}")

#eval checkRestoredField
