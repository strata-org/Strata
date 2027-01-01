/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Transform.FixtureLoader
meta import StrataTest.Transform.TestSupport
meta import Strata.Transform.HeapLowering.PerField
meta import Strata.Transform.HeapLowering.ConcretePerField
import StrataDDM.Integration.Lean.HashCommands

/-! # Heap phase facts and the per-field write analysis

Covers: scope and admission facts (ClientAllocationName, HiddenAlloc, the refusal of
CallerDatatypeScope's and ForwardObserver's calls to a later procedure, and both programs
under `migrateDeclOrder`), SMT-encoding pins (the membership table's
native Boolean array next to client maps that follow `--use-array-theory`), the
FrameWriteClosure threading, and the factory and validator gates. Verdict batteries live
in `CounterPipelineBattery`; raw solver checks in `HeapSolverPortfolio`. -/

meta section

open Strata Core Core.Heap
open StrataTest.CounterFixtures StrataTest.TestSupport

-- A call to a procedure declared later is rejected before the heap phases run, so the datatypes
-- and function definitions a callee sees are visible to its callers too.
#eval show IO Unit from do
  for name in ["CallerDatatypeScope", "ForwardObserver"] do
    let p ← fixture name
    match Concrete.elaborate p with
    | .ok _ => throw (IO.userError s!"{name}: elaboration admitted a call to a later procedure")
    | .error msg =>
      unless msg.message.contains "calls procedure 'later', which is declared later" do
        throw (IO.userError s!"{name}: {msg.message}")


-- With `migrateDeclOrder`, the migration runs before the heap elaboration, so both programs type
-- check and verify on the heap route.
/--
info: CallerDatatypeScope: type check ok
distinctColors ✅ pass
ForwardObserver: type check ok
sameObserver ✅ pass
-/
#guard_msgs in
#eval show IO Unit from do
  let options := { VerifyOptions.quiet with heapApi := true, migrateDeclOrder := true }
  for name in ["CallerDatatypeScope", "ForwardObserver"] do
    let p ← fixture name
    match Strata.Core.typeCheck options p with
    | .ok _ => IO.println s!"{name}: type check ok"
    | .error msg => IO.println s!"{name}: {msg.message}"
    let rs ← (Strata.Core.verifyProgram p options).toIO IO.userError
    for r in rs do IO.println s!"{r.obligation.label} {r.formatOutcome}"

-- The routes from a file migrate before the heap elaboration too: `strata verify`
-- (`Strata.Core.verify`), `--type-check` (`Strata.typeCheck`) and `strata transform`
-- (`strataProgramToCore`, then the transform prefix, which type checks).
/--
info: CallerDatatypeScope: verify: distinctColors ✅ pass
CallerDatatypeScope: --type-check: ok
CallerDatatypeScope: transform: ok
ForwardObserver: verify: sameObserver ✅ pass
ForwardObserver: --type-check: ok
ForwardObserver: transform: ok
-/
#guard_msgs in
#eval show IO Unit from do
  let options := { VerifyOptions.quiet with heapApi := true, migrateDeclOrder := true }
  for name in ["CallerDatatypeScope", "ForwardObserver"] do
    let (pgm, ictx) ← parsedFixture name
    let rs ← Strata.Core.verify pgm ictx options
    for r in rs do IO.println s!"{name}: verify: {r.obligation.label} {r.formatOutcome}"
    match Strata.typeCheck ictx pgm options with
    | .ok _ => IO.println s!"{name}: --type-check: ok"
    | .error e => IO.println s!"{name}: --type-check: {e.message}"
    match Strata.strataProgramToCore pgm ictx (heapApi := true) (options := options) with
    | .error msg => IO.println s!"{name}: transform: {msg}"
    | .ok p =>
      match ← (Strata.Core.runTransforms p Strata.Core.transformPrefix).toBaseIO with
      | .ok _ => IO.println s!"{name}: transform: ok"
      | .error e => IO.println s!"{name}: transform: {e}"
/-- The split introduces locals (the tag snapshot) and polymorphic functions (the field
    prelude). A custom pipeline can rely on neither fact after the pass, and the pass
    keeps reserved and generated identifier prefixes. -/
private def checkFacts : IO Unit := do
  let p ← fixture "QuantifiedFootprintCFG"
  let elaborated ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
  let ph := Strata.Core.passPerFieldModel
  let reserved := "$__reserved_"
  let (_, q) ← IO.ofExcept (phaseOn ph (elaborated.addIdentPrefixes [reserved]))
  unless q.knownIdentPrefixes.contains reserved && q.knownIdentPrefixes.contains "$__heap" &&
      q.identPrefixesCovered do
    throw (IO.userError s!"{ph.phase.name}: lost a reserved or generated identifier prefix")
  for fact in [ProgramFact.noInits, .noPolymorphicFunctions] do
    let some check := fact.check? | throw (IO.userError s!"missing checker for {fact.name}")
    unless !check q && !ph.preserves.facts.contains fact do
      throw (IO.userError s!"{ph.phase.name}: unexpected output or contract for {fact.name}")

#eval checkFacts

-- Call elimination checks the stored instantiation against the renamed argument types.
#eval show IO Unit from do
  let p ← fixture "PolymorphicCall"
  for layout in layouts do
    let results ← verifyLayout p layout { VerifyOptions.quiet with vcgen := .symexec .never }
    for label in ["structuredCopy", "graphCopy"] do
      let some goal := results.find? (·.obligation.label == label)
        | throw (IO.userError s!"{layoutName layout}: missing {label}")
      unless goal.isSuccess do
        throw (IO.userError s!"{layoutName layout}/{label}: {goal.formatOutcome}")

-- A caller's SSA-only pipeline admits a split program with no allocation call.
#eval show IO Unit from do
  let raw ← textClient "noAllocator" "procedure P(h : Heap) { check [ok]: true; };"
  let p ← IO.ofExcept ((Concrete.elaborate raw).mapError toString)
  let (_, q) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel p)
  unless q.decls.all (fun d => d.name != heapNewProc.header.name) &&
      ProgramFact.staticSingleAssignment.check?.any (· q) do
    throw (IO.userError "the per-field pass introduced an unused allocator into an SSA client")

/- The heap membership table is a Core `Map Ref bool`, so it follows the `Map`
encoding: one native Boolean array under `--use-array-theory`, the axiomatized
`(Map Ref Bool)` sort otherwise — exactly like the caller's `Map string bool`.
Marking a reference is a `Map` update: one native point store under
`--use-array-theory`, the declared update function otherwise. -/
#eval show IO Unit from do
  let mixed ← fixture "FreshObjectMapKey"
  let alloc ← fixture "AllocationLaws"
  for layout in layouts do
    for useArrayTheory in [false, true] do
      for (program, label) in [(mixed, "optionalKey"), (alloc, "exact")] do
        IO.FS.withTempDir fun dir => do
          let options := { VerifyOptions.quiet with
            useArrayTheory, skipSolver := true,
            alwaysGenerateSMT := true, vcDirectory := some dir.toString,
            obligationsToVerify := some [label] }
          let _ ← verifyLayout program layout options
          let query ← IO.FS.readFile (dir / (label ++ "_0.smt2"))
          -- Pins the representation: one $__heapAlloc datatype whose membership is one
          -- `Map Ref bool` in the mode's encoding (it does not count table-sorted
          -- values in the query).
          let memberSort := if useArrayTheory then "(Array Ref Bool)" else "(Map Ref Bool)"
          unless (query.splitOn
              s!"($__heap.MkAlloc ($__heapAlloc..members {memberSort}))))").length == 2 do
            throw (IO.userError s!"{layoutName layout}/{label}: the membership table must \
              be declared once, as one {memberSort}")
          if label == "exact" then
            if useArrayTheory then
              unless (query.splitOn "(store ").length == 2 do
                throw (IO.userError
                  s!"{layoutName layout}: expected one native allocation point store")
            else
              unless (query.splitOn "|$__mono#update#Ref#bool|").length > 1 do
                throw (IO.userError s!"{layoutName layout}: expected the allocation mark \
                  as a Map update")
          else if query.contains "(Array String Bool)" != useArrayTheory ||
                  query.contains "(Map String Bool)" == useArrayTheory then
            throw (IO.userError s!"{layoutName layout}: unexpected encoding for client map")

/-- `leaf` claims an empty frame and writes in a non-entry CFG block. `middle` calls it
    in a structured conditional, and `outer` calls `middle`. All three need a writable
    `mutated` component even though their contracts say the final heap is unchanged. -/
private def checkThreading : IO Unit := do
  let p ← fixture "FrameWriteClosure"
  let elaborated ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
  let (_, q) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel elaborated)
  for name in ["leaf", "middle", "outer"] do
    let some proc := (HeapInfo.ofDecls q.decls).proc? name
      | throw (IO.userError s!"missing lowered {name}")
    let ins := proc.header.inputs.keys.map (·.name)
    let outs := proc.header.outputs.keys.map (·.name)
    let changed := genName ["h", "Data.mutated"]
    let kept := genName ["h", "Data.untouched"]
    unless ins.contains changed && outs.contains changed && ins.contains kept &&
        !outs.contains kept do
      throw (IO.userError s!"{name}: unexpected lowered inputs {ins} or outputs {outs}")
  let program ← fixture "FrameWriteClosure"
  for solver in ["cvc5", "z3"] do
    let results ← verifyLayout program (some Strata.Core.passPerFieldModel)
      { Core.VerifyOptions.quiet with
        -- Array-theory maps: the expected raw counterexample needs ground tables;
        -- under the axiomatized default the live quantified Map axioms keep both
        -- solvers from answering sat.
        solver, solverTimeout := 10, vcgen := .symexec .never, useArrayTheory := true
        proceduresToVerify := some ["leaf"] }
    let some vc := results.find? (·.obligation.label == "leafFrame")
      | throw (IO.userError s!"{solver}: missing frame check")
    let .ok outcome := vc.outcome | throw (IO.userError s!"{solver}: {vc.formatOutcome}")
    unless outcome.solverLog.flatten.any (fun a => a.phase == "solver.val" &&
        match a.result with | .sat _ => true | _ => false) do
      throw (IO.userError s!"{solver}: missing counterexample on the writing branch")

#eval checkThreading

/- Both layouts prove `bothLive` even when the client defines `Alloc.allocated`.
The false post-allocation control can produce a counterexample or remain inconclusive. -/
#eval show IO Unit from do
  let p ← fixture "ClientAllocationName"
  for layout in layouts do
    let results ← verifyLayout p layout .quiet
    let (success, _) ← rawValidity results "bothLive" (layoutName layout)
    let (control, raw) ← rawValidity results "falseControl" (layoutName layout)
    let correctControl := match raw.result with
      | .sat _ => control.isFailure || control.hasValidityUnknown
      | .unknown _ => control.hasValidityUnknown
      | _ => false
    unless success.isSuccess && correctControl do
      throw (IO.userError s!"{layoutName layout}: {results.format}")

/-- Embedding the trusted declarations allows the raw Core parser to resolve private
    names. Public type checking, heapWF and both layouts must still refuse the client. -/
private def checkHiddenAlloc : IO Unit := do
  let path := "StrataTest/Transform/CounterFixtures/HiddenAlloc.core.st"
  let probe := ((← IO.FS.readFile path).dropPrefix "program Core;").toString
  for (client, witness) in [
      (probe, freshOpName),
      ("axiom [Heap.pfPlus] (h : Heap, t : Tag): |$__heap.allocate|(h,t) == h;", allocateOpName),
      ("procedure P(h : Heap, t : Tag) cfg entry { @[probe = (|$__heap.fresh|(h,t) != Ref.null)]\n\
         entry: { return; } };", freshOpName),
      ("procedure scalar() { check [predict]: forall h : Heap, t : Tag ::\n\
           |$__heap.fresh|(h,t) != Ref.null; };", freshOpName)] do
    -- The public signatures do not declare the private witnesses, so the reader
    -- refuses the client outright.
    let refused ← try
        discard (textClient "private-allocation" client); pure false
      catch e => pure ((toString e).contains witness)
    unless refused do
      throw (IO.userError s!"{witness}: the reader exposed a private witness")

#eval checkHiddenAlloc

/- An unused explicit theory and independent client declarations need no lowering. -/
#eval show IO Unit from do
  let program ← textClient "unused-block" "type Alloc;\n\
    procedure same(x : Alloc) { check [same]: x == x; };"
  for phase in [Strata.Core.passPerFieldModel] do
    let (changed, q) ← IO.ofExcept (phaseOn phase program)
    unless !changed && q.decls == program.decls do
      throw (IO.userError s!"{phase.phase.name} changed an independent client")
  let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
  let .program pgm ← StrataDDM.readStrataText fm "native-table" "program Core;
    type NativeArray;
    function NativeArray.get(x : NativeArray) : NativeArray { x }
    procedure P(x : NativeArray) { check [same]: NativeArray.get(x) == x; };".toUTF8
    | throw (IO.userError "expected an independent Core program")
  let table ← IO.ofExcept (Strata.strataProgramToCore pgm)
  for mode in [VCGenMode.usp, .uwp] do
    for p in [program, table] do
      let results ←
        (Strata.Core.verifyProgram p { VerifyOptions.quiet with vcgen := mode }).toIO IO.userError
      unless results.any (fun g => g.obligation.label == "same" && g.isSuccess) do
        throw (IO.userError s!"{repr mode}: independent client assertion failed")

-- The split pass validates models only for goals that mention its output vocabulary,
-- including monomorphized copies, generated temporaries with old/SSA markers, and
-- generated field keys. A client's own operation stays model-preserving.
#eval show IO Unit from do
  let goal (e : Expr) : Imperative.ProofObligation Expression :=
    { label := "split", property := .assert, assumptions := [], obligation := e,
      metadata := .empty }
  let bare (name : String) : Expr := .op heapLoc ⟨name, ()⟩ none
  let touched (ob : Imperative.ProofObligation Expression) : Bool :=
    Concrete.perFieldModelPhase.phase.getValidation ob matches .modelToValidate _
  let region := goal (bare (NameMangling.copyName "$__mono" PerField.regionRead [.int]))
  unless touched region do
    throw (IO.userError "missed a specialized per-field read")
  for shared in ["old $__heap#new#0#tag@1", genDeclName ["field", "C.f"], "Heap.read"] do
    unless touched (goal (bare shared)) do
      throw (IO.userError s!"the split pass must validate {shared}")
  unless !touched (goal (bare "Box.client")) do
    throw (IO.userError "a client operation was classified as split output")

-- An independent program can use the exact same spelling for its own function.
private def independentBox := #strata
program Core;
function Box.int(x : int) : bool;
procedure |check|(x : int) { check [boxFails]: Box.int(x); };
#end

#eval show IO Unit from do
  let p ← IO.ofExcept (Strata.strataProgramToCore independentBox)
  let opts := { VerifyOptions.quiet with solver := "z3" }
  for layout in layouts do
    let results ← verifyLayout p layout opts
    unless results.any (fun g => g.obligation.label == "boxFails" && g.isFailure) do
      throw (IO.userError s!"{layoutName layout}: missing heap-free counterexample for Box.int")

-- A caller can use an identity phase to validate results, even under a stock layout's name.
#eval show IO Unit from do
  let p ← IO.ofExcept (Strata.strataProgramToCore independentBox)
  let gate := modelPreservingPipelinePhase "perFieldModel" (preserves := ProgramFactSet.all)
    fun prog => pure (false, prog)
  let gate := { gate with phase := { gate.phase with
    getValidation := fun _ => .modelToValidate fun _ _ => none } }
  for heapApi in [false, true] do
    let opts := { VerifyOptions.quiet with solver := "z3", heapApi }
    let pipeline ← IO.ofExcept
      (Strata.Core.validatePipeline (Strata.Core.corePipelinePhases opts ++ [gate]))
    let results ← (Strata.Core.verifyProgram p opts (pipeline := pipeline)).toIO IO.userError
    let some goal := results.find? (·.obligation.label == "boxFails")
      | throw (IO.userError "missing heap-free assertion")
    unless goal.isUnknown do
      throw (IO.userError s!"heapApi={heapApi} skipped the custom validator: {goal.formatOutcome}")

-- A custom phase's statistics, even under a heap-lowering key, cannot trigger
-- heap-specific verdict handling.
#eval show IO Unit from do
  let p ← IO.ofExcept (Strata.strataProgramToCore independentBox)
  let opts := { VerifyOptions.quiet with solver := "z3" }
  let custom := Core.modelPreservingPipelinePhase "custom" fun prog => do
    Core.Transform.incrementStat "heapLowering.custom"
    return (false, prog)
  let pipeline ←
    IO.ofExcept (Strata.Core.validatePipeline (custom :: Strata.Core.corePipelinePhases opts))
  let results ← (Strata.Core.verifyProgram p opts (pipeline := pipeline)).toIO IO.userError
  let some goal := results.find? (·.obligation.label == "boxFails")
    | throw (IO.userError "missing heap-free assertion")
  unless goal.isFailure && !goal.outsideProvedFragment do
    throw (IO.userError s!"custom statistics changed the heap-free verdict: {goal.formatOutcome}")

-- Evaluated datatype literals carry the constructor and argument sorts on each node.
#eval show IO Unit from do
  let literal (refName nullName : String) : Expr :=
    let ref := Lambda.LSort.tcons refName []
    let refs := Lambda.LSort.seq ref
    let result := Lambda.LSort.tcons "Wrapper" [ref]
    let null := Lambda.LConst.dataConst nullName [] ref #[]
    .const default (.dataConst "Wrap" [refs] result #[.sequenceConst ref #[null]])
  unless Hosting.renExpr (literal "Ref" "Ref.null") ==
      literal (Hosting.renTyName "Ref") (Hosting.renOpName "Ref.null") do
    throw (IO.userError "datatype literal retained a source constructor or sort")

-- A Core frontend can emit collection literals directly, including nested defaults and entries.
#eval show IO Unit from do
  let refSort := Lambda.LSort.tcons "Ref" []
  let empty := Lambda.LConst.sequenceConst refSort #[]
  let nested := Lambda.LConst.sequenceConst (.seq refSort) #[empty]
  let value := Lambda.LConst.mapConst nested.sort nested.sort nested #[(nested, nested)]
  let lookup := Core.Function.const "lookup" value.ty (some (.const default value))
  let p ← fixture "AllocationLaws"
  let p := { p with decls := p.decls ++ [.func lookup #[]] }
  let elaborated ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
  let (_, q) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel elaborated)
  let _ ← IO.ofExcept (Core.typeCheck .quiet q)

-- A source failure the query must keep: an external false function must not become the client's true function.
private def factoryClient := #strata
program Core;
function |Heap..probe|(x : bool) : bool { false }
function |Heap_impl..probe|(x : bool) : bool { true }
procedure |check|(h : Heap) { check [bad]: |Heap..probe|(true); };
#end

#eval show IO Unit from do
  let parsed ← IO.ofExcept (Strata.strataProgramToCore factoryClient)
  let some ext := parsed.decls.findSome? (fun d => d.functions.find? (·.name.name == "Heap..probe"))
    | throw (IO.userError "missing factory function")
  let opts := { VerifyOptions.quiet with
    heapApi := true, solver := "z3", solverTimeout := 10, useArrayTheory := true,
    checkLevel := .full, proceduresToVerify := some ["check"] }
  let yes : Expr := .const heapLoc (.boolConst true)
  let scalar := { ext.toLFunc with name := "probe", body := some yes }
  let generic := { scalar with
    name := "genericProbe", typeArgs := ["a"], inputs := [("x", .ftvar "a")] }
  let singleton : Expr := .quant heapLoc .all "y" (some (.ftvar "a"))
    (Lambda.LExpr.noTrigger heapLoc)
    (.eq heapLoc (.bvar heapLoc 0) (.read heapLoc "x" (some (.ftvar "a"))))
  let inspectSyntax := { scalar with
    name := "inspectSyntax", body := none,
    concreteEval := some fun md _ args =>
      some (.const md
        (.boolConst (args.any fun arg => arg.getOps.any fun op => op.name == "Heap.allocated"))) }
  let cases : List (Lambda.LFunc CoreLParams × Option String) := [
    (ext.toLFunc, some "factory function Heap..probe"), (scalar, none), (generic, none),
    (inspectSyntax, some "external evaluator"),
    ({ generic with axioms := [singleton] }, some "polymorphic axioms")]
  for (fn, rejection) in cases do
    let factory := Lambda.FactoryG.ofArray #[fn]
    for heap in [true, false] do
      if !heap && (fn.concreteEval.isSome || !fn.axioms.isEmpty) then continue
      let client : List Core.Decl := parsed.decls.filterMap fun d => match d with
        | .proc q md =>
          let q := if heap then q else { q with header := { q.header with inputs := [] } }
          some (.proc (q.mapExprs fun _ => mkCall fn.name.name [yes]) md)
        | .func f _ => if f.name.name == "Heap_impl..probe" then some d else none
        | _ => none
      -- The grammar supplies the heap vocabulary: the live path elaborates the bare
      -- client, so the split sees the concrete source form.
      let prog : Core.Program := { decls := client }
      for layout in layouts do
        let split := layout.isSome
        let phases := Strata.Core.corePipelinePhases opts factory
        let phases := match layout with
          | some ph => ph :: phases
          | none => phases
        let pipeline ← IO.ofExcept (Strata.Core.validatePipeline phases)
        let result ←
          (Strata.Core.verifyProgram prog opts (moreFns := factory) (pipeline := pipeline)).toBaseIO
        let site := s!"{layoutName layout}/{fn.name.name}/heap={heap}"
        match result with
        | .error e => unless heap && split && rejection.any (e.contains ·) do
            throw (IO.userError s!"{site}: {e}")
        | .ok results =>
          if heap && split && rejection.isSome then
            throw (IO.userError s!"{site}: accepted unsupported factory")
          let (_, answer) ← rawValidity results "bad" site
          unless (if fn.name == ext.name || fn.concreteEval.isSome then answer.result.isSat
                  else answer.result == .unsat) do
            throw (IO.userError s!"{site}: {repr answer.result}")

end
