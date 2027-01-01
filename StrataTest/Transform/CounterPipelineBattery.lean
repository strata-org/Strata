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
meta import Strata.Transform.HeapLowering.ConcretePerField
import StrataDDM.Integration.Lean.HashCommands

/-! # Heap pipeline regression tests

The fixtures check allocation, field updates, frames and source counterexamples through
verification and bug-finding. In file order: per-fixture verdict pins in both modes
(Account, TwoObjects, MixedFieldWrite, UnionHiddenBit and kin); reserved-name admission;
the hosted-vocabulary hint, including its anchoring to a leading `file:line:col:` prefix;
the `Ref.tag(Ref.null)` battery; whole-heap havoc; the self-vacating full-pool
battery; heap-free byte identity; the CLI reader's UTF-8 ranges and header comments; and
SARIF marking of passes outside the proved fragment. `HeapCFG.lean` covers CFG bodies. -/
meta section

open StrataTest.CounterFixtures (fixture textClient)
open StrataTest.TestSupport (phaseOn printResults notHeapNew)

open Strata Core Core.Heap

private def opts : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with heapApi := true, useArrayTheory := true }

private def bugOpts : Core.VerifyOptions := { opts with checkMode := .bugFinding }


/-- The verdicts of a fixture's goals other than `Heap.new`'s, under `o`
    (`printResults`). -/
private def verdicts (name : String) (o : Core.VerifyOptions := opts) : IO Unit := do
  let p ← StrataTest.CounterFixtures.concreteFixture name
  printResults p o (keep := notHeapNew)

/-! ## The fixtures, deductive -/

-- A loaded build host can push `clientEff` past the default 10 s solver limit.
/--
info: depositAdds: ✅ pass
depositGrows: ✅ pass
depositEff: ✅ pass
$__callElimAssert_selfNonNull_19: ✅ pass
aIsAccount: ✅ pass
frameOther: ✅ pass
depositA: ✅ pass
unnamedCount: ✅ pass
wrongBalance: ❓ unknown
clientGrows: ✅ pass
clientEff: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "Account" { opts with solverTimeout := 60 }

-- `mistakenAlias`'s raw counterexample stays reachable (SAT, or unknown on an off
-- day of the solver — the check below accepts both); call elimination does not
-- certify model preservation across the allocator call, so the verdict stays unknown.
/--
info: distinctObjects: ✅ pass
secondIsA: ✅ pass
mistakenAlias: ❓ unknown
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "TwoObjects"

-- These procedures replace the entire heap via `havoc h` and constrain the new heap by
-- assumptions: the contracts that follow from them pass on both layouts, and the
-- deliberately false branch asserts are never certified.
#eval show IO Unit from do
  for (name, valid, invalid) in [
      ("Refresh", ["sameInventory"], ["leftWorker", "rightWorker"]),
      ("UnallocatedLocationEquality", ["sameInventory", "sameUnallocatedSet"], [])] do
    StrataTest.CounterFixtures.checkLabels name (← fixture name) valid invalid opts

/--
info: haveTwoOpenSeats: ❓ unknown
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "InstallSeats"

/--
info: replacementIsPrimary: ✅ pass
oneLeaderAfter: ❓ unknown
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "FailoverReturn"

/--
info: replacementIsPrimary: ✅ pass
oneLeaderAfter: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "FailoverReturnFixed"

/--
info: uniqueAfter: ❓ unknown
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "InstallReplacement"

/--
info: uniqueAfter: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "InstallReplacementFixed"

/--
info: bothRegistered: ✅ pass
uniqueAfter: ❓ unknown
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "OpenBundle"

/--
info: bothRegistered: ✅ pass
uniqueAfter: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "OpenBundleFixed"

/-! ## Extensional footprint equality

Membership determines the concrete location set. Both clients assume
`union(none, none)` differs from `none`, once directly and once through a user
function. Both paths are therefore unreachable. -/

/--
info: boom: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "UnionHiddenBit"

/--
info: boom2: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "UnionHiddenBitG"

-- Check the same extensional equalities under Z3.

/--
info: boom: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "UnionHiddenBit" { opts with solver := "z3" }

/--
info: boom2: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "UnionHiddenBitG" { opts with solver := "z3" }

/-! ## Bug-finding on identity-dependent assertions

These examples record which uniqueness and identity counterexamples the solver finds within
its budget. -/

/--
info: replacementIsPrimary: ❓ unknown
oneLeaderAfter: ❌ fail
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "FailoverReturn" bugOpts

/--
info: uniqueAfter: ❓ unknown
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "InstallReplacement" bugOpts

/--
info: bothRegistered: ❓ unknown
uniqueAfter: ❌ fail
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "OpenBundle" bugOpts

-- Both raw feasibility controls stay reachable (SAT, or raw unknown — nothing here
-- pins decisiveness); their models are not validated across the eliminated
-- allocator calls, so they display as unknown.
/--
info: distinctObjects: ❓ unknown
secondIsA: ❓ unknown
mistakenAlias: ❌ fail
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "TwoObjects" bugOpts

/-! ## Exact single-object allocation in contracts

An unchanged heap cannot satisfy `allocatesExactly(h,h,r)`. The inconsistent entry
precondition vacuously proves `aeFalse`; an empty callee promising a fresh object
fails its own contract. The caller may use the declared guarantee, including freshness. -/

/--
info: aeFalse: ✅ pass
calleeAe: ❌ fail
calleeGrows: ✅ pass
callerFalse: ✅ pass
makeAe: ❌ fail
makeGrows: ✅ pass
claimFresh: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval verdicts "AssumedAllocatesExactly"

/-! ## The hosted vocabulary's name reservation, and the flag-off hint -/

-- Client functions with an `_impl` suffix coexist with both concrete heap layouts.
#eval show IO Unit from do
  let p ← fixture "Account"
  let taken : Core.Decl := .func { (default : Core.Function) with
    name := ⟨"Heap.write_impl", ()⟩,
    inputs := [(⟨"x", ()⟩, Lambda.LMonoTy.tcons "int" [])],
    output := Lambda.LMonoTy.tcons "int" [] } .empty
  let p := { p with decls := p.decls ++ [taken] }
  let elaborated ← IO.ofExcept ((Concrete.elaborate p).mapError (·.message))
  let (_, split) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel elaborated)
  for q in [elaborated, split] do
    unless q.decls.any (·.name.name == "Heap.write_impl") do
      throw (IO.userError "lost the client's Heap.write_impl")

-- The own-API-name collision: a client declaration bearing an API name is refused.
/--
info: heap source: Heap.grows collides with the hosted heap API
-/
#guard_msgs (whitespace := lax) in
#eval do
  let p ← fixture "Account"
  let modified : Core.Decl := .func { (default : Core.Function) with
    name := ⟨"Heap.grows", ()⟩,
    inputs := [(⟨"x", ()⟩, Lambda.LMonoTy.tcons "int" [])],
    output := Lambda.LMonoTy.tcons "bool" [] } .empty
  let withCollision : Core.Program :=
    { decls := modified :: p.decls }
  match Core.Heap.Concrete.elaborate withCollision with
  | .error msg => IO.println (((msg.message.splitOn "\n").headD "").trimAscii.toString)
  | .ok _ => throw (IO.userError "elaboration admitted the API-named declaration")

-- The reservation checks every name a declaration introduces: a datatype
-- constructor and a recursive block's non-head member are refused too.
/--
info: heap source: Heap.grows collides with the hosted heap API
heap source: Heap.grows collides with the hosted heap API
-/
#guard_msgs (whitespace := lax) in
#eval do
  let p ← fixture "Account"
  let ctor : Lambda.LConstr Unit :=
    { name := ⟨"Heap.grows", ()⟩, args := [], testerName := "MyBox..isHeapGrows" }
  let viaConstructor : Core.Decl := .type (.data
    [{ name := "MyBox", typeArgs := [], constrs := [ctor], constrs_ne := by simp }]) .empty
  let member (n : String) : Core.Function := { (default : Core.Function) with
    name := ⟨n, ()⟩, output := Lambda.LMonoTy.tcons "bool" [] }
  let viaRecBlock : Core.Decl := .recFuncBlock [member "benign", member "Heap.grows"] .empty
  for d in [viaConstructor, viaRecBlock] do
    match Core.Heap.Concrete.elaborate { decls := d :: p.decls } with
    | .error msg => IO.println (((msg.message.splitOn "\n").headD "").trimAscii.toString)
    | .ok _ => throw (IO.userError "elaboration admitted a reserved non-head name")

-- A collision through a procedure name or a constant name alone is refused:
-- each program's only reserved name is the one under test.
/--
info: heap source: Heap.new collides with the hosted heap API
heap source: Ref.null collides with the hosted heap API
-/
#guard_msgs (whitespace := lax) in
#eval do
  for client in ["procedure Heap.new(x : int) { check [t]: true; };",
                 "const |Ref.null| : int;\nprocedure P(x : int) { check [t]: true; };"] do
    let p ← textClient "singleReserved" client
    match Core.Heap.Concrete.elaborate p with
    | .error msg => IO.println (((msg.message.splitOn "\n").headD "").trimAscii.toString)
    | .ok _ => throw (IO.userError "elaboration admitted a reserved declaration name")

-- The flag-off hint names whole undeclared hosted identifiers only: `Reference`
-- does not contain a use of `Ref`, and a declared `Heap` suppresses the hint.
#eval show IO Unit from do
  let hinted := Core.Heap.Hosting.withHostedHint { decls := [] }
    (Strata.Message.fromString "Unknown type Heap")
  unless hinted.message ==
      "Unknown type Heap\nHeap is hosted heap vocabulary: declare it, or verify \
        with --heap-api on." do
    throw (IO.userError s!"expected a hosted hint, got: {hinted.message}")
  -- End to end: a flag-off verification failure over undeclared vocabulary carries it.
  let p ← textClient "hintClient" "procedure uses(h : Heap) { check [t]: true; };"
  let .error msg ← (Strata.Core.verifyProgram p Core.VerifyOptions.quiet).toBaseIO
    | throw (IO.userError "expected a flag-off failure for the undeclared Heap")
  unless msg.contains "Heap is hosted heap vocabulary: declare it, or verify with --heap-api on." do
    throw (IO.userError s!"missing hint in: {msg}")
  for text in ["Unknown type Reference", "Unknown type MyHeap"] do
    let untouched := Core.Heap.Hosting.withHostedHint { decls := [] }
      (Strata.Message.fromString text)
    unless untouched.message == text do
      throw (IO.userError s!"unexpected hint: {untouched.message}")
  let declaring : Core.Program :=
    { decls := [.type (.con { name := "Heap", params := [] }) .empty] }
  let suppressed := Core.Heap.Hosting.withHostedHint declaring
    (Strata.Message.fromString "Unknown type Heap")
  unless suppressed.message == "Unknown type Heap" do
    throw (IO.userError s!"hint fired on a declared name: {suppressed.message}")
  -- Operation names hint too, not only the type names.
  let opHinted := Core.Heap.Hosting.withHostedHint { decls := [] }
    (Strata.Message.fromString "Unknown identifier Heap.read")
  unless opHinted.message ==
      "Unknown identifier Heap.read\n\
        Heap.read is hosted heap vocabulary: declare it, or verify with --heap-api on." do
    throw (IO.userError s!"expected an operation hint, got: {opHinted.message}")
  -- A client's own function declaration suppresses the hint for that operation name.
  let declaringFn : Core.Program := { decls :=
    [.func { (default : Core.Function) with name := ⟨"Heap.read", ()⟩ } .empty] }
  let fnSuppressed := Core.Heap.Hosting.withHostedHint declaringFn
    (Strata.Message.fromString "Unknown identifier Heap.read")
  unless fnSuppressed.message == "Unknown identifier Heap.read" do
    throw (IO.userError s!"hint fired on a declared function: {fnSuppressed.message}")
  -- End to end for an operation name: a flag-off type-check failure naming
  -- `Heap.allocated` (used here at `int` arguments) carries the operation hint.
  IO.FS.withTempDir fun dir => do
    let file := dir / "ophint.core.st"
    let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
    IO.FS.writeFile file
      "program Core;\nprocedure usesOp(o : int) { check [t]: Heap.allocated(o, o); };\n"
    let (pgm, ctx) ← Strata.Cli.readStrataProgram fm file.toString
    let .error e := Strata.typeCheck ctx pgm Core.VerifyOptions.quiet
      | throw (IO.userError "expected a flag-off type error for Heap.allocated at int arguments")
    unless e.message.contains
        "Heap.allocated is hosted heap vocabulary: declare it, or verify with --heap-api on." do
      throw (IO.userError s!"missing operation hint in: {e.message}")
  -- On a parse error the program is empty, so the text may well declare the name — the
  -- parse fails on the grammar token itself (`const Ref.null : Ref;`). The hint then names
  -- quoting, the fix that works, instead of declaring, which the text already does.
  let parseHinted := Core.Heap.Hosting.withHostedHint { decls := [] }
    (Strata.Message.fromString "unexpected token 'Ref.null'; expected identifier") (parsing := true)
  unless parseHinted.message == "unexpected token 'Ref.null'; expected identifier\nRef.null is \
      hosted heap vocabulary: write |Ref.null| to use it as your own name, or verify with \
      --heap-api on." do
    throw (IO.userError s!"expected a quoting hint, got: {parseHinted.message}")
  -- A path component is not program text: a plain syntax error in a file under a
  -- directory named like the vocabulary gets no hint, in either mode.
  for parsing in [true, false] do
    let pathErr := Core.Heap.Hosting.withHostedHint { decls := [] }
      (Strata.Message.fromString
        "/tmp/slt/Ref/bad.core.st:2:10: unexpected token ';'; expected expression")
      (parsing := parsing)
    unless pathErr.message ==
        "/tmp/slt/Ref/bad.core.st:2:10: unexpected token ';'; expected expression" do
      throw (IO.userError s!"hint fired on a path component: {pathErr.message}")
  let fieldPathErr := Core.Heap.Hosting.withHostedHint { decls := [] }
    (Strata.Message.fromString "/tmp/t/Field/bad.core.st:3:4: Unknown type Thing")
  unless fieldPathErr.message == "/tmp/t/Field/bad.core.st:3:4: Unknown type Thing" do
    throw (IO.userError s!"hint fired on a Field path component: {fieldPathErr.message}")
  -- A path may contain spaces; its components still never count as uses.
  let spacePathErr := Core.Heap.Hosting.withHostedHint { decls := [] }
    (Strata.Message.fromString
      "/tmp/My Ref/bad.core.st:2:10: unexpected token ';'; expected expression")
    (parsing := true)
  unless spacePathErr.message ==
      "/tmp/My Ref/bad.core.st:2:10: unexpected token ';'; expected expression" do
    throw (IO.userError s!"hint fired on a spaced path component: {spacePathErr.message}")
  -- The hint still fires under such a directory when the diagnostic itself names
  -- the vocabulary, an apostrophe in the prose included.
  let pathToken := Core.Heap.Hosting.withHostedHint { decls := [] }
    (Strata.Message.fromString
      "/tmp/slt/Ref/bad.core.st:4:8: unexpected token 'Ref.tag'; expected identifier")
    (parsing := true)
  unless pathToken.message == "/tmp/slt/Ref/bad.core.st:4:8: unexpected token 'Ref.tag'; \
      expected identifier\nRef.tag is hosted heap vocabulary: write |Ref.tag| to use it as \
      your own name, or verify with --heap-api on." do
    throw (IO.userError s!"expected a quoting hint under a Ref directory: {pathToken.message}")
  let apostrophe := Core.Heap.Hosting.withHostedHint { decls := [] }
    (Strata.Message.fromString "can't resolve Ref.tag here") (parsing := true)
  unless apostrophe.message == "can't resolve Ref.tag here\nRef.tag is hosted heap \
      vocabulary: write |Ref.tag| to use it as your own name, or verify with --heap-api on." do
    throw (IO.userError s!"expected a hint despite the apostrophe: {apostrophe.message}")
  let pathBody := Core.Heap.Hosting.withHostedHint { decls := [] }
    (Strata.Message.fromString "/tmp/slt/Ref/ok.core.st:1:2: Unknown type Heap")
  unless pathBody.message == "/tmp/slt/Ref/ok.core.st:1:2: Unknown type Heap\nHeap is \
      hosted heap vocabulary: declare it, or verify with --heap-api on." do
    throw (IO.userError s!"expected a declare hint under a Ref directory: {pathBody.message}")
  -- Without a leading location prefix, a `digits:digits:` run later in the line is the
  -- diagnostic's own text: the vocabulary word before it still counts.
  let laterRun := Core.Heap.Hosting.withHostedHint { decls := [] }
    (Strata.Message.fromString "assertion failed: Heap read at 3:4: out of range")
  unless laterRun.message == "assertion failed: Heap read at 3:4: out of range\nHeap is \
      hosted heap vocabulary: declare it, or verify with --heap-api on." do
    throw (IO.userError s!"expected a hint before a later digits run: {laterRun.message}")

/-! A write to one object preserves the same field of another object. Check that
    the concrete source and its optional split verify that assertion. -/
#eval show IO Unit from do
  let writeControl ← textClient "writeControl" "const pos : Field int;
    procedure direct(inout h : Heap, p : Ref) {
      h := Heap.write(h,p,pos,7); check [wrongValue]: Heap.read(h,p,pos) == 8;
    };"
  for useArrays in [false, true] do
    let options := { Core.VerifyOptions.quiet with useArrayTheory := useArrays }
    for layout in StrataTest.CounterFixtures.layouts do
      let site := StrataTest.CounterFixtures.layoutName layout
      -- This write is reachable without an incoming liveness precondition.
      let control ← StrataTest.CounterFixtures.verifyLayout writeControl layout options
      let (vc, raw) ← StrataTest.CounterFixtures.rawValidity control "wrongValue" "writeControl"
      -- Under `--use-array-theory` the Map-table heap keeps the decisive write/read-back
      -- counterexample (native select/store, ground). Under the axiomatized Map default
      -- it is not theory-guaranteed: the pinned solver configuration returns a raw
      -- unknown there, which must surface as ❓, never as a pass.
      let decisive := (raw.result matches .sat _) && !vc.isSuccess &&
        (layout.isSome || vc.isFailure)
      let acceptable := decisive || (!useArrays && (raw.result matches .unknown _) &&
        vc.formatOutcome == "❓ unknown")
      unless acceptable do
        throw (IO.userError s!"{site}/wrongValue: expected a reachable write counterexample")
      for (name, good, bad) in [
          ("DistinctObjectWrite", ["preserved"], "deliberatelyFalse"),
          ("MixedFieldWrite", ["preserved"], "deliberatelyFalse"),
          ("ObjectCallFrame", ["preserved"], "deliberatelyFalse"),
          ("TwoObjects", ["secondIsA"], "mistakenAlias")] do
        let results ← StrataTest.CounterFixtures.verifyLayout
          (← StrataTest.CounterFixtures.concreteFixture name) layout options
        for label in good do
          unless results.any (fun r => r.obligation.label == label && r.isSuccess) do
            throw (IO.userError s!"{name}/{site}/{label} should pass")
        let (badVC, raw) ← StrataTest.CounterFixtures.rawValidity results bad name
        -- These live-entry controls are pinned to ❓ unknown; if a solver recovers SAT,
        -- the ordinary concrete verifier must report the field-write failures again.
        let acceptable := match raw.result with
          | .unknown _ => badVC.formatOutcome == "❓ unknown"
          | .sat _ => !badVC.isSuccess && (layout.isSome ||
              !["DistinctObjectWrite", "MixedFieldWrite"].contains name || badVC.isFailure)
          | _ => false
        unless acceptable do throw (IO.userError s!"{name}/{site}/{bad}: {badVC.formatOutcome}")
        if name == "TwoObjects" then
          let (vc, answer) ← StrataTest.CounterFixtures.rawValidity results "distinctObjects" name
          unless (answer.result == .unsat && vc.isSuccess) ||
              ((answer.result matches .unknown _) && vc.formatOutcome == "❓ unknown") do
            throw (IO.userError s!"{name}/{site}/distinctObjects: {vc.formatOutcome}")

-- `Ref.tag(Ref.null)` is deliberately unconstrained: no client can prove a tag for the
-- null reference, in either direction, layout or encoding. Null still owns a real row:
-- a write at `Ref.null` reads back, keeping reads and writes total there too.
#eval show IO Unit from do
  let nullTag ← textClient "nullTag" "const t : Tag;
    const pos : Field int;
    procedure tagEq() { check [tagEq]: Ref.tag(Ref.null) == t; };
    procedure tagNe() { check [tagNe]: !(Ref.tag(Ref.null) == t); };
    procedure nullRow(inout h : Heap) {
      h := Heap.write(h, Ref.null, pos, 7);
      check [roundTrip]: Heap.read(h, Ref.null, pos) == 7;
    };"
  for useArrays in [false, true] do
    let options := { Core.VerifyOptions.quiet with
      useArrayTheory := useArrays, solverTimeout := 10 }
    for layout in StrataTest.CounterFixtures.layouts do
      let site := StrataTest.CounterFixtures.layoutName layout
      let results ← StrataTest.CounterFixtures.verifyLayout nullTag layout options
      unless results.any (fun r => r.obligation.label == "roundTrip" && r.isSuccess) do
        throw (IO.userError s!"nullTag/{site}: a write at Ref.null must read back")
      for label in ["tagEq", "tagNe"] do
        let (vc, raw) ← StrataTest.CounterFixtures.rawValidity results label "nullTag"
        let acceptable := match raw.result with
          | .sat _ => !vc.isSuccess
          | .unknown _ => vc.formatOutcome == "❓ unknown"
          | _ => false
        unless acceptable do
          throw (IO.userError
            s!"nullTag/{site}/{label}: expected sat or unknown, got {vc.formatOutcome}")

-- A skipped obligation must remain unchecked even when its source assertion could fail.
#eval show IO Unit from do
  let p ← textClient "stop-after-first" "
    const f : Field int;
    procedure first(h : Heap, r : Ref) { check [one]: Heap.read(h,r,f) == 2; };
    procedure second(h : Heap, r : Ref) { check [two]: Heap.read(h,r,f) == 2; };"
  let results ← StrataTest.CounterFixtures.verifyLayout p none
    { Core.VerifyOptions.quiet with stopOnFirstError := true }
  let skipped := results.filter (·.isNotChecked)
  unless skipped.toList.map (·.obligation.label) == ["two"] do
    throw (IO.userError s!"expected exactly [two] skipped, got {results.format}")
  unless results.any (fun r => r.obligation.label == "one" && !r.isNotChecked) do
    throw (IO.userError s!"the first assertion must still receive a verdict: {results.format}")

/-! ## Client functions sharing punctuation with generated datatype operations -/

#eval show IO Unit from do
  let names := ["cost$usd", "Foo..x", "Locs..harmless", "Box.hidden", "Ref..isNull"]
  let declarations := names.map fun n => s!"function |{n}|(x : int) : int;"
  let assignments := names.zipIdx.map fun (n, i) => s!"|{n}|(x) == {i}"
  let expr := " && ".intercalate assignments
  let p ← textClient "clientNames" ("\n".intercalate declarations ++
    "\nprocedure P(h : Heap, x : int) {\n" ++
    s!"  assume [chosen]: {expr}; check [preserved]: {expr};\n" ++
    "};\nprocedure Control(x : int) {\n" ++
    s!"  assume [chosen]: {expr}; check [reachable]: |cost$usd|(x) == 1;" ++ "\n};")
  for layout in StrataTest.CounterFixtures.layouts do
    let site := StrataTest.CounterFixtures.layoutName layout
    let results ← StrataTest.CounterFixtures.verifyLayout p layout
      { opts with solver := "z3" }
    unless results.any (fun vc => vc.obligation.label == "preserved" && vc.isSuccess) do
      throw (IO.userError s!"{site}: failed to preserve client function values")
    let (vc, a) ← StrataTest.CounterFixtures.rawValidity results "reachable" site
    unless (a.result matches .sat _) && !vc.isSuccess do
      throw (IO.userError s!"{site}: client function values must be jointly reachable")

-- A real datatype reserves its eliminator even when the heap API spellings are implicit.
#eval show IO Unit from do
  let p ← textClient "reservedRefEliminator" "function |Ref$Elim|(x : int) : int;
    procedure Use(h : Heap) { check true; };"
  match Core.Heap.Concrete.elaborate p with
  | .error msg =>
    unless msg.message.contains "heap source: duplicate name Ref$Elim" do
      throw (IO.userError s!"expected a duplicate-name refusal for the eliminator: {msg.message}")
  | .ok _ => throw (IO.userError "the concrete source accepted a colliding Ref eliminator")

-- The concrete elaboration emits an accessor and eliminator for its Locs datatype.
#eval show IO Unit from do
  for name in ["Locs..bits!", "Locs$Elim"] do
    let p ← textClient "layoutConflict"
      (s!"function |{name}|(x : int) : int;\n" ++
       "procedure client(h : Heap) { check [reachable]: false; };")
    match Core.Heap.Concrete.elaborate p with
    | .error msg =>
      unless msg.message.contains s!"heap source: duplicate name {name}" do
        throw (IO.userError s!"expected a duplicate-name refusal for {name}: {msg.message}")
    | .ok _ => throw (IO.userError s!"missed generated datatype operation {name}")

-- A non-heap program is not the rule's business: the same names pass untouched.
/-- info: non-heap generated-row names: accepted unchanged -/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
  let text := "program Core;\n\nfunction My$Thing() : int;\nfunction two..dots(x : int) : int;\n\
    procedure P(x : int, out y : int)\n{\n  y := x;\n  check [same]: y == x;\n};\n"
  match ← StrataDDM.readStrataText fm "nonheap" text.toUTF8 with
  | .program pgm =>
    match Strata.strataProgramToCore pgm with
    | .ok p =>
      match Core.Heap.Concrete.elaborate p with
      | .ok q =>
        IO.println (if q.decls == p.decls then "non-heap generated-row names: accepted unchanged"
                    else "non-heap generated-row names: changed")
      | .error e => IO.println s!"refused: {e.message}"
    | .error e => IO.println s!"translation failed: {e}"
  | _ => IO.println "parse failed"

/-! ## Whole-heap havoc assigns an arbitrary heap

After `havoc h` nothing relates `h` to `old h`, even when the only field has a single
value: the frame claim is never certified, on either layout. -/

#eval show IO Unit from do
  let p ← textClient "havocFrame" "datatype Token () { Only() };\n\
    const C.f : Field Token;\n\
    procedure probe(inout h : Heap)\n\
    spec { ensures [arbitraryHeapsHaveSameFields]: Heap.onlyModifies(old h, h, Locs.none()); }\n\
    { havoc h; };\n"
  StrataTest.CounterFixtures.checkLabels "havocFrame" p [] ["arbitraryHeapsHaveSameFields"] opts

/-! ## A full reference pool is sayable, and self-vacating

A client may quantify over references. One who assumes that every non-null
reference is allocated keeps a consistent program — a companion check pins that
the assumption alone certifies nothing — but the next `Heap.new` assumes a
freshness no reference provides, so every check after that call passes,
`assert [boom]: false` included, exactly as in the source, whose allocator
carries the same assumption. `--check-level full` reports those checks as
unreachable instead of silently green. The null exclusion keeps the assumption
about the pool, not about `Ref.null`, which no heap ever allocates: without it
the assumption is false on its own and vacates every check by itself. -/

#eval show IO Unit from do
  let fullPool ← textClient "fullPool" "const t : Tag;
    procedure p(inout h : Heap) {
      assume [full]: forall r : Ref :: r != Ref.null ==> Heap.allocated(h, r);
      var x : Ref;
      call Heap.new(inout h, t, out x);
      check [boom]: false;
    };"
  -- The companion: the same assumption with no `Heap.new` after it certifies nothing —
  -- a false assert before the call must stay uncertified on every layout.
  let beforeNew ← textClient "fullPoolBefore" "const t : Tag;
    procedure p(inout h : Heap) {
      assume [full]: forall r : Ref :: r != Ref.null ==> Heap.allocated(h, r);
      check [beforeNew]: false;
    };"
  let options := { Core.VerifyOptions.quiet with solverTimeout := 10 }
  for layout in StrataTest.CounterFixtures.layouts do
    let site := StrataTest.CounterFixtures.layoutName layout
    let results ← StrataTest.CounterFixtures.verifyLayout fullPool layout options
    unless results.any (fun r => r.obligation.label == "boom" && r.isSuccess) do
      throw (IO.userError s!"fullPool/{site}: expected [boom] to pass vacuously")
    let early ← StrataTest.CounterFixtures.verifyLayout beforeNew layout options
    if early.any (fun r => r.obligation.label == "beforeNew" && r.isSuccess) then
      throw (IO.userError s!"fullPoolBefore/{site}: a false assert before Heap.new \
        must not be certified")
    let flagged ← StrataTest.CounterFixtures.verifyLayout fullPool layout
      { options with checkLevel := .full }
    unless flagged.any (fun r => r.obligation.label == "boom"
        && r.formatOutcome.contains "unreachable") do
      throw (IO.userError s!"fullPool/{site}: --check-level full did not report [boom] \
        unreachable: {flagged.map (·.formatOutcome)}")

/-! ## Heap-free programs: the optional heap phase is a byte-level no-op -/

private def heapFreeDDM : StrataDDM.Program :=
#strata
program Core;

function inc(x : int) : int { int.add(x, 1) }

procedure P(x : int, out y : int)
spec { ensures [yIs]: y == inc(x); }
{
  y := inc(x);
  check [yAbove]: int.lt(x, y);
  check [yWrong]: y == x;
};
#end

private def heapFree : Core.Program :=
  match strataProgramToCore heapFreeDDM with
  | .ok p => p
  | .error e => panic! e -- nopanic:ok

#guard [Strata.Core.passPerFieldModel].all fun ph =>
  match Core.Transform.run heapFree ph.transform with
  | .ok (changed, q) => !changed && q == heapFree
  | .error _ => false

-- The pipeline's verdicts, the real failure included, survive end to end
private def printAll (p : Core.Program) (o : Core.VerifyOptions := opts) : IO Unit := do
  match ← (Core.verifyProgram p o).toBaseIO with
  | .ok rs => for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"
  | .error e => IO.println s!"error: {e}"

-- All three declarations also occur verbatim in the hosted API. Without `--heap-api`
-- the client owns them: the predicate is uninterpreted ordinary Core. Under the
-- flag every API name is reserved, used or not, so the same program is refused.
private def ownAllocated : StrataDDM.Program :=
#strata
program Core;
type Heap;
type Ref;
function |Heap.allocated|(h : Heap, o : Ref) : bool;
procedure Unused(h : Heap, r : Ref) { check [selfEq]: h == h; };
procedure Used(h : Heap, r : Ref) { check [claimed]: Heap.allocated(h, r); };
procedure Heap.new(h : Heap) {};
procedure OwnNew(h : Heap) { call Heap.new(h); check [ownNew]: h == h; };
#end

/--
info: selfEq: ✅ pass
claimed: ❌ fail
ownNew: ✅ pass
reserved: heap source: Heap collides with the hosted heap API
-/
#guard_msgs (whitespace := lax) in
#eval do
  let p ← IO.ofExcept (strataProgramToCore ownAllocated)
  for keep in [["Unused"], ["Used"], ["Heap.new", "OwnNew"]] do
    let q := { p with
      decls := p.decls.filter fun d => d.getProc?.isNone || keep.contains d.name.name }
    printAll q { opts with heapApi := false }
  match Core.Heap.Concrete.elaborate p with
  | .error msg =>
    IO.println s!"reserved: {((msg.message.splitOn "\n").headD "").trimAscii.toString}"
  | .ok _ => throw (IO.userError "a reserved API name was accepted under the flag")

private def ownHeapNames : StrataDDM.Program :=
#strata
program Core;
type Heap;
type Ref;
type Tag;
const Null : Ref;
const t0 : Tag;
function |Ref.tag|(r : Ref) : Tag;
function read(h : Heap, r : Ref) : int;
procedure P(h : Heap) {
  check [selfEq]: read(h, Null) == read(h, Null);
  check [reachable]: Ref.tag(Null) != t0;
};
#end

-- Without the flag the client owns these declarations through the full default
-- pipeline; with it, the same program is refused on its first reserved name.
/--
info: selfEq: ✅ pass
reachable: ❌ fail
reserved: heap source: Heap collides with the hosted heap API
-/
#guard_msgs (whitespace := lax) in
#eval do
  let p ← IO.ofExcept (strataProgramToCore ownHeapNames)
  printAll p { opts with heapApi := false }
  match Core.Heap.Concrete.elaborate p with
  | .error msg =>
    IO.println s!"reserved: {((msg.message.splitOn "\n").headD "").trimAscii.toString}"
  | .ok _ => throw (IO.userError "a reserved API name was accepted under the flag")

/--
info: yAbove: ✅ pass
yWrong: ❌ fail
yIs: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval printAll heapFree

/-! ## The ordinary and heap-enabled verifier pipelines

Compare the actual verifier options on the same heap-free program, including
its failing assertion. The CLI phase listings are covered by `VCGenFlagsTest`. -/

private def verdictsUnder (o : Core.VerifyOptions) : IO (List String) := do
  match ← (Core.verifyProgram heapFree o).toBaseIO with
  | .ok rs => pure <| ((rs.toList.map fun r =>
      s!"{r.obligation.label}: {r.formatOutcome}").mergeSort (· ≤ ·))
  | .error e => pure [s!"error: {e}"]

private def compareOrders (mode : String) (o : Core.VerifyOptions) : IO Unit := do
  let withHeap ← verdictsUnder { o with heapApi := true }
  let without ← verdictsUnder { o with heapApi := false }
  IO.println s!"{mode}: verdicts equal pairwise: {withHeap == without}"
  for v in withHeap do IO.println s!"  {v}"

/--
info: symexec: verdicts equal pairwise: true
  yAbove: ✅ pass
  yIs: ✅ pass
  yWrong: ❌ fail
wp: verdicts equal pairwise: true
  yAbove: ✅ pass
  yIs: ✅ pass
  yWrong: ❌ fail
-/
#guard_msgs (whitespace := lax) in
#eval do
  compareOrders "symexec" { opts with vcgen := .symexec .default }
  compareOrders "wp" { opts with vcgen := .wp }

/-! ## A client without API use is not the heap front's business

A program that never mentions the heap vocabulary passes through every heap
phase unchanged, even under `--heap-api`, and verifies in the default order. -/

private def blockOnly : IO Core.Program := textClient "blockOnly"
  "procedure P(x : int, out y : int) { y := x; check [t]: y == x; };"

/--
info: the optional heap phase is a no-op: true
t: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval do
  let p ← blockOnly
  let noops := [Strata.Core.passPerFieldModel].all fun ph =>
    match Core.Transform.run p ph.transform with
    | .ok (changed, q) => !changed && q == p
    | .error _ => false
  IO.println s!"the optional heap phase is a no-op: {noops}"
  printAll p

/-! ## The CLI reader preserves the original UTF-8 ranges

Header comments and declarations may share a line. Inspect the locations returned
by the file reader, including both ends of a declaration. -/

#eval show IO Unit from do
  for header in ["program Core;\n\n// before the procedure\n", "/* π */ program Core; /* λ */ "] do
    let body := "procedure Own(inout h : Heap) { check [ok]: true; };"
    let text := header ++ body ++ "\n"
    IO.FS.withTempDir fun dir => do
      let file := dir / "ranges.core.st"
      IO.FS.writeFile file text
      let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
      let (pgm, input) ← Strata.Cli.readStrataProgram fm file.toString
      let loc := pgm.commands.back!.ann
      unless input.inputString == text && loc.start.byteIdx == header.utf8ByteSize &&
          loc.stop.byteIdx == header.utf8ByteSize + body.utf8ByteSize do
        throw (IO.userError s!"incorrect user range {loc.start}-{loc.stop} after {repr header}")

-- The ordinary path must preserve every nested source range and declaration reference.
#eval show IO Unit from do
  IO.FS.withTempDir fun dir => do
    let file := dir / "ordinary.core.st"
    let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
    for text in ["/* π */ program Core; type Heap; const own : Heap;\r\n\
        procedure P() { check [same]: own == own; };"] do
      IO.FS.writeFile file text
      let .program expected ← StrataDDM.readStrataText fm file text.toUTF8
        | throw (IO.userError "expected an ordinary Core program")
      let (actual, ctx) ← Strata.Cli.readStrataProgram fm file.toString
      let globals := actual.globalContext
      let sameIndex := fun n => globals.findIndex? n == expected.globalContext.findIndex? n
      let expectedInput := Lean.Parser.mkInputContext text file.toString
      unless ctx.inputString == expectedInput.inputString && actual.commands == expected.commands &&
          globals.vars == expected.globalContext.vars && globals.vars.all (sameIndex ·.1) do
        throw (IO.userError "the ordinary reader changed the source, commands or global indices")

-- Elaborating the prelude in a compatible grammar preserves commands and global slots.
#eval show IO Unit from do
  IO.FS.withTempDir fun dir => do
    let file := dir / "extended-core.st"
    let text := "program Core;\nfunction live(h : Heap, o : Ref) : bool { Heap.allocated(h,o) }\n\
      procedure P(h : Heap, o : Ref) { check live(h,o); };"
    IO.FS.writeFile file text
    let stock ← StrataDDM.mkDialectFileMap #[Strata.Core]
    let (expected, _) ← Strata.Cli.readStrataProgram stock file.toString
    let grammarWith (f : StrataDDM.Decl → StrataDDM.Decl) := StrataDDM.Dialect.ofArray
      Strata.Core.name Strata.Core.imports (Strata.Core.declarations.map f) Strata.Core.typecheck
    let extended := Strata.Core.addDecl (.syncat { name := "UnusedHeapReaderCategory" })
    let reduced := StrataDDM.Dialect.ofArray Strata.Core.name Strata.Core.imports
      (Strata.Core.declarations.filter (·.name != "re_loop")) Strata.Core.typecheck
    let renamed := grammarWith fun
      | .type t => if t.name == "Map" then .type { t with argNames :=
          #[⟨.none, "key"⟩, ⟨.none, "value"⟩] } else .type t
      | d => d
    let marker : StrataDDM.MetadataAttr := ⟨⟨"Core", "documentationHint"⟩, #[]⟩
    let tagged := grammarWith fun
      | .op op => if op.name == "command_typedecl" then
          .op { op with metadata := op.metadata.push marker } else .op op
      | d => d
    let tagged := tagged.addDecl (.metadata { name := marker.ident.name, args := #[] })
    for grammar in [extended, reduced, renamed, tagged] do
      let registry ← StrataDDM.mkDialectFileMap #[grammar]
      let (actual, _) ← Strata.Cli.readStrataProgram registry file.toString
      unless actual.commands == expected.commands &&
          actual.globalContext.findIndex? "live" == expected.globalContext.findIndex? "live" do
        throw (IO.userError "an unrelated grammar change altered heap client references")
    -- In strict DDM, implicit type slots may be filled in. The theory is the same.
    let strict ← StrataDDM.mkDialectFileMap #[{ Strata.Core with typecheck := true }]
    let (pgm, _) ← Strata.Cli.readStrataProgram strict file.toString
    unless (Core.Heap.translateEmbedded pgm).1.decls ==
        (Core.Heap.translateEmbedded expected).1.decls do
      throw (IO.userError "strict DDM changed the Core declarations")

-- A custom registry may use the name Core for its own grammar.
#eval show IO Unit from do
  IO.FS.withTempDir fun dir => do
    let file := dir / "other-core.st"
    let text := "program Core; type Heap;"
    IO.FS.writeFile file text
    let fm ← StrataDDM.mkDialectFileMap #[{ name := "Core", imports := #[] }]
    let errorOf (readInput : IO Unit) : IO (Option String) := do
      try
        readInput
        return none
      catch e => return some (toString e)
    let ordinary ← errorOf (discard <| StrataDDM.readStrataText fm file text.toUTF8)
    let actual ← errorOf (discard <| Strata.Cli.readStrataProgram fm file.toString)
    unless ordinary.isSome && actual == ordinary do
      throw (IO.userError "expected the custom grammar's ordinary diagnostic")

/-! ## The heap vocabulary is part of the Core grammar

The grammar carries the heap types and operations natively: a client may mention
`Ref`, `Tag`, `FieldId` or apply a heap operation without declaring anything, and
the ordinary reader accepts it on the first parse. -/
private def readBack (name text : String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let file := dir / name
    IO.FS.writeFile file text
    let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
    try
      let (pgm, _) ← Strata.Cli.readStrataProgram fm file.toString
      let (tp, _) := Strata.TransM.run Inhabited.default (Strata.translateProgram pgm)
      IO.println s!"{name}: accepted, {tp.decls.length} client declaration(s)"
    catch e =>
      let lines :=
        ((((toString e).splitOn "\n").drop 1).map (·.trimAscii.toString)).filter (!·.isEmpty)
      IO.println s!"{name}: {" | ".intercalate lines}"

/-- info: forgot.core.st: accepted, 2 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "forgot.core.st"
  "program Core;\n\nfunction f(r : Ref) : int;\nprocedure P(x : int, out y : int)\n{\n\
  \x20 y := x;\n  check [same]: y == x;\n};\n"

/-- info: forgot2.core.st: accepted, 2 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "forgot2.core.st"
  "program Core;\n\nfunction g(t : Tag, k : FieldId) : bool;\n\
  procedure P2(x : int, out y : int)\n{\n\
  \x20 y := x;\n  check [same2]: y == x;\n};\n"

/-- info: own.core.st: accepted, 2 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "own.core.st"
  "program Core;\n\nconst Acc.f : Field int;\nprocedure Own(o : Ref, inout h : Heap)\n{\n\
  \x20 h := Heap.write(h, o, Acc.f, 1);\n  check [own]: Heap.read(h, o, Acc.f) == 1;\n};\n"

/-! ## Colliding spellings stay loud without the flag

A flag-off client using a hosted operation spelling at another shape gets a parse
or type error, never a silent reinterpretation: the grammar pins each spelling's
arity and signature, and an operation's meaning only ever comes from the
program's own declarations. -/

-- A use at the wrong arity, or the spelling as an unquoted binder, cannot parse.
#eval show IO Unit from do
  IO.FS.withTempDir fun dir => do
    let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
    for (name, text) in [
        ("arity.core.st", "program Core;\ntype Heap;\nfunction |Heap.read|(h : Heap) : int;\n\
          procedure P(h : Heap) { check [t]: Heap.read(h) == 0; };\n"),
        ("binder.core.st", "program Core;\nprocedure P() { var Ref.null : int := 0; };\n")] do
      let file := dir / name
      IO.FS.writeFile file text
      let .error _ ← (Strata.Cli.readStrataProgram fm file.toString).toBaseIO
        | throw (IO.userError s!"{name}: expected a parse error for the colliding spelling")

-- A self-declaration at another type fails at the unquoted use site: the
-- grammar-pinned signature can reject, never redirect.
#eval show IO Unit from do
  IO.FS.withTempDir fun dir => do
    let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
    for (name, text) in [
        ("nullint.core.st", "program Core;\nconst |Ref.null| : int;\n\
          procedure P() { check [t]: Ref.null == 0; };\n"),
        ("tagint.core.st", "program Core;\nfunction |Ref.tag|(x : int) : int;\n\
          procedure P(x : int) { check [t]: Ref.tag(x) == x; };\n")] do
      let file := dir / name
      IO.FS.writeFile file text
      let (pgm, ctx) ← Strata.Cli.readStrataProgram fm file.toString
      let .error _ := Strata.typeCheck ctx pgm Core.VerifyOptions.quiet
        | throw (IO.userError s!"{name}: expected a type error for the retyped spelling")

-- A pipe-quoted local named like the vocabulary may parse, but an unquoted use
-- resolves against functions only: it never silently captures the local.
#eval show IO Unit from do
  IO.FS.withTempDir fun dir => do
    let file := dir / "capture.core.st"
    let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
    IO.FS.writeFile file
      "program Core;\nprocedure P() { var |Ref.null| : int := 0; check [t]: Ref.null == 0; };\n"
    match ← (Strata.Cli.readStrataProgram fm file.toString).toBaseIO with
    | .error _ => pure () -- refusing the quoted binder outright is loud too
    | .ok (pgm, ctx) =>
      let .error _ := Strata.typeCheck ctx pgm Core.VerifyOptions.quiet
        | throw (IO.userError "an unquoted Ref.null must not capture the local |Ref.null|")

-- `Null` is no bare keyword: a flag-off program owns the spelling as a plain identifier
-- in every declaration position — a function (`HeapApiNullNotAllocatedTest`), a constant
-- (`ownHeapNames` above), a local binder and a datatype constructor, unquoted.
#eval show IO Unit from do
  IO.FS.withTempDir fun dir => do
    let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
    for (name, text) in [
        ("nullbinder.core.st",
          "program Core;\nprocedure P() { var Null : int := 0; check [t]: Null == 0; };\n"),
        ("nullctor.core.st", "program Core;\ndatatype Json () { Null(), Num(n : int) };\n\
          procedure P() { check [t]: Json..isNull(Null()); };\n")] do
      let file := dir / name
      IO.FS.writeFile file text
      let (pgm, ctx) ← Strata.Cli.readStrataProgram fm file.toString
      let _ ← IO.ofExcept ((Strata.typeCheck ctx pgm Core.VerifyOptions.quiet).mapError toString)

/-! Public clients may compare references with `Ref.null`, allocate with `Heap.new`,
    and inspect allocation. A file read and the directly embedded counterpart must
    resolve each variable to the same declaration, including client-declared
    functions and datatype operations. The generated private allocation witnesses
    stay out of reach: a client that applies or declares them is refused at
    elaboration. -/
#eval show IO Unit from do
  let body := "datatype Choice () { Red(), Blue() };\n\
    function known(o : Ref) : bool { o != Ref.null }\n\
    procedure P(inout h : Heap, t : Tag, out r : Ref) {\n\
    call Heap.new(inout h, t, out r); check [a]: known(r) && Heap.allocated(h, r);\n\
    check [choice]: Choice..isRed(Red()); };"
  let expected ← textClient "explicit" body
  IO.FS.withTempDir fun dir => do
    let file := dir / "public.core.st"
    let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
    IO.FS.writeFile file ("program Core;\n" ++ body)
    let (pgm, ctx) ← Strata.Cli.readStrataProgram fm file.toString
    let (actual, errors) := Core.Heap.translateEmbedded pgm
    unless errors.isEmpty && actual.decls.map normDecl == expected.decls.map normDecl do
      throw (IO.userError s!"public signatures changed the canonical heap client: {errors}")
    let _ ← IO.ofExcept ((Strata.typeCheck ctx pgm opts).mapError toString)
    -- An applied witness is an unknown variable at read time; a declared one
    -- reaches elaboration and is refused there.
    let rejectedByElaborate (name : String) : IO Bool := do
      try
        let (pgm, _) ← Strata.Cli.readStrataProgram fm file.toString
        let p ← IO.ofExcept (Strata.strataProgramToCore pgm)
        return match Core.Heap.Concrete.elaborate p with
          | .error e => (toString e.message).contains name
          | .ok _ => false
      catch e => return (toString e).contains name
    for (name, declaration) in [
        (freshOpName, "function leak(h : Heap, t : Tag) : Ref { |$__heap.fresh|(h, t) }"),
        (allocateOpName, "function leak(h : Heap, t : Tag) : Heap { |$__heap.allocate|(h, t) }")] do
      IO.FS.writeFile file ("program Core;\n" ++ declaration)
      unless ← rejectedByElaborate name do
        throw (IO.userError s!"elaboration must reject the private name {name}")
    IO.FS.writeFile file "program Core; function |$__heap.fresh|(h : Heap, t : Tag) : Ref;"
    unless ← rejectedByElaborate freshOpName do
      throw (IO.userError "expected a refusal for a redeclared private heap name")

-- `Locs.objs` has no fixture use: pin its grammar form and `Map Ref bool` argument
-- order through admission.
#eval show IO Unit from do
  let p ← textClient "locsObjs"
    "const C.k : Field int;\n\
     procedure Spread(h : Heap, s : Map Ref bool)\n\
     spec { ensures [contained]: Locs.subset(Locs.objs(s, Field.id(C.k)),\n\
       Locs.union(Locs.objs(s, Field.id(C.k)), Locs.at(Ref.null, Field.id(C.k)))); }\n\
     { };"
  let _ ← IO.ofExcept ((Core.Heap.Concrete.elaborate p).mapError (·.message))

/-! A malformed file can use heap types freely before its own error: the heap
vocabulary never obscures the real diagnostic, reported at its original Unicode
column. -/

/-- info: later.core.st: 3:42: Undeclared type or category Missing. -/
#guard_msgs (whitespace := lax) in
#eval readBack "later.core.st"
  "program Core;\nconst F : Field int;\n/* λ */ procedure Own(inout h : Heap, x : Missing) {};\n"

/-- info: alias.core.st: 3:16: Undeclared type or category Missing. -/
#guard_msgs (whitespace := lax) in
#eval readBack "alias.core.st"
  "program Core;\nfunction id(r : Ref) : Ref;\nprocedure p(x : Missing) {};"

/-- info: partial.core.st: 4:34: Undeclared type or category Missing. -/
#guard_msgs (whitespace := lax) in
#eval readBack "partial.core.st"
  "program Core;\ntype Tag;\nconst f : Field int;\nprocedure Own(inout h : Heap, o : Missing) {};"

/-! ## Header comments

The parser locates the program header even when a preceding comment contains its own
`program X;` or a line comment follows the header, for heap and ordinary clients. -/
private def ownBody : String :=
  "const Acc.f : Field int;\nprocedure Own(o : Ref, inout h : Heap)\n{\n\
  \x20 h := Heap.write(h, o, Acc.f, 1);\n  check [own]: Heap.read(h, o, Acc.f) == 1;\n};\n"

private def plainBody : String :=
  "procedure P(x : int, out y : int)\n{\n  y := x;\n  check [same]: y == x;\n};\n"

/-- info: blockcomment.core.st: accepted, 2 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "blockcomment.core.st"
  ("/*\n  program Other;\n*/\nprogram Core;\n\n" ++ ownBody)

/-- info: hdrcomment.core.st: accepted, 2 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "hdrcomment.core.st"
  ("program Core; // using the built-in heap API\n\n" ++ ownBody)

/-- info: blockcommentNonHeap.core.st: accepted, 1 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "blockcommentNonHeap.core.st"
  ("/*\n  program Other;\n*/\nprogram Core;\n\n" ++ plainBody)

/-- info: hdrcommentNonHeap.core.st: accepted, 1 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "hdrcommentNonHeap.core.st"
  ("program Core; // a plain program\n\n" ++ plainBody)

/-! ## Client declarations start at the parsed header's end

The reader accepts comments spanning lines after the header, a header split across
lines, and a declaration starting on the header's line, for heap and ordinary clients. -/
/-- info: hdrOpenBlock.core.st: accepted, 2 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "hdrOpenBlock.core.st"
  ("program Core; /* a heap program\n   whose header line opens this comment */\n" ++ ownBody)

/-- info: hdrSplit.core.st: accepted, 2 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "hdrSplit.core.st" ("program\n  Core;\n\n" ++ ownBody)

/-- info: hdrSameLineDecl.core.st: accepted, 2 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "hdrSameLineDecl.core.st"
  ("program Core; const Acc.f : Field int;\nprocedure Own(o : Ref, inout h : Heap)\n{\n\
   \x20 h := Heap.write(h, o, Acc.f, 1);\n  check [own]: Heap.read(h, o, Acc.f) == 1;\n};\n")

/-- info: hdrOpenBlockNonHeap.core.st: accepted, 1 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "hdrOpenBlockNonHeap.core.st"
  ("program Core; /* a plain program\n   whose header line opens this comment */\n" ++ plainBody)

/-- info: hdrSplitNonHeap.core.st: accepted, 1 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "hdrSplitNonHeap.core.st" ("program\n  Core;\n\n" ++ plainBody)

/-- info: hdrSameLineDeclNonHeap.core.st: accepted, 2 client declaration(s) -/
#guard_msgs (whitespace := lax) in
#eval readBack "hdrSameLineDeclNonHeap.core.st"
  ("program Core; const K : int;\n" ++ plainBody)

/-! ## Diagnostics after heap name resolution

Translation and type checking of a block-less heap client report errors against the
client's file once its heap names resolve. -/
/-- Verify a text input and print each goal or the first lines of a file-relative diagnostic. -/
private def readVerify (name text : String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let file := dir / name
    IO.FS.writeFile file text
    let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
    let clean (s : String) : String := s.replace (dir.toString ++ "/") ""
    try
      let (pgm, ictx) ← Strata.Cli.readStrataProgram fm file.toString
      let rs ← Strata.Core.verify pgm ictx opts
      for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"
    catch e =>
      let lines := (((toString e).splitOn "\n").map (clean ·.trimAscii.toString)).filter
        (!·.isEmpty)
      IO.println s!"{name}: {" | ".intercalate (lines.take 3)}"

/--
info: usererr.core.st: usererr.core.st((4, 0)-(9, 2)) ❌ Type checking error. |
Procedure 'Own': variable 'z' is modified but is not an output parameter or a local variable
-/
#guard_msgs (whitespace := lax) in
#eval readVerify "usererr.core.st"
  ("program Core;\n\n" ++
   "const Acc.f : Field int;\nprocedure Own(o : Ref, inout h : Heap)\n{\n\
   \x20 z := int.add(1, 2);\n\
   \x20 h := Heap.write(h, o, Acc.f, 1);\n\
   \x20 check [own]: Heap.read(h, o, Acc.f) == 1;\n};\n")

/--
info: oldcompound.core.st: Core DDM translation errors: |
old: expected an identifier, got |Heap.read|(h, o, Acc.f) (write `Heap.read(old h, o, f)` rather
than `old(Heap.read(h, o, f))`)
-/
#guard_msgs (whitespace := lax) in
#eval readVerify "oldcompound.core.st"
  ("program Core;\n\n" ++
   "const Acc.f : Field int;\nprocedure Own(o : Ref, inout h : Heap)\n\
   spec { ensures [kept]: old(Heap.read(h, o, Acc.f)) == Heap.read(h, o, Acc.f); }\n{\n\
   \x20 h := Heap.write(h, o, Acc.f, 1);\n};\n")

/-! The split-header shape keeps the position mapping exact: the same undeclared
assignment target as `usererr.core.st`, with the header on two lines, reports at the
user's own lines, one lower. -/

/--
info: usersplit.core.st: usersplit.core.st((5, 0)-(10, 2)) ❌ Type checking error. |
Procedure 'Own': variable 'z' is modified but is not an output parameter or a local variable
-/
#guard_msgs (whitespace := lax) in
#eval readVerify "usersplit.core.st"
  ("program\n  Core;\n\n" ++
   "const Acc.f : Field int;\nprocedure Own(o : Ref, inout h : Heap)\n{\n\
   \x20 z := int.add(1, 2);\n\
   \x20 h := Heap.write(h, o, Acc.f, 1);\n\
   \x20 check [own]: Heap.read(h, o, Acc.f) == 1;\n};\n")

/-! ## Reporting results on the concrete source

The summary includes the concrete allocator’s checked postconditions. -/

/--
info: summary: All 4 goals passed.
marked sarif messages: 0 of 4
first sarif message: Always true if reached, reachability unknown
-/
#guard_msgs (whitespace := lax) in
#eval do
  let p ← fixture "FailoverReturnFixed"
  match ← (Core.verifyProgram p opts).toBaseIO with
  | .ok rs =>
    IO.println s!"summary: {Core.passedSummaryLine rs}"
    let msgs := rs.toList.map fun (r : Core.VCResult) => match r.outcome with
      | .ok o => Core.Sarif.sarifMessage r o
      | .error _ => ""
    let marked := msgs.filter (fun (m : String) => m.endsWith " (outside the proved fragment)")
    IO.println s!"marked sarif messages: {marked.length} of {msgs.length}"
    IO.println s!"first sarif message: {msgs.headD ""}"
  | .error e => IO.println s!"error: {e}"

/-! The contrast: an all-pass heap-free run's summary line and SARIF messages carry
no note. -/

private def heapFreePassDDM : StrataDDM.Program :=
#strata
program Core;

procedure Q(x : int, out y : int)
{
  y := x;
  check [same]: y == x;
};
#end

private def heapFreePass : Core.Program :=
  match strataProgramToCore heapFreePassDDM with
  | .ok p => p
  | .error e => panic! e -- nopanic:ok

/--
info: summary: All 1 goals passed.
marked sarif messages: 0 of 1
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  match ← (Core.verifyProgram heapFreePass opts).toBaseIO with
  | .ok rs =>
    IO.println s!"summary: {Core.passedSummaryLine rs}"
    let msgs := rs.toList.map fun (r : Core.VCResult) => match r.outcome with
      | .ok o => Core.Sarif.sarifMessage r o
      | .error _ => ""
    let marked := msgs.filter (fun (m : String) => m.endsWith " (outside the proved fragment)")
    IO.println s!"marked sarif messages: {marked.length} of {msgs.length}"
  | .error e => IO.println s!"error: {e}"

/-! The per-field transformation marks results; direct concrete-source verification uses the
    stock statuses. -/

#eval show IO Unit from do
  let heap ← fixture "TwoObjects"
  let injective ← textClient "refInjection" "const live : Map Ref bool;
    function g(r : Ref) : int;
    axiom [g_inj]: forall r1 : Ref, r2 : Ref :: live[r1] && live[r2] && g(r1) == g(r2) ==> r1 == r2;
    procedure probe(inout h : Heap, p : Ref, q : Ref) {
      assume live[p] && live[q];
      assume g(p) == g(q); check [injective]: p == q;
    };"
  let copy ← textClient "heapCopy" "procedure probe(inout h : Heap) {
    var h0 : Heap := h; check [same]: h == h0;
  };"
  for layout in StrataTest.CounterFixtures.layouts do
    let split := layout.isSome
    let phases := Strata.Core.corePipelinePhases opts
    let phases := match layout with
      | some ph => ph :: phases
      | none => phases
    let .ok route := Core.ValidatedPipeline.ofListFrom Core.ProgramFactSet.empty phases
      | throw (IO.userError "invalid custom pipeline")
    for (program, label, marked) in
        [(heap, "secondIsA", true), (injective, "injective", true),
         (heapFreePass, "same", false)] do
      let results ← (Core.verifyProgram program opts (pipeline := some route)).toIO IO.userError
      let some goal := results.find? (·.obligation.label == label)
        | throw (IO.userError s!"missing {label}")
      unless goal.formatOutcome == (if marked && split then "✅ pass (outside the proved fragment)"
                                    else "✅ pass") do
        throw (IO.userError s!"unexpected {label} verdict: {goal.formatOutcome}")
    match ← (Core.verifyProgram copy opts (pipeline := some route)).toBaseIO with
    | .error e =>
      unless e.contains "heap equality" do
        throw (IO.userError s!"unexpected rejection of heap copy: {e}")
    | .ok _ =>
      throw (IO.userError s!"{StrataTest.CounterFixtures.layoutName layout} admitted a heap copy")


/-- info: the per-field split rejects heap equality on direct phase entry -/
#guard_msgs in
#eval show IO Unit from do
  -- The offending procedure is injected into an already-elaborated program, so
  -- elaboration never sees it: the refusal below is the split's own gate at
  -- direct phase entry, not an admission error.
  let base ← textClient "direct-layout-gate.core.st"
    "procedure fine(inout h : Heap) { check [t]: true; };"
  let elaborated ← IO.ofExcept ((Concrete.elaborate base).mapError (·.message))
  let extra ← textClient "direct-layout-gate-extra.core.st"
    "procedure compare(inout h : Heap) { check [identity]: h == h; };"
  let some proc := extra.decls.find? (·.name.name == "compare")
    | throw (IO.userError "missing the injected procedure")
  let withBad := { elaborated with decls := elaborated.decls ++ [proc] }
  match phaseOn Strata.Core.passPerFieldModel withBad with
  | .error msg =>
    unless msg.contains "heap equality" do
      throw (IO.userError s!"the per-field split reported a different error: {msg}")
  | .ok _ => throw (IO.userError "the per-field split lowered an unsupported heap equality")
  IO.println "the per-field split rejects heap equality on direct phase entry"

/-! A source model can contain a non-null reference which no allocation history
    ever allocates. Both concrete layouts also have heap values marking that reference
    live, so an axiom over *all* those heaps would force the sentinel to be null. No
    axiom binds a heap: elaboration refuses it at the top level and attached to a
    function, as a free heap parameter or a bound heap. -/

/-- info: elaboration rejects the heap axioms and retains the scalar axiom and client checks -/
#guard_msgs in
#eval show IO Unit from do
  let scalar := "const sentinel : Ref;\nconst n : int;\n\
     function Dead(h : Heap, r : Ref) : bool { true }\n\
     axiom [ordinary]: n == 6;\n"
  let probe := "procedure Probe(inout h : Heap) spec { requires [ghost]: sentinel != Ref.null; } {\n\
       check [bodyAndAxiom]: Dead(h,sentinel) && n == 6;\n\
       check [ghostIsNull]: sentinel == Ref.null;\n\
     };"
  let sentinel ← textClient "never-allocated-sentinel.core.st" (scalar ++
    "axiom [neverAllocSentinel] (h : Heap, r : Ref) { Heap.allocated(h,r) }:\n\
       Dead(h,r) == (r != sentinel || !Heap.allocated(h,r));\n" ++ probe)
  match Concrete.elaborate sentinel with
  | .error msg =>
    unless msg.message.contains "axiom neverAllocSentinel: an axiom may not bind a heap" do
      throw (IO.userError s!"unexpected diagnostic: {msg.message}")
  | .ok _ => throw (IO.userError "elaboration admitted the heap axiom")
  let p ← textClient "never-allocated-sentinel-scalar.core.st" (scalar ++ probe)
  let attach (ax : Expr) : Program := { p with decls := p.decls.map fun d => match d with
    | .func f md => if f.name.name == "Dead" then .func { f with axioms := [ax] } md else d
    | _ => d }
  let prepare (input : Program) : IO Program :=
    IO.ofExcept ((Concrete.elaborate input).mapError (·.message))
  let dead (h : Expr) := mkCall "Bool.Not" [mkCall "Heap.allocated" [h, mkCall "sentinel" []]]
  let noTr := Lambda.LExpr.noTrigger heapLoc
  let bound : Expr := .quant heapLoc .all "x" (some .int) noTr
    (.quant heapLoc .all "j" (some heapTy) noTr (dead (.bvar heapLoc 0)))
  for ax in [dead (.read heapLoc "h" none), bound] do
    match Concrete.elaborate (attach ax) with
    | .error msg =>
      unless msg.message.contains "function Dead: an axiom may not bind a heap" do
        throw (IO.userError s!"unexpected diagnostic: {msg.message}")
    | .ok _ => throw (IO.userError "elaboration admitted the heap-ranging axiom")
  let r : Expr := .read heapLoc "r" none
  let p := attach (.eq heapLoc r r)
  let typed ← prepare p
  let (_, lowered) ← IO.ofExcept (phaseOn Strata.Core.passPerFieldModel typed)
  let names := lowered.decls.map (·.name.name)
  unless names.contains "ordinary" &&
      (lowered.decls.flatMap Core.Decl.functions).any (fun f =>
        f.name.name == "Dead" && f.body.isSome && f.axioms.any (·.collectFvarNames.contains "r")) do
    throw (IO.userError "perFieldModel: wrong set of translated definitions or assumptions")
  let results ← StrataTest.CounterFixtures.verifyLayout p (some Strata.Core.passPerFieldModel) opts
  for (label, valid) in [("bodyAndAxiom", true), ("ghostIsNull", false)] do
    let some r := results.find? (·.obligation.label == label)
      | throw (IO.userError s!"missing {label}")
    let .ok outcome := r.outcome | throw (IO.userError s!"perFieldModel: no verdict for {label}")
    unless outcome.isPass == valid do
      throw (IO.userError s!"perFieldModel: {label}: {r.formatOutcome}")
  IO.println "elaboration rejects the heap axioms and retains the scalar axiom \
    and client checks"

/- An axiom stating `flag` through a function of every heap binds a heap and is refused.
   Its binder-free equivalent states `flag` directly, and every procedure, with a heap or
   without, proves it on both layouts. -/
#eval show IO Unit from do
  let lifted ← textClient "lifted-flag.core.st"
    "const flag : bool;\n\
     function always(h : Heap) : bool { true }\n\
     axiom [liftFlag] (h : Heap): always(h) == flag;\n\
     procedure |check|(inout h : Heap) { check [withHeap]: flag; };"
  match Concrete.elaborate lifted with
  | .error msg =>
    unless msg.message.contains "axiom liftFlag: an axiom may not bind a heap" do
      throw (IO.userError s!"unexpected diagnostic: {msg.message}")
  | .ok _ => throw (IO.userError "elaboration admitted the heap axiom")
  let p ← textClient "binder-free-flag.core.st"
    "const flag : bool;\n\
     axiom [liftFlag]: flag == true;\n\
     procedure |check|(inout h : Heap) { check [withHeap]: flag; check [notFlag]: !flag; };\n\
     procedure scalar() { check [withoutHeap]: flag; };"
  for layout in StrataTest.CounterFixtures.layouts do
    let site := StrataTest.CounterFixtures.layoutName layout
    let results ← StrataTest.CounterFixtures.verifyLayout p layout opts
    for (label, valid) in [("withHeap", true), ("withoutHeap", true), ("notFlag", false)] do
      let some r := results.find? (·.obligation.label == label)
        | throw (IO.userError s!"{site}: missing {label}")
      unless r.isSuccess == valid do
        throw (IO.userError s!"{site}/{label}: {r.formatOutcome}")

end
