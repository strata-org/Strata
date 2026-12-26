/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Pipeline
meta import StrataCortex.Implementation.Interpret
meta import Strata.Languages.Core.IncrementalSolve

/-!
# The per-field heap on the route to Core

Wire programs lowered with `HeapRoute.perField` (`Cortex.toCoreProgram (route := .perField)`)
and verified with Z3 under `--vcgen symexec`, which runs the CFG bodies as emitted; the `monolithic`
default is run on the same programs for comparison.
-/

open Strata Imperative Cortex.Wire

namespace Cortex.PerFieldHeapTest

meta section

def at_ (n : Nat) : FileRange :=
  { file := .file "T.cortex", range := { start := ⟨n⟩, stop := ⟨n + 1⟩ } }

def account : Ty := .named "Account"
def obj : Ty := .named "Obj"
def holder : Ty := .named "Holder"

/-- A procedure with one block and no outputs, which is not an entry, so its heap is
arbitrary. -/
def proc (name : String) (inputs : List Param) (cmds : List Cmd)
    (pre : List Wire.Precondition := []) : Wire.Procedure :=
  { name, inputs, outputs := [], throws := none, requires := pre, entry := false,
    source := at_ 0,
    body := some { entry := "b0", handlers := [],
                   blocks := [{ label := "b0", transfer := .finish (at_ 0), cmds }] } }

/-- `Account` has two `int` fields; `Holder.f` holds an `Obj`, which has the subtypes `A` and
`B`, so that field admits three tags. -/
def program (procedures : List Wire.Procedure) : Wire.Program :=
  { composites := [{ name := "Account", extending := [],
                     fields := [{ name := "balance", ty := .int },
                                { name := "count", ty := .int }] },
                   { name := "Obj", extending := [], fields := [] },
                   { name := "A", extending := ["Obj"], fields := [] },
                   { name := "B", extending := ["Obj"], fields := [] },
                   { name := "Holder", extending := [], fields := [{ name := "f", ty := obj }] }],
    constrained := [], procedures }

def core (w : Wire.Program) (route : HeapRoute) : Except String Core.Program := do
  Cortex.toCoreProgram (← Cortex.wireToCortex w) (route := route)

/-- Each obligation of `p` with Z3's verdict. The verifier's trace output is dropped. -/
def verifyLines (p : Core.Program) (arrays : Bool := false) : IO (List String) := do
  let opts : Core.VerifyOptions :=
    { Core.VerifyOptions.quiet with
        solver := "z3", solverTimeout := 60, parallelWorkers := 1, useArrayTheory := arrays,
        vcgen := .symexec .default }
  let (_, lines) ← IO.FS.withIsolatedStreams <| IO.FS.withTempDir fun dir => do
    match ← (Core.verify p dir opts).toBaseIO with
    | .ok r => pure (r.toList.map fun v => s!"{v.obligation.label}: {v.formatOutcome}")
    | .error e => pure [s!"verify error: {e.message}"]
  return lines

def verdicts (w : Wire.Program) (route : HeapRoute) (arrays : Bool := false) : IO Unit := do
  for line in ← verifyLines (← IO.ofExcept (core w route)) arrays do IO.println line

/-! ## What the lowering emits

`deposit` writes `balance`; `client` reads `count`, calls `deposit`, and reads `count` again.
Under `perField`, `deposit` takes only `$heap$Account.balance`, inout, and `client` takes that
map inout and `$heap$Account.count` as an input. No `$Box`, `$Field` or `$Heap` datatype is
declared. -/

def deposit : Wire.Procedure :=
  proc "deposit" [{ name := "a", ty := account }, { name := "v", ty := .int }] [
    .init "b" .int none (at_ 1), .readField "b" (.var "a") "Account" "balance" (at_ 1),
    .writeField (.var "a") "Account" "balance" (.op "Int.Add" [.var "b", .var "v"]) (at_ 2)]

def client (name : String) (field : String) (last : List Cmd) : Wire.Procedure :=
  proc name [{ name := "a", ty := account }, { name := "b", ty := account }] ([
    .init "c0" .int none (at_ 1), .readField "c0" (.var "b") "Account" field (at_ 1),
    .call [] "deposit" [.var "a", .int 5] (at_ 2),
    .init "c1" .int none (at_ 3), .readField "c1" (.var "b") "Account" field (at_ 3)] ++ last)

def countKept : Wire.Program :=
  program [deposit,
    client "client" "count" [.assert "countKept" (.eq (.var "c0") (.var "c1")) none (at_ 4)]]

def showCore (w : Wire.Program) (route : HeapRoute) : IO Unit := do
  match Cortex.toCoreProgram (← IO.ofExcept (Cortex.wireToCortex w)) (route := route) with
  | .error e => IO.println s!"error: {e}"
  | .ok p => IO.println (Core.formatProgram p).pretty

partial def headOpHasType (name : String) (ty : Core.CoreLParams.mono.TypeType) : Expr → Bool
  | .op _ n (some actual) => n.name == name && actual == ty
  | .app _ f _ => headOpHasType name ty f
  | _ => false

partial def containsOpWithType (name : String) (ty : Core.CoreLParams.mono.TypeType) : Expr → Bool
  | .op _ n (some actual) => n.name == name && actual == ty
  | .app _ f a => containsOpWithType name ty f || containsOpWithType name ty a
  | .ite _ c t e =>
      containsOpWithType name ty c || containsOpWithType name ty t || containsOpWithType name ty e
  | .eq _ a b => containsOpWithType name ty a || containsOpWithType name ty b
  | .abs _ _ _ e => containsOpWithType name ty e
  | .quant _ _ _ _ trigger e =>
      containsOpWithType name ty trigger || containsOpWithType name ty e
  | _ => false

/-- Every operator introduced by the per-field encoding carries its exact type. -/
def perFieldOpsTyped : Bool :=
  match Cortex.wireToCortex (program []) with
  | .error _ => false
  | .ok p =>
    let ops := LowerHeapPerField.perFieldOps p
    let mapInt := LowerHeapPerField.mapTy Lambda.LMonoTy.int Lambda.LMonoTy.int
    let composite := tcon LowerComposites.compositeTy
    let typeTag := tcon LowerComposites.typeTagTy
    let refTy := Lambda.LMonoTy.arrow composite Lambda.LMonoTy.int
    let readOk := match ops.readField { owner := "Account", field := "balance" }
        (.read default (.var ⟨"o", ()⟩) none) with
      | .ok e =>
          headOpHasType "select" (Lambda.LMonoTy.arrow mapInt
            (Lambda.LMonoTy.arrow Lambda.LMonoTy.int Lambda.LMonoTy.int)) e &&
          containsOpWithType LowerComposites.refAccessor refTy e
      | .error _ => false
    let writeOk := match ops.writeField { owner := "Account", field := "balance" }
        (.read default (.var ⟨"o", ()⟩) none) (.read default (.var ⟨"v", ()⟩) none) .empty with
      | .ok [.cmd (.set _ (.det e) _)] =>
          headOpHasType "update" (Lambda.LMonoTy.arrow mapInt
            (Lambda.LMonoTy.arrow Lambda.LMonoTy.int
              (Lambda.LMonoTy.arrow Lambda.LMonoTy.int mapInt))) e &&
          containsOpWithType LowerComposites.refAccessor refTy e
      | _ => false
    let allocOk := match ops.alloc ⟨"o", ()⟩ "Account" .empty with
      | [.cmd (.set _ (.det ref) _), .cmd (.set _ (.det next) _)] =>
          headOpHasType LowerComposites.compositeCtor
            (Lambda.LMonoTy.arrow Lambda.LMonoTy.int
              (Lambda.LMonoTy.arrow typeTag composite)) ref &&
          containsOpWithType (LowerComposites.tagCtor "Account") typeTag ref &&
          headOpHasType "Int.Add" (Lambda.LMonoTy.arrow Lambda.LMonoTy.int
            (Lambda.LMonoTy.arrow Lambda.LMonoTy.int Lambda.LMonoTy.int)) next
      | _ => false
    let allocated := ops.allocated (.read default (.var ⟨"o", ()⟩) none)
    readOk && writeOk && allocOk &&
      headOpHasType "Int.Lt" (Lambda.LMonoTy.arrow Lambda.LMonoTy.int
        (Lambda.LMonoTy.arrow Lambda.LMonoTy.int Lambda.LMonoTy.bool)) allocated &&
      containsOpWithType LowerComposites.refAccessor refTy allocated &&
      headOpHasType "Int.Le" (Lambda.LMonoTy.arrow Lambda.LMonoTy.int
        (Lambda.LMonoTy.arrow Lambda.LMonoTy.int Lambda.LMonoTy.bool))
        (ops.monotone (.read default (.var ⟨"n0", ()⟩) none) (.read default (.var ⟨"n1", ()⟩) none))

#guard perFieldOpsTyped

/--
info: program Core;

datatype $TypeTag {
  Account$TypeTag(),
  Obj$TypeTag(),
  A$TypeTag(),
  B$TypeTag(),
  Holder$TypeTag()
};
datatype $Composite {
  $MkComposite(ref : int, typeTag : $TypeTag)
};
function $tagOfRef (r : int) : $TypeTag;
procedure deposit (a : $Composite, v : int, $heapNext : int, inout $heap$Account.balance : Map int int)
spec {
  free requires [requires_0]: int.le(0, $Composite..ref!(a)) && (int.lt($Composite..ref!(a), $heapNext) && $Composite..typeTag!(a) == $tagOfRef($Composite..ref!(a)));
  free ensures [|Heap.grows|]: int.le($heapNext, $heapNext);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_Account_0]: $Composite..typeTag!(a) == Account$TypeTag && (int.le(0, $Composite..ref!(a)) && (int.lt($Composite..ref!(a), $heapNext) && $Composite..typeTag!(a) == $tagOfRef($Composite..ref!(a))));
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $heapNext);
    goto $exnEntry;
  }
  $exnEntry: {
    goto b0;
  }
  b0: {
    var b : int;
    b := $heap$Account.balance[$Composite..ref!(a)];
    $heap$Account.balance[$Composite..ref!(a)] := int.add(b, v);
    return;
  }
};
procedure client (a : $Composite, b : $Composite, $heapNext : int, inout $heap$Account.balance : Map int int, $heap$Account.count : Map int int)
spec {
  free requires [requires_0]: int.le(0, $Composite..ref!(a)) && (int.lt($Composite..ref!(a), $heapNext) && $Composite..typeTag!(a) == $tagOfRef($Composite..ref!(a)));
  free requires [requires_1]: int.le(0, $Composite..ref!(b)) && (int.lt($Composite..ref!(b), $heapNext) && $Composite..typeTag!(b) == $tagOfRef($Composite..ref!(b)));
  free ensures [|Heap.grows|]: int.le($heapNext, $heapNext);
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_Account_0]: $Composite..typeTag!(a) == Account$TypeTag && (int.le(0, $Composite..ref!(a)) && (int.lt($Composite..ref!(a), $heapNext) && $Composite..typeTag!(a) == $tagOfRef($Composite..ref!(a))));
    assume [constraint_Account_1]: $Composite..typeTag!(b) == Account$TypeTag && (int.le(0, $Composite..ref!(b)) && (int.lt($Composite..ref!(b), $heapNext) && $Composite..typeTag!(b) == $tagOfRef($Composite..ref!(b))));
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $heapNext);
    goto $exnEntry;
  }
  $exnEntry: {
    goto b0;
  }
  b0: {
    var c0 : int;
    c0 := $heap$Account.count[$Composite..ref!(b)];
    call deposit(a, 5, $heapNext, inout $heap$Account.balance);
    var c1 : int;
    c1 := $heap$Account.count[$Composite..ref!(b)];
    check [countKept]: c0 == c1;
    return;
  }
};
-/
#guard_msgs in
#eval showCore countKept .perField

/-! ## Z3's verdicts

Each check that must verify comes with a control that must not.
- `raw`: read-after-write of an `int` field;
- `frameSame`: a write to `o.balance` leaves `o.count` unchanged;
- `frameTwo`: a write to `o1.balance` leaves `o2.balance` unchanged when the two differ;
  `frameTwoNoPre` has no such precondition;
- `refRAW`: read-after-write of a reference field, whose value carries a tag;
  `refTagWrong` stores an `A` and claims a `B` was read.
-/

def raw (name : String) (last : List Cmd) : Wire.Procedure :=
  proc name [{ name := "o", ty := account }] ([
    .writeField (.var "o") "Account" "balance" (.int 1) (at_ 1),
    .init "x" .int none (at_ 2), .readField "x" (.var "o") "Account" "balance" (at_ 2)] ++ last)

def frameSame (name : String) (last : List Cmd) : Wire.Procedure :=
  proc name [{ name := "o", ty := account }] ([
    .init "w0" .int none (at_ 1), .readField "w0" (.var "o") "Account" "count" (at_ 1),
    .writeField (.var "o") "Account" "balance" (.int 1) (at_ 2),
    .init "w1" .int none (at_ 3), .readField "w1" (.var "o") "Account" "count" (at_ 3)] ++ last)

def frameTwo (name : String) (pre : Bool) (last : List Cmd) : Wire.Procedure :=
  proc name [{ name := "o1", ty := account }, { name := "o2", ty := account }]
    ([.init "a" .int none (at_ 1), .readField "a" (.var "o2") "Account" "balance" (at_ 1),
      .writeField (.var "o1") "Account" "balance" (.int 1) (at_ 2),
      .init "b" .int none (at_ 3), .readField "b" (.var "o2") "Account" "balance" (at_ 3)] ++ last)
    (if pre then [{ cond := .op "Bool.Not" [.eq (.var "o1") (.var "o2")], summary := none }] else [])

def refRAW (name : String) (last : List Cmd) : Wire.Procedure :=
  proc name [{ name := "h", ty := holder }, { name := "p", ty := obj }] ([
    .writeField (.var "h") "Holder" "f" (.var "p") (at_ 1),
    .init "q" obj none (at_ 2), .readField "q" (.var "h") "Holder" "f" (at_ 2)] ++ last)

def assertFalse (label : String) : List Cmd := [.assert label (.bool false) none (at_ 9)]

def local_ : Wire.Program :=
  program [
    raw "raw" [.assert "raw" (.eq (.var "x") (.int 1)) none (at_ 3)],
    raw "rawWrong" [.assert "rawWrong" (.eq (.var "x") (.int 2)) none (at_ 3)],
    frameSame "frameSame" [.assert "frameSame" (.eq (.var "w0") (.var "w1")) none (at_ 4)],
    frameSame "frameSameFalse" (assertFalse "frameSameFalse"),
    frameTwo "frameTwo" true [.assert "frameTwo" (.eq (.var "a") (.var "b")) none (at_ 4)],
    frameTwo "frameTwoFalse" true (assertFalse "frameTwoFalse"),
    frameTwo "frameTwoNoPre" false
      [.assert "frameTwoNoPre" (.eq (.var "a") (.var "b")) none (at_ 4)],
    refRAW "refRAW" [.assert "refRAW" (.eq (.var "q") (.var "p")) none (at_ 3)],
    refRAW "refRAWFalse" (assertFalse "refRAWFalse"),
    proc "refTagWrong" [{ name := "h", ty := holder }] [
      .init "p" (.named "A") none (at_ 1), .new "p" "A" (at_ 1),
      .writeField (.var "h") "Holder" "f" (.var "p") (at_ 2),
      .init "q" obj none (at_ 3), .readField "q" (.var "h") "Holder" "f" (at_ 3),
      .init "isB" .bool none (at_ 4), .instanceOf "isB" (.var "q") (.named "B") (at_ 4),
      .assert "refTagWrong" (.var "isB") none (at_ 5)]]

/--
info: raw: ✅ pass
rawWrong: ❓ unknown
frameSame: ✅ pass
frameSameFalse: ❌ fail
frameTwo: ✅ pass
frameTwoFalse: ❌ fail
frameTwoNoPre: ❓ unknown
refRAW: ✅ pass
refRAWFalse: ❓ unknown
refTagWrong: ❓ unknown
-/
#guard_msgs in
#eval verdicts local_ .perField
/--
info: raw: ✅ pass
rawWrong: ❌ fail
frameSame: ✅ pass
frameSameFalse: ❌ fail
frameTwo: ✅ pass
frameTwoFalse: ❌ fail
frameTwoNoPre: ❌ fail
refRAW: ✅ pass
refRAWFalse: ❌ fail
refTagWrong: ❌ fail
-/
#guard_msgs in
#eval verdicts local_ .perField (arrays := true)

/-! ## Frames across calls, with no contracts

- `countKept`: `deposit(a, 5)` writes only `balance`, so `b.count` is unchanged. Under
  `perField` the map of `count` is not an output of `deposit`, so the caller keeps it; under
  `monolithic` the whole heap is havocked at the call.
- `balanceKept` claims `b.balance` is unchanged, which is false when `a` and `b` are the same
  object: it holds under neither.
- `allocKept`: `alloc()` allocates an `Account` and writes no field, so `x.balance` survives
  the call under `perField`; under `monolithic`, `alloc` writes `$heap`.
- `countKeptFalse` and `allocKeptFalse`, `assert false` after the call, hold under neither, so
  the paths are not vacuous.

A check that does not hold here is reported as unknown, not as a failure: its counterexample runs
through a call to `deposit` or `alloc`, which have bodies but no postconditions, so call
elimination replaces the call by a havoc of its outputs, which over-approximates the body, and
marks it (`Core.CallElim.callElimHavocPrefix`). Calls to procedures without bodies mean their
contracts. Their controls below fail under `perField`; the monolithic route reports them as
unknown. A call to an opaque procedure also means its contract, and the monolithic route takes
an opaque callee as a heap writer, as one without a body: its control also fails under
`perField` and is unknown under the monolithic route. Neither route verifies the false
claims. -/

def alloc : Wire.Procedure :=
  proc "alloc" [] [.init "n" account none (at_ 1), .new "n" "Account" (at_ 1)]

def allocClient (name : String) (last : List Cmd) : Wire.Procedure :=
  proc name [{ name := "x", ty := account }] ([
    .writeField (.var "x") "Account" "balance" (.int 1) (at_ 1),
    .call [] "alloc" [] (at_ 2),
    .init "y" .int none (at_ 3), .readField "y" (.var "x") "Account" "balance" (at_ 3)] ++ last)

def calls : Wire.Program :=
  program [deposit, alloc,
    client "countKept" "count" [.assert "countKept" (.eq (.var "c0") (.var "c1")) none (at_ 4)],
    client "countKeptFalse" "count" (assertFalse "countKeptFalse"),
    client "balanceKept" "balance"
      [.assert "balanceKept" (.eq (.var "c0") (.var "c1")) none (at_ 4)],
    allocClient "allocKept" [.assert "allocKept" (.eq (.var "y") (.int 1)) none (at_ 4)],
    allocClient "allocKeptFalse" (assertFalse "allocKeptFalse")]

/--
info: countKept: ✅ pass
countKeptFalse: ❓ unknown
balanceKept: ❓ unknown
allocKept: ✅ pass
allocKeptFalse: ❓ unknown
-/
#guard_msgs in
#eval verdicts calls .perField
/--
info: countKept: ❓ unknown
countKeptFalse: ❓ unknown
balanceKept: ❓ unknown
allocKept: ❓ unknown
allocKeptFalse: ❓ unknown
-/
#guard_msgs in
#eval verdicts calls .monolithic

/-! ## Allocators, bodiless callees and the Java prelude

- `transKept`: `allocTwice` allocates through `alloc`, so it is an allocator by the fixpoint; the
  snapshot and `heapMonotone` are emitted around the call. The program has the prelude `java`,
  so each `new Account` initializes `balance` and `count` to `0` (the JVM's defaults), a write
  of the `balance` map, and `x.balance` is not known after the call.
- `dispatchKept`: `Base$m` does nothing and `Sub$m` allocates, initializing `balance` as above;
  the virtual call becomes a dispatch over both, and `x.balance` is not known after it.
- `stubUnknown`: `libAll` has no body, so it writes every map, and `x.count` is not kept.
- `stubModifiesNone`: `libNone` has no body and an empty `modifies` clause. The heap is not a
  global the clause can name, so the lowering adds its globals to every clause, and `x.count` is
  still not kept. `opaqueKept`: `opaqueNoop` has an opaque body that touches no field and an empty
  `modifies` clause; a call of it takes its contract, so `x.count` is not kept either. The three
  controls fail under `perField` and are unknown under the monolithic route, which takes an
  opaque callee as a heap writer, as a bodiless one. Neither route verifies the false claims.
- `transWriter` and `transStub`: a write two calls deep (`mid` calls `setBal`), and a bodiless
  callee two calls deep (`midStub` calls `libAll`), reach the caller by `LowerGlobals`' fixpoint
  over the call graph, so neither field is kept; `mid` and `midStub` have bodies, so these are
  unknown.
- `freshDistinct`: after a call that allocates, a fresh object differs from an input; this needs
  the `allocated` assumption on the input, the snapshot and `heapMonotone` around the call.
- `divKept`: `java$idiv` allocates an `ArithmeticException` on a zero divisor and writes no
  field, so `o.balance` survives the division. -/

def allocTwice : Wire.Procedure :=
  proc "allocTwice" [] [.call [] "alloc" [] (at_ 1), .call [] "alloc" [] (at_ 2)]

def keptAcross (name : String) (field : String) (call : Cmd) (last : List Cmd) : Wire.Procedure :=
  proc name [{ name := "x", ty := account }] ([
    .writeField (.var "x") "Account" field (.int 1) (at_ 1), call,
    .init "y" .int none (at_ 3), .readField "y" (.var "x") "Account" field (at_ 3)] ++ last)

def method (owner : String) (cmds : List Cmd) : Wire.Procedure :=
  proc s!"{owner}$m" [{ name := "this", ty := .named owner }] cmds

def stub (name : String) : Wire.Procedure :=
  { name, inputs := [], outputs := [], throws := none, requires := [], entry := false,
    source := at_ 0, body := none }

/-- A procedure without a body that declares it modifies no global. -/
def stubModifiesNone : Wire.Procedure := { stub "libNone" with modifies := some [] }

/-- A procedure with an opaque body that touches no field, declared to modify no global. -/
def opaqueNoop : Wire.Procedure :=
  let q := proc "opaqueNoop" [] []
  { q with body := q.body.map fun b => { b with isOpaque := true }, modifies := some [] }

def divKept : Wire.Procedure :=
  { proc "divKept"
      [{ name := "x", ty := account }, { name := "n", ty := .bv 32 },
       { name := "d", ty := .bv 32 }] [
      .init "q" (.bv 32) none (at_ 0),
      .writeField (.var "x") "Account" "balance" (.int 1) (at_ 1),
      .call ["q"] "java$idiv" [.var "n", .var "d"] (at_ 2),
      .init "y" .int none (at_ 3), .readField "y" (.var "x") "Account" "balance" (at_ 3),
      .assert "divKept" (.eq (.var "y") (.int 1)) none (at_ 4)] with
    throws := some "java.lang.ArithmeticException" }

def setBal : Wire.Procedure :=
  proc "setBal" [{ name := "a", ty := account }]
    [.writeField (.var "a") "Account" "balance" (.int 2) (at_ 1)]

def mid : Wire.Procedure :=
  proc "mid" [{ name := "a", ty := account }] [.call [] "setBal" [.var "a"] (at_ 1)]

def midStub : Wire.Procedure := proc "midStub" [] [.call [] "libAll" [] (at_ 1)]

def freshDistinct : Wire.Procedure :=
  proc "freshDistinct" [{ name := "x", ty := account }] [
    .call [] "alloc" [] (at_ 1),
    .init "n" account none (at_ 2), .new "n" "Account" (at_ 2),
    .assert "freshDistinct" (.op "Bool.Not" [.eq (.var "x") (.var "n")]) none (at_ 3)]

def allocators : Wire.Program :=
  { composites := [{ name := "Account", extending := [],
                     fields := [{ name := "balance", ty := .int },
                                { name := "count", ty := .int }] },
                   { name := "Base", extending := [], fields := [] },
                   { name := "Sub", extending := ["Base"], fields := [] },
                   { name := "java.lang.ArithmeticException", extending := [], fields := [] }],
    constrained := [], preludes := ["java"],
    procedures := [alloc, allocTwice, setBal, mid, midStub,
      method "Base" [],
      method "Sub" [.init "n" account none (at_ 1), .new "n" "Account" (at_ 1)],
      stub "libAll", stubModifiesNone, opaqueNoop,
      keptAcross "transKept" "balance" (.call [] "allocTwice" [] (at_ 2))
        [.assert "transKept" (.eq (.var "y") (.int 1)) none (at_ 4)],
      { keptAcross "dispatchKept" "balance" (.virtualCall [] "Base" "m" [.var "b"] (at_ 2))
          [.assert "dispatchKept" (.eq (.var "y") (.int 1)) none (at_ 4)] with
        inputs := [{ name := "x", ty := account }, { name := "b", ty := .named "Base" }] },
      keptAcross "stubUnknown" "count" (.call [] "libAll" [] (at_ 2))
        [.assert "stubUnknown" (.eq (.var "y") (.int 1)) none (at_ 4)],
      keptAcross "stubModifiesNone" "count" (.call [] "libNone" [] (at_ 2))
        [.assert "stubModifiesNone" (.eq (.var "y") (.int 1)) none (at_ 4)],
      keptAcross "opaqueKept" "count" (.call [] "opaqueNoop" [] (at_ 2))
        [.assert "opaqueKept" (.eq (.var "y") (.int 1)) none (at_ 4)],
      keptAcross "transWriter" "balance" (.call [] "mid" [.var "x"] (at_ 2))
        [.assert "transWriter" (.eq (.var "y") (.int 1)) none (at_ 4)],
      keptAcross "transStub" "count" (.call [] "midStub" [] (at_ 2))
        [.assert "transStub" (.eq (.var "y") (.int 1)) none (at_ 4)],
      freshDistinct,
      divKept] }

/--
info: transKept: ❓ unknown
dispatchKept: ❓ unknown
stubUnknown: ❌ fail
stubModifiesNone: ❌ fail
opaqueKept: ❌ fail
transWriter: ❓ unknown
transStub: ❓ unknown
freshDistinct: ✅ pass
divKept: ✅ pass
-/
#guard_msgs in
#eval verdicts allocators .perField
/--
info: transKept: ❓ unknown
dispatchKept: ❓ unknown
stubUnknown: ❓ unknown
stubModifiesNone: ❓ unknown
opaqueKept: ❓ unknown
transWriter: ❓ unknown
transStub: ❓ unknown
freshDistinct: ✅ pass
divKept: ❓ unknown
-/
#guard_msgs in
#eval verdicts allocators .monolithic

/-! ## A callee that writes, then throws

`writeThrow` sets `o.balance := 7` and throws an `Exn`. `catchKept` writes `balance` and `count`
before the call and reads both in the catch-all handler. The callee's write reaches the handler,
so `throwBalance` holds under neither encoding; `count` is not written by the callee, so
`throwCountKept` holds under `perField` and is lost under `monolithic`. -/

def writeThrow : Wire.Procedure :=
  { proc "writeThrow" [{ name := "o", ty := account }] [
      .writeField (.var "o") "Account" "balance" (.int 7) (at_ 1),
      .init "x" (.named "Exn") none (at_ 2), .new "x" "Exn" (at_ 2),
      .throw (.var "x") none (at_ 2)] with throws := some "Exn" }

/-- A handler that catches everything: after call elimination the type of the exception a
callee throws is unconstrained, so a handler for `Exn` alone would leave `uncaught_exception`
open. -/
def catchHandler : Wire.Handler :=
  { covered := ["b0"], catchType := none, binder := "e", target := "h", source := at_ 4 }

def catchBlocks : List Wire.Block :=
  [{ label := "b0", transfer := .finish (at_ 4), cmds := [
       .init "e" (.named "Exn") none (at_ 1),
       .writeField (.var "x") "Account" "balance" (.int 1) (at_ 1),
       .writeField (.var "x") "Account" "count" (.int 1) (at_ 2),
       .call [] "writeThrow" [.var "x"] (at_ 3)] },
   { label := "h", transfer := .finish (at_ 7), cmds := [
       .init "y" .int none (at_ 5), .readField "y" (.var "x") "Account" "balance" (at_ 5),
       .assert "throwBalance" (.eq (.var "y") (.int 1)) none (at_ 5),
       .init "c" .int none (at_ 6), .readField "c" (.var "x") "Account" "count" (at_ 6),
       .assert "throwCountKept" (.eq (.var "c") (.int 1)) none (at_ 6)] }]

def catchKept : Wire.Procedure :=
  { name := "catchKept", inputs := [{ name := "x", ty := account }], outputs := [], throws := none,
    requires := [], entry := false, source := at_ 0,
    body := some { entry := "b0", handlers := [catchHandler], blocks := catchBlocks } }

def throwing : Wire.Program :=
  { composites := [{ name := "Account", extending := [],
                     fields := [{ name := "balance", ty := .int },
                                { name := "count", ty := .int }] },
                   { name := "Exn", extending := [], fields := [] }],
    constrained := [], procedures := [writeThrow, catchKept] }

/--
info: throwBalance: ❓ unknown
throwCountKept: ✅ pass
-/
#guard_msgs in
#eval verdicts throwing .perField
/--
info: throwBalance: ❓ unknown
throwCountKept: ❓ unknown
-/
#guard_msgs in
#eval verdicts throwing .monolithic

/-! ## A frame across a loop

`loopProc` writes `x.count := 1` and `x.balance := 0`, then writes `x.balance := i` for `i` from
`0` to `9` in a loop, and reads one field after the loop. The loop carries no invariant, so loop
elimination cuts it at its header with the invariant `true` and havocs what the loop writes: under
`perField` that is `i` and the map of `balance`, so `loopCountKept` holds; under `monolithic` it is
`$heap`, so it does not. `loopWritten` claims `x.balance == 0` after the loop, which is false, so
it holds under neither. A counterexample whose path runs through the cut is reported as unknown,
not as a failure, since the cut over-approximates the loop. -/

def loopProc (name : String) (field : String) (expected : Int) : Wire.Procedure :=
  { name, inputs := [{ name := "x", ty := account }], outputs := [], throws := none, requires := [],
    entry := false, source := at_ 0,
    body := some { entry := "b0", handlers := [], blocks := [
      { label := "b0", transfer := .goto "head" (at_ 1), cmds := [
          .init "i" .int (some (.int 0)) (at_ 1),
          .writeField (.var "x") "Account" "count" (.int 1) (at_ 1),
          .writeField (.var "x") "Account" "balance" (.int 0) (at_ 1)] },
      { label := "head", cmds := [],
        transfer := .condGoto (.op "Int.Lt" [.var "i", .int 10]) "body" "exit" (at_ 2) },
      { label := "body", transfer := .goto "head" (at_ 3), cmds := [
          .writeField (.var "x") "Account" "balance" (.var "i") (at_ 3),
          .set "i" (some (.op "Int.Add" [.var "i", .int 1])) (at_ 3)] },
      { label := "exit", transfer := .finish (at_ 5), cmds := [
          .init "y" .int none (at_ 4), .readField "y" (.var "x") "Account" field (at_ 4),
          .assert name (.eq (.var "y") (.int expected)) none (at_ 4)] }] } }

def loops : Wire.Program :=
  program [loopProc "loopCountKept" "count" 1, loopProc "loopWritten" "balance" 0]

/--
info: loopCountKept: ✅ pass
loopWritten: ❓ unknown
-/
#guard_msgs in
#eval verdicts loops .perField
/--
info: loopCountKept: ❓ unknown
loopWritten: ❓ unknown
-/
#guard_msgs in
#eval verdicts loops .monolithic

/-! ## An entry procedure, on the interpreter and on both encodings

`main` allocates two accounts, deposits into one and checks the other's `count`, then checks a
fresh field, which the interpreter sees as `0` and both encodings leave arbitrary. The Core
program starts `main` with `$heapNext := 0` and arbitrary maps. -/

def main : Wire.Procedure :=
  { proc "main" [] [
      .init "a" account none (at_ 1), .new "a" "Account" (at_ 1),
      .init "b" account none (at_ 2), .new "b" "Account" (at_ 2),
      .writeField (.var "b") "Account" "count" (.int 3) (at_ 3),
      .call [] "deposit" [.var "a", .int 5] (at_ 4),
      .init "c" .int none (at_ 5), .readField "c" (.var "b") "Account" "count" (at_ 5),
      .assert "entryCountKept" (.eq (.var "c") (.int 3)) none (at_ 6),
      .init "z" .int none (at_ 7), .readField "z" (.var "a") "Account" "count" (at_ 7),
      .assert "freshIsZero" (.eq (.var "z") (.int 0)) none (at_ 8)] with entry := true }

def entryProgram : Wire.Program := program [deposit, main]

def interpret (w : Wire.Program) : IO Unit := do
  match Cortex.interpretWire w 10000 with
  | .error e => IO.println s!"error: {e}"
  | .ok o =>
    for d in o.diagnostics do IO.println s!"{d.message}"
    for (p, r) in o.errors do IO.println s!"{p}: {r}"
    if o.diagnostics.isEmpty && o.errors.isEmpty then IO.println "no failures"

/--
info: no failures
-/
#guard_msgs in
#eval interpret entryProgram
/--
info: entryCountKept: ✅ pass
freshIsZero: ❓ unknown
-/
#guard_msgs in
#eval verdicts entryProgram .perField (arrays := true)
/--
info: entryCountKept: ❓ unknown
freshIsZero: ❓ unknown
-/
#guard_msgs in
#eval verdicts entryProgram .monolithic (arrays := true)

/-! ## Refusals

A program whose names would clash with the lowering's is refused: a parameter or assignment
target with the prefix `$heap`, which every route refuses first (`reservedNamesPass`), and, under
`perField`, two fields whose maps would get the same name. -/

def reservedName : Wire.Program :=
  program [proc "p" [{ name := "$heapNext", ty := .int }] []]

/-- Malformed Wire may assign an undeclared variable. The heap lowering must still refuse a
reserved assignment target rather than capture it as its allocation counter. -/
def reservedAssignedName : Wire.Program :=
  program [proc "p" [] [
    .init "c" account none (at_ 1), .new "c" "Account" (at_ 1),
    .set "$heapNext" (some (.int 0)) (at_ 2)]]

/-- `A.b` has a field `c` and `A` a field `b.c`: both maps would be `$heap$A.b.c`. The translation
renames the field `b.c` to `b_c` (`renameDottedFields`), since `HeapExplicit` refuses a field name
with a `.`, so the two maps are `$heap$A.b.c` and `$heap$A.b_c`. -/
def sharedMap : Wire.Program :=
  { composites := [{ name := "A.b", extending := [], fields := [{ name := "c", ty := .int }] },
                   { name := "A", extending := [], fields := [{ name := "b.c", ty := .int }] }],
    constrained := [],
    procedures := [proc "p"
      [{ name := "x", ty := .named "A.b" }, { name := "y", ty := .named "A" }] [
      .init "u" .int none (at_ 1), .readField "u" (.var "x") "A.b" "c" (at_ 1),
      .init "v" .int none (at_ 2), .readField "v" (.var "y") "A" "b.c" (at_ 2)]] }

/--
info: error: ReservedNames: the program names '$heapNext': names starting with '$heap' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval showCore reservedName .perField
/--
info: error: ReservedNames: the program names '$heapNext': names starting with '$heap' are reserved for the names that the lowering to Core generates
-/
#guard_msgs in
#eval showCore reservedAssignedName .perField
/--
info: program Core;

datatype $TypeTag {
  A.b$TypeTag(),
  A$TypeTag()
};
datatype $Composite {
  $MkComposite(ref : int, typeTag : $TypeTag)
};
function $tagOfRef (r : int) : $TypeTag;
procedure p (x : $Composite, y : $Composite, $heapNext : int, $heap$A.b.c : Map int int, $heap$A.b_c : Map int int)
spec {
  free requires [requires_0]: int.le(0, $Composite..ref!(x)) && (int.lt($Composite..ref!(x), $heapNext) && $Composite..typeTag!(x) == $tagOfRef($Composite..ref!(x)));
  free requires [requires_1]: int.le(0, $Composite..ref!(y)) && (int.lt($Composite..ref!(y), $heapNext) && $Composite..typeTag!(y) == $tagOfRef($Composite..ref!(y)));
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_A.b_0]: $Composite..typeTag!(x) == A.b$TypeTag && (int.le(0, $Composite..ref!(x)) && (int.lt($Composite..ref!(x), $heapNext) && $Composite..typeTag!(x) == $tagOfRef($Composite..ref!(x))));
    assume [constraint_A_1]: $Composite..typeTag!(y) == A$TypeTag && (int.le(0, $Composite..ref!(y)) && (int.lt($Composite..ref!(y), $heapNext) && $Composite..typeTag!(y) == $tagOfRef($Composite..ref!(y))));
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $heapNext);
    goto $exnEntry;
  }
  $exnEntry: {
    goto b0;
  }
  b0: {
    var u : int;
    u := $heap$A.b.c[$Composite..ref!(x)];
    var v : int;
    v := $heap$A.b_c[$Composite..ref!(y)];
    return;
  }
};
-/
#guard_msgs in
#eval showCore sharedMap .perField

end

end Cortex.PerFieldHeapTest
