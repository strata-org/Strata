/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel
meta import StrataCortex.Tests.Util.TestCortex

/-!
# A reference has one type tag on the concrete heaps

On the monolithic and per-field heaps an object is `$MkComposite(ref, typeTag)`, the fields of an
object are stored by `ref`, and `Heap.allocated(h, o)` is
`0 <= ref(o) && ref(o) < next(h) && typeTag(o) == $tagOfRef(ref(o))` (`ConcretizeHeapApi`).
Laurel programs, lowered through Cortex on each route and verified by symbolic execution.
-/

open StrataTest.Util
open StrataDDM (SourcedProgram)
open Strata

namespace Cortex.ReferenceTypeTagTest

/-- The outcome of each obligation of the Core program of a Laurel program on each of `routes`,
verified by symbolic execution (`--vcgen symexec`), the heap-API route with its options
(`Cortex.heapApiVerifyOptions`). -/
meta def verifyRoutes (block : SourcedProgram)
    (routes : List HeapRoute := [.monolithic, .perField, .heapApi]) : IO Unit := do
  let laurelProgram ← translateLaurel block.program
  match Cortex.toCortex {} laurelProgram with
  | (none, _) => IO.println "no Cortex program"
  | (some m, _) =>
    for route in routes do
      match Cortex.toCoreProgram m (route := route) with
      | .error e => IO.println s!"{repr route}: lowering failed: {e}"
      | .ok core =>
        let base := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
        let opts := match route with
          | .heapApi => Cortex.heapApiVerifyOptions base
          | _ => base
        let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
        for r in rs do
          IO.println s!"{repr route}: {r.obligation.label}: {r.formatOutcome}"

/-! ## Inputs of unrelated classes are different objects

`x` and `y` cannot share a reference, as their tags differ, so the write to `y` keeps `x.v`. -/

/--
info: Cortex.HeapRoute.monolithic: assert_1: ✅ pass
Cortex.HeapRoute.perField: assert_1: ✅ pass
Cortex.HeapRoute.heapApi: assert_1: ✅ pass
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
composite Other extends Base { var w: int }
procedure siblings(x: Node, y: Other) opaque modifies * {
  x#v := 1;
  y#v := 2;
  assert x#v == 1
};
#end

/-! ## A new object and a call result of an unrelated class are different objects

The call result is allocated with its tag, and `Heap.new` assumes the tag of its reference
(`$tagOfRef(next) == t`). -/

/--
info: Cortex.HeapRoute.monolithic: assert_2: ✅ pass
Cortex.HeapRoute.perField: assert_2: ✅ pass
Cortex.HeapRoute.heapApi: Heap.new_freshFor: ✅ pass
Cortex.HeapRoute.heapApi: Heap.new_mark: ✅ pass
Cortex.HeapRoute.heapApi: assert_2: ✅ pass
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
composite Other extends Base { var w: int }
procedure makeOther() returns (r: Other) opaque modifies *;
procedure newThenCall() opaque modifies * {
  var x: Node := new Node;
  var y: Other := makeOther();
  x#v := 1;
  y#v := 2;
  assert x#v == 1
};
#end

/-! ## Objects that may be one object keep their failing runs

Two inputs of one class, or a subclass input and a superclass input, may be one object, so the
second write may overwrite the first and the assertion is not proved on any route. -/

/--
info: Cortex.HeapRoute.monolithic: assert_1: ❓ unknown
Cortex.HeapRoute.perField: assert_1: ❓ unknown
Cortex.HeapRoute.heapApi: assert_1: ❌ fail
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
procedure sameClass(x: Node, y: Node) opaque modifies * {
  x#v := 1;
  y#v := 2;
  assert x#v == 1
};
#end

/--
info: Cortex.HeapRoute.monolithic: assert_1: ❓ unknown
Cortex.HeapRoute.perField: assert_1: ❓ unknown
Cortex.HeapRoute.heapApi: assert_1: ❌ fail
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
procedure subAndSuper(x: Node, y: Base) opaque modifies * {
  x#v := 1;
  y#v := 2;
  assert x#v == 1
};
#end

/-! ## A false assertion after an allocation in a loop

The assertion fails in every run, and no route proves it. On the per-field route the solver finds
a counterexample, but its replay through the loop cannot evaluate `$tagOfRef`, which has no body,
at the allocation's `Heap.new_tag` assumption, so the counterexample is not confirmed and the
verdict is unknown. The unknown verdicts on the monolithic route and on the heap-API route, which
has no `Heap.new_tag` assumption, do not come from that assumption: both routes give them without
it. -/

/--
info: Cortex.HeapRoute.monolithic: $__cfgLoopElimAssert_entry_$loop_head$0_0: ✅ pass
Cortex.HeapRoute.monolithic: assert_5: ❓ unknown
Cortex.HeapRoute.monolithic: $__cfgLoopElimAssert_maintain_$loop_head$0_$loop_body$1_0: ✅ pass
Cortex.HeapRoute.perField: $__cfgLoopElimAssert_entry_$loop_head$0_0: ✅ pass
Cortex.HeapRoute.perField: assert_5: ❓ unknown
Cortex.HeapRoute.perField: $__cfgLoopElimAssert_maintain_$loop_head$0_$loop_body$1_0: ✅ pass
Cortex.HeapRoute.heapApi: Heap.new_freshFor: ✅ pass
Cortex.HeapRoute.heapApi: Heap.new_mark: ✅ pass
Cortex.HeapRoute.heapApi: $__cfgLoopElimAssert_entry_$loop_head$0_0: ✅ pass
Cortex.HeapRoute.heapApi: assert_5: ❓ unknown
Cortex.HeapRoute.heapApi: $__cfgLoopElimAssert_maintain_$loop_head$0_$loop_body$1_0: ✅ pass
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Node { var v: int }
procedure loopAlloc() opaque modifies * {
  var i: int := 0;
  while(i < 3) invariant i >= 0 {
    var n: Node := new Node;
    n#v := i;
    assert n#v == 0;
    i := i + 1
  }
};
#end

/-! ## A quantifier over a superclass ranges over allocated objects only

With `x: Node` allocated, the value `$MkComposite(ref(x), Base$TypeTag)` has an allocated reference
but another tag. Unless an allocated reference has one tag, it counts as an allocated `Base`
different from `x`, the assumption has no state, and `false` is proved. In every run `x` may be the
only allocated `Base`, so the assertion does not follow. -/

/--
info: Cortex.HeapRoute.monolithic: assert_1: ❓ unknown
Cortex.HeapRoute.perField: assert_1: ❓ unknown
Cortex.HeapRoute.heapApi: assert_1: ❓ unknown
-/
#guard_msgs in
#eval verifyRoutes <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
procedure superclassRange(x: Node) opaque modifies * {
  assume forall(y: Base) => y == x;
  assert false
};
#end

/-! ## A false assertion after an allocation that follows a field write, without a loop

Both assertions fail in every run. On the monolithic route the solver's candidate
counterexample is not confirmed, so both verdicts are unknown, where without the `Heap.new_tag`
assumption both fail; on the per-field route both fail. The route over the
heap API refuses `old` in a body. -/

/--
info: Cortex.HeapRoute.monolithic: assert_1: ❓ unknown
Cortex.HeapRoute.monolithic: assert_2: ❓ unknown
Cortex.HeapRoute.perField: assert_1: ❌ fail
Cortex.HeapRoute.perField: assert_2: ❌ fail
-/
#guard_msgs in
#eval verifyRoutes (routes := [.monolithic, .perField]) <|
#strata
program Laurel;
composite P { var x: int }
composite B { var v: int }
procedure oldThenNew(p: P) opaque modifies * {
  p#x := 1;
  var b: B := new B;
  assert old(p#x) == 7;
  assert false
};
#end

end Cortex.ReferenceTypeTagTest
