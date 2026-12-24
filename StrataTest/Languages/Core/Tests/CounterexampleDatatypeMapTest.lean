/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples with maps of datatype values

Under `--cel-mode gating` a counterexample is confirmed (`❌ fail`) only when its replay fails the
assertion it was found for.

- A map whose default, keys or values are datatype values, such as a heap in the shape of Laurel's
  (`MkHeap(data : Map int (Map Field Box), next : int)`), reads back from the solver's array term
  (array theory) as a map literal with datatype entries, which the replay reads with `select`,
  also after `update`s at constructor keys.
- A heap or map input that a dead definition reads is not in the solver's model; the replay of
  the dead-definition phase's input reads it, so it gets a default value (`defaultValueIn`): a
  constant map literal, whose default for a heap is a datatype value. -/

meta section

namespace Strata.CounterexampleDatatypeMapTest

/-- A failure reached when the map `m` of boxes holds `BoxInt(5)` at `1`. -/
private def boxMap :=
#strata
program Core;
datatype Box { BoxInt(v: int) };
procedure boxVal(m : Map int Box) {
  check [boxValBad]: Box..v(m[1]) != 5;
};
#end

/-- A failure reached when the map `m`, keyed by the datatype `Field`, holds `2` at `F1`. -/
private def fieldMap :=
#strata
program Core;
datatype Field { F1(), F2() };
procedure fieldVal(m : Map Field int) {
  check [fieldValBad]: m[F1()] != 2;
};
#end

/-- Failures reached on maps keyed by the datatype `Field` and updated at constructor keys: the
    replay reads `select` on `update`s, whose key comparisons are between constructor
    applications (`decideChain`). -/
private def fieldUpdate :=
#strata
program Core;
datatype Field { F1(), F2() };
procedure fieldUpd(m : Map Field int) {
  assert [fieldUpdBad]: m[F1() := 1][F2()] != 3;
};
procedure fieldUpdSame(m : Map Field int) {
  assert [fieldUpdSameBad]: m[F1() := 1][F2() := 2][F1()] != 1;
};
#end

/-- A failure reached when the cell `(1, F2)` of the heap `h` holds `BoxInt(5)`. -/
private def heapCell :=
#strata
program Core;
datatype Field { F1(), F2() };
datatype Box { BoxInt(v: int) };
datatype Heap { MkHeap(data: Map int (Map Field Box), next: int) };
procedure readCell(h : Heap) {
  check [cellBad]: Box..v(Heap..data(h)[1][F2()]) != 5;
};
#end

/-- A failure at `n = 0`, after a dead definition reading the heap input `h`, which the model
    leaves unbound: the replay of the dead-definition phase's input reads `h`'s default. -/
private def deadHeapDef :=
#strata
program Core;
datatype Field { F1(), F2() };
datatype Box { BoxInt(v: int), BoxBool(b: bool) };
datatype Heap { MkHeap(data: Map int (Map Field Box), next: int) };
procedure deadHeap(h : Heap, n : int) {
  var y : Heap := h;
  check [deadHeapBad]: n != 0;
};
#end

/-- The same shape with a `Map int int` input. -/
private def deadMapDef :=
#strata
program Core;
procedure deadMap(m : Map int int, n : int) {
  var y : Map int int := m;
  check [deadMapBad]: n != 0;
};
#end

/-- The verdicts of `pgm` under `--cel-mode gating` and each vcgen, with the array theory when
    `arrays` holds. -/
private def gatingVerdicts (pgm : StrataDDM.SourcedProgram) (arrays : Bool := false) :
    IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := .gating, useArrayTheory := arrays })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: Core.VCGenMode.symbolic: [boxValBad ❌ fail]
Core.VCGenMode.wp: [boxValBad ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts boxMap (arrays := true)

/--
info: Core.VCGenMode.symbolic: [fieldValBad ❌ fail]
Core.VCGenMode.wp: [fieldValBad ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts fieldMap (arrays := true)

/--
info: Core.VCGenMode.symbolic: [fieldUpdBad ❌ fail, fieldUpdSameBad ❌ fail]
Core.VCGenMode.wp: [fieldUpdBad ❌ fail, fieldUpdSameBad ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts fieldUpdate (arrays := true)

/--
info: Core.VCGenMode.symbolic: [cellBad ❌ fail]
Core.VCGenMode.wp: [cellBad ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts heapCell (arrays := true)

/--
info: Core.VCGenMode.symbolic: [deadHeapBad ❌ fail]
Core.VCGenMode.wp: [deadHeapBad ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts deadHeapDef

/--
info: Core.VCGenMode.symbolic: [deadMapBad ❌ fail]
Core.VCGenMode.wp: [deadMapBad ❌ fail]
-/
#guard_msgs in
#eval gatingVerdicts deadMapDef

end Strata.CounterexampleDatatypeMapTest

end
