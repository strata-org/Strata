/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPrelude
import Strata.Languages.Core

/-! # `MapHeap.Alloc` on a full heap

`MapHeap.Alloc` picks an unallocated cell, so it can run only when the heap has one. Without a
precondition saying so, a call on a heap with no unallocated cell would have no run whose
`assume` holds, and everything after it would verify, `assert false` and `ensures false`
included. The prelude's `MapHeap.Alloc` requires `hasFree`, `exists k :: h[k] == None()`, so
such a call fails its precondition instead.

`Main` allocates in a heap every cell of which holds `Some(Data(0))`. Its `ensures false` is
still proved, since the call's postcondition is unsatisfiable there, but the call's precondition
`hasFree` is not, so the program does not verify.
-/

open Strata

namespace Strata.SeparationAllocFullHeapTest

/-- A procedure that allocates in a full heap and claims `false`. -/
private def mainPgm : StrataDDM.Program :=
#strata
program Core;
datatype Cell (K : Type, T : Type) { Addr(addr: K), Data(data: T) };
datatype Option (a : Type) { None(), Some(val: a) };

procedure Main(out a : int)
spec {
  ensures [bad]: false;
}
{
  var h : Map int (Option (Cell int int));
  h := mapConst<int>(Some(Data(0)));
  call MapHeap.Alloc(Some(Data(1)), out a, inout h);
};
#end

/-- The program, after the prelude. -/
private def mainAST : Core.Program :=
  Core.Logic.SeparationUsingMapHeapPrelude.withPrelude (HoareUtils.cstToAST mainPgm)

/-- The labels of the obligations of the program that are not proved. -/
private def unproved : IO (List String) := do
  let dir ← IO.FS.createTempDir
  let r ← (_root_.Core.verify mainAST dir _root_.Core.VerifyOptions.quiet).toBaseIO
  IO.FS.removeDirAll dir
  match r with
  | .ok rs => return (rs.toList.filter (!·.isSuccess)).map (·.obligation.label)
  | .error e => throw (IO.userError s!"verify failed: {e}")

/-- The only obligation not proved is the call's precondition `hasFree`. -/
private def onlyHasFree (labels : List String) : Bool :=
  labels.length == 1 && labels.all fun l => (l.splitOn "hasFree").length == 2

/-- info: true -/
#guard_msgs in
#eval do return onlyHasFree (← unproved)

/-- A procedure that allocates in a heap with a free cell at `5`, which it states. -/
private def freeAtPgm : StrataDDM.Program :=
#strata
program Core;
datatype Cell (K : Type, T : Type) { Addr(addr: K), Data(data: T) };
datatype Option (a : Type) { None(), Some(val: a) };

procedure Main(out a : int)
spec {
  ensures [ok]: true;
}
{
  var h : Map int (Option (Cell int int));
  h := mapConst<int>(Some(Data(0)))[5 := None()];
  assume [free5]: h[5] == None();
  call MapHeap.Alloc(Some(Data(1)), out a, inout h);
};
#end

/-- The labels of the obligations of `freeAtPgm` that are not proved. -/
private def unprovedFreeAt : IO (List String) := do
  let dir ← IO.FS.createTempDir
  let ast := Core.Logic.SeparationUsingMapHeapPrelude.withPrelude (HoareUtils.cstToAST freeAtPgm)
  let r ← (_root_.Core.verify ast dir _root_.Core.VerifyOptions.quiet).toBaseIO
  IO.FS.removeDirAll dir
  match r with
  | .ok rs => return (rs.toList.filter (!·.isSuccess)).map (·.obligation.label)
  | .error e => throw (IO.userError s!"verify failed: {e}")

-- With the free address stated, every obligation is proved, `hasFree` included.
/-- info: [] -/
#guard_msgs in
#eval unprovedFreeAt

end Strata.SeparationAllocFullHeapTest
