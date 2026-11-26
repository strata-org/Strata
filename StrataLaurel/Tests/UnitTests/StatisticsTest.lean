/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
/-
Tests that the Laurel compilation pipeline produces the expected statistics
counters. Uses `translateWithLaurel` which returns `Statistics` as the fourth
tuple element.
-/

meta import StrataLaurel.Tests.Util.TestLaurel
import StrataLaurel.Implementation.LaurelCompilationPipeline
import Strata.Util.Statistics

open Strata
open StrataTest.Util

namespace Strata.Laurel

/-- Translate the program through the full Laurel pipeline and print stats. -/
private meta def printStats (program : StrataDDM.Program) : IO Unit := do
  let laurelProgram ← translateLaurel program
  let (_, _, _, stats) ← translateWithLaurel {} laurelProgram
  IO.print stats.format

/-! ## Laurel Statistics: simple procedure -/

#guard_msgs in
#eval printStats <|
#strata
program Laurel;
procedure test(x: int) returns (y: int)
  opaque
  ensures y == x
{
  y := x
};
#end

/-! ## Laurel Statistics: two procedures with holes -/

/--
info: [statistics] EliminateHoles.holesEliminated: 1
[statistics] InferHoleTypes.holesAnnotated: 1
-/
#guard_msgs in
#eval printStats <|
#strata
program Laurel;
procedure p1(a: bool, b: bool) returns (r: bool)
  opaque
  ensures r == (a && b)
{
  r := a && b
};

procedure p2(x: int) returns (y: int)
  opaque
{
  y := x + <?>
};
#end

/-! ## Laurel Statistics: a hole that resolution types, assigned to an array element

Resolution types the hole of `a[1] := <?>` at `int`. `InferHoleTypes` keeps that type, and
types the hole of `<?> + 1` from its context, so both holes are annotated and none is left
`Unknown`. -/

/--
info: [statistics] EliminateHoles.holesEliminated: 2
[statistics] InferHoleTypes.holesAnnotated: 2
-/
#guard_msgs in
#eval printStats <|
#strata
program Laurel;
procedure p() returns (r: int)
  opaque
{
  var a: Array<int> := new Array<int>(3);
  a[1] := <?>;
  r := <?> + 1
};
#end

end Laurel
