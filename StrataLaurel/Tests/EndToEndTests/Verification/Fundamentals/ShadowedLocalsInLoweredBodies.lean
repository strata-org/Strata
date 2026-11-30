/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! A local that a sibling scope redeclares keeps its own value in the graph body, which has one
scope: the renamed copy does not collide with the snapshot temporaries that lifting an
assignment in an expression introduces. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
procedure shadowedTrue() opaque {
  { var x: int := 1; assert x == 1 };
  {
    var x: int := 100;
    var y: int := x + ({x := x + 10; x});
    assert y == 210
  }
};

procedure shadowedFalse() opaque {
  { var x: int := 1; assert x == 1 };
  {
    var x: int := 100;
    var y: int := x + ({x := x + 10; x});
    assert y == 220
//  ^^^^^^^^^^^^^^^ error: assertion does not hold
  }
};
#end

/-! The renamed copy does not collide either with the snapshot of a local whose name is the
renamed copy's without the `$`: here `shadow_y`, whose snapshot lifting names `$shadow_y_0`. -/

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
procedure shadowedNextToSnapshot() opaque {
  var shadow_y: int := 0;
  { var y: int := 1; assert y == 1 } a;
  {
    var y: int := 7;
    var r: int := shadow_y + ({ shadow_y := 5; 1 });
    assert y == 0
//  ^^^^^^^^^^^^^ error: assertion does not hold
  } b
};
#end
