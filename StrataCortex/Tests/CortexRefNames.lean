/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! The composite lowering names its reference vocabulary internally (`$Ref`, `$Tag`, `$Null`,
    `$Composite.tag`), so a program may use the heap API's names for its own declarations: a class
    `Tag` and the constructor `Null` of the prelude's `NullableRef` run through the Cortex
    interpreter, and the Core program of the route to Core type-checks. -/

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Box { var val: int }
composite Tag {}
composite TaggedBox extends Box, Tag {}

procedure main() entry
  opaque
  modifies *
{
    var b: Box := new TaggedBox;
    b#val := 2;
    assert b is Tag;
    var t: Tag := b as Tag;
    assert b#val == 2
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Node { var v: int }

procedure main() entry
  opaque
  modifies *
{
    var j: NullableRef<Node> := Null();
    assert NullableRef..isNull(j);
    var n: Node := new Node;
    n#v := 1;
    assert n#v == 1
};
#end
