/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel
meta import StrataCortex.Tests.Util.TestCortex

open StrataTest.Util
open Strata

/-! A program may name its own types after the heap API: the translation from Laurel renames
    them to fresh names (`renameApiTypes`). A class `Tag` and the constructor `Null` of the
    prelude's `NullableRef`, which is no name of the heap API, run through the Cortex interpreter,
    and the Core program of the route to Core type-checks. -/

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

-- The renamings of the programs above and the checks of `apiRenamingOk`: the class `Tag` is
-- renamed, `NullableRef` and its constructor `Null` are not.
/--
info: ([(Tag, Tag_1)], true)
-/
#guard_msgs in
#eval Cortex.TestCortex.printLaurelRenamings <|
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

/--
info: ([], true)
-/
#guard_msgs in
#eval Cortex.TestCortex.printLaurelRenamings <|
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

-- The CLI's commands lower the Cortex program of `laurelToCortexForCore`, which renames the
-- names of the heap API as `toCortex` does: a class `Heap` is accepted on every route.
/--
info: Cortex.HeapRoute.monolithic: ok
Cortex.HeapRoute.perField: ok
Cortex.HeapRoute.heapApi: ok
-/
#guard_msgs in
#eval Cortex.TestCortex.printCliRoutes <|
#strata
program Laurel;
composite Heap { var v: int }

procedure main() entry
  opaque
  modifies *
{
    var h: Heap := new Heap;
    h#v := 1;
    assert h#v == 1
};
#end

-- A datatype constructor `Ref`, named like Core's reference type: the translation renames the
-- constructor, its tester stays, and every route accepts the program.
/--
info: ([(Ref, Ref_1)], true)
-/
#guard_msgs in
#eval Cortex.TestCortex.printLaurelRenamings <|
#strata
program Laurel;
datatype Kind { Ref(), Val() }

procedure main() entry
  opaque
{
    var k: Kind := Ref();
    assert Kind..isRef(k)
};
#end

/--
info: Cortex.HeapRoute.monolithic: ok
Cortex.HeapRoute.perField: ok
Cortex.HeapRoute.heapApi: ok
-/
#guard_msgs in
#eval Cortex.TestCortex.printCliRoutes <|
#strata
program Laurel;
datatype Kind { Ref(), Val() }

procedure main() entry
  opaque
{
    var k: Kind := Ref();
    assert Kind..isRef(k)
};
#end
