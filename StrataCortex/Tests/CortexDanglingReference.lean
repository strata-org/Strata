/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

/-!
# A dereference of no object

A reference field that nothing has written refers to no object. A command that dereferences it stops the run there.
An expression that gets stuck at an object, at an index outside its array say, is an interpreter error.
-/

open StrataTest.Util

namespace Cortex.DanglingReferenceTest

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Node { var v: int var next: Node }

procedure fieldRead() entry
  opaque
  modifies *
{
    var x: Node := new Node;
    var t: int := x#next#v
//                       ^ error: the run stops here: dangling-reference: a reference to no object
};

procedure fieldWrite() entry
  opaque
  modifies *
{
    var x: Node := new Node;
    x#next#v := 1
//  ^^^^^^^^^^^^^ error: the run stops here: dangling-reference: a reference to no object
};

procedure value(n: Node) returns (r: int)
  opaque
{
    r := n#v
//         ^ error: the run stops here: dangling-reference: a reference to no object
};

procedure inCallee() entry
  opaque
  modifies *
{
    var x: Node := new Node;
    var r: int := value(x#next)
};
#end

meta def arrays : MultiplePathTestOptions :=
  { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true,
    skipCortexInterpreter := false, skipCortexCoreCheck := true }

#eval testLaurelExecution arrays <|
#strata
program Laurel;
composite Node { var cells: Array<int> }

procedure arrayLength() entry
  opaque
  modifies *
{
    var x: Node := new Node;
    var n: int := x#cells#length()
//                ^^^^^^^^^^^^^^^^ error: the run stops here: dangling-reference: a reference to no object
};

procedure elementRead() entry
  opaque
  modifies *
{
    var x: Node := new Node;
    var t: int := x#cells[0]
//                ^^^^^^^^^^ error: the run stops here: dangling-reference: a reference to no object
};

procedure elementWrite() entry
  opaque
  modifies *
{
    var x: Node := new Node;
    x#cells[0] := 1
//  ^^^^^^^^^^^^^^^ error: the run stops here: dangling-reference: a reference to no object
};
#end

/-! An index outside an array is an interpreter error, also at address 0, the first object allocated, and when the
value stored refers to no object: a stored value is not an address. -/

/--
error: cortex-interpret: 'noObjectOutOfRange': an expression did not evaluate (diagnostics: [the interpreter fails here: an expression did not evaluate])
-/
#guard_msgs in
#eval testLaurelExecution arrays <|
#strata
program Laurel;
composite Node { var next: Node }

procedure noObjectOutOfRange() entry
  opaque
  modifies *
{
    var a: Array<Node> := new Array<Node>(1);
    var x: Node := new Node;
    a[5] := x#next
};
#end

end Cortex.DanglingReferenceTest
