/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

/-!
# A dereference of no object, and the values a new object starts with

A reference field that nothing has written refers to no object. A command that dereferences it stops the run there,
as one that uses an index outside its array, or allocates an array of a negative length, does.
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

/-! An index outside an array stops the run, also when the value stored refers to no object; so does an array of a
negative length. -/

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
//  ^^^^^^^^^^^^^^ error: the run stops here: index-out-of-range: index 5 is out of range for an array of length 1
};

procedure readOutOfRange() entry
  opaque
  modifies *
{
    var a: Array<int> := new Array<int>(2);
    var t: int := a[2]
//                ^^^^ error: the run stops here: index-out-of-range: index 2 is out of range for an array of length 2
};

procedure negativeLength() entry
  opaque
  modifies *
{
    var a: Array<int> := new Array<int>(0 - 1)
//                       ^^^^^^^^^^^^^^^^^^^^^ error: the run stops here: negative-array-length: array length -1 is negative
};
#end

/-! A new object's fields hold their defaults: `0` and `false`; a new array's elements too. -/

#eval testLaurelExecution arrays <|
#strata
program Laurel;
composite A {}
composite Cell { var i: int var b: bool var a: A }

procedure defaults() entry
  opaque
  modifies *
{
    var c: Cell := new Cell;
    assert c#i == 0;
    assert c#b == false;
    var xs: Array<int> := new Array<int>(3);
    assert xs[2] == 0;
    assert c#i == 1
//  ^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

end Cortex.DanglingReferenceTest
