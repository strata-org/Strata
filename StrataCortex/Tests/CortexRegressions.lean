/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#eval testLaurelExecution { skipVerification := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Exn { var code: int }
constrained pos = x: int where x > 0 witness 1

procedure alwaysThrows() returns (r: int)
  throws (e: Exn)
  opaque
{
    r := 0 - 5;
    var ex: Exn := new Exn;
    throw ex
};

procedure main() entry
  opaque
  modifies *
{
    var x: int := 1;
    var r: int := x + x++;
    check r == 2;
    { var t: int := 1; check t == 1 };
    { var t: bool := true; check t };
    var hit: int := 0;
    try { var q: pos := alwaysThrows() } catch err { hit := 1 };
    check hit == 1
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite TypeTag { var x: int }
constrained pos = x: int where x > 0 witness 1

procedure evaluationOrder() entry
  opaque
{
    var x: int := 1;
    var r: int := x + x++;
    check r == 2
};

procedure siblingScopes() entry
  opaque
{
    { var t: int := 1; check t == 1 };
    { var t: bool := true; check t }
};

procedure userTypeNamedTypeTag() entry
  opaque
  modifies *
{
    var f: TypeTag := new TypeTag;
    f#x := 1;
    check f#x == 1
};
#end

#eval testLaurelExecution { skipVerification := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1

procedure main() entry
  opaque
{
    var q: pos := 0 - 5
//  ^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1

procedure main() entry
  opaque
{
    var q: pos;
    check q > 0
};
#end

#eval testLaurelExecution { skipVerification := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure main() entry
  opaque
{
    var d: int := 0;
    var x: int := 10;
    x /= d
//  ^^^^^^ error: divisor is non-zero does not hold
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
constrained even = x: int where x % 2 == 0 witness 0

procedure modInConstraint() entry
  opaque
{
    var e: even := 4;
    check e % 2 == 0
};

procedure divInQuantifier()
  opaque
{
    var b: bool := forall(i: int) => i / 2 <= i / 2
};
#end

#eval testCortexTranslation <|
#strata
program Laurel;
procedure needsPos(x: int) returns (r: int)
  requires x > 0
  opaque;

procedure caller()
  opaque
{
    var y: int := needsPos(0)
};
#end

#eval testCortexTranslation <|
#strata
program Laurel;
composite Node { var v: int }

procedure writesUnframed(n: Node)
//        ^^^^^^^^^^^^^^ not-yet-implemented: Cortex does not support the frame of procedure 'writesUnframed'
  opaque
{
    n#v := 3
};

procedure narrowFrame(n: Node, m: Node)
//        ^^^^^^^^^^^ not-yet-implemented: Cortex does not support the frame of procedure 'narrowFrame'
  opaque
  modifies m
{
    m#v := 3
};

procedure callsWildcard(n: Node)
//        ^^^^^^^^^^^^^ not-yet-implemented: Cortex does not support the frame of procedure 'callsWildcard'
  opaque
{
    wildcardFrame(n)
};

procedure wildcardFrame(n: Node)
  opaque
  modifies *
{
    n#v := 3
};
#end

#eval testCortexTranslation <|
#strata
program Laurel;
composite Err {}
procedure mk(e0: Err) throws (e: Err) opaque
//        ^^ not-yet-implemented: Cortex does not support the contract of procedure 'mk'
  throwsOn false { }
{ throw e0 };
#end

#eval testCortexTranslation <|
#strata
program Laurel;
composite Err {}
procedure mk(e0: Err) throws (e: Err) opaque
//        ^^ not-yet-implemented: Cortex does not support the contract of procedure 'mk'
  throwsOn true { ensures e == e0 }
{ throw e0 };
procedure caller(x: Err) opaque
{ try { mk(x) } catch err { check err == x } };
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Node { var v: int }

procedure wildcardFrame(n: Node)
  opaque
  modifies *
{
    n#v := 3
};

procedure allocatesOnly()
  opaque
{
    var a: Node := new Node
};

procedure wildcardWithoutHeap()
  opaque
  modifies *
{
    var x: int := 1
};

procedure callsWildcardWithoutHeap() entry
  opaque
{
    wildcardWithoutHeap()
};

procedure caller() entry
  opaque
  modifies *
{
    var a: Node := new Node;
    allocatesOnly();
    wildcardFrame(a);
    a#v := 1;
    check a#v == 1
};
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure main() entry
  opaque
{
    var q: int := 0;
    var z: int := 10 % q;
//                ^^^^^^ error: modulus is non-zero does not hold
    check 1 == 2
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure main() entry
  opaque
{
    var q: int := 0;
    var z: int := 10 % q;
//                ^^^^^^ error: modulus is non-zero does not hold
    check 1 == 2
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure main() entry
  opaque
{
    var q: int := 0;
    var z: int := 10 / q;
//                ^^^^^^ error: divisor is non-zero does not hold
    check 1 == 2
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure main() entry
  opaque
{
    var q: int := 0;
    var z: int := 10 / q;
//                ^^^^^^ error: divisor is non-zero does not hold
    check 1 == 2
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-- error: cortex-interpret: 'main': an assertion could not be evaluated (diagnostics: []) -/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure main() entry
  opaque
{
    check forall(i: int) => i < 0
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
datatype Color { Red(), Green() }
composite Node { var v: int }

procedure uninitialisedDatatype() entry
  opaque
{
    var c: Color;
    check Color..isRed(c) || Color..isGreen(c)
};

procedure initialisedDatatype() entry
  opaque
{
    var c: Color := Red();
    check Color..isRed(c)
};

procedure uninitialisedComposite() entry
  opaque
  modifies *
{
    var n: Node;
    n := new Node;
    n#v := 1;
    check n#v == 1
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
datatype Maybe<T> { Nothing(), Just(value: T) }
composite Node { var v: int }

procedure uninitialisedGenericOfInt() entry
  opaque
{
    var m: Maybe<int>;
    check Maybe..isNothing(m)
};

procedure uninitialisedGenericOfComposite() entry
  opaque
{
    var m: Maybe<Node>;
    check Maybe..isNothing(m)
};

procedure uninitialisedNullableRef() entry
  opaque
{
    var n: NullableRef<Node>;
    check NullableRef..isNull(n)
};

procedure reassignedNullableRef() entry
  opaque
{
    var n: NullableRef<Node>;
    n := Null();
    check NullableRef..isNull(n)
};
#end

-- A call to a procedure without a body fails the run there: the interpreter has nothing to
-- run, and does not make up the callee's results. A contract on the callee does not change that.
/-- error: cortex-interpret: 'main': a call to 'lib', which has no body to run (diagnostics: [the interpreter fails here: a call to 'lib', which has no body to run]) -/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure lib(x: int) returns (r: int) opaque;

procedure main() entry
  opaque
{
    var a: int := lib(3);
    check a == 0
};
#end

/-- error: cortex-interpret: 'main': a call to 'lib', which has no body to run (diagnostics: [the interpreter fails here: a call to 'lib', which has no body to run]) -/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure lib(x: int) returns (r: int)
  requires x >= 0
  opaque
  ensures r == x;

procedure main() entry
  opaque
{
    var a: int := lib(3);
    check a == 3
};
#end

-- Only a called procedure may lack a body: an entry procedure has nothing to run.
/-- error: cortex-interpret: 'main': entry procedure main has no body (diagnostics: []) -/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure main() entry opaque;
#end

#eval testCortexTranslation <|
#strata
program Laurel;
procedure tryCatchInt() entry
  opaque
{
  try {
    throw 7
//        ^ not-yet-implemented: Cortex does not support a non-composite thrown value
  } catch e {
    check e == 7
  }
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Exn { var code: int }

procedure f()
  throws (e: Exn)
  opaque
  modifies *
{
    var ex: Exn := new Exn;
    ex#code := 3;
    throw ex
};

procedure caught() entry
  opaque
  modifies *
{
    var hit: int := 0;
    try { f() } catch e { hit := 1 };
    check hit == 1
};

procedure caughtWrong() entry
  opaque
  modifies *
{
    var hit: int := 0;
    try { f() } catch e { hit := 1 };
    check hit == 0
//  ^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Node { var value: int }

procedure set(n: Node)
  opaque
  modifies *
{
    n#value := 1
};

procedure threaded() entry
  opaque
  modifies *
{
    var a: Node := new Node;
    a#value := 0;
    set(a);
    check a#value == 1
};

procedure threadedWrong() entry
  opaque
  modifies *
{
    var a: Node := new Node;
    a#value := 0;
    set(a);
    check a#value == 0
//  ^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Exn { var code: int }

procedure inc(x: int) returns (x: int)
  throws (e: Exn)
  opaque
{
    x := x + 1;
    if x > 100 then { var ex: Exn := new Exn; throw ex }
};

procedure main() entry
  opaque
  modifies *
{
    var y: int := 1;
    while (y < 3) {
      try { y := inc(y) } catch err { check false }
    };
    check y == 3;
    check y == 4
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Exn { var code: int }

procedure incT(x: int) returns (x: int)
  throws (e: Exn)
  opaque
{
    x := x + 1;
    if x > 1 then { var ex: Exn := new Exn; throw ex }
};

procedure main() entry
  opaque
  modifies *
{
    var y: int := 1;
    try { y := incT(y) } catch err { };
    check y == 1;
    check y == 2
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Exn { var code: int }

procedure incT(x: int) returns (x: int)
  throws (e: Exn)
  opaque
{
    x := x + 1;
    if x > 1 then { var ex: Exn := new Exn; throw ex }
};

procedure main() entry
  opaque
  modifies *
{
    var z: int := 1;
    var y: int := 0;
    try { y := incT(z) } catch err { };
    check y == 0;
    check y == 1
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure inc(x: int) returns (x: int)
  opaque
{
    x := x + 1
};

procedure main() entry
  opaque
{
    var y: int := 1;
    y := inc(y);
    check y == 2;
    check y == 3
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure inc(x: int) returns (x: int)
  opaque
{
    x := x + 1
};

procedure main() entry
  opaque
{
    var z: int := 1;
    var y: int := 0;
    y := inc(z);
    check y == 2;
    check y == 3
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure inc(x: int) returns (x: int)
  opaque
{
    x := x + 1
};

procedure main() entry
  opaque
{
    var y: int := 1;
    y := inc(y + 1);
    check y == 3;
    check y == 4
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure inc(x: int) returns (x: int)
  opaque
{
    x := x + 1
};

procedure main() entry
  opaque
{
    var z: int := 1;
    var y: int := 0;
    var i: int := 0;
    while (i < 2) {
      y := inc(z);
      z := y;
      i := i + 1
    };
    check y == 3;
    check y == 4
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure inc(x: int) returns (x: int)
  opaque
{
    x := x + 1
};

procedure main() entry
  opaque
{
    var y: int := 1;
    var i: int := 0;
    while (i < 2) {
      y := inc(y + 1);
      i := i + 1
    };
    check y == 5;
    check y == 6
//  ^^^^^^^^^^^^ error: assertion does not hold
};
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Exn { var code: int }

procedure q() throws (e: Exn)
  opaque
{
    var ex: Exn := new Exn;
    throw ex
};

procedure p()
  opaque
  modifies *
{
    q()
};

procedure main() entry
  opaque
  modifies *
{
    var y: int := 0;
    try { p(); y := 1 } catch err { y := 2 };
    check y == 2
};
#end

/-! A type constrained over a class holds the instances of the class that meet its constraint. A
reference to no object, such as a field nobody has written, stops the run at a type test: at the
dispatch of a call and at an `is`. -/

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite A {
  procedure m(self: A) returns (r: int) opaque { r := 1 };
}
composite B extends A {
  procedure m(self: B) returns (r: int) opaque { r := 2 };
}
constrained AnyB = b: B where true witness new B
constrained NoB = b: B where false witness new B
composite Holder { var a: A }

procedure constrainedTypes() entry
  opaque
  modifies *
{
    var a: A := new A;
    var b: B := new B;
    check b is AnyB;
    check !(b is NoB);
    check !(a is AnyB)
};

procedure dispatchOnNoObject() entry
  opaque
  modifies *
{
    var h: Holder := new Holder;
    var x: int := h#a#m();
//                ^^^^^^^ error: the run stops here: dangling-reference: a reference to no object
    check x == 1
};

procedure isOnNoObject() entry
  opaque
  modifies *
{
    var h: Holder := new Holder;
    check h#a is AnyB
//        ^^^^^^^^^^^ error: the run stops here: dangling-reference: a reference to no object
};
#end

/-! A call of a method nothing overrides is direct, and still dereferences its receiver: on a field
nobody has written, it stops the run. -/

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite C {
  procedure one(self: C) returns (r: int) opaque { r := 1 };
}
composite Holder { var c: C }

procedure directOnNoObject() entry
  opaque
  modifies *
{
    var h: Holder := new Holder;
    var x: int := h#c#one();
//                ^^^^^^^^^ error: the run stops here: dangling-reference: a reference to no object
    check x == 1
};
#end

/-! A reference to no object is one value, whatever its type: two fields nobody has written, of the classes `A` and
`B`, are equal, and neither is an object. -/

meta def noObjects : StrataDDM.SourcedProgram :=
#strata
program Laurel;
composite A {}
composite B extends A {}
composite Holder {
  var a: A
  var b: B
}

procedure noObjects() entry
  opaque
  modifies *
{
    var h: Holder := new Holder;
    var a: A := new A;
    check h#a == h#b;
    check h#a != a
};
#end

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } noObjects

/-- How many of the assumptions of the Cortex run of `name` in `block` do not hold. -/
meta def falseAssumptions (block : StrataDDM.SourcedProgram) (name : String) : IO (Option Nat) := do
  let (some m, _) := Cortex.toCortex defaultLaurelTestOptions.translateOptions (← translateLaurel block.program)
    | return none
  let some m := (Cortex.Cleanup.run m).toOption | return none
  let some r := (Cortex.Interp.prepare m >>= (Cortex.Interp.runPrepared · 1000 name)).toOption | return none
  return (r.trace.filter fun | .assume a => Cortex.Interp.evalsTo a false | _ => false).length

/-! A local starts as the reference to no object, and the interpreter assumes the constraint of the local's class of
it: that holds, as every assumption of the run does. -/

/-- info: some 0 -/
#guard_msgs in
#eval falseAssumptions noObjects "noObjects"

/-! A call of a throwing callee assigns its targets only on a normal return: when `P` raises, the
handler sees `y` and `z` with their values before the call, on the Cortex interpreter as on the
Laurel and Core interpreters. The second call passes `w` at an in-out position whose target is
`z`. -/

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite E { var code: int }

procedure P(x: int) returns (x: int)
  throws (e: E)
  opaque
{
    x := 1;
    var ex: E := new E;
    throw ex
};

procedure main() entry
  opaque
  modifies *
{
    var y: int := 0;
    try { y := P(y) } catch err { check y == 0 };
    var w: int := 7;
    var z: int := 5;
    try { z := P(w) } catch err { check z == 5 && w == 7 }
};
#end

/-! An in-out argument whose target is a global goes through a temporary: the callee reads the
global's value before the call, and the global takes the callee's in-out result after it, on the
Cortex interpreter as on the Laurel and Core interpreters. -/

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
var g: int := 10
procedure P(x: int) returns (x: int)
  opaque
{
    x := g + 1
};
procedure main() entry
  opaque
  modifies *
{
    var five: int := 5;
    g := P(five);
    check g == 11
};
#end

/-! The constraint of an in-out target's type is checked on the callee's result, not on the
argument; when the callee raises, the target keeps its value and no check of it runs. -/

#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
composite E { var code: int }
constrained pos = x: int where x > 0 witness 1
procedure P(x: int) returns (x: int)
  opaque
{
    x := 5
};
procedure Q(x: int) returns (x: int)
  throws (e: E)
  opaque
{
    x := 0 - 5;
    var ex: E := new E;
    throw ex
};
procedure main() entry
  opaque
  modifies *
{
    var w: int := 0;
    var z: pos := 1;
    z := P(w);
    check z == 5;
    try { z := Q(w) } catch err { };
    try { z := Q(z) } catch err { };
    check z == 5
};
#end
