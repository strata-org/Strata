/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

-- No Core interpreter. `IntList..head`'s guard is a *function* precondition, which the
-- verifier turns into an obligation (`ObligationExtraction`) and the Laurel interpreter
-- checks when the safe destructor meets the wrong constructor; the Core concrete
-- evaluator never checks one, so it leaves the `head` of `Nil` unevaluated with no
-- diagnostic.
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
datatype IntList {
  Nil(),
  Cons(head: int, tail: IntList)
}

// Construction and destructor access
procedure testConstruction() entry opaque {
  var xs: IntList := Cons(42, Nil());
  check IntList..head(xs) == 42
};

// Constructor testing
procedure testConstructorTest() entry opaque {
  var xs: IntList := Cons(1, Nil());
  check IntList..isCons(xs);
  check !IntList..isNil(xs);

  var ys: IntList := Nil();
  check IntList..isNil(ys);
  check !IntList..isCons(ys)
};

// Nested construction and deconstruction
procedure testNested() entry opaque {
  var xs: IntList := Cons(1, Cons(2, Nil()));
  check IntList..isCons(xs);
  check IntList..head(xs) == 1;
  check IntList..isCons(IntList..tail(xs));
  check IntList..head(IntList..tail(xs)) == 2;
  check IntList..isNil(IntList..tail(IntList..tail(xs)))
};

procedure unsafeDestructor() entry opaque {
  var nil: IntList := Nil();
  var noError: int := IntList..head!(nil);
  var error: int := IntList..head(nil)
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

// Datatype in function
procedure listHead(xs: IntList): int
  requires IntList..isCons(xs)
{
  return IntList..head(xs)
};

procedure testFunction() entry opaque {
  var xs: IntList := Cons(10, Nil());
  var h: int := listHead(xs);
  check h == 10
};

// Failing assertion
procedure testFailing() entry opaque {
  var xs: IntList := Nil();
  check IntList..isCons(xs)
//^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

// Mutually recursive datatypes: even/odd-length lists
datatype EvenList {
  ENil(),
  ECons(head: int, tail: OddList)
}

datatype OddList {
  OCons(head: int, tail: EvenList)
}

procedure testMutualConstruction() entry opaque {
  var even: EvenList := ENil();
  check EvenList..isENil(even);
  var odd: OddList := OCons(1, ENil());
  check OddList..isOCons(odd);
  check OddList..head(odd) == 1;
  var even2: EvenList := ECons(2, OCons(3, ENil()));
  check EvenList..isECons(even2);
  check EvenList..head(even2) == 2
};

datatype RootBeforeLeaf { RootBeforeLeafC(leaf: LeafAfterRoot) }
datatype LeafAfterRoot { LeafAfterRootC }
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of procedure 'IntList..isCons' in a contract has no pure form: its body is not a single returned expression]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support a call of procedure 'IntList..isCons' in a contract has no pure form: its body is not a single returned expression]
#end
