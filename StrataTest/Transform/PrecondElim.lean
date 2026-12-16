/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.ProgramType
meta import all Strata.Transform.PrecondElim
meta import Strata.Transform.FilterProcedures
meta import Strata.Transform.GenOpaqueTypeParams
meta import StrataTest.Languages.Core.Tests.TestUtil
import Strata.Transform.PrecondElimProps

meta section

open Core
open Core.PrecondElim
open Strata

/-! ## PrecondElim Tests

These test the result of the `PrecondElim` transformation.
For the full verification pipeline with function preconditions,
see `StrataTest/Languages/Core/Examples/FunctionPreconditions.lean`.
-/

section PrecondElimTests

def translate (t : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram t)).fst

private def translationErrors (t : StrataDDM.Program) : Array String :=
  (TransM.run Inhabited.default (translateProgram t)).snd

/-- The empty transform state with the Core factory. -/
private def coreFactoryState : Core.Transform.CoreTransformState :=
  { Core.Transform.CoreTransformState.emp with factory := Core.Factory }

def transformProgram (t : StrataDDM.Program) : Core.Program :=
  let program := translate t
  match Core.Transform.run program PrecondElim.precondElim coreFactoryState with
  | .error e => panic! s!"PrecondElim failed: {e}"
  | .ok (_, program) =>
    match Core.typeCheck Core.VerifyOptions.default program with
    | .error e => panic! s!"Type check failed: {Std.format e}"
    | .ok program => program.stripMetaData

/-- Run `precondElim` and report whether the output `CoreTransformState.factory`
    still matches the input factory.

    Note: `LFunc` carries a function-valued `concreteEval` field, which has no
    `BEq`/`DecidableEq`, so the whole `LFunc` cannot be compared structurally.
    We compare the base `Func` projection (`.toFunc`) instead — that is every
    field of `LFunc` except `concreteEval` — via decidable equality. -/
def factoryRestored (t : StrataDDM.Program) : Bool :=
  let program := translate t
  let (_, finalState) :=
    Core.Transform.runWith program PrecondElim.precondElim coreFactoryState
  decide (finalState.factory.toArray.map (·.toFunc) =
    coreFactoryState.factory.toArray.map (·.toFunc))

/-! ### Test 1: Procedure body with div call gets assert for y != 0 -/

def divInBodyPgm :=
#strata
program Core;

procedure test(a : int)
{
  var z : int := int.safeDiv(10, a);
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

procedure test (a : int)
{
  assert [init_calls_Int.SafeDiv_0]: !(a == 0);
  var z : int := int.safeDiv(10, a);
};
-/
#guard_msgs in
#eval (Std.format (transformProgram divInBodyPgm))

/-! ### Test 2: Function whose precondition calls a partial function -/

def funcWithPrecondPgm :=
#strata
program Core;

function safeMod(x : int, y : int) : int
  requires y != 0;
{ int.safeMod(x, y) }

function foo(x : int, y : int) : int
  requires int.gt(safeMod(x, y), 0);
{ int.add(x, y) }

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

lemma [safeMod_body_calls_Int.SafeMod_0] (x : int, y : int): !(y == 0) ==> !(y == 0);
function safeMod (x : int, y : int) : int {
  int.safeMod(x, y)
}
lemma [foo_precond_calls_safeMod_0] (x : int, y : int): !(y == 0);
function foo (x : int, y : int) : int {
  int.add(x, y)
}
-/
#guard_msgs in
#eval (Std.format (transformProgram funcWithPrecondPgm))

/- Regression test for the factory save/restore invariant: `precondElim`
   accumulates `safeMod`/`foo` into the factory while collecting WF obligations,
   but the output state's factory must be identical to the input (built-in)
   factory. If a future edit drops the `setFactory savedF` restore in
   `PrecondElim.precondElim`, this `#guard` fails at elaboration time. -/
#guard factoryRestored funcWithPrecondPgm

/-! ### Test 3: Procedure with ADT destructor (has implicit precondition) in requires -/

def procContractADTPgm :=
#strata
program Core;

datatype List { Nil(), Cons(head : int, tail : List) };

procedure test(xs : List)
spec {
  requires List..isCons(xs);
  requires int.gt(List..head(xs), 0);
}
{
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

datatype List {
  Nil(),
  Cons(head : int, tail : List)
};
lemma [test_pre_test_requires_1_calls_List..head_0] (xs : List): List..isCons(xs) ==> List..isCons(xs);
procedure test (xs : List)
spec {
  requires [test_requires_0]: List..isCons(xs);
  requires [test_requires_1]: int.gt(List..head(xs), 0);
  } {
  
};
-/
#guard_msgs in
#eval (Std.format (transformProgram procContractADTPgm))

/-! ### Test 4: Multiple requires, second depends on first for well-formedness -/

def dependentRequiresPgm :=
#strata
program Core;

datatype List { Nil(), Cons(head : int, tail : List) };

procedure test(xs : List)
spec {
  requires List..isCons(xs);
  ensures int.gt(List..head(xs), 0);
  ensures int.gt(List..head(List..tail(xs)), 0);
}
{
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

datatype List {
  Nil(),
  Cons(head : int, tail : List)
};
lemma [test_post_test_ensures_1_calls_List..head_0] (xs : List): List..isCons(xs) ==> List..isCons(xs);
lemma [test_post_test_ensures_2_calls_List..tail_0] (xs : List): List..isCons(xs) ==> int.gt(List..head(xs), 0) ==> List..isCons(xs);
lemma [test_post_test_ensures_2_calls_List..head_1] (xs : List): List..isCons(xs) ==> int.gt(List..head(xs), 0) ==> List..isCons(List..tail(xs));
procedure test (xs : List)
spec {
  requires [test_requires_0]: List..isCons(xs);
  ensures [test_ensures_1]: int.gt(List..head(xs), 0);
  ensures [test_ensures_2]: int.gt(List..head(List..tail(xs)), 0);
  } {
  
};
-/
#guard_msgs in
#eval (Std.format (transformProgram dependentRequiresPgm))

/-! ### Tests 5–7: local function preconditions are rejected during translation

Lambda abstractions cannot represent function preconditions, so the Core DDM
translator rejects these declarations before `PrecondElim` runs. Keep coverage
for a declaration in a straight-line body, in conditional branches, and in
separate procedures. -/

def funcDeclPrecondPgm :=
#strata
program Core;

procedure test()
{
  var x : int := 1;
  function safeDiv(y : int) : int
    requires int.gt(int.safeDiv(y, x), 0);
    { int.safeDiv(y, x) }
  var z : int := safeDiv(5);
};

#end

#guard (translationErrors funcDeclPrecondPgm).any
  (· == "local function 'safeDiv': preconditions are not supported")

def inlineFuncInIteSimplePgm :=
#strata
program Core;

procedure test(cond : bool, x : int, y : int)
{
  if (cond) {
    function f(a : int) : int
      requires x != 0;
      { int.safeDiv(a, x) }
    var r1 : int := f(10);
  } else {
    function f(a : int) : int
      requires y != 0;
      { int.safeDiv(a, y) }
    var r2 : int := f(20);
  }
};

#end

#guard (translationErrors inlineFuncInIteSimplePgm).any
  (· == "local function 'f': preconditions are not supported")

def funcInMultipleProcsPgm :=
#strata
program Core;

procedure proc1(x : int)
{
  function f(a : int) : int
    requires x != 0;
    { int.safeDiv(a, x) }
  var r : int := f(10);
};

procedure proc2(y : int)
{
  function f(a : int) : int
    requires y != 0;
    { int.safeDiv(a, y) }
  var r : int := f(20);
};

#end

#guard (translationErrors funcInMultipleProcsPgm).any
  (· == "local function 'f': preconditions are not supported")

/-! ### Test 8: Division in if-then-else condition generates precondition -/

def iteCondPrecondPgm :=
#strata
program Core;

procedure test(x : int, y : int)
{
  if (int.gt(int.safeDiv(x, y), 0)) {
    var z : int := 1;
  } else {
    var z : int := 2;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

procedure test (x : int, y : int)
{
  assert [ite_cond_calls_Int.SafeDiv_0]: !(y == 0);
  if (int.gt(int.safeDiv(x, y), 0)) {
    var z : int := 1;
  } else {
    var z : int := 2;
  }
};
-/
#guard_msgs in
#eval (Std.format (transformProgram iteCondPrecondPgm))

/-! ### Test 9: Division in loop guard generates precondition -/

def loopGuardPrecondPgm :=
#strata
program Core;
procedure test(inout g : int, y : int)
{
  while (int.gt(int.safeDiv(y, int.safeDiv(y, g)), 0)) { g := int.sub(g, 1); }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

procedure test (inout g : int, y : int)
{
  assert [loop_guard_calls_Int.SafeDiv_0]: !(g == 0);
  assert [loop_guard_calls_Int.SafeDiv_1]: !(int.safeDiv(y, g) == 0);
  while (int.gt(int.safeDiv(y, int.safeDiv(y, g)), 0))
  {
    g := int.sub(g, 1);
    assert [loop_guard_end_calls_Int.SafeDiv_0]: !(g == 0);
    assert [loop_guard_end_calls_Int.SafeDiv_1]: !(int.safeDiv(y, g) == 0);
  }
};
-/
#guard_msgs in
#eval (Std.format (transformProgram loopGuardPrecondPgm))

/-! ### Test 9a: Division in loop invariant is checked on entry and at the end of the body

After the last iteration below, `i == n`, so the invariant divides by zero. The
check at the end of the body is what catches it. -/

def loopInvariantPrecondPgm :=
#strata
program Core;
procedure test(n : int)
spec {
  requires int.gt(n, 0);
} {
  var i : int := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
    invariant [div]: int.safeDiv(1, int.sub(n, i)) == int.safeDiv(1, int.sub(n, i))
  { i := int.add(i, 1); }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

procedure test (n : int)
spec {
  requires [test_requires_0]: int.gt(n, 0);
  } {
  var i : int := 0;
  assert [loop_invariant_div_calls_Int.SafeDiv_0]: !(int.sub(n, i) == 0);
  assert [loop_invariant_div_calls_Int.SafeDiv_1]: !(int.sub(n, i) == 0);
  while (int.lt(i, n))
  invariant int.le(i, n)
  invariant [div]: int.safeDiv(1, int.sub(n, i)) == int.safeDiv(1, int.sub(n, i))
  {
    i := int.add(i, 1);
    assert [loop_invariant_div_end_calls_Int.SafeDiv_0]: !(int.sub(n, i) == 0);
    assert [loop_invariant_div_end_calls_Int.SafeDiv_1]: !(int.sub(n, i) == 0);
  }
};
-/
#guard_msgs in
#eval (Std.format (transformProgram loopInvariantPrecondPgm))

/-! ### Test 9b: Generated loop-invariant check labels stay distinct

The entry checks of an invariant labeled `end` and the end-of-body checks of an
unlabeled invariant share the prefix `loop_invariant_end`; the inserted checks are
relabeled fresh, so their labels differ. -/

def loopInvariantLabelClashPgm :=
#strata
program Core;
procedure test(n : int, d : int)
spec {
  requires int.gt(d, 0);
} {
  var i : int := 0;
  while (int.lt(i, n))
    invariant int.safeDiv(i, d) == int.safeDiv(i, d)
    invariant [end]: int.safeDiv(n, d) == int.safeDiv(n, d)
  { i := int.add(i, 1); }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

procedure test (n : int, d : int)
spec {
  requires [test_requires_0]: int.gt(d, 0);
  } {
  var i : int := 0;
  assert [loop_invariant_calls_Int.SafeDiv_0]: !(d == 0);
  assert [loop_invariant_calls_Int.SafeDiv_1]: !(d == 0);
  assert [loop_invariant_end_calls_Int.SafeDiv_0]: !(d == 0);
  assert [loop_invariant_end_calls_Int.SafeDiv_1]: !(d == 0);
  while (int.lt(i, n))
  invariant int.safeDiv(i, d) == int.safeDiv(i, d)
  invariant [end]: int.safeDiv(n, d) == int.safeDiv(n, d)
  {
    i := int.add(i, 1);
    assert [loop_invariant_end_calls_Int.SafeDiv_0_1]: !(d == 0);
    assert [loop_invariant_end_calls_Int.SafeDiv_1_1]: !(d == 0);
    assert [loop_invariant_end_end_calls_Int.SafeDiv_0]: !(d == 0);
    assert [loop_invariant_end_end_calls_Int.SafeDiv_1]: !(d == 0);
  }
};
-/
#guard_msgs in
#eval (Std.format (transformProgram loopInvariantLabelClashPgm))

/-! ### Test 9c: End-of-body invariant checks with exits and a nested loop

The end-of-body checks go after the body's last statement. An `exit` to a block
inside the body (a continue) still reaches them; an `exit` out of the loop (a
break) skips them, which is sound since nothing reads the invariant on that
path. A nested loop gets its own end-of-body checks at the end of its own body. -/

def loopInvariantExitPgm :=
#strata
program Core;
procedure test(n : int, d : int)
spec {
  requires int.gt(d, 0);
} {
  var i : int := 0;
  lout: {
    while (int.lt(i, n))
      invariant int.safeDiv(i, d) == int.safeDiv(i, d)
    {
      lbody: {
        i := int.add(i, 1);
        if (i == 3) { exit lbody; }
        if (i == n) { exit lout; }
      }
      var j : int := 0;
      while (int.lt(j, i))
        invariant int.safeDiv(j, d) == int.safeDiv(j, d)
      { j := int.add(j, 1); }
    }
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

procedure test (n : int, d : int)
spec {
  requires [test_requires_0]: int.gt(d, 0);
  } {
  var i : int := 0;
  lout: {
    assert [loop_invariant_calls_Int.SafeDiv_0]: !(d == 0);
    assert [loop_invariant_calls_Int.SafeDiv_1]: !(d == 0);
    while (int.lt(i, n))
    invariant int.safeDiv(i, d) == int.safeDiv(i, d)
    {
      lbody: {
        i := int.add(i, 1);
        if (i == 3) {
          exit lbody;
        }
        if (i == n) {
          exit lout;
        }
      }
      var j : int := 0;
      assert [loop_invariant_calls_Int.SafeDiv_0_1]: !(d == 0);
      assert [loop_invariant_calls_Int.SafeDiv_1_1]: !(d == 0);
      while (int.lt(j, i))
      invariant int.safeDiv(j, d) == int.safeDiv(j, d)
      {
        j := int.add(j, 1);
        assert [loop_invariant_end_calls_Int.SafeDiv_0]: !(d == 0);
        assert [loop_invariant_end_calls_Int.SafeDiv_1]: !(d == 0);
      }
      assert [loop_invariant_end_calls_Int.SafeDiv_0_1]: !(d == 0);
      assert [loop_invariant_end_calls_Int.SafeDiv_1_1]: !(d == 0);
    }
  }
};
-/
#guard_msgs in
#eval (Std.format (transformProgram loopInvariantExitPgm))

/-! ### Test 10: `collectPrecondAsserts` tags Sequence bounds obligations with `outOfBoundsAccess`

Exercises the full `collectPrecondAsserts` path — the code called by
`transformStmt` / `mkContractWFLemma` / `mkFuncWFLemma` — and inspects the
metadata on the generated assert. Mirrors `OverflowCheckTest.lean`. -/

section SeqBoundsObligations

open Strata Core Lambda Core.PrecondElim Imperative

/-- Shared fvar fixtures so each per-op case below is a one-liner. -/
private def fxS : Core.Expression.Expr := .fvar Core.coreLoc ⟨"s", ()⟩ (some (Core.seqTy .int))
private def fxI : Core.Expression.Expr := .fvar Core.coreLoc ⟨"i", ()⟩ (some .int)
private def fxV : Core.Expression.Expr := .fvar Core.coreLoc ⟨"v", ()⟩ (some .int)
private def fxN : Core.Expression.Expr := .fvar Core.coreLoc ⟨"n", ()⟩ (some .int)
private def fxJ : Core.Expression.Expr := .fvar Core.coreLoc ⟨"j", ()⟩ (some .int)

/-- Check that `collectPrecondAsserts` produces exactly `expectedCount`
    obligations from `expr`, each tagged with `outOfBoundsAccess`. -/
private def assertOutOfBoundsObligations
    (expr : Core.Expression.Expr) (expectedCount : Nat) : IO Unit := do
  let stmts := collectPrecondAsserts Core.Factory {} expr "test" #[]
  assert! stmts.length == expectedCount
  for s in stmts do
    let md : MetaData Core.Expression := match s with
      | Statement.assert _ _ md => md | _ => #[]
    assert! md.getPropertyType == some MetaData.outOfBoundsAccess

-- Sequence.select / update / take / drop each emit one out-of-bounds obligation.
#eval assertOutOfBoundsObligations (LExpr.mkApp Core.coreLoc Core.seqSelectOp [fxS, fxI]) 1
#eval assertOutOfBoundsObligations (LExpr.mkApp Core.coreLoc Core.seqUpdateOp [fxS, fxI, fxV]) 1
#eval assertOutOfBoundsObligations (LExpr.mkApp Core.coreLoc Core.seqTakeOp   [fxS, fxN]) 1
#eval assertOutOfBoundsObligations (LExpr.mkApp Core.coreLoc Core.seqDropOp   [fxS, fxN]) 1

-- Nested: `Sequence.select(Sequence.update(s, i, v), j)` emits two
-- obligations (one per partial call), both tagged `outOfBoundsAccess`.
#eval assertOutOfBoundsObligations
  (LExpr.mkApp Core.coreLoc Core.seqSelectOp [LExpr.mkApp Core.coreLoc Core.seqUpdateOp [fxS, fxI, fxV], fxJ]) 2

-- Sequence.length is total: no precondition obligations generated.
#eval do
  let stmts := collectPrecondAsserts Core.Factory {}
    (LExpr.mkApp Core.coreLoc Core.seqLengthOp [fxS]) "test" #[]
  assert! stmts.isEmpty

/-! #### Test 10a: Pretty-printed obligation shape per partial op

Catches regressions that preserve count and metadata tag but corrupt the
obligation body (e.g. swapping `.Lt` for `.Le` at a call site, changing
the bound variable name, or swapping the lower/upper bound inside
`mkSeqBoundsPrecond`). -/

private def printFirstObligation (expr : Core.Expression.Expr) : IO Unit := do
  let stmts := collectPrecondAsserts Core.Factory {} expr "test" #[]
  match stmts.head? with
  | some (Statement.assert _ e _) => IO.println s!"{Std.format e}"
  | _ => IO.println "<unexpected>"

/-- info: int.le(0, i) && int.lt(i, Sequence.length(s)) -/
#guard_msgs in
#eval printFirstObligation (LExpr.mkApp Core.coreLoc Core.seqSelectOp [fxS, fxI])

/-- info: int.le(0, i) && int.lt(i, Sequence.length(s)) -/
#guard_msgs in
#eval printFirstObligation (LExpr.mkApp Core.coreLoc Core.seqUpdateOp [fxS, fxI, fxV])

/-- info: int.le(0, n) && int.le(n, Sequence.length(s)) -/
#guard_msgs in
#eval printFirstObligation (LExpr.mkApp Core.coreLoc Core.seqTakeOp [fxS, fxN])

/-- info: int.le(0, n) && int.le(n, Sequence.length(s)) -/
#guard_msgs in
#eval printFirstObligation (LExpr.mkApp Core.coreLoc Core.seqDropOp [fxS, fxN])

end SeqBoundsObligations

/-! ### Test: nested quantifiers with a partial-function call (regression)

A hypothesis captured outside a nested quantifier (`p == Outer_A(m)`) must have
its de Bruijn indices shifted when the accessor-call obligation for the inner
quantifier is generated. Otherwise `m` silently rebinds to the inner bound
variable `j` and the generated obligation fails to type-check with
"Impossible to unify (arrow Inner Outer) with (arrow int ...)".

`Inner` carries a second constructor so that `Inner..x` is a partial accessor
whose tester precondition reaches the generated `$$wf` lemma. -/

def nestedExistsWFPgm :=
#strata
program Core;
datatype Inner { Inner_Cons(x : int), Inner_Nil() };
datatype Outer { Outer_A(v : Inner) };

function bug(p: Outer): bool {
  exists m: Inner ::
    p == Outer_A(m)
    && (exists j: int :: Inner..x(m) == j)
}
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

datatype Inner {
  Inner_Cons(x : int),
  Inner_Nil()
};
datatype Outer {
  Outer_A(v : Inner)
};
lemma [bug_body_calls_Inner..x_0] (p : Outer, m : Inner, j : int): p == Outer_A(m) ==> Inner..isInner_Cons(m);
function bug (p : Outer) : bool {
  exists m : Inner :: p == Outer_A(m) && (exists j : int :: Inner..x(m) == j)
}
-/
#guard_msgs in
#eval (Std.format (transformProgram nestedExistsWFPgm))

/-! ### Test: a single-constructor datatype's accessor carries no obligation

`Inner..x` above is guarded by `Inner..isInner_Cons` because `Inner` has a
second constructor for that tester to rule out. Where the datatype has a single
constructor the tester holds for every value of the type, so the accessor is
total and the function needs no `$$wf` lemma at all. -/

def nestedExistsSingleConstrPgm :=
#strata
program Core;
datatype Inner { Inner_Cons(x : int) };
datatype Outer { Outer_A(v : Inner) };

function bug(p: Outer): bool {
  exists m: Inner ::
    p == Outer_A(m)
    && (exists j: int :: Inner..x(m) == j)
}
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

datatype Inner {
  Inner_Cons(x : int)
};
datatype Outer {
  Outer_A(v : Inner)
};
function bug (p : Outer) : bool {
  exists m : Inner :: p == Outer_A(m) && (exists j : int :: Inner..x(m) == j)
}
-/
#guard_msgs in
#eval (Std.format (transformProgram nestedExistsSingleConstrPgm))

/-! ### Test: `changed` flag for a nullary internal function whose body calls a
    precondition-carrying function

A nullary internal function has no abstraction binders, so it translates
straight to an initialized value. Its partial-call obligation is asserted at
the initialization site, and the pass reports `changed := true`. -/

/-- Run `PrecondElim` and return only its `changed` flag (`none` if the pass
    errors). -/
private def transformChanged (t : StrataDDM.Program) : Option Bool :=
  let program := translate t
  match Core.Transform.run program PrecondElim.precondElim coreFactoryState with
  | .error _ => none
  | .ok (changed, _) => some changed

private def nestedFuncCallsPartialPgm :=
#strata
program Core;

procedure P0()
{
  function bB() : int { int.safeModT(0, 2) }
};

#end

/-- info: some true -/
#guard_msgs in
#eval transformChanged nestedFuncCallsPartialPgm

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

procedure P0 ()
{
  assert [init_calls_Int.SafeModT_0]: !(2 == 0);
  var bB : int := int.safeModT(0, 2);
};
-/
#guard_msgs in
#eval (Std.format (transformProgram nestedFuncCallsPartialPgm))

/-! ### Test: polymorphic calls inside a polymorphic procedure

A procedure with type variable `tv` calls `g<a, b>` and `Sequence.select` at
instances that mention `tv`. -/

section PolyCallerTypeVars

open Lambda

/-- `g<a, b>(x : a, y : b) : bool`, uninterpreted, requires `y == y`. -/
private def gFunc : Core.Function :=
  { name := ⟨"g", ()⟩
    typeArgs := ["a", "b"]
    inputs := [(⟨"x", ()⟩, .ftvar "a"), (⟨"y", ()⟩, .ftvar "b")]
    output := .bool
    preconditions :=
      [⟨.eq Core.coreLoc (.fvar Core.coreLoc ⟨"y", ()⟩ none) (.fvar Core.coreLoc ⟨"y", ()⟩ none),
        Core.coreLoc⟩] }

/-- `assert g(true, x)` with `x : tv`. -/
private def callG (tv : String) : Core.Statement :=
  Core.Statement.assert "callG"
    (LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨"g", ()⟩ none)
      [.boolConst Core.coreLoc true, .fvar Core.coreLoc ⟨"x", ()⟩ (some (.ftvar tv))]) .empty

/-- `var t : Sequence tv := Sequence.select(s, 0)` with
    `s : Sequence (Sequence tv)`. -/
private def selectHead (tv : String) : Core.Statement :=
  Core.Statement.init ⟨"t", ()⟩ (.forAll [] (Core.seqTy (.ftvar tv)))
    (.det (LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨"Sequence.select", ()⟩ none)
      [.fvar Core.coreLoc ⟨"s", ()⟩ (some (Core.seqTy (Core.seqTy (.ftvar tv)))),
       .intConst Core.coreLoc 0])) .empty

/-- `g` and `procedure P<tv>(s : Sequence (Sequence tv), x : tv)` with body
    `body`. -/
private def polyCallerPgm (tv : String) (body : List Core.Statement) :
    Core.Program :=
  { decls := [
    .func gFunc .empty,
    .proc { header := { name := ⟨"P", ()⟩
                        typeArgs := [tv]
                        inputs :=
                          [(⟨"s", ()⟩, Core.seqTy (Core.seqTy (.ftvar tv))),
                           (⟨"x", ()⟩, .ftvar tv)]
                        outputs := [] }
            spec := { preconditions := [], postconditions := [] }
            body := .structured body false }
      .empty] }

/-- Run `precondElim` and `genOpaqueTypeParams`, then type check; show the
    program or the error. -/
private def precondElimThenCheck (p : Core.Program) : Std.Format :=
  let passes := fun p => do
    let (_, p) ← PrecondElim.precondElim p
    Core.genOpaqueTypeParams p
  match Core.Transform.run p passes coreFactoryState with
  | .error e => f!"transform failed: {e}"
  | .ok (_, p) =>
    match Core.typeCheck Core.VerifyOptions.default p with
    | .error e => f!"type error: {Std.format e}"
    | .ok p => Std.format p.stripMetaData

-- `g(true, x)` in `P<a>`: `g`'s `a` is `bool` and its `b` is `P`'s `a`.
/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

function g<a, b> (x : a, y : b) : bool;
type $__opaque_P_a_0;
procedure P (s : Sequence (Sequence $__opaque_P_a_0), x : $__opaque_P_a_0)
{
  assert [assert_callG_calls_g_0]: x == x;
  assert [callG]: g(true, x);
};
-/
#guard_msgs in
#eval precondElimThenCheck (polyCallerPgm "a" [callG "a"])

-- `Sequence.select(s, 0)` in `P<a>`: `Sequence.select`'s `a` is `Sequence a`.
/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

function g<a, b> (x : a, y : b) : bool;
type $__opaque_P_a_0;
procedure P (s : Sequence (Sequence $__opaque_P_a_0), x : $__opaque_P_a_0)
{
  assert [init_calls_Sequence.select_0]: int.le(0, 0) && int.lt(0, Sequence.length(s));
  var t : Sequence $__opaque_P_a_0 := Sequence.select(s, 0);
};
-/
#guard_msgs in
#eval precondElimThenCheck (polyCallerPgm "a" [selectHead "a"])

-- Both calls in `P<c>`, whose type variable is named unlike any of the
-- callees'.
/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

function g<a, b> (x : a, y : b) : bool;
type $__opaque_P_c_0;
procedure P (s : Sequence (Sequence $__opaque_P_c_0), x : $__opaque_P_c_0)
{
  assert [assert_callG_calls_g_0]: x == x;
  assert [callG]: g(true, x);
  assert [init_calls_Sequence.select_0]: int.le(0, 0) && int.lt(0, Sequence.length(s));
  var t : Sequence $__opaque_P_c_0 := Sequence.select(s, 0);
};
-/
#guard_msgs in
#eval precondElimThenCheck (polyCallerPgm "c" [callG "c", selectHead "c"])

/-- `k<c>(z : c) : bool`, uninterpreted. -/
private def kFunc : Core.Function :=
  { name := ⟨"k", ()⟩
    typeArgs := ["c"]
    inputs := [(⟨"z", ()⟩, .ftvar "c")]
    output := .bool }

/-- `h<a, b>(x : a, y : b) : bool`, uninterpreted, requires `k(y)`. -/
private def hFunc : Core.Function :=
  { name := ⟨"h", ()⟩
    typeArgs := ["a", "b"]
    inputs := [(⟨"x", ()⟩, .ftvar "a"), (⟨"y", ()⟩, .ftvar "b")]
    output := .bool
    preconditions :=
      [⟨.app Core.coreLoc (.op Core.coreLoc ⟨"k", ()⟩ (some (.arrow (LMonoTy.ftvar "b") .bool)))
          (.fvar Core.coreLoc ⟨"y", ()⟩ none), Core.coreLoc⟩] }

/-- `k`, `h` and `procedure P<tv>(x : tv)` with body
    `assert forall y : int :: h(x, y)`, where `y` carries no annotation. -/
private def forallHPgm (tv : String) : Core.Program :=
  let callH := LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨"h", ()⟩ none)
    [.fvar Core.coreLoc ⟨"x", ()⟩ (some (LMonoTy.ftvar tv)), .bvar Core.coreLoc 0]
  { decls := [
    .func kFunc .empty,
    .func hFunc .empty,
    .proc { header := { name := ⟨"P", ()⟩
                        typeArgs := [tv]
                        inputs := [(⟨"x", ()⟩, .ftvar tv)]
                        outputs := [] }
            spec := { preconditions := [], postconditions := [] }
            body := .structured
              [Core.Statement.assert "forallH" (LExpr.all Core.coreLoc "y" (some .int) callH)
                .empty] false }
      .empty] }

-- `h(x, y)` in `P<b>` with `y : int` bound by the quantifier: `h`'s `b` is
-- instantiated at `int`, not at the caller's `b`, so the inlined precondition
-- is `forall y : int :: k(y)`.
/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

function k<c> (z : c) : bool;
function h<a, b> (x : a, y : b) : bool;
type $__opaque_P_b_0;
procedure P (x : $__opaque_P_b_0)
{
  assert [assert_forallH_calls_h_0]: forall y : int :: k(y);
  assert [forallH]: forall y : int :: h(x, y);
};
-/
#guard_msgs in
#eval precondElimThenCheck (forallHPgm "b")

-- The same program with the caller's type parameter named `$__precond_1`, the name the pass
-- would give an undetermined type parameter of `h`: type checking keeps it, and here every type
-- parameter of `h` is determined, so the pass generates no type variable.
/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

function k<c> (z : c) : bool;
function h<a, b> (x : a, y : b) : bool;
type $__opaque_P_$__precond_1_0;
procedure P (x : $__opaque_P_$__precond_1_0)
{
  assert [assert_forallH_calls_h_0]: forall y : int :: k(y);
  assert [forallH]: forall y : int :: h(x, y);
};
-/
#guard_msgs in
#eval match Core.typeCheck .quiet (forallHPgm "$__precond_1") with
  | .ok p => precondElimThenCheck p
  | .error e => f!"type error: {Std.format e}"

/-- `ph<a, b>(x : a) : bool`, uninterpreted, requires `forall y : b :: k(y)`: a call determines
    `a` from its argument but never `b`. -/
private def phFunc : Core.Function :=
  { name := ⟨"ph", ()⟩
    typeArgs := ["a", "b"]
    inputs := [(⟨"x", ()⟩, .ftvar "a")]
    output := .bool
    preconditions :=
      [⟨LExpr.all Core.coreLoc "y" (some (.ftvar "b"))
          (.app Core.coreLoc (.op Core.coreLoc ⟨"k", ()⟩ (some (.arrow (.ftvar "b") .bool)))
            (.bvar Core.coreLoc 0)), Core.coreLoc⟩] }

/-- `k`, `ph` and `procedure P<$__precond_1>(x : $__precond_1)` asserting `ph(x)`. Its type
    parameter is named like the type variable precondition elimination gives `ph`'s `b`, the
    callee's second type parameter. -/
private def phantomPrecondPgm : Core.Program :=
  let tv := "$__precond_1"
  let callPh := LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨"ph", ()⟩ none)
    [.fvar Core.coreLoc ⟨"x", ()⟩ (some (LMonoTy.ftvar tv))]
  { decls := [
    .func kFunc .empty,
    .func phFunc .empty,
    .proc { header := { name := ⟨"P", ()⟩
                        typeArgs := [tv]
                        inputs := [(⟨"x", ()⟩, .ftvar tv)]
                        outputs := [] }
            spec := { preconditions := [], postconditions := [] }
            body := .structured [Core.Statement.assert "callPh" callPh .empty] false }
      .empty] }

-- The phase warns and names `ph`'s undetermined `b` `$__precond_1_1`, apart from `P`'s type
-- parameter `$__precond_1`, which it would otherwise capture.
/--
info: [warning] precondElim: the program uses names starting with '$__precond', which overlaps the prefixes '$__precond_' this pass generates; it checks its generated names against the program's (slower).
program Core;

function k<c> (z : c) : bool;
function ph<a, b> (x : a) : bool;
procedure P<$__precond_1> (x : $__precond_1)
{
  assert [assert_callPh_calls_ph_0]: forall y : $__precond_1_1 :: k(y);
  assert [callPh]: ph(x);
};
-/
#guard_msgs in
#eval show IO Unit from do
  match ← (Core.runTransforms phantomPrecondPgm [Core.precondElimPipelinePhase]
      (initState := coreFactoryState)).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    for w in st.warnings do IO.println s!"[warning] {w.message}"
    IO.println (Std.format ({ decls := p'.decls } : Core.Program).stripMetaData)

-- A run that checks only a monomorphic call (`int.safeDiv`) names no type variable, so it does
-- not record `$__precond_`, and a second run, trusting the record, does not warn.
/--
info: warnings: 0
recorded: []
-/
#guard_msgs in
#eval show IO Unit from do
  match ← (Core.runTransforms (translate divInBodyPgm)
      [Core.precondElimPipelinePhase, Core.precondElimPipelinePhase]
      (initState := { coreFactoryState with identPrefixesTrusted := true })).toBaseIO with
  | .error e => IO.println e.message
  | .ok (p', st) =>
    IO.println s!"warnings: {st.warnings.size}"
    IO.println s!"recorded: {(p'.usedIdentPrefixes.getD []).filter (·.startsWith "$__precond")}"

/-- `f<a>(x : int) : a`, uninterpreted, requires `forall y : a :: k(y)`. -/
private def fResFunc : Core.Function :=
  { name := ⟨"f", ()⟩
    typeArgs := ["a"]
    inputs := [(⟨"x", ()⟩, .int)]
    output := .ftvar "a"
    preconditions :=
      [⟨LExpr.all Core.coreLoc "y" (some (.ftvar "a"))
          (.app Core.coreLoc (.op Core.coreLoc ⟨"k", ()⟩ none) (.bvar Core.coreLoc 0)),
              Core.coreLoc⟩] }

/-- `k`, `f` and `procedure P<tv>()` with body `var t : tv := f(0)`. -/
private def fResPgm (tv : String) : Core.Program :=
  { decls := [
    .func kFunc .empty,
    .func fResFunc .empty,
    .proc { header := { name := ⟨"P", ()⟩, typeArgs := [tv], inputs := [], outputs := [] }
            spec := { preconditions := [], postconditions := [] }
            body := .structured
              [Core.Statement.init ⟨"t", ()⟩ (.forAll [] (.ftvar tv))
                (.det (.app Core.coreLoc (.op Core.coreLoc ⟨"f", ()⟩ none)
                       (.intConst Core.coreLoc 0))) .empty] false }
      .empty] }

/-- Type check, then run `precondElim`; show the program or the error. -/
private def checkThenPrecondElim (p : Core.Program) : Std.Format :=
  match Core.typeCheck Core.VerifyOptions.default p with
  | .error e => f!"type error: {Std.format e}"
  | .ok p =>
    match Core.Transform.run p PrecondElim.precondElim coreFactoryState with
    | .error e => f!"transform failed: {e}"
    | .ok (_, p) => Std.format p.stripMetaData

-- `f(0)` in `P<a>`, annotated by the type check at `int → a`, `f`'s declared
-- type: `f`'s `a` is `P`'s `a`.
/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

function k<c> (z : c) : bool;
function f<a> (x : int) : a;
procedure P<a> ()
{
  assert [init_calls_f_0]: forall y : a :: k(y);
  var t : a := f(0);
};
-/
#guard_msgs in
#eval checkThenPrecondElim (fResPgm "a")

-- The same program with `P`'s type parameter named `c`: the same output with
-- `a` renamed to `c`.
/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

function k<c> (z : c) : bool;
function f<a> (x : int) : a;
procedure P<c> ()
{
  assert [init_calls_f_0]: forall y : c :: k(y);
  var t : c := f(0);
};
-/
#guard_msgs in
#eval checkThenPrecondElim (fResPgm "c")

end PolyCallerTypeVars

/-! ### Nested calls to a recursive block

Both calls use the same variable `nest_fn` for `nest`, so the well-formedness
lemma states the division's precondition for the nested call as written. -/

def nestedRecCallPgm :=
#strata
program Core;

datatype IntList { Nil(), Cons(hd: int, tl: IntList) };

rec function nest (@[cases] xs : IntList, acc : int) : int
{
  if IntList..isNil(xs) then acc
  else int.safeDiv(1, nest(IntList..tl(xs), nest(IntList..tl(xs), acc)))
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

datatype IntList {
  Nil(),
  Cons(hd : int, tl : IntList)
};
lemma [nest_body_calls_IntList..tl_0] (xs : IntList, acc : int): !(IntList..isNil(xs)) ==> IntList..isCons(xs);
lemma [nest_body_calls_IntList..tl_1] (xs : IntList, acc : int): !(IntList..isNil(xs)) ==> IntList..isCons(xs);
lemma [nest_body_calls_Int.SafeDiv_2] (xs : IntList, acc : int, nest_fn : (IntList -> int -> int)): !(IntList..isNil(xs)) ==> !(nest_fn(IntList..tl(xs), nest_fn(IntList..tl(xs), acc)) == 0);
rec function nest (@[cases] xs : IntList, acc : int) : int
{
  if IntList..isNil(xs) then acc else int.safeDiv(1, nest(IntList..tl(xs), nest(IntList..tl(xs), acc)))
};
-/
#guard_msgs in
#eval (Std.format (transformProgram nestedRecCallPgm))

/-! ### Identical polymorphic calls at different instantiations

The two calls `g(Nil())` stand at `MyList int` and `MyList bool`. The program is
type checked first, so each call is annotated at its instantiation, and each
gets its own variable for `g` of that type. `g`'s own lemma keeps `g`'s type
parameter `b`. -/

def polymorphicCallsAtTwoTypesPgm :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };

rec function f (@[cases] xs : MyList int) : int
{
  if MyList..isNil(xs) then 0
  else if g(Nil()) == Cons(1, Nil()) then (if g(Nil()) == Cons(true, Nil()) then f(MyList..tl(xs)) else 1)
  else 2
}
function g<b> (@[cases] ys : MyList b) : MyList b
{
  if MyList..isNil(ys) then ys else if int.lt(f(Nil()), 0) then ys else g(MyList..tl(ys))
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

datatype MyList (a : Type) {
  Nil(),
  Cons(hd : a, tl : MyList a)
};
lemma [f_body_calls_MyList..tl_0] (xs : (MyList int), g_fn : (MyList bool -> MyList bool), g_fn_1 : (MyList int -> MyList int)): g_fn(Nil) == Cons(true, Nil) ==> g_fn_1(Nil) == Cons(1, Nil) ==> !(MyList..isNil(xs)) ==> MyList..isCons(xs);
lemma [g_body_calls_MyList..tl_0] <b>(ys : (MyList b), f_fn : (MyList int -> int)): !(int.lt(f_fn(Nil), 0)) ==> !(MyList..isNil(ys)) ==> MyList..isCons(ys);
rec function f (@[cases] xs : MyList int) : int
{
  if MyList..isNil(xs) then 0 else if g(Nil) == Cons(1, Nil) then if g(Nil) == Cons(true, Nil) then f(MyList..tl(xs)) else 1 else 2
}
function g<b> (@[cases] ys : MyList b) : MyList b
{
  if MyList..isNil(ys) then ys else if int.lt(f(Nil), 0) then ys else g(MyList..tl(ys))
};
-/
#guard_msgs in
#eval checkThenPrecondElim (translate polymorphicCallsAtTwoTypesPgm)

/-! ### A recursive block where one function has a precondition

`g<b>` has the precondition `0 <= k` and `f` has none. Only `g` is guarded: its body becomes
`if 0 <= k then body else g$unguarded(ys, k)`, with `g$unguarded<b>` declared after the
well-formedness lemmas and before the block. `f` keeps its body. The output type checks, so
`g$unguarded` is called at `g`'s own type variable `b`. -/

def guardedRecBlockPgm :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };

rec function f (@[cases] xs : MyList int) : int
{
  if MyList..isNil(xs) then 0 else int.add(g(xs, 0), f(MyList..tl(xs)))
}
function g<b> (@[cases] ys : MyList b, k : int) : int
  requires [g_pre]: int.le(0, k);
{
  if MyList..isNil(ys) then k else g(MyList..tl(ys), int.add(k, 1))
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

datatype MyList (a : Type) {
  Nil(),
  Cons(hd : a, tl : MyList a)
};
lemma [f_body_calls_g_0] (xs : (MyList int)): !(MyList..isNil(xs)) ==> int.le(0, 0);
lemma [f_body_calls_MyList..tl_1] (xs : (MyList int)): !(MyList..isNil(xs)) ==> MyList..isCons(xs);
lemma [g_body_calls_MyList..tl_0] <b>(ys : (MyList b), k : int): int.le(0, k) ==> !(MyList..isNil(ys)) ==> MyList..isCons(ys);
lemma [g_body_calls_g_1] <b>(ys : (MyList b), k : int): int.le(0, k) ==> !(MyList..isNil(ys)) ==> int.le(0, int.add(k, 1));
function g$unguarded<b> (ys : MyList b, k : int) : int;
rec function f (@[cases] xs : MyList int) : int
{
  if MyList..isNil(xs) then 0 else int.add(g(xs, 0), f(MyList..tl(xs)))
}
function g<b> (@[cases] ys : MyList b, k : int) : int
{
  if int.le(0, k) then if MyList..isNil(ys) then k else g(MyList..tl(ys), int.add(k, 1)) else g$unguarded(ys, k)
};
-/
#guard_msgs in
#eval (Std.format (transformProgram guardedRecBlockPgm))

/-! ### A precondition that calls a function of its own block

`headOr`'s precondition `0 <= len(l)` calls `len`, a function of `headOr`'s block, but `len`
unfolds only at smaller arguments, so the guard is the plain precondition. `f`'s precondition
`f(l) == 0` calls `f` at its own argument, which the partial evaluator would unfold again at
each unfolding of `f`, so `f`'s guard is `PrecondElim.lazyGuard`'s
`forall _ : bool :: f(l) == 0`, whose binder keeps the evaluator out. `g`'s precondition calls
`g` only at `L..tl(l)`, a strict subterm of a constructor argument, so its guard is plain.
`h`'s precondition calls `h` at `L..tl(Cons(0, l))`, which evaluates to `l`, and `k`'s at
`tl2(l)`, which is smaller but not a selector chain applied to `l`, so both guards are lazy. -/

def blockCallInPrePgm :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

function tl2 (l : L) : L { if L..isNil(l) then l else L..tl(l) }

rec function len (@[cases] l : L) : int
{
  if L..isNil(l) then 0 else int.add(1, len(L..tl(l)))
}
function headOr (@[cases] l : L, d : int) : int
  requires [headOr_pre]: int.le(0, len(l));
{
  if L..isNil(l) then d else L..hd(l)
};

rec function f (@[cases] l : L) : int
  requires [f_pre]: f(l) == 0;
{
  int.add(f(l), 1)
};

rec function g (@[cases] l : L) : int
  requires [g_pre]: if L..isNil(l) then true else int.le(0, g(L..tl(l)));
{
  if L..isNil(l) then 0 else g(L..tl(l))
};

rec function h (@[cases] l : L) : int
  requires [h_pre]: int.le(0, h(L..tl(Cons(0, l))));
{
  if L..isNil(l) then 0 else h(L..tl(l))
};

rec function k (@[cases] l : L) : int
  requires [k_pre]: if L..isNil(l) then true else int.le(0, k(tl2(l)));
{
  if L..isNil(l) then 0 else k(L..tl(l))
};

#end

/-- info: [Strata.Core] Type checking succeeded.

---
info: program Core;

datatype L {
  Nil(),
  Cons(hd : int, tl : L)
};
lemma [tl2_body_calls_L..tl_0] (l : L): !(L..isNil(l)) ==> L..isCons(l);
function tl2 (l : L) : L {
  if L..isNil(l) then l else L..tl(l)
}
lemma [len_body_calls_L..tl_0] (l : L): !(L..isNil(l)) ==> L..isCons(l);
lemma [headOr_body_calls_L..hd_0] (l : L, d : int, len_fn : (L -> int)): int.le(0, len_fn(l)) ==> !(L..isNil(l)) ==> L..isCons(l);
function headOr$unguarded (l : L, d : int) : int;
rec function len (@[cases] l : L) : int
{
  if L..isNil(l) then 0 else int.add(1, len(L..tl(l)))
}
function headOr (@[cases] l : L, d : int) : int
{
  if int.le(0, len(l)) then if L..isNil(l) then d else L..hd(l) else headOr$unguarded(l, d)
};
lemma [f_precond_calls_f_0] (l : L, f_fn : (L -> int)): f_fn(l) == 0;
lemma [f_body_calls_f_0] (l : L, f_fn : (L -> int)): f_fn(l) == 0 ==> f_fn(l) == 0;
function f$unguarded (l : L) : int;
rec function f (@[cases] l : L) : int
{
  if forall $__lazyGuard : bool :: f(l) == 0 then int.add(f(l), 1) else f$unguarded(l)
};
lemma [g_precond_calls_L..tl_0] (l : L): !(L..isNil(l)) ==> L..isCons(l);
lemma [g_precond_calls_g_1] (l : L, g_fn : (L -> int)): !(L..isNil(l)) ==> (if L..isNil(L..tl(l)) then true else int.le(0, g_fn(L..tl(L..tl(l)))));
lemma [g_body_calls_L..tl_0] (l : L, g_fn : (L -> int)): (if L..isNil(l) then true else int.le(0, g_fn(L..tl(l)))) ==> !(L..isNil(l)) ==> L..isCons(l);
lemma [g_body_calls_g_1] (l : L, g_fn : (L -> int)): (if L..isNil(l) then true else int.le(0, g_fn(L..tl(l)))) ==> !(L..isNil(l)) ==> (if L..isNil(L..tl(l)) then true else int.le(0, g_fn(L..tl(L..tl(l)))));
function g$unguarded (l : L) : int;
rec function g (@[cases] l : L) : int
{
  if if L..isNil(l) then true else int.le(0, g(L..tl(l))) then if L..isNil(l) then 0 else g(L..tl(l)) else g$unguarded(l)
};
lemma [h_precond_calls_L..tl_0] (l : L): L..isCons(Cons(0, l));
lemma [h_precond_calls_h_1] (l : L, h_fn : (L -> int)): int.le(0, h_fn(L..tl(Cons(0, L..tl(Cons(0, l))))));
lemma [h_body_calls_L..tl_0] (l : L, h_fn : (L -> int)): int.le(0, h_fn(L..tl(Cons(0, l)))) ==> !(L..isNil(l)) ==> L..isCons(l);
lemma [h_body_calls_h_1] (l : L, h_fn : (L -> int)): int.le(0, h_fn(L..tl(Cons(0, l)))) ==> !(L..isNil(l)) ==> int.le(0, h_fn(L..tl(Cons(0, L..tl(l)))));
function h$unguarded (l : L) : int;
rec function h (@[cases] l : L) : int
{
  if forall $__lazyGuard : bool :: int.le(0, h(L..tl(Cons(0, l)))) then if L..isNil(l) then 0 else h(L..tl(l)) else h$unguarded(l)
};
lemma [k_precond_calls_k_0] (l : L, k_fn : (L -> int)): !(L..isNil(l)) ==> (if L..isNil(tl2(l)) then true else int.le(0, k_fn(tl2(tl2(l)))));
lemma [k_body_calls_L..tl_0] (l : L, k_fn : (L -> int)): (if L..isNil(l) then true else int.le(0, k_fn(tl2(l)))) ==> !(L..isNil(l)) ==> L..isCons(l);
lemma [k_body_calls_k_1] (l : L, k_fn : (L -> int)): (if L..isNil(l) then true else int.le(0, k_fn(tl2(l)))) ==> !(L..isNil(l)) ==> (if L..isNil(L..tl(l)) then true else int.le(0, k_fn(tl2(L..tl(l)))));
function k$unguarded (l : L) : int;
rec function k (@[cases] l : L) : int
{
  if forall $__lazyGuard : bool :: (if L..isNil(l) then true else int.le(0, k(tl2(l)))) then if L..isNil(l) then 0 else k(L..tl(l)) else k$unguarded(l)
};-/
#guard_msgs in
#eval (Std.format (transformProgram blockCallInPrePgm))

/-! ### Chains through preconditions

Only the calls of bodies are bounded by the termination check and the `decreases` measures.
`a`'s precondition calls `a` at `n + 1`; a call of a function without a `@[cases]` parameter
is not shrinking in a precondition, so `a`'s guard is lazy. `f`'s precondition calls `g` at
`L..tl(l)`, which shrinks, and `g`'s calls `f` at `Cons(0, m)`, which does not; a shrinking
call in a precondition continues the chain, so both guards are lazy. -/

def preChainPgm :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function a (n : int) : int
  requires [a_pre]: int.le(0, a(int.add(n, 1)));
  decreases n
{
  if int.le(n, 0) then 0 else int.add(1, a(int.sub(n, 1)))
};

rec function f (@[cases] l : L) : int
  requires [f_pre]: int.le(0, g(L..tl(l)));
{
  g(L..tl(l))
}
function g (@[cases] m : L) : int
  requires [g_pre]: int.le(0, f(Cons(0, m)));
{
  0
};

#end

/-- info: [Strata.Core] Type checking succeeded.

---
info: program Core;

datatype L {
  Nil(),
  Cons(hd : int, tl : L)
};
lemma [a_precond_calls_a_0] (n : int, a_fn : (int -> int)): int.le(0, a_fn(int.add(int.add(n, 1), 1)));
lemma [a_body_calls_a_0] (n : int, a_fn : (int -> int)): int.le(0, a_fn(int.add(n, 1))) ==> !(int.le(n, 0)) ==> int.le(0, a_fn(int.add(int.sub(n, 1), 1)));
function a$unguarded (n : int) : int;
rec function a (n : int) : int
decreases n
  {
  if forall $__lazyGuard : bool :: int.le(0, a(int.add(n, 1))) then if int.le(n, 0) then 0 else int.add(1, a(int.sub(n, 1))) else a$unguarded(n)
};
lemma [f_precond_calls_L..tl_0] (l : L): L..isCons(l);
lemma [f_precond_calls_g_1] (l : L, f_fn : (L -> int)): int.le(0, f_fn(Cons(0, L..tl(l))));
lemma [f_body_calls_L..tl_0] (l : L, g_fn : (L -> int)): int.le(0, g_fn(L..tl(l))) ==> L..isCons(l);
lemma [f_body_calls_g_1] (l : L, g_fn : (L -> int), f_fn : (L -> int)): int.le(0, g_fn(L..tl(l))) ==> int.le(0, f_fn(Cons(0, L..tl(l))));
lemma [g_precond_calls_f_0] (m : L, g_fn : (L -> int)): int.le(0, g_fn(L..tl(Cons(0, m))));
function f$unguarded (l : L) : int;
function g$unguarded (m : L) : int;
rec function f (@[cases] l : L) : int
{
  if forall $__lazyGuard : bool :: int.le(0, g(L..tl(l))) then g(L..tl(l)) else f$unguarded(l)
}
function g (@[cases] m : L) : int
{
  if forall $__lazyGuard : bool :: int.le(0, f(Cons(0, m))) then 0 else g$unguarded(m)
};-/
#guard_msgs in
#eval (Std.format (transformProgram preChainPgm))

/-! ### Partial functions in a CFG body

A call in a block command gets its precondition check right before the command; a call in a
branch condition gets its check after the block's last command. The contract's
well-formedness lemma is generated as for a structured body. -/

private def divInCFGPgm :=
#strata
program Core;

procedure test(a : int, b : int, out r : int)
spec { requires [b_ok]: int.gt(int.safeDiv(10, b), 0); }
cfg entry {
  entry: { r := int.safeDiv(10, a);
    branch (int.gt(int.safeDiv(r, b), 0)) goto pos else goto done; }
  pos: { r := int.add(r, 1); goto done; }
  done: { return; }
};

#end

/--
info: [Strata.Core] Type checking succeeded.

program Core;

lemma [test_pre_b_ok_calls_Int.SafeDiv_0] (a : int, b : int, r : int): !(b == 0);
procedure test (a : int, b : int, out r : int)
spec {
  requires [b_ok]: int.gt(int.safeDiv(10, b), 0);
  } cfg entry {
  entry: {
    assert [set_r_calls_Int.SafeDiv_0]: !(a == 0);
    r := int.safeDiv(10, a);
    assert [branch_cond_calls_Int.SafeDiv_0]: !(b == 0);
    branch (int.gt(int.safeDiv(r, b), 0)) goto pos else goto done;
  }
  pos: {
    r := int.add(r, 1);
    goto done;
  }
  done: {
    return;
  }
};
-/
#guard_msgs (whitespace := lax) in
#eval IO.println ((Std.format (transformProgram divInCFGPgm)).pretty 96)

/-! ### Test: a call keeps the type arguments it stores

The argument `int.safeDiv(10, a)` makes the transform emit an assertion in front of the call; the
call itself, in a structured body and in a control-flow graph block, keeps its stored type
argument `int`. -/

section StoredTyArgs

open Lambda Lambda.LExpr.SyntaxMono Core.Syntax
open Core.TestUtil (cfgProc identityDecl mkProc programText tyArgsOfResult)

/-- The argument `int.safeDiv(10, a)`, whose precondition `a != 0` the transform asserts. -/
private def safeDivArg : Expression.Expr := eb[((~Int.SafeDiv #10) a)]

/-- A structured `Caller` that calls `Identity` with the stored type argument `int`. -/
private def storedTyArgsStructured : Core.Program := { decls :=
  [identityDecl,
   mkProc "Caller" [] [("a", .int)] [("m", .int)]
     [Statement.call "Identity" (some [.forAll [] .int]) [.inArg safeDivArg, .outArg "m"]
        .empty]] }

/-- A `Caller` with a control-flow graph body that calls `Identity` with the stored type
    argument `int`. -/
private def storedTyArgsCfg : Core.Program := { decls :=
  [identityDecl,
   cfgProc "Caller" [("a", .int)] [("m", .int)]
     [("entry",
       { cmds := [.call "Identity" (some [.forAll [] .int])
                    [.inArg safeDivArg, .outArg "m"] .empty],
         transfer := .finish .empty })]] }

/-- The program that `precondElim` produces for `pgm`. -/
private def precondElimResult (pgm : Core.Program) :=
  (Core.Transform.run pgm PrecondElim.precondElim coreFactoryState).map (·.2)

/-- info: [some ["int"]] -/
#guard_msgs in
#eval tyArgsOfResult (precondElimResult storedTyArgsStructured)

/-- info: [some ["int"]] -/
#guard_msgs in
#eval tyArgsOfResult (precondElimResult storedTyArgsCfg)

/--
info: program Core;

procedure Identity<T> (x : T, out y : T)
{
  y := x;
};
procedure Caller (a : int, out m : int)
{
  assert [call_Identity_arg_calls_Int.SafeDiv_0]: !(a == 0);
  call Identity(int.safeDiv(10, a), out m);
};
-/
#guard_msgs in
#eval IO.println (programText (precondElimResult storedTyArgsStructured))

/--
info: program Core;

procedure Identity<T> (x : T, out y : T)
{
  y := x;
};
procedure Caller (a : int, out m : int)
cfg entry {
  entry: {
    assert [call_Identity_arg_calls_Int.SafeDiv_0]: !(a == 0);
    call Identity(int.safeDiv(10, a), out m);
    return;
  }
};
-/
#guard_msgs in
#eval IO.println (programText (precondElimResult storedTyArgsCfg))

end StoredTyArgs

/-! A generated lemma name avoids the program's assert labels: the lemma for the
body of `f` would be named `f_body_calls_Int.SafeDiv_0`, which a procedure's
assert already uses, so it gets a fresh name. -/

def assertLabelClashPgm :=
#strata
program Core;

function f(x : int) : int
  requires x != 0;
{ int.safeDiv(10, x) }

procedure P(y : int) {
  assert [f_body_calls_Int.SafeDiv_0]: y == 2;
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

lemma [f_body_calls_Int.SafeDiv_0_1] (x : int): !(x == 0) ==> !(x == 0);
function f (x : int) : int {
  int.safeDiv(10, x)
}
procedure P (y : int)
{
  assert [f_body_calls_Int.SafeDiv_0]: y == 2;
};
-/
#guard_msgs in
#eval (Std.format (transformProgram assertLabelClashPgm))

/-! The same holds for an assert at any depth of a procedure body: here inside
an `if` branch. -/

def nestedAssertLabelClashPgm :=
#strata
program Core;

function f(x : int) : int
  requires x != 0;
{ int.safeDiv(10, x) }

procedure P(y : int) {
  if (int.gt(y, 0)) {
    assert [f_body_calls_Int.SafeDiv_0]: y == 2;
  }
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

lemma [f_body_calls_Int.SafeDiv_0_1] (x : int): !(x == 0) ==> !(x == 0);
function f (x : int) : int {
  int.safeDiv(10, x)
}
procedure P (y : int)
{
  if (int.gt(y, 0)) {
    assert [f_body_calls_Int.SafeDiv_0]: y == 2;
  }
};
-/
#guard_msgs in
#eval (Std.format (transformProgram nestedAssertLabelClashPgm))

/-! And for a loop invariant's label. -/

def invariantLabelClashPgm :=
#strata
program Core;

function f(x : int) : int
  requires x != 0;
{ int.safeDiv(10, x) }

procedure P(n : int) {
  var i : int := 0;
  while (int.lt(i, n))
    invariant [f_body_calls_Int.SafeDiv_0]: int.ge(i, 0)
  {
    i := int.add(i, 1);
  }
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

lemma [f_body_calls_Int.SafeDiv_0_1] (x : int): !(x == 0) ==> !(x == 0);
function f (x : int) : int {
  int.safeDiv(10, x)
}
procedure P (n : int)
{
  var i : int := 0;
  while (int.lt(i, n))
  invariant [f_body_calls_Int.SafeDiv_0]: int.ge(i, 0)
  {
    i := int.add(i, 1);
  }
};
-/
#guard_msgs in
#eval (Std.format (transformProgram invariantLabelClashPgm))

/-! And for a postcondition's label, which the procedure check asserts. -/

def ensuresLabelClashPgm :=
#strata
program Core;

function f(x : int) : int
  requires x != 0;
{ int.safeDiv(10, x) }

procedure P(y : int)
spec { ensures [f_body_calls_Int.SafeDiv_0]: y == y; }
{
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

lemma [f_body_calls_Int.SafeDiv_0_1] (x : int): !(x == 0) ==> !(x == 0);
function f (x : int) : int {
  int.safeDiv(10, x)
}
procedure P (y : int)
spec {
  ensures [f_body_calls_Int.SafeDiv_0]: y == y;
  } {
  
};
-/
#guard_msgs in
#eval (Std.format (transformProgram ensuresLabelClashPgm))

/-! And for a precondition's label, which the procedure check assumes. -/

def requiresLabelClashPgm :=
#strata
program Core;

function f(x : int) : int
  requires x != 0;
{ int.safeDiv(10, x) }

procedure P(y : int)
spec { requires [f_body_calls_Int.SafeDiv_0]: y == y; }
{
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

lemma [f_body_calls_Int.SafeDiv_0_1] (x : int): !(x == 0) ==> !(x == 0);
function f (x : int) : int {
  int.safeDiv(10, x)
}
procedure P (y : int)
spec {
  requires [f_body_calls_Int.SafeDiv_0]: y == y;
  } {
  
};
-/
#guard_msgs in
#eval (Std.format (transformProgram requiresLabelClashPgm))

/-! And for a `cover` in a structured body. -/

def coverLabelClashPgm :=
#strata
program Core;

function f(x : int) : int
  requires x != 0;
{ int.safeDiv(10, x) }

procedure P(y : int) {
  if (int.gt(y, 0)) {
    cover [f_body_calls_Int.SafeDiv_0]: y == 2;
  }
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

lemma [f_body_calls_Int.SafeDiv_0_1] (x : int): !(x == 0) ==> !(x == 0);
function f (x : int) : int {
  int.safeDiv(10, x)
}
procedure P (y : int)
{
  if (int.gt(y, 0)) {
    cover [f_body_calls_Int.SafeDiv_0]: y == 2;
  }
};
-/
#guard_msgs in
#eval (Std.format (transformProgram coverLabelClashPgm))

/-! And for an `assume` in a structured body. -/

def assumeLabelClashPgm :=
#strata
program Core;

function f(x : int) : int
  requires x != 0;
{ int.safeDiv(10, x) }

procedure P(y : int) {
  assume [f_body_calls_Int.SafeDiv_0]: y == 2;
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

lemma [f_body_calls_Int.SafeDiv_0_1] (x : int): !(x == 0) ==> !(x == 0);
function f (x : int) : int {
  int.safeDiv(10, x)
}
procedure P (y : int)
{
  assume [f_body_calls_Int.SafeDiv_0]: y == 2;
};
-/
#guard_msgs in
#eval (Std.format (transformProgram assumeLabelClashPgm))

/-! The checks inserted in a procedure are named apart within that procedure
and from the program's declarations, not from the other procedures' checks, so
their labels do not depend on which other procedures the program has or on
their order: here both procedures get `init_calls_Int.SafeDiv_0`. -/

def twoProcsChecksPgm :=
#strata
program Core;

procedure A(a : int) {
  var z : int := int.safeDiv(1, a);
};
procedure B(b : int) {
  var w : int := int.safeDiv(1, b);
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

procedure A (a : int)
{
  assert [init_calls_Int.SafeDiv_0]: !(a == 0);
  var z : int := int.safeDiv(1, a);
};
procedure B (b : int)
{
  assert [init_calls_Int.SafeDiv_0]: !(b == 0);
  var w : int := int.safeDiv(1, b);
};
-/
#guard_msgs in
#eval (Std.format (transformProgram twoProcsChecksPgm))

/-! The pass renames only the checks it inserts in this run: a check of its
input keeps its label whatever metadata it carries, here an assert written with
the annotation `wellFormednessCheck`. -/

def taggedCheckPgm :=
#strata
program Core;

procedure P(y : int) {
  @[wellFormednessCheck] assert [mine]: y == 2;
};

#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: program Core;

procedure P (y : int)
{
  assert [mine]: y == 2;
};
-/
#guard_msgs in
#eval (Std.format (transformProgram taggedCheckPgm))

/-! The same holds for a check that carries the field the pass marks the checks
it inserts with (`insertedCheckKey`), which no parsed program can write but a
program built through the API can: the pass then marks its own checks with a
key that no check of its input carries, so it changes no check of its input,
label or metadata. Here the field is put on every check and loop of the
translated program. -/

/-- `t` translated, with the field the pass would mark its checks with on an
    empty program, `precondElim inserted check`, on each `assert`, `assume`,
    `cover` and loop of its procedure bodies. -/
private def translateMarked (t : StrataDDM.Program) : Core.Program :=
  let key := insertedCheckKey { decls := [] }
  let mark (md : Imperative.MetaData Expression) := md.pushElem key (.switch true)
  let markCheck (l : String) (md : Imperative.MetaData Expression) :
      Id (String × Imperative.MetaData Expression) := pure (l, mark md)
  let markLoop (_ : List String) (md : Imperative.MetaData Expression) :
      Id (Imperative.MetaData Expression) := pure (mark md)
  { decls := (translate t).decls.map fun
      | .proc proc md =>
        let body := (Procedure.Body.mapCheckLabelsM markCheck proc.body (fLoop := markLoop)).run
        .proc { proc with body } md
      | d => d }

/-- `precondElim` on `translateMarked t`. -/
private def precondElimMarked (t : StrataDDM.Program) : Core.Program :=
  match Core.Transform.run (translateMarked t) PrecondElim.precondElim coreFactoryState with
  | .error e => panic! s!"PrecondElim failed: {e}"
  | .ok (_, p) => p

/-- The label and metadata of each check of a procedure body of `p`, and the
    invariant labels and metadata of each of its loops. -/
private def checks (p : Core.Program) :
    List (List String × Imperative.MetaData Expression) :=
  let onCheck (l : String) (md : Imperative.MetaData Expression) :
      StateM (List (List String × Imperative.MetaData Expression))
        (String × Imperative.MetaData Expression) :=
    modifyGet fun cs => ((l, md), ([l], md) :: cs)
  let onLoop (inv : List String) (md : Imperative.MetaData Expression) :
      StateM (List (List String × Imperative.MetaData Expression))
        (Imperative.MetaData Expression) :=
    modifyGet fun cs => (md, (inv, md) :: cs)
  (p.decls.foldl (init := []) fun cs d => match d with
    | .proc proc _ =>
      ((Procedure.Body.mapCheckLabelsM onCheck proc.body (fLoop := onLoop)).run cs).2
    | _ => cs).reverse

/-- Whether each check and loop of `translateMarked t` is in the output of the
    pass, with the same label and metadata. -/
private def keepsInputChecks (t : StrataDDM.Program) : Bool :=
  let out := checks (precondElimMarked t)
  (checks (translateMarked t)).all out.contains

/-! A marked assert keeps its label, which the check the pass inserts for the
call before it avoids. -/

def markedAssertPgm :=
#strata
program Core;

procedure P(a : int) {
  var z : int := int.safeDiv(1, a);
  assert [init_calls_Int.SafeDiv_0]: a == a;
};

#end

/--
info: program Core;

procedure P (a : int)
{
  assert [init_calls_Int.SafeDiv_0_1]: !(a == 0);
  var z : int := int.safeDiv(1, a);
  assert [init_calls_Int.SafeDiv_0]: a == a;
};
-/
#guard_msgs in
#eval (Std.format (precondElimMarked markedAssertPgm).stripMetaData)

#guard keepsInputChecks markedAssertPgm

/-! The invariant of a marked loop keeps its label too, which the inserted check
avoids. -/

def markedLoopPgm :=
#strata
program Core;

procedure P(a : int) {
  var z : int := int.safeDiv(1, a);
  var i : int := 0;
  while (int.lt(i, a))
    invariant [init_calls_Int.SafeDiv_0]: int.ge(i, 0)
  {
    i := int.add(i, 1);
  }
};

#end

/--
info: program Core;

procedure P (a : int)
{
  assert [init_calls_Int.SafeDiv_0_1]: !(a == 0);
  var z : int := int.safeDiv(1, a);
  var i : int := 0;
  while (int.lt(i, a))
  invariant [init_calls_Int.SafeDiv_0]: int.ge(i, 0)
  {
    i := int.add(i, 1);
  }
};
-/
#guard_msgs in
#eval (Std.format (precondElimMarked markedLoopPgm).stripMetaData)

#guard keepsInputChecks markedLoopPgm

/-! And a marked `assert` of a CFG block keeps its label, which the check
inserted in the same block avoids. -/

def markedCfgPgm :=
#strata
program Core;

procedure P(a : int)
cfg entry {
  entry: { var z : int := int.safeDiv(1, a);
    assert [init_calls_Int.SafeDiv_0]: a == a; return; }
};

#end

/--
info: program Core;

procedure P (a : int)
cfg entry {
  entry: {
    assert [init_calls_Int.SafeDiv_0_1]: !(a == 0);
    var z : int := int.safeDiv(1, a);
    assert [init_calls_Int.SafeDiv_0]: a == a;
    return;
  }
};
-/
#guard_msgs (whitespace := lax) in
#eval IO.println ((Std.format (precondElimMarked markedCfgPgm).stripMetaData).pretty 96)

#guard keepsInputChecks markedCfgPgm

/-! An inserted check copies the metadata of the statement it guards, and the
pass removes only its mark from it, so the check keeps every other field it
copied: here the guarded `var` declaration carries a field named like the mark
with the `_1` suffix, and an assert carries the base name, so the mark is
neither of them. -/

def inheritedFieldPgm :=
#strata
program Core;

procedure P(a : int) {
  var z : int := int.safeDiv(1, a);
  assert [mine]: a == a;
};

#end

/-- A field named like the base mark with the `_1` suffix. -/
private def suffixedField : Imperative.MetaDataElem.Field Expression :=
  .var ⟨"precondElim inserted check_1", ()⟩

/-- `t` translated, with `suffixedField` on each top-level `var` declaration and
    the base mark on each top-level `assert` of its structured procedure bodies. -/
private def translateInherited (t : StrataDDM.Program) : Core.Program :=
  let base := insertedCheckKey { decls := [] }
  let tag : Statement → Statement
    | .cmd (.cmd (.init x ty e md)) =>
      .cmd (.cmd (.init x ty e (md.pushElem suffixedField (.switch true))))
    | .cmd (.cmd (.assert l e md)) =>
      .cmd (.cmd (.assert l e (md.pushElem base (.switch true))))
    | s => s
  { decls := (translate t).decls.map fun
      | .proc proc md => match proc.body with
        | .structured ss o => .proc { proc with body := .structured (ss.map tag) o } md
        | _ => .proc proc md
      | d => d }

/-- `precondElim` on `translateInherited t`. -/
private def precondElimInherited (t : StrataDDM.Program) : Core.Program :=
  match Core.Transform.run (translateInherited t) PrecondElim.precondElim coreFactoryState with
  | .error e => panic! s!"PrecondElim failed: {e}"
  | .ok (_, p) => p

#guard (checks (precondElimInherited inheritedFieldPgm)).any fun (ls, md) =>
  ls == ["init_calls_Int.SafeDiv_0"] && (md.findElem suffixedField).isSome
#guard (checks (translateInherited inheritedFieldPgm)).all
  (checks (precondElimInherited inheritedFieldPgm)).contains

/-! The same holds in a CFG body, for a check inserted before a `call` and one
inserted after a block's commands for its `branch` condition: the call or the
branch carries the `_1`-suffixed field, one at a time so that each is checked on
its own, and an assert the base name. -/

def inheritedFieldCfgPgm :=
#strata
program Core;

procedure Q(x : int) {
};

procedure P(a : int)
cfg entry {
  entry: { call Q(int.safeDiv(1, a));
    assert [mine]: a == a;
    branch (int.gt(int.safeDiv(2, a), 0)) goto done else goto done; }
  done: { return; }
};

#end

/-- `t` translated, with `suffixedField` on each `call` command if `onCall` and on
    each `branch` transfer if `onBranch`, and the base mark on each `assert`, of
    its CFG procedure bodies. -/
private def translateInheritedCfg (onCall onBranch : Bool) (t : StrataDDM.Program) :
    Core.Program :=
  let base := insertedCheckKey { decls := [] }
  let suffixed (md : Imperative.MetaData Expression) := md.pushElem suffixedField (.switch true)
  let tagCmd : Command → Command
    | .call f tys args md => .call f tys args (if onCall then suffixed md else md)
    | .cmd (.assert l e md) => .cmd (.assert l e (md.pushElem base (.switch true)))
    | c => c
  let tagTransfer : Imperative.TransferCmd String Expression →
      Imperative.TransferCmd String Expression
    | .condGoto e lt lf md => .condGoto e lt lf (if onBranch then suffixed md else md)
    | t => t
  { decls := (translate t).decls.map fun
      | .proc proc md => match proc.body with
        | .cfg g o =>
          let blocks := g.blocks.map fun (l, b) =>
            (l, { b with cmds := b.cmds.map tagCmd, transfer := tagTransfer b.transfer })
          .proc { proc with body := .cfg { g with blocks } o } md
        | _ => .proc proc md
      | d => d }

/-- Whether, on `translateInheritedCfg onCall onBranch t`, the check `precondElim`
    inserts under `label` keeps `suffixedField`, and every input check keeps its
    label and metadata. -/
private def keepsInheritedCfg (onCall onBranch : Bool) (label : String)
    (t : StrataDDM.Program) : Bool :=
  let input := translateInheritedCfg onCall onBranch t
  match Core.Transform.run input PrecondElim.precondElim coreFactoryState with
  | .error _ => false
  | .ok (_, out) =>
    (checks out).any (fun (ls, md) => ls == [label] && (md.findElem suffixedField).isSome) &&
      (checks input).all (checks out).contains

#guard keepsInheritedCfg true false "call_Q_arg_calls_Int.SafeDiv_0" inheritedFieldCfgPgm
#guard keepsInheritedCfg false true "branch_cond_calls_Int.SafeDiv_0" inheritedFieldCfgPgm

/-! With `contractWF := .procedure`, a contract is checked by a well-formedness
procedure whose checks copy their clause's metadata, and which the pass renames
like any other procedure. When both clauses carry the base name, the pass picks
another mark, so those checks keep their labels and the field. -/

def inheritedFieldContractPgm :=
#strata
program Core;

procedure P(a : int, b : int)
spec {
  requires [pa]: int.safeDiv(1, a) == 1;
  ensures [eb]: int.safeDiv(2, b) == 2;
}
{
  var z : int := int.safeDiv(3, a);
};

#end

/-- `t` translated, with the base mark on each `requires` and `ensures` clause of
    its procedures. -/
private def translateMarkedContract (t : StrataDDM.Program) : Core.Program :=
  let base := insertedCheckKey { decls := [] }
  let mark (c : Procedure.Check) := { c with md := c.md.pushElem base (.switch true) }
  { decls := (translate t).decls.map fun
      | .proc proc md => .proc { proc with spec := { proc.spec with
          preconditions := proc.spec.preconditions.map fun (l, c) => (l, mark c),
          postconditions := proc.spec.postconditions.map fun (l, c) => (l, mark c) } } md
      | d => d }

#guard
  let base := insertedCheckKey { decls := [] }
  match Core.Transform.run (translateMarkedContract inheritedFieldContractPgm)
      (PrecondElim.precondElim · .procedure) coreFactoryState with
  | .error _ => false
  | .ok (_, out) =>
    ["P_pre_pa_calls_Int.SafeDiv_0", "P_post_eb_calls_Int.SafeDiv_0"].all fun l =>
      (checks out).any fun (ls, md) => ls == [l] && (md.findElem base).isSome

/-! So running the pass on its own output renames none of the checks the first
run inserted: the first run's check keeps `init_calls_Int.SafeDiv_0`, and the
check the second run inserts again for the same call takes the suffix. -/

def secondRunPgm :=
#strata
program Core;

procedure P(a : int) {
  var z : int := int.safeDiv(1, a);
};

#end

private def precondElimTwice (t : StrataDDM.Program) : Core.Program :=
  match Core.Transform.run (translate t) PrecondElim.precondElim coreFactoryState with
  | .error e => panic! s!"PrecondElim failed: {e}"
  | .ok (_, once) =>
    match Core.Transform.run once PrecondElim.precondElim coreFactoryState with
    | .error e => panic! s!"PrecondElim failed: {e}"
    | .ok (_, twice) => twice.stripMetaData

/--
info: program Core;

procedure P (a : int)
{
  assert [init_calls_Int.SafeDiv_0]: !(a == 0);
  assert [init_calls_Int.SafeDiv_0_1]: !(a == 0);
  var z : int := int.safeDiv(1, a);
};
-/
#guard_msgs in
#eval (Std.format (precondElimTwice secondRunPgm))

/-! And for the `assert` and `cover` commands of a CFG body: the lemma for `f`'s
body would be named `f_body_calls_Int.SafeDiv_0` and the one for `g`'s body
`g_body_calls_Int.SafeDiv_0`, the labels of a block's cover and assert. -/

def cfgLabelClashPgm :=
#strata
program Core;

function f(x : int) : int
  requires x != 0;
{ int.safeDiv(10, x) }

function g(x : int) : int
  requires x != 0;
{ int.safeDiv(20, x) }

procedure P(y : int)
cfg entry {
  entry: { cover [f_body_calls_Int.SafeDiv_0]: y == 2;
    assert [g_body_calls_Int.SafeDiv_0]: y == y; return; }
};

#end

/--
info: [Strata.Core] Type checking succeeded.

program Core;

lemma [f_body_calls_Int.SafeDiv_0_1] (x : int): !(x == 0) ==> !(x == 0);
function f (x : int) : int {
  int.safeDiv(10, x)
}
lemma [g_body_calls_Int.SafeDiv_0_1] (x : int): !(x == 0) ==> !(x == 0);
function g (x : int) : int {
  int.safeDiv(20, x)
}
procedure P (y : int)
cfg entry {
  entry: {
    cover [f_body_calls_Int.SafeDiv_0]: y == 2;
    assert [g_body_calls_Int.SafeDiv_0]: y == y;
    return;
  }
};
-/
#guard_msgs (whitespace := lax) in
#eval IO.println ((Std.format (transformProgram cfgLabelClashPgm)).pretty 96)

/-! Verifying the nested case reports the lemma, which holds, and the assert,
which fails, each under its own name and with its own verdict. -/

/--
info:
Obligation: f_body_calls_Int.SafeDiv_0_1
Property: division by zero check
Result: ✅ pass

Obligation: f_body_calls_Int.SafeDiv_0
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify nestedAssertLabelClashPgm (options := .quiet)


/-! ### `precondElim` establishes `precondObligationsEmitted`

The fact has no executable check, so the pipeline's claim checks cannot see it. Here
`Program.builtinPrecondsAsserted`, the property it states, is false before `precondElim`
and true after, on a structured body (commands, an `ite` guard, a loop guard and
invariant, a nested block) and on a CFG body (commands and a branch condition). -/

def builtinPrecondsPgm :=
#strata
program Core;
const g : Sequence int;
procedure S(out r : int)
{
  r := Sequence.select(g, 0);
  assert [a]: Sequence.length(Sequence.take(g, 1)) == 1;
  if (Sequence.select(g, 1) == 0) { r := int.safeDiv(r, 2); } else { }
  while (int.lt(r, Sequence.select(g, 2)))
    invariant (Sequence.select(g, 3) == 3)
  { r := int.add(r, 1); }
  B: { r := Sequence.select(Sequence.drop(g, 1), 0); }
};
procedure C(out r : int)
cfg entry {
  entry: {
    r := Sequence.select(g, 0);
    branch (Sequence.select(g, 1) == 0) goto done else goto done;
  }
  done: { return; }
};
#end

/-- info: before: false, after: true -/
#guard_msgs in
#eval
  let p := translate builtinPrecondsPgm
  match Core.Transform.run p PrecondElim.precondElim coreFactoryState with
  | .error e => IO.println s!"precondElim failed: {e}"
  | .ok (_, q) =>
    IO.println s!"before: {p.builtinPrecondsAsserted}, after: {q.builtinPrecondsAsserted}"

/-! The fact compares obligations up to a one-to-one renaming of the type variables
`precondElim` generated (`Expression.canonPrecondTyVars`). `P<$__precond_0>` calls
`Sequence.select` with no type annotations, so the call does not determine the element type; the
phase names it apart from the program's names, `$__precond_0_1`, and the fact, which recomputes
it apart from `P`'s type parameters, accepts it. -/

/-- `procedure P<$__precond_0>(s : Sequence $__precond_0, out r : $__precond_0)` with body
    `r := Sequence.select(s, 0)`, the call and `s` unannotated. -/
private def unannotatedSelectPgm : Core.Program :=
  let tv := "$__precond_0"
  { decls := [
    .proc { header := { name := ⟨"P", ()⟩
                        typeArgs := [tv]
                        inputs := [(⟨"s", ()⟩, Core.seqTy (.ftvar tv))]
                        outputs := [(⟨"r", ()⟩, .ftvar tv)] }
            spec := { preconditions := [], postconditions := [] }
            body := .structured
              [Core.Statement.set ⟨"r", ()⟩
                (Lambda.LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨"Sequence.select", ()⟩ none)
                  [.fvar Core.coreLoc ⟨"s", ()⟩ none, .intConst Core.coreLoc 0]) .empty] false }
      .empty] }

/-- info: names $__precond_0_1: true, asserted: true -/
#guard_msgs in
#eval show IO Unit from do
  match ← (Core.runTransforms unannotatedSelectPgm [Core.precondElimPipelinePhase]
      (initState := coreFactoryState)).toBaseIO with
  | .error e => IO.println e.message
  | .ok (q, _) =>
    IO.println s!"names $__precond_0_1: {q.internalNames.contains "$__precond_0_1"}, \
      asserted: {q.builtinPrecondsAsserted}"

/-! A type parameter of the procedure keeps its name: the obligation asserted for a call over
`Sequence a` does not stand for one over `Sequence b`, also when `a` and `b` are named with the
prefix of the type variables `precondElim` generates. -/

/-- `Sequence.select(g, 5)` with `g : Sequence tv`, the call annotated. -/
private def selOn (tv : String) : Core.Expression.Expr :=
  Lambda.LExpr.mkApp Core.coreLoc
    (.op Core.coreLoc ⟨"Sequence.select", ()⟩
      (some (Lambda.LMonoTy.mkArrow' (.ftvar tv) [Core.seqTy (.ftvar tv), .int])))
    [.fvar Core.coreLoc ⟨"g", ()⟩ (some (Core.seqTy (.ftvar tv))), .intConst Core.coreLoc 5]

/-- The asserts of the obligations of `selOn a`, then `r := selOn b`, in a procedure with the
    type parameters `a` and `b`: does the fact hold? -/
private def assertedFor (a b : String) : Bool :=
  let asserts := (Core.Expression.builtinPrecondObligations [a, b] (selOn a)).map fun o =>
    Core.Statement.assert "pre" o .empty
  Core.Statements.builtinPrecondsAsserted [a, b] {}
    (asserts ++ [Core.Statement.set ⟨"r", ()⟩ (selOn b) .empty])

/-- info: same: true, different: false, different with the prefix: false -/
#guard_msgs in
#eval IO.println s!"same: {assertedFor "$__precond_a" "$__precond_a"}, \
  different: {assertedFor "a" "b"}, \
  different with the prefix: {assertedFor "$__precond_a" "$__precond_b"}"

/-! Dropping any inserted assertion breaks it again: here the first check of each body. -/

/-- info: [false, false] -/
#guard_msgs in
#eval
  let p := translate builtinPrecondsPgm
  match Core.Transform.run p PrecondElim.precondElim coreFactoryState with
  | .error _ => IO.println "precondElim failed"
  | .ok (_, q) =>
    let dropFirst (pr : Core.Procedure) (md : Imperative.MetaData Core.Expression) :
        Core.Program :=
      let body : Core.Procedure.Body := match pr.body with
        | .structured (_ :: ss) o => .structured ss o
        | .cfg g o => .cfg { g with blocks := g.blocks.map fun
            ((l, b) : String × Imperative.BasicBlock String Core.Command Core.Expression) =>
              (l, { b with cmds := b.cmds.drop 1 }) } o
        | b => b
      { decls := [Core.Decl.proc { pr with body := body } md] }
    IO.println (q.decls.filterMap fun (d : Core.Decl) => match d with
      | Core.Decl.proc pr md => some (dropFirst pr md).builtinPrecondsAsserted
      | _ => none)

/-! ### Contract well-formedness as a procedure (`ContractWFMode.procedure`)

With `contractWF := .procedure`, a procedure's contract is checked by one
procedure `P$$wf` instead of one lemma per check. Its body assumes the clauses in
order and asserts each check before the clause it belongs to, under the name and
with the metadata of the lemma it replaces. Its inputs are the lemmas' binders,
with a fresh input for `old xs`. The final `assume` is dropped. `P` lists
`P$$wf` where it would list its lemmas. -/

def popPgm :=
#strata
program Core;

datatype List { Nil(), Cons(head : int, tail : List) };

procedure pop(inout xs : List, out h : int)
spec {
  requires [long]: List..isCons(xs) && List..isCons(List..tail(xs));
  free ensures [popped]: xs == List..tail(old xs);
  free ensures [h_is_head]: h == List..head(old xs);
  free ensures [next_pos]: int.gt(List..head(xs), 0);
}
{
};

procedure main(inout ys : List, out r : int)
spec {
  requires [ys_long]: List..isCons(ys) && List..isCons(List..tail(ys));
}
{
  call pop(inout ys, out r);
};

#end

/-- The same contract, whose precondition no longer establishes that the popped
    list is non-empty: the check of `next_pos` fails. -/
def popFailPgm :=
#strata
program Core;

datatype List { Nil(), Cons(head : int, tail : List) };

procedure pop(inout xs : List, out h : int)
spec {
  requires [long]: List..isCons(xs);
  free ensures [popped]: xs == List..tail(old xs);
  free ensures [h_is_head]: h == List..head(old xs);
  free ensures [next_pos]: int.gt(List..head(xs), 0);
}
{
};

#end

/-- Run `precondElim` with the contract well-formedness mode `mode`, then type
    check the output, which must succeed. -/
def transformProgramWF (mode : ContractWFMode) (t : StrataDDM.Program) : Core.Program :=
  let program := translate t
  match Core.Transform.run program (PrecondElim.precondElim · mode) coreFactoryState with
  | .error e => panic! s!"PrecondElim failed: {e}"
  | .ok (_, program) =>
    match Core.typeCheck Core.VerifyOptions.default program with
    | .error e => panic! s!"Type check failed: {Std.format e}"
    | .ok program => program.stripMetaData

/-- The names of the procedures each procedure of `p` lists among its lemmas. -/
def listedLemmas (p : Core.Program) : List (String × List String) :=
  p.decls.filterMap fun | .proc q _ => some (q.header.name.name, q.header.lemmas) | _ => none

/--
info: [Strata.Core] Type checking succeeded.

program Core;

datatype List {
  Nil(),
  Cons(head : int, tail : List)
};
procedure pop$$wf (xs : List, h : int, xs_old : List)
{
  assert [pop_pre_long_calls_List..tail_0]: List..isCons(xs_old) ==> List..isCons(xs_old);
  assume [long]: List..isCons(xs_old) && List..isCons(List..tail(xs_old));
  assert [pop_post_popped_calls_List..tail_0]: List..isCons(xs_old);
  assume [popped]: xs == List..tail(xs_old);
  assert [pop_post_h_is_head_calls_List..head_0]: List..isCons(xs_old);
  assume [h_is_head]: h == List..head(xs_old);
  assert [pop_post_next_pos_calls_List..head_0]: List..isCons(xs);
};
procedure pop (inout xs : List, out h : int)
spec {
  requires [long]: List..isCons(xs) && List..isCons(List..tail(xs));
  free ensures [popped]: xs == List..tail(old xs);
  free ensures [h_is_head]: h == List..head(old xs);
  free ensures [next_pos]: int.gt(List..head(xs), 0);
  } {
  
};
procedure main$$wf (ys : List, r : int, ys_old : List)
{
  assert [main_pre_ys_long_calls_List..tail_0]: List..isCons(ys_old) ==> List..isCons(ys_old);
};
procedure main (inout ys : List, out r : int)
spec {
  requires [ys_long]: List..isCons(ys) && List..isCons(List..tail(ys));
  } {
  call pop(inout ys, out r);
};
-/
#guard_msgs in
#eval IO.println ((Std.format (transformProgramWF .procedure popPgm)).pretty 100)

/--
info: [Strata.Core] Type checking succeeded.

---
info: [("pop$$wf", []), ("pop", ["pop$$wf"]), ("main$$wf", []), ("main", ["main$$wf"])]
-/
#guard_msgs in
#eval listedLemmas (transformProgramWF .procedure popPgm)

/-! Every expression of the output is annotated, as `precondElim` claims
(`typeAnnotated`). -/
#guard
  let program := translate popPgm
  match Core.typeCheck Core.VerifyOptions.default program with
  | .error _ => false
  | .ok program =>
    match Core.Transform.run program (PrecondElim.precondElim · .procedure) coreFactoryState with
    | .error _ => false
    | .ok (_, program) => Program.allExprs Lambda.LExpr.fullyAnnotated program

/-! Verification reports the same checks, under the same names and with the same
verdicts, in both modes, with the legacy evaluator and with symbolic execution. -/

private def symExecQuiet : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with vcgen := .symexec .always }

/--
info:
Obligation: pop_pre_long_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: pop_post_popped_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: pop_post_h_is_head_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: pop_post_next_pos_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: main_pre_ys_long_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: assert_$__callElimAssert_long_4_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_long_4
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_popped_5_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_h_is_head_6_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_next_pos_7_calls_List..head_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify popPgm (options := .quiet)

/--
info:
Obligation: pop_pre_long_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: pop_post_popped_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: pop_post_h_is_head_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: pop_post_next_pos_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: main_pre_ys_long_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: assert_$__callElimAssert_long_4_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_long_4
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_popped_5_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_h_is_head_6_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_next_pos_7_calls_List..head_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify popPgm (options := { Core.VerifyOptions.quiet with contractWF := .procedure })

/--
info:
Obligation: pop_pre_long_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: pop_post_popped_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: pop_post_h_is_head_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: pop_post_next_pos_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: main_pre_ys_long_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: assert_$__callElimAssert_long_4_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_long_4
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_popped_5_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_h_is_head_6_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_next_pos_7_calls_List..head_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify popPgm (options := { symExecQuiet with contractWF := .procedure })

/--
info:
Obligation: pop_post_popped_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: pop_post_h_is_head_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: pop_post_next_pos_calls_List..head_0
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify popFailPgm (options := symExecQuiet)

/--
info:
Obligation: pop_post_popped_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: pop_post_h_is_head_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: pop_post_next_pos_calls_List..head_0
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify popFailPgm (options := { symExecQuiet with contractWF := .procedure })

/-! Selective verification keeps `pop$$wf` when it verifies `pop`, and drops it
with `pop` otherwise. -/

/--
info:
Obligation: pop_pre_long_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: pop_post_popped_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: pop_post_h_is_head_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: pop_post_next_pos_calls_List..head_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify popPgm
  (options := { symExecQuiet with contractWF := .procedure, proceduresToVerify := some ["pop"] })

/--
info:
Obligation: main_pre_ys_long_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: assert_$__callElimAssert_long_4_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_long_4
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_popped_5_calls_List..tail_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_h_is_head_6_calls_List..head_0
Property: assert
Result: ✅ pass

Obligation: assume_$__callElimAssume_next_pos_7_calls_List..head_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify popPgm
  (options := { symExecQuiet with contractWF := .procedure, proceduresToVerify := some ["main"] })

/-! A contract that calls no partial function gets no procedure. -/

def totalContractPgm :=
#strata
program Core;

procedure t(x : int, out y : int)
spec {
  requires [pos]: int.gt(x, 0);
  free ensures [same]: y == x;
}
{
};

#end

/--
info: [Strata.Core] Type checking succeeded.

program Core;

procedure t (x : int, out y : int)
spec {
  requires [pos]: int.gt(x, 0);
  free ensures [same]: y == x;
  } {
  
};
-/
#guard_msgs in
#eval IO.println ((Std.format (transformProgramWF .procedure totalContractPgm)).pretty 100)

/-! A polymorphic contract: `q$$wf` keeps `q`'s type parameter, and the output
type checks after `genOpaqueTypeParams` replaces it by an opaque type. -/

def polyContractPgm :=
#strata
program Core;

procedure q<a>(s : Sequence a, i : int, out r : a)
spec {
  requires [inb]: int.le(0, i) && int.lt(i, Sequence.length(s));
  free ensures [sel]: r == Sequence.select(s, i);
}
{
};

#end

/--
info: [Strata.Core] Type checking succeeded.

program Core;

procedure q$$wf<a> (s : Sequence a, i : int, r : a)
{
  assume [inb]: int.le(0, i) && int.lt(i, Sequence.length(s));
  assert [q_post_sel_calls_Sequence.select_0]: int.le(0, i) && int.lt(i, Sequence.length(s));
};
procedure q<a> (s : Sequence a, i : int, out r : a)
spec {
  requires [inb]: int.le(0, i) && int.lt(i, Sequence.length(s));
  free ensures [sel]: r == Sequence.select(s, i);
  } {
  
};
-/
#guard_msgs in
#eval IO.println ((Std.format (transformProgramWF .procedure polyContractPgm)).pretty 100)

/--
info: [Strata.Core] Type checking succeeded.

program Core;

type $__opaque_q$$wf_a_0;
procedure q$$wf (s : Sequence $__opaque_q$$wf_a_0, i : int, r : $__opaque_q$$wf_a_0)
{
  assume [inb]: int.le(0, i) && int.lt(i, Sequence.length(s));
  assert [q_post_sel_calls_Sequence.select_0]: int.le(0, i) && int.lt(i, Sequence.length(s));
};
type $__opaque_q_a_1;
procedure q (s : Sequence $__opaque_q_a_1, i : int, out r : $__opaque_q_a_1)
spec {
  requires [inb]: int.le(0, i) && int.lt(i, Sequence.length(s));
  free ensures [sel]: r == Sequence.select(s, i);
  } {
  
};
-/
#guard_msgs in
#eval
  let program := translate polyContractPgm
  let passes := fun p => do
    let (_, p) ← PrecondElim.precondElim p .procedure
    Core.genOpaqueTypeParams p
  match Core.Transform.run program passes coreFactoryState with
  | .error e => IO.println f!"transform failed: {e}"
  | .ok (_, p) =>
    match Core.typeCheck Core.VerifyOptions.default p with
    | .error e => IO.println f!"type error: {Std.format e}"
    | .ok p => IO.println ((Std.format p.stripMetaData).pretty 100)

/-! Running the pass again on its output leaves `pop$$wf`, which `pop` lists and
whose declaration carries the mark of a generated WF procedure, as it is, as it leaves
the lemmas a declaration lists. -/
#guard
  let once := match Core.Transform.run (translate popPgm) (PrecondElim.precondElim · .procedure)
      coreFactoryState with
    | .error _ => none
    | .ok (_, p) => (Core.typeCheck Core.VerifyOptions.default p).toOption
  match once with
  | none => false
  | some program =>
    match Core.Transform.run program (PrecondElim.precondElim · .procedure) coreFactoryState with
    | .error _ => false
    | .ok (_, program') =>
      (program'.decls.find? fun d => d.name.name == "pop$$wf") ==
        (program.decls.find? fun d => d.name.name == "pop$$wf")

/-! A check of `pop$$wf` is named apart from the program's labels, as its lemma
would be: `main` already has a check named like the first check of `pop`'s
postconditions, so that check gets a `_1` suffix. -/

def wfLabelClashPgm :=
#strata
program Core;

datatype List { Nil(), Cons(head : int, tail : List) };

procedure pop(inout xs : List, out h : int)
spec {
  requires [long]: List..isCons(xs);
  free ensures [popped]: xs == List..tail(old xs);
}
{
};

procedure main(x : int)
{
  assert [pop_post_popped_calls_List..tail_0]: x == x;
};

#end

/--
info: [Strata.Core] Type checking succeeded.

program Core;

datatype List {
  Nil(),
  Cons(head : int, tail : List)
};
procedure pop$$wf (xs : List, h : int, xs_old : List)
{
  assume [long]: List..isCons(xs_old);
  assert [pop_post_popped_calls_List..tail_0_1]: List..isCons(xs_old);
};
procedure pop (inout xs : List, out h : int)
spec {
  requires [long]: List..isCons(xs);
  free ensures [popped]: xs == List..tail(old xs);
  } {
  
};
procedure main (x : int)
{
  assert [pop_post_popped_calls_List..tail_0]: x == x;
};
-/
#guard_msgs in
#eval IO.println ((Std.format (transformProgramWF .procedure wfLabelClashPgm)).pretty 100)

/-! `contractWF := .procedure` applies to deductive checking below the full check
level, and other check modes and the full level use the lemmas. They differ on a
contract whose clauses contradict each other: `c$$wf` assumes `a` and `b`, so its
check of `q` is unreachable, which the bug-finding modes report as a failure and the
full level as unreachable, while the lemma `a ==> b ==> !(x == 0)` is valid. -/

def contraPgm :=
#strata
program Core;

procedure c(x : int, out y : int)
spec {
  requires [a]: x == 0;
  requires [b]: !(x == 0);
  free ensures [q]: y == int.safeDiv(5, x);
}
{
};

#end

#guard ({ Core.VerifyOptions.default with contractWF := .procedure }).effectiveContractWF
  == .procedure
#guard ({ Core.VerifyOptions.default with contractWF := .procedure, checkLevel := .minimalVerbose }).effectiveContractWF == .procedure
#guard ({ Core.VerifyOptions.default with contractWF := .procedure, checkLevel := .full }).effectiveContractWF == .lemmas
#guard ({ Core.VerifyOptions.default with contractWF := .procedure, checkMode := .bugFinding }).effectiveContractWF == .lemmas
#guard ({ Core.VerifyOptions.default with contractWF := .procedure, checkMode := .bugFindingAssumingCompleteSpec }).effectiveContractWF == .lemmas
#guard ({ Core.VerifyOptions.default with contractWF := .procedure, checkMode := .deductiveAssumingSatisfiablePaths }).effectiveContractWF == .lemmas
#guard Core.VerifyOptions.default.effectiveContractWF == .lemmas

/--
info:
Obligation: c_post_q_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify contraPgm
  (options := { symExecQuiet with contractWF := .procedure })

/--
info:
Obligation: c_post_q_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❓ satisfiable
-/
#guard_msgs in
#eval Strata.Core.verify contraPgm
  (options := { symExecQuiet with contractWF := .procedure, checkMode := .bugFinding })

/--
info:
Obligation: c_post_q_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❓ satisfiable
-/
#guard_msgs in
#eval Strata.Core.verify contraPgm
  (options := { symExecQuiet with contractWF := .lemmas, checkMode := .bugFinding })

/--
info:
Obligation: c_post_q_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❓ satisfiable
-/
#guard_msgs in
#eval Strata.Core.verify contraPgm
  (options := { symExecQuiet with contractWF := .procedure,
                                  checkMode := .bugFindingAssumingCompleteSpec })

/--
info:
Obligation: c_post_q_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ always true and is reachable from declaration entry
-/
#guard_msgs in
#eval Strata.Core.verify contraPgm
  (options := { symExecQuiet with contractWF := .procedure, checkLevel := .full })

/--
info:
Obligation: c_post_q_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ always true and is reachable from declaration entry
-/
#guard_msgs in
#eval Strata.Core.verify contraPgm
  (options := { symExecQuiet with contractWF := .lemmas, checkLevel := .full })

/-! An assertion is not assumed after it in any VC generator, so a check of
`t$$wf` is proved under the clauses before it and not under the checks before
it, as its lemma is. `t_pre_a`'s check of `x != 0` fails, and `t_post_b`'s check
of `x != 0` holds only if that failed check were assumed, since `a` does not
imply it. Both fail, in each generator, batch and incremental, as in lemma mode. -/

def twicePgm :=
#strata
program Core;

procedure t(x : int, out y : int)
spec {
  requires [a]: int.gt(int.safeDiv(1, x), 0);
  free ensures [b]: y == int.safeDiv(2, x);
}
{
};

#end

/--
info:
Obligation: t_pre_a_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail

Obligation: t_post_b_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify twicePgm (options := { symExecQuiet with contractWF := .lemmas })

/--
info:
Obligation: t_pre_a_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail

Obligation: t_post_b_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify twicePgm
  (options := { Core.VerifyOptions.quiet with contractWF := .procedure })

/--
info:
Obligation: t_pre_a_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail

Obligation: t_post_b_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify twicePgm (options := { symExecQuiet with contractWF := .procedure })

/--
info:
Obligation: t_pre_a_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail

Obligation: t_post_b_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify twicePgm
  (options := { symExecQuiet with contractWF := .procedure, vcgen := .symexec .never })

/--
info:
Obligation: t_pre_a_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail

Obligation: t_post_b_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify twicePgm
  (options := { Core.VerifyOptions.quiet with contractWF := .procedure, vcgen := .wp })

/--
info:
Obligation: t_pre_a_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail

Obligation: t_post_b_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify twicePgm
  (options := { Core.VerifyOptions.quiet with contractWF := .procedure, vcgen := .usp })

/--
info:
Obligation: t_pre_a_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail

Obligation: t_post_b_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify twicePgm
  (options := { Core.VerifyOptions.quiet with contractWF := .procedure, vcgen := .uwp })

/--
info:
Obligation: t_pre_a_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail

Obligation: t_post_b_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify twicePgm
  (options := { symExecQuiet with contractWF := .procedure, incremental := true })

/--
info:
Obligation: t_pre_a_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail

Obligation: t_post_b_calls_Int.SafeDiv_0
Property: division by zero check
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify twicePgm
  (options := { Core.VerifyOptions.quiet with contractWF := .procedure, vcgen := .wp, incremental := true })

/-! Only the WF procedures an earlier run generated are left as they are: a
procedure without a contract that a procedure `P` lists under the name
`mkContractWFProc` gives `P`'s. -/

#guard Procedure.isWFProcName "P" "P$$wf"
#guard Procedure.isWFProcName "P" "P$$wf_2"
#guard !Procedure.isWFProcName "P" "P$$wf_"
#guard !Procedure.isWFProcName "P" "P$$wfx"
#guard !Procedure.isWFProcName "P" "Q$$wf"
#guard !Procedure.isWFProcName "P" "helper"

/-! A user procedure that another declaration lists among its lemmas keeps its
checks: `helper`'s body gets the call-site check of its division, and its
contract gets `helper$$wf`. -/

def listedHelperPgm :=
#strata
program Core;

procedure helper(y : int)
spec {
  requires [r]: int.gt(int.safeDiv(1, y), 0);
}
{
  assert [h]: int.gt(int.safeDiv(2, y), 0);
};

procedure main(z : int)
{
};

#end

/-- `listedHelperPgm` with `main` listing `helper` among its lemmas, as an API
    caller or another front end could. -/
def listedHelperProgram : Core.Program :=
  { decls := (translate listedHelperPgm).decls.map fun
      | .proc q md =>
        if q.header.name.name == "main" then
          .proc { q with header := { q.header with lemmas := ["helper"] } } md
        else .proc q md
      | d => d }

/--
info: program Core;

procedure helper$$wf (y : int)
{
  assert [helper_pre_r_calls_Int.SafeDiv_0]: !(y == 0);
};
procedure helper (y : int)
spec {
  requires [r]: int.gt(int.safeDiv(1, y), 0);
  } {
  assert [assert_h_calls_Int.SafeDiv_0]: !(y == 0);
  assert [h]: int.gt(int.safeDiv(2, y), 0);
};
procedure main (z : int)
{
  
};
-/
#guard_msgs in
#eval
  match Core.Transform.run listedHelperProgram (PrecondElim.precondElim · .procedure)
      coreFactoryState with
  | .error e => IO.println f!"transform failed: {e}"
  | .ok (_, p) => IO.println ((Std.format p.stripMetaData).pretty 100)

/-! Selective verification keeps a kept procedure's generated WF procedure, but no
other procedure it lists: `main` lists `helper`, which calls `leaf`, and
`--procedures main` drops both, as it would without the listing. Keeping `helper`
without `leaf` would break call elimination. -/

def listedCallerPgm :=
#strata
program Core;

procedure leaf(y : int)
spec {
  requires [pos]: int.gt(y, 0);
}
{
};

procedure helper(y : int)
{
  call leaf(y);
};

procedure main(z : int)
{
  assert [m]: z == z;
};

#end

/-- `listedCallerPgm` with `main` listing `helper` among its lemmas. -/
def listedCallerProgram : Core.Program :=
  { decls := (translate listedCallerPgm).decls.map fun
      | .proc q md =>
        if q.header.name.name == "main" then
          .proc { q with header := { q.header with lemmas := ["helper"] } } md
        else .proc q md
      | d => d }

#guard
  match Core.Transform.run listedCallerProgram (Core.FilterProcedures.run · ["main"])
      coreFactoryState with
  | .error _ => false
  | .ok (_, p) => (p.decls.flatMap fun d => d.names.map (·.name)) == ["main"]

/--
info:
Obligation: m
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify listedCallerPgm
  (options := { Core.VerifyOptions.quiet with proceduresToVerify := some ["main"] })

/--
info:
Obligation: m
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval EIO.toIO IO.userError <| Strata.Core.verifyProgram listedCallerProgram
  (options := { Core.VerifyOptions.quiet with proceduresToVerify := some ["main"] })

/--
info:
Obligation: m
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval EIO.toIO IO.userError <| Strata.Core.verifyProgram listedCallerProgram
  (options := { symExecQuiet with contractWF := .procedure, proceduresToVerify := some ["main"] })

/-! A generated WF procedure is recognized by the mark on its declaration
(`Procedure.wfProcField`), not by its name. A user procedure named `main$$wf`, which
`main` lists, gets its call-site checks, and `--procedures main` drops it with its
callee `leaf`, as it would any other listed procedure. -/

def lookalikePgm :=
#strata
program Core;

procedure leaf(y : int)
spec {
  requires [pos]: int.gt(y, 0);
}
{
};

procedure helper(y : int)
{
  call leaf(y);
  assert [h]: int.safeDiv(2, y) == int.safeDiv(2, y);
};

procedure main(z : int)
{
  assert [m]: z == z;
};

#end

/-- `lookalikePgm` with `helper` renamed `main$$wf` and listed by `main`. -/
def lookalikeProgram : Core.Program :=
  { decls := (translate lookalikePgm).decls.map fun
      | .proc q md =>
        if q.header.name.name == "helper" then
          .proc { q with header := { q.header with
            name := { q.header.name with name := "main$$wf" } } } md
        else if q.header.name.name == "main" then
          .proc { q with header := { q.header with lemmas := ["main$$wf"] } } md
        else .proc q md
      | d => d }

#guard Procedure.isWFProcName "main" "main$$wf"

#guard
  match Core.Transform.run lookalikeProgram (PrecondElim.precondElim · .procedure)
      coreFactoryState with
  | .error _ => false
  | .ok (_, p) =>
    let s := toString (Std.format p.stripMetaData)
    (s.splitOn "assert_h_calls_Int.SafeDiv_0").length > 1 &&
      !(p.decls.any fun d => Procedure.isMarkedWFProc d.metadata)

#guard
  match Core.Transform.run lookalikeProgram (Core.FilterProcedures.run · ["main"])
      coreFactoryState with
  | .error _ => false
  | .ok (_, p) => (p.decls.flatMap fun d => d.names.map (·.name)) == ["main"]

/--
info:
Obligation: $__callElimAssert_pos_1
Property: assert
Result: ❌ fail

Obligation: assert_h_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass

Obligation: assert_h_calls_Int.SafeDiv_1
Property: division by zero check
Result: ✅ pass

Obligation: h
Property: assert
Result: ✅ pass

Obligation: m
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval EIO.toIO IO.userError <| Strata.Core.verifyProgram lookalikeProgram
  (options := { symExecQuiet with contractWF := .procedure })

/--
info:
Obligation: m
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval EIO.toIO IO.userError <| Strata.Core.verifyProgram lookalikeProgram
  (options := { symExecQuiet with contractWF := .procedure, proceduresToVerify := some ["main"] })

/-! The generated `pop$$wf` carries the mark, so `--procedures pop` keeps it (above)
and a second run of the pass leaves it as it is (above). -/

#guard
  match Core.Transform.run (translate popPgm) (PrecondElim.precondElim · .procedure)
      coreFactoryState with
  | .error _ => false
  | .ok (_, p) => p.decls.any fun d =>
    d.names.any (·.name == "pop$$wf") && Procedure.isMarkedWFProc d.metadata

/-! A contract with a clause that asks for a full check keeps its lemmas in procedure
mode. In `c$$wf` the request would also check the reachability of each check, and
report the check of `q` in the contradictory contract `c` unreachable, where its lemma
passes. -/

/-- `contraPgm` with a full check requested on its postcondition `q`. -/
def contraFullCheckProgram : Core.Program :=
  { decls := (translate contraPgm).decls.map fun
      | .proc q md =>
        let post := q.spec.postconditions.map fun (l, c) =>
          (l, { c with md := c.md.pushElem Imperative.MetaData.fullCheck (.switch true) })
        .proc { q with spec := { q.spec with postconditions := post } } md
      | d => d }

#guard
  match Core.Transform.run contraFullCheckProgram (PrecondElim.precondElim · .procedure)
      coreFactoryState with
  | .error _ => false
  | .ok (_, p) =>
    let names := p.decls.flatMap fun d => d.names.map (·.name)
    !names.contains "c$$wf" && names.contains "c_post_q_calls_Int.SafeDiv_0"

/--
info:
Obligation: c_post_q_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass
-/
#guard_msgs in
#eval EIO.toIO IO.userError <| Strata.Core.verifyProgram contraFullCheckProgram
  (options := symExecQuiet)

/--
info:
Obligation: c_post_q_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass
-/
#guard_msgs in
#eval EIO.toIO IO.userError <| Strata.Core.verifyProgram contraFullCheckProgram
  (options := { symExecQuiet with contractWF := .procedure })

/-! `Core.passPrecondElim` checks contracts as its options say. -/

#guard
  let program := translate popPgm
  let names (opts : Core.VerifyOptions) : List String :=
    match Core.Transform.run program (Core.passPrecondElim opts).transform coreFactoryState with
    | .error _ => []
    | .ok (_, p) => p.decls.flatMap fun d => d.names.map (·.name)
  (names { Core.VerifyOptions.default with contractWF := .procedure }).contains "pop$$wf" &&
    !(names Core.VerifyOptions.default).contains "pop$$wf" &&
    !(names { Core.VerifyOptions.default with contractWF := .procedure,
                                              checkMode := .bugFinding }).contains "pop$$wf"

/-! The lemma that a lazy guard denotes its precondition depends only on the standard
axioms. -/

/--
info: 'Core.PrecondElim.lazyGuard_denote' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Core.PrecondElim.lazyGuard_denote

/-! ### A datatype constructor named like the bodiless copy

`D`, declared after `g`, has a constructor named `g$unguarded`, the name `g`'s bodiless copy
would get. The copy is named apart from the functions the program's datatypes generate, so it
is `g$unguarded_1`. -/

def unguardedClashPgm :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function g (@[cases] l : L, n : int) : int
  requires [g_pre]: int.ge(n, 0);
{
  if L..isNil(l) then n else g(L..tl(l), n)
};

datatype D { g$unguarded() };

#end

/-- info: [Strata.Core] Type checking succeeded.

---
info: program Core;

datatype L {
  Nil(),
  Cons(hd : int, tl : L)
};
lemma [g_body_calls_L..tl_0] (l : L, n : int): int.ge(n, 0) ==> !(L..isNil(l)) ==> L..isCons(l);
lemma [g_body_calls_g_1] (l : L, n : int): int.ge(n, 0) ==> !(L..isNil(l)) ==> int.ge(n, 0);
function g$unguarded_1 (l : L, n : int) : int;
rec function g (@[cases] l : L, n : int) : int
{
  if int.ge(n, 0) then if L..isNil(l) then n else g(L..tl(l), n) else g$unguarded_1(l, n)
};
datatype D {
  g$unguarded()
};-/
#guard_msgs in
#eval (Std.format (transformProgram unguardedClashPgm))

end PrecondElimTests
end
