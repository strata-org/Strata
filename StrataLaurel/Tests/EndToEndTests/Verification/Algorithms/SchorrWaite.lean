/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataLaurel.Tests.EndToEndTests.Verification.Algorithms.BenchmarkOptions

open StrataTest.Util
open StrataTest.Util.Algorithms
open Strata

#eval testLaurelVerification (options := benchmarkOptions) <|
#strata
program Laurel;

procedure closedWorld(lf: Sequence<int>, rt: Sequence<int>): bool
{
  return seqLength(lf) == seqLength(rt)
  && (forall(i: int) => 0 <= i ==> i < seqLength(lf) ==>
        -1 <= seqSelect(lf, i) && seqSelect(lf, i) < seqLength(lf) && -1 <= seqSelect(rt, i) && seqSelect(rt, i) < seqLength(lf))
};

procedure markClosed(lf: Sequence<int>, rt: Sequence<int>, mk: Sequence<bool>): bool
{
  return forall(i: int) => 0 <= i ==> i < seqLength(mk) ==> i < seqLength(lf) ==> i < seqLength(rt) ==> seqSelect(mk, i) ==>
    (seqSelect(lf, i) == -1 || (0 <= seqSelect(lf, i) && seqSelect(lf, i) < seqLength(mk) && seqSelect(mk, seqSelect(lf, i))))
    && (seqSelect(rt, i) == -1 || (0 <= seqSelect(rt, i) && seqSelect(rt, i) < seqLength(mk) && seqSelect(mk, seqSelect(rt, i))))
};

procedure samePointers(a: Sequence<int>, b: Sequence<int>): bool
{
  return seqLength(a) == seqLength(b) && (forall(i: int) => 0 <= i ==> i < seqLength(a) ==> seqSelect(a, i) == seqSelect(b, i))
};

procedure noneMarked(mk: Sequence<bool>): bool
{
  return forall(i: int) => 0 <= i ==> i < seqLength(mk) ==> !seqSelect(mk, i)
};

procedure mark(lf0: Sequence<int>, rt0: Sequence<int>, mk0: Sequence<bool>, root: int)
  returns (lf: Sequence<int>, rt: Sequence<int>, mk: Sequence<bool>)
  requires closedWorld(lf0, rt0)
  requires seqLength(mk0) == seqLength(lf0)
  requires noneMarked(mk0)
  requires -1 <= root && root < seqLength(lf0)
  opaque
  ensures root == -1 || seqSelect(mk, root)
//        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: postcondition could not be proved
//                      ^^^^^^^^^^^^^^^^^^^ error: precondition could not be proved
// desired: verifies
  ensures markClosed(lf, rt, mk)
//        ^^^^^^^^^^^^^^^^^^^^^^ error: postcondition could not be proved
// desired: verifies
  ensures samePointers(lf, lf0)
//        ^^^^^^^^^^^^^^^^^^^^^ error: postcondition could not be proved
// desired: verifies
  ensures samePointers(rt, rt0)
//        ^^^^^^^^^^^^^^^^^^^^^ error: postcondition could not be proved
// desired: verifies
{
  var l: Sequence<int> := lf0;
  var r: Sequence<int> := rt0;
  var m: Sequence<bool> := mk0;
  var vr: Sequence<bool> := mk0;
  var t: int := root;
  var p: int := -1;
  while (p != -1 || (t != -1 && !seqSelect(m, t)))
    invariant closedWorld(l, r)
    invariant seqLength(m) == seqLength(l)
    invariant seqLength(vr) == seqLength(l)
    invariant -1 <= t && t < seqLength(l)
    invariant -1 <= p && p < seqLength(l)
  {
    if t == -1 || seqSelect(m, t) then {
      if seqSelect(vr, p) then {
        var q: int := t;
        t := p;
        p := seqSelect(r, p);
        r := seqUpdate(r, t, q)
      } else {
        var q: int := t;
        t := seqSelect(r, p);
        r := seqUpdate(r, p, seqSelect(l, p));
        l := seqUpdate(l, p, q);
        vr := seqUpdate(vr, p, true)
      }
    } else {
      var q: int := p;
      p := t;
      t := seqSelect(l, t);
      l := seqUpdate(l, p, q);
      m := seqUpdate(m, p, true);
      vr := seqUpdate(vr, p, false)
    }
  };
  lf := l;
  rt := r;
  mk := m
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract, Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract, Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract, Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract, Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract, Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract]
#end

#eval testLaurelVerification (options := benchmarkOptions) <|
#strata
program Laurel;
// desired: refuted

procedure closedWorld(lf: Sequence<int>, rt: Sequence<int>): bool
{
  return seqLength(lf) == seqLength(rt)
  && (forall(i: int) => 0 <= i ==> i < seqLength(lf) ==>
        -1 <= seqSelect(lf, i) && seqSelect(lf, i) < seqLength(lf) && -1 <= seqSelect(rt, i) && seqSelect(rt, i) < seqLength(lf))
};

procedure markClosed(lf: Sequence<int>, rt: Sequence<int>, mk: Sequence<bool>): bool
{
  return forall(i: int) => 0 <= i ==> i < seqLength(mk) ==> i < seqLength(lf) ==> i < seqLength(rt) ==> seqSelect(mk, i) ==>
    (seqSelect(lf, i) == -1 || (0 <= seqSelect(lf, i) && seqSelect(lf, i) < seqLength(mk) && seqSelect(mk, seqSelect(lf, i))))
    && (seqSelect(rt, i) == -1 || (0 <= seqSelect(rt, i) && seqSelect(rt, i) < seqLength(mk) && seqSelect(mk, seqSelect(rt, i))))
};

procedure samePointers(a: Sequence<int>, b: Sequence<int>): bool
{
  return seqLength(a) == seqLength(b) && (forall(i: int) => 0 <= i ==> i < seqLength(a) ==> seqSelect(a, i) == seqSelect(b, i))
};

procedure noneMarked(mk: Sequence<bool>): bool
{
  return forall(i: int) => 0 <= i ==> i < seqLength(mk) ==> !seqSelect(mk, i)
};

procedure mark(lf0: Sequence<int>, rt0: Sequence<int>, mk0: Sequence<bool>, root: int)
  returns (lf: Sequence<int>, rt: Sequence<int>, mk: Sequence<bool>)
  requires closedWorld(lf0, rt0)
  requires seqLength(mk0) == seqLength(lf0)
  requires noneMarked(mk0)
  requires -1 <= root && root < seqLength(lf0)
  opaque
  ensures root == -1 || seqSelect(mk, root)
//        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: postcondition could not be proved
//                      ^^^^^^^^^^^^^^^^^^^ error: precondition could not be proved
  ensures markClosed(lf, rt, mk)
//        ^^^^^^^^^^^^^^^^^^^^^^ error: postcondition could not be proved
  ensures samePointers(lf, lf0)
//        ^^^^^^^^^^^^^^^^^^^^^ error: postcondition could not be proved
  ensures samePointers(rt, rt0)
//        ^^^^^^^^^^^^^^^^^^^^^ error: postcondition could not be proved
{
  var l: Sequence<int> := lf0;
  var r: Sequence<int> := rt0;
  var m: Sequence<bool> := mk0;
  var vr: Sequence<bool> := mk0;
  var t: int := root;
  var p: int := -1;
  while (p != -1 || (t != -1 && !seqSelect(m, t)))
    invariant closedWorld(l, r)
    invariant seqLength(m) == seqLength(l)
    invariant seqLength(vr) == seqLength(l)
    invariant -1 <= t && t < seqLength(l)
    invariant -1 <= p && p < seqLength(l)
  {
    if t == -1 || seqSelect(m, t) then {
      if seqSelect(vr, p) then {
        var q: int := t;
        t := p;
        p := seqSelect(r, p);
        r := seqUpdate(r, t, p)
      } else {
        var q: int := t;
        t := seqSelect(r, p);
        r := seqUpdate(r, p, seqSelect(l, p));
        l := seqUpdate(l, p, q);
        vr := seqUpdate(vr, p, true)
      }
    } else {
      var q: int := p;
      p := t;
      t := seqSelect(l, t);
      l := seqUpdate(l, p, q);
      m := seqUpdate(m, p, true);
      vr := seqUpdate(vr, p, false)
    }
  };
  lf := l;
  rt := r;
  mk := m
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract, Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract, Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract, Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract, Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract, Cortex does not support a call of 'seqSelect', which has preconditions, under a quantifier in a contract]
#end
