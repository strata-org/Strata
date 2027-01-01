/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/- Inherited instance-procedure calls: c#m() resolves when m is declared on an
   ancestor composite, by walking the receiver type's extends chain to the
   declaring type's key (B$m). -/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite B {
  procedure m(self: B) returns (r: int)
    opaque
    ensures r == 4
  {
    return 4
  };
}
composite C extends B { }
procedure go(c: C)
  opaque
{
  var x: int := c#m();
  check x == 4
};
procedure runAll() entry
  opaque
  modifies *
{
  var c: C := new C;
  go(c)
};
#end

/-! ## 2. Deep chain: the method is two extends hops away. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite A2 {
  procedure m(self: A2) returns (r: int)
    opaque
    ensures r == 4
  {
    return 4
  };
}
composite B2 extends A2 { }
composite C2 extends B2 { }
procedure go(c: C2)
  opaque
{
  var x: int := c#m();
  check x == 4
};
procedure runAll() entry
  opaque
  modifies *
{
  var c: C2 := new C2;
  go(c)
};
#end

/-! ## 3. Override: the receiver type re-declares m — nearest wins, so the
    SUBTYPE contract (r == 5) binds, not the ancestor one. C3's override must
    REFINE B3's contract (Liskov behavioral subtyping): `r == 5` refines the
    weaker `r >= 0`, so the override is accepted and its own contract binds. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite B3 {
  procedure m(self: B3) returns (r: int)
    opaque
    ensures r >= 0
  {
    return 4
  };
}
composite C3 extends B3 {
  procedure m(self: C3) returns (r: int)
    opaque
    ensures r == 5
  {
    return 5
  };
}
procedure go(c: C3)
  opaque
{
  var x: int := c#m();
  check x == 5
};
procedure runAll() entry
  opaque
  modifies *
{
  var c: C3 := new C3;
  go(c)
};
#end

/-! ## 4. Upcast + override: through a B4-typed variable holding a C4, the call
    DYNAMICALLY DISPATCHES to C4's override (r == 5), not B4$m. The override is sound:
    C4.m `ensures r == 5` refines B4.m's weaker `ensures r >= 0` (Liskov), so B4's
    static contract still holds at the call site while the derived body runs. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite B4 {
  procedure m(self: B4) returns (r: int)
    opaque
    ensures r >= 0
  {
    return 4
  };
}
composite C4 extends B4 {
  procedure m(self: C4) returns (r: int)
    opaque
    ensures r == 5
  {
    return 5
  };
}
procedure go()
  opaque
{
  var b: B4 := new C4;
  var x: int := b#m();
  check x == 5
};
procedure runAll() entry
  opaque
  modifies *
{
  go()
};
#end

/-! ## 5. Negative: no type in the chain declares the method — the diagnostic
    still names the RECEIVER type (C5$missing), not an ancestor. -/

-- No interpreters: the annotated error is a resolution failure, not a runtime failure.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite B5 { }
composite C5 extends B5 { }
procedure go(c: C5)
  opaque
{
  var x: int := c#missing();
//              ^^^^^^^^^^^ error: Resolution failed: 'C5$missing' is not defined
  check x == 4
};
// current cortex-verify: fails Laurel resolution failed: [Resolution failed: 'C#$missing' is not defined]
#end

/-! ## 6. Dispatcher fallthrough: a B6-typed variable holding an ACTUAL B6 (not
    any overrider) runs the dispatcher's fallthrough branch — B6's own `$impl`.
    Contracts are made DISCRIMINATING so the branch is pinned, not just "some
    non-negative value": B6.m guarantees `r <= 100` (fallthrough post) and the C6 override
    guarantees the stronger `r == 50` (which refines it: 50 <= 100). For a
    `new B6` only the fallthrough (owner) post is exposed, so `assert x <= 100`
    verifies but the child's `x == 50` does not (twin 6b). Every
    other dispatch case holds a derived instance and takes an overrider branch;
    this is the one exercising the fallthrough + the guarded owner post. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite B6 {
  procedure m(self: B6) returns (r: int)
    opaque
    ensures r <= 100
  {
    return 4
  };
}
composite C6 extends B6 {
  procedure m(self: C6) returns (r: int)
    opaque
    ensures r == 50
  {
    return 50
  };
}
procedure go()
  opaque
{
  var b: B6 := new B6;
  var x: int := b#m();
  check x <= 100
};
procedure runAll() entry
  opaque
  modifies *
{
  go()
};
#end

/-! ## 6b. Fallthrough must-fail twin: for a genuine `new B6`, the dispatcher
    exposes ONLY the guarded owner post (`r <= 100`), NOT the C6b override's
    stronger `r == 50` — so asserting the child's guarantee must FAIL. Pins that the
    fallthrough is non-vacuous (it does not leak the override's stronger post to
    a base-typed receiver) — the runtime-tag discrimination is real. -/

-- No interpreters: the annotated failure is "could not be proved", which a concrete run cannot produce.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite B6b {
  procedure m(self: B6b) returns (r: int)
    opaque
    ensures r <= 100
  {
    return 4
  };
}
composite C6b extends B6b {
  procedure m(self: C6b) returns (r: int)
    opaque
    ensures r == 50
  {
    return 50
  };
}
procedure go()
  opaque
{
  var b: B6b := new B6b;
  var x: int := b#m();
  check x == 50
//^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L23 error: assertion does not hold
// current cortex-verify: extra L23 error: assertion could not be proved
#end

/-! ## 7. Three-level dispatch: a GP7-typed variable holding a C7 (two hops down)
    dispatches to C7's override (r == 6), through the middle P7. Pins that the
    most-derived overrider wins across a multi-level chain, not the nearest
    declared ancestor. Each override refines its parent (6 ⊢ r>=1 ⊢ r>=0). -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite GP7 {
  procedure m(self: GP7) returns (r: int)
    opaque
    ensures r >= 0
  {
    return 1
  };
}
composite P7 extends GP7 {
  procedure m(self: P7) returns (r: int)
    opaque
    ensures r >= 1
  {
    return 2
  };
}
composite C7 extends P7 {
  procedure m(self: C7) returns (r: int)
    opaque
    ensures r == 6
  {
    return 6
  };
}
procedure go()
  opaque
{
  var g: GP7 := new C7;
  var x: int := g#m();
  check x == 6
};
procedure runAll() entry
  opaque
  modifies *
{
  go()
};
#end

/-! ## 8. Sibling dispatch: two independent overriders of the same base. A
    B8-typed variable holding a C8b runs C8b's override (r == 7), NOT the sibling
    C8a's (r == 6) nor the base's — the runtime tag selects the correct branch. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite B8 {
  procedure m(self: B8) returns (r: int)
    opaque
    ensures r >= 0
  {
    return 4
  };
}
composite C8a extends B8 {
  procedure m(self: C8a) returns (r: int)
    opaque
    ensures r == 6
  {
    return 6
  };
}
composite C8b extends B8 {
  procedure m(self: C8b) returns (r: int)
    opaque
    ensures r == 7
  {
    return 7
  };
}
procedure go()
  opaque
{
  var b: B8 := new C8b;
  var x: int := b#m();
  check x == 7
};
procedure runAll() entry
  opaque
  modifies *
{
  go()
};
#end

/-! ## 9. WHERE a Liskov violation is reported, which nothing else pins: on `C9.m`, the method
    the user has to change, not on B9's `ensures r >= 0`, whose contract is the one broken.
    No call, because the check is discharged at DEFINITION time — adding a dispatcher would only
    couple the case to dispatcher behaviour. -/

-- No interpreters: the annotated failure is a definition-time Liskov check, which a concrete
-- run cannot produce — and with no call there is nothing for an entry to reach. Marking the
-- `go` stub `entry` was tried: the interpreter runs and reports nothing, so the annotation
-- never fires.

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite B9 {
  procedure m(self: B9) returns (r: int)
    opaque
    ensures r >= 0
  {
    return 4
  };
}
composite C9 extends B9 {
  procedure m(self: C9) returns (r: int)
//          ^ error: override postcondition no weaker than 'r >= 0' from 'B9.m' does not hold
    opaque
    ensures r == -5
  {
    return -5
  };
}
procedure go() opaque { check 1 == 1 };
// current cortex-verify: missing L11 error: override postcondition no weaker than 'r >= 0' from 'B9.m' does not hold
#end

/-! ## 10. An override that does not fit what it overrides is a type error: `C10` is a `P10<int>`,
    whose `m` takes an `int`, but `C10.m` takes a `bool`. That is reported, rather than that dynamic
    dispatch does not support `C10`, which does not repeat `P10`'s type parameter. -/

-- No interpreters: as in §9, a definition-time rejection, with no call to run.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite P10<X> {
  var v: X
  procedure g(self: P10<X>, a: X)
    returns (r: X)
    opaque
    ensures r == a
  { r := a };
  procedure m(self: P10<X>, a: X)
    returns (r: X)
    opaque
    ensures r == self#g(a)
  { r := self#g(a) };
}
composite C10 extends P10<int> {
  procedure m(self: C10, a: bool)
//          ^ error: override 'C10.m' is incompatible with the method it overrides on 'P10': where a call of 'P10.m' runs it, expected 'bool', got 'int'
    returns (r: bool)
    opaque
    ensures true
  { r := a };
}
procedure go() opaque { check 1 == 1 };
// current cortex-verify: fails Laurel resolution failed: [override 'C10.m' is incompatible with the method it overrides on 'P10': where a call of 'P10.m' runs it, expected 'bool', got 'int'. An override must accept the arguments of the method it overrides and return values of its output types.]
#end
