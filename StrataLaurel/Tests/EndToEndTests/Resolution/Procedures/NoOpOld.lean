/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## No-op `old(...)` diagnostics

`Resolution.validateOldUsage` warns when an `old(...)` cannot capture any
pre/post-state difference. An `old(e)` is meaningful — and must NOT be warned —
whenever either:
- `e` references an inout parameter (its pre-state differs from its post-state,
  per the language definition: "Postconditions may reference `old v` for
  pre-state values of inout variables"), or
- the enclosing procedure (transitively) writes the heap and `e` reads heap
  state.

These tests pin down the cases the heap-only classification regressed:
inout parameters and heap writes performed through an instance `Call`. -/

/-! ### Regression 1: `old` of an inout parameter

`inc` writes no heap, but `x` is inout (it appears in both the inputs and the
outputs), so `old(x)` is the pre-state value and is meaningful. No warning. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inc(x: int) returns (x: int)
  opaque
  ensures x == old(x) + 1
{ x := x + 1 };
#end

/-! ### Regression 2: heap write performed through an instance `Call`

`caller` writes the heap only by calling `c#bump()`, which is an instance `Call`
at initial resolution (before `LiftInstanceProcedures` rewrites it to a static
call). The heap-effect analysis must follow instance `Call` callees, otherwise
`caller` is misclassified as non-heap-writing and `old(c#v)` is spuriously
warned. No warning. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite C {
  var v: int
  procedure bump(self: C)
    opaque
    ensures self#v == old(self#v) + 1
    modifies self
  { self#v := self#v + 1 };
}
procedure caller(c: C)
  opaque
  ensures c#v == old(c#v) + 1
  modifies c
{ c#bump() };
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support the frame of procedure 'bump'
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support the frame of procedure 'caller'
#end

/-! ### `old` of a call to a heap-reading function

`getV` reads the heap (it accesses `c#v`). In `bump`, which writes the heap,
`old(getV(c))` reads heap state only *through the call* — the operand itself
has no direct field access. `containsHeapRead` must follow the callee into the
`heapReaders` set to see this; otherwise it would spuriously warn that the
operand "contains no heap reads". No warning. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite C {
  var v: int
}
procedure getV(c: C) returns (r: int)
  opaque
  ensures r == c#v;
procedure bump(c: C)
  opaque
  ensures c#v == old(getV(c)) + 1
  modifies c
{ c#v := c#v + 1 };
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support the frame of procedure 'bump'
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support a call of procedure 'getV' in a contract has no pure form: its body is not a single returned expression
#end

/-! ### Heap write performed via `c#f++`

`bumpIncr` writes the heap only through an increment (`c#v++`), which is an
`.IncrDecr` node at initial resolution — before `EliminateIncrDecrAndCompoundAssign` lowers it to
`.Assign .Field`. The heap-effect analysis must recognize `IncrDecr` with a
field target as a write, otherwise `bumpIncr` is misclassified as non-heap
-writing and `old(c#v)` is spuriously warned. No warning. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite C {
  var v: int
}
procedure bumpIncr(c: C)
  opaque
  ensures c#v == old(c#v) + 1
  modifies c
{ c#v++ };
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support the frame of procedure 'bumpIncr'
#end

/-! ### Heap write performed via `c#f += e`

`bumpCompound` writes the heap only through a compound assignment (`c#v += 1`),
which is a `.CompoundAssign` node at initial resolution — before
`EliminateIncrDecrAndCompoundAssign` lowers it to `.Assign .Field`. Like the
`c#v++` case above, the heap-effect analysis must recognize `.CompoundAssign` with
a field target as a write, otherwise `bumpCompound` is misclassified as non-heap
-writing and `old(c#v)` is spuriously warned. No warning. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite C {
  var v: int
}
procedure bumpCompound(c: C)
  opaque
  ensures c#v == old(c#v) + 1
  modifies c
{ c#v += 1 };
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support the frame of procedure 'bumpCompound'
#end

/-! ### True positive still fires

A procedure that neither writes the heap nor references an inout parameter has
no pre/post distinction, so `old(...)` really is a no-op and must still warn.
This guards against the inout fix over-suppressing legitimate diagnostics. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure pure(x: int) returns (r: int)
  opaque
  ensures r == old(x)
//             ^^^^^^ warning: `old(...)` has no effect
{ r := x };
// current cortex-resolve: missing L4 warning: `old(...)` has no effect
#end

/-! ### Overloads are distinguished by `uniqueId`, not by name

`heapReaders` is keyed by resolution-assigned `uniqueId`, so two overloads named
`foo` — one reading the heap (`foo(c: C)`), one not (`foo(x: int)`) — stay
distinct. `caller_int` writes the heap (via `writer`), so the warning is gated on
whether the operand *reads* the heap. `old(foo(x))` calls the `int` overload,
which does not read the heap, so the "no heap reads" warning must fire. If the
sets were keyed by the text name `foo`, the heap-reading overload would collapse
the two and spuriously suppress the warning. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite C { var v: int }
procedure foo(x: int) returns (r: int) opaque ensures r == x;
procedure foo(c: C) returns (r: int) opaque ensures r == c#v;
procedure writer(c: C) opaque modifies c { c#v := 0 };
procedure caller_int(x: int, c: C) opaque
  ensures old(foo(x)) == foo(x)
//        ^^^^^^^^^^^ warning: `old(...)` has no effect: expression contains no heap reads
  modifies c
{ writer(c) };
// current cortex-resolve: missing L7 warning: `old(...)` has no effect: expression contains no heap reads
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support the frame of procedure 'caller_int'
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support a call of procedure 'foo' in a contract has no pure form: its body is not a single returned expression
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support the frame of procedure 'writer'
#end

/-! ### The heap-reading overload of the same name is *not* warned

Companion to the case above: `old(foo(c))` calls the `C` overload, which reads
the heap, so the operand genuinely reads heap state and the warning must NOT
fire. Together the two cases show the overloads are classified independently. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite C { var v: int }
procedure foo(x: int) returns (r: int) opaque ensures r == x;
procedure foo(c: C) returns (r: int) opaque ensures r == c#v;
procedure writer(c: C) opaque modifies c { c#v := 0 };
procedure caller_c(c: C) opaque
  ensures old(foo(c)) == foo(c)
  modifies c
{ writer(c) };
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support the frame of procedure 'caller_c'
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support a call of procedure 'foo' in a contract has no pure form: its body is not a single returned expression
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support the frame of procedure 'writer'
#end
