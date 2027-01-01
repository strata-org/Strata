/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel
import StrataLaurel.Implementation
import StrataDDM.Integration.Lean.HashCommands

open StrataTest.Util
open Strata

/-!
# Partial maps

`Map<K, V>` is a built-in: `CoreDefinitionsForLaurel` declares it plus its operations. Nothing
here declares anything — these programs use the prelude.

Unlike `Set`, `Map` is not a Core sort with axioms. It is a type *alias* for one total map to a
presence-carrying datatype,

    type Map<K, V> = TotalMap K ($MapEntry<V>)

so there are no map axioms at all: `mapSet`/`mapGet`/`mapRemove`/`mapContains` are ordinary
Laurel procedures whose bodies are `update`/`select` plus datatype constructors, testers and
selectors — the prelude's own text, not a lowering rule. Under
`--use-array-theory` those total-map terms are the SMT array theory's own `select`/`store`.
(`mapEmpty()` is Core's `mapConst`, which keeps its own select-of-const axiom in both
encodings — `(as const (Array …))` is a cvc5 extension that rejects symbolic arguments, so it
is not used.)

Maps are immutable with value semantics: `mapSet`/`mapRemove` return a new map and never
modify their argument, so no heap reasoning is involved.

`mapGet` is total but unconstrained on an absent key, mirroring `select` on a `TotalMap` —
the "unspecified value" blocks below pin that it is genuinely unconstrained rather than
accidentally pinned to something.
-/

/-! ## Membership after set and remove -/
#eval testLaurelVerification <|
#strata
program Laurel;
procedure setThenContains(m: Map<int, bool>, k: int, v: bool)
  opaque
{
  check mapContains(mapSet(m, k, v), k)
};

procedure removeThenNotContains(m: Map<int, bool>, k: int)
  opaque
{
  check !mapContains(mapRemove(m, k), k)
};

// A different key is unaffected — the "preserve" half, and what makes this a map rather
// than a black box.
procedure otherKeyUnaffected(m: Map<int, bool>, j: int, k: int, v: bool)
  requires j != k
  opaque
{
  check mapContains(mapSet(m, k, v), j) == mapContains(m, j);
  check mapContains(mapRemove(m, k), j) == mapContains(m, j);
  check mapGet(mapSet(m, k, v), j) == mapGet(m, j)
};

// Immutability: the operand is not modified.
procedure operandUnchanged(m: Map<int, bool>, k: int, j: int, v: bool)
  opaque
{
  var before: bool := mapContains(m, j);
  var n: Map<int, bool> := mapSet(m, k, v);
  check mapContains(m, j) == before
};

// The empty map has no keys. Its key and value types come from the declared type of the
// binding, since no argument determines them.
procedure emptyHasNoKeys(k: int)
  opaque
{
  var e: Map<int, bool> := mapEmpty();
  check !mapContains(e, k)
};
#end

/-! ## Reading back what was written -/
#eval testLaurelVerification <|
#strata
program Laurel;
procedure getAfterSet(m: Map<int, bool>, k: int, v: bool)
  opaque
{
  check mapGet(mapSet(m, k, v), k) == v
};

// The last write to a key wins.
procedure lastWriteWins(m: Map<int, bool>, k: int, v: bool, w: bool)
  opaque
{
  check mapGet(mapSet(mapSet(m, k, v), k, w), k) == w
};

// Set-then-remove-then-set: removal does not leave the old value visible.
procedure setAfterRemove(m: Map<int, bool>, k: int, v: bool, w: bool)
  opaque
{
  var m1: Map<int, bool> := mapSet(m, k, v);
  var m2: Map<int, bool> := mapRemove(m1, k);
  var m3: Map<int, bool> := mapSet(m2, k, w);
  check mapContains(m3, k);
  check mapGet(m3, k) == w
};

// Building a map up from empty, nested rather than through intermediate bindings: the type
// arguments of the inner `mapEmpty()` are recovered by inference, not from a declared type.
procedure nestedFromEmpty(k: int, j: int)
  requires j != k
  opaque
{
  var m: Map<int, int> := mapSet(mapSet(mapEmpty(), k, 7), j, 9);
  check mapGet(m, k) == 7;
  check mapGet(m, j) == 9;
  check mapContains(m, k) && mapContains(m, j)
};
#end

/-! ## Maps are generic

The key and value types are real Core type arguments, so `Map<int, bool>` and
`Map<bool, int>` are different types and the operations instantiate per call site. -/
#eval testLaurelVerification <|
#strata
program Laurel;
procedure genericKeyAndValueTypes(mib: Map<int, bool>, mbi: Map<bool, int>, i: int, b: bool)
  opaque
{
  check mapContains(mapSet(mib, i, b), i);
  check mapContains(mapSet(mbi, b, i), b);
  check mapGet(mapSet(mib, i, b), i) == b;
  check mapGet(mapSet(mbi, b, i), b) == i
};

// A map as a map's value type: `$MapEntry` nests, since it is an ordinary datatype.
procedure nestedMapValue(m: Map<int, Map<int, bool>>, k: int, inner: Map<int, bool>)
  opaque
{
  check mapContains(mapSet(m, k, inner), k);
  check mapGet(mapSet(m, k, inner), k) == inner
};
#end

/-! ## Extensional equality

This is the property the representation is chosen for. Absence is *canonical*: a removed key
holds `$MapAbsent()`, exactly what an untouched key already holds. So two maps are equal
precisely when they have the same keys mapped to the same values — no operand carries
unobservable state that `==` could wrongly distinguish.

All of it is provable under the DEFAULT encoding — the total map's own axioms plus canonical
absence suffice, with no need for `--use-array-theory`. -/
#eval testLaurelVerification <|
#strata
program Laurel;
// Removing a key just written is the same map as removing it from the original.
procedure removeAfterSetIsRemove(m: Map<int, bool>, k: int, v: bool)
  opaque
{
  check mapRemove(mapSet(m, k, v), k) == mapRemove(m, k)
};

// Writing the value a key already holds changes nothing.
procedure setIsIdempotent(m: Map<int, bool>, k: int, v: bool)
  opaque
{
  var m1: Map<int, bool> := mapSet(m, k, v);
  check mapSet(m1, k, v) == m1
};

// Removing a key twice is the same as removing it once.
procedure removeIsIdempotent(m: Map<int, bool>, k: int)
  opaque
{
  var m1: Map<int, bool> := mapRemove(m, k);
  check mapRemove(m1, k) == m1
};

// Removing an absent key is a no-op, so the empty map is unchanged by removal.
procedure removeFromEmpty(k: int)
  opaque
{
  var e: Map<int, bool> := mapEmpty();
  check mapRemove(e, k) == e
};

// Insertion ORDER does not matter — the sharpest consequence of canonical absence.
procedure insertionOrderIrrelevant(m: Map<int, bool>)
  opaque
{
  check mapSet(mapSet(m, 1, true), 2, false) == mapSet(mapSet(m, 2, false), 1, true)
};

// The same, built up from the empty map: two maps with the same keys and values are equal
// however they were constructed.
procedure builtInEitherOrderFromEmpty()
  opaque
{
  var m1: Map<int, bool> := mapSet(mapSet(mapEmpty(), 1, true), 2, false);
  var m2: Map<int, bool> := mapSet(mapSet(mapEmpty(), 2, false), 1, true);
  check m1 == m2
};
#end
/-! ## ... and maps that differ are provably distinct

The other half of extensional equality, and the guard against reading the block above as
better news than it is. An encoding that proved *every* pair of maps equal would satisfy those
laws too, and would be unsound. Pinning both directions is what makes `==` on `Map<K, V>`
decided rather than merely permissive. -/
#eval testLaurelVerification <|
#strata
program Laurel;
// Same key set, different value at one key.
procedure distinctValuesAreDistinct(m: Map<int, bool>)
  opaque
{
  check mapSet(m, 1, true) != mapSet(m, 1, false)
};

// Same values where both are present, but different key sets.
procedure distinctKeySetsAreDistinct(m: Map<int, bool>)
  opaque
{
  check mapSet(m, 1, true) != mapRemove(mapSet(m, 1, true), 1)
};
#end

/-! ## The same laws under the SMT array theory

`--use-array-theory` encodes the underlying total map as a real SMT array — a different
encoding path, with the array theory's own `ext` axiom doing the work instead of the McCarthy
axioms. The laws have to hold there too, and nothing else in this file exercises that path.
Two representatives, one from each direction; the exhaustive set is covered above. -/
#eval testLaurelVerification
    (options := { defaultLaurelTestOptions with
      verifyOptions := { defaultLaurelTestOptions.verifyOptions with useArrayTheory := true } }) <|
#strata
program Laurel;
procedure orderIrrelevantUnderArrayTheory(m: Map<int, bool>)
  opaque
{
  check mapSet(mapSet(m, 1, true), 2, false) == mapSet(mapSet(m, 2, false), 1, true)
};

procedure distinctValuesUnderArrayTheory(m: Map<int, bool>)
  opaque
{
  check mapSet(m, 1, true) != mapSet(m, 1, false)
};
#end

/-! ## A partial map as a composite field

A field is boxed through the heap like any other: `HeapParameterization` synthesizes a `$Box`
variant per field-type instantiation, carrying the map as its payload. `TypeAliasElim` runs
first, so the payload type is already `TotalMap K ($MapEntry V)` and `$MapEntry` is ordered
before `$Box` by the ordinary traversal — no pass is told about the representation.

The first procedure uses no map operations at all, so it isolates the boxing itself. -/
#eval testLaurelVerification <|
#strata
program Laurel;
composite H { var m: Map<int, bool> }

procedure fieldRoundTrips(h: H, g: H)
  opaque
  modifies h
{
  h#m := g#m;
  check h#m == g#m
};

procedure fieldWithOps(h: H, k: int)
  opaque
  modifies h
{
  h#m := mapSet(h#m, k, true);
  check mapContains(h#m, k);
  check mapGet(h#m, k)
};

// A NESTED partial map as a field: the alias has to expand under itself, so the payload is
// `TotalMap int ($MapEntry (TotalMap int ($MapEntry bool)))`. Nothing else crosses both axes —
// the non-field tests nest but are not boxed, and the field tests above are boxed but not
// nested.
composite N { var mm: Map<int, Map<int, bool>> }

procedure nestedFieldRoundTrips(n: N, inner: Map<int, bool>, k: int)
  opaque
  modifies n
{
  n#mm := mapSet(n#mm, k, inner);
  check mapContains(n#mm, k);
  check mapGet(n#mm, k) == inner
};

// A total and a partial map as fields of ONE composite, at the same key and value types. Both
// are `.TMap` after alias expansion, so they tag as `TotalMap$a2$int$bool` and
// `TotalMap$a2$int$$MapEntry$a1$bool`: distinct only because the value types differ. Were they
// to coincide, both fields would name the same `$Box` variant and a read of one would unwrap
// the other's payload.
composite Both {
  var total: TotalMap int bool
  var partial: Map<int, bool>
}

procedure bothKindsStayDistinct()
  opaque
{
  var b: Both := new Both;
  b#total := update(b#total, 1, true);
  b#partial := mapSet(b#partial, 1, false);
  check select(b#total, 1);
  check mapContains(b#partial, 1);
  check !mapGet(b#partial, 1)
};
#end

/-! ## The alias is transparent

`Map<K, V>` and its expansion are one type, so they are interchangeable and the total-map
primitives apply directly to a partial map. That is a consequence of aliasing rather than an
oversight — an `opaque` type would have hidden the representation — and it is what lets the
prelude's own signatures spell the expansion out while user code writes `Map<K, V>`. -/
#eval testLaurelVerification <|
#strata
program Laurel;
// Declared with the expansion, called with the alias.
procedure containsViaExpansion(m: TotalMap int ($MapEntry<bool>), k: int): bool
{
  return mapContains(m, k)
};

procedure aliasAndExpansionAgree(m: Map<int, bool>, k: int, v: bool)
  opaque
{
  check containsViaExpansion(mapSet(m, k, v), k)
};

// `select` reads the entry out of a partial map directly.
procedure representationIsVisible(m: Map<int, bool>, k: int, v: bool)
  opaque
{
  check $MapEntry..is$MapPresent(select(mapSet(m, k, v), k))
};
#end

/-! ## A user alias over a partial map

`Map<K, V>` is itself an alias, so an alias over it expands transitively. This also covers the
alias reaching re-resolution: `resolve` both registers aliases and puts them in the
type lattice's `unfoldMap`, without which the name either fails to resolve at all or resolves
without unfolding and then will not match the primitive it expands to. -/
#eval testLaurelVerification <|
#strata
program Laurel;
type IntBoolMap = Map<int, bool>

procedure viaUserAlias(m: IntBoolMap, k: int, v: bool)
  opaque
{
  check mapContains(mapSet(m, k, v), k);
  check mapGet(mapSet(m, k, v), k) == v
};

// The alias and its expansion are interchangeable in both directions.
procedure userAliasMatchesMap(m: IntBoolMap, n: Map<int, bool>, k: int)
  opaque
{
  assume m == n;
  check mapContains(m, k) == mapContains(n, k)
};
#end

/-! ## An undetermined value type is a resolution error

`mapEmpty()` binds neither `K` nor `V` from arguments, and `mapContains` mentions `V` nowhere in
its own signature — so if the use site does not supply it either, nothing does. `Resolution`
reports that at the call. Left alone it would reach the SMT encoder as a free type variable and be
reported as `strata-bug: … should be fully monomorphic`, blaming the compiler for a program that
is genuinely ambiguous.

Reported ONCE, on `mapContains`, even where the chain is longer. An inner call handed a slot from
an enclosing call that has not finished inferring is DEFERRED rather than reported: it has done
all it can, and reporting there would also reject the valid `mapSet(mapEmpty(), k, true)`, whose
`V` comes from `true`. The positive cases above pin that half. -/
#eval testLaurelVerification <|
#strata
program Laurel;
procedure valueTypeUndetermined(k: int)
  opaque
{
  check !mapContains(mapEmpty(), k)
//       ^^^^^^^^^^^^^^^^^^^^^^^^^^ error: cannot infer type argument 'V' of 'mapContains': the expected type does not determine it either; annotate with a concrete instantiation
};

// Same through a chain that also leaves `V` open: `mapRemove` returns the map, so it
// propagates the ambiguity rather than resolving it.
procedure valueTypeUndeterminedThroughRemove(k: int)
  opaque
{
  check !mapContains(mapRemove(mapEmpty(), k), k)
//       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: cannot infer type argument 'V' of 'mapContains': the expected type does not determine it either; annotate with a concrete instantiation
};
// current cortex-verify: fails Laurel resolution failed: [cannot infer type argument 'V' of 'mapContains': the expected type does not determine it either; annotate with a concrete instantiation, cannot infer type argument 'V' of 'mapContains': the expected type does not determine it either; annotate with a concrete instantiation]
#end

/-! ## Nested `mapConst`

`mapEmpty()` lowers to Core's `mapConst`, whose key type no argument determines, so each call is
annotated from the instantiation resolution recorded for it. A `mapConst` whose argument is
another `mapConst` is the case no declared type sits next to: only the inner call's own recorded
key type says the inner map is keyed by `string` while the outer one is keyed by `int`. Wrong at
any depth and Core type checking rejects the program, so the deepest map is keyed by a third
type again. -/
#eval testLaurelVerification <|
#strata
program Laurel;
procedure nestedMapConst()
  opaque
{
  var m: TotalMap int (TotalMap string bool) := mapConst(mapConst(false));
  check select(select(m, 0), "key") == false
};

procedure depthThreeMapConst()
  opaque
{
  var m: TotalMap int (TotalMap string (TotalMap bool int)) := mapConst(mapConst(mapConst(7)));
  check select(select(select(m, 0), "key"), true) == 7
};
#end

/-! ## `mapConst` keyed by a SIBLING argument

Nothing on the outside says what the map is keyed by: the binding is `bool`, which is the map's
value type. The key comes from `select`'s other argument, so the `mapConst` slot only exists once
that sibling has been resolved. Verification rather than resolution, because an unrecorded
instantiation surfaces at Core translation, not at the call. -/
#eval testLaurelVerification <|
#strata
program Laurel;
procedure mapConstKeyFromSibling()
  opaque
{
  var b: bool := select(mapConst(false), 1);
  check !b
};
#end

/-! ## `mapConst` inside a generic body

The key comes only from the declared output, and the body is TRANSPARENT, so no expected type
reaches Core translation. The recorded instantiation is the sole source, and inside a generic
body it is written against the enclosing `K`/`V`: `MonomorphizeComposites` substitutes it on
each clone. Both an abstract and a concrete key are pinned, since a concrete key still travels
through the same recording. -/
#eval testLaurelVerification <|
#strata
program Laurel;
procedure makeAbstractKey<K, V>(v: V) returns (r: TotalMap K V) {
  return mapConst(v)
};

procedure makeConcreteKey<V>(v: V) returns (r: TotalMap int V) {
  return mapConst(v)
};
// current cortex-verify: fails Cortex lowering failed: GroundAnnots: the expression mapConst<K>(v) has an operator or binder without a type annotation or annotated with a type that has a type variable
#end

/-! ## Must-fail twins

Each pins that the encoding says only what it should. Without these the blocks above could
be passing because `mapContains`/`mapGet` are over-constrained. -/
#eval testLaurelVerification <|
#strata
program Laurel;
// Writing `k` says nothing about the membership of a different key `j`.
procedure setDoesNotAddOtherKeys(m: Map<int, bool>, j: int, k: int, v: bool)
  requires j != k
  opaque
{
  check mapContains(mapSet(m, k, v), j)
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

// `mapGet` on an absent key is UNCONSTRAINED, not some default: nothing can be proved
// about it. (If this ever verifies, `mapGet` has been given a value off-domain.)
procedure getOnAbsentKeyIsUnspecified(m: Map<int, bool>, k: int)
  requires !mapContains(m, k)
  opaque
{
  check mapGet(m, k)
//^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

// Nor is it constrained to the *other* boolean.
procedure getOnAbsentKeyIsNotFalse(m: Map<int, bool>, k: int)
  requires !mapContains(m, k)
  opaque
{
  check !mapGet(m, k)
//^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

// A removed key's old value is not recoverable.
procedure removedValueIsGone(m: Map<int, bool>, k: int)
  requires mapContains(m, k)
  requires mapGet(m, k)
  opaque
{
  check mapGet(mapRemove(m, k), k)
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

// Membership of one key says nothing about another.
procedure containsIsPerKey(m: Map<int, bool>, j: int, k: int)
  requires mapContains(m, k)
  requires j != k
  opaque
{
  check mapContains(m, j)
//^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end
