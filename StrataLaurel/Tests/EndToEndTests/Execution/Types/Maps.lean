/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! Reading a `Map` at a key it does not hold is unconstrained but fixed: the same
read twice agrees, and the value can be computed with. The Laurel interpreter
answers the value type's default; the Core interpreter does not reduce an
assertion over an unconstrained value, so it does not run this block. -/

#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure absentKey()
  entry
  opaque
{
  var m: Map<int, int> := mapEmpty();
  m := mapSet(m, 1, 2);
  var x: int := mapGet(m, 7);
  var y: int := x + 0;
  check y == x;
  check mapGet(m, 7) == mapGet(m, 7);
  check mapGet(m, 1) == 2
};
// current cortex-interpret: fails 'absentKey': the nondeterministic-choice oracle was exhausted (diagnostics: [])
#end

/-! A value type with no default, here a composite: two reads of the same absent key
are still the same value. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite Box {
  var v: int
}

procedure absentComposite()
  entry
  opaque
  modifies *
{
  var m: Map<int, Box> := mapEmpty();
  var a: Box := mapGet(m, 1);
  var b: Box := mapGet(m, 1);
  check a == b
};
// current cortex-interpret: fails 'absentComposite': the nondeterministic-choice oracle was exhausted (diagnostics: [])
#end

/-! Two total maps are equal when they agree at every key, so maps with different
constant values differ, even though neither holds an explicit entry.
The verifier cannot decide map extensionality here ("could not be proved"), and the
Core interpreter does not reduce `mapConst`, so this block runs the Laurel
interpreter only. -/

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure constantMaps()
  entry
  opaque
{
  var a: TotalMap int int := mapConst(1);
  var b: TotalMap int int := mapConst(2);
  check select(a, 0) != select(b, 0);
  check !(a == b)
};
// current cortex-interpret: fails 'constantMaps': the nondeterministic-choice oracle was exhausted (diagnostics: [])
#end

/-! A hole as a map key: `select<K,V>(map: TotalMap K V, key: K)` declares the key slot `K`, which
types nothing until the call is instantiated, at `int` by `m`. The Core interpreter does not reduce
an assertion over the hole's opaque value, so it does not run these blocks. -/

#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure readsMapAtHole()
  entry
  opaque
{
  var m: TotalMap int bool := mapConst(false);
  var b: bool := select(m, <?>);
  check !b
};
// current cortex-interpret: fails 'readsMapAtHole': the nondeterministic-choice oracle was exhausted (diagnostics: [])
#end

/-! The twin: `mapConst(false)` reads `false` at every key, so asserting the read holds must fail.
The verifier reports it as not proved and the Laurel interpreter as not holding; the annotation is
the prefix both share. -/

#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure readsMapAtHoleTwin()
  entry
  opaque
{
  var m: TotalMap int bool := mapConst(false);
  var b: bool := select(m, <?>);
  check b
//^^^^^^^ error: assertion
};
// current cortex-interpret: fails 'readsMapAtHoleTwin': the nondeterministic-choice oracle was exhausted (diagnostics: [])
#end

/-! The other hole spelling, typed the same: `<??>` is havoced rather than turned into a procedure,
so the read is asserted for every key, not just for one opaque one. -/

#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure readsMapAtNondetHole()
  entry
  opaque
{
  var m: TotalMap int bool := mapConst(false);
  var b: bool := select(m, <??>);
  check !b
};
// current cortex-interpret: fails 'readsMapAtNondetHole': the nondeterministic-choice oracle was exhausted (diagnostics: [])
#end

/-! A total map keyed by a datatype: `mapConst(0)` evaluates to a map literal, and a
constructor key is not a literal, so the Core interpreter reads the literal's default
through the map walk rather than through `select`'s literal evaluator. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
datatype Color { Red(), Green() }
procedure datatypeKey()
  entry
  opaque
{
  var m: TotalMap Color int := mapConst(0);
  check select(m, Red()) == 0
};
// current cortex-interpret: fails 'datatypeKey': the nondeterministic-choice oracle was exhausted (diagnostics: [])
#end

/-! The twin: the read is `0`, so asserting it is `1` must fail under every runner. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
datatype Color { Red(), Green() }
procedure datatypeKeyTwin()
  entry
  opaque
{
  var m: TotalMap Color int := mapConst(0);
  check select(m, Red()) == 1
//^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion
};
// current cortex-interpret: fails 'datatypeKeyTwin': the nondeterministic-choice oracle was exhausted (diagnostics: [])
#end
