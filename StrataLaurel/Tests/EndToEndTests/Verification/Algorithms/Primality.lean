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

procedure noDivisorBelow(n: int, limit: int): bool
{
  return forall(k: int) => 2 <= k ==> k < limit ==> n % k != 0
};

procedure isPrime(n: int) returns (r: bool)
  requires n >= 2
  opaque
  ensures r == noDivisorBelow(n, n)
//        ^^^^^^^^^^^^^^^^^^^^^^^^^ error: postcondition could not be proved
// desired: verifies
{
  var d: int := 2;
  var found: bool := false;
  while (d < n && !found)
    invariant 2 <= d
    invariant d <= n
    invariant found ==> n % d == 0
    invariant found ==> d < n
    invariant noDivisorBelow(n, d)
//            ^^^^^^^^^^^^^^^^^^^^ error: loop invariant 4 maintained could not be proved
// desired: verifies
  {
    if n % d == 0 then { found := true } else { d := d + 1 }
  };
  r := !found
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of '$mod', which has preconditions, under a quantifier in a contract, Cortex does not support a call of '$mod', which has preconditions, under a quantifier in a contract]
#end

#eval testLaurelVerification (options := benchmarkOptions) <|
#strata
program Laurel;

procedure noDivisorBelow(n: int, limit: int): bool
{
  return forall(k: int) => 2 <= k ==> k < limit ==> n % k != 0
};

procedure isPrime(n: int) returns (r: bool)
  requires n >= 2
  opaque
  ensures r == noDivisorBelow(n, n)
//        ^^^^^^^^^^^^^^^^^^^^^^^^^ error: postcondition could not be proved
{
  var d: int := 3;
  var found: bool := false;
  while (d < n && !found)
    invariant 2 <= d
    invariant d <= n
//            ^^^^^^ error: loop invariant 1 on entry does not hold
    invariant found ==> n % d == 0
    invariant found ==> d < n
    invariant noDivisorBelow(n, d)
//            ^^^^^^^^^^^^^^^^^^^^ error: loop invariant 4 maintained could not be proved
//            ^^^^^^^^^^^^^^^^^^^^ error: loop invariant 4 on entry does not hold
  {
    if n % d == 0 then { found := true } else { d := d + 1 }
  };
  r := !found
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of '$mod', which has preconditions, under a quantifier in a contract, Cortex does not support a call of '$mod', which has preconditions, under a quantifier in a contract]
#end
