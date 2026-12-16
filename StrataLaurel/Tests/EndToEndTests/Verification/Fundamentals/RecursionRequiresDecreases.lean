/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#guard_msgs (drop info) in
#eval testLaurelVerification <|
#strata
program Laurel;
procedure fact(n: int): int
//        ^^^^ error: recursive function 'fact' requires a 'decreases' clause or a '@[cases]' parameter for termination checking
{
  return if n == 0 then 1 else n * fact(n - 1)
};
// current cortex-verify: missing L2 error: recursive function 'fact' requires a 'decreases' clause or a '@[cases]' parameter for termination checking
#end
