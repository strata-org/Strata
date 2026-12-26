/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.Monadic.DenoteEquivTest

/-! # Scaling of denotational equivalence proofs

Three families of programs, each proved equal, as denotations, to a loop-free direct version by
`denote_simp`/`denote_finish`, under the default heartbeat budget:

* `Line16`: sixteen increments in sequence against one addition;
* `Ifs8`: eight `if`s in sequence, all on the sign of `x`, against one `if`;
* `Calls5`: a chain of five calls, each adding one, against one addition.

Measured on the full ladder (thousands of heartbeats for the proof alone, `Elab.async false`):

| N  | line   | ifs    | calls    |
|----|--------|--------|----------|
| 1  | 8370   | 12538  | 22860    |
| 2  | 13015  | 20385  | 34137    |
| 4  | 19297  | 32317  | 62689    |
| 8  | 31892  | 56385  | 143844   |
| 16 | 57278  | 105508 | 404972   |
| 32 | 108771 | 207590 | 1331594  |

Statements and `if`s cost a constant amount each; call chains grow faster than linearly in the
depth, since every level inlines the meaning of the callee below it. -/

namespace Core.Monadic.DenoteScalingTest

open Lean Strata Core.Monadic Core.Monadic.DenoteEquivTest
open Imperative Imperative.Monadic Strata.Semantics.Monadic Lambda

namespace Line16

def pgm : StrataDDM.Program :=
#strata
program Core;
procedure p(x : int, out y : int)
{
  y := x;
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
  y := int.add(y, 1);
};
procedure d(x : int, out y : int)
{
  y := int.add(x, 16);
};
#end

def P : Core.Program := tc pgm

@[reducible] def Q : Core.Program := quote_program% P

/-- The procedure `p` equals its direct form `d`. -/
theorem eqv : DenoteEquivOn Q (IntEnv ["x", "y"]) "p" "d" ["y"] := by
  denote_intro
  denote_simp hops [hx, hy]
  denote_finish hops [hx, hy]

end Line16

namespace Ifs8

def pgm : StrataDDM.Program :=
#strata
program Core;
procedure p(x : int, out y : int)
{
  y := x;
  if (int.lt(x, 0)) { y := int.sub(y, 1); } else { y := int.add(y, 1); }
  if (int.lt(x, 0)) { y := int.sub(y, 1); } else { y := int.add(y, 1); }
  if (int.lt(x, 0)) { y := int.sub(y, 1); } else { y := int.add(y, 1); }
  if (int.lt(x, 0)) { y := int.sub(y, 1); } else { y := int.add(y, 1); }
  if (int.lt(x, 0)) { y := int.sub(y, 1); } else { y := int.add(y, 1); }
  if (int.lt(x, 0)) { y := int.sub(y, 1); } else { y := int.add(y, 1); }
  if (int.lt(x, 0)) { y := int.sub(y, 1); } else { y := int.add(y, 1); }
  if (int.lt(x, 0)) { y := int.sub(y, 1); } else { y := int.add(y, 1); }
};
procedure d(x : int, out y : int)
{
  if (int.lt(x, 0)) { y := int.sub(x, 8); } else { y := int.add(x, 8); }
};
#end

def P : Core.Program := tc pgm

@[reducible] def Q : Core.Program := quote_program% P

/-- The procedure `p` equals its direct form `d`. -/
theorem eqv : DenoteEquivOn Q (IntEnv ["x", "y"]) "p" "d" ["y"] := by
  denote_intro
  denote_simp hops [hx, hy]
  by_cases ha : x < 0 <;> denote_finish hops [ha, hx, hy]

end Ifs8

namespace Calls5

def pgm : StrataDDM.Program :=
#strata
program Core;
procedure c0(x : int, out y : int)
{
  y := int.add(x, 1);
};
procedure c1(x : int, out y : int)
{
  call c0(x, out y);
  y := int.add(y, 1);
};
procedure c2(x : int, out y : int)
{
  call c1(x, out y);
  y := int.add(y, 1);
};
procedure c3(x : int, out y : int)
{
  call c2(x, out y);
  y := int.add(y, 1);
};
procedure c4(x : int, out y : int)
{
  call c3(x, out y);
  y := int.add(y, 1);
};
procedure p(x : int, out y : int)
{
  call c4(x, out y);
};
procedure d(x : int, out y : int)
{
  y := int.add(x, 5);
};
#end

def P : Core.Program := tc pgm

@[reducible] def Q : Core.Program := quote_program% P

/-- The procedure `p` equals its direct form `d`. -/
theorem eqv : DenoteEquivOn Q (IntEnv ["x", "y"]) "p" "d" ["y"] := by
  denote_intro
  denote_simp hops [hx, hy]
  denote_finish hops [hx, hy]

end Calls5

end Core.Monadic.DenoteScalingTest
