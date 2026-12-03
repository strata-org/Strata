/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

meta section
open Strata

---------------------------------------------------------------------
-- `Map.split(h, h1, h2, 0)` says that the heap `h` splits into the disjoint heaps `h1` and `h2`,
-- `0` meaning "unallocated". The SMT encoding of its axiom proves facts about a split.
private def splitPgm :=
#strata
program Core;

procedure Split(h : Map int int, h1 : Map int int, h2 : Map int int)
spec {
  requires Map.split(h, h1, h2, 0);
}
{
  assert [disjoint]: h1[1] == 0 || h2[1] == 0;
  assert [joined]: h[1] == int.add(h1[1], h2[1]);
  assert [own]: !(h1[1] == 0) ==> h[1] == h1[1];
};

procedure Write(h : Map int int, h1 : Map int int, h2 : Map int int)
spec {
  requires Map.split(h, h1, h2, 0);
  requires !(h1[1] == 0);
}
{
  assert [frame]: Map.split(h[1 := 5], h1[1 := 5], h2, 0);
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: disjoint
Property: assert
Result: ✅ pass

Obligation: joined
Property: assert
Result: ✅ pass

Obligation: own
Property: assert
Result: ✅ pass

Obligation: frame
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify splitPgm
