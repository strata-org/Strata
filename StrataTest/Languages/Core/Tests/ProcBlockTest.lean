/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import StrataTest.Languages.Core.Tests.ReparseTestUtils
import StrataDDM.Integration.Lean.HashCommands

/-! # Procedure blocks

A procedure block, written `rec procedure … procedure …;`, holds procedures that may call each
other in any order. In Core it is a run of consecutive procedure declarations whose metadata
carry the same block tag (`Core.Procedure.blockField`).

* The translator turns the block into its members in order, each tagged with the block's first
  member's name, and the printer writes the run back as one block.
* Printing and parsing again gives the same program, with each member's annotations.
* Two procedures of a block that call each other verify, each call assuming the callee's
  contract.
* A block holds procedures only. An axiom placed right after the block holds for the
  declarations after the block and for none of its members. -/

meta section
open StrataDDM (Program)

namespace Strata.ProcBlockTest

def pingPongPgm : Program :=
#strata
program Core;
rec procedure Ping(n : int, out r : int)
spec {
  requires int.ge(n, 0);
  ensures int.ge(r, 0);
}
{
  if (int.gt(n, 0)) { call Pong(int.sub(n, 1), out r); } else { r := 0; }
}
procedure Pong(n : int, out r : int)
spec {
  requires int.ge(n, 0);
  ensures int.ge(r, 0);
}
{
  if (int.gt(n, 0)) { call Ping(int.sub(n, 1), out r); } else { r := 1; }
};
procedure Main(out y : int)
spec {
  ensures int.ge(y, 0);
}
{
  call Ping(3, out y);
};
#end

/-- The Core program of `pingPongPgm`. -/
private def corePgm : _root_.Core.Program :=
  (TransM.run Inhabited.default (translateProgram pingPongPgm)).fst

-- Three procedure declarations, the first two tagged as the block of `Ping`.
#guard corePgm.decls.map (·.procBlockTag?) == [some "Ping", some "Ping", none]

/--
info: program Core;

rec procedure Ping (n : int, out r : int)
spec {
  requires [Ping_requires_0]: int.ge(n, 0);
  ensures [Ping_ensures_1]: int.ge(r, 0);
  } {
  if (int.gt(n, 0)) {
    call Pong(int.sub(n, 1), out r);
  } else {
    r := 0;
  }
}
procedure Pong (n : int, out r : int)
spec {
  requires [Pong_requires_0]: int.ge(n, 0);
  ensures [Pong_ensures_1]: int.ge(r, 0);
  } {
  if (int.gt(n, 0)) {
    call Ping(int.sub(n, 1), out r);
  } else {
    r := 1;
  }
};
procedure Main (out y : int)
spec {
  ensures [Main_ensures_0]: int.ge(y, 0);
  } {
  call Ping(3, out y);
};
-/
#guard_msgs in
#eval IO.println (Std.format corePgm)

-- Printing and parsing again gives the same program, block included.
#guard match strataProgramToCore (coreToStrataProgram corePgm) with
  | .ok p => toString (Std.format p) == toString (Std.format corePgm) &&
      p.decls.map (·.procBlockTag?) == [some "Ping", some "Ping", none]
  | .error _ => false

/-- Whether each procedure of `p` is marked as an entry for interpretation. -/
private def entryMarks (p : _root_.Core.Program) : List Bool :=
  p.decls.map fun d => match d.metadata.findElem Imperative.MetaData.interpretEntry with
    | some { value := .switch true, .. } => true
    | _ => false

-- An annotation on a block member other than the first, here `Pong`'s entry mark, survives
-- printing with annotations and parsing again.
#guard_msgs in
#eval do
  let marked := { corePgm with decls := corePgm.decls.modify 1 fun
    | .proc q md => .proc q (md.pushElem Imperative.MetaData.interpretEntry (.switch true))
    | d => d }
  let text := toString (Core.formatProgram marked (annFilter := .all))
  let p ← IO.ofExcept (← Strata.Test.CoreReparse.parseAndTranslate text)
  unless entryMarks marked == [false, true, false] && entryMarks p == entryMarks marked &&
      p.decls.map _root_.Core.Decl.procBlockTag? == [some "Ping", some "Ping", none] do
    throw (IO.userError s!"annotations lost: {entryMarks p}")

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: $__callElimAssert_Pong_requires_0_2
Property: assert
Result: ✅ pass

Obligation: Ping_ensures_1
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_Ping_requires_0_6
Property: assert
Result: ✅ pass

Obligation: Pong_ensures_1
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_Ping_requires_0_10
Property: assert
Result: ✅ pass

Obligation: Main_ensures_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify pingPongPgm

/-- The block of `A` and `B`, then the axiom `ax`, which states the postcondition of both, then
    `C`. The axiom holds after the block: it proves `C`'s assertion, and neither `A`'s nor `B`'s
    postcondition, which their bodies do not establish. -/
def axiomAfterBlockPgm : Program :=
#strata
program Core;
function T(n : int) : bool;
rec procedure A(n : int)
spec {
  ensures T(n);
}
{
  if (int.gt(n, 0)) { call B(int.sub(n, 1)); }
}
procedure B(n : int)
spec {
  ensures T(int.add(n, 100));
}
{
  if (int.gt(n, 0)) { call A(int.sub(n, 1)); }
};
axiom [ax]: forall k : int :: T(k);
procedure C(n : int) {
  assert [afterBlock]: T(n);
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: A_ensures_0
Property: assert
Result: ❓ unknown
Model:
(n@0, 0) ($__callElimTmp_arg_0@3, 0) 

Obligation: B_ensures_0
Property: assert
Result: ❓ unknown
Model:
(n@0, 0) ($__callElimTmp_arg_2@3, 0) 

Obligation: afterBlock
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify axiomAfterBlockPgm

end Strata.ProcBlockTest
