/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Bound variables spelled like the SMT encoder's function names

The SMT encoder names each function it defines `f.N`. A function parameter or a quantifier
binder spelled `|f.N|`, or like an SMT-LIB keyword (`|true|`, `|select|`), is given another
SMT-LIB name, in the batch and the incremental back ends, so a call or literal in its scope
keeps its meaning: none of these false assertions passes. -/

meta section
open Strata

-- A parameter spelled like `c`'s SMT name: `h(7)` is `1`, not `7`.
private def formalPgm :=
#strata
program Core;
function c() : int { 1 }
function h(|f.0| : int) : int { c() }
procedure P() { assert [a]: h(7) == 7; };
#end

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify formalPgm (options := Core.VerifyOptions.quiet)

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify formalPgm (options := { Core.VerifyOptions.quiet with solver := "z3" })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify formalPgm
  (options := { Core.VerifyOptions.quiet with incremental := true })

-- A binder spelled like `c`'s SMT name: `c() == f.0` does not hold for every `f.0`.
private def binderPgm :=
#strata
program Core;
function c() : int { 1 }
procedure P() { assert [b]: forall |f.0| : int :: c() == f.0; };
#end

/--
info:
Obligation: b
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify binderPgm (options := Core.VerifyOptions.quiet)

/--
info:
Obligation: b
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify binderPgm (options := { Core.VerifyOptions.quiet with solver := "z3" })

/--
info:
Obligation: b
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify binderPgm
  (options := { Core.VerifyOptions.quiet with incremental := true })

-- A `Map` parameter spelled like `g`'s SMT name, under z3 with the array theory: `h(M, 0)` is
-- `g(0) = 1`, which z3 cannot refute from `M`'s axiom.
private def mapFormalPgm :=
#strata
program Core;
function g(x : int) : int { int.add(x, 1) }
function h(|f.1| : Map int int, y : int) : int { g(y) }
procedure P(M : Map int int)
{
  assume [allS]: forall k : int :: M[k] == 7;
  assert [a]: h(M, 0) == 7;
};
#end

/--
info:
Obligation: a
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify mapFormalPgm
  (options := { Core.VerifyOptions.quiet with solver := "z3", useArrayTheory := true })

/--
info:
Obligation: a
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify mapFormalPgm
  (options := { Core.VerifyOptions.quiet with
    solver := "z3", useArrayTheory := true, incremental := true })

-- A binder spelled `true`: `|true| == true` does not hold for `|true| = false`.
private def trueBinderPgm :=
#strata
program Core;
procedure P() { assert [a]: forall |true| : bool :: |true| == true; };
#end

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify trueBinderPgm (options := Core.VerifyOptions.quiet)

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify trueBinderPgm (options := { Core.VerifyOptions.quiet with solver := "z3" })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify trueBinderPgm
  (options := { Core.VerifyOptions.quiet with incremental := true })

-- A parameter spelled `false`: `h(true)` is `false`.
private def falseFormalPgm :=
#strata
program Core;
function h(|false| : bool) : bool { false }
procedure P() { assert [a]: h(true); };
#end

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify falseFormalPgm (options := Core.VerifyOptions.quiet)

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify falseFormalPgm
  (options := { Core.VerifyOptions.quiet with incremental := true })

-- A binder spelled `select`, under z3 with the array theory: the query is well-formed, and
-- `M[0] == |select|` does not hold for every `|select|`.
private def selectBinderPgm :=
#strata
program Core;
procedure P(M : Map int int)
{
  assume [h]: M[0] == 1;
  assert [a]: forall |select| : int :: M[0] == |select|;
};
#end

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify selectBinderPgm
  (options := { Core.VerifyOptions.quiet with solver := "z3", useArrayTheory := true })

end
