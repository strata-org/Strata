/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Don't-care defaults for datatype-typed inputs (`defaultValueIn`)

A counterexample input the solver's model leaves unbound is filled with a default of
its type. A datatype gets the first constructor whose argument types all have
defaults, with polymorphic arguments instantiated. A map type `Map k v` gets the constant
map literal of the default of `v`, so a datatype with a `Map` field has a default too, also
when the map's values are datatype values (the heap shape of `Hp`). A sequence type gets the
empty sequence, also as a datatype field or a map's values. -/

meta section
open Strata Core Lambda

/-- Datatypes `L` (polymorphic list), `R` (holds an `L bool`), `H` (holds a `Map`), `Hp` (holds
    a map of maps of `Box` values, keyed by `int` and `Fld`) and `Q` (holds a `Sequence`). -/
private def pgm :=
#strata
program Core;
datatype L (a : Type) { Nil(), Cons(head: a, tail: L a) };
datatype R { MkR(x: int, l: L bool) };
datatype H { MkH(data: Map int int, n: int) };
datatype Fld { F1(), F2() };
datatype Box { BoxInt(v: int) };
datatype Hp { MkHp(data: Map int (Map Fld Box), next: int) };
datatype Q { MkQ(s: Sequence int, n: int) };
procedure P() { };
#end

/-- The Core factory extended with the datatypes of `pgm`, as `verify` uses it when
    lifting counterexamples. -/
private def fac : Lambda.Factory CoreLParams :=
  match Core.typeCheck .quiet ((TransM.run Inhabited.default (translateProgram pgm)).fst) with
  | .ok prog =>
    match Core.buildEnv .quiet prog Core.Factory with
    | .ok (E, _) => E.exprEnv.config.factory
    | .error _ => Core.Factory
  | .error _ => Core.Factory

/-- The default value of type `ty`, printed. -/
private def showDefault (ty : LMonoTy) : Option String :=
  (defaultValueIn fac ty).map fun e => toString (Std.format e)

#guard showDefault .int == some "0"
#guard showDefault (.tcons "L" [.int]) == some "Nil"
#guard showDefault (.tcons "R" []) == some "MkR(0, Nil)"
#guard showDefault (.tcons "H" []) == some "MkH(mapConst<int>(0), 0)"
#guard showDefault (mapTy .int (.tcons "Box" [])) == some "mapConst<int>(BoxInt(0))"
#guard showDefault (.tcons "Hp" []) ==
  some "MkHp(mapConst<int>(mapConst<Fld>(BoxInt(0))), 0)"
#guard showDefault (seqTy .int) == some "Sequence.empty<int>()"
#guard showDefault (mapTy .int (seqTy .int)) == some "mapConst<int>(Sequence.empty<int>())"
#guard showDefault (.tcons "Q" []) == some "MkQ(Sequence.empty<int>(), 0)"

-- The default is a value of its type for the factory.
#guard ((defaultValueIn fac (.tcons "R" [])).map fun e =>
  LExpr.isValue fac e && valueHasMonoType fac e (.tcons "R" [])) == some true
#guard ((defaultValueIn fac (.tcons "Hp" [])).map fun e =>
  LExpr.isValue fac e && valueHasMonoType fac e (.tcons "Hp" [])) == some true
#guard ((defaultValueIn fac (.tcons "Q" [])).map fun e =>
  LExpr.isValue fac e && valueHasMonoType fac e (.tcons "Q" [])) == some true

end
