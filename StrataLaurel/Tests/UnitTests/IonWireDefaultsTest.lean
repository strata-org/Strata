/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
The constructor arguments with a default in the types read from Ion. The Ion reader
(`getIonDeserializer%`) reads such an argument, when an older writer omits it, as its default.
So a default on a constructor argument of these types is also its meaning on the wire. This test
lists every such argument: adding one changes the list, and whoever adds it confirms that its
default is what an older writer that omits it meant.
-/

import StrataLaurel.Implementation
import Strata.Languages.Cortex.Wire

open Lean Meta

namespace Strata.Laurel.IonWireDefaultsTest

/-- The constructor arguments with a default (`(x : T := d)`) of the inductive types reachable
    from `root`, as `constructor argument := default`, in a fixed order. -/
private partial def wireDefaults (root : Name) : MetaM (Array String) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[root]
  let mut out := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some (.inductInfo ii) := env.find? n | continue
    for c in ii.ctors do
      let some ci := env.find? c | continue
      let mut t := ci.type
      while t.isForall do
        let ty := t.bindingDomain!
        if ty.isOptParam then
          out := out.push s!"{c} {t.bindingName!} := {← ppExpr ty.appArg!}"
        todo := ty.foldConsts todo (fun k a => a.push k)
        t := t.bindingBody!
  return out.qsort (· < ·)

/--
info: Strata.Laurel.StmtExpr.Assert checkOnly := true
Strata.Laurel.StmtExpr.Hole deterministic := true
Strata.Laurel.StmtExpr.Hole type := none
Strata.Laurel.StmtExpr.New typeArgs := []
Strata.Laurel.StmtExpr.Old label? := none
-/
#guard_msgs in
#eval show MetaM Unit from do
  for s in (← wireDefaults ``Strata.Laurel.LaurelProgram) ++ (← wireDefaults ``Cortex.Wire.Program) do
    IO.println s

end Strata.Laurel.IonWireDefaultsTest
