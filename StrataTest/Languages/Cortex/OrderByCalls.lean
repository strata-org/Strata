/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Cortex.ToCore
import StrataDDM.Integration.Lean.HashCommands

/-! # Ordering Cortex procedures by their calls

`Cortex.ToCore.orderByCalls` places each procedure after the procedures it calls and makes a
cycle of calls one Core procedure block, whatever the number of call sites. Here `hub` calls
`leaf` 100010 times and then `z`, and `z` calls `hub`: `leaf` comes first, and `hub` and `z` are
one block tagged `hub`, so the program type checks. -/

meta section
open StrataDDM (Program)

namespace Strata.OrderByCallsTest

def cyclePgm : Program :=
#strata
program Core;
procedure hub() { call leaf(); call z(); };
procedure z() { call hub(); };
procedure leaf() { };
#end

/-- `hub`'s first statement, a call to `leaf`, repeated `n` times. -/
def repeatLeafCall (n : Nat) : _root_.Core.Decl → _root_.Core.Decl
  | .proc q md => match q.body with
    | .structured (s :: ss) o =>
      let body := _root_.Core.Procedure.Body.structured (List.replicate n s ++ ss) o
      if q.header.name.name == "hub" then .proc { q with body } md else .proc q md
    | _ => .proc q md
  | d => d

/--
info: [(leaf, none), (hub, (some hub)), (z, (some hub))]
type checks
-/
#guard_msgs in
#eval show IO Unit from do
  let p := (TransM.run Inhabited.default (translateProgram cyclePgm)).fst
  let ordered := Cortex.ToCore.orderByCalls (p.decls.map (repeatLeafCall 100010))
  IO.println (ordered.map fun d => (d.name.name, d.procBlockTag?))
  match _root_.Core.typeCheck .quiet { decls := ordered } with
  | .ok _ => IO.println "type checks"
  | .error e => IO.println s!"error: {e}"

end Strata.OrderByCallsTest
