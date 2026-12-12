/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.ToExpr
import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands

/-! # `toExpr` of CFG bodies is well typed

`gen_hoare_vcs` writes the whole program as a Lean term (`toExpr`), so a program with a CFG
procedure needs the terms of its blocks and transfers to type-check, whichever procedure the
tactic targets. Each check below elaborates `toExpr` of a value and runs `Meta.check` on it:
blocks ending in each transfer (a conditional jump, an unconditional one, a nondeterministic
one and `finish`), and a program translated from a CFG procedure that uses all of them. -/

open Lean Meta Strata Imperative

namespace Strata.ToExprCFGTest

private def blocks : List (Imperative.BasicBlock String Core.Command Core.Expression) :=
  [{ cmds := [], transfer := .condGoto (HasBool.tt (P := Core.Expression)) "a" "b" .empty },
   { cmds := [], transfer := .jump "a" },
   { cmds := [], transfer := .nondetGoto "a" "b" .empty },
   { cmds := [], transfer := .finish .empty }]

/-- info: 4 blocks check -/
#guard_msgs in
#eval show MetaM Unit from do
  for b in blocks do Meta.check (toExpr b)
  IO.println s!"{blocks.length} blocks check"

private def cfgPgm : StrataDDM.Program :=
#strata
program Core;

procedure Graph(x : int, out y : int)
cfg entry {
  entry: {
    y := 0;
    branch (int.gt(x, 0)) goto pos else goto other;
  }
  pos: {
    goto a, b;
  }
  other: {
    goto b;
  }
  a: {
    y := 1;
    return;
  }
  b: {
    return;
  }
};
#end

/-- info: the program checks -/
#guard_msgs in
#eval show MetaM Unit from do
  let p := (TransM.run Inhabited.default (translateProgram cfgPgm)).fst
  Meta.check (toExpr p)
  IO.println "the program checks"

end Strata.ToExprCFGTest
