/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Transform.PassiveVCOverapproxSpec
import all Strata.Transform.PassiveVCGenCoreProgram
meta import Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Languages.Core.Statement
import all Strata.Util.ListMap

/-! A CFG body declaring a local named as a parameter: `procedure P(x : int)` whose entry block
is `init x : int := 0; assert x == 0`. The passive VC phase accepts it (its scoping checks look
only at the body's own declarations), while the CFG that checks it against its contract declares
`x` twice in the entry block, so it breaks the fourth conjunct of `CFGPre`
(`DeclsDominateReads`). -/

namespace Core.PassiveVC.ShadowTest

open Imperative

/-- The body: `entry: init x : int := 0; assert x == 0; finish`. -/
def shadowCfg : DetCFG :=
  { entry := "entry", blocks := [("entry", {
      cmds := [.cmd (.init "x" (.forAll [] .int) (.det (.intConst Core.coreLoc 0)) .empty),
        .cmd (.assert "a"
          (.eq Core.coreLoc (.fvar Core.coreLoc "x" (some .int)) (.intConst Core.coreLoc 0))
          .empty)],
      transfer := .finish .empty })] }

/-- `procedure P(x : int)` with the body `shadowCfg`. -/
def shadowP : Procedure :=
  { header := { name := "P", typeArgs := [], inputs := [("x", .int)], outputs := [] }
    spec := { preconditions := [], postconditions := [] }
    body := .cfg shadowCfg false }

/--
info: {
  var x@2 : int;
  var $__vcA_0 : bool := true;
  var $__vcR_1 : bool := $__vcA_0 && x@2 == 0;
  var $__vcF_2 : bool := true && x@2 == 0;
  if * {
    var $__vcW_3 : bool := x@2 == 0 ==> x@2 == 0;
    assume [||]: $__vcF_2;
    assume [||]: $__vcR_1;
    assert [a]: $__vcW_3;
  }
  else {}
}
-/
#guard_msgs in
#eval match obligationProc .wp [] shadowP with
  | .ok p' => match p'.body with
    | .structured ss _ => IO.println (Std.format ss)
    | _ => IO.println "not a structured body"
  | .error e => IO.println e

/-- The parameter `x`. -/
def xId : Expression.Ident := "x"

/-- The checking CFG of `shadowP` declares `x` twice on a walk from its entry. -/
example : ¬ DeclsDominateReads (verifyCFG shadowP shadowCfg) := by
  intro h
  obtain ⟨b, hb⟩ : ∃ b, (verifyCFG shadowP shadowCfg).blocks = [("entry", b)] := ⟨_, rfl⟩
  have hd : b.cmds.map Command.definedVars = [[xId], [xId], []] := by
    have hv : (verifyCFG shadowP shadowCfg).blocks.map (·.2.cmds.map Command.definedVars) =
      [[[xId], [xId], []]] := by
      simp [verifyCFG, bracketCfgSpec, shadowCfg, shadowP, endsPath, headerTypeDecls,
        oldSnapshotDecls, requiresAssumes, ensuresCmds, ProcBodyVerify.paramInits,
        ProcBodyVerify.oldInits, Statements.commands, Check.assumes, Check.asserts,
        Command.definedVars, xId, Procedure.Header.getInoutParams, getInoutParams,
        Procedure.Header.getOutputOnlyParams, ListMap.toList, ListMap.keys, CmdExt.definedVars,
        Cmd.definedVars]
    rw [hb] at hv
    exact List.singleton_inj.1 hv
  obtain ⟨c0, c1, c2, hc⟩ : ∃ c0 c1 c2, b.cmds = [c0, c1, c2] := by
    rcases hcm : b.cmds with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨_, _⟩⟩⟩⟩ <;> rw [hcm] at hd <;>
      simp at hd
    exact ⟨c0, c1, c2, rfl⟩
  rw [hc] at hd
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
  obtain ⟨-, -, hone, -⟩ := h _ (hb ▸ List.mem_cons_self) (by unfold WalkReachable; exact .refl _)
  exact hone 0 1 c0 c1 xId Nat.zero_lt_one (by simp [hc]) (by simp [hc]) (by simp [hd.1])
    (by simp [hd.2])

end Core.PassiveVC.ShadowTest
