/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Languages.Cortex.CleanupHelpers

/-!
# The functions a run may evaluate

`Interp.usedFunctions` gives the same names as the round-by-round fixpoint `reference` below, on
chains of functions, a chain closed into a cycle, and a function that no run reaches; and a chain
of 3000 functions takes linear time.
-/

namespace Cortex.UsedFunctionsTest

open Lambda Cortex

/-- The fixpoint `usedFunctions` computes, one round per function, as a reference. -/
meta def reference (prog : UnorderedProgram) : List String :=
  let step (fs : List String) : List String :=
    (fs ++ (prog.functions.filter (fs.contains ·.name.name)).flatMap fun f =>
      (f.toFunc.exprs.map LocExpr.ofCore).flatMap ProgramNames.opsOfExpr).eraseDups
  (List.range prog.functions.length).foldl (fun fs _ => step fs)
    (ProgramNames.usedOps { prog with functions := [] }).eraseDups

/-- `f0`, …, `f{n-1}`, where an axiom of `f i` names `f (i + 1)`, and the one of `f (n - 1)`
names `f0` when `cycle` holds; `g`, which names `f0` and which no run reaches; and an assertion
naming `f0`. -/
meta def chain (n : Nat) (cycle : Bool) : UnorderedProgram :=
  let f (i : Nat) := LowerCompositesRef.opaqueFunc s!"f{i}" [] .int
    (if i + 1 < n then [mkCall s!"f{i + 1}" [mkOp "x"]] else if cycle then [mkOp "f0"] else [])
  { composites := [], procedures := []
    globalInit := [.assert "a" (mkCall "f0" []) .empty]
    functions := LowerCompositesRef.opaqueFunc "g" [] .int [mkOp "f0"] :: (List.range n).map f }

/-- Whether `usedFunctions` and `reference` give the same names. -/
meta def agrees (prog : UnorderedProgram) : Bool :=
  let used := Interp.usedFunctions prog
  let ref := reference prog
  used.size == ref.length && ref.all used.contains

/-- info: [true, true, true, true, true, true] -/
#guard_msgs in
#eval [chain 0 false, chain 1 false, chain 1 true, chain 7 false, chain 7 true, chain 60 true].map
  agrees

-- `x` and `f0` … `f2999`, and not `g`.
/-- info: (3001, false) -/
#guard_msgs in
#eval let used := Interp.usedFunctions (chain 3000 true); (used.size, used.contains "g")

end Cortex.UsedFunctionsTest
