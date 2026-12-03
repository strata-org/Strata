/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import Strata.Transform.FunctionInlining
import StrataDDM.Integration.Lean.HashCommands

/-! # Tests for function inlining's changed bit

`functionInlining` reports whether it changed the program, computing the bit during the
traversal (`inlineFuncDefsC`, `mapProgramExprsC`) instead of comparing the output with the
input. The tests pin that the bit is exactly whether the program changed: on a program inlining
changes, on one it does not, and through every node kind; and that the flagged inliner's output
is the plain inliner's. A last test pins that a function
without `rec` cannot call itself, which `withFuncStep` relies on.
-/

open _root_.Core

namespace Strata.FunctionInliningChangedBitTests

private def m : _root_.Core.ExpressionMetadata := default

/-! ## The changed bit agrees with `prog' ≠ prog` -/

/-- `h (x : int) : int := x`. -/
private def hGood : _root_.Core.Function :=
  { name := ⟨"h", ()⟩
    inputs := [(⟨"x", ()⟩, Lambda.LMonoTy.int)]
    output := Lambda.LMonoTy.int
    body := some (.fvar m ⟨"x", ()⟩ (some Lambda.LMonoTy.int)) }

private def hCall : Lambda.LExpr _root_.Core.CoreLParams.mono :=
  .app m (.op m ⟨"h", ()⟩ (some (Lambda.LMonoTy.arrow .int .int))) (.const m (.intConst 1))

/-- A program inlining changes: `h(1) == 1` becomes `1 == 1`. -/
private def changedProgram : _root_.Core.Program :=
  { decls := [.func hGood default,
      .lemma { name := "h_one", e := .eq m hCall (.const m (.intConst 1)) } default] }

/-- A program inlining does not change: no call of a function with a body. -/
private def oneEqOne : Lambda.LExpr _root_.Core.CoreLParams.mono :=
  .eq m (.const m (.intConst 1)) (.const m (.intConst 1))

private def unchangedProgram : _root_.Core.Program :=
  { decls := [.lemma { name := "one", e := oneEqOne } default] }

/-- The inliner's output on `p` and its changed bit. -/
private def inlined (p : _root_.Core.Program) : _root_.Core.Program × Bool :=
  let F := FunctionInlining.withProgramFuncs _root_.Core.Factory p
  FunctionInlining.mapProgramExprsC (fun e => Strata.inlineFuncDefsC F 1000000 e) p

#guard (inlined changedProgram).2 && (inlined changedProgram).1 != changedProgram
#guard !(inlined unchangedProgram).2 && (inlined unchangedProgram).1 == unchangedProgram

/-! The changed bit is carried through every node kind: a call inlined under an `ite`, an
abstraction, a quantifier's trigger and its body is replaced, and reported. -/

private def one : Lambda.LExpr _root_.Core.CoreLParams.mono := .const m (.intConst 1)
private def tt : Lambda.LExpr _root_.Core.CoreLParams.mono := .const m (.boolConst true)

/-- `e` inlined with the factory of `changedProgram`, and its changed bit. -/
private def inlinedExpr (e : Lambda.LExpr _root_.Core.CoreLParams.mono) :
    Lambda.LExpr _root_.Core.CoreLParams.mono × Bool :=
  Strata.inlineFuncDefsC (FunctionInlining.withProgramFuncs _root_.Core.Factory changedProgram)
    1000000 e

#guard inlinedExpr (.ite m tt hCall (.const m (.intConst 0))) ==
  (.ite m tt one (.const m (.intConst 0)), true)
#guard inlinedExpr (.abs m "y" (some .int) hCall) == (.abs m "y" (some .int) one, true)
#guard inlinedExpr (.quant m .all "y" (some .int) (.eq m hCall hCall) (.eq m hCall (.bvar m 0))) ==
  (.quant m .all "y" (some .int) (.eq m one one) (.eq m one (.bvar m 0)), true)
#guard inlinedExpr (.quant m .all "y" (some .int) tt (.eq m (.bvar m 0) (.bvar m 0))) ==
  (.quant m .all "y" (some .int) tt (.eq m (.bvar m 0) (.bvar m 0)), false)

/-! The flagged inliner's output is the plain inliner's (`inlineFuncDefs`), on each of those
expressions and on a nested call that re-inlining unfolds: the two traversals inline alike. -/

/-- `e` inlined by the plain inliner with the same factory. -/
private def plainInlined (e : Lambda.LExpr _root_.Core.CoreLParams.mono) :
    Lambda.LExpr _root_.Core.CoreLParams.mono :=
  Strata.inlineFuncDefs (FunctionInlining.withProgramFuncs _root_.Core.Factory changedProgram) id e

private def hNested : Lambda.LExpr _root_.Core.CoreLParams.mono :=
  .app m (.op m ⟨"h", ()⟩ (some (Lambda.LMonoTy.arrow .int .int))) hCall

#guard [Lambda.LExpr.ite m tt hCall (.const m (.intConst 0)), .abs m "y" (some .int) hCall,
    .quant m .all "y" (some .int) (.eq m hCall hCall) (.eq m hCall (.bvar m 0)),
    .quant m .all "y" (some .int) tt (.eq m (.bvar m 0) (.bvar m 0)), hNested, one].all
  fun e => (inlinedExpr e).1 == plainInlined e

/-! ## A function without `rec` cannot call itself

`withFuncStep` skips a recursive function, and `noRecursiveFunctions` reads recursion off the
`rec function` declaration kind alone. Both rely on a plain function not naming itself in its
body: the parser rejects it, its own name not being in scope there, and so does type checking
for a program built directly. -/

/-- error: Unknown variable f -/
#guard_msgs in
private def selfCallPgm : StrataDDM.Program :=
#strata
program Core;
function f(x : int) : int { f(x) }
#end

/-- `f (x : int) : int := f(x)`, built directly. -/
private def fSelf : _root_.Core.Function :=
  { name := ⟨"f", ()⟩
    inputs := [(⟨"x", ()⟩, Lambda.LMonoTy.int)]
    output := Lambda.LMonoTy.int
    body := some (.app m (.op m ⟨"f", ()⟩ none) (.fvar m ⟨"x", ()⟩ none)) }

#guard !fSelf.toLFunc.isRecursive
#guard match _root_.Core.typeCheck _root_.Core.VerifyOptions.quiet
    { decls := [.func fSelf default] } with
  | .ok _ => false
  | .error _ => true

end Strata.FunctionInliningChangedBitTests
