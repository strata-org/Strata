/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import Strata.Languages.Core.DDMTransform.Translate
import Strata.Transform.SplitBlocksCorrect
import StrataDDM.Integration.Lean.HashCommands

/-! # Splitting procedure blocks and recursive function blocks

Each line below lists a declaration of a program: its kind, its names, its procedure block tag
and, for functions, whether each is marked recursive. -/

open Strata

private def translate (pgm : StrataDDM.Program) : _root_.Core.Program :=
  (TransM.run Inhabited.default (translateProgram pgm)).fst

private def summary (p : _root_.Core.Program) : IO Unit :=
  for d in p.decls do
    IO.println
      s!"{repr d.kind} {d.names.map (·.name)} {d.procBlockTag?} {d.funcs.map (·.isRecursive)}"

/-! ## Procedure blocks -/

private def procPgm : StrataDDM.Program :=
#strata
program Core;
rec procedure A(out r : int) { r := 1; }
procedure B(out r : int) { r := 2; };
rec procedure Ping(n : int, out r : int)
{
  if (int.gt(n, 0)) { call Pong(int.sub(n, 1), out r); } else { r := 0; }
}
procedure Pong(n : int, out r : int)
{
  if (int.gt(n, 0)) { call Ping(int.sub(n, 1), out r); } else { r := 1; }
};
rec procedure X(n : int, out r : int)
{
  if (int.gt(n, 0)) { call Y(int.sub(n, 1), out r); } else { call Z(out r); }
}
procedure Y(n : int, out r : int)
{
  if (int.gt(n, 0)) { call X(int.sub(n, 1), out r); } else { r := 1; }
}
procedure Z(out r : int) { r := 3; };
#end

/-- info: Core.DeclKind.proc [A] (some A) []
Core.DeclKind.proc [B] (some A) []
Core.DeclKind.proc [Ping] (some Ping) []
Core.DeclKind.proc [Pong] (some Ping) []
Core.DeclKind.proc [X] (some X) []
Core.DeclKind.proc [Y] (some X) []
Core.DeclKind.proc [Z] (some X) [] -/
#guard_msgs in
#eval summary (translate procPgm)

/-! The two independent procedures `A` and `B` become procedures outside any block; `Ping`
and `Pong` call each other and stay one block; `X` and `Y` call each other and `X` calls `Z`, so
`Z` comes first, outside any block, followed by the block of `X` and `Y`. -/

/-- info: Core.DeclKind.proc [A] none []
Core.DeclKind.proc [B] none []
Core.DeclKind.proc [Ping] (some Ping) []
Core.DeclKind.proc [Pong] (some Ping) []
Core.DeclKind.proc [Z] none []
Core.DeclKind.proc [X] (some X) []
Core.DeclKind.proc [Y] (some X) [] -/
#guard_msgs in
#eval summary (translate procPgm).splitProcBlocks

/-! ## Recursive function blocks -/

private def funcPgm : StrataDDM.Program :=
#strata
program Core;
rec function g (x : int) : int decreases 1 { int.safeDiv(1, int.add(f(x), 1)) }
function f (x : int) : int decreases 0 { 0 };
axiom [gf]: forall x : int :: g(x) == int.safeDiv(1, int.add(f(x), 1));
#end

/-! `g` calls `f` and `f` calls nothing, so the block splits into the plain function `f`,
then the plain function `g`; the axiom stays after `g`. -/

/-- info: Core.DeclKind.recFuncBlock [g, f] none [true, true]
Core.DeclKind.ax [gf] none []
---
Core.DeclKind.func [f] none [false]
Core.DeclKind.func [g] none [false]
Core.DeclKind.ax [gf] none [] -/
#guard_msgs in
#eval do
  summary (translate funcPgm)
  IO.println "---"
  summary (translate funcPgm).splitFuncBlocks

/-! ## Verdicts before and after splitting a function block

The well-formedness lemma of a function in a `rec` block holds for every function in place of
the block's members (`Lemma.forallAbstractingCalls`). In the block, the lemma for the
precondition of `int.safeDiv` in `g` quantifies over `f`, and is false (take `f` returning
`-1`). After the split, `f` is declared before `g` and is not in `g`'s block, so the lemma uses
`f`'s definition and is proved. -/

private def fgPgm : StrataDDM.Program :=
#strata
program Core;
rec function f (x : int) : int decreases 0 { 0 }
function g (x : int) : int decreases 1 { int.safeDiv(1, int.add(f(x), 1)) };
#end

private def verdicts (p : _root_.Core.Program) : IO Unit := do
  match ← (Strata.Core.verifyProgram p _root_.Core.VerifyOptions.quiet).toBaseIO with
  | .ok rs => for r in rs do IO.println s!"{r.obligation.label} {r.formatOutcome}"
  | .error e => IO.println s!"error: {e}"

/-- info: g_terminates_0 ✅ pass
g_terminates_1 ✅ pass
g_body_calls_Int.SafeDiv_0 ❌ fail -/
#guard_msgs in
#eval verdicts (translate fgPgm)

/-- info: g_body_calls_Int.SafeDiv_0 ✅ pass -/
#guard_msgs in
#eval verdicts (translate fgPgm).splitFuncBlocks

/-! The verifier splits the blocks itself under the option `splitFuncBlocks`
(`--split-func-blocks`), which is off by default. -/

private def verdictsWith (p : _root_.Core.Program) (split : Bool) : IO Unit := do
  let options := { _root_.Core.VerifyOptions.quiet with splitFuncBlocks := split }
  match ← (Strata.Core.verifyProgram p options).toBaseIO with
  | .ok rs => for r in rs do IO.println s!"{r.obligation.label} {r.formatOutcome}"
  | .error e => IO.println s!"error: {e}"

/--
info: without:
g_terminates_0 ✅ pass
g_terminates_1 ✅ pass
g_body_calls_Int.SafeDiv_0 ❌ fail
with:
g_body_calls_Int.SafeDiv_0 ✅ pass
-/
#guard_msgs in
#eval do
  IO.println "without:"
  verdictsWith (translate fgPgm) false
  IO.println "with:"
  verdictsWith (translate fgPgm) true

/-! ## The theorems rest on the standard axioms only -/

/-- info: 'Core.SplitBlocks.splitProcBlocks_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SplitBlocks.splitProcBlocks_correct

/-- info: 'Core.SplitBlocks.splitFuncBlocks_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SplitBlocks.splitFuncBlocks_correct
