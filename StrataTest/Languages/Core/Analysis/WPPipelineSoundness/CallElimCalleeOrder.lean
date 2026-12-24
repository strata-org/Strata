/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Transform.CoreTransform
meta import Strata.Transform.CallElim
meta import Strata.Transform.CoreTypeCheckBody
meta import Strata.Languages.Core.InterpreterEval
meta import Strata.Languages.Core.Analysis.DeductiveVerification

/-! # Call elimination needs callees declared before their callers

`CallElimModularSound` and `CallElimInvariantSound` take `CalleesDeclaredBefore` of the input:
every procedure named like a callee is declared before the caller or in one procedure block with
it. This file shows a program without it on which call elimination turns a failing procedure
into one that holds vacuously.

In this program, `f` calls `g`, which is declared after `f` and after the function `h`; `g`
sets `r := 0` and ensures `r == h(0)`, and `f` then asserts `bad: false`. Call elimination
replaces the call by `g`'s contract, so the output `f` assumes `y == h(0)` before `bad`. Over
all the declarations, the concrete interpreter (`runCoreEvalWith`, enforcing assumptions)
finds `bad` false in the input `f` and in the output `f`. A procedure's contract is read over
the declarations before it, and `h` is not among those of `f`. There the run of the output `f`
stops at the assumption call elimination inserts, before `bad`, so the output `f` meets its
contract vacuously. The input `f` does not: Core's call rule (`EvalCmdExtE.call_sem`) runs the
body of `g` and then emits its non-free postcondition `post` as an assertion event, before the
assumption of it, and over the declarations before `f` the condition of `post` does not
evaluate, so the assertion `post` of the input `f` fails (`DenoteBasedInterp` holds a condition
only when it evaluates to `true`). The interpreter does not show that failure: at a call it only
assumes the callee's postconditions, so over the declarations before `f` it stops the input `f`
too, at that assumption. The checks below evaluate `post` as an assertion in the state `g` ends
in. Without the premise, `CallElimModularSound` is false.

The type checker rejects this program (`checkProcedureScope`: `f` calls `g`, declared later
outside a common procedure block), so the checks run on the translated program. Ordering `g`
before `f`, or putting both in one block, which must then follow `h`, puts `h` among the
declarations before `f` and removes the counterexample; on a program that type checks and whose
procedure names are distinct, `checkProcedureScope_calleesDeclaredBefore` derives the premise. -/

meta section

namespace CallElimCalleeOrderTest

open Core Core.Transform CallElim Strata

private def prog :=
#strata
program Core;
procedure f(out y : int) {
  call g(out y);
  check [bad]: false;
};
inline function h(x : int) : int { x }
procedure g(out r : int) spec { ensures [post]: (r == h(0)); } { r := 0; };
#end

private def translate (t : StrataDDM.SourcedProgram) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram t)).fst

private def elim (p : Core.Program) : Core.Program :=
  match run p callElim' with
  | .ok (_, res) => res
  | .error _ => p

-- The type checker rejects the program, so the checks below run on the translated program.
/--
info: "Procedure 'f' calls procedure 'g', which is declared later, outside a common procedure
block: place 'g' before 'f', or put both in one `rec procedure` block. A program written when calls
to later procedures were accepted can be migrated with `--migrate-decl-order`."
-/
#guard_msgs (whitespace := lax) in
#eval match Core.typeCheck .quiet (translate prog) with
  | .ok _ => "type check ok"
  | .error e => s!"{e.message}"

private def input : Core.Program := translate prog
private def output : Core.Program := elim input

/-- The body of the procedure `n` of `p`. -/
private def bodyOf (p : Core.Program) (n : String) : List Statement :=
  match p.findProcByString? n with
  | some q => match q.body with
    | .structured ss _ => ss
    | _ => []
  | none => []

/-- The run of the body of `n` of `p` with `y := 0`, over the functions `fac`, enforcing
    assumptions; `none` when it reaches no false assertion, else the label of the assertion. -/
private def failedLabel (p : Core.Program) (n : String) (fac : Lambda.Factory CoreLParams) :
    Option String :=
  let π := fun m => p.findProcByString? m
  let env : Imperative.IEnv Expression :=
    .ofStore (fun x => if x.name == "y" then some (.intConst default 0) else none) fac
  match runCoreEvalWith π { fuel := 100, assumePolicy := .enforce } 100
      (.stmts (bodyOf p n) env) with
  | (.error (.assertFailed arg), _) => some arg.label
  | _ => none

/-- Why the run of `failedLabel` stopped, if it stopped early. -/
private def haltOf (p : Core.Program) (n : String) (fac : Lambda.Factory CoreLParams) :
    String :=
  let π := fun m => p.findProcByString? m
  let env : Imperative.IEnv Expression :=
    .ofStore (fun x => if x.name == "y" then some (.intConst default 0) else none) fac
  match runCoreEvalWith π { fuel := 100, assumePolicy := .enforce } 100
      (.stmts (bodyOf p n) env) with
  | (.error e, _) => toString e
  | (.ok _, _) => "ran to the end"

-- Call elimination replaces the call by `g`'s contract, which reads `h`, declared after `f`.
/--
info: program Core;

procedure f (out y : int)
{
  var $__callElimTmp_y_0 : int := y;
  havoc y;
  assume [$__callElimAssume_post_1]: y == h(0);
  check [bad]: false;
};
inline function h (x : int) : int {
  x
}
procedure g (out r : int)
spec {
  ensures [post]: r == h(0);
  } {
  r := 0;
};
-/
#guard_msgs in
#eval IO.println (toString output)

-- `h` is not a function of the declarations before `f`, in the input and in the output.
#guard (input.factoryBeforeProcedure "f")["h"]?.isNone
#guard (output.factoryBeforeProcedure "f")["h"]?.isNone

-- Over all the declarations the input `f` and the output `f` fail `bad`.
#guard failedLabel input "f" (_root_.Core.Specification.Analysis.runtimeFactoryOf Core.Factory
  input.decls) == some "bad"
#guard failedLabel output "f" (_root_.Core.Specification.Analysis.runtimeFactoryOf Core.Factory
  output.decls) == some "bad"

-- Over the declarations before `f` the output `f` stops at the assumption, before `bad`.
/-- info: "assume ($__callElimAssume_post_1) condition did not reduce to bool" -/
#guard_msgs in
#eval haltOf output "f" (output.factoryBeforeProcedure "f")

-- The interpreter stops the input `f` there too: it assumes `g`'s postcondition at the call.
/-- info: "assert (post) condition did not reduce to bool" -/
#guard_msgs in
#eval haltOf input "f" (input.factoryBeforeProcedure "f")

/-- `g`'s postconditions, as assertions. -/
private def postAsserts (p : Core.Program) : List Statement :=
  match p.findProcByString? "g" with
  | some q => q.spec.postconditions.toList.map fun (l, c) => Statement.assert l c.expr #[]
  | none => []

/-- Why the run of `ss` from the store `r := 0`, the store `g` ends in, over `fac` stopped. -/
private def haltOfStmts (p : Core.Program) (ss : List Statement)
    (fac : Lambda.Factory CoreLParams) : String :=
  let π := fun m => p.findProcByString? m
  let env : Imperative.IEnv Expression :=
    .ofStore (fun x => if x.name == "r" then some (.intConst default 0) else none) fac
  match runCoreEvalWith π { fuel := 100, assumePolicy := .enforce } 100 (.stmts ss env) with
  | (.error e, _) => toString e
  | (.ok _, _) => "ran to the end"

-- The assertion `post` the call rule emits holds over all the declarations, and its condition
-- does not evaluate over those before `f`, where the input `f` therefore fails it.
/-- info: "ran to the end" -/
#guard_msgs in
#eval haltOfStmts input (postAsserts input)
  (_root_.Core.Specification.Analysis.runtimeFactoryOf Core.Factory input.decls)
/-- info: "assert (post) condition did not reduce to bool" -/
#guard_msgs in
#eval haltOfStmts input (postAsserts input) (input.factoryBeforeProcedure "f")

end CallElimCalleeOrderTest

end -- meta section
