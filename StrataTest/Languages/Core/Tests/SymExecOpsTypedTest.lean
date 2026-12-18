/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.PathExplorer.OpsTyped
meta import Strata.Languages.Core.PathExplorer.OverapproxCFG
meta import StrataTest.Languages.Core.Tests.SymExecTestSupport
import StrataDDM.Integration.Lean.HashCommands

/-! # The operator condition of the path explorer's phase theorems on a type-checked program

`symExecDeclEnv_stmtOpsOK_of_typed` derives `stmtOpsOK`, under the factory the symexec phase
explores under (`symExecDeclEnv`), from typing. On a type-checked program with a monomorphic
function, a polymorphic built-in (map select and update), a precondition and a postcondition,
the condition and its premise `stmtNoDataLits` hold of the procedure's contract-wrapped
statements, and the program meets the corollaries' other premises: no datatype declaration
(`hdt`), monomorphic functions (`hfmono`), no datatype value in a constant of the declarations'
own expressions (`hflit`), and the symexec phase in per-path mode accepts it and writes an
obligation procedure for its procedure. The CFG analogue, `symExecDeclEnv_cfgOpsOK_of_typed`,
is checked the same way on a type-checked program whose procedure has a CFG body with a
conditional jump, a nondeterministic jump and a free postcondition: its wrapped CFG
(`wrapProcCFG`) holds no datatype constant and passes `opsInstantiated`, and the phase writes an
obligation procedure for it. The phase refuses a type-checked program whose CFG has a cycle
reachable from its entry: `failedRequires` is `[.noCFGCycles]`. A statement whose condition is a
datatype constant fails `stmtNoDataLits`.
-/

meta section

namespace SymExecOpsTypedTest

open Core Core.SymExec SymExecTestSupport

/-- A type-checked program with a monomorphic function, map select and update, a precondition
    and a postcondition. -/
private def opsPgm :=
#strata
program Core;
function f(x : int) : int { int.add(x, 1) }
procedure P(x : int, m0 : Map int int, out r : int)
spec { requires [pre]: int.ge(x, 0); ensures [post]: int.gt(r, 0); }
{
  var m : Map int int := m0[0 := f(x)];
  if (int.gt(m[0], 0)) { r := m[0]; } else { r := 1; }
  assert [a]: int.gt(r, 0);
};
#end

/-- Whether the procedure `P` of `progOf pgm` has a structured body whose contract-wrapped
    statements pass `stmtNoDataLits` and `stmtOpsOK` under the factory of `symExecDeclEnv`. -/
private def opsOK (pgm : StrataDDM.Program) : Bool :=
  match progOf pgm with
  | none => false
  | some p =>
    match symExecDeclEnv VerifyOptions.default p Lambda.FactoryG.default,
        p.findProcByString? "P" with
    | some E, some q =>
      match q.body with
      | .structured body _ =>
        Imperative.Block.allSubstmts stmtNoDataLits (q.contractWrapped body) &&
          Imperative.Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory)
            (q.contractWrapped body)
      | _ => false
    | _, _ => false

#guard opsOK opsPgm

/-- The premises `hdt`, `hfmono` and `hflit` of the corollaries, decided on `progOf pgm`. -/
private def declPremises (pgm : StrataDDM.Program) : Bool × Bool × Bool :=
  match progOf pgm with
  | none => (false, false, false)
  | some p =>
    (p.decls.all (fun d => match d with | .type (.data _) _ => false | _ => true),
     p.decls.all (fun d => d.funcs.all (·.typeArgs.isEmpty)),
     p.decls.all fun d => d.ownExprs.all fun e => e.getConsts.all (!·.hasData))

#guard declPremises opsPgm == (true, true, true)

/-- Whether the symexec phase's obligation program for `progOf pgm` in per-path mode (merge mode
    `never`, the CLI's `per-path`) has an obligation procedure for `P`: a procedure named `P`
    without parameters and with a nonempty structured body (`Decl.obligationProc`). -/
private def phaseWritesOblProc (pgm : StrataDDM.Program) : Bool :=
  match (progOf pgm).map (toSymExecObligationProgram
      { VerifyOptions.default with verbose := .quiet, vcgen := .symexec .never }) with
  | some (.ok (p', _)) => p'.decls.any fun
    | .proc q _ => q.header.name.name == "P" && q.header.inputs.isEmpty &&
        q.header.outputs.isEmpty &&
        (match q.body with | .structured ss _ => !ss.isEmpty | _ => false)
    | _ => false
  | _ => false

-- The phase accepts the program and finishes the run of `P`: its output has `P`'s obligation
-- procedure.
#guard phaseWritesOblProc opsPgm

/-- A type-checked program with a monomorphic function and a procedure with a CFG body: a
    conditional jump, a nondeterministic jump, a precondition, a checked postcondition and a
    free one. -/
private def cfgPgm :=
#strata
program Core;
function f(x : int) : int { int.add(x, 1) }
procedure P(x : int, out r : int)
spec {
  requires [pre]: int.ge(x, 0);
  ensures [post]: int.gt(r, 0);
  free ensures [fr]: int.ge(r, 0);
}
cfg entry {
  entry: { branch (int.gt(x, 3)) goto a else goto b; }
  a: { r := f(x); goto c, d; }
  b: { r := 1; assert [b1]: int.gt(r, 0); return; }
  c: { assert [cr]: int.gt(r, 4); return; }
  d: { r := int.add(r, 1); return; }
};
#end

/-- Whether the procedure `P` of `progOf pgm` has a CFG body whose wrapped CFG (`wrapProcCFG`)
    has the 13 expressions of `cfgPgm`'s (the precondition and the entry jump's `true`; the guard
    of `entry`; the assignment of `a`; the assignment, the assert and the exit jump's `true` of
    `b`; the assert and the exit jump's `true` of `c`; the assignment and the exit jump's `true`
    of `d`; the checked postcondition and the free one's `true`), holds no datatype value in a
    constant and passes `opsInstantiated` under the factory of `symExecDeclEnv` (the premise and
    conclusion of `symExecDeclEnv_cfgOpsOK_of_typed`). -/
private def cfgOpsOK (pgm : StrataDDM.Program) : Bool :=
  match progOf pgm with
  | none => false
  | some p =>
    match symExecDeclEnv VerifyOptions.default p Lambda.FactoryG.default,
        p.findProcByString? "P" with
    | some E, some q =>
      match q.body with
      | .cfg g _ =>
        let es := ContextualRewrite.cfgExprs (wrapProcCFG q g)
        es.length == 13 && es.all (fun e => e.getConsts.all (!·.hasData)) &&
          es.all (opsInstantiated E.exprEnv.config.factory)
      | _ => false
    | _, _ => false

#guard cfgOpsOK cfgPgm
#guard declPremises cfgPgm == (true, true, true)
-- The phase accepts the CFG program and finishes the run of `P`: its output has `P`'s
-- obligation procedure, whose body is structured.
#guard phaseWritesOblProc cfgPgm

/-- A type-checked program whose procedure has a CFG body with a cycle reachable from its entry. -/
private def cyclicPgm :=
#strata
program Core;
procedure P(n : int, out y : int)
cfg entry {
  entry: { y := 0; goto loop; }
  loop: { branch (int.lt(y, n)) goto body else goto done; }
  body: { y := int.add(y, 1); goto loop; }
  done: { return; }
};
#end

-- The phase refuses the cyclic CFG: its one failed required fact is `noCFGCycles`, and it
-- writes no obligation procedure.
#guard (progOf cyclicPgm).map failedRequires == some [.noCFGCycles]
#guard !phaseWritesOblProc cyclicPgm

/-- An assertion whose condition is a datatype constant. -/
private def dataLitAssert : Statement :=
  Statement.assert "d"
    (.const (ExprSourceLoc.synthesized "test") (.dataConst "C" [] (.tcons "C" []) #[])) #[]

#guard !stmtNoDataLits dataLitAssert

end SymExecOpsTypedTest

end
