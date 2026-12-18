/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.Languages.Core.SymExecReplay
public meta import Strata.Languages.Core.Verifier
public meta import Strata.SimpleAPI
public meta import StrataTest.Languages.Core.Tests.LiftWorkBudgetTestUtils

/-! # Helpers shared by the symbolic-execution tests

Translating and type-checking a test program as the verifier does before VC generation
(`progOf`, `procOf`), running a procedure with the test budgets (`run`), printing obligations
(`oblLines`, `printObls`), replaying a model (`modelOf`, `replayTarget`, `replayObl`, `replayAt`),
and verifying a program (`verifyLines`, which drops an error's source range with `withoutRange`).
-/

meta section

public section

namespace SymExecTestSupport

local instance : Core.LiftWorkBudget := Core.testLiftWorkBudget

open Core Core.SymExec Lambda Imperative

/-- `pgm` translated and type-checked as the verifier does before VC generation; `none` if
    type checking fails. -/
def progOf (pgm : StrataDDM.Program) : Option Program :=
  let (prog, _) := Strata.Core.getProgram pgm
  match Core.typeCheck { VerifyOptions.default with verbose := .quiet } prog with
  | .ok prog => some prog
  | .error _ => none

/-- The procedure `name` of `progOf pgm`; `none` if type checking fails or there is no such
    procedure. -/
def procOf (pgm : StrataDDM.Program) (name : String := "P") : Option Procedure :=
  (progOf pgm).bind (·.findProcByString? name)

/-- One line per obligation: `[label] under [definitions, then path condition, each oldest
    first]  check: condition`, in Core's text; a definition reads `s := v`. -/
def oblLines (os : List Obl) : String :=
  "\n".intercalate <| os.map fun o =>
    let defs := o.defs.reverse.map fun d => s!"{Std.format d.sym} := {Std.format d.value}"
    s!"[{o.label}] under {defs ++ (pcExprs o.pc).reverse.map (toString <| Std.format ·)}  " ++
      s!"check: {Std.format o.cond}"

/-- A model giving each symbol listed in `bs` (by its name after the default prefix) its paired
    `int` value. -/
def modelOf (bs : List (String × Int)) : CoreIdent → Option Expression.Expr := fun x =>
  (bs.find? fun (n, _) => x.name == defaultSymPrefix ++ n).map fun (_, v) => .intConst valueLoc v

/-- The stop hook of `replayObl`: `enforceInterrupt`, plus a stop at an occurrence of the
    target check (by label and metadata) whose condition does not evaluate to a Boolean
    literal, so replay cannot tell whether the check fails there (for example, it reads a
    function with no body). -/
def replayInterrupt (target : AssertId Expression) (fuel : Nat) :
    IEvent Expression → Option StopReason := fun ev =>
  match ev with
  | .assert arg | .check arg | .cover arg =>
    if target.label == arg.label && decide (target.md = arg.metadata) then
      match InterpLang.boundedEval (P := Expression) fuel arg.factory arg.store arg.expr with
      | some v => if (InterpLang.boolLit? v).isSome then enforceInterrupt target fuel ev
                  else some .expressionWasNotBoolean
      | none => some .expressionDidNotEvaluate
    else enforceInterrupt target fuel ev
  | _ => enforceInterrupt target fuel ev

/-- The id of the check obligation `o` of run `r` stands for, among the checks of the statements
    or the CFG the run executed: the one check with `o`'s label and metadata up to the
    message-only fields (`ObligationIds.uniqueUpTo`, `AssertId.eraseMessageOnly`), and otherwise
    `o`'s own id. The verifier marks an obligation as the only one of its check
    (`markOnlyObls`) but not the statements the run executed, and only when no other check of
    the program has the same id up to those fields, so the id is the statement's either
    way. -/
def replayTarget (r : Result) (o : Obl) : AssertId Expression :=
  let ids := match r.graph with
    | none => ObligationIds.stmtsObls r.stmts
    | some g => ObligationIds.cfgObls g
  (ObligationIds.uniqueUpTo (·.eraseMessageOnly) ids ⟨o.label, o.md⟩).getD ⟨o.label, o.md⟩

/-- Replay a model of obligation `o` of run `r` (of a procedure, under the run-time factory
    `F`), through the statements or the CFG the run executed, from the start the model gives
    (`CompletedModel.seedW` of the model completed by `o`'s definitions, `completedModelW`, from
    the default work budget), and give its verdict:

    * `genuine` if the run reaches the check and the check fails;
    * `spurious` if the run reaches the check and the check passes;
    * `cantValidate` if replay cannot decide (for example, the model violates an assumption, or
      the check's condition does not evaluate: `replayInterrupt`).

    `none` if a formal's symbol has neither a model value nor a default, or a merge guard on the
    path does not evaluate to a Boolean under the model. The check is identified exactly, by the
    id of the statement it stands for (`replayTarget`). -/
def replayObl (F : Lambda.Factory CoreLParams) (r : Result) (o : Obl)
    (model : CoreIdent → Option Expression.Expr) (fuel : Nat := 10000) :
    Option (CEValidationVerdict StopReason) := do
  let (pv, oracle?) := (do (← completedModelW F o model fuel).seedW F r o fuel).run'
    Core.defaultLiftWorkBudget
  let vals ← pv.mapM fun (x, v) => v.map (x, ·)
  let oracle ← oracle?
  let σ : RStore Expression := fun y => (vals.find? (·.1 == y)).map (·.2)
  let env : IEnv Expression := { store := .ofStore σ, factory := F }
  let target := replayTarget r o
  let config : ReplayCfg Expression :=
    { oracleConfig := .strict, interruptOn := replayInterrupt target fuel }
  let run : ReplayM Expression (IConfig Expression Command) := match r.graph with
    | none => runCoreInterp (m := ReplayM Expression) (fun _ => none) fuel (.stmts r.stmts env)
    | some g =>
      (fun c => .terminal c.env) <$>
        runCoreInterpCFG (m := ReplayM Expression) (fun _ => none) fuel (.atBlock g g.entry env)
  return (runReplay run config (assertFailureHalt target fuel) oracle).1

/-- Run `p` under merge policy `pol` and configuration `cfg`, with at most 10000 steps in total
    and `fuel` per path; `none` if there is no procedure. -/
def run (p : Option Procedure) (pol : MergePolicy := .never) (cfg : ExploreCfg := {})
    (fuel : Nat := 1000) : Option Result :=
  p.map (exploreProc cfg 10000 fuel Core.Factory · (pol := pol))

/-- Print the obligations of `r` (`oblLines`), or `no result`. -/
def printObls (r : Option Result) : IO Unit :=
  IO.println <| match r with
    | some r => oblLines r.obligations
    | none => "no result"

/-- The verdict of replaying the model `modelOf bs` for the `i`-th obligation of `run p pol`. -/
def replayAt (p : Option Procedure) (pol : MergePolicy) (i : Nat) (bs : List (String × Int)) :
    Option (CEValidationVerdict StopReason) :=
  (run p pol).bind fun r => r.obligations[i]? >>= fun o => replayObl Core.Factory r o (modelOf bs)

/-- An error message without its leading source range `(start-end) `, which moves with every
    edit above the program. -/
def withoutRange (msg : String) : String :=
  match msg.splitOn ") " with
  | r :: rest => if r.startsWith "(" && !rest.isEmpty then ") ".intercalate rest else msg
  | [] => msg

/-- One line per result of verifying `prog` under `opts`: the label, then `formatOutcome`; or
    the error, without its source range. -/
def verifyLines (prog : Program) (opts : VerifyOptions) : IO String := do
  try
    let rs ← EIO.toIO (fun e => IO.Error.userError (toString e))
      (Strata.Core.verifyProgram prog opts)
    return "\n".intercalate (rs.toList.map fun r => s!"{r.obligation.label}: {r.formatOutcome}")
  catch e => return s!"error: {withoutRange (toString e)}"

end SymExecTestSupport

end

end
