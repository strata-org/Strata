/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Transform.PassiveVCOverapproxSpec
meta import Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Transform.PassiveVCOverapproxSpec
import all Strata.Languages.Core.Statement
import all Strata.Util.ListMap
import all Strata.Transform.ProcBodyVerify
import all Strata.Transform.PassiveVCGenCoreProgram

/-! Why the CFG theorem's target language is `coreBlockTerminalExits`: the CFG language
`EventLang.cfgE` reads every exit as termination, so a terminating CFG run reaches its
`exitingCfg l` for every label `l`. For `procedure P()` with the body `entry: finish`, the
obligation procedure's body is empty; the empty list never reaches `EventLang.coreBlock`'s
`exitingCfg l`, so the exiting clause of `OverapproximatesTraces2UptoWhen` fails over
`coreBlock`, while it reaches `coreBlockTerminalExits`'s `exitingCfg l` (its terminal
configuration). -/

namespace Core.PassiveVC.ExitTest
open Imperative Core.Logic

/-- The body: one block, no commands, `finish`. -/
def trivCfg : DetCFG :=
  { entry := "entry", blocks := [("entry", { cmds := [], transfer := .finish .empty })] }

/-- `procedure P()` with the body `trivCfg`. -/
def trivP : Procedure :=
  { header := { name := "P", typeArgs := [], inputs := [], outputs := [] }
    spec := { preconditions := [], postconditions := [] }
    body := .cfg trivCfg false }

#guard match obligationProc .wp [] trivP with
  | .ok p' => match p'.body with | .structured [] false => true | _ => false
  | .error _ => false

#guard match obligationProc .sp [] trivP with
  | .ok p' => match p'.body with | .structured [] false => true | _ => false
  | .error _ => false

/-- The checking CFG of `trivP` is its body. -/
example : verifyCFG trivP trivCfg = trivCfg := by
  simp [verifyCFG, bracketCfgSpec, trivCfg, trivP, endsPath, headerTypeDecls, oldSnapshotDecls,
    requiresAssumes, ensuresCmds, ProcBodyVerify.paramInits, ProcBodyVerify.oldInits,
    Statements.commands, Check.assumes, Check.asserts, Procedure.Header.getInoutParams,
    getInoutParams, Procedure.Header.getOutputOnlyParams, ListMap.toList]

/-- The source reaches its exiting configuration at any label, with the empty trace. -/
example (π : String → Option Procedure) (ρ : Imperative.Env Expression) (l : String) :
    (EventLang.coreCFG π).traceStar ((EventLang.coreCFG π).stmtCfg trivCfg ρ) []
      ((EventLang.coreCFG π).exitingCfg l ρ) := by
  have h1 : StepCFGE Expression (EvalCommandE π) (.atBlock trivCfg trivCfg.entry ρ) []
      (.inBlock trivCfg "entry" [] (.finish .empty) ρ) :=
    StepCFGStateE.fetch (fr := trivCfg) (t := "entry")
      (b := { cmds := [], transfer := .finish .empty }) rfl
  exact ReflTransTrace.step _ [] _ [] _ h1 (ReflTransTrace.step _ [] _ [] _ .finish (.refl _))

/-- Over `coreBlock`, the empty body never reaches an exiting configuration. -/
example (π : String → Option Procedure) (ρ ρ' : Imperative.Env Expression)
    (t : List (Event Expression)) (l : String) :
    ¬ (EventLang.coreBlock π).traceStar ((EventLang.coreBlock π).stmtCfg [] ρ) t
      ((EventLang.coreBlock π).exitingCfg l ρ') := by
  intro h
  cases h with
  | step _ _ _ _ _ hs hr =>
    cases hs
    cases hr with
    | step _ _ _ _ _ hs _ => cases hs

/-- Over `coreBlockTerminalExits`, the empty body reaches its exiting configuration. -/
example (π : String → Option Procedure) (ρ : Imperative.Env Expression) (l : String) :
    (coreBlockTerminalExits π).traceStar ((coreBlockTerminalExits π).stmtCfg [] ρ) []
      ((coreBlockTerminalExits π).exitingCfg l ρ) :=
  ReflTransTrace.step _ [] _ [] _ .step_stmts_nil (.refl _)

end Core.PassiveVC.ExitTest
