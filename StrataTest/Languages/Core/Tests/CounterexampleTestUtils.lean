/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.Languages.Core.Counterexample.BackLinkChainReplay
public meta import Strata.Languages.Core.Verifier

open Imperative.StmtLift hiding CexValidity

/-! # Shared fixtures for the counterexample back-link tests

Term fixtures and outcome summarizers used by `ChainReplayTest`, `CallElimSlicingTest`,
`CounterexampleExtractionTest`, `ExactBackLinkTest` and `LoopElimSlicingTest`, and the term
fixtures, target renderings and verifier options used by `GeneratedObligationTargetTest`,
`LoopVCTargetTest` and `ContractUnitWPTest`. Each test keeps its own store builder `env`, whose
shape differs per test. -/

meta section

public section

namespace Core.CexTestUtils

open Core _root_.Lambda Imperative

/-- An integer literal. -/
def int (n : Int) : Expression.Expr := .intConst default n

/-- Empty metadata. -/
def md : MetaData Expression := #[]

/-- The Core identifier `name`. -/
def ident (name : String) : CoreIdent := ⟨name, ()⟩

/-- An `int`-annotated variable. -/
def v (n : String) : Expression.Expr := .fvar default (ident n) (some .int)

/-- The assignment `x := e`, with metadata `m` (empty by default). -/
def setS (x : String) (e : Expression.Expr) (m : MetaData Expression := md) : Statement :=
  .cmd (.cmd (.set (ident x) (.det e) m))

/-- `x + 1`. -/
def plus1 (x : String) : Expression.Expr :=
  .app default (.app default intAddOp (v x)) (int 1)

/-- `opts` with SARIF output on and the mode `opts` names (`advisory` when it names `off`), so
    that a run lifts as it reports and records the reconstruction. -/
def recordingReconstruction (opts : VerifyOptions) : VerifyOptions :=
  { opts with outputSarif := true,
              celMode := if opts.celMode == .off then .advisory else opts.celMode }

/-- The statements of a `.stmts` configuration. -/
def stmtsOf : IConfig Expression Command → Option (List Statement)
  | .stmts ss _ => some ss
  | _ => none

/-- The outcome with the slices `slices` and the claim `claim`: confirmed when there is one,
    and otherwise unconfirmed as not genuine. -/
def outcomeOf (slices : List (CexA Expression Command))
    (claim : Option (CexA Expression Command × Nat)) : BackLinkOutcome Expression Command :=
  ⟨slices, match claim with
    | some (c, f) => .confirmed c f
    | none => .unconfirmed .notGenuine⟩

/-- An outcome's slice statements and its claim's statements, fuel and oracle. -/
def summary (o : BackLinkOutcome Expression Command) :
    List (Option (List Statement)) ×
      Option (Option (List Statement) × Nat × List Expression.Expr) :=
  (o.slices.map (stmtsOf ·.cfg), o.claim.get?.map fun (c, f) => (stmtsOf c.cfg, f, c.oracle))

/-- The value of variable `x` in a configuration's store. -/
def valueOf (c : IConfig Expression Command) (x : String) : Option Expression.Expr :=
  c.getEnv.store.get ⟨x, ()⟩

/-- A default-value provider that supplies no value. -/
def noDefaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty →
    Option Expression.Expr := fun _ _ _ => none

/-- The empty procedure table. -/
def noPi : String → Option Procedure := fun _ => none

/-- A one-line rendering of a target. -/
def describeTarget : Core.Target → String
  | .assert a => s!"assert {a.label}"
  | .loopVC id => s!"loopVC {repr id.kind}"
  | .atPoint _ => "atPoint"
  | .declCheck id => s!"declCheck {id.decl} {repr id.kind}"

/-- Prints, for each label, the target the first assertion with that label in the pipeline's
    output names at the top of the `--vcgen symbolic` pipeline run on `corePgm`. -/
def upstreamTargets (corePgm : Core.Program) (labels : List String) : IO Unit := do
  let pipeline ← match Core.coreValidatedPipeline
      (options := { Core.VerifyOptions.quiet with vcgen := .symbolic }) with
    | .ok pipeline => pure pipeline.phases
    | .error error => throw (IO.userError error)
  let (out, _, links) ← EIO.toIO (fun _ => IO.Error.userError "transform failed")
    (Core.runTransformsWithBackLinks corePgm pipeline
      (initState := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }))
  -- The links under the default budget: these tests read their targets and units only.
  let links := links ⟨Core.defaultLiftWorkBudget⟩
  for label in labels do
    let md := ((Core.ObligationIds.programObls out).find? (·.label == label)).elim .empty (·.md)
    let t : Core.Target := .assert { label := label, md := md }
    IO.println s!"{label} -> {describeTarget (Core.runtimeState t none links).1}"

end Core.CexTestUtils

end -- public section

end -- meta section
