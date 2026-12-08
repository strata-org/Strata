/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Util.ExceptProps
public import Strata.Languages.Core.Counterexample.ValuationToRunDrive
public import Strata.Languages.Core.InterpreterCallFree
public import Strata.Languages.Core.PipelineUnitChain
public import Strata.Languages.Core.PipelinePhaseUnits
public import Strata.Languages.Core.Counterexample.BackLinkPhases
import all Strata.Languages.Core.InterpreterReplay
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterReplay
import all Strata.Languages.Core.Counterexample.ValuationToRunDrive
import all Strata.Languages.Core.Counterexample.ValuationToRunSupport
import all Strata.Languages.Core.StmtCallFree
import all Strata.Languages.Core.InterpreterCallFree
import all Strata.Languages.Core.ObligationExtraction
import all Strata.Languages.Core.ObligationExtractionProps
import all Strata.Languages.Core.PipelineUnitChain
import all Strata.Languages.Core.PipelinePhaseUnits
import Strata.Languages.Core.PipelinePhaseUnitsProps
import Strata.Languages.Core.PipelineUnitChainProps
import Strata.Languages.Core.ProgramProps
import Strata.DL.Imperative.Counterexample.Tactics

open Imperative.StmtLift hiding CexValidity

/-! # The producer's outcome for an extracted obligation is valid at its procedure body

The obligation programs the verifier extracts from are call-free, and replay of call-free code
does not depend on the callee environment `π` (`runCoreInterp_callFree`). Every linked
obligation comes from a procedure body. So the `(b)→(a)`
producer's outcome for an extracted obligation is valid at the body of its procedure under every
`π`.

Key theorems:
- `reconstructAssertionFromCexValuation_valid_bodyOf_of_cex`: the `(b)→(a)` producer's outcome for
  an extracted obligation is valid at the body of its procedure, for any `π`, for a given valid
  counterexample.
-/

namespace Core

open Imperative

public section

variable {d : Nat}

/-! ## Consequences for the validity predicates and the producer -/

/-- Replaying a candidate whose configuration is call-free gives the same result under
    every `π`. -/
private theorem replayCandidate_callFree (π π' : String → Option Procedure)
    (target : AssertId Expression)
    (defaults : @Lambda.Factory CoreLParams → RStore Expression → Expression.Ty → Option
        Expression.Expr)
    (candidate : CexCandidateA Expression Command) (fuel : Nat)
    (h : CfgCallFree candidate.cfg = true) :
    replayCandidate π target defaults candidate fuel =
      replayCandidate π' target defaults candidate fuel := by
  simp only [replayCandidate,
    runCoreInterp_callFree π π' _ candidate.cfg
      h]

/-- A counterexample whose configuration is call-free is genuine and feasible under `π`
    exactly when it is under `π'`. -/
private theorem genuineFeasible_callFree (π π' : String → Option Procedure)
    (target : AssertId Expression)
    (fuel : Nat) (c : CexA Expression Command) (h : CfgCallFree c.cfg = true) :
    genuineFeasible π target fuel c ↔ genuineFeasible π' target fuel c := by
  simp only [genuineFeasible, Calls.genuineFeasible, Calls.genuine, Calls.replayWith,
    runCoreInterp_callFree π π' _ c.cfg h]

/-- Validity of an outcome whose claim (if any) is call-free (`ValidOutcome`: the head of
    its chain, if any, is at the top of `stmts`, every chain element is well-formed, and
    its claim, if any, is genuine and feasible) does not depend on `π`. -/
private theorem validOutcome_callFree {π π' : String → Option Procedure}
    {target : AssertId Expression}
    {stmts : List (Stmt Expression Command)} {o : BackLinkOutcome Expression Command}
    (hcf : ∀ c f, o.claim = some (c, f) → CfgCallFree c.cfg = true)
    (hv : ValidOutcome π' target stmts o) : ValidOutcome π target stmts o :=
  let ⟨hhead, hclaim, hwf⟩ := hv
  ⟨hhead, fun c f hc => ⟨(genuineFeasible_callFree _ _ _ _ _ (hcf c f hc)).2 (hclaim c f hc).1,
    (hclaim c f hc).2⟩, hwf⟩

/-- The `(b)→(a)` producer computes the same outcome under every `π` on a call-free
    obligation program. -/
private theorem reconstructAssertionFromCexValuation_callFree
    (factory : @Lambda.Factory CoreLParams)
    (unit : PassiveUnit) (obligation : ProofObligation Expression)
    (link : ObligationExtraction.ExtractBackLink) (π π' : String → Option Procedure)
    (defaultFuel : Nat) (cex : CexValuation) (h : StmtsCallFree link.entryStatements = true) :
    reconstructAssertionFromCexValuation factory unit obligation link π defaultFuel cex =
      reconstructAssertionFromCexValuation factory unit obligation link π' defaultFuel cex := by
  simp [reconstructAssertionFromCexValuation, ObligationExtraction.ExtractBackLink.liftCexValuation,
    replayCandidate_callFree π π', CfgCallFree, h]

/-- Every claim the producer makes is a configuration that starts the obligation
    program's entry statements, under some environment. -/
private theorem reconstructAssertionFromCexValuation_claim_cfg
    (factory : @Lambda.Factory CoreLParams)
    (unit : PassiveUnit) (obligation : ProofObligation Expression)
    (link : ObligationExtraction.ExtractBackLink) (π : String → Option Procedure)
    (defaultFuel : Nat) (cex : CexValuation) (c : CexA Expression Command) (f : Nat)
    (hc : (reconstructAssertionFromCexValuation factory unit obligation link π defaultFuel
      cex).claim = some (c, f)) :
    ∃ env, c.cfg = .stmts link.entryStatements env := by
  have hcfg := @replayCandidate_cfg
  unfold reconstructAssertionFromCexValuation at hc
  split at hc <;>
    simp only [ObligationExtraction.ExtractBackLink.liftCexValuation, CexLift.Outcome.empty,
      reduceCtorEq] at hc <;>
    (repeat' split at hc) <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hc <;>
    grind

/-- **The producer's validity at any callee environment, for one counterexample.**  On a
    call-free obligation program, the producer's outcome for a valid counterexample
    (`CexValuationValid`: its fuel, when present, is one at which the bounded check finds the
    valuation violating the obligation), run with any callee environment `π`, is
    `ValidOutcome` at `π`.  The model-adequacy premises are about this counterexample
    only. -/
private theorem reconstructAssertionFromCexValuation_valid_callFree_of_cex
    (factory : @Lambda.Factory CoreLParams)
    (obligation : ProofObligation Expression)
    (link : ObligationExtraction.ExtractBackLink) (π : String → Option Procedure)
    (defaultFuel : Nat)
    (hcf : StmtsCallFree link.entryStatements = true)
    (hWF : Lambda.FactoryWF factory)
    (hCB : Lambda.Factory.ConstrsNotBool factory)
    (cex : CexValuation) (hcex : CexValuationValid factory obligation cex)
    (H_modelBinds : ∀ fb, cex.fuel = some fb → ModelBinds link obligation factory cex.valuation)
    (H_scoped : ∀ fb env oracle, cex.fuel = some fb →
      valuationToEnv factory (PassiveUnit.forObligation link obligation) obligation link
          cex.valuation = .ok (env, oracle) →
      WellScopedObl env.store.get link.entryStatements)
    (H_H2 : ∃ pc0 arr, RootPc pc0 ∧
      ObligationExtraction.extractLinkedFromStatements pc0 link.entryStatements = .ok arr ∧
      (obligation, link) ∈ arr.toList) :
    ValidOutcome π { label := obligation.label, md := obligation.metadata }
      link.entryStatements
      (reconstructAssertionFromCexValuation factory (PassiveUnit.forObligation link obligation)
        obligation link π defaultFuel cex) := by
  rw [reconstructAssertionFromCexValuation_callFree _ _ _ _ π (fun _ => none) _ _ hcf]
  refine validOutcome_callFree (fun c f hc => ?_)
    (reconstructAssertionFromCexValuation_valid_of_cex _ _ _ _ hWF hCB _ hcex H_modelBinds
      H_scoped H_H2)
  obtain ⟨_, henv⟩ := reconstructAssertionFromCexValuation_claim_cfg _ _ _ _ _ _ _ c f hc
  rw [henv]
  exact hcf

/-- **The producer at the bottom of the pipeline, for one counterexample.**  Let `p` be the
    obligation program the verifier extracts from, and
    `(obligation, link)` a linked obligation extracted from it.  Then `procNameOfBody?` names a
    procedure `n` of `p` (the first whose body is the link's entry, where the verifier's lift
    starts), and if `n` is the only procedure of its name, its body is the link's entry and the
    `(b)→(a)` producer's outcome for the valid counterexample `cex` (`CexValuationValid`), run with
    any callee environment `π`, is `ValidOutcome` at `π` and at that body. The model-adequacy
    premises are about `cex` only. -/
theorem reconstructAssertionFromCexValuation_valid_bodyOf_of_cex
    (factory : @Lambda.Factory CoreLParams) (p : Program)
    (arr : Array ObligationExtraction.LinkedObligation)
    (hext : ObligationExtraction.extractLinkedObligations p = .ok arr)
    (obligation : ProofObligation Expression) (link : ObligationExtraction.ExtractBackLink)
    (hmem : (obligation, link) ∈ arr.toList)
    (π : String → Option Procedure) (defaultFuel : Nat)
    (hWF : Lambda.FactoryWF factory)
    (hCB : Lambda.Factory.ConstrsNotBool factory)
    (cex : CexValuation) (hcex : CexValuationValid factory obligation cex)
    (H_modelBinds : ∀ fb, cex.fuel = some fb → ModelBinds link obligation factory cex.valuation)
    (H_scoped : ∀ fb env oracle, cex.fuel = some fb →
      valuationToEnv factory (PassiveUnit.forObligation link obligation) obligation link
          cex.valuation = .ok (env, oracle) →
      WellScopedObl env.store.get link.entryStatements) :
    ∃ n, p.procNameOfBody? link.entryStatements = some n ∧
      ((p.decls.filter (Decl.isProcNamed n)).length ≤ 1 →
        p.bodyOf n = link.entryStatements ∧
        ValidOutcome π { label := obligation.label, md := obligation.metadata }
          (p.bodyOf n)
          (reconstructAssertionFromCexValuation factory (PassiveUnit.forObligation link obligation)
            obligation link π defaultFuel cex)) := by
  grind [cel_linkedProv, Program.procNameOfBody?_of_mem,
    Program.bodyOf_of_mem, reconstructAssertionFromCexValuation_valid_callFree_of_cex]

end -- public section

end Core
