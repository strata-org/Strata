/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.Compositional
public import Strata.Languages.Core.Monadic.ProcedureCorrectness
import all Strata.Languages.Core.Monadic.ProcedureCorrectness
import Strata.Languages.Core.Monadic.LeanVCGen.EvalReading

/-! # What a `valid` verdict of a lean verification mode claims

The lean verification modes certify one assertion `a` for one entry procedure `q` of a Core
program `p` by a Lean theorem: `CompCert p q a`, over the compositional run `cverifyProcedure`, or
`StepCert p q a`, over the machine run `verifyProcedure`. Both read only the occurrences of `a`
(`keepOf a`, through `chkKeep`), read by denotation over the factory declared before `q`
(`p.factoryBeforeProcedure q`), the factory of every entry environment of `q`.

The claim such a certificate supports is `LeanVerdictClaim p q a`: the verdict `valid` about `a`
is correct on every entry of `p` for `q`, with conditions read by evaluation, as
`DeductiveVerificationOnCore` reads them. On those entries it is the verdict read by denotation
over the declared factory (`leanVerdictClaim_iff_denote`). A report of `valid` verdicts whose
claims hold for every entry procedure is deductive verification of the program
(`deductiveVerificationOnCore_iff_leanVerdictClaim`).

Key definitions: `keepOf`, `entryInput`, `LeanVerdictClaim`, `CompCert`, `StepCert`.
Key theorems: `compCert_iff_stepCert`, `leanVerdictClaim_iff_denote`,
`leanVerdictClaim_of_stepCert`, `leanVerdictClaim_of_compCert`, `leanReport_sound`,
`deductiveVerificationOnCore_iff_leanVerdictClaim`.
-/

namespace Core.Monadic.LeanVCGen

open Imperative Imperative.Monadic Strata.Semantics.Monadic Strata.Logic
open Core.Specification Core.Specification.Analysis

public section

/-- The assertion events with the id of `a`. -/
@[expose] def keepOf (a : Imperative.AssertId Expression) : Imperative.EventArg Expression → Prop :=
  fun c => c.label = a.label ∧ c.metadata = a.md

/-- The input with the single entry procedure `q`. -/
@[expose] def entryInput (p : Program) (q : String) : CoreVerifierInput := ⟨[q], p⟩

/-- What a `valid` verdict of a lean mode claims about `a` for the entry procedure `q`: the
    verdict is correct on every entry of `q`, with conditions read by evaluation, the reading
    of `DeductiveVerificationOnCore`. -/
@[expose] def LeanVerdictClaim (p : Program) (q : String) (a : Imperative.AssertId Expression) :
    Prop :=
  Strata.Analysis.VerdictCorrect Imperative.BigStep.evalInterp coreEntries (entryInput p q) a
    .valid

/-- The `lean-comp` certificate statement: from every entry environment of `q`, in every world
    and for every oracle, the compositional run of `q`'s verification, checking only the
    occurrences of `a` read by denotation over the factory declared before `q`, does not fail a
    check. -/
@[expose] def CompCert (p : Program) (q : String) (a : Imperative.AssertId Expression) : Prop :=
  ∀ proc, p.findProcByString? q = some proc →
  ∀ (params : Core.Logic.InitEnvWFParams) (ρ₀ : Imperative.Env Expression)
    (wd : (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)).World)
    (ω : Oracle Expression Ref),
    Core.Specification.ProcEntryEnv params q p proc ρ₀ →
    wp (cverifyProcedure p .body
          (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd) q ρ₀)
      (fun _ _ => True) EPost.noFail (MState.init ω)

/-- The `lean-step` certificate statement: `CompCert` with the machine run `verifyProcedure`. -/
@[expose] def StepCert (p : Program) (q : String) (a : Imperative.AssertId Expression) : Prop :=
  ∀ proc, p.findProcByString? q = some proc →
  ∀ (params : Core.Logic.InitEnvWFParams) (ρ₀ : Imperative.Env Expression)
    (wd : (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)).World)
    (ω : Oracle Expression Ref),
    Core.Specification.ProcEntryEnv params q p proc ρ₀ →
    wp (verifyProcedure p .body
          (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd) q ρ₀)
      (fun _ _ => True) EPost.noFail (MState.init ω)

/-- **Both directions**: a `valid` verdict about `a` holds on the runs from one entry `e` of a
    Core program exactly when, in every world and for every oracle, the body-mode run of the
    entry procedure's body from `e`, checking only the occurrences of `a`, does not fail a
    check. -/
theorem entryVerdict_valid_iff (I : ConditionInterp.{1, w} Expression)
    (input : CoreVerifierInput) (a : AssertId Expression) {e : CoreEntry}
    (he : coreEntries.entries input e) :
    (∀ n trace, coreEntries.Raises input e n trace → Trace.AssertionValid Expression I a trace) ↔
      ∀ (wd : I.World) (ω : Oracle Expression Ref),
        wp (denote Ref input.prog.findProcByString? .body (chkKeep I (keepOf a) wd) e.procName
            (MAnyConfig.ofConfig (e.proc.body.startConfig e.ρ₀)))
          (fun _ _ => True) EPost.noFail (MState.init ω) := by
  have hwf : WellFormedSemanticEvalVar (P := Expression)
      (e.proc.body.startConfig e.ρ₀).getEnv.factory := by
    obtain ⟨-, -, params, hent⟩ := he
    cases e.proc.body <;> exact hent.1.var
  constructor
  · intro h wd ω
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨c, s', hd⟩ := not_wp_noFail_iff.1 hn
    have hs := denote_sound input.prog.findProcByString? .body
      (chkKeep I (keepOf a) wd) e.procName ω (e.proc.body.startConfig e.ρ₀) hwf
    rw [hd] at hs
    simp only [Obs.ofRun] at hs
    generalize s'.trace = T at hs
    cases hs with
    | @failed tr pre post _ _ a' hrun hp hst hpre ha =>
      obtain ⟨n, hn⟩ := (raises_iff input e _).2 ⟨_, ReflTransTrace.trans _ hrun (rtt_single hst)⟩
      exact (assertionValid_iff_noRejectedAssert I a _).1 (h n _ hn) wd
        ⟨tr ++ pre, .assert a', post, by simp, ChecksPass.append.2 ⟨hp, hpre⟩, rfl, ha⟩
    | @failedCheck tr pre post _ _ a' hrun hp hst hpre ha =>
      obtain ⟨n, hn⟩ := (raises_iff input e _).2 ⟨_, ReflTransTrace.trans _ hrun (rtt_single hst)⟩
      exact (assertionValid_iff_noRejectedAssert I a _).1 (h n _ hn) wd
        ⟨tr ++ pre, .check a', post, by simp, ChecksPass.append.2 ⟨hp, hpre⟩, rfl, ha⟩
  · intro hm n trace hr
    refine (assertionValid_iff_noRejectedAssert I a trace).2 fun wd hfra => ?_
    obtain ⟨c, hc⟩ := (raises_iff input e trace).1 ⟨n, hr⟩
    obtain ⟨tr, c₂, pre, a', post, c₃, hrun, hp, hst, hpre, hae, ha⟩ := failed_parts_rel hc hfra
    cases a' <;> simp only [Event.isAssertion, Bool.false_eq_true] at hae
    · obtain ⟨ω, hω⟩ := denote_complete input.prog.findProcByString? .body _ e.procName _ _
        hwf (.failed hrun hp hst hpre ha)
      obtain ⟨c', s, hd⟩ := ofRun_failed hω
      exact not_wp_noFail_iff.2 ⟨c', s, hd⟩ (hm wd ω)
    · obtain ⟨ω, hω⟩ := denote_complete input.prog.findProcByString? .body _ e.procName _ _
        hwf (.failedCheck hrun hp hst hpre ha)
      obtain ⟨c', s, hd⟩ := ofRun_failed hω
      exact not_wp_noFail_iff.2 ⟨c', s, hd⟩ (hm wd ω)

/-- **Both directions**: the compositional and the machine certificate statements agree. -/
theorem compCert_iff_stepCert (p : Program) (q : String) (a : Imperative.AssertId Expression) :
    CompCert p q a ↔ StepCert p q a := by
  simp only [CompCert, StepCert, cverifyProcedure_eq]

/-- **Both directions**: the claim of a lean mode about `a` for `q`, read by evaluation, is the
    `valid` verdict about `a` on the entries of `q` read by denotation over the factory declared
    before `q`. -/
theorem leanVerdictClaim_iff_denote (p : Program) (q : String)
    (a : Imperative.AssertId Expression) :
    LeanVerdictClaim p q a ↔
      Strata.Analysis.VerdictCorrect (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q))
        coreEntries (entryInput p q) a .valid :=
  verdictCorrect_valid_evalInterp_iff p q a

/-- **Certificate ⇒ claim**: a `lean-step` certificate makes the `valid` verdict about `a`
    correct on the entries of `q`: the body's run is the first part of `verifyProcedure`'s run,
    so a `noFail` reading of the whole run gives one of the body's run. -/
theorem leanVerdictClaim_of_stepCert (p : Program) (q : String)
    (a : Imperative.AssertId Expression) : StepCert p q a → LeanVerdictClaim p q a := by
  rw [leanVerdictClaim_iff_denote]
  rintro h ⟨name, proc, ρ₀⟩ ⟨hq, hf, params, hent⟩ n trace hr
  obtain rfl : name = q := List.mem_singleton.1 hq
  refine (entryVerdict_valid_iff _ (entryInput p name) a ⟨hq, hf, params, hent⟩).2
    (fun wd ω => ?_) n trace hr
  have hv := h proc hf params ρ₀ wd ω hent
  rw [verifyProcedure, show p.findProcByString? name = some proc from hf, wp_bind] at hv
  exact wp_mono (fun _ _ _ => trivial) (fun _ _ h => h) id _ hv

/-- **Certificate ⇒ claim**: a `lean-comp` certificate makes the `valid` verdict about `a`
    correct on the entries of `q`. -/
theorem leanVerdictClaim_of_compCert (p : Program) (q : String)
    (a : Imperative.AssertId Expression) (h : CompCert p q a) : LeanVerdictClaim p q a :=
  leanVerdictClaim_of_stepCert p q a ((compCert_iff_stepCert p q a).1 h)

/-- **Certificate ⇒ claim**, for a report: when every `valid` verdict of `report` about `a` comes
    with a `lean-comp` certificate for each entry procedure in `E a`, each such verdict's claim
    holds for each of those procedures. -/
theorem leanReport_sound (p : Program) (E : Imperative.AssertId Expression → List String)
    (report : Imperative.AssertId Expression → Strata.Analysis.Verdict CoreEntry)
    (hcert : ∀ a, report a = .valid → ∀ q ∈ E a, CompCert p q a) :
    ∀ a, report a = .valid → ∀ q ∈ E a, LeanVerdictClaim p q a :=
  fun a ha q hq => leanVerdictClaim_of_compCert p q a (hcert a ha q hq)

/-- **Both directions**: the report read from `results` is deductive verification of `input`
    exactly when, for every assertion `a` it reports `valid`, the claim of a lean mode about `a`
    holds for every entry procedure of `input`. The report gives no other verdict than `valid`
    and `unknown`, and `unknown` claims nothing. -/
theorem deductiveVerificationOnCore_iff_leanVerdictClaim (input : CoreVerifierInput)
    (results : VCResults) :
    DeductiveVerificationOnCore input results ↔
      ∀ a, vcResultsVerdict results a = (.valid : Strata.Analysis.Verdict CoreEntry) →
        ∀ q ∈ input.entryPoints, LeanVerdictClaim input.prog q a := by
  refine ⟨fun h a hv q hq e he n tr hr => ?_, fun h a => ?_⟩
  · have hd := h a
    erw [hv] at hd
    exact hd e ⟨List.mem_singleton.1 he.1 ▸ hq, he.2⟩ n tr hr
  · unfold vcResultsVerdict
    split
    · exact fun e he n tr hr => h a (by simp [vcResultsVerdict, *]) e.procName he.1 e
        ⟨List.mem_singleton.2 rfl, he.2⟩ n tr hr
    · trivial

end -- public section

end Core.Monadic.LeanVCGen
