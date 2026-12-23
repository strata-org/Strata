/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.VerifierCFGProps
public import Strata.Languages.Core.PassiveVCCrossLinkProps
import all Strata.Transform.DesugarAsserts
import all Strata.Languages.Core.VerifierCFGProps
import all Strata.Languages.Core.Verifier
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.PipelineUnitChain
import all Strata.Languages.Core.PassiveVCCrossLink
import all Strata.Languages.Core.CFGLinks
import all Strata.Languages.Core.CFGSourceReplay
import all Strata.Transform.CFGLoopElimReplay
import all Strata.Transform.CFGLoopElim
import all Strata.Transform.CallElimPhase
import all Strata.Transform.CoreTypeCheck
import all Strata.Transform.FilterProcedures
import all Strata.Transform.GenOpaqueTypeParams
import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.Transform.LoopElim
import all Strata.Transform.MonomorphizeFunctions
import all Strata.Transform.PrecondElim
import all Strata.Transform.SeparateVarNames
import all Strata.Transform.TerminationCheckPhase
import all Strata.Transform.SeqTotalize
import all Strata.Transform.Simplify
import all Strata.Transform.BetaReduce
import all Strata.Transform.LambdaLift
import all Strata.DL.Imperative.Counterexample.Pipeline
import Strata.DL.Imperative.Counterexample.PipelineProps
import all Strata.Languages.Core.PipelineVerifySound
import Strata.Languages.Core.PipelineRunRecordsProps
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.ObligationExtractionProps
import Strata.Languages.Core.Counterexample.ValuationToRunProducerProps
import Strata.Languages.Core.Counterexample.BackLinkTargetProps

/-! # Soundness of the CFG lift under `--vcgen usp` and `uwp`

Under passive VC generation, a check of a procedure with a CFG body lifts across the passive VC
phase to that procedure's bracketed CFG (its cross carrier, `PassiveVC.crossLink`), then through
the CFG back-links of the phases before it, the same ones as under `--vcgen symexec`
(`withSymExecCFGLink`). The composition is the generic one (`CexLift.composeAcrossRuntime_sound`);
what is particular to passive VC generation is where the carriers split
(`coreLinkedPhases_passive_split`) and the unit the cross carrier lifts at
(`PassiveVC.crossLink_sourceUnit`).

Key theorems: `coreLinkedPhases_passive_split`, `PassiveVC.crossLink_sourceUnit`,
`verify_counterexample_sound_cfg_passive`. -/

namespace Core

open Imperative
open Imperative.StmtLift hiding CexValidity
open Core.StmtLift
open Core.CFGSourceReplay (CFGTarget)
open CFGLinks (AboveSymExec)

public section

/-! ## The unit of the cross carrier -/

namespace PassiveVC

/-- The holder of a check is among the procedures `byLabel` gives for its label. -/
private theorem holder?_mem {byLabel : Std.HashMap String (Array Procedure)}
    {inS : AssertId Expression → Bool} {a : AssertId Expression} {p : Procedure}
    (h : holder? byLabel inS a = some p) : p ∈ byLabel.getD a.label #[] := by
  unfold holder? at h
  cases hg : inS a <;> simp only [hg, Bool.not_true, Bool.not_false, guard, ite_true,
    Bool.false_eq_true, ite_false] at h
  · generalize hf : List.filter _ (byLabel.getD a.label #[]).toList = L at h
    match L, h with
    | [q], h =>
      simp only [bind, Option.bind, pure] at h
      cases h
      have hm : p ∈ [p] := List.mem_singleton_self p
      rw [← hf] at hm
      exact Array.mem_toList_iff.1 (List.mem_filter.1 hm).1
    | [], h => simp [bind, Option.bind] at h
    | _ :: _ :: _, h => simp [bind, Option.bind] at h
  · simp [bind, Option.bind, failure] at h

/-- **The cross carrier lifts at the unit of the procedure it names.** For a context read off
    the phase's input `q` (`CFGSymExecLink.cfgProcsByLabel q`), the unit the passive VC phase's
    cross carrier lifts at is the bracketed CFG in `q` of the procedure it names
    (`CFGLinks.unitOf`). -/
theorem crossLink_sourceUnit [LiftWorkBudget] (name : String)
    (inputId : AssertId Expression → AssertId Expression)
    (q : Program) (ctx : CrossCtx) (hh : ctx.byLabel.get = CFGSymExecLink.cfgProcsByLabel q)
    (isCover : Bool) (t : Target) (n : Option String) :
    (crossLink name inputId ctx isCover).sourceUnit t n =
      CFGLinks.unitOf q ((crossLink name inputId ctx isCover).rename t n) := by
  simp only [crossLink]
  cases t with
  | assert a =>
    cases hx : holderOf? inputId ctx (.assert a) with
    | none => rfl
    | some p =>
      have hx' : holder? ctx.byLabel.get ctx.inStructured (inputId a) = some p := hx
      have hmem := holder?_mem hx'
      rw [hh] at hmem
      obtain ⟨⟨g, md, hb⟩, hf⟩ := CFGSymExecLink.cfgProcsByLabel_mem q _ p hmem
      simp [CFGLinks.unitOf, CFGLinks.bodyOf?, hf, hb, CFGSourceReplay.prepare]
  | _ => rfl

end PassiveVC

/-! ## Splitting the carriers at the passive VC phase -/

/-- **Carriers split at a phase with a cross carrier.** For records whose phases are the phases
    `qsA ++ c :: qsB`, each with its CFG back-link (`withSymExecCFGLink`), where no phase of
    `qsA` has a cross carrier or is named as a phase after symbolic execution and `c` has the
    cross carrier `f`, the records are `pre ++ s :: post`, `s` the record of `c`, and
    `splitAtCross` of their carriers (`PhaseRecord.carriers`) gives the CFG back-links of `pre`,
    `f`'s carrier at `s`, and the
    statement back-links of `post`; each record of `pre` has the CFG back-link of a phase before
    the cross (`CFGLinks.AboveSymExec`). -/
private theorem split_of_cross [LiftWorkBudget] (qsA qsB : List PipelinePhase)
    (c : PipelinePhase) (f : [LiftWorkBudget] → Program → Program → CFGCross)
    (hA : ∀ q ∈ qsA, q.buildCrossLink = none ∧ symExecAfterNames.contains q.phase.name = false)
    (hc : c.buildCrossLink = some @f) (records : List PhaseRecord)
    (hmap : records.map (·.phase) = (qsA ++ c :: qsB).map withSymExecCFGLink) :
    ∃ pre s post, records = pre ++ s :: post ∧
      splitAtCross (records.map PhaseRecord.carriers) =
        some (pre.map (·.cfgCarriers.link), f s.input s.output, post.map PhaseRecord.link) ∧
      (∀ r ∈ pre, AboveSymExec r.cfgCarriers.link r.input r.output) := by
  rw [List.map_append, List.map_cons] at hmap
  obtain ⟨pre, rest, rfl, hpre, hrest⟩ := List.map_eq_append_iff.1 hmap
  obtain ⟨s, post, rfl, hs, -⟩ := List.map_eq_cons_iff.1 hrest
  have hpre' : ∀ r ∈ pre, ∃ q, r.phase = withSymExecCFGLink q ∧ q.buildCrossLink = none ∧
      symExecAfterNames.contains q.phase.name = false := by
    intro r hr
    have hmem : r.phase ∈ pre.map (·.phase) := List.mem_map_of_mem hr
    rw [hpre] at hmem
    obtain ⟨q, hq, hqr⟩ := List.mem_map.1 hmem
    exact ⟨q, hqr.symm, hA q hq⟩
  have hsx : s.cfgCarriers.cross = some (f s.input s.output) := by
    simp [PhaseRecord.cfgCarriers, PipelinePhase.cfgCarriers, hs, withSymExecCFGLink, hc]
  refine ⟨pre, s, post, rfl, splitAtCross_records pre post s _ ?_ hsx, ?_⟩
  · intro r hr
    obtain ⟨q, hq, hc, -⟩ := hpre' r hr
    simp [PhaseRecord.cfgCarriers, PipelinePhase.cfgCarriers, hq, withSymExecCFGLink, hc]
  · intro r hr
    obtain ⟨q, hq, -, hn⟩ := hpre' r hr
    simp only [PhaseRecord.cfgCarriers, PipelinePhase.cfgCarriers, hq, withSymExecCFGLink]
    exact symExecCFGLinkOf_above hn _ _

/-- The phases of the passive VC order after type checking and before the passive VC phase
    (`passiveVCGenMiddle`), each with its statement back-link (`passiveVCGenLink`), have no
    cross carrier, and none is named as a phase after symbolic execution. -/
private theorem passiveMiddle_facts (options : VerifyOptions)
    (moreFns : @Lambda.Factory CoreLParams) :
    ∀ q ∈ (passiveVCGenMiddle options moreFns).map (passiveVCGenLink moreFns),
      q.buildCrossLink = none ∧ symExecAfterNames.contains q.phase.name = false := by
  intro q hq
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
  rcases hp : options.proceduresToVerify with _ | ps <;>
    simp only [passiveVCGenMiddle, procedureFilterPhases, hp, List.nil_append, List.append_nil,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hq0
  all_goals
    rcases hq0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals exact ⟨rfl, by first | decide | rfl⟩

/-- **Under `--vcgen usp` and `uwp` the carriers split at the passive VC phase.** The records of
    a run of `coreLinkedPhases options moreFns` are `pre ++ s :: post`, `s` the passive VC
    phase's record, and `splitAtCross` of their carriers (`PhaseRecord.carriers`) gives the CFG
    back-links of `pre`, the cross carrier of `s` and the statement back-links of `post`. Each
    record of `pre` has the CFG
    back-link of a phase before the cross (`CFGLinks.AboveSymExec`), and the cross carrier's link
    is `PassiveVC.crossLink` with a context read off `s`'s input. -/
theorem coreLinkedPhases_passive_split [LiftWorkBudget] (options : VerifyOptions)
    (moreFns : @Lambda.Factory CoreLParams) (hv : options.vcgen = .usp ∨ options.vcgen = .uwp)
    (records : List PhaseRecord)
    (hmap : records.map (·.phase) = coreLinkedPhases options moreFns) :
    ∃ pre s post x, records = pre ++ s :: post ∧
      splitAtCross (records.map PhaseRecord.carriers) =
        some (pre.map (·.cfgCarriers.link), x, post.map PhaseRecord.link) ∧
      (∀ r ∈ pre, AboveSymExec r.cfgCarriers.link r.input r.output) ∧
      ∃ name inputId ctx, ctx.byLabel.get = CFGSymExecLink.cfgProcsByLabel s.input ∧
        ∀ k, (x.link k) = PassiveVC.crossLink name inputId ctx k := by
  have hpv : ∀ vc P, passiveVCGenLink moreFns (passiveVCPipelinePhase vc P) =
      passiveVCCexLink (passiveVCPipelinePhase vc P) ((wpReserved moreFns).map (·.name)) := by
    intro vc P; simp only [passiveVCGenLink]; rfl
  have hb : passiveVCGenLink moreFns betaReducePipelinePhase =
      passiveModelCexLink betaReducePipelinePhase := by simp only [passiveVCGenLink]; rfl
  have hl : passiveVCGenLink moreFns (lambdaLiftPipelinePhase moreFns) =
      headOnlyCexLink (lambdaLiftPipelinePhase moreFns) := by simp only [passiveVCGenLink]; rfl
  have hdec : ∃ P, coreLinkedPhases options moreFns =
      ((passiveVCGenMiddle options moreFns).map (passiveVCGenLink moreFns) ++
        passiveVCCexLink (passiveVCPipelinePhase options.vcgen P)
          ((wpReserved moreFns).map (·.name)) ::
          [passiveModelCexLink betaReducePipelinePhase,
           headOnlyCexLink (lambdaLiftPipelinePhase moreFns),
           unchangedLabelCexLink separateVarNamesPipelinePhase,
           stringsToSmtCexLink stringsToSmtPipelinePhase]).map withSymExecCFGLink := by
    refine ⟨([typeCheckPipelinePhase options (moreFns := moreFns)] ++
        passiveVCGenMiddle options moreFns).flatMap (·.phase.validationPrefixes), ?_⟩
    rcases hv with hv | hv <;>
      simp only [coreLinkedPhases, coreStatementLinkedPhases, passiveVCGenPhases, hv,
        List.cons_append, List.drop_succ_cons, List.drop_zero, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc, List.nil_append, hpv, hb, hl]
  obtain ⟨P, hdec⟩ := hdec
  rw [hdec] at hmap
  obtain ⟨pre, s, post, rfl, hsplit, habove⟩ :=
    split_of_cross _ _ _ _ (passiveMiddle_facts options moreFns) rfl records hmap
  exact ⟨pre, s, post, _, rfl, hsplit, habove, _, _, _, rfl, fun _ => rfl⟩

/-- **End-to-end soundness of a lifted CFG counterexample under passive VC generation.** As
    `verify_counterexample_sound_cfg`, under `--vcgen usp` or `uwp`: take a recording run of
    `coreLinkedPhases options moreFns` on `p` with output `pk` and records `records`, whose
    carriers under a share `w` are `records.map PhaseRecord.carriers`, and a verifier result
    that meets `LiftPremises` for that run (with unique procedure and lemma names in `p`). Every
    CFG outcome that `VCResult.liftAcross?` reconstructs is valid for the target as the pipeline
    rewrites it, at the bracketed CFG in `p` of the procedure the lift names at the top. The
    carriers split at the passive VC phase (`coreLinkedPhases_passive_split`), whose cross
    carrier is `PassiveVC.crossLink`. -/
theorem verify_counterexample_sound_cfg_passive
    (p : Program) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (hv : options.vcgen = .usp ∨ options.vcgen = .uwp)
    (pk : Program) (records : List PhaseRecord) (w : LiftWorkBudget)
    (huniq : p.ProcLemmaNamesUnique)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (hrun : ∃ s0 ctx pfx k lr ri ru w st ins dr lr' w', runTransformsRecording true p
      (coreLinkedPhases options moreFns) s0 ctx pfx k lr ri ru w =
        .ok (pk, st, records, ins, dr, lr') w')
    (h : LiftPremises p (coreLinkedPhases options moreFns) pk
      (fun v => records.map (@PhaseRecord.link v)) factory result valuation link) :
    ∀ facts hasContracts r o,
      result.liftAcross? factory π (records.map PhaseRecord.carriers) pk facts hasContracts =
        some r →
      r.reconstruction = .reconstructedCFG o →
      ∃ upper x lower, splitAtCross (records.map PhaseRecord.carriers) = some (upper, x, lower) ∧
        let xl := x.link (result.obligation.property == .cover)
        let st := runtimeState result.target (some link.procName) lower
        let top := CexLift.runtimeState (xl.upstreamTarget st.1 st.2) (xl.rename st.1 st.2)
          upper
        CFGLift.ValidOutcomeOf (CFGTarget.validity π) top.1 (CFGLinks.unitOf p top.2) o := by
  obtain ⟨s0, ctx, pfx, k, lr, ri, ru, w0, st, ins, dr, lr', w', hrun⟩ := hrun
  obtain ⟨hrec, hmap⟩ := runTransformsRecording_records _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
  obtain ⟨pre, s, post, x', rfl, hsplit', hpre, name, inputId, ctx, hctx, hx⟩ :=
    @coreLinkedPhases_passive_split w options moreFns hv _ hmap
  have hall := coreLinkedPhases_levelsOKT π p options moreFns pk
    (fun v => (pre ++ s :: post).map (@PhaseRecord.link v)) w _ hrec hmap
    (fun _ => huniq.procNamesUnique)
  have hu := (coreLinkedPhases_procLemmaNamesUnique (@hrec w) huniq).procNamesUnique
  letI : LiftWorkBudget := ⟨result.liftStageWorkLeft⟩
  obtain ⟨-, hWF, hCB, ⟨verdict0, lob, hpend⟩, ⟨arr, hext, hmem, hrm⟩, hmb, hsc⟩ := h
  have hl : result.liftObligation = lob := by simp [VCResult.liftObligation, hpend]
  rw [hl] at hmem hrm hmb hsc
  obtain ⟨hlab, -, -, hmd, -⟩ := hrm
  obtain ⟨-, hvalid⟩ :=
    reconstructAssertionFromCexValuationW_valid_bodyOf_of_cex factory pk arr hext lob link hmem hu π
      replayFuelGuess (extractedFuel factory valuation verdict0 lob).2 hWF hCB _
      (extractedFuel_valid factory valuation verdict0 lob)
      (fun _ _ => hmb) (fun _ e o _ => hsc e o)
  have hcf := ObligationExtraction.extractLinkedObligations_contractFree hext
  intro facts hasContracts r o hr ho
  obtain ⟨valuation', verdict, extractionLink, lob', upper, x, lower, hpend', hsplit, hor⟩ :=
    VCResult.liftAcross?_reconstructedCFG hr ho
  rw [hpend] at hpend'
  simp only [Reconstruction.pending.injEq, Option.some.injEq, Prod.mk.injEq] at hpend'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hpend'
  rw [hsplit] at hsplit'
  simp only [Option.some.injEq, Prod.mk.injEq] at hsplit'
  obtain ⟨rfl, rfl, rfl⟩ := hsplit'
  refine ⟨_, _, _, hsplit, ?_⟩
  -- A lift over the work budget gives the empty outcome, which is valid.
  rcases hor with rfl | rfl
  · intro _ _ _
    exact CexLift.valid_empty _ _
  generalize link.procName = n at hvalid ⊢
  generalize (result.obligation.property == .cover) = k
  -- The producer: the extracted outcome is valid at the obligation procedure's unit.
  have hprod : ValidOutcomeOf (genuineFeasibleT π) result.target (pk.unitBodyOf n)
      (extractedOutcome factory π valuation verdict0 link lob).2.1 := by
    simp only [extractedOutcome]
    rw [VCResult.target, hlab, hmd]
    exact Program.unitBodyOf_of_contractFree hcf n ▸ hvalid
  -- The lower levels: a suffix of the statement levels of the whole run.
  have hlower : LevelsOKT π (pk.unitBodyOf n) result.target (some n)
      (post.map (@PhaseRecord.link w)) := by
    have hlevels := hall (pk.unitBodyOf n) result.target (some n)
    simp only [List.map_append, List.map_cons] at hlevels
    exact (CexLift.levelsOKT_append_right _ _ hlevels).2
  -- The upper levels, from the unit the cross carrier lifts at.
  obtain ⟨hch, hhead, -, -⟩ := (@hrec w).2
  have hlast := PhaseRecord.Chained.last_output pre s post hch
  have hupper := @CFGLinks.cfgLevelsOKT_above w π
    ((x.link k).upstreamTarget
      (runtimeState result.target (some n) (post.map (@PhaseRecord.link w))).1
      (runtimeState result.target (some n) (post.map (@PhaseRecord.link w))).2)
    ((x.link k).rename (runtimeState result.target (some n) (post.map (@PhaseRecord.link w))).1
      (runtimeState result.target (some n) (post.map (@PhaseRecord.link w))).2)
    s.input pre (PhaseRecord.Chained.append_left _ _ hch) hpre hlast
  have hsu := (hx k) ▸ @PassiveVC.crossLink_sourceUnit w name inputId s.input ctx hctx k
    (runtimeState result.target (some n) (post.map (@PhaseRecord.link w))).1
    (runtimeState result.target (some n) (post.map (@PhaseRecord.link w))).2
  rw [← hsu] at hupper
  obtain ⟨hupper, htop⟩ := hupper
  have hp : (pre.head?.map (·.input)).getD s.input = p := by
    cases pre with
    | nil => exact hhead s rfl
    | cons r _ => exact hhead r rfl
  rw [hp] at htop
  have hsound := CexLift.composeAcrossRuntime_sound π result.target (some n) (pk.unitBodyOf n)
    (post.map (@PhaseRecord.link w)) (x.link k) (pre.map (@PhaseRecord.cfgCarriers w · |>.link))
    hlower
    ((hx k) ▸ @PassiveVC.crossLink_preserves w name inputId ctx k π _ _ _ _) hupper
    _ hprod
  rw [htop] at hsound
  exact hsound

end -- public section

end Core
