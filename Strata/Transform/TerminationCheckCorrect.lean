/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.TerminationCheck.LemmaTyping
public import Strata.Languages.Core.PipelinePhaseUnitsProps

/-! # Termination lemmas assert their obligations along the verification pipeline

A recursive block that the type-checking phase returns, its ascriptions erased or not, meets the
typing premises of `intBlockLemma_obligation_of_wellTyped`
(`typeCheck_erased_recFuncBlock_premises`). The ascription-erasing phase outputs such blocks
(`eraseAscriptionsPhase_recBlocksErasedFrom`), and phases that keep only recursive blocks of
their input (`PipelinePhase.KeepsRecBlocks`) pass them on unchanged.
`termCheckPipelinePhase_obligations` puts these together for a `termCheck` run after type
checking, ascription erasure and such phases, the order of the verification pipeline.

The theorem states what the termination lemmas `termCheck` adds assert, not a relation between
the runs of the program before and after the phase.

TODO: state the soundness of `termCheckPipelinePhase` as `OverapproximatesTracesUptoWhen`
(`Strata/Transform/Specification.lean`) on each procedure body it keeps and each termination
lemma it adds.

Key theorem: `TermCheck.termCheckPipelinePhase_obligations`. -/

public section

namespace Core
namespace TermCheck

open Lambda

variable {F : Lambda.Factory CoreLParams} (I : Interp F) (vt : TyVarVal)

/-- **Along the verification pipeline, a termination lemma `termCheck` emits asserts its call
    site's obligations.** Let the type-checking phase with Core's factory produce `p₁` from
    `p₀`, where the graph analyses are correct for the CFG bodies of `p₀`
    (`Program.CFGAnalysesCorrect`), let the ascription-erasing phase produce `p₁'` from `p₁`,
    let phases `mid` that keep recursive blocks produce `p₂` from `p₁'` (`PhasesProduce`), and
    let `termCheck` produce `p₃` from `p₂`. The verification pipeline runs its phases in this
    order (`transformPipelinePhases_termCheck_segment`), and the records of a pipeline run give
    such a run of their phases (`RunRecords.phasesProduce`). Let the
    lemmas of `p₃` hold in the model `I`, which interprets `Bool.Implies` as Core's implication.
    Then, for the names `tyTaken` the type variables of the lemmas avoid (those of `p₂` with the
    prefix `termTyVarPrefix`, for some `b`), at every call site `s` of the beta-reduced body of a
    member `f` of int-valued measure `μ` of a recursive block of `p₂` none of whose members is
    `unverified` (an unverified function's termination is trusted), each obligation `ob` of
    `s` (`0 ≤ m` and `m < μ` for the callee's measure `m` at the call), under the path
    conditions of `s` and quantified over the binders `s` is under (`TermCallSite.close`), holds
    under every valuation that satisfies `f`'s preconditions.

    The call sites are those of `TermCallSite.At`, the ones the termination check extracts:
    applications whose head is a member of the block, and bare uses of a member, which call it
    with no argument. The path conditions of a call site include the branch conditions of the
    conditionals and the short-circuit guards of `&&`, `||` and `==>` above it. Calls in the
    triggers of a quantifier are not walked. Blocks of structural measures are not covered. -/
theorem termCheckPipelinePhase_obligations
    (himp : F["Bool.Implies"]? = some (boolImpliesFunc (T := CoreLParams)).func)
    {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams}
    {p₀ p₁ p₁' p₂ p₃ : Program}
    (htc : (typeCheckPipelinePhase options none moreFns).Produces p₀ p₁)
    (hdom : p₀.CFGAnalysesCorrect) (herase : eraseAscriptionsPipelinePhase.Produces p₁ p₁')
    {mid : List PipelinePhase} (hmid : PhasesProduce mid p₁' p₂)
    (hkeep : ∀ pp ∈ mid, pp.KeepsRecBlocks) (hterm : termCheckPipelinePhase.Produces p₂ p₃)
    (hvalid : ∀ l md, Decl.lemma l md ∈ p₃.decls → ∀ (h : l.e.HasTypeA [] .bool)
      (fv : FreeVarVal CoreLParams I.tcInterp),
      (LExpr.denote I.tcInterp I.opInterp fv vt .nil l.e .bool h : Bool) = true) :
    ∃ b : Bool, ∀ fs md, Decl.recFuncBlock fs md ∈ p₂.decls →
      (∀ g ∈ fs, Strata.DL.Util.FuncAttr.hasUnverified g.attr = false) →
      ∀ f ∈ fs, ∀ μ, intMeasureOf? f = some μ → ∀ body, f.body = some body →
      ∀ s, TermCallSite.At (fs.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body)
        [] s →
      ∀ ob ∈ blockSiteObligations fs μ (p₂.takenWithPrefix b termTyVarPrefix) s,
      ∀ fv : FreeVarVal CoreLParams I.tcInterp,
      (∀ p ∈ f.preconditions, ∀ hp : p.expr.HasTypeA [] .bool,
        (LExpr.denote I.tcInterp I.opInterp fv vt .nil p.expr .bool hp : Bool) = true) →
      ∃ h : (s.close ob).HasTypeA [] .bool,
        (LExpr.denote I.tcInterp I.opInterp fv vt .nil (s.close ob) .bool h : Bool) = true := by
  obtain ⟨b, hlem⟩ := termCheckPhase_of_post hterm (Q := fun b ds => ∀ fs md,
      Decl.recFuncBlock fs md ∈ p₂.decls → (fs.map (·.name.name)).Nodup →
      (∃ g ∈ fs, (intMeasureOf? g).isSome) →
      (∀ g ∈ fs, Strata.DL.Util.FuncAttr.hasUnverified g.attr = false) →
      IntBlockLemmasIn fs (p₂.takenWithPrefix b termTyVarPrefix) ds ∨
        ∃ l lmd, Decl.lemma l lmd ∈ ds ∧ l.e = LExpr.false coreLoc ∧
          ∃ ns : List (List String), ns.length = fs.length ∧
            Decl.recFuncBlock ((fs.zip ns).map fun x =>
              { x.1 with lemmas := x.1.lemmas ++ x.2 }) md ∈ ds ∧ ∃ n ∈ ns, l.name ∈ n)
    fun b => (termCheck_intLemmas p₂ _).mono fun ⟨_, _⟩ h => h
  refine ⟨b, fun fs md hm hver f hf μ hμ body hb s hs ob hob fv hpre => ?_⟩
  obtain ⟨q, htc', hdecls⟩ := typeCheckPhase_decls htc
  obtain ⟨fs₀, hm₁, hfs⟩ :=
    eraseAscriptionsPhase_recBlocksErasedFrom herase fs md (hmid.recBlocksFrom hkeep fs md hm)
  rw [hdecls] at hm₁
  obtain ⟨hnd, C, ts, hts, hwt, hC, hsc, hcore⟩ :=
    typeCheck_erased_recFuncBlock_premises htc' hdom hm₁ hfs
  rcases hlem fs md hm hnd ⟨f, hf, by simp [hμ]⟩ hver with hL | ⟨l, md', hl, hle, -⟩
  · exact intBlockLemma_obligation_of_wellTyped I fv vt himp hts hwt hC hsc hcore hL hvalid hf
      hμ hb hs hob hpre
  · have hF : ∀ h : l.e.HasTypeA [] .bool,
        (LExpr.denote I.tcInterp I.opInterp fv vt .nil l.e .bool h : Bool) = false := by
      rw [hle]
      exact denote_boolConst _ _ _ _ _
    exact absurd (hvalid l md' hl (hle ▸ .const rfl) fv) (by rw [hF]; exact Bool.false_ne_true)

end TermCheck
end Core

end -- public section
