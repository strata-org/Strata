/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Transform.WP.WPCoreCorrect
import all Strata.DL.Imperative.PassiveVCGen
import all Strata.Languages.Core.NameSets
import all Strata.Languages.Core.Verifier
import all Strata.Transform.PassiveVC.StructuredDDR
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Transform.PassiveVCOverapproxSpec
public import Strata.Transform.CoreTransformProps
public import Strata.Transform.PassiveVC.CFGCore
public import Strata.Transform.PassiveVC.StructuredCFGPre
public import Strata.Transform.PassiveVC.StructuredGate
public import Strata.Transform.PassiveVC.StructuredLift
public import Strata.Transform.PassiveVC.StructuredBracketLift
public import Strata.Transform.PassiveVCOverapproxSpec
import Strata.Util.ExceptProps

/-! # The passive VC phase over-approximates the failing prefixes of a procedure

`passiveVCPipelinePhase` (`--vcgen usp` and `--vcgen uwp`) replaces each procedure `p` that is
not an obligation unit by its obligation procedure (`PassiveVC.obligationProc`), whose body is a
structured statement list. This file proves that this body over-approximates the failing
prefixes of the procedure checked against its contract, in the framework of
`Strata/Transform/Specification.lean` (`OverapproximatesTraces2UptoWhen`), for both calculi and
for structured and CFG bodies:

* the source of a structured body `body` is the statement list `verifyStmts p body` (the
  declarations of the parameters and of the `old` snapshots, then `p.contractWrapped body`),
  over `EventLang.coreBlock`;
* the source of a CFG body `cfg` is the CFG `verifyCFG p cfg` (the same declarations and the
  `requires` at the entry, the checked `ensures` at every return, `PassiveVC.bracketCfgSpec`),
  over `EventLang.coreCFG`;
* the target is the obligation procedure's body, over `EventLang.coreBlock`, run from the
  source's factory and an empty store (`EmptyStoreEntry`).

The trace relation of prefixes is `ClaimReflectedMdExt`: a source prefix ending in a failing
assertion (an assertion whose condition is false, or a cover whose condition is true, every
assumption before it true) is matched by a target prefix ending in a failing check of the same
kind and label, whose metadata extends the source check's (the phase appends the incarnation of
each variable and the source procedure to it). Completed runs are related by `True`: the
obligation procedure checks the postconditions as assertions, and verification reads only
prefixes.

A result resting on a reset at a join (`PassiveVCGen.joinResetLabel`) is still covered: a reset
only adds behaviors to the target, so every obligation over-approximates, marked or not. The
mark matters for the converse direction (a counterexample of a marked obligation need not be a
run of the source), which the phase reports as not definite and this file does not state.

The proof follows the phase. The source run is framed to an entry store holding only the
parameters and snapshots; a structured body is first lowered to a CFG (`uniquifyLabels`,
`uniquifyInits`, `stmtsToCFG`) and its run lifted to a run of the bracketed CFG
(`Strata/Transform/PassiveVC/Structured*.lean`). A run of the bracketed CFG converts to a
run of the passive CFG after critical-edge splitting and passification, whose failing check is
recorded by an obligation of `defObligations` (`Strata/Transform/PassiveVC/CFGCore.lean`); the
obligation procedure's body reaches the failing check of that obligation (`reach_obligation`,
`Strata/Transform/PassiveVCGenCoreProgramProps.lean`) and satisfies the target's
initial-environment conditions (`Strata/Transform/PassiveVC/Gate.lean`).

Key definition: `ObligationOverapproximates`.

Key theorems: `obligationProc_structured_overapproximatesTraces`,
`passiveVCPipelinePhase_overapproximatesTraces`, `passiveVCPipelinePhase_checks_every_procedure`,
and, for CFG bodies, `obligationProc_cfg_overapproximatesTraces`
(`Strata/Transform/PassiveVC/CFGCore.lean`). -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.Specification
  Imperative.Specification.Transform Core.Logic Transform
public section

/-- **The passive VC phase returns the output of `passiveVCProgram`**: a successful run of the
    phase on `prog` returns a program with the declarations of a successful
    `passiveVCProgram` on `prog`. -/
private theorem passiveVCPipelinePhase_prog {vcMode : VCGenMode} {prefixes : List String}
    {prog out : Program}
    (h : ObligationExtraction.PhaseRuns (passiveVCPipelinePhase vcMode prefixes) prog out) :
    ∃ method pfx reserved out₀, passiveVCProgram method prog pfx reserved = .ok out₀ ∧
      out.decls = out₀.decls := by
  obtain ⟨s, s', b, h⟩ := h
  obtain ⟨out₀, ht, rfl⟩ := recordIdentPrefixes_run h
  have key : Post (do
      let F ← Transform.getFactory
      let prog' ← Transform.liftDiag
        (PassiveVC.passiveVCProgram (PassiveVC.vcModeToMethod vcMode) prog
            (prefixes ++ [PassiveVCGen.joinResetLabel])
            (F.toArray.toList.map (·.name.name))
          |>.mapError fun err =>
          Strata.Message.fromString s!"❌ Passive VC generation error.\n{err}")
      return (true, prog') : CoreTransformM (Bool × Program)) fun r =>
        ∃ method pfx reserved, passiveVCProgram method prog pfx reserved = .ok r.2 :=
    Post.bind (Post.true _) fun F _ => Post.bind Post.liftDiag fun p' hp' => Post.pure (by
      cases hr : PassiveVC.passiveVCProgram (PassiveVC.vcModeToMethod vcMode) prog
          (prefixes ++ [PassiveVCGen.joinResetLabel]) (F.toArray.toList.map (·.name.name)) with
      | error e => rw [hr] at hp'; cases hp'
      | ok o => rw [hr] at hp'; cases hp'; exact ⟨_, _, _, hr⟩)
  obtain ⟨method, pfx, reserved, hr⟩ := key _ _ _ ht
  exact ⟨method, pfx, reserved, out₀, hr, rfl⟩

/-- **Every procedure the passive VC program pass rewrites is in its output**: a successful
    `passiveVCProgram` on `prog` returns, for each procedure `q₀` of `prog` that is not an
    obligation unit and whose body is not abstract, the obligation procedure of `q₀` under the
    same metadata. -/
private theorem passiveVCProgram_in {method : PassiveVCGen.VcMethod} {prog out : Program}
    {prefixes reserved : List String}
    (h : passiveVCProgram method prog prefixes reserved = .ok out)
    {q₀ : Procedure} {md : Imperative.MetaData Expression} (hq : Decl.proc q₀ md ∈ prog.decls)
    (hu : WP.isObligationUnit q₀ = Bool.false) (hab : q₀.body ≠ .abstract) :
    ∃ q, Decl.proc q md ∈ out.decls ∧
      obligationProc method prefixes q₀ (programNames prog ++ reserved) = .ok q := by
  unfold passiveVCProgram at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i decls hd
  cases h
  obtain ⟨od, hod, hf⟩ := mapM_except_mem_left _ _ _ hd _ hq
  simp only [hu, Bool.false_eq_true, ↓reduceIte] at hf
  cases ho : obligationProc method prefixes q₀ (programNames prog ++ reserved) with
  | error e => simp [ho] at hf
  | ok q =>
    simp only [ho, Except.ok.injEq] at hf
    exact ⟨q, List.mem_filterMap.2 ⟨od, hod, hf ▸ rfl⟩, rfl⟩

/-- **The obligations of a structured body**: a successful `procObligations` on a procedure
    with the structured body `body` lowers `body` to a CFG `g`, converts `verifyCFG p g` and
    generates its obligations under some label keys and `Naming.avoiding` of some names. -/
private theorem procObligations_structured_do {method : VcMethod} {prefixes avoid : List String}
    {p : Procedure} {vc : DefVC Expression} {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) (h : procObligations method prefixes p avoid = .ok vc) :
    ∃ g pcfg labelKey names,
      lowerStructured p.header.name.name (structuredParams p) body = .ok g ∧
      StructuredToPassiveCFG.convert (verifyCFG p g) = .ok pcfg ∧
      defObligations method pcfg labelKey isFunctionTy (fun a b => a.beqIgnoringMetadata b) true
        (Naming.avoiding names) = .ok vc := by
  unfold procObligations at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  unfold procPassiveCFG at hr
  simp only [hb, bind, Except.bind] at hr
  repeat (split at hr; · simp [throw, throwThe, MonadExceptOf.throw] at hr)
  rename_i g hg _ _ _ _ pcfg hconv
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  exact ⟨g, pcfg, _, _, hg, Except.mapError_ok_h' hconv, Except.mapError_ok_h' h⟩

/-- **The checking list of a structured body has no call and no loop** when the body has
    none: its other statements are parameter and snapshot declarations, assumptions and
    assertions. -/
private theorem verifyStmts_noCalls_noLoops (p : Procedure) {body : Statements}
    (hnc : Statements.noCalls body = true) (hnl : Block.noLoops body = true) :
    Statements.noCalls (verifyStmts p body) = true ∧ Block.noLoops (verifyStmts p body) = true := by
  have hA : ∀ (f : Statement → Bool) (L : Statements), (∀ c, f (.cmd (.cmd c)) = true) →
      (∀ s ∈ L, ∃ c, s = Stmt.cmd (.cmd c)) → Block.allSubstmts f L = true := fun f L hf hL => by
    induction L with
    | nil => exact Block.allSubstmts_nil f
    | cons s L ih =>
      obtain ⟨c, rfl⟩ := hL s List.mem_cons_self
      rw [Block.allSubstmts_cons, Stmt.allSubstmts_cmd, hf,
        ih fun s h => hL s (List.mem_cons_of_mem _ h)]
      rfl
  have hL : ∀ s ∈ ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header ++
      (Check.assumes (C := Command) p.spec.preconditions).map Stmt.cmd ++
      (Check.asserts (C := Command) p.spec.postconditions).map Stmt.cmd,
      ∃ c, s = Stmt.cmd (.cmd c) := by
    intro s hs
    simp only [ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, List.mem_append,
      List.mem_map] at hs
    rcases hs with ((⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · simp only [Check.assumes, List.mem_map] at hc
      obtain ⟨_, -, rfl⟩ := hc
      exact ⟨_, rfl⟩
    · simp only [Check.asserts, List.mem_map] at hc
      obtain ⟨q, -, rfl⟩ := hc
      split <;> exact ⟨_, rfl⟩
  have hB : ∀ (f : Statement → Bool), (∀ c, f (.cmd (.cmd c)) = true) →
      Block.allSubstmts f body = true → Block.allSubstmts f (verifyStmts p body) = true :=
    fun f hf hb => by
      rw [verifyStmts_split, Block.allSubstmts_append, Block.allSubstmts_append (xs := body),
        hb, hA f _ hf fun s h => hL s (List.mem_append_left _ h),
        hA f _ hf fun s h => hL s (List.mem_append_right _ h)]
      rfl
  exact ⟨hB _ (fun _ => rfl) hnc, hB _ (fun _ => rfl) hnl⟩

/-- **The obligation procedure of a structured body over-approximates its failing prefixes.**
    For a procedure `p` with the structured body `body` whose obligation procedure
    (`obligationProc`, in either calculus) is `p'`: the body of `p'` is a structured list `ss'`,
    and from every environment `ρ₀` satisfying `BlockInitEnvWF params`, with `verifyStmts p body`
    satisfying `StructuredPre`:
    * every finite run of `verifyStmts p body` from `ρ₀` has a finite run of `ss'` from `ρ₀`'s
      factory and the empty store reflecting its last failure up to metadata
      (`ClaimReflectedMdExt`);
    * every terminating run of `verifyStmts p body` has a terminating run of `ss'`;
    * `verifyStmts p body` has no exiting run;
    * `ss'` satisfies `BlockInitEnvWF (wpTgtParams params)` there. -/
theorem obligationProc_structured_overapproximatesTraces (π : String → Option Procedure)
    (params : InitEnvWFParams) (method : PassiveVCGen.VcMethod) (prefixes avoid : List String)
    {p p' : Procedure} {body : Statements} {o : Bool} (hb : p.body = .structured body o)
    (h : obligationProc method prefixes p avoid = .ok p') :
    ∃ ss', p'.body = .structured ss' false ∧
      OverapproximatesTraces2UptoWhen ClaimReflectedMdExt (fun _ _ => True)
        EmptyStoreEntry (fun _ _ => True) (EventLang.coreBlock π) (EventLang.coreBlock π)
        (fun _ => some ss') (fun ss => ss = verifyStmts p body ∧ StructuredPre ss)
        params (WP.wpTgtParams params) := by
  obtain ⟨vc, vars, hpo, hvars, hbody⟩ := obligationProc_ok h
  obtain ⟨g, pcfg, lk, names, hlow, hconv, hdo⟩ := procObligations_structured_do hb hpo
  refine ⟨_, hbody, ?_⟩
  intro st st' hT hpre ρ₀ ρ₀' hRin hwf
  cases Option.some.inj hT
  obtain ⟨rfl, hSP⟩ := hpre
  obtain ⟨rfl, hBC⟩ := hRin
  have hCP := structured_cfgPreN hb hpo hSP hlow
  have hci := structured_cfgInit hb hpo hSP hlow hwf
  obtain ⟨hpfx, hterm, hgate⟩ := cfgCore_at π structCoreParams hconv hdo hvars hCP hci hBC
  obtain ⟨-, -, -, hnc0, hnl0, -⟩ := procObligations_structured hb hpo
  obtain ⟨hnc, hnl⟩ := verifyStmts_noCalls_noLoops p hnc0 hnl0
  obtain ⟨hlp, hlt⟩ := structured_lift (π := π) hb hpo hSP hlow hwf.toWellFormedSemanticEval
  have hdef : ∀ x ∈ Block.definedVars (C := Command) (verifyStmts p body) false,
      ρ₀.store x = none := fun x hx => Option.isNone_iff_eq_none.1 (hwf.defsUndefined x hx)
  refine ⟨fun c trace hrun => ?_, fun ρ' trace hrun => ?_, fun lbl ρ' trace hrun => ?_,
    structured_gate hb hpo hlow hconv hdo hwf hBC hgate⟩
  · by_cases hc : ∃ k a e, WP.ClaimK k a e trace
    · obtain ⟨k, a, e, hk⟩ := hc
      obtain ⟨c1, t1, hr1, hrel, -⟩ := frame_run hnc hnl hSP.1 hdef hrun
      obtain ⟨e1, hk1⟩ := claimK_of_evLe hk (hrel.imp fun _ _ => evLe_of_evRelI)
      obtain ⟨c2, t2, e2, hr2, hk2⟩ := hlp c1 t1 hr1 k a e1 hk1
      obtain ⟨cT, tT, hrT, hR⟩ := hpfx c2 t2 hr2
      refine ⟨cT, tT, hrT, fun k' a' e' hk' => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := claimK_unique hk hk'
      exact hR _ _ _ hk2
    · exact ⟨_, [], .refl _, fun k a e hk => absurd ⟨k, a, e, hk⟩ hc⟩
  · obtain ⟨c1, t1, hr1, -, hterm1⟩ := frame_run hnc hnl hSP.1 hdef hrun
    obtain ⟨ρ1, rfl⟩ := hterm1 ρ' rfl
    obtain ⟨ρ2, t2, hr2⟩ := hlt ρ1 t1 hr1
    obtain ⟨ρ3, t3, hr3⟩ := hterm ρ2 t2 hr2
    exact ⟨ρ3, t3, hr3, trivial, trivial⟩
  · exact absurd hrun (Core.WP.wp_noExit π hSP.2.2.1 ρ₀ lbl ρ' trace)


/-- **The structured list `ss'` over-approximates the failing prefixes of the procedure `q₀`
    checked against its contract**, in the sense of `OverapproximatesTraces2UptoWhen` with
    `ClaimReflectedMdExt`, `ss'` run from the source's factory and an empty store: when `q₀` has
    the structured body `body`, those of `verifyStmts q₀ body` satisfying `StructuredPre`, over
    `EventLang.coreBlock`; when `q₀` has the CFG body `cfg`, those of `verifyCFG q₀ cfg`
    satisfying `CFGPre`, over `EventLang.coreCFG`, with `ss'` run in `coreBlockTerminalExits`. -/
@[expose] def ObligationOverapproximates (π : String → Option Procedure)
    (params : InitEnvWFParams) (q₀ : Procedure) (ss' : Statements) : Prop :=
  (∃ body o, q₀.body = .structured body o ∧
    OverapproximatesTraces2UptoWhen ClaimReflectedMdExt (fun _ _ => True)
      EmptyStoreEntry (fun _ _ => True) (EventLang.coreBlock π) (EventLang.coreBlock π)
      (fun _ => some ss') (fun ss => ss = verifyStmts q₀ body ∧ StructuredPre ss)
      params (WP.wpTgtParams params)) ∨
  (∃ cfg o, q₀.body = .cfg cfg o ∧
    OverapproximatesTraces2UptoWhen ClaimReflectedMdExt (fun _ _ => True)
      EmptyStoreEntry (fun _ _ => True) (EventLang.coreCFG π) (coreBlockTerminalExits π)
      (fun _ => some ss') (fun c => c = verifyCFG q₀ cfg ∧ CFGPre c)
      params (cfgTgtParams params))

/-- **The obligation procedure of a procedure over-approximates its failing prefixes**: for a
    procedure `q₀` whose body is not abstract and whose obligation procedure (`obligationProc`,
    in either calculus) is `q`, the body of `q` is a structured list `ss'` that over-approximates
    the failing prefixes of `q₀` checked against its contract (`ObligationOverapproximates`). -/
private theorem obligationProc_overapproximatesTraces (π : String → Option Procedure)
    (params : InitEnvWFParams) {method : PassiveVCGen.VcMethod} {prefixes avoid : List String}
    {q₀ q : Procedure} (hab : q₀.body ≠ .abstract)
    (ho : obligationProc method prefixes q₀ avoid = .ok q) :
    ∃ ss', q.body = .structured ss' false ∧ ObligationOverapproximates π params q₀ ss' := by
  rcases hb : q₀.body with ⟨body, o⟩ | ⟨cfg, o⟩ | _
  · obtain ⟨ss', hss, hov⟩ :=
      obligationProc_structured_overapproximatesTraces π params method prefixes avoid hb ho
    exact ⟨ss', hss, .inl ⟨body, o, hb, hov⟩⟩
  · obtain ⟨ss', hss, hov⟩ :=
      obligationProc_cfg_overapproximatesTraces π params method prefixes avoid hb ho
    exact ⟨ss', hss, .inr ⟨cfg, o, hb, hov⟩⟩
  · exact absurd hb hab

/-- **The passive VC phase over-approximates the failing prefixes of every procedure it
    rewrites.**  Let `passiveVCPipelinePhase vcMode prefixes` run on `prog` and return `out`.
    Every procedure `q` of `out` is either an obligation unit of `prog`, kept unchanged, or comes
    from a procedure `q₀` of `prog` (with the same metadata) that is not one, and has a
    structured body `ss'` that over-approximates the failing prefixes of `q₀` checked against
    its contract (`ObligationOverapproximates`: of `verifyStmts q₀ body` when `q₀` has the
    structured body `body`, of `verifyCFG q₀ cfg` when it has the CFG body `cfg`). The converse
    direction, that every procedure of `prog` that is not an obligation unit and whose body is
    not abstract has such a `q` in `out`, is a separate theorem.

    The over-approximation holds for the sources satisfying `StructuredPre` (structured bodies)
    or `CFGPre` (CFG bodies), evaluated on `q₀` of the phase's input `prog`. Both are assumptions
    at this input: `typeCheck_structuredPre` proves `StructuredPre` for the procedures of
    `Core.typeCheck`'s output only, and no lemma carries it through the phases that run between
    type checking and this phase; no lemma derives `CFGPre` from type checking. -/
theorem passiveVCPipelinePhase_overapproximatesTraces {vcMode : VCGenMode}
    {prefixes : List String} {prog out : Program}
    (h : ObligationExtraction.PhaseRuns (passiveVCPipelinePhase vcMode prefixes) prog out)
    (π : String → Option Procedure) (params : InitEnvWFParams)
    {q : Procedure} {md : Imperative.MetaData Expression} (hq : Decl.proc q md ∈ out.decls) :
    (WP.isObligationUnit q = Bool.true ∧ Decl.proc q md ∈ prog.decls) ∨
    ∃ q₀ ss', Decl.proc q₀ md ∈ prog.decls ∧ WP.isObligationUnit q₀ = Bool.false ∧
      q.body = .structured ss' false ∧ ObligationOverapproximates π params q₀ ss' := by
  obtain ⟨_, _, _, out₀, hr, hd⟩ := passiveVCPipelinePhase_prog h
  rcases passiveVCProgram_out hr q md (hd ▸ hq) with hu | ⟨q₀, _, _, _, hm, hu, hab, ho⟩
  · exact .inl hu
  obtain ⟨ss', hss, hov⟩ := obligationProc_overapproximatesTraces π params hab ho
  exact .inr ⟨q₀, ss', hm, hu, hss, hov⟩

/-- **The passive VC phase checks every procedure it rewrites.**  Let
    `passiveVCPipelinePhase vcMode prefixes` run on `prog` and return `out`. Every procedure
    `q₀` of `prog` that is not an obligation unit and whose body is not abstract has, under the
    same metadata, a procedure `q` in `out` with a structured body `ss'` that over-approximates
    the failing prefixes of `q₀` checked against its contract (`ObligationOverapproximates`: of
    `verifyStmts q₀ body` when `q₀` has the structured body `body`, of `verifyCFG q₀ cfg` when it
    has the CFG body `cfg`). So no failing run of such a procedure goes unchecked: an abstract
    procedure has no body to check, and an obligation unit is kept unchanged. -/
theorem passiveVCPipelinePhase_checks_every_procedure {vcMode : VCGenMode}
    {prefixes : List String} {prog out : Program}
    (h : ObligationExtraction.PhaseRuns (passiveVCPipelinePhase vcMode prefixes) prog out)
    (π : String → Option Procedure) (params : InitEnvWFParams)
    {q₀ : Procedure} {md : Imperative.MetaData Expression} (hq₀ : Decl.proc q₀ md ∈ prog.decls)
    (hu : WP.isObligationUnit q₀ = Bool.false) (hab : q₀.body ≠ .abstract) :
    ∃ q ss', Decl.proc q md ∈ out.decls ∧ q.body = .structured ss' false ∧
      ObligationOverapproximates π params q₀ ss' := by
  obtain ⟨_, _, _, out₀, hr, hd⟩ := passiveVCPipelinePhase_prog h
  obtain ⟨q, hq, ho⟩ := passiveVCProgram_in hr hq₀ hu hab
  obtain ⟨ss', hss, hov⟩ := obligationProc_overapproximatesTraces π params hab ho
  exact ⟨q, ss', hd ▸ hq, hss, hov⟩


end
end Core.PassiveVC
