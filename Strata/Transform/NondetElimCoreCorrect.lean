/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.NondetElimCorrect
public import Strata.DL.Imperative.BigStep.Sem
public import Strata.DL.Imperative.BigStep.SemProps
import Strata.DL.Imperative.Logic.TraceRelationsProps
public import Strata.DL.Imperative.Logic.TraceInterpProps
public import Strata.Transform.SpecificationProps
public import Strata.Transform.CoreSpecHoareConnection
public import Strata.Languages.Core.StmtExtendCallBridgeProps
import all Strata.Transform.NondetElim
import all Strata.Languages.Core.PipelinePhase
import Strata.Languages.Core.ProgramFactProps
import Strata.Transform.CoreTransformProps

/-! # Core nondeterminism-elimination correctness

`Core.NondetElim.overapproximatesTraces` transports the base-command simulation
from `NondetElimCorrect` through the call-free Core bridge. The source gate
reserves the two generated guard prefixes in addition to inherited reservations;
the target gate keeps only the inherited reservations. The caller proves those
inherited prefixes disjoint from generated guard names.

`Core.NondetElim.assertValid` reflects assertion validity from the transformed
Core block to its source for interpretations stable under `EventArg.WithWF`.
`Core.NondetElim.evalInterp_stableUnder` discharges this condition for the
verifier's evaluation interpretation.  `Core.NondetElim.triple` transports a Core Hoare
triple back from the transformed block to its source, for postconditions that survive
dropping the generated guard bindings.

`Core.NondetElim.nondetElimPipelinePhase_ok` identifies the phase transform,
`nondetElim_proc_mem` places each rewritten procedure in the output of the Core pass, and
`nondetElimPipelinePhase_over` connects a successful phase run and its `noCalls` requirement to
the rewritten procedure and body-level validity result. The results hold whichever number
`start` the guards are numbered from.
`Core.NondetElim.preserves_noCalls` states that the pass keeps a call-free
block call-free, for downstream pipeline clients.
-/

public section

namespace Core.NondetElim

variable {gb : String}

open Core Core.Logic Imperative Imperative.Logic Strata.Logic
open Imperative.Specification Imperative.Specification.Transform

variable (π : String → Option Procedure)

/-- Running the NondetElim pipeline phase runs its program transform under the base prefix
    `chosenPrefix program`, claiming no prefix, with the guards numbered from 0. -/
theorem nondetElimPipelinePhase_ok (program : Program)
    (s : Transform.CoreTransformState) :
    (nondetElimPipelinePhase.transform program).run s =
      (Transform.withClaimedPrefixes "nondetElim" [] program
        (fun _ => nondetElim program 0 (chosenPrefix program))
        (fun changed _ =>
          if changed then Imperative.NondetElim.prefixesReserved (chosenPrefix program)
          else [])).run
        s := by
  unfold nondetElimPipelinePhase modelPreservingPipelinePhase
  rfl

/-- A successful declaration-list rewrite contains the transformed declaration
and change flag for every structured procedure in the source list. -/
private theorem nondetElimDecls_proc_mem {start : Nat}
    {decls : List Decl} {results : List (Decl × Bool)}
    {q : Procedure} {md : MetaData Expression} {ss : Statements}
    (h : decls.mapM (nondetElimDecl start gb) = .ok results)
    (hq : Decl.proc q md ∈ decls) (hb : q.body = .structured ss opq) :
    (Decl.proc { q with body := .structured (Imperative.Block.nondetElim ss start gb) opq } md,
      Imperative.Block.nondetElim ss start gb != ss) ∈ results := by
  induction decls generalizing results with
  | nil => simp at hq
  | cons d rest ih =>
    rcases List.mem_cons.mp hq with hhead | htail
    · subst d
      simp only [List.mapM_cons, nondetElimDecl, hb, bind, Except.bind,
        pure, Except.pure] at h
      repeat' first | split at h | simp_all
      subst results
      simp_all
    · cases d <;>
        simp only [List.mapM_cons, nondetElimDecl, bind, Except.bind,
          pure, Except.pure] at h
      all_goals
        repeat' first | split at h | simp_all only [Except.ok.injEq, forall_const, forall_eq', List.mem_cons, reduceCtorEq, or_true,
    Decl.proc.injEq]
        subst results
        exact List.mem_cons_of_mem _ ih

/-- A successful NondetElim run places each rewritten structured procedure in
the output program. -/
theorem nondetElim_proc_mem {start : Nat}
    {program out : Program} {s s' : Transform.CoreTransformState} {changed : Bool}
    {q : Procedure} {md : MetaData Expression} {ss : Statements}
    (h : (nondetElim program start gb).run s = (.ok (changed, out), s'))
    (hq : Decl.proc q md ∈ program.decls) (hb : q.body = .structured ss opq) :
    Decl.proc { q with body := .structured (Imperative.Block.nondetElim ss start gb) opq } md ∈
      out.decls := by
  cases hmap : program.decls.mapM (nondetElimDecl start gb) with
  | error error =>
      simp only [nondetElim, hmap, liftExcept, pure] at h
      cases h
  | ok results =>
      simp only [nondetElim, hmap, liftExcept, pure] at h
      injection h with hresult _
      injection hresult with hp
      injection hp with _ hout
      rw [← hout]
      exact List.mem_map.mpr
        ⟨_, nondetElimDecls_proc_mem hmap hq hb, rfl⟩

/-- Public Core-facing call-freeness preservation for the top-level
`Block.nondetElim` wrapper. This keeps downstream phase clients independent of
the underlying state-threaded implementation theorem. -/
theorem preserves_noCalls {ss : Statements}
    (h : Statements.noCalls ss = Bool.true) (start : Nat := 0) :
    Statements.noCalls (Imperative.Block.nondetElim ss start gb) = Bool.true :=
  Core.Block.nondetElimM_isNotCall ss (Imperative.NondetElim.startState start) h

/-- Nondeterminism elimination overapproximates Core event traces. Every source
trace prefix has a target prefix related by
`Trace.WithWF (EventArg.ExtendsEnv NdExtra)`; terminal and exiting runs end in environments extended only by generated guard registers. -/
theorem overapproximatesTraces (base : InitEnvWFParams)
    -- Generated NondetElim names must be orthogonal to other transforms' prefixes.
    (hprefixes : prefixesDisjoint base.prefixIdents
      (Imperative.NondetElim.isGeneratedName (gb := gb))) {start : Nat} :
    OverapproximatesTracesUptoWhen
      -- Source and target events match with free-variable store agreement.
      (Trace.WithWF (P := Expression) (EventArg.ExtendsEnv (NondetElimTrace.NdExtra gb)))
      -- Both executions start from the same environment.
      (· = ·)
      -- Completed target environments may add only generated guard bindings.
      (Env.ExtendsWith
        (Imperative.IdentOfStringKind (Imperative.NondetElim.isGeneratedName (gb := gb))))
      -- Source and target both use Core block event semantics.
      (EventLang.coreBlock π) (EventLang.coreBlock π)
      -- Transform nondeterministic guards in a structured block.
      (fun ss => some (Imperative.Block.nondetElim ss start gb))
      -- The bridge to base commands requires a call-free source block.  The source gate
      -- reserves the generated prefixes, so the source defines and modifies no generated name.
      (fun ss => Statements.noCalls ss = Bool.true)
      -- The source reserves generated prefixes; the target consumes them.
      (base.extend (Imperative.NondetElim.prefixesReserved gb)) base := by
  intro ss out ht hnc ρ₀ ρ₀' hEq hwf
  subst hEq
  have htransform : Imperative.Block.nondetElim ss start gb = out := Option.some.inj ht
  subst out
  obtain ⟨bs, hproj, hemb⟩ := Core.noCalls_projectStmts hnc
  change Core.Logic.BlockInitEnvWF
    (base.extend (Imperative.NondetElim.prefixesReserved gb)) ss ρ₀ at hwf
  have hnogenCore := hwf.toBlockInitEnvWF.nondetElim_notDefinedOrModified
    (fun p hp => List.mem_append_left _ hp)
  have hnogen : Imperative.SrcNoGenWrites (Imperative.NondetElim.isGeneratedName (gb := gb)) bs :=
    (Imperative.projectStmts_noDefinedOrModifiedKind_iff
      (Imperative.NondetElim.isGeneratedName (gb := gb)) hproj).mp hnogenCore
  have hbaseWF : Imperative.Logic.BlockInitEnvWF
      (P := Expression) (CmdT := Cmd Expression)
      (base.extend (Imperative.NondetElim.prefixesReserved gb)) bs ρ₀ :=
    Core.Logic.BlockInitEnvWF.toImperativeProject hwf hproj
  have hread : Block.exprsShapeFree (Imperative.NondetElim.isGeneratedName (gb := gb)) bs := by
    intro name hname hmem
    have hmemCore : HasIdent.ident (P := Expression) name ∈ Block.getVars ss := by
      have hmem' : HasIdent.ident (P := Expression) name ∈
          Block.getVars (C := Command) (embedStmts bs) := by
        rw [Imperative.embedStmts_getVars]
        exact hmem
      rwa [hemb] at hmem'
    rw [Imperative.NondetElim.isGeneratedName_iff] at hname
    rcases hname with ⟨state, rfl⟩ | ⟨state, rfl⟩
    · exact (hwf.getVarsNotReserved (p := (Imperative.NondetElim.prefixIte gb))
        hmemCore (by simp [InitEnvWFParams.extend, Imperative.NondetElim.prefixesReserved]))
        (by
          change (Imperative.NondetElim.prefixIte gb).toList.isPrefixOf
            (StringGenState.gen (Imperative.NondetElim.prefixIte gb) state).1.toList
          exact String.HasGenPrefix.bare_isPrefixOf
            (StringGenState.gen_hasGenPrefix (Imperative.NondetElim.prefixIte gb) state))
    · exact (hwf.getVarsNotReserved (p := (Imperative.NondetElim.prefixLoop gb))
        hmemCore (by simp [InitEnvWFParams.extend, Imperative.NondetElim.prefixesReserved]))
        (by
          change (Imperative.NondetElim.prefixLoop gb).toList.isPrefixOf
            (StringGenState.gen (Imperative.NondetElim.prefixLoop gb) state).1.toList
          exact String.HasGenPrefix.bare_isPrefixOf
            (StringGenState.gen_hasGenPrefix (Imperative.NondetElim.prefixLoop gb) state))
  obtain ⟨h_prefix, h_term, h_exit, hbaseOut⟩ :=
    Imperative.NondetElim.Internal.overapproximates_upto_base
      (P := Expression) base hprefixes (start := start) bs
      (Imperative.Block.nondetElim bs start gb) rfl ⟨hnogen, hread⟩
      ρ₀ ρ₀ rfl hbaseWF
  have hsrc : (EventLang.coreBlock π).stmtCfg ss ρ₀ =
      embedConfig (.stmts bs ρ₀) := by
    simp only [EventLang.coreBlock, EventLang.imperativeBlockE, embedConfig, hemb]
  have htgt : (EventLang.coreBlock π).stmtCfg (Imperative.Block.nondetElim ss start gb) ρ₀ =
      embedConfig (.stmts (Imperative.Block.nondetElim bs start gb) ρ₀) := by
    simp only [EventLang.coreBlock, EventLang.imperativeBlockE, embedConfig,
      ← hemb, embedStmts_nondetElim bs start]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cfg trace hrun
    rw [hsrc] at hrun
    obtain ⟨c', rfl, hbase⟩ :=
      Imperative.embedConfig_stepStarE_rev π (c := .stmts bs ρ₀) hrun
    obtain ⟨cfgb, trace', hrunb, htr⟩ := h_prefix c' trace hbase
    exact ⟨embedConfig cfgb, trace', by
      rw [htgt]
      exact Imperative.embedConfig_stepStarE π hrunb, htr⟩
  · intro ρ' trace hrun
    rw [hsrc] at hrun
    obtain ⟨c', hc', hbase⟩ :=
      Imperative.embedConfig_stepStarE_rev π (c := .stmts bs ρ₀) hrun
    rw [show (EventLang.coreBlock π).terminalCfg ρ' =
      embedConfig (.terminal ρ') from rfl] at hc'
    obtain rfl := Imperative.embedConfig_injective hc'
    obtain ⟨ρ'', trace', hrunb, hout, htr⟩ := h_term ρ' trace hbase
    exact ⟨ρ'', trace', by
      rw [htgt]
      exact Imperative.embedConfig_stepStarE π hrunb, hout, htr⟩
  · intro label ρ' trace hrun
    rw [hsrc] at hrun
    obtain ⟨c', hc', hbase⟩ :=
      Imperative.embedConfig_stepStarE_rev π (c := .stmts bs ρ₀) hrun
    rw [show (EventLang.coreBlock π).exitingCfg label ρ' =
      embedConfig (.exiting label ρ') from rfl] at hc'
    obtain rfl := Imperative.embedConfig_injective hc'
    obtain ⟨ρ'', trace', hrunb, hout, htr⟩ := h_exit label ρ' trace hbase
    exact ⟨ρ'', trace', by
      rw [htgt]
      exact Imperative.embedConfig_stepStarE π hrunb, hout, htr⟩
  · obtain ⟨hsem, hstore, hdefs, hdefinedReserved, hfresh, hlab, hdu, hfactory, hrfactory,
        htypes, -, hmeas⟩ :=
      blockInitEnvWF_projectBase hwf hproj
    have hkindNone : ∀ name, (Imperative.NondetElim.isGeneratedName (gb := gb)) name →
        (ρ₀.store (HasIdent.ident (P := Expression) name)).isNone := by
      intro name hname
      apply Option.isNone_iff_eq_none.mpr
      apply hbaseWF.generatedNamesFresh
      refine ⟨name, ?_, rfl⟩
      rw [Imperative.NondetElim.isGeneratedName_iff] at hname
      rcases hname with ⟨state, rfl⟩ | ⟨state, rfl⟩
      · exact ⟨(Imperative.NondetElim.prefixIte gb), by
          simp [InitEnvWFParams.extend,
            Imperative.NondetElim.prefixesReserved],
          String.HasGenPrefix.bare_isPrefixOf
            (StringGenState.gen_hasGenPrefix
              (Imperative.NondetElim.prefixIte gb) state)⟩
      · exact ⟨(Imperative.NondetElim.prefixLoop gb), by
          simp [InitEnvWFParams.extend,
            Imperative.NondetElim.prefixesReserved],
          String.HasGenPrefix.bare_isPrefixOf
            (StringGenState.gen_hasGenPrefix
              (Imperative.NondetElim.prefixLoop gb) state)⟩
    have hkindFalse : ∀ name, (Imperative.NondetElim.isGeneratedName (gb := gb)) name →
        (ρ₀.store (HasIdent.ident (P := Expression) name)).isSome = Bool.false :=
      fun name hname => by simpa using hkindNone name hname
    have hout : Imperative.Block.nondetElim ss start gb =
        embedStmts (Imperative.Block.nondetElim bs start gb) := by
      rw [← hemb, embedStmts_nondetElim bs start]
    rw [hout]
    have hinits := Imperative.Block.nondetElim_initsUndefinedAndInhabited bs ρ₀
      (fun ident hident => Option.isNone_iff_eq_none.mp (hdefs ident hident))
      (fun ident hident => by
        obtain ⟨name, hname, heq⟩ := hident
        subst ident
        exact Option.isNone_iff_eq_none.mp (hkindNone name hname)) htypes start
    refine Core.Logic.BlockInitEnvWF.ofBaseEmbed hsem hstore ?_ ?_ ?_
      (by rw [Imperative.Block.nondetElim_labels bs start]; exact hlab) ?_ ?_ ?_ hinits.2
      hbaseOut.fvarTypesOk (by rw [Imperative.Block.nondetElim_measures bs start]; exact hmeas)
    · intro ident hident
      exact Option.isNone_iff_eq_none.mpr (hinits.1 ident hident)
    · intro ident hident pfx hp
      have hpbase : pfx ∈ base.prefixIdents := by
        exact hp
      rcases Imperative.Block.nondetElimM_initVars_classified
          bs (Imperative.NondetElim.startState start) ident hident with
          hsource | ⟨name, rfl, hname⟩
      · exact hdefinedReserved ident hsource pfx (by simp [InitEnvWFParams.extend, hpbase])
      · exact hprefixes pfx hpbase name hname
    · intro ident hdefined pfx hp
      have hpbase : pfx ∈ base.prefixIdents := by
        exact hp
      exact hfresh ident hdefined pfx (by simp [InitEnvWFParams.extend, hpbase])
    · exact Imperative.Block.nondetElim_defUseWellFormed bs
        (fun ident => (ρ₀.store ident).isSome) base.declaredFuncs base.declaredFuncs
        hkindFalse (fun _ h => h) hdu hnogen start
    · intro name hname
      exact hfactory name hname
    · intro f hf
      exact hrfactory f hf

/-! ## Assertion-validity reflection -/

/-- Evaluation to `true` is stable under NondetElim event-argument matching. -/
theorem evalInterp_stableUnder :
    ConditionInterp.StableUnder (P := Expression)
      (Imperative.BigStep.evalInterp : ConditionInterp Expression)
      (EventArg.WithWF (P := Expression) (EventArg.ExtendsEnv (NondetElimTrace.NdExtra gb))) :=
  Imperative.BigStep.evalInterp_stableUnder

/-- Nondeterminism elimination preserves assertion validity on call-free Core blocks, from the
transformed block at `base` to the source block at `base` with the generated prefixes
reserved, when generated bindings do not change condition truth. -/
theorem assertValid (base : InitEnvWFParams)
    -- The pass must preserve the caller's inherited name reservations.
    (hprefixes : prefixesDisjoint base.prefixIdents
      (Imperative.NondetElim.isGeneratedName (gb := gb)))
    {I : ConditionInterp Expression}
    -- Generated bindings must not change the truth of captured conditions.
    (hstable : I.StableUnder
      (EventArg.WithWF (P := Expression) (EventArg.ExtendsEnv (NondetElimTrace.NdExtra gb))))
    {start : Nat} :
    AssertValidityPreservedWhen I (EventLang.coreBlock π) (EventLang.coreBlock π)
      (fun block => some (Imperative.Block.nondetElim block start gb))
      -- Syntactic assumption on the source block.
      (fun block => Statements.noCalls block = Bool.true)
      (base.extend (Imperative.NondetElim.prefixesReserved gb)) base :=
  overapproximatesTraces2UptoWhen_assertValidityPreservedWhen I
    (fun _ _ htrace aid =>
      Trace.WithWF.assertionValidFrom_reflect hstable htrace aid)
    (overapproximatesTraces π base hprefixes (start := start))

/-- **A Hoare triple transported back through nondeterminism elimination.**  For a call-free
    Core statement list `ss` and a precondition admitting only entry environments over `F`: a
    Core triple `{Pre} Block.nondetElim ss {Post}` over `F` at `base` gives the triple
    `{Pre} ss {Post}` at `base` with the generated prefixes reserved, when `Post` survives
    dropping generated guard bindings: it holds of every environment that a target final
    environment extends only by generated names, with the same factory, wherever it holds of
    the target's. The reserved prefixes keep `ss` from defining or modifying a generated
    name. -/
theorem triple (base : InitEnvWFParams)
    {ss : Statements}
    (hnoCalls : Statements.noCalls ss = Bool.true)
    (hprefixes : prefixesDisjoint base.prefixIdents
      (Imperative.NondetElim.isGeneratedName (gb := gb)))
    {F : Lambda.Factory CoreLParams} {Pre Post : Imperative.Env Expression → Prop}
    (hpin : ∀ ρ₀, Pre ρ₀ → ρ₀.factory.factory = F)
    (hpost : ∀ ρ' ρ'', Env.ExtendsWith
        (Imperative.IdentOfStringKind (Imperative.NondetElim.isGeneratedName (gb := gb))) ρ' ρ'' →
      Post ρ'' → Post ρ')
    (h : Core.Logic.Hoare.Triple π base Pre (Imperative.Block.nondetElim ss 0 gb) Post F) :
    Core.Logic.Hoare.Triple π (base.extend (Imperative.NondetElim.prefixesReserved gb)) Pre ss
      Post F :=
  Core.Logic.triple_of_overapproximatesTraces_matches_sameEntry π evalInterp_stableUnder
    EventArg.WithWF.factory_label_metadata
    (overapproximatesTraces π base hprefixes) rfl hnoCalls hnoCalls hpin
    (fun _ _ _ _ _ _ _ h hx => hpost _ _ h hx) h

/-- A successful NondetElim phase run rewrites each structured procedure body
with `Block.nondetElim`; under the phase's `noCalls` requirement, the body-level
assertion-validity result applies to that procedure. -/
theorem nondetElimPipelinePhase_over
    {program out : Program} {s s' : Transform.CoreTransformState} {changed : Bool}
    (hrun : (nondetElimPipelinePhase.transform program).run s =
      (.ok (changed, out), s'))
    (hnoCallsProgram : ProgramFact.noCalls.holds program)
    {q : Procedure} {md : MetaData Expression} {ss : Statements}
    (hq : Decl.proc q md ∈ program.decls) (hb : q.body = .structured ss opq) :
    ∃ start, Decl.proc
        { q with
          body := .structured (Imperative.Block.nondetElim ss start (chosenPrefix program)) opq }
        md ∈ out.decls
    ∧ ∀ (base : InitEnvWFParams),
      prefixesDisjoint base.prefixIdents
        (Imperative.NondetElim.isGeneratedName (gb := (chosenPrefix program))) →
      ∀ {I : ConditionInterp Expression},
        I.StableUnder (EventArg.WithWF (P := Expression)
          (EventArg.ExtendsEnv (NondetElimTrace.NdExtra (chosenPrefix program)))) →
        AssertValidityPreservedWhen I (EventLang.coreBlock π) (EventLang.coreBlock π)
          (fun (st : Statements) =>
            if st = ss then some (Imperative.Block.nondetElim ss start (chosenPrefix program))
            else none)
          (fun _ => True)
          (base.extend (Imperative.NondetElim.prefixesReserved (chosenPrefix program))) base := by
  rw [nondetElimPipelinePhase_ok program s] at hrun
  obtain ⟨_, _, _, out₀, htransform, -, rfl⟩ := Transform.withClaimedPrefixes_run hrun
  have hmem := nondetElim_proc_mem htransform hq hb
  refine ⟨_, hmem, ?_⟩
  exact fun base hprefixes _ hstable => assertValidityPreservedWhen_single _ fun _ aid hvalid =>
    assertValid π base hprefixes hstable _ _ aid rfl
      (ProgramFact.noCalls_of_program hnoCallsProgram hq hb) hvalid

end Core.NondetElim

end -- public section
